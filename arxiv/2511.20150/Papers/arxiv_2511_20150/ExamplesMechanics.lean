module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Michael Günther, Daniel
   Ševčovič, "Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems",
   arXiv:2511.20150v1, https://arxiv.org/abs/2511.20150. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20150.Decoupling

/-!
# Mechanical 5-State Oscillator Decoupling Example (Section 4, Example 1)

Formalizes compiled Example 1 (`arXiv_preprint.tex:474–614, 728–765`) of Ehrhardt, Günther, and
Ševčovič, "Structure-Preserving Coupling and Decoupling of Port-Hamiltonian Systems"
(`arXiv:2511.20150v1`), under standard Lean axioms.

## Main declarations

- **Monolithic 5-state mechanical pHODE (`arXiv_preprint.tex:474–504`)**:
  `Papers.«arxiv-2511.20150».ex1J`, `Papers.«arxiv-2511.20150».ex1R`,
  `Papers.«arxiv-2511.20150».ex1Q`, `Papers.«arxiv-2511.20150».ex1H`,
  `Papers.«arxiv-2511.20150».ex1GradH`, `Papers.«arxiv-2511.20150».ex1_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».ex1_dissipation_le_zero`,
  `Papers.«arxiv-2511.20150».ex1_nonvacuity_witness`.
- **Splitting 1 (`(3, 2)` partition, `arXiv_preprint.tex:505–604`)**:
  `Papers.«arxiv-2511.20150».nEx1S1`, `Papers.«arxiv-2511.20150».ex1EquivS1`,
  `Papers.«arxiv-2511.20150».ex1S1_H₂_erratum`, `Papers.«arxiv-2511.20150».ex1S1_H_add`,
  `Papers.«arxiv-2511.20150».ex1S1_subsystems_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».ex1S1a_coupling_skewSymm`,
  `Papers.«arxiv-2511.20150».ex1S1a_trajectory_iff`,
  `Papers.«arxiv-2511.20150».ex1S1b_offDiag_eq`,
  `Papers.«arxiv-2511.20150».ex1S1b_coupling_skewSymm`,
  `Papers.«arxiv-2511.20150».ex1S1b_trajectory_iff`.
- **Splitting 2 (`(1, 4)` and `(2, 3, 5)` partition, `arXiv_preprint.tex:728–765`)**:
  `Papers.«arxiv-2511.20150».nEx1S2`, `Papers.«arxiv-2511.20150».ex1EquivS2`,
  `Papers.«arxiv-2511.20150».ex1S2_subsystems_isSpecialPHSystem`,
  `Papers.«arxiv-2511.20150».ex1S2_B₂_erratum`,
  `Papers.«arxiv-2511.20150».ex1S2_B₂_repaired_eq`,
  `Papers.«arxiv-2511.20150».ex1S2_trajectory_iff`.

## Source correspondence

From `arXiv_preprint.tex` (Section `\label{section-decoupling1}`,
Example 1):
- Monolithic 5-state pHODE (lines 474–504): `ex1J`, `ex1R`, `ex1Q`, `ex1H`, `ex1GradH`,
  `ex1_isSpecialPHSystem`, `ex1_autonomous_trajectory_iff`, `ex1_dissipation_le_zero`.
- Splitting 1 `(3, 2)` partition and 1a/1b port choices (lines 505–604): `nEx1S1`, `ex1EquivS1`,
  `ex1S1_H₂_erratum`, `ex1S1_H_add`, `ex1S1_subsystems_isSpecialPHSystem`, `ex1S1aCHat`,
  `ex1S1a_trajectory_iff`, `ex1S1bB₁`, `ex1S1bB₂`, `ex1S1bC₁₂`, `ex1S1bC₁₂_def`,
  `ex1S1b_offDiag_eq`, `ex1S1b_trajectory_iff`.
- Splitting 2 `(1, 4)` / `(2, 3, 5)` permutation (lines 728–765): `nEx1S2`, `ex1EquivS2`,
  `ex1S2_subsystems_isSpecialPHSystem`, `ex1S2B₁`, `ex1S2B₂Lit`, `ex1S2B₂Rep`, `ex1S2C₁₂`,
  `ex1S2C₁₂_def`, `ex1S2_B₂_erratum`, `ex1S2_B₂_repaired_eq`, `ex1S2_trajectory_iff`.

## Formalization notes

- At `arXiv_preprint.tex:547`, the subsystem Hamiltonian `H₂(x₂)` writes `1 / m₁` instead of
  `1 / m₂` (`ex1S1_H₂_erratum`).
- At `arXiv_preprint.tex:755–758`, the port matrix `B₂` is written `[[-1, 1], [0, 1], [1, 0]]`,
  for which `B₁ * C₁₂ * B₂ᵀ ≠ -J₁₂` (`ex1S2_B₂_erratum`); swapping the first two rows in the
  first column to `[[0, 1], [-1, 1], [1, 0]]` restores `B₁ * C₁₂ * B₂ᵀ = -J₁₂`
  (`ex1S2_B₂_repaired_eq`). See `Papers/arxiv-2511.20150/README.md`.
-/

public section

namespace Papers.arxiv_2511_20150

open Matrix
open scoped Matrix

private lemma hasFDerivAt_quad_two {k : Type*} [Fintype k]
    {Q : Matrix k k ℝ} (hQ : Qᵀ = Q) (x : k → ℝ) :
    HasFDerivAt (fun y : k → ℝ ↦ y ⬝ᵥ Q *ᵥ y)
      (Dynamics.dotProductCLM ((2 : ℝ) • (Q *ᵥ x))) x := by
  have h0 := (Dynamics.hasFDerivAt_quadraticForm hQ x).const_smul (2 : ℝ)
  have hfun : ((2 : ℝ) • fun y : k → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ Q *ᵥ y)) =
      fun y ↦ y ⬝ᵥ Q *ᵥ y := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hclm : (2 : ℝ) • Dynamics.dotProductCLM (Q *ᵥ x) =
      Dynamics.dotProductCLM ((2 : ℝ) • (Q *ᵥ x)) := by
    ext h
    simp only [smul_apply, smul_eq_mul, Dynamics.dotProductCLM_apply,
      Pi.smul_apply, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun, hclm] at h0
  exact h0

/-! ### 1. Monolithic 5-state two-mass mechanical pHODE (`arXiv_preprint.tex:474–504`) -/

section Monolithic

/-- Structure matrix `J` for the 5-state two-mass, two-damper, three-spring oscillator. -/
def ex1J : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, -1, -1, 0, 0;
     1,  0,  0, 0, 0;
     1,  0,  0, -1, 0;
     0,  0,  1, 0, -1;
     0,  0,  0, 1, 0]

/-- Definitional expansion of `ex1J`. -/
theorem ex1J_def :
    ex1J = !![0, -1, -1, 0, 0;
              1,  0,  0, 0, 0;
              1,  0,  0, -1, 0;
              0,  0,  1, 0, -1;
              0,  0,  0, 1, 0] := by rfl

/-- Dissipation matrix `R = diag(r₁, 0, 0, r₂, 0)` for the 5-state oscillator. -/
def ex1R (r₁ r₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  diagonal ![r₁, 0, 0, r₂, 0]

/-- Definitional expansion of `ex1R`. -/
theorem ex1R_def (r₁ r₂ : ℝ) : ex1R r₁ r₂ = diagonal ![r₁, 0, 0, r₂, 0] := by rfl

/-- Energy weighting matrix `Q = diag(1 / m₁, K₁, K, 1 / m₂, K₂)` for the 5-state oscillator. -/
noncomputable def ex1Q (m₁ m₂ K₁ K K₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  diagonal ![1 / m₁, K₁, K, 1 / m₂, K₂]

/-- Definitional expansion of `ex1Q`. -/
theorem ex1Q_def (m₁ m₂ K₁ K K₂ : ℝ) :
    ex1Q m₁ m₂ K₁ K K₂ = diagonal ![1 / m₁, K₁, K, 1 / m₂, K₂] := by rfl

/-- Quadratic Hamiltonian `H(x) = xᵀ diag(1 / m₁, K₁, K, 1 / m₂, K₂) x`. -/
noncomputable def ex1H (m₁ m₂ K₁ K K₂ : ℝ) (x : Fin 5 → ℝ) : ℝ :=
  x ⬝ᵥ ex1Q m₁ m₂ K₁ K K₂ *ᵥ x

/-- Definitional expansion of `ex1H`. -/
theorem ex1H_def (m₁ m₂ K₁ K K₂ : ℝ) (x : Fin 5 → ℝ) :
    ex1H m₁ m₂ K₁ K K₂ x = x ⬝ᵥ ex1Q m₁ m₂ K₁ K K₂ *ᵥ x := by rfl

/-- Gradient `∇H(x) = 2 * Q *ᵥ x` of `ex1H`. -/
noncomputable def ex1GradH (m₁ m₂ K₁ K K₂ : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  (2 : ℝ) • (ex1Q m₁ m₂ K₁ K K₂ *ᵥ x)

/-- Definitional expansion of `ex1GradH`. -/
theorem ex1GradH_def (m₁ m₂ K₁ K K₂ : ℝ) (x : Fin 5 → ℝ) :
    ex1GradH m₁ m₂ K₁ K K₂ x = (2 : ℝ) • (ex1Q m₁ m₂ K₁ K K₂ *ᵥ x) := by rfl

/-- Skew-symmetry of `ex1J`. -/
theorem ex1J_transpose_eq_neg : ex1Jᵀ = -ex1J := by
  rw [ex1J_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Positive semidefiniteness of `ex1R r₁ r₂` when `0 ≤ r₁` and `0 ≤ r₂`. -/
theorem ex1R_posSemidef {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (ex1R r₁ r₂).PosSemidef := by
  rw [ex1R_def]
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  fin_cases i <;> simp [hr₁, hr₂]

/-- Symmetry of `ex1Q`. -/
theorem ex1Q_transpose (m₁ m₂ K₁ K K₂ : ℝ) :
    (ex1Q m₁ m₂ K₁ K K₂)ᵀ = ex1Q m₁ m₂ K₁ K K₂ := by
  rw [ex1Q_def, diagonal_transpose]

/-- Fréchet differentiability of `ex1H` with gradient `ex1GradH`. -/
theorem ex1H_hasFDerivAt (m₁ m₂ K₁ K K₂ : ℝ) (x : Fin 5 → ℝ) :
    HasFDerivAt (ex1H m₁ m₂ K₁ K K₂)
      (Dynamics.dotProductCLM (ex1GradH m₁ m₂ K₁ K K₂ x)) x := by
  have heq : ex1H m₁ m₂ K₁ K K₂ = fun y ↦ y ⬝ᵥ ex1Q m₁ m₂ K₁ K K₂ *ᵥ y :=
    funext (ex1H_def m₁ m₂ K₁ K K₂)
  rw [heq, ex1GradH_def]
  exact hasFDerivAt_quad_two (ex1Q_transpose m₁ m₂ K₁ K K₂) x

/-- The 5-state two-mass mechanical system is a special pHODE system on `Set.univ`. -/
theorem ex1_isSpecialPHSystem {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (m₁ m₂ K₁ K K₂ : ℝ) :
    IsSpecialPHSystem Set.univ (fun _ ↦ 1) (fun _ ↦ ex1J) (fun _ ↦ ex1R r₁ r₂)
      (ex1H m₁ m₂ K₁ K K₂) (ex1GradH m₁ m₂ K₁ K K₂) (ex1GradH m₁ m₂ K₁ K K₂) := by
  refine isSpecialPHSystem_iff.mpr
    ⟨fun _ _ ↦ ex1J_transpose_eq_neg, fun _ _ ↦ ex1R_posSemidef hr₁ hr₂,
     fun x _ ↦ ex1H_hasFDerivAt m₁ m₂ K₁ K K₂ x, fun x _ ↦ ?_⟩
  rw [transpose_one, one_mulVec]

/-- Autonomous energy dissipation inequality (`Fin 0` external ports) along any trajectory of
the 5-state oscillator: `(d/dt) H(x(t)) ≤ 0`. -/
theorem ex1_dissipation_le_zero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {m₁ m₂ K₁ K K₂ : ℝ} {I : Set ℝ} {x : ℝ → Fin 5 → ℝ} {u y : ℝ → Fin 0 → ℝ}
    (hTraj : IsSpecialPHTrajectoryOn I Set.univ (fun _ ↦ 1) (fun _ ↦ ex1J)
      (fun _ ↦ ex1R r₁ r₂) (0 : (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 0) ℝ)
      (ex1GradH m₁ m₂ K₁ K K₂) x u y)
    {t : ℝ} (ht : t ∈ I) :
    deriv (fun τ ↦ ex1H m₁ m₂ K₁ K K₂ (x τ)) t ≤ 0 := by
  have hle := hasDerivAt_H_comp_specialPH_le
    (ex1_isSpecialPHSystem hr₁ hr₂ m₁ m₂ K₁ K K₂) hTraj ht
  have h0 : u t ⬝ᵥ y t = 0 := by
    simp [dotProduct]
  rwa [h0] at hle

/-- Autonomous ODE characterization (`Fin 0` external ports, `arXiv_preprint.tex:477`):
`IsSpecialPHTrajectoryOn` on `Set.univ` with `E = 1`, `B = 0` reduces directly to
`deriv x t = (ex1J - ex1R r₁ r₂) *ᵥ ex1GradH m₁ m₂ K₁ K K₂ (x t)` and `y t = 0`. -/
theorem ex1_autonomous_trajectory_iff {r₁ r₂ m₁ m₂ K₁ K K₂ : ℝ} {I : Set ℝ}
    {x : ℝ → Fin 5 → ℝ} {u y : ℝ → Fin 0 → ℝ} :
    IsSpecialPHTrajectoryOn I Set.univ (fun _ ↦ 1) (fun _ ↦ ex1J)
        (fun _ ↦ ex1R r₁ r₂) (0 : (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 0) ℝ)
        (ex1GradH m₁ m₂ K₁ K K₂) x u y ↔
      (∀ t ∈ I, DifferentiableAt ℝ x t) ∧
        (∀ t ∈ I, deriv x t = (ex1J - ex1R r₁ r₂) *ᵥ ex1GradH m₁ m₂ K₁ K K₂ (x t)) ∧
        (∀ t ∈ I, y t = 0) := by
  simp only [isSpecialPHTrajectoryOn_iff, Set.mem_univ, implies_true, true_and, one_mulVec,
    Pi.zero_apply, zero_mulVec, add_zero, transpose_zero]

/-- Joint non-vacuity witness for the 5-state mechanical system on positive parameters
`m₁ = 1, m₂ = 2, K₁ = 1, K = 1, K₂ = 1, r₁ = 1, r₂ = 1`, including `Dynamics.IsPortHamiltonian`.
-/
theorem ex1_nonvacuity_witness :
    IsSpecialPHSystem Set.univ (fun _ ↦ 1) (fun _ ↦ ex1J) (fun _ ↦ ex1R 1 1)
      (ex1H 1 2 1 1 1) (ex1GradH 1 2 1 1 1) (ex1GradH 1 2 1 1 1) ∧
      Dynamics.IsPortHamiltonian ex1J (ex1R 1 1) (ex1H 1 2 1 1 1) (ex1GradH 1 2 1 1 1) := by
  have hSys := ex1_isSpecialPHSystem (r₁ := 1) (r₂ := 1) zero_le_one zero_le_one 1 2 1 1 1
  refine ⟨hSys, hSys.toIsPortHamiltonian fun x ↦ ?_⟩
  rw [ex1H_def, ex1Q_def]
  have hpsd : (diagonal ![(1 / 1 : ℝ), 1, 1, 1 / 2, 1]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x

end Monolithic

/-! ### 2. Permutation pullback helper for coordinate-partition splittings -/

section PermutationBridge

private lemma permMatrix_mul_transpose {α β : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    let P : Matrix α β ℝ := Matrix.of fun p k ↦ if e p = k then 1 else 0
    P * Pᵀ = 1 := by
  intro P
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P, Matrix.one_apply]
  rw [Finset.sum_eq_single (e p)]
  · by_cases hpq : p = q
    · subst hpq; simp
    · have hne : e q ≠ e p := fun h ↦ hpq (e.injective h.symm)
      simp [hpq, hne]
  · intro k _ hk; simp [Ne.symm hk]
  · intro hmem; exact absurd (Finset.mem_univ (e p)) hmem

private lemma permMatrix_transpose_mul {α β : Type*} [Fintype α]
    [DecidableEq β] (e : α ≃ β) :
    let P : Matrix α β ℝ := Matrix.of fun p k ↦ if e p = k then 1 else 0
    Pᵀ * P = 1 := by
  intro P
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm k)]
  · by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]
  · intro p _ hp
    have hne : e p ≠ k := fun h ↦ hp (e.eq_symm_apply.mpr h)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ (e.symm k)) hmem

private lemma permMatrix_mulVec {α β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (x : β → ℝ) :
    (Matrix.of fun p k ↦ if e p = k then (1 : ℝ) else 0) *ᵥ x = x ∘ e := by
  ext p
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (e p)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro hmem; exact absurd (Finset.mem_univ (e p)) hmem

private lemma permMatrix_transpose_mulVec {α β : Type*} [Fintype α] [DecidableEq β]
    (e : α ≃ β) (w : α → ℝ) :
    (Matrix.of fun p k ↦ if e p = k then (1 : ℝ) else 0)ᵀ *ᵥ w = w ∘ e.symm := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Function.comp_apply]
  rw [Finset.sum_eq_single (e.symm k)]
  · simp
  · intro p _ hp
    have hne : e p ≠ k := fun h ↦ hp (e.eq_symm_apply.mpr h)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ (e.symm k)) hmem

private lemma permMatrix_conj {α β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℝ) :
    let P : Matrix α β ℝ := Matrix.of fun p k ↦ if e p = k then 1 else 0
    P * M * Pᵀ = M.submatrix e e := by
  intro P
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply, P]
  rw [Finset.sum_eq_single (e q)]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (e p)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact absurd (Finset.mem_univ (e p)) hmem
  · intro l _ hl
    simp [Ne.symm hl]
  · intro hmem; exact absurd (Finset.mem_univ (e q)) hmem

private lemma perm_isSpecialPHSystem {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin 5) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (m₁ m₂ K₁ K K₂ : ℝ) :
    IsSpecialPHSystem Set.univ
      (fun _ ↦ (1 : Matrix α α ℝ))
      (fun _ ↦ ex1J.submatrix e e)
      (fun _ ↦ (ex1R r₁ r₂).submatrix e e)
      (fun w ↦ ex1H m₁ m₂ K₁ K K₂ (w ∘ e.symm))
      (fun w ↦ (ex1GradH m₁ m₂ K₁ K K₂ (w ∘ e.symm)) ∘ e)
      (fun w ↦ (ex1GradH m₁ m₂ K₁ K K₂ (w ∘ e.symm)) ∘ e) := by
  let P : Matrix α (Fin 5) ℝ := Matrix.of fun p k ↦ if e p = k then 1 else 0
  have hL : P * Pᵀ = 1 := permMatrix_mul_transpose e
  have hR : Pᵀ * P = 1 := permMatrix_transpose_mul e
  have hSys := ex1_isSpecialPHSystem hr₁ hr₂ m₁ m₂ K₁ K K₂
  have hHT : ∀ w : α → ℝ, HasFDerivAt (fun y ↦ ex1H m₁ m₂ K₁ K K₂ (y ∘ e.symm))
      (Dynamics.dotProductCLM ((ex1GradH m₁ m₂ K₁ K K₂ (w ∘ e.symm)) ∘ e)) w := fun w ↦ by
    have hFinv_clm : (fun y : α → ℝ ↦ y ∘ e.symm) = Dynamics.mulVecCLM Pᵀ := by
      ext y k
      rw [Dynamics.mulVecCLM_apply]
      exact (congrFun (permMatrix_transpose_mulVec e y) k).symm
    have hFinv_deriv : HasFDerivAt (fun y : α → ℝ ↦ y ∘ e.symm) (Dynamics.mulVecCLM Pᵀ) w := by
      rw [hFinv_clm]
      exact (Dynamics.mulVecCLM Pᵀ).hasFDerivAt
    have hchain := trafo_grad_chain_rule hFinv_deriv
      (ex1H_hasFDerivAt m₁ m₂ K₁ K K₂ (w ∘ e.symm))
    rwa [transpose_transpose, permMatrix_mulVec] at hchain
  have hGradLink : ∀ w ∈ (Set.univ : Set (α → ℝ)),
      ex1GradH m₁ m₂ K₁ K K₂ (w ∘ e.symm) =
        Pᵀ *ᵥ ((ex1GradH m₁ m₂ K₁ K K₂ (w ∘ e.symm)) ∘ e) := fun w _ ↦ by
    rw [permMatrix_transpose_mulVec]
    ext k; simp
  have hTrafo := trafoSystem_isSpecialPHSystem (W := Set.univ)
    (Finv := fun w : α → ℝ ↦ w ∘ e.symm) (DF := fun _ ↦ P) (DFInv := fun _ ↦ Pᵀ)
    hSys (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ hL) (fun _ _ ↦ hR)
    hGradLink (fun w _ ↦ hHT w)
  have hE : trafoE (fun w : α → ℝ ↦ w ∘ e.symm) (fun _ ↦ Pᵀ) (fun _ ↦ 1) =
      fun _ ↦ (1 : Matrix α α ℝ) := by
    ext w p q
    simp only [trafoE_def, transpose_transpose, Matrix.mul_one]
    exact congrArg (fun M : Matrix α α ℝ ↦ M p q) hL
  have hJ : trafoJ (fun w : α → ℝ ↦ w ∘ e.symm) (fun _ ↦ Pᵀ) (fun _ ↦ ex1J) =
      fun _ ↦ ex1J.submatrix e e := by
    ext w p q
    simp only [trafoJ_def, transpose_transpose]
    exact congrArg (fun M : Matrix α α ℝ ↦ M p q) (permMatrix_conj e ex1J)
  have hR' : trafoR (fun w : α → ℝ ↦ w ∘ e.symm) (fun _ ↦ Pᵀ) (fun _ ↦ ex1R r₁ r₂) =
      fun _ ↦ (ex1R r₁ r₂).submatrix e e := by
    ext w p q
    simp only [trafoR_def, transpose_transpose]
    exact congrArg (fun M : Matrix α α ℝ ↦ M p q) (permMatrix_conj e (ex1R r₁ r₂))
  have hZ : trafoZ (fun w : α → ℝ ↦ w ∘ e.symm) (fun _ ↦ P) (ex1GradH m₁ m₂ K₁ K K₂) =
      fun w ↦ (ex1GradH m₁ m₂ K₁ K K₂ (w ∘ e.symm)) ∘ e := by
    ext w p
    simp only [trafoZ_def]
    exact congrFun (permMatrix_mulVec e _) p
  rwa [hE, hJ, hR', hZ] at hTrafo

private lemma perm_trajectory_iff {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin 5) {I : Set ℝ} {r₁ r₂ m₁ m₂ K₁ K K₂ : ℝ}
    {x : ℝ → Fin 5 → ℝ} {u y : ℝ → Fin 0 → ℝ} :
    IsSpecialPHTrajectoryOn I Set.univ (fun _ ↦ 1) (fun _ ↦ ex1J) (fun _ ↦ ex1R r₁ r₂)
        (0 : (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 0) ℝ) (ex1GradH m₁ m₂ K₁ K K₂) x u y ↔
      IsSpecialPHTrajectoryOn I Set.univ (fun _ ↦ (1 : Matrix α α ℝ))
        (fun _ ↦ ex1J.submatrix e e) (fun _ ↦ (ex1R r₁ r₂).submatrix e e)
        (0 : (α → ℝ) → Matrix α (Fin 0) ℝ)
        (fun w ↦ (ex1GradH m₁ m₂ K₁ K K₂ (w ∘ e.symm)) ∘ e)
        (fun t ↦ x t ∘ e) u y := by
  let P : Matrix α (Fin 5) ℝ := Matrix.of fun p k ↦ if e p = k then 1 else 0
  have hF_fun : (fun τ : ℝ ↦ x τ ∘ e) = fun τ ↦ Dynamics.mulVecCLM P (x τ) := by
    ext τ p
    rw [Dynamics.mulVecCLM_apply]
    exact (congrFun (permMatrix_mulVec e (x τ)) p).symm
  have hx_fun : x = fun τ ↦ Dynamics.mulVecCLM Pᵀ (x τ ∘ e) := by
    ext τ k
    rw [Dynamics.mulVecCLM_apply]
    have hk := congrFun (permMatrix_transpose_mulVec e (x τ ∘ e)) k
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hk.symm
  have hcomp_id : ∀ v : Fin 5 → ℝ, (v ∘ e) ∘ e.symm = v := fun v ↦ by ext k; simp
  have hPmul : ∀ v : Fin 5 → ℝ, P *ᵥ v = v ∘ e := permMatrix_mulVec e
  have hPTmul : ∀ w : α → ℝ, Pᵀ *ᵥ w = w ∘ e.symm := permMatrix_transpose_mulVec e
  have hmat_mul : ∀ z : Fin 5 → ℝ,
      (ex1J.submatrix e e - (ex1R r₁ r₂).submatrix e e) *ᵥ (z ∘ e) =
        ((ex1J - ex1R r₁ r₂) *ᵥ z) ∘ e := fun z ↦ by
    have hsub : ex1J.submatrix e e - (ex1R r₁ r₂).submatrix e e =
        P * (ex1J - ex1R r₁ r₂) * Pᵀ :=
      (permMatrix_conj e (ex1J - ex1R r₁ r₂)).symm
    rw [hsub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPTmul, hcomp_id, hPmul]
  simp only [isSpecialPHTrajectoryOn_iff, Set.mem_univ, implies_true, true_and, one_mulVec,
    Pi.zero_apply, zero_mulVec, add_zero, transpose_zero]
  constructor
  · rintro ⟨hdiff, hode, hy⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, hy⟩
    · rw [hF_fun]
      exact (Dynamics.mulVecCLM P).differentiableAt.comp t (hdiff t ht)
    · have hderiv : deriv (fun τ ↦ x τ ∘ e) t = deriv x t ∘ e := by
        have hd := ((Dynamics.mulVecCLM P).hasFDerivAt.comp_hasDerivAt t
          (hdiff t ht).hasDerivAt).deriv
        change deriv (fun τ ↦ Dynamics.mulVecCLM P (x τ)) t =
          Dynamics.mulVecCLM P (deriv x t) at hd
        rw [← hF_fun] at hd
        rw [hd, Dynamics.mulVecCLM_apply, permMatrix_mulVec]
      rw [hderiv, hode t ht, hcomp_id, hmat_mul]
  · rintro ⟨hdiff, hode, hy⟩
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, hy⟩
    · rw [hx_fun]
      exact (Dynamics.mulVecCLM Pᵀ).differentiableAt.comp t (hdiff t ht)
    · have hderiv : deriv x t = deriv (fun τ ↦ x τ ∘ e) t ∘ e.symm := by
        have hd := ((Dynamics.mulVecCLM Pᵀ).hasFDerivAt.comp_hasDerivAt t
          (hdiff t ht).hasDerivAt).deriv
        change deriv (fun τ ↦ Dynamics.mulVecCLM Pᵀ (x τ ∘ e)) t =
          Dynamics.mulVecCLM Pᵀ (deriv (fun τ ↦ x τ ∘ e) t) at hd
        rw [← hx_fun] at hd
        rw [hd, Dynamics.mulVecCLM_apply, permMatrix_transpose_mulVec]
      rw [hderiv, hode t ht, hcomp_id, hmat_mul, hcomp_id]

end PermutationBridge

/-! ### 3. Splitting 1: `(3, 2)` block partition (`arXiv_preprint.tex:505–604`) -/

section Splitting1

/-- Dimension family `nEx1S1 0 = Fin 3`, `nEx1S1 1 = Fin 2` for Splitting 1. -/
@[expose] def nEx1S1 (i : Fin 2) : Type :=
  if i.1 = 0 then Fin 3 else Fin 2

/-- `Fintype` instance for `nEx1S1`. -/
instance instFintypeNEx1S1 (i : Fin 2) : Fintype (nEx1S1 i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 2))

/-- `DecidableEq` instance for `nEx1S1`. -/
instance instDecidableEqNEx1S1 (i : Fin 2) : DecidableEq (nEx1S1 i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 2))

/-- Index equivalence `(Σ i : Fin 2, nEx1S1 i) ≃ Fin 5` splitting components `(0,1,2)` and
`(3,4)`. -/
def ex1EquivS1 : (Σ i : Fin 2, nEx1S1 i) ≃ Fin 5 where
  toFun
    | ⟨⟨0, _⟩, a⟩ => ⟨a.1, by omega⟩
    | ⟨⟨1, _⟩, b⟩ => ⟨3 + b.1, by omega⟩
  invFun k := if h : k.1 < 3 then ⟨0, ⟨k.1, h⟩⟩ else ⟨1, ⟨k.1 - 3, by omega⟩⟩
  left_inv := by
    rintro ⟨i, a⟩
    fin_cases i <;> dsimp only
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
  right_inv := by
    intro k
    fin_cases k <;> decide

@[simp, grind =]
theorem ex1EquivS1_zero (a : Fin 3) : ex1EquivS1 ⟨0, a⟩ = ⟨a.1, by omega⟩ := by rfl

@[simp, grind =]
theorem ex1EquivS1_one (b : Fin 2) : ex1EquivS1 ⟨1, b⟩ = ⟨3 + b.1, by omega⟩ := by rfl

/-- Partitioned structure matrix `J` under `ex1EquivS1`. -/
def ex1S1J : Matrix (Σ i : Fin 2, nEx1S1 i) (Σ i : Fin 2, nEx1S1 i) ℝ :=
  ex1J.submatrix ex1EquivS1 ex1EquivS1

/-- Definitional expansion of `ex1S1J`. -/
theorem ex1S1J_def : ex1S1J = ex1J.submatrix ex1EquivS1 ex1EquivS1 := by rfl

/-- Partitioned dissipation matrix `R` under `ex1EquivS1`. -/
def ex1S1R (r₁ r₂ : ℝ) : Matrix (Σ i : Fin 2, nEx1S1 i) (Σ i : Fin 2, nEx1S1 i) ℝ :=
  (ex1R r₁ r₂).submatrix ex1EquivS1 ex1EquivS1

/-- Definitional expansion of `ex1S1R`. -/
theorem ex1S1R_def (r₁ r₂ : ℝ) :
    ex1S1R r₁ r₂ = (ex1R r₁ r₂).submatrix ex1EquivS1 ex1EquivS1 := by rfl

/-- Partitioned Hamiltonian `H` under `ex1EquivS1`. -/
noncomputable def ex1S1H (m₁ m₂ K₁ K K₂ : ℝ) (w : (Σ i : Fin 2, nEx1S1 i) → ℝ) : ℝ :=
  ex1H m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS1.symm)

/-- Definitional expansion of `ex1S1H`. -/
theorem ex1S1H_def (m₁ m₂ K₁ K K₂ : ℝ) (w : (Σ i : Fin 2, nEx1S1 i) → ℝ) :
    ex1S1H m₁ m₂ K₁ K K₂ w = ex1H m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS1.symm) := by rfl

/-- Partitioned gradient `∇H` under `ex1EquivS1`. -/
noncomputable def ex1S1GradH (m₁ m₂ K₁ K K₂ : ℝ) (w : (Σ i : Fin 2, nEx1S1 i) → ℝ) :
    (Σ i : Fin 2, nEx1S1 i) → ℝ :=
  (ex1GradH m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS1.symm)) ∘ ex1EquivS1

/-- Definitional expansion of `ex1S1GradH`. -/
theorem ex1S1GradH_def (m₁ m₂ K₁ K K₂ : ℝ) (w : (Σ i : Fin 2, nEx1S1 i) → ℝ) :
    ex1S1GradH m₁ m₂ K₁ K K₂ w =
      (ex1GradH m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS1.symm)) ∘ ex1EquivS1 := by rfl

/-- First subsystem structure matrix `J₁` of Splitting 1. -/
def ex1S1J₁ : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -1, -1;
     1,  0,  0;
     1,  0,  0]

/-- Definitional expansion of `ex1S1J₁`. -/
theorem ex1S1J₁_def :
    ex1S1J₁ = !![0, -1, -1;
                 1,  0,  0;
                 1,  0,  0] := by rfl

/-- Second subsystem structure matrix `J₂` of Splitting 1. -/
def ex1S1J₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1;
     1,  0]

/-- Definitional expansion of `ex1S1J₂`. -/
theorem ex1S1J₂_def : ex1S1J₂ = !![0, -1; 1, 0] := by rfl

/-- Off-diagonal coupling block `J₁₂` of Splitting 1. -/
def ex1S1J₁₂ : Matrix (Fin 3) (Fin 2) ℝ :=
  !![0, 0;
     0, 0;
    -1, 0]

/-- Definitional expansion of `ex1S1J₁₂`. -/
theorem ex1S1J₁₂_def : ex1S1J₁₂ = !![0, 0; 0, 0; -1, 0] := by rfl

/-- First subsystem dissipation matrix `R₁ = diag(r₁, 0, 0)` of Splitting 1. -/
def ex1S1R₁ (r₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![r₁, 0, 0]

/-- Definitional expansion of `ex1S1R₁`. -/
theorem ex1S1R₁_def (r₁ : ℝ) : ex1S1R₁ r₁ = diagonal ![r₁, 0, 0] := by rfl

/-- Second subsystem dissipation matrix `R₂ = diag(r₂, 0)` of Splitting 1. -/
def ex1S1R₂ (r₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![r₂, 0]

/-- Definitional expansion of `ex1S1R₂`. -/
theorem ex1S1R₂_def (r₂ : ℝ) : ex1S1R₂ r₂ = diagonal ![r₂, 0] := by rfl

/-- First subsystem Hamiltonian `H₁(x₁) = x₁ᵀ diag(1 / m₁, K₁, K) x₁` of Splitting 1. -/
noncomputable def ex1S1H₁ (m₁ K₁ K : ℝ) (x₁ : Fin 3 → ℝ) : ℝ :=
  x₁ ⬝ᵥ diagonal ![1 / m₁, K₁, K] *ᵥ x₁

/-- Definitional expansion of `ex1S1H₁`. -/
theorem ex1S1H₁_def (m₁ K₁ K : ℝ) (x₁ : Fin 3 → ℝ) :
    ex1S1H₁ m₁ K₁ K x₁ = x₁ ⬝ᵥ diagonal ![1 / m₁, K₁, K] *ᵥ x₁ := by rfl

/-- Gradient `∇₁ H₁(x₁)` of `ex1S1H₁`. -/
noncomputable def ex1S1GradH₁ (m₁ K₁ K : ℝ) (x₁ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (2 : ℝ) • (diagonal ![1 / m₁, K₁, K] *ᵥ x₁)

/-- Definitional expansion of `ex1S1GradH₁`. -/
theorem ex1S1GradH₁_def (m₁ K₁ K : ℝ) (x₁ : Fin 3 → ℝ) :
    ex1S1GradH₁ m₁ K₁ K x₁ = (2 : ℝ) • (diagonal ![1 / m₁, K₁, K] *ᵥ x₁) := by rfl

/-- Literal paper formula for `H₂(x₂)` (`arXiv_preprint.tex:547`), which mistakenly writes
`1 / m₁` in place of `1 / m₂`. -/
noncomputable def ex1S1H₂Lit (m₁ K₂ : ℝ) (x₂ : Fin 2 → ℝ) : ℝ :=
  x₂ ⬝ᵥ diagonal ![1 / m₁, K₂] *ᵥ x₂

/-- Definitional expansion of `ex1S1H₂Lit`. -/
theorem ex1S1H₂Lit_def (m₁ K₂ : ℝ) (x₂ : Fin 2 → ℝ) :
    ex1S1H₂Lit m₁ K₂ x₂ = x₂ ⬝ᵥ diagonal ![1 / m₁, K₂] *ᵥ x₂ := by rfl

/-- Repaired second subsystem Hamiltonian `H₂(x₂) = x₂ᵀ diag(1 / m₂, K₂) x₂`. -/
noncomputable def ex1S1H₂ (m₂ K₂ : ℝ) (x₂ : Fin 2 → ℝ) : ℝ :=
  x₂ ⬝ᵥ diagonal ![1 / m₂, K₂] *ᵥ x₂

/-- Definitional expansion of `ex1S1H₂`. -/
theorem ex1S1H₂_def (m₂ K₂ : ℝ) (x₂ : Fin 2 → ℝ) :
    ex1S1H₂ m₂ K₂ x₂ = x₂ ⬝ᵥ diagonal ![1 / m₂, K₂] *ᵥ x₂ := by rfl

/-- Gradient `∇₂ H₂(x₂)` of the repaired `ex1S1H₂`. -/
noncomputable def ex1S1GradH₂ (m₂ K₂ : ℝ) (x₂ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (2 : ℝ) • (diagonal ![1 / m₂, K₂] *ᵥ x₂)

/-- Definitional expansion of `ex1S1GradH₂`. -/
theorem ex1S1GradH₂_def (m₂ K₂ : ℝ) (x₂ : Fin 2 → ℝ) :
    ex1S1GradH₂ m₂ K₂ x₂ = (2 : ℝ) • (diagonal ![1 / m₂, K₂] *ᵥ x₂) := by rfl

/-- Concatenation of `x₁ : Fin 3 → ℝ` and `x₂ : Fin 2 → ℝ` into `Fin 5 → ℝ`. -/
def ex1S1Concat (x₁ : Fin 3 → ℝ) (x₂ : Fin 2 → ℝ) : Fin 5 → ℝ :=
  fun k ↦ if h : k.1 < 3 then x₁ ⟨k.1, h⟩ else x₂ ⟨k.1 - 3, by omega⟩

/-- Definitional expansion of `ex1S1Concat`. -/
theorem ex1S1Concat_def (x₁ : Fin 3 → ℝ) (x₂ : Fin 2 → ℝ) :
    ex1S1Concat x₁ x₂ = fun k ↦ if h : k.1 < 3 then x₁ ⟨k.1, h⟩ else x₂ ⟨k.1 - 3, by omega⟩ := by
  rfl

/-- Literal `H₂` erratum (`arXiv_preprint.tex:547`): using `1 / m₁` in `H₂` violates
`H₁(x₁) + H₂(x₂) = H(x₁, x₂)` for positive parameters with `m₁ ≠ m₂`. -/
theorem ex1S1_H₂_erratum :
    ∃ (m₁ m₂ K₁ K K₂ : ℝ) (x₁ : Fin 3 → ℝ) (x₂ : Fin 2 → ℝ),
      0 < m₁ ∧ 0 < m₂ ∧ 0 < K₁ ∧ 0 < K ∧ 0 < K₂ ∧
      ex1S1H₁ m₁ K₁ K x₁ + ex1S1H₂Lit m₁ K₂ x₂ ≠
        ex1H m₁ m₂ K₁ K K₂ (ex1S1Concat x₁ x₂) := by
  refine ⟨1, 2, 1, 1, 1, 0, ![1, 0], by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_⟩
  rw [ex1S1H₁_def, ex1S1H₂Lit_def, ex1H_def, ex1Q_def, ex1S1Concat_def]
  simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_five,
    Fin.isValue, Pi.zero_apply, mul_zero, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.reduceLT, ↓reduceDIte, Fin.val_zero,
    Fin.val_one, Fin.val_two, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  norm_num

/-- Subsystem family `J_i` for Splitting 1. -/
def ex1S1JSub : ∀ i : Fin 2, Matrix (nEx1S1 i) (nEx1S1 i) ℝ
  | ⟨0, _⟩ => ex1S1J₁
  | ⟨1, _⟩ => ex1S1J₂

/-- Subsystem family `R_i` for Splitting 1. -/
def ex1S1RSub (r₁ r₂ : ℝ) : ∀ i : Fin 2, Matrix (nEx1S1 i) (nEx1S1 i) ℝ
  | ⟨0, _⟩ => ex1S1R₁ r₁
  | ⟨1, _⟩ => ex1S1R₂ r₂

/-- Subsystem family `H_i` for Splitting 1 (repaired). -/
noncomputable def ex1S1HSub (m₁ m₂ K₁ K K₂ : ℝ) : ∀ i : Fin 2, (nEx1S1 i → ℝ) → ℝ
  | ⟨0, _⟩ => ex1S1H₁ m₁ K₁ K
  | ⟨1, _⟩ => ex1S1H₂ m₂ K₂

/-- Subsystem family `∇_i H_i` for Splitting 1 (repaired). -/
noncomputable def ex1S1GradHSub (m₁ m₂ K₁ K K₂ : ℝ) :
    ∀ i : Fin 2, (nEx1S1 i → ℝ) → (nEx1S1 i → ℝ)
  | ⟨0, _⟩ => ex1S1GradH₁ m₁ K₁ K
  | ⟨1, _⟩ => ex1S1GradH₂ m₂ K₂

/-- Repaired Hamiltonian additivity for Splitting 1: `H₁(x₁) + H₂(x₂) = H(x)`. -/
theorem ex1S1_H_add (m₁ m₂ K₁ K K₂ : ℝ) (w : (Σ i : Fin 2, nEx1S1 i) → ℝ) :
    coupledH (ex1S1HSub m₁ m₂ K₁ K K₂) w = ex1S1H m₁ m₂ K₁ K K₂ w := by
  rw [coupledH_def, Fin.sum_univ_two]
  let x₁ : Fin 3 → ℝ := fun a ↦ w (Sigma.mk 0 a)
  let x₂ : Fin 2 → ℝ := fun b ↦ w (Sigma.mk 1 b)
  change ex1S1H₁ m₁ K₁ K x₁ + ex1S1H₂ m₂ K₂ x₂ = ex1S1H m₁ m₂ K₁ K K₂ w
  rw [ex1S1H₁_def, ex1S1H₂_def, ex1S1H_def, ex1H_def, ex1Q_def]
  simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_five,
    Fin.isValue, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  have hs0 : ex1EquivS1.symm (0 : Fin 5) = Sigma.mk 0 (0 : Fin 3) := by decide
  have hs1 : ex1EquivS1.symm (1 : Fin 5) = Sigma.mk 0 (1 : Fin 3) := by decide
  have hs2 : ex1EquivS1.symm (2 : Fin 5) = Sigma.mk 0 (2 : Fin 3) := by decide
  have hs3 : ex1EquivS1.symm (3 : Fin 5) = Sigma.mk 1 (0 : Fin 2) := by decide
  have hs4 : ex1EquivS1.symm (4 : Fin 5) = Sigma.mk 1 (1 : Fin 2) := by decide
  rw [hs0, hs1, hs2, hs3, hs4]
  dsimp only [x₁, x₂]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

private lemma one_eq_blockDiagonal' {ι : Type*} [DecidableEq ι] {n : ι → Type*}
    [∀ i, DecidableEq (n i)] :
    (1 : Matrix (Σ i, n i) (Σ i, n i) ℝ) =
      Matrix.blockDiagonal' (fun i ↦ (1 : Matrix (n i) (n i) ℝ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij; simp [Matrix.blockDiagonal'_apply, Matrix.one_apply]
  · simp [Matrix.blockDiagonal'_apply, hij]

private lemma ex1S1J_blocks :
    ex1S1J.submatrix (Sigma.mk 0) (Sigma.mk 0) = ex1S1J₁ ∧
      ex1S1J.submatrix (Sigma.mk 1) (Sigma.mk 1) = ex1S1J₂ ∧
      ex1S1J.submatrix (Sigma.mk 0) (Sigma.mk 1) = ex1S1J₁₂ ∧
      ex1S1J.submatrix (Sigma.mk 1) (Sigma.mk 0) = -ex1S1J₁₂ᵀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b; rw [ex1S1J_def, ex1S1J₁_def, ex1J_def]
    fin_cases a <;> fin_cases b <;> rfl
  · ext a b; rw [ex1S1J_def, ex1S1J₂_def, ex1J_def]
    fin_cases a <;> fin_cases b <;> rfl
  · ext a b; rw [ex1S1J_def, ex1S1J₁₂_def, ex1J_def]
    fin_cases a <;> fin_cases b <;> rfl
  · have hneg : (-ex1S1J₁₂ᵀ) = !![0, 0, 1; 0, 0, 0] := by
      ext a b; rw [ex1S1J₁₂_def]; fin_cases a <;> fin_cases b <;> simp
    rw [hneg]
    ext a b; rw [ex1S1J_def, ex1J_def]
    fin_cases a <;> fin_cases b <;> rfl

private lemma ex1S1R_blocks (r₁ r₂ : ℝ) :
    (ex1S1R r₁ r₂).submatrix (Sigma.mk 0) (Sigma.mk 0) = ex1S1R₁ r₁ ∧
      (ex1S1R r₁ r₂).submatrix (Sigma.mk 1) (Sigma.mk 1) = ex1S1R₂ r₂ ∧
      offDiagBlocks (ex1S1R r₁ r₂) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b; rw [ex1S1R_def, ex1S1R₁_def, ex1R_def]
    fin_cases a <;> fin_cases b <;> rfl
  · ext a b; rw [ex1S1R_def, ex1S1R₂_def, ex1R_def]
    fin_cases a <;> fin_cases b <;> rfl
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [offDiagBlocks_def, diagBlocks_def]
    fin_cases i <;> fin_cases j <;> dsimp only
    · simp [Matrix.blockDiagonal'_apply]
    · rw [Matrix.sub_apply, Matrix.blockDiagonal'_apply]
      rw [dite_eq_right_iff.mpr fun h ↦ by simp at h]
      rw [sub_zero, Matrix.zero_apply, ex1S1R_def, ex1R_def]
      fin_cases a <;> fin_cases b <;> rfl
    · rw [Matrix.sub_apply, Matrix.blockDiagonal'_apply]
      rw [dite_eq_right_iff.mpr fun h ↦ by simp at h]
      rw [sub_zero, Matrix.zero_apply, ex1S1R_def, ex1R_def]
      fin_cases a <;> fin_cases b <;> rfl
    · simp [Matrix.blockDiagonal'_apply]

private lemma ex1S1GradHSub_slice (m₁ m₂ K₁ K K₂ : ℝ)
    (w : (Σ i : Fin 2, nEx1S1 i) → ℝ) (i : Fin 2) :
    ex1S1GradHSub m₁ m₂ K₁ K K₂ i (sigmaSlice w i) =
      sigmaSlice (ex1S1GradH m₁ m₂ K₁ K K₂ w) i := by
  fin_cases i
  · ext a
    let x₁ : Fin 3 → ℝ := fun k ↦ w (Sigma.mk 0 k)
    change ex1S1GradH₁ m₁ K₁ K x₁ a = sigmaSlice (ex1S1GradH m₁ m₂ K₁ K K₂ w) 0 a
    rw [ex1S1GradH₁_def, ex1S1GradH_def, ex1GradH_def, ex1Q_def]
    simp only [sigmaSlice_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_diagonal, Equiv.symm_apply_apply]
    fin_cases a <;>
      simp [x₁, ex1EquivS1_zero, mulVec_diagonal]
  · ext b
    let x₂ : Fin 2 → ℝ := fun k ↦ w (Sigma.mk 1 k)
    change ex1S1GradH₂ m₂ K₂ x₂ b = sigmaSlice (ex1S1GradH m₁ m₂ K₁ K K₂ w) 1 b
    rw [ex1S1GradH₂_def, ex1S1GradH_def, ex1GradH_def, ex1Q_def]
    simp only [sigmaSlice_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_diagonal, Equiv.symm_apply_apply]
    fin_cases b <;>
      simp [x₂, ex1EquivS1_one, mulVec_diagonal]

/-- Both subsystems of Splitting 1 (with repaired `H₂`) are special pHODE systems on `Set.univ`.
-/
theorem ex1S1_subsystems_isSpecialPHSystem {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (m₁ m₂ K₁ K K₂ : ℝ) :
    ∀ i : Fin 2, IsSpecialPHSystem Set.univ (fun _ ↦ 1) (fun _ ↦ ex1S1JSub i)
      (fun _ ↦ ex1S1RSub r₁ r₂ i) (ex1S1HSub m₁ m₂ K₁ K K₂ i)
      (ex1S1GradHSub m₁ m₂ K₁ K K₂ i) (ex1S1GradHSub m₁ m₂ K₁ K K₂ i) := by
  have hPerm := perm_isSpecialPHSystem ex1EquivS1 hr₁ hr₂ m₁ m₂ K₁ K K₂
  have hH : (fun w ↦ ex1H m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS1.symm)) =
      coupledH (ex1S1HSub m₁ m₂ K₁ K K₂) := by
    ext w; exact (ex1S1_H_add m₁ m₂ K₁ K K₂ w).symm
  have hGrad : (fun w ↦ (ex1GradH m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS1.symm)) ∘ ex1EquivS1) =
      coupledGradH (ex1S1GradHSub m₁ m₂ K₁ K K₂) := by
    ext w ⟨i, a⟩
    rw [coupledGradH_def, sigmaConcat_apply]
    exact (congrFun (ex1S1GradHSub_slice m₁ m₂ K₁ K K₂ w i) a).symm
  have hDom : coupledDomain (fun i : Fin 2 ↦ (Set.univ : Set (nEx1S1 i → ℝ))) = Set.univ := by
    ext w; simp [mem_coupledDomain_iff]
  rw [← hDom, hH, hGrad] at hPerm
  refine decoupled_subsystem_isSpecialPHSystem hPerm (fun _ ↦ ⟨0, Set.mem_univ 0⟩)
    (fun _ _ ↦ one_eq_blockDiagonal') (fun i _ _ ↦ ?_) (fun i _ _ ↦ ?_) (fun j w _ ↦ ?_)
  · fin_cases i
    · exact ex1S1J_blocks.1.symm
    · exact ex1S1J_blocks.2.1.symm
  · fin_cases i
    · exact (ex1S1R_blocks r₁ r₂).1.symm
    · exact (ex1S1R_blocks r₁ r₂).2.1.symm
  · rw [coupledGradH_def, sigmaSlice_sigmaConcat]

/-- Splitting 1a coupling matrix `C = -J^{offdiag}` on `Σ i : Fin 2, nEx1S1 i`. -/
def ex1S1aCHat : Matrix (Σ i : Fin 2, nEx1S1 i) (Σ i : Fin 2, nEx1S1 i) ℝ :=
  -offDiagBlocks ex1S1J

/-- Definitional expansion of `ex1S1aCHat`. -/
theorem ex1S1aCHat_def : ex1S1aCHat = -offDiagBlocks ex1S1J := by rfl

/-- Skew-symmetry of the Splitting 1a coupling matrix `ex1S1aCHat`. -/
theorem ex1S1a_coupling_skewSymm : ex1S1aCHatᵀ = -ex1S1aCHat := by
  rw [ex1S1aCHat_def]
  refine decouple_case1_coupling_skewSymm ?_
  rw [ex1S1J_def]
  ext p q
  simpa only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.neg_apply] using
    congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M (ex1EquivS1 p) (ex1EquivS1 q))
      ex1J_transpose_eq_neg

/-- Trajectory equivalence for Splitting 1a (`B₁ = I₃, B₂ = I₂, C = -J^{offdiag}`):
a trajectory solves the monolithic 5-state pHODE on a time set `I` if and only if its `(3, 2)`
slices solve the Case 1 decoupled subsystems. -/
theorem ex1S1a_trajectory_iff {I : Set ℝ}
    {r₁ r₂ m₁ m₂ K₁ K K₂ : ℝ} {x : ℝ → Fin 5 → ℝ} {u y : ℝ → Fin 0 → ℝ} :
    IsSpecialPHTrajectoryOn I Set.univ (fun _ ↦ 1) (fun _ ↦ ex1J) (fun _ ↦ ex1R r₁ r₂)
        (0 : (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 0) ℝ) (ex1GradH m₁ m₂ K₁ K K₂) x u y ↔
      ∃ (uHat yHat : ℝ → (Σ i : Fin 2, nEx1S1 i) → ℝ) (yBar : ℝ → Fin 2 → Fin 0 → ℝ),
        IsDecoupledTrajectoryOn I (fun _ ↦ Set.univ) (fun _ _ ↦ 1)
          (fun i _ ↦ ex1S1JSub i) (fun i _ ↦ ex1S1RSub r₁ r₂ i)
          (fun i _ ↦ (1 : Matrix (nEx1S1 i) (nEx1S1 i) ℝ)) (fun _ _ ↦ 0)
          ex1S1aCHat (ex1S1GradHSub m₁ m₂ K₁ K K₂)
          (fun i t ↦ sigmaSlice (x t ∘ ex1EquivS1) i) uHat yHat u yBar y := by
  have hDom : coupledDomain (fun i : Fin 2 ↦ (Set.univ : Set (nEx1S1 i → ℝ))) = Set.univ := by
    ext w; simp [mem_coupledDomain_iff]
  rw [perm_trajectory_iff ex1EquivS1, ← hDom]
  refine decouple_case1_trajectory_iff ex1S1J
    (fun _ _ ↦ one_eq_blockDiagonal')
    (fun i _ _ ↦ by fin_cases i <;> [exact ex1S1J_blocks.1.symm; exact ex1S1J_blocks.2.1.symm])
    (fun i _ _ ↦ by
      fin_cases i
      · exact (ex1S1R_blocks r₁ r₂).1.symm
      · exact (ex1S1R_blocks r₁ r₂).2.1.symm)
    (fun i _ _ ↦ by ext a b; exact Fin.elim0 b)
    (fun i w _ ↦ ex1S1GradHSub_slice m₁ m₂ K₁ K K₂ w i)
    (fun _ _ ↦ rfl) (fun _ _ ↦ (ex1S1R_blocks r₁ r₂).2.2)

/-- Splitting 1b first port matrix `B₁ = [0; 0; 1]`. -/
def ex1S1bB₁ : Matrix (Fin 3) (Fin 1) ℝ :=
  !![0; 0; 1]

/-- Definitional expansion of `ex1S1bB₁`. -/
theorem ex1S1bB₁_def : ex1S1bB₁ = !![0; 0; 1] := by rfl

/-- Splitting 1b second port matrix `B₂ = [-1; 0]`. -/
def ex1S1bB₂ : Matrix (Fin 2) (Fin 1) ℝ :=
  !![-1; 0]

/-- Definitional expansion of `ex1S1bB₂`. -/
theorem ex1S1bB₂_def : ex1S1bB₂ = !![-1; 0] := by rfl

/-- Splitting 1b port matrix family `B_i`. -/
def ex1S1bB : ∀ i : Fin 2, Matrix (nEx1S1 i) (Fin 1) ℝ
  | ⟨0, _⟩ => ex1S1bB₁
  | ⟨1, _⟩ => ex1S1bB₂

/-- Splitting 1b coupling block `C₁₂ = [-1]`. -/
def ex1S1bC₁₂ : Matrix (Fin 1) (Fin 1) ℝ :=
  !![-1]

/-- Definitional expansion of `ex1S1bC₁₂`. -/
theorem ex1S1bC₁₂_def : ex1S1bC₁₂ = !![-1] := by rfl

/-- Splitting 1b coupling matrix `C = [[0, C₁₂], [-C₁₂ᵀ, 0]]` on `Σ _ : Fin 2, Fin 1`. -/
def ex1S1bCHat : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ :=
  Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 1 then -1 else if p.1 = 1 ∧ q.1 = 0 then 1 else 0

/-- Definitional expansion of `ex1S1bCHat`. -/
theorem ex1S1bCHat_def :
    ex1S1bCHat = Matrix.of fun p q ↦
      if p.1 = 0 ∧ q.1 = 1 then -1 else if p.1 = 1 ∧ q.1 = 0 then 1 else 0 := by rfl

/-- Splitting 1b off-diagonal factorization `B₁ * C₁₂ * B₂ᵀ = -J₁₂` (`arXiv_preprint.tex:580–591`).
-/
theorem ex1S1b_offDiag_eq : ex1S1bB₁ * ex1S1bC₁₂ * ex1S1bB₂ᵀ = -ex1S1J₁₂ := by
  rw [ex1S1bB₁_def, ex1S1bC₁₂_def, ex1S1bB₂_def, ex1S1J₁₂_def]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

/-- Skew-symmetry of the Splitting 1b coupling matrix `ex1S1bCHat`. -/
theorem ex1S1b_coupling_skewSymm : ex1S1bCHatᵀ = -ex1S1bCHat ∧ symPart ex1S1bCHat = 0 := by
  refine decouple_case3_skewSymm_remark ex1S1bCHat (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [ex1S1bCHat_def]
  · ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp_all [ex1S1bCHat_def, Function.swap]

/-- Trajectory equivalence for Splitting 1b (`B₁ = [0; 0; 1]`, `B₂ = [-1; 0]`, `C₁₂ = -1`):
a trajectory solves the monolithic 5-state pHODE on a time set `I` if and only if its `(3, 2)`
slices solve the minimal-port Case 3 decoupled subsystems. -/
theorem ex1S1b_trajectory_iff {I : Set ℝ}
    {r₁ r₂ m₁ m₂ K₁ K K₂ : ℝ} {x : ℝ → Fin 5 → ℝ} {u y : ℝ → Fin 0 → ℝ} :
    IsSpecialPHTrajectoryOn I Set.univ (fun _ ↦ 1) (fun _ ↦ ex1J) (fun _ ↦ ex1R r₁ r₂)
        (0 : (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 0) ℝ) (ex1GradH m₁ m₂ K₁ K K₂) x u y ↔
      ∃ (uHat yHat : ℝ → (Σ _ : Fin 2, Fin 1) → ℝ) (yBar : ℝ → Fin 2 → Fin 0 → ℝ),
        IsDecoupledTrajectoryOn I (fun _ ↦ Set.univ) (fun _ _ ↦ 1)
          (fun i _ ↦ ex1S1JSub i) (fun i _ ↦ ex1S1RSub r₁ r₂ i)
          (fun i _ ↦ ex1S1bB i) (fun _ _ ↦ 0)
          ex1S1bCHat (ex1S1GradHSub m₁ m₂ K₁ K K₂)
          (fun i t ↦ sigmaSlice (x t ∘ ex1EquivS1) i) uHat yHat u yBar y := by
  have hDom : coupledDomain (fun i : Fin 2 ↦ (Set.univ : Set (nEx1S1 i → ℝ))) = Set.univ := by
    ext w; simp [mem_coupledDomain_iff]
  rw [perm_trajectory_iff ex1EquivS1, ← hDom]
  refine decouple_case3_trajectory_iff (fun i _ ↦ ex1S1bB i)
    (fun _ _ ↦ one_eq_blockDiagonal')
    (fun i _ _ ↦ by fin_cases i <;> [exact ex1S1J_blocks.1.symm; exact ex1S1J_blocks.2.1.symm])
    (fun i _ _ ↦ by
      fin_cases i
      · exact (ex1S1R_blocks r₁ r₂).1.symm
      · exact (ex1S1R_blocks r₁ r₂).2.1.symm)
    (fun i _ _ ↦ by ext a b; exact Fin.elim0 b)
    (fun i w _ ↦ ex1S1GradHSub_slice m₁ m₂ K₁ K K₂ w i)
    (fun i ↦ by ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [ex1S1bCHat_def])
    (fun w _ i j hij ↦ ?_)
  change (ex1S1J - ex1S1R r₁ r₂).submatrix (Sigma.mk i) (Sigma.mk j) = _
  have hRoff : (ex1S1R r₁ r₂).submatrix (Sigma.mk i) (Sigma.mk j) = 0 := by
    have h0 := congrArg (fun M : Matrix (Σ k, nEx1S1 k) (Σ k, nEx1S1 k) ℝ ↦
      M.submatrix (Sigma.mk i) (Sigma.mk j)) (ex1S1R_blocks r₁ r₂).2.2
    rw [offDiagBlocks_submatrix_ne _ hij] at h0
    ext a b
    exact congrArg (fun M : Matrix (nEx1S1 i) (nEx1S1 j) ℝ ↦ M a b) h0
  simp only [Matrix.submatrix_sub, Pi.sub_apply, hRoff, sub_zero]
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact absurd rfl hij
  · change ex1S1J.submatrix (Sigma.mk 0) (Sigma.mk 1) =
      -(ex1S1bB₁ * ex1S1bCHat.submatrix (Sigma.mk 0) (Sigma.mk 1) * ex1S1bB₂ᵀ)
    rw [ex1S1J_blocks.2.2.1]
    have hC01 : ex1S1bCHat.submatrix (Sigma.mk (0 : Fin 2)) (Sigma.mk (1 : Fin 2)) = ex1S1bC₁₂ := by
      ext a b; fin_cases a; fin_cases b; simp [ex1S1bCHat_def, ex1S1bC₁₂_def]
    rw [hC01, ex1S1b_offDiag_eq, neg_neg]
  · change ex1S1J.submatrix (Sigma.mk 1) (Sigma.mk 0) =
      -(ex1S1bB₂ * ex1S1bCHat.submatrix (Sigma.mk 1) (Sigma.mk 0) * ex1S1bB₁ᵀ)
    rw [ex1S1J_blocks.2.2.2]
    have hC10 : ex1S1bCHat.submatrix (Sigma.mk (1 : Fin 2)) (Sigma.mk (0 : Fin 2)) =
        -ex1S1bC₁₂ᵀ := by
      ext a b; fin_cases a; fin_cases b; simp [ex1S1bCHat_def, ex1S1bC₁₂_def]
    have hT := congrArg Matrix.transpose ex1S1b_offDiag_eq
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_neg, ← Matrix.mul_assoc] at hT
    rw [hC10]
    ext a b
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M a b) hT
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_neg] at hab ⊢
    exact hab.symm
  · exact absurd rfl hij

end Splitting1

/-! ### 4. Splitting 2: `(1, 4)` and `(2, 3, 5)` permutation (`arXiv_preprint.tex:728–765`) -/

section Splitting2

/-- Dimension family `nEx1S2 0 = Fin 2`, `nEx1S2 1 = Fin 3` for Splitting 2. -/
@[expose] def nEx1S2 (i : Fin 2) : Type :=
  if i.1 = 0 then Fin 2 else Fin 3

/-- `Fintype` instance for `nEx1S2`. -/
instance instFintypeNEx1S2 (i : Fin 2) : Fintype (nEx1S2 i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 3))

/-- `DecidableEq` instance for `nEx1S2`. -/
instance instDecidableEqNEx1S2 (i : Fin 2) : DecidableEq (nEx1S2 i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 3))

/-- Index equivalence `(Σ i : Fin 2, nEx1S2 i) ≃ Fin 5` mapping subsystem 0 to 0-based indices
`(0, 3)` (1-based `(1, 4)`) and subsystem 1 to `(1, 2, 4)` (1-based `(2, 3, 5)`). -/
def ex1EquivS2 : (Σ i : Fin 2, nEx1S2 i) ≃ Fin 5 where
  toFun
    | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => 0
    | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => 3
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => 1
    | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => 2
    | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => 4
  invFun
    | ⟨0, _⟩ => Sigma.mk 0 (0 : Fin 2)
    | ⟨1, _⟩ => Sigma.mk 1 (0 : Fin 3)
    | ⟨2, _⟩ => Sigma.mk 1 (1 : Fin 3)
    | ⟨3, _⟩ => Sigma.mk 0 (1 : Fin 2)
    | ⟨4, _⟩ => Sigma.mk 1 (2 : Fin 3)
  left_inv := by
    rintro ⟨i, a⟩
    fin_cases i <;> dsimp only
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
  right_inv := by
    intro k
    fin_cases k <;> rfl

@[simp, grind =]
theorem ex1EquivS2_zero_zero : ex1EquivS2 (Sigma.mk 0 (0 : Fin 2)) = 0 := by rfl

@[simp, grind =]
theorem ex1EquivS2_zero_one : ex1EquivS2 (Sigma.mk 0 (1 : Fin 2)) = 3 := by rfl

@[simp, grind =]
theorem ex1EquivS2_one_zero : ex1EquivS2 (Sigma.mk 1 (0 : Fin 3)) = 1 := by rfl

@[simp, grind =]
theorem ex1EquivS2_one_one : ex1EquivS2 (Sigma.mk 1 (1 : Fin 3)) = 2 := by rfl

@[simp, grind =]
theorem ex1EquivS2_one_two : ex1EquivS2 (Sigma.mk 1 (2 : Fin 3)) = 4 := by rfl

/-- Permuted structure matrix `J` under `ex1EquivS2`. -/
def ex1S2J : Matrix (Σ i : Fin 2, nEx1S2 i) (Σ i : Fin 2, nEx1S2 i) ℝ :=
  ex1J.submatrix ex1EquivS2 ex1EquivS2

/-- Definitional expansion of `ex1S2J`. -/
theorem ex1S2J_def : ex1S2J = ex1J.submatrix ex1EquivS2 ex1EquivS2 := by rfl

/-- Permuted dissipation matrix `R` under `ex1EquivS2`. -/
def ex1S2R (r₁ r₂ : ℝ) : Matrix (Σ i : Fin 2, nEx1S2 i) (Σ i : Fin 2, nEx1S2 i) ℝ :=
  (ex1R r₁ r₂).submatrix ex1EquivS2 ex1EquivS2

/-- Definitional expansion of `ex1S2R`. -/
theorem ex1S2R_def (r₁ r₂ : ℝ) :
    ex1S2R r₁ r₂ = (ex1R r₁ r₂).submatrix ex1EquivS2 ex1EquivS2 := by rfl

/-- Permuted Hamiltonian `H` under `ex1EquivS2`. -/
noncomputable def ex1S2H (m₁ m₂ K₁ K K₂ : ℝ) (w : (Σ i : Fin 2, nEx1S2 i) → ℝ) : ℝ :=
  ex1H m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS2.symm)

/-- Definitional expansion of `ex1S2H`. -/
theorem ex1S2H_def (m₁ m₂ K₁ K K₂ : ℝ) (w : (Σ i : Fin 2, nEx1S2 i) → ℝ) :
    ex1S2H m₁ m₂ K₁ K K₂ w = ex1H m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS2.symm) := by rfl

/-- Permuted gradient `∇H` under `ex1EquivS2`. -/
noncomputable def ex1S2GradH (m₁ m₂ K₁ K K₂ : ℝ) (w : (Σ i : Fin 2, nEx1S2 i) → ℝ) :
    (Σ i : Fin 2, nEx1S2 i) → ℝ :=
  (ex1GradH m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS2.symm)) ∘ ex1EquivS2

/-- Definitional expansion of `ex1S2GradH`. -/
theorem ex1S2GradH_def (m₁ m₂ K₁ K K₂ : ℝ) (w : (Σ i : Fin 2, nEx1S2 i) → ℝ) :
    ex1S2GradH m₁ m₂ K₁ K K₂ w =
      (ex1GradH m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS2.symm)) ∘ ex1EquivS2 := by rfl

/-- Off-diagonal coupling block `J₁₂ = [[-1, -1, 0], [0, 1, -1]]` of Splitting 2. -/
def ex1S2J₁₂ : Matrix (Fin 2) (Fin 3) ℝ :=
  !![-1, -1, 0;
      0,  1, -1]

/-- Definitional expansion of `ex1S2J₁₂`. -/
theorem ex1S2J₁₂_def : ex1S2J₁₂ = !![-1, -1, 0; 0, 1, -1] := by rfl

/-- First subsystem dissipation matrix `R₁ = diag(r₁, r₂)` of Splitting 2. -/
def ex1S2R₁ (r₁ r₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![r₁, r₂]

/-- Definitional expansion of `ex1S2R₁`. -/
theorem ex1S2R₁_def (r₁ r₂ : ℝ) : ex1S2R₁ r₁ r₂ = diagonal ![r₁, r₂] := by rfl

/-- First subsystem Hamiltonian `H₁(w₁) = w₁ᵀ diag(1 / m₁, 1 / m₂) w₁` of Splitting 2. -/
noncomputable def ex1S2H₁ (m₁ m₂ : ℝ) (w₁ : Fin 2 → ℝ) : ℝ :=
  w₁ ⬝ᵥ diagonal ![1 / m₁, 1 / m₂] *ᵥ w₁

/-- Definitional expansion of `ex1S2H₁`. -/
theorem ex1S2H₁_def (m₁ m₂ : ℝ) (w₁ : Fin 2 → ℝ) :
    ex1S2H₁ m₁ m₂ w₁ = w₁ ⬝ᵥ diagonal ![1 / m₁, 1 / m₂] *ᵥ w₁ := by rfl

/-- Gradient `∇₁ H₁(w₁)` of `ex1S2H₁`. -/
noncomputable def ex1S2GradH₁ (m₁ m₂ : ℝ) (w₁ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (2 : ℝ) • (diagonal ![1 / m₁, 1 / m₂] *ᵥ w₁)

/-- Definitional expansion of `ex1S2GradH₁`. -/
theorem ex1S2GradH₁_def (m₁ m₂ : ℝ) (w₁ : Fin 2 → ℝ) :
    ex1S2GradH₁ m₁ m₂ w₁ = (2 : ℝ) • (diagonal ![1 / m₁, 1 / m₂] *ᵥ w₁) := by rfl

/-- Second subsystem Hamiltonian `H₂(w₂) = w₂ᵀ diag(K₁, K, K₂) w₂` of Splitting 2. -/
noncomputable def ex1S2H₂ (K₁ K K₂ : ℝ) (w₂ : Fin 3 → ℝ) : ℝ :=
  w₂ ⬝ᵥ diagonal ![K₁, K, K₂] *ᵥ w₂

/-- Definitional expansion of `ex1S2H₂`. -/
theorem ex1S2H₂_def (K₁ K K₂ : ℝ) (w₂ : Fin 3 → ℝ) :
    ex1S2H₂ K₁ K K₂ w₂ = w₂ ⬝ᵥ diagonal ![K₁, K, K₂] *ᵥ w₂ := by rfl

/-- Gradient `∇₂ H₂(w₂)` of `ex1S2H₂`. -/
noncomputable def ex1S2GradH₂ (K₁ K K₂ : ℝ) (w₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (2 : ℝ) • (diagonal ![K₁, K, K₂] *ᵥ w₂)

/-- Definitional expansion of `ex1S2GradH₂`. -/
theorem ex1S2GradH₂_def (K₁ K K₂ : ℝ) (w₂ : Fin 3 → ℝ) :
    ex1S2GradH₂ K₁ K K₂ w₂ = (2 : ℝ) • (diagonal ![K₁, K, K₂] *ᵥ w₂) := by rfl

/-- Subsystem family `J_i = 0` for Splitting 2. -/
def ex1S2JSub : ∀ i : Fin 2, Matrix (nEx1S2 i) (nEx1S2 i) ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0

/-- Subsystem family `R_i` (`R₁ = diag(r₁, r₂)`, `R₂ = 0`) for Splitting 2. -/
def ex1S2RSub (r₁ r₂ : ℝ) : ∀ i : Fin 2, Matrix (nEx1S2 i) (nEx1S2 i) ℝ
  | ⟨0, _⟩ => ex1S2R₁ r₁ r₂
  | ⟨1, _⟩ => 0

/-- Subsystem family `H_i` for Splitting 2. -/
noncomputable def ex1S2HSub (m₁ m₂ K₁ K K₂ : ℝ) : ∀ i : Fin 2, (nEx1S2 i → ℝ) → ℝ
  | ⟨0, _⟩ => ex1S2H₁ m₁ m₂
  | ⟨1, _⟩ => ex1S2H₂ K₁ K K₂

/-- Subsystem family `∇_i H_i` for Splitting 2. -/
noncomputable def ex1S2GradHSub (m₁ m₂ K₁ K K₂ : ℝ) :
    ∀ i : Fin 2, (nEx1S2 i → ℝ) → (nEx1S2 i → ℝ)
  | ⟨0, _⟩ => ex1S2GradH₁ m₁ m₂
  | ⟨1, _⟩ => ex1S2GradH₂ K₁ K K₂

/-- Hamiltonian additivity for Splitting 2: `H₁(w₁) + H₂(w₂) = H(x)`. -/
theorem ex1S2_H_add (m₁ m₂ K₁ K K₂ : ℝ) (w : (Σ i : Fin 2, nEx1S2 i) → ℝ) :
    coupledH (ex1S2HSub m₁ m₂ K₁ K K₂) w = ex1S2H m₁ m₂ K₁ K K₂ w := by
  rw [coupledH_def, Fin.sum_univ_two]
  let w₁ : Fin 2 → ℝ := fun a ↦ w (Sigma.mk 0 a)
  let w₂ : Fin 3 → ℝ := fun b ↦ w (Sigma.mk 1 b)
  change ex1S2H₁ m₁ m₂ w₁ + ex1S2H₂ K₁ K K₂ w₂ = ex1S2H m₁ m₂ K₁ K K₂ w
  rw [ex1S2H₁_def, ex1S2H₂_def, ex1S2H_def, ex1H_def, ex1Q_def]
  simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_five,
    Fin.isValue, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  have hs0 : ex1EquivS2.symm (0 : Fin 5) = Sigma.mk 0 (0 : Fin 2) := by decide
  have hs1 : ex1EquivS2.symm (1 : Fin 5) = Sigma.mk 1 (0 : Fin 3) := by decide
  have hs2 : ex1EquivS2.symm (2 : Fin 5) = Sigma.mk 1 (1 : Fin 3) := by decide
  have hs3 : ex1EquivS2.symm (3 : Fin 5) = Sigma.mk 0 (1 : Fin 2) := by decide
  have hs4 : ex1EquivS2.symm (4 : Fin 5) = Sigma.mk 1 (2 : Fin 3) := by decide
  rw [hs0, hs1, hs2, hs3, hs4]
  dsimp only [w₁, w₂]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

private lemma ex1S2J_blocks :
    ex1S2J.submatrix (Sigma.mk 0) (Sigma.mk 0) = 0 ∧
      ex1S2J.submatrix (Sigma.mk 1) (Sigma.mk 1) = 0 ∧
      ex1S2J.submatrix (Sigma.mk 0) (Sigma.mk 1) = ex1S2J₁₂ ∧
      ex1S2J.submatrix (Sigma.mk 1) (Sigma.mk 0) = -ex1S2J₁₂ᵀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a b; rw [ex1S2J_def, ex1J_def]
    fin_cases a <;> fin_cases b <;> rfl
  · ext a b; rw [ex1S2J_def, ex1J_def]
    fin_cases a <;> fin_cases b <;> rfl
  · ext a b; rw [ex1S2J_def, ex1S2J₁₂_def, ex1J_def]
    fin_cases a <;> fin_cases b <;> rfl
  · have hneg : (-ex1S2J₁₂ᵀ) = !![1, 0; 1, -1; 0, 1] := by
      ext a b; rw [ex1S2J₁₂_def]; fin_cases a <;> fin_cases b <;> simp
    rw [hneg]
    ext a b; rw [ex1S2J_def, ex1J_def]
    fin_cases a <;> fin_cases b <;> rfl

private lemma ex1S2R_blocks (r₁ r₂ : ℝ) :
    (ex1S2R r₁ r₂).submatrix (Sigma.mk 0) (Sigma.mk 0) = ex1S2R₁ r₁ r₂ ∧
      (ex1S2R r₁ r₂).submatrix (Sigma.mk 1) (Sigma.mk 1) = 0 ∧
      offDiagBlocks (ex1S2R r₁ r₂) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b; rw [ex1S2R_def, ex1S2R₁_def, ex1R_def]
    fin_cases a <;> fin_cases b <;> rfl
  · ext a b; rw [ex1S2R_def, ex1R_def]
    fin_cases a <;> fin_cases b <;> rfl
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [offDiagBlocks_def, diagBlocks_def]
    fin_cases i <;> fin_cases j <;> dsimp only
    · simp [Matrix.blockDiagonal'_apply]
    · rw [Matrix.sub_apply, Matrix.blockDiagonal'_apply]
      rw [dite_eq_right_iff.mpr fun h ↦ by simp at h]
      rw [sub_zero, Matrix.zero_apply, ex1S2R_def, ex1R_def]
      fin_cases a <;> fin_cases b <;> rfl
    · rw [Matrix.sub_apply, Matrix.blockDiagonal'_apply]
      rw [dite_eq_right_iff.mpr fun h ↦ by simp at h]
      rw [sub_zero, Matrix.zero_apply, ex1S2R_def, ex1R_def]
      fin_cases a <;> fin_cases b <;> rfl
    · simp [Matrix.blockDiagonal'_apply]

private lemma ex1S2GradHSub_slice (m₁ m₂ K₁ K K₂ : ℝ)
    (w : (Σ i : Fin 2, nEx1S2 i) → ℝ) (i : Fin 2) :
    ex1S2GradHSub m₁ m₂ K₁ K K₂ i (sigmaSlice w i) =
      sigmaSlice (ex1S2GradH m₁ m₂ K₁ K K₂ w) i := by
  fin_cases i
  · ext a
    let w₁ : Fin 2 → ℝ := fun k ↦ w (Sigma.mk 0 k)
    change ex1S2GradH₁ m₁ m₂ w₁ a = sigmaSlice (ex1S2GradH m₁ m₂ K₁ K K₂ w) 0 a
    rw [ex1S2GradH₁_def, ex1S2GradH_def, ex1GradH_def, ex1Q_def]
    simp only [sigmaSlice_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_diagonal, Equiv.symm_apply_apply]
    fin_cases a <;>
      simp [w₁, ex1EquivS2_zero_zero, ex1EquivS2_zero_one, mulVec_diagonal]
  · ext b
    let w₂ : Fin 3 → ℝ := fun k ↦ w (Sigma.mk 1 k)
    change ex1S2GradH₂ K₁ K K₂ w₂ b = sigmaSlice (ex1S2GradH m₁ m₂ K₁ K K₂ w) 1 b
    rw [ex1S2GradH₂_def, ex1S2GradH_def, ex1GradH_def, ex1Q_def]
    simp only [sigmaSlice_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_diagonal, Equiv.symm_apply_apply]
    fin_cases b <;>
      simp [w₂, ex1EquivS2_one_zero, ex1EquivS2_one_one, ex1EquivS2_one_two, mulVec_diagonal]

/-- Both subsystems of Splitting 2 (`J₁ = 0₂`, `J₂ = 0₃`, `R₁ = diag(r₁, r₂)`, `R₂ = 0₃`) are
special pHODE systems on `Set.univ`. -/
theorem ex1S2_subsystems_isSpecialPHSystem {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (m₁ m₂ K₁ K K₂ : ℝ) :
    ∀ i : Fin 2, IsSpecialPHSystem Set.univ (fun _ ↦ 1) (fun _ ↦ ex1S2JSub i)
      (fun _ ↦ ex1S2RSub r₁ r₂ i) (ex1S2HSub m₁ m₂ K₁ K K₂ i)
      (ex1S2GradHSub m₁ m₂ K₁ K K₂ i) (ex1S2GradHSub m₁ m₂ K₁ K K₂ i) := by
  have hPerm := perm_isSpecialPHSystem ex1EquivS2 hr₁ hr₂ m₁ m₂ K₁ K K₂
  have hH : (fun w ↦ ex1H m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS2.symm)) =
      coupledH (ex1S2HSub m₁ m₂ K₁ K K₂) := by
    ext w; exact (ex1S2_H_add m₁ m₂ K₁ K K₂ w).symm
  have hGrad : (fun w ↦ (ex1GradH m₁ m₂ K₁ K K₂ (w ∘ ex1EquivS2.symm)) ∘ ex1EquivS2) =
      coupledGradH (ex1S2GradHSub m₁ m₂ K₁ K K₂) := by
    ext w ⟨i, a⟩
    rw [coupledGradH_def, sigmaConcat_apply]
    exact (congrFun (ex1S2GradHSub_slice m₁ m₂ K₁ K K₂ w i) a).symm
  have hDom : coupledDomain (fun i : Fin 2 ↦ (Set.univ : Set (nEx1S2 i → ℝ))) = Set.univ := by
    ext w; simp [mem_coupledDomain_iff]
  rw [← hDom, hH, hGrad] at hPerm
  refine decoupled_subsystem_isSpecialPHSystem hPerm (fun _ ↦ ⟨0, Set.mem_univ 0⟩)
    (fun _ _ ↦ one_eq_blockDiagonal') (fun i _ _ ↦ ?_) (fun i _ _ ↦ ?_) (fun j w _ ↦ ?_)
  · fin_cases i
    · exact ex1S2J_blocks.1.symm
    · exact ex1S2J_blocks.2.1.symm
  · fin_cases i
    · exact (ex1S2R_blocks r₁ r₂).1.symm
    · exact (ex1S2R_blocks r₁ r₂).2.1.symm
  · rw [coupledGradH_def, sigmaSlice_sigmaConcat]

/-- Splitting 2 first port matrix `B₁ = [[1, 0], [0, -1]]`. -/
def ex1S2B₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0;
     0, -1]

/-- Definitional expansion of `ex1S2B₁`. -/
theorem ex1S2B₁_def : ex1S2B₁ = !![1, 0; 0, -1] := by rfl

/-- Literal paper formula (`arXiv_preprint.tex:755–758`) for `B₂`: `[[-1, 1], [0, 1], [1, 0]]`. -/
def ex1S2B₂Lit : Matrix (Fin 3) (Fin 2) ℝ :=
  !![-1, 1;
      0, 1;
      1, 0]

/-- Definitional expansion of `ex1S2B₂Lit`. -/
theorem ex1S2B₂Lit_def : ex1S2B₂Lit = !![-1, 1; 0, 1; 1, 0] := by rfl

/-- Repaired second port matrix `B₂ = [[0, 1], [-1, 1], [1, 0]]` for Splitting 2. -/
def ex1S2B₂Rep : Matrix (Fin 3) (Fin 2) ℝ :=
  !![ 0, 1;
     -1, 1;
      1, 0]

/-- Definitional expansion of `ex1S2B₂Rep`. -/
theorem ex1S2B₂Rep_def : ex1S2B₂Rep = !![0, 1; -1, 1; 1, 0] := by rfl

/-- Repaired port matrix family `B_i` for Splitting 2. -/
def ex1S2B : ∀ i : Fin 2, Matrix (nEx1S2 i) (Fin 2) ℝ
  | ⟨0, _⟩ => ex1S2B₁
  | ⟨1, _⟩ => ex1S2B₂Rep

/-- Splitting 2 coupling block `C₁₂ = [[0, 1], [-1, 0]]`. -/
def ex1S2C₁₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ 0, 1;
     -1, 0]

/-- Definitional expansion of `ex1S2C₁₂`. -/
theorem ex1S2C₁₂_def : ex1S2C₁₂ = !![0, 1; -1, 0] := by rfl

/-- Skew-symmetric coupling matrix `C = [[0, C₁₂], [-C₁₂ᵀ, 0]]` on `Σ _ : Fin 2, Fin 2` for
Splitting 2. -/
def ex1S2CHat : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = 0 ∧ q.1 = 1 then ex1S2C₁₂ p.2 q.2
    else if p.1 = 1 ∧ q.1 = 0 then -(ex1S2C₁₂ᵀ) p.2 q.2
    else 0

/-- Definitional expansion of `ex1S2CHat`. -/
theorem ex1S2CHat_def :
    ex1S2CHat = Matrix.of fun p q ↦
      if p.1 = 0 ∧ q.1 = 1 then ex1S2C₁₂ p.2 q.2
      else if p.1 = 1 ∧ q.1 = 0 then -(ex1S2C₁₂ᵀ) p.2 q.2
      else 0 := by rfl

/-- Literal `B₂` erratum (`arXiv_preprint.tex:755–758`): the matrix `ex1S2B₂Lit` satisfies
`B₁ * C₁₂ * B₂Litᵀ ≠ -J₁₂` (failing at the `(1, 0)` and `(1, 1)` entries). -/
theorem ex1S2_B₂_erratum : ex1S2B₁ * ex1S2C₁₂ * ex1S2B₂Litᵀ ≠ -ex1S2J₁₂ := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M 1 0) h
  rw [ex1S2B₁_def, ex1S2C₁₂_def, ex1S2B₂Lit_def, ex1S2J₁₂_def] at h10
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h10
  norm_num at h10

/-- Repaired Splitting 2 off-diagonal factorization `B₁ * C₁₂ * B₂Repᵀ = -J₁₂`. -/
theorem ex1S2_B₂_repaired_eq : ex1S2B₁ * ex1S2C₁₂ * ex1S2B₂Repᵀ = -ex1S2J₁₂ := by
  rw [ex1S2B₁_def, ex1S2C₁₂_def, ex1S2B₂Rep_def, ex1S2J₁₂_def]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Skew-symmetry of the Splitting 2 coupling matrix `ex1S2CHat`. -/
theorem ex1S2_coupling_skewSymm : ex1S2CHatᵀ = -ex1S2CHat ∧ symPart ex1S2CHat = 0 := by
  refine decouple_case3_skewSymm_remark ex1S2CHat (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [ex1S2CHat_def]
  · ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp_all [ex1S2CHat_def, ex1S2C₁₂_def, Function.swap]

/-- Trajectory equivalence for Splitting 2 (`(1, 4)` and `(2, 3, 5)` partition with repaired
`B₂`): a trajectory solves the monolithic 5-state pHODE on a time set `I` if and only if its
permuted `(2, 3)` slices solve the Case 3 decoupled subsystems. -/
theorem ex1S2_trajectory_iff {I : Set ℝ}
    {r₁ r₂ m₁ m₂ K₁ K K₂ : ℝ} {x : ℝ → Fin 5 → ℝ} {u y : ℝ → Fin 0 → ℝ} :
    IsSpecialPHTrajectoryOn I Set.univ (fun _ ↦ 1) (fun _ ↦ ex1J) (fun _ ↦ ex1R r₁ r₂)
        (0 : (Fin 5 → ℝ) → Matrix (Fin 5) (Fin 0) ℝ) (ex1GradH m₁ m₂ K₁ K K₂) x u y ↔
      ∃ (uHat yHat : ℝ → (Σ _ : Fin 2, Fin 2) → ℝ) (yBar : ℝ → Fin 2 → Fin 0 → ℝ),
        IsDecoupledTrajectoryOn I (fun _ ↦ Set.univ) (fun _ _ ↦ 1)
          (fun i _ ↦ ex1S2JSub i) (fun i _ ↦ ex1S2RSub r₁ r₂ i)
          (fun i _ ↦ ex1S2B i) (fun _ _ ↦ 0)
          ex1S2CHat (ex1S2GradHSub m₁ m₂ K₁ K K₂)
          (fun i t ↦ sigmaSlice (x t ∘ ex1EquivS2) i) uHat yHat u yBar y := by
  have hDom : coupledDomain (fun i : Fin 2 ↦ (Set.univ : Set (nEx1S2 i → ℝ))) = Set.univ := by
    ext w; simp [mem_coupledDomain_iff]
  rw [perm_trajectory_iff ex1EquivS2, ← hDom]
  refine decouple_case3_trajectory_iff (fun i _ ↦ ex1S2B i)
    (fun _ _ ↦ one_eq_blockDiagonal')
    (fun i _ _ ↦ by fin_cases i <;> [exact ex1S2J_blocks.1.symm; exact ex1S2J_blocks.2.1.symm])
    (fun i _ _ ↦ by
      fin_cases i
      · exact (ex1S2R_blocks r₁ r₂).1.symm
      · exact (ex1S2R_blocks r₁ r₂).2.1.symm)
    (fun i _ _ ↦ by ext a b; exact Fin.elim0 b)
    (fun i w _ ↦ ex1S2GradHSub_slice m₁ m₂ K₁ K K₂ w i)
    (fun i ↦ by ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [ex1S2CHat_def])
    (fun w _ i j hij ↦ ?_)
  change (ex1S2J - ex1S2R r₁ r₂).submatrix (Sigma.mk i) (Sigma.mk j) = _
  have hRoff : (ex1S2R r₁ r₂).submatrix (Sigma.mk i) (Sigma.mk j) = 0 := by
    have h0 := congrArg (fun M : Matrix (Σ k, nEx1S2 k) (Σ k, nEx1S2 k) ℝ ↦
      M.submatrix (Sigma.mk i) (Sigma.mk j)) (ex1S2R_blocks r₁ r₂).2.2
    rw [offDiagBlocks_submatrix_ne _ hij] at h0
    ext a b
    exact congrArg (fun M : Matrix (nEx1S2 i) (nEx1S2 j) ℝ ↦ M a b) h0
  simp only [Matrix.submatrix_sub, Pi.sub_apply, hRoff, sub_zero]
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact absurd rfl hij
  · change ex1S2J.submatrix (Sigma.mk 0) (Sigma.mk 1) =
      -(ex1S2B₁ * ex1S2CHat.submatrix (Sigma.mk 0) (Sigma.mk 1) * ex1S2B₂Repᵀ)
    rw [ex1S2J_blocks.2.2.1]
    have hC01 : ex1S2CHat.submatrix (Sigma.mk (0 : Fin 2)) (Sigma.mk (1 : Fin 2)) = ex1S2C₁₂ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [ex1S2CHat_def]
    rw [hC01, ex1S2_B₂_repaired_eq, neg_neg]
  · change ex1S2J.submatrix (Sigma.mk 1) (Sigma.mk 0) =
      -(ex1S2B₂Rep * ex1S2CHat.submatrix (Sigma.mk 1) (Sigma.mk 0) * ex1S2B₁ᵀ)
    rw [ex1S2J_blocks.2.2.2]
    have hC10 : ex1S2CHat.submatrix (Sigma.mk (1 : Fin 2)) (Sigma.mk (0 : Fin 2)) =
        -ex1S2C₁₂ᵀ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [ex1S2CHat_def]
    have hT := congrArg Matrix.transpose ex1S2_B₂_repaired_eq
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_neg, ← Matrix.mul_assoc] at hT
    rw [hC10]
    ext a b
    have hab := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M a b) hT
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_neg] at hab ⊢
    exact hab.symm
  · exact absurd rfl hij

end Splitting2

end Papers.arxiv_2511_20150
