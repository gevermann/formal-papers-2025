module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kružík, David Horák, "Accelerating
   MPGP-type Methods Through Preconditioning", arXiv:2507.00617,
   https://arxiv.org/abs/2507.00617v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00617.Convergence
public import Papers.arxiv_2507_00617.PreconditioningInFace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trajectory Invariants and Optimal-Face Convergence for Preconditioning in Face

Instantiation of preconditioned MPRGP and MPPCG trajectory invariants for exact and approximate
preconditioning in face together with single-iteration unconstrained PCG and constrained
optimal-face convergence (`arXiv:2507.00617`, Section 7) under standard Lean axioms:

1. **Trajectory invariants for preconditioning in face**: `precondInFace_mprgpRun_invariant`,
   `precondInFace_mppcgRun_invariant`, `approxPrecondInFace_mprgpRun_invariant`, and
   `approxPrecondInFace_mppcgRun_invariant` establishing `MprgpInvariant A b l u` along multi-step
   runs for any positive semidefinite Hessian `A` and positive definite preconditioner `Mbar`.
2. **Unconstrained single-iteration PCG convergence (Section 7)**:
   `precondCgStep_inv_converges_one` showing that one preconditioned CG step with `M⁻¹ = A⁻¹`
   reaches the exact unconstrained minimizer `A⁻¹ *ᵥ b` and annihilates `qpGrad A b x₁`.
3. **Single-iteration optimal-face convergence (Section 7)**:
   `precondInFace_mprgpRun_one_optimal_face` and `precondInFace_mppcgRun_one_optimal_face`
   proving that when `x₀` lies on the same active face as a box-QP minimizer `xStar`, agrees with
   `xStar` on active coordinates, and satisfies the CG-branch gradient-splitting condition, one
   iteration with exact face preconditioner `precondInFace l u x A` reaches `xStar`, annihilates
   `projGrad`, and achieves global box-QP optimality `IsMinOn (qpCost A b) (boxSet l u) x₁`.
4. **Non-degenerate non-vacuity witness**: `exists_fin2_optimalFace_precondInFace_witness`
   exhibiting a non-diagonal positive definite `2 × 2` system with nonempty active and free sets
   and `x₀ ≠ xStar` where both `precondMprgpRun` and `precondMppcgRun` reach `xStar` in one step.

## Main declarations

- `Papers.arxiv_2507_00617.precondInFace_mprgpRun_invariant`,
  `Papers.arxiv_2507_00617.precondInFace_mppcgRun_invariant`,
  `Papers.arxiv_2507_00617.approxPrecondInFace_mprgpRun_invariant`,
  `Papers.arxiv_2507_00617.approxPrecondInFace_mppcgRun_invariant`.
- `Papers.arxiv_2507_00617.precondCgStep_inv_converges_one`.
- `Papers.arxiv_2507_00617.precondInFace_mprgpRun_one_optimal_face`,
  `Papers.arxiv_2507_00617.precondInFace_mppcgRun_one_optimal_face`.
- `Papers.arxiv_2507_00617.exists_fin2_optimalFace_precondInFace_witness`.

## Source correspondence

- `main.tex` (`arXiv:2507.00617`, Section 7):
  - Trajectory invariants under exact and approximate preconditioning in face:
    `precondInFace_mprgpRun_invariant`, `precondInFace_mppcgRun_invariant`,
    `approxPrecondInFace_mprgpRun_invariant`, `approxPrecondInFace_mppcgRun_invariant`.
  - Unconstrained single-step PCG convergence (`main.tex:653`):
    `precondCgStep_inv_converges_one`.
  - Single-iteration convergence on the optimal face (`main.tex:655`):
    `precondInFace_mprgpRun_one_optimal_face`, `precondInFace_mppcgRun_one_optimal_face`.
-/

public section

namespace Papers.arxiv_2507_00617

open Matrix Set

section PrecondInFaceInvariants

private lemma freeGrad_idem {ι : Type*} (l u x g : ι → ℝ) :
    freeGrad l u x (freeGrad l u x g) = freeGrad l u x g := by
  ext i
  simp only [freeGrad_apply]
  split_ifs <;> rfl

private lemma approxPrecondInFace_freeGrad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l u x : ι → ℝ) (Mbar : Matrix ι ι ℝ) (g : ι → ℝ) :
    approxPrecondInFace l u x Mbar (freeGrad l u x g) = approxPrecondInFace l u x Mbar g := by
  simp only [approxPrecondInFace_def, freeGrad_idem]

/-- Multi-step trajectory invariant along `precondMprgpRun` instantiated with exact
preconditioning in face `precondInFace l u x Mbar` (`arXiv:2507.00617`, Sections 4 and 7). -/
theorem precondInFace_mprgpRun_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Mbar : Matrix ι ι ℝ} (hA : A.PosSemidef) (hM : Mbar.PosDef) (b : ι → ℝ)
    {l u x₀ : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (hx₀ : x₀ ∈ boxSet l u) (Γ αbar : ℝ) (k : ℕ) :
    MprgpInvariant A b l u
      (precondMprgpRun A (fun x v ↦ precondInFace l u x Mbar v) b l u x₀ Γ αbar k) :=
  precondMprgpRun_invariant hA (fun x v ↦ precondInFace l u x Mbar v) b hlu hx₀
    (fun x g ↦ dotProduct_precondInFace_nonneg hM l u x g) Γ αbar k

/-- Multi-step trajectory invariant along `precondMppcgRun` instantiated with exact
preconditioning in face `precondInFace l u x Mbar` (`arXiv:2507.00617`, Sections 4 and 7). -/
theorem precondInFace_mppcgRun_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Mbar : Matrix ι ι ℝ} (hA : A.PosSemidef) (hM : Mbar.PosDef) (b : ι → ℝ)
    {l u x₀ : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (hx₀ : x₀ ∈ boxSet l u) (Γ : ℝ) (k : ℕ) :
    MprgpInvariant A b l u
      (precondMppcgRun A (fun x v ↦ precondInFace l u x Mbar v) b l u x₀ Γ k) :=
  precondMppcgRun_invariant hA (fun x v ↦ precondInFace l u x Mbar v) b hlu hx₀
    (fun x g ↦ dotProduct_precondInFace_nonneg hM l u x g) Γ k

/-- Multi-step trajectory invariant along `precondMprgpRun` instantiated with approximate
preconditioning in face `approxPrecondInFace l u x Mbar` (`arXiv:2507.00617`, Sections 5 and 7).
-/
theorem approxPrecondInFace_mprgpRun_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Mbar : Matrix ι ι ℝ} (hA : A.PosSemidef) (hM : Mbar.PosDef) (b : ι → ℝ)
    {l u x₀ : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (hx₀ : x₀ ∈ boxSet l u) (Γ αbar : ℝ) (k : ℕ) :
    MprgpInvariant A b l u
      (precondMprgpRun A (fun x v ↦ approxPrecondInFace l u x Mbar v) b l u x₀ Γ αbar k) :=
  precondMprgpRun_invariant hA (fun x v ↦ approxPrecondInFace l u x Mbar v) b hlu hx₀
    (fun x g ↦ (approxPrecondInFace_freeGrad l u x Mbar g).symm ▸
      dotProduct_approxPrecondInFace_nonneg hM l u x g) Γ αbar k

/-- Multi-step trajectory invariant along `precondMppcgRun` instantiated with approximate
preconditioning in face `approxPrecondInFace l u x Mbar` (`arXiv:2507.00617`, Sections 5 and 7).
-/
theorem approxPrecondInFace_mppcgRun_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Mbar : Matrix ι ι ℝ} (hA : A.PosSemidef) (hM : Mbar.PosDef) (b : ι → ℝ)
    {l u x₀ : ι → ℝ} (hlu : ∀ i, l i ≤ u i) (hx₀ : x₀ ∈ boxSet l u) (Γ : ℝ) (k : ℕ) :
    MprgpInvariant A b l u
      (precondMppcgRun A (fun x v ↦ approxPrecondInFace l u x Mbar v) b l u x₀ Γ k) :=
  precondMppcgRun_invariant hA (fun x v ↦ approxPrecondInFace l u x Mbar v) b hlu hx₀
    (fun x g ↦ (approxPrecondInFace_freeGrad l u x Mbar g).symm ▸
      dotProduct_approxPrecondInFace_nonneg hM l u x g) Γ k

end PrecondInFaceInvariants

section OptimalFaceConvergence

/-- Unconstrained single-iteration PCG convergence (`arXiv:2507.00617`, Section 7): when
preconditioning with `A⁻¹` for a positive definite matrix `A`, one preconditioned CG step
recovers the exact solution `A⁻¹ *ᵥ b` and annihilates the quadratic gradient. -/
theorem precondCgStep_inv_converges_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b l u x₀ : ι → ℝ) :
    let g₀ := qpGrad A b x₀
    let z₀ := A⁻¹ *ᵥ g₀
    let s : MprgpIterate ι := { x := x₀, g := g₀, z := z₀, p := z₀ }
    let x₁ := (precondMprgpCgStep A (fun _ v ↦ A⁻¹ *ᵥ v) l u s).x
    x₁ = A⁻¹ *ᵥ b ∧ A *ᵥ x₁ = b ∧ qpGrad A b x₁ = 0 := by
  dsimp only
  set g₀ := qpGrad A b x₀
  set z₀ := A⁻¹ *ᵥ g₀
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hx₁ :
      (precondMprgpCgStep A (fun _ v ↦ A⁻¹ *ᵥ v) l u
        { x := x₀, g := g₀, z := z₀, p := z₀ }).x = A⁻¹ *ᵥ b := by
    rw [precondMprgpCgStep_def]
    dsimp only
    by_cases hg₀ : g₀ = 0
    · have hz₀ : z₀ = 0 := by simp [z₀, hg₀]
      have hAx₀ : A *ᵥ x₀ = b := sub_eq_zero.mp hg₀
      rw [hz₀, precondCgStepLen_zero_dir, zero_smul, sub_zero, ← hAx₀,
        Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
    · have hAz₀ : A *ᵥ z₀ = g₀ := by
        simp only [z₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
      have hz₀ : z₀ ≠ 0 := fun hz ↦ hg₀ (by rw [← hAz₀, hz, Matrix.mulVec_zero])
      have hq_pos : 0 < z₀ ⬝ᵥ (A *ᵥ z₀) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hz₀
      have hdot : g₀ ⬝ᵥ z₀ = z₀ ⬝ᵥ (A *ᵥ z₀) := by
        rw [hAz₀, dotProduct_comm]
      have hlen1 : precondCgStepLen A g₀ z₀ z₀ = 1 := by
        rw [precondCgStepLen_of_ne_zero hq_pos.ne', hdot, div_self hq_pos.ne']
      rw [hlen1, one_smul]
      simp only [z₀, g₀, qpGrad_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec, sub_sub_cancel]
  have hAx₁ :
      A *ᵥ (precondMprgpCgStep A (fun _ v ↦ A⁻¹ *ᵥ v) l u
        { x := x₀, g := g₀, z := z₀, p := z₀ }).x = b := by
    rw [hx₁, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  refine ⟨hx₁, hAx₁, ?_⟩
  rw [qpGrad_def, hAx₁, sub_self]

/-- Single-iteration optimal-face convergence of `precondMprgpRun` with exact preconditioning
in face `precondInFace l u x A` (`arXiv:2507.00617`, Section 7): when `x₀` shares the active set
of a box-QP minimizer `xStar`, agrees with `xStar` on active coordinates, and satisfies the
CG-branch gradient-splitting bound, one iteration reaches `xStar` and achieves global box-QP
optimality. -/
theorem precondInFace_mprgpRun_one_optimal_face {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b l u x₀ xStar : ι → ℝ) (Γ αbar : ℝ)
    (hlu : ∀ i, l i < u i) (hx₀ : x₀ ∈ boxSet l u) (hxStar : xStar ∈ boxSet l u)
    (hmin : IsMinOn (qpCost A b) (boxSet l u) xStar)
    (hact : activeSet l u x₀ = activeSet l u xStar)
    (hval : ∀ i ∈ activeSet l u x₀, x₀ i = xStar i)
    (hprop : choppedGrad l u x₀ (qpGrad A b x₀) ⬝ᵥ choppedGrad l u x₀ (qpGrad A b x₀) ≤
      Γ ^ 2 * (freeGrad l u x₀ (qpGrad A b x₀) ⬝ᵥ freeGrad l u x₀ (qpGrad A b x₀))) :
    let x₁ := (precondMprgpRun A (fun x v ↦ precondInFace l u x A v) b l u x₀ Γ αbar 1).x
    x₁ = xStar ∧ projGrad l u x₁ (qpGrad A b x₁) = 0 ∧ IsMinOn (qpCost A b) (boxSet l u) x₁ := by
  dsimp only
  have hz_eq : precondInFace l u x₀ A (freeGrad l u x₀ (qpGrad A b x₀)) = x₀ - xStar :=
    precondInFace_eq_sub_of_same_activeSet hA hx₀ hxStar hmin hact hval
  have hx₁_mem : x₀ - precondInFace l u x₀ A (freeGrad l u x₀ (qpGrad A b x₀)) ∈ boxSet l u := by
    rw [hz_eq, sub_sub_cancel]
    exact hxStar
  have hone := precondMprgpRun_one_eq_sub hA (fun x v ↦ precondInFace l u x A v) b l u x₀ Γ αbar
    hx₀ hprop (fun _ hi ↦ precondInFace_eq_zero_of_mem_activeSet A _ hi)
    (fun _ hi ↦ mulVec_precondInFace_eq_freeGrad hA (qpGrad A b x₀) hi) hx₁_mem
  have hx₁_eq :
      (precondMprgpRun A (fun x v ↦ precondInFace l u x A v) b l u x₀ Γ αbar 1).x = xStar := by
    rw [hone.1, hz_eq, sub_sub_cancel]
  rw [hx₁_eq]
  exact ⟨rfl, (projGrad_eq_zero_iff_isMinOn hA.posSemidef b hlu hxStar).mpr hmin, hmin⟩

/-- Single-iteration optimal-face convergence of `precondMppcgRun` with exact preconditioning
in face `precondInFace l u x A` (`arXiv:2507.00617`, Section 7): when `x₀` shares the active set
of a box-QP minimizer `xStar`, agrees with `xStar` on active coordinates, and satisfies the
CG-branch gradient-splitting bound, one iteration reaches `xStar` and achieves global box-QP
optimality. -/
theorem precondInFace_mppcgRun_one_optimal_face {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (b l u x₀ xStar : ι → ℝ) (Γ : ℝ)
    (hlu : ∀ i, l i < u i) (hx₀ : x₀ ∈ boxSet l u) (hxStar : xStar ∈ boxSet l u)
    (hmin : IsMinOn (qpCost A b) (boxSet l u) xStar)
    (hact : activeSet l u x₀ = activeSet l u xStar)
    (hval : ∀ i ∈ activeSet l u x₀, x₀ i = xStar i)
    (hprop : choppedGrad l u x₀ (qpGrad A b x₀) ⬝ᵥ choppedGrad l u x₀ (qpGrad A b x₀) ≤
      Γ ^ 2 * (freeGrad l u x₀ (qpGrad A b x₀) ⬝ᵥ freeGrad l u x₀ (qpGrad A b x₀))) :
    let x₁ := (precondMppcgRun A (fun x v ↦ precondInFace l u x A v) b l u x₀ Γ 1).x
    x₁ = xStar ∧ projGrad l u x₁ (qpGrad A b x₁) = 0 ∧ IsMinOn (qpCost A b) (boxSet l u) x₁ := by
  dsimp only
  have hz_eq : precondInFace l u x₀ A (freeGrad l u x₀ (qpGrad A b x₀)) = x₀ - xStar :=
    precondInFace_eq_sub_of_same_activeSet hA hx₀ hxStar hmin hact hval
  have hx₁_mem : x₀ - precondInFace l u x₀ A (freeGrad l u x₀ (qpGrad A b x₀)) ∈ boxSet l u := by
    rw [hz_eq, sub_sub_cancel]
    exact hxStar
  have hone := precondMppcgRun_one_eq_sub hA (fun x v ↦ precondInFace l u x A v) b l u x₀ Γ
    hx₀ hprop (fun _ hi ↦ precondInFace_eq_zero_of_mem_activeSet A _ hi)
    (fun _ hi ↦ mulVec_precondInFace_eq_freeGrad hA (qpGrad A b x₀) hi) hx₁_mem
  have hx₁_eq :
      (precondMppcgRun A (fun x v ↦ precondInFace l u x A v) b l u x₀ Γ 1).x = xStar := by
    rw [hone.1, hz_eq, sub_sub_cancel]
  rw [hx₁_eq]
  exact ⟨rfl, (projGrad_eq_zero_iff_isMinOn hA.posSemidef b hlu hxStar).mpr hmin, hmin⟩

end OptimalFaceConvergence

section NonVacuityWitness

private lemma fin2_tridiag_posDef :
    (Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    rcases hne with h0 | h1
    · nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1), mul_self_pos.mpr h0]
    · nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), mul_self_pos.mpr h1]

/-- Concrete non-degenerate witness on `Fin 2` exercising
`precondInFace_mprgpRun_one_optimal_face` and `precondInFace_mppcgRun_one_optimal_face` with a
non-diagonal positive definite Hessian, nonempty active set `{0}`, nonempty free set `{1}`, and
distinct initial and optimal points `x₀ = (0, 1/2) ≠ (0, 1) = xStar`. -/
theorem exists_fin2_optimalFace_precondInFace_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b l u x₀ xStar : Fin 2 → ℝ) (Γ αbar : ℝ),
      A.PosDef ∧ (∀ i, l i < u i) ∧ x₀ ∈ boxSet l u ∧ xStar ∈ boxSet l u ∧
      x₀ ≠ xStar ∧ activeSet l u x₀ = activeSet l u xStar ∧
      (activeSet l u x₀).Nonempty ∧ (freeSet l u x₀).Nonempty ∧
      IsMinOn (qpCost A b) (boxSet l u) xStar ∧
      (precondMprgpRun A (fun x v ↦ precondInFace l u x A v) b l u x₀ Γ αbar 1).x = xStar ∧
      (precondMppcgRun A (fun x v ↦ precondInFace l u x A v) b l u x₀ Γ 1).x = xStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
  let b : Fin 2 → ℝ := ![-3, 2]
  let l : Fin 2 → ℝ := ![0, 0]
  let u : Fin 2 → ℝ := ![2, 2]
  let x₀ : Fin 2 → ℝ := ![0, 1 / 2]
  let xStar : Fin 2 → ℝ := ![0, 1]
  have hA : A.PosDef := fin2_tridiag_posDef
  have hlu : ∀ i, l i < u i := by
    intro i; fin_cases i <;> norm_num [l, u]
  have hx₀ : x₀ ∈ boxSet l u := by
    rw [mem_boxSet_iff]; intro i; fin_cases i <;> norm_num [l, u, x₀]
  have hxStar : xStar ∈ boxSet l u := by
    rw [mem_boxSet_iff]; intro i; fin_cases i <;> norm_num [l, u, xStar]
  have hne : x₀ ≠ xStar := by
    intro h; have := congr_fun h 1; norm_num [x₀, xStar] at this
  have hact : activeSet l u x₀ = activeSet l u xStar := by
    ext i; fin_cases i <;> simp only [mem_activeSet_iff, l, u, x₀, xStar] <;> norm_num
  have hval : ∀ i ∈ activeSet l u x₀, x₀ i = xStar i := by
    intro i hi
    fin_cases i
    · norm_num [x₀, xStar]
    · simp only [mem_activeSet_iff, l, u, x₀] at hi
      norm_num at hi
  have hpgStar : projGrad l u xStar (qpGrad A b xStar) = 0 := by
    ext i
    fin_cases i <;>
      simp [projGrad_apply, freeGrad_apply, choppedGrad_apply, qpGrad_apply, A, b, l, u,
        xStar, mulVec, dotProduct, Fin.sum_univ_two]
  have hmin : IsMinOn (qpCost A b) (boxSet l u) xStar :=
    (projGrad_eq_zero_iff_isMinOn hA.posSemidef b hlu hxStar).mp hpgStar
  have hgc₀ : choppedGrad l u x₀ (qpGrad A b x₀) = 0 := by
    ext i
    fin_cases i
    · simp [choppedGrad_apply, qpGrad_apply, A, b, l, u, x₀, mulVec, dotProduct,
        Fin.sum_univ_two]
      norm_num
    · simp [choppedGrad_apply, qpGrad_apply, A, b, l, u, x₀]
  have hprop :
      choppedGrad l u x₀ (qpGrad A b x₀) ⬝ᵥ choppedGrad l u x₀ (qpGrad A b x₀) ≤
        (1 : ℝ) ^ 2 *
          (freeGrad l u x₀ (qpGrad A b x₀) ⬝ᵥ freeGrad l u x₀ (qpGrad A b x₀)) := by
    rw [hgc₀]
    simp only [dotProduct, Fin.sum_univ_two, Pi.zero_apply, mul_zero, add_zero]
    nlinarith [sq_nonneg (freeGrad l u x₀ (qpGrad A b x₀) 0),
      sq_nonneg (freeGrad l u x₀ (qpGrad A b x₀) 1)]
  have hmprgp :=
    (precondInFace_mprgpRun_one_optimal_face hA b l u x₀ xStar 1 (1 / 4)
      hlu hx₀ hxStar hmin hact hval hprop).1
  have hmppcg :=
    (precondInFace_mppcgRun_one_optimal_face hA b l u x₀ xStar 1
      hlu hx₀ hxStar hmin hact hval hprop).1
  refine ⟨A, b, l, u, x₀, xStar, 1, 1 / 4, hA, hlu, hx₀, hxStar, hne, hact, ?_, ?_,
    hmin, hmprgp, hmppcg⟩
  · refine ⟨0, ?_⟩
    simp only [mem_activeSet_iff, l, u, x₀]
    norm_num
  · refine ⟨1, ?_⟩
    simp only [mem_freeSet_iff, l, u, x₀]
    norm_num

end NonVacuityWitness

end Papers.arxiv_2507_00617
