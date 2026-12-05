module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin K. Edmondson, "Quantum Resource
   Complementarity in Finite-Dimensional Systems", arXiv:2506.11741 (v1),
   https://arxiv.org/abs/2506.11741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11741.FisherCoherence
public import Papers.arxiv_2506_11741.States
public import Papers.arxiv_2506_11741.TeleportationCloning

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Information Resource Constraint (QIRC) and Resource Complementarity

This module proves the Quantum Information Resource Constraint (QIRC) theorem and its sharp
mixed-state refinement for finite-dimensional tripartite qubit systems in Lean with standard
axioms, together with resource-norm invariance and extremal-corner tightness.

## Main declarations

- `spinFlipTwoQubit` and `magicUnitary`: the two-qubit Wootters spin-flip map and Bell-magic
  unitary basis, establishing the concurrence-type lower bounds
  `q1TeleAdvantage σ ^ 2 ≤ RCLike.re (σ * spinFlipTwoQubit σ).trace` and
  `q2CloneAdvantage σ ^ 2 ≤ RCLike.re (σ * spinFlipTwoQubit σ).trace` for every two-qubit
  density matrix `σ`.
- `re_trace_mul_spinFlip_add_eq_four_mul_re_det`: exact three-qubit pure-state Coffman--Kundu--
  Wootters spin-flip trace identity `Re Tr(ρ_AB ρ̃_AB) + Re Tr(ρ_AC ρ̃_AC) = 4 Re det(ρ_A)`.
- `q3Coherence_le_one_sub_four_mul_re_det`: two-qubit quantum Fisher information determinant bound
  `q3Coherence σ H ≤ 1 - 4 Re det(σ)`.
- `q1_sq_add_q2_sq_add_q3_le_one_of_ketVec`: pure-state strong QIRC inequality
  `q₁(ρ_AB)² + q₂(ρ_AC)² + q₃(ρ_A, H) ≤ 1`.
- `qirc_strong_inequality`, `qirc_inequality`, and
  `q1_sq_add_q2_sq_add_q3_eq_one_imp_q3_zero_or_one`: mixed-state strong QIRC inequality
  `q₁(ρ_AB)² + q₂(ρ_AC)² + q₃(ρ_A, H) ≤ 1`, Theorem 1 (QIRC, Eq. `\eqref{InfoConstraintTM}`),
  `q₁(ρ_AB)² + q₂(ρ_AC)² + q₃(ρ_A, H)² ≤ 1`, and the necessary condition `q₃ ∈ {0, 1}` for
  boundary saturation.

## Source correspondence

Corresponds to `QRC_Finite_Dimensional_Case.tex`:
- Section 3 (`\label{S3}`, Theorem `\ref{T1}`, Eq. `\eqref{InfoConstraintTM}`):
  `spinFlipTwoQubit`, `magicUnitary`, `re_trace_mul_spinFlip_add_eq_four_mul_re_det`,
  `q3Coherence_le_one_sub_four_mul_re_det`, `q1_sq_add_q2_sq_add_q3_le_one_of_ketVec`,
  `qirc_strong_inequality`, `qirc_inequality`, and
  `q1_sq_add_q2_sq_add_q3_eq_one_imp_q3_zero_or_one`.

## Formalization Notes

See `README.md#formalization-notes` for the `d ≥ 4` counterexample to Theorem `\ref{T1}`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix
open Matrix

namespace Papers.arxiv_2506_11741

/-! ### Section 1: Two-Qubit Spin-Flip, Magic Basis, and Teleportation/Cloning Bounds -/

section SpinFlipAndMagicBasis

private lemma inv_sqrt_two_mul_self_tradeoff :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]

private lemma sum_eigenvalues_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ i : m, hρ.isHermitian.eigenvalues i = 1 := by
  have htr := congrArg RCLike.re hρ.isHermitian.trace_eq_sum_eigenvalues
  rw [hρ.re_trace, map_sum] at htr
  simpa using htr.symm

/-- The Wootters spin-flip operation `σ ↦ (σ_y ⊗ σ_y) σ* (σ_y ⊗ σ_y)` on two-qubit matrices. -/
def spinFlipTwoQubit (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0]) * σ.map (starRingEnd ℂ) *
    (TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0])

theorem spinFlipTwoQubit_def (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    spinFlipTwoQubit σ =
      (TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0]) * σ.map (starRingEnd ℂ) *
        (TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0]) := by
  rfl

@[simp, grind =]
theorem spinFlipTwoQubit_apply (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin 2 × Fin 2) :
    spinFlipTwoQubit σ p q =
      ((TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0]) * σ.map (starRingEnd ℂ) *
        (TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0])) p q := by
  rfl

private lemma spinFlipTwoQubit_entry (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a₁ b₁ a₂ b₂ : Fin 2) :
    spinFlipTwoQubit σ (a₁, b₁) (a₂, b₂) =
      (if a₁ = a₂ then 1 else -1) * (if b₁ = b₂ then 1 else -1) *
        star (σ (a₁ + 1, b₁ + 1) (a₂ + 1, b₂ + 1)) := by
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [spinFlipTwoQubit_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      TauCeti.pauli_apply, Matrix.map_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The Bell-magic unitary matrix whose columns form the spin-flip-invariant Bell basis. -/
def magicUnitary : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ :=
  Matrix.of fun p j ↦
    let s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
    if j = 0 then if p = (0, 0) ∨ p = (1, 1) then Complex.I * s else 0
    else if j = 1 then if p = (0, 0) then s else if p = (1, 1) then -s else 0
    else if j = 2 then if p = (0, 1) ∨ p = (1, 0) then s else 0
    else if p = (0, 1) then Complex.I * s else if p = (1, 0) then -(Complex.I * s) else 0

theorem magicUnitary_def :
    magicUnitary = Matrix.of fun p : Fin 2 × Fin 2 ↦ fun j : Fin 4 ↦
      let s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
      if j = 0 then if p = (0, 0) ∨ p = (1, 1) then Complex.I * s else 0
      else if j = 1 then if p = (0, 0) then s else if p = (1, 1) then -s else 0
      else if j = 2 then if p = (0, 1) ∨ p = (1, 0) then s else 0
      else if p = (0, 1) then Complex.I * s else if p = (1, 0) then -(Complex.I * s) else 0 := rfl

@[simp, grind =]
theorem magicUnitary_apply (p : Fin 2 × Fin 2) (j : Fin 4) :
    magicUnitary p j =
      let s : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
      if j = 0 then if p = (0, 0) ∨ p = (1, 1) then Complex.I * s else 0
      else if j = 1 then if p = (0, 0) then s else if p = (1, 1) then -s else 0
      else if j = 2 then if p = (0, 1) ∨ p = (1, 0) then s else 0
      else if p = (0, 1) then Complex.I * s else if p = (1, 0) then -(Complex.I * s) else 0 := rfl

private lemma magicUnitary_conjTranspose_mul : magicUnitaryᴴ * magicUnitary = 1 := by
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = 2⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, magicUnitary_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq, hsq2]

private lemma magicUnitary_mul_conjTranspose : magicUnitary * magicUnitaryᴴ = 1 := by
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = 2⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, magicUnitary_apply,
      Fin.sum_univ_four] <;>
    ring_nf <;> simp [Complex.I_sq, hsq2] <;> norm_num

private lemma isDensityMatrix_magicConj {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hσ : σ.IsDensityMatrix) : (magicUnitaryᴴ * σ * magicUnitary).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using
      hσ.posSemidef.mul_mul_conjTranspose_same magicUnitaryᴴ
  · calc (magicUnitaryᴴ * σ * magicUnitary).trace
        = (magicUnitary * magicUnitaryᴴ * σ).trace := Matrix.trace_mul_cycle _ _ _
      _ = σ.trace := by rw [magicUnitary_mul_conjTranspose, Matrix.one_mul]
      _ = 1 := hσ.trace

private lemma spinFlip_mulVec_magicUnitary_col (i : Fin 4) (p : Fin 2 × Fin 2) :
    ((TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0]) *ᵥ
      (fun q ↦ star (magicUnitary q i))) p = magicUnitary p i := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, TauCeti.pauli_apply,
      magicUnitary_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma pauliY_kronecker_pauliY_mul_magicUnitary :
    (TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0]) * magicUnitary =
      magicUnitary.map (starRingEnd ℂ) := by
  have h1 : (TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0]) *
      magicUnitary.map (starRingEnd ℂ) = magicUnitary := by
    ext p i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] using
      spinFlip_mulVec_magicUnitary_col i p
  have hmap : (TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0]).map (starRingEnd ℂ) =
      TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0] := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [Matrix.kroneckerMap_apply, TauCeti.pauli_apply, Matrix.map_apply]
  have h2 := congrArg (Matrix.map · (starRingEnd ℂ)) h1
  rw [Matrix.map_mul, hmap] at h2
  have h3 : (magicUnitary.map (starRingEnd ℂ)).map (starRingEnd ℂ) = magicUnitary := by
    ext p i; simp [Matrix.map_apply]
  rwa [h3] at h2

private lemma magicUnitary_conj_spinFlip (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    magicUnitaryᴴ * spinFlipTwoQubit σ * magicUnitary =
      (magicUnitaryᴴ * σ * magicUnitary).map (starRingEnd ℂ) := by
  let YY := TauCeti.pauli ![0, 1, 0] ⊗ₖ TauCeti.pauli ![0, 1, 0]
  have hYY_herm : YYᴴ = YY := by
    rw [Matrix.conjTranspose_kronecker, (TauCeti.isHermitian_pauli ![0, 1, 0]).eq]
  have hL : magicUnitaryᴴ * YY = (magicUnitaryᴴ).map (starRingEnd ℂ) := by
    have h1 := congrArg Matrix.conjTranspose pauliY_kronecker_pauliY_mul_magicUnitary
    rw [Matrix.conjTranspose_mul, hYY_herm] at h1
    refine h1.trans ?_
    ext i p; simp [Matrix.conjTranspose_apply, Matrix.map_apply]
  rw [spinFlipTwoQubit_def]
  calc magicUnitaryᴴ * (YY * σ.map (starRingEnd ℂ) * YY) * magicUnitary
      = (magicUnitaryᴴ * YY) * σ.map (starRingEnd ℂ) * (YY * magicUnitary) := by
        simp only [Matrix.mul_assoc]
    _ = (magicUnitaryᴴ).map (starRingEnd ℂ) * σ.map (starRingEnd ℂ) *
          magicUnitary.map (starRingEnd ℂ) := by
        rw [hL, pauliY_kronecker_pauliY_mul_magicUnitary]
    _ = (magicUnitaryᴴ * σ * magicUnitary).map (starRingEnd ℂ) := by
        rw [← Matrix.map_mul, ← Matrix.map_mul]

private lemma re_magicUnitary_zero_zero_eq_singletOverlap
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    RCLike.re ((magicUnitaryᴴ * σ * magicUnitary) 0 0) =
      singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) σ := by
  have hsq2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = 2⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hket : ∀ p q : Fin 2 × Fin 2,
      star (magicUnitary p 0) * σ p q * magicUnitary q 0 =
        maxEntangledState (Fin 2) q p * σ p q := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [magicUnitary_apply, maxEntangledState_apply] <;>
      ring_nf <;> simp [Complex.I_sq, hsq2] <;> ring
  have htr : (magicUnitaryᴴ * σ * magicUnitary) 0 0 =
      (maxEntangledState (Fin 2) * σ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ hket p q
  rw [singletOverlap_def, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, htr]

private lemma isHermitian_entry_eq_sum_eigen {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (α β : m) :
    A α β = ∑ j : m, (hA.eigenvalues j : ℂ) *
      (hA.eigenvectorBasis j).ofLp α * star ((hA.eigenvectorBasis j).ofLp β) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have huj : (hA.eigenvectorUnitary : Matrix m m ℂ) α j = (hA.eigenvectorBasis j).ofLp α := rfl
  have huk : (star (hA.eigenvectorUnitary : Matrix m m ℂ)) j β =
      star ((hA.eigenvectorBasis j).ofLp β) := rfl
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, huj, huk]
  ring

private lemma sum_four_swap {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset β))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset β))]

private lemma re_trace_mul_spinFlip_eq_eigen_sum
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσ : σ.IsDensityMatrix) :
    let R : Matrix (Fin 4) (Fin 4) ℂ := magicUnitaryᴴ * σ * magicUnitary
    have hR : R.IsDensityMatrix := isDensityMatrix_magicConj hσ
    RCLike.re (σ * spinFlipTwoQubit σ).trace =
      ∑ j : Fin 4, ∑ k : Fin 4,
        hR.isHermitian.eigenvalues j * hR.isHermitian.eigenvalues k *
          ‖∑ α : Fin 4, (hR.isHermitian.eigenvectorBasis j).ofLp α *
            (hR.isHermitian.eigenvectorBasis k).ofLp α‖ ^ 2 := by
  intro R hR
  have htr : (σ * spinFlipTwoQubit σ).trace = (R * R.map (starRingEnd ℂ)).trace := by
    have h1 : magicUnitary * R * magicUnitaryᴴ = σ := by
      simp only [R, Matrix.mul_assoc, magicUnitary_mul_conjTranspose, Matrix.mul_one]
      rw [← Matrix.mul_assoc, magicUnitary_mul_conjTranspose, Matrix.one_mul]
    have h2 : magicUnitary * R.map (starRingEnd ℂ) * magicUnitaryᴴ = spinFlipTwoQubit σ := by
      rw [← magicUnitary_conj_spinFlip]
      simp only [Matrix.mul_assoc, magicUnitary_mul_conjTranspose, Matrix.mul_one]
      rw [← Matrix.mul_assoc, magicUnitary_mul_conjTranspose, Matrix.one_mul]
    calc (σ * spinFlipTwoQubit σ).trace
        = ((magicUnitary * R * magicUnitaryᴴ) *
            (magicUnitary * R.map (starRingEnd ℂ) * magicUnitaryᴴ)).trace := by rw [h1, h2]
      _ = (magicUnitary * (R * (magicUnitaryᴴ * magicUnitary) * R.map (starRingEnd ℂ)) *
            magicUnitaryᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (magicUnitary * (R * R.map (starRingEnd ℂ)) * magicUnitaryᴴ).trace := by
          rw [magicUnitary_conjTranspose_mul, Matrix.mul_one]
      _ = (magicUnitaryᴴ * magicUnitary * (R * R.map (starRingEnd ℂ))).trace :=
          Matrix.trace_mul_cycle _ _ _
      _ = (R * R.map (starRingEnd ℂ)).trace := by
          rw [magicUnitary_conjTranspose_mul, Matrix.one_mul]
  set u := hR.isHermitian.eigenvectorBasis
  set μ := hR.isHermitian.eigenvalues
  have htr_sum : (R * R.map (starRingEnd ℂ)).trace =
      ∑ j : Fin 4, ∑ k : Fin 4,
        ((μ j * μ k * ‖∑ α : Fin 4, (u j).ofLp α * (u k).ofLp α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
    have hexp : ∀ α β : Fin 4, R α β * starRingEnd ℂ (R β α) =
        ∑ j : Fin 4, ∑ k : Fin 4,
          (μ j : ℂ) * (μ k : ℂ) * ((u j).ofLp α * (u k).ofLp α) *
            star ((u j).ofLp β * (u k).ofLp β) := by
      intro α β
      rw [isHermitian_entry_eq_sum_eigen hR.isHermitian α β,
        isHermitian_entry_eq_sum_eigen hR.isHermitian β α, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_mul, Complex.conj_ofReal, ← RCLike.star_def, star_star, star_mul]
      ring
    simp_rw [hexp]
    rw [sum_four_swap]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hfactor :
        (∑ α : Fin 4, ∑ β : Fin 4,
          (μ j : ℂ) * (μ k : ℂ) * ((u j).ofLp α * (u k).ofLp α) *
            star ((u j).ofLp β * (u k).ofLp β)) =
        (μ j : ℂ) * (μ k : ℂ) *
          ((∑ α : Fin 4, (u j).ofLp α * (u k).ofLp α) *
            star (∑ β : Fin 4, (u j).ofLp β * (u k).ofLp β)) := by
      symm
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      ring
    rw [hfactor, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [htr, htr_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ RCLike.ofReal_re _

private lemma max_zero_two_mul_singletOverlap_one_sq_le
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσ : σ.IsDensityMatrix) :
    (max 0 (2 * singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) σ - 1)) ^ 2 ≤
      RCLike.re (σ * spinFlipTwoQubit σ).trace := by
  let R : Matrix (Fin 4) (Fin 4) ℂ := magicUnitaryᴴ * σ * magicUnitary
  have hR : R.IsDensityMatrix := isDensityMatrix_magicConj hσ
  set u := hR.isHermitian.eigenvectorBasis
  set μ := hR.isHermitian.eigenvalues
  have hμ_nn : ∀ k : Fin 4, 0 ≤ μ k := hR.posSemidef.eigenvalues_nonneg
  have heig_eq := re_trace_mul_spinFlip_eq_eigen_sum hσ
  change RCLike.re (σ * spinFlipTwoQubit σ).trace =
    ∑ j : Fin 4, ∑ k : Fin 4, μ j * μ k * ‖∑ α : Fin 4, (u j).ofLp α * (u k).ofLp α‖ ^ 2
    at heig_eq
  have htr_nn : 0 ≤ RCLike.re (σ * spinFlipTwoQubit σ).trace := by
    rw [heig_eq]
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hμ_nn j) (hμ_nn k)) (sq_nonneg _)
  set r : ℝ := singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) σ
  rcases le_or_gt (2 * r - 1) 0 with hr_le | hr_gt
  · rw [max_eq_left hr_le, sq, mul_zero]; exact htr_nn
  · rw [max_eq_right hr_gt.le]
    have hμ_sum : ∑ k : Fin 4, μ k = 1 := sum_eigenvalues_eq_one hR
    have hR00 : R 0 0 = ∑ k : Fin 4, ((μ k * ‖(u k).ofLp 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [isHermitian_entry_eq_sum_eigen hR.isHermitian 0 0]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnorm : (u k).ofLp 0 * star ((u k).ofLp 0) = ((‖(u k).ofLp 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [mul_assoc, hnorm, ← Complex.ofReal_mul]
    have hr_eq : r = ∑ k : Fin 4, μ k * ‖(u k).ofLp 0‖ ^ 2 := by
      have h0 := congrArg RCLike.re hR00
      rw [re_magicUnitary_zero_zero_eq_singletOverlap σ, map_sum] at h0
      refine h0.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      exact Complex.ofReal_re _
    let a : Fin 4 → ℝ := fun k ↦ ‖(u k).ofLp 0‖ ^ 2
    have ha_nn : ∀ k : Fin 4, 0 ≤ a k := fun k ↦ sq_nonneg _
    have ha_sum : ∑ k : Fin 4, a k = 1 := by
      have hUU : (hR.isHermitian.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) *
          star (hR.isHermitian.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) = 1 :=
        Unitary.coe_mul_star_self hR.isHermitian.eigenvectorUnitary
      have hUU00 := congr_fun₂ hUU 0 0
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at hUU00
      have hU_sum : ∑ k : Fin 4, ((a k : ℝ) : ℂ) = 1 := by
        refine Eq.trans ?_ hUU00
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have huk : (hR.isHermitian.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ) 0 k =
            (u k).ofLp 0 := rfl
        have huk' : (star (hR.isHermitian.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)) k 0 =
            star ((u k).ofLp 0) := rfl
        rw [huk, huk', RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      simpa [map_sum] using congrArg RCLike.re hU_sum
    have hex_gt : ∃ k₀ : Fin 4, 1 / 2 < a k₀ := by
      by_contra hno
      push Not at hno
      have hle : r ≤ 1 / 2 := calc r = ∑ k : Fin 4, μ k * a k := hr_eq
        _ ≤ ∑ k : Fin 4, μ k * (1 / 2) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hno k) (hμ_nn k)
        _ = 1 / 2 := by rw [← Finset.sum_mul, hμ_sum, one_mul]
      linarith
    obtain ⟨k₀, hk₀⟩ := hex_gt
    have ha_other : ∀ k : Fin 4, k ≠ k₀ → a k ≤ 1 / 2 := fun k hk ↦ by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({k, k₀} : Finset (Fin 4))) fun j _ _ ↦ ha_nn j
      rw [Finset.sum_pair hk, ha_sum] at hle
      linarith
    have hlin : 2 * r - 1 ≤ μ k₀ * (2 * a k₀ - 1) := by
      have h1 : ∑ k ∈ Finset.univ.erase k₀, μ k = 1 - μ k₀ := by
        linarith [Finset.add_sum_erase Finset.univ μ (Finset.mem_univ k₀)]
      have h2 : ∑ k ∈ Finset.univ.erase k₀, μ k * a k = r - μ k₀ * a k₀ := by
        have := Finset.add_sum_erase Finset.univ (fun k ↦ μ k * a k) (Finset.mem_univ k₀)
        rw [← hr_eq] at this; linarith
      have hdiff : μ k₀ * (2 * a k₀ - 1) - (2 * r - 1) =
          ∑ k ∈ Finset.univ.erase k₀, μ k * (1 - 2 * a k) := by
        have hexp : ∀ k : Fin 4, μ k * (1 - 2 * a k) = μ k - 2 * (μ k * a k) := fun k ↦ by ring
        simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
        ring
      have hnonneg : 0 ≤ ∑ k ∈ Finset.univ.erase k₀, μ k * (1 - 2 * a k) :=
        Finset.sum_nonneg fun k hk ↦
          mul_nonneg (hμ_nn k) (by linarith [ha_other k (Finset.mem_erase.mp hk).1])
      linarith
    have hsq1 : (2 * r - 1) ^ 2 ≤ μ k₀ ^ 2 * (2 * a k₀ - 1) ^ 2 := by
      calc (2 * r - 1) ^ 2 ≤ (μ k₀ * (2 * a k₀ - 1)) ^ 2 :=
          pow_le_pow_left₀ hr_gt.le hlin 2
        _ = μ k₀ ^ 2 * (2 * a k₀ - 1) ^ 2 := by ring
    have hu_norm : ∑ α : Fin 4, ‖(u k₀).ofLp α‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq (u k₀), u.orthonormal.norm_eq_one k₀, one_pow]
    have htri : 2 * a k₀ - 1 ≤ ‖∑ α : Fin 4, (u k₀).ofLp α * (u k₀).ofLp α‖ := by
      rw [Fin.sum_univ_four] at hu_norm ⊢
      set z0 : ℂ := (u k₀).ofLp 0 * (u k₀).ofLp 0
      set z12 : ℂ := (u k₀).ofLp 1 * (u k₀).ofLp 1 + (u k₀).ofLp 2 * (u k₀).ofLp 2
      set z3 : ℂ := (u k₀).ofLp 3 * (u k₀).ofLp 3
      have hz0 : ‖z0‖ = a k₀ := by simp [z0, a, sq]
      have hz12 : ‖z12‖ ≤ ‖(u k₀).ofLp 1‖ ^ 2 + ‖(u k₀).ofLp 2‖ ^ 2 := by
        calc ‖z12‖ ≤ ‖(u k₀).ofLp 1 * (u k₀).ofLp 1‖ + ‖(u k₀).ofLp 2 * (u k₀).ofLp 2‖ :=
              norm_add_le _ _
          _ = ‖(u k₀).ofLp 1‖ ^ 2 + ‖(u k₀).ofLp 2‖ ^ 2 := by simp [sq]
      have hzrest : ‖z12 + z3‖ ≤ 1 - a k₀ := by
        have h3 : ‖z3‖ = ‖(u k₀).ofLp 3‖ ^ 2 := by simp [z3, sq]
        have hadd := norm_add_le z12 z3
        dsimp only [a]
        linarith
      have hrev : ‖z0‖ ≤ ‖z0 + (z12 + z3)‖ + ‖z12 + z3‖ := by
        simpa only [add_neg_cancel_right, norm_neg] using
          norm_add_le (z0 + (z12 + z3)) (-(z12 + z3))
      have hsum_eq : z0 + (z12 + z3) = (u k₀).ofLp 0 * (u k₀).ofLp 0 +
          (u k₀).ofLp 1 * (u k₀).ofLp 1 + (u k₀).ofLp 2 * (u k₀).ofLp 2 +
          (u k₀).ofLp 3 * (u k₀).ofLp 3 := by dsimp only [z0, z12, z3]; ring
      rw [← hsum_eq]; linarith
    have hsq2 : (2 * a k₀ - 1) ^ 2 ≤ ‖∑ α : Fin 4, (u k₀).ofLp α * (u k₀).ofLp α‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) htri 2
    have hterm_le : μ k₀ ^ 2 * ‖∑ α : Fin 4, (u k₀).ofLp α * (u k₀).ofLp α‖ ^ 2 ≤
        RCLike.re (σ * spinFlipTwoQubit σ).trace := by
      rw [heig_eq]
      have h1 := Finset.single_le_sum
        (f := fun k ↦ μ k₀ * μ k * ‖∑ α : Fin 4, (u k₀).ofLp α * (u k).ofLp α‖ ^ 2)
        (fun k _ ↦ mul_nonneg (mul_nonneg (hμ_nn k₀) (hμ_nn k)) (sq_nonneg _))
        (Finset.mem_univ k₀)
      have h2 := Finset.single_le_sum
        (f := fun j ↦ ∑ k : Fin 4, μ j * μ k * ‖∑ α : Fin 4, (u j).ofLp α * (u k).ofLp α‖ ^ 2)
        (fun j _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg (hμ_nn j) (hμ_nn k)) (sq_nonneg _))
        (Finset.mem_univ k₀)
      linarith
    calc (2 * r - 1) ^ 2 ≤ μ k₀ ^ 2 * (2 * a k₀ - 1) ^ 2 := hsq1
      _ ≤ μ k₀ ^ 2 * ‖∑ α : Fin 4, (u k₀).ofLp α * (u k₀).ofLp α‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
      _ ≤ RCLike.re (σ * spinFlipTwoQubit σ).trace := hterm_le

private lemma pauliY_mul_conj_mul_pauliY (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    TauCeti.pauli ![0, 1, 0] * (U : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) *
      TauCeti.pauli ![0, 1, 0] =
      (star (U : Matrix (Fin 2) (Fin 2) ℂ).det) • (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have h00 : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
      star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
      star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ hUU 0 0
  have h01 : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
      star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
      (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
      star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ hUU 0 1
  have h10 : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
      star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
      star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ hUU 1 0
  have h11 : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
      star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
      (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
      star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ hUU 1 1
  simp only [Complex.star_def] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, TauCeti.pauli_apply, Matrix.det_fin_two, Fin.sum_univ_two,
      vecMul, dotProduct]
  · linear_combination -starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * h00 +
      starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * h01 -
      starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * Complex.I_mul_I
  · linear_combination starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * h00 -
      starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * h01 +
      starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * Complex.I_mul_I
  · linear_combination -starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * h10 +
      starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * h11 +
      starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * Complex.I_mul_I
  · linear_combination starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * h10 -
      starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * h11 -
      starRingEnd ℂ ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * Complex.I_mul_I

private lemma spinFlipTwoQubit_conj_kronecker_one (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    let V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      (U : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
    spinFlipTwoQubit (V * σ * Vᴴ) = V * spinFlipTwoQubit σ * Vᴴ := by
  intro V
  let Y : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
  have hYY : Y * Y = 1 := by
    rw [TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
  have hYH : Yᴴ = Y := (TauCeti.isHermitian_pauli ![0, 1, 0]).eq
  have h1 := pauliY_mul_conj_mul_pauliY U
  have hL2 : Y * (U : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) =
      (star (U : Matrix (Fin 2) (Fin 2) ℂ).det) • ((U : Matrix (Fin 2) (Fin 2) ℂ) * Y) := by
    calc Y * (U : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)
        = (Y * (U : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) * Y) * Y := by
          rw [Matrix.mul_assoc, hYY, Matrix.mul_one]
      _ = (star (U : Matrix (Fin 2) (Fin 2) ℂ).det) • ((U : Matrix (Fin 2) (Fin 2) ℂ) * Y) := by
          rw [h1, Matrix.smul_mul]
  have hR2 : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ.map (starRingEnd ℂ) * Y =
      (U : Matrix (Fin 2) (Fin 2) ℂ).det • (Y * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
    have hconj1 : ((U : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ))ᴴ =
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ.map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.map_apply]
    have hconj2 : Y * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ.map (starRingEnd ℂ) * Y =
        (U : Matrix (Fin 2) (Fin 2) ℂ).det • (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      have ht := congrArg Matrix.conjTranspose h1
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hYH, hconj1,
        Matrix.conjTranspose_smul, star_star] at ht
      simpa only [Matrix.mul_assoc] using ht
    calc (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ.map (starRingEnd ℂ) * Y
        = Y * (Y * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ.map (starRingEnd ℂ) * Y) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hYY, Matrix.one_mul]
      _ = (U : Matrix (Fin 2) (Fin 2) ℂ).det • (Y * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) := by
          rw [hconj2, Matrix.mul_smul]
  have hkron_map : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := by
    intro A B; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply, Matrix.map_apply]
  have h1_map : (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ) = 1 :=
    Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)
  have hLeft : (Y ⊗ₖ Y) * V.map (starRingEnd ℂ) =
      (star (U : Matrix (Fin 2) (Fin 2) ℂ).det) • (V * (Y ⊗ₖ Y)) := by
    dsimp only [V]
    rw [hkron_map, h1_map, ← Matrix.mul_kronecker_mul, hL2, Matrix.mul_one]
    conv_lhs => rhs; rw [← Matrix.one_mul Y]
    rw [Matrix.smul_kronecker, Matrix.mul_kronecker_mul]
  have hRight : Vᴴ.map (starRingEnd ℂ) * (Y ⊗ₖ Y) =
      (U : Matrix (Fin 2) (Fin 2) ℂ).det • ((Y ⊗ₖ Y) * Vᴴ) := by
    dsimp only [V]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hkron_map, h1_map,
      ← Matrix.mul_kronecker_mul, hR2, Matrix.one_mul]
    conv_lhs => rhs; rw [← Matrix.mul_one Y]
    rw [Matrix.smul_kronecker, Matrix.mul_kronecker_mul]
  have hdet :
      (U : Matrix (Fin 2) (Fin 2) ℂ).det * star (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    have hd := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp U.2)
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      Matrix.det_one] at hd
    exact hd
  rw [spinFlipTwoQubit_def, spinFlipTwoQubit_def, Matrix.map_mul, Matrix.map_mul]
  calc (Y ⊗ₖ Y) * (V.map (starRingEnd ℂ) * σ.map (starRingEnd ℂ) * Vᴴ.map (starRingEnd ℂ)) *
        (Y ⊗ₖ Y)
      = ((Y ⊗ₖ Y) * V.map (starRingEnd ℂ)) * σ.map (starRingEnd ℂ) *
          (Vᴴ.map (starRingEnd ℂ) * (Y ⊗ₖ Y)) := by simp only [Matrix.mul_assoc]
    _ = ((star (U : Matrix (Fin 2) (Fin 2) ℂ).det) • (V * (Y ⊗ₖ Y))) * σ.map (starRingEnd ℂ) *
          ((U : Matrix (Fin 2) (Fin 2) ℂ).det • ((Y ⊗ₖ Y) * Vᴴ)) := by rw [hLeft, hRight]
    _ = ((U : Matrix (Fin 2) (Fin 2) ℂ).det * star (U : Matrix (Fin 2) (Fin 2) ℂ).det) •
          (V * ((Y ⊗ₖ Y) * σ.map (starRingEnd ℂ) * (Y ⊗ₖ Y)) * Vᴴ) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = V * ((Y ⊗ₖ Y) * σ.map (starRingEnd ℂ) * (Y ⊗ₖ Y)) * Vᴴ := by rw [hdet, one_smul]

/-- For every two-qubit density matrix `σ`, `q1TeleAdvantage σ ^ 2 ≤ Re Tr(σ * spinFlipTwoQubit σ)`.
-/
theorem q1TeleAdvantage_sq_le_re_trace_mul_spinFlip
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσ : σ.IsDensityMatrix) :
    q1TeleAdvantage σ ^ 2 ≤ RCLike.re (σ * spinFlipTwoQubit σ).trace := by
  obtain ⟨U, hU⟩ := exists_unitaryGroup_singletOverlap_eq_maxSingletFraction σ
  let V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (U : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let σ' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := V * σ * Vᴴ
  have hVhV : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hσ' : σ'.IsDensityMatrix := hσ.conj_of_conjTranspose_mul_self hVhV
  have hsing : singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) σ' = maxSingletFraction σ := by
    rw [singletOverlap_def, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, ← hU, singletOverlap_def]
  have hq1 : q1TeleAdvantage σ =
      max 0 (2 * singletOverlap (1 : Matrix (Fin 2) (Fin 2) ℂ) σ' - 1) := by
    rw [q1TeleAdvantage_def, hsing, Fintype.card_fin]; norm_num
  have htr : (σ' * spinFlipTwoQubit σ').trace = (σ * spinFlipTwoQubit σ).trace := by
    dsimp only [σ']
    rw [spinFlipTwoQubit_conj_kronecker_one U σ]
    calc ((V * σ * Vᴴ) * (V * spinFlipTwoQubit σ * Vᴴ)).trace
        = (V * (σ * (Vᴴ * V) * spinFlipTwoQubit σ) * Vᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = (V * (σ * spinFlipTwoQubit σ) * Vᴴ).trace := by rw [hVhV, Matrix.mul_one]
      _ = (Vᴴ * V * (σ * spinFlipTwoQubit σ)).trace := Matrix.trace_mul_cycle _ _ _
      _ = (σ * spinFlipTwoQubit σ).trace := by rw [hVhV, Matrix.one_mul]
  have htr_re : RCLike.re (σ' * spinFlipTwoQubit σ').trace =
      RCLike.re (σ * spinFlipTwoQubit σ).trace := congrArg RCLike.re htr
  rw [hq1, ← htr_re]
  exact max_zero_two_mul_singletOverlap_one_sq_le hσ'

/-- For every two-qubit density matrix `σ`,
`q2CloneAdvantage σ ^ 2 ≤ Re Tr(σ * spinFlipTwoQubit σ)`. -/
theorem q2CloneAdvantage_sq_le_re_trace_mul_spinFlip
    {σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hσ : σ.IsDensityMatrix) :
    q2CloneAdvantage σ ^ 2 ≤ RCLike.re (σ * spinFlipTwoQubit σ).trace := by
  rw [q2CloneAdvantage_def]
  exact q1TeleAdvantage_sq_le_re_trace_mul_spinFlip hσ

end SpinFlipAndMagicBasis

/-! ### Section 2: Coffman–Kundu–Wootters Identity and Fisher Determinant Bound -/

section CKWAndFisherDeterminant

/-- Exact three-qubit pure-state Coffman--Kundu--Wootters spin-flip trace identity:
`Re Tr(ρ_AB ρ̃_AB) + Re Tr(ρ_AC ρ̃_AC) = 4 Re det(ρ_A)`. -/
theorem re_trace_mul_spinFlip_add_eq_four_mul_re_det
    (ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ) :
    RCLike.re (marginalAB (ketVec ψ) * spinFlipTwoQubit (marginalAB (ketVec ψ))).trace +
        RCLike.re (marginalAC (ketVec ψ) * spinFlipTwoQubit (marginalAC (ketVec ψ))).trace =
      4 * RCLike.re (marginalA (ketVec ψ)).det := by
  have hC :
      (marginalAB (ketVec ψ) * spinFlipTwoQubit (marginalAB (ketVec ψ))).trace +
          (marginalAC (ketVec ψ) * spinFlipTwoQubit (marginalAC (ketVec ψ))).trace =
        4 * (marginalA (ketVec ψ)).det := by
    have h01 : (0 : Fin 2) + 1 = 1 := rfl
    have h11 : (1 : Fin 2) + 1 = 0 := rfl
    have heq01 : ((0 : Fin 2) = 1) = False := by decide
    have heq10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [spinFlipTwoQubit_entry]
    simp only [Fin.sum_univ_two, h01, h11, heq01, heq10, ↓reduceIte, marginalAB_apply,
      marginalAC_apply, marginalA_apply, ketVec_apply, Matrix.det_fin_two,
      star_add, star_mul, Complex.star_def, Complex.conj_conj]
    ring
  simpa using congrArg RCLike.re hC

/-- Two-qubit quantum Fisher information determinant bound: for every two-qubit density matrix `σ`
and Hermitian observable `H`, `q3Coherence σ H ≤ 1 - 4 Re det(σ)`. -/
theorem q3Coherence_le_one_sub_four_mul_re_det {σ H : Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : σ.IsDensityMatrix) (hH : H.IsHermitian) :
    q3Coherence σ H ≤ 1 - 4 * RCLike.re σ.det := by
  have hσH : σ.IsHermitian := hσ.isHermitian
  set u := hσH.eigenvectorBasis
  set lam := hσH.eigenvalues
  have hsum : lam 0 + lam 1 = 1 := by
    have h := sum_eigenvalues_eq_one hσ
    rwa [Fin.sum_univ_two] at h
  have hdetC : σ.det = ((lam 0 * lam 1 : ℝ) : ℂ) := by
    obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U = hσH.eigenvectorUnitary := ⟨_, rfl⟩
    have hUU : U * star U = 1 := by rw [hU]; exact Unitary.coe_mul_star_self hσH.eigenvectorUnitary
    conv_lhs => rw [hσH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← hU, Matrix.det_mul, Matrix.det_mul]
    have hUdet : U.det * (star U).det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ lam)).det = ((lam 0 * lam 1 : ℝ) : ℂ) := by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [lam]
    calc U.det * (Matrix.diagonal (RCLike.ofReal ∘ lam)).det * (star U).det
        = (Matrix.diagonal (RCLike.ofReal ∘ lam)).det * (U.det * (star U).det) := by ring
      _ = ((lam 0 * lam 1 : ℝ) : ℂ) := by rw [hUdet, mul_one, hdiag]
  have hdet : RCLike.re σ.det = lam 0 * lam 1 := by rw [hdetC]; simp
  have hsq_diff : (lam 0 - lam 1) ^ 2 = 1 - 4 * RCLike.re σ.det := by
    calc (lam 0 - lam 1) ^ 2 = (lam 0 + lam 1) ^ 2 - 4 * (lam 0 * lam 1) := by ring
      _ = 1 - 4 * RCLike.re σ.det := by rw [hsum, hdet]; ring
  rcases lt_or_eq_of_le (maxQuantumFisherInfo_nonneg hH) with hFmax_pos | hFmax_zero
  · have hdiag : ∀ i : Fin 2,
        (if lam i + lam i = 0 then (0 : ℝ) else (lam i - lam i) ^ 2 / (lam i + lam i)) = 0 :=
      fun i ↦ by split_ifs <;> simp
    have h01_ne : lam 0 + lam 1 ≠ 0 := by linarith
    have h10_ne : lam 1 + lam 0 ≠ 0 := by linarith
    have h10_eq : lam 1 + lam 0 = 1 := by linarith
    have hsymm : ‖⟪u 1, H.toEuclideanLin (u 0)⟫_ℂ‖ = ‖⟪u 0, H.toEuclideanLin (u 1)⟫_ℂ‖ := by
      rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hH (u 1) (u 0), norm_inner_symm]
    have hQFI_eq : quantumFisherInfo σ H =
        4 * (lam 0 - lam 1) ^ 2 * ‖⟪u 0, H.toEuclideanLin (u 1)⟫_ℂ‖ ^ 2 := by
      rw [quantumFisherInfo_of_isHermitian hσH, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two]
      change 2 * ((if lam 0 + lam 0 = 0 then 0 else (lam 0 - lam 0) ^ 2 / (lam 0 + lam 0)) *
            ‖⟪u 0, H.toEuclideanLin (u 0)⟫_ℂ‖ ^ 2 +
          (if lam 0 + lam 1 = 0 then 0 else (lam 0 - lam 1) ^ 2 / (lam 0 + lam 1)) *
            ‖⟪u 0, H.toEuclideanLin (u 1)⟫_ℂ‖ ^ 2 +
          ((if lam 1 + lam 0 = 0 then 0 else (lam 1 - lam 0) ^ 2 / (lam 1 + lam 0)) *
            ‖⟪u 1, H.toEuclideanLin (u 0)⟫_ℂ‖ ^ 2 +
          (if lam 1 + lam 1 = 0 then 0 else (lam 1 - lam 1) ^ 2 / (lam 1 + lam 1)) *
            ‖⟪u 1, H.toEuclideanLin (u 1)⟫_ℂ‖ ^ 2)) = _
      rw [hdiag 0, hdiag 1, ite_eq_right h01_ne, ite_eq_right h10_ne, hsum, h10_eq, div_one,
        div_one, hsymm]
      ring
    have hu0_norm : ‖u 0‖ = 1 := u.orthonormal.norm_eq_one 0
    have hρ₀ : (ketVec (u 0).ofLp).IsDensityMatrix := by
      refine isDensityMatrix_ketVec ?_
      rw [← EuclideanSpace.norm_sq_eq (u 0), hu0_norm, one_pow]
    have hle_max : 4 * pureStateVariance H (u 0) ≤ maxQuantumFisherInfo H := by
      have hpure := quantumFisherInfo_pure hH hu0_norm
      change quantumFisherInfo (ketVec (u 0).ofLp) H = 4 * pureStateVariance H (u 0) at hpure
      rw [← hpure]
      exact quantumFisherInfo_le_maxQuantumFisherInfo hρ₀ hH
    have hvar : pureStateVariance H (u 0) = ‖⟪u 0, H.toEuclideanLin (u 1)⟫_ℂ‖ ^ 2 := by
      rw [pureStateVariance_def]
      have hparseval : ∑ i : Fin 2, ‖⟪u i, H.toEuclideanLin (u 0)⟫_ℂ‖ ^ 2 =
          RCLike.re ⟪u 0, (H * H).toEuclideanLin (u 0)⟫_ℂ := by
        rw [u.sum_sq_norm_inner_right (H.toEuclideanLin (u 0))]
        have hinner : ⟪H.toEuclideanLin (u 0), H.toEuclideanLin (u 0)⟫_ℂ =
            ⟪u 0, (H * H).toEuclideanLin (u 0)⟫_ℂ := by
          rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr hH (u 0) (H.toEuclideanLin (u 0))]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        rw [← hinner, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow, RCLike.ofReal_re]
      rw [Fin.sum_univ_two] at hparseval
      have him : (⟪u 0, H.toEuclideanLin (u 0)⟫_ℂ).im = 0 := by
        have hconj : star ⟪H.toEuclideanLin (u 0), u 0⟫_ℂ = ⟪u 0, H.toEuclideanLin (u 0)⟫_ℂ :=
          inner_conj_symm _ _
        rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr hH (u 0) (u 0), RCLike.star_def,
          Complex.ext_iff, Complex.conj_im] at hconj
        linarith [hconj.2]
      have hnorm_re : ‖⟪u 0, H.toEuclideanLin (u 0)⟫_ℂ‖ ^ 2 =
          (RCLike.re ⟪u 0, H.toEuclideanLin (u 0)⟫_ℂ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, mul_zero, add_zero, sq]; rfl
      rw [← hparseval, hnorm_re, hsymm]
      ring
    rw [q3Coherence_def, ite_eq_right hFmax_pos.ne', div_le_iff₀ hFmax_pos, hQFI_eq, ← hsq_diff]
    calc 4 * (lam 0 - lam 1) ^ 2 * ‖⟪u 0, H.toEuclideanLin (u 1)⟫_ℂ‖ ^ 2
        = (lam 0 - lam 1) ^ 2 * (4 * pureStateVariance H (u 0)) := by rw [hvar]; ring
      _ ≤ (lam 0 - lam 1) ^ 2 * maxQuantumFisherInfo H :=
          mul_le_mul_of_nonneg_left hle_max (sq_nonneg _)
  · rw [q3Coherence_def, ite_eq_left hFmax_zero.symm, ← hsq_diff]
    exact sq_nonneg _

end CKWAndFisherDeterminant

/-! ### Section 3: Pure-State and Mixed-State QIRC Tradeoff Inequalities -/

section QIRCTradeoff

private lemma marginalAB_sum_smul {dA dB dC ι : Type*} [Fintype dC] (s : Finset ι)
    (c : ι → ℝ) (σ : ι → Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAB (∑ i ∈ s, c i • σ i) = ∑ i ∈ s, c i • marginalAB (σ i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

private lemma marginalAC_sum_smul {dA dB dC ι : Type*} [Fintype dB] (s : Finset ι)
    (c : ι → ℝ) (σ : ι → Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalAC (∑ i ∈ s, c i • σ i) = ∑ i ∈ s, c i • marginalAC (σ i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

private lemma marginalA_sum_smul {dA dB dC ι : Type*} [Fintype dB] [Fintype dC] (s : Finset ι)
    (c : ι → ℝ) (σ : ι → Matrix ((dA × dB) × dC) ((dA × dB) × dC) ℂ) :
    marginalA (∑ i ∈ s, c i • σ i) = ∑ i ∈ s, c i • marginalA (σ i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [Finset.sum_insert]

private lemma sq_sum_smul_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ ∑ i ∈ s, w i * x i ^ 2 := by
  set m : ℝ := ∑ i ∈ s, w i * x i
  have hnonneg : 0 ≤ ∑ i ∈ s, w i * (x i - m) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hexp : ∑ i ∈ s, w i * (x i - m) ^ 2 = (∑ i ∈ s, w i * x i ^ 2) - m ^ 2 := by
    have hterm : ∀ i : ι, w i * (x i - m) ^ 2 =
        w i * x i ^ 2 - 2 * m * (w i * x i) + m ^ 2 * w i := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [m]; rw [hsum]; ring
  linarith

/-- Pure-state strong QIRC inequality: for every normalized three-qubit state vector `ψ` and
Hermitian observable `H`,
`q1TeleAdvantage (marginalAB (ketVec ψ)) ^ 2 + q2CloneAdvantage (marginalAC (ketVec ψ)) ^ 2 +
q3Coherence (marginalA (ketVec ψ)) H ≤ 1`. -/
theorem q1_sq_add_q2_sq_add_q3_le_one_of_ketVec
    {ψ : (Fin 2 × Fin 2) × Fin 2 → ℂ} (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    q1TeleAdvantage (marginalAB (ketVec ψ)) ^ 2 +
        q2CloneAdvantage (marginalAC (ketVec ψ)) ^ 2 +
        q3Coherence (marginalA (ketVec ψ)) H ≤ 1 := by
  have hket : (ketVec ψ).IsDensityMatrix := isDensityMatrix_ketVec hψ
  linarith [q1TeleAdvantage_sq_le_re_trace_mul_spinFlip (IsDensityMatrix.marginalAB hket),
    q2CloneAdvantage_sq_le_re_trace_mul_spinFlip (IsDensityMatrix.marginalAC hket),
    q3Coherence_le_one_sub_four_mul_re_det (IsDensityMatrix.marginalA hket) hH,
    re_trace_mul_spinFlip_add_eq_four_mul_re_det ψ]

/-- Sharp mixed-state strong QIRC inequality for three-qubit systems: for every three-qubit
density matrix `ρ` and Hermitian observable `H`,
`q1TeleAdvantage (marginalAB ρ) ^ 2 + q2CloneAdvantage (marginalAC ρ) ^ 2 +
q3Coherence (marginalA ρ) H ≤ 1`. -/
theorem qirc_strong_inequality
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    q1TeleAdvantage (marginalAB ρ) ^ 2 +
        q2CloneAdvantage (marginalAC ρ) ^ 2 +
        q3Coherence (marginalA ρ) H ≤ 1 := by
  let I := (Fin 2 × Fin 2) × Fin 2
  have hρH : ρ.IsHermitian := hρ.isHermitian
  set u := hρH.eigenvectorBasis
  set lam := hρH.eigenvalues
  let ψ : I → I → ℂ := fun i r ↦ (u i).ofLp r
  have hψ_norm : ∀ i : I, ∑ r : I, ‖ψ i r‖ ^ 2 = 1 := fun i ↦ by
    change ∑ r : I, ‖(u i).ofLp r‖ ^ 2 = 1
    rw [← EuclideanSpace.norm_sq_eq (u i), u.orthonormal.norm_eq_one i, one_pow]
  have hket : ∀ i : I, (ketVec (ψ i)).IsDensityMatrix := fun i ↦
    isDensityMatrix_ketVec (hψ_norm i)
  have hlam_nn : ∀ i : I, 0 ≤ lam i := hρ.posSemidef.eigenvalues_nonneg
  have hlam_sum : ∑ i : I, lam i = 1 := sum_eigenvalues_eq_one hρ
  have hdecomp : ρ = ∑ i : I, lam i • ketVec (ψ i) := by
    ext r c
    rw [isHermitian_entry_eq_sum_eigen hρH r c]
    simp only [Matrix.sum_apply, Matrix.smul_apply, ketVec_apply, ψ,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_eq_complex_ofReal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1_sq : q1TeleAdvantage (marginalAB ρ) ^ 2 ≤
      ∑ i : I, lam i * q1TeleAdvantage (marginalAB (ketVec (ψ i))) ^ 2 := by
    refine (pow_le_pow_left₀ (q1TeleAdvantage_nonneg _) ?_ 2).trans
      (sq_sum_smul_le Finset.univ lam _ (fun i _ ↦ hlam_nn i) hlam_sum)
    rw [hdecomp, marginalAB_sum_smul]
    exact q1TeleAdvantage_sum_smul_le (fun i _ ↦ hlam_nn i) hlam_sum
      (fun i _ ↦ IsDensityMatrix.marginalAB (hket i))
  have h2_sq : q2CloneAdvantage (marginalAC ρ) ^ 2 ≤
      ∑ i : I, lam i * q2CloneAdvantage (marginalAC (ketVec (ψ i))) ^ 2 := by
    refine (pow_le_pow_left₀ (q2CloneAdvantage_nonneg _) ?_ 2).trans
      (sq_sum_smul_le Finset.univ lam _ (fun i _ ↦ hlam_nn i) hlam_sum)
    rw [hdecomp, marginalAC_sum_smul]
    simpa only [smul_eq_mul] using
      convexOn_q2CloneAdvantage.map_sum_le (fun i _ ↦ hlam_nn i) hlam_sum
        (fun i _ ↦ IsDensityMatrix.marginalAC (hket i))
  have h3 : q3Coherence (marginalA ρ) H ≤
      ∑ i : I, lam i * q3Coherence (marginalA (ketVec (ψ i))) H := by
    rw [hdecomp, marginalA_sum_smul]
    simpa only [smul_eq_mul] using
      (convexOn_q3Coherence hH).map_sum_le (fun i _ ↦ hlam_nn i) hlam_sum
        (fun i _ ↦ (IsDensityMatrix.marginalA (hket i)).posSemidef)
  calc q1TeleAdvantage (marginalAB ρ) ^ 2 + q2CloneAdvantage (marginalAC ρ) ^ 2 +
        q3Coherence (marginalA ρ) H
      ≤ (∑ i : I, lam i * q1TeleAdvantage (marginalAB (ketVec (ψ i))) ^ 2) +
          (∑ i : I, lam i * q2CloneAdvantage (marginalAC (ketVec (ψ i))) ^ 2) +
          (∑ i : I, lam i * q3Coherence (marginalA (ketVec (ψ i))) H) :=
        add_le_add (add_le_add h1_sq h2_sq) h3
    _ = ∑ i : I, lam i * (q1TeleAdvantage (marginalAB (ketVec (ψ i))) ^ 2 +
          q2CloneAdvantage (marginalAC (ketVec (ψ i))) ^ 2 +
          q3Coherence (marginalA (ketVec (ψ i))) H) := by
        simp_rw [← Finset.sum_add_distrib, mul_add]
    _ ≤ ∑ i : I, lam i * 1 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (q1_sq_add_q2_sq_add_q3_le_one_of_ketVec (hψ_norm i) hH)
            (hlam_nn i)
    _ = 1 := by simp only [mul_one, hlam_sum]

/-- Quantum Information Resource Constraint (QIRC): for every three-qubit density matrix `ρ` and
Hermitian observable `H`,
`q1TeleAdvantage (marginalAB ρ) ^ 2 + q2CloneAdvantage (marginalAC ρ) ^ 2 +
q3Coherence (marginalA ρ) H ^ 2 ≤ 1`. -/
theorem qirc_inequality
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) :
    q1TeleAdvantage (marginalAB ρ) ^ 2 +
        q2CloneAdvantage (marginalAC ρ) ^ 2 +
        q3Coherence (marginalA ρ) H ^ 2 ≤ 1 := by
  have hmA := IsDensityMatrix.marginalA hρ
  have hq3_nn : 0 ≤ q3Coherence (marginalA ρ) H := q3Coherence_nonneg hmA.posSemidef hH
  have hq3_le : q3Coherence (marginalA ρ) H ≤ 1 := q3Coherence_le_one hmA hH
  have hq3_sq : q3Coherence (marginalA ρ) H ^ 2 ≤ q3Coherence (marginalA ρ) H := by nlinarith
  linarith [qirc_strong_inequality hρ hH]

/-- Any three-qubit density matrix saturating `q₁² + q₂² + q₃² = 1` must have `q₃ = 0 ∨ q₃ = 1`. -/
theorem q1_sq_add_q2_sq_add_q3_eq_one_imp_q3_zero_or_one
    {ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian)
    (hsat : q1TeleAdvantage (marginalAB ρ) ^ 2 +
      q2CloneAdvantage (marginalAC ρ) ^ 2 + q3Coherence (marginalA ρ) H ^ 2 = 1) :
    q3Coherence (marginalA ρ) H = 0 ∨ q3Coherence (marginalA ρ) H = 1 := by
  have hmA := IsDensityMatrix.marginalA hρ
  have hq3_nn : 0 ≤ q3Coherence (marginalA ρ) H := q3Coherence_nonneg hmA.posSemidef hH
  have hq3_le : q3Coherence (marginalA ρ) H ≤ 1 := q3Coherence_le_one hmA hH
  have hstrong := qirc_strong_inequality hρ hH
  have hzero : q3Coherence (marginalA ρ) H * (1 - q3Coherence (marginalA ρ) H) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hzero with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

end QIRCTradeoff

end Papers.arxiv_2506_11741
