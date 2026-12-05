module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Reconstruction of
   full-space quantum Hamiltonian from its effective, energy-dependent model-space projection",
   arXiv:2506.22854 (v1), https://arxiv.org/abs/2506.22854v1, DOI:
   https://doi.org/10.1016/j.physleta.2025.130816. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DegeneratePerturbation
public import Mathlib.Data.Matrix.Block

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Feshbach–Löwdin Subspace Reduction and Doorway-State Decoupling

This module formalizes the Feshbach–Löwdin effective Hamiltonian construction and the
doorway-state-mediated model-space reduction from Sections 1–3 of Miloslav Znojil,
*Reconstruction of full-space quantum Hamiltonian from its effective, energy-dependent
model-space projection* (`arXiv:2506.22854v1`):

1. **Abstract projector partitioning and Feshbach–Löwdin equivalence**: Given an idempotent
   projector `P` (`P * P = P`) and complementary projector `Q = P.degProjCompl = 1 - P`,
   `H` decomposes into four projected blocks (`P * H * P + P * H * Q + Q * H * P + Q * H * Q`).
   When `R_Q` is the reduced `Q`-resolvent of `Q * H * Q` at energy `E`
   (`Matrix.IsReducedResolvent P (Q * H * Q) E R_Q`), the full-space eigenvalue problem
   `H *ᵥ ψ = E • ψ` is equivalent to the nonlinear model-space problem
   `feshbachEffProj P H R_Q *ᵥ φ = E • φ` (`φ = P *ᵥ ψ`) with `Q`-component recovery
   `Q *ᵥ ψ = R_Q *ᵥ ((Q * H * P) *ᵥ φ)`, realized explicitly as an equivalence of eigenspaces.
2. **Partitioned block-matrix specialization (`Matrix.fromBlocks`)**: For `H = fromBlocks A B C D`
   on `m ⊕ k`, when `IsUnit (E • 1 - D)`, the block projector `fromBlocks 1 0 0 0` and block
   resolvent `fromBlocks 0 0 0 (E • 1 - D)⁻¹` specialize the abstract theorem to
   `blockFeshbachEff A B C D E = A + B * (E • 1 - D)⁻¹ * C`, together with the Schur-complement
   determinant identity:
   `(E • 1 - fromBlocks A B C D).det = (E • 1 - D).det * (E • 1 - blockFeshbachEff A B C D E).det`.
3. **Doorway-state-mediated decoupling**: Splitting `P = P_minus + D` with `P_minus * H * Q = 0`
   and `Q * H * P_minus = 0` simplifies the energy-dependent correction to
   `D * H * Q * R_Q * Q * H * D`. For a one-dimensional doorway state
   `Fin.last M_minus : Fin (M_minus + 1)`, `blockFeshbachEff` differs from `A` solely at the corner
   `(Fin.last M_minus, Fin.last M_minus)`, whose shifted value `doorwayCornerG A B C D E` encodes
   the entire out-of-model-space spectrum.

## Main declarations

* `feshbachEffProj`, `blockProjector`, `blockQResolvent`, `blockFeshbachEff`
* `eigenvector_iff_partitioned`, `eigenvector_iff_feshbachEffProj`,
  `eigenspaceEquivFeshbachEffProj`
* `fromBlocks_mulVec_eq_smul_iff`, `det_smul_one_sub_fromBlocks`
* `feshbachEffProj_doorway_decoupled`, `IsDoorwayCoupled`, `doorwaySelfEnergy`, `doorwayCornerG`,
  `blockFeshbachEff_sub_smul_apply_of_doorway`

## Source correspondence

* `plafeshrev.tex` (`arXiv:2506.22854v1`):
  - `\label{bsthee}`, `\label{pafukit}`:
    `ham_block_decomp`, `blockProjector`
  - `\label{[u2]}`, `\label{formu}`: `eigenvector_iff_partitioned`,
    `q_proj_eigenvector_eq`, `feshbachEffProj`, `eigenvector_iff_feshbachEffProj`,
    `eigenspaceEquivFeshbachEffProj`, `blockFeshbachEff`, `fromBlocks_mulVec_eq_smul_iff`,
    `det_smul_one_sub_fromBlocks`
  - `\label{3sp}`, `\label{wwformu}`:
    `feshbachEffProj_doorway_decoupled`
  - `\label{isu}`, `\label{fundame}`:
    `IsDoorwayCoupled`, `doorwaySelfEnergy`, `doorwayCornerG`,
    `blockFeshbachEff_sub_smul_apply_of_doorway`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_22854

open Matrix

/-! ### 1. Abstract projector partitioning and Feshbach–Löwdin equivalence -/

section AbstractProjector

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The abstract Feshbach effective Hamiltonian
`P * H * P + P * H * Q * R_Q * Q * H * P` associated with projector `P` (`Q = 1 - P`)
and `Q`-subspace resolvent `R_Q` of `Q * H * Q` at energy `E`. -/
def feshbachEffProj (P H R_Q : Matrix n n R) : Matrix n n R :=
  P * H * P + P * H * P.degProjCompl * R_Q * P.degProjCompl * H * P

/-- Definitional expansion of `feshbachEffProj`. -/
theorem feshbachEffProj_def (P H R_Q : Matrix n n R) :
    feshbachEffProj P H R_Q =
      P * H * P + P * H * P.degProjCompl * R_Q * P.degProjCompl * H * P := by rfl

/-- Left invariance under the model-space projector `P` when `P * P = P`. -/
theorem proj_mul_feshbachEffProj {P : Matrix n n R} (hP : P * P = P) (H R_Q : Matrix n n R) :
    P * feshbachEffProj P H R_Q = feshbachEffProj P H R_Q := by
  rw [feshbachEffProj_def, Matrix.mul_add]
  simp only [← Matrix.mul_assoc, hP]

/-- Right invariance under the model-space projector `P` when `P * P = P`. -/
theorem feshbachEffProj_mul_proj {P : Matrix n n R} (hP : P * P = P) (H R_Q : Matrix n n R) :
    feshbachEffProj P H R_Q * P = feshbachEffProj P H R_Q := by
  rw [feshbachEffProj_def, Matrix.add_mul]
  simp only [Matrix.mul_assoc, hP]

/-- Four-block operator decomposition `H = P H P + P H Q + Q H P + Q H Q`. -/
theorem ham_block_decomp (P H : Matrix n n R) :
    H = P * H * P + P * H * P.degProjCompl +
      P.degProjCompl * H * P + P.degProjCompl * H * P.degProjCompl := by
  have h1 : P + P.degProjCompl = 1 := Matrix.add_degProjCompl P
  calc
    H = (P + P.degProjCompl) * H * (P + P.degProjCompl) := by
      rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = (P * H + P.degProjCompl * H) * (P + P.degProjCompl) := by rw [Matrix.add_mul]
    _ = P * H * P + P * H * P.degProjCompl +
        P.degProjCompl * H * P + P.degProjCompl * H * P.degProjCompl := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      abel

/-- Partitioned form of the eigenvalue problem `H *ᵥ ψ = E • ψ`: equivalence with the coupled
`P`- and `Q`-projected system. -/
theorem eigenvector_iff_partitioned {P : Matrix n n R} (hP : P * P = P)
    (H : Matrix n n R) (E : R) (ψ : n → R) :
    H *ᵥ ψ = E • ψ ↔
      (P * (H - E • 1) * P) *ᵥ (P *ᵥ ψ) +
        (P * H * P.degProjCompl) *ᵥ (P.degProjCompl *ᵥ ψ) = 0 ∧
      (P.degProjCompl * H * P) *ᵥ (P *ᵥ ψ) +
        (P.degProjCompl * (H - E • 1) * P.degProjCompl) *ᵥ (P.degProjCompl *ᵥ ψ) = 0 := by
  set Q : Matrix n n R := P.degProjCompl
  have hPQ : P * Q = 0 := Matrix.mul_degProjCompl_of_idempotent hP
  have hQP : Q * P = 0 := Matrix.degProjCompl_mul_of_idempotent hP
  have hQ : Q * Q = Q := Matrix.degProjCompl_mul_self_of_idempotent hP
  have hPE : P * (H - E • 1) * Q = P * H * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ,
      smul_zero, sub_zero]
  have hQE : Q * (H - E • 1) * P = Q * H * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQP,
      smul_zero, sub_zero]
  have hsplitP : P *ᵥ ((H - E • 1) *ᵥ ψ) =
      (P * (H - E • 1) * P) *ᵥ (P *ᵥ ψ) + (P * H * Q) *ᵥ (Q *ᵥ ψ) := by
    have hv := Matrix.mulVec_add_degProjCompl_mulVec P ψ
    calc
      P *ᵥ ((H - E • 1) *ᵥ ψ) = (P * (H - E • 1)) *ᵥ (P *ᵥ ψ + Q *ᵥ ψ) := by
        rw [Matrix.mulVec_mulVec, hv]
      _ = (P * (H - E • 1)) *ᵥ (P *ᵥ ψ) + (P * (H - E • 1)) *ᵥ (Q *ᵥ ψ) :=
        Matrix.mulVec_add _ _ _
      _ = (P * (H - E • 1) * P) *ᵥ (P *ᵥ ψ) + (P * H * Q) *ᵥ (Q *ᵥ ψ) := by
        rw [← hPE]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hP, hQ]
  have hsplitQ : Q *ᵥ ((H - E • 1) *ᵥ ψ) =
      (Q * H * P) *ᵥ (P *ᵥ ψ) + (Q * (H - E • 1) * Q) *ᵥ (Q *ᵥ ψ) := by
    have hv := Matrix.mulVec_add_degProjCompl_mulVec P ψ
    calc
      Q *ᵥ ((H - E • 1) *ᵥ ψ) = (Q * (H - E • 1)) *ᵥ (P *ᵥ ψ + Q *ᵥ ψ) := by
        rw [Matrix.mulVec_mulVec, hv]
      _ = (Q * (H - E • 1)) *ᵥ (P *ᵥ ψ) + (Q * (H - E • 1)) *ᵥ (Q *ᵥ ψ) :=
        Matrix.mulVec_add _ _ _
      _ = (Q * H * P) *ᵥ (P *ᵥ ψ) + (Q * (H - E • 1) * Q) *ᵥ (Q *ᵥ ψ) := by
        rw [← hQE]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hP, hQ]
  have hsubψ : H *ᵥ ψ - E • ψ = (H - E • 1) *ᵥ ψ := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← sub_eq_zero, hsubψ, ← hsplitP, ← hsplitQ]
  constructor
  · intro h
    simp [h]
  · intro ⟨hp, hq⟩
    have hsum := congrArg₂ (· + ·) hp hq
    rwa [add_zero, Matrix.mulVec_add_degProjCompl_mulVec] at hsum

private theorem proj_sub_smul_proj_eq {Q H : Matrix n n R} (hQ : Q * Q = Q) (E : R) :
    Q * (H - E • 1) * Q = -(E • 1 - Q * H * Q) * Q := by
  calc
    Q * (H - E • 1) * Q = Q * H * Q - E • Q := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ]
    _ = -(E • Q - Q * H * Q) := by rw [neg_sub]
    _ = -(E • 1 - Q * H * Q) * Q := by
      rw [Matrix.neg_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hQ]

/-- Out-of-model-space wavefunction elimination:
`Q *ᵥ ψ = R_Q *ᵥ ((Q * H * P) *ᵥ (P *ᵥ ψ))` when `R_Q` is a reduced `Q`-resolvent of `Q * H * Q`
at `E` and `H *ᵥ ψ = E • ψ`. -/
theorem q_proj_eigenvector_eq {P H R_Q : Matrix n n R} {E : R}
    (hRQ : Matrix.IsReducedResolvent P (P.degProjCompl * H * P.degProjCompl) E R_Q)
    {ψ : n → R} (heig : H *ᵥ ψ = E • ψ) :
    P.degProjCompl *ᵥ ψ = R_Q *ᵥ ((P.degProjCompl * H * P) *ᵥ (P *ᵥ ψ)) := by
  set Q : Matrix n n R := P.degProjCompl
  have hP : P * P = P := hRQ.proj_idempotent
  have hQ : Q * Q = Q := Matrix.degProjCompl_mul_self_of_idempotent hP
  have hq := ((eigenvector_iff_partitioned hP H E ψ).mp heig).2
  have hQsub := proj_sub_smul_proj_eq (H := H) hQ E
  have hEQ : (E • 1 - Q * H * Q) *ᵥ (Q *ᵥ ψ) = (Q * H * P) *ᵥ (P *ᵥ ψ) := by
    rw [hQsub, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec (Q *ᵥ ψ),
      Matrix.mulVec_mulVec ψ Q Q, hQ] at hq
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hq)).symm
  calc
    Q *ᵥ ψ = (R_Q * (E • 1 - Q * H * Q)) *ᵥ (Q *ᵥ ψ) := by
      rw [hRQ.mul_sub_eq_degProjCompl, Matrix.mulVec_mulVec, hQ]
    _ = R_Q *ᵥ ((E • 1 - Q * H * Q) *ᵥ (Q *ᵥ ψ)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = R_Q *ᵥ ((Q * H * P) *ᵥ (P *ᵥ ψ)) := by rw [hEQ]

/-- **Forward Feshbach–Löwdin reduction**: if `H *ᵥ ψ = E • ψ` and `R_Q` is a reduced
`Q`-resolvent of `Q * H * Q` at `E`, then `φ := P *ᵥ ψ` solves
`feshbachEffProj P H R_Q *ᵥ φ = E • φ`, and `ψ ≠ 0 → φ ≠ 0`. -/
theorem feshbachEffProj_mulVec_of_eigenvector {P H R_Q : Matrix n n R} {E : R}
    (hRQ : Matrix.IsReducedResolvent P (P.degProjCompl * H * P.degProjCompl) E R_Q)
    {ψ : n → R} (heig : H *ᵥ ψ = E • ψ) :
    feshbachEffProj P H R_Q *ᵥ (P *ᵥ ψ) = E • (P *ᵥ ψ) ∧ (ψ ≠ 0 → P *ᵥ ψ ≠ 0) := by
  have hP : P * P = P := hRQ.proj_idempotent
  have hp := ((eigenvector_iff_partitioned hP H E ψ).mp heig).1
  have hq := q_proj_eigenvector_eq hRQ heig
  refine ⟨?_, ?_⟩
  · have hPsub : (P * (H - E • 1) * P) *ᵥ (P *ᵥ ψ) =
        (P * H * P) *ᵥ (P *ᵥ ψ) - E • (P *ᵥ ψ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP,
        Matrix.sub_mulVec, Matrix.smul_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hP]
    rw [hq, hPsub] at hp
    rw [feshbachEffProj_def, Matrix.add_mulVec]
    rw [sub_add_eq_add_sub, sub_eq_zero] at hp
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hp
  · intro hψ hφ
    rw [hφ, Matrix.mulVec_zero, Matrix.mulVec_zero] at hq
    apply hψ
    rw [← Matrix.mulVec_add_degProjCompl_mulVec P ψ, hφ, hq, add_zero]

/-- **Converse Feshbach–Löwdin reconstruction**: if `P *ᵥ φ = φ` and
`feshbachEffProj P H R_Q *ᵥ φ = E • φ`, then `ψ := φ + R_Q *ᵥ ((Q * H * P) *ᵥ φ)` satisfies
`P *ᵥ ψ = φ`, `Q *ᵥ ψ = R_Q *ᵥ ((Q * H * P) *ᵥ φ)`, `H *ᵥ ψ = E • ψ`, and `φ ≠ 0 → ψ ≠ 0`. -/
theorem eigenvector_of_feshbachEffProj_mulVec {P H R_Q : Matrix n n R} {E : R}
    (hRQ : Matrix.IsReducedResolvent P (P.degProjCompl * H * P.degProjCompl) E R_Q)
    {φ : n → R} (hφ : P *ᵥ φ = φ) (heff : feshbachEffProj P H R_Q *ᵥ φ = E • φ) :
    let ψ : n → R := φ + R_Q *ᵥ ((P.degProjCompl * H * P) *ᵥ φ)
    P *ᵥ ψ = φ ∧ P.degProjCompl *ᵥ ψ = R_Q *ᵥ ((P.degProjCompl * H * P) *ᵥ φ) ∧
      H *ᵥ ψ = E • ψ ∧ (φ ≠ 0 → ψ ≠ 0) := by
  set Q : Matrix n n R := P.degProjCompl
  have hP : P * P = P := hRQ.proj_idempotent
  have hQ : Q * Q = Q := Matrix.degProjCompl_mul_self_of_idempotent hP
  have hQP : Q * P = 0 := Matrix.degProjCompl_mul_of_idempotent hP
  set χ : n → R := R_Q *ᵥ ((Q * H * P) *ᵥ φ)
  set ψ : n → R := φ + χ
  have hPχ : P *ᵥ χ = 0 := by
    simp only [χ, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc, hRQ.proj_mul, Matrix.zero_mul, Matrix.zero_mulVec]
  have hQχ : Q *ᵥ χ = χ := by
    simp only [χ, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc, hRQ.degProjCompl_mul]
  have hPψ : P *ᵥ ψ = φ := by
    rw [Matrix.mulVec_add, hφ, hPχ, add_zero]
  have hQψ : Q *ᵥ ψ = χ := by
    rw [Matrix.mulVec_add, ← hφ, Matrix.mulVec_mulVec, hQP, Matrix.zero_mulVec, zero_add, hQχ]
  refine ⟨hPψ, hQψ, ?_, ?_⟩
  · rw [eigenvector_iff_partitioned hP, hPψ, hQψ]
    constructor
    · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP,
        Matrix.sub_mulVec, Matrix.smul_mulVec, hφ]
      rw [feshbachEffProj_def, Matrix.add_mulVec] at heff
      rw [sub_add_eq_add_sub, sub_eq_zero]
      simpa only [χ, Matrix.mulVec_mulVec, Matrix.mul_assoc] using heff
    · have hQsub := proj_sub_smul_proj_eq (H := H) hQ E
      rw [hQsub, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec χ, hQχ]
      have hEQ : (E • 1 - Q * H * Q) *ᵥ χ = (Q * H * P) *ᵥ φ := by
        simp only [χ, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRQ.sub_mul_eq_degProjCompl]
        change (Q * Q * H * P) *ᵥ φ = (Q * H * P) *ᵥ φ
        rw [hQ]
      rw [hEQ, add_neg_cancel]
  · intro hne hψ0
    apply hne
    rw [← hPψ, hψ0, Matrix.mulVec_zero]

/-- **Full Feshbach–Löwdin isospectral equivalence**:
for fixed energy `E` off the spectrum of `Q * H * Q` (witnessed by `IsReducedResolvent`),
eigenvectors of `H` at `E` correspond bijectively to `P`-subspace eigenvectors of
`feshbachEffProj P H R_Q` at `E`, preserving nonvanishing. -/
def eigenspaceEquivFeshbachEffProj {P H R_Q : Matrix n n R} {E : R}
    (hRQ : Matrix.IsReducedResolvent P (P.degProjCompl * H * P.degProjCompl) E R_Q) :
    {ψ : n → R // H *ᵥ ψ = E • ψ} ≃
      {φ : n → R // P *ᵥ φ = φ ∧ feshbachEffProj P H R_Q *ᵥ φ = E • φ} where
  toFun ψ := ⟨P *ᵥ ψ.1, by rw [Matrix.mulVec_mulVec, hRQ.proj_idempotent],
    (feshbachEffProj_mulVec_of_eigenvector hRQ ψ.2).1⟩
  invFun φ := ⟨φ.1 + R_Q *ᵥ ((P.degProjCompl * H * P) *ᵥ φ.1),
    (eigenvector_of_feshbachEffProj_mulVec hRQ φ.2.1 φ.2.2).2.2.1⟩
  left_inv ψ := by
    ext i
    have hq := q_proj_eigenvector_eq hRQ ψ.2
    have hsum := Matrix.mulVec_add_degProjCompl_mulVec P ψ.1
    change (P *ᵥ ψ.1 + R_Q *ᵥ ((P.degProjCompl * H * P) *ᵥ (P *ᵥ ψ.1))) i = ψ.1 i
    rw [← hq]
    exact congrFun hsum i
  right_inv φ := by
    ext i
    exact congrFun (eigenvector_of_feshbachEffProj_mulVec hRQ φ.2.1 φ.2.2).1 i

@[simp]
theorem eigenspaceEquivFeshbachEffProj_apply {P H R_Q : Matrix n n R} {E : R}
    (hRQ : Matrix.IsReducedResolvent P (P.degProjCompl * H * P.degProjCompl) E R_Q)
    (ψ : {ψ : n → R // H *ᵥ ψ = E • ψ}) :
    (eigenspaceEquivFeshbachEffProj hRQ ψ).1 = P *ᵥ ψ.1 := by rfl

@[simp]
theorem eigenspaceEquivFeshbachEffProj_symm_apply {P H R_Q : Matrix n n R} {E : R}
    (hRQ : Matrix.IsReducedResolvent P (P.degProjCompl * H * P.degProjCompl) E R_Q)
    (φ : {φ : n → R // P *ᵥ φ = φ ∧ feshbachEffProj P H R_Q *ᵥ φ = E • φ}) :
    ((eigenspaceEquivFeshbachEffProj hRQ).symm φ).1 =
      φ.1 + R_Q *ᵥ ((P.degProjCompl * H * P) *ᵥ φ.1) := by rfl

/-- Existence equivalence of nontrivial eigenvectors at energy `E`. -/
theorem eigenvector_iff_feshbachEffProj {P H R_Q : Matrix n n R} {E : R}
    (hRQ : Matrix.IsReducedResolvent P (P.degProjCompl * H * P.degProjCompl) E R_Q) :
    (∃ ψ : n → R, ψ ≠ 0 ∧ H *ᵥ ψ = E • ψ) ↔
      ∃ φ : n → R, φ ≠ 0 ∧ P *ᵥ φ = φ ∧ feshbachEffProj P H R_Q *ᵥ φ = E • φ := by
  constructor
  · rintro ⟨ψ, hψ, heig⟩
    exact ⟨P *ᵥ ψ, (feshbachEffProj_mulVec_of_eigenvector hRQ heig).2 hψ,
      by rw [Matrix.mulVec_mulVec, hRQ.proj_idempotent],
      (feshbachEffProj_mulVec_of_eigenvector hRQ heig).1⟩
  · rintro ⟨φ, hφ, hPφ, heff⟩
    have h := eigenvector_of_feshbachEffProj_mulVec hRQ hPφ heff
    exact ⟨_, h.2.2.2 hφ, h.2.2.1⟩

end AbstractProjector

/-! ### 2. Partitioned block-matrix specialization (`Matrix.fromBlocks`) -/

section BlockMatrix

/-- The block model-space projector `fromBlocks 1 0 0 0` on `m ⊕ k`. -/
def blockProjector (m k R : Type*) [DecidableEq m] [Zero R] [One R] :
    Matrix (m ⊕ k) (m ⊕ k) R :=
  fromBlocks 1 0 0 0

/-- Definitional expansion of `blockProjector`. -/
theorem blockProjector_def (m k R : Type*) [DecidableEq m] [Zero R] [One R] :
    blockProjector m k R = fromBlocks 1 0 0 0 := by rfl

/-- `blockProjector` is idempotent. -/
@[simp]
theorem blockProjector_mul_self (m k R : Type*) [Fintype m] [Fintype k]
    [DecidableEq m] [NonAssocSemiring R] :
    blockProjector m k R * blockProjector m k R = blockProjector m k R := by
  simp [blockProjector_def, fromBlocks_multiply]

/-- The complement of `blockProjector` is `fromBlocks 0 0 0 1`. -/
@[simp]
theorem degProjCompl_blockProjector (m k R : Type*)
    [DecidableEq m] [DecidableEq k] [Ring R] :
    (blockProjector m k R).degProjCompl = fromBlocks 0 0 0 1 := by
  rw [Matrix.degProjCompl_def, blockProjector_def, ← fromBlocks_one]
  ext x y
  rcases x with i | i <;> rcases y with j | j <;> simp [Matrix.one_apply]

/-- The block `Q`-resolvent `fromBlocks 0 0 0 (E • 1 - D)⁻¹` on `m ⊕ k`. -/
noncomputable def blockQResolvent {m k R : Type*} [Fintype k] [DecidableEq k] [CommRing R]
    (D : Matrix k k R) (E : R) : Matrix (m ⊕ k) (m ⊕ k) R :=
  fromBlocks 0 0 0 (E • 1 - D)⁻¹

/-- Definitional expansion of `blockQResolvent`. -/
theorem blockQResolvent_def {m k R : Type*} [Fintype k] [DecidableEq k] [CommRing R]
    (D : Matrix k k R) (E : R) :
    blockQResolvent (m := m) D E = fromBlocks 0 0 0 (E • 1 - D)⁻¹ := by rfl

/-- The Feshbach effective `m × m` Hamiltonian
`H_{eff}(E) = A + B * (E • 1 - D)⁻¹ * C` for `H = fromBlocks A B C D`. -/
noncomputable def blockFeshbachEff {m k R : Type*} [Fintype k] [DecidableEq k] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R)
    (D : Matrix k k R) (E : R) : Matrix m m R :=
  A + B * (E • 1 - D)⁻¹ * C

/-- Definitional expansion of `blockFeshbachEff`. -/
theorem blockFeshbachEff_def {m k R : Type*} [Fintype k] [DecidableEq k] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R)
    (D : Matrix k k R) (E : R) :
    blockFeshbachEff A B C D E = A + B * (E • 1 - D)⁻¹ * C := by rfl

/-- When `E • 1 - D` is invertible, `blockQResolvent D E` is the reduced `Q`-resolvent of
`Q * H * Q` at energy `E`. -/
theorem isReducedResolvent_blockQResolvent {m k R : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R) {D : Matrix k k R} {E : R}
    (hD : IsUnit (E • 1 - D)) :
    Matrix.IsReducedResolvent (blockProjector m k R)
      ((blockProjector m k R).degProjCompl * fromBlocks A B C D *
        (blockProjector m k R).degProjCompl) E (blockQResolvent D E) := by
  have hdet : IsUnit (E • 1 - D).det := (isUnit_iff_isUnit_det _).mp hD
  have hQ : (blockProjector m k R).degProjCompl * fromBlocks A B C D *
      (blockProjector m k R).degProjCompl = fromBlocks 0 0 0 D := by
    simp [fromBlocks_multiply]
  have hsub : E • (1 : Matrix (m ⊕ k) (m ⊕ k) R) - fromBlocks 0 0 0 D =
      fromBlocks (E • 1) 0 0 (E • 1 - D) := by
    rw [← fromBlocks_one, fromBlocks_smul]
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> simp
  have hcompl : (1 : Matrix (m ⊕ k) (m ⊕ k) R) - blockProjector m k R = fromBlocks 0 0 0 1 := by
    rw [← Matrix.degProjCompl_def, degProjCompl_blockProjector]
  rw [hQ, Matrix.isReducedResolvent_iff, hsub, hcompl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [blockQResolvent_def, blockProjector_def, fromBlocks_multiply]
  · simp [blockQResolvent_def, blockProjector_def, fromBlocks_multiply]
  · simp [blockQResolvent_def, fromBlocks_multiply, nonsing_inv_mul _ hdet]
  · simp [blockQResolvent_def, fromBlocks_multiply, mul_nonsing_inv _ hdet]

/-- `feshbachEffProj` for `fromBlocks A B C D` restricts identically to `blockFeshbachEff A B C D E`
in the upper-left `(m, m)` block. -/
theorem feshbachEffProj_fromBlocks {m k R : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R)
    (D : Matrix k k R) (E : R) :
    feshbachEffProj (blockProjector m k R) (fromBlocks A B C D) (blockQResolvent D E) =
      fromBlocks (blockFeshbachEff A B C D E) 0 0 0 := by
  rw [feshbachEffProj_def, degProjCompl_blockProjector, blockProjector_def, blockQResolvent_def]
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
    Matrix.mul_one, add_zero, zero_add]
  rw [fromBlocks_add, blockFeshbachEff_def]
  simp

/-- **Block Feshbach–Löwdin eigenvalue equivalence**: when `IsUnit (E • 1 - D)`,
`(fromBlocks A B C D) *ᵥ (Sum.elim φ χ) = E • (Sum.elim φ χ)` if and only if
`blockFeshbachEff A B C D E *ᵥ φ = E • φ` and `χ = (E • 1 - D)⁻¹ *ᵥ (C *ᵥ φ)`. -/
theorem fromBlocks_mulVec_eq_smul_iff {m k R : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R)
    {D : Matrix k k R} {E : R} (hD : IsUnit (E • 1 - D)) (φ : m → R) (χ : k → R) :
    fromBlocks A B C D *ᵥ Sum.elim φ χ = E • Sum.elim φ χ ↔
      blockFeshbachEff A B C D E *ᵥ φ = E • φ ∧ χ = (E • 1 - D)⁻¹ *ᵥ (C *ᵥ φ) := by
  have hdet : IsUnit (E • 1 - D).det := (isUnit_iff_isUnit_det _).mp hD
  have hmul : fromBlocks A B C D *ᵥ Sum.elim φ χ = E • Sum.elim φ χ ↔
      A *ᵥ φ + B *ᵥ χ = E • φ ∧ C *ᵥ φ + D *ᵥ χ = E • χ := by
    rw [fromBlocks_mulVec]
    have hsm : E • Sum.elim φ χ = Sum.elim (E • φ) (E • χ) := by
      ext x; cases x <;> rfl
    rw [hsm]
    constructor
    · intro h
      exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
    · rintro ⟨h1, h2⟩
      ext x
      cases x with
      | inl i => exact congrFun h1 i
      | inr j => exact congrFun h2 j
  have hrow2 : C *ᵥ φ + D *ᵥ χ = E • χ ↔ χ = (E • 1 - D)⁻¹ *ᵥ (C *ᵥ φ) := by
    have hsub : (E • 1 - D) *ᵥ χ = E • χ - D *ᵥ χ := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    constructor
    · intro h
      have h1 : (E • 1 - D) *ᵥ χ = C *ᵥ φ := by
        rw [hsub, ← h, add_sub_cancel_right]
      calc
        χ = ((E • 1 - D)⁻¹ * (E • 1 - D)) *ᵥ χ := by
          rw [nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = (E • 1 - D)⁻¹ *ᵥ (C *ᵥ φ) := by rw [← Matrix.mulVec_mulVec, h1]
    · intro h
      have h1 : (E • 1 - D) *ᵥ χ = C *ᵥ φ := by
        rw [h, Matrix.mulVec_mulVec, mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      rw [hsub, sub_eq_iff_eq_add] at h1
      exact h1.symm
  rw [hmul]
  constructor
  · rintro ⟨h1, h2⟩
    have hχ := hrow2.mp h2
    refine ⟨?_, hχ⟩
    rw [blockFeshbachEff_def, Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hχ, h1]
  · rintro ⟨h1, hχ⟩
    refine ⟨?_, hrow2.mpr hχ⟩
    rw [blockFeshbachEff_def, Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hχ] at h1
    exact h1

/-- **Schur-complement characteristic polynomial factorization**: when `IsUnit (E • 1 - D)`,
`(E • 1 - fromBlocks A B C D).det = (E • 1 - D).det * (E • 1 - blockFeshbachEff A B C D E).det`. -/
theorem det_smul_one_sub_fromBlocks {m k R : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] [CommRing R]
    (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R)
    {D : Matrix k k R} {E : R} (hD : IsUnit (E • 1 - D)) :
    (E • 1 - fromBlocks A B C D).det =
      (E • 1 - D).det * (E • 1 - blockFeshbachEff A B C D E).det := by
  have hdet : IsUnit (E • 1 - D).det := (isUnit_iff_isUnit_det _).mp hD
  let _ : Invertible (E • 1 - D) := Matrix.invertibleOfIsUnitDet (E • 1 - D) hdet
  have hsub : E • (1 : Matrix (m ⊕ k) (m ⊕ k) R) - fromBlocks A B C D =
      fromBlocks (E • 1 - A) (-B) (-C) (E • 1 - D) := by
    rw [← fromBlocks_one, fromBlocks_smul]
    ext x y
    rcases x with i | i <;> rcases y with j | j <;> simp
  rw [hsub, Matrix.det_fromBlocks₂₂]
  have hschur : E • 1 - A - -B * ⅟(E • 1 - D) * -C = E • 1 - blockFeshbachEff A B C D E := by
    rw [blockFeshbachEff_def, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
      ← invOf_eq_nonsing_inv]
    abel
  rw [hschur, mul_comm]

end BlockMatrix

/-! ### 3. Doorway-state-mediated decoupling -/

section DoorwayDecoupling

section AbstractDoorway

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **Doorway-state simplification of the Feshbach effective Hamiltonian**:
if `P = P_minus + D` and the `P_minus` subspace is decoupled from `Q = 1 - P`
(`P_minus * H * Q = 0` and `Q * H * P_minus = 0`), then `feshbachEffProj P H R_Q` simplifies to
`P * H * P + D * H * Q * R_Q * Q * H * D`. -/
theorem feshbachEffProj_doorway_decoupled {P_minus D H R_Q : Matrix n n R}
    (hPQ : P_minus * H * (P_minus + D).degProjCompl = 0)
    (hQP : (P_minus + D).degProjCompl * H * P_minus = 0) :
    feshbachEffProj (P_minus + D) H R_Q =
      (P_minus + D) * H * (P_minus + D) +
        D * H * (P_minus + D).degProjCompl * R_Q * (P_minus + D).degProjCompl * H * D := by
  rw [feshbachEffProj_def]
  have h1 : (P_minus + D) * H * (P_minus + D).degProjCompl =
      D * H * (P_minus + D).degProjCompl := by
    rw [Matrix.add_mul, Matrix.add_mul, hPQ, zero_add]
  have h2 : (P_minus + D).degProjCompl * H * (P_minus + D) =
      (P_minus + D).degProjCompl * H * D := by
    rw [Matrix.mul_add, hQP, zero_add]
  simp only [Matrix.mul_assoc] at h1 h2 ⊢
  calc
    (P_minus + D) * (H * (P_minus + D)) +
        (P_minus + D) * (H * ((P_minus + D).degProjCompl *
          (R_Q * ((P_minus + D).degProjCompl * (H * (P_minus + D))))))
      = (P_minus + D) * (H * (P_minus + D)) +
          ((P_minus + D) * (H * (P_minus + D).degProjCompl)) *
            (R_Q * ((P_minus + D).degProjCompl * (H * (P_minus + D)))) := by
        simp only [Matrix.mul_assoc]
    _ = (P_minus + D) * (H * (P_minus + D)) +
          (D * (H * (P_minus + D).degProjCompl)) *
            (R_Q * ((P_minus + D).degProjCompl * (H * D))) := by
        rw [h1, h2]
    _ = (P_minus + D) * (H * (P_minus + D)) +
          D * (H * ((P_minus + D).degProjCompl *
            (R_Q * ((P_minus + D).degProjCompl * (H * D))))) := by
        simp only [Matrix.mul_assoc]

end AbstractDoorway

section ConcreteDoorway

variable {M_minus K : ℕ} {R : Type*} [CommRing R]

/-- The 1-dimensional doorway index `Fin.last M_minus` in `Fin (M_minus + 1)`. -/
def doorwayIdx (M_minus : ℕ) : Fin (M_minus + 1) := Fin.last M_minus

/-- Definitional expansion of `doorwayIdx`. -/
theorem doorwayIdx_def (M_minus : ℕ) : doorwayIdx M_minus = Fin.last M_minus := by rfl

/-- Doorway-state decoupling predicate on off-diagonal blocks `B` (`P → Q`) and `C` (`Q → P`):
all couplings for model-space states outside `doorwayIdx M_minus` vanish. -/
def IsDoorwayCoupled (B : Matrix (Fin (M_minus + 1)) (Fin K) R)
    (C : Matrix (Fin K) (Fin (M_minus + 1)) R) : Prop :=
  (∀ i ≠ doorwayIdx M_minus, ∀ k : Fin K, B i k = 0) ∧
    (∀ k : Fin K, ∀ j ≠ doorwayIdx M_minus, C k j = 0)

/-- Definitional expansion of `IsDoorwayCoupled`. -/
theorem isDoorwayCoupled_iff {B : Matrix (Fin (M_minus + 1)) (Fin K) R}
    {C : Matrix (Fin K) (Fin (M_minus + 1)) R} :
    IsDoorwayCoupled B C ↔
      (∀ i ≠ doorwayIdx M_minus, ∀ k : Fin K, B i k = 0) ∧
      (∀ k : Fin K, ∀ j ≠ doorwayIdx M_minus, C k j = 0) := Iff.rfl

/-- The energy-dependent self-energy term at doorway index `Fin.last M_minus`:
`[H Q (E - Q H Q)⁻¹ Q H]_{MM}`. -/
noncomputable def doorwaySelfEnergy (B : Matrix (Fin (M_minus + 1)) (Fin K) R)
    (C : Matrix (Fin K) (Fin (M_minus + 1)) R) (D : Matrix (Fin K) (Fin K) R) (E : R) : R :=
  (B * (E • 1 - D)⁻¹ * C) (doorwayIdx M_minus) (doorwayIdx M_minus)

/-- Definitional expansion of `doorwaySelfEnergy`. -/
theorem doorwaySelfEnergy_def (B : Matrix (Fin (M_minus + 1)) (Fin K) R)
    (C : Matrix (Fin K) (Fin (M_minus + 1)) R) (D : Matrix (Fin K) (Fin K) R) (E : R) :
    doorwaySelfEnergy B C D E =
      (B * (E • 1 - D)⁻¹ * C) (doorwayIdx M_minus) (doorwayIdx M_minus) := by rfl

/-- The scalar effective doorway function `\mathcal{G}(E)`:
`A_{MM} - E + [H Q (E - Q H Q)⁻¹ Q H]_{MM}`. -/
noncomputable def doorwayCornerG (A : Matrix (Fin (M_minus + 1)) (Fin (M_minus + 1)) R)
    (B : Matrix (Fin (M_minus + 1)) (Fin K) R) (C : Matrix (Fin K) (Fin (M_minus + 1)) R)
    (D : Matrix (Fin K) (Fin K) R) (E : R) : R :=
  A (doorwayIdx M_minus) (doorwayIdx M_minus) - E + doorwaySelfEnergy B C D E

/-- Definitional expansion of `doorwayCornerG`. -/
theorem doorwayCornerG_def (A : Matrix (Fin (M_minus + 1)) (Fin (M_minus + 1)) R)
    (B : Matrix (Fin (M_minus + 1)) (Fin K) R) (C : Matrix (Fin K) (Fin (M_minus + 1)) R)
    (D : Matrix (Fin K) (Fin K) R) (E : R) :
    doorwayCornerG A B C D E =
      A (doorwayIdx M_minus) (doorwayIdx M_minus) - E + doorwaySelfEnergy B C D E := by rfl

/-- **Corner-localization of `H_{eff}(E) - E`**:
under `IsDoorwayCoupled B C`, `blockFeshbachEff A B C D E - E • 1` agrees with `A - E • 1` at
every entry except `(doorwayIdx M_minus, doorwayIdx M_minus)`, where it equals
`doorwayCornerG A B C D E`. -/
theorem blockFeshbachEff_sub_smul_apply_of_doorway
    (A : Matrix (Fin (M_minus + 1)) (Fin (M_minus + 1)) R)
    {B : Matrix (Fin (M_minus + 1)) (Fin K) R} {C : Matrix (Fin K) (Fin (M_minus + 1)) R}
    (D : Matrix (Fin K) (Fin K) R) (E : R) (hBC : IsDoorwayCoupled B C)
    (i j : Fin (M_minus + 1)) :
    (blockFeshbachEff A B C D E - E • 1) i j =
      if i = doorwayIdx M_minus ∧ j = doorwayIdx M_minus then doorwayCornerG A B C D E
      else (A - E • 1) i j := by
  classical
  have hmul : (B * (E • 1 - D)⁻¹ * C) i j =
      if i = doorwayIdx M_minus ∧ j = doorwayIdx M_minus then doorwaySelfEnergy B C D E else 0 := by
    by_cases hi : i = doorwayIdx M_minus
    · by_cases hj : j = doorwayIdx M_minus
      · simp [hi, hj, doorwaySelfEnergy_def]
      · simp only [hi, hj, and_false, ↓reduceIte, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hBC.2 k j hj, mul_zero]
    · simp only [hi, false_and, ↓reduceIte, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hB0 : (B * (E • 1 - D)⁻¹) i k = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [hBC.1 i hi r, zero_mul]
      change (B * (E • 1 - D)⁻¹) i k * C k j = 0
      rw [hB0, zero_mul]
  rw [blockFeshbachEff_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hmul]
  split_ifs with hij
  · rcases hij with ⟨rfl, rfl⟩
    rw [doorwayCornerG_def]
    change A (doorwayIdx M_minus) (doorwayIdx M_minus) + doorwaySelfEnergy B C D E -
        (E • (1 : Matrix (Fin (M_minus + 1)) (Fin (M_minus + 1)) R))
          (doorwayIdx M_minus) (doorwayIdx M_minus) =
      A (doorwayIdx M_minus) (doorwayIdx M_minus) - E + doorwaySelfEnergy B C D E
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  · rw [add_zero, Matrix.sub_apply, Matrix.smul_apply]

/-- When `B` and `C` couple exclusively between `doorwayIdx M_minus` and index `0 : Fin K` (the
tridiagonal doorway case), `doorwaySelfEnergy` reduces to the product
`B M_last 0 * (E • 1 - D)⁻¹ 0 0 * C 0 M_last`. -/
theorem doorwaySelfEnergy_of_single_channel {B : Matrix (Fin (M_minus + 1)) (Fin K) R}
    {C : Matrix (Fin K) (Fin (M_minus + 1)) R} (D : Matrix (Fin K) (Fin K) R) (E : R)
    (hB : ∀ k : Fin K, k.1 ≠ 0 → B (doorwayIdx M_minus) k = 0)
    (hC : ∀ k : Fin K, k.1 ≠ 0 → C k (doorwayIdx M_minus) = 0) :
    doorwaySelfEnergy B C D E =
      match K with
      | 0 => 0
      | _ + 1 => B (doorwayIdx M_minus) 0 * (E • 1 - D)⁻¹ 0 0 * C 0 (doorwayIdx M_minus) := by
  cases K with
  | zero =>
    rw [doorwaySelfEnergy_def, Matrix.mul_apply]
    simp
  | succ K' =>
    rw [doorwaySelfEnergy_def, Matrix.mul_apply]
    rw [Finset.sum_eq_single (0 : Fin (K' + 1))]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (K' + 1))]
      · intro r _ hr
        rw [hB r (Fin.val_ne_of_ne hr), zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro k _ hk
      rw [hC k (Fin.val_ne_of_ne hk), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

end ConcreteDoorway

end DoorwayDecoupling

end Papers.arxiv_2506_22854
