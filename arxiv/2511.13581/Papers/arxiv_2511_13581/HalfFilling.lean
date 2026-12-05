module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detlef Lehmann, "Thermodynamics of the
   Fermi-Hubbard Model through Stochastic Calculus and Girsanov Transformation",
   arXiv:2511.13581 (v1), https://arxiv.org/abs/2511.13581v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13581.SymmetryRelations
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Section 4.1, Appendix A.1–A.2, and Section 4.4: Half-Filling Symmetries & Zero-Temperature ODEs

Formalization of Section 4.1, Appendix A.1–A.2, and Section 4.4 of Lehmann (2025),
*Thermodynamics of the Fermi-Hubbard Model through Stochastic Calculus and Girsanov
Transformation* (`arXiv:2511.13581v1`):

- **Bipartite parity algebra**: closure of `IsOnMatrix` and `IsOffMatrix`, `onPart`/`offPart`
  product decompositions, and sublattice sign-conjugation `BipartitePartition.signMat`.
- **Theorem 4.1 & Constant Density Theorem** (Sec 4.1 eqs. `n4.6`–`n4.9`, `1199`–`1203`, `n4.12`,
  `4.17nn`, App A.1): `w2HalfFillingSeq`, `theorem_4_1`, `constant_density_pathwise`, and
  `constant_density_theorem` (Lieb–Loss–McCann).
- **Theorem 4.2 & Pathwise $|u|$-Invariance Remark** (Sec 4.1 eqs. `4.18nn`, `4.16n`, `4.21n`,
  `4.22n`, `4.23n`, `4.20n`, `4.24nn`, `4.25nn`, App A.2): `w1HalfFillingSeq`, `theorem_4_2_a`,
  `w1HalfFillingSeq_neg_u`, `w1ReducedEnergyW_halfFilling_neg_u`, `qConj`, `qMatC`,
  `w2HalfFillingZeroRSSeq`, `theorem_4_2_b`.
- **Section 4.4 Zero-Temperature Rescaling & Deterministic ODEs** (eqs. `1573`–`1626`, `4.37n`,
  `5.5n`, `5.11n`, `5.12n`): `w1ODEH`, `w1ODEDriftRho`, `w1ODEDriftF`, `w2ODEH`, `w2ODEDriftRho`,
  `w2ODEDriftF`, `zeroTempActionW1`, `zeroTempActionW2`, rescaling lemmas, and exact Lebesgue
  change-of-variables ratios `zeroTemp_boltzmann_rescaling_ratio_w1` / `_w2`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13581

open Matrix MeasureTheory
local notation:max "RMat " Γ:arg => Matrix (SpinSite Γ) (SpinSite Γ) ℝ
local notation "mℂ" => algebraMap ℝ ℂ

section ImportedDefAPI
variable {Γ R : Type*}
private lemma spinBlock_ofSpinBlocks_uu (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .up .up = A := rfl
private lemma spinBlock_ofSpinBlocks_ud (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .up .down = B := rfl
private lemma spinBlock_ofSpinBlocks_du (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .down .up = C := rfl
private lemma spinBlock_ofSpinBlocks_dd (A B C D : Matrix Γ Γ R) :
    spinBlock (ofSpinBlocks A B C D) .down .down = D := rfl
private lemma chiOn_def (P : BipartitePartition Γ) :
    P.chiOn = Matrix.of fun i j ↦ by classical exact if (P.isA i ↔ P.isA j) then (1 : ℝ) else 0 :=
  rfl
private lemma chiOff_def (P : BipartitePartition Γ) :
    P.chiOff = Matrix.of fun i j ↦ by classical exact if (P.isA i ↔ P.isA j) then (0 : ℝ) else 1 :=
  rfl
private lemma onPart_def (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) :
    P.onPart M = hadamard P.chiOn M := rfl
private lemma offPart_def (P : BipartitePartition Γ) (M : Matrix Γ Γ ℝ) :
    P.offPart M = hadamard P.chiOff M := rfl
private lemma w1ReducedDh_def [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (μ u εu dt : ℝ) (dx : Γ → ℝ)
    (ρOpp : Matrix Γ Γ ℝ) (σ : Spin) :
    w1ReducedDh ε μ u εu dt dx ρOpp σ =
      -(dt • (ε - μ • (1 : Matrix Γ Γ ℝ))) - ((u * dt / 2) • diagExtract ρOpp) +
        (match σ with | .up => -Real.sqrt |u| | .down => εu * Real.sqrt |u|) •
          Matrix.diagonal dx := rfl
private lemma w1ReducedStepRho_def [DecidableEq Γ] [Fintype Γ] (dh ρ F : Matrix Γ Γ ℝ) :
    w1ReducedStepRho dh ρ F = (1 / 2 : ℝ) • ((1 - F) * dh * (1 + F) - ρ * dh * ρ) := rfl
private lemma w1ReducedStepF_def [DecidableEq Γ] [Fintype Γ] (dh ρ F : Matrix Γ Γ ℝ) :
    w1ReducedStepF dh ρ F = (1 / 2 : ℝ) • ((1 - F) * dh * ρ - ρ * dh * (1 + F)) := rfl
private lemma w1ReducedStep_def [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (μ u εu dt : ℝ)
    (dx : Γ → ℝ) (S : W1SpinBlocks Γ) :
    w1ReducedStep ε μ u εu dt dx S =
      let du := w1ReducedDh ε μ u εu dt dx S.rhoDown .up
      let dd := w1ReducedDh ε μ u εu dt dx S.rhoUp .down
      ⟨S.rhoUp + w1ReducedStepRho du S.rhoUp S.fUp,
        S.rhoDown + w1ReducedStepRho dd S.rhoDown S.fDown,
        S.fUp + w1ReducedStepF du S.rhoUp S.fUp,
        S.fDown + w1ReducedStepF dd S.rhoDown S.fDown⟩ := rfl
private lemma w1ReducedSeq_zero [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (μ u εu dt : ℝ)
    (dx : ℕ → Γ → ℝ) : w1ReducedSeq ε μ u εu dt dx 0 = ⟨0, 0, 0, 0⟩ := rfl
private lemma w1ReducedSeq_succ [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (μ u εu dt : ℝ)
    (dx : ℕ → Γ → ℝ) (k : ℕ) :
    w1ReducedSeq ε μ u εu dt dx (k + 1) =
      w1ReducedStep ε μ u εu dt (dx k) (w1ReducedSeq ε μ u εu dt dx k) := rfl
private lemma w1ReducedEnergyW_def [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (μ u : ℝ)
    (ρUp ρDown : Matrix Γ Γ ℝ) :
    w1ReducedEnergyW ε μ u ρUp ρDown =
      (1 / 2 : ℝ) * Matrix.trace ((ε - μ • (1 : Matrix Γ Γ ℝ)) * (ρUp + ρDown)) +
        (u / 4) * ∑ j : Γ, ρUp j j * ρDown j j := rfl
private lemma w2ReducedDh_def [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (μ r s u εu dt : ℝ)
    (dy : Γ → ℝ) (ρ : RMat Γ) :
    w2ReducedDh ε μ r s u εu dt dy ρ =
      -(dt • h0UpperReal ε μ r s) + ((u * dt / 2) • realDRho ρ) -
        Real.sqrt |u| • ofSpinBlocks 0 (Matrix.diagonal dy) (εu • Matrix.diagonal dy) 0 := rfl
private lemma w2ReducedStepRho_def [DecidableEq Γ] [Fintype Γ] (u dt : ℝ) (dh ρ F : RMat Γ) :
    w2ReducedStepRho u dt dh ρ F =
      let Ft := swapP * F * swapP
      (1 / 2 : ℝ) • ((1 - F) * dh * (1 + Ft) - ρ * dhᵀ * ρ) -
        (u * dt / 4) • ((1 - F) * realDF F * ρ + ρ * realDF F * (1 + Ft)) := rfl
private lemma w2ReducedStepF_def [DecidableEq Γ] [Fintype Γ] (u dt : ℝ) (dh ρ F : RMat Γ) :
    w2ReducedStepF u dt dh ρ F =
      (1 / 2 : ℝ) • ((1 - F) * dh * ρᵀ - ρ * dhᵀ * (1 + F)) -
        (u * dt / 4) • ((1 - F) * realDF F * (1 + F) + ρ * realDF F * ρᵀ) := rfl
private lemma w2ReducedStep_def [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s u εu dt : ℝ) (dy : Γ → ℝ) (S : W2SpinPair Γ) :
    w2ReducedStep ε μ r s u εu dt dy S =
      let dh := w2ReducedDh ε μ r s u εu dt dy S.rho
      ⟨S.rho + w2ReducedStepRho u dt dh S.rho S.f,
        S.f + w2ReducedStepF u dt dh S.rho S.f⟩ := rfl
private lemma w2ReducedSeq_zero [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s u εu dt : ℝ) (dy : ℕ → Γ → ℝ) :
    w2ReducedSeq ε μ r s u εu dt dy 0 = ⟨0, 0⟩ := rfl
private lemma w2ReducedSeq_succ [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (μ r s u εu dt : ℝ) (dy : ℕ → Γ → ℝ) (k : ℕ) :
    w2ReducedSeq ε μ r s u εu dt dy (k + 1) =
      w2ReducedStep ε μ r s u εu dt (dy k) (w2ReducedSeq ε μ r s u εu dt dy k) := rfl
private lemma realEnergyW_def [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (μ r s u : ℝ)
    (ρ Fa Fb : RMat Γ) :
    realEnergyW ε μ r s u ρ Fa Fb =
      (1 / 2 : ℝ) * Matrix.trace ((ε - μ • (1 : Matrix Γ Γ ℝ)) *
          (spinBlock ρ .up .up + spinBlock ρ .down .down) +
          (s + r) • spinBlock ρ .down .up + (s - r) • spinBlock ρ .up .down) +
        (u / 4) * ∑ j : Γ, (spinBlock ρ .up .up j j * spinBlock ρ .down .down j j -
          spinBlock ρ .up .down j j * spinBlock ρ .down .up j j +
          spinBlock Fa .up .down j j * spinBlock Fb .up .down j j) := rfl
end ImportedDefAPI

section BipartiteParityAlgebra
variable {Γ : Type*} (P : BipartitePartition Γ)

theorem BipartitePartition.isOffMatrix_iff_isBipartiteHopping (ε : Matrix Γ Γ ℝ) :
    P.IsOffMatrix ε ↔ P.IsBipartiteHopping ε := Iff.rfl
theorem BipartitePartition.isOnMatrix_zero : P.IsOnMatrix (0 : Matrix Γ Γ ℝ) := fun _ _ _ ↦ rfl
theorem BipartitePartition.isOffMatrix_zero : P.IsOffMatrix (0 : Matrix Γ Γ ℝ) := fun _ _ _ ↦ rfl
theorem BipartitePartition.isOnMatrix_add {A B : Matrix Γ Γ ℝ}
    (hA : P.IsOnMatrix A) (hB : P.IsOnMatrix B) : P.IsOnMatrix (A + B) :=
  fun i j h ↦ by simp [hA i j h, hB i j h]
theorem BipartitePartition.isOffMatrix_add {A B : Matrix Γ Γ ℝ}
    (hA : P.IsOffMatrix A) (hB : P.IsOffMatrix B) : P.IsOffMatrix (A + B) :=
  fun i j h ↦ by simp [hA i j h, hB i j h]
theorem BipartitePartition.isOnMatrix_sub {A B : Matrix Γ Γ ℝ}
    (hA : P.IsOnMatrix A) (hB : P.IsOnMatrix B) : P.IsOnMatrix (A - B) :=
  fun i j h ↦ by simp [hA i j h, hB i j h]
theorem BipartitePartition.isOffMatrix_sub {A B : Matrix Γ Γ ℝ}
    (hA : P.IsOffMatrix A) (hB : P.IsOffMatrix B) : P.IsOffMatrix (A - B) :=
  fun i j h ↦ by simp [hA i j h, hB i j h]
theorem BipartitePartition.isOnMatrix_neg {A : Matrix Γ Γ ℝ} (hA : P.IsOnMatrix A) :
    P.IsOnMatrix (-A) := fun i j h ↦ by simp [hA i j h]
theorem BipartitePartition.isOffMatrix_neg {A : Matrix Γ Γ ℝ} (hA : P.IsOffMatrix A) :
    P.IsOffMatrix (-A) := fun i j h ↦ by simp [hA i j h]
theorem BipartitePartition.isOnMatrix_smul (c : ℝ) {A : Matrix Γ Γ ℝ} (hA : P.IsOnMatrix A) :
    P.IsOnMatrix (c • A) := fun i j h ↦ by simp [hA i j h]
theorem BipartitePartition.isOffMatrix_smul (c : ℝ) {A : Matrix Γ Γ ℝ} (hA : P.IsOffMatrix A) :
    P.IsOffMatrix (c • A) := fun i j h ↦ by simp [hA i j h]
theorem BipartitePartition.isOffMatrix_diag_eq_zero {M : Matrix Γ Γ ℝ}
    (hM : P.IsOffMatrix M) (j : Γ) : M j j = 0 := hM j j Iff.rfl
theorem BipartitePartition.isOnMatrix_diagExtract [DecidableEq Γ] (M : Matrix Γ Γ ℝ) :
    P.IsOnMatrix (diagExtract M) := P.isOnMatrix_diagonal (fun j ↦ M j j)

theorem BipartitePartition.onPart_apply (M : Matrix Γ Γ ℝ) (i j : Γ) :
    P.onPart M i j = by classical exact if (P.isA i ↔ P.isA j) then M i j else 0 := by
  classical by_cases h : P.isA i ↔ P.isA j <;> simp [onPart_def, chiOn_def, h]
theorem BipartitePartition.offPart_apply (M : Matrix Γ Γ ℝ) (i j : Γ) :
    P.offPart M i j = by classical exact if (P.isA i ↔ P.isA j) then 0 else M i j := by
  classical by_cases h : P.isA i ↔ P.isA j <;> simp [offPart_def, chiOff_def, h]
theorem BipartitePartition.isOnMatrix_onPart (M : Matrix Γ Γ ℝ) : P.IsOnMatrix (P.onPart M) := by
  classical intro i j hij; simp [P.onPart_apply, hij]
theorem BipartitePartition.isOffMatrix_offPart (M : Matrix Γ Γ ℝ) :
    P.IsOffMatrix (P.offPart M) := by classical intro i j hij; simp [P.offPart_apply, hij]
theorem BipartitePartition.onPart_eq_zero_of_isOff {M : Matrix Γ Γ ℝ} (h : P.IsOffMatrix M) :
    P.onPart M = 0 := (P.isOffMatrix_iff_onPart_eq_zero M).mp h
theorem BipartitePartition.offPart_eq_zero_of_isOn {M : Matrix Γ Γ ℝ} (h : P.IsOnMatrix M) :
    P.offPart M = 0 := (P.isOnMatrix_iff_offPart_eq_zero M).mp h
theorem BipartitePartition.onPart_eq_self_of_isOn {M : Matrix Γ Γ ℝ} (h : P.IsOnMatrix M) :
    P.onPart M = M := by
  have h1 := P.onPart_add_offPart M; rw [P.offPart_eq_zero_of_isOn h, add_zero] at h1; exact h1
theorem BipartitePartition.offPart_eq_self_of_isOff {M : Matrix Γ Γ ℝ} (h : P.IsOffMatrix M) :
    P.offPart M = M := by
  have h1 := P.onPart_add_offPart M; rw [P.onPart_eq_zero_of_isOff h, zero_add] at h1; exact h1
theorem BipartitePartition.onPart_zero : P.onPart (0 : Matrix Γ Γ ℝ) = 0 :=
  P.onPart_eq_zero_of_isOff P.isOffMatrix_zero
theorem BipartitePartition.offPart_zero : P.offPart (0 : Matrix Γ Γ ℝ) = 0 :=
  P.offPart_eq_zero_of_isOn P.isOnMatrix_zero
theorem BipartitePartition.onPart_add (A B : Matrix Γ Γ ℝ) :
    P.onPart (A + B) = P.onPart A + P.onPart B := by ext i j; simp [onPart_def, mul_add]
theorem BipartitePartition.offPart_add (A B : Matrix Γ Γ ℝ) :
    P.offPart (A + B) = P.offPart A + P.offPart B := by ext i j; simp [offPart_def, mul_add]
theorem BipartitePartition.onPart_sub (A B : Matrix Γ Γ ℝ) :
    P.onPart (A - B) = P.onPart A - P.onPart B := by ext i j; simp [onPart_def, mul_sub]
theorem BipartitePartition.offPart_sub (A B : Matrix Γ Γ ℝ) :
    P.offPart (A - B) = P.offPart A - P.offPart B := by ext i j; simp [offPart_def, mul_sub]
theorem BipartitePartition.onPart_neg (A : Matrix Γ Γ ℝ) : P.onPart (-A) = -P.onPart A := by
  ext i j; simp [onPart_def]
theorem BipartitePartition.offPart_neg (A : Matrix Γ Γ ℝ) : P.offPart (-A) = -P.offPart A := by
  ext i j; simp [offPart_def]
theorem BipartitePartition.onPart_smul (c : ℝ) (A : Matrix Γ Γ ℝ) :
    P.onPart (c • A) = c • P.onPart A := by ext i j; simp [onPart_def]; ring
theorem BipartitePartition.offPart_smul (c : ℝ) (A : Matrix Γ Γ ℝ) :
    P.offPart (c • A) = c • P.offPart A := by ext i j; simp [offPart_def]; ring
theorem BipartitePartition.onPart_transpose (A : Matrix Γ Γ ℝ) :
    P.onPart Aᵀ = (P.onPart A)ᵀ := by
  classical ext i j; simp only [Matrix.transpose_apply, P.onPart_apply]; split_ifs <;> tauto
theorem BipartitePartition.offPart_transpose (A : Matrix Γ Γ ℝ) :
    P.offPart Aᵀ = (P.offPart A)ᵀ := by
  classical ext i j; simp only [Matrix.transpose_apply, P.offPart_apply]; split_ifs <;> tauto
theorem BipartitePartition.onPart_diagonal [DecidableEq Γ] (d : Γ → ℝ) :
    P.onPart (Matrix.diagonal d) = Matrix.diagonal d :=
  P.onPart_eq_self_of_isOn (P.isOnMatrix_diagonal d)
theorem BipartitePartition.offPart_diagonal [DecidableEq Γ] (d : Γ → ℝ) :
    P.offPart (Matrix.diagonal d) = 0 := P.offPart_eq_zero_of_isOn (P.isOnMatrix_diagonal d)
theorem BipartitePartition.onPart_one [DecidableEq Γ] :
    P.onPart (1 : Matrix Γ Γ ℝ) = 1 := P.onPart_eq_self_of_isOn P.isOnMatrix_one
theorem BipartitePartition.offPart_one [DecidableEq Γ] :
    P.offPart (1 : Matrix Γ Γ ℝ) = 0 := P.offPart_eq_zero_of_isOn P.isOnMatrix_one
theorem BipartitePartition.diagExtract_onPart [DecidableEq Γ] (M : Matrix Γ Γ ℝ) :
    diagExtract (P.onPart M) = diagExtract M := by
  classical ext i j; by_cases h : i = j <;> simp [diagExtract_apply, P.onPart_apply, h]

/-- Sublattice sign matrix $\sigma = \mathrm{diag}(+1 \text{ on } \Gamma_A,
-1 \text{ on } \Gamma_B)$ implementing the $\mathbb{Z}/2\mathbb{Z}$ bipartite grading. -/
noncomputable def BipartitePartition.signMat [DecidableEq Γ] : Matrix Γ Γ ℝ :=
  Matrix.diagonal fun i ↦ by classical exact if P.isA i then (1 : ℝ) else -1

theorem BipartitePartition.signMat_transpose [DecidableEq Γ] : P.signMatᵀ = P.signMat :=
  Matrix.diagonal_transpose _
theorem BipartitePartition.signMat_mul_self [DecidableEq Γ] [Fintype Γ] :
    P.signMat * P.signMat = 1 := by
  classical rw [BipartitePartition.signMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; by_cases h : P.isA i <;> simp [h]
theorem BipartitePartition.signMat_conj_eq_onPart_sub_offPart [DecidableEq Γ] [Fintype Γ]
    (M : Matrix Γ Γ ℝ) : P.signMat * M * P.signMat = P.onPart M - P.offPart M := by
  classical ext i j
  simp only [BipartitePartition.signMat, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.sub_apply, P.onPart_apply, P.offPart_apply]
  by_cases hi : P.isA i <;> by_cases hj : P.isA j <;> simp [hi, hj]
theorem BipartitePartition.isOnMatrix_iff_signMat_conj [DecidableEq Γ] [Fintype Γ]
    (M : Matrix Γ Γ ℝ) : P.IsOnMatrix M ↔ P.signMat * M * P.signMat = M := by
  rw [P.isOnMatrix_iff_offPart_eq_zero, P.signMat_conj_eq_onPart_sub_offPart]
  constructor
  · intro h; have h1 := P.onPart_add_offPart M; rw [h, add_zero] at h1; rw [h, sub_zero, h1]
  · intro h; have h1 := P.onPart_add_offPart M
    ext i j; have h2 := congr_fun (congr_fun h i) j; have h3 := congr_fun (congr_fun h1 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply] at h2 h3; simp only [Matrix.zero_apply]; linarith
theorem BipartitePartition.isOffMatrix_iff_signMat_conj [DecidableEq Γ] [Fintype Γ]
    (M : Matrix Γ Γ ℝ) : P.IsOffMatrix M ↔ P.signMat * M * P.signMat = -M := by
  rw [P.isOffMatrix_iff_onPart_eq_zero, P.signMat_conj_eq_onPart_sub_offPart]
  constructor
  · intro h; have h1 := P.onPart_add_offPart M; rw [h, zero_add] at h1; rw [h, zero_sub, h1]
  · intro h; have h1 := P.onPart_add_offPart M
    ext i j; have h2 := congr_fun (congr_fun h i) j; have h3 := congr_fun (congr_fun h1 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply] at h2 h3
    simp only [Matrix.zero_apply]; linarith

private lemma bipartite_mul_split [Fintype Γ] (A B : Matrix Γ Γ ℝ) :
    A * B = (P.onPart A * P.onPart B + P.offPart A * P.offPart B) +
        (P.onPart A * P.offPart B + P.offPart A * P.onPart B) ∧
      P.IsOnMatrix (P.onPart A * P.onPart B + P.offPart A * P.offPart B) ∧
      P.IsOffMatrix (P.onPart A * P.offPart B + P.offPart A * P.onPart B) := by
  refine ⟨?_, P.isOnMatrix_add (P.onPart_mul_onPart (P.isOnMatrix_onPart A) (P.isOnMatrix_onPart B))
      (P.offPart_mul_offPart (P.isOffMatrix_offPart A) (P.isOffMatrix_offPart B)),
    P.isOffMatrix_add (P.onPart_mul_offPart (P.isOnMatrix_onPart A) (P.isOffMatrix_offPart B))
      (P.offPart_mul_onPart (P.isOffMatrix_offPart A) (P.isOnMatrix_onPart B))⟩
  conv_lhs => rw [← P.onPart_add_offPart A, ← P.onPart_add_offPart B]
  simp only [Matrix.add_mul, Matrix.mul_add]; abel

theorem BipartitePartition.onPart_mul [Fintype Γ] (A B : Matrix Γ Γ ℝ) :
    P.onPart (A * B) = P.onPart A * P.onPart B + P.offPart A * P.offPart B := by
  obtain ⟨h1, hOn, hOff⟩ := bipartite_mul_split P A B
  rw [h1, P.onPart_add, P.onPart_eq_self_of_isOn hOn, P.onPart_eq_zero_of_isOff hOff, add_zero]
theorem BipartitePartition.offPart_mul [Fintype Γ] (A B : Matrix Γ Γ ℝ) :
    P.offPart (A * B) = P.onPart A * P.offPart B + P.offPart A * P.onPart B := by
  obtain ⟨h1, hOn, hOff⟩ := bipartite_mul_split P A B
  rw [h1, P.offPart_add, P.offPart_eq_zero_of_isOn hOn, P.offPart_eq_self_of_isOff hOff, zero_add]
theorem BipartitePartition.trace_mul_eq_trace_mul_offPart [Fintype Γ] {ε : Matrix Γ Γ ℝ}
    (hε : P.IsOffMatrix ε) (M : Matrix Γ Γ ℝ) :
    Matrix.trace (ε * M) = Matrix.trace (ε * P.offPart M) := by
  have hOff : P.IsOffMatrix (ε * P.onPart M) := P.offPart_mul_onPart hε (P.isOnMatrix_onPart M)
  have htr0 : Matrix.trace (ε * P.onPart M) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ P.isOffMatrix_diag_eq_zero hOff j
  conv_lhs => rw [← P.onPart_add_offPart M]
  rw [Matrix.mul_add, Matrix.trace_add, htr0, zero_add]
end BipartiteParityAlgebra

section Theorem4_1
variable {Γ : Type*}

/-- Simplified $w_2 = 1$ half-filling increment $dh$. -/
noncomputable def w2HalfFillingDh [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (r s u εu dt : ℝ)
    (dy : Γ → ℝ) (ρ : RMat Γ) : RMat Γ :=
  -(dt • h0UpperReal ε 0 r s) +
    ((u * dt / 2) • ofSpinBlocks 0 (diagExtract (spinBlock ρ .down .up))
      (diagExtract (spinBlock ρ .up .down)) 0) -
    Real.sqrt |u| • ofSpinBlocks 0 (Matrix.diagonal dy) (εu • Matrix.diagonal dy) 0

/-- Simplified $w_2 = 1$ half-filling density increment $d\rho$ with $DF = 0$. -/
noncomputable def w2HalfFillingStepRho [DecidableEq Γ] [Fintype Γ] (dh ρ F : RMat Γ) : RMat Γ :=
  let Ft := swapP * F * swapP
  (1 / 2 : ℝ) • ((1 - F) * dh * (1 + Ft) - ρ * dhᵀ * ρ)

/-- Simplified $w_2 = 1$ half-filling Majorana increment $dF$ with $DF = 0$. -/
noncomputable def w2HalfFillingStepF [DecidableEq Γ] [Fintype Γ] (dh ρ F : RMat Γ) : RMat Γ :=
  (1 / 2 : ℝ) • ((ρ * dhᵀ * (1 + F))ᵀ - ρ * dhᵀ * (1 + F))

/-- One Euler step of the simplified half-filling $w_2 = 1$ SDE system. -/
noncomputable def w2HalfFillingStep [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (r s u εu dt : ℝ) (dy : Γ → ℝ) (S : W2SpinPair Γ) : W2SpinPair Γ :=
  let dh := w2HalfFillingDh ε r s u εu dt dy S.rho
  ⟨S.rho + w2HalfFillingStepRho dh S.rho S.f, S.f + w2HalfFillingStepF dh S.rho S.f⟩

/-- Discrete Euler trajectory of the simplified half-filling $w_2 = 1$ SDE starting from
$(0, 0)$. -/
noncomputable def w2HalfFillingSeq [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (r s u εu dt : ℝ) (dy : ℕ → Γ → ℝ) : ℕ → W2SpinPair Γ
  | 0 => ⟨0, 0⟩
  | k + 1 => w2HalfFillingStep ε r s u εu dt (dy k) (w2HalfFillingSeq ε r s u εu dt dy k)

/-- Spin-resolved bipartite sign matrix $\Sigma = \mathrm{diag}(\sigma, -\sigma)$ encoding the
$\mathbb{Z}/2\mathbb{Z}$ grading on spin-site indices. -/
noncomputable def BipartitePartition.spinSignMat [DecidableEq Γ]
    (P : BipartitePartition Γ) : RMat Γ :=
  ofSpinBlocks P.signMat 0 0 (-P.signMat)

section AppendixA1
variable [DecidableEq Γ] (P : BipartitePartition Γ)

private lemma spinSignMat_transpose : P.spinSignMatᵀ = P.spinSignMat := by
  ext ⟨σ, i⟩ ⟨τ, j⟩
  have hs : P.signMat j i = P.signMat i j := congr_fun (congr_fun P.signMat_transpose i) j
  cases σ <;> cases τ <;> simp [BipartitePartition.spinSignMat, hs]

private lemma realDF_eq_zero_of_isOff {F : RMat Γ}
    (h : P.IsOffMatrix (spinBlock F .up .down)) : realDF F = 0 := by
  ext ⟨σ, i⟩ ⟨τ, j⟩
  have hj : F (.up, j) (.down, j) = 0 := P.isOffMatrix_diag_eq_zero h j
  cases σ <;> cases τ <;> by_cases hij : i = j <;>
    simp [realDF_def, diagExtract_apply, hij, hj]

private lemma w2ReducedDh_eq_halfFilling {ε : Matrix Γ Γ ℝ} (r s u εu dt : ℝ) (dy : Γ → ℝ)
    {ρ : RMat Γ} (huu : P.IsOffMatrix (spinBlock ρ .up .up))
    (hdd : P.IsOffMatrix (spinBlock ρ .down .down)) :
    w2ReducedDh ε 0 r s u εu dt dy ρ = w2HalfFillingDh ε r s u εu dt dy ρ := by
  ext ⟨σ, i⟩ ⟨τ, j⟩
  have h1 : ρ (.up, j) (.up, j) = 0 := P.isOffMatrix_diag_eq_zero huu j
  have h2 : ρ (.down, j) (.down, j) = 0 := P.isOffMatrix_diag_eq_zero hdd j
  cases σ <;> cases τ <;> by_cases hij : i = j <;>
    simp [w2ReducedDh_def, w2HalfFillingDh, realDRho_def, diagExtract_apply, hij, h1, h2]

variable [Fintype Γ]

private lemma spinSignMat_mul_self : P.spinSignMat * P.spinSignMat = 1 := by
  rw [← ofSpinBlocks_spinBlock (P.spinSignMat * P.spinSignMat), ← ofSpinBlocks_spinBlock 1]
  have hS := P.signMat_mul_self
  congr 1 <;> simp [spinBlock_mul, BipartitePartition.spinSignMat, spinBlock_ofSpinBlocks_uu,
    spinBlock_ofSpinBlocks_ud, spinBlock_ofSpinBlocks_du, spinBlock_ofSpinBlocks_dd, hS]

private lemma spinSignMat_conj_spinBlock (M : RMat Γ) :
    spinBlock (P.spinSignMat * M * P.spinSignMat) .up .up =
        P.signMat * spinBlock M .up .up * P.signMat ∧
      spinBlock (P.spinSignMat * M * P.spinSignMat) .up .down =
        -(P.signMat * spinBlock M .up .down * P.signMat) ∧
      spinBlock (P.spinSignMat * M * P.spinSignMat) .down .up =
        -(P.signMat * spinBlock M .down .up * P.signMat) ∧
      spinBlock (P.spinSignMat * M * P.spinSignMat) .down .down =
        P.signMat * spinBlock M .down .down * P.signMat := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [spinBlock_mul, BipartitePartition.spinSignMat, spinBlock_ofSpinBlocks_uu,
      spinBlock_ofSpinBlocks_ud, spinBlock_ofSpinBlocks_du, spinBlock_ofSpinBlocks_dd,
      Matrix.mul_assoc]

private lemma spinSignMat_conj_eq_neg_iff (M : RMat Γ) :
    P.spinSignMat * M * P.spinSignMat = -M ↔
      P.IsOffMatrix (spinBlock M .up .up) ∧ P.IsOffMatrix (spinBlock M .down .down) ∧
      P.IsOnMatrix (spinBlock M .up .down) ∧ P.IsOnMatrix (spinBlock M .down .up) := by
  obtain ⟨huu, hud, hdu, hdd⟩ := spinSignMat_conj_spinBlock P M
  simp only [P.isOffMatrix_iff_signMat_conj, P.isOnMatrix_iff_signMat_conj]
  constructor
  · intro h
    have h1 := congr_arg (fun X ↦ spinBlock X .up .up) h
    have h2 := congr_arg (fun X ↦ spinBlock X .down .down) h
    have h3 := congr_arg (fun X ↦ spinBlock X .up .down) h
    have h4 := congr_arg (fun X ↦ spinBlock X .down .up) h
    simp only [huu, hdd, hud, hdu, spinBlock_neg, neg_inj] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [← ofSpinBlocks_spinBlock (P.spinSignMat * M * P.spinSignMat), ← ofSpinBlocks_spinBlock (-M)]
    simp [huu, hud, hdu, hdd, h1, h2, h3, h4]

private lemma spinSignMat_conj_eq_self_iff (M : RMat Γ) :
    P.spinSignMat * M * P.spinSignMat = M ↔
      P.IsOnMatrix (spinBlock M .up .up) ∧ P.IsOnMatrix (spinBlock M .down .down) ∧
      P.IsOffMatrix (spinBlock M .up .down) ∧ P.IsOffMatrix (spinBlock M .down .up) := by
  obtain ⟨huu, hud, hdu, hdd⟩ := spinSignMat_conj_spinBlock P M
  simp only [P.isOffMatrix_iff_signMat_conj, P.isOnMatrix_iff_signMat_conj]
  constructor
  · intro h
    have h1 := congr_arg (fun X ↦ spinBlock X .up .up) h
    have h2 := congr_arg (fun X ↦ spinBlock X .down .down) h
    have h3 := congr_arg (fun X ↦ spinBlock X .up .down) h
    have h4 := congr_arg (fun X ↦ spinBlock X .down .up) h
    simp only [huu, hdd, hud, hdu, neg_eq_iff_eq_neg] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    conv_lhs => rw [← ofSpinBlocks_spinBlock (P.spinSignMat * M * P.spinSignMat)]
    conv_rhs => rw [← ofSpinBlocks_spinBlock M]
    simp [huu, hud, hdu, hdd, h1, h2, h3, h4]

private lemma spinSignMat_conj_mul (A B : RMat Γ) :
    P.spinSignMat * (A * B) * P.spinSignMat =
      (P.spinSignMat * A * P.spinSignMat) * (P.spinSignMat * B * P.spinSignMat) := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P.spinSignMat P.spinSignMat,
    spinSignMat_mul_self, Matrix.one_mul]

private lemma spinSignMat_conj_swapP (F : RMat Γ) (hF : P.spinSignMat * F * P.spinSignMat = F) :
    P.spinSignMat * (swapP * F * swapP) * P.spinSignMat = swapP * F * swapP := by
  rw [spinSignMat_conj_eq_self_iff] at hF ⊢
  simpa [swapP_conj_spinBlock] using ⟨hF.2.1, hF.1, hF.2.2.2, hF.2.2.1⟩

private lemma spinSignMat_conj_w2HalfFillingDh {ε : Matrix Γ Γ ℝ} (hε_off : P.IsOffMatrix ε)
    (r s u εu dt : ℝ) (dy : Γ → ℝ) (ρ : RMat Γ) :
    P.spinSignMat * w2HalfFillingDh ε r s u εu dt dy ρ * P.spinSignMat =
      -w2HalfFillingDh ε r s u εu dt dy ρ := by
  rw [spinSignMat_conj_eq_neg_iff]
  have h1 : P.IsOffMatrix (-(dt • ε)) := P.isOffMatrix_neg (P.isOffMatrix_smul dt hε_off)
  have h2 : ∀ (c₁ c₂ c₃ : ℝ) (M : Matrix Γ Γ ℝ),
      P.IsOnMatrix (-(dt • (c₁ • (1 : Matrix Γ Γ ℝ))) + c₂ • diagExtract M -
        c₃ • Matrix.diagonal dy) := fun c₁ c₂ c₃ M ↦
    P.isOnMatrix_sub (P.isOnMatrix_add
        (P.isOnMatrix_neg (P.isOnMatrix_smul dt (P.isOnMatrix_smul c₁ P.isOnMatrix_one)))
        (P.isOnMatrix_smul c₂ (P.isOnMatrix_diagExtract M)))
      (P.isOnMatrix_smul c₃ (P.isOnMatrix_diagonal dy))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [w2HalfFillingDh, h0UpperReal_def, spinBlock_ofSpinBlocks_uu] using h1
  · simpa [w2HalfFillingDh, h0UpperReal_def, spinBlock_ofSpinBlocks_dd] using h1
  · simpa [w2HalfFillingDh, h0UpperReal_def, spinBlock_ofSpinBlocks_ud] using
      h2 (s - r) (u * dt / 2) (Real.sqrt |u|) (spinBlock ρ .down .up)
  · simpa [w2HalfFillingDh, h0UpperReal_def, spinBlock_ofSpinBlocks_du, smul_smul] using
      h2 (s + r) (u * dt / 2) (Real.sqrt |u| * εu) (spinBlock ρ .up .down)

/-- At half-filling $\mu = 0$ on a bipartite lattice with symmetric off-sublattice hopping
$\varepsilon$, every step of `w2ReducedSeq` satisfies the bipartite block-vanishing relations,
$DF_k = 0$, pathwise diagonal vanishing $\rho_{\sigma\sigma}(j, j) = 0$, and agrees with the
simplified half-filling SDE `w2HalfFillingSeq`. -/
theorem theorem_4_1 {ε : Matrix Γ Γ ℝ} (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (r s u εu dt : ℝ) (dy : ℕ → Γ → ℝ) (k : ℕ) :
    let S := w2ReducedSeq ε 0 r s u εu dt dy k
    P.IsOffMatrix (spinBlock S.rho .up .up) ∧ P.IsOffMatrix (spinBlock S.rho .down .down) ∧
      P.IsOnMatrix (spinBlock S.rho .up .down) ∧ P.IsOnMatrix (spinBlock S.rho .down .up) ∧
      P.IsOnMatrix (spinBlock S.f .up .up) ∧ P.IsOnMatrix (spinBlock S.f .down .down) ∧
      P.IsOffMatrix (spinBlock S.f .up .down) ∧ P.IsOffMatrix (spinBlock S.f .down .up) ∧
      realDF S.f = 0 ∧ (∀ σ : Spin, ∀ j : Γ, spinBlock S.rho σ σ j j = 0) ∧
      S = w2HalfFillingSeq ε r s u εu dt dy k := by
  suffices h : let S := w2ReducedSeq ε 0 r s u εu dt dy k
      P.spinSignMat * S.rho * P.spinSignMat = -S.rho ∧
        P.spinSignMat * S.f * P.spinSignMat = S.f ∧
        S = w2HalfFillingSeq ε r s u εu dt dy k by
    obtain ⟨hρ, hF, hEq⟩ := h
    obtain ⟨hρuu, hρdd, hρud, hρdu⟩ := (spinSignMat_conj_eq_neg_iff P _).mp hρ
    obtain ⟨hFuu, hFdd, hFud, hFdu⟩ := (spinSignMat_conj_eq_self_iff P _).mp hF
    refine ⟨hρuu, hρdd, hρud, hρdu, hFuu, hFdd, hFud, hFdu,
      realDF_eq_zero_of_isOff P hFud, fun σ j ↦ ?_, hEq⟩
    cases σ
    · exact P.isOffMatrix_diag_eq_zero hρuu j
    · exact P.isOffMatrix_diag_eq_zero hρdd j
  induction k with
  | zero => simp [w2ReducedSeq_zero, w2HalfFillingSeq]
  | succ k ih =>
      obtain ⟨hρ, hF, hEq⟩ := ih
      set S := w2ReducedSeq ε 0 r s u εu dt dy k with hS_def
      obtain ⟨hρuu, hρdd, _, _⟩ := (spinSignMat_conj_eq_neg_iff P S.rho).mp hρ
      obtain ⟨_, _, hFud, _⟩ := (spinSignMat_conj_eq_self_iff P S.f).mp hF
      have hDF : realDF S.f = 0 := realDF_eq_zero_of_isOff P hFud
      have hFskew : S.fᵀ = -S.f := (w2ReducedSeq_symm_skew ε 0 r s u εu dt hε_symm dy k).2
      have hdhEq : w2ReducedDh ε 0 r s u εu dt (dy k) S.rho =
          w2HalfFillingDh ε r s u εu dt (dy k) S.rho :=
        w2ReducedDh_eq_halfFilling P r s u εu dt (dy k) hρuu hρdd
      set dh := w2HalfFillingDh ε r s u εu dt (dy k) S.rho with hdh_def
      have hdh : P.spinSignMat * dh * P.spinSignMat = -dh :=
        spinSignMat_conj_w2HalfFillingDh P hε_off r s u εu dt (dy k) S.rho
      have hdhT : P.spinSignMat * dhᵀ * P.spinSignMat = -dhᵀ := by
        simpa [transpose_mul, spinSignMat_transpose, Matrix.mul_assoc] using
          congr_arg Matrix.transpose hdh
      have hρT : P.spinSignMat * S.rhoᵀ * P.spinSignMat = -S.rhoᵀ := by
        simpa [transpose_mul, spinSignMat_transpose, Matrix.mul_assoc] using
          congr_arg Matrix.transpose hρ
      have hFt : P.spinSignMat * (swapP * S.f * swapP) * P.spinSignMat = swapP * S.f * swapP :=
        spinSignMat_conj_swapP P S.f hF
      have h1F : P.spinSignMat * (1 - S.f) * P.spinSignMat = 1 - S.f := by
        simp [Matrix.mul_sub, Matrix.sub_mul, spinSignMat_mul_self, hF]
      have h1Ft : P.spinSignMat * (1 + swapP * S.f * swapP) * P.spinSignMat =
          1 + swapP * S.f * swapP := by
        simp [Matrix.mul_add, Matrix.add_mul, spinSignMat_mul_self, hFt]
      have h1Fp : P.spinSignMat * (1 + S.f) * P.spinSignMat = 1 + S.f := by
        simp [Matrix.mul_add, Matrix.add_mul, spinSignMat_mul_self, hF]
      have hStepρ : w2ReducedStepRho u dt dh S.rho S.f = w2HalfFillingStepRho dh S.rho S.f := by
        simp [w2ReducedStepRho_def, w2HalfFillingStepRho, hDF]
      have hStepF : w2ReducedStepF u dt dh S.rho S.f = w2HalfFillingStepF dh S.rho S.f := by
        simp [w2ReducedStepF_def, w2HalfFillingStepF, hDF, transpose_mul, hFskew,
          sub_eq_add_neg, Matrix.mul_assoc]
      have hdρ : P.spinSignMat * w2HalfFillingStepRho dh S.rho S.f * P.spinSignMat =
          -w2HalfFillingStepRho dh S.rho S.f := by
        rw [w2HalfFillingStepRho, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          spinSignMat_conj_mul, spinSignMat_conj_mul, spinSignMat_conj_mul, spinSignMat_conj_mul,
          h1F, hdh, h1Ft, hρ, hdhT]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← smul_neg, neg_sub]; congr 1; abel
      have hdF : P.spinSignMat * w2HalfFillingStepF dh S.rho S.f * P.spinSignMat =
          w2HalfFillingStepF dh S.rho S.f := by
        have hT : P.spinSignMat * (S.rho * dhᵀ * (1 + S.f))ᵀ * P.spinSignMat =
            (S.rho * dhᵀ * (1 + S.f))ᵀ := by
          rw [transpose_mul, transpose_mul, transpose_add, transpose_one, transpose_transpose,
            hFskew, ← sub_eq_add_neg, spinSignMat_conj_mul, spinSignMat_conj_mul,
            h1F, hdh, hρT]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        rw [w2HalfFillingStepF, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          hT, spinSignMat_conj_mul, spinSignMat_conj_mul, hρ, hdhT, h1Fp]
        simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      have hNext : w2ReducedSeq ε 0 r s u εu dt dy (k + 1) =
          w2HalfFillingStep ε r s u εu dt (dy k) S := by
        rw [w2ReducedSeq_succ, ← hS_def, w2ReducedStep_def, hdhEq]
        dsimp only; rw [hStepρ, hStepF, w2HalfFillingStep]
      rw [hNext]
      refine ⟨?_, ?_, ?_⟩
      · simp only [w2HalfFillingStep, ← hdh_def, Matrix.mul_add, Matrix.add_mul, hρ, hdρ, neg_add]
      · simp only [w2HalfFillingStep, ← hdh_def, Matrix.mul_add, Matrix.add_mul, hF, hdF]
      · rw [w2HalfFillingSeq, ← hEq]

/-- Pathwise constant density $\frac{1}{2} + \frac{1}{2}\rho_{\sigma\sigma}(j, j) = \frac{1}{2}$
along `w2ReducedSeq` at half-filling on a bipartite lattice. -/
theorem constant_density_pathwise {ε : Matrix Γ Γ ℝ} (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (r s u εu dt : ℝ) (dy : ℕ → Γ → ℝ) (k : ℕ) (σ : Spin) (j : Γ) :
    (1 / 2 : ℝ) + (1 / 2 : ℝ) *
      spinBlock (w2ReducedSeq ε 0 r s u εu dt dy k).rho σ σ j j = 1 / 2 := by
  have h0 : spinBlock (w2ReducedSeq ε 0 r s u εu dt dy k).rho σ σ j j = 0 :=
    (theorem_4_1 P hε_symm hε_off r s u εu dt dy k).2.2.2.2.2.2.2.2.2.1 σ j
  rw [h0, mul_zero, add_zero]

/-- **Constant Density (Lieb–Loss–McCann)**: along `w2ReducedSeq` at half-filling on a bipartite
lattice, any weighted Monte Carlo expectation of the local density
$\frac{1}{2} + \frac{1}{2}\rho_{\sigma\sigma}(j, j)$ with nonzero normalization equals
$\frac{1}{2}$. -/
theorem constant_density_theorem {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ε : Matrix Γ Γ ℝ} (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε)
    (r s u εu dt : ℝ) (dy : Ω → ℕ → Γ → ℝ) (k : ℕ) (σ : Spin) (j : Γ)
    (weight : Ω → ℝ) (hZ : (∫ ω, weight ω ∂μ) ≠ 0) :
    (∫ ω, ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
        spinBlock (w2ReducedSeq ε 0 r s u εu dt (dy ω) k).rho σ σ j j) * weight ω ∂μ) /
      (∫ ω, weight ω ∂μ) = 1 / 2 := by
  simp_rw [constant_density_pathwise P hε_symm hε_off r s u εu dt _ k σ j,
    MeasureTheory.integral_const_mul]
  exact mul_div_cancel_right₀ (1 / 2 : ℝ) hZ
end AppendixA1
end Theorem4_1

section Theorem4_2
variable {Γ : Type*}

/-- State pair $(\rho_{\uparrow\uparrow}, F_{\uparrow\uparrow})$ for the $w_1 = 1$ half-filling
system. -/
@[ext] structure W1UpPair (Γ : Type*) where
  /-- Spin-up density block $\rho_{\uparrow\uparrow}$. -/
  rhoUp : Matrix Γ Γ ℝ
  /-- Spin-up Majorana block $F_{\uparrow\uparrow}$. -/
  fUp : Matrix Γ Γ ℝ

/-- Effective increment $dh_{\uparrow\uparrow}$ for the $w_1 = 1$ half-filling system; depends
only on $|u|$. -/
noncomputable def w1HalfFillingDh [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ)
    (dx : Γ → ℝ) (ρUp : Matrix Γ Γ ℝ) : Matrix Γ Γ ℝ :=
  -(dt • ε) + ((|u| * dt / 2) • diagExtract ρUp) - Real.sqrt |u| • Matrix.diagonal dx

/-- Reduced increment $d\rho_{\uparrow\uparrow}$ for the $w_1 = 1$ half-filling system. -/
noncomputable def w1HalfFillingStepRho [DecidableEq Γ] [Fintype Γ]
    (dh ρUp FUp : Matrix Γ Γ ℝ) : Matrix Γ Γ ℝ :=
  (1 / 2 : ℝ) • ((1 - FUp) * dh * (1 + FUp) - ρUp * dh * ρUp)

/-- Reduced increment $dF_{\uparrow\uparrow}$ for the $w_1 = 1$ half-filling system. -/
noncomputable def w1HalfFillingStepF [DecidableEq Γ] [Fintype Γ]
    (dh ρUp FUp : Matrix Γ Γ ℝ) : Matrix Γ Γ ℝ :=
  (1 / 2 : ℝ) • ((1 - FUp) * dh * ρUp - ((1 - FUp) * dh * ρUp)ᵀ)

/-- One Euler step of the $w_1 = 1$ half-filling system. -/
noncomputable def w1HalfFillingStep [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u dt : ℝ) (dx : Γ → ℝ) (S : W1UpPair Γ) : W1UpPair Γ :=
  let dh := w1HalfFillingDh ε u dt dx S.rhoUp
  ⟨S.rhoUp + w1HalfFillingStepRho dh S.rhoUp S.fUp,
    S.fUp + w1HalfFillingStepF dh S.rhoUp S.fUp⟩

/-- Discrete Euler trajectory of the $w_1 = 1$ half-filling system starting from $(0, 0)$. -/
noncomputable def w1HalfFillingSeq [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u dt : ℝ) (dx : ℕ → Γ → ℝ) : ℕ → W1UpPair Γ
  | 0 => ⟨0, 0⟩
  | k + 1 => w1HalfFillingStep ε u dt (dx k) (w1HalfFillingSeq ε u dt dx k)

/-- Reduced energy functional $W(\rho)$ for the $w_1 = 1$ half-filling system; depends only on
$|u|$. -/
noncomputable def w1HalfFillingEnergyW [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u : ℝ)
    (ρUp : Matrix Γ Γ ℝ) : ℝ :=
  Matrix.trace (ε * ρUp) - (|u| / 4) * ∑ j : Γ, (ρUp j j) ^ 2

section PartA
variable [DecidableEq Γ] [Fintype Γ]

private lemma w1_pair_sign_iff (P : BipartitePartition Γ) {εu : ℝ} (hεu : εu ^ 2 = 1)
    (A B : Matrix Γ Γ ℝ) :
    (P.onPart A = -εu • P.onPart B ∧ P.offPart A = P.offPart B) ↔
      (εu = 1 ∧ A = -(P.signMat * B * P.signMat)) ∨ (εu = -1 ∧ A = B) := by
  rcases sq_eq_one_iff.mp hεu with rfl | rfl
  · simp only [show (1 : ℝ) ≠ -1 by norm_num, false_and, or_false, true_and,
      P.signMat_conj_eq_onPart_sub_offPart, neg_sub]
    constructor
    · rintro ⟨hOn, hOff⟩; rw [← P.onPart_add_offPart A, hOn, hOff, neg_one_smul]; abel
    · intro h; rw [h, P.onPart_sub, P.offPart_sub,
        P.onPart_eq_zero_of_isOff (P.isOffMatrix_offPart B),
        P.onPart_eq_self_of_isOn (P.isOnMatrix_onPart B),
        P.offPart_eq_self_of_isOff (P.isOffMatrix_offPart B),
        P.offPart_eq_zero_of_isOn (P.isOnMatrix_onPart B)]; simp
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, false_and, false_or, true_and, neg_neg, one_smul]
    constructor
    · rintro ⟨hOn, hOff⟩; rw [← P.onPart_add_offPart A, ← P.onPart_add_offPart B, hOn, hOff]
    · rintro rfl; exact ⟨rfl, rfl⟩

private lemma w1_f_sign_iff (P : BipartitePartition Γ) {εu : ℝ} (hεu : εu ^ 2 = 1)
    (A B : Matrix Γ Γ ℝ) :
    (P.offPart A = -εu • P.offPart B ∧ P.onPart A = P.onPart B) ↔
      (εu = 1 ∧ A = P.signMat * B * P.signMat) ∨ (εu = -1 ∧ A = B) := by
  rcases sq_eq_one_iff.mp hεu with rfl | rfl
  · simp only [show (1 : ℝ) ≠ -1 by norm_num, false_and, or_false, true_and,
      P.signMat_conj_eq_onPart_sub_offPart]
    constructor
    · rintro ⟨hOff, hOn⟩; rw [← P.onPart_add_offPart A, hOn, hOff, neg_one_smul, sub_eq_add_neg]
    · intro h; rw [h, P.onPart_sub, P.offPart_sub,
        P.onPart_eq_self_of_isOn (P.isOnMatrix_onPart B),
        P.onPart_eq_zero_of_isOff (P.isOffMatrix_offPart B),
        P.offPart_eq_zero_of_isOn (P.isOnMatrix_onPart B),
        P.offPart_eq_self_of_isOff (P.isOffMatrix_offPart B)]; simp
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, false_and, false_or, true_and, neg_neg, one_smul]
    constructor
    · rintro ⟨hOff, hOn⟩; rw [← P.onPart_add_offPart A, ← P.onPart_add_offPart B, hOn, hOff]
    · rintro rfl; exact ⟨rfl, rfl⟩

/-- At half-filling $\mu = r = s = 0$ with $w_1 = 1$ on a bipartite lattice,
$\rho_{\uparrow\uparrow}$ and $\rho_{\downarrow\downarrow}$ (resp. $F_{\uparrow\uparrow}$ and
$F_{\downarrow\downarrow}$) satisfy the bipartite parity sign relations,
$(\rho_{\uparrow\uparrow}, F_{\uparrow\uparrow})$ evolves by `w1HalfFillingSeq`, and $W$
reduces to `w1HalfFillingEnergyW`. -/
theorem theorem_4_2_a (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (dx : ℕ → Γ → ℝ) (k : ℕ) :
    let S := w1ReducedSeq ε 0 u εu dt dx k
    let H := w1HalfFillingSeq ε u dt dx k
    P.onPart S.rhoUp = -εu • P.onPart S.rhoDown ∧ P.offPart S.rhoUp = P.offPart S.rhoDown ∧
      P.offPart S.fUp = -εu • P.offPart S.fDown ∧ P.onPart S.fUp = P.onPart S.fDown ∧
      S.rhoUp = H.rhoUp ∧ S.fUp = H.fUp ∧
      S.rhoUpᵀ = S.rhoUp ∧ S.fUpᵀ = -S.fUp ∧
      w1ReducedEnergyW ε 0 u S.rhoUp S.rhoDown = w1HalfFillingEnergyW ε u S.rhoUp := by
  have hCore : let S := w1ReducedSeq ε 0 u εu dt dx k
      let H := w1HalfFillingSeq ε u dt dx k
      ((εu = 1 ∧ S.rhoUp = -(P.signMat * S.rhoDown * P.signMat) ∧
          S.fUp = P.signMat * S.fDown * P.signMat) ∨
        (εu = -1 ∧ S.rhoUp = S.rhoDown ∧ S.fUp = S.fDown)) ∧
      S.rhoUp = H.rhoUp ∧ S.fUp = H.fUp := by
    have hSε : P.signMat * ε * P.signMat = -ε := (P.isOffMatrix_iff_signMat_conj ε).mp hε_off
    have hSDiag : ∀ d : Γ → ℝ, P.signMat * Matrix.diagonal d * P.signMat = Matrix.diagonal d :=
      fun d ↦ (P.isOnMatrix_iff_signMat_conj _).mp (P.isOnMatrix_diagonal d)
    have hSS := P.signMat_mul_self
    induction k with
    | zero =>
      rcases sq_eq_one_iff.mp hεu with rfl | rfl <;>
        simp [w1ReducedSeq_zero, w1HalfFillingSeq]
    | succ k ih =>
      obtain ⟨hRel, hρH, hFH⟩ := ih
      set S := w1ReducedSeq ε 0 u εu dt dx k with hS_def
      have hSymSkew : S.rhoUpᵀ = S.rhoUp ∧ S.rhoDownᵀ = S.rhoDown ∧
          S.fUpᵀ = -S.fUp ∧ S.fDownᵀ = -S.fDown := w1ReducedSeq_symm_skew ε 0 u εu dt hε_symm dx k
      have hdhSym : (w1HalfFillingDh ε u dt (dx k) S.rhoUp)ᵀ =
          w1HalfFillingDh ε u dt (dx k) S.rhoUp := by simp [w1HalfFillingDh, hε_symm]
      have hStepF_eq : w1ReducedStepF (w1HalfFillingDh ε u dt (dx k) S.rhoUp) S.rhoUp S.fUp =
          w1HalfFillingStepF (w1HalfFillingDh ε u dt (dx k) S.rhoUp) S.rhoUp S.fUp := by
        simp [w1ReducedStepF_def, w1HalfFillingStepF, transpose_mul, hSymSkew.1, hdhSym,
          hSymSkew.2.2.1, sub_eq_add_neg, Matrix.mul_assoc]
      rcases hRel with ⟨rfl, hρR, hFR⟩ | ⟨rfl, hρR, hFR⟩
      · have hu' : u = |u| := by linarith
        have hdiagR : diagExtract S.rhoUp = -diagExtract S.rhoDown := by
          ext i j; by_cases hij : i = j
          · subst hij; have h1 := congr_fun (congr_fun hρR i) i
            simp only [Matrix.neg_apply, BipartitePartition.signMat, Matrix.diagonal_mul,
              Matrix.mul_diagonal] at h1
            classical by_cases ha : P.isA i <;> simp [diagExtract_apply, h1, ha]
          · simp [diagExtract_apply, hij]
        have hdu : w1ReducedDh ε 0 u 1 dt (dx k) S.rhoDown .up =
            w1HalfFillingDh ε u dt (dx k) S.rhoUp := by
          rw [w1ReducedDh_def, w1HalfFillingDh,
            show diagExtract S.rhoDown = -diagExtract S.rhoUp by rw [hdiagR, neg_neg]]
          conv_lhs => rw [hu']
          simp [sub_eq_add_neg]
        have hdu_dd : w1ReducedDh ε 0 u 1 dt (dx k) S.rhoDown .up =
            -(P.signMat * w1ReducedDh ε 0 u 1 dt (dx k) S.rhoUp .down * P.signMat) := by
          rw [hdu, w1ReducedDh_def, w1HalfFillingDh]
          conv_rhs => rw [hu']
          simp only [zero_smul, sub_zero, one_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
            Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
            hSε, diagExtract_def, hSDiag, smul_neg, neg_neg, abs_abs]
          abel
        set dd := w1ReducedDh ε 0 u 1 dt (dx k) S.rhoUp .down with hdd_def
        have h1F : 1 - S.fUp = P.signMat * (1 - S.fDown) * P.signMat := by
          rw [hFR]; simp [Matrix.mul_sub, Matrix.sub_mul, hSS]
        have h1Fp : 1 + S.fUp = P.signMat * (1 + S.fDown) * P.signMat := by
          rw [hFR]; simp [Matrix.mul_add, Matrix.add_mul, hSS]
        have hMulS : ∀ A B : Matrix Γ Γ ℝ,
            (P.signMat * A * P.signMat) * (P.signMat * B * P.signMat) =
              P.signMat * (A * B) * P.signMat := fun A B ↦ by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P.signMat P.signMat, hSS, Matrix.one_mul]
        have hdρ : w1ReducedStepRho (w1ReducedDh ε 0 u 1 dt (dx k) S.rhoDown .up) S.rhoUp S.fUp =
            -(P.signMat * w1ReducedStepRho dd S.rhoDown S.fDown * P.signMat) := by
          rw [w1ReducedStepRho_def, w1ReducedStepRho_def, h1F, h1Fp, hρR, hdu_dd]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, hMulS,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← smul_neg, neg_sub]
          congr 1; abel
        have hdF : w1ReducedStepF (w1ReducedDh ε 0 u 1 dt (dx k) S.rhoDown .up) S.rhoUp S.fUp =
            P.signMat * w1ReducedStepF dd S.rhoDown S.fDown * P.signMat := by
          rw [w1ReducedStepF_def, w1ReducedStepF_def, h1F, h1Fp, hρR, hdu_dd]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, hMulS,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
        dsimp only; rw [w1ReducedSeq_succ, ← hS_def, w1ReducedStep_def, w1HalfFillingSeq,
          w1HalfFillingStep]
        refine ⟨Or.inl ⟨rfl, ?_, ?_⟩, ?_, ?_⟩
        · dsimp only; rw [← hdd_def, hdρ, hρR, Matrix.mul_add, Matrix.add_mul, neg_add]
        · dsimp only; rw [← hdd_def, hdF, hFR, Matrix.mul_add, Matrix.add_mul]
        · dsimp only; rw [hdu, w1ReducedStepRho_def, ← w1HalfFillingStepRho, hρH, hFH]
        · dsimp only; rw [hdu, hStepF_eq, hρH, hFH]
      · have hu' : u = -|u| := by linarith
        have hdu : w1ReducedDh ε 0 u (-1) dt (dx k) S.rhoDown .up =
            w1HalfFillingDh ε u dt (dx k) S.rhoUp := by
          rw [w1ReducedDh_def, w1HalfFillingDh, hρR]
          conv_lhs => rw [hu']
          simp [neg_mul, neg_div, sub_eq_add_neg, abs_abs]
        have hdu_dd : w1ReducedDh ε 0 u (-1) dt (dx k) S.rhoDown .up =
            w1ReducedDh ε 0 u (-1) dt (dx k) S.rhoUp .down := by
          rw [w1ReducedDh_def, w1ReducedDh_def, hρR]; simp
        dsimp only; rw [w1ReducedSeq_succ, ← hS_def, w1ReducedStep_def, w1HalfFillingSeq,
          w1HalfFillingStep]
        refine ⟨Or.inr ⟨rfl, ?_, ?_⟩, ?_, ?_⟩
        · dsimp only; rw [hdu_dd, hρR, hFR]
        · dsimp only; rw [hdu_dd, hρR, hFR]
        · dsimp only; rw [hdu, w1ReducedStepRho_def, ← w1HalfFillingStepRho, hρH, hFH]
        · dsimp only; rw [hdu, hStepF_eq, hρH, hFH]
  obtain ⟨hRel, hρH, hFH⟩ := hCore
  set S := w1ReducedSeq ε 0 u εu dt dx k
  have hρPart : P.onPart S.rhoUp = -εu • P.onPart S.rhoDown ∧
      P.offPart S.rhoUp = P.offPart S.rhoDown :=
    (w1_pair_sign_iff P hεu S.rhoUp S.rhoDown).mpr
      (hRel.imp (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩))
  have hFPart : P.offPart S.fUp = -εu • P.offPart S.fDown ∧
      P.onPart S.fUp = P.onPart S.fDown :=
    (w1_f_sign_iff P hεu S.fUp S.fDown).mpr
      (hRel.imp (fun h ↦ ⟨h.1, h.2.2⟩) (fun h ↦ ⟨h.1, h.2.2⟩))
  obtain ⟨hρSym, _, hFSkew, _⟩ := w1ReducedSeq_symm_skew ε 0 u εu dt hε_symm dx k
  refine ⟨hρPart.1, hρPart.2, hFPart.1, hFPart.2, hρH, hFH, hρSym, hFSkew, ?_⟩
  rw [w1ReducedEnergyW_def, w1HalfFillingEnergyW]
  have htrDown : Matrix.trace (ε * S.rhoDown) = Matrix.trace (ε * S.rhoUp) := by
    rw [P.trace_mul_eq_trace_mul_offPart hε_off S.rhoDown, ← hρPart.2,
      ← P.trace_mul_eq_trace_mul_offPart hε_off S.rhoUp]
  have hdiag : ∀ j : Γ, S.rhoUp j j * S.rhoDown j j = -εu * (S.rhoUp j j) ^ 2 := fun j ↦ by
    have h1 := congr_fun (congr_fun hρPart.1 j) j
    classical simp only [P.onPart_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul] at h1
    have h2 : S.rhoDown j j = -εu * S.rhoUp j j := by
      calc S.rhoDown j j = εu ^ 2 * S.rhoDown j j := by rw [hεu, one_mul]
        _ = -εu * (-εu * S.rhoDown j j) := by ring
        _ = -εu * S.rhoUp j j := by rw [← h1]
    rw [h2]; ring
  simp only [zero_smul, sub_zero, Matrix.mul_add, Matrix.trace_add, htrDown, hdiag,
    ← Finset.mul_sum]
  have huε : u * (-εu) = -|u| := by
    calc u * (-εu) = (εu * |u|) * (-εu) := by conv_lhs => rw [hu]
      _ = -(εu ^ 2) * |u| := by ring
      _ = -|u| := by rw [hεu]; ring
  linear_combination (∑ j : Γ, S.rhoUp j j ^ 2) / 4 * huε

/-- In the $w_1 = 1$ half-filling representation, `w1HalfFillingSeq` is pathwise invariant under
$u \mapsto -u$. -/
theorem w1HalfFillingSeq_neg_u (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (dx : ℕ → Γ → ℝ) (k : ℕ) :
    w1HalfFillingSeq ε (-u) dt dx k = w1HalfFillingSeq ε u dt dx k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [w1HalfFillingSeq, w1HalfFillingStep, w1HalfFillingDh, abs_neg, ih]

omit [DecidableEq Γ] in
/-- Pathwise $|u|$-invariance of the $w_1 = 1$ half-filling energy functional. -/
theorem w1HalfFillingEnergyW_neg_u (ε : Matrix Γ Γ ℝ) (u : ℝ) (ρUp : Matrix Γ Γ ℝ) :
    w1HalfFillingEnergyW ε (-u) ρUp = w1HalfFillingEnergyW ε u ρUp := by
  simp [w1HalfFillingEnergyW]

/-- Pathwise energy invariance $W(\rho(-u)) = W(\rho(u))$ directly along `w1ReducedSeq` at
half-filling. -/
theorem w1ReducedEnergyW_halfFilling_neg_u (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (dx : ℕ → Γ → ℝ) (k : ℕ) :
    let Sp := w1ReducedSeq ε 0 u εu dt dx k
    let Sm := w1ReducedSeq ε 0 (-u) (-εu) dt dx k
    w1ReducedEnergyW ε 0 (-u) Sm.rhoUp Sm.rhoDown =
      w1ReducedEnergyW ε 0 u Sp.rhoUp Sp.rhoDown := by
  have h1 := theorem_4_2_a P hε_symm hε_off hεu hu dt dx k
  have h2 := theorem_4_2_a P hε_symm hε_off (by simpa using hεu : (-εu) ^ 2 = 1)
    (by rw [abs_neg, neg_mul, ← hu] : -u = -εu * |-u|) dt dx k
  dsimp only at h1 h2 ⊢
  rw [h1.2.2.2.2.2.2.2.2, h2.2.2.2.2.2.2.2.2, h1.2.2.2.2.1, h2.2.2.2.2.1,
    w1HalfFillingSeq_neg_u, w1HalfFillingEnergyW_neg_u]
end PartA

section PartB
/-- Real spin-sign conjugation $M \mapsto \begin{pmatrix} D & \varepsilon_u C \\
\varepsilon_u B & A \end{pmatrix}$ representing $Q M Q$ over $\mathbb{R}$. -/
def qConj (εu : ℝ) (M : RMat Γ) : RMat Γ :=
  ofSpinBlocks (spinBlock M .down .down) (εu • spinBlock M .down .up)
    (εu • spinBlock M .up .down) (spinBlock M .up .up)

/-- Complex $2|\Gamma| \times 2|\Gamma|$ conjugation matrix $Q = \sqrt{\varepsilon_u}
\begin{pmatrix} 0 & I \\ \varepsilon_u I & 0 \end{pmatrix}$. -/
noncomputable def qMatC [DecidableEq Γ] (εu : ℝ) : Matrix (SpinSite Γ) (SpinSite Γ) ℂ :=
  (if εu = 1 then (1 : ℂ) else Complex.I) • ofSpinBlocks 0 1 ((εu : ℂ) • 1) 0

/-- Simplified $w_2 = 1$ half-filling increment $dh$ for $r = s = 0$. -/
noncomputable def w2HalfFillingZeroRSDh [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ)
    (dy : Γ → ℝ) (ρ : RMat Γ) : RMat Γ :=
  -(dt • ofSpinBlocks ε 0 0 ε) +
    ((|u| * dt / 2) • ofSpinBlocks 0 (diagExtract (spinBlock ρ .up .down))
      (εu • diagExtract (spinBlock ρ .up .down)) 0) -
    Real.sqrt |u| • ofSpinBlocks 0 (Matrix.diagonal dy) (εu • Matrix.diagonal dy) 0

/-- Simplified $w_2 = 1$ half-filling Majorana increment $dF$ for $r = s = 0$. -/
noncomputable def w2HalfFillingZeroRSStepF [DecidableEq Γ] [Fintype Γ] (dh ρ F : RMat Γ) :
    RMat Γ :=
  (1 / 2 : ℝ) • ((1 - F) * dh * ρᵀ - ((1 - F) * dh * ρᵀ)ᵀ)

/-- One Euler step of the $w_2 = 1$ half-filling system for $r = s = 0$. -/
noncomputable def w2HalfFillingZeroRSStep [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u εu dt : ℝ) (dy : Γ → ℝ) (S : W2SpinPair Γ) : W2SpinPair Γ :=
  let dh := w2HalfFillingZeroRSDh ε u εu dt dy S.rho
  ⟨S.rho + w2HalfFillingStepRho dh S.rho S.f, S.f + w2HalfFillingZeroRSStepF dh S.rho S.f⟩

/-- Discrete Euler trajectory of the $w_2 = 1$ half-filling system for $r = s = 0$ from $(0, 0)$.
-/
noncomputable def w2HalfFillingZeroRSSeq [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u εu dt : ℝ) (dy : ℕ → Γ → ℝ) : ℕ → W2SpinPair Γ
  | 0 => ⟨0, 0⟩
  | k + 1 => w2HalfFillingZeroRSStep ε u εu dt (dy k) (w2HalfFillingZeroRSSeq ε u εu dt dy k)

/-- Reduced energy functional $W(\rho)$ for the $w_2 = 1$ half-filling system for $r = s = 0$. -/
noncomputable def w2HalfFillingEnergyW [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u : ℝ)
    (ρUpUp ρUpDown : Matrix Γ Γ ℝ) : ℝ :=
  Matrix.trace (ε * ρUpUp) - (|u| / 4) * ∑ j : Γ, (ρUpDown j j) ^ 2

theorem qConj_zero (εu : ℝ) : qConj (Γ := Γ) εu 0 = 0 := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [qConj]
theorem qConj_one [DecidableEq Γ] (εu : ℝ) : qConj (Γ := Γ) εu 1 = 1 := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [qConj, Matrix.one_apply]
theorem qConj_add (εu : ℝ) (A B : RMat Γ) : qConj εu (A + B) = qConj εu A + qConj εu B := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [qConj]
theorem qConj_sub (εu : ℝ) (A B : RMat Γ) : qConj εu (A - B) = qConj εu A - qConj εu B := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [qConj, mul_sub]
theorem qConj_smul (εu c : ℝ) (A : RMat Γ) : qConj εu (c • A) = c • qConj εu A := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [qConj, mul_left_comm]
theorem qConj_transpose (εu : ℝ) (M : RMat Γ) : (qConj εu M)ᵀ = qConj εu Mᵀ := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [qConj]
theorem qConj_invol {εu : ℝ} (hεu : εu ^ 2 = 1) (M : RMat Γ) : qConj εu (qConj εu M) = M := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [qConj, ← mul_assoc, ← sq, hεu]
theorem qConj_mul [Fintype Γ] {εu : ℝ} (hεu : εu ^ 2 = 1) (A B : RMat Γ) :
    qConj εu (A * B) = qConj εu A * qConj εu B := by
  rw [← ofSpinBlocks_spinBlock (qConj εu A * qConj εu B)]
  have hεu' : εu * εu = 1 := by simpa [sq] using hεu
  ext ⟨σ, i⟩ ⟨τ, j⟩
  cases σ <;> cases τ <;>
    simp [qConj, spinBlock_mul, spinBlock_ofSpinBlocks_uu, spinBlock_ofSpinBlocks_ud,
      spinBlock_ofSpinBlocks_du, spinBlock_ofSpinBlocks_dd, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, hεu', add_comm]
theorem qConj_swapP_conj [DecidableEq Γ] [Fintype Γ] (εu : ℝ) (F : RMat Γ) :
    qConj εu (swapP * F * swapP) = swapP * qConj εu F * swapP := by
  rw [← ofSpinBlocks_spinBlock (swapP * qConj εu F * swapP)]
  simp [qConj, swapP_conj_spinBlock, spinBlock_ofSpinBlocks_uu, spinBlock_ofSpinBlocks_ud,
    spinBlock_ofSpinBlocks_du, spinBlock_ofSpinBlocks_dd]
theorem qConj_eq_self_iff_blocks {εu : ℝ} (hεu : εu ^ 2 = 1) (M : RMat Γ) :
    qConj εu M = M ↔
      spinBlock M .down .down = spinBlock M .up .up ∧
      spinBlock M .down .up = εu • spinBlock M .up .down := by
  constructor
  · intro h
    have h1 := congr_arg (fun X ↦ spinBlock X .up .up) h
    have h2 := congr_arg (fun X ↦ spinBlock X .down .up) h
    simp only [qConj, spinBlock_ofSpinBlocks_uu, spinBlock_ofSpinBlocks_du] at h1 h2
    exact ⟨h1, h2.symm⟩
  · rintro ⟨hdd, hdu⟩
    ext ⟨σ, i⟩ ⟨τ, j⟩
    have hdd' := congr_fun (congr_fun hdd i) j
    have hdu' := congr_fun (congr_fun hdu i) j
    cases σ <;> cases τ <;> simp only [qConj, ofSpinBlocks_up_up, ofSpinBlocks_up_down,
      ofSpinBlocks_down_up, ofSpinBlocks_down_down, spinBlock_apply, Matrix.smul_apply,
      smul_eq_mul] at hdd' hdu' ⊢
    · exact hdd'
    · rw [hdu', ← mul_assoc, ← sq, hεu, one_mul]
    · exact hdu'.symm
    · exact hdd'.symm

theorem qMatC_mul_self [DecidableEq Γ] [Fintype Γ] {εu : ℝ} (hεu : εu ^ 2 = 1) :
    qMatC (Γ := Γ) εu * qMatC εu = 1 := by
  rcases sq_eq_one_iff.mp hεu with rfl | rfl
  · ext ⟨σ, i⟩ ⟨τ, j⟩
    simp only [qMatC, ↓reduceIte, one_smul, Complex.ofReal_one, Matrix.mul_apply,
      Fintype.sum_prod_type, Spin.sum_eq]
    cases σ <;> cases τ <;> simp [Matrix.one_apply]
  · ext ⟨σ, i⟩ ⟨τ, j⟩
    simp only [qMatC, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul, Matrix.smul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Spin.sum_eq]
    cases σ <;> cases τ <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem qMatC_transpose [DecidableEq Γ] {εu : ℝ} (hεu : εu ^ 2 = 1) :
    (qMatC (Γ := Γ) εu)ᵀ = (εu : ℂ) • qMatC εu := by
  rcases sq_eq_one_iff.mp hεu with rfl | rfl
  · ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> simp [qMatC, Matrix.one_apply, eq_comm]
  · ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> by_cases h : i = j <;>
      simp [qMatC, show (-1 : ℝ) ≠ 1 by norm_num, h, eq_comm]

theorem qMatC_conj_real [DecidableEq Γ] [Fintype Γ] {εu : ℝ} (hεu : εu ^ 2 = 1) (M : RMat Γ) :
    qMatC εu * M.map mℂ * qMatC εu = (qConj εu M).map mℂ := by
  rcases sq_eq_one_iff.mp hεu with rfl | rfl
  · ext ⟨σ, i⟩ ⟨τ, j⟩
    simp only [qMatC, ↓reduceIte, one_smul, Complex.ofReal_one, Matrix.mul_apply,
      Fintype.sum_prod_type, Spin.sum_eq, Matrix.map_apply, qConj]
    cases σ <;> cases τ <;> simp [Matrix.one_apply]
  · ext ⟨σ, i⟩ ⟨τ, j⟩
    simp only [qMatC, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul, Matrix.smul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Spin.sum_eq, Matrix.map_apply, qConj]
    cases σ <;> cases τ <;> simp [Matrix.one_apply]
    · linear_combination -(M (.down, i) (.down, j) : ℂ) * Complex.I_sq
    · linear_combination (M (.down, i) (.up, j) : ℂ) * Complex.I_sq
    · linear_combination (M (.up, i) (.down, j) : ℂ) * Complex.I_sq
    · linear_combination -(M (.up, i) (.up, j) : ℂ) * Complex.I_sq

/-- At half-filling $\mu = r = s = 0$ with $w_2 = 1$ on a bipartite lattice, every step of
`w2ReducedSeq` is $Q$-invariant (`qConj εu`), agrees with `w2HalfFillingZeroRSSeq`, and reduces
the energy functional to `w2HalfFillingEnergyW`. -/
theorem theorem_4_2_b [DecidableEq Γ] [Fintype Γ] (P : BipartitePartition Γ) {ε : Matrix Γ Γ ℝ}
    (hε_symm : εᵀ = ε) (hε_off : P.IsOffMatrix ε) {u εu : ℝ} (hεu : εu ^ 2 = 1)
    (hu : u = εu * |u|) (dt : ℝ) (dy : ℕ → Γ → ℝ) (k : ℕ) :
    let S := w2ReducedSeq ε 0 0 0 u εu dt dy k
    spinBlock S.rho .down .down = spinBlock S.rho .up .up ∧
      spinBlock S.f .down .down = spinBlock S.f .up .up ∧
      spinBlock S.rho .down .up = εu • spinBlock S.rho .up .down ∧
      spinBlock S.f .down .up = εu • spinBlock S.f .up .down ∧
      S = w2HalfFillingZeroRSSeq ε u εu dt dy k ∧
      realEnergyW ε 0 0 0 u S.rho S.f (swapP * S.f * swapP) =
        w2HalfFillingEnergyW ε u (spinBlock S.rho .up .up) (spinBlock S.rho .up .down) := by
  have huε_pos : u * εu = |u| := by
    calc u * εu = (εu * |u|) * εu := by conv_lhs => rw [hu]
      _ = εu ^ 2 * |u| := by ring
      _ = |u| := by rw [hεu, one_mul]
  have hQ : let S := w2ReducedSeq ε 0 0 0 u εu dt dy k
      qConj εu S.rho = S.rho ∧ qConj εu S.f = S.f ∧
        S = w2HalfFillingZeroRSSeq ε u εu dt dy k := by
    induction k with
    | zero => simp [w2ReducedSeq_zero, w2HalfFillingZeroRSSeq, qConj_zero]
    | succ k ih =>
      obtain ⟨hQρ, hQF, hEq⟩ := ih
      set S := w2ReducedSeq ε 0 0 0 u εu dt dy k with hS_def
      have h41k := theorem_4_1 P hε_symm hε_off 0 0 u εu dt dy k
      have h41k1 := theorem_4_1 P hε_symm hε_off 0 0 u εu dt dy (k + 1)
      have hFskew : S.fᵀ = -S.f := (w2ReducedSeq_symm_skew ε 0 0 0 u εu dt hε_symm dy k).2
      have hρdu : spinBlock S.rho .down .up = εu • spinBlock S.rho .up .down :=
        ((qConj_eq_self_iff_blocks hεu S.rho).mp hQρ).2
      have hdhEq : w2HalfFillingDh ε 0 0 u εu dt (dy k) S.rho =
          w2HalfFillingZeroRSDh ε u εu dt (dy k) S.rho := by
        ext ⟨σ, i⟩ ⟨τ, j⟩
        have hdu_ii : S.rho (.down, i) (.up, i) = εu * S.rho (.up, i) (.down, i) :=
          congr_fun (congr_fun hρdu i) i
        cases σ <;> cases τ <;> by_cases hij : i = j <;>
          simp only [w2HalfFillingDh, w2HalfFillingZeroRSDh, h0UpperReal_def, Matrix.sub_apply,
            Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, ofSpinBlocks_up_up,
            ofSpinBlocks_up_down, ofSpinBlocks_down_up, ofSpinBlocks_down_down, Matrix.zero_apply,
            diagExtract_apply, spinBlock_apply, smul_eq_mul, zero_smul, sub_zero, sub_self, hij,
            ↓reduceIte, mul_zero, add_zero]
        · subst hij
          linear_combination (u * dt / 2) * hdu_ii + dt * S.rho (.up, i) (.down, i) / 2 * huε_pos
        · subst hij
          linear_combination dt * S.rho (.up, i) (.down, i) / 2 * hu
      set dh := w2HalfFillingZeroRSDh ε u εu dt (dy k) S.rho with hdh_def
      have hQdh : qConj εu dh = dh := by
        rw [qConj_eq_self_iff_blocks hεu]
        refine ⟨by ext i j; simp [dh, w2HalfFillingZeroRSDh], by
          ext i j; by_cases hij : i = j
          · simp [dh, w2HalfFillingZeroRSDh, diagExtract_apply, hij]; ring
          · simp [dh, w2HalfFillingZeroRSDh, diagExtract_apply, hij]⟩
      have hQdhT : qConj εu dhᵀ = dhᵀ := by rw [← qConj_transpose, hQdh]
      have hQρT : qConj εu S.rhoᵀ = S.rhoᵀ := by rw [← qConj_transpose, hQρ]
      have hQFt : qConj εu (swapP * S.f * swapP) = swapP * S.f * swapP := by
        rw [qConj_swapP_conj, hQF]
      have hStepF_eq : w2HalfFillingStepF dh S.rho S.f =
          w2HalfFillingZeroRSStepF dh S.rho S.f := by
        simp [w2HalfFillingStepF, w2HalfFillingZeroRSStepF, transpose_mul, hFskew,
          sub_eq_add_neg, Matrix.mul_assoc]
      have hQStepρ : qConj εu (w2HalfFillingStepRho dh S.rho S.f) =
          w2HalfFillingStepRho dh S.rho S.f := by
        rw [w2HalfFillingStepRho, qConj_smul, qConj_sub, qConj_mul hεu, qConj_mul hεu,
          qConj_mul hεu, qConj_mul hεu, qConj_sub, qConj_add, qConj_one, hQF, hQdh, hQFt,
          hQρ, hQdhT]
      have hQStepF : qConj εu (w2HalfFillingZeroRSStepF dh S.rho S.f) =
          w2HalfFillingZeroRSStepF dh S.rho S.f := by
        rw [w2HalfFillingZeroRSStepF, qConj_smul, qConj_sub, ← qConj_transpose,
          qConj_mul hεu, qConj_mul hεu, qConj_sub, qConj_one, hQF, hQdh, hQρT]
      have hS1 : w2ReducedSeq ε 0 0 0 u εu dt dy (k + 1) =
          w2HalfFillingZeroRSStep ε u εu dt (dy k) S := by
        rw [h41k1.2.2.2.2.2.2.2.2.2.2, w2HalfFillingSeq, ← h41k.2.2.2.2.2.2.2.2.2.2, ← hS_def,
          w2HalfFillingStep, hdhEq, hStepF_eq, w2HalfFillingZeroRSStep]
      rw [hS1]
      refine ⟨?_, ?_, ?_⟩
      · simp only [w2HalfFillingZeroRSStep, ← hdh_def, qConj_add, hQρ, hQStepρ]
      · simp only [w2HalfFillingZeroRSStep, ← hdh_def, qConj_add, hQF, hQStepF]
      · rw [w2HalfFillingZeroRSSeq, ← hEq]
  obtain ⟨hQρ, hQF, hEq⟩ := hQ
  obtain ⟨hρdd, hρdu⟩ := (qConj_eq_self_iff_blocks hεu _).mp hQρ
  obtain ⟨hFdd, hFdu⟩ := (qConj_eq_self_iff_blocks hεu _).mp hQF
  have h41 := theorem_4_1 P hε_symm hε_off 0 0 u εu dt dy k
  refine ⟨hρdd, hFdd, hρdu, hFdu, hEq, ?_⟩
  set S := w2ReducedSeq ε 0 0 0 u εu dt dy k
  rw [realEnergyW_def, w2HalfFillingEnergyW]
  have hsum : ∑ j : Γ, (spinBlock S.rho .up .up j j * spinBlock S.rho .down .down j j -
      spinBlock S.rho .up .down j j * spinBlock S.rho .down .up j j +
      spinBlock S.f .up .down j j * spinBlock (swapP * S.f * swapP) .up .down j j) =
      -εu * ∑ j : Γ, (spinBlock S.rho .up .down j j) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hρuu0 := h41.2.2.2.2.2.2.2.2.2.1 .up j
    have hFud0 := P.isOffMatrix_diag_eq_zero h41.2.2.2.2.2.2.1 j
    have hduj := congr_fun (congr_fun hρdu j) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hduj
    rw [hρuu0, hFud0, hduj]; ring
  rw [hsum, hρdd]
  simp only [zero_smul, sub_zero, add_zero, Matrix.mul_add, Matrix.trace_add]
  linear_combination -(∑ j : Γ, spinBlock S.rho .up .down j j ^ 2) / 4 * huε_pos
end PartB
end Theorem4_2

section ZeroTempRescaling
variable {Γ : Type*}

/-- Deterministic $w_1 = 1$ ODE effective Hamiltonian $h_{\uparrow\uparrow}(\phi)$. -/
noncomputable def w1ODEH [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u : ℝ) (φ : Γ → ℝ)
    (ρUp : Matrix Γ Γ ℝ) : Matrix Γ Γ ℝ :=
  -ε + ((|u| / 2) • diagExtract ρUp) - Real.sqrt |u| • Matrix.diagonal φ

/-- Deterministic $w_1 = 1$ ODE drift $d\rho_{\uparrow\uparrow}/dt$. -/
noncomputable def w1ODEDriftRho [DecidableEq Γ] [Fintype Γ] (h ρUp FUp : Matrix Γ Γ ℝ) :
    Matrix Γ Γ ℝ :=
  (1 / 2 : ℝ) • ((1 - FUp) * h * (1 + FUp) - ρUp * h * ρUp)

/-- Deterministic $w_1 = 1$ ODE drift $dF_{\uparrow\uparrow}/dt$. -/
noncomputable def w1ODEDriftF [DecidableEq Γ] [Fintype Γ] (h ρUp FUp : Matrix Γ Γ ℝ) :
    Matrix Γ Γ ℝ :=
  (1 / 2 : ℝ) • ((1 - FUp) * h * ρUp - ((1 - FUp) * h * ρUp)ᵀ)

/-- Deterministic $w_2 = 1$ ODE effective Hamiltonian $h(\xi)$. -/
noncomputable def w2ODEH [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u εu : ℝ) (ξ : Γ → ℝ)
    (ρ : RMat Γ) : RMat Γ :=
  -(ofSpinBlocks ε 0 0 ε) +
    ((|u| / 2) • ofSpinBlocks 0 (diagExtract (spinBlock ρ .up .down))
      (εu • diagExtract (spinBlock ρ .up .down)) 0) -
    Real.sqrt |u| • ofSpinBlocks 0 (Matrix.diagonal ξ) (εu • Matrix.diagonal ξ) 0

/-- Deterministic $w_2 = 1$ ODE drift $d\rho/dt$. -/
noncomputable def w2ODEDriftRho [DecidableEq Γ] [Fintype Γ] (h ρ F : RMat Γ) : RMat Γ :=
  (1 / 2 : ℝ) • ((1 - F) * h * (1 + swapP * F * swapP) - ρ * hᵀ * ρ)

/-- Deterministic $w_2 = 1$ ODE drift $dF/dt$. -/
noncomputable def w2ODEDriftF [DecidableEq Γ] [Fintype Γ] (h ρ F : RMat Γ) : RMat Γ :=
  (1 / 2 : ℝ) • ((1 - F) * h * ρᵀ - ((1 - F) * h * ρᵀ)ᵀ)

theorem w1HalfFillingDh_rescaled [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ)
    (φ : Γ → ℝ) (ρUp : Matrix Γ Γ ℝ) :
    w1HalfFillingDh ε u dt (dt • φ) ρUp = dt • w1ODEH ε u φ ρUp := by
  ext i j; by_cases h : i = j
  · simp [w1HalfFillingDh, w1ODEH, diagExtract_apply, h]; ring
  · simp [w1HalfFillingDh, w1ODEH, diagExtract_apply, h]

theorem w1HalfFillingStep_rescaled [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u : ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) (φ : Γ → ℝ) (S : W1UpPair Γ) :
    w1HalfFillingStep ε u dt (Real.sqrt dt • (Real.sqrt dt • φ)) S =
      ⟨S.rhoUp + dt • w1ODEDriftRho (w1ODEH ε u φ S.rhoUp) S.rhoUp S.fUp,
        S.fUp + dt • w1ODEDriftF (w1ODEH ε u φ S.rhoUp) S.rhoUp S.fUp⟩ := by
  have hsq : Real.sqrt dt • (Real.sqrt dt • φ) = dt • φ := by
    rw [smul_smul, Real.mul_self_sqrt hdt]
  rw [hsq, w1HalfFillingStep, w1HalfFillingDh_rescaled]
  ext i j <;> simp [w1HalfFillingStepRho, w1HalfFillingStepF, w1ODEDriftRho, w1ODEDriftF,
    transpose_smul, smul_sub] <;> ring

theorem w2HalfFillingZeroRSDh_rescaled [DecidableEq Γ] (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ)
    (ξ : Γ → ℝ) (ρ : RMat Γ) :
    w2HalfFillingZeroRSDh ε u εu dt (dt • ξ) ρ = dt • w2ODEH ε u εu ξ ρ := by
  ext ⟨σ, i⟩ ⟨τ, j⟩; cases σ <;> cases τ <;> by_cases h : i = j <;>
    simp [w2HalfFillingZeroRSDh, w2ODEH, diagExtract_apply, h] <;> ring

theorem w2HalfFillingZeroRSStep_rescaled [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ)
    (u εu : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (ξ : Γ → ℝ) (S : W2SpinPair Γ) :
    w2HalfFillingZeroRSStep ε u εu dt (Real.sqrt dt • (Real.sqrt dt • ξ)) S =
      ⟨S.rho + dt • w2ODEDriftRho (w2ODEH ε u εu ξ S.rho) S.rho S.f,
        S.f + dt • w2ODEDriftF (w2ODEH ε u εu ξ S.rho) S.rho S.f⟩ := by
  have hsq : Real.sqrt dt • (Real.sqrt dt • ξ) = dt • ξ := by
    rw [smul_smul, Real.mul_self_sqrt hdt]
  rw [hsq, w2HalfFillingZeroRSStep, w2HalfFillingZeroRSDh_rescaled]
  ext ⟨σ, i⟩ ⟨τ, j⟩ <;> simp [w2HalfFillingStepRho, w2HalfFillingZeroRSStepF, w2ODEDriftRho,
    w2ODEDriftF, transpose_smul, smul_sub] <;> ring

/-- Zero-padded extension of a finite-horizon field $\phi \in \mathbb{R}^{k|\Gamma|}$ to
$\mathbb{N} \to \Gamma \to \mathbb{R}$. -/
def finExtend {k : ℕ} (φ : Fin k → Γ → ℝ) : ℕ → Γ → ℝ :=
  fun n ↦ if h : n < k then φ ⟨n, h⟩ else 0

private lemma finExtend_smul {k : ℕ} (c : ℝ) (φ : Fin k → Γ → ℝ) (n : ℕ) :
    finExtend (c • φ) n = c • finExtend φ n := by
  ext j; by_cases h : n < k <;> simp [finExtend, h]

/-- Discrete $w_1 = 1$ SDE trajectory driven by standard normal fields $\phi \in
\mathbb{R}^{k|\Gamma|}$ with Brownian increments $\sqrt{dt}\,\phi$. -/
noncomputable def w1Traj [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ}
    (φ : Fin k → Γ → ℝ) : ℕ → W1UpPair Γ :=
  w1HalfFillingSeq ε u dt (fun m ↦ Real.sqrt dt • finExtend φ m)

/-- Rescaled $w_1 = 1$ Euler-ODE trajectory driven by $dt\,\tilde\phi$. -/
noncomputable def w1ODETraj [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ) {k : ℕ}
    (φ : Fin k → Γ → ℝ) : ℕ → W1UpPair Γ :=
  w1HalfFillingSeq ε u dt (fun m ↦ dt • finExtend φ m)

/-- Discrete $w_2 = 1$ SDE trajectory driven by $\xi \in \mathbb{R}^{k|\Gamma|}$ with Brownian
increments $\sqrt{dt}\,\xi$. -/
noncomputable def w2Traj [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ}
    (ξ : Fin k → Γ → ℝ) : ℕ → W2SpinPair Γ :=
  w2HalfFillingZeroRSSeq ε u εu dt (fun m ↦ Real.sqrt dt • finExtend ξ m)

/-- Rescaled $w_2 = 1$ Euler-ODE trajectory driven by $dt\,\tilde\xi$. -/
noncomputable def w2ODETraj [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) {k : ℕ}
    (ξ : Fin k → Γ → ℝ) : ℕ → W2SpinPair Γ :=
  w2HalfFillingZeroRSSeq ε u εu dt (fun m ↦ dt • finExtend ξ m)

/-- Discrete action functional $V(\phi)$ in the $w_1 = 1$ representation. -/
noncomputable def zeroTempActionW1 [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u dt : ℝ)
    {k : ℕ} (φ : Fin k → Γ → ℝ) : ℝ :=
  (1 / ((k : ℝ) * dt)) * ∑ ℓ : Fin k,
    ((1 / 2 : ℝ) * ∑ j : Γ, (φ ℓ j) ^ 2 +
      w1HalfFillingEnergyW ε u (w1ODETraj ε u dt φ ℓ.1).rhoUp) * dt

/-- Discrete action functional $V(\xi)$ in the $w_2 = 1$ representation. -/
noncomputable def zeroTempActionW2 [DecidableEq Γ] [Fintype Γ] (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ)
    {k : ℕ} (ξ : Fin k → Γ → ℝ) : ℝ :=
  (1 / ((k : ℝ) * dt)) * ∑ ℓ : Fin k,
    ((1 / 2 : ℝ) * ∑ j : Γ, (ξ ℓ j) ^ 2 +
      let ρ := (w2ODETraj ε u εu dt ξ ℓ.1).rho
      w2HalfFillingEnergyW ε u (spinBlock ρ .up .up) (spinBlock ρ .up .down)) * dt

/-- Symmetric $k$-step hypercube cutoff $[-R, R]^{k|\Gamma|}$ for regularized Boltzmann
expectations. -/
def noiseBox (Γ : Type*) (k : ℕ) (R : ℝ) : Set (Fin k → Γ → ℝ) :=
  Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-R) R

@[simp] theorem mem_noiseBox {Γ : Type*} {k : ℕ} {R : ℝ} {φ : Fin k → Γ → ℝ} :
    φ ∈ noiseBox Γ k R ↔ ∀ ℓ j, φ ℓ j ∈ Set.Icc (-R) R := by
  simp only [noiseBox, Set.mem_pi, Set.mem_univ, forall_true_left]

theorem measurableSet_noiseBox {Γ : Type*} [Finite Γ] (k : ℕ) (R : ℝ) :
    MeasurableSet (noiseBox Γ k R) :=
  MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

theorem isCompact_noiseBox {Γ : Type*} (k : ℕ) (R : ℝ) :
    IsCompact (noiseBox Γ k R) :=
  isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem smul_mem_noiseBox_iff {Γ : Type*} {k : ℕ} {c R : ℝ} (hc : 0 < c)
    {φ : Fin k → Γ → ℝ} : c • φ ∈ noiseBox Γ k (c * R) ↔ φ ∈ noiseBox Γ k R := by
  simp only [mem_noiseBox, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
  refine forall₂_congr fun ℓ j ↦ ?_
  rw [show -(c * R) = c * (-R) by ring]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_mul_le_mul_left h1 hc, le_of_mul_le_mul_left h2 hc⟩,
    fun ⟨h1, h2⟩ ↦ ⟨mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hc.le⟩⟩

theorem measure_noiseBox_pos {Γ : Type*} [Fintype Γ] (k : ℕ) {R : ℝ} (hR : 0 < R) :
    0 < (volume : Measure (Fin k → Γ → ℝ)) (noiseBox Γ k R) := by
  let openBox : Set (Fin k → Γ → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Ioo (-R) R
  have hopen : IsOpen openBox :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hne : (0 : Fin k → Γ → ℝ) ∈ openBox := by
    simp [openBox, Set.mem_Ioo, hR]
  have hsub : openBox ⊆ noiseBox Γ k R := fun φ hφ ↦ by
    simp only [openBox, Set.mem_univ_pi, Set.mem_Ioo] at hφ
    exact mem_noiseBox.mpr fun ℓ j ↦ ⟨(hφ ℓ j).1.le, (hφ ℓ j).2.le⟩
  exact lt_of_lt_of_le (hopen.measure_pos volume ⟨0, hne⟩) (measure_mono hsub)

/-- Exact Haar/Lebesgue scaling cancellation in a ratio of integrable functions with nonzero
denominator under $x = c\,\tilde x$ ($c \ne 0$). -/
theorem integral_ratio_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ} (hc : c ≠ 0) (f g : E → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hgz : ∫ x, g x ∂μ ≠ 0) :
    Integrable (fun x ↦ f (c • x)) μ ∧ Integrable (fun x ↦ g (c • x)) μ ∧
      (∫ x, g (c • x) ∂μ ≠ 0) ∧
      (∫ x, f x ∂μ) / (∫ x, g x ∂μ) = (∫ x, f (c • x) ∂μ) / (∫ x, g (c • x) ∂μ) := by
  have hfc : Integrable (fun x ↦ f (c • x)) μ := hf.comp_smul hc
  have hgc : Integrable (fun x ↦ g (c • x)) μ := hg.comp_smul hc
  have hscale : |(c ^ Module.finrank ℝ E)⁻¹| ≠ 0 :=
    abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hc))
  have hgz' : ∫ x, g (c • x) ∂μ ≠ 0 := by
    rw [Measure.integral_comp_smul μ g c, smul_eq_mul]
    exact mul_ne_zero hscale hgz
  refine ⟨hfc, hgc, hgz', ?_⟩
  rw [Measure.integral_comp_smul μ f c, Measure.integral_comp_smul μ g c]
  simp only [smul_eq_mul]
  exact (mul_div_mul_left _ _ hscale).symm

private lemma integral_pos_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ} (hc : c ≠ 0) (g : E → ℝ)
    (hg : 0 < ∫ x, g x ∂μ) : 0 < ∫ x, g (c • x) ∂μ := by
  rw [Measure.integral_comp_smul μ g c, smul_eq_mul]
  exact mul_pos (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hc))) hg

private lemma gauss_mul_boltzmann_rescaled [Fintype Γ] {dt : ℝ} (hdt : 0 < dt) {k : ℕ}
    (hk : 0 < k) (φ : Fin k → Γ → ℝ) (W : Fin k → ℝ) :
    Real.exp (-∑ ℓ : Fin k, W ℓ * dt) *
        (∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-(((Real.sqrt dt • φ) ℓ j) ^ 2 / 2))) =
      Real.exp (-(((k : ℝ) * dt) *
        ((1 / ((k : ℝ) * dt)) * ∑ ℓ : Fin k,
          ((1 / 2 : ℝ) * ∑ j : Γ, (φ ℓ j) ^ 2 + W ℓ) * dt))) := by
  have hβ : (k : ℝ) * dt ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hdt.ne'
  rw [← mul_assoc, mul_one_div_cancel hβ, one_mul]
  simp_rw [← Real.exp_sum]
  rw [← Real.exp_add]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hdt.le,
    Finset.sum_neg_distrib, ← neg_add, ← Finset.sum_add_distrib, add_mul]
  congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [add_comm, Finset.mul_sum, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Gaussian rescaling ratio in the $w_1 = 1$ representation under explicit integrability and
positive-partition hypotheses: under $\phi_{j,\ell} = \sqrt{dt}\,\tilde\phi_{j,\ell}$,
integrability and positivity are preserved and the Jacobian cancels identically. -/
theorem zeroTemp_boltzmann_rescaling_ratio_w1 [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u dt : ℝ) (hdt : 0 < dt) {k : ℕ} (hk : 0 < k)
    (hnum : Integrable (fun φ : Fin k → Γ → ℝ ↦
      w1HalfFillingEnergyW ε u (w1Traj ε u dt φ k).rhoUp *
        Real.exp (-∑ ℓ : Fin k, w1HalfFillingEnergyW ε u (w1Traj ε u dt φ ℓ.1).rhoUp * dt) *
        ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-((φ ℓ j) ^ 2 / 2))) volume)
    (hden : Integrable (fun φ : Fin k → Γ → ℝ ↦
      Real.exp (-∑ ℓ : Fin k, w1HalfFillingEnergyW ε u (w1Traj ε u dt φ ℓ.1).rhoUp * dt) *
        ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-((φ ℓ j) ^ 2 / 2))) volume)
    (hpos : 0 < ∫ φ : Fin k → Γ → ℝ,
      Real.exp (-∑ ℓ : Fin k, w1HalfFillingEnergyW ε u (w1Traj ε u dt φ ℓ.1).rhoUp * dt) *
        ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-((φ ℓ j) ^ 2 / 2))) :
    let β : ℝ := (k : ℝ) * dt
    let gauss (φ : Fin k → Γ → ℝ) : ℝ :=
      ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-((φ ℓ j) ^ 2 / 2))
    let w1E (S : W1UpPair Γ) : ℝ := w1HalfFillingEnergyW ε u S.rhoUp
    Integrable (fun φ : Fin k → Γ → ℝ ↦
        w1E (w1ODETraj ε u dt φ k) * Real.exp (-β * zeroTempActionW1 ε u dt φ)) volume ∧
      Integrable (fun φ : Fin k → Γ → ℝ ↦ Real.exp (-β * zeroTempActionW1 ε u dt φ)) volume ∧
      (0 < ∫ φ : Fin k → Γ → ℝ, Real.exp (-β * zeroTempActionW1 ε u dt φ)) ∧
      ((∫ φ : Fin k → Γ → ℝ,
          w1E (w1Traj ε u dt φ k) *
            Real.exp (-∑ ℓ : Fin k, w1E (w1Traj ε u dt φ ℓ.1) * dt) * gauss φ) /
        (∫ φ : Fin k → Γ → ℝ,
          Real.exp (-∑ ℓ : Fin k, w1E (w1Traj ε u dt φ ℓ.1) * dt) * gauss φ) =
      (∫ φ : Fin k → Γ → ℝ,
          w1E (w1ODETraj ε u dt φ k) * Real.exp (-β * zeroTempActionW1 ε u dt φ)) /
        (∫ φ : Fin k → Γ → ℝ, Real.exp (-β * zeroTempActionW1 ε u dt φ))) := by
  dsimp only
  have hTraj : ∀ (φ : Fin k → Γ → ℝ) (n : ℕ),
      w1Traj ε u dt (Real.sqrt dt • φ) n = w1ODETraj ε u dt φ n := fun φ n ↦ by
    simp only [w1Traj, w1ODETraj, finExtend_smul, smul_smul, Real.mul_self_sqrt hdt.le]
  have hc : Real.sqrt dt ≠ 0 := (Real.sqrt_pos.mpr hdt).ne'
  obtain ⟨hfc, hgc, _, hrat⟩ := integral_ratio_comp_smul (μ := (volume : Measure (Fin k → Γ → ℝ)))
    hc _ _ hnum hden hpos.ne'
  have heq_f : (fun φ : Fin k → Γ → ℝ ↦
      w1HalfFillingEnergyW ε u (w1Traj ε u dt (Real.sqrt dt • φ) k).rhoUp *
        Real.exp (-∑ ℓ : Fin k, w1HalfFillingEnergyW ε u
          (w1Traj ε u dt (Real.sqrt dt • φ) ℓ.1).rhoUp * dt) *
        ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-(((Real.sqrt dt • φ) ℓ j) ^ 2 / 2))) =
      fun φ ↦ w1HalfFillingEnergyW ε u (w1ODETraj ε u dt φ k).rhoUp *
        Real.exp (-((k : ℝ) * dt) * zeroTempActionW1 ε u dt φ) := funext fun φ ↦ by
    simp_rw [hTraj, mul_assoc, gauss_mul_boltzmann_rescaled hdt hk, neg_mul]; rfl
  have heq_g : (fun φ : Fin k → Γ → ℝ ↦
      Real.exp (-∑ ℓ : Fin k, w1HalfFillingEnergyW ε u
          (w1Traj ε u dt (Real.sqrt dt • φ) ℓ.1).rhoUp * dt) *
        ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-(((Real.sqrt dt • φ) ℓ j) ^ 2 / 2))) =
      fun φ ↦ Real.exp (-((k : ℝ) * dt) * zeroTempActionW1 ε u dt φ) := funext fun φ ↦ by
    simp_rw [hTraj, gauss_mul_boltzmann_rescaled hdt hk, neg_mul]; rfl
  have hpos' : 0 < ∫ φ : Fin k → Γ → ℝ, Real.exp (-((k : ℝ) * dt) * zeroTempActionW1 ε u dt φ) := by
    rw [← heq_g]; exact integral_pos_comp_smul volume hc _ hpos
  rw [heq_f] at hfc hrat; rw [heq_g] at hgc hrat
  exact ⟨hfc, hgc, hpos', hrat⟩

/-- Gaussian rescaling ratio in the $w_2 = 1$ representation under explicit integrability and
positive-partition hypotheses: exact Lebesgue integral ratio identity under
$\xi_{j,\ell} = \sqrt{dt}\,\tilde\xi_{j,\ell}$. -/
theorem zeroTemp_boltzmann_rescaling_ratio_w2 [DecidableEq Γ] [Fintype Γ]
    (ε : Matrix Γ Γ ℝ) (u εu dt : ℝ) (hdt : 0 < dt) {k : ℕ} (hk : 0 < k)
    (hnum : Integrable (fun ξ : Fin k → Γ → ℝ ↦
      w2HalfFillingEnergyW ε u (spinBlock (w2Traj ε u εu dt ξ k).rho .up .up)
          (spinBlock (w2Traj ε u εu dt ξ k).rho .up .down) *
        Real.exp (-∑ ℓ : Fin k, w2HalfFillingEnergyW ε u
          (spinBlock (w2Traj ε u εu dt ξ ℓ.1).rho .up .up)
          (spinBlock (w2Traj ε u εu dt ξ ℓ.1).rho .up .down) * dt) *
        ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-((ξ ℓ j) ^ 2 / 2))) volume)
    (hden : Integrable (fun ξ : Fin k → Γ → ℝ ↦
      Real.exp (-∑ ℓ : Fin k, w2HalfFillingEnergyW ε u
          (spinBlock (w2Traj ε u εu dt ξ ℓ.1).rho .up .up)
          (spinBlock (w2Traj ε u εu dt ξ ℓ.1).rho .up .down) * dt) *
        ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-((ξ ℓ j) ^ 2 / 2))) volume)
    (hpos : 0 < ∫ ξ : Fin k → Γ → ℝ,
      Real.exp (-∑ ℓ : Fin k, w2HalfFillingEnergyW ε u
          (spinBlock (w2Traj ε u εu dt ξ ℓ.1).rho .up .up)
          (spinBlock (w2Traj ε u εu dt ξ ℓ.1).rho .up .down) * dt) *
        ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-((ξ ℓ j) ^ 2 / 2))) :
    let β : ℝ := (k : ℝ) * dt
    let gauss (ξ : Fin k → Γ → ℝ) : ℝ :=
      ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-((ξ ℓ j) ^ 2 / 2))
    let w2E (S : W2SpinPair Γ) : ℝ :=
      w2HalfFillingEnergyW ε u (spinBlock S.rho .up .up) (spinBlock S.rho .up .down)
    Integrable (fun ξ : Fin k → Γ → ℝ ↦
        w2E (w2ODETraj ε u εu dt ξ k) * Real.exp (-β * zeroTempActionW2 ε u εu dt ξ)) volume ∧
      Integrable (fun ξ : Fin k → Γ → ℝ ↦ Real.exp (-β * zeroTempActionW2 ε u εu dt ξ)) volume ∧
      (0 < ∫ ξ : Fin k → Γ → ℝ, Real.exp (-β * zeroTempActionW2 ε u εu dt ξ)) ∧
      ((∫ ξ : Fin k → Γ → ℝ,
          w2E (w2Traj ε u εu dt ξ k) *
            Real.exp (-∑ ℓ : Fin k, w2E (w2Traj ε u εu dt ξ ℓ.1) * dt) * gauss ξ) /
        (∫ ξ : Fin k → Γ → ℝ,
          Real.exp (-∑ ℓ : Fin k, w2E (w2Traj ε u εu dt ξ ℓ.1) * dt) * gauss ξ) =
      (∫ ξ : Fin k → Γ → ℝ,
          w2E (w2ODETraj ε u εu dt ξ k) * Real.exp (-β * zeroTempActionW2 ε u εu dt ξ)) /
        (∫ ξ : Fin k → Γ → ℝ, Real.exp (-β * zeroTempActionW2 ε u εu dt ξ))) := by
  dsimp only
  have hTraj : ∀ (ξ : Fin k → Γ → ℝ) (n : ℕ),
      w2Traj ε u εu dt (Real.sqrt dt • ξ) n = w2ODETraj ε u εu dt ξ n := fun ξ n ↦ by
    simp only [w2Traj, w2ODETraj, finExtend_smul, smul_smul, Real.mul_self_sqrt hdt.le]
  have hc : Real.sqrt dt ≠ 0 := (Real.sqrt_pos.mpr hdt).ne'
  obtain ⟨hfc, hgc, _, hrat⟩ := integral_ratio_comp_smul (μ := (volume : Measure (Fin k → Γ → ℝ)))
    hc _ _ hnum hden hpos.ne'
  have heq_f : (fun ξ : Fin k → Γ → ℝ ↦
      w2HalfFillingEnergyW ε u (spinBlock (w2Traj ε u εu dt (Real.sqrt dt • ξ) k).rho .up .up)
          (spinBlock (w2Traj ε u εu dt (Real.sqrt dt • ξ) k).rho .up .down) *
        Real.exp (-∑ ℓ : Fin k, w2HalfFillingEnergyW ε u
          (spinBlock (w2Traj ε u εu dt (Real.sqrt dt • ξ) ℓ.1).rho .up .up)
          (spinBlock (w2Traj ε u εu dt (Real.sqrt dt • ξ) ℓ.1).rho .up .down) * dt) *
        ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-(((Real.sqrt dt • ξ) ℓ j) ^ 2 / 2))) =
      fun ξ ↦ w2HalfFillingEnergyW ε u (spinBlock (w2ODETraj ε u εu dt ξ k).rho .up .up)
          (spinBlock (w2ODETraj ε u εu dt ξ k).rho .up .down) *
        Real.exp (-((k : ℝ) * dt) * zeroTempActionW2 ε u εu dt ξ) := funext fun ξ ↦ by
    simp_rw [hTraj, mul_assoc, gauss_mul_boltzmann_rescaled hdt hk, neg_mul]; rfl
  have heq_g : (fun ξ : Fin k → Γ → ℝ ↦
      Real.exp (-∑ ℓ : Fin k, w2HalfFillingEnergyW ε u
          (spinBlock (w2Traj ε u εu dt (Real.sqrt dt • ξ) ℓ.1).rho .up .up)
          (spinBlock (w2Traj ε u εu dt (Real.sqrt dt • ξ) ℓ.1).rho .up .down) * dt) *
        ∏ ℓ : Fin k, ∏ j : Γ, Real.exp (-(((Real.sqrt dt • ξ) ℓ j) ^ 2 / 2))) =
      fun ξ ↦ Real.exp (-((k : ℝ) * dt) * zeroTempActionW2 ε u εu dt ξ) := funext fun ξ ↦ by
    simp_rw [hTraj, gauss_mul_boltzmann_rescaled hdt hk, neg_mul]; rfl
  have hpos' : 0 < ∫ ξ : Fin k → Γ → ℝ,
      Real.exp (-((k : ℝ) * dt) * zeroTempActionW2 ε u εu dt ξ) := by
    rw [← heq_g]; exact integral_pos_comp_smul volume hc _ hpos
  rw [heq_f] at hfc hrat; rw [heq_g] at hgc hrat
  exact ⟨hfc, hgc, hpos', hrat⟩

end ZeroTempRescaling

end Papers.arxiv_2511_13581


