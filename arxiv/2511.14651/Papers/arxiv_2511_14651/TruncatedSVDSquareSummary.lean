module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naumann, "Derivative of the truncated
   singular value and eigen decomposition", arXiv:2511.14651, https://arxiv.org/abs/2511.14651.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14651.TruncatedSVDSquare

/-!
# Truncated Singular Value Decomposition: Square Case Summary Formulas

Summary formulas, diagonal gauge-splitting properties, full differential reconstruction, and
diagonal gauge sign analysis for Section 2.3 (lines 329–341) of Jan Naumann, *Derivative of the
truncated singular value and eigen decomposition* (`arXiv:2511.14651`).

## Main declarations

- `svdSummaryDS`, `svdSummaryDiagGauge`, `svdSummaryU1Symm`, `svdSummaryV1Symm`,
  `svdSummaryU2`, `svdSummaryV2`, `svdSummaryDUSymm`, `svdSummaryDVSymm`.
- `svdSummaryDS_eq_dS`, `svdSummaryU1Symm_eq_svdU1`, `svdSummaryV1Symm_eq_svdV1`,
  `svdSquare_reconstructs_dA`, `svdSquare_reconstructs_dA_of_isTruncatedSVD`.
- `svdSquare_repaired_gauge_sum`, `svdSquare_paper_plus_gauge_defect`.

## Source correspondence & errata

Correspondence with `main.tex`: Section 2.3 Summary (lines 329–341).
Errata: line 338 writes `+ (1 / 2) * S⁻¹ ⊙ (1 / 2) * (Uᴴ dA V - Vᴴ dAᴴ U)` for
`\widetilde{\dd V}_1`, matching `\widetilde{\dd U}_1` (line 337); because `\widetilde{\dd V}_1`
is anti-Hermitian, the line 305 constraint requires `-` in `svdSummaryV1Symm`
(`svdSquare_repaired_gauge_sum`, `svdSquare_paper_plus_gauge_defect`).
-/

@[expose] public section

namespace Papers.arxiv_2511_14651

open Matrix
open scoped Matrix
open Filter Topology

section Section23Summary

section SummaryDefs

variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m]

/-- Summary closed-form formula for `dS` (line 331). -/
noncomputable def svdSummaryDS [DecidableEq ι₁] (U₀ : Matrix n ι₁ ℂ) (V₀ : Matrix m ι₁ ℂ)
    (dA : Matrix n m ℂ) : Matrix ι₁ ι₁ ℝ :=
  diagonal fun i ↦ ((U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀) i i).re / 2
/-- Defining formula for `svdSummaryDS`. -/
theorem svdSummaryDS_def [DecidableEq ι₁] (U₀ : Matrix n ι₁ ℂ) (V₀ : Matrix m ι₁ ℂ)
    (dA : Matrix n m ℂ) :
    svdSummaryDS U₀ V₀ dA = diagonal fun i ↦ ((U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀) i i).re / 2 := rfl
@[simp, grind =]
theorem svdSummaryDS_apply [DecidableEq ι₁] (U₀ : Matrix n ι₁ ℂ) (V₀ : Matrix m ι₁ ℂ)
    (dA : Matrix n m ℂ) (i j : ι₁) : svdSummaryDS U₀ V₀ dA i j =
      if i = j then ((U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀) i i).re / 2 else 0 := by
  rw [svdSummaryDS_def, diagonal_apply]
/-- `svdSummaryDS` is always diagonal. -/
theorem svdSummaryDS_isDiag [DecidableEq ι₁] (U₀ : Matrix n ι₁ ℂ) (V₀ : Matrix m ι₁ ℂ)
    (dA : Matrix n m ℂ) : (svdSummaryDS U₀ V₀ dA).IsDiag := isDiag_diagonal _

/-- Embedding `svdSummaryDS` into `ℂ` equals the diagonal Hadamard projection. -/
theorem svdSummaryDS_map_ofReal [DecidableEq ι₁] (U₀ : Matrix n ι₁ ℂ) (V₀ : Matrix m ι₁ ℂ)
    (dA : Matrix n m ℂ) : (svdSummaryDS U₀ V₀ dA).map Complex.ofReal =
      (1 : Matrix ι₁ ι₁ ℂ) ⊙ ((1 / 2 : ℂ) • (U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀)) := by
  have hH : (U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀).IsHermitian := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using isHermitian_add_conjTranspose (U₀ᴴ * dA * V₀)
  ext i j; by_cases hij : i = j
  · subst hij
    have him : ((U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀) i i).im = 0 := by
      have h := congrArg Complex.im (show star ((U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀) i i) =
          (U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀) i i from
        by simpa [conjTranspose_apply] using Matrix.ext_iff.mpr hH.eq i i)
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    have hre : (((U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀) i i).re : ℂ) =
        (U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀) i i := Complex.ext rfl (by simpa using him.symm)
    rw [map_apply, svdSummaryDS_apply, ite_eq_left rfl, hadamard_apply, one_apply_eq, one_mul,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat, hre]; ring
  · simp [svdSummaryDS_apply, hij]

section KeptDefs

variable [Fintype ι₁] [DecidableEq ι₁]
  (U₀ : Matrix n ι₁ ℂ) (S₀ : Matrix ι₁ ι₁ ℝ) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ)

/-- Diagonal gauge term `S⁻¹ ⊙ ((1 / 2 : ℂ) • (U₀ᴴ * dA * V₀ - V₀ᴴ * dAᴴ * U₀))` (line 305). -/
noncomputable def svdSummaryDiagGauge : Matrix ι₁ ι₁ ℂ :=
  (S₀.map Complex.ofReal)⁻¹ ⊙ ((1 / 2 : ℂ) • (U₀ᴴ * dA * V₀ - V₀ᴴ * dAᴴ * U₀))
/-- Defining formula for `svdSummaryDiagGauge`. -/
theorem svdSummaryDiagGauge_def : svdSummaryDiagGauge U₀ S₀ V₀ dA =
    (S₀.map Complex.ofReal)⁻¹ ⊙ ((1 / 2 : ℂ) • (U₀ᴴ * dA * V₀ - V₀ᴴ * dAᴴ * U₀)) := rfl
@[simp, grind =]
theorem svdSummaryDiagGauge_apply (i j : ι₁) : svdSummaryDiagGauge U₀ S₀ V₀ dA i j =
    (S₀.map Complex.ofReal)⁻¹ i j * ((2 : ℂ)⁻¹ * (U₀ᴴ * dA * V₀ - V₀ᴴ * dAᴴ * U₀) i j) := by
  rw [svdSummaryDiagGauge_def]; simp [one_div]

/-- Symmetric-gauge summary formula for `svdU1` (line 337). -/
noncomputable def svdSummaryU1Symm : Matrix ι₁ ι₁ ℂ :=
  invSqDiffKernel (diag S₀) ⊙
      (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) +
    (1 / 2 : ℂ) • svdSummaryDiagGauge U₀ S₀ V₀ dA
/-- Defining formula for `svdSummaryU1Symm`. -/
theorem svdSummaryU1Symm_def : svdSummaryU1Symm U₀ S₀ V₀ dA = invSqDiffKernel (diag S₀) ⊙
      (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) +
    (1 / 2 : ℂ) • svdSummaryDiagGauge U₀ S₀ V₀ dA := rfl
@[simp, grind =]
theorem svdSummaryU1Symm_apply (i j : ι₁) : svdSummaryU1Symm U₀ S₀ V₀ dA i j =
    invSqDiffKernel (diag S₀) i j *
        (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) i j +
      (2 : ℂ)⁻¹ * svdSummaryDiagGauge U₀ S₀ V₀ dA i j := by
  rw [svdSummaryU1Symm_def]; simp [one_div]

/-- Repaired symmetric-gauge summary formula for `svdV1`, using `- (1 / 2 : ℂ) •` before
`svdSummaryDiagGauge` (repairing the `+` sign in line 338 of the paper). -/
noncomputable def svdSummaryV1Symm : Matrix ι₁ ι₁ ℂ :=
  invSqDiffKernel (diag S₀) ⊙
      (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) -
    (1 / 2 : ℂ) • svdSummaryDiagGauge U₀ S₀ V₀ dA
/-- Defining formula for `svdSummaryV1Symm`. -/
theorem svdSummaryV1Symm_def : svdSummaryV1Symm U₀ S₀ V₀ dA = invSqDiffKernel (diag S₀) ⊙
      (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) -
    (1 / 2 : ℂ) • svdSummaryDiagGauge U₀ S₀ V₀ dA := rfl
@[simp, grind =]
theorem svdSummaryV1Symm_apply (i j : ι₁) : svdSummaryV1Symm U₀ S₀ V₀ dA i j =
    invSqDiffKernel (diag S₀) i j *
        (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) i j -
      (2 : ℂ)⁻¹ * svdSummaryDiagGauge U₀ S₀ V₀ dA i j := by
  rw [svdSummaryV1Symm_def]; simp [one_div]

end KeptDefs

section CrossDefs

variable [Fintype ι₁] [Fintype ι₂]
  (U₀ : Matrix n ι₁ ℂ) (S₀ : Matrix ι₁ ι₁ ℝ) (V₀ : Matrix m ι₁ ℂ)
  (U_perp₀ : Matrix n ι₂ ℂ) (S_perp₀ : Matrix ι₂ ι₂ ℝ) (V_perp₀ : Matrix m ι₂ ℂ)
  (dA : Matrix n m ℂ)

/-- Closed-form summary formula for `svdU2` (line 339). -/
noncomputable def svdSummaryU2 : Matrix ι₂ ι₁ ℂ :=
  rectInvSqDiffKernel (diag S_perp₀) (diag S₀) ⊙ (U_perp₀ᴴ * dA * V₀ * S₀.map Complex.ofReal +
    S_perp₀.map Complex.ofReal * V_perp₀ᴴ * dAᴴ * U₀)
/-- Defining formula for `svdSummaryU2`. -/
theorem svdSummaryU2_def : svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA =
    rectInvSqDiffKernel (diag S_perp₀) (diag S₀) ⊙ (U_perp₀ᴴ * dA * V₀ * S₀.map Complex.ofReal +
      S_perp₀.map Complex.ofReal * V_perp₀ᴴ * dAᴴ * U₀) := rfl
@[simp, grind =]
theorem svdSummaryU2_apply (i : ι₂) (j : ι₁) :
    svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA i j =
      rectInvSqDiffKernel (diag S_perp₀) (diag S₀) i j *
        (U_perp₀ᴴ * dA * V₀ * S₀.map Complex.ofReal +
          S_perp₀.map Complex.ofReal * V_perp₀ᴴ * dAᴴ * U₀) i j := by
  rw [svdSummaryU2_def]; simp

/-- Closed-form summary formula for `svdV2` (line 340). -/
noncomputable def svdSummaryV2 : Matrix ι₂ ι₁ ℂ :=
  rectInvSqDiffKernel (diag S_perp₀) (diag S₀) ⊙ (S_perp₀.map Complex.ofReal * U_perp₀ᴴ * dA * V₀ +
    V_perp₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal)
/-- Defining formula for `svdSummaryV2`. -/
theorem svdSummaryV2_def : svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA =
    rectInvSqDiffKernel (diag S_perp₀) (diag S₀) ⊙
      (S_perp₀.map Complex.ofReal * U_perp₀ᴴ * dA * V₀ +
        V_perp₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) := rfl
@[simp, grind =]
theorem svdSummaryV2_apply (i : ι₂) (j : ι₁) :
    svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA i j =
      rectInvSqDiffKernel (diag S_perp₀) (diag S₀) i j *
        (S_perp₀.map Complex.ofReal * U_perp₀ᴴ * dA * V₀ +
          V_perp₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) i j := by
  rw [svdSummaryV2_def]; simp

/-- Symmetric-gauge summary formula for `dU` in the square case (line 332). -/
noncomputable def svdSummaryDUSymm [DecidableEq ι₁] : Matrix n ι₁ ℂ :=
  U₀ * svdSummaryU1Symm U₀ S₀ V₀ dA + U_perp₀ * svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
/-- Defining formula for `svdSummaryDUSymm`. -/
theorem svdSummaryDUSymm_def [DecidableEq ι₁] :
    svdSummaryDUSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = U₀ * svdSummaryU1Symm U₀ S₀ V₀ dA +
      U_perp₀ * svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA := rfl
@[simp, grind =]
theorem svdSummaryDUSymm_apply [DecidableEq ι₁] (i : n) (j : ι₁) :
    svdSummaryDUSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA i j =
      (U₀ * svdSummaryU1Symm U₀ S₀ V₀ dA +
        U_perp₀ * svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA) i j := rfl

/-- Repaired symmetric-gauge summary formula for `dV` in the square case (line 333). -/
noncomputable def svdSummaryDVSymm [DecidableEq ι₁] : Matrix m ι₁ ℂ :=
  V₀ * svdSummaryV1Symm U₀ S₀ V₀ dA + V_perp₀ * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
/-- Defining formula for `svdSummaryDVSymm`. -/
theorem svdSummaryDVSymm_def [DecidableEq ι₁] :
    svdSummaryDVSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = V₀ * svdSummaryV1Symm U₀ S₀ V₀ dA +
      V_perp₀ * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA := rfl
@[simp, grind =]
theorem svdSummaryDVSymm_apply [DecidableEq ι₁] (i : m) (j : ι₁) :
    svdSummaryDVSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA i j =
      (V₀ * svdSummaryV1Symm U₀ S₀ V₀ dA +
        V_perp₀ * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA) i j := rfl

end CrossDefs

end SummaryDefs

private lemma isDiag_inv_map_ofReal_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsDiag) : (S.map Complex.ofReal)⁻¹.IsDiag := by
  by_cases hne : ∀ i, S i i ≠ 0
  · rw [inv_map_ofReal_of_isDiag hS hne]; exact isDiag_diagonal _
  · push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
    have hdet : (S.map Complex.ofReal).det = 0 := by
      rw [← hS.diagonal_diag, map_ofReal_diagonal, det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]; exact isDiag_zero

private lemma one_hadamard_of_isDiag {ι α : Type*} [DecidableEq ι] [MulZeroOneClass α]
    {D : Matrix ι ι α} (hD : D.IsDiag) : (1 : Matrix ι ι α) ⊙ D = D := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hD hij]

private lemma one_hadamard_invSqDiffKernel {ι : Type*} [DecidableEq ι] (s : ι → ℝ)
    (M : Matrix ι ι ℂ) : (1 : Matrix ι ι ℂ) ⊙ (invSqDiffKernel s ⊙ M) = 0 := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma hadamard_neg_local {m n α : Type*} [NonUnitalNonAssocRing α] (A B : Matrix m n α) :
    A ⊙ (-B) = -(A ⊙ B) := by ext i j; simp [mul_neg]

private lemma neg_hadamard_local {m n α : Type*} [NonUnitalNonAssocRing α] (A B : Matrix m n α) :
    (-A) ⊙ B = -(A ⊙ B) := by ext i j; simp [neg_mul]

private lemma hadamard_sub_local {m n α : Type*} [NonUnitalNonAssocRing α] (A B C : Matrix m n α) :
    A ⊙ (B - C) = A ⊙ B - A ⊙ C := by ext i j; simp [mul_sub]

private lemma invSqDiffKernel_conjTranspose {ι : Type*} [DecidableEq ι] (s : ι → ℝ) :
    (invSqDiffKernel s)ᴴ = -invSqDiffKernel s := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · have hne : j ≠ i := Ne.symm hij
    simp only [conjTranspose_apply, Matrix.neg_apply, invSqDiffKernel_apply, hne, hij, ↓reduceIte,
      star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← neg_sub (s j ^ 2) (s i ^ 2), Complex.ofReal_neg, inv_neg]

private lemma invSqDiffKernel_hadamard_isAntiHermitian {ι : Type*} [DecidableEq ι]
    (s : ι → ℝ) {B : Matrix ι ι ℂ} (hB : Bᴴ = B) :
    (invSqDiffKernel s ⊙ B)ᴴ = -(invSqDiffKernel s ⊙ B) := by
  rw [conjTranspose_hadamard, hB, invSqDiffKernel_conjTranspose, hadamard_comm, neg_hadamard_local]

private lemma star_half_c : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num

private lemma herm_right_mul_s {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ} (hS₀ : S₀.IsDiag)
    (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal)ᴴ =
      S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal := by
  simp only [conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_map_ofReal_of_isDiag hS₀, Matrix.mul_assoc]; exact add_comm _ _

section GaugeAndAntiHermitian

variable {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [DecidableEq ι₁]

/-- `svdSummaryDiagGauge` is diagonal whenever `S₀` is diagonal. -/
theorem svdSummaryDiagGauge_isDiag (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ} (hS₀ : S₀.IsDiag)
    (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) : (svdSummaryDiagGauge U₀ S₀ V₀ dA).IsDiag := by
  intro _ _ hij
  rw [svdSummaryDiagGauge_def, hadamard_apply, isDiag_inv_map_ofReal_of_isDiag hS₀ hij, zero_mul]

/-- `svdSummaryDiagGauge` is anti-Hermitian whenever `S₀` is diagonal. -/
theorem svdSummaryDiagGauge_isAntiHermitian (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ}
    (hS₀ : S₀.IsDiag) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (svdSummaryDiagGauge U₀ S₀ V₀ dA)ᴴ = -svdSummaryDiagGauge U₀ S₀ V₀ dA := by
  have hSinv : ((S₀.map Complex.ofReal)⁻¹)ᴴ = (S₀.map Complex.ofReal)⁻¹ := by
    rw [conjTranspose_nonsing_inv, conjTranspose_map_ofReal_of_isDiag hS₀]
  have hD : ((1 / 2 : ℂ) • (U₀ᴴ * dA * V₀ - V₀ᴴ * dAᴴ * U₀))ᴴ =
      -((1 / 2 : ℂ) • (U₀ᴴ * dA * V₀ - V₀ᴴ * dAᴴ * U₀)) := by
    simp only [conjTranspose_smul, conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, star_half_c, ← smul_neg, neg_sub]
  rw [svdSummaryDiagGauge_def, conjTranspose_hadamard, hD, hSinv, hadamard_comm, hadamard_neg_local]

/-- `svdSummaryU1Symm` is anti-Hermitian whenever `S₀` is diagonal. -/
theorem svdSummaryU1Symm_isAntiHermitian (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ}
    (hS₀ : S₀.IsDiag) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (svdSummaryU1Symm U₀ S₀ V₀ dA)ᴴ = -svdSummaryU1Symm U₀ S₀ V₀ dA := by
  have hB : (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀)ᴴ =
      U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀ := by
    simp only [conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      conjTranspose_map_ofReal_of_isDiag hS₀, Matrix.mul_assoc]; exact add_comm _ _
  rw [svdSummaryU1Symm_def, conjTranspose_add, invSqDiffKernel_hadamard_isAntiHermitian _ hB,
    conjTranspose_smul, star_half_c, svdSummaryDiagGauge_isAntiHermitian U₀ hS₀ V₀ dA, smul_neg,
    neg_add]

/-- `svdSummaryV1Symm` is anti-Hermitian whenever `S₀` is diagonal. -/
theorem svdSummaryV1Symm_isAntiHermitian (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ}
    (hS₀ : S₀.IsDiag) (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (svdSummaryV1Symm U₀ S₀ V₀ dA)ᴴ = -svdSummaryV1Symm U₀ S₀ V₀ dA := by
  rw [svdSummaryV1Symm_def, conjTranspose_sub,
    invSqDiffKernel_hadamard_isAntiHermitian _ (herm_right_mul_s U₀ hS₀ V₀ dA),
    conjTranspose_smul, star_half_c, svdSummaryDiagGauge_isAntiHermitian U₀ hS₀ V₀ dA, smul_neg,
    sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]

end GaugeAndAntiHermitian

/-- Orthogonality-preserving tangent relation `dU_recᴴ * U₀ + U₀ᴴ * dU_rec = 0`. -/
theorem svdSummaryDUSymm_conjTranspose_mul_add {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (U₀ : Matrix n ι₁ ℂ) (S₀ : Matrix ι₁ ι₁ ℝ) (V₀ : Matrix m ι₁ ℂ)
    (U_perp₀ : Matrix n ι₂ ℂ) (S_perp₀ : Matrix ι₂ ι₂ ℝ) (V_perp₀ : Matrix m ι₂ ℂ)
    (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hU : U₀ᴴ * U₀ = 1)
    (hUpU : U_perp₀ᴴ * U₀ = 0) (hUUp : U₀ᴴ * U_perp₀ = 0) :
    (svdSummaryDUSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * U₀ +
      U₀ᴴ * svdSummaryDUSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = 0 := by
  rw [svdSummaryDUSymm_def, conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.add_mul, Matrix.mul_add]
  simp only [Matrix.mul_assoc]
  rw [hU, hUpU, Matrix.mul_one, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc U₀ᴴ U₀, hU,
    Matrix.one_mul, ← Matrix.mul_assoc U₀ᴴ U_perp₀, hUUp, Matrix.zero_mul, add_zero,
    svdSummaryU1Symm_isAntiHermitian U₀ hS₀ V₀ dA, neg_add_cancel]

/-- Orthogonality-preserving tangent relation `dV_recᴴ * V₀ + V₀ᴴ * dV_rec = 0` for
`dV_rec = svdSummaryDVSymm ...`. -/
theorem svdSummaryDVSymm_conjTranspose_mul_add {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (U₀ : Matrix n ι₁ ℂ) (S₀ : Matrix ι₁ ι₁ ℝ) (V₀ : Matrix m ι₁ ℂ)
    (U_perp₀ : Matrix n ι₂ ℂ) (S_perp₀ : Matrix ι₂ ι₂ ℝ) (V_perp₀ : Matrix m ι₂ ℂ)
    (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hV : V₀ᴴ * V₀ = 1)
    (hVpV : V_perp₀ᴴ * V₀ = 0) (hVVp : V₀ᴴ * V_perp₀ = 0) :
    (svdSummaryDVSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * V₀ +
      V₀ᴴ * svdSummaryDVSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = 0 := by
  rw [svdSummaryDVSymm_def, conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.add_mul, Matrix.mul_add]
  simp only [Matrix.mul_assoc]
  rw [hV, hVpV, Matrix.mul_one, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc V₀ᴴ V₀, hV,
    Matrix.one_mul, ← Matrix.mul_assoc V₀ᴴ V_perp₀, hVVp, Matrix.zero_mul, add_zero,
    svdSummaryV1Symm_isAntiHermitian U₀ hS₀ V₀ dA, neg_add_cancel]

/-- Agreement `svdSummaryU1Symm U₀ S₀ V₀ dA = svdU1 U₀ dU` under symmetric diagonal gauge. -/
theorem svdSummaryU1Symm_eq_svdU1 {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [DecidableEq ι₁] {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ}
    {V₀ dV : Matrix m ι₁ ℂ} {dA : Matrix n m ℂ}
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV)
    (hS₀_ne : ∀ i, S₀ i i ≠ 0) (hS₀_nn : ∀ i, 0 ≤ S₀ i i)
    (hS₀_distinct : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdU1 U₀ dU = -(1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 V₀ dV) :
    svdSummaryU1Symm U₀ S₀ V₀ dA = svdU1 U₀ dU := by
  have hoff := svd_offDiagMask_svdU1_eq_of_nonneg h_proj hS₀ hdS hU1 hV1 hS₀_nn hS₀_distinct
  have hdiag_sum := svd_diag_svdU1_add_conjTranspose_svdV1_eq h_proj hS₀ hdS hU1 hV1 hS₀_ne
  rw [hV1, ← sub_eq_add_neg, hadamard_sub_local, sub_eq_add_neg, ← h_gauge, ← two_smul ℂ,
    ← svdSummaryDiagGauge_def] at hdiag_sum
  have hdiagU : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdU1 U₀ dU =
      (1 / 2 : ℂ) • svdSummaryDiagGauge U₀ S₀ V₀ dA := by
    simpa [smul_smul] using congrArg (fun M ↦ (1 / 2 : ℂ) • M) hdiag_sum
  rw [svdSummaryU1Symm_def, ← hoff, ← hdiagU, add_comm, one_hadamard_add_offDiagMask_hadamard]

/-- Agreement `svdSummaryV1Symm U₀ S₀ V₀ dA = svdV1 V₀ dV` under symmetric diagonal gauge. -/
theorem svdSummaryV1Symm_eq_svdV1 {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [DecidableEq ι₁] {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ}
    {V₀ dV : Matrix m ι₁ ℂ} {dA : Matrix n m ℂ}
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV)
    (hS₀_ne : ∀ i, S₀ i i ≠ 0) (hS₀_nn : ∀ i, 0 ≤ S₀ i i)
    (hS₀_distinct : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdU1 U₀ dU = -(1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 V₀ dV) :
    svdSummaryV1Symm U₀ S₀ V₀ dA = svdV1 V₀ dV := by
  have hoff := svd_offDiagMask_svdV1_eq_of_nonneg h_proj hS₀ hdS hU1 hV1 hS₀_nn hS₀_distinct
  have hdiag_sum := svd_diag_svdU1_add_conjTranspose_svdV1_eq h_proj hS₀ hdS hU1 hV1 hS₀_ne
  rw [hV1, ← sub_eq_add_neg, hadamard_sub_local, h_gauge, sub_eq_add_neg, ← neg_add,
    ← two_smul ℂ, ← svdSummaryDiagGauge_def] at hdiag_sum
  have hdiagV : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 V₀ dV =
      -((1 / 2 : ℂ) • svdSummaryDiagGauge U₀ S₀ V₀ dA) := by
    simpa [smul_neg, smul_smul] using congrArg (fun M ↦ -(1 / 2 : ℂ) • M) hdiag_sum
  rw [svdSummaryV1Symm_def, ← hoff, sub_eq_add_neg, ← hdiagV, add_comm,
    one_hadamard_add_offDiagMask_hadamard]

section CurveSummary

variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂]
  {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
  {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
  {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
  {dA : Matrix n m ℂ} {dU : Matrix n ι₁ ℂ} {dS : Matrix ι₁ ι₁ ℝ}
  {dV : Matrix m ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ}
  {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}

/-- Curve agreement `svdSummaryDS (U t₀) (V t₀) dA = dS`. -/
theorem svdSummaryDS_eq_dS
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    svdSummaryDS (U t₀) (V t₀) dA = dS := by
  have hproj := svd_u_conjTranspose_mul_dA_mul_v_of_isTruncatedSVD h_svd hA hU hS hV hU_perp hS_perp
    hV_perp
  ext i j; by_cases hij : i = j
  · subst hij; simpa [svdSummaryDS_apply] using (svd_dS_diag_eq hproj h_svd.self_of_nhds.s_isDiag
      (isDiag_dS_of_isTruncatedSVD h_svd hS) (conjTranspose_svdU1_of_isTruncatedSVD h_svd hU)
      (conjTranspose_svdV1_of_isTruncatedSVD h_svd hV) i).symm
  · simp [svdSummaryDS_apply, hij, isDiag_dS_of_isTruncatedSVD h_svd hS hij]

private lemma svdSummaryU2_eq_svdU2_of_isTruncatedSVD
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j) :
    svdSummaryU2 (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA =
      svdU2 (U_perp t₀) dU := by
  have hsvd₀ := h_svd.self_of_nhds
  have hdA := isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp
  rw [svdSummaryU2_def]
  exact (svd_svdU2_eq_of_nonneg (svd_u_conjTranspose_mul_dA_mul_vPerp hsvd₀ hdA
      (dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp))
    (svd_uPerp_conjTranspose_mul_dA_mul_v hsvd₀ hdA
      (dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp))
    hsvd₀.s_isDiag hsvd₀.sPerp_isDiag hsvd₀.s_nonneg hsvd₀.sPerp_nonneg h_disj).symm

private lemma svdSummaryV2_eq_svdV2_of_isTruncatedSVD
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j) :
    svdSummaryV2 (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA =
      svdV2 (V_perp t₀) dV := by
  have hsvd₀ := h_svd.self_of_nhds
  have hdA := isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp
  rw [svdSummaryV2_def]
  exact (svd_svdV2_eq_of_nonneg (svd_u_conjTranspose_mul_dA_mul_vPerp hsvd₀ hdA
      (dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp))
    (svd_uPerp_conjTranspose_mul_dA_mul_v hsvd₀ hdA
      (dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp))
    hsvd₀.s_isDiag hsvd₀.sPerp_isDiag hsvd₀.s_nonneg hsvd₀.sPerp_nonneg h_disj).symm

/-- Exact curve agreement `svdSummaryDUSymm ... = dU` in the square case under symmetric gauge. -/
theorem svdSummaryDUSymm_eq_dU
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) (hS₀_distinct : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdU1 (U t₀) dU = -(1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 (V t₀) dV) :
    svdSummaryDUSymm (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA = dU := by
  classical
  have hsvd₀ := h_svd.self_of_nhds
  have hU1_eq := svdSummaryU1Symm_eq_svdU1
    (svd_u_conjTranspose_mul_dA_mul_v_of_isTruncatedSVD h_svd hA hU hS hV hU_perp hS_perp hV_perp)
    hsvd₀.s_isDiag (isDiag_dS_of_isTruncatedSVD h_svd hS)
    (conjTranspose_svdU1_of_isTruncatedSVD h_svd hU)
    (conjTranspose_svdV1_of_isTruncatedSVD h_svd hV) hS₀_ne hsvd₀.s_nonneg hS₀_distinct h_gauge
  have hU2_eq := svdSummaryU2_eq_svdU2_of_isTruncatedSVD h_svd hA hU hS hV hU_perp hS_perp hV_perp
    h_disj
  rw [svdSummaryDUSymm_def, hU1_eq, hU2_eq,
    ← svd_dU_split dU (hsvd₀.u_mul_conjTranspose_add hcardU)]

/-- Exact curve agreement `svdSummaryDVSymm ... = dV` in the square case under symmetric gauge. -/
theorem svdSummaryDVSymm_eq_dV
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂)
    (hS₀_ne : ∀ i, S t₀ i i ≠ 0) (hS₀_distinct : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j)
    (h_gauge : (1 : Matrix ι₁ ι₁ ℂ) ⊙ svdU1 (U t₀) dU = -(1 : Matrix ι₁ ι₁ ℂ) ⊙ svdV1 (V t₀) dV) :
    svdSummaryDVSymm (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA = dV := by
  classical
  have hsvd₀ := h_svd.self_of_nhds
  have hV1_eq := svdSummaryV1Symm_eq_svdV1
    (svd_u_conjTranspose_mul_dA_mul_v_of_isTruncatedSVD h_svd hA hU hS hV hU_perp hS_perp hV_perp)
    hsvd₀.s_isDiag (isDiag_dS_of_isTruncatedSVD h_svd hS)
    (conjTranspose_svdU1_of_isTruncatedSVD h_svd hU)
    (conjTranspose_svdV1_of_isTruncatedSVD h_svd hV) hS₀_ne hsvd₀.s_nonneg hS₀_distinct h_gauge
  have hV2_eq := svdSummaryV2_eq_svdV2_of_isTruncatedSVD h_svd hA hU hS hV hU_perp hS_perp hV_perp
    h_disj
  rw [svdSummaryDVSymm_def, hV1_eq, hV2_eq,
    ← svd_dV_split dV (hsvd₀.v_mul_conjTranspose_add hcardV)]

end CurveSummary

private lemma eq_of_four_blocks_eq {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq n] [DecidableEq m]
    {U₀ : Matrix n ι₁ ℂ} {U_perp₀ : Matrix n ι₂ ℂ}
    {V₀ : Matrix m ι₁ ℂ} {V_perp₀ : Matrix m ι₂ ℂ}
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1)
    (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1) {X Y : Matrix n m ℂ}
    (h11 : U₀ᴴ * X * V₀ = U₀ᴴ * Y * V₀) (h22 : U_perp₀ᴴ * X * V_perp₀ = U_perp₀ᴴ * Y * V_perp₀)
    (h12 : U₀ᴴ * X * V_perp₀ = U₀ᴴ * Y * V_perp₀) (h21 : U_perp₀ᴴ * X * V₀ = U_perp₀ᴴ * Y * V₀) :
    X = Y := by
  have b11 : U₀ * U₀ᴴ * X * V₀ * V₀ᴴ = U₀ * U₀ᴴ * Y * V₀ * V₀ᴴ := by
    simpa only [Matrix.mul_assoc] using congrArg (fun M ↦ U₀ * M * V₀ᴴ) h11
  have b22 : U_perp₀ * U_perp₀ᴴ * X * V_perp₀ * V_perp₀ᴴ =
      U_perp₀ * U_perp₀ᴴ * Y * V_perp₀ * V_perp₀ᴴ := by
    simpa only [Matrix.mul_assoc] using congrArg (fun M ↦ U_perp₀ * M * V_perp₀ᴴ) h22
  have b12 : U₀ * U₀ᴴ * X * V_perp₀ * V_perp₀ᴴ = U₀ * U₀ᴴ * Y * V_perp₀ * V_perp₀ᴴ := by
    simpa only [Matrix.mul_assoc] using congrArg (fun M ↦ U₀ * M * V_perp₀ᴴ) h12
  have b21 : U_perp₀ * U_perp₀ᴴ * X * V₀ * V₀ᴴ = U_perp₀ * U_perp₀ᴴ * Y * V₀ * V₀ᴴ := by
    simpa only [Matrix.mul_assoc] using congrArg (fun M ↦ U_perp₀ * M * V₀ᴴ) h21
  rw [dA_split_four_blocks X hU_comp hV_comp, dA_split_four_blocks Y hU_comp hV_comp,
    b11, b22, b12, b21]

private lemma svdSummary_kept_block_reconstructs {n m ι₁ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [DecidableEq ι₁]
    {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ : Matrix m ι₁ ℂ}
    (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hS₀_pos : ∀ i, 0 < S₀ i i)
    (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j) :
    (svdSummaryDS U₀ V₀ dA).map Complex.ofReal +
      svdSummaryU1Symm U₀ S₀ V₀ dA * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdSummaryV1Symm U₀ S₀ V₀ dA)ᴴ = U₀ᴴ * dA * V₀ := by
  let M : Matrix ι₁ ι₁ ℂ := U₀ᴴ * dA * V₀
  have hMconj : Mᴴ = V₀ᴴ * dAᴴ * U₀ := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hS₀_nz : ∀ i, S₀ i i ≠ 0 := fun i ↦ (hS₀_pos i).ne'
  rw [svdSummaryDS_map_ofReal, svdSummaryV1Symm_isAntiHermitian U₀ hS₀ V₀ dA,
    map_ofReal_eq_diagonal_of_isDiag hS₀]
  ext i j; by_cases hij : i = j
  · subst hij
    have hG : svdSummaryDiagGauge U₀ S₀ V₀ dA i i =
        ((S₀ i i)⁻¹ : ℂ) * ((2 : ℂ)⁻¹ * (M i i - Mᴴ i i)) := by
      rw [svdSummaryDiagGauge_apply, inv_map_ofReal_of_isDiag hS₀ hS₀_nz, diagonal_apply_eq,
        ← hMconj]; rfl
    have hU1 : svdSummaryU1Symm U₀ S₀ V₀ dA i i =
        (2 : ℂ)⁻¹ * (((S₀ i i)⁻¹ : ℂ) * ((2 : ℂ)⁻¹ * (M i i - Mᴴ i i))) := by
      rw [svdSummaryU1Symm_apply, invSqDiffKernel_apply, ite_eq_left rfl, zero_mul, zero_add, hG]
    have hV1 : svdSummaryV1Symm U₀ S₀ V₀ dA i i =
        -((2 : ℂ)⁻¹ * (((S₀ i i)⁻¹ : ℂ) * ((2 : ℂ)⁻¹ * (M i i - Mᴴ i i)))) := by
      rw [svdSummaryV1Symm_apply, invSqDiffKernel_apply, ite_eq_left rfl, zero_mul, zero_sub, hG]
    have hne : (S₀ i i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hS₀_nz i)
    simp only [Matrix.add_apply, hadamard_apply, one_apply_eq, one_mul, mul_diagonal,
      Matrix.neg_apply, diagonal_mul, Matrix.smul_apply, smul_eq_mul, ← hMconj]
    rw [show (U₀ᴴ * dA * V₀) i i = M i i from rfl, hU1, hV1]; field_simp [hne]; ring
  · have hsq : (S₀ j j : ℂ) ^ 2 - (S₀ i i : ℂ) ^ 2 ≠ 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Ne,
        Complex.ofReal_eq_zero, sub_eq_zero]
      exact fun h ↦ hS₀_ne i j hij ((sq_eq_sq₀ (hS₀_pos i).le (hS₀_pos j).le).mp h.symm)
    have hG := svdSummaryDiagGauge_isDiag U₀ hS₀ V₀ dA hij
    have hU1 : svdSummaryU1Symm U₀ S₀ V₀ dA i j =
        (((S₀ j j : ℂ) ^ 2 - (S₀ i i : ℂ) ^ 2)⁻¹) *
          (M i j * (S₀ j j : ℂ) + (S₀ i i : ℂ) * Mᴴ i j) := by
      rw [svdSummaryU1Symm_apply, hG, mul_zero, add_zero, invSqDiffKernel_apply, ite_eq_right hij,
        diag_apply, diag_apply, Matrix.add_apply, Matrix.mul_assoc (S₀.map Complex.ofReal) V₀ᴴ,
        Matrix.mul_assoc (S₀.map Complex.ofReal) (V₀ᴴ * dAᴴ) U₀,
        map_ofReal_eq_diagonal_of_isDiag hS₀, mul_diagonal, diagonal_mul, ← hMconj,
        Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    have hV1 : svdSummaryV1Symm U₀ S₀ V₀ dA i j =
        (((S₀ j j : ℂ) ^ 2 - (S₀ i i : ℂ) ^ 2)⁻¹) *
          ((S₀ i i : ℂ) * M i j + Mᴴ i j * (S₀ j j : ℂ)) := by
      rw [svdSummaryV1Symm_apply, hG, mul_zero, sub_zero, invSqDiffKernel_apply, ite_eq_right hij,
        diag_apply, diag_apply, Matrix.add_apply, Matrix.mul_assoc (S₀.map Complex.ofReal) U₀ᴴ,
        Matrix.mul_assoc (S₀.map Complex.ofReal) (U₀ᴴ * dA) V₀,
        map_ofReal_eq_diagonal_of_isDiag hS₀, diagonal_mul, mul_diagonal, ← hMconj,
        Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    simp only [Matrix.add_apply, hadamard_apply, one_apply_ne hij, zero_mul, zero_add,
      mul_diagonal, Matrix.neg_apply, diagonal_mul]
    rw [hU1, hV1, show (U₀ᴴ * dA * V₀) i j = M i j from rfl]; field_simp [hsq]; ring

private lemma svdSummaryU2_entry {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [Fintype ι₂] {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ : Matrix m ι₁ ℂ}
    {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ} {V_perp₀ : Matrix m ι₂ ℂ}
    (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) (k : ι₂) (j : ι₁) :
    svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA k j =
      (((S₀ j j : ℂ) ^ 2 - (S_perp₀ k k : ℂ) ^ 2)⁻¹) *
        ((U_perp₀ᴴ * dA * V₀) k j * (S₀ j j : ℂ) +
          (S_perp₀ k k : ℂ) * (V_perp₀ᴴ * dAᴴ * U₀) k j) := by
  classical
  rw [svdSummaryU2_apply, rectInvSqDiffKernel_apply, diag_apply, diag_apply, Matrix.add_apply,
    Matrix.mul_assoc (S_perp₀.map Complex.ofReal) V_perp₀ᴴ,
    Matrix.mul_assoc (S_perp₀.map Complex.ofReal) (V_perp₀ᴴ * dAᴴ) U₀,
    map_ofReal_eq_diagonal_of_isDiag hS₀, map_ofReal_eq_diagonal_of_isDiag hSp₀,
    mul_diagonal, diagonal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]

private lemma svdSummaryV2_entry {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [Fintype ι₂] {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ : Matrix m ι₁ ℂ}
    {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ} {V_perp₀ : Matrix m ι₂ ℂ}
    (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) (k : ι₂) (j : ι₁) :
    svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA k j =
      (((S₀ j j : ℂ) ^ 2 - (S_perp₀ k k : ℂ) ^ 2)⁻¹) *
        ((S_perp₀ k k : ℂ) * (U_perp₀ᴴ * dA * V₀) k j +
          (V_perp₀ᴴ * dAᴴ * U₀) k j * (S₀ j j : ℂ)) := by
  classical
  rw [svdSummaryV2_apply, rectInvSqDiffKernel_apply, diag_apply, diag_apply, Matrix.add_apply,
    Matrix.mul_assoc (S_perp₀.map Complex.ofReal) U_perp₀ᴴ,
    Matrix.mul_assoc (S_perp₀.map Complex.ofReal) (U_perp₀ᴴ * dA) V₀,
    map_ofReal_eq_diagonal_of_isDiag hS₀, map_ofReal_eq_diagonal_of_isDiag hSp₀,
    diagonal_mul, mul_diagonal, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]

private lemma svdSummary_cross12_reconstructs {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m]
    [Fintype ι₁] [Fintype ι₂] {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ : Matrix m ι₁ ℂ}
    {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ} {V_perp₀ : Matrix m ι₂ ℂ}
    (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) (hS₀_nn : ∀ j, 0 ≤ S₀ j j)
    (hSp₀_nn : ∀ i, 0 ≤ S_perp₀ i i) (h_disj : ∀ i j, S_perp₀ i i ≠ S₀ j j) :
    S₀.map Complex.ofReal * (svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ -
      (svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * S_perp₀.map Complex.ofReal =
      U₀ᴴ * dA * V_perp₀ := by
  classical
  rw [map_ofReal_eq_diagonal_of_isDiag hS₀, map_ofReal_eq_diagonal_of_isDiag hSp₀]
  ext j k
  have hne : (S₀ j j : ℂ) ^ 2 - (S_perp₀ k k : ℂ) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Ne,
      Complex.ofReal_eq_zero, sub_eq_zero]
    exact fun h ↦ h_disj k j ((sq_eq_sq₀ (hSp₀_nn k) (hS₀_nn j)).mp h.symm)
  have hstarQ : (starRingEnd ℂ) ((U_perp₀ᴴ * dA * V₀) k j) = (V₀ᴴ * dAᴴ * U_perp₀) j k := by
    rw [← Complex.star_def, ← conjTranspose_apply]
    simp only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hstarP : (starRingEnd ℂ) ((V_perp₀ᴴ * dAᴴ * U₀) k j) = (U₀ᴴ * dA * V_perp₀) j k := by
    rw [← Complex.star_def, ← conjTranspose_apply]
    simp only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hV2 : (svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ j k =
      (((S₀ j j : ℂ) ^ 2 - (S_perp₀ k k : ℂ) ^ 2)⁻¹) *
        ((S_perp₀ k k : ℂ) * (V₀ᴴ * dAᴴ * U_perp₀) j k +
          (U₀ᴴ * dA * V_perp₀) j k * (S₀ j j : ℂ)) := by
    rw [conjTranspose_apply, svdSummaryV2_entry dA hS₀ hSp₀ k j, star_mul, star_inv₀]
    simp only [map_sub, map_pow, Complex.star_def, Complex.conj_ofReal, map_add, map_mul, hstarQ,
      hstarP, mul_comm]
  have hU2 : (svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ j k =
      (((S₀ j j : ℂ) ^ 2 - (S_perp₀ k k : ℂ) ^ 2)⁻¹) *
        ((V₀ᴴ * dAᴴ * U_perp₀) j k * (S₀ j j : ℂ) +
          (S_perp₀ k k : ℂ) * (U₀ᴴ * dA * V_perp₀) j k) := by
    rw [conjTranspose_apply, svdSummaryU2_entry dA hS₀ hSp₀ k j, star_mul, star_inv₀]
    simp only [map_sub, map_pow, Complex.star_def, Complex.conj_ofReal, map_add, map_mul, hstarQ,
      hstarP, mul_comm]
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, hV2, hU2]; field_simp [hne]; ring

private lemma svdSummary_cross21_reconstructs {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m]
    [Fintype ι₁] [Fintype ι₂] {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ : Matrix m ι₁ ℂ}
    {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ} {V_perp₀ : Matrix m ι₂ ℂ}
    (dA : Matrix n m ℂ) (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) (hS₀_nn : ∀ j, 0 ≤ S₀ j j)
    (hSp₀_nn : ∀ i, 0 ≤ S_perp₀ i i) (h_disj : ∀ i j, S_perp₀ i i ≠ S₀ j j) :
    svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA * S₀.map Complex.ofReal -
      S_perp₀.map Complex.ofReal * svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA =
      U_perp₀ᴴ * dA * V₀ := by
  classical
  rw [map_ofReal_eq_diagonal_of_isDiag hS₀, map_ofReal_eq_diagonal_of_isDiag hSp₀]
  ext k j
  have hne : (S₀ j j : ℂ) ^ 2 - (S_perp₀ k k : ℂ) ^ 2 ≠ 0 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Ne,
      Complex.ofReal_eq_zero, sub_eq_zero]
    exact fun h ↦ h_disj k j ((sq_eq_sq₀ (hSp₀_nn k) (hS₀_nn j)).mp h.symm)
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, svdSummaryU2_entry dA hS₀ hSp₀ k j,
    svdSummaryV2_entry dA hS₀ hSp₀ k j]
  field_simp [hne]; ring

private lemma svdU2_svdSummaryDUSymm {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (U₀ : Matrix n ι₁ ℂ) (S₀ : Matrix ι₁ ι₁ ℝ) (V₀ : Matrix m ι₁ ℂ)
    (U_perp₀ : Matrix n ι₂ ℂ) (S_perp₀ : Matrix ι₂ ι₂ ℝ) (V_perp₀ : Matrix m ι₂ ℂ)
    (dA : Matrix n m ℂ) (hUpU : U_perp₀ᴴ * U₀ = 0) (hUp : U_perp₀ᴴ * U_perp₀ = 1) :
    svdU2 U_perp₀ (svdSummaryDUSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA) =
      svdSummaryU2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA := by
  rw [svdU2_def, svdSummaryDUSymm_def, Matrix.mul_add, ← Matrix.mul_assoc, hUpU, Matrix.zero_mul,
    zero_add, ← Matrix.mul_assoc, hUp, Matrix.one_mul]

private lemma svdV2_svdSummaryDVSymm {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (U₀ : Matrix n ι₁ ℂ) (S₀ : Matrix ι₁ ι₁ ℝ) (V₀ : Matrix m ι₁ ℂ)
    (U_perp₀ : Matrix n ι₂ ℂ) (S_perp₀ : Matrix ι₂ ι₂ ℝ) (V_perp₀ : Matrix m ι₂ ℂ)
    (dA : Matrix n m ℂ) (hVpV : V_perp₀ᴴ * V₀ = 0) (hVp : V_perp₀ᴴ * V_perp₀ = 1) :
    svdV2 V_perp₀ (svdSummaryDVSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA) =
      svdSummaryV2 U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA := by
  rw [svdV2_def, svdSummaryDVSymm_def, Matrix.mul_add, ← Matrix.mul_assoc, hVpV, Matrix.zero_mul,
    zero_add, ← Matrix.mul_assoc, hVp, Matrix.one_mul]

/-- General reconstruction theorem for the repaired square summary formulas: under square
completeness and non-degenerate positive singular values, `(dU_rec, dS_rec, dV_rec)` satisfy the
orthogonality-preserving tangent conditions and reconstruct `dA` identically. -/
theorem svdSquare_reconstructs_dA {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A₀ : Matrix n m ℂ} {U₀ : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ : Matrix m ι₁ ℂ}
    {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ} {V_perp₀ : Matrix m ι₂ ℂ}
    (dA : Matrix n m ℂ) (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂)
    (hS₀_pos : ∀ i, 0 < S₀ i i) (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j)
    (h_disj : ∀ i j, S_perp₀ i i ≠ S₀ j j)
    {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ} {dV_perp : Matrix m ι₂ ℂ}
    (h_discarded : U_perp₀ᴴ * dA * V_perp₀ = dS_perp.map Complex.ofReal +
      U_perp₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal +
      S_perp₀.map Complex.ofReal * dV_perpᴴ * V_perp₀)
    (h_crossU : (svdSummaryDUSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA)ᴴ * U_perp₀ +
      U₀ᴴ * dU_perp = 0)
    (h_crossV : dV_perpᴴ * V₀ +
      V_perp₀ᴴ * svdSummaryDVSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA = 0) :
    let dU_rec := svdSummaryDUSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    let dS_rec := svdSummaryDS U₀ V₀ dA
    let dV_rec := svdSummaryDVSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    dU_recᴴ * U₀ + U₀ᴴ * dU_rec = 0 ∧ dV_recᴴ * V₀ + V₀ᴴ * dV_rec = 0 ∧
      dA = dU_rec * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS_rec.map Complex.ofReal * V₀ᴴ +
        U₀ * S₀.map Complex.ofReal * dV_recᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
        U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ := by
  classical
  dsimp only
  let dU_rec := svdSummaryDUSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
  let dS_rec := svdSummaryDS U₀ V₀ dA
  let dV_rec := svdSummaryDVSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
  refine ⟨svdSummaryDUSymm_conjTranspose_mul_add U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA h_svd.s_isDiag
    h_svd.u_conjTranspose_mul h_svd.uPerp_conjTranspose_mul_u h_svd.u_conjTranspose_mul_uPerp,
    svdSummaryDVSymm_conjTranspose_mul_add U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA h_svd.s_isDiag
    h_svd.v_conjTranspose_mul h_svd.vPerp_conjTranspose_mul_v h_svd.v_conjTranspose_mul_vPerp, ?_⟩
  let RHS : Matrix n m ℂ := dU_rec * S₀.map Complex.ofReal * V₀ᴴ +
    U₀ * dS_rec.map Complex.ofReal * V₀ᴴ + U₀ * S₀.map Complex.ofReal * dV_recᴴ +
    dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
    U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
    U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ
  have hU1 : svdU1 U₀ dU_rec = svdSummaryU1Symm U₀ S₀ V₀ dA := by
    rw [svdU1_def, show dU_rec = svdSummaryDUSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA from rfl,
      svdSummaryDUSymm_def, Matrix.mul_add, ← Matrix.mul_assoc, h_svd.u_conjTranspose_mul,
      Matrix.one_mul, ← Matrix.mul_assoc, h_svd.u_conjTranspose_mul_uPerp, Matrix.zero_mul,
      add_zero]
  have hV1 : svdV1 V₀ dV_rec = svdSummaryV1Symm U₀ S₀ V₀ dA := by
    rw [svdV1_def, show dV_rec = svdSummaryDVSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA from rfl,
      svdSummaryDVSymm_def, Matrix.mul_add, ← Matrix.mul_assoc, h_svd.v_conjTranspose_mul,
      Matrix.one_mul, ← Matrix.mul_assoc, h_svd.v_conjTranspose_mul_vPerp, Matrix.zero_mul,
      add_zero]
  have hU2 := svdU2_svdSummaryDUSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    h_svd.uPerp_conjTranspose_mul_u h_svd.uPerp_conjTranspose_mul
  have hV2 := svdV2_svdSummaryDVSymm U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀ dA
    h_svd.vPerp_conjTranspose_mul_v h_svd.vPerp_conjTranspose_mul
  refine eq_of_four_blocks_eq (h_svd.u_mul_conjTranspose_add hcardU)
    (h_svd.v_mul_conjTranspose_add hcardV) ?_ ?_ ?_ ?_
  · rw [svd_u_conjTranspose_mul_dA_mul_v h_svd (rfl : RHS = RHS), hU1, hV1]
    exact (svdSummary_kept_block_reconstructs dA h_svd.s_isDiag hS₀_pos hS₀_ne).symm
  · rw [svd_uPerp_conjTranspose_mul_dA_mul_vPerp h_svd (rfl : RHS = RHS), h_discarded]
  · rw [svd_u_conjTranspose_mul_dA_mul_vPerp h_svd (rfl : RHS = RHS) h_crossU, hU2, hV2]
    exact (svdSummary_cross12_reconstructs dA h_svd.s_isDiag h_svd.sPerp_isDiag
      (fun i ↦ (hS₀_pos i).le) h_svd.sPerp_nonneg h_disj).symm
  · rw [svd_uPerp_conjTranspose_mul_dA_mul_v h_svd (rfl : RHS = RHS) h_crossV, hU2, hV2]
    exact (svdSummary_cross21_reconstructs dA h_svd.s_isDiag h_svd.sPerp_isDiag
      (fun i ↦ (hS₀_pos i).le) h_svd.sPerp_nonneg h_disj).symm

/-- Curve corollary of `svdSquare_reconstructs_dA` along any differentiable square
truncated SVD curve with positive distinct kept singular values disjoint from discarded singular
values (with no gauge restriction on `(dU, dV)`). -/
theorem svdSquare_reconstructs_dA_of_isTruncatedSVD {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ}
    {S_perp : ℝ → Matrix ι₂ ι₂ ℝ} {V_perp : ℝ → Matrix m ι₂ ℂ}
    {dA : Matrix n m ℂ} {dU : Matrix n ι₁ ℂ} {dS : Matrix ι₁ ι₁ ℝ}
    {dV : Matrix m ι₁ ℂ} {dU_perp : Matrix n ι₂ ℂ} {dS_perp : Matrix ι₂ ι₂ ℝ}
    {dV_perp : Matrix m ι₂ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀)
    (hcardU : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂)
    (hcardV : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂)
    (hS₀_pos : ∀ i, 0 < S t₀ i i) (hS₀_ne : ∀ i j, i ≠ j → S t₀ i i ≠ S t₀ j j)
    (h_disj : ∀ i j, S_perp t₀ i i ≠ S t₀ j j) :
    let dU_rec := svdSummaryDUSymm (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA
    let dS_rec := svdSummaryDS (U t₀) (V t₀) dA
    let dV_rec := svdSummaryDVSymm (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA
    dU_recᴴ * U t₀ + (U t₀)ᴴ * dU_rec = 0 ∧ dV_recᴴ * V t₀ + (V t₀)ᴴ * dV_rec = 0 ∧
      dU_recᴴ * U_perp t₀ + (U t₀)ᴴ * dU_perp = 0 ∧
      dV_perpᴴ * V t₀ + (V_perp t₀)ᴴ * dV_rec = 0 ∧
      dA = dU_rec * (S t₀).map Complex.ofReal * (V t₀)ᴴ +
        U t₀ * dS_rec.map Complex.ofReal * (V t₀)ᴴ + U t₀ * (S t₀).map Complex.ofReal * dV_recᴴ +
        dU_perp * (S_perp t₀).map Complex.ofReal * (V_perp t₀)ᴴ +
        U_perp t₀ * dS_perp.map Complex.ofReal * (V_perp t₀)ᴴ +
        U_perp t₀ * (S_perp t₀).map Complex.ofReal * dV_perpᴴ := by
  classical
  dsimp only
  have hsvd₀ := h_svd.self_of_nhds
  have hdA := isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp
  have hU2_eq := svdSummaryU2_eq_svdU2_of_isTruncatedSVD h_svd hA hU hS hV hU_perp hS_perp hV_perp
    h_disj
  have hV2_eq := svdSummaryV2_eq_svdV2_of_isTruncatedSVD h_svd hA hU hS hV hU_perp hS_perp hV_perp
    h_disj
  have hcrossU : (svdSummaryDUSymm (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀)
      (V_perp t₀) dA)ᴴ * U_perp t₀ + (U t₀)ᴴ * dU_perp = 0 := by
    have h1 : (svdSummaryDUSymm (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀) (V_perp t₀) dA)ᴴ *
        U_perp t₀ = (svdU2 (U_perp t₀) dU)ᴴ := by
      rw [← hU2_eq, ← svdU2_svdSummaryDUSymm (U t₀) (S t₀) (V t₀) (U_perp t₀) (S_perp t₀)
        (V_perp t₀) dA hsvd₀.uPerp_conjTranspose_mul_u hsvd₀.uPerp_conjTranspose_mul,
        conjTranspose_svdU2]
    rw [h1, conjTranspose_svdU2]
    exact dU_conjTranspose_mul_uPerp_add_eq_zero_of_isTruncatedSVD h_svd hU hU_perp
  have hcrossV : dV_perpᴴ * V t₀ + (V_perp t₀)ᴴ * svdSummaryDVSymm (U t₀) (S t₀) (V t₀)
      (U_perp t₀) (S_perp t₀) (V_perp t₀) dA = 0 := by
    rw [← svdV2_def (V_perp t₀), svdV2_svdSummaryDVSymm (U t₀) (S t₀) (V t₀) (U_perp t₀)
      (S_perp t₀) (V_perp t₀) dA hsvd₀.vPerp_conjTranspose_mul_v hsvd₀.vPerp_conjTranspose_mul,
      hV2_eq, svdV2_def]
    exact dVPerp_conjTranspose_mul_v_add_eq_zero_of_isTruncatedSVD h_svd hV hV_perp
  obtain ⟨hU_orth, hV_orth, hdA_eq⟩ := svdSquare_reconstructs_dA dA hsvd₀ hcardU hcardV
    hS₀_pos hS₀_ne h_disj (svd_uPerp_conjTranspose_mul_dA_mul_vPerp hsvd₀ hdA) hcrossU hcrossV
  exact ⟨hU_orth, hV_orth, hcrossU, hcrossV, hdA_eq⟩

/-- The repaired `-` sign in `svdSummaryV1Symm` satisfies `1 ⊙ (U1 + V1ᴴ) = diagGauge`. -/
theorem svdSquare_repaired_gauge_sum {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [DecidableEq ι₁] (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ} (hS₀ : S₀.IsDiag)
    (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    (1 : Matrix ι₁ ι₁ ℂ) ⊙ (svdSummaryU1Symm U₀ S₀ V₀ dA + (svdSummaryV1Symm U₀ S₀ V₀ dA)ᴴ) =
      svdSummaryDiagGauge U₀ S₀ V₀ dA := by
  rw [svdSummaryV1Symm_isAntiHermitian U₀ hS₀ V₀ dA, svdSummaryU1Symm_def, svdSummaryV1Symm_def,
    ← sub_eq_add_neg, hadamard_sub_local, Matrix.hadamard_add, hadamard_sub_local,
    one_hadamard_invSqDiffKernel, one_hadamard_invSqDiffKernel, zero_add, zero_sub,
    sub_neg_eq_add, Matrix.hadamard_smul,
    one_hadamard_of_isDiag (svdSummaryDiagGauge_isDiag U₀ hS₀ V₀ dA), ← two_smul ℂ, smul_smul]
  norm_num

/-- Defect of the literal `+` sign in line 338: using `+ (1 / 2 : ℂ) • svdSummaryDiagGauge` for
both `U1_paper` and `V1_paper` yields `1 ⊙ (U1_paper + V1_paperᴴ) = 0`. -/
theorem svdSquare_paper_plus_gauge_defect {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [DecidableEq ι₁] (U₀ : Matrix n ι₁ ℂ) {S₀ : Matrix ι₁ ι₁ ℝ} (hS₀ : S₀.IsDiag)
    (V₀ : Matrix m ι₁ ℂ) (dA : Matrix n m ℂ) :
    let U1_paper := svdSummaryU1Symm U₀ S₀ V₀ dA
    let V1_paper := invSqDiffKernel (diag S₀) ⊙
        (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) +
      (1 / 2 : ℂ) • svdSummaryDiagGauge U₀ S₀ V₀ dA
    (1 : Matrix ι₁ ι₁ ℂ) ⊙ (U1_paper + V1_paperᴴ) = 0 := by
  dsimp only
  rw [svdSummaryU1Symm_def, conjTranspose_add,
    invSqDiffKernel_hadamard_isAntiHermitian _ (herm_right_mul_s U₀ hS₀ V₀ dA),
    conjTranspose_smul, star_half_c, svdSummaryDiagGauge_isAntiHermitian U₀ hS₀ V₀ dA, smul_neg,
    ← sub_eq_add_neg, Matrix.hadamard_add, Matrix.hadamard_add, hadamard_sub_local,
    hadamard_neg_local, one_hadamard_invSqDiffKernel, one_hadamard_invSqDiffKernel, neg_zero,
    zero_add, zero_sub, add_neg_cancel]

end Section23Summary

end Papers.arxiv_2511_14651
