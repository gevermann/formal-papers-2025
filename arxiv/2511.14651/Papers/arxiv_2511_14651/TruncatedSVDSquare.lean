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

public import Papers.arxiv_2511_14651.TruncatedSVDBasic

/-!
# Truncated Singular Value Decomposition: Square Case

Formalization of the square-matrix completeness relations (Section 2.1) and the derivative
analysis for the square truncated singular value decomposition (Section 2.3) of Jan Naumann,
*Derivative of the truncated singular value and eigen decomposition* (`arXiv:2511.14651`).

## Main declarations

- **Section 2.1 square completeness**: `IsSemiUnitary.mul_conjTranspose_eq_one_of_equiv`,
  `fromCols_mul_conjTranspose_eq_one_of_card`,
  `IsTruncatedSVD.u_mul_conjTranspose_add`, `IsTruncatedSVD.v_mul_conjTranspose_add`.
- **Section 2.3 `dA` splits & expanded forms**: `dA_split_left`,
  `dA_split_right`, `dA_split_four_blocks`, `svd_dA_compact`,
  `svd_dA_expanded`.
- **General projected equations & solutions (no square completeness)**:
  `svd_u_conjTranspose_mul_dA_mul_v`,
  `svd_u_conjTranspose_mul_dA_mul_v_of_isTruncatedSVD`,
  `svd_uPerp_conjTranspose_mul_dA_mul_vPerp`, `svd_u_conjTranspose_mul_dA_mul_vPerp`,
  `svd_uPerp_conjTranspose_mul_dA_mul_v`, `svd_symm_kept_proj`,
  `svd_dS_map_ofReal_eq`, `svd_dS_diag_eq`, `svd_symm_kept_proj_mul_s`,
  `svd_s_mul_symm_kept_proj`, `svd_offDiagMask_svdU1_eq` (+ `_of_nonneg`),
  `svd_offDiagMask_svdV1_eq` (+ `_of_nonneg`), `svd_antisymm_kept_proj`,
  `inv_map_ofReal_of_isDiag`, `svd_diag_svdU1_add_conjTranspose_svdV1_eq`
  (+ `_diagonal`), `svd_cross_proj_add`, `svd_cross_proj_mul_s`,
  `svd_sPerp_mul_cross_proj`, `svd_svdU2_eq` (+ `_of_nonneg`),
  `svd_svdV2_eq` (+ `_of_nonneg`).
- **Summary formulas, gauge properties, reconstruction, and sign repair**:
  `svdSummaryDS` (+ `_def`, `_apply`, `_isDiag`, `_map_ofReal`),
  `svdSummaryDiagGauge` (+ `_def`, `_apply`, `_isDiag`, `_isAntiHermitian`),
  `svdSummaryU1Symm` (+ `_def`, `_apply`, `_isAntiHermitian`),
  `svdSummaryV1Symm` (+ `_def`, `_apply`, `_isAntiHermitian`),
  `svdSummaryU2` (+ `_def`, `_apply`), `svdSummaryV2` (+ `_def`, `_apply`),
  `svdSummaryDUSymm` (+ `_def`, `_apply`, `_conjTranspose_mul_add`, `_eq_dU`),
  `svdSummaryDVSymm` (+ `_def`, `_apply`, `_conjTranspose_mul_add`, `_eq_dV`),
  `svdSummaryDS_eq_dS`, `svdSummaryU1Symm_eq_svdU1`,
  `svdSummaryV1Symm_eq_svdV1`, `svdSquare_reconstructs_dA`,
  `svdSquare_reconstructs_dA_of_isTruncatedSVD`,
  `svdSquare_repaired_gauge_sum`, `svdSquare_paper_plus_gauge_defect`.

## Source correspondence

Correspondence with `main.tex`:
- Section 2.1 (`\label{eq:u_u_dagger_sum}`, lines 130–137): square completeness
  (`u_mul_conjTranspose_add`, `v_mul_conjTranspose_add`, `mul_conjTranspose_eq_one_of_equiv`,
  `fromCols_mul_conjTranspose_eq_one_of_card`).
- Section 2.3 (`\label{eq:split_dA_U}`–`\label{eq:svd_da_compact_4}`, lines 206–259): `dA` splits
  and expanded/compact forms (`dA_split_left`, `dA_split_right`, `dA_split_four_blocks`,
  `svd_dA_compact`, `svd_dA_expanded`).
- Section 2.3 (`\label{eq:U_dagger_dA_V}`–`\label{eq:U_perp_dagger_dA_V}`, lines 264–325):
  projected equations and closed-form solutions without square completeness.
- Section 2.3 Summary (lines 329–341): `svdSummary*`, `svdSummaryDUSymm_eq_dU`,
  `svdSummaryDVSymm_eq_dV`, and `svdSquare_reconstructs_dA`.

## Formalization Notes

- Section 2.3 (line 338): the summary writes `+ (1 / 2) * S⁻¹ ⊙ (1 / 2) * (Uᴴ dA V - Vᴴ dAᴴ U)` for
  `\widetilde{\dd V}_1`, matching `\widetilde{\dd U}_1` (line 337). Since `\widetilde{\dd V}_1` is
  anti-Hermitian (`\widetilde{\dd V}_1^\dagger = -\widetilde{\dd V}_1`), the line 305 constraint is
  `\mathbb{1}_t \circ (\widetilde{\dd U}_1 - \widetilde{\dd V}_1) = G_{\mathrm{diag}}`. Thus
  splitting the gauge symmetrically requires `-` in `svdSummaryV1Symm`; using `+` gives
  `1 ⊙ (U1_paper + V1_paperᴴ) = 0` (`svdSquare_paper_plus_gauge_defect`).
-/

@[expose] public section

namespace Papers.arxiv_2511_14651

open Matrix

open scoped Matrix
open Filter Topology

section Section21Square

/-- If `U : Matrix n ι ℂ` is semi-unitary (`Uᴴ * U = 1`) and `n ≃ ι`, then `U * Uᴴ = 1`. -/
theorem IsSemiUnitary.mul_conjTranspose_eq_one_of_equiv {n ι : Type*} [Fintype n] [Fintype ι]
    [DecidableEq n] [DecidableEq ι] {U : Matrix n ι ℂ} (hU : IsSemiUnitary U) (e : n ≃ ι) :
    U * Uᴴ = 1 :=
  (mul_eq_one_comm_of_equiv e).mpr hU.conjTranspose_mul

/-- If `fromCols U U_perp` has matching total cardinalities `card n = card ι₁ + card ι₂` and
`(fromCols U U_perp)ᴴ * fromCols U U_perp = 1`, then `U * Uᴴ + U_perp * U_perpᴴ = 1`. -/
theorem fromCols_mul_conjTranspose_eq_one_of_card {n ι₁ ι₂ α : Type*}
    [Fintype n] [Fintype ι₁] [Fintype ι₂] [DecidableEq n] [DecidableEq ι₁] [DecidableEq ι₂]
    [CommRing α] [Star α] {U : Matrix n ι₁ α} {U_perp : Matrix n ι₂ α}
    (hcard : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂)
    (hU : (fromCols U U_perp)ᴴ * fromCols U U_perp = 1) : U * Uᴴ + U_perp * U_perpᴴ = 1 := by
  have hcard' : Fintype.card n = Fintype.card (ι₁ ⊕ ι₂) := by rw [Fintype.card_sum, hcard]
  have hmul := (mul_eq_one_comm_of_card_eq n (ι₁ ⊕ ι₂) α hcard').mpr hU
  rwa [fromCols_mul_conjTranspose_fromCols] at hmul

/-- Left completeness `U * Uᴴ + U_perp * U_perpᴴ = 1` when `card n = card ι₁ + card ι₂`. -/
theorem IsTruncatedSVD.u_mul_conjTranspose_add {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq n] [DecidableEq ι₁]
    [DecidableEq ι₂] {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ}
    {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ} {S_perp : Matrix ι₂ ι₂ ℝ}
    {V_perp : Matrix m ι₂ ℂ} (h : IsTruncatedSVD A U S V U_perp S_perp V_perp)
    (hcard : Fintype.card n = Fintype.card ι₁ + Fintype.card ι₂) :
    U * Uᴴ + U_perp * U_perpᴴ = 1 :=
  fromCols_mul_conjTranspose_eq_one_of_card hcard ((conjTranspose_fromCols_mul_fromCols_eq_one_iff
    U U_perp).mpr ⟨h.u_conjTranspose_mul, h.uPerp_conjTranspose_mul,
      h.uPerp_conjTranspose_mul_u, h.u_conjTranspose_mul_uPerp⟩)

/-- Right completeness `V * Vᴴ + V_perp * V_perpᴴ = 1` when `card m = card ι₁ + card ι₂`. -/
theorem IsTruncatedSVD.v_mul_conjTranspose_add {n m ι₁ ι₂ : Type*}
    [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂] [DecidableEq m] [DecidableEq ι₁]
    [DecidableEq ι₂] {A : Matrix n m ℂ} {U : Matrix n ι₁ ℂ} {S : Matrix ι₁ ι₁ ℝ}
    {V : Matrix m ι₁ ℂ} {U_perp : Matrix n ι₂ ℂ} {S_perp : Matrix ι₂ ι₂ ℝ}
    {V_perp : Matrix m ι₂ ℂ} (h : IsTruncatedSVD A U S V U_perp S_perp V_perp)
    (hcard : Fintype.card m = Fintype.card ι₁ + Fintype.card ι₂) :
    V * Vᴴ + V_perp * V_perpᴴ = 1 :=
  fromCols_mul_conjTranspose_eq_one_of_card hcard ((conjTranspose_fromCols_mul_fromCols_eq_one_iff
    V V_perp).mpr ⟨h.v_conjTranspose_mul, h.vPerp_conjTranspose_mul,
      h.vPerp_conjTranspose_mul_v, h.v_conjTranspose_mul_vPerp⟩)

end Section21Square

section Section23Split

/-- Splitting `dA` on the left using `U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1`. -/
theorem dA_split_left {n m ι₁ ι₂ α : Type*} [Fintype n] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n] [Semiring α] [Star α] (dA : Matrix n m α) {U₀ : Matrix n ι₁ α}
    {U_perp₀ : Matrix n ι₂ α} (hU : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1) :
    dA = U₀ * U₀ᴴ * dA + U_perp₀ * U_perp₀ᴴ * dA := by
  calc dA = (U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ) * dA := by rw [hU, Matrix.one_mul]
    _ = U₀ * U₀ᴴ * dA + U_perp₀ * U_perp₀ᴴ * dA := Matrix.add_mul _ _ _

/-- Splitting `dA` on the right using `V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1`. -/
theorem dA_split_right {n m ι₁ ι₂ α : Type*} [Fintype m] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq m] [Semiring α] [Star α] (dA : Matrix n m α) {V₀ : Matrix m ι₁ α}
    {V_perp₀ : Matrix m ι₂ α} (hV : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1) :
    dA = dA * V₀ * V₀ᴴ + dA * V_perp₀ * V_perp₀ᴴ := by
  calc dA = dA * (V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ) := by rw [hV, Matrix.mul_one]
    _ = dA * V₀ * V₀ᴴ + dA * V_perp₀ * V_perp₀ᴴ := by
      rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Four-block projection decomposition of `dA` under square completeness. -/
theorem dA_split_four_blocks {n m ι₁ ι₂ α : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    [Fintype ι₂] [DecidableEq n] [DecidableEq m] [CommSemiring α] [Star α]
    (dA : Matrix n m α) {U₀ : Matrix n ι₁ α} {U_perp₀ : Matrix n ι₂ α}
    {V₀ : Matrix m ι₁ α} {V_perp₀ : Matrix m ι₂ α}
    (hU : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1) (hV : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1) :
    dA = U₀ * U₀ᴴ * dA * V₀ * V₀ᴴ + U_perp₀ * U_perp₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ +
      U₀ * U₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ + U_perp₀ * U_perp₀ᴴ * dA * V₀ * V₀ᴴ := by
  calc dA = (U₀ * U₀ᴴ * dA + U_perp₀ * U_perp₀ᴴ * dA) * (V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ) := by
        rw [← dA_split_left dA hU, hV, Matrix.mul_one]
    _ = U₀ * U₀ᴴ * dA * V₀ * V₀ᴴ + U_perp₀ * U_perp₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ +
          U₀ * U₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ + U_perp₀ * U_perp₀ᴴ * dA * V₀ * V₀ᴴ := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel

end Section23Split

section Section23ProjectedEquations

private lemma invSqDiffKernel_hadamard_offDiagMask {ι : Type*} [DecidableEq ι] (s : ι → ℝ)
    (M : Matrix ι ι ℂ) : invSqDiffKernel s ⊙ (offDiagMask ι ℂ ⊙ M) = invSqDiffKernel s ⊙ M := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma isDiag_mul_local {ι α : Type*} [Fintype ι] [NonUnitalNonAssocSemiring α]
    {A B : Matrix ι ι α} (hA : A.IsDiag) (hB : B.IsDiag) : (A * B).IsDiag := by
  intro i j hij; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; rw [hB hij, mul_zero]
  · rw [hA (Ne.symm hki), zero_mul]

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

section AlgebraicProjections

variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂]
  {A₀ dA : Matrix n m ℂ} {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ}
  {V₀ dV : Matrix m ι₁ ℂ} {U_perp₀ dU_perp : Matrix n ι₂ ℂ}
  {S_perp₀ dS_perp : Matrix ι₂ ι₂ ℝ} {V_perp₀ dV_perp : Matrix m ι₂ ℂ}

/-- Kept-space projection `U₀ᴴ * dA * V₀ = dS_ℂ + svdU1 U₀ dU * S₀_ℂ + S₀_ℂ * (svdV1 V₀ dV)ᴴ`
from the 6-term `dA` differential. Does not assume square completeness. -/
theorem svd_u_conjTranspose_mul_dA_mul_v
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ := by
  have hV1 : (svdV1 V₀ dV)ᴴ = dVᴴ * V₀ := by
    rw [svdV1_def, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h_dA, svdU1_def, hV1]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc U₀ᴴ U₀, h_svd.u_conjTranspose_mul, Matrix.one_mul,
    h_svd.v_conjTranspose_mul, Matrix.mul_one, ← Matrix.mul_assoc U₀ᴴ U_perp₀,
    h_svd.u_conjTranspose_mul_uPerp, Matrix.zero_mul, Matrix.mul_zero,
    h_svd.vPerp_conjTranspose_mul_v, add_zero]
  simp only [← Matrix.mul_assoc]; abel

/-- Curve version of `svd_u_conjTranspose_mul_dA_mul_v`. -/
theorem svd_u_conjTranspose_mul_dA_mul_v_of_isTruncatedSVD
    {A : ℝ → Matrix n m ℂ} {U : ℝ → Matrix n ι₁ ℂ} {S : ℝ → Matrix ι₁ ι₁ ℝ}
    {V : ℝ → Matrix m ι₁ ℂ} {U_perp : ℝ → Matrix n ι₂ ℂ} {S_perp : ℝ → Matrix ι₂ ι₂ ℝ}
    {V_perp : ℝ → Matrix m ι₂ ℂ} {t₀ : ℝ}
    (h_svd : ∀ᶠ t in 𝓝 t₀,
      IsTruncatedSVD (A t) (U t) (S t) (V t) (U_perp t) (S_perp t) (V_perp t))
    (hA : HasDerivAt A dA t₀) (hU : HasDerivAt U dU t₀) (hS : HasDerivAt S dS t₀)
    (hV : HasDerivAt V dV t₀) (hU_perp : HasDerivAt U_perp dU_perp t₀)
    (hS_perp : HasDerivAt S_perp dS_perp t₀) (hV_perp : HasDerivAt V_perp dV_perp t₀) :
    (U t₀)ᴴ * dA * V t₀ = dS.map Complex.ofReal + svdU1 (U t₀) dU * (S t₀).map Complex.ofReal +
      (S t₀).map Complex.ofReal * (svdV1 (V t₀) dV)ᴴ :=
  svd_u_conjTranspose_mul_dA_mul_v h_svd.self_of_nhds
    (isTruncatedSVD_hasDerivAt_eq h_svd hA hU hS hV hU_perp hS_perp hV_perp)

/-- Discarded-space projection `U_perp₀ᴴ * dA * V_perp₀` from the 6-term `dA` differential.
Does not assume square completeness. -/
theorem svd_uPerp_conjTranspose_mul_dA_mul_vPerp
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ) :
    U_perp₀ᴴ * dA * V_perp₀ = dS_perp.map Complex.ofReal +
      U_perp₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal +
      S_perp₀.map Complex.ofReal * dV_perpᴴ * V_perp₀ := by
  rw [h_dA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc U_perp₀ᴴ U_perp₀, h_svd.uPerp_conjTranspose_mul, Matrix.one_mul,
    h_svd.vPerp_conjTranspose_mul, Matrix.mul_one, ← Matrix.mul_assoc U_perp₀ᴴ U₀,
    h_svd.uPerp_conjTranspose_mul_u, Matrix.zero_mul, Matrix.mul_zero,
    h_svd.v_conjTranspose_mul_vPerp, add_zero, zero_add]
  simp only [← Matrix.mul_assoc]; abel

/-- Cross projection `U₀ᴴ * dA * V_perp₀` from the 6-term `dA` differential.
Does not assume square completeness. -/
theorem svd_u_conjTranspose_mul_dA_mul_vPerp
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) :
    U₀ᴴ * dA * V_perp₀ = S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ -
      (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal := by
  rw [h_dA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc U₀ᴴ U₀, h_svd.u_conjTranspose_mul, Matrix.one_mul,
    h_svd.vPerp_conjTranspose_mul, Matrix.mul_one, ← Matrix.mul_assoc U₀ᴴ U_perp₀,
    h_svd.u_conjTranspose_mul_uPerp, Matrix.zero_mul, Matrix.mul_zero,
    h_svd.v_conjTranspose_mul_vPerp, add_zero, zero_add]
  rw [← Matrix.mul_assoc U₀ᴴ dU_perp, u_conjTranspose_mul_dUPerp_eq_neg h_orthU, Matrix.neg_mul,
    ← conjTranspose_svdV2, ← sub_eq_add_neg]

/-- Cross projection `U_perp₀ᴴ * dA * V₀` from the 6-term `dA` differential.
Does not assume square completeness. -/
theorem svd_uPerp_conjTranspose_mul_dA_mul_v
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    U_perp₀ᴴ * dA * V₀ = svdU2 U_perp₀ dU * S₀.map Complex.ofReal -
      S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV := by
  rw [h_dA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc U_perp₀ᴴ U_perp₀, h_svd.uPerp_conjTranspose_mul, Matrix.one_mul,
    h_svd.v_conjTranspose_mul, Matrix.mul_one, ← Matrix.mul_assoc U_perp₀ᴴ U₀,
    h_svd.uPerp_conjTranspose_mul_u, Matrix.zero_mul, Matrix.mul_zero,
    h_svd.vPerp_conjTranspose_mul_v, add_zero]
  rw [← Matrix.mul_assoc U_perp₀ᴴ dU, ← svdU2_def, dVPerp_conjTranspose_mul_v_eq_neg h_orthV,
    Matrix.mul_neg, ← sub_eq_add_neg]

end AlgebraicProjections

/-- Compact `svdU1`/`svdU2`/`svdV1`/`svdV2` form of the square ten-term `dA` expansion. -/
theorem svd_dA_compact {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n] [DecidableEq m] [DecidableEq ι₁] [DecidableEq ι₂]
    {A₀ dA : Matrix n m ℂ} {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ}
    {V₀ dV : Matrix m ι₁ ℂ} {U_perp₀ dU_perp : Matrix n ι₂ ℂ}
    {S_perp₀ dS_perp : Matrix ι₂ ι₂ ℝ} {V_perp₀ dV_perp : Matrix m ι₂ ℂ}
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1) (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    dA = U₀ * dS.map Complex.ofReal * V₀ᴴ + U₀ * svdU1 U₀ dU * S₀.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ * V₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * U_perp₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * V_perp₀ * V_perp₀ᴴ +
      U₀ * S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ * V_perp₀ᴴ -
      U₀ * (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * svdU2 U_perp₀ dU * S₀.map Complex.ofReal * V₀ᴴ -
      U_perp₀ * S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV * V₀ᴴ := by
  have h11 : U₀ * U₀ᴴ * dA * V₀ * V₀ᴴ = U₀ * (U₀ᴴ * dA * V₀) * V₀ᴴ := by
    simp only [Matrix.mul_assoc]
  have h22 : U_perp₀ * U_perp₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ =
      U_perp₀ * (U_perp₀ᴴ * dA * V_perp₀) * V_perp₀ᴴ := by simp only [Matrix.mul_assoc]
  have h12 : U₀ * U₀ᴴ * dA * V_perp₀ * V_perp₀ᴴ = U₀ * (U₀ᴴ * dA * V_perp₀) * V_perp₀ᴴ := by
    simp only [Matrix.mul_assoc]
  have h21 : U_perp₀ * U_perp₀ᴴ * dA * V₀ * V₀ᴴ = U_perp₀ * (U_perp₀ᴴ * dA * V₀) * V₀ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [dA_split_four_blocks dA hU_comp hV_comp, h11, h22, h12, h21,
    svd_u_conjTranspose_mul_dA_mul_v h_svd h_dA,
    svd_uPerp_conjTranspose_mul_dA_mul_vPerp h_svd h_dA,
    svd_u_conjTranspose_mul_dA_mul_vPerp h_svd h_dA h_orthU,
    svd_uPerp_conjTranspose_mul_dA_mul_v h_svd h_dA h_orthV]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

/-- Ten-term expanded decomposition of `dA` in the square case. -/
theorem svd_dA_expanded {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq n] [DecidableEq m] [DecidableEq ι₁] [DecidableEq ι₂]
    {A₀ dA : Matrix n m ℂ} {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ}
    {V₀ dV : Matrix m ι₁ ℂ} {U_perp₀ dU_perp : Matrix n ι₂ ℂ}
    {S_perp₀ dS_perp : Matrix ι₂ ι₂ ℝ} {V_perp₀ dV_perp : Matrix m ι₂ ℂ}
    (h_svd : IsTruncatedSVD A₀ U₀ S₀ V₀ U_perp₀ S_perp₀ V_perp₀)
    (hU_comp : U₀ * U₀ᴴ + U_perp₀ * U_perp₀ᴴ = 1) (hV_comp : V₀ * V₀ᴴ + V_perp₀ * V_perp₀ᴴ = 1)
    (h_dA : dA = dU * S₀.map Complex.ofReal * V₀ᴴ + U₀ * dS.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ + dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ)
    (h_orthU : dUᴴ * U_perp₀ + U₀ᴴ * dU_perp = 0) (h_orthV : dV_perpᴴ * V₀ + V_perp₀ᴴ * dV = 0) :
    dA = U₀ * dS.map Complex.ofReal * V₀ᴴ + U₀ * U₀ᴴ * dU * S₀.map Complex.ofReal * V₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ * V₀ * V₀ᴴ +
      U_perp₀ * dS_perp.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * U_perp₀ᴴ * dU_perp * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * S_perp₀.map Complex.ofReal * dV_perpᴴ * V_perp₀ * V_perp₀ᴴ +
      U₀ * S₀.map Complex.ofReal * dVᴴ * V_perp₀ * V_perp₀ᴴ -
      U₀ * dUᴴ * U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ +
      U_perp₀ * U_perp₀ᴴ * dU * S₀.map Complex.ofReal * V₀ᴴ -
      U_perp₀ * S_perp₀.map Complex.ofReal * V_perp₀ᴴ * dV * V₀ᴴ := by
  have hV1 : (svdV1 V₀ dV)ᴴ = dVᴴ * V₀ := by
    rw [svdV1_def, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [svd_dA_compact h_svd hU_comp hV_comp h_dA h_orthU h_orthV, svdU1_def, hV1,
    conjTranspose_svdU2, conjTranspose_svdV2, svdU2_def, svdV2_def]
  simp only [Matrix.mul_assoc]

private lemma kept_proj_conjTranspose {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
    {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ} {V₀ dV : Matrix m ι₁ ℂ} {dA : Matrix n m ℂ}
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ)
    (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) :
    V₀ᴴ * dAᴴ * U₀ = dS.map Complex.ofReal - S₀.map Complex.ofReal * svdU1 U₀ dU -
      (svdV1 V₀ dV)ᴴ * S₀.map Complex.ofReal := by
  have hconj := congrArg conjTranspose h_proj
  have hLHS : (U₀ᴴ * dA * V₀)ᴴ = V₀ᴴ * dAᴴ * U₀ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hV1' : svdV1 V₀ dV = -(svdV1 V₀ dV)ᴴ := by rw [hV1, neg_neg]
  rw [hLHS, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    conjTranspose_map_ofReal_of_isDiag hdS, Matrix.conjTranspose_mul,
    conjTranspose_map_ofReal_of_isDiag hS₀, hU1, Matrix.mul_neg,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_map_ofReal_of_isDiag hS₀, hV1', Matrix.neg_mul] at hconj
  simpa only [sub_eq_add_neg] using hconj

/-- Matrix inverse of `S.map Complex.ofReal` when `S` is diagonal with nonzero diagonal entries. -/
theorem inv_map_ofReal_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.IsDiag) (hS_ne : ∀ i, S i i ≠ 0) :
    (S.map Complex.ofReal)⁻¹ = diagonal fun i ↦ ((S i i)⁻¹ : ℂ) := by
  have h1 := inv_map_ofReal_diagonal (s := diag S) hS_ne
  simpa [hS.diagonal_diag] using h1

section KeptBlockSolutions

variable {n m ι₁ : Type*} [Fintype n] [Fintype m] [Fintype ι₁]
  {U₀ dU : Matrix n ι₁ ℂ} {S₀ dS : Matrix ι₁ ι₁ ℝ} {V₀ dV : Matrix m ι₁ ℂ} {dA : Matrix n m ℂ}

/-- Hermitian symmetrization of the kept block projection (line 275). -/
theorem svd_symm_kept_proj
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) :
    U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ = (2 : ℂ) • dS.map Complex.ofReal +
      svdU1 U₀ dU * S₀.map Complex.ofReal - S₀.map Complex.ofReal * svdU1 U₀ dU +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ - (svdV1 V₀ dV)ᴴ * S₀.map Complex.ofReal := by
  rw [h_proj, kept_proj_conjTranspose h_proj hS₀ hdS hU1 hV1, two_smul]; abel

/-- Closed-form diagonal equation for `dS` embedded in `ℂ` (line 279). -/
theorem svd_dS_map_ofReal_eq [DecidableEq ι₁]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) :
    dS.map Complex.ofReal =
      (1 : Matrix ι₁ ι₁ ℂ) ⊙ ((1 / 2 : ℂ) • (U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀)) := by
  have hcommU : (1 : Matrix ι₁ ι₁ ℂ) ⊙
      (svdU1 U₀ dU * S₀.map Complex.ofReal - S₀.map Complex.ofReal * svdU1 U₀ dU) = 0 := by
    rw [map_ofReal_eq_diagonal_of_isDiag hS₀]
    exact one_hadamard_mul_diagonal_sub_diagonal_mul (svdU1 U₀ dU) (fun i ↦ (S₀ i i : ℂ))
  have hcommV : (1 : Matrix ι₁ ι₁ ℂ) ⊙
      (S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ - (svdV1 V₀ dV)ᴴ * S₀.map Complex.ofReal) = 0 := by
    rw [map_ofReal_eq_diagonal_of_isDiag hS₀]
    have h0 := one_hadamard_mul_diagonal_sub_diagonal_mul (svdV1 V₀ dV)ᴴ (fun i ↦ (S₀ i i : ℂ))
    rw [← neg_zero, ← h0, ← hadamard_neg_local, neg_sub]
  have hdiag : (1 : Matrix ι₁ ι₁ ℂ) ⊙ (U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀) =
      (2 : ℂ) • dS.map Complex.ofReal := by
    rw [svd_symm_kept_proj h_proj hS₀ hdS hU1 hV1, show (2 : ℂ) • dS.map Complex.ofReal +
        svdU1 U₀ dU * S₀.map Complex.ofReal - S₀.map Complex.ofReal * svdU1 U₀ dU +
        S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ - (svdV1 V₀ dV)ᴴ * S₀.map Complex.ofReal =
        (2 : ℂ) • dS.map Complex.ofReal + (svdU1 U₀ dU * S₀.map Complex.ofReal -
        S₀.map Complex.ofReal * svdU1 U₀ dU) + (S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ -
        (svdV1 V₀ dV)ᴴ * S₀.map Complex.ofReal) by abel, Matrix.hadamard_add,
      Matrix.hadamard_add, hcommU, hcommV, add_zero, add_zero, Matrix.hadamard_smul,
      one_hadamard_of_isDiag (isDiag_map_ofReal hdS)]
  rw [Matrix.hadamard_smul, hdiag, smul_smul]; norm_num

/-- Entrywise diagonal formula for `dS` (line 279). -/
theorem svd_dS_diag_eq
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) (i : ι₁) :
    dS i i = ((U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀) i i).re / 2 := by
  classical
  have h := congrArg (fun M ↦ (M i i).re) (svd_dS_map_ofReal_eq h_proj hS₀ hdS hU1 hV1)
  rw [map_apply, Complex.ofReal_re, hadamard_apply, one_apply_eq, one_mul, Matrix.smul_apply,
    smul_eq_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul] at h
  linarith

private lemma offDiagMask_hadamard_diag_add_commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D X : Matrix ι ι ℂ} {S : Matrix ι ι ℝ} (hD : D.IsDiag) (hS : S.IsDiag) :
    offDiagMask ι ℂ ⊙ (D + (X * (S.map Complex.ofReal) ^ 2 - (S.map Complex.ofReal) ^ 2 * X)) =
      X * (S.map Complex.ofReal) ^ 2 - (S.map Complex.ofReal) ^ 2 * X := by
  have hcomm : offDiagMask ι ℂ ⊙
      (X * (S.map Complex.ofReal) ^ 2 - (S.map Complex.ofReal) ^ 2 * X) =
      X * (S.map Complex.ofReal) ^ 2 - (S.map Complex.ofReal) ^ 2 * X := by
    rw [sq_map_ofReal_eq_diagonal_of_isDiag hS]; ext i j; by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij]
  rw [Matrix.hadamard_add, (offDiagMask_hadamard_eq_zero_iff).mpr hD, zero_add, hcomm]

/-- Off-diagonal Sylvester equation for `svdU1` (line 288). -/
theorem svd_symm_kept_proj_mul_s [DecidableEq ι₁]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) :
    offDiagMask ι₁ ℂ ⊙
        (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) =
      svdU1 U₀ dU * (S₀.map Complex.ofReal) ^ 2 - (S₀.map Complex.ofReal) ^ 2 * svdU1 U₀ dU := by
  have hfull : U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀ =
      (dS.map Complex.ofReal * S₀.map Complex.ofReal +
        S₀.map Complex.ofReal * dS.map Complex.ofReal) +
      (svdU1 U₀ dU * (S₀.map Complex.ofReal) ^ 2 - (S₀.map Complex.ofReal) ^ 2 * svdU1 U₀ dU) := by
    rw [Matrix.mul_assoc (S₀.map Complex.ofReal) V₀ᴴ,
      Matrix.mul_assoc (S₀.map Complex.ofReal) (V₀ᴴ * dAᴴ) U₀, h_proj,
      kept_proj_conjTranspose h_proj hS₀ hdS hU1 hV1, sq]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hdiag : (dS.map Complex.ofReal * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * dS.map Complex.ofReal).IsDiag :=
    (isDiag_mul_local (isDiag_map_ofReal hdS) (isDiag_map_ofReal hS₀)).add
      (isDiag_mul_local (isDiag_map_ofReal hS₀) (isDiag_map_ofReal hdS))
  rw [hfull]; exact offDiagMask_hadamard_diag_add_commutator hdiag hS₀

/-- Off-diagonal Sylvester equation for `(svdV1 V₀ dV)ᴴ` (line 289). -/
theorem svd_s_mul_symm_kept_proj [DecidableEq ι₁]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) :
    offDiagMask ι₁ ℂ ⊙
        (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) =
      (S₀.map Complex.ofReal) ^ 2 * (svdV1 V₀ dV)ᴴ -
        (svdV1 V₀ dV)ᴴ * (S₀.map Complex.ofReal) ^ 2 := by
  have hswap : (S₀.map Complex.ofReal) ^ 2 * (svdV1 V₀ dV)ᴴ -
      (svdV1 V₀ dV)ᴴ * (S₀.map Complex.ofReal) ^ 2 =
      svdV1 V₀ dV * (S₀.map Complex.ofReal) ^ 2 - (S₀.map Complex.ofReal) ^ 2 * svdV1 V₀ dV := by
    rw [hV1, Matrix.mul_neg, Matrix.neg_mul]; abel
  have hfull : S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal =
      (S₀.map Complex.ofReal * dS.map Complex.ofReal +
        dS.map Complex.ofReal * S₀.map Complex.ofReal) +
      (svdV1 V₀ dV * (S₀.map Complex.ofReal) ^ 2 - (S₀.map Complex.ofReal) ^ 2 * svdV1 V₀ dV) := by
    rw [Matrix.mul_assoc (S₀.map Complex.ofReal) U₀ᴴ,
      Matrix.mul_assoc (S₀.map Complex.ofReal) (U₀ᴴ * dA) V₀, h_proj,
      kept_proj_conjTranspose h_proj hS₀ hdS hU1 hV1, ← hswap, sq]
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hdiag : (S₀.map Complex.ofReal * dS.map Complex.ofReal +
      dS.map Complex.ofReal * S₀.map Complex.ofReal).IsDiag :=
    (isDiag_mul_local (isDiag_map_ofReal hS₀) (isDiag_map_ofReal hdS)).add
      (isDiag_mul_local (isDiag_map_ofReal hdS) (isDiag_map_ofReal hS₀))
  rw [hfull, hswap]; exact offDiagMask_hadamard_diag_add_commutator hdiag hS₀

/-- Closed-form off-diagonal formula for `svdU1 U₀ dU` (line 294) when `S₀ i i ^ 2` are distinct. -/
theorem svd_offDiagMask_svdU1_eq [DecidableEq ι₁]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV)
    (hS₀_sq_ne : ∀ i j, i ≠ j → S₀ i i ^ 2 ≠ S₀ j j ^ 2) :
    offDiagMask ι₁ ℂ ⊙ svdU1 U₀ dU = invSqDiffKernel (diag S₀) ⊙
      (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) := by
  have hsylv := svd_symm_kept_proj_mul_s h_proj hS₀ hdS hU1 hV1
  rw [sq_map_ofReal_eq_diagonal_of_isDiag hS₀] at hsylv
  exact (offDiagMask_hadamard_eq_invSqDiffKernel_hadamard hsylv.symm hS₀_sq_ne).trans
    (invSqDiffKernel_hadamard_offDiagMask (diag S₀) _)

/-- Closed-form off-diagonal formula for `svdU1 U₀ dU` when singular values are nonnegative and
distinct. -/
theorem svd_offDiagMask_svdU1_eq_of_nonneg [DecidableEq ι₁]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV)
    (hS₀_nn : ∀ i, 0 ≤ S₀ i i) (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j) :
    offDiagMask ι₁ ℂ ⊙ svdU1 U₀ dU = invSqDiffKernel (diag S₀) ⊙
      (U₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S₀.map Complex.ofReal * V₀ᴴ * dAᴴ * U₀) :=
  svd_offDiagMask_svdU1_eq h_proj hS₀ hdS hU1 hV1 fun i j hij hsq ↦
    hS₀_ne i j hij ((sq_eq_sq₀ (hS₀_nn i) (hS₀_nn j)).mp hsq)

/-- Closed-form off-diagonal formula for `svdV1 V₀ dV` (line 295) when `S₀ i i ^ 2` are distinct. -/
theorem svd_offDiagMask_svdV1_eq [DecidableEq ι₁]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV)
    (hS₀_sq_ne : ∀ i j, i ≠ j → S₀ i i ^ 2 ≠ S₀ j j ^ 2) :
    offDiagMask ι₁ ℂ ⊙ svdV1 V₀ dV = invSqDiffKernel (diag S₀) ⊙
      (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) := by
  have hsylv := svd_s_mul_symm_kept_proj h_proj hS₀ hdS hU1 hV1
  have hswap : (S₀.map Complex.ofReal) ^ 2 * (svdV1 V₀ dV)ᴴ -
      (svdV1 V₀ dV)ᴴ * (S₀.map Complex.ofReal) ^ 2 =
      svdV1 V₀ dV * (S₀.map Complex.ofReal) ^ 2 - (S₀.map Complex.ofReal) ^ 2 * svdV1 V₀ dV := by
    rw [hV1, Matrix.mul_neg, Matrix.neg_mul]; abel
  rw [hswap, sq_map_ofReal_eq_diagonal_of_isDiag hS₀] at hsylv
  exact (offDiagMask_hadamard_eq_invSqDiffKernel_hadamard hsylv.symm hS₀_sq_ne).trans
    (invSqDiffKernel_hadamard_offDiagMask (diag S₀) _)

/-- Closed-form off-diagonal formula for `svdV1 V₀ dV` when singular values are nonnegative and
distinct. -/
theorem svd_offDiagMask_svdV1_eq_of_nonneg [DecidableEq ι₁]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV)
    (hS₀_nn : ∀ i, 0 ≤ S₀ i i) (hS₀_ne : ∀ i j, i ≠ j → S₀ i i ≠ S₀ j j) :
    offDiagMask ι₁ ℂ ⊙ svdV1 V₀ dV = invSqDiffKernel (diag S₀) ⊙
      (S₀.map Complex.ofReal * U₀ᴴ * dA * V₀ + V₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) :=
  svd_offDiagMask_svdV1_eq h_proj hS₀ hdS hU1 hV1 fun i j hij hsq ↦
    hS₀_ne i j hij ((sq_eq_sq₀ (hS₀_nn i) (hS₀_nn j)).mp hsq)

/-- Anti-Hermitian part of the kept block projection (line 301). -/
theorem svd_antisymm_kept_proj
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV) :
    U₀ᴴ * dA * V₀ - V₀ᴴ * dAᴴ * U₀ =
      svdU1 U₀ dU * S₀.map Complex.ofReal + S₀.map Complex.ofReal * svdU1 U₀ dU +
        S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ + (svdV1 V₀ dV)ᴴ * S₀.map Complex.ofReal := by
  rw [h_proj, kept_proj_conjTranspose h_proj hS₀ hdS hU1 hV1]; abel

/-- Diagonal gauge sum formula (line 305) expressed with `(S₀.map Complex.ofReal)⁻¹`. -/
theorem svd_diag_svdU1_add_conjTranspose_svdV1_eq [DecidableEq ι₁]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV)
    (hS₀_ne : ∀ i, S₀ i i ≠ 0) :
    (1 : Matrix ι₁ ι₁ ℂ) ⊙ (svdU1 U₀ dU + (svdV1 V₀ dV)ᴴ) =
      (S₀.map Complex.ofReal)⁻¹ ⊙ ((1 / 2 : ℂ) • (U₀ᴴ * dA * V₀ - V₀ᴴ * dAᴴ * U₀)) := by
  have hanti := svd_antisymm_kept_proj h_proj hS₀ hdS hU1 hV1
  rw [inv_map_ofReal_of_isDiag hS₀ hS₀_ne]; ext i j; by_cases hij : i = j
  · subst hij
    have hentry := congrArg (fun M ↦ M i i) hanti
    rw [map_ofReal_eq_diagonal_of_isDiag hS₀] at hentry
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul] at hentry
    have hdiag_eq : (U₀ᴴ * dA * V₀ - V₀ᴴ * dAᴴ * U₀) i i =
        2 * (S₀ i i : ℂ) * (svdU1 U₀ dU i i + (svdV1 V₀ dV)ᴴ i i) := by rw [hentry]; ring
    have hne : (S₀ i i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hS₀_ne i)
    rw [hadamard_apply, one_apply_eq, one_mul, Matrix.add_apply, hadamard_apply,
      diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, hdiag_eq]
    field_simp [hne]
  · simp [hij]

/-- Diagonal gauge sum formula (line 305) expressed with `diagonal fun i ↦ ((S₀ i i)⁻¹ : ℂ)`. -/
theorem svd_diag_svdU1_add_conjTranspose_svdV1_eq_diagonal [DecidableEq ι₁]
    (h_proj : U₀ᴴ * dA * V₀ = dS.map Complex.ofReal + svdU1 U₀ dU * S₀.map Complex.ofReal +
      S₀.map Complex.ofReal * (svdV1 V₀ dV)ᴴ) (hS₀ : S₀.IsDiag) (hdS : dS.IsDiag)
    (hU1 : (svdU1 U₀ dU)ᴴ = -svdU1 U₀ dU) (hV1 : (svdV1 V₀ dV)ᴴ = -svdV1 V₀ dV)
    (hS₀_ne : ∀ i, S₀ i i ≠ 0) :
    (1 : Matrix ι₁ ι₁ ℂ) ⊙ (svdU1 U₀ dU + (svdV1 V₀ dV)ᴴ) =
      (diagonal fun i ↦ ((S₀ i i)⁻¹ : ℂ)) ⊙ ((1 / 2 : ℂ) • (U₀ᴴ * dA * V₀ - V₀ᴴ * dAᴴ * U₀)) := by
  rw [← inv_map_ofReal_of_isDiag hS₀ hS₀_ne]
  exact svd_diag_svdU1_add_conjTranspose_svdV1_eq h_proj hS₀ hdS hU1 hV1 hS₀_ne

end KeptBlockSolutions

section CrossBlockSolutions

variable {n m ι₁ ι₂ : Type*} [Fintype n] [Fintype m] [Fintype ι₁] [Fintype ι₂]
  {U₀ dU : Matrix n ι₁ ℂ} {S₀ : Matrix ι₁ ι₁ ℝ} {V₀ dV : Matrix m ι₁ ℂ}
  {U_perp₀ : Matrix n ι₂ ℂ} {S_perp₀ : Matrix ι₂ ι₂ ℝ} {V_perp₀ : Matrix m ι₂ ℂ}
  {dA : Matrix n m ℂ}

private lemma svd_cross_proj_conjTranspose
    (h_uVp : U₀ᴴ * dA * V_perp₀ = S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ -
      (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal) (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) :
    V_perp₀ᴴ * dAᴴ * U₀ =
      svdV2 V_perp₀ dV * S₀.map Complex.ofReal - S_perp₀.map Complex.ofReal * svdU2 U_perp₀ dU := by
  have hconj := congrArg conjTranspose h_uVp
  have hLHS : (U₀ᴴ * dA * V_perp₀)ᴴ = V_perp₀ᴴ * dAᴴ * U₀ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hLHS, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    conjTranspose_map_ofReal_of_isDiag hS₀, conjTranspose_map_ofReal_of_isDiag hSp₀] at hconj
  exact hconj

/-- Sum of `(2, 1)` cross projection and conjugate of `(1, 2)` cross projection (line 314). -/
theorem svd_cross_proj_add
    (h_uVp : U₀ᴴ * dA * V_perp₀ = S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ -
      (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal)
    (h_uVp' : U_perp₀ᴴ * dA * V₀ = svdU2 U_perp₀ dU * S₀.map Complex.ofReal -
      S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV)
    (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) :
    U_perp₀ᴴ * dA * V₀ + V_perp₀ᴴ * dAᴴ * U₀ =
      svdU2 U_perp₀ dU * S₀.map Complex.ofReal - S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV +
        svdV2 V_perp₀ dV * S₀.map Complex.ofReal -
        S_perp₀.map Complex.ofReal * svdU2 U_perp₀ dU := by
  rw [h_uVp', svd_cross_proj_conjTranspose h_uVp hS₀ hSp₀]; abel

/-- Sylvester equation for `svdU2 U_perp₀ dU` (line 318). -/
theorem svd_cross_proj_mul_s [DecidableEq ι₁] [DecidableEq ι₂]
    (h_uVp : U₀ᴴ * dA * V_perp₀ = S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ -
      (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal)
    (h_uVp' : U_perp₀ᴴ * dA * V₀ = svdU2 U_perp₀ dU * S₀.map Complex.ofReal -
      S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV)
    (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) :
    U_perp₀ᴴ * dA * V₀ * S₀.map Complex.ofReal + S_perp₀.map Complex.ofReal * V_perp₀ᴴ * dAᴴ * U₀ =
      svdU2 U_perp₀ dU * (S₀.map Complex.ofReal) ^ 2 -
        (S_perp₀.map Complex.ofReal) ^ 2 * svdU2 U_perp₀ dU := by
  rw [Matrix.mul_assoc (S_perp₀.map Complex.ofReal) V_perp₀ᴴ,
    Matrix.mul_assoc (S_perp₀.map Complex.ofReal) (V_perp₀ᴴ * dAᴴ) U₀, h_uVp',
    svd_cross_proj_conjTranspose h_uVp hS₀ hSp₀, sq, sq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

/-- Sylvester equation for `svdV2 V_perp₀ dV` (line 319). -/
theorem svd_sPerp_mul_cross_proj [DecidableEq ι₁] [DecidableEq ι₂]
    (h_uVp : U₀ᴴ * dA * V_perp₀ = S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ -
      (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal)
    (h_uVp' : U_perp₀ᴴ * dA * V₀ = svdU2 U_perp₀ dU * S₀.map Complex.ofReal -
      S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV)
    (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) :
    S_perp₀.map Complex.ofReal * U_perp₀ᴴ * dA * V₀ + V_perp₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal =
      svdV2 V_perp₀ dV * (S₀.map Complex.ofReal) ^ 2 -
        (S_perp₀.map Complex.ofReal) ^ 2 * svdV2 V_perp₀ dV := by
  rw [Matrix.mul_assoc (S_perp₀.map Complex.ofReal) U_perp₀ᴴ,
    Matrix.mul_assoc (S_perp₀.map Complex.ofReal) (U_perp₀ᴴ * dA) V₀, h_uVp',
    svd_cross_proj_conjTranspose h_uVp hS₀ hSp₀, sq, sq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

/-- Closed-form formula for `svdU2 U_perp₀ dU` (line 323) when `S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2`. -/
theorem svd_svdU2_eq
    (h_uVp : U₀ᴴ * dA * V_perp₀ = S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ -
      (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal)
    (h_uVp' : U_perp₀ᴴ * dA * V₀ = svdU2 U_perp₀ dU * S₀.map Complex.ofReal -
      S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV)
    (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) (h_sq_ne : ∀ i j, S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2) :
    svdU2 U_perp₀ dU = rectInvSqDiffKernel (diag S_perp₀) (diag S₀) ⊙
      (U_perp₀ᴴ * dA * V₀ * S₀.map Complex.ofReal +
        S_perp₀.map Complex.ofReal * V_perp₀ᴴ * dAᴴ * U₀) := by
  classical
  have hsylv := svd_cross_proj_mul_s h_uVp h_uVp' hS₀ hSp₀
  rw [sq_map_ofReal_eq_diagonal_of_isDiag hS₀, sq_map_ofReal_eq_diagonal_of_isDiag hSp₀] at hsylv
  exact eq_rectInvSqDiffKernel_hadamard hsylv.symm h_sq_ne

/-- Closed-form formula for `svdU2 U_perp₀ dU` when singular values are nonnegative and disjoint. -/
theorem svd_svdU2_eq_of_nonneg
    (h_uVp : U₀ᴴ * dA * V_perp₀ = S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ -
      (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal)
    (h_uVp' : U_perp₀ᴴ * dA * V₀ = svdU2 U_perp₀ dU * S₀.map Complex.ofReal -
      S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV)
    (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) (hS₀_nn : ∀ j, 0 ≤ S₀ j j)
    (hSp₀_nn : ∀ i, 0 ≤ S_perp₀ i i) (h_ne : ∀ i j, S_perp₀ i i ≠ S₀ j j) :
    svdU2 U_perp₀ dU = rectInvSqDiffKernel (diag S_perp₀) (diag S₀) ⊙
      (U_perp₀ᴴ * dA * V₀ * S₀.map Complex.ofReal +
        S_perp₀.map Complex.ofReal * V_perp₀ᴴ * dAᴴ * U₀) :=
  svd_svdU2_eq h_uVp h_uVp' hS₀ hSp₀ fun i j hsq ↦
    h_ne i j ((sq_eq_sq₀ (hSp₀_nn i) (hS₀_nn j)).mp hsq)

/-- Closed-form formula for `svdV2 V_perp₀ dV` (line 324) when `S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2`. -/
theorem svd_svdV2_eq
    (h_uVp : U₀ᴴ * dA * V_perp₀ = S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ -
      (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal)
    (h_uVp' : U_perp₀ᴴ * dA * V₀ = svdU2 U_perp₀ dU * S₀.map Complex.ofReal -
      S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV)
    (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) (h_sq_ne : ∀ i j, S_perp₀ i i ^ 2 ≠ S₀ j j ^ 2) :
    svdV2 V_perp₀ dV = rectInvSqDiffKernel (diag S_perp₀) (diag S₀) ⊙
      (S_perp₀.map Complex.ofReal * U_perp₀ᴴ * dA * V₀ +
        V_perp₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) := by
  classical
  have hsylv := svd_sPerp_mul_cross_proj h_uVp h_uVp' hS₀ hSp₀
  rw [sq_map_ofReal_eq_diagonal_of_isDiag hS₀, sq_map_ofReal_eq_diagonal_of_isDiag hSp₀] at hsylv
  exact eq_rectInvSqDiffKernel_hadamard hsylv.symm h_sq_ne

/-- Closed-form formula for `svdV2 V_perp₀ dV` when singular values are nonnegative and disjoint. -/
theorem svd_svdV2_eq_of_nonneg
    (h_uVp : U₀ᴴ * dA * V_perp₀ = S₀.map Complex.ofReal * (svdV2 V_perp₀ dV)ᴴ -
      (svdU2 U_perp₀ dU)ᴴ * S_perp₀.map Complex.ofReal)
    (h_uVp' : U_perp₀ᴴ * dA * V₀ = svdU2 U_perp₀ dU * S₀.map Complex.ofReal -
      S_perp₀.map Complex.ofReal * svdV2 V_perp₀ dV)
    (hS₀ : S₀.IsDiag) (hSp₀ : S_perp₀.IsDiag) (hS₀_nn : ∀ j, 0 ≤ S₀ j j)
    (hSp₀_nn : ∀ i, 0 ≤ S_perp₀ i i) (h_ne : ∀ i j, S_perp₀ i i ≠ S₀ j j) :
    svdV2 V_perp₀ dV = rectInvSqDiffKernel (diag S_perp₀) (diag S₀) ⊙
      (S_perp₀.map Complex.ofReal * U_perp₀ᴴ * dA * V₀ +
        V_perp₀ᴴ * dAᴴ * U₀ * S₀.map Complex.ofReal) :=
  svd_svdV2_eq h_uVp h_uVp' hS₀ hSp₀ fun i j hsq ↦
    h_ne i j ((sq_eq_sq₀ (hSp₀_nn i) (hS₀_nn j)).mp hsq)

end CrossBlockSolutions

end Section23ProjectedEquations

end Papers.arxiv_2511_14651
