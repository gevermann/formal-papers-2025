module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Sonnentag, "Finding the Smallest
   Possible Exact Aggregation of a Markov Chain", arXiv:2507.11157v1,
   https://arxiv.org/abs/2507.11157v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Thin QR Decomposition, Schur Decomposition, and Unshifted QR Invariants

Formalization of the first half of Section 4.1.3 (lines 1177–1287) of Patrick Sonnentag,
*"Finding the Smallest Possible Exact Aggregation of a Markov Chain"* (`arXiv:2507.11157v1`):

- **Thin QR decomposition (Definition 4.1.6, Proposition 4.1.7)**: repaired condition
  `Q.IsUnitaryCols` (`Qᴴ * Q = 1`) instead of `Q * Qᴴ = 1`, existence and uniqueness via
  `Matrix.exists_thin_qr_factorization` and `Matrix.thin_qr_unique`, Gram–Schmidt formula
  `R = Qᴴ * M`, and compiling counterexample showing `Q * Qᴴ = 1` fails for `n = 2, m = 1`.
- **Schur decomposition (Definition 4.1.8, lines 1278–1287)**: unitary upper triangularization in
  both conjugation orientations via `Matrix.exists_mem_unitaryGroup_isUpperTriangular`,
  eigenvalue multiset correspondence, eigenvector recovery (`T *ᵥ v = μ • v ↔ M *ᵥ ...`),
  and conjugation-orientation counterexample matching Algorithm 4.1.
- **Unshifted QR algorithm (Algorithm 4.1) invariants**: `IsQRAlgSequence`,
  `IsPosQRAlgSequence`, `exists_posQRAlgSequence`, `qrAccumR`, unitary invariance, matrix-power
  factorization `M^k = U_k * P_k`, upper-triangular positivity, and uniqueness.

## Main declarations

- `IsThinQRDecomp`, `IsPosThinQRDecomp`, `exists_unique_thin_qr_of_full_col_rank`,
  `IsThinQRDecomp.r_eq_conjTranspose_mul`, `erratum_qr_row_unitary_impossible`.
- `IsSchurDecomp`, `IsSchurDecompPaper`, `exists_schur_decomp`, `exists_schur_decomp_paper`,
  `eigvec_of_schur`, `eigvec_of_schur_paper`, `exists_eigvec_of_schur`,
  `exists_eigvec_of_schur_paper`, `erratum_schur_conjugation_order`.
- `IsQRAlgSequence`, `IsPosQRAlgSequence`, `exists_posQRAlgSequence`, `qrAccumR`,
  `IsQRAlgSequence.useq_mem_unitaryGroup`, `IsQRAlgSequence.mseq_eq_conj`,
  `IsQRAlgSequence.pow_eq_useq_mul_accumR`, `IsPosQRAlgSequence.accumR_isUpperTriangular`,
  `IsPosQRAlgSequence.accumR_diag_pos`, `IsPosQRAlgSequence.unique`.

## Source correspondence

- `main.tex` (`arXiv:2507.11157v1`), `subsec:determining-convergence`
  (§4.1.3, lines 1177–1287): Definition 4.1.6 (`def:qrdecomp`), Proposition 4.1.7
  (`prop:qrdecompworks`), Definition 4.1.8 (`def:schurdecomp`), Algorithm 4.1 (`alg:qralgorithm`),
  and eigenvector recovery (`T v = μ v ↔ M (U v) = μ (U v)`).

## Formalization notes

See `Papers/arxiv-2507.11157/README.md` (`## Formalization Notes`) for
`erratum_qr_row_unitary_impossible` (Definition 4.1.6 / Proposition 4.1.7 row- vs column-unitarity)
and `erratum_schur_conjugation_order` (Definition 4.1.8 vs Algorithm 4.1 conjugation orientation).
-/

@[expose] public section

namespace Papers.arxiv_2507_11157

open Matrix
open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Thin QR Decomposition (`def:qrdecomp`, `prop:qrdecompworks`) -/

section ThinQR

/-- Repaired thin QR decomposition of `M ∈ ℂ^{n × m}` (`def:qrdecomp`): `Q ∈ ℂ^{n × m}` has
unitary columns (`Qᴴ * Q = 1`), `R ∈ ℂ^{m × m}` is upper triangular, and `M = Q * R`. -/
def IsThinQRDecomp {n m : ℕ} (M Q : Matrix (Fin n) (Fin m) ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ M = Q * R

@[simp]
theorem isThinQRDecomp_iff {n m : ℕ} (M Q : Matrix (Fin n) (Fin m) ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) :
    IsThinQRDecomp M Q R ↔ Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ M = Q * R := Iff.rfl

/-- Positive-diagonal thin QR decomposition (`0 < R i i` for every `i`). -/
def IsPosThinQRDecomp {n m : ℕ} (M Q : Matrix (Fin n) (Fin m) ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  IsThinQRDecomp M Q R ∧ ∀ i : Fin m, 0 < R i i

@[simp]
theorem isPosThinQRDecomp_iff {n m : ℕ} (M Q : Matrix (Fin n) (Fin m) ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) :
    IsPosThinQRDecomp M Q R ↔
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ M = Q * R ∧ ∀ i : Fin m, 0 < R i i := by
  rw [IsPosThinQRDecomp, isThinQRDecomp_iff]
  tauto

/-- Repaired `prop:qrdecompworks`: every `M ∈ ℂ^{n × m}` with `n ≥ m` and full column rank `m`
admits a unique positive-diagonal thin QR decomposition `M = Q * R` (`Qᴴ * Q = 1`), with
Gram–Schmidt coefficient formula `R i j = (Qᴴ * M) i j`. -/
theorem exists_unique_thin_qr_of_full_col_rank {n m : ℕ} (hmn : m ≤ n)
    {M : Matrix (Fin n) (Fin m) ℂ} (hrank : M.rank = m) :
    ∃! qr : Matrix (Fin n) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ,
      IsPosThinQRDecomp M qr.1 qr.2 := by
  obtain ⟨Q, R, hQ, hR_tri, _, hM, hR_pos⟩ := Matrix.exists_thin_qr_factorization hmn M
  refine ⟨(Q, R), ⟨⟨hQ, hR_tri, hM⟩, hR_pos hrank⟩, ?_⟩
  rintro ⟨Q', R'⟩ ⟨⟨hQ', hR'_tri, hM'⟩, hR'_pos⟩
  have huniq := Matrix.thin_qr_unique hQ hR_tri (hR_pos hrank) hM hQ' hR'_tri hR'_pos hM'
  exact Prod.ext huniq.1.symm huniq.2.symm

/-- Entrywise inner-product form of `R` (`prop:qrdecompworks` proof): `R = Qᴴ * M`. -/
theorem IsThinQRDecomp.r_eq_conjTranspose_mul {n m : ℕ} {M Q : Matrix (Fin n) (Fin m) ℂ}
    {R : Matrix (Fin m) (Fin m) ℂ} (h : IsThinQRDecomp M Q R) :
    R = Qᴴ * M :=
  (h.1.conjTranspose_mul_of_eq_mul h.2.2).symm

/-- Counterexample for literal Definition 4.1.6 / Proposition 4.1.7 (`def:qrdecomp` /
`prop:qrdecompworks`): for `n = 2, m = 1`, no `Q ∈ ℂ^{2 × 1}` satisfies `Q * Qᴴ = 1`, so full-rank
`(1, 0)ᵀ` has no factorization satisfying the literal paper condition. -/
theorem erratum_qr_row_unitary_impossible :
    (∀ Q : Matrix (Fin 2) (Fin 1) ℂ, Q * Qᴴ ≠ 1) ∧
      ∃ M : Matrix (Fin 2) (Fin 1) ℂ, M.rank = 1 ∧
        ¬ ∃ (Q : Matrix (Fin 2) (Fin 1) ℂ) (R : Matrix (Fin 1) (Fin 1) ℂ),
          Q * Qᴴ = 1 ∧ R.IsUpperTriangular ∧ M = Q * R := by
  have hno : ∀ Q : Matrix (Fin 2) (Fin 1) ℂ, Q * Qᴴ ≠ 1 := by
    intro Q hQQ
    have h00 := congr_fun (congr_fun hQQ 0) 0
    have h11 := congr_fun (congr_fun hQQ 1) 1
    have h01 := congr_fun (congr_fun hQQ 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, Matrix.one_apply,
      ↓reduceIte, Fin.isValue, zero_ne_one] at h00 h11 h01
    have hq0 : Q 0 0 ≠ 0 := fun h ↦ by simp [h] at h00
    have hq1 : star (Q 1 0) ≠ 0 := fun h ↦ by simp [h] at h11
    exact (mul_ne_zero hq0 hq1) h01
  let M : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
  refine ⟨hno, M, ?_, ?_⟩
  · have h1 : M.rank ≤ 1 := by simpa using M.rank_le_card_width
    have h2 : M.rank ≠ 0 := by
      intro h0
      have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hmem : M *ᵥ (1 : Fin 1 → ℂ) ∈ (⊥ : Submodule ℂ (Fin 2 → ℂ)) :=
        hbot ▸ ⟨(1 : Fin 1 → ℂ), rfl⟩
      simp only [Submodule.mem_bot] at hmem
      have hz := congr_fun hmem 0
      simp [M, Matrix.mulVec, dotProduct] at hz
    omega
  · rintro ⟨Q, R, hQQ, -⟩
    exact hno Q hQQ

end ThinQR

/-! ### 2. Schur Decomposition and Eigenvector Recovery (Definition 4.1.8, §4.1.3) -/

section SchurDecomposition

/-- Schur decomposition aligned with Algorithm `alg:qralgorithm` (`T = Uᴴ * M * U`). -/
def IsSchurDecomp {n : ℕ} (M U T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  U ∈ unitaryGroup (Fin n) ℂ ∧ T.IsUpperTriangular ∧ T = Uᴴ * M * U

@[simp]
theorem isSchurDecomp_iff {n : ℕ} (M U T : Matrix (Fin n) (Fin n) ℂ) :
    IsSchurDecomp M U T ↔ U ∈ unitaryGroup (Fin n) ℂ ∧ T.IsUpperTriangular ∧ T = Uᴴ * M * U :=
  Iff.rfl

/-- Paper-literal Schur decomposition (`T = U * M * Uᴴ`, `def:schurdecomp`). -/
def IsSchurDecompPaper {n : ℕ} (M U T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  U ∈ unitaryGroup (Fin n) ℂ ∧ T.IsUpperTriangular ∧ T = U * M * Uᴴ

@[simp]
theorem isSchurDecompPaper_iff {n : ℕ} (M U T : Matrix (Fin n) (Fin n) ℂ) :
    IsSchurDecompPaper M U T ↔ U ∈ unitaryGroup (Fin n) ℂ ∧ T.IsUpperTriangular ∧ T = U * M * Uᴴ :=
  Iff.rfl

/-- Every complex square matrix admits a Schur decomposition `T = Uᴴ * M * U` whose diagonal agrees
with the multiset of characteristic polynomial roots. -/
theorem exists_schur_decomp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U T : Matrix (Fin n) (Fin n) ℂ, IsSchurDecomp M U T ∧
      M.charpoly.roots = Finset.univ.val.map (fun i ↦ T i i) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M
  refine ⟨U, Uᴴ * M * U, ⟨hU, by simpa [star_eq_conjTranspose] using hT, rfl⟩, ?_⟩
  simpa [star_eq_conjTranspose] using
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT

/-- Every complex square matrix admits a paper-orientation (`def:schurdecomp`) Schur decomposition
`T = U * M * Uᴴ` whose diagonal agrees with the multiset of characteristic polynomial roots. -/
theorem exists_schur_decomp_paper {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U T : Matrix (Fin n) (Fin n) ℂ, IsSchurDecompPaper M U T ∧
      M.charpoly.roots = Finset.univ.val.map (fun i ↦ T i i) := by
  obtain ⟨V, T, ⟨hV, hT_tri, rfl⟩, hroots⟩ := exists_schur_decomp M
  have hV_star : Vᴴ ∈ unitaryGroup (Fin n) ℂ := by
    have hV' : star V * V = 1 := mem_unitaryGroup_iff'.mp hV
    rw [mem_unitaryGroup_iff, ← star_eq_conjTranspose, star_star]
    exact hV'
  refine ⟨Vᴴ, Vᴴ * M * V, ⟨hV_star, hT_tri, by simp⟩, hroots⟩

/-- Eigenvector correspondence (§4.1.3, lines 1278–1287) under `T = U * M * Uᴴ`:
`T v = λ v ↔ M (Uᴴ v) = λ (Uᴴ v)`. -/
theorem eigvec_of_schur_paper {n : ℕ} {M U T : Matrix (Fin n) (Fin n) ℂ}
    (h : IsSchurDecompPaper M U T) (μ : ℂ) (v : Fin n → ℂ) :
    T *ᵥ v = μ • v ↔ M *ᵥ (Uᴴ *ᵥ v) = μ • (Uᴴ *ᵥ v) := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp h.1
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp h.1
  rw [h.2.2]
  constructor
  · intro hv
    have hmul : Uᴴ *ᵥ ((U * M * Uᴴ) *ᵥ v) = Uᴴ *ᵥ (μ • v) := congrArg (Uᴴ *ᵥ ·) hv
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUU', Matrix.one_mul,
      Matrix.mulVec_smul] using hmul
  · intro hv
    calc
      (U * M * Uᴴ) *ᵥ v = U *ᵥ (M *ᵥ (Uᴴ *ᵥ v)) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ (μ • (Uᴴ *ᵥ v)) := by rw [hv]
      _ = μ • ((U * Uᴴ) *ᵥ v) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = μ • v := by rw [hUU, one_mulVec]

/-- Eigenvector correspondence under `T = Uᴴ * M * U`: `T v = λ v ↔ M (U v) = λ (U v)`. -/
theorem eigvec_of_schur {n : ℕ} {M U T : Matrix (Fin n) (Fin n) ℂ}
    (h : IsSchurDecomp M U T) (μ : ℂ) (v : Fin n → ℂ) :
    T *ᵥ v = μ • v ↔ M *ᵥ (U *ᵥ v) = μ • (U *ᵥ v) := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp h.1
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp h.1
  rw [h.2.2]
  constructor
  · intro hv
    have hmul : U *ᵥ ((Uᴴ * M * U) *ᵥ v) = U *ᵥ (μ • v) := congrArg (U *ᵥ ·) hv
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.mulVec_smul] using hmul
  · intro hv
    calc
      (Uᴴ * M * U) *ᵥ v = Uᴴ *ᵥ (M *ᵥ (U *ᵥ v)) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Uᴴ *ᵥ (μ • (U *ᵥ v)) := by rw [hv]
      _ = μ • ((Uᴴ * U) *ᵥ v) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = μ • v := by rw [hUU', one_mulVec]

/-- Existence of a nonzero eigenvector for every diagonal eigenvalue `T i i` in a Schur
decomposition `T = Uᴴ * M * U` (§4.1.3, lines 1278–1286). -/
theorem exists_eigvec_of_schur {n : ℕ} {M U T : Matrix (Fin n) (Fin n) ℂ}
    (h : IsSchurDecomp M U T) (i : Fin n) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ T *ᵥ v = T i i • v ∧
      U *ᵥ v ≠ 0 ∧ M *ᵥ (U *ᵥ v) = T i i • (U *ᵥ v) := by
  have hdiag : (T i i • (1 : Matrix (Fin n) (Fin n) ℂ)).IsUpperTriangular := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    exact Matrix.blockTriangular_diagonal _
  have htri : (T - T i i • (1 : Matrix (Fin n) (Fin n) ℂ)).IsUpperTriangular :=
    h.2.1.sub hdiag
  have hdet : (T - T i i • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hTv : T *ᵥ v = T i i • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq
  have hUU' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp h.1
  have hUv_ne : U *ᵥ v ≠ 0 := by
    intro h0
    apply hv_ne
    calc
      v = (Uᴴ * U) *ᵥ v := by rw [hUU', one_mulVec]
      _ = Uᴴ *ᵥ (U *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  exact ⟨v, hv_ne, hTv, hUv_ne, (eigvec_of_schur h (T i i) v).mp hTv⟩

/-- Existence of a nonzero eigenvector for every diagonal eigenvalue `T i i` in a paper-literal
Schur decomposition `T = U * M * Uᴴ` (§4.1.3, lines 1278–1286). -/
theorem exists_eigvec_of_schur_paper {n : ℕ} {M U T : Matrix (Fin n) (Fin n) ℂ}
    (h : IsSchurDecompPaper M U T) (i : Fin n) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ T *ᵥ v = T i i • v ∧
      Uᴴ *ᵥ v ≠ 0 ∧ M *ᵥ (Uᴴ *ᵥ v) = T i i • (Uᴴ *ᵥ v) := by
  have hdiag : (T i i • (1 : Matrix (Fin n) (Fin n) ℂ)).IsUpperTriangular := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    exact Matrix.blockTriangular_diagonal _
  have htri : (T - T i i • (1 : Matrix (Fin n) (Fin n) ℂ)).IsUpperTriangular :=
    h.2.1.sub hdiag
  have hdet : (T - T i i • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hTv : T *ᵥ v = T i i • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq
  have hUU : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp h.1
  have hUhv_ne : Uᴴ *ᵥ v ≠ 0 := by
    intro h0
    apply hv_ne
    calc
      v = (U * Uᴴ) *ᵥ v := by rw [hUU, one_mulVec]
      _ = U *ᵥ (Uᴴ *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  exact ⟨v, hv_ne, hTv, hUhv_ne, (eigvec_of_schur_paper h (T i i) v).mp hTv⟩

/-- Orientation counterexample comparing Definition 4.1.8 (`def:schurdecomp`) and Algorithm 4.1
(`alg:qralgorithm`): for `M = [[4,0],[3,1]]` and `U = (1/√2)[[1,-1],[1,1]]`, `Uᴴ * M * U` is
upper triangular while `U * M * Uᴴ` is not. -/
theorem erratum_schur_conjugation_order :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4, 0], ![3, 1]]
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of ![![1, -1], ![1, 1]]
    U ∈ unitaryGroup (Fin 2) ℂ ∧ IsSchurDecomp M U (Uᴴ * M * U) ∧
      ¬ (U * M * Uᴴ).IsUpperTriangular := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4, 0], ![3, 1]]
  let U : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of ![![1, -1], ![1, 1]]
  have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by norm_num)] at hs2_sq
    norm_num at hs2_sq
  have hs2_conj : (starRingEnd ℂ) (Real.sqrt 2 : ℂ) = Real.sqrt 2 := Complex.conj_ofReal _
  have hU_unit : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, hs2_conj] <;>
      field_simp [hs2_ne] <;> linear_combination -hs2_sq
  have htri : (Uᴴ * M * U).IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> try exact absurd hji (by decide)
    simp [U, M, Matrix.mul_apply, Fin.sum_univ_two, hs2_conj]
    field_simp [hs2_ne]
    ring
  refine ⟨hU_unit, ⟨hU_unit, htri, rfl⟩, fun hbad ↦ ?_⟩
  have h10 := hbad (by decide : (0 : Fin 2) < 1)
  have hval : (U * M * Uᴴ) 1 0 = 3 := by
    simp [U, M, Matrix.mul_apply, Fin.sum_univ_two, hs2_conj]
    field_simp [hs2_ne]
    linear_combination -3 * hs2_sq
  rw [hval] at h10
  norm_num at h10

end SchurDecomposition

/-! ### 3. Unshifted QR Algorithm (`alg:qralgorithm`) and Invariants -/

section QRAlgorithm

/-- Sequence `(Q, R, Mseq, Useq)` generated by the unshifted QR algorithm (`alg:qralgorithm`). -/
def IsQRAlgSequence {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Mseq 0 = M ∧ Useq 0 = 1 ∧
    ∀ k : ℕ, Q k ∈ unitaryGroup (Fin n) ℂ ∧ (R k).IsUpperTriangular ∧
      Mseq k = Q k * R k ∧ Mseq (k + 1) = R k * Q k ∧ Useq (k + 1) = Useq k * Q k

@[simp]
theorem isQRAlgSequence_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    IsQRAlgSequence M Q R Mseq Useq ↔
      Mseq 0 = M ∧ Useq 0 = 1 ∧
        ∀ k : ℕ, Q k ∈ unitaryGroup (Fin n) ℂ ∧ (R k).IsUpperTriangular ∧
          Mseq k = Q k * R k ∧ Mseq (k + 1) = R k * Q k ∧ Useq (k + 1) = Useq k * Q k :=
  Iff.rfl

/-- Canonical positive-diagonal QR algorithm sequence (`∀ k i, 0 < R k i i`). -/
def IsPosQRAlgSequence {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsQRAlgSequence M Q R Mseq Useq ∧ ∀ k : ℕ, ∀ i : Fin n, 0 < R k i i

theorem isPosQRAlgSequence_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    IsPosQRAlgSequence M Q R Mseq Useq ↔
      IsQRAlgSequence M Q R Mseq Useq ∧ ∀ k : ℕ, ∀ i : Fin n, 0 < R k i i :=
  Iff.rfl

/-- Every invertible complex square matrix admits a canonical positive-diagonal QR sequence. -/
theorem exists_posQRAlgSequence {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) :
    ∃ Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ, IsPosQRAlgSequence M Q R Mseq Useq := by
  have hstep : ∀ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A →
      ∃ QR : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
        QR.1 ∈ unitaryGroup (Fin n) ℂ ∧ QR.2.IsUpperTriangular ∧
        (∀ i : Fin n, 0 < QR.2 i i) ∧ A = QR.1 * QR.2 ∧ IsUnit (QR.2 * QR.1) := by
    intro A hA
    have hrank : A.rank = n :=
      (Matrix.mulVec_surjective_iff_rank_eq_card.mp
        (Matrix.mulVec_surjective_iff_isUnit.mpr hA)).trans (Fintype.card_fin n)
    obtain ⟨Q₁, R₁, hQ₁, hR₁_tri, _, hA_eq, hR₁_pos⟩ :=
      Matrix.exists_thin_qr_factorization (le_refl n) A
    have hQ₁_unit : Q₁ ∈ unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      exact Matrix.isUnitaryCols_iff.mp hQ₁
    have hQ₁_right : Q₁ * Q₁ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ₁_unit
    have hQ₁_isUnit : IsUnit Q₁ :=
      ⟨⟨Q₁, Q₁ᴴ, hQ₁_right, Matrix.isUnitaryCols_iff.mp hQ₁⟩, rfl⟩
    have hR₁_isUnit : IsUnit R₁ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR₁_tri, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR₁_pos hrank j).ne'
    exact ⟨(Q₁, R₁), hQ₁_unit, hR₁_tri, hR₁_pos hrank, hA_eq, hR₁_isUnit.mul hQ₁_isUnit⟩
  choose f hf using hstep
  let state : ℕ → { A : Matrix (Fin n) (Fin n) ℂ // IsUnit A } × Matrix (Fin n) (Fin n) ℂ :=
    Nat.rec (⟨M, hM⟩, 1) fun _ st ↦
      (⟨(f st.1.1 st.1.2).2 * (f st.1.1 st.1.2).1, (hf st.1.1 st.1.2).2.2.2.2⟩,
        st.2 * (f st.1.1 st.1.2).1)
  let Q : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (f (state k).1.1 (state k).1.2).1
  let R : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (f (state k).1.1 (state k).1.2).2
  let Mseq : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (state k).1.1
  let Useq : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (state k).2
  refine ⟨Q, R, Mseq, Useq, ⟨rfl, rfl, fun k ↦ ?_⟩, fun k ↦ (hf _ _).2.2.1⟩
  exact ⟨(hf _ _).1, (hf _ _).2.1, (hf _ _).2.2.2.1, rfl, rfl⟩

/-- Accumulated upper-triangular product `P_k = R_{k-1} * ... * R_0`. -/
def qrAccumR {n : ℕ} (R : ℕ → Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | k + 1 => R k * qrAccumR R k

@[simp]
theorem qrAccumR_zero {n : ℕ} (R : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    qrAccumR R 0 = 1 := rfl

@[simp]
theorem qrAccumR_succ {n : ℕ} (R : ℕ → Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    qrAccumR R (k + 1) = R k * qrAccumR R k := rfl

/-- Every accumulated orthogonal factor `Useq k` in `alg:qralgorithm` is unitary. -/
theorem IsQRAlgSequence.useq_mem_unitaryGroup {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ} (h : IsQRAlgSequence M Q R Mseq Useq)
    (k : ℕ) : Useq k ∈ unitaryGroup (Fin n) ℂ := by
  induction k with
  | zero => rw [h.2.1]; exact Submonoid.one_mem _
  | succ k ih => rw [(h.2.2 k).2.2.2.2]; exact Submonoid.mul_mem _ ih (h.2.2 k).1

/-- Unitary similarity invariant along `alg:qralgorithm`: `Mseq k = (Useq k)ᴴ * M * Useq k`. -/
theorem IsQRAlgSequence.mseq_eq_conj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ} (h : IsQRAlgSequence M Q R Mseq Useq)
    (k : ℕ) : Mseq k = (Useq k)ᴴ * M * Useq k := by
  induction k with
  | zero => simp [h.1, h.2.1]
  | succ k ih =>
    rcases h.2.2 k with ⟨hQk, -, hMk, hMk1, hUk1⟩
    have hQ'Q : (Q k)ᴴ * Q k = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQk
    calc
      Mseq (k + 1) = R k * Q k := hMk1
      _ = ((Q k)ᴴ * Q k) * R k * Q k := by rw [hQ'Q, Matrix.one_mul]
      _ = (Q k)ᴴ * Mseq k * Q k := by simp only [Matrix.mul_assoc, hMk]
      _ = (Q k)ᴴ * ((Useq k)ᴴ * M * Useq k) * Q k := by rw [ih]
      _ = (Useq (k + 1))ᴴ * M * Useq (k + 1) := by
        rw [hUk1, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- Power-iteration QR factorization along `alg:qralgorithm`: `M ^ k = Useq k * qrAccumR R k`. -/
theorem IsQRAlgSequence.pow_eq_useq_mul_accumR {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ} (h : IsQRAlgSequence M Q R Mseq Useq)
    (k : ℕ) : M ^ k = Useq k * qrAccumR R k := by
  induction k with
  | zero => simp [qrAccumR, h.2.1]
  | succ k ih =>
    rcases h.2.2 k with ⟨-, -, hMk, -, hUk1⟩
    have hU := h.useq_mem_unitaryGroup k
    have hUU : Useq k * (Useq k)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
    calc
      M ^ (k + 1) = M * M ^ k := pow_succ' M k
      _ = M * (Useq k * qrAccumR R k) := by rw [ih]
      _ = Useq k * ((Useq k)ᴴ * M * Useq k) * qrAccumR R k := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Useq k), hUU, Matrix.one_mul]
      _ = Useq k * Mseq k * qrAccumR R k := by rw [h.mseq_eq_conj k]
      _ = (Useq k * Q k) * (R k * qrAccumR R k) := by
        rw [hMk]; simp only [Matrix.mul_assoc]
      _ = Useq (k + 1) * qrAccumR R (k + 1) := by rw [hUk1, qrAccumR]

/-- The accumulated triangular factor `qrAccumR R k` is upper triangular. -/
theorem IsPosQRAlgSequence.accumR_isUpperTriangular {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ} (h : IsPosQRAlgSequence M Q R Mseq Useq)
    (k : ℕ) : (qrAccumR R k).IsUpperTriangular := by
  induction k with
  | zero => exact Matrix.blockTriangular_one
  | succ k ih => exact (h.1.2.2 k).2.1.mul ih

/-- Every diagonal entry of `qrAccumR R k` along a positive-diagonal QR sequence is positive
real. -/
theorem IsPosQRAlgSequence.accumR_diag_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ} (h : IsPosQRAlgSequence M Q R Mseq Useq)
    (k : ℕ) (i : Fin n) : 0 < qrAccumR R k i i := by
  induction k with
  | zero => simp [qrAccumR]
  | succ k ih =>
    rw [qrAccumR, mul_apply_diag_of_isUpperTriangular (h.1.2.2 k).2.1
      (h.accumR_isUpperTriangular k) i]
    obtain ⟨a, ha, ha_eq⟩ := RCLike.pos_iff_exists_ofReal.mp (h.2 k i)
    obtain ⟨b, hb, hb_eq⟩ := RCLike.pos_iff_exists_ofReal.mp ih
    rw [← ha_eq, ← hb_eq, ← RCLike.ofReal_mul]
    exact RCLike.ofReal_pos.mpr (mul_pos ha hb)

/-- Uniqueness of the canonical positive-diagonal unshifted QR algorithm sequence from `M`. -/
theorem IsPosQRAlgSequence.unique {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {Q₁ R₁ Mseq₁ Useq₁ Q₂ R₂ Mseq₂ Useq₂ : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (h₁ : IsPosQRAlgSequence M Q₁ R₁ Mseq₁ Useq₁)
    (h₂ : IsPosQRAlgSequence M Q₂ R₂ Mseq₂ Useq₂) :
    ∀ k : ℕ, Mseq₁ k = Mseq₂ k ∧ Useq₁ k = Useq₂ k ∧ Q₁ k = Q₂ k ∧ R₁ k = R₂ k := by
  intro k
  induction k with
  | zero =>
    have hM0 : Mseq₁ 0 = Mseq₂ 0 := h₁.1.1.trans h₂.1.1.symm
    have hU0 : Useq₁ 0 = Useq₂ 0 := h₁.1.2.1.trans h₂.1.2.1.symm
    have hqr := Matrix.thin_qr_unique
      (Matrix.IsUnitaryCols.of_mem_unitaryGroup (h₁.1.2.2 0).1) (h₁.1.2.2 0).2.1 (h₁.2 0)
      (h₁.1.2.2 0).2.2.1
      (Matrix.IsUnitaryCols.of_mem_unitaryGroup (h₂.1.2.2 0).1) (h₂.1.2.2 0).2.1 (h₂.2 0)
      (hM0.symm ▸ (h₂.1.2.2 0).2.2.1)
    exact ⟨hM0, hU0, hqr.1, hqr.2⟩
  | succ k ih =>
    rcases ih with ⟨-, hUk, hQk, hRk⟩
    have hMk1 : Mseq₁ (k + 1) = Mseq₂ (k + 1) := by
      rw [(h₁.1.2.2 k).2.2.2.1, (h₂.1.2.2 k).2.2.2.1, hQk, hRk]
    have hUk1 : Useq₁ (k + 1) = Useq₂ (k + 1) := by
      rw [(h₁.1.2.2 k).2.2.2.2, (h₂.1.2.2 k).2.2.2.2, hUk, hQk]
    have hqr := Matrix.thin_qr_unique
      (Matrix.IsUnitaryCols.of_mem_unitaryGroup (h₁.1.2.2 (k + 1)).1)
      (h₁.1.2.2 (k + 1)).2.1 (h₁.2 (k + 1)) (h₁.1.2.2 (k + 1)).2.2.1
      (Matrix.IsUnitaryCols.of_mem_unitaryGroup (h₂.1.2.2 (k + 1)).1)
      (h₂.1.2.2 (k + 1)).2.1 (h₂.2 (k + 1)) (hMk1.symm ▸ (h₂.1.2.2 (k + 1)).2.2.1)
    exact ⟨hMk1, hUk1, hqr.1, hqr.2⟩

end QRAlgorithm

end Papers.arxiv_2507_11157
