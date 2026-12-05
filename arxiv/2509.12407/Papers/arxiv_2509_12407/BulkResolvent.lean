module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Rajat Subhra Hazra,
   Diego Garlaschelli, "Spectra of random graphs with discrete scale invariance",
   arXiv:2509.12407, https://arxiv.org/abs/2509.12407. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2509_12407.Basic
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.LeaveOneOut

/-!
# Bulk Spectrum Resolvent, Hoffman–Wielandt Comparison, and Finite-`n` Cavity Equation

This module formalizes the finite-`n` bulk-spectrum resolvent identities, Herglotz bounds,
Hoffman–Wielandt bulk comparison between the realized adjacency matrix `A` and centered
fluctuation matrix `H = A - P`, and Banach fixed-point theory for the self-consistent finite-`n`
cavity equation of the Multi-Scale Model (MSM) of random graphs (`arXiv:2509.12407`,
`IDRM.tex`, Section "Bulk Spectrum Characterization", proved under
standard Lean axioms):

1. **Scaled resolvent, Stieltjes transform, Schur cavity identity, and Herglotz bounds**:
   the rescaled resolvent `scaledResolvent A z = ((√n)⁻¹ • A - z I)⁻¹` and normalized trace
   `stieltjesTransform A z = n⁻¹ tr G(z)`, agreement with `MeasureTheory.resolventTransform` of
   the empirical spectral measure, the exact leave-one-out Schur complement identity on
   zero-diagonal symmetric matrices together with the `{0, 1}`-entry simplification of the
   diagonal cavity sum specialized directly to `msmAdjMatrix G`, and upper-half-plane Herglotz
   bounds `0 < Im G_{ii}(z)`, `0 < Im S_n(z)`, `‖G_{ii}(z)‖ ≤ (Im z)⁻¹`, and
   `‖S_n(z)‖ ≤ (Im z)⁻¹`.
2. **Hoffman–Wielandt bulk comparison between `A / √n` and `H / √n = (A - P) / √n`**:
   `ℓ²` sorted-eigenvalue comparison `∑ᵢ (λᵢ(A/√n) - λᵢ(H/√n))² ≤ n⁻¹ ‖P‖_F²` and `K`-Lipschitz
   empirical spectral measure bound `|∫ f dL_{A/√n} - ∫ f dL_{H/√n}| ≤ K ‖P‖_F / n`, with direct
   specializations to `msmAdjMatrix G`, `msmExpectedMatrix ε x`, and `msmNoiseMatrix ε x G`.
3. **Finite-`n` self-consistent cavity operator and Banach fixed-point theorem (`1 < Im z`)**:
   `cavityOpFinite` wired to `msmLinkProb (msmScale α n)` and `paretoPDFReal 1 α`,
   upper-half-plane Herglotz preservation, `(Im z)⁻²`-Lipschitz contraction on `HerglotzBCF`, and
   existence and uniqueness of bounded Herglotz fixed-point solutions whenever `1 < Im z`.

## Main declarations

- `Papers.arxiv_2509_12407.scaledResolvent`, `Papers.arxiv_2509_12407.stieltjesTransform`,
  `Papers.arxiv_2509_12407.stieltjesTransform_eq_resolventTransform`.
- `Papers.arxiv_2509_12407.scaledMinor`, `Papers.arxiv_2509_12407.scaledMinorResolvent`,
  `Papers.arxiv_2509_12407.scaledCavityVec`,
  `Papers.arxiv_2509_12407.scaledResolvent_diag_eq_schur`,
  `Papers.arxiv_2509_12407.sum_scaledCavityVec_sq_mul_minor_diag`,
  `Papers.arxiv_2509_12407.scaledResolvent_diag_eq_cavity_add_offDiag`,
  `Papers.arxiv_2509_12407.msmAdjMatrix_scaledResolvent_diag_eq_cavity_add_offDiag`.
- `Papers.arxiv_2509_12407.im_scaledResolvent_diag_pos`,
  `Papers.arxiv_2509_12407.norm_scaledResolvent_diag_le`,
  `Papers.arxiv_2509_12407.im_stieltjesTransform_pos`,
  `Papers.arxiv_2509_12407.norm_stieltjesTransform_le`.
- `Papers.arxiv_2509_12407.spectralMeasure_scaledMatrix_eq_real`,
  `Papers.arxiv_2509_12407.sum_sq_eigenvalues₀_scaled_sub_le`,
  `Papers.arxiv_2509_12407.abs_integral_spectralMeasure_scaled_sub_le`,
  `Papers.arxiv_2509_12407.msm_sum_sq_eigenvalues₀_scaled_sub_le`,
  `Papers.arxiv_2509_12407.msm_abs_integral_spectralMeasure_scaled_sub_le`.
- `Papers.arxiv_2509_12407.cavityOpFinite`,
  `Papers.arxiv_2509_12407.avgCavityStieltjesFinite`,
  `Papers.arxiv_2509_12407.im_cavityOpFinite_pos`,
  `Papers.arxiv_2509_12407.norm_cavityOpFinite_le`,
  `Papers.arxiv_2509_12407.HerglotzBCF`, `Papers.arxiv_2509_12407.cavityMapFinite`,
  `Papers.arxiv_2509_12407.contractingWith_cavityMapFinite`,
  `Papers.arxiv_2509_12407.existsUnique_herglotz_fixedPoint_cavityOpFinite`,
  `Papers.arxiv_2509_12407.exists_fixedPoint_cavityOpFinite`,
  `Papers.arxiv_2509_12407.fixedPoint_cavityOpFinite_unique_on_Ici`.

## Source correspondence

Corresponds to `IDRM.tex`:
- `\label{app:diago}` ("Bulk Spectrum Characterization", subsection "Cavity Approach",
  `lines 803–818`): `scaledResolvent`, `stieltjesTransform`, `stieltjesTransform_eq_sum_diag`,
  `stieltjesTransform_eq_resolventTransform`, `scaledResolvent_diag_eq_schur`,
  `sum_scaledCavityVec_sq_mul_minor_diag`, `scaledResolvent_diag_eq_cavity_add_offDiag`,
  `msmAdjMatrix_scaledResolvent_diag_eq_cavity_add_offDiag`, `im_scaledResolvent_diag_pos`,
  `im_stieltjesTransform_pos`, `norm_scaledResolvent_diag_le`, `norm_stieltjesTransform_le`.
- `\label{eq:A-P-H}` (`line 193`) and `\label{app:diago}` (subsection "Poisson Point Process",
  Hoffman–Wielandt bulk comparison, `line 842`): `isHermitian_real_scaledMatrix`,
  `spectralMeasure_scaledMatrix_eq_real`, `sum_sq_eigenvalues₀_scaled_sub_le`,
  `abs_integral_spectralMeasure_scaled_sub_le`, `msm_sum_sq_eigenvalues₀_scaled_sub_le`,
  `msm_abs_integral_spectralMeasure_scaled_sub_le`.
- `\label{eq:FPn}` (`lines 818–839`): `cavityOpFinite`, `cavityOpFinite_eq_exp`,
  `avgCavityStieltjesFinite`, `im_cavityOpFinite_pos`, `norm_cavityOpFinite_le`,
  `avgCavityStieltjesFinite_herglotz`, `contractingWith_cavityMapFinite`,
  `existsUnique_herglotz_fixedPoint_cavityOpFinite`, `exists_fixedPoint_cavityOpFinite`,
  `fixedPoint_cavityOpFinite_unique_on_Ici`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_12407

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Topology

/-! ### 1. Scaled Resolvent, Stieltjes Transform, Schur Cavity Identity, and Herglotz Bounds -/

section ResolventAndSchur

/-- Rescaled adjacency resolvent `G(z) = ((√n)⁻¹ • A - z • 1)⁻¹` of an `n × n` real matrix `A`
at spectral parameter `z : ℂ`. -/
def scaledResolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (((Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal) - z • 1)⁻¹

/-- Definitional formula for `scaledResolvent`. -/
theorem scaledResolvent_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    scaledResolvent A z = (((Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal) - z • 1)⁻¹ := by
  rfl

/-- Normalized Stieltjes transform `S_n(z) = n⁻¹ tr G(z)` of the `1 / √n`-rescaled matrix `A`. -/
def stieltjesTransform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * (scaledResolvent A z).trace

/-- Definitional formula for `stieltjesTransform`. -/
theorem stieltjesTransform_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    stieltjesTransform A z = (n : ℂ)⁻¹ * (scaledResolvent A z).trace := by
  rfl

/-- Diagonal-sum representation `S_n(z) = n⁻¹ ∑ᵢ G_{ii}(z)` of `stieltjesTransform`. -/
theorem stieltjesTransform_eq_sum_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    stieltjesTransform A z = (n : ℂ)⁻¹ * ∑ i : Fin n, scaledResolvent A z i i := by
  rw [stieltjesTransform_def, Matrix.trace]
  rfl

/-- If `A` is a real symmetric `n × n` matrix, then `(√n)⁻¹ • A.map Complex.ofReal` is complex
Hermitian. -/
theorem isHermitian_scaledMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (((Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hA.apply j i]

/-- For a nonempty symmetric matrix `A` and any non-real `z`, `stieltjesTransform A z` coincides
with the canonical `MeasureTheory.resolventTransform` of the empirical spectral measure of
`A / √n`. -/
theorem stieltjesTransform_eq_resolventTransform {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {z : ℂ} (hz : z.im ≠ 0) :
    stieltjesTransform A z =
      resolventTransform
        ((((Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal).spectralMeasure
          (isHermitian_scaledMatrix hA) : Measure ℝ)) z := by
  have hM := isHermitian_scaledMatrix hA
  rw [Matrix.resolventTransform_spectralMeasure _ hM (hM.notMem_spectrum_of_im_ne_zero hz),
    Fintype.card_fin, stieltjesTransform_def, scaledResolvent_def]

/-- Principal `(n - 1) × (n - 1)` minor of `A / √n` obtained by deleting row and column `i`. -/
def scaledMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ :=
  (((Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal)).submatrix (↑) (↑)

/-- Definitional formula for `scaledMinor`. -/
theorem scaledMinor_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    scaledMinor A i = (((Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal)).submatrix (↑) (↑) := by
  rfl

/-- Leave-one-out minor resolvent `G^{(i)}(z) = (B_i - z • 1)⁻¹` with row and column `i`
removed. -/
def scaledMinorResolvent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (z : ℂ) :
    Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℂ :=
  (scaledMinor A i - z • 1)⁻¹

/-- Definitional formula for `scaledMinorResolvent`. -/
theorem scaledMinorResolvent_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (z : ℂ) :
    scaledMinorResolvent A i z = (scaledMinor A i - z • 1)⁻¹ := by
  rfl

/-- Rescaled `i`-th row/column vector `a_i(j) = (√n)⁻¹ A_{ij}` on `{j : Fin n // j ≠ i}`. -/
def scaledCavityVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    {j : Fin n // j ≠ i} → ℂ :=
  fun j ↦ (Real.sqrt n : ℂ)⁻¹ * (A i j.1 : ℂ)

/-- Unapplied definitional formula for `scaledCavityVec`. -/
theorem scaledCavityVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    scaledCavityVec A i = fun j ↦ (Real.sqrt n : ℂ)⁻¹ * (A i j.1 : ℂ) := by
  rfl

@[simp]
theorem scaledCavityVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (j : {j : Fin n // j ≠ i}) :
    scaledCavityVec A i j = (Real.sqrt n : ℂ)⁻¹ * (A i j.1 : ℂ) := by
  rfl

/-- Exact Schur-complement cavity identity: for any symmetric `A` with zero diagonal, vertex `i`,
and non-real spectral parameter `z`,
`G_{ii}(z) = (-z - ∑_{j ≠ i} ∑_{k ≠ i} a_i(j) G^{(i)}_{jk}(z) a_i(k))⁻¹`. -/
theorem scaledResolvent_diag_eq_schur {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hdiag : ∀ k, A k k = 0) (i : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    scaledResolvent A z i i =
      (-z - ∑ j : {j : Fin n // j ≠ i}, ∑ k : {k : Fin n // k ≠ i},
        scaledCavityVec A i j * scaledMinorResolvent A i z j k * scaledCavityVec A i k)⁻¹ := by
  have hM := isHermitian_scaledMatrix hA
  rw [scaledResolvent_def, hM.inv_sub_smul_one_apply_self_eq hz i]
  congr 1
  have hii : (((Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal) i i) = 0 := by
    simp [hdiag i]
  have hcol : (fun j : {j : Fin n // j ≠ i} ↦
      ((Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal) j.1 i) = scaledCavityVec A i := by
    ext j
    simp [hA.apply j.1 i]
  have hstar : star (scaledCavityVec A i) = scaledCavityVec A i := by
    ext j
    simp [scaledCavityVec_def]
  rw [hii, zero_sub, hcol, hstar]
  congr 1
  simp only [dotProduct, Matrix.mulVec, scaledMinorResolvent_def, scaledMinor_def,
    Finset.mul_sum, mul_assoc]

/-- Binary `{0, 1}`-entry simplification of the diagonal cavity sum: when every off-diagonal
entry in row `i` belongs to `{0, 1}`, `(a_i j)² = n⁻¹ A_{ij}`, so
`∑_{j ≠ i} a_i(j)² G^{(i)}_{jj}(z) = n⁻¹ ∑_{j ≠ i} A_{ij} G^{(i)}_{jj}(z)`. -/
theorem sum_scaledCavityVec_sq_mul_minor_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {i : Fin n} (h01 : ∀ j : {j : Fin n // j ≠ i}, A i j.1 = 0 ∨ A i j.1 = 1) (z : ℂ) :
    (∑ j : {j : Fin n // j ≠ i},
        scaledCavityVec A i j ^ 2 * scaledMinorResolvent A i z j j) =
      (n : ℂ)⁻¹ *
        ∑ j : {j : Fin n // j ≠ i}, (A i j.1 : ℂ) * scaledMinorResolvent A i z j j := by
  have hsqrt_sq : ((Real.sqrt n : ℂ)⁻¹) ^ 2 = (n : ℂ)⁻¹ := by
    rw [inv_pow, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), ofReal_natCast]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hAj : (A i j.1 : ℂ) ^ 2 = (A i j.1 : ℂ) := by
    rcases h01 j with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [scaledCavityVec_apply, mul_pow, hsqrt_sq, hAj, mul_assoc]

/-- Decomposed Schur-complement cavity identity for binary `{0, 1}` symmetric matrices with zero
diagonal: separates the leading diagonal cavity sum `-z - n⁻¹ ∑_{j ≠ i} A_{ij} G^{(i)}_{jj}(z)`
from the off-diagonal quadratic cross-terms `j ≠ k`. -/
theorem scaledResolvent_diag_eq_cavity_add_offDiag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hdiag : ∀ k, A k k = 0) (i : Fin n)
    (h01 : ∀ j : {j : Fin n // j ≠ i}, A i j.1 = 0 ∨ A i j.1 = 1) {z : ℂ} (hz : z.im ≠ 0) :
    scaledResolvent A z i i =
      (-z - (n : ℂ)⁻¹ * (∑ j : {j : Fin n // j ≠ i},
          (A i j.1 : ℂ) * scaledMinorResolvent A i z j j) -
        ∑ j : {j : Fin n // j ≠ i}, ∑ k ∈ Finset.univ.filter (· ≠ j),
          scaledCavityVec A i j * scaledMinorResolvent A i z j k *
            scaledCavityVec A i k)⁻¹ := by
  rw [scaledResolvent_diag_eq_schur hA hdiag i hz, ← sum_scaledCavityVec_sq_mul_minor_diag h01 z]
  congr 1
  have hsplit (j : {j : Fin n // j ≠ i}) :
      (∑ k : {k : Fin n // k ≠ i},
          scaledCavityVec A i j * scaledMinorResolvent A i z j k * scaledCavityVec A i k) =
        scaledCavityVec A i j ^ 2 * scaledMinorResolvent A i z j j +
          ∑ k ∈ Finset.univ.filter (· ≠ j),
            scaledCavityVec A i j * scaledMinorResolvent A i z j k * scaledCavityVec A i k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.erase_eq]
    have h_filter_eq : Finset.univ \ {j} = Finset.univ.filter (· ≠ j) := by
      ext k; simp
    rw [h_filter_eq]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  ring

/-- Direct Schur-complement cavity identity for the adjacency matrix `msmAdjMatrix G` of any
simple graph `G : SimpleGraph (Fin n)`. -/
theorem msmAdjMatrix_scaledResolvent_diag_eq_cavity_add_offDiag {n : ℕ}
    (G : SimpleGraph (Fin n)) (i : Fin n) {z : ℂ} (hz : z.im ≠ 0) :
    scaledResolvent (msmAdjMatrix G) z i i =
      (-z - (n : ℂ)⁻¹ * (∑ j : {j : Fin n // j ≠ i},
          (msmAdjMatrix G i j.1 : ℂ) * scaledMinorResolvent (msmAdjMatrix G) i z j j) -
        ∑ j : {j : Fin n // j ≠ i}, ∑ k ∈ Finset.univ.filter (· ≠ j),
          scaledCavityVec (msmAdjMatrix G) i j *
            scaledMinorResolvent (msmAdjMatrix G) i z j k *
            scaledCavityVec (msmAdjMatrix G) i k)⁻¹ :=
  scaledResolvent_diag_eq_cavity_add_offDiag (isSymm_msmAdjMatrix G) (msmAdjMatrix_diag G) i
    (fun j ↦ msmAdjMatrix_eq_zero_or_one G i j.1) hz

open scoped Matrix.Norms.L2Operator in
/-- Entrywise `ℓ²`-operator-norm resolvent bound `‖G_{ij}(z)‖ ≤ |Im z|⁻¹` for symmetric `A` and
non-real `z`. -/
theorem norm_scaledResolvent_apply_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {z : ℂ} (hz : z.im ≠ 0) (i j : Fin n) :
    ‖scaledResolvent A z i j‖ ≤ |z.im|⁻¹ := by
  rw [scaledResolvent_def]
  exact (Matrix.norm_apply_le_l2_opNorm _ i j).trans
    ((isHermitian_scaledMatrix hA).l2_opNorm_inv_sub_smul_one_le hz)

/-- Upper-half-plane diagonal resolvent norm bound `‖G_{ii}(z)‖ ≤ (Im z)⁻¹` for `0 < Im z`. -/
theorem norm_scaledResolvent_diag_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) (i : Fin n) :
    ‖scaledResolvent A z i i‖ ≤ (z.im)⁻¹ := by
  simpa only [abs_of_pos hz] using norm_scaledResolvent_apply_le hA hz.ne' i i

/-- Herglotz property of diagonal resolvent entries: for symmetric `A` and `0 < Im z`, every
diagonal entry `G_{ii}(z)` has strictly positive imaginary part. -/
theorem im_scaledResolvent_diag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) (i : Fin n) :
    0 < (scaledResolvent A z i i).im := by
  rw [scaledResolvent_def]
  exact (isHermitian_scaledMatrix hA).im_inv_sub_smul_one_apply_self_pos hz i

/-- Herglotz property of the Stieltjes transform: for nonempty symmetric `A` and `0 < Im z`,
`0 < Im S_n(z)`. -/
theorem im_stieltjesTransform_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) :
    0 < (stieltjesTransform A z).im := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcast : (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [stieltjesTransform_eq_sum_diag, hcast, im_ofReal_mul]
  refine mul_pos (inv_pos.mpr hn) ?_
  rw [← Complex.imCLM_apply, map_sum]
  exact Finset.sum_pos (fun i _ ↦ im_scaledResolvent_diag_pos hA hz i) Finset.univ_nonempty

open scoped Matrix.Norms.L2Operator in
/-- Upper-half-plane Stieltjes transform norm bound `‖S_n(z)‖ ≤ (Im z)⁻¹` for symmetric `A` and
`0 < Im z`. -/
theorem norm_stieltjesTransform_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {z : ℂ} (hz : 0 < z.im) :
    ‖stieltjesTransform A z‖ ≤ (z.im)⁻¹ := by
  rw [stieltjesTransform_def, scaledResolvent_def]
  have hnorm := Matrix.norm_normalized_trace_le_l2_opNorm
    (((Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal - z • 1)⁻¹)
  rw [Fintype.card_fin] at hnorm
  have hres := (isHermitian_scaledMatrix hA).l2_opNorm_inv_sub_smul_one_le hz.ne'
  rw [RCLike.im_to_complex, abs_of_pos hz] at hres
  exact hnorm.trans hres

end ResolventAndSchur

/-! ### 2. Hoffman–Wielandt Bulk Comparison between `A / √n` and `H / √n` -/

section HoffmanWielandtBulk

open scoped Matrix.Norms.Frobenius

/-- If `A : Matrix (Fin n) (Fin n) ℝ` is symmetric, its real `1 / √n`-rescaling `(√n)⁻¹ • A` is
Hermitian over `ℝ`. -/
theorem isHermitian_real_scaledMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ((Real.sqrt n)⁻¹ • A).IsHermitian := by
  ext i j
  simp [hA.apply j i]

/-- Extending scalars from `ℝ` to `ℂ` preserves the empirical spectral measure of `(√n)⁻¹ • A`. -/
theorem spectralMeasure_scaledMatrix_eq_real {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (((Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal).spectralMeasure (isHermitian_scaledMatrix hA)) =
      (((Real.sqrt n)⁻¹ • A).spectralMeasure (isHermitian_real_scaledMatrix hA)) := by
  let M : Matrix (Fin n) (Fin n) ℝ := (Real.sqrt n)⁻¹ • A
  have hM : M.IsHermitian := isHermitian_real_scaledMatrix hA
  have hMC_eq : (Real.sqrt n : ℂ)⁻¹ • A.map Complex.ofReal = M.map Complex.ofRealHom := by
    ext i j
    simp [M]
  have hMC : (M.map Complex.ofRealHom).IsHermitian := hMC_eq ▸ isHermitian_scaledMatrix hA
  have hroots : Finset.univ.val.map hMC.eigenvalues = Finset.univ.val.map hM.eigenvalues := by
    apply Multiset.map_injective Complex.ofReal_injective
    have h1 := hMC.roots_charpoly_eq_eigenvalues
    rw [RCLike.ofReal_eq_complex_ofReal, ← Multiset.map_map] at h1
    have h2 : (M.map Complex.ofRealHom).charpoly.roots =
        M.charpoly.roots.map Complex.ofRealHom := by
      rw [Matrix.charpoly_map]
      exact hM.splits_charpoly.roots_map_of_injective Complex.ofRealHom.injective
    have h3 := hM.roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h3
    rw [← h1, h2, h3]
    simp [Complex.ofRealHom]
  have hspec : (M.map Complex.ofRealHom).spectralMeasure hMC = M.spectralMeasure hM := by
    rw [Matrix.spectralMeasure_def, Matrix.spectralMeasure_def]
    exact empiricalMeasureOfFintype_eq_of_map_univ_val_eq hroots
  simpa only [hMC_eq] using hspec

/-- Hoffman–Wielandt sorted-eigenvalue comparison for `A / √n` and `H / √n = (A - P) / √n`:
for symmetric `n × n` real matrices `A` and `P`,
`∑ᵢ (λᵢ(A / √n) - λᵢ((A - P) / √n))² ≤ n⁻¹ ‖P‖_F²`. -/
theorem sum_sq_eigenvalues₀_scaled_sub_le {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hP : P.IsSymm) :
    ∑ i : Fin (Fintype.card (Fin n)),
        ((isHermitian_real_scaledMatrix hA).eigenvalues₀ i -
          (isHermitian_real_scaledMatrix (hA.sub hP)).eigenvalues₀ i) ^ 2 ≤
      (n : ℝ)⁻¹ * ‖P‖ ^ 2 := by
  have hhw := (isHermitian_real_scaledMatrix hA).sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq
    (isHermitian_real_scaledMatrix (hA.sub hP))
  have hdiff : (Real.sqrt n)⁻¹ • A - (Real.sqrt n)⁻¹ • (A - P) = (Real.sqrt n)⁻¹ • P := by
    rw [← smul_sub, sub_sub_cancel]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)),
    mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hhw
  exact hhw

/-- Lipschitz spectral-measure comparison between `A / √n` and `H / √n = (A - P) / √n`:
for any `K`-Lipschitz test function `f : ℝ → ℝ` and nonempty symmetric `A, P`,
`|∫ f dL_{A/√n} - ∫ f dL_{(A-P)/√n}| ≤ K ‖P‖_F / n`. -/
theorem abs_integral_spectralMeasure_scaled_sub_le {n : ℕ} [NeZero n]
    {A P : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hP : P.IsSymm)
    {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    |∫ x, f x ∂(((Real.sqrt n)⁻¹ • A).spectralMeasure
          (isHermitian_real_scaledMatrix hA) : Measure ℝ) -
        ∫ x, f x ∂(((Real.sqrt n)⁻¹ • (A - P)).spectralMeasure
          (isHermitian_real_scaledMatrix (hA.sub hP)) : Measure ℝ)| ≤
      (K : ℝ) * ‖P‖ / (n : ℝ) := by
  have hlip := Matrix.norm_integral_spectralMeasure_sub_integral_spectralMeasure_le
    (isHermitian_real_scaledMatrix hA) (isHermitian_real_scaledMatrix (hA.sub hP)) hf
  have hdiff : (Real.sqrt n)⁻¹ • A - (Real.sqrt n)⁻¹ • (A - P) = (Real.sqrt n)⁻¹ • P := by
    rw [← smul_sub, sub_sub_cancel]
  rw [Real.norm_eq_abs, Fintype.card_fin, hdiff, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))] at hlip
  refine hlip.trans_eq ?_
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm ((K : ℝ) * (Real.sqrt n)⁻¹) ‖P‖,
    mul_assoc ‖P‖, mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- Hoffman–Wielandt sorted-eigenvalue comparison specialized to the Multi-Scale Model matrices
`msmAdjMatrix G`, `msmNoiseMatrix ε x G`, and `msmExpectedMatrix ε x`. -/
theorem msm_sum_sq_eigenvalues₀_scaled_sub_le {n : ℕ} (ε : ℝ) (x : Fin n → ℝ)
    (G : SimpleGraph (Fin n)) :
    ∑ i : Fin (Fintype.card (Fin n)),
        ((isHermitian_real_scaledMatrix (isSymm_msmAdjMatrix G)).eigenvalues₀ i -
          (isHermitian_real_scaledMatrix (isSymm_msmNoiseMatrix ε x G)).eigenvalues₀ i) ^ 2 ≤
      (n : ℝ)⁻¹ * ‖msmExpectedMatrix ε x‖ ^ 2 := by
  have haux : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm),
      M = msmAdjMatrix G - msmExpectedMatrix ε x →
        ∑ i : Fin (Fintype.card (Fin n)),
            ((isHermitian_real_scaledMatrix (isSymm_msmAdjMatrix G)).eigenvalues₀ i -
              (isHermitian_real_scaledMatrix hM).eigenvalues₀ i) ^ 2 ≤
          (n : ℝ)⁻¹ * ‖msmExpectedMatrix ε x‖ ^ 2 := by
    rintro _ _ rfl
    exact sum_sq_eigenvalues₀_scaled_sub_le (isSymm_msmAdjMatrix G) (isSymm_msmExpectedMatrix ε x)
  exact haux (msmNoiseMatrix ε x G) (isSymm_msmNoiseMatrix ε x G) (msmNoiseMatrix_def ε x G)

/-- Lipschitz empirical spectral-measure comparison specialized to
`(Real.sqrt n)⁻¹ • msmAdjMatrix` and `(Real.sqrt n)⁻¹ • msmNoiseMatrix` in terms of the Frobenius
norm `‖msmExpectedMatrix ε x‖`. -/
theorem msm_abs_integral_spectralMeasure_scaled_sub_le {n : ℕ} [NeZero n]
    (ε : ℝ) (x : Fin n → ℝ) (G : SimpleGraph (Fin n))
    {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    |∫ u, f u ∂(((Real.sqrt n)⁻¹ • msmAdjMatrix G).spectralMeasure
          (isHermitian_real_scaledMatrix (isSymm_msmAdjMatrix G)) : Measure ℝ) -
        ∫ u, f u ∂(((Real.sqrt n)⁻¹ • msmNoiseMatrix ε x G).spectralMeasure
          (isHermitian_real_scaledMatrix (isSymm_msmNoiseMatrix ε x G)) : Measure ℝ)| ≤
      (K : ℝ) * ‖msmExpectedMatrix ε x‖ / (n : ℝ) := by
  have haux : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm),
      M = msmAdjMatrix G - msmExpectedMatrix ε x →
        |∫ u, f u ∂(((Real.sqrt n)⁻¹ • msmAdjMatrix G).spectralMeasure
              (isHermitian_real_scaledMatrix (isSymm_msmAdjMatrix G)) : Measure ℝ) -
            ∫ u, f u ∂(((Real.sqrt n)⁻¹ • M).spectralMeasure
              (isHermitian_real_scaledMatrix hM) : Measure ℝ)| ≤
          (K : ℝ) * ‖msmExpectedMatrix ε x‖ / (n : ℝ) := by
    rintro _ _ rfl
    exact abs_integral_spectralMeasure_scaled_sub_le
      (isSymm_msmAdjMatrix G) (isSymm_msmExpectedMatrix ε x) hf
  exact haux (msmNoiseMatrix ε x G) (isSymm_msmNoiseMatrix ε x G) (msmNoiseMatrix_def ε x G)

end HoffmanWielandtBulk

/-! ### 3. Finite-`n` Self-Consistent Cavity Equation and Banach Fixed-Point Theorem -/

section CavityEquationFinite

/-- Finite-`n` self-consistent cavity integral operator for the conditional Green's function
`g_n(x; z)` against the `Pareto(1, α)` weight density on `(1, ∞)` with MSM link kernel
`msmLinkProb (msmScale α n) x y`. -/
def cavityOpFinite (α : ℝ) (n : ℕ) (z : ℂ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (-z - ∫ y in Set.Ioi (1 : ℝ),
    ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g y *
      ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ))⁻¹

/-- Definitional formula for `cavityOpFinite`. -/
theorem cavityOpFinite_def (α : ℝ) (n : ℕ) (z : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    cavityOpFinite α n z g x =
      (-z - ∫ y in Set.Ioi (1 : ℝ),
        ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g y *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ))⁻¹ := by
  rfl

/-- Explicit exponential kernel formula for `cavityOpFinite` in terms of
`(n : ℝ) ^ (-(1 / α))`. -/
theorem cavityOpFinite_eq_exp (α : ℝ) (n : ℕ) (z : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    cavityOpFinite α n z g x =
      (-z - ∫ y in Set.Ioi (1 : ℝ),
        ((1 - Real.exp (-((n : ℝ) ^ (-(1 / α)) * x * y)) : ℝ) : ℂ) * g y *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ))⁻¹ := by
  simp only [cavityOpFinite_def, msmLinkProb_apply, msmScale_def]

@[simp]
theorem cavityOpFinite_zero_right (α : ℝ) (n : ℕ) (z : ℂ) (g : ℝ → ℂ) :
    cavityOpFinite α n z g 0 = -z⁻¹ := by
  simp [cavityOpFinite_def]

/-- Average finite-`n` bulk Stieltjes transform `g_H(z) = ∫_{1}^{∞} g(x) ρ_α(x) dx`. -/
def avgCavityStieltjesFinite (α : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), g x * ((ProbabilityTheory.paretoPDFReal 1 α x : ℝ) : ℂ)

/-- Definitional formula for `avgCavityStieltjesFinite`. -/
theorem avgCavityStieltjesFinite_def (α : ℝ) (g : ℝ → ℂ) :
    avgCavityStieltjesFinite α g =
      ∫ x in Set.Ioi (1 : ℝ), g x * ((ProbabilityTheory.paretoPDFReal 1 α x : ℝ) : ℂ) := by
  rfl

/-- For `0 < α`, `paretoPDFReal 1 α` is integrable on `(1, ∞)`. -/
theorem integrableOn_paretoPDFReal_Ioi {α : ℝ} (hα : 0 < α) :
    IntegrableOn (ProbabilityTheory.paretoPDFReal 1 α) (Set.Ioi (1 : ℝ)) := by
  have hl := ProbabilityTheory.lintegral_paretoPDF_eq_one zero_lt_one hα
  have hint : Integrable (ProbabilityTheory.paretoPDFReal 1 α) volume :=
    ⟨(ProbabilityTheory.measurable_paretoPDFReal 1 α).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y ↦
        ProbabilityTheory.paretoPDFReal_nonneg zero_le_one hα.le y)).mpr
          (by simpa only [ProbabilityTheory.paretoPDF] using hl.trans_lt ENNReal.one_lt_top)⟩
  exact hint.integrableOn

/-- For `0 < α`, `∫_{1}^{∞} paretoPDFReal 1 α y dy = 1`. -/
theorem integral_paretoPDFReal_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ y in Set.Ioi (1 : ℝ), ProbabilityTheory.paretoPDFReal 1 α y = 1 := by
  have hcongr : ∫ y in Set.Ioi (1 : ℝ), ProbabilityTheory.paretoPDFReal 1 α y =
      ∫ y in Set.Ioi (1 : ℝ), α * y ^ (-(α + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
    simp [ProbabilityTheory.paretoPDFReal, hy.le]
  rw [hcongr, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
  have hexp : -(α + 1) + 1 = -α := by ring
  rw [hexp, Real.one_rpow]
  field_simp [hα.ne']

/-- Upper-half-plane Herglotz inversion bounds: if `0 < Im z` and `Im w ≤ -Im z`, then `w ≠ 0`,
`Im z ≤ ‖w‖`, `0 < Im (w⁻¹)`, and `‖w⁻¹‖ ≤ (Im z)⁻¹`. -/
theorem inv_herglotz_of_im_le_neg {z w : ℂ} (hz : 0 < z.im) (hw : w.im ≤ -z.im) :
    w ≠ 0 ∧ z.im ≤ ‖w‖ ∧ 0 < (w⁻¹).im ∧ ‖w⁻¹‖ ≤ (z.im)⁻¹ := by
  have hw_im_neg : w.im < 0 := by linarith
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_im_neg
  have hnorm : z.im ≤ ‖w‖ := by
    calc z.im ≤ -w.im := by linarith
      _ ≤ |w.im| := neg_le_abs w.im
      _ ≤ ‖w‖ := Complex.abs_im_le_norm w
  have him_pos : 0 < (w⁻¹).im := by
    rw [Complex.inv_im]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hw_ne)
  have hnorm_inv : ‖w⁻¹‖ ≤ (z.im)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hz hnorm
  exact ⟨hw_ne, hnorm, him_pos, hnorm_inv⟩

/-- Lipschitz inversion bound on `{w : ℂ | Im w ≤ -Im z}` for `0 < Im z`:
`‖w₁⁻¹ - w₂⁻¹‖ ≤ (Im z)⁻² * ‖w₁ - w₂‖`. -/
theorem norm_inv_sub_inv_le_of_im_le_neg {z w₁ w₂ : ℂ} (hz : 0 < z.im)
    (hw₁ : w₁.im ≤ -z.im) (hw₂ : w₂.im ≤ -z.im) :
    ‖w₁⁻¹ - w₂⁻¹‖ ≤ (z.im)⁻¹ ^ 2 * ‖w₁ - w₂‖ := by
  obtain ⟨hne₁, _, -, hinv₁⟩ := inv_herglotz_of_im_le_neg hz hw₁
  obtain ⟨hne₂, _, -, hinv₂⟩ := inv_herglotz_of_im_le_neg hz hw₂
  rw [inv_sub_inv' hne₁ hne₂, norm_mul, norm_mul, norm_sub_rev]
  calc ‖w₁⁻¹‖ * ‖w₁ - w₂‖ * ‖w₂⁻¹‖
      = (‖w₁⁻¹‖ * ‖w₂⁻¹‖) * ‖w₁ - w₂‖ := by ring
    _ ≤ ((z.im)⁻¹ * (z.im)⁻¹) * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hinv₁ hinv₂ (norm_nonneg _) (by positivity))
          (norm_nonneg _)
    _ = (z.im)⁻¹ ^ 2 * ‖w₁ - w₂‖ := by ring

private lemma msmLinkProb_scale_bounds {α x y : ℝ} (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ msmLinkProb (msmScale α n) x y ∧ msmLinkProb (msmScale α n) x y ≤ 1 :=
  ⟨msmLinkProb_nonneg (mul_nonneg (mul_nonneg (msmScale_nonneg α n) hx) hy),
    (msmLinkProb_lt_one (msmScale α n) x y).le⟩

private lemma measurable_msmLinkProb_right (ε x : ℝ) :
    Measurable (fun y : ℝ ↦ msmLinkProb ε x y) := by
  have heq : (fun y : ℝ ↦ msmLinkProb ε x y) = fun y : ℝ ↦ 1 - Real.exp (-(ε * x * y)) :=
    funext fun y ↦ msmLinkProb_apply ε x y
  rw [heq]
  exact measurable_const.sub (((measurable_const.mul measurable_id).neg).exp)

private lemma continuous_msmLinkProb_left (ε y : ℝ) :
    Continuous (fun x : ℝ ↦ msmLinkProb ε x y) := by
  have heq : (fun x : ℝ ↦ msmLinkProb ε x y) = fun x : ℝ ↦ 1 - Real.exp (-(ε * x * y)) :=
    funext fun x ↦ msmLinkProb_apply ε x y
  rw [heq]
  fun_prop

/-- Integrability of the integrand in `cavityOpFinite` on `(1, ∞)` for measurable bounded `g`. -/
theorem integrableOn_cavityOpFinite_integrand {α x : ℝ} (hα : 0 < α) (n : ℕ) (hx : 0 ≤ x)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g y‖ ≤ C) :
    IntegrableOn (fun y : ℝ ↦
        ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g y *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ))
      (Set.Ioi (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hmeas : Measurable (fun y : ℝ ↦
      ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g y *
        ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)) :=
    ((Complex.measurable_ofReal.comp (measurable_msmLinkProb_right (msmScale α n) x)).mul hg).mul
      (Complex.measurable_ofReal.comp (ProbabilityTheory.measurable_paretoPDFReal 1 α))
  refine ((integrableOn_paretoPDFReal_Ioi hα).const_mul (max C 0)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
  have hy0 : 0 ≤ y := zero_le_one.trans hy.le
  obtain ⟨hk0, hk1⟩ := msmLinkProb_scale_bounds (α := α) n hx hy0
  have hpdf0 := ProbabilityTheory.paretoPDFReal_nonneg zero_le_one hα.le y
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0,
    Complex.norm_real, Real.norm_of_nonneg hpdf0]
  calc msmLinkProb (msmScale α n) x y * ‖g y‖ * ProbabilityTheory.paretoPDFReal 1 α y
      ≤ 1 * max C 0 * ProbabilityTheory.paretoPDFReal 1 α y := by
        gcongr
        exact (hC y hy).trans (le_max_left C 0)
    _ = max C 0 * ProbabilityTheory.paretoPDFReal 1 α y := by ring

private lemma im_cavityOpFinite_integral_nonneg {α x : ℝ} (hα : 0 < α) (n : ℕ) (hx : 0 ≤ x)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g y).im) :
    0 ≤ (∫ y in Set.Ioi (1 : ℝ),
        ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g y *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)).im := by
  have hint := integrableOn_cavityOpFinite_integrand hα n hx hg hg_bdd
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  refine setIntegral_nonneg measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
  have hy0 : 0 ≤ y := zero_le_one.trans hy.le
  obtain ⟨hk0, _⟩ := msmLinkProb_scale_bounds (α := α) n hx hy0
  have hpdf0 := ProbabilityTheory.paretoPDFReal_nonneg zero_le_one hα.le y
  simp only [Complex.imCLM_apply, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_zero]
  rw [zero_add]
  exact mul_nonneg (mul_nonneg hk0 (hg_im y hy)) hpdf0

/-- The denominator of `cavityOpFinite α n z g x` has imaginary part at most `-Im z`, hence is
nonzero and has norm at least `Im z` whenever `0 < Im z`. -/
theorem cavityOpFinite_denom_bounds {α x : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : 0 < z.im)
    (hx : 0 ≤ x) {g : ℝ → ℂ} (hg : Measurable g)
    (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g y).im) :
    (-z - ∫ y in Set.Ioi (1 : ℝ),
        ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g y *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)).im ≤ -z.im ∧
      (-z - ∫ y in Set.Ioi (1 : ℝ),
        ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g y *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)) ≠ 0 ∧
      z.im ≤ ‖-z - ∫ y in Set.Ioi (1 : ℝ),
        ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g y *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)‖ := by
  have him0 := im_cavityOpFinite_integral_nonneg hα n hx hg hg_bdd hg_im
  have him_le : (-z - ∫ y in Set.Ioi (1 : ℝ),
      ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g y *
        ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)).im ≤ -z.im := by
    simp only [sub_im, neg_im]
    linarith
  obtain ⟨hne, hnorm, -, -⟩ := inv_herglotz_of_im_le_neg hz him_le
  exact ⟨him_le, hne, hnorm⟩

/-- Herglotz preservation for `cavityOpFinite` (imaginary part): if `0 < Im z`, `0 < α`,
`0 ≤ x`, and `g` is bounded measurable on `(1, ∞)` with `Im (g y) ≥ 0`, then
`0 < Im (cavityOpFinite α n z g x)`. -/
theorem im_cavityOpFinite_pos {α x : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : 0 < z.im) (hx : 0 ≤ x)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g y).im) :
    0 < (cavityOpFinite α n z g x).im := by
  rw [cavityOpFinite_def]
  exact (inv_herglotz_of_im_le_neg hz
    (cavityOpFinite_denom_bounds hα n hz hx hg hg_bdd hg_im).1).2.2.1

/-- Herglotz preservation for `cavityOpFinite` (norm bound): under the same hypotheses,
`‖cavityOpFinite α n z g x‖ ≤ (Im z)⁻¹`. -/
theorem norm_cavityOpFinite_le {α x : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : 0 < z.im) (hx : 0 ≤ x)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g y).im) :
    ‖cavityOpFinite α n z g x‖ ≤ (z.im)⁻¹ := by
  rw [cavityOpFinite_def]
  exact (inv_herglotz_of_im_le_neg hz
    (cavityOpFinite_denom_bounds hα n hz hx hg hg_bdd hg_im).1).2.2.2

/-- Averaging a bounded measurable strictly Herglotz profile `g` against `paretoPDFReal 1 α`
preserves strict positivity of the imaginary part and any uniform norm bound `M ≥ 0`. -/
theorem avgCavityStieltjesFinite_herglotz {α M : ℝ} (hα : 0 < α)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∀ x ∈ Set.Ioi (1 : ℝ), ‖g x‖ ≤ M)
    (hg_im : ∀ x ∈ Set.Ioi (1 : ℝ), 0 < (g x).im) :
    0 < (avgCavityStieltjesFinite α g).im ∧ ‖avgCavityStieltjesFinite α g‖ ≤ M := by
  have hmeas : Measurable (fun x : ℝ ↦ g x * ((ProbabilityTheory.paretoPDFReal 1 α x : ℝ) : ℂ)) :=
    hg.mul (Complex.measurable_ofReal.comp (ProbabilityTheory.measurable_paretoPDFReal 1 α))
  have hint : IntegrableOn (fun x : ℝ ↦ g x * ((ProbabilityTheory.paretoPDFReal 1 α x : ℝ) : ℂ))
      (Set.Ioi (1 : ℝ)) := by
    refine ((integrableOn_paretoPDFReal_Ioi hα).const_mul M).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (ProbabilityTheory.paretoPDFReal_nonneg zero_le_one hα.le x)]
    exact mul_le_mul_of_nonneg_right (hg_bdd x hx)
      (ProbabilityTheory.paretoPDFReal_nonneg zero_le_one hα.le x)
  constructor
  · rw [avgCavityStieltjesFinite_def, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hint]
    have hpos : ∀ x ∈ Set.Ioi (1 : ℝ),
        0 < ((g x * ((ProbabilityTheory.paretoPDFReal 1 α x : ℝ) : ℂ))).im := fun x hx ↦ by
      simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
      exact mul_pos (hg_im x hx) (ProbabilityTheory.paretoPDFReal_pos zero_lt_one hα hx.le)
    have hvol : 0 < volume (Set.Ioi (1 : ℝ)) := by
      have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi (1 : ℝ) := Set.Ioo_subset_Ioi_self
      exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono hsub)
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hpos x hx).le)
      (Complex.imCLM.integrable_comp hint)).mpr
        (lt_of_lt_of_le hvol (measure_mono fun x (hx : 1 < x) ↦ ⟨(hpos x hx).ne', hx⟩))
  · rw [avgCavityStieltjesFinite_def]
    calc ‖∫ x in Set.Ioi (1 : ℝ), g x * ((ProbabilityTheory.paretoPDFReal 1 α x : ℝ) : ℂ)‖
        ≤ ∫ x in Set.Ioi (1 : ℝ), ‖g x * ((ProbabilityTheory.paretoPDFReal 1 α x : ℝ) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (1 : ℝ), M * ProbabilityTheory.paretoPDFReal 1 α x := by
          refine setIntegral_mono_on hint.norm
            ((integrableOn_paretoPDFReal_Ioi hα).const_mul M) measurableSet_Ioi fun x hx ↦ ?_
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (ProbabilityTheory.paretoPDFReal_nonneg zero_le_one hα.le x)]
          exact mul_le_mul_of_nonneg_right (hg_bdd x hx)
            (ProbabilityTheory.paretoPDFReal_nonneg zero_le_one hα.le x)
      _ = M := by rw [integral_const_mul, integral_paretoPDFReal_Ioi hα, mul_one]

/-- Pointwise Lipschitz bound for `cavityOpFinite` on `[0, ∞)`:
`‖cavityOpFinite α n z g₁ x - cavityOpFinite α n z g₂ x‖ ≤ (Im z)⁻² * δ` whenever
`‖g₁ y - g₂ y‖ ≤ δ` on `(1, ∞)`. -/
theorem norm_cavityOpFinite_sub_le {α x δ : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : 0 < z.im)
    (hx : 0 ≤ x) {g₁ g₂ : ℝ → ℂ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hg₁_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g₁ y‖ ≤ C)
    (hg₂_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g₂ y‖ ≤ C)
    (hg₁_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g₁ y).im)
    (hg₂_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g₂ y).im)
    (hdiff : ∀ y ∈ Set.Ioi (1 : ℝ), ‖g₁ y - g₂ y‖ ≤ δ) :
    ‖cavityOpFinite α n z g₁ x - cavityOpFinite α n z g₂ x‖ ≤ (z.im)⁻¹ ^ 2 * δ := by
  have hb₁ := cavityOpFinite_denom_bounds hα n hz hx hg₁ hg₁_bdd hg₁_im
  have hb₂ := cavityOpFinite_denom_bounds hα n hz hx hg₂ hg₂_bdd hg₂_im
  have hint₁ := integrableOn_cavityOpFinite_integrand hα n hx hg₁ hg₁_bdd
  have hint₂ := integrableOn_cavityOpFinite_integrand hα n hx hg₂ hg₂_bdd
  rw [cavityOpFinite_def, cavityOpFinite_def]
  refine (norm_inv_sub_inv_le_of_im_le_neg hz hb₁.1 hb₂.1).trans ?_
  have hsub_eq : (-z - ∫ y in Set.Ioi (1 : ℝ),
        ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g₁ y *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)) -
      (-z - ∫ y in Set.Ioi (1 : ℝ),
        ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g₂ y *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)) =
      -(∫ y in Set.Ioi (1 : ℝ),
        ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * (g₁ y - g₂ y) *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)) := by
    rw [sub_sub_sub_cancel_left, ← neg_sub, ← integral_sub hint₁ hint₂]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
  rw [hsub_eq, norm_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ y in Set.Ioi (1 : ℝ),
        ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * (g₁ y - g₂ y) *
          ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)‖
      ≤ ∫ y in Set.Ioi (1 : ℝ),
          ‖((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * (g₁ y - g₂ y) *
            ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Set.Ioi (1 : ℝ), δ * ProbabilityTheory.paretoPDFReal 1 α y := by
        refine setIntegral_mono_on (hint₁.sub hint₂ |>.congr_fun (fun y _ ↦ by simp; ring)
          measurableSet_Ioi).norm ((integrableOn_paretoPDFReal_Ioi hα).const_mul δ)
          measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
        obtain ⟨hk0, hk1⟩ := msmLinkProb_scale_bounds (α := α) n hx (zero_le_one.trans hy.le)
        have hpdf0 := ProbabilityTheory.paretoPDFReal_nonneg zero_le_one hα.le y
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0,
          Complex.norm_real, Real.norm_of_nonneg hpdf0]
        calc msmLinkProb (msmScale α n) x y * ‖g₁ y - g₂ y‖ *
                ProbabilityTheory.paretoPDFReal 1 α y
            ≤ 1 * δ * ProbabilityTheory.paretoPDFReal 1 α y := by
              gcongr
              exact hdiff y hy
          _ = δ * ProbabilityTheory.paretoPDFReal 1 α y := by ring
    _ = δ := by rw [integral_const_mul, integral_paretoPDFReal_Ioi hα, mul_one]

/-- Continuity of `x ↦ cavityOpFinite α n z g x` on `[0, ∞)` for any bounded measurable Herglotz
profile `g`. -/
theorem continuousOn_cavityOpFinite {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : 0 < z.im)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g y).im) :
    ContinuousOn (cavityOpFinite α n z g) (Set.Ici (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := hg_bdd
  let F : ℝ → ℝ → ℂ := fun x y ↦
    ((msmLinkProb (msmScale α n) x y : ℝ) : ℂ) * g y *
      ((ProbabilityTheory.paretoPDFReal 1 α y : ℝ) : ℂ)
  have hint_cont : ContinuousOn (fun x ↦ ∫ y in Set.Ioi (1 : ℝ), F x y) (Set.Ici (0 : ℝ)) := by
    refine continuousOn_of_dominated
      (bound := fun y ↦ max C 0 * ProbabilityTheory.paretoPDFReal 1 α y) ?_ ?_
      ((integrableOn_paretoPDFReal_Ioi hα).const_mul (max C 0)) ?_
    · intro x hx
      exact (integrableOn_cavityOpFinite_integrand hα n hx hg ⟨C, hC⟩).aestronglyMeasurable
    · intro x (hx : 0 ≤ x)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      obtain ⟨hk0, hk1⟩ := msmLinkProb_scale_bounds (α := α) n hx (zero_le_one.trans hy.le)
      have hpdf0 := ProbabilityTheory.paretoPDFReal_nonneg zero_le_one hα.le y
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0,
        Complex.norm_real, Real.norm_of_nonneg hpdf0]
      calc msmLinkProb (msmScale α n) x y * ‖g y‖ * ProbabilityTheory.paretoPDFReal 1 α y
          ≤ 1 * max C 0 * ProbabilityTheory.paretoPDFReal 1 α y := by
            gcongr
            exact (hC y hy).trans (le_max_left C 0)
        _ = max C 0 * ProbabilityTheory.paretoPDFReal 1 α y := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      dsimp only [F]
      exact (((Complex.continuous_ofReal.comp
        (continuous_msmLinkProb_left (msmScale α n) y)).mul continuous_const).mul
          continuous_const).continuousOn
  have hdenom_cont : ContinuousOn (fun x ↦ -z - ∫ y in Set.Ioi (1 : ℝ), F x y)
      (Set.Ici (0 : ℝ)) := continuousOn_const.sub hint_cont
  exact hdenom_cont.inv₀ fun x hx ↦
    (cavityOpFinite_denom_bounds hα n hz hx hg ⟨C, hC⟩ hg_im).2.1

/-- Canonical extension of `g : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℂ` to `ℝ → ℂ` via
`y ↦ g ⟨max y 0, _⟩`, agreeing with `g` on `[0, ∞)`. -/
def extendNonneg (g : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℂ) (y : ℝ) : ℂ :=
  g ⟨max y 0, le_max_right y 0⟩

/-- Definitional formula for `extendNonneg`. -/
theorem extendNonneg_def (g : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℂ) (y : ℝ) :
    extendNonneg g y = g ⟨max y 0, le_max_right y 0⟩ := by
  rfl

@[simp]
theorem extendNonneg_of_nonneg (g : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℂ)
    {y : ℝ} (hy : 0 ≤ y) :
    extendNonneg g y = g ⟨y, hy⟩ := by
  simp [extendNonneg_def, max_eq_left hy]

private lemma continuous_extendNonneg (g : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℂ) :
    Continuous (extendNonneg g) :=
  g.continuous.comp ((continuous_id.max continuous_const).subtype_mk fun y ↦ le_max_right y 0)

/-- Complete metric space of bounded continuous Herglotz profiles `[0, ∞) → {w : ℂ | 0 ≤ w.im}`
equipped with the uniform metric from `BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℂ`. -/
abbrev HerglotzBCF : Type :=
  {g : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℂ // ∀ x, 0 ≤ (g x).im}

scoped instance instNonemptyHerglotzBCF : Nonempty HerglotzBCF :=
  ⟨⟨0, fun _ ↦ by simp⟩⟩

scoped instance instCompleteSpaceHerglotzBCF : CompleteSpace HerglotzBCF := by
  have hclosed : IsClosed {g : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℂ |
      ∀ x, 0 ≤ (g x).im} := by
    have heq : {g : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℂ | ∀ x, 0 ≤ (g x).im} =
        ⋂ x : Set.Ici (0 : ℝ), {g | 0 ≤ (g x).im} := by
      ext g; simp
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_le continuous_const
      (Complex.continuous_im.comp (continuous_eval_const x))
  exact hclosed.completeSpace_coe

private def mkHerglotzBCF {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : 0 < z.im) {g : ℝ → ℂ}
    (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g y).im) : HerglotzBCF :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Set.Ici (0 : ℝ) ↦ cavityOpFinite α n z g x.1)
    ((continuousOn_cavityOpFinite hα n hz hg hg_bdd hg_im).comp_continuous
      continuous_subtype_val fun x ↦ x.2)
    (z.im)⁻¹
    (fun x ↦ norm_cavityOpFinite_le hα n hz x.2 hg hg_bdd hg_im),
    fun x ↦ (im_cavityOpFinite_pos hα n hz x.2 hg hg_bdd hg_im).le⟩

/-- Self-map on `HerglotzBCF` induced by the finite-`n` cavity operator `cavityOpFinite α n z`
for `0 < α` and `0 < Im z`. -/
def cavityMapFinite {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : 0 < z.im) (g : HerglotzBCF) :
    HerglotzBCF :=
  mkHerglotzBCF hα n hz (continuous_extendNonneg g.1).measurable
    ⟨‖g.1‖, fun y _ ↦ by simpa only [extendNonneg_def] using g.1.norm_coe_le_norm _⟩
    (fun y _ ↦ g.2 _)

@[simp]
theorem cavityMapFinite_apply {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : 0 < z.im)
    (g : HerglotzBCF) (x : Set.Ici (0 : ℝ)) :
    (cavityMapFinite hα n hz g).1 x = cavityOpFinite α n z (extendNonneg g.1) x.1 := by
  rfl

/-- For any `0 < α` and `0 < Im z`, `cavityMapFinite hα n hz` is `(Im z)⁻²`-Lipschitz on
`HerglotzBCF`. -/
theorem lipschitzWith_cavityMapFinite {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    LipschitzWith ⟨(z.im)⁻¹ ^ 2, by positivity⟩ (cavityMapFinite hα n hz) := by
  refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
  change dist (cavityMapFinite hα n hz g₁).1 (cavityMapFinite hα n hz g₂).1 ≤
    (z.im)⁻¹ ^ 2 * dist g₁.1 g₂.1
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun x ↦ ?_
  rw [dist_eq_norm, cavityMapFinite_apply, cavityMapFinite_apply]
  exact norm_cavityOpFinite_sub_le hα n hz x.2
    (continuous_extendNonneg g₁.1).measurable (continuous_extendNonneg g₂.1).measurable
    ⟨‖g₁.1‖, fun y _ ↦ g₁.1.norm_coe_le_norm _⟩ ⟨‖g₂.1‖, fun y _ ↦ g₂.1.norm_coe_le_norm _⟩
    (fun y _ ↦ g₁.2 _) (fun y _ ↦ g₂.2 _) fun y _ ↦ by
      simpa only [extendNonneg_def, ← dist_eq_norm] using
        BoundedContinuousFunction.dist_coe_le_dist _

/-- Strict contraction of the finite-`n` cavity operator: whenever `0 < α` and `1 < Im z`,
`cavityMapFinite hα n hz` is a strict Banach contraction on `HerglotzBCF` with constant
`(Im z)⁻² < 1`. -/
theorem contractingWith_cavityMapFinite {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz1 : 1 < z.im) :
    ContractingWith ⟨(z.im)⁻¹ ^ 2, by positivity⟩
      (cavityMapFinite hα n (zero_lt_one.trans hz1)) := by
  refine ⟨?_, lipschitzWith_cavityMapFinite hα n (zero_lt_one.trans hz1)⟩
  change (z.im)⁻¹ ^ 2 < 1
  nlinarith [inv_lt_one_of_one_lt₀ hz1, inv_pos.mpr (zero_lt_one.trans hz1)]

/-- Banach fixed-point existence and uniqueness on `BoundedContinuousFunction (Set.Ici 0) ℂ`:
for every `0 < α`, `n : ℕ`, and `z : ℂ` with `1 < Im z`, there exists a unique bounded continuous
function `g : [0, ∞) →ᵇ ℂ` with `∀ x, 0 ≤ Im (g x)` solving
`g x = cavityOpFinite α n z (extendNonneg g) x.1` for all `x ∈ [0, ∞)`; furthermore,
`0 < Im (g x)` and `‖g‖ ≤ (Im z)⁻¹`. -/
theorem existsUnique_herglotz_fixedPoint_cavityOpFinite {α : ℝ} (hα : 0 < α) (n : ℕ)
    {z : ℂ} (hz1 : 1 < z.im) :
    (∃! g : HerglotzBCF, IsFixedPt (cavityMapFinite hα n (zero_lt_one.trans hz1)) g) ∧
      ∃ g : BoundedContinuousFunction (Set.Ici (0 : ℝ)) ℂ,
        (∀ x, 0 < (g x).im) ∧ ‖g‖ ≤ (z.im)⁻¹ ∧
          ∀ x : Set.Ici (0 : ℝ), g x = cavityOpFinite α n z (extendNonneg g) x.1 := by
  have hz0 : 0 < z.im := zero_lt_one.trans hz1
  have hcontr := contractingWith_cavityMapFinite hα n hz1
  let gStar : HerglotzBCF := hcontr.fixedPoint (cavityMapFinite hα n hz0)
  have hfix : cavityMapFinite hα n hz0 gStar = gStar := hcontr.fixedPoint_isFixedPt
  have hmeas := (continuous_extendNonneg gStar.1).measurable
  have hbdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖extendNonneg gStar.1 y‖ ≤ C :=
    ⟨‖gStar.1‖, fun y _ ↦ gStar.1.norm_coe_le_norm _⟩
  have heq : ∀ x : Set.Ici (0 : ℝ), gStar.1 x = cavityOpFinite α n z (extendNonneg gStar.1) x.1 :=
    fun x ↦ (congrArg (fun h : HerglotzBCF ↦ h.1 x) hfix).symm
  refine ⟨⟨gStar, hfix, fun g hg ↦ hcontr.fixedPoint_unique hg⟩, gStar.1, ?_, ?_, heq⟩
  · intro x
    rw [heq x]
    exact im_cavityOpFinite_pos hα n hz0 x.2 hmeas hbdd (fun y _ ↦ gStar.2 _)
  · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    rw [heq x]
    exact norm_cavityOpFinite_le hα n hz0 x.2 hmeas hbdd (fun y _ ↦ gStar.2 _)

/-- Existence of a global continuous Herglotz solution `g : ℝ → ℂ` to the finite-`n` cavity
equation for every `0 < α`, `n : ℕ`, and `z : ℂ` with `1 < Im z`. -/
theorem exists_fixedPoint_cavityOpFinite {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz1 : 1 < z.im) :
    ∃ g : ℝ → ℂ, Continuous g ∧ (∀ x, 0 < (g x).im) ∧ (∀ x, ‖g x‖ ≤ (z.im)⁻¹) ∧
      ∀ x, 0 ≤ x → g x = cavityOpFinite α n z g x := by
  obtain ⟨_, g₀, him, hnorm, hfp⟩ := existsUnique_herglotz_fixedPoint_cavityOpFinite hα n hz1
  refine ⟨extendNonneg g₀, continuous_extendNonneg g₀,
    fun x ↦ him ⟨max x 0, le_max_right x 0⟩,
    fun x ↦ (g₀.norm_coe_le_norm ⟨max x 0, le_max_right x 0⟩).trans hnorm,
    fun x hx ↦ (extendNonneg_of_nonneg g₀ hx).trans (hfp ⟨x, hx⟩)⟩

private lemma isFixedPt_mkHerglotzBCF {α : ℝ} (hα : 0 < α) (n : ℕ) {z : ℂ} (hz0 : 0 < z.im)
    {g : ℝ → ℂ} (hg : Measurable g) (hg_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g y‖ ≤ C)
    (hg_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g y).im)
    (hfp : ∀ x, 0 ≤ x → g x = cavityOpFinite α n z g x) :
    IsFixedPt (cavityMapFinite hα n hz0) (mkHerglotzBCF hα n hz0 hg hg_bdd hg_im) := by
  ext x
  rw [cavityMapFinite_apply]
  change cavityOpFinite α n z (extendNonneg (mkHerglotzBCF hα n hz0 hg hg_bdd hg_im).1) x.1 =
    cavityOpFinite α n z g x.1
  rw [cavityOpFinite_def, cavityOpFinite_def]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
  have hy0 : 0 ≤ y := zero_le_one.trans hy.le
  have hGy : extendNonneg (mkHerglotzBCF hα n hz0 hg hg_bdd hg_im).1 y = g y := by
    rw [extendNonneg_of_nonneg _ hy0]
    exact (hfp y hy0).symm
  rw [hGy]

/-- Uniqueness on `[0, ∞)` of bounded measurable Herglotz solutions to the finite-`n` cavity
equation: for `0 < α` and `1 < Im z`, any two measurable functions `g₁, g₂ : ℝ → ℂ` that are
bounded and Herglotz on `(1, ∞)` and satisfy `gᵢ x = cavityOpFinite α n z gᵢ x` for all `x ≥ 0`
agree on `[0, ∞)`. -/
theorem fixedPoint_cavityOpFinite_unique_on_Ici {α : ℝ} (hα : 0 < α) (n : ℕ)
    {z : ℂ} (hz1 : 1 < z.im) {g₁ g₂ : ℝ → ℂ}
    (hg₁ : Measurable g₁) (hg₁_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g₁ y‖ ≤ C)
    (hg₁_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g₁ y).im)
    (hfp₁ : ∀ x, 0 ≤ x → g₁ x = cavityOpFinite α n z g₁ x)
    (hg₂ : Measurable g₂) (hg₂_bdd : ∃ C, ∀ y ∈ Set.Ioi (1 : ℝ), ‖g₂ y‖ ≤ C)
    (hg₂_im : ∀ y ∈ Set.Ioi (1 : ℝ), 0 ≤ (g₂ y).im)
    (hfp₂ : ∀ x, 0 ≤ x → g₂ x = cavityOpFinite α n z g₂ x) :
    ∀ x, 0 ≤ x → g₁ x = g₂ x := by
  have hz0 : 0 < z.im := zero_lt_one.trans hz1
  have hGeq : mkHerglotzBCF hα n hz0 hg₁ hg₁_bdd hg₁_im =
      mkHerglotzBCF hα n hz0 hg₂ hg₂_bdd hg₂_im :=
    (contractingWith_cavityMapFinite hα n hz1).fixedPoint_unique'
      (isFixedPt_mkHerglotzBCF hα n hz0 hg₁ hg₁_bdd hg₁_im hfp₁)
      (isFixedPt_mkHerglotzBCF hα n hz0 hg₂ hg₂_bdd hg₂_im hfp₂)
  intro x hx
  exact (hfp₁ x hx).trans ((congrArg (fun H : HerglotzBCF ↦ H.1 ⟨x, hx⟩) hGeq).trans
    (hfp₂ x hx).symm)

end CavityEquationFinite

end Papers.arxiv_2509_12407

end
