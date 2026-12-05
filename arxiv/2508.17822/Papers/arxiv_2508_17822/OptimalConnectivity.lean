module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17822.Defs
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Optimal SBM Connectivity and Imperfect-Label BRIDGE Bounds

Formalization of `theorem:optimal_connectivity` (`main.tex:713–723`, proof `L2057–2113`) and its
imperfect-label BRIDGE specialization `eq:imperfect_labels_sbm_homophily` (`main.tex:937–945`)
from Rubin, Loomba, and Jones (`arXiv:2508.17822v1`), including repaired conditions (`1 ≤ ℓ`,
`∀ u, 0 < π u`, `∀ u, 0 < d u`, and the full orbit-weight characterization).

## Main declarations

- `perronVec`, `normalizedBlockMatrix_mulVec_perronVec`,
  `abs_dotProduct_mulVec_normalizedBlockMatrix_le`, `eigenvalues_normalizedBlockMatrix_mem_Icc`,
  `posSemidef_one_sub_pow_normalizedBlockMatrix`: Perron eigenvector, Rayleigh `[-1, 1]`
  enclosure, and `1 - Bhat ^ ℓ ≥ 0`.
- `trace_transpose_mul_pow_normalizedBlockMatrix_le`,
  `trace_transpose_mul_pow_normalizedBlockMatrix_eq_iff`: trace bound and full-rank equality.
- `normalizedBlockMatrix_pow_eq_one_iff_of_odd`, `normalizedBlockMatrix_pow_eq_one_iff_of_even`:
  `Bhat ^ ℓ = 1` classification for `1 ≤ ℓ`.
- `optimal_blockMatrix_iff_orbit_weights`, `optimal_connectivity_iff_orbit_weights`,
  `optimalBlockMatrix`, `normalizedBlockMatrix_optimalBlockMatrix`,
  `sbmMeanDegree_optimalBlockMatrix`, `optimal_connectivity_nonunique_fin_two`,
  `optimal_connectivity_zero_pow_counterexample`: orbit-weight reconstruction and witnesses.
- `imperfect_labels_sbm_homophily_le`, `imperfect_labels_sbm_homophily_optimalBlockMatrix`,
  `imperfect_labels_confusionMatrix_le`, `perfect_labels_sbm_homophily_le`: BRIDGE and
  perfect-label (`C_hat = Π¹/²`) specializations.

## Source correspondence

`main.tex`: `theorem:optimal_connectivity` (`L713–723`, proof
`L2057–2113`), `eq:imperfect_labels_sbm_homophily` (`L937–945`), and `C_hat = Π¹/²` (`L725`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for repairs to `theorem:optimal_connectivity` (`1 ≤ ℓ`,
positivity of `π` and `d`, and orbit-invariant non-uniform optimal weights with multiple orbits).
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2508_17822

/-! ### 1. Symmetry, Perron Vector, Rayleigh Bound, and Spectrum of `normalizedBlockMatrix` -/

section SpectralProperties

/-- `normalizedBlockMatrix B π` is symmetric whenever `B` is symmetric. -/
theorem isSymm_normalizedBlockMatrix {κ : Type*} [Fintype κ] {B : Matrix κ κ ℝ}
    (hB_sym : B.IsSymm) (π : κ → ℝ) :
    (normalizedBlockMatrix B π).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, normalizedBlockMatrix_apply, hB_sym.apply v u]; ring

/-- `normalizedBlockMatrix B π` is Hermitian whenever `B` is symmetric. -/
theorem isHermitian_normalizedBlockMatrix {κ : Type*} [Fintype κ] {B : Matrix κ κ ℝ}
    (hB_sym : B.IsSymm) (π : κ → ℝ) :
    (normalizedBlockMatrix B π).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_normalizedBlockMatrix hB_sym π)

/-- Entrywise nonnegativity of `normalizedBlockMatrix B π` when `B` is entrywise nonnegative. -/
theorem normalizedBlockMatrix_nonneg {κ : Type*} [Fintype κ] {B : Matrix κ κ ℝ}
    (hB_nonneg : ∀ u v, 0 ≤ B u v) (π : κ → ℝ) (u v : κ) :
    0 ≤ normalizedBlockMatrix B π u v := by
  rw [normalizedBlockMatrix_apply]; positivity [hB_nonneg u v]

/-- Every entry of `normalizedBlockMatrix B π` is at most `1` under symmetry, nonnegativity, and
positivity of class proportions and class degrees. -/
theorem normalizedBlockMatrix_le_one {κ : Type*} [Fintype κ] {B : Matrix κ κ ℝ}
    (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (u v : κ) :
    normalizedBlockMatrix B π u v ≤ 1 := by
  have h1 : B u v * π v ≤ sbmDegreeVec B π u := by
    rw [sbmDegreeVec_apply]
    exact Finset.single_le_sum (fun w _ ↦ mul_nonneg (hB_nonneg u w) (hπ_pos w).le)
      (Finset.mem_univ v)
  have h2 : B u v * π u ≤ sbmDegreeVec B π v := by
    rw [sbmDegreeVec_apply, ← hB_sym.apply u v]
    exact Finset.single_le_sum (fun w _ ↦ mul_nonneg (hB_nonneg v w) (hπ_pos w).le)
      (Finset.mem_univ u)
  have hsq : (normalizedBlockMatrix B π u v) ^ 2 ≤ 1 := by
    rw [normalizedBlockMatrix_apply, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (hd_pos u).le, Real.sq_sqrt (hd_pos v).le, Real.sq_sqrt (hπ_pos u).le,
      Real.sq_sqrt (hπ_pos v).le, show (sbmDegreeVec B π u)⁻¹ * π u * B u v ^ 2 * π v *
        (sbmDegreeVec B π v)⁻¹ = ((B u v * π v) / sbmDegreeVec B π u) *
        ((B u v * π u) / sbmDegreeVec B π v) by ring]
    simpa only [mul_one] using mul_le_mul ((div_le_one (hd_pos u)).mpr h1)
      ((div_le_one (hd_pos v)).mpr h2)
      (div_nonneg (mul_nonneg (hB_nonneg u v) (hπ_pos u).le) (hd_pos v).le) zero_le_one
  nlinarith [normalizedBlockMatrix_nonneg hB_nonneg π u v]

/-- Positive Perron eigenvector `u ↦ √(π_u d_u)` of `normalizedBlockMatrix B π`. -/
noncomputable def perronVec {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ)
    (u : κ) : ℝ :=
  Real.sqrt (π u * sbmDegreeVec B π u)

theorem perronVec_def {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) :
    perronVec B π = fun u ↦ Real.sqrt (π u * sbmDegreeVec B π u) := by
  unfold perronVec; rfl

@[simp]
theorem perronVec_apply {κ : Type*} [Fintype κ] (B : Matrix κ κ ℝ) (π : κ → ℝ) (u : κ) :
    perronVec B π u = Real.sqrt (π u * sbmDegreeVec B π u) := by
  rw [perronVec_def]

theorem perronVec_pos {κ : Type*} [Fintype κ] {B : Matrix κ κ ℝ} {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (u : κ) :
    0 < perronVec B π u :=
  Real.sqrt_pos.mpr (mul_pos (hπ_pos u) (hd_pos u))

/-- `perronVec B π` is a fixed vector (eigenvalue `1`) of `normalizedBlockMatrix B π`. -/
theorem normalizedBlockMatrix_mulVec_perronVec {κ : Type*} [Fintype κ]
    {B : Matrix κ κ ℝ} {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u)
    (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) :
    normalizedBlockMatrix B π *ᵥ perronVec B π = perronVec B π := by
  ext u
  rw [Matrix.mulVec, dotProduct, perronVec_apply]
  have hsum :
      ∑ w : κ, normalizedBlockMatrix B π u w * perronVec B π w =
        ∑ w : κ, (Real.sqrt (sbmDegreeVec B π u))⁻¹ * Real.sqrt (π u) * (B u w * π w) :=
    Finset.sum_congr rfl fun w _ ↦ by
      rw [normalizedBlockMatrix_apply, perronVec_apply, Real.sqrt_mul (hπ_pos w).le]
      field_simp [(Real.sqrt_pos.mpr (hd_pos w)).ne']
      rw [Real.sq_sqrt (hπ_pos w).le]
  rw [hsum, ← Finset.mul_sum, ← sbmDegreeVec_apply, Real.sqrt_mul (hπ_pos u).le]
  field_simp [(Real.sqrt_pos.mpr (hd_pos u)).ne']
  rw [Real.sq_sqrt (hd_pos u).le]; ring

private lemma rayleigh_quad_identity {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ}
    (hM_sym : M.IsSymm) (hM_nonneg : ∀ u w, 0 ≤ M u w) {v : κ → ℝ}
    (hv_pos : ∀ u, 0 < v u) (hMv : M *ᵥ v = v) (x : κ → ℝ) {ε : ℝ} (hε : ε ^ 2 = 1) :
    0 ≤ 2 * (x ⬝ᵥ x) + 2 * ε * (x ⬝ᵥ (M *ᵥ x)) := by
  have hpos : 0 ≤ ∑ u : κ, ∑ w : κ, M u w * (Real.sqrt (v w) / Real.sqrt (v u) * x u +
      ε * (Real.sqrt (v u) / Real.sqrt (v w)) * x w) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦
      mul_nonneg (hM_nonneg u w) (sq_nonneg _)
  have hterm : ∀ u w : κ, M u w * (Real.sqrt (v w) / Real.sqrt (v u) * x u +
        ε * (Real.sqrt (v u) / Real.sqrt (v w)) * x w) ^ 2 =
      (M u w * v w / v u) * (x u) ^ 2 + (M u w * v u / v w) * (x w) ^ 2 +
        2 * ε * (x u * M u w * x w) := fun u w ↦ by
    field_simp [(Real.sqrt_pos.mpr (hv_pos u)).ne', (Real.sqrt_pos.mpr (hv_pos w)).ne',
      (hv_pos u).ne', (hv_pos w).ne']
    rw [Real.sq_sqrt (hv_pos u).le, Real.sq_sqrt (hv_pos w).le]
    linear_combination (M u w * v w * v u ^ 3 * x w ^ 2) * hε
  simp_rw [hterm, Finset.sum_add_distrib] at hpos
  have hs1 : (∑ u : κ, ∑ w : κ, (M u w * v w / v u) * (x u) ^ 2) = x ⬝ᵥ x :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_mul, ← Finset.sum_div, show (∑ w : κ, M u w * v w) = v u by
          simpa [Matrix.mulVec, dotProduct] using congrFun hMv u,
        div_self (hv_pos u).ne', one_mul, sq]
  have hs2 : (∑ u : κ, ∑ w : κ, (M u w * v u / v w) * (x w) ^ 2) = x ⬝ᵥ x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ by
      rw [← Finset.sum_mul, ← Finset.sum_div, show (∑ u : κ, M u w * v u) = v w by
          simpa [Matrix.mulVec, dotProduct, hM_sym.apply w] using congrFun hMv w,
        div_self (hv_pos w).ne', one_mul, sq]
  have hs3 : (∑ u : κ, ∑ w : κ, 2 * ε * (x u * M u w * x w)) = 2 * ε * (x ⬝ᵥ (M *ᵥ x)) := by
    simp_rw [← Finset.mul_sum]; congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  linarith [hpos, hs1, hs2, hs3]

/-- Rayleigh upper bound `x ⬝ᵥ (Bhat *ᵥ x) ≤ x ⬝ᵥ x`. -/
theorem dotProduct_mulVec_normalizedBlockMatrix_le {κ : Type*} [Fintype κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (x : κ → ℝ) :
    x ⬝ᵥ (normalizedBlockMatrix B π *ᵥ x) ≤ x ⬝ᵥ x := by
  linarith [rayleigh_quad_identity (isSymm_normalizedBlockMatrix hB_sym π)
    (normalizedBlockMatrix_nonneg hB_nonneg π) (perronVec_pos hπ_pos hd_pos)
    (normalizedBlockMatrix_mulVec_perronVec hπ_pos hd_pos) x (ε := -1) (by norm_num)]

/-- Rayleigh lower bound `-(x ⬝ᵥ x) ≤ x ⬝ᵥ (Bhat *ᵥ x)`. -/
theorem neg_dotProduct_mulVec_normalizedBlockMatrix_le {κ : Type*} [Fintype κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (x : κ → ℝ) :
    -(x ⬝ᵥ x) ≤ x ⬝ᵥ (normalizedBlockMatrix B π *ᵥ x) := by
  linarith [rayleigh_quad_identity (isSymm_normalizedBlockMatrix hB_sym π)
    (normalizedBlockMatrix_nonneg hB_nonneg π) (perronVec_pos hπ_pos hd_pos)
    (normalizedBlockMatrix_mulVec_perronVec hπ_pos hd_pos) x (ε := 1) (by norm_num)]

/-- Symmetric Rayleigh bound `|x ⬝ᵥ (Bhat *ᵥ x)| ≤ x ⬝ᵥ x`. -/
theorem abs_dotProduct_mulVec_normalizedBlockMatrix_le {κ : Type*} [Fintype κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (x : κ → ℝ) :
    |x ⬝ᵥ (normalizedBlockMatrix B π *ᵥ x)| ≤ x ⬝ᵥ x :=
  abs_le.mpr ⟨neg_dotProduct_mulVec_normalizedBlockMatrix_le hB_sym hB_nonneg hπ_pos hd_pos x,
    dotProduct_mulVec_normalizedBlockMatrix_le hB_sym hB_nonneg hπ_pos hd_pos x⟩

/-- Every eigenvalue of `normalizedBlockMatrix B π` lies in `[-1, 1]`. -/
theorem eigenvalues_normalizedBlockMatrix_mem_Icc {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (i : κ) :
    (isHermitian_normalizedBlockMatrix hB_sym π).eigenvalues i ∈ Set.Icc (-1 : ℝ) 1 := by
  set hHerm := isHermitian_normalizedBlockMatrix hB_sym π
  set u : κ → ℝ := ⇑(hHerm.eigenvectorBasis i)
  have hu_norm : u ⬝ᵥ u = 1 := by
    have h1 : inner ℝ (hHerm.eigenvectorBasis i) (hHerm.eigenvectorBasis i) = 1 := by simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simpa [u] using h1
  have hquad : u ⬝ᵥ (normalizedBlockMatrix B π *ᵥ u) = hHerm.eigenvalues i := by
    rw [hHerm.mulVec_eigenvectorBasis i, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
  have habs := abs_dotProduct_mulVec_normalizedBlockMatrix_le hB_sym hB_nonneg hπ_pos hd_pos u
  rw [hquad, hu_norm] at habs
  exact abs_le.mp habs

/-- `1 - (normalizedBlockMatrix B π) ^ ℓ` is positive semidefinite for every `ℓ : ℕ`. -/
theorem posSemidef_one_sub_pow_normalizedBlockMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (ℓ : ℕ) :
    (1 - (normalizedBlockMatrix B π) ^ ℓ).PosSemidef := by
  set hHerm := isHermitian_normalizedBlockMatrix hB_sym π
  have heig : ∀ i : κ, 0 ≤ 1 - hHerm.eigenvalues i ^ ℓ := fun i ↦ by
    have hi := eigenvalues_normalizedBlockMatrix_mem_Icc hB_sym hB_nonneg hπ_pos hd_pos i
    have h1 : |hHerm.eigenvalues i| ^ ℓ ≤ 1 :=
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hi) ℓ).trans_eq (one_pow ℓ)
    linarith [(le_abs_self _).trans ((abs_pow (hHerm.eigenvalues i) ℓ).symm ▸ h1)]
  have hdiag : (Matrix.diagonal fun i ↦ 1 - hHerm.eigenvalues i ^ ℓ).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr heig
  have hsub_diag : (1 : Matrix κ κ ℝ) - Matrix.diagonal (fun i ↦ hHerm.eigenvalues i ^ ℓ) =
      Matrix.diagonal (fun i ↦ 1 - hHerm.eigenvalues i ^ ℓ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  let e := Unitary.conjStarAlgAut ℝ (Matrix κ κ ℝ) hHerm.eigenvectorUnitary
  have hspec : (normalizedBlockMatrix B π) ^ ℓ =
      e (Matrix.diagonal fun i ↦ hHerm.eigenvalues i ^ ℓ) := by
    conv_lhs => rw [hHerm.spectral_theorem]
    rw [← map_pow, Matrix.diagonal_pow]; rfl
  have hconj : 1 - (normalizedBlockMatrix B π) ^ ℓ = (hHerm.eigenvectorUnitary : Matrix κ κ ℝ) *
      (Matrix.diagonal fun i ↦ 1 - hHerm.eigenvalues i ^ ℓ) *
      (hHerm.eigenvectorUnitary : Matrix κ κ ℝ)ᴴ := by
    rw [← map_one e, hspec, ← map_sub, hsub_diag]
    simp only [e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rw [hconj]; exact hdiag.mul_mul_conjTranspose_same (hHerm.eigenvectorUnitary : Matrix κ κ ℝ)

/-- Every quadratic form of `1 - Bhat ^ ℓ` is nonnegative. -/
theorem dotProduct_mulVec_one_sub_pow_normalizedBlockMatrix_nonneg {κ : Type*} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v)
    {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (ℓ : ℕ)
    (x : κ → ℝ) :
    0 ≤ x ⬝ᵥ ((1 - (normalizedBlockMatrix B π) ^ ℓ) *ᵥ x) := by
  simpa using (posSemidef_one_sub_pow_normalizedBlockMatrix hB_sym hB_nonneg hπ_pos hd_pos
    ℓ).dotProduct_mulVec_nonneg x

/-- Quadratic form of `1 - Bhat ^ ℓ` vanishes iff `(1 - Bhat ^ ℓ) *ᵥ x = 0`. -/
theorem dotProduct_mulVec_one_sub_pow_normalizedBlockMatrix_eq_zero_iff {κ : Type*} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v)
    {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (ℓ : ℕ)
    (x : κ → ℝ) :
    x ⬝ᵥ ((1 - (normalizedBlockMatrix B π) ^ ℓ) *ᵥ x) = 0 ↔
      (1 - (normalizedBlockMatrix B π) ^ ℓ) *ᵥ x = 0 := by
  simpa using (posSemidef_one_sub_pow_normalizedBlockMatrix hB_sym hB_nonneg hπ_pos hd_pos
    ℓ).dotProduct_mulVec_zero_iff

end SpectralProperties

/-! ### 2. Trace Upper Bound and Full-Rank Equality Criterion -/

section TraceBound

/-- Upper bound `Tr(C_hatᵀ Bhat^ℓ C_hat) ≤ Tr(C_hatᵀ C_hat)`
(`eq:optimal_block_connectivity_trace_value`) for any `C_hat : Matrix κ m ℝ` and `ℓ : ℕ`. -/
theorem trace_transpose_mul_pow_normalizedBlockMatrix_le {κ m : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype m] {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v)
    {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u)
    (ℓ : ℕ) (C_hat : Matrix κ m ℝ) :
    (C_hatᵀ * (normalizedBlockMatrix B π) ^ ℓ * C_hat).trace ≤ (C_hatᵀ * C_hat).trace := by
  have hconj : (C_hatᵀ * (1 - (normalizedBlockMatrix B π) ^ ℓ) * C_hat).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_one_sub_pow_normalizedBlockMatrix hB_sym hB_nonneg hπ_pos hd_pos
        ℓ).conjTranspose_mul_mul_same C_hat
  have htr := hconj.trace_nonneg
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at htr
  exact htr

/-- Equality `Tr(C_hatᵀ Bhat^ℓ C_hat) = Tr(C_hatᵀ C_hat)` holds iff `Bhat ^ ℓ = 1` whenever
`C_hat : Matrix κ m ℝ` has full row rank `C_hat.rank = Fintype.card κ`. -/
theorem trace_transpose_mul_pow_normalizedBlockMatrix_eq_iff_of_rank {κ m : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype m] {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm)
    (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u)
    (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (ℓ : ℕ) {C_hat : Matrix κ m ℝ}
    (hC_rank : C_hat.rank = Fintype.card κ) :
    (C_hatᵀ * (normalizedBlockMatrix B π) ^ ℓ * C_hat).trace = (C_hatᵀ * C_hat).trace ↔
      (normalizedBlockMatrix B π) ^ ℓ = 1 := by
  refine ⟨fun heq ↦ ?_, fun hpow ↦ by rw [hpow, Matrix.mul_one]⟩
  have hpsd := posSemidef_one_sub_pow_normalizedBlockMatrix hB_sym hB_nonneg hπ_pos hd_pos ℓ
  have hconj : (C_hatᵀ * (1 - (normalizedBlockMatrix B π) ^ ℓ) * C_hat).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hpsd.conjTranspose_mul_mul_same C_hat
  have hzero : C_hatᵀ * (1 - (normalizedBlockMatrix B π) ^ ℓ) * C_hat = 0 :=
    hconj.trace_eq_zero_iff.mp <| by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, heq, sub_self]
  have hcol : ∀ j : m, (1 - (normalizedBlockMatrix B π) ^ ℓ) *ᵥ C_hat.col j = 0 := fun j ↦
    (hpsd.dotProduct_mulVec_zero_iff).mp <| by
      have hdiag := congrArg (fun M : Matrix m m ℝ ↦ M j j) hzero
      rw [Matrix.mul_assoc] at hdiag
      simpa [Matrix.mul_apply, dotProduct, Matrix.mulVec] using hdiag
  have hprod : (1 - (normalizedBlockMatrix B π) ^ ℓ) * C_hat = 0 := by
    ext i j; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (hcol j) i
  have hinj := (Matrix.rank_eq_card_iff_vecMul_injective C_hat).mp hC_rank
  have hsub0 : 1 - (normalizedBlockMatrix B π) ^ ℓ = 0 := by
    ext i j
    exact congrFun (hinj (by
      ext k; simpa [Matrix.vecMul, Matrix.mul_apply, dotProduct] using
        congrArg (fun M : Matrix κ m ℝ ↦ M i k) hprod)) j
  exact (sub_eq_zero.mp hsub0).symm

/-- Equality `Tr(C_hatᵀ Bhat^ℓ C_hat) = Tr(C_hatᵀ C_hat)` holds iff `Bhat ^ ℓ = 1` whenever
`C_hat : Matrix κ κ ℝ` is invertible (`IsUnit C_hat.det`). -/
theorem trace_transpose_mul_pow_normalizedBlockMatrix_eq_iff {κ : Type*} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v)
    {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (ℓ : ℕ)
    {C_hat : Matrix κ κ ℝ} (hC_unit : IsUnit C_hat.det) :
    (C_hatᵀ * (normalizedBlockMatrix B π) ^ ℓ * C_hat).trace = (C_hatᵀ * C_hat).trace ↔
      (normalizedBlockMatrix B π) ^ ℓ = 1 :=
  trace_transpose_mul_pow_normalizedBlockMatrix_eq_iff_of_rank hB_sym hB_nonneg hπ_pos hd_pos ℓ
    ((Matrix.rank_eq_card_iff_vecMul_injective C_hat).mpr
      (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det C_hat).mpr hC_unit)))

end TraceBound

/-! ### 3. Classification of `Bhat ^ ℓ = 1` for `1 ≤ ℓ` -/

section PowerClassification

/-- Any real symmetric matrix `M` satisfying `M ^ ℓ = 1` for odd `ℓ` equals `1`. -/
theorem eq_one_of_isSymm_of_odd_pow_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM_sym : M.IsSymm) {ℓ : ℕ} (hℓ : Odd ℓ) (hpow : M ^ ℓ = 1) :
    M = 1 := by
  have hHerm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM_sym
  have heig : ∀ i : κ, hHerm.eigenvalues i = 1 := fun i ↦ by
    set u : κ → ℝ := ⇑(hHerm.eigenvectorBasis i)
    have hmul : ∀ r : ℕ, (M ^ r) *ᵥ u = (hHerm.eigenvalues i ^ r) • u := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
          hHerm.mulVec_eigenvectorBasis i, smul_smul, pow_succ', mul_comm]
    have h1 := hmul ℓ
    rw [hpow, Matrix.one_mulVec] at h1
    have hu_ne : u ≠ 0 := by
      simpa [u] using (WithLp.ofLp_eq_zero 2).ne.2 (hHerm.eigenvectorBasis.orthonormal.ne_zero i)
    have hcoef : hHerm.eigenvalues i ^ ℓ = 1 := by
      by_contra hne
      have hsub : (1 - hHerm.eigenvalues i ^ ℓ) • u = 0 := by
        rw [sub_smul, one_smul, ← h1, sub_self]
      exact hu_ne ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))
    exact hℓ.strictMono_pow.injective (by rw [hcoef, one_pow])
  have hspec := hHerm.spectral_theorem
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) = (1 : Matrix κ κ ℝ) := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [heig a]
    · simp [hab]
  rw [hdiag, map_one] at hspec; exact hspec

/-- For odd `ℓ`, `(normalizedBlockMatrix B π) ^ ℓ = 1 ↔ normalizedBlockMatrix B π = 1`. -/
theorem normalizedBlockMatrix_pow_eq_one_iff_of_odd {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (π : κ → ℝ) {ℓ : ℕ} (hℓ : Odd ℓ) :
    (normalizedBlockMatrix B π) ^ ℓ = 1 ↔ normalizedBlockMatrix B π = 1 :=
  ⟨eq_one_of_isSymm_of_odd_pow_eq_one (isSymm_normalizedBlockMatrix hB_sym π) hℓ,
    fun h ↦ by rw [h, one_pow]⟩

private lemma pow_even_diag_pos_of_pos {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM_sym : M.IsSymm) (hM_nonneg : ∀ u v, 0 ≤ M u v) {i p : κ}
    (hip : 0 < M i p) (t : ℕ) :
    0 < (M ^ (2 * t)) i i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpi : 0 < M p i := by simpa [hM_sym.apply i p] using hip
    have h2 : 0 < (M ^ 2) i i := Matrix.pow_apply_add_pos_of_pos hM_nonneg (m := 1) (n := 1)
      (by simpa using hip) (by simpa using hpi)
    rw [show 2 * (t + 1) = 2 * t + 2 by ring]
    exact Matrix.pow_apply_add_pos_of_pos hM_nonneg ih h2

/-- A nonnegative symmetric real matrix `M` with `M ^ (2 * m) = 1` (`1 ≤ m`) is a symmetric
permutation matrix. -/
theorem isPermutationMatrix_and_isSymm_of_pow_even_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM_sym : M.IsSymm) (hM_nonneg : ∀ u v, 0 ≤ M u v) {m : ℕ}
    (hm : 1 ≤ m) (hpow : M ^ (2 * m) = 1) :
    M.IsPermutationMatrix ∧ M.IsSymm := by
  have hcol_unique : ∀ p i j : κ, 0 < M i p → 0 < M j p → i = j := fun p i j hip hjp ↦ by
    by_contra hij
    have hpj : 0 < M p j := by simpa [hM_sym.apply j p] using hjp
    have h2ij : 0 < (M ^ 2) i j := Matrix.pow_apply_add_pos_of_pos hM_nonneg (m := 1) (n := 1)
      (by simpa using hip) (by simpa using hpj)
    have hpos : 0 < (M ^ (2 * m)) i j := by
      rw [show 2 * m = 2 * (m - 1) + 2 by omega]
      exact Matrix.pow_apply_add_pos_of_pos hM_nonneg
        (pow_even_diag_pos_of_pos hM_sym hM_nonneg hip (m - 1)) h2ij
    rw [hpow, Matrix.one_apply_ne hij] at hpos; exact lt_irrefl 0 hpos
  have hrow_unique : ∀ i p q : κ, 0 < M i p → 0 < M i q → p = q := fun i p q hip hiq ↦
    hcol_unique i p q (by simpa [hM_sym.apply i p] using hip)
      (by simpa [hM_sym.apply i q] using hiq)
  have hrow_exists : ∀ i : κ, ∃ p : κ, 0 < M i p := fun i ↦ by
    by_contra hnone; push Not at hnone
    have hdiag0 : (M ^ (2 * m)) i i = 0 := by
      rw [show 2 * m = 1 + (2 * m - 1) by omega, pow_add, pow_one, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [le_antisymm (hnone p) (hM_nonneg i p), zero_mul]
    rw [hpow, Matrix.one_apply_eq] at hdiag0; exact one_ne_zero hdiag0
  choose f hf_pos using hrow_exists
  have hf_zero : ∀ i q : κ, q ≠ f i → M i q = 0 := fun i q hq ↦ by
    by_contra hne
    exact hq (hrow_unique i q (f i) (lt_of_le_of_ne (hM_nonneg i q) (Ne.symm hne)) (hf_pos i))
  have hff : ∀ i : κ, f (f i) = i := fun i ↦
    hrow_unique (f i) (f (f i)) i (hf_pos (f i)) (by simpa [hM_sym.apply i (f i)] using hf_pos i)
  have hsq : M ^ 2 = Matrix.diagonal fun i ↦ (M i (f i)) ^ 2 := by
    ext i j
    rw [pow_two, Matrix.mul_apply, Finset.sum_eq_single (f i)
      (fun p _ hp ↦ by rw [hf_zero i p hp, zero_mul])
      (fun hmem ↦ absurd (Finset.mem_univ (f i)) hmem)]
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, ← hM_sym.apply i (f i), sq]
    · rw [Matrix.diagonal_apply_ne _ hij, hf_zero (f i) j (by rw [hff i]; exact Ne.symm hij),
        mul_zero]
  have hpow_diag : M ^ (2 * m) = Matrix.diagonal fun i ↦ (M i (f i)) ^ (2 * m) := by
    rw [pow_mul, hsq, Matrix.diagonal_pow]
    ext i j; by_cases hij : i = j <;> simp [hij, ← pow_mul]
  have hval_one : ∀ i : κ, M i (f i) = 1 := fun i ↦ by
    have hii : (M ^ (2 * m)) i i = 1 := by rw [hpow, Matrix.one_apply_eq]
    rw [hpow_diag, Matrix.diagonal_apply_eq] at hii
    exact (pow_left_inj₀ (hM_nonneg i (f i)) zero_le_one (by omega : 2 * m ≠ 0)).mp
      (hii.trans (one_pow _).symm)
  rw [Matrix.isPermutationMatrix_iff_unique_one]
  exact ⟨⟨fun i ↦ ⟨f i, hval_one i, hf_zero i⟩, fun j ↦ ⟨f j,
    by rw [hM_sym.apply]; exact hval_one j,
    fun k hk ↦ by rw [hM_sym.apply]; exact hf_zero j k hk⟩⟩, hM_sym⟩

/-- Every symmetric permutation matrix `P` satisfies `P ^ 2 = 1`. -/
theorem sq_eq_one_of_isPermutationMatrix_of_isSymm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix κ κ ℝ} (hP : P.IsPermutationMatrix) (hP_sym : P.IsSymm) :
    P ^ 2 = 1 := by
  rcases hP with ⟨σ, rfl⟩
  rw [pow_two]; conv_lhs => lhs; rw [← hP_sym.eq]
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Every symmetric permutation matrix `P` satisfies `P ^ ℓ = 1` for every even `ℓ`. -/
theorem pow_eq_one_of_isPermutationMatrix_of_isSymm_of_even {κ : Type*} [Fintype κ]
    [DecidableEq κ] {P : Matrix κ κ ℝ} (hP : P.IsPermutationMatrix) (hP_sym : P.IsSymm)
    {ℓ : ℕ} (hℓ : Even ℓ) :
    P ^ ℓ = 1 := by
  rcases hℓ with ⟨m, rfl⟩
  rw [← two_mul, pow_mul, sq_eq_one_of_isPermutationMatrix_of_isSymm hP hP_sym, one_pow]

/-- For even `ℓ` with `1 ≤ ℓ`, `(normalizedBlockMatrix B π) ^ ℓ = 1` iff
`normalizedBlockMatrix B π` is a symmetric permutation matrix. -/
theorem normalizedBlockMatrix_pow_eq_one_iff_of_even {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) (π : κ → ℝ)
    {ℓ : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓ_even : Even ℓ) :
    (normalizedBlockMatrix B π) ^ ℓ = 1 ↔
      (normalizedBlockMatrix B π).IsPermutationMatrix ∧ (normalizedBlockMatrix B π).IsSymm := by
  refine ⟨fun hpow ↦ ?_, fun ⟨hP, hP_sym⟩ ↦
    pow_eq_one_of_isPermutationMatrix_of_isSymm_of_even hP hP_sym hℓ_even⟩
  rcases hℓ_even with ⟨m, rfl⟩; rw [← two_mul] at hpow
  exact isPermutationMatrix_and_isSymm_of_pow_even_eq_one (isSymm_normalizedBlockMatrix hB_sym π)
    (normalizedBlockMatrix_nonneg hB_nonneg π) (by omega) hpow

/-- Combined characterization for `1 ≤ ℓ` and full-rank `C_hat`:
`Tr(C_hatᵀ Bhat^ℓ C_hat) = Tr(C_hatᵀ C_hat)` iff `Bhat` is a symmetric permutation matrix (and
`Bhat = 1` if `ℓ` is odd). -/
theorem trace_transpose_mul_pow_normalizedBlockMatrix_eq_iff_optimal {κ : Type*} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v)
    {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {C_hat : Matrix κ κ ℝ} (hC_unit : IsUnit C_hat.det) :
    (C_hatᵀ * (normalizedBlockMatrix B π) ^ ℓ * C_hat).trace = (C_hatᵀ * C_hat).trace ↔
      (normalizedBlockMatrix B π).IsPermutationMatrix ∧ (normalizedBlockMatrix B π).IsSymm ∧
        (Odd ℓ → normalizedBlockMatrix B π = 1) := by
  rw [trace_transpose_mul_pow_normalizedBlockMatrix_eq_iff hB_sym hB_nonneg hπ_pos hd_pos ℓ
    hC_unit]
  rcases Nat.even_or_odd ℓ with hEven | hOdd
  · rw [normalizedBlockMatrix_pow_eq_one_iff_of_even hB_sym hB_nonneg π hℓ hEven]
    exact ⟨fun ⟨hP, hS⟩ ↦ ⟨hP, hS, fun hO ↦ absurd hO (Nat.not_odd_iff_even.mpr hEven)⟩,
      fun ⟨hP, hS, _⟩ ↦ ⟨hP, hS⟩⟩
  · rw [normalizedBlockMatrix_pow_eq_one_iff_of_odd hB_sym π hOdd]
    exact ⟨fun h1 ↦ ⟨⟨1, by rw [h1, Matrix.permMatrix_one]⟩, h1 ▸ Matrix.isSymm_one, fun _ ↦ h1⟩,
      fun ⟨_, _, h⟩ ↦ h hOdd⟩

end PowerClassification

/-! ### 4. Orbit-Weight Reconstruction and Canonical Optimal Family -/

section OptimalReconstruction

private lemma permMatrix_apply_eq_ite {κ : Type*} [DecidableEq κ] (σ : Equiv.Perm κ) (u v : κ) :
    (σ.permMatrix ℝ) u v = if v = σ u then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- A permutation matrix `σ.permMatrix ℝ` is symmetric iff `σ * σ = 1`. -/
theorem isSymm_permMatrix_iff {κ : Type*} [DecidableEq κ] (σ : Equiv.Perm κ) :
    (σ.permMatrix ℝ).IsSymm ↔ σ * σ = 1 := by
  refine ⟨fun hsym ↦ ?_, fun hσ ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_permMatrix, inv_eq_of_mul_eq_one_left hσ]⟩
  ext i
  have h1 : (σ.permMatrix ℝ) (σ i) i = 1 := by
    rw [hsym.apply i (σ i), permMatrix_apply_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [permMatrix_apply_eq_ite] at h1
  split_ifs at h1 with heq <;> [simpa [Equiv.Perm.mul_apply] using heq.symm; norm_num at h1]

/-- Complete orbit-weight reconstruction: for a symmetric involution `σ`,
`normalizedBlockMatrix B π = σ.permMatrix ℝ` iff `B` is parameterized by an orbit-invariant
positive class-weight vector `c` summing to `sbmMeanDegree B π` via
`B_{uv} = (c_u / (π_u π_v)) P_{uv}`. -/
theorem optimal_blockMatrix_iff_orbit_weights {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u)
    (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) {σ : Equiv.Perm κ} (hσ : σ * σ = 1) :
    normalizedBlockMatrix B π = σ.permMatrix ℝ ↔
      ∃ c : κ → ℝ, (∀ u, 0 < c u) ∧ (∀ u, c (σ u) = c u) ∧
        ∑ u : κ, c u = sbmMeanDegree B π ∧
        B = Matrix.of fun u v ↦ (c u / (π u * π v)) * (σ.permMatrix ℝ) u v := by
  have hσ_inv : ∀ u, σ (σ u) = u := fun u ↦ by
    simpa [Equiv.Perm.mul_apply] using congrArg (fun τ : Equiv.Perm κ ↦ τ u) hσ
  constructor
  · intro hBhat
    have hB0 : ∀ u v, v ≠ σ u → B u v = 0 := fun u v hv ↦ by
      have huv : normalizedBlockMatrix B π u v = 0 := by
        rw [hBhat, permMatrix_apply_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hv]
      rw [normalizedBlockMatrix_apply] at huv
      by_contra hB_ne
      exact absurd huv (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (inv_ne_zero (Real.sqrt_pos.mpr (hd_pos u)).ne') (Real.sqrt_pos.mpr (hπ_pos u)).ne')
        hB_ne) (Real.sqrt_pos.mpr (hπ_pos v)).ne')
        (inv_ne_zero (Real.sqrt_pos.mpr (hd_pos v)).ne'))
    have hd_eq : ∀ u, sbmDegreeVec B π u = B u (σ u) * π (σ u) := fun u ↦ by
      rw [sbmDegreeVec_apply]
      exact Finset.sum_eq_single (σ u) (fun v _ hv ↦ by rw [hB0 u v hv, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ (σ u)) h)
    refine ⟨fun u ↦ π u * sbmDegreeVec B π u, fun u ↦ mul_pos (hπ_pos u) (hd_pos u), ?_,
      (sbmMeanDegree_def B π).symm, ?_⟩
    · intro u; dsimp only; rw [hd_eq (σ u), hd_eq u, hσ_inv u, hB_sym.apply (σ u) u]; ring
    · ext u v; simp only [Matrix.of_apply]
      by_cases hv : v = σ u
      · subst hv
        rw [permMatrix_apply_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, hd_eq u]
        field_simp [(hπ_pos u).ne', (hπ_pos (σ u)).ne']
      · rw [permMatrix_apply_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hv, mul_zero,
          hB0 u v hv]
  · rintro ⟨c, hc_pos, hc_inv, _, hB_eq⟩
    have hd_eq : ∀ u, sbmDegreeVec B π u = c u / π u := fun u ↦ by
      rw [sbmDegreeVec_apply, hB_eq, Finset.sum_eq_single (σ u) (fun v _ hv ↦ by
          simp only [Matrix.of_apply, permMatrix_apply_eq_ite,
            ite_eq_right_iff.mpr fun h ↦ absurd h hv]; ring)
        (fun h ↦ absurd (Finset.mem_univ (σ u)) h), Matrix.of_apply, permMatrix_apply_eq_ite,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      field_simp [(hπ_pos u).ne', (hπ_pos (σ u)).ne']
    ext u v; rw [normalizedBlockMatrix_apply, hd_eq u, hd_eq v, hB_eq, Matrix.of_apply]
    by_cases hv : v = σ u
    · subst hv
      rw [permMatrix_apply_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, hc_inv u,
        Real.sqrt_div (hc_pos u).le, Real.sqrt_div (hc_pos u).le]
      field_simp [(Real.sqrt_pos.mpr (hc_pos u)).ne', (Real.sqrt_pos.mpr (hπ_pos u)).ne',
        (Real.sqrt_pos.mpr (hπ_pos (σ u))).ne', (hπ_pos u).ne', (hπ_pos (σ u)).ne']
      rw [Real.sq_sqrt (hc_pos u).le, Real.sq_sqrt (hπ_pos u).le, Real.sq_sqrt (hπ_pos (σ u)).le]
      ring
    · rw [permMatrix_apply_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hv]; ring

/-- Repaired `theorem:optimal_connectivity` characterization for `1 ≤ ℓ` and full-rank `C_hat`:
`B` maximizes `Tr(C_hatᵀ Bhat^ℓ C_hat)` iff `B` arises from a symmetric involution `σ` (`σ = 1`
when `ℓ` is odd) and positive orbit-invariant weights `c` summing to `sbmMeanDegree B π`. -/
theorem optimal_connectivity_iff_orbit_weights {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {C_hat : Matrix κ κ ℝ} (hC_unit : IsUnit C_hat.det) :
    (C_hatᵀ * (normalizedBlockMatrix B π) ^ ℓ * C_hat).trace = (C_hatᵀ * C_hat).trace ↔
      ∃ (σ : Equiv.Perm κ) (c : κ → ℝ),
        σ * σ = 1 ∧ (Odd ℓ → σ = 1) ∧
        (∀ u, 0 < c u) ∧ (∀ u, c (σ u) = c u) ∧
        ∑ u : κ, c u = sbmMeanDegree B π ∧
        B = Matrix.of fun u v ↦ (c u / (π u * π v)) * (σ.permMatrix ℝ) u v := by
  rw [trace_transpose_mul_pow_normalizedBlockMatrix_eq_iff_optimal hB_sym hB_nonneg hπ_pos hd_pos
    hℓ hC_unit]
  constructor
  · rintro ⟨⟨σ, hP⟩, hS, hOdd⟩
    have hσ : σ * σ = 1 := (isSymm_permMatrix_iff σ).mp (hP ▸ hS)
    obtain ⟨c, hc_pos, hc_inv, hc_sum, hB_eq⟩ :=
      (optimal_blockMatrix_iff_orbit_weights hB_sym hπ_pos hd_pos hσ).mp hP
    refine ⟨σ, c, hσ, fun hO ↦ ?_, hc_pos, hc_inv, hc_sum, hB_eq⟩
    have hP1 : σ.permMatrix ℝ = (1 : Equiv.Perm κ).permMatrix ℝ := by
      rw [Matrix.permMatrix_one]; exact hP.symm.trans (hOdd hO)
    ext i
    have h0 := congrArg (fun M : Matrix κ κ ℝ ↦ M i (σ i)) hP1
    rw [permMatrix_apply_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      permMatrix_apply_eq_ite, Equiv.Perm.one_apply] at h0
    split_ifs at h0 with heq <;> [exact heq; norm_num at h0]
  · rintro ⟨σ, c, hσ, hOdd, hc_pos, hc_inv, hc_sum, hB_eq⟩
    have hP : normalizedBlockMatrix B π = σ.permMatrix ℝ :=
      (optimal_blockMatrix_iff_orbit_weights hB_sym hπ_pos hd_pos hσ).mpr
        ⟨c, hc_pos, hc_inv, hc_sum, hB_eq⟩
    exact ⟨⟨σ, hP⟩, by rw [hP]; exact (isSymm_permMatrix_iff σ).mpr hσ,
      fun hO ↦ by rw [hP, hOdd hO, Matrix.permMatrix_one]⟩

/-- Canonical constant-weight optimal SBM block matrix (`eq:optimal_block_connectivity_matrix`):
`optimalBlockMatrix π P dMean = (dMean / |κ|) • (Π⁻¹ * P * Π⁻¹)`. -/
noncomputable def optimalBlockMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (P : Matrix κ κ ℝ) (dMean : ℝ) : Matrix κ κ ℝ :=
  (dMean / (Fintype.card κ : ℝ)) • (sbmPiInvMat π * P * sbmPiInvMat π)

theorem optimalBlockMatrix_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (P : Matrix κ κ ℝ) (dMean : ℝ) :
    optimalBlockMatrix π P dMean =
      (dMean / (Fintype.card κ : ℝ)) • (sbmPiInvMat π * P * sbmPiInvMat π) := by
  unfold optimalBlockMatrix; rfl

@[simp]
theorem optimalBlockMatrix_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (P : Matrix κ κ ℝ) (dMean : ℝ) (u v : κ) :
    optimalBlockMatrix π P dMean u v =
      (dMean / (Fintype.card κ : ℝ)) * ((π u)⁻¹ * P u v * (π v)⁻¹) := by
  rw [optimalBlockMatrix_def, Matrix.smul_apply, smul_eq_mul, sbmPiInvMat_def,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem isSymm_optimalBlockMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) {P : Matrix κ κ ℝ} (hP_sym : P.IsSymm) (dMean : ℝ) :
    (optimalBlockMatrix π P dMean).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, optimalBlockMatrix_apply, hP_sym.apply v u]; ring

theorem optimalBlockMatrix_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) {P : Matrix κ κ ℝ} (hP_nonneg : ∀ u v, 0 ≤ P u v) {dMean : ℝ}
    (hdMean : 0 ≤ dMean) (hπ_nonneg : ∀ u, 0 ≤ π u) (u v : κ) :
    0 ≤ optimalBlockMatrix π P dMean u v := by
  rw [optimalBlockMatrix_apply]; positivity [hP_nonneg u v, hπ_nonneg u, hπ_nonneg v]

theorem sbmDegreeVec_optimalBlockMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (hπ_ne : ∀ u, π u ≠ 0) {P : Matrix κ κ ℝ} (hP : P.IsPermutationMatrix)
    (dMean : ℝ) (u : κ) :
    sbmDegreeVec (optimalBlockMatrix π P dMean) π u =
      (dMean / (Fintype.card κ : ℝ)) * (π u)⁻¹ := by
  rcases hP with ⟨σ, rfl⟩
  rw [sbmDegreeVec_apply, Finset.sum_eq_single (σ u) (fun v _ hv ↦ by
      rw [optimalBlockMatrix_apply, permMatrix_apply_eq_ite,
        ite_eq_right_iff.mpr fun h ↦ absurd h hv]; ring)
    (fun h ↦ absurd (Finset.mem_univ (σ u)) h), optimalBlockMatrix_apply,
    permMatrix_apply_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  field_simp [hπ_ne u, hπ_ne (σ u)]

theorem sbmDegreeVec_optimalBlockMatrix_pos {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) {P : Matrix κ κ ℝ}
    (hP : P.IsPermutationMatrix) {dMean : ℝ} (hdMean : 0 < dMean) (u : κ) :
    0 < sbmDegreeVec (optimalBlockMatrix π P dMean) π u := by
  rw [sbmDegreeVec_optimalBlockMatrix π (fun w ↦ (hπ_pos w).ne') hP dMean u]
  positivity [hπ_pos u, Fintype.card_pos (α := κ)]

/-- The canonical matrix `optimalBlockMatrix π P dMean` has exact mean degree `dMean`. -/
theorem sbmMeanDegree_optimalBlockMatrix {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) {P : Matrix κ κ ℝ} (hP : P.IsPermutationMatrix)
    (dMean : ℝ) :
    sbmMeanDegree (optimalBlockMatrix π P dMean) π = dMean := by
  rw [sbmMeanDegree_def]
  have hterm : ∀ u : κ, π u * sbmDegreeVec (optimalBlockMatrix π P dMean) π u =
      dMean / (Fintype.card κ : ℝ) := fun u ↦ by
    rw [sbmDegreeVec_optimalBlockMatrix π (fun w ↦ (hπ_pos w).ne') hP dMean u]
    field_simp [(hπ_pos u).ne']
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card κ : ℝ) ≠ 0)]

/-- Normalization of `optimalBlockMatrix π P dMean` recovers `P` exactly. -/
theorem normalizedBlockMatrix_optimalBlockMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) {P : Matrix κ κ ℝ}
    (hP : P.IsPermutationMatrix) (hP_sym : P.IsSymm) {dMean : ℝ} (hdMean : 0 < dMean) :
    normalizedBlockMatrix (optimalBlockMatrix π P dMean) π = P := by
  rcases hP with ⟨σ, rfl⟩
  refine (optimal_blockMatrix_iff_orbit_weights (isSymm_optimalBlockMatrix π hP_sym dMean)
    hπ_pos (sbmDegreeVec_optimalBlockMatrix_pos hπ_pos ⟨σ, rfl⟩ hdMean)
    ((isSymm_permMatrix_iff σ).mp hP_sym)).mpr ?_
  refine ⟨fun _ ↦ dMean / (Fintype.card κ : ℝ),
    fun _ ↦ div_pos hdMean (Nat.cast_pos.mpr Fintype.card_pos), fun _ ↦ rfl, ?_, ?_⟩
  · rw [sbmMeanDegree_optimalBlockMatrix hπ_pos ⟨σ, rfl⟩ dMean]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [(Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card κ : ℝ) ≠ 0)]
  · ext u v; rw [optimalBlockMatrix_apply, Matrix.of_apply]; ring

/-- `optimalBlockMatrix π P dMean` achieves the maximum trace `(C_hatᵀ * C_hat).trace` whenever
`Even ℓ` or `P = 1`. -/
theorem trace_transpose_mul_pow_normalizedBlockMatrix_optimalBlockMatrix {κ m : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype m] [Nonempty κ] {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u)
    {P : Matrix κ κ ℝ} (hP : P.IsPermutationMatrix) (hP_sym : P.IsSymm) {dMean : ℝ}
    (hdMean : 0 < dMean) {ℓ : ℕ} (hℓP : Even ℓ ∨ P = 1) (C_hat : Matrix κ m ℝ) :
    (C_hatᵀ * (normalizedBlockMatrix (optimalBlockMatrix π P dMean) π) ^ ℓ * C_hat).trace =
      (C_hatᵀ * C_hat).trace := by
  rw [normalizedBlockMatrix_optimalBlockMatrix hπ_pos hP hP_sym hdMean]
  rcases hℓP with hEven | rfl
  · rw [pow_eq_one_of_isPermutationMatrix_of_isSymm_of_even hP hP_sym hEven, Matrix.mul_one]
  · rw [one_pow, Matrix.mul_one]

/-- Non-uniqueness witness (`k = 2`): for `π = ![1/2, 1/2]` and `dMean = 4`,
`B = ![![4, 0], ![0, 12]]` achieves the exact maximum trace for every `ℓ` and `C_hat`, has
`sbmMeanDegree B π = 4`, yet differs from `optimalBlockMatrix π P 4` for every permutation `P`. -/
theorem optimal_connectivity_nonunique_fin_two.{u} :
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 0], ![0, 12]]
    B.IsSymm ∧ (∀ u v, 0 ≤ B u v) ∧ (∀ u, 0 < π u) ∧ (∑ u, π u = 1) ∧
      (∀ u, 0 < sbmDegreeVec B π u) ∧ sbmMeanDegree B π = 4 ∧
      (∀ (ℓ : ℕ) {m : Type u} [Fintype m] (C_hat : Matrix (Fin 2) m ℝ),
        (C_hatᵀ * (normalizedBlockMatrix B π) ^ ℓ * C_hat).trace = (C_hatᵀ * C_hat).trace) ∧
      (∀ P : Matrix (Fin 2) (Fin 2) ℝ, P.IsPermutationMatrix → B ≠ optimalBlockMatrix π P 4) := by
  dsimp only
  set π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 0], ![0, 12]]
  have hd0 : sbmDegreeVec B π 0 = 2 := by norm_num [sbmDegreeVec_apply, Fin.sum_univ_two, B, π]
  have hd1 : sbmDegreeVec B π 1 = 6 := by norm_num [sbmDegreeVec_apply, Fin.sum_univ_two, B, π]
  have hBhat : normalizedBlockMatrix B π = 1 := by
    have hs : ∀ a : ℝ, 0 ≤ a → (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = a⁻¹ := fun a ha ↦ by
      rw [← mul_inv, Real.mul_self_sqrt ha]
    ext u v; fin_cases u <;> fin_cases v <;> simp only [normalizedBlockMatrix_apply]
    · simp only [Fin.zero_eta, Matrix.one_apply_eq, hd0]; norm_num [B, π]
      rw [show (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 4 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ =
        ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * 4 by ring,
        hs 2 (by norm_num)]; norm_num
    · rw [Matrix.one_apply_ne (by decide)]; norm_num [B]
    · rw [Matrix.one_apply_ne (by decide)]; norm_num [B]
    · simp only [Fin.mk_one, Matrix.one_apply_eq, hd1]; norm_num [B, π]
      rw [show (Real.sqrt 6)⁻¹ * (Real.sqrt 2)⁻¹ * 12 * (Real.sqrt 2)⁻¹ * (Real.sqrt 6)⁻¹ =
        ((Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * 12 by ring,
        hs 6 (by norm_num), hs 2 (by norm_num)]; norm_num
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [B],
    fun u v ↦ by fin_cases u <;> fin_cases v <;> norm_num [B],
    fun u ↦ by fin_cases u <;> norm_num [π], by norm_num [Fin.sum_univ_two, π],
    fun u ↦ by fin_cases u <;> [exact (hd0 ▸ by norm_num); exact (hd1 ▸ by norm_num)],
    by rw [sbmMeanDegree_def, Fin.sum_univ_two, hd0, hd1]; norm_num [π],
    fun ℓ m _ C_hat ↦ by rw [hBhat, one_pow, Matrix.mul_one], fun P ⟨σ, hP⟩ heq ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  rw [optimalBlockMatrix_apply, hP, permMatrix_apply_eq_ite] at h00
  simp only [B, π, Matrix.of_apply, Matrix.cons_val_zero] at h00
  split_ifs at h00 <;> norm_num at h00

/-- Exponent counterexample at `ℓ = 0`: `B = ![![1, 1], ![1, 1]]` achieves the trace bound
at `ℓ = 0`, yet `normalizedBlockMatrix B π` is not a permutation matrix. -/
theorem optimal_connectivity_zero_pow_counterexample.{u} :
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    B.IsSymm ∧ (∀ u v, 0 ≤ B u v) ∧ (∀ u, 0 < π u) ∧ (∀ u, 0 < sbmDegreeVec B π u) ∧
      (∀ {m : Type u} [Fintype m] (C_hat : Matrix (Fin 2) m ℝ),
        (C_hatᵀ * (normalizedBlockMatrix B π) ^ 0 * C_hat).trace = (C_hatᵀ * C_hat).trace) ∧
      ¬ (normalizedBlockMatrix B π).IsPermutationMatrix := by
  dsimp only
  set π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  have hd_val : ∀ u, sbmDegreeVec B π u = 1 := fun u ↦ by
    fin_cases u <;> norm_num [sbmDegreeVec_apply, Fin.sum_univ_two, B, π]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [B],
    fun u v ↦ by fin_cases u <;> fin_cases v <;> norm_num [B],
    fun u ↦ by fin_cases u <;> norm_num [π], fun u ↦ by rw [hd_val u]; norm_num,
    fun {_} _ C_hat ↦ by rw [pow_zero, Matrix.mul_one], fun ⟨σ, hσ⟩ ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hσ
  have hb00 : normalizedBlockMatrix B π 0 0 = 1 / 2 := by
    rw [normalizedBlockMatrix_apply, hd_val 0]
    simp only [B, π, Matrix.of_apply, Matrix.cons_val_zero, Real.sqrt_one, inv_one, one_mul,
      mul_one, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hb00, permMatrix_apply_eq_ite] at h00; split_ifs at h00 <;> norm_num at h00

end OptimalReconstruction

/-! ### 5. Imperfect-Label BRIDGE and Perfect-Label Specializations -/

section BridgeSpecialization

/-- `sbmPiInvSqrtMat π` is symmetric. -/
theorem isSymm_sbmPiInvSqrtMat {κ : Type*} [DecidableEq κ] (π : κ → ℝ) :
    (sbmPiInvSqrtMat π).IsSymm := by rw [sbmPiInvSqrtMat_def]; exact Matrix.isSymm_diagonal _

/-- `sbmPiInvSqrtMat π * sbmPiInvSqrtMat π = sbmPiInvMat π` when `∀ u, 0 ≤ π u`. -/
theorem sbmPiInvSqrtMat_mul_self {κ : Type*} [Fintype κ] [DecidableEq κ] {π : κ → ℝ}
    (hπ : ∀ u, 0 ≤ π u) : sbmPiInvSqrtMat π * sbmPiInvSqrtMat π = sbmPiInvMat π := by
  rw [sbmPiInvSqrtMat_def, sbmPiInvMat_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext u; rw [← mul_inv, Real.mul_self_sqrt (hπ u)]

/-- Conjugation identity `(Π⁻¹/² C)ᵀ M (Π⁻¹/² C) = Cᵀ Π⁻¹/² M Π⁻¹/² C`. -/
theorem transpose_piInvSqrt_mul_eq {κ m : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (M : Matrix κ κ ℝ) (C : Matrix κ m ℝ) :
    (sbmPiInvSqrtMat π * C)ᵀ * M * (sbmPiInvSqrtMat π * C) =
      Cᵀ * sbmPiInvSqrtMat π * M * sbmPiInvSqrtMat π * C := by
  rw [Matrix.transpose_mul, (isSymm_sbmPiInvSqrtMat π).eq]; simp only [Matrix.mul_assoc]

/-- Target trace identity `Tr((Π⁻¹/² C)ᵀ (Π⁻¹/² C)) = Tr(Cᵀ Π⁻¹ C)` (`main.tex:944`). -/
theorem trace_transpose_piInvSqrt_mul_self {κ m : Type*} [Fintype κ] [DecidableEq κ] [Fintype m]
    {π : κ → ℝ} (hπ : ∀ u, 0 ≤ π u) (C : Matrix κ m ℝ) :
    ((sbmPiInvSqrtMat π * C)ᵀ * (sbmPiInvSqrtMat π * C)).trace =
      (Cᵀ * sbmPiInvMat π * C).trace := by
  rw [Matrix.transpose_mul, (isSymm_sbmPiInvSqrtMat π).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (sbmPiInvSqrtMat π), sbmPiInvSqrtMat_mul_self hπ, ← Matrix.mul_assoc]

/-- Imperfect-label BRIDGE trace upper bound (`eq:imperfect_labels_sbm_homophily`,
`main.tex:937–945`): `Tr(Cᵀ Π⁻¹/² Bhat^r Π⁻¹/² C) ≤ Tr(Cᵀ Π⁻¹ C)` for any `r : ℕ`. -/
theorem imperfect_labels_sbm_homophily_le {κ m : Type*} [Fintype κ] [DecidableEq κ] [Fintype m]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (r : ℕ)
    (C : Matrix κ m ℝ) :
    (Cᵀ * sbmPiInvSqrtMat π * (normalizedBlockMatrix B π) ^ r * sbmPiInvSqrtMat π * C).trace ≤
      (Cᵀ * sbmPiInvMat π * C).trace := by
  rw [← transpose_piInvSqrt_mul_eq, ← trace_transpose_piInvSqrt_mul_self (fun u ↦ (hπ_pos u).le)]
  exact trace_transpose_mul_pow_normalizedBlockMatrix_le hB_sym hB_nonneg hπ_pos hd_pos r _

/-- Full-rank equality criterion for `eq:imperfect_labels_sbm_homophily` at exponent `2 * ℓ`
(`1 ≤ ℓ`): equality holds iff `normalizedBlockMatrix B π` is a symmetric permutation matrix. -/
theorem imperfect_labels_sbm_homophily_eq_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {C : Matrix κ κ ℝ} (hC_unit : IsUnit C.det) :
    (Cᵀ * sbmPiInvSqrtMat π * (normalizedBlockMatrix B π) ^ (2 * ℓ) * sbmPiInvSqrtMat π *
        C).trace = (Cᵀ * sbmPiInvMat π * C).trace ↔
      (normalizedBlockMatrix B π).IsPermutationMatrix ∧ (normalizedBlockMatrix B π).IsSymm := by
  rw [← transpose_piInvSqrt_mul_eq, ← trace_transpose_piInvSqrt_mul_self (fun u ↦ (hπ_pos u).le)]
  have hpi_unit : IsUnit (sbmPiInvSqrtMat π).det := by
    rw [sbmPiInvSqrtMat_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun u _ ↦ (inv_pos.mpr (Real.sqrt_pos.mpr (hπ_pos u))).ne'
  rw [trace_transpose_mul_pow_normalizedBlockMatrix_eq_iff hB_sym hB_nonneg hπ_pos hd_pos (2 * ℓ)
    (by rw [Matrix.det_mul]; exact hpi_unit.mul hC_unit)]
  exact normalizedBlockMatrix_pow_eq_one_iff_of_even hB_sym hB_nonneg π (by omega) ⟨ℓ, by ring⟩

/-- Achievability in `eq:imperfect_labels_sbm_homophily`: `optimalBlockMatrix π P dMean` achieves
the optimum `Tr(Cᵀ Π⁻¹ C)` for every symmetric permutation matrix `P` at exponent `2 * ℓ`. -/
theorem imperfect_labels_sbm_homophily_optimalBlockMatrix {κ m : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype m] [Nonempty κ] {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u)
    {P : Matrix κ κ ℝ} (hP : P.IsPermutationMatrix) (hP_sym : P.IsSymm) {dMean : ℝ}
    (hdMean : 0 < dMean) (ℓ : ℕ) (C : Matrix κ m ℝ) :
    (Cᵀ * sbmPiInvSqrtMat π * (normalizedBlockMatrix (optimalBlockMatrix π P dMean) π) ^ (2 * ℓ) *
        sbmPiInvSqrtMat π * C).trace = (Cᵀ * sbmPiInvMat π * C).trace := by
  rw [← transpose_piInvSqrt_mul_eq, ← trace_transpose_piInvSqrt_mul_self (fun u ↦ (hπ_pos u).le)]
  exact trace_transpose_mul_pow_normalizedBlockMatrix_optimalBlockMatrix hπ_pos hP hP_sym hdMean
    (Or.inl ⟨ℓ, by ring⟩) _

/-- Specialization of `imperfect_labels_sbm_homophily_le` to `confusionMatrix y yHat`. -/
theorem imperfect_labels_confusionMatrix_le {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (r : ℕ) (y yHat : V → κ) :
    ((confusionMatrix y yHat)ᵀ * sbmPiInvSqrtMat π * (normalizedBlockMatrix B π) ^ r *
        sbmPiInvSqrtMat π * confusionMatrix y yHat).trace ≤
      ((confusionMatrix y yHat)ᵀ * sbmPiInvMat π * confusionMatrix y yHat).trace :=
  imperfect_labels_sbm_homophily_le hB_sym hB_nonneg hπ_pos hd_pos r _

/-- Achievability for `confusionMatrix y yHat` using `optimalBlockMatrix π P dMean`. -/
theorem imperfect_labels_confusionMatrix_optimalBlockMatrix {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) {P : Matrix κ κ ℝ}
    (hP : P.IsPermutationMatrix) (hP_sym : P.IsSymm) {dMean : ℝ} (hdMean : 0 < dMean) (ℓ : ℕ)
    (y yHat : V → κ) :
    ((confusionMatrix y yHat)ᵀ * sbmPiInvSqrtMat π *
        (normalizedBlockMatrix (optimalBlockMatrix π P dMean) π) ^ (2 * ℓ) *
        sbmPiInvSqrtMat π * confusionMatrix y yHat).trace =
      ((confusionMatrix y yHat)ᵀ * sbmPiInvMat π * confusionMatrix y yHat).trace :=
  imperfect_labels_sbm_homophily_optimalBlockMatrix hπ_pos hP hP_sym hdMean ℓ _

private lemma isSymm_sbmPiSqrtMat {κ : Type*} [DecidableEq κ] (π : κ → ℝ) :
    (sbmPiSqrtMat π).IsSymm := by rw [sbmPiSqrtMat_def]; exact Matrix.isSymm_diagonal _

private lemma trace_transpose_piSqrt_mul_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) :
    ((sbmPiSqrtMat π)ᵀ * sbmPiSqrtMat π).trace = ∑ u : κ, π u := by
  rw [(isSymm_sbmPiSqrtMat π).eq, sbmPiSqrtMat_def, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun u _ ↦ Real.mul_self_sqrt (hπ_pos u).le

/-- Perfect-label specialization `C_hat = Π¹/²` (`main.tex:725`):
`Tr(Π¹/² Bhat^r Π¹/²) ≤ ∑ u, π u`. -/
theorem perfect_labels_sbm_homophily_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB_sym : B.IsSymm) (hB_nonneg : ∀ u v, 0 ≤ B u v) {π : κ → ℝ}
    (hπ_pos : ∀ u, 0 < π u) (hd_pos : ∀ u, 0 < sbmDegreeVec B π u) (r : ℕ) :
    (sbmPiSqrtMat π * (normalizedBlockMatrix B π) ^ r * sbmPiSqrtMat π).trace ≤ ∑ u : κ, π u := by
  rw [← trace_transpose_piSqrt_mul_self hπ_pos]; nth_rw 1 [← (isSymm_sbmPiSqrtMat π).eq]
  exact trace_transpose_mul_pow_normalizedBlockMatrix_le hB_sym hB_nonneg hπ_pos hd_pos r _

/-- Achievability for `C_hat = Π¹/²` (`main.tex:725`) at even exponents `2 * ℓ`. -/
theorem perfect_labels_sbm_homophily_optimalBlockMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {π : κ → ℝ} (hπ_pos : ∀ u, 0 < π u) {P : Matrix κ κ ℝ}
    (hP : P.IsPermutationMatrix) (hP_sym : P.IsSymm) {dMean : ℝ} (hdMean : 0 < dMean) (ℓ : ℕ) :
    (sbmPiSqrtMat π * (normalizedBlockMatrix (optimalBlockMatrix π P dMean) π) ^ (2 * ℓ) *
        sbmPiSqrtMat π).trace = ∑ u : κ, π u := by
  rw [← trace_transpose_piSqrt_mul_self hπ_pos]; nth_rw 1 [← (isSymm_sbmPiSqrtMat π).eq]
  exact trace_transpose_mul_pow_normalizedBlockMatrix_optimalBlockMatrix hπ_pos hP hP_sym hdMean
    (Or.inl ⟨ℓ, by ring⟩) _

end BridgeSpecialization

end Papers.arxiv_2508_17822
