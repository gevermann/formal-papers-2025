module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22697.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Explicit Matrix, SVD, and Disturbance Models for Counterexamples

This module defines concrete finite-dimensional coordinate-basis matrices, rectangular diagonal
matrices, explicit `Matrix.FullSVD` / `IsTruncatedCompactSVD` / `IsRankCompactSVD` constructors,
and independent discrete Boolean-product disturbance models satisfying `IsIndepBoundedDisturbance`
used across the counterexamples in `CounterexamplesUpper` and `CounterexamplesComparison` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_22697.coordBasis`,
  `Papers.arxiv_2512_22697.isOrthonormalCols_coordBasis`,
  `Papers.arxiv_2512_22697.coordBasis_overlap`,
  `Papers.arxiv_2512_22697.coordBasis_rank_and_sv`: canonical coordinate orthonormal frames and
  their overlap rank/singular-value identities.
* `Papers.arxiv_2512_22697.coordDiagMat`, `Papers.arxiv_2512_22697.coordDiagMat_add`,
  `Papers.arxiv_2512_22697.spectralNorm_coordDiagMat_eq`,
  `Papers.arxiv_2512_22697.rank_diagonal_one_pos`: rectangular diagonal matrices and exact
  spectral norms.
* `Papers.arxiv_2512_22697.diagFullSVD`, `Papers.arxiv_2512_22697.eval_diagFullSVD`,
  `Papers.arxiv_2512_22697.isFullSVD_diagFullSVD`, `Papers.arxiv_2512_22697.truncDiagSVD`,
  `Papers.arxiv_2512_22697.isTruncatedCompactSVD_truncDiagSVD`,
  `Papers.arxiv_2512_22697.isRankCompactSVD_truncDiagSVD`: explicit `IsTruncatedCompactSVD`
  and `IsRankCompactSVD` model witnesses.
* `Papers.arxiv_2512_22697.uniformBoolMeasure`,
  `Papers.arxiv_2512_22697.integral_uniformBoolMeasure`,
  `Papers.arxiv_2512_22697.boolPiMeasure`, `Papers.arxiv_2512_22697.integral_coord_boolPi`,
  `Papers.arxiv_2512_22697.isIndepBoundedDisturbance_boolPi`: i.i.d. bounded Boolean-product
  disturbance witnesses for `IsIndepBoundedDisturbance`.

## Source correspondence

Supports the formal counterexamples backing the errata entries in
`README.md#formalization-notes` for `arXiv:2512.22697v1`.
-/

public section

namespace Papers.arxiv_2512_22697

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix

/-- Standard $m \times r$ coordinate frame $(e_1, \dots, e_r)$ for $r \le m$. -/
def coordBasis (m r : ℕ) (hr : r ≤ m) : Matrix (Fin m) (Fin r) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hr)

theorem coordBasis_def (m r : ℕ) (hr : r ≤ m) :
    coordBasis m r hr = (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE hr) := by rfl

@[simp] theorem coordBasis_apply {m r : ℕ} (hr : r ≤ m) (i : Fin m) (j : Fin r) :
    coordBasis m r hr i j = if i.1 = j.1 then 1 else 0 := by
  simp [coordBasis_def, Matrix.one_apply, Fin.ext_iff]

/-- Coordinate frames have orthonormal columns. -/
theorem isOrthonormalCols_coordBasis {m r : ℕ} (hr : r ≤ m) :
    (coordBasis m r hr).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hr i)]
  · simp [Matrix.one_apply, Fin.ext_iff]
  · intro a _ ha; simp [show a.1 ≠ i.1 from fun h ↦ ha (Fin.ext h)]
  · simp

/-- Overlap product between two standard coordinate frames of dimensions $k \le \ell \le n$. -/
theorem coordBasis_overlap {n ℓ k : ℕ} (hℓ : ℓ ≤ n) (hk : k ≤ n) (hkℓ : k ≤ ℓ) :
    (coordBasis n ℓ hℓ)ᵀ * coordBasis n k hk = coordBasis ℓ k hkℓ := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hℓ i)]
  · simp
  · intro a _ ha; simp [show a.1 ≠ i.1 from fun h ↦ ha (Fin.ext h)]
  · simp

/-- Exact rank and unit singular values of `coordBasis ℓ k hkℓ`. -/
theorem coordBasis_rank_and_sv {ℓ k : ℕ} (hkℓ : k ≤ ℓ) :
    (coordBasis ℓ k hkℓ).rank = k ∧ ∀ i : Fin k, (coordBasis ℓ k hkℓ).singularValue i.1 = 1 := by
  let D : Matrix.CompactSVD ℓ k k := ⟨coordBasis ℓ k hkℓ, fun _ ↦ 1, 1⟩
  have hV : (1 : Matrix (Fin k) (Fin k) ℝ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; simp
  have hD : IsRankCompactSVD D (coordBasis ℓ k hkℓ) := isRankCompactSVD_iff.mpr
    ⟨(Matrix.CompactSVD.isCompactSVD_def D _).mpr ⟨isOrthonormalCols_coordBasis hkℓ, hV,
      fun _ ↦ zero_le_one, by simp [D, Matrix.CompactSVD.eval_def, Matrix.diagonal_one]⟩,
      antitone_const, fun _ ↦ zero_lt_one⟩
  exact ⟨hD.rank_eq, fun i ↦ (hD.s_eq_singularValue i).symm⟩

/-- Rectangular $m \times d$ diagonal matrix with entries $f(i)$ when $i = j$. -/
def coordDiagMat (m d : ℕ) (f : ℕ → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then f i.1 else 0

theorem coordDiagMat_def (m d : ℕ) (f : ℕ → ℝ) :
    coordDiagMat m d f = Matrix.of fun i j ↦ if i.1 = j.1 then f i.1 else 0 := by rfl

@[simp] theorem coordDiagMat_apply (m d : ℕ) (f : ℕ → ℝ) (i : Fin m) (j : Fin d) :
    coordDiagMat m d f i j = if i.1 = j.1 then f i.1 else 0 := by rfl

/-- Additivity of rectangular diagonal matrices in the entry profile. -/
theorem coordDiagMat_add (m d : ℕ) (f g : ℕ → ℝ) :
    coordDiagMat m d f + coordDiagMat m d g = coordDiagMat m d (fun t ↦ f t + g t) := by
  ext i j; simp only [Matrix.add_apply, coordDiagMat_apply]; split_ifs <;> ring

/-- Canonical identity-basis `Matrix.FullSVD m d` with singular spectrum `s`. -/
def diagFullSVD (m d : ℕ) (s : Fin (min m d) → ℝ) : Matrix.FullSVD m d := ⟨1, s, 1⟩

theorem diagFullSVD_def (m d : ℕ) (s : Fin (min m d) → ℝ) :
    diagFullSVD m d s = ⟨1, s, 1⟩ := by rfl

@[simp] theorem diagFullSVD_U (m d : ℕ) (s : Fin (min m d) → ℝ) :
    (diagFullSVD m d s).U = 1 := by rfl

@[simp] theorem diagFullSVD_s (m d : ℕ) (s : Fin (min m d) → ℝ) :
    (diagFullSVD m d s).s = s := by rfl

@[simp] theorem diagFullSVD_V (m d : ℕ) (s : Fin (min m d) → ℝ) :
    (diagFullSVD m d s).V = 1 := by rfl

/-- Entrywise evaluation of `diagFullSVD m d s` as a rectangular diagonal matrix. -/
theorem eval_diagFullSVD (m d : ℕ) (s : Fin (min m d) → ℝ) :
    (diagFullSVD m d s).eval =
      coordDiagMat m d (fun t ↦ if ht : t < min m d then s ⟨t, ht⟩ else 0) := by
  ext i j
  simp only [Matrix.FullSVD.eval_def, diagFullSVD_U, diagFullSVD_s, diagFullSVD_V, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one, Matrix.FullSVD.sigmaMatrix_apply, coordDiagMat_apply]
  split_ifs with h1 h2
  · rfl
  · exfalso; exact h2 (Nat.lt_min.mpr ⟨i.2, h1 ▸ j.2⟩)
  · rfl

/-- Certification that `diagFullSVD m d s` is a valid `Matrix.FullSVD` of its evaluation. -/
theorem isFullSVD_diagFullSVD {m d : ℕ} {s : Fin (min m d) → ℝ}
    (hnn : ∀ i, 0 ≤ s i) (hant : Antitone s) :
    (diagFullSVD m d s).IsFullSVD (diagFullSVD m d s).eval :=
  (Matrix.FullSVD.isFullSVD_iff _ _).mpr
    ⟨Submonoid.one_mem _, Submonoid.one_mem _, hnn, hant, rfl⟩

/-- Rank-$r$ truncated `Matrix.CompactSVD m d r` extracted from `diagFullSVD m d s`. -/
def truncDiagSVD (m d r : ℕ) (hr : r ≤ min m d) (s : Fin (min m d) → ℝ) :
    Matrix.CompactSVD m d r :=
  ⟨coordBasis m r (hr.trans (min_le_left m d)), fun i ↦ s (Fin.castLE hr i),
    coordBasis d r (hr.trans (min_le_right m d))⟩

theorem truncDiagSVD_def (m d r : ℕ) (hr : r ≤ min m d) (s : Fin (min m d) → ℝ) :
    truncDiagSVD m d r hr s = ⟨coordBasis m r (hr.trans (min_le_left m d)),
      fun i ↦ s (Fin.castLE hr i), coordBasis d r (hr.trans (min_le_right m d))⟩ := by rfl

@[simp] theorem truncDiagSVD_U (m d r : ℕ) (hr : r ≤ min m d) (s : Fin (min m d) → ℝ) :
    (truncDiagSVD m d r hr s).U = coordBasis m r (hr.trans (min_le_left m d)) := by rfl

@[simp] theorem truncDiagSVD_s (m d r : ℕ) (hr : r ≤ min m d) (s : Fin (min m d) → ℝ) :
    (truncDiagSVD m d r hr s).s = fun i ↦ s (Fin.castLE hr i) := by rfl

@[simp] theorem truncDiagSVD_V (m d r : ℕ) (hr : r ≤ min m d) (s : Fin (min m d) → ℝ) :
    (truncDiagSVD m d r hr s).V = coordBasis d r (hr.trans (min_le_right m d)) := by rfl

/-- Certification that `truncDiagSVD` gives an `IsTruncatedCompactSVD` witness. -/
theorem isTruncatedCompactSVD_truncDiagSVD {m d r : ℕ} (hr : r ≤ min m d)
    {s : Fin (min m d) → ℝ} (hnn : ∀ i, 0 ≤ s i) (hant : Antitone s) :
    IsTruncatedCompactSVD (truncDiagSVD m d r hr s) (diagFullSVD m d s).eval :=
  isTruncatedCompactSVD_iff.mpr
    ⟨diagFullSVD m d s, hr, isFullSVD_diagFullSVD hnn hant, rfl, rfl, rfl⟩

private theorem eval_truncDiagSVD_eq_of_tail_zero {m d r : ℕ} (hr : r ≤ min m d)
    {s : Fin (min m d) → ℝ} (htail : ∀ j : Fin (min m d), r ≤ j.1 → s j = 0) :
    (truncDiagSVD m d r hr s).eval = (diagFullSVD m d s).eval := by
  rw [eval_diagFullSVD]; ext i j; rw [Matrix.CompactSVD.eval_apply]
  simp only [truncDiagSVD_U, truncDiagSVD_s, truncDiagSVD_V, coordBasis_apply,
    coordDiagMat_apply]
  by_cases hij : i.1 = j.1
  · simp only [hij, ↓reduceIte]
    by_cases hir : i.1 < r
    · have him : j.1 < min m d := hij ▸ lt_of_lt_of_le hir hr
      rw [Finset.sum_eq_single ⟨i.1, hir⟩]
      · simp only [hij, ↓reduceIte, mul_one, one_mul, Fin.castLE_mk]
        split_ifs
        rfl
      · intro a _ ha; simp [show j.1 ≠ a.1 from fun h ↦ ha (Fin.ext (hij.trans h).symm)]
      · simp
    · rw [Finset.sum_eq_zero]
      · split_ifs with him
        · exact (htail ⟨j.1, him⟩ (hij ▸ Nat.le_of_not_lt hir)).symm
        · rfl
      · intro a _; simp [show j.1 ≠ a.1 from fun h ↦ hir (hij ▸ h ▸ a.2)]
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hia : i.1 = a.1
    · simp [hia, show j.1 ≠ a.1 from fun h ↦ hij (hia.trans h.symm)]
    · simp [hia]

/-- Certification that `truncDiagSVD` gives an exact `IsRankCompactSVD` witness whenever tail
singular values vanish. -/
theorem isRankCompactSVD_truncDiagSVD {m d r : ℕ} (hr : r ≤ min m d)
    {s : Fin (min m d) → ℝ} (hant : Antitone s)
    (hpos : ∀ i : Fin r, 0 < s (Fin.castLE hr i))
    (htail : ∀ j : Fin (min m d), r ≤ j.1 → s j = 0) :
    IsRankCompactSVD (truncDiagSVD m d r hr s) (diagFullSVD m d s).eval := by
  refine isRankCompactSVD_iff.mpr ⟨?_, fun a b hab ↦ hant hab, hpos⟩
  rw [Matrix.CompactSVD.isCompactSVD_def]
  exact ⟨isOrthonormalCols_coordBasis _, isOrthonormalCols_coordBasis _,
    fun i ↦ (hpos i).le, (eval_truncDiagSVD_eq_of_tail_zero hr htail).symm⟩

/-- Exact spectral norm of a rectangular diagonal matrix `coordDiagMat m d f`. -/
theorem spectralNorm_coordDiagMat_eq {m d : ℕ} {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ t, t < min m d → |f t| ≤ M) {t₀ : ℕ} (ht₀m : t₀ < m) (ht₀d : t₀ < d)
    (heq : |f t₀| = M) :
    Matrix.spectralNorm (coordDiagMat m d f) = M := by
  refine le_antisymm ((Matrix.spectralNorm_le_iff hM).mpr fun x ↦ ?_) ?_
  · have hsq : ‖(coordDiagMat m d f).toEuclideanLin x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      have hcoord : ∀ i : Fin m, ((coordDiagMat m d f).toEuclideanLin x).ofLp i =
          if hid : i.1 < d then f i.1 * x.ofLp ⟨i.1, hid⟩ else 0 := fun i ↦ by
        change (coordDiagMat m d f *ᵥ x.ofLp) i = _; rw [Matrix.mulVec, dotProduct]
        by_cases hid : i.1 < d
        · simp only [hid, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i.1, hid⟩]
          · simp
          · intro j _ hj
            simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
          · simp
        · simp only [hid, ↓reduceDIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [show i.1 ≠ j.1 from fun h ↦ hid (h ▸ j.2)]
      calc ∑ i : Fin m, ‖((coordDiagMat m d f).toEuclideanLin x).ofLp i‖ ^ 2
          = ∑ i : Fin m, if hid : i.1 < d then (f i.1 * x.ofLp ⟨i.1, hid⟩) ^ 2 else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [hcoord i]; split_ifs
              · rw [Real.norm_eq_abs, sq_abs]
              · simp
        _ ≤ ∑ i : Fin m, if hid : i.1 < d then M ^ 2 * ‖x.ofLp ⟨i.1, hid⟩‖ ^ 2 else 0 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_; split_ifs with hid
            · rw [mul_pow, Real.norm_eq_abs, sq_abs]
              exact mul_le_mul_of_nonneg_right
                (sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hle i.1 (Nat.lt_min.mpr ⟨i.2, hid⟩)))
                (sq_nonneg _)
            · exact le_rfl
        _ = ∑ i : Fin m, ∑ j : Fin d, if i.1 = j.1 then M ^ 2 * ‖x.ofLp j‖ ^ 2 else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              by_cases hid : i.1 < d
              · simp only [hid, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨i.1, hid⟩]
                · simp
                · intro j _ hj; simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
                · simp
              · simp only [hid, ↓reduceDIte]
                exact (Finset.sum_eq_zero fun j _ ↦ by
                  simp [show i.1 ≠ j.1 from fun h ↦ hid (h ▸ j.2)]).symm
        _ = ∑ j : Fin d, ∑ i : Fin m, if i.1 = j.1 then M ^ 2 * ‖x.ofLp j‖ ^ 2 else 0 :=
            Finset.sum_comm
        _ ≤ ∑ j : Fin d, M ^ 2 * ‖x.ofLp j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            by_cases hjm : j.1 < m
            · rw [Finset.sum_eq_single ⟨j.1, hjm⟩]
              · simp
              · intro i _ hi; simp [show i.1 ≠ j.1 from fun h ↦ hi (Fin.ext h)]
              · simp
            · rw [Finset.sum_eq_zero fun i _ ↦ by
                simp [show i.1 ≠ j.1 from fun h ↦ hjm (h ▸ i.2)]]
              positivity
    exact nonneg_le_nonneg_of_sq_le_sq
      (mul_nonneg hM (norm_nonneg x)) (by simpa only [sq] using hsq)
  · let e : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j : Fin d ↦ if j = ⟨t₀, ht₀d⟩ then (1 : ℝ) else 0)
    have he_norm : ‖e‖ = 1 := by
      have hsq1 : ‖e‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨t₀, ht₀d⟩]
        · simp [e]
        · intro j _ hj; simp [e, hj]
        · simp
      nlinarith [norm_nonneg e]
    have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm (coordDiagMat m d f) e
    rw [he_norm, mul_one] at h1
    have hc : ((coordDiagMat m d f).toEuclideanLin e).ofLp ⟨t₀, ht₀m⟩ = f t₀ := by
      change (coordDiagMat m d f *ᵥ e.ofLp) ⟨t₀, ht₀m⟩ = f t₀
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨t₀, ht₀d⟩]
      · simp [e]
      · intro j _ hj; simp [e, hj]
      · simp
    have hsq : M ^ 2 ≤ ‖(coordDiagMat m d f).toEuclideanLin e‖ ^ 2 := by
      rw [← heq, EuclideanSpace.norm_sq_eq, ← hc, ← Real.norm_eq_abs]
      exact Finset.single_le_sum
        (f := fun i : Fin m ↦ ‖((coordDiagMat m d f).toEuclideanLin e).ofLp i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨t₀, ht₀m⟩ : Fin m))
    exact (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)).trans h1

/-- Rank of a $1 \times 1$ positive diagonal matrix is $1$. -/
theorem rank_diagonal_one_pos {c : ℝ} (hc : 0 < c) :
    (Matrix.diagonal (fun _ : Fin 1 ↦ c)).rank = 1 := by
  let D : Matrix.CompactSVD 1 1 1 := ⟨1, fun _ ↦ c, 1⟩
  have hD : IsRankCompactSVD D (Matrix.diagonal (fun _ : Fin 1 ↦ c)) := isRankCompactSVD_iff.mpr
    ⟨(Matrix.CompactSVD.isCompactSVD_iff D _).mpr ⟨by simp [D], by simp [D], fun _ ↦ hc.le,
      by simp [D, Matrix.CompactSVD.eval_def]⟩, antitone_const, fun _ ↦ hc⟩
  exact hD.rank_eq

/-- Symmetric Rademacher/Bernoulli measure assigning weight $1 / 2$ each to `true` and `false`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

theorem uniformBoolMeasure_def : uniformBoolMeasure =
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

instance instIsProbUniformBool : IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

/-- Expectation identity over `uniformBoolMeasure`. -/
theorem integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (f true + f false) / 2 := by
  have hne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have ht : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp [Real.eNorm_eq_ofReal_abs])).smul_measure hne
  have hf : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp [Real.eNorm_eq_ofReal_abs])).smul_measure hne
  rw [uniformBoolMeasure_def, integral_add_measure ht hf, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]; ring

/-- Product fair-coin measure on `Fin n → Bool`. -/
noncomputable def boolPiMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ uniformBoolMeasure

theorem boolPiMeasure_def (n : ℕ) :
    boolPiMeasure n = Measure.pi fun _ : Fin n ↦ uniformBoolMeasure := by rfl

instance instIsProbBoolPi (n : ℕ) : IsProbabilityMeasure (boolPiMeasure n) := by
  rw [boolPiMeasure_def]; infer_instance

/-- Coordinate marginal expectation under `boolPiMeasure n`. -/
theorem integral_coord_boolPi {n : ℕ} (g : Bool → ℝ) (i : Fin n) :
    ∫ ω, g (ω i) ∂boolPiMeasure n = (g true + g false) / 2 := by
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ uniformBoolMeasure) i
  have h1 : ∫ b, g b ∂uniformBoolMeasure =
      ∫ ω, g (Function.eval i ω) ∂Measure.pi fun _ : Fin n ↦ uniformBoolMeasure := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map (measurable_pi_apply i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable
  change ∫ ω, g (Function.eval i ω) ∂boolPiMeasure n = _
  rw [boolPiMeasure_def, ← integral_uniformBoolMeasure]
  exact h1.symm

/-- Certification that any coordinatewise bounded function of `boolPiMeasure n` satisfies
`IsIndepBoundedDisturbance`. -/
theorem isIndepBoundedDisturbance_boolPi (n : ℕ) (g : Bool → ℝ) {σBar : ℝ}
    (hσ : 0 ≤ σBar) (hsq : (g true ^ 2 + g false ^ 2) / 2 ≤ σBar ^ 2) :
    IsIndepBoundedDisturbance (boolPiMeasure n)
      (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ g (ω i))) σBar := by
  rw [isIndepBoundedDisturbance_iff]
  have hmg : Measurable g := Measurable.of_discrete
  refine ⟨inferInstance, hσ, ?_, ?_, fun i ↦ ?_⟩
  · simpa [boolPiMeasure_def] using
      iIndepFun_pi (μ := fun _ : Fin n ↦ uniformBoolMeasure) (fun _ ↦ hmg.aemeasurable)
  · exact fun i ↦ MemLp.of_bound (hmg.comp (measurable_pi_apply i)).aestronglyMeasurable
      (|g true| + |g false|) (Filter.Eventually.of_forall fun ω ↦ by
        cases hω : ω i <;> simp only [hω, Real.norm_eq_abs]
        · linarith [abs_nonneg (g true), abs_nonneg (g false)]
        · linarith [abs_nonneg (g true), abs_nonneg (g false)])
  · simpa [integral_coord_boolPi (fun b ↦ g b ^ 2) i] using hsq

end Papers.arxiv_2512_22697
