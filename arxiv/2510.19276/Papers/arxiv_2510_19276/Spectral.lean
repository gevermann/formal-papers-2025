module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Aalok Thakkar, "Stochastic
   Languages at Sub-stochastic Cost", arXiv:2510.19276, https://arxiv.org/abs/2510.19276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Spectral Radius, M-Matrix Criterion, and Neumann Series for Nonnegative Matrices

Self-contained spectral-radius and Neumann-series machinery for finite entrywise nonnegative real
matrices, built directly on `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.{Positive,Nonnegative}`.

## Main definitions

* `Papers.arxiv_2510_19276.matrixSpectralRadius`: the real spectral radius
  `ρ(A) = (spectralRadius ℂ (A.map Complex.ofReal)).toReal`.

## Main results

* `matrixSpectralRadius_eq_of_mulVec_eq_smul`: positive right eigenvector characterizes `ρ(A)`.
* `matrixSpectralRadius_lt_one_of_pow_rowSum_lt`: row sums of `A ^ N` strictly below `1` imply
  `ρ(A) < 1`.
* `matrixSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg`: nonnegative resolvent contraction.
* `matrixSpectralRadius_lt_one_iff_inv_nonneg`: M-matrix characterization
  `ρ(A) < 1 ↔ (1 - A).det ≠ 0 ∧ ∀ i j, 0 ≤ (1 - A)⁻¹ i j`.
* `hasSum_pow_apply_of_matrixSpectralRadius_lt_one`: entrywise Neumann series
  `HasSum (fun k ↦ (A ^ k) i j) ((1 - A)⁻¹ i j)`.
* `pow_le_inv_one_sub_of_nonneg`: entrywise bound `(A ^ k) i j ≤ (1 - A)⁻¹ i j`.
-/

public section

namespace Papers.arxiv_2510_19276

open Filter Finset Matrix Topology
open scoped BigOperators

section NonnegativeMatrixSpectral

variable {n : Type*} [Fintype n]

/-- Entrywise nonnegativity is preserved by matrix multiplication. -/
private theorem mul_nonneg_of_nonneg {A B : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) (i j : n) :
    0 ≤ (A * B) i j :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

/-- Entrywise nonnegativity is preserved by matrix powers. -/
theorem pow_nonneg_of_nonneg [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : n) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact mul_nonneg_of_nonneg (fun a b ↦ ih a b) hA i j

/-- The real spectral radius `ρ(A) = (spectralRadius ℂ (A.map Complex.ofReal)).toReal` of a real
square matrix `A`. -/
noncomputable def matrixSpectralRadius (A : Matrix n n ℝ) : ℝ :=
  (spectralRadius ℂ (A.map Complex.ofReal)).toReal

/-- Nonnegativity of `matrixSpectralRadius`. -/
theorem matrixSpectralRadius_nonneg (A : Matrix n n ℝ) : 0 ≤ matrixSpectralRadius A :=
  ENNReal.toReal_nonneg

/-- For a nonnegative matrix with a strictly positive right eigenvector `v > 0` for `r ≥ 0`,
`matrixSpectralRadius A = r`. -/
theorem matrixSpectralRadius_eq_of_mulVec_eq_smul [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} (hr : 0 ≤ r) {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : A *ᵥ v = r • v) : matrixSpectralRadius A = r := by
  rw [matrixSpectralRadius, Matrix.spectralRadius_eq_of_mulVec_eq_smul hA hv hAv,
    ENNReal.toReal_ofReal hr]

/-- If a nonnegative matrix `A` has some power `A ^ N` with all row sums strictly below `1`, then
`matrixSpectralRadius A < 1`. -/
theorem matrixSpectralRadius_lt_one_of_pow_rowSum_lt [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {N : ℕ} (hrow : ∀ i : n, ∑ j : n, (A ^ N) i j < 1) :
    matrixSpectralRadius A < 1 := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · rw [matrixSpectralRadius, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
    exact zero_lt_one
  · obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hr_eq : matrixSpectralRadius A = r := by
      rw [matrixSpectralRadius, hρ, ENNReal.toReal_ofReal hr0]
    rw [hr_eq]
    have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = r ^ k • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, pow_succ]
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have hvi₀ : 0 < v i₀ := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
      exact lt_of_lt_of_le ((hv0 j₀).lt_of_ne' hj₀) (hi₀_max j₀ (Finset.mem_univ j₀))
    have hle : r ^ N * v i₀ ≤ (∑ j : n, (A ^ N) i₀ j) * v i₀ := by
      have h1 := congr_fun (hpow N) i₀
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at h1
      rw [← h1, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j))
          (pow_nonneg_of_nonneg hA N i₀ j)
    have hlt : r ^ N * v i₀ < 1 * v i₀ :=
      lt_of_le_of_lt hle (mul_lt_mul_of_pos_right (hrow i₀) hvi₀)
    have hrN : r ^ N < 1 := by nlinarith
    by_contra hge
    push Not at hge
    linarith [one_le_pow₀ hge (n := N)]

private theorem tendsto_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun N ↦ ∑ i : ι, f i N) atTop (𝓝 (∑ i : ι, l i)) := by
  classical
  have hgen : ∀ s : Finset ι, Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, l i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hgen Finset.univ

/-- Elementary Neumann series when every row sum of nonnegative `B` is at most `θ < 1`. -/
private theorem hasSum_pow_of_rowSum_le [DecidableEq n] {B : Matrix n n ℝ}
    (hB : ∀ i j, 0 ≤ B i j) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hrow : ∀ i : n, ∑ j : n, B i j ≤ θ) :
    (1 - B).det ≠ 0 ∧ (∀ i j, 0 ≤ (1 - B)⁻¹ i j) ∧
      ∀ i j, HasSum (fun k : ℕ ↦ (B ^ k) i j) ((1 - B)⁻¹ i j) := by
  have hrow_pow : ∀ (k : ℕ) (i : n), ∑ j : n, (B ^ k) i j ≤ θ ^ k := fun k ↦ by
    induction k with
    | zero =>
      intro i
      simp [pow_zero, Matrix.one_apply]
    | succ k ih =>
      intro i
      rw [pow_succ', pow_succ']
      calc ∑ j : n, (B * B ^ k) i j
          = ∑ r : n, B i r * ∑ j : n, (B ^ k) r j := by
            simp_rw [Matrix.mul_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.mul_sum]
        _ ≤ ∑ r : n, B i r * θ ^ k :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (ih r) (hB i r)
        _ = (∑ r : n, B i r) * θ ^ k := (Finset.sum_mul _ _ _).symm
        _ ≤ θ * θ ^ k := mul_le_mul_of_nonneg_right (hrow i) (pow_nonneg hθ0 k)
  have hentry_le : ∀ (k : ℕ) (i j : n), (B ^ k) i j ≤ θ ^ k := fun k i j ↦
    le_trans (Finset.single_le_sum (fun r _ ↦ pow_nonneg_of_nonneg hB k i r) (Finset.mem_univ j))
      (hrow_pow k i)
  have hsum_ij : ∀ i j : n, Summable (fun k : ℕ ↦ (B ^ k) i j) := fun i j ↦
    Summable.of_nonneg_of_le (fun k ↦ pow_nonneg_of_nonneg hB k i j) (fun k ↦ hentry_le k i j)
      (summable_geometric_of_lt_one hθ0 hθ1)
  let U : Matrix n n ℝ := Matrix.of fun i j ↦ ∑' k : ℕ, (B ^ k) i j
  have hU_nn : ∀ i j, 0 ≤ U i j := fun i j ↦ tsum_nonneg fun k ↦ pow_nonneg_of_nonneg hB k i j
  have htel : ∀ N : ℕ, (1 - B) * ∑ k ∈ Finset.range N, B ^ k = 1 - B ^ N := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have h1BU : (1 - B) * U = 1 := by
    ext i j
    have hlhs : Tendsto (fun N : ℕ ↦ ((1 - B) * ∑ k ∈ Finset.range N, B ^ k) i j)
        atTop (𝓝 (((1 - B) * U) i j)) := by
      simp_rw [Matrix.mul_apply, Matrix.sum_apply]
      exact tendsto_sum_univ fun r ↦
        (hsum_ij r j).hasSum.tendsto_sum_nat.const_mul ((1 - B) i r)
    have hrhs : Tendsto (fun N : ℕ ↦ (1 - B ^ N) i j) atTop (𝓝 ((1 : Matrix n n ℝ) i j)) := by
      have hBN0 : Tendsto (fun N : ℕ ↦ (B ^ N) i j) atTop (𝓝 0) :=
        squeeze_zero (fun N ↦ pow_nonneg_of_nonneg hB N i j) (fun N ↦ hentry_le N i j)
          (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1)
      simpa [sub_zero] using tendsto_const_nhds.sub hBN0
    simp_rw [htel] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hdet : (1 - B).det ≠ 0 := by
    intro h0
    have hmul := congrArg Matrix.det h1BU
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hmul
    exact zero_ne_one hmul
  have hinv_eq : (1 - B)⁻¹ = U := by
    have hu : IsUnit (1 - B).det := isUnit_iff_ne_zero.mpr hdet
    calc (1 - B)⁻¹ = (1 - B)⁻¹ * ((1 - B) * U) := by rw [h1BU, Matrix.mul_one]
      _ = U := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  exact ⟨hdet, fun i j ↦ hinv_eq.symm ▸ hU_nn i j, fun i j ↦ hinv_eq.symm ▸ (hsum_ij i j).hasSum⟩

/-- If `A ≥ 0` and `matrixSpectralRadius A < 1`, then `(t • 1 - A).det ≠ 0` for every real `t ≥ 1`.
-/
theorem det_smul_one_sub_ne_zero_of_matrixSpectralRadius_lt_one [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : matrixSpectralRadius A < 1) {t : ℝ} (ht : 1 ≤ t) :
    (t • (1 : Matrix n n ℝ) - A).det ≠ 0 := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Matrix.det_isEmpty]
  · intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hAv : A *ᵥ v = t • v := by
      rw [sub_mulVec, Matrix.smul_mulVec, one_mulVec, sub_eq_zero] at hv0
      exact hv0.symm
    let z : n → ℂ := fun i ↦ (v i : ℂ)
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hv_ne
      ext i
      exact Complex.ofReal_eq_zero.mp (congr_fun h0 i)
    have hAz : (A.map Complex.ofReal) *ᵥ z = (t : ℂ) • z := by
      ext i
      have hi := congr_fun hAv i
      simp only [mulVec, dotProduct, Matrix.map_apply, z, Pi.smul_apply, smul_eq_mul] at hi ⊢
      exact_mod_cast hi
    have hmem : (t : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
      rw [spectrum.mem_iff]
      intro hu
      rw [Algebra.algebraMap_eq_smul_one] at hu
      have hdetC : IsUnit ((t : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hu
      have h0 : ((t : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) *ᵥ z = 0 := by
        rw [sub_mulVec, Matrix.smul_mulVec, one_mulVec, hAz, sub_self]
      have hz0 : z = 0 := by
        by_contra hnz
        exact (isUnit_iff_ne_zero.mp hdetC) (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hnz, h0⟩)
      exact hz_ne hz0
    obtain ⟨r, hr0, hρ, _⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hr_eq : matrixSpectralRadius A = r := by
      rw [matrixSpectralRadius, hρ, ENNReal.toReal_ofReal hr0]
    have hle : (‖(t : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (A.map Complex.ofReal)) ↦ (‖z‖₊ : ENNReal))
        (t : ℂ) hmem
    rw [hρ] at hle
    have ht0 : 0 ≤ t := le_trans zero_le_one ht
    have ht_le_r : t ≤ r := by
      have hnorm : (‖(t : ℂ)‖₊ : ENNReal) = ENNReal.ofReal t := by
        rw [Complex.nnNorm_real, Real.nnNorm_of_nonneg ht0, ENNReal.ofReal_eq_coe_nnreal ht0]
      rw [hnorm] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hr0).mp hle
    linarith

/-- If `A ≥ 0` and `matrixSpectralRadius A < 1`, then `(1 - A).det ≠ 0`. -/
theorem det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : matrixSpectralRadius A < 1) : (1 - A).det ≠ 0 := by
  simpa using det_smul_one_sub_ne_zero_of_matrixSpectralRadius_lt_one hA hr le_rfl

/-- If `A ≥ 0` and `matrixSpectralRadius A < 1`, then `(1 - A)⁻¹` is entrywise nonnegative
(proved via continuation along `t ∈ [1, T]` without Gelfand's formula). -/
private theorem inv_nonneg_of_matrixSpectralRadius_lt_one [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : matrixSpectralRadius A < 1) :
    ∀ i j, 0 ≤ (1 - A)⁻¹ i j := by
  let T : ℝ := 2 + ∑ i : n, ∑ j : n, A i j
  have hT_ge : 2 ≤ T := by
    dsimp only [T]
    have hsum : 0 ≤ ∑ i : n, ∑ j : n, A i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j
    linarith
  have hT_pos : 0 < T := by linarith
  let S : Set ℝ :=
    { t : ℝ | t ∈ Set.Icc (1 : ℝ) T ∧ ∀ i j, 0 ≤ (t • (1 : Matrix n n ℝ) - A)⁻¹ i j }
  have hTS : T ∈ S := by
    refine ⟨⟨by linarith, le_rfl⟩, ?_⟩
    let B : Matrix n n ℝ := T⁻¹ • A
    have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ mul_nonneg (inv_nonneg.mpr hT_pos.le) (hA i j)
    let θ : ℝ := (T - 1) / T
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hT_pos.le
    have hθ1 : θ < 1 := (div_lt_one hT_pos).mpr (by linarith)
    have hrow : ∀ i : n, ∑ j : n, B i j ≤ θ := fun i ↦ by
      have h1 : ∑ j : n, A i j ≤ T - 1 := by
        have hsub : ∑ j : n, A i j ≤ ∑ r : n, ∑ j : n, A r j :=
          Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ hA r j) (Finset.mem_univ i)
        dsimp only [T]; linarith
      calc ∑ j : n, B i j = T⁻¹ * ∑ j : n, A i j := by
            simp only [B, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        _ ≤ T⁻¹ * (T - 1) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hT_pos.le)
        _ = θ := by dsimp only [θ]; ring
    obtain ⟨hdetB, hinvB, _⟩ := hasSum_pow_of_rowSum_le hBnn hθ0 hθ1 hrow
    have hdetT : IsUnit (T • (1 : Matrix n n ℝ) - A).det :=
      isUnit_iff_ne_zero.mpr (det_smul_one_sub_ne_zero_of_matrixSpectralRadius_lt_one hA hr
        (by linarith))
    have hmul : (T • (1 : Matrix n n ℝ) - A) * (T⁻¹ • (1 - B)⁻¹) = 1 := by
      have hfac : T • (1 : Matrix n n ℝ) - A = T • (1 - B) := by
        dsimp only [B]
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hT_pos.ne', one_smul]
      rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hT_pos.ne', one_smul]
      exact Matrix.mul_nonsing_inv (1 - B) (isUnit_iff_ne_zero.mpr hdetB)
    have hinvT : (T • (1 : Matrix n n ℝ) - A)⁻¹ = T⁻¹ • (1 - B)⁻¹ := by
      calc (T • (1 : Matrix n n ℝ) - A)⁻¹
          = (T • (1 : Matrix n n ℝ) - A)⁻¹ * ((T • (1 : Matrix n n ℝ) - A) *
              (T⁻¹ • (1 - B)⁻¹)) := by rw [hmul, Matrix.mul_one]
        _ = T⁻¹ • (1 - B)⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mul]
    intro i j
    rw [hinvT, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hT_pos.le) (hinvB i j)
  have hS_closed : IsClosed S := by
    have hcont_mat : Continuous (fun t : ℝ ↦ t • (1 : Matrix n n ℝ) - A) :=
      (continuous_id.smul continuous_const).sub continuous_const
    have hcont_det : Continuous (fun t : ℝ ↦ (t • (1 : Matrix n n ℝ) - A).det) :=
      hcont_mat.matrix_det
    have hcont_adj_ij : ∀ i j : n,
        Continuous (fun t : ℝ ↦ (t • (1 : Matrix n n ℝ) - A).adjugate i j) := fun i j ↦ by
      simp_rw [Matrix.adjugate_apply]
      refine Continuous.matrix_det ?_
      apply continuous_matrix
      intro r c
      change Continuous (fun t : ℝ ↦
        Matrix.updateRow (t • (1 : Matrix n n ℝ) - A) j (Pi.single i 1) r c)
      by_cases hrj : r = j
      · subst hrj
        simp only [Matrix.updateRow_self]
        exact continuous_const
      · simp only [Matrix.updateRow_ne hrj]
        exact ((continuous_apply c).comp ((continuous_apply r).comp hcont_mat))
    have hcont_inv_ij : ∀ i j : n,
        ContinuousOn (fun t : ℝ ↦ (t • (1 : Matrix n n ℝ) - A)⁻¹ i j) (Set.Icc 1 T) := by
      intro i j t ht
      have hne : (t • (1 : Matrix n n ℝ) - A).det ≠ 0 :=
        det_smul_one_sub_ne_zero_of_matrixSpectralRadius_lt_one hA hr ht.1
      have h1 : ContinuousAt (fun s : ℝ ↦ ((s • (1 : Matrix n n ℝ) - A).det)⁻¹ *
          (s • (1 : Matrix n n ℝ) - A).adjugate i j) t :=
        (hcont_det.continuousAt.inv₀ hne).mul (hcont_adj_ij i j).continuousAt
      have heq : (fun s : ℝ ↦ (s • (1 : Matrix n n ℝ) - A)⁻¹ i j) =
          fun s : ℝ ↦ ((s • (1 : Matrix n n ℝ) - A).det)⁻¹ *
            (s • (1 : Matrix n n ℝ) - A).adjugate i j := by
        ext s
        rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      rw [heq]
      exact h1.continuousWithinAt
    have hSeq : S = Set.Icc 1 T ∩ ⋂ (i : n) (j : n),
        { t ∈ Set.Icc 1 T | 0 ≤ (t • (1 : Matrix n n ℝ) - A)⁻¹ i j } := by
      ext t
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, fun i j ↦ ⟨ht, h i j⟩⟩, fun ⟨ht, h⟩ ↦ ⟨ht, fun i j ↦ (h i j).2⟩⟩
    rw [hSeq]
    refine isClosed_Icc.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    exact (hcont_inv_ij i j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨T, hTS⟩
  have hS_bdd : BddBelow S := ⟨1, fun _ ht ↦ ht.1.1⟩
  let t0 : ℝ := sInf S
  have ht0_mem : t0 ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht0_eq : t0 = 1 := by
    by_contra hne
    have ht0_gt : 1 < t0 := lt_of_le_of_ne ht0_mem.1.1 (Ne.symm hne)
    let U0 : Matrix n n ℝ := (t0 • (1 : Matrix n n ℝ) - A)⁻¹
    have hU0_nn : ∀ i j, 0 ≤ U0 i j := ht0_mem.2
    let M0 : ℝ := 1 + ∑ i : n, ∑ j : n, U0 i j
    have hM0_ge : 1 ≤ M0 := by
      dsimp only [M0]
      have hsum : 0 ≤ ∑ i : n, ∑ j : n, U0 i j :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hU0_nn i j
      linarith
    have hM0_pos : 0 < M0 := by linarith
    let δ : ℝ := min ((t0 - 1) / 2) (1 / (2 * M0))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ_le1 : δ ≤ (t0 - 1) / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ 1 / (2 * M0) := min_le_right _ _
    let s : ℝ := t0 - δ
    have hs_ge1 : 1 ≤ s := by dsimp only [s]; linarith
    have hs_lt : s < t0 := by dsimp only [s]; linarith
    have hs_leT : s ≤ T := le_trans hs_lt.le ht0_mem.1.2
    let B : Matrix n n ℝ := δ • U0
    have hBnn : ∀ i j, 0 ≤ B i j := fun i j ↦ mul_nonneg hδ_pos.le (hU0_nn i j)
    have hBrow : ∀ i : n, ∑ j : n, B i j ≤ 1 / 2 := fun i ↦ by
      have h1 : ∑ j : n, U0 i j ≤ M0 := by
        have hsub : ∑ j : n, U0 i j ≤ ∑ r : n, ∑ j : n, U0 r j :=
          Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ hU0_nn r j)
            (Finset.mem_univ i)
        dsimp only [M0]; linarith
      calc ∑ j : n, B i j = δ * ∑ j : n, U0 i j := by
            simp only [B, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        _ ≤ (1 / (2 * M0)) * M0 :=
            mul_le_mul hδ_le2 h1 (Finset.sum_nonneg fun j _ ↦ hU0_nn i j) (by positivity)
        _ = 1 / 2 := by field_simp [hM0_pos.ne']
    obtain ⟨hdetB, hinvB, _⟩ := hasSum_pow_of_rowSum_le hBnn (by norm_num) (by norm_num) hBrow
    have hdet_t0 : IsUnit (t0 • (1 : Matrix n n ℝ) - A).det :=
      isUnit_iff_ne_zero.mpr (det_smul_one_sub_ne_zero_of_matrixSpectralRadius_lt_one hA hr
        ht0_mem.1.1)
    have hdet_s : IsUnit (s • (1 : Matrix n n ℝ) - A).det :=
      isUnit_iff_ne_zero.mpr (det_smul_one_sub_ne_zero_of_matrixSpectralRadius_lt_one hA hr hs_ge1)
    have hfac : s • (1 : Matrix n n ℝ) - A = (t0 • (1 : Matrix n n ℝ) - A) * (1 - B) := by
      dsimp only [s, B, U0]
      rw [mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hdet_t0, sub_smul]
      abel
    have hprod : (s • (1 : Matrix n n ℝ) - A) * ((1 - B)⁻¹ * U0) = 1 := by
      rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - B),
        Matrix.mul_nonsing_inv (1 - B) (isUnit_iff_ne_zero.mpr hdetB), Matrix.one_mul]
      exact Matrix.mul_nonsing_inv _ hdet_t0
    have hinv_s : (s • (1 : Matrix n n ℝ) - A)⁻¹ = (1 - B)⁻¹ * U0 := by
      calc (s • (1 : Matrix n n ℝ) - A)⁻¹
          = (s • (1 : Matrix n n ℝ) - A)⁻¹ * ((s • (1 : Matrix n n ℝ) - A) *
              ((1 - B)⁻¹ * U0)) := by rw [hprod, Matrix.mul_one]
        _ = (1 - B)⁻¹ * U0 := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_s, Matrix.one_mul]
    have hs_mem : s ∈ S :=
      ⟨⟨hs_ge1, hs_leT⟩, fun i j ↦ hinv_s.symm ▸ mul_nonneg_of_nonneg hinvB hU0_nn i j⟩
    exact absurd (csInf_le hS_bdd hs_mem) (not_le.mpr hs_lt)
  have h1S : (1 : ℝ) ∈ S := ht0_eq ▸ ht0_mem
  simpa using h1S.2

/-- **Nonnegative resolvent spectral contraction**: if `A, U ≥ 0` and `(1 - A) * U = 1`, then
`matrixSpectralRadius A < 1`. -/
theorem matrixSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg [DecidableEq n]
    {A U : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAU : (1 - A) * U = 1)
    (hU : ∀ i j, 0 ≤ U i j) : matrixSpectralRadius A < 1 := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · rw [matrixSpectralRadius, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
    exact zero_lt_one
  · obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hr_eq : matrixSpectralRadius A = r := by
      rw [matrixSpectralRadius, hρ, ENNReal.toReal_ofReal hr0]
    rw [hr_eq]
    have hv_eq : v = (1 - r) • (U *ᵥ v) := by
      calc v = (U * (1 - A)) *ᵥ v := by rw [mul_eq_one_comm.mp hAU, one_mulVec]
        _ = U *ᵥ ((1 - r) • v) := by
            rw [← mulVec_mulVec, sub_mulVec, one_mulVec, hAv, sub_smul, one_smul]
        _ = (1 - r) • (U *ᵥ v) := mulVec_smul U (1 - r) v
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    have hvi₀ : 0 < v i₀ := (hv0 i₀).lt_of_ne' hi₀
    have hUv_nn : 0 ≤ (U *ᵥ v) i₀ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hU i₀ j) (hv0 j)
    have hi₀_eq : v i₀ = (1 - r) * (U *ᵥ v) i₀ := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congr_fun hv_eq i₀
    by_contra hge
    push Not at hge
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hUv_nn]

/-- **M-matrix spectral characterization**: for an entrywise nonnegative real matrix `A`,
`matrixSpectralRadius A < 1` if and only if `(1 - A)` is invertible and `(1 - A)⁻¹` is entrywise
nonnegative. -/
theorem matrixSpectralRadius_lt_one_iff_inv_nonneg [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    matrixSpectralRadius A < 1 ↔ (1 - A).det ≠ 0 ∧ ∀ i j, 0 ≤ (1 - A)⁻¹ i j :=
  ⟨fun hr ↦ ⟨det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one hA hr,
      inv_nonneg_of_matrixSpectralRadius_lt_one hA hr⟩,
    fun ⟨hdet, hinv⟩ ↦ matrixSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg hA
      (Matrix.mul_nonsing_inv (1 - A) (isUnit_iff_ne_zero.mpr hdet)) hinv⟩

/-- **Entrywise Neumann series** for any entrywise nonnegative matrix with
`matrixSpectralRadius A < 1`. -/
theorem hasSum_pow_apply_of_matrixSpectralRadius_lt_one [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : matrixSpectralRadius A < 1) (i j : n) :
    HasSum (fun k : ℕ ↦ (A ^ k) i j) ((1 - A)⁻¹ i j) := by
  obtain ⟨hdet, hinv_nn⟩ := (matrixSpectralRadius_lt_one_iff_inv_nonneg hA).mp hr
  have hUdet : IsUnit (1 - A).det := isUnit_iff_ne_zero.mpr hdet
  have h1U : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - A) hUdet
  have hU_eq : (1 - A)⁻¹ = 1 + A * (1 - A)⁻¹ := by
    rw [sub_mul, Matrix.one_mul] at h1U
    exact eq_add_of_sub_eq h1U
  let v : n → ℝ := (1 - A)⁻¹ *ᵥ (fun _ ↦ 1)
  have hv_ge1 : ∀ r : n, 1 ≤ v r := fun r ↦ by
    dsimp only [v]
    simp only [mulVec, dotProduct, mul_one]
    have hdiag : (1 : ℝ) ≤ (1 - A)⁻¹ r r := by
      rw [hU_eq, Matrix.add_apply, Matrix.one_apply_eq]
      linarith [mul_nonneg_of_nonneg hA hinv_nn r r]
    exact hdiag.trans (Finset.single_le_sum (fun c _ ↦ hinv_nn r c) (Finset.mem_univ r))
  have hv_pos : ∀ r : n, 0 < v r := fun r ↦ lt_of_lt_of_le zero_lt_one (hv_ge1 r)
  have hAv : A *ᵥ v = fun r ↦ v r - 1 := by
    have h1 : (1 - A) *ᵥ v = fun _ ↦ 1 := by
      dsimp only [v]; rw [mulVec_mulVec, h1U, one_mulVec]
    ext r
    have hr1 := congr_fun h1 r
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply] at hr1
    linarith
  let B : Matrix n n ℝ := diagonal (fun r ↦ (v r)⁻¹) * A * diagonal v
  have hB_apply : ∀ r c, B r c = (v r)⁻¹ * A r c * v c := fun r c ↦ by
    dsimp only [B]; rw [Matrix.mul_assoc, diagonal_mul, mul_diagonal]; ring
  have hBnn : ∀ r c, 0 ≤ B r c := fun r c ↦ by
    rw [hB_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hv_pos r).le) (hA r c)) (hv_pos c).le
  let Mv : ℝ := 1 + ∑ r : n, v r
  have hMv_ge1 : 1 ≤ Mv := by
    dsimp only [Mv]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ (hv_pos r).le]
  have hMv_pos : 0 < Mv := by linarith
  let θ : ℝ := 1 - Mv⁻¹
  have hθ0 : 0 ≤ θ := by
    dsimp only [θ]; linarith [inv_le_one_of_one_le₀ hMv_ge1]
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith [inv_pos.mpr hMv_pos]
  have hBrow : ∀ r : n, ∑ c : n, B r c ≤ θ := fun r ↦ by
    have hsum : ∑ c : n, B r c = 1 - (v r)⁻¹ := by
      simp_rw [hB_apply]
      have hmul : ∑ c : n, (v r)⁻¹ * A r c * v c = (v r)⁻¹ * (A *ᵥ v) r := by
        simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hmul, hAv]
      field_simp [(hv_pos r).ne']
    rw [hsum]
    have hvr_le : v r ≤ Mv := by
      dsimp only [Mv]
      linarith [Finset.single_le_sum (fun c _ ↦ (hv_pos c).le) (Finset.mem_univ r)]
    have hinv_le : Mv⁻¹ ≤ (v r)⁻¹ := inv_anti₀ (hv_pos r) hvr_le
    dsimp only [θ]; linarith
  obtain ⟨_, _, hBsum⟩ := hasSum_pow_of_rowSum_le hBnn hθ0 hθ1 hBrow
  have hBpow : ∀ (k : ℕ) (r c : n), (A ^ k) r c = v r * (B ^ k) r c * (v c)⁻¹ := fun k ↦ by
    induction k with
    | zero =>
      intro r c
      rw [pow_zero, pow_zero, Matrix.one_apply]
      by_cases h : r = c
      · subst h; simp [mul_inv_cancel₀ (hv_pos r).ne']
      · simp [h]
    | succ k ih =>
      intro r c
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      have hstep : ∀ m : n, (A ^ k) r m * A m c = v r * ((B ^ k) r m * B m c) * (v c)⁻¹ := by
        intro m
        rw [ih r m]
        have hAmc : A m c = v m * B m c * (v c)⁻¹ := by
          rw [hB_apply m c]; field_simp [(hv_pos m).ne', (hv_pos c).ne']
        have hcancel : (v m)⁻¹ * v m = 1 := inv_mul_cancel₀ (hv_pos m).ne'
        rw [hAmc]
        calc v r * (B ^ k) r m * (v m)⁻¹ * (v m * B m c * (v c)⁻¹)
            = v r * ((B ^ k) r m * ((v m)⁻¹ * v m) * B m c) * (v c)⁻¹ := by ring
          _ = v r * ((B ^ k) r m * B m c) * (v c)⁻¹ := by rw [hcancel, mul_one]
      simp_rw [hstep]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hBinv : (1 - B)⁻¹ = diagonal (fun r ↦ (v r)⁻¹) * (1 - A)⁻¹ * diagonal v := by
    have hdv1 : diagonal (fun r ↦ (v r)⁻¹) * diagonal v = (1 : Matrix n n ℝ) := by
      rw [diagonal_mul_diagonal]
      convert Matrix.diagonal_one (α := ℝ) (n := n) with r
      exact inv_mul_cancel₀ (hv_pos r).ne'
    have hdv2 : diagonal v * diagonal (fun r ↦ (v r)⁻¹) = (1 : Matrix n n ℝ) := by
      rw [diagonal_mul_diagonal]
      convert Matrix.diagonal_one (α := ℝ) (n := n) with r
      exact mul_inv_cancel₀ (hv_pos r).ne'
    have h1B : 1 - B = diagonal (fun r ↦ (v r)⁻¹) * (1 - A) * diagonal v := by
      dsimp only [B]; rw [mul_sub, mul_one, sub_mul, hdv1]
    have hprod : (1 - B) * (diagonal (fun r ↦ (v r)⁻¹) * (1 - A)⁻¹ * diagonal v) = 1 := by
      rw [h1B]
      calc diagonal (fun r ↦ (v r)⁻¹) * (1 - A) * diagonal v *
              (diagonal (fun r ↦ (v r)⁻¹) * (1 - A)⁻¹ * diagonal v)
          = diagonal (fun r ↦ (v r)⁻¹) * (1 - A) * (diagonal v * diagonal (fun r ↦ (v r)⁻¹)) *
              (1 - A)⁻¹ * diagonal v := by simp only [Matrix.mul_assoc]
        _ = diagonal (fun r ↦ (v r)⁻¹) * ((1 - A) * (1 - A)⁻¹) * diagonal v := by
              rw [hdv2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1U, Matrix.mul_one, hdv1]
    have hdetB : IsUnit (1 - B).det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have hm := congrArg Matrix.det hprod
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hm
      exact zero_ne_one hm
    calc (1 - B)⁻¹ = (1 - B)⁻¹ * ((1 - B) * (diagonal (fun r ↦ (v r)⁻¹) * (1 - A)⁻¹ *
            diagonal v)) := by rw [hprod, Matrix.mul_one]
      _ = diagonal (fun r ↦ (v r)⁻¹) * (1 - A)⁻¹ * diagonal v := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mul]
  have hscaled := ((hBsum i j).mul_left (v i)).mul_right (v j)⁻¹
  have hval : v i * (1 - B)⁻¹ i j * (v j)⁻¹ = (1 - A)⁻¹ i j := by
    rw [hBinv, Matrix.mul_assoc, diagonal_mul, mul_diagonal]
    field_simp [(hv_pos i).ne', (hv_pos j).ne']
  rw [hval] at hscaled
  simpa only [← hBpow] using hscaled

/-- Every entry of `(1 - A)⁻¹` dominates the corresponding entry of `A ^ k` when `A ≥ 0` and
`matrixSpectralRadius A < 1`. -/
theorem pow_le_inv_one_sub_of_nonneg [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hr : matrixSpectralRadius A < 1) (k : ℕ) (i j : n) :
    (A ^ k) i j ≤ (1 - A)⁻¹ i j :=
  le_hasSum (hasSum_pow_apply_of_matrixSpectralRadius_lt_one hA hr i j) k
    fun m _ ↦ pow_nonneg_of_nonneg hA m i j

end NonnegativeMatrixSpectral

end Papers.arxiv_2510_19276
