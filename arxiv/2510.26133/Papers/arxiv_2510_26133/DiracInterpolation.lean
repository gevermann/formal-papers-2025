/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanhao Yan, Li He, "Polynomial
   Approximation in Higher-Order Weighted Dirichlet Spaces", arXiv:2510.26133,
   https://arxiv.org/abs/2510.26133. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26133.SinglePointInterpolation
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multi-Point Dirac Interpolation and Fejér-Type Summability

Formalizes the multi-point Dirac interpolation and Fej\'er-type convergence theorems of Section 4
of Yuanhao Yan and Li He, *Polynomial Approximation in Higher-Order Weighted Dirichlet Spaces*
(`arXiv:2510.26133`), establishing the finite Dirac norm decomposition, boundary partial-sum
convergence, Vandermonde existence and uniqueness of interpolating modified Taylor polynomials, and
inductive Fej\'er-type norm convergence under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.26133».finiteDiracMeasure`,
  `Papers.«arxiv-2510.26133».weightedDirichletIntegral_finiteDiracMeasure_eq`,
  `Papers.«arxiv-2510.26133».tendsto_sum_diskTaylorCoeff_mul_pow_finiteDiracMeasure`:
  finite Dirac norm decomposition and boundary partial-sum convergence.
* `Papers.«arxiv-2510.26133».diracModifiedTaylorPoly`,
  `Papers.«arxiv-2510.26133».multiPointInterpPoly`,
  `Papers.«arxiv-2510.26133».existsUnique_diracModifiedTaylorPoly_interp`,
  `Papers.«arxiv-2510.26133».
    tendsto_weightedDirichletIntegral_finiteDiracMeasure_multiPointInterpPoly`:
  Vandermonde existence and uniqueness of modified Taylor interpolants and inductive
  Fej\'er-type norm convergence.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Matrix NNReal Real

namespace Papers.arxiv_2510_26133

/-! ### Multi-Point Dirac Interpolation (`\label{tm5.1}`) and
Inductive Convergence (`\label{tm5.6}`) -/

section MultiPointDiracInterpolation

private lemma differentiableOn_sum_range (N : ℕ) (d : ℕ → ℂ) (s : Set ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) s :=
  DifferentiableOn.fun_sum fun _ _ ↦ (differentiableOn_const _).mul (differentiableOn_pow _)

private lemma diskTaylorCoeff_finset_range_mul_pow (N : ℕ) (d : ℕ → ℂ) (k : ℕ) :
    diskTaylorCoeff (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) k =
      if k < N then d k else 0 := by
  rw [show (fun z : ℂ ↦ ∑ j ∈ Finset.range N, d j * z ^ j) =
      ∑ j ∈ Finset.range N, fun z : ℂ ↦ d j * z ^ j from by ext z; simp,
    diskTaylorCoeff_finset_sum (Finset.range N) (f := fun j z ↦ d j * z ^ j)
      fun j _ ↦ (differentiableOn_const _).mul (differentiableOn_pow j)]
  have hterm : ∀ j : ℕ, diskTaylorCoeff (fun z : ℂ ↦ d j * z ^ j) k =
      if j = k then d k else 0 := fun j ↦ by
    change diskTaylorCoeff (d j • fun z : ℂ ↦ z ^ j) k = _
    rw [diskTaylorCoeff_smul, diskTaylorCoeff_pow]; by_cases hjk : j = k <;> simp [hjk, Ne.symm]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]

/-- Finite positive linear combination of boundary Dirac measures
`μ = ∑_{j : Fin s} c_j δ_{Λ j}`. -/
def finiteDiracMeasure {s : ℕ} (c : Fin s → ℝ) (Λ : Fin s → ℂ) : Measure ℂ :=
  ∑ j : Fin s, ENNReal.ofReal (c j) • Measure.dirac (Λ j)

/-- Definitional expansion of `finiteDiracMeasure`. -/
theorem finiteDiracMeasure_def {s : ℕ} (c : Fin s → ℝ) (Λ : Fin s → ℂ) :
    finiteDiracMeasure c Λ = ∑ j : Fin s, ENNReal.ofReal (c j) • Measure.dirac (Λ j) := rfl

private lemma finiteDiracMeasure_eWeightedDirichletIntegral_dirac_ne_top {m s : ℕ} (hm : 1 ≤ m)
    {c : Fin s → ℝ} (hc : ∀ j, 0 < c j) (Λ : Fin s → ℂ)
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) (j : Fin s) :
    eWeightedDirichletIntegral (Measure.dirac (Λ j)) m f ≠ ⊤ :=
  (Complex.eWeightedDirichletIntegral_finset_sum_dirac_ne_top_iff_dirac
    Finset.univ c Λ (fun i _ ↦ hc i) hm f).mp f.eWeightedDirichletIntegral_ne_top j
    (Finset.mem_univ j)

private def toDiracSpace {m s : ℕ} (hm : 1 ≤ m) {c : Fin s → ℝ} (hc : ∀ j, 0 < c j)
    (Λ : Fin s → ℂ) (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) (j : Fin s) :
    ZeroWeightedDirichletSpace (Measure.dirac (Λ j)) m :=
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn (Measure.dirac (Λ j)) m f f.differentiableOn
    (finiteDiracMeasure_eWeightedDirichletIntegral_dirac_ne_top hm hc Λ f j)
    (fun _ hk ↦ f.coeff_eq_zero hk)

private lemma toDiracSpace_eqOn_ball {m s : ℕ} (hm : 1 ≤ m) {c : Fin s → ℝ} (hc : ∀ j, 0 < c j)
    (Λ : Fin s → ℂ) (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) (j : Fin s) :
    Set.EqOn (toDiracSpace hm hc Λ f j) f (ball (0 : ℂ) 1) := fun _ hz ↦
  ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz

private lemma localDouglasLimit_toDiracSpace {m s : ℕ} (hm : 1 ≤ m) {c : Fin s → ℝ}
    (hc : ∀ j, 0 < c j) {Λ : Fin s → ℂ} (hΛ : ∀ j, Λ j ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) (j : Fin s) :
    localDouglasLimit (Λ j) (toDiracSpace hm hc Λ f j) = localDouglasLimit (Λ j) f :=
  localDouglasLimit_congr_ball (hΛ j) (toDiracSpace_eqOn_ball hm hc Λ f j)

private lemma diskTaylorCoeff_localDouglasQuotient_toDiracSpace {m s : ℕ} (hm : 1 ≤ m)
    {c : Fin s → ℝ} (hc : ∀ j, 0 < c j) {Λ : Fin s → ℂ} (hΛ : ∀ j, Λ j ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) (j : Fin s) (k : ℕ) :
    diskTaylorCoeff (localDouglasQuotient (Λ j) (toDiracSpace hm hc Λ f j)) k =
      diskTaylorCoeff (localDouglasQuotient (Λ j) f) k :=
  diskTaylorCoeff_congr (fun z hz ↦ by
    rw [localDouglasQuotient_apply_of_mem _ _ hz, localDouglasQuotient_apply_of_mem _ _ hz,
      toDiracSpace_eqOn_ball hm hc Λ f j hz, localDouglasLimit_toDiracSpace hm hc hΛ f j]) k

/-- **Equation (4.4)**: Finite Dirac norm decomposition
`D_{μ, m}(f) = ∑_{j : Fin s} c_j D_{σ, m - 1}(Q_{Λ j} f)` for `1 ≤ m` and `c_j > 0`. -/
theorem weightedDirichletIntegral_finiteDiracMeasure_eq {m s : ℕ} (hm : 1 ≤ m)
    {c : Fin s → ℝ} (hc : ∀ j : Fin s, 0 < c j)
    {Λ : Fin s → ℂ} (hΛ : ∀ j : Fin s, Λ j ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) :
    weightedDirichletIntegral (finiteDiracMeasure c Λ) m f =
      ∑ j : Fin s, c j *
        weightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient (Λ j) f) :=
  Complex.weightedDirichletIntegral_finset_sum_dirac_eq Finset.univ c Λ
    (fun j _ ↦ hΛ j) (fun j _ ↦ hc j) hm f.differentiableOn f.eWeightedDirichletIntegral_ne_top

/-- **Theorem 4.4 (`\label{tm5.1}`) (i)**: Boundary partial sums
`∑_{k < N} a_k (Λ j)^k` converge to `localDouglasLimit (Λ j) f` at every support point `Λ j`. -/
theorem tendsto_sum_diskTaylorCoeff_mul_pow_finiteDiracMeasure {m s : ℕ} (hm : 1 ≤ m)
    {c : Fin s → ℝ} (hc : ∀ j : Fin s, 0 < c j)
    {Λ : Fin s → ℂ} (hΛ : ∀ j : Fin s, Λ j ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) (j : Fin s) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, diskTaylorCoeff f k * (Λ j) ^ k)
      atTop (𝓝 (localDouglasLimit (Λ j) f)) :=
  Complex.tendsto_sum_diskTaylorCoeff_mul_pow_sphere_of_dirac hm (hΛ j) f.differentiableOn
    (finiteDiracMeasure_eWeightedDirichletIntegral_dirac_ne_top hm hc Λ f j)

/-- Modified Taylor polynomial (4.5) with top `s` coefficients parameterized by `b : Fin s → ℂ`:
`P(z) = ∑_{k = m}^{n + m - s} a_k z^k + ∑_{i : Fin s} b_i z^{n + m - s + 1 + i}`. -/
def diracModifiedTaylorPoly (m n s : ℕ) (f : ℂ → ℂ) (b : Fin s → ℂ) (z : ℂ) : ℂ :=
  (∑ k ∈ Finset.Icc m (n + m - s), diskTaylorCoeff f k * z ^ k) +
    ∑ i : Fin s, b i * z ^ (n + m - s + 1 + i.1)

/-- Definitional expansion of `diracModifiedTaylorPoly`. -/
theorem diracModifiedTaylorPoly_def (m n s : ℕ) (f : ℂ → ℂ) (b : Fin s → ℂ) (z : ℂ) :
    diracModifiedTaylorPoly m n s f b z =
      (∑ k ∈ Finset.Icc m (n + m - s), diskTaylorCoeff f k * z ^ k) +
        ∑ i : Fin s, b i * z ^ (n + m - s + 1 + i.1) := rfl

/-- Equivalence between the multi-point interpolation equations (4.6) and the Vandermonde
linear system `Matrix.vandermonde Λ *ᵥ b = (b^{(j)}_{n + m - s})_{j : Fin s}`. -/
theorem diracModifiedTaylorPoly_eval_eq_iff_vandermonde {m n s : ℕ} (hm : 1 ≤ m) (hsn : s ≤ n)
    {c : Fin s → ℝ} (hc : ∀ j : Fin s, 0 < c j)
    {Λ : Fin s → ℂ} (hΛ : ∀ j : Fin s, Λ j ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) (b : Fin s → ℂ) :
    (∀ j : Fin s, diracModifiedTaylorPoly m n s f b (Λ j) = localDouglasLimit (Λ j) f) ↔
      Matrix.vandermonde Λ *ᵥ b =
        fun j : Fin s ↦ diskTaylorCoeff (localDouglasQuotient (Λ j) f) (n + m - s) := by
  let M : ℕ := n + m - s + 1
  have heval : ∀ j : Fin s, diracModifiedTaylorPoly m n s f b (Λ j) = localDouglasLimit (Λ j) f +
      (Λ j) ^ M * ((Matrix.vandermonde Λ *ᵥ b) j -
        diskTaylorCoeff (localDouglasQuotient (Λ j) f) (n + m - s)) := fun j ↦ by
    have hlow : ∑ k ∈ Finset.Icc m (n + m - s), diskTaylorCoeff f k * (Λ j) ^ k =
        localDouglasLimit (Λ j) f -
          diskTaylorCoeff (localDouglasQuotient (Λ j) f) (n + m - s) * (Λ j) ^ M := by
      have hrange := sum_range_diskTaylorCoeff_mul_pow_eq hm (hΛ j)
        (toDiracSpace hm hc Λ f j) (M := n + m - s + 1) (by omega)
      rw [localDouglasLimit_toDiracSpace hm hc hΛ,
        diskTaylorCoeff_localDouglasQuotient_toDiracSpace hm hc hΛ, show M - 1 = n + m - s from rfl,
        ← Finset.sum_range_add_sum_Ico _ (by dsimp [M]; omega : m ≤ M),
        Finset.sum_eq_zero fun k hk ↦ by
          rw [diskTaylorCoeff_congr (toDiracSpace_eqOn_ball hm hc Λ f j) k,
            f.coeff_eq_zero (Finset.mem_range.mp hk), zero_mul], zero_add,
        show Finset.Ico m M = Finset.Icc m (n + m - s) by
          ext k; simp only [Finset.mem_Ico, Finset.mem_Icc, M]; omega] at hrange
      exact (Finset.sum_congr rfl fun k _ ↦ by
        rw [diskTaylorCoeff_congr (toDiracSpace_eqOn_ball hm hc Λ f j) k]).trans hrange
    have hhigh : ∑ i : Fin s, b i * (Λ j) ^ (M + i.1) =
        (Λ j) ^ M * (Matrix.vandermonde Λ *ᵥ b) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
    rw [diracModifiedTaylorPoly_def]
    change (∑ k ∈ Finset.Icc m (n + m - s), diskTaylorCoeff f k * (Λ j) ^ k) +
      (∑ i : Fin s, b i * (Λ j) ^ (M + i.1)) = _
    rw [hlow, hhigh]; ring
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h j; rw [heval j] at hj
    have hpow_ne : (Λ j) ^ M ≠ 0 := pow_ne_zero M (norm_ne_zero_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp (hΛ j)]; norm_num))
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hj)).resolve_left hpow_ne)
  · rw [heval j, congrFun h j, sub_self, mul_zero, add_zero]

/-- Unique interpolating coefficient vector `b^Λ = V(Λ)⁻¹ *ᵥ (b^{(j)}_{n + m - s})_{j : Fin s}`
for `P_{m, n}^Λ f` (`n ≥ s`). -/
def multiPointInterpCoeffs (m n : ℕ) {s : ℕ} (Λ : Fin s → ℂ) (f : ℂ → ℂ) : Fin s → ℂ :=
  (Matrix.vandermonde Λ)⁻¹ *ᵥ
    fun j : Fin s ↦ diskTaylorCoeff (localDouglasQuotient (Λ j) f) (n + m - s)

/-- Closed-form multi-point boundary-interpolating modified Taylor polynomial `P_{m, n}^Λ f`
(4.5)–(4.6) (`n ≥ s`). -/
def multiPointInterpPoly (m n : ℕ) {s : ℕ} (Λ : Fin s → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  diracModifiedTaylorPoly m n s f (multiPointInterpCoeffs m n Λ f) z

/-- Definitional expansion of `multiPointInterpPoly`. -/
theorem multiPointInterpPoly_def (m n : ℕ) {s : ℕ} (Λ : Fin s → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    multiPointInterpPoly m n Λ f z =
      diracModifiedTaylorPoly m n s f (multiPointInterpCoeffs m n Λ f) z := rfl

/-- **Theorem 4.4 (`\label{tm5.1}`) (ii)**: For `1 ≤ m`, `n ≥ s`, and distinct points
`Λ : Fin s → ℂ` on `Metric.sphere (0 : ℂ) 1`, there exists a unique coefficient tuple
`b : Fin s → ℂ` such that `diracModifiedTaylorPoly m n s f b (Λ j) = localDouglasLimit (Λ j) f` for
all `j : Fin s`, realized by `multiPointInterpCoeffs m n Λ f`. -/
theorem existsUnique_diracModifiedTaylorPoly_interp {m n s : ℕ} (hm : 1 ≤ m) (hsn : s ≤ n)
    {c : Fin s → ℝ} (hc : ∀ j : Fin s, 0 < c j)
    {Λ : Fin s → ℂ} (hΛ_inj : Function.Injective Λ) (hΛ : ∀ j : Fin s, Λ j ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) :
    ∃! b : Fin s → ℂ,
      ∀ j : Fin s, diracModifiedTaylorPoly m n s f b (Λ j) = localDouglasLimit (Λ j) f := by
  have hdet : IsUnit (Matrix.vandermonde Λ).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hΛ_inj)
  refine ⟨multiPointInterpCoeffs m n Λ f,
    (diracModifiedTaylorPoly_eval_eq_iff_vandermonde hm hsn hc hΛ f _).mpr ?_, fun b hb ↦ ?_⟩
  · dsimp [multiPointInterpCoeffs]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · dsimp only at hb
    rw [diracModifiedTaylorPoly_eval_eq_iff_vandermonde hm hsn hc hΛ f] at hb
    dsimp [multiPointInterpCoeffs]
    rw [← hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Interpolation property `P_{m, n}^Λ f (Λ j) = localDouglasLimit (Λ j) f` for all `j : Fin s`. -/
theorem multiPointInterpPoly_eval_eq {m n s : ℕ} (hm : 1 ≤ m) (hsn : s ≤ n)
    {c : Fin s → ℝ} (hc : ∀ j : Fin s, 0 < c j)
    {Λ : Fin s → ℂ} (hΛ_inj : Function.Injective Λ) (hΛ : ∀ j : Fin s, Λ j ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) (j : Fin s) :
    multiPointInterpPoly m n Λ f (Λ j) = localDouglasLimit (Λ j) f := by
  have hdet : IsUnit (Matrix.vandermonde Λ).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hΛ_inj)
  rw [multiPointInterpPoly_def]
  refine (diracModifiedTaylorPoly_eval_eq_iff_vandermonde hm hsn hc hΛ f _).mpr ?_ j
  dsimp [multiPointInterpCoeffs]
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma diracModifiedTaylorPoly_eq_sum_range {m n s : ℕ} (hsn : s ≤ n) (f : ℂ → ℂ)
    (b : Fin s → ℂ) (z : ℂ) :
    diracModifiedTaylorPoly m n s f b z =
      ∑ k ∈ Finset.range (n + m + 1),
        (if m ≤ k ∧ k ≤ n + m - s then diskTaylorCoeff f k
         else if h : n + m - s + 1 ≤ k ∧ k ≤ n + m then
           b ⟨k - (n + m - s + 1), by omega⟩
         else 0) * z ^ k := by
  let M : ℕ := n + m - s + 1
  let d : ℕ → ℂ := fun k ↦ if m ≤ k ∧ k ≤ n + m - s then diskTaylorCoeff f k
    else if h : M ≤ k ∧ k ≤ n + m then b ⟨k - M, by omega⟩ else 0
  rw [diracModifiedTaylorPoly_def,
    ← Finset.sum_range_add_sum_Ico (fun k ↦ d k * z ^ k) (by dsimp [M]; omega : M ≤ n + m + 1)]
  have hlow : ∑ k ∈ Finset.Icc m (n + m - s), diskTaylorCoeff f k * z ^ k =
      ∑ k ∈ Finset.range M, d k * z ^ k := by
    by_cases hms : m ≤ n + m - s
    · have hzero : ∑ k ∈ Finset.range m, d k * z ^ k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk; dsimp only [d, M]
        rw [ite_eq_right (by omega), dite_eq_right (by omega), zero_mul]
      rw [← Finset.sum_range_add_sum_Ico (fun k ↦ d k * z ^ k) (by dsimp [M]; omega : m ≤ M),
        hzero, zero_add, show Finset.Ico m M = Finset.Icc m (n + m - s) by
          ext k; simp only [Finset.mem_Ico, Finset.mem_Icc, M]; omega]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have := Finset.mem_Icc.mp hk; simp [d, M, this.1, this.2]
    · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hms), Finset.sum_empty]; symm
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk; dsimp [d, M] at *; split_ifs <;> omega
  have hhigh : ∑ i : Fin s, b i * z ^ (n + m - s + 1 + i.1) =
      ∑ k ∈ Finset.Ico M (n + m + 1), d k * z ^ k := by
    rw [Finset.sum_Ico_eq_sum_range, show n + m + 1 - M = s by dsimp [M]; omega,
      Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < s := Finset.mem_range.mp hi
    simp only [hi_lt, ↓reduceDIte, d, M, show ¬(m ≤ M + i ∧ M + i ≤ n + m - s) by dsimp [M]; omega,
      Nat.le_add_right M i, show M + i ≤ n + m by dsimp [M]; omega, and_self,
      Nat.add_sub_cancel_left]; rfl
  rw [hlow, hhigh]

/-- `multiPointInterpPoly m n Λ f` is admissible in
`ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m` for every `1 ≤ m` and `s ≤ n`. -/
theorem multiPointInterpPoly_mem_zeroWeightedDirichletSpace {m n s : ℕ} (hm : 1 ≤ m) (hsn : s ≤ n)
    (c : Fin s → ℝ) (Λ : Fin s → ℂ) (f : ℂ → ℂ) :
    eWeightedDirichletIntegral (finiteDiracMeasure c Λ) m (multiPointInterpPoly m n Λ f) ≠ ⊤ ∧
      ∀ k < m, diskTaylorCoeff (multiPointInterpPoly m n Λ f) k = 0 := by
  rw [funext (multiPointInterpPoly_def m n Λ f),
    funext (diracModifiedTaylorPoly_eq_sum_range hsn f _)]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [finiteDiracMeasure_def,
      Complex.eWeightedDirichletIntegral_finset_sum_dirac Finset.univ c Λ hm,
      ENNReal.sum_ne_top]
    exact fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (eWeightedDirichletIntegral_dirac_sum_range_ne_top hm (Λ j) (n + m + 1) _)
  · rw [diskTaylorCoeff_finset_range_mul_pow]; split_ifs <;> first | omega | rfl

private lemma diracModifiedTaylorPoly_lagrange_step {m n r : ℕ} (hrn : r + 2 ≤ n)
    (Λ : Fin (r + 2) → ℂ) (hΛ_inj : Function.Injective Λ)
    (f : ℂ → ℂ) (b₁ : Fin (r + 1) → ℂ) (b₂ : Fin (r + 1) → ℂ) (z : ℂ) :
    let a : ℂ := (Λ 1 - Λ 0)⁻¹
    let b : ℂ := (Λ 0 - Λ 1)⁻¹
    a * (z - Λ 0) * diracModifiedTaylorPoly m (n - 1) (r + 1) f b₂ z +
        b * (z - Λ 1) * diracModifiedTaylorPoly m (n - 1) (r + 1) f b₁ z =
      diracModifiedTaylorPoly m n (r + 2) f
        (fun i : Fin (r + 2) ↦
          (if h1 : 1 ≤ i.1 then a * b₂ ⟨i.1 - 1, by omega⟩ + b * b₁ ⟨i.1 - 1, by omega⟩ else 0) -
            (if h2 : i.1 < r + 1 then a * Λ 0 * b₂ ⟨i.1, h2⟩ + b * Λ 1 * b₁ ⟨i.1, h2⟩ else 0))
        z := by
  intro a b
  have h01 : Λ 1 - Λ 0 ≠ 0 := sub_ne_zero.mpr fun h ↦
    absurd (congrArg Fin.val (hΛ_inj h)) (by norm_num)
  have hab : a * (z - Λ 0) + b * (z - Λ 1) = 1 := by
    dsimp [a, b]; rw [show Λ 0 - Λ 1 = -(Λ 1 - Λ 0) by ring, inv_neg]; field_simp [h01]; ring
  let M : ℕ := n + m - (r + 2) + 1
  have hM_eq : n - 1 + m - (r + 1) = n + m - (r + 2) := by omega
  let S : ℂ := ∑ k ∈ Finset.Icc m (n + m - (r + 2)), diskTaylorCoeff f k * z ^ k
  let T₁ : ℂ := ∑ i : Fin (r + 1), b₁ i * z ^ (M + i.1)
  let T₂ : ℂ := ∑ i : Fin (r + 1), b₂ i * z ^ (M + i.1)
  have hz_mul : ∀ (c : Fin (r + 1) → ℂ) (ζ : ℂ), (z - ζ) * ∑ i : Fin (r + 1), c i * z ^ (M + i.1) =
      ∑ l : Fin (r + 2), ((if h1 : 1 ≤ l.1 then c ⟨l.1 - 1, by omega⟩ else 0) -
        (if h2 : l.1 < r + 1 then ζ * c ⟨l.1, h2⟩ else 0)) * z ^ (M + l.1) := fun c ζ ↦ by
    have h1 : ∑ i : Fin (r + 1), z * (c i * z ^ (M + i.1)) =
        ∑ l : Fin (r + 2), (if h1 : 1 ≤ l.1 then c ⟨l.1 - 1, by omega⟩ else 0) * z ^ (M + l.1) := by
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [dite_eq_right (by simp), zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dite_eq_left (by simp), show M + i.succ.1 = (M + i.1) + 1 by simp; omega, pow_succ]
      simp only [Fin.val_succ, Nat.add_sub_cancel]; ring
    have h2 : ∑ i : Fin (r + 1), ζ * (c i * z ^ (M + i.1)) =
        ∑ l : Fin (r + 2), (if h2 : l.1 < r + 1 then ζ * c ⟨l.1, h2⟩ else 0) * z ^ (M + l.1) := by
      conv_rhs => rw [Fin.sum_univ_castSucc]
      rw [dite_eq_right (by simp), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dite_eq_left (by simp only [Fin.val_castSucc]; exact i.2)]
      simp only [Fin.val_castSucc]; ring
    rw [Finset.mul_sum]; simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2]
  rw [diracModifiedTaylorPoly_def, diracModifiedTaylorPoly_def, diracModifiedTaylorPoly_def, hM_eq]
  change a * (z - Λ 0) * (S + T₂) + b * (z - Λ 1) * (S + T₁) = S + ∑ l : Fin (r + 2), _
  rw [show a * (z - Λ 0) * (S + T₂) + b * (z - Λ 1) * (S + T₁) =
      (a * (z - Λ 0) + b * (z - Λ 1)) * S + (a * ((z - Λ 0) * T₂) + b * ((z - Λ 1) * T₁)) by ring,
    hab, one_mul]
  congr 1; dsimp [T₁, T₂]
  rw [hz_mul b₂ (Λ 0), hz_mul b₁ (Λ 1), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h1 : 1 ≤ l.1 <;> by_cases h2 : l.1 < r + 1 <;> simp [h1, h2] <;> ring

private lemma diracModifiedTaylorPoly_dirac_props {m n s : ℕ} (hm : 1 ≤ m) (hsn : s ≤ n) (f : ℂ → ℂ)
    (b : Fin s → ℂ) (ζ : ℂ) :
    DifferentiableOn ℂ (diracModifiedTaylorPoly m n s f b) (ball 0 1) ∧
      eWeightedDirichletIntegral (Measure.dirac ζ) m (diracModifiedTaylorPoly m n s f b) ≠ ⊤ ∧
      localDouglasLimit ζ (diracModifiedTaylorPoly m n s f b) =
        diracModifiedTaylorPoly m n s f b ζ ∧
      (∀ r' < m, diskTaylorCoeff (diracModifiedTaylorPoly m n s f b) r' = 0) := by
  have heq : diracModifiedTaylorPoly m n s f b =
      fun z : ℂ ↦ ∑ j ∈ Finset.range (n + m + 1), _ * z ^ j :=
    funext (diracModifiedTaylorPoly_eq_sum_range hsn f b)
  refine ⟨?_, ?_, ?_, fun r' hr' ↦ ?_⟩
  · rw [heq]; exact differentiableOn_sum_range _ _ _
  · rw [heq]; exact eWeightedDirichletIntegral_dirac_sum_range_ne_top hm ζ _ _
  · rw [heq, localDouglasLimit_sum_range]
  · rw [heq, diskTaylorCoeff_finset_range_mul_pow]; split_ifs <;> first | omega | rfl

private lemma multiPointInterpPoly_sub_props {m r : ℕ} (hm : 1 ≤ m)
    (ih_prev : ∀ {c' : Fin (r + 1) → ℝ}, (∀ j, 0 < c' j) → ∀ {Λ' : Fin (r + 1) → ℂ},
      Function.Injective Λ' → (∀ j, Λ' j ∈ sphere (0 : ℂ) 1) →
      ∀ (f' : ZeroWeightedDirichletSpace (finiteDiracMeasure c' Λ') m),
      Tendsto (fun n ↦ weightedDirichletIntegral (finiteDiracMeasure c' Λ') m
        (multiPointInterpPoly m n Λ' f' - f')) atTop (𝓝 0))
    {s : ℕ} {c : Fin s → ℝ} {Λ : Fin s → ℂ}
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m)
    {Λ' : Fin (r + 1) → ℂ} {c' : Fin (r + 1) → ℝ}
    (hΛ' : ∀ j, Λ' j ∈ sphere (0 : ℂ) 1) (hc' : ∀ j, 0 < c' j)
    (hfin' : ∀ j, eWeightedDirichletIntegral (Measure.dirac (Λ' j)) m f ≠ ⊤)
    (hΛ'_inj : Function.Injective Λ') :
    (∀ j : Fin (r + 1), Tendsto (fun n : ℕ ↦
      weightedDirichletIntegral unitCircleMeasure (m - 1)
        (localDouglasQuotient (Λ' j) (multiPointInterpPoly m (n - 1) Λ' f - f))) atTop (𝓝 0)) ∧
    (∀ n : ℕ, r + 2 ≤ n → ∀ j : Fin (r + 1),
      multiPointInterpPoly m (n - 1) Λ' f (Λ' j) = localDouglasLimit (Λ' j) f) := by
  have hff_fin : eWeightedDirichletIntegral (finiteDiracMeasure c' Λ') m f ≠ ⊤ := by
    rw [finiteDiracMeasure_def,
      Complex.eWeightedDirichletIntegral_finset_sum_dirac Finset.univ c' Λ' hm]
    exact ENNReal.sum_ne_top.mpr fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin' j)
  let f' : ZeroWeightedDirichletSpace (finiteDiracMeasure c' Λ') m :=
    ZeroWeightedDirichletSpace.mkOfDifferentiableOn
      (finiteDiracMeasure c' Λ') m f f.differentiableOn
      hff_fin (fun _ hk ↦ f.coeff_eq_zero hk)
  have hf'_ball : Set.EqOn f' f (ball (0 : ℂ) 1) := fun _ hz ↦
    ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz
  have hlim' : ∀ j, localDouglasLimit (Λ' j) f' = localDouglasLimit (Λ' j) f := fun j ↦
    localDouglasLimit_congr_ball (hΛ' j) hf'_ball
  have hP'_eq : ∀ k : ℕ,
      multiPointInterpPoly m k Λ' f' = multiPointInterpPoly m k Λ' f := fun k ↦ by
    have hc_eq : multiPointInterpCoeffs m k Λ' f' = multiPointInterpCoeffs m k Λ' f := by
      dsimp [multiPointInterpCoeffs]; congr 1; ext j
      refine diskTaylorCoeff_congr (fun w hw ↦ ?_) _
      rw [localDouglasQuotient_apply_of_mem _ _ hw, localDouglasQuotient_apply_of_mem _ _ hw,
        hf'_ball hw, hlim' j]
    ext z; rw [multiPointInterpPoly_def, diracModifiedTaylorPoly_def, multiPointInterpPoly_def,
      diracModifiedTaylorPoly_def, hc_eq]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [diskTaylorCoeff_congr hf'_ball l]
  have h_ih' : Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (finiteDiracMeasure c' Λ') m
      (multiPointInterpPoly m (n - 1) Λ' f - f)) atTop (𝓝 0) := by
    refine ((ih_prev hc' hΛ'_inj hΛ' f').comp (tendsto_sub_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [Function.comp]; rw [hP'_eq]
    exact weightedDirichletIntegral_congr _ m fun z hz ↦ by simp [hf'_ball hz]
  refine ⟨fun j ↦ ?_, fun n hn j ↦ ?_⟩
  · have hcomp : Tendsto (fun n : ℕ ↦ c' j * weightedDirichletIntegral unitCircleMeasure (m - 1)
        (localDouglasQuotient (Λ' j) (multiPointInterpPoly m (n - 1) Λ' f - f))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ih'
        (Eventually.of_forall fun _ ↦
          mul_nonneg (hc' j).le (weightedDirichletIntegral_nonneg _ _ _))
        ((eventually_ge_atTop (r + 2)).mono fun n hn ↦ ?_)
      have hPn_mem := multiPointInterpPoly_mem_zeroWeightedDirichletSpace hm
        (by omega : r + 1 ≤ n - 1) c' Λ' f'
      rw [hP'_eq] at hPn_mem
      have hPn_diff : DifferentiableOn ℂ (multiPointInterpPoly m (n - 1) Λ' f) (ball 0 1) :=
        (diracModifiedTaylorPoly_dirac_props hm (by omega : r + 1 ≤ n - 1) f _ (Λ' j)).1
      let Dn : ZeroWeightedDirichletSpace (finiteDiracMeasure c' Λ') m :=
        ZeroWeightedDirichletSpace.mkOfDifferentiableOn (finiteDiracMeasure c' Λ') m
          (multiPointInterpPoly m (n - 1) Λ' f - f) (hPn_diff.sub f.differentiableOn)
          (by rw [sub_eq_add_neg]
              exact WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top
                hPn_diff f.differentiableOn.neg hPn_mem.1
                (by rw [WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun]; exact hff_fin))
          (fun k hk ↦ by rw [diskTaylorCoeff_sub hPn_diff f.differentiableOn k, hPn_mem.2 k hk,
            f.coeff_eq_zero hk, sub_zero])
      have hDn_ball : Set.EqOn Dn (multiPointInterpPoly m (n - 1) Λ' f - f) (ball 0 1) :=
        fun _ hz ↦ ZeroWeightedDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz
      have h44 := weightedDirichletIntegral_finiteDiracMeasure_eq hm hc' hΛ' Dn
      have hq_j : weightedDirichletIntegral unitCircleMeasure (m - 1)
          (localDouglasQuotient (Λ' j) Dn) = weightedDirichletIntegral unitCircleMeasure (m - 1)
          (localDouglasQuotient (Λ' j) (multiPointInterpPoly m (n - 1) Λ' f - f)) :=
        weightedDirichletIntegral_congr unitCircleMeasure (m - 1) fun z hz ↦ by
          rw [localDouglasQuotient_apply_of_mem _ _ hz, localDouglasQuotient_apply_of_mem _ _ hz,
            hDn_ball hz, localDouglasLimit_congr_ball (hΛ' j) hDn_ball]
      rw [weightedDirichletIntegral_congr _ m hDn_ball] at h44
      rw [h44, ← hq_j]; exact Finset.single_le_sum
        (f := fun i : Fin (r + 1) ↦ c' i *
          weightedDirichletIntegral unitCircleMeasure (m - 1) (localDouglasQuotient (Λ' i) Dn))
        (fun i _ ↦ mul_nonneg (hc' i).le (weightedDirichletIntegral_nonneg _ _ _))
        (Finset.mem_univ j)
    have hdiv := hcomp.const_mul (c' j)⁻¹; rw [mul_zero] at hdiv
    refine hdiv.congr fun n ↦ ?_; rw [← mul_assoc, inv_mul_cancel₀ (hc' j).ne', one_mul]
  · rw [← hP'_eq (n - 1), ← hlim' j]
    exact multiPointInterpPoly_eval_eq hm (by omega : r + 1 ≤ n - 1) hc' hΛ'_inj hΛ' f' j

private lemma factor_zero_of_interp_eq {m s : ℕ} (hm : 1 ≤ m) {c : Fin s → ℝ}
    (hc : ∀ j : Fin s, 0 < c j) {Λ : Fin s → ℂ} (hΛ : ∀ j : Fin s, Λ j ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) (k : Fin s) {P : ℂ → ℂ}
    (hP_props : DifferentiableOn ℂ P (ball (0 : ℂ) 1) ∧
      eWeightedDirichletIntegral (Measure.dirac (Λ k)) m P ≠ ⊤ ∧
      localDouglasLimit (Λ k) P = P (Λ k) ∧ (∀ r' < m, diskTaylorCoeff P r' = 0))
    (hP_ev : P (Λ k) = localDouglasLimit (Λ k) f) :
    (∀ z ∈ ball (0 : ℂ) 1, P z - f z = (z - Λ k) * localDouglasQuotient (Λ k) (P - (f : ℂ → ℂ)) z) ∧
      eWeightedDirichletIntegral unitCircleMeasure (m - 1)
        (localDouglasQuotient (Λ k) (P - (f : ℂ → ℂ))) ≠ ⊤ ∧
      (∀ r' < m - 1, diskTaylorCoeff (localDouglasQuotient (Λ k) (P - (f : ℂ → ℂ))) r' = 0) := by
  obtain ⟨hP_d, hP_f, hP_l, hP_v⟩ := hP_props
  have hPf_d := hP_d.sub f.differentiableOn
  have hPf_f : eWeightedDirichletIntegral (Measure.dirac (Λ k)) m (P - (f : ℂ → ℂ)) ≠ ⊤ := by
    rw [sub_eq_add_neg]; exact WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top hP_d
      f.differentiableOn.neg hP_f (by rw [WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun]
                                      exact
                                        finiteDiracMeasure_eWeightedDirichletIntegral_dirac_ne_top
                                        hm hc Λ f k)
  have hPf_lim : localDouglasLimit (Λ k) (P - (f : ℂ → ℂ)) = 0 :=
    localDouglasLimit_eq_of_unitCircleMeasure_factorization (hΛ k)
      ((differentiableOn_localDouglasQuotient (hΛ k) hP_d).sub
        (differentiableOn_localDouglasQuotient (hΛ k) f.differentiableOn))
      (by rw [sub_eq_add_neg]; exact WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top
            (differentiableOn_localDouglasQuotient (hΛ k) hP_d)
            (differentiableOn_localDouglasQuotient (hΛ k) f.differentiableOn).neg
            (eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top
              hm (hΛ k) hP_d hP_f)
            (by rw [WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun]
                exact eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top
                  hm (hΛ k) f.differentiableOn
                  (finiteDiracMeasure_eWeightedDirichletIntegral_dirac_ne_top hm hc Λ f k)))
      (fun z hz ↦ by simp only [Pi.sub_apply]; rw [eq_add_mul_localDouglasQuotient (hΛ k) P hz,
        eq_add_mul_localDouglasQuotient (hΛ k) f hz, hP_l, hP_ev]; ring)
  refine ⟨fun z hz ↦ by
      have heq := eq_add_mul_localDouglasQuotient (hΛ k) (P - (f : ℂ → ℂ)) hz
      rwa [hPf_lim, zero_add] at heq,
    eWeightedDirichletIntegral_unitCircleMeasure_localDouglasQuotient_ne_top hm (hΛ k) hPf_d hPf_f,
    fun r' hr' ↦ by
      rw [Complex.diskTaylorCoeff_localDouglasQuotient_lt_of_vanish (hΛ k) hPf_d
        (fun j hj ↦ by rw [diskTaylorCoeff_sub hP_d f.differentiableOn j, hP_v j hj,
          f.coeff_eq_zero hj, sub_zero]) (by omega : r' < m), hPf_lim, mul_zero]⟩

private lemma tendsto_dirac_lagrange_step {m N₀ : ℕ} (hm : 1 ≤ m) {ζ₀ ζ₁ ζ₂ : ℂ}
    (hζ₀ : ζ₀ ∈ sphere (0 : ℂ) 1) (hζ₁ : ζ₁ ∈ sphere (0 : ℂ) 1) (hζ₂ : ζ₂ ∈ sphere (0 : ℂ) 1)
    (a b : ℂ) {err : ℕ → ℂ → ℂ} {u₁ u₂ : ℕ → ℂ → ℂ}
    (hfac : ∀ n : ℕ, N₀ ≤ n → ∀ z ∈ ball 0 1,
      err n z = (z - ζ₀) * (a * ((z - ζ₁) * u₁ n z) + b * ((z - ζ₂) * u₂ n z)))
    (hu₁d : ∀ n : ℕ, N₀ ≤ n → DifferentiableOn ℂ (u₁ n) (ball 0 1))
    (hu₂d : ∀ n : ℕ, N₀ ≤ n → DifferentiableOn ℂ (u₂ n) (ball 0 1))
    (hu₁f : ∀ n : ℕ, N₀ ≤ n → eWeightedDirichletIntegral unitCircleMeasure (m - 1) (u₁ n) ≠ ⊤)
    (hu₂f : ∀ n : ℕ, N₀ ≤ n → eWeightedDirichletIntegral unitCircleMeasure (m - 1) (u₂ n) ≠ ⊤)
    (hu₁v : ∀ n : ℕ, N₀ ≤ n → ∀ r' < m - 1, diskTaylorCoeff (u₁ n) r' = 0)
    (hu₂v : ∀ n : ℕ, N₀ ≤ n → ∀ r' < m - 1, diskTaylorCoeff (u₂ n) r' = 0)
    (ht₁ : Tendsto (fun n ↦ weightedDirichletIntegral unitCircleMeasure (m - 1) (u₁ n)) atTop (𝓝 0))
    (ht₂ : Tendsto (fun n ↦
      weightedDirichletIntegral unitCircleMeasure (m - 1) (u₂ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ weightedDirichletIntegral (Measure.dirac ζ₀) m (err n)) atTop (𝓝 0) := by
  have hev_le : ∀ n : ℕ, N₀ ≤ n → weightedDirichletIntegral (Measure.dirac ζ₀) m (err n) ≤
      2 * ‖a‖ ^ 2 * (2 * (((m - 1 : ℕ) : ℝ) + 2) *
        weightedDirichletIntegral unitCircleMeasure (m - 1) (u₁ n)) +
      2 * ‖b‖ ^ 2 * (2 * (((m - 1 : ℕ) : ℝ) + 2) *
        weightedDirichletIntegral unitCircleMeasure (m - 1) (u₂ n)) := fun n hn ↦ by
    have hm₁ := weightedDirichletIntegral_unitCircleMeasure_sub_mul_le (m - 1) hζ₁
      (hu₁d n hn) (hu₁f n hn) (hu₁v n hn)
    have hm₂ := weightedDirichletIntegral_unitCircleMeasure_sub_mul_le (m - 1) hζ₂
      (hu₂d n hn) (hu₂f n hn) (hu₂v n hn)
    let G₁ : ℂ → ℂ := a • fun z ↦ (z - ζ₁) * u₁ n z
    let G₂ : ℂ → ℂ := b • fun z ↦ (z - ζ₂) * u₂ n z
    have hG₁d :=
      ((differentiableOn_id.sub (differentiableOn_const ζ₁)).mul (hu₁d n hn)).const_smul a
    have hG₂d :=
      ((differentiableOn_id.sub (differentiableOn_const ζ₂)).mul (hu₂d n hn)).const_smul b
    have hG₁f : eWeightedDirichletIntegral unitCircleMeasure (m - 1) G₁ ≠ ⊤ := by
      dsimp [G₁]; rw [WeightedDirichletSpace.eWeightedDirichletIntegral_smul_fun]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm₁.1
    have hG₂f : eWeightedDirichletIntegral unitCircleMeasure (m - 1) G₂ ≠ ⊤ := by
      dsimp [G₂]; rw [WeightedDirichletSpace.eWeightedDirichletIntegral_smul_fun]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm₂.1
    rw [weightedDirichletIntegral_dirac_eq_of_factorization hm hζ₀ (hG₁d.add hG₂d)
        (WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top hG₁d hG₂d hG₁f hG₂f)
        (fun z hz ↦ by rw [zero_add, hfac n hn z hz]; rfl)]
    have hadd := weightedDirichletIntegral_unitCircleMeasure_add_le (m - 1) hG₁d hG₂d hG₁f hG₂f
    have hsmul : ∀ (c₀ : ℂ) (v : ℂ → ℂ), weightedDirichletIntegral unitCircleMeasure (m - 1)
        (c₀ • v) = ‖c₀‖ ^ 2 * weightedDirichletIntegral unitCircleMeasure (m - 1) v := fun c₀ v ↦ by
      rw [weightedDirichletIntegral_def, weightedDirichletIntegral_def,
        WeightedDirichletSpace.eWeightedDirichletIntegral_smul_fun, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (sq_nonneg _)]
    rw [hsmul, hsmul] at hadd
    change weightedDirichletIntegral unitCircleMeasure (m - 1) (G₁ + G₂) ≤ _
    change weightedDirichletIntegral unitCircleMeasure (m - 1) (G₁ + G₂) ≤
      2 * (‖a‖ ^ 2 *
        weightedDirichletIntegral unitCircleMeasure (m - 1) (fun z ↦ (z - ζ₁) * u₁ n z)) +
      2 * (‖b‖ ^ 2 *
        weightedDirichletIntegral unitCircleMeasure (m - 1) (fun z ↦ (z - ζ₂) * u₂ n z))
      at hadd
    linarith [mul_le_mul_of_nonneg_left hm₁.2 (sq_nonneg ‖a‖),
      mul_le_mul_of_nonneg_left hm₂.2 (sq_nonneg ‖b‖)]
  have hlim0 : Tendsto (fun n ↦ 2 * ‖a‖ ^ 2 * (2 * (((m - 1 : ℕ) : ℝ) + 2) *
        weightedDirichletIntegral unitCircleMeasure (m - 1) (u₁ n)) +
      2 * ‖b‖ ^ 2 * (2 * (((m - 1 : ℕ) : ℝ) + 2) *
        weightedDirichletIntegral unitCircleMeasure (m - 1) (u₂ n))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul ht₁)).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul ht₂))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Eventually.of_forall fun _ ↦ weightedDirichletIntegral_nonneg _ _ _)
    ((eventually_ge_atTop N₀).mono hev_le)

/-- **Theorem 4.5 (`\label{tm5.6}`)**: For `1 ≤ m`, `1 ≤ s`, injective `Λ : Fin s → ℂ` on
`Metric.sphere (0 : ℂ) 1`, positive weights `c : Fin s → ℝ`, and
`f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m`, the multi-point boundary-interpolating
modified Taylor polynomials `multiPointInterpPoly m n Λ f` converge to `f` in `D_{μ, m}` as
`n → ∞`. -/
theorem tendsto_weightedDirichletIntegral_finiteDiracMeasure_multiPointInterpPoly
    {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {c : Fin s → ℝ} (hc : ∀ j : Fin s, 0 < c j)
    {Λ : Fin s → ℂ} (hΛ_inj : Function.Injective Λ) (hΛ : ∀ j : Fin s, Λ j ∈ sphere (0 : ℂ) 1)
    (f : ZeroWeightedDirichletSpace (finiteDiracMeasure c Λ) m) :
    Tendsto
      (fun n : ℕ ↦
        weightedDirichletIntegral (finiteDiracMeasure c Λ) m
          (multiPointInterpPoly m n Λ f - f))
      atTop (𝓝 0) := by
  induction s with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      let ζ : ℂ := Λ 0
      let f0 : ZeroWeightedDirichletSpace (Measure.dirac ζ) m := toDiracSpace hm hc Λ f 0
      have hP1 : ∀ n : ℕ,
          multiPointInterpPoly m n Λ f = singlePointQuotientInterpPoly m n ζ f := fun n ↦ by
        ext z; rw [multiPointInterpPoly_def, diracModifiedTaylorPoly_def,
          singlePointQuotientInterpPoly_def,
          Fin.sum_univ_one]
        have hV : Matrix.vandermonde Λ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
          ext i j; fin_cases i; fin_cases j; simp [Matrix.vandermonde_apply]
        have hc0 : multiPointInterpCoeffs m n Λ f 0 =
            diskTaylorCoeff (localDouglasQuotient ζ f) (n + m - 1) := by
          dsimp [multiPointInterpCoeffs]; rw [hV, inv_one, Matrix.one_mulVec]
        rw [hc0, show n + m - 1 + 1 + (0 : Fin 1).1 = n + m by omega]
      have hcongr : ∀ n : ℕ, weightedDirichletIntegral (finiteDiracMeasure c Λ) m
          (multiPointInterpPoly m n Λ f - f) =
          c 0 * weightedDirichletIntegral (Measure.dirac ζ) m
            (f0 - singlePointQuotientInterpPoly m n ζ f0) := fun n ↦ by
        simp only [show finiteDiracMeasure c Λ = ENNReal.ofReal (c 0) • Measure.dirac ζ by
            rw [finiteDiracMeasure_def, Fin.sum_univ_one],
          Complex.weightedDirichletIntegral_smul_measure (hc 0).le]; congr 1
        rw [hP1 n, weightedDirichletIntegral_def, weightedDirichletIntegral_def,
          show (singlePointQuotientInterpPoly m n ζ f - (f : ℂ → ℂ)) =
            -((f : ℂ → ℂ) - singlePointQuotientInterpPoly m n ζ f) by ext z; simp,
          WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun]
        refine congrArg ENNReal.toReal
          (eWeightedDirichletIntegral_congr (Measure.dirac ζ) m fun z hz ↦ ?_)
        simp only [Pi.sub_apply]
        rw [toDiracSpace_eqOn_ball hm hc Λ f 0 hz, singlePointQuotientInterpPoly_def,
          singlePointQuotientInterpPoly_def,
          diskTaylorCoeff_localDouglasQuotient_toDiracSpace hm hc hΛ f 0]
        congr 2; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [diskTaylorCoeff_congr (toDiracSpace_eqOn_ball hm hc Λ f 0).symm]
      simp_rw [hcongr]; simpa using tendsto_const_nhds.mul
        (tendsto_weightedDirichletIntegral_dirac_singlePointQuotientInterpPoly hm (hΛ 0) f0)
    | succ r =>
      let i0 : Fin (r + 2) := 0; let i1 : Fin (r + 2) := 1
      let Λ₁ : Fin (r + 1) → ℂ := Λ ∘ Fin.succAbove i1
      let Λ₂ : Fin (r + 1) → ℂ := Λ ∘ Fin.succAbove i0
      have hΛ₁_inj : Function.Injective Λ₁ := hΛ_inj.comp Fin.succAbove_right_injective
      have hΛ₂_inj : Function.Injective Λ₂ := hΛ_inj.comp Fin.succAbove_right_injective
      obtain ⟨hQ₁_tendsto, hP₁_eval⟩ := multiPointInterpPoly_sub_props hm (ih (by omega)) f
        (fun _ ↦ hΛ _) (fun j ↦ hc (Fin.succAbove i1 j))
        (fun _ ↦ finiteDiracMeasure_eWeightedDirichletIntegral_dirac_ne_top hm hc Λ f _) hΛ₁_inj
      obtain ⟨hQ₂_tendsto, hP₂_eval⟩ := multiPointInterpPoly_sub_props hm (ih (by omega)) f
        (fun _ ↦ hΛ _) (fun j ↦ hc (Fin.succAbove i0 j))
        (fun _ ↦ finiteDiracMeasure_eWeightedDirichletIntegral_dirac_ne_top hm hc Λ f _) hΛ₂_inj
      let b₁ : ℕ → Fin (r + 1) → ℂ := fun n ↦ multiPointInterpCoeffs m (n - 1) Λ₁ f
      let b₂ : ℕ → Fin (r + 1) → ℂ := fun n ↦ multiPointInterpCoeffs m (n - 1) Λ₂ f
      let P₁ : ℕ → ℂ → ℂ := fun n ↦ diracModifiedTaylorPoly m (n - 1) (r + 1) f (b₁ n)
      let P₂ : ℕ → ℂ → ℂ := fun n ↦ diracModifiedTaylorPoly m (n - 1) (r + 1) f (b₂ n)
      let a : ℂ := (Λ 1 - Λ 0)⁻¹; let b : ℂ := (Λ 0 - Λ 1)⁻¹
      have h01 : Λ 1 - Λ 0 ≠ 0 := sub_ne_zero.mpr fun e ↦
        absurd (congrArg Fin.val (hΛ_inj e)) (by norm_num)
      have hab : ∀ z : ℂ, a * (z - Λ 0) + b * (z - Λ 1) = 1 := fun z ↦ by
        dsimp [a, b]; rw [show Λ 0 - Λ 1 = -(Λ 1 - Λ 0) by ring, inv_neg]; field_simp [h01]; ring
      let h : ℕ → ℂ → ℂ := fun n z ↦ a * (z - Λ 0) * P₂ n z + b * (z - Λ 1) * P₁ n z
      have hh_form : ∀ n : ℕ, r + 2 ≤ n →
          ∃ b_lag : Fin (r + 2) → ℂ, h n = diracModifiedTaylorPoly m n (r + 2) f b_lag := fun n hn ↦
        ⟨_, funext (diracModifiedTaylorPoly_lagrange_step hn Λ hΛ_inj f (b₁ n) (b₂ n))⟩
      have hP_eq_h : ∀ n : ℕ, r + 2 ≤ n → multiPointInterpPoly m n Λ f = h n := fun n hn ↦ by
        obtain ⟨b_lag, hform⟩ := hh_form n hn
        have hunterp : ∀ k : Fin (r + 2), h n (Λ k) = localDouglasLimit (Λ k) f := fun k ↦ by
          rcases k with ⟨_ | _ | j, hk⟩
          · have e : P₁ n (Λ 0) = localDouglasLimit (Λ 0) f := by
              dsimp [P₁, b₁, Λ₁]; exact hP₁_eval n hn 0
            have hb1 : b * (Λ 0 - Λ 1) = 1 := by
              dsimp [b]; exact inv_mul_cancel₀ (sub_ne_zero.mpr fun e' ↦
                absurd (congrArg Fin.val (hΛ_inj e')) (by norm_num))
            dsimp [h]; rw [e, sub_self, mul_zero, zero_mul, zero_add, hb1, one_mul]
          · have e : P₂ n (Λ 1) = localDouglasLimit (Λ 1) f := by
              dsimp [P₂, b₂, Λ₂]; exact hP₂_eval n hn 0
            dsimp [h]; rw [e, sub_self, mul_zero, zero_mul, add_zero,
              show a * (Λ 1 - Λ 0) = 1 by dsimp [a]; exact inv_mul_cancel₀ h01, one_mul]
          · let jfin : Fin r := ⟨j, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)⟩
            have hj1 : Fin.succAbove i1 jfin.succ = ⟨j + 2, hk⟩ := by
              ext; simp [i1, jfin, Fin.succAbove]
            have hj2 : Fin.succAbove i0 jfin.succ = ⟨j + 2, hk⟩ := by
              ext; simp [i0, jfin, Fin.succAbove]
            have hev1 : P₁ n (Λ ⟨j + 2, hk⟩) = localDouglasLimit (Λ ⟨j + 2, hk⟩) f := by
              have e := hP₁_eval n hn jfin.succ; dsimp [P₁, b₁, Λ₁] at e ⊢; rwa [hj1] at e
            have hev2 : P₂ n (Λ ⟨j + 2, hk⟩) = localDouglasLimit (Λ ⟨j + 2, hk⟩) f := by
              have e := hP₂_eval n hn jfin.succ; dsimp [P₂, b₂, Λ₂] at e ⊢; rwa [hj2] at e
            dsimp [h]; rw [hev1, hev2, ← add_mul, hab, one_mul]
        have huniq := (existsUnique_diracModifiedTaylorPoly_interp hm hn hc hΛ_inj hΛ f).unique
          (fun k ↦ by rw [← hform]; exact hunterp k)
          (fun j ↦ multiPointInterpPoly_eval_eq hm hn hc hΛ_inj hΛ f j)
        rw [hform, funext (multiPointInterpPoly_def m n Λ f)]
        exact congrArg (diracModifiedTaylorPoly m n (r + 2) f) huniq.symm
      have hdirac_k_tendsto : ∀ k : Fin (r + 2), Tendsto (fun n : ℕ ↦
          weightedDirichletIntegral (Measure.dirac (Λ k)) m (h n - (f : ℂ → ℂ))) atTop (𝓝 0) := by
        intro k
        have hlin_sub : ∀ n z, h n z - f z =
            a * (z - Λ 0) * (P₂ n z - f z) + b * (z - Λ 1) * (P₁ n z - f z) := fun n z ↦ by
          dsimp [h]; calc a * (z - Λ 0) * P₂ n z + b * (z - Λ 1) * P₁ n z - f z
              = a * (z - Λ 0) * P₂ n z + b * (z - Λ 1) * P₁ n z -
                  (a * (z - Λ 0) + b * (z - Λ 1)) * f z := by rw [hab, one_mul]
            _ = a * (z - Λ 0) * (P₂ n z - f z) + b * (z - Λ 1) * (P₁ n z - f z) := by ring
        let hfacP := fun (k' : Fin (r + 2)) (bP : ℕ → Fin (r + 1) → ℂ)
            (hev : ∀ n, r + 2 ≤ n →
              diracModifiedTaylorPoly m (n - 1) (r + 1) f (bP n) (Λ k') =
                localDouglasLimit (Λ k') f)
            n hn ↦
          factor_zero_of_interp_eq hm hc hΛ f k'
            (diracModifiedTaylorPoly_dirac_props hm (by omega : r + 1 ≤ n - 1) f (bP n) (Λ k'))
            (hev n hn)
        have hstep_of : ∀ (k₁ k₂ ζ₁ ζ₂ : Fin (r + 2))
            (he1 : ∀ n, r + 2 ≤ n → P₁ n (Λ k₁) = localDouglasLimit (Λ k₁) f)
            (he2 : ∀ n, r + 2 ≤ n → P₂ n (Λ k₂) = localDouglasLimit (Λ k₂) f)
            (hq1 : Tendsto (fun n ↦ weightedDirichletIntegral unitCircleMeasure (m - 1)
              (localDouglasQuotient (Λ k₁) (P₁ n - f))) atTop (𝓝 0))
            (hq2 : Tendsto (fun n ↦ weightedDirichletIntegral unitCircleMeasure (m - 1)
              (localDouglasQuotient (Λ k₂) (P₂ n - f))) atTop (𝓝 0))
            (hfac : ∀ n, r + 2 ≤ n → ∀ z ∈ ball 0 1, h n z - f z = (z - Λ k) *
              (a * ((z - Λ ζ₁) * localDouglasQuotient (Λ k₂) (P₂ n - f) z) +
               b * ((z - Λ ζ₂) * localDouglasQuotient (Λ k₁) (P₁ n - f) z))),
            Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (Measure.dirac (Λ k)) m
              (h n - (f : ℂ → ℂ))) atTop (𝓝 0) := fun k₁ k₂ ζ₁ ζ₂ he1 he2 hq1 hq2 hfac ↦
          tendsto_dirac_lagrange_step hm (hΛ k) (hΛ ζ₁) (hΛ ζ₂) a b hfac
            (fun n hn ↦ differentiableOn_localDouglasQuotient (hΛ k₂)
              ((diracModifiedTaylorPoly_dirac_props hm
                (by omega : r + 1 ≤ n - 1) f (b₂ n) (Λ k₂)).1.sub
                f.differentiableOn))
            (fun n hn ↦ differentiableOn_localDouglasQuotient (hΛ k₁)
              ((diracModifiedTaylorPoly_dirac_props hm
                (by omega : r + 1 ≤ n - 1) f (b₁ n) (Λ k₁)).1.sub
                f.differentiableOn))
            (fun n hn ↦ (hfacP k₂ b₂ he2 n hn).2.1) (fun n hn ↦ (hfacP k₁ b₁ he1 n hn).2.1)
            (fun n hn ↦ (hfacP k₂ b₂ he2 n hn).2.2) (fun n hn ↦ (hfacP k₁ b₁ he1 n hn).2.2) hq2 hq1
        have he10 : ∀ n, r + 2 ≤ n → P₁ n (Λ 0) = localDouglasLimit (Λ 0) f :=
          fun n hn ↦ by dsimp [P₁, b₁, Λ₁]; exact hP₁_eval n hn 0
        have he21 : ∀ n, r + 2 ≤ n → P₂ n (Λ 1) = localDouglasLimit (Λ 1) f :=
          fun n hn ↦ by dsimp [P₂, b₂, Λ₂]; exact hP₂_eval n hn 0
        have hfac01 : ∀ (k₀ ζ₀ : Fin (r + 2)), (k₀ = 0 ∧ ζ₀ = 1) ∨ (k₀ = 1 ∧ ζ₀ = 0) →
            ∀ n, r + 2 ≤ n → ∀ z ∈ ball 0 1, h n z - f z = (z - Λ k₀) *
              (a * ((z - Λ ζ₀) * localDouglasQuotient (Λ 1) (P₂ n - f) z) +
               b * ((z - Λ ζ₀) * localDouglasQuotient (Λ 0) (P₁ n - f) z)) :=
          fun k₀ ζ₀ hk01 n hn z hz ↦ by
            have hf1 := (hfacP 0 b₁ he10 n hn).1 z hz
            have hf2 := (hfacP 1 b₂ he21 n hn).1 z hz
            change P₁ n z - f z = _ at hf1; change P₂ n z - f z = _ at hf2
            rcases hk01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hlin_sub n z, hf2, hf1] <;> ring
        rcases k with ⟨_ | _ | j, hk⟩
        · exact hstep_of 0 1 1 1 he10 he21
            (by dsimp [P₁, b₁, Λ₁]
                exact hQ₁_tendsto 0)
            (by dsimp [P₂, b₂, Λ₂]
                exact hQ₂_tendsto 0)
            (hfac01 0 1 (Or.inl ⟨rfl, rfl⟩))
        · exact hstep_of 0 1 0 0 he10 he21
            (by dsimp [P₁, b₁, Λ₁]; exact hQ₁_tendsto 0)
            (by dsimp [P₂, b₂, Λ₂]; exact hQ₂_tendsto 0)
            (hfac01 1 0 (Or.inr ⟨rfl, rfl⟩))
        · let jfin : Fin r := ⟨j, Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)⟩
          have hj1 : Fin.succAbove i1 jfin.succ = ⟨j + 2, hk⟩ := by
            ext; simp [i1, jfin, Fin.succAbove]
          have hj2 : Fin.succAbove i0 jfin.succ = ⟨j + 2, hk⟩ := by
            ext; simp [i0, jfin, Fin.succAbove]
          have he1 : ∀ n, r + 2 ≤ n → P₁ n (Λ ⟨j + 2, hk⟩) = localDouglasLimit (Λ ⟨j + 2, hk⟩) f :=
            fun n hn ↦ by
              have e := hP₁_eval n hn jfin.succ; dsimp [P₁, b₁, Λ₁] at e ⊢; rwa [hj1] at e
          have he2 : ∀ n, r + 2 ≤ n → P₂ n (Λ ⟨j + 2, hk⟩) = localDouglasLimit (Λ ⟨j + 2, hk⟩) f :=
            fun n hn ↦ by
              have e := hP₂_eval n hn jfin.succ; dsimp [P₂, b₂, Λ₂] at e ⊢; rwa [hj2] at e
          exact hstep_of ⟨j + 2, hk⟩ ⟨j + 2, hk⟩ 0 1 he1 he2
            (by have hq := hQ₁_tendsto jfin.succ; dsimp [P₁, b₁, Λ₁] at hq ⊢; rwa [hj1] at hq)
            (by have hq := hQ₂_tendsto jfin.succ; dsimp [P₂, b₂, Λ₂] at hq ⊢; rwa [hj2] at hq)
            (fun n hn z hz ↦ by
              have hf1 := (hfacP ⟨j + 2, hk⟩ b₁ he1 n hn).1 z hz
              have hf2 := (hfacP ⟨j + 2, hk⟩ b₂ he2 n hn).1 z hz
              change P₁ n z - f z = _ at hf1; change P₂ n z - f z = _ at hf2
              rw [hlin_sub n z, hf2, hf1]; ring)
      have htotal_h : Tendsto (fun n : ℕ ↦ weightedDirichletIntegral (finiteDiracMeasure c Λ) m
          (h n - (f : ℂ → ℂ))) atTop (𝓝 0) := by
        have hsum_eq : ∀ n : ℕ, r + 2 ≤ n →
            weightedDirichletIntegral (finiteDiracMeasure c Λ) m (h n - (f : ℂ → ℂ)) =
              ∑ k : Fin (r + 2), c k * weightedDirichletIntegral (Measure.dirac (Λ k)) m
                (h n - (f : ℂ → ℂ)) := fun n hn ↦ by
          simp only [weightedDirichletIntegral_def, finiteDiracMeasure_def,
            Complex.eWeightedDirichletIntegral_finset_sum_dirac Finset.univ c Λ hm]
          rw [ENNReal.toReal_sum]
          · exact Finset.sum_congr rfl fun k _ ↦ by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc k).le]
          · intro k _; refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
            rw [sub_eq_add_neg]; obtain ⟨b_lag, hb_lag⟩ := hh_form n hn
            have hp := diracModifiedTaylorPoly_dirac_props hm hn f b_lag (Λ k)
            rw [hb_lag]
            exact WeightedDirichletSpace.eWeightedDirichletIntegral_add_ne_top hp.1
              f.differentiableOn.neg hp.2.1
              (by
                rw [WeightedDirichletSpace.eWeightedDirichletIntegral_neg_fun]
                exact finiteDiracMeasure_eWeightedDirichletIntegral_dirac_ne_top hm hc Λ f k)
        have hsum0 : Tendsto (fun n : ℕ ↦ ∑ k : Fin (r + 2),
            c k * weightedDirichletIntegral (Measure.dirac (Λ k)) m (h n - (f : ℂ → ℂ)))
            atTop (𝓝 0) := by
          rw [show (0 : ℝ) = ∑ _k : Fin (r + 2), (0 : ℝ) by simp]
          exact tendsto_finsetSum Finset.univ fun k _ ↦ by
            simpa using tendsto_const_nhds.mul (hdirac_k_tendsto k)
        refine hsum0.congr' ?_
        filter_upwards [eventually_ge_atTop (r + 2)] with n hn; exact (hsum_eq n hn).symm
      refine htotal_h.congr' ?_
      filter_upwards [eventually_ge_atTop (r + 2)] with n hn; rw [hP_eq_h n hn]

end MultiPointDiracInterpolation

end Papers.arxiv_2510_26133
