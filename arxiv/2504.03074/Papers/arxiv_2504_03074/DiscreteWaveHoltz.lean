module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Donald W. Schwendeman, "An Optimal O(N) Helmholtz Solver for Complex Geometry using
   WaveHoltz and Overset Grids", arXiv:2504.03074, https://arxiv.org/abs/2504.03074. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03074.Defs
public import Papers.arxiv_2504_03074.DiscreteTimeCorrections
public import PaperLib.Analysis.SpecialFunctions.CosineFilter
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Mul

/-!
# Fully Discrete WaveHoltz Convergence Analysis (Explicit and Implicit Time-Stepping)

Formalizes Section 4.2 (`discreteAnalysis.tex`) of `arXiv:2504.03074` under standard Lean axioms:
explicit and implicit modal wave equations, trapezoidal-rule fixed-point iterations, spectral
convergence rate theorems (Theorems 2 and 3) for diagonalizable operators
$L_{ph} = \Phi\,\mathrm{diag}(-\lambda_{h,m}^2)\,\Phi^{-1}$, asymptotic range of
$\lambda^i_{h,m}$, and intended-domain witnesses on `Matrix.dirichletLaplacian1D`.
-/

public section

namespace Papers.arxiv_2504_03074

open Real Filter Matrix
open scoped Topology

/-! ### Shared linear-algebra, trapezoidal-filter, and spectral-iteration helpers -/

private lemma mat_inv_mul {I : Type*} [Fintype I] [DecidableEq I] {Φ : Matrix I I ℝ}
    (hΦ : IsUnit Φ) : Φ⁻¹ * Φ = 1 :=
  Matrix.nonsing_inv_mul Φ ((Matrix.isUnit_iff_isUnit_det Φ).mp hΦ)

private lemma mat_mul_inv {I : Type*} [Fintype I] [DecidableEq I] {Φ : Matrix I I ℝ}
    (hΦ : IsUnit Φ) : Φ * Φ⁻¹ = 1 :=
  Matrix.mul_nonsing_inv Φ ((Matrix.isUnit_iff_isUnit_det Φ).mp hΦ)

private lemma inv_mulVec_mulVec {I : Type*} [Fintype I] [DecidableEq I] {Φ : Matrix I I ℝ}
    (hΦ : IsUnit Φ) (v : I → ℝ) : Φ⁻¹ *ᵥ (Φ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, mat_inv_mul hΦ, Matrix.one_mulVec]

private lemma mulVec_inv_mulVec {I : Type*} [Fintype I] [DecidableEq I] {Φ : Matrix I I ℝ}
    (hΦ : IsUnit Φ) (v : I → ℝ) : Φ *ᵥ (Φ⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, mat_mul_inv hΦ, Matrix.one_mulVec]

private lemma inv_mulVec_conj_diag {I : Type*} [Fintype I] [DecidableEq I] {Φ : Matrix I I ℝ}
    (hΦ : IsUnit Φ) (d v : I → ℝ) :
    Φ⁻¹ *ᵥ ((Φ * diagonal d * Φ⁻¹) *ᵥ v) = diagonal d *ᵥ (Φ⁻¹ *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mat_inv_mul hΦ,
    Matrix.one_mul, Matrix.mulVec_mulVec]

private lemma sq_sub_sq_ne_zero {ω lam : ℝ} (hω : 0 < ω) (hlam0 : 0 ≤ lam) (hne : lam ≠ ω) :
    ω ^ 2 - lam ^ 2 ≠ 0 := by
  rw [show ω ^ 2 - lam ^ 2 = (ω - lam) * (ω + lam) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hne.symm) (by linarith)

private lemma symmetric_int_recurrence_zero {a b : ℝ} (ha : a ≠ 0) (D : ℤ → ℝ)
    (hrec : ∀ n : ℤ, a * (D (n + 1) + D (n - 1)) = b * D n)
    (h0 : D 0 = 0) (hsym : D 1 = D (-1)) : ∀ n : ℤ, D n = 0 := by
  have h1 : D 1 = 0 := by
    have hr := hrec 0; rw [zero_add, zero_sub, ← hsym, h0, mul_zero] at hr
    exact (mul_eq_zero.mp (by linarith : (a * 2) * D 1 = 0)).resolve_left
      (mul_ne_zero ha two_ne_zero)
  suffices ∀ n : ℤ, D n = 0 ∧ D (n + 1) = 0 from fun n ↦ (this n).1
  intro n; refine Int.induction_on n ⟨h0, h1⟩ (fun k ih ↦ ⟨ih.2, ?_⟩)
    (fun k ih ↦ ⟨?_, by simpa using ih.1⟩)
  · have hr := hrec (k + 1); rw [add_sub_cancel_right, ih.1, ih.2, add_zero, mul_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left ha
  · have hr := hrec (-k); rw [ih.1, ih.2, zero_add, mul_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left ha

/-- Uniform trapezoidal discrete cosine filter kernel at modified frequency `ωm`, step `dt`,
and `Nt` steps per period with optimal baseline `α_d(ωm Δt)`. -/
noncomputable def uniformDiscreteFilter (ωm dt : ℝ) (Nt : ℕ) (μ : ℝ) : ℝ :=
  discreteCosineFilter ωm (waveHoltzPeriod ωm) (optimalDiscreteFilterAlpha (ωm * dt)) dt Nt
    (fun n ↦ dt * uniformTrapWeight Nt n) μ

theorem uniformDiscreteFilter_def :
    uniformDiscreteFilter = fun ωm dt Nt μ ↦ discreteCosineFilter ωm (waveHoltzPeriod ωm)
      (optimalDiscreteFilterAlpha (ωm * dt)) dt Nt (fun n ↦ dt * uniformTrapWeight Nt n) μ :=
  by rfl

@[simp] theorem uniformDiscreteFilter_apply (ωm dt : ℝ) (Nt : ℕ) (μ : ℝ) :
    uniformDiscreteFilter ωm dt Nt μ = discreteCosineFilter ωm (waveHoltzPeriod ωm)
      (optimalDiscreteFilterAlpha (ωm * dt)) dt Nt (fun n ↦ dt * uniformTrapWeight Nt n) μ :=
  by rfl

/-- Uniform discrete trapezoidal filter applied to a scalar sequence `W : ℤ → ℝ`. -/
noncomputable def scalarTrapFilter (dt ωm : ℝ) (Nt : ℕ) (W : ℤ → ℝ) : ℝ :=
  (2 / waveHoltzPeriod ωm) * ∑ n ∈ Finset.range (Nt + 1),
    (dt * uniformTrapWeight Nt n) *
      (cos (ωm * ((n : ℝ) * dt)) - optimalDiscreteFilterAlpha (ωm * dt) / 2) * W n

theorem scalarTrapFilter_def :
    scalarTrapFilter = fun dt ωm Nt W ↦
      (2 / waveHoltzPeriod ωm) * ∑ n ∈ Finset.range (Nt + 1),
        (dt * uniformTrapWeight Nt n) *
          (cos (ωm * ((n : ℝ) * dt)) - optimalDiscreteFilterAlpha (ωm * dt) / 2) * W n :=
  by rfl

@[simp] theorem scalarTrapFilter_apply (dt ωm : ℝ) (Nt : ℕ) (W : ℤ → ℝ) :
    scalarTrapFilter dt ωm Nt W =
      (2 / waveHoltzPeriod ωm) * ∑ n ∈ Finset.range (Nt + 1),
        (dt * uniformTrapWeight Nt n) *
          (cos (ωm * ((n : ℝ) * dt)) - optimalDiscreteFilterAlpha (ωm * dt) / 2) * W n :=
  by rfl

/-- Uniform discrete trapezoidal filter applied to a vector sequence `seq : ℕ → (I → ℝ)`. -/
noncomputable def vecTrapFilter {I : Type*}
    (dt ωm : ℝ) (Nt : ℕ) (seq : ℕ → (I → ℝ)) : I → ℝ :=
  (2 / waveHoltzPeriod ωm) • ∑ n ∈ Finset.range (Nt + 1),
    ((dt * uniformTrapWeight Nt n) *
      (cos (ωm * ((n : ℝ) * dt)) - optimalDiscreteFilterAlpha (ωm * dt) / 2)) • seq n

theorem vecTrapFilter_def {I : Type*} :
    vecTrapFilter (I := I) = fun dt ωm Nt seq ↦
      (2 / waveHoltzPeriod ωm) • ∑ n ∈ Finset.range (Nt + 1),
        ((dt * uniformTrapWeight Nt n) *
          (cos (ωm * ((n : ℝ) * dt)) - optimalDiscreteFilterAlpha (ωm * dt) / 2)) • seq n :=
  by rfl

@[simp] theorem vecTrapFilter_apply {I : Type*}
    (dt ωm : ℝ) (Nt : ℕ) (seq : ℕ → (I → ℝ)) :
    vecTrapFilter dt ωm Nt seq = (2 / waveHoltzPeriod ωm) • ∑ n ∈ Finset.range (Nt + 1),
      ((dt * uniformTrapWeight Nt n) *
        (cos (ωm * ((n : ℝ) * dt)) - optimalDiscreteFilterAlpha (ωm * dt) / 2)) • seq n := by rfl

private lemma scalarTrapFilter_cos_lincomb (dt ωm lamm vHat uHat : ℝ) (Nt : ℕ) :
    scalarTrapFilter dt ωm Nt (fun n : ℤ ↦
        (vHat - uHat) * cos (lamm * ((n : ℝ) * dt)) + uHat * cos (ωm * ((n : ℝ) * dt))) =
      uniformDiscreteFilter ωm dt Nt lamm * vHat +
        (uniformDiscreteFilter ωm dt Nt ωm - uniformDiscreteFilter ωm dt Nt lamm) * uHat := by
  simp only [scalarTrapFilter_apply, Int.cast_natCast, mul_add, Finset.sum_add_distrib,
    uniformDiscreteFilter_apply, discreteCosineFilter_def]
  have h1 : ∀ c : ℝ, ∀ f : ℕ → ℝ,
      ∑ n ∈ Finset.range (Nt + 1), (dt * uniformTrapWeight Nt n) *
        (cos (ωm * ((n : ℝ) * dt)) - optimalDiscreteFilterAlpha (ωm * dt) / 2) * (c * f n) =
      c * ∑ n ∈ Finset.range (Nt + 1), (dt * uniformTrapWeight Nt n) *
        (cos (ωm * ((n : ℝ) * dt)) - optimalDiscreteFilterAlpha (ωm * dt) / 2) * f n :=
    fun c f ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h1]; ring

private lemma helmholtz_modal_coords {I : Type*} [Fintype I] [DecidableEq I]
    {L_ph Φ : Matrix I I ℝ} {lam : I → ℝ} {ω : ℝ} (hω : 0 < ω) (hΦ : IsUnit Φ)
    (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹)
    (hlam0 : ∀ m, 0 ≤ lam m) (hnonres : ∀ m, lam m ≠ ω)
    {f U : I → ℝ} (hU : (L_ph + ω ^ 2 • (1 : Matrix I I ℝ)) *ᵥ U = f) (m : I) :
    (Φ⁻¹ *ᵥ U) m = (Φ⁻¹ *ᵥ f) m / (ω ^ 2 - (lam m) ^ 2) := by
  have h1 := congr_arg (Φ⁻¹ *ᵥ ·) hU
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, hL, inv_mulVec_conj_diag hΦ] at h1
  have hm := congr_fun h1 m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal] at hm
  exact eq_div_of_mul_eq (sq_sub_sq_ne_zero hω (hlam0 m) (hnonres m)) (by linarith)

/-- Common spectral convergence-rate conclusion for a discrete WaveHoltz fixed-point iteration
with modal contraction factors `d : I → ℝ`. -/
def WaveHoltzConvergenceRateProp {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (L_ph Φ : Matrix I I ℝ) (ω : ℝ) (f : I → ℝ) (iter : (I → ℝ) → ℕ → (I → ℝ))
    (d : I → ℝ) : Prop :=
  let μ := Finset.univ.sup' Finset.univ_nonempty (fun m ↦ |d m|)
  (0 ≤ μ ∧ μ < 1) ∧
  ∃ U : I → ℝ, (L_ph *ᵥ U + ω ^ 2 • U = f) ∧
    (∀ U' : I → ℝ, L_ph *ᵥ U' + ω ^ 2 • U' = f → U' = U) ∧
    (∀ (V₀ : I → ℝ) (k : ℕ) (m : I),
      |(Φ⁻¹ *ᵥ (iter V₀ k - U)) m| ≤ μ ^ k * |(Φ⁻¹ *ᵥ (V₀ - U)) m|) ∧
    (∀ (V₀ : I → ℝ) (k : ℕ), ‖Φ⁻¹ *ᵥ (iter V₀ k - U)‖ ≤ μ ^ k * ‖Φ⁻¹ *ᵥ (V₀ - U)‖) ∧
    (∃ m₀ : I, μ = |d m₀| ∧ ∀ k : ℕ,
      iter (U + Φ *ᵥ Pi.single m₀ 1) k - U = d m₀ ^ k • (Φ *ᵥ Pi.single m₀ 1) ∧
      ‖Φ⁻¹ *ᵥ (iter (U + Φ *ᵥ Pi.single m₀ 1) k - U)‖ = μ ^ k) ∧
    (∀ V₀ : I → ℝ, Tendsto (iter V₀) atTop (𝓝 U))

theorem WaveHoltzConvergenceRateProp_def {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] :
    WaveHoltzConvergenceRateProp (I := I) = fun L_ph Φ ω f iter d ↦
      let μ := Finset.univ.sup' Finset.univ_nonempty (fun m ↦ |d m|)
      (0 ≤ μ ∧ μ < 1) ∧
      ∃ U : I → ℝ, (L_ph *ᵥ U + ω ^ 2 • U = f) ∧
        (∀ U' : I → ℝ, L_ph *ᵥ U' + ω ^ 2 • U' = f → U' = U) ∧
        (∀ (V₀ : I → ℝ) (k : ℕ) (m : I),
          |(Φ⁻¹ *ᵥ (iter V₀ k - U)) m| ≤ μ ^ k * |(Φ⁻¹ *ᵥ (V₀ - U)) m|) ∧
        (∀ (V₀ : I → ℝ) (k : ℕ), ‖Φ⁻¹ *ᵥ (iter V₀ k - U)‖ ≤ μ ^ k * ‖Φ⁻¹ *ᵥ (V₀ - U)‖) ∧
        (∃ m₀ : I, μ = |d m₀| ∧ ∀ k : ℕ,
          iter (U + Φ *ᵥ Pi.single m₀ 1) k - U = d m₀ ^ k • (Φ *ᵥ Pi.single m₀ 1) ∧
          ‖Φ⁻¹ *ᵥ (iter (U + Φ *ᵥ Pi.single m₀ 1) k - U)‖ = μ ^ k) ∧
        (∀ V₀ : I → ℝ, Tendsto (iter V₀) atTop (𝓝 U)) := by rfl

private lemma spectral_fpi_convergence {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {L_ph Φ : Matrix I I ℝ} {lam d : I → ℝ} {ω : ℝ} (hω : 0 < ω) (hΦ : IsUnit Φ)
    (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹)
    (hlam0 : ∀ m, 0 ≤ lam m) (hnonres : ∀ m, lam m ≠ ω) (hd : ∀ m, |d m| < 1)
    (f : I → ℝ) (step : (I → ℝ) → (I → ℝ))
    (hstep : ∀ U V : I → ℝ, (L_ph + ω ^ 2 • (1 : Matrix I I ℝ)) *ᵥ U = f →
      step V - U = (Φ * diagonal d * Φ⁻¹) *ᵥ (V - U)) :
    WaveHoltzConvergenceRateProp L_ph Φ ω f (fun V₀ k ↦ step^[k] V₀) d := by
  dsimp only [WaveHoltzConvergenceRateProp]
  set μ := Finset.univ.sup' Finset.univ_nonempty (fun m ↦ |d m|) with hμ_def
  obtain ⟨m₁, _, hm₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m ↦ |d m|)
  rw [← hμ_def] at hm₁
  have hμ0 : 0 ≤ μ := hm₁ ▸ abs_nonneg (d m₁)
  have hμ1 : μ < 1 := (Finset.sup'_lt_iff _).mpr fun m _ ↦ hd m
  let U : I → ℝ := Φ *ᵥ (fun m ↦ (Φ⁻¹ *ᵥ f) m / (ω ^ 2 - (lam m) ^ 2))
  have hU_sol : L_ph *ᵥ U + ω ^ 2 • U = f := by
    have hinv : Φ⁻¹ *ᵥ (L_ph *ᵥ U + ω ^ 2 • U) = Φ⁻¹ *ᵥ f := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hL, inv_mulVec_conj_diag hΦ]; ext m
      simp only [U, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
        inv_mulVec_mulVec hΦ]
      have hne := sq_sub_sq_ne_zero hω (hlam0 m) (hnonres m); field_simp [hne]; ring
    rw [← mulVec_inv_mulVec hΦ (_ + _), hinv, mulVec_inv_mulVec hΦ]
  have hU_mat : (L_ph + ω ^ 2 • (1 : Matrix I I ℝ)) *ᵥ U = f := by
    rwa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hU_uniq : ∀ U' : I → ℝ, L_ph *ᵥ U' + ω ^ 2 • U' = f → U' = U := fun U' hU' ↦ by
    have hmat' : (L_ph + ω ^ 2 • (1 : Matrix I I ℝ)) *ᵥ U' = f := by
      rwa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hinv : Φ⁻¹ *ᵥ U' = Φ⁻¹ *ᵥ U := by
      ext m; rw [helmholtz_modal_coords hω hΦ hL hlam0 hnonres hmat' m]
      simp only [U, inv_mulVec_mulVec hΦ]
    rw [← mulVec_inv_mulVec hΦ U', hinv, mulVec_inv_mulVec hΦ]
  have hmodal : ∀ (V₀ : I → ℝ) (k : ℕ) (m : I),
      (Φ⁻¹ *ᵥ (step^[k] V₀ - U)) m = d m ^ k * (Φ⁻¹ *ᵥ (V₀ - U)) m := fun V₀ k ↦ by
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m; rw [Function.iterate_succ_apply', hstep U (step^[k] V₀) hU_mat,
        inv_mulVec_conj_diag hΦ, Matrix.mulVec_diagonal, ih m, pow_succ']; ring
  have hcoord : ∀ (V₀ : I → ℝ) (k : ℕ) (m : I),
      |(Φ⁻¹ *ᵥ (step^[k] V₀ - U)) m| ≤ μ ^ k * |(Φ⁻¹ *ᵥ (V₀ - U)) m| := fun V₀ k m ↦ by
    rw [hmodal V₀ k m, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ m)) k) (abs_nonneg _)
  have hnorm : ∀ (V₀ : I → ℝ) (k : ℕ),
      ‖Φ⁻¹ *ᵥ (step^[k] V₀ - U)‖ ≤ μ ^ k * ‖Φ⁻¹ *ᵥ (V₀ - U)‖ := fun V₀ k ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hμ0 k) (norm_nonneg _))).mpr fun m ↦ by
      rw [Real.norm_eq_abs]
      refine le_trans (hcoord V₀ k m) (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hμ0 k))
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (Φ⁻¹ *ᵥ (V₀ - U)) m
  have hsharp : ∃ m₀ : I, μ = |d m₀| ∧ ∀ k : ℕ,
      step^[k] (U + Φ *ᵥ Pi.single m₀ 1) - U = d m₀ ^ k • (Φ *ᵥ Pi.single m₀ 1) ∧
      ‖Φ⁻¹ *ᵥ (step^[k] (U + Φ *ᵥ Pi.single m₀ 1) - U)‖ = μ ^ k := by
    refine ⟨m₁, hm₁, fun k ↦ ?_⟩
    have hinv_k : Φ⁻¹ *ᵥ (step^[k] (U + Φ *ᵥ Pi.single m₁ 1) - U) = d m₁ ^ k • Pi.single m₁ 1 := by
      ext m; rw [hmodal _ k m, add_sub_cancel_left, inv_mulVec_mulVec hΦ, Pi.smul_apply,
        smul_eq_mul]
      by_cases hm : m = m₁ <;> [ (subst hm; simp); simp [Pi.single_eq_of_ne hm] ]
    have hns : ‖d m₁ ^ k • Pi.single m₁ (1 : ℝ)‖ = |d m₁ ^ k| := le_antisymm
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun m ↦ by
        by_cases hm : m = m₁ <;> [ (subst hm; simp [Real.norm_eq_abs]);
          simp [Pi.single_eq_of_ne hm] ])
      (by have h := norm_le_pi_norm (d m₁ ^ k • Pi.single m₁ (1 : ℝ)) m₁
          simpa [Real.norm_eq_abs] using h)
    exact ⟨by rw [← mulVec_inv_mulVec hΦ (_ - U), hinv_k, Matrix.mulVec_smul],
      by rw [hinv_k, hns, abs_pow, ← hm₁]⟩
  have htendsto : ∀ V₀ : I → ℝ, Tendsto (fun k ↦ step^[k] V₀) atTop (𝓝 U) := fun V₀ ↦ by
    have hcont : Continuous fun v : I → ℝ ↦ Φ *ᵥ v :=
      continuous_pi fun i ↦ by change Continuous fun v : I → ℝ ↦ ∑ j : I, Φ i j * v j; fun_prop
    have hinv_z : Tendsto (fun k : ℕ ↦ Φ⁻¹ *ᵥ (step^[k] V₀ - U)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ hnorm V₀ k) <| by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const ‖Φ⁻¹ *ᵥ (V₀ - U)‖
    have hdiff_z : Tendsto (fun k : ℕ ↦ step^[k] V₀ - U) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mulVec_inv_mulVec hΦ, Matrix.mulVec_zero] using
        (hcont.tendsto 0).comp hinv_z
    simpa only [add_sub_cancel, add_zero] using (tendsto_const_nhds (x := U)).add hdiff_z
  exact ⟨⟨hμ0, hμ1⟩, U, hU_sol, hU_uniq, hcoord, hnorm, hsharp, htendsto⟩

private lemma trapFilter_sub_sol {I : Type*} [Fintype I] [DecidableEq I]
    {L_ph Φ : Matrix I I ℝ} {lam : I → ℝ} {ω dt ωm : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hΦ : IsUnit Φ) (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹)
    (hlam0 : ∀ m, 0 ≤ lam m) (hnonres : ∀ m, lam m ≠ ω)
    {f U : I → ℝ} (hU : (L_ph + ω ^ 2 • (1 : Matrix I I ℝ)) *ᵥ U = f) (V : I → ℝ)
    (seq : ℕ → (I → ℝ)) (modal : I → ℤ → ℝ) (d : I → ℝ)
    (hseq : ∀ n : ℕ, Φ⁻¹ *ᵥ seq n = fun m ↦ modal m n)
    (hfilt : ∀ m : I, scalarTrapFilter dt ωm Nt (modal m) -
        (Φ⁻¹ *ᵥ f) m / (ω ^ 2 - (lam m) ^ 2) =
      d m * ((Φ⁻¹ *ᵥ V) m - (Φ⁻¹ *ᵥ f) m / (ω ^ 2 - (lam m) ^ 2))) :
    vecTrapFilter dt ωm Nt seq - U = (Φ * diagonal d * Φ⁻¹) *ᵥ (V - U) := by
  have hsum : ∀ (s : Finset ℕ) (v : ℕ → I → ℝ), Φ⁻¹ *ᵥ ∑ n ∈ s, v n = ∑ n ∈ s, Φ⁻¹ *ᵥ v n := by
    intro s v; induction s using Finset.induction_on with
    | empty => simp [Matrix.mulVec_zero]
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, ih]
  have hinv : Φ⁻¹ *ᵥ (vecTrapFilter dt ωm Nt seq - U) =
      Φ⁻¹ *ᵥ ((Φ * diagonal d * Φ⁻¹) *ᵥ (V - U)) := by
    rw [inv_mulVec_conj_diag hΦ, Matrix.mulVec_sub, vecTrapFilter_apply, Matrix.mulVec_smul, hsum]
    ext m
    simp only [Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Matrix.mulVec_diagonal, Matrix.mulVec_sub]
    rw [Finset.sum_congr rfl fun n _ ↦ by rw [hseq n],
      helmholtz_modal_coords hω hΦ hL hlam0 hnonres hU m]; exact hfilt m
  rw [← mulVec_inv_mulVec hΦ (_ - U), hinv, mulVec_inv_mulVec hΦ]

private lemma modal_seq_ind {I : Type*} [Fintype I] [DecidableEq I] (Φ : Matrix I I ℝ)
    (seq : ℕ → (I → ℝ)) (modal : I → ℤ → ℝ)
    (h0 : ∀ m, (Φ⁻¹ *ᵥ seq 0) m = modal m 0) (h1 : ∀ m, (Φ⁻¹ *ᵥ seq 1) m = modal m 1)
    (hstep : ∀ k : ℕ, (∀ m, (Φ⁻¹ *ᵥ seq k) m = modal m k) →
      (∀ m, (Φ⁻¹ *ᵥ seq (k + 1)) m = modal m (k + 1 : ℕ)) →
      ∀ m, (Φ⁻¹ *ᵥ seq (k + 2)) m = modal m (k + 2 : ℕ)) (n : ℕ) :
    Φ⁻¹ *ᵥ seq n = fun m ↦ modal m n := by
  suffices ∀ k : ℕ, (∀ m, (Φ⁻¹ *ᵥ seq k) m = modal m k) ∧
      (∀ m, (Φ⁻¹ *ᵥ seq (k + 1)) m = modal m (k + 1 : ℕ)) from funext (this n).1
  intro k; induction k with
  | zero => exact ⟨h0, by simpa using h1⟩
  | succ k ih => exact ⟨ih.2, hstep k ih.1 ih.2⟩

/-! ### 1. Fully discrete explicit modal ODE and fixed-point iteration -/

/-- Exact modal solution $\widehat{W}^n$ to the fully discrete explicit wave ODE. -/
noncomputable def explicitModalWaveSol (ω lam vHat fHat : ℝ) (Nt : ℕ) (n : ℤ) : ℝ :=
  (vHat - fHat / (ω ^ 2 - lam ^ 2)) *
      cos (explicitAdjustedEig (explicitTimeStep ω Nt) lam * ((n : ℝ) * explicitTimeStep ω Nt)) +
    (fHat / (ω ^ 2 - lam ^ 2)) *
      cos (explicitModifiedFreq ω Nt * ((n : ℝ) * explicitTimeStep ω Nt))

theorem explicitModalWaveSol_def :
    explicitModalWaveSol = fun (ω lam vHat fHat : ℝ) (Nt : ℕ) (n : ℤ) ↦
      (vHat - fHat / (ω ^ 2 - lam ^ 2)) *
          cos (explicitAdjustedEig (explicitTimeStep ω Nt) lam *
            ((n : ℝ) * explicitTimeStep ω Nt)) +
        (fHat / (ω ^ 2 - lam ^ 2)) *
          cos (explicitModifiedFreq ω Nt * ((n : ℝ) * explicitTimeStep ω Nt)) := by rfl

@[simp] theorem explicitModalWaveSol_apply (ω lam vHat fHat : ℝ) (Nt : ℕ) (n : ℤ) :
    explicitModalWaveSol ω lam vHat fHat Nt n =
      (vHat - fHat / (ω ^ 2 - lam ^ 2)) *
          cos (explicitAdjustedEig (explicitTimeStep ω Nt) lam *
            ((n : ℝ) * explicitTimeStep ω Nt)) +
        (fHat / (ω ^ 2 - lam ^ 2)) *
          cos (explicitModifiedFreq ω Nt * ((n : ℝ) * explicitTimeStep ω Nt)) := by rfl

theorem explicitModalWaveSol_zero (ω lam vHat fHat : ℝ) (Nt : ℕ) :
    explicitModalWaveSol ω lam vHat fHat Nt 0 = vHat := by simp

theorem centeredDiff_explicitModalWaveSol_zero (ω lam vHat fHat : ℝ) (Nt : ℕ) :
    centeredDiff (explicitTimeStep ω Nt) (explicitModalWaveSol ω lam vHat fHat Nt) 0 = 0 := by
  simp [centeredDiff_apply, explicitModalWaveSol_apply]

/-- Range $\lambda^e \in [0, \pi / \Delta t]$ under $\Delta t > 0$ and $\lambda \ge 0$. -/
theorem explicitAdjustedEig_mem_Icc {dt lam : ℝ} (hdt : 0 < dt) (hlam0 : 0 ≤ lam) :
    explicitAdjustedEig dt lam ∈ Set.Icc 0 (π / dt) := by
  rw [explicitAdjustedEig_apply]
  refine ⟨mul_nonneg (by positivity) (arcsin_nonneg.mpr (by positivity)), ?_⟩
  calc (2 / dt) * arcsin (lam * dt / 2) ≤ (2 / dt) * (π / 2) :=
        mul_le_mul_of_nonneg_left (arcsin_le_pi_div_two _) (by positivity)
    _ = π / dt := by field_simp [hdt.ne']

/-- Injectivity at $\omega_e$: $\lambda^e = \omega_e \iff \lambda = \omega$. -/
theorem explicitAdjustedEig_eq_iff {ω lam : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt)
    (hlam0 : 0 ≤ lam) (hCFL : lam * explicitTimeStep ω Nt ≤ 2) :
    explicitAdjustedEig (explicitTimeStep ω Nt) lam = explicitModifiedFreq ω Nt ↔ lam = ω := by
  set dt := explicitTimeStep ω Nt; have hdt : 0 < dt := explicitTimeStep_pos hω hNt
  rw [explicitModifiedFreq_eq_arcsin hω hNt, explicitAdjustedEig_apply, explicitAdjustedEig_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsin := congr_arg sin (mul_left_cancel₀ (div_ne_zero two_ne_zero hdt.ne') h)
  have hωa : ω * dt / 2 = sin (π / (Nt : ℝ)) := by
    simp only [dt, explicitTimeStep_apply]; field_simp [hω.ne']
  rw [sin_arcsin (by linarith [mul_nonneg hlam0 hdt.le]) (by linarith),
    sin_arcsin (hωa ▸ neg_one_le_sin _) (hωa ▸ sin_le_one _)] at hsin
  exact mul_right_cancel₀ hdt.ne' (by linarith)

/-- The explicit discrete cosine filter evaluates to $1$ at $\omega_e$ ($N_t \ge 3$). -/
theorem explicitFilter_self_eq_one {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 3 ≤ Nt) :
    uniformDiscreteFilter (explicitModifiedFreq ω Nt) (explicitTimeStep ω Nt) Nt
      (explicitModifiedFreq ω Nt) = 1 := by
  rw [uniformDiscreteFilter_apply]; have hNt2 : 2 ≤ Nt := by omega
  have hNt_ge : (3 : ℝ) ≤ Nt := by exact_mod_cast hNt
  have hθ := explicitModifiedFreq_mul_timeStep hω hNt2
  refine discreteCosineFilter_uniformTrap_self (Np := 1) (by omega)
    (explicitTimeStep_pos hω hNt2).ne' (explicitModifiedPeriod_eq hω hNt2)
    (by rw [hθ, Nat.cast_one, mul_one]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)))
    (by rw [hθ]; exact ⟨by positivity, by rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]⟩) _

/-- Strict contraction $|\beta_d(\lambda^e)| < 1$ for $N_t \ge 5$, $\lambda \ge 0$,
$\lambda \Delta t \le 2$, and $\lambda \neq \omega$. -/
theorem abs_explicitFilter_lt_one {ω lam : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt)
    (hlam0 : 0 ≤ lam) (hCFL : lam * explicitTimeStep ω Nt ≤ 2) (hne : lam ≠ ω) :
    |uniformDiscreteFilter (explicitModifiedFreq ω Nt) (explicitTimeStep ω Nt) Nt
      (explicitAdjustedEig (explicitTimeStep ω Nt) lam)| < 1 := by
  rw [uniformDiscreteFilter_apply]; have hNt2 : 2 ≤ Nt := by omega
  have hdt_eq : explicitTimeStep ω Nt = waveHoltzPeriod (explicitModifiedFreq ω Nt) / (Nt : ℝ) := by
    rw [explicitModifiedPeriod_eq hω hNt2,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact abs_discreteCosineFilter_opt_lt_one (explicitModifiedFreq_pos hω hNt2) hNt rfl hdt_eq
    (explicitAdjustedEig_mem_Icc (explicitTimeStep_pos hω hNt2) hlam0)
    ((explicitAdjustedEig_eq_iff hω hNt2 hlam0 hCFL).not.mpr hne)

/-- Exact explicit modal recurrence
$D_+ D_- \widehat{W}^n = -\lambda^2 \widehat{W}^n - \widehat{f} \cos(\omega_e n \Delta t)$. -/
theorem explicitModalWaveSol_recurrence {ω lam : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt)
    (hlam0 : 0 ≤ lam) (hCFL : lam * explicitTimeStep ω Nt ≤ 2) (hne : lam ≠ ω)
    (vHat fHat : ℝ) (n : ℤ) :
    secondOrderDiff (explicitTimeStep ω Nt) (explicitModalWaveSol ω lam vHat fHat Nt) n =
      -(lam ^ 2) * explicitModalWaveSol ω lam vHat fHat Nt n -
        fHat * cos (explicitModifiedFreq ω Nt * ((n : ℝ) * explicitTimeStep ω Nt)) := by
  set dt := explicitTimeStep ω Nt; set ωe := explicitModifiedFreq ω Nt
  set lame := explicitAdjustedEig dt lam; set uHat := fHat / (ω ^ 2 - lam ^ 2)
  have hdt : 0 < dt := explicitTimeStep_pos hω hNt
  have hmul : ∀ θ A : ℝ, secondOrderDiff dt (fun k ↦ A * cos (θ * ((k : ℝ) * dt))) n =
      -(4 * sin (θ * dt / 2) ^ 2 / dt ^ 2) * A * cos (θ * ((n : ℝ) * dt)) := fun θ A ↦ by
    rw [show secondOrderDiff dt (fun k ↦ A * cos (θ * ((k : ℝ) * dt))) n =
        A * secondOrderDiff dt (fun k ↦ cos ((θ * dt) * (k : ℝ))) n by
        simp only [secondOrderDiff_apply, mul_comm (θ * dt) _, mul_left_comm]; ring,
      secondOrderDiff_cos, show (θ * dt) * (n : ℝ) = θ * ((n : ℝ) * dt) by ring]; ring
  have hdisp_lam : 4 * sin (lame * dt / 2) ^ 2 / dt ^ 2 = lam ^ 2 := by
    rw [show lame * dt / 2 = arcsin (lam * dt / 2) by
        simp only [lame, explicitAdjustedEig_apply]; field_simp [hdt.ne'],
      sin_arcsin (by linarith [mul_nonneg hlam0 hdt.le]) (by linarith)]
    field_simp [hdt.ne']; ring
  have hdisp_ω : 4 * sin (ωe * dt / 2) ^ 2 / dt ^ 2 = ω ^ 2 := by
    rw [show 4 * sin (ωe * dt / 2) ^ 2 / dt ^ 2 = (sin (ωe * dt / 2) / (dt / 2)) ^ 2 by
      field_simp [hdt.ne']; ring, explicitModifiedFreq_dispersion hω hNt]
  rw [show secondOrderDiff dt (explicitModalWaveSol ω lam vHat fHat Nt) n =
      secondOrderDiff dt (fun k ↦ (vHat - uHat) * cos (lame * ((k : ℝ) * dt))) n +
      secondOrderDiff dt (fun k ↦ uHat * cos (ωe * ((k : ℝ) * dt))) n by
      simp only [secondOrderDiff_apply, explicitModalWaveSol_apply]; ring,
    hmul, hmul, hdisp_lam, hdisp_ω, explicitModalWaveSol_apply]
  linear_combination -cos (ωe * ((n : ℝ) * dt)) *
    mul_div_cancel₀ fHat (sq_sub_sq_ne_zero hω hlam0 hne)

/-- First time-step identity for the explicit modal wave solution. -/
theorem explicitModalWaveSol_firstStep {ω lam : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt)
    (hlam0 : 0 ≤ lam) (hCFL : lam * explicitTimeStep ω Nt ≤ 2) (hne : lam ≠ ω)
    (vHat fHat : ℝ) :
    explicitModalWaveSol ω lam vHat fHat Nt 1 =
      explicitModalWaveSol ω lam vHat fHat Nt 0 + (explicitTimeStep ω Nt ^ 2 / 2) *
        (-(lam ^ 2) * explicitModalWaveSol ω lam vHat fHat Nt 0 - fHat) := by
  have hdt : explicitTimeStep ω Nt ≠ 0 := (explicitTimeStep_pos hω hNt).ne'
  have hrec := explicitModalWaveSol_recurrence hω hNt hlam0 hCFL hne vHat fHat 0
  have hsym := (centeredDiff_zero_eq_zero_iff hdt _).mp
    (centeredDiff_explicitModalWaveSol_zero ω lam vHat fHat Nt)
  rw [secondOrderDiff_apply, zero_add, zero_sub, ← hsym] at hrec
  simp only [Int.cast_zero, zero_mul, mul_zero, cos_zero, mul_one] at hrec
  rw [div_eq_iff (pow_ne_zero 2 hdt)] at hrec; linarith

/-- Uniqueness of the explicit modal wave solution on $\mathbb{Z}$. -/
theorem explicitModalWaveSol_unique {ω lam vHat fHat : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt)
    (hlam0 : 0 ≤ lam) (hCFL : lam * explicitTimeStep ω Nt ≤ 2) (hne : lam ≠ ω) {W : ℤ → ℝ}
    (hrec : ∀ n : ℤ, secondOrderDiff (explicitTimeStep ω Nt) W n = -(lam ^ 2) * W n -
      fHat * cos (explicitModifiedFreq ω Nt * ((n : ℝ) * explicitTimeStep ω Nt)))
    (h0 : W 0 = vHat) (hd0 : centeredDiff (explicitTimeStep ω Nt) W 0 = 0) :
    W = explicitModalWaveSol ω lam vHat fHat Nt := by
  set dt := explicitTimeStep ω Nt; set V := explicitModalWaveSol ω lam vHat fHat Nt
  have hdt : dt ≠ 0 := (explicitTimeStep_pos hω hNt).ne'
  have hW := (centeredDiff_zero_eq_zero_iff hdt W).mp hd0
  have hV := (centeredDiff_zero_eq_zero_iff hdt V).mp (centeredDiff_explicitModalWaveSol_zero ..)
  exact funext fun n ↦ sub_eq_zero.mp <|
    symmetric_int_recurrence_zero (a := 1) one_ne_zero (b := 2 - dt ^ 2 * lam ^ 2)
      (fun k ↦ W k - V k) (fun m ↦ by
        have ha := hrec m
        have hb := explicitModalWaveSol_recurrence hω hNt hlam0 hCFL hne vHat fHat m
        rw [secondOrderDiff_apply, div_eq_iff (pow_ne_zero 2 hdt)] at ha hb
        change 1 * ((W (m + 1) - V (m + 1)) + (W (m - 1) - V (m - 1))) =
          (2 - dt ^ 2 * lam ^ 2) * (W m - V m); linarith)
      (by simp [V, h0]) (by linarith) n

/-- Exact trapezoidal time-filter identity for `explicitModalWaveSol`. -/
theorem explicitModalFilter_eq (ω lam vHat fHat : ℝ) (Nt : ℕ) :
    scalarTrapFilter (explicitTimeStep ω Nt) (explicitModifiedFreq ω Nt) Nt
        (explicitModalWaveSol ω lam vHat fHat Nt) =
      uniformDiscreteFilter (explicitModifiedFreq ω Nt) (explicitTimeStep ω Nt) Nt
          (explicitAdjustedEig (explicitTimeStep ω Nt) lam) * vHat +
        (uniformDiscreteFilter (explicitModifiedFreq ω Nt) (explicitTimeStep ω Nt) Nt
            (explicitModifiedFreq ω Nt) -
          uniformDiscreteFilter (explicitModifiedFreq ω Nt) (explicitTimeStep ω Nt) Nt
            (explicitAdjustedEig (explicitTimeStep ω Nt) lam)) *
          (fHat / (ω ^ 2 - lam ^ 2)) :=
  scalarTrapFilter_cos_lincomb ..

/-- Error-propagation form of the explicit modal filter for $N_t \ge 3$. -/
theorem explicitModalFilter_sub_eq {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 3 ≤ Nt)
    (lam vHat fHat : ℝ) :
    scalarTrapFilter (explicitTimeStep ω Nt) (explicitModifiedFreq ω Nt) Nt
        (explicitModalWaveSol ω lam vHat fHat Nt) - fHat / (ω ^ 2 - lam ^ 2) =
      uniformDiscreteFilter (explicitModifiedFreq ω Nt) (explicitTimeStep ω Nt) Nt
          (explicitAdjustedEig (explicitTimeStep ω Nt) lam) *
        (vHat - fHat / (ω ^ 2 - lam ^ 2)) := by
  rw [explicitModalFilter_eq, explicitFilter_self_eq_one hω hNt]; ring

/-! ### 2. Matrix-level fully discrete explicit WaveHoltz and Theorem 2 -/

section MatrixExplicit
variable {I : Type*} [Fintype I]

/-- Explicit second-order discrete wave time-stepper $W^n$ initialized at $W^0 = V$ with
zero initial centered velocity $D_0 W^0 = 0$. -/
noncomputable def explicitWaveStepSeq (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (V f : I → ℝ) : ℕ → (I → ℝ)
  | 0 => V
  | 1 => V + (explicitTimeStep ω Nt ^ 2 / 2) • (L_ph *ᵥ V - f)
  | n + 2 =>
      let dt := explicitTimeStep ω Nt; let ωe := explicitModifiedFreq ω Nt
      (2 : ℝ) • explicitWaveStepSeq L_ph ω Nt V f (n + 1) -
        explicitWaveStepSeq L_ph ω Nt V f n +
        dt ^ 2 • (L_ph *ᵥ explicitWaveStepSeq L_ph ω Nt V f (n + 1) -
          cos (ωe * (((n + 1 : ℕ) : ℝ) * dt)) • f)

@[simp] theorem explicitWaveStepSeq_zero (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ) (V f : I → ℝ) :
    explicitWaveStepSeq L_ph ω Nt V f 0 = V := by rfl

theorem explicitWaveStepSeq_one (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ) (V f : I → ℝ) :
    explicitWaveStepSeq L_ph ω Nt V f 1 =
      V + (explicitTimeStep ω Nt ^ 2 / 2) • (L_ph *ᵥ V - f) := by rfl

theorem explicitWaveStepSeq_succ_succ (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (V f : I → ℝ) (n : ℕ) :
    explicitWaveStepSeq L_ph ω Nt V f (n + 2) =
      (2 : ℝ) • explicitWaveStepSeq L_ph ω Nt V f (n + 1) -
        explicitWaveStepSeq L_ph ω Nt V f n + explicitTimeStep ω Nt ^ 2 •
          (L_ph *ᵥ explicitWaveStepSeq L_ph ω Nt V f (n + 1) -
            cos (explicitModifiedFreq ω Nt * (((n + 1 : ℕ) : ℝ) * explicitTimeStep ω Nt)) • f) :=
  by rfl

/-- Single fully discrete explicit WaveHoltz fixed-point iteration step. -/
noncomputable def explicitWaveHoltzStep (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (f V : I → ℝ) : I → ℝ :=
  vecTrapFilter (explicitTimeStep ω Nt) (explicitModifiedFreq ω Nt) Nt
    (explicitWaveStepSeq L_ph ω Nt V f)

theorem explicitWaveHoltzStep_apply (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ) (f V : I → ℝ) :
    explicitWaveHoltzStep L_ph ω Nt f V =
      vecTrapFilter (explicitTimeStep ω Nt) (explicitModifiedFreq ω Nt) Nt
        (explicitWaveStepSeq L_ph ω Nt V f) := by rfl

/-- $k$-th iterate $V^{(k)}$ of the fully discrete explicit WaveHoltz fixed-point iteration. -/
noncomputable def explicitWaveHoltzIter (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (f V₀ : I → ℝ) (k : ℕ) : I → ℝ :=
  (explicitWaveHoltzStep L_ph ω Nt f)^[k] V₀

@[simp] theorem explicitWaveHoltzIter_zero (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (f V₀ : I → ℝ) : explicitWaveHoltzIter L_ph ω Nt f V₀ 0 = V₀ := by rfl

@[simp] theorem explicitWaveHoltzIter_succ (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (f V₀ : I → ℝ) (k : ℕ) :
    explicitWaveHoltzIter L_ph ω Nt f V₀ (k + 1) =
      explicitWaveHoltzStep L_ph ω Nt f (explicitWaveHoltzIter L_ph ω Nt f V₀ k) := by
  simp [explicitWaveHoltzIter, Function.iterate_succ_apply']

/-- Exact explicit WaveHoltz iteration matrix
$S_E = \Phi\,\mathrm{diag}\bigl(\beta_d(\lambda^e_{h,m})\bigr)\,\Phi^{-1}$. -/
noncomputable def explicitIterMatrix [DecidableEq I]
    (Φ : Matrix I I ℝ) (lam : I → ℝ) (ω : ℝ) (Nt : ℕ) : Matrix I I ℝ :=
  Φ * diagonal (fun m ↦ uniformDiscreteFilter (explicitModifiedFreq ω Nt) (explicitTimeStep ω Nt)
    Nt (explicitAdjustedEig (explicitTimeStep ω Nt) (lam m))) * Φ⁻¹

theorem explicitIterMatrix_apply [DecidableEq I]
    (Φ : Matrix I I ℝ) (lam : I → ℝ) (ω : ℝ) (Nt : ℕ) :
    explicitIterMatrix Φ lam ω Nt = Φ * diagonal (fun m ↦
      uniformDiscreteFilter (explicitModifiedFreq ω Nt) (explicitTimeStep ω Nt) Nt
        (explicitAdjustedEig (explicitTimeStep ω Nt) (lam m))) * Φ⁻¹ := by rfl

/-- Modal decomposition of `explicitWaveStepSeq` in the eigenvector basis $\Phi$. -/
theorem explicitWaveStepSeq_eq_modal [DecidableEq I]
    {L_ph Φ : Matrix I I ℝ} {lam : I → ℝ} {ω : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hNt : 2 ≤ Nt) (hΦ : IsUnit Φ)
    (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹)
    (hlam0 : ∀ m, 0 ≤ lam m) (hCFL : ∀ m, lam m * explicitTimeStep ω Nt ≤ 2)
    (hnonres : ∀ m, lam m ≠ ω) (V f : I → ℝ) (n : ℕ) :
    Φ⁻¹ *ᵥ explicitWaveStepSeq L_ph ω Nt V f n =
      fun m ↦ explicitModalWaveSol ω (lam m) ((Φ⁻¹ *ᵥ V) m) ((Φ⁻¹ *ᵥ f) m) Nt n := by
  have hdt : explicitTimeStep ω Nt ≠ 0 := (explicitTimeStep_pos hω hNt).ne'
  have hL_act : ∀ v : I → ℝ, Φ⁻¹ *ᵥ (L_ph *ᵥ v) = diagonal (fun m ↦ -(lam m) ^ 2) *ᵥ (Φ⁻¹ *ᵥ v) :=
    fun v ↦ by rw [hL, inv_mulVec_conj_diag hΦ]
  refine modal_seq_ind Φ _ _ (fun m ↦ by simp) (fun m ↦ ?_) (fun k ih0 ih1 m ↦ ?_) n
  · rw [explicitWaveStepSeq_one, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, hL_act]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    simpa only [explicitModalWaveSol_zero] using
      (explicitModalWaveSol_firstStep hω hNt (hlam0 m) (hCFL m) (hnonres m) _ _).symm
  · rw [explicitWaveStepSeq_succ_succ, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hL_act]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
      ih0 m, ih1 m]
    have hrec := explicitModalWaveSol_recurrence hω hNt (hlam0 m) (hCFL m) (hnonres m)
      ((Φ⁻¹ *ᵥ V) m) ((Φ⁻¹ *ᵥ f) m) ((k + 1 : ℕ) : ℤ)
    rw [secondOrderDiff_apply, div_eq_iff (pow_ne_zero 2 hdt),
      show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, Int.cast_natCast] at hrec; linarith

/-- Exact affine error propagation for a single explicit WaveHoltz step. -/
theorem explicitWaveHoltzStep_sub_sol [DecidableEq I]
    {L_ph Φ : Matrix I I ℝ} {lam : I → ℝ} {ω : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hNt : 3 ≤ Nt) (hΦ : IsUnit Φ)
    (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹)
    (hlam0 : ∀ m, 0 ≤ lam m) (hCFL : ∀ m, lam m * explicitTimeStep ω Nt ≤ 2)
    (hnonres : ∀ m, lam m ≠ ω)
    {f U : I → ℝ} (hU : (L_ph + ω ^ 2 • (1 : Matrix I I ℝ)) *ᵥ U = f) (V : I → ℝ) :
    explicitWaveHoltzStep L_ph ω Nt f V - U = explicitIterMatrix Φ lam ω Nt *ᵥ (V - U) := by
  rw [explicitWaveHoltzStep_apply, explicitIterMatrix_apply]
  exact trapFilter_sub_sol hω hΦ hL hlam0 hnonres hU V _ _ _
    (explicitWaveStepSeq_eq_modal hω (by omega) hΦ hL hlam0 hCFL hnonres V f)
    (fun m ↦ explicitModalFilter_sub_eq hω hNt (lam m) ((Φ⁻¹ *ᵥ V) m) ((Φ⁻¹ *ᵥ f) m))

/-- **Theorem 2 (Fully Discrete Explicit WaveHoltz Convergence Rate)**:
for any diagonalizable operator $L_{ph} = \Phi\,\mathrm{diag}(-\lambda_{h,m}^2)\,\Phi^{-1}$
with $\lambda_{h,m} \ge 0$, $\lambda_{h,m} \Delta t \le 2$, and $\lambda_{h,m} \neq \omega$
($N_t \ge 5$), the explicit WaveHoltz iteration has strict contraction factor
$\mu_E = \max_m |\beta_d(\lambda^e_{h,m})| < 1$, converges globally to the unique discrete
Helmholtz solution $U$, and attains the exact rate $\mu_E^k$ on the maximizing eigenmode. -/
theorem fullyDiscreteExplicitWaveHoltz_convergence_rate [DecidableEq I] [Nonempty I]
    {L_ph Φ : Matrix I I ℝ} {lam : I → ℝ} {ω : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hNt : 5 ≤ Nt) (hΦ : IsUnit Φ)
    (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹)
    (hlam0 : ∀ m, 0 ≤ lam m) (hCFL : ∀ m, lam m * explicitTimeStep ω Nt ≤ 2)
    (hnonres : ∀ m, lam m ≠ ω) (f : I → ℝ) :
    WaveHoltzConvergenceRateProp L_ph Φ ω f (explicitWaveHoltzIter L_ph ω Nt f)
      (fun m ↦ uniformDiscreteFilter (explicitModifiedFreq ω Nt) (explicitTimeStep ω Nt) Nt
        (explicitAdjustedEig (explicitTimeStep ω Nt) (lam m))) :=
  spectral_fpi_convergence hω hΦ hL hlam0 hnonres
    (fun m ↦ abs_explicitFilter_lt_one hω hNt (hlam0 m) (hCFL m) (hnonres m))
    f (explicitWaveHoltzStep L_ph ω Nt f) (fun _ V hU ↦ by
      simpa only [explicitIterMatrix_apply] using
        explicitWaveHoltzStep_sub_sol hω (by omega) hΦ hL hlam0 hCFL hnonres hU V)

end MatrixExplicit

/-! ### 3. Fully discrete implicit modal ODE, range of $\lambda^i_{h,m}$, and Theorem 3 -/

/-- Exact upper-limit identity $\pi / (2 \Delta t) = \omega_i N_t / 4$. -/
theorem pi_div_two_mul_implicitTimeStep_eq {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    π / (2 * implicitTimeStep ω Nt) = implicitModifiedFreq ω Nt * (Nt : ℝ) / 4 := by
  have hNtR : (Nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdt : implicitTimeStep ω Nt ≠ 0 := (implicitTimeStep_pos hω hNt).ne'
  rw [implicitModifiedFreq_apply]; field_simp [hNtR, hdt]; ring

/-- Half-open range $\lambda^i \in [0, \pi / (2 \Delta t))$ for $\Delta t > 0$
(unconditionally, with no CFL bound). -/
theorem implicitAdjustedEig_mem_Ico {dt : ℝ} (hdt : 0 < dt) (lam : ℝ) :
    implicitAdjustedEig dt lam ∈ Set.Ico 0 (π / (2 * dt)) := by
  rw [implicitAdjustedEig_apply]; set x := 1 / (1 + (lam * dt) ^ 2 / 2)
  have hlt : arccos x < π / 2 := arccos_zero ▸ arccos_lt_arccos (by linarith) (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith [sq_nonneg (lam * dt)]))
  refine ⟨mul_nonneg (by positivity) (arccos_nonneg x), ?_⟩
  calc (1 / dt) * arccos x < (1 / dt) * (π / 2) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = π / (2 * dt) := by field_simp [hdt.ne']

/-- Strict monotonicity of $\lambda \mapsto \lambda^i(\Delta t, \lambda)$ on $[0, \infty)$. -/
theorem implicitAdjustedEig_strictMono {dt : ℝ} (hdt : 0 < dt) :
    StrictMonoOn (implicitAdjustedEig dt) (Set.Ici 0) := by
  intro a ha b hb hab; rw [implicitAdjustedEig_apply, implicitAdjustedEig_apply]
  have hlt_sq : (a * dt) ^ 2 < (b * dt) ^ 2 := by
    nlinarith [mul_nonneg ha hdt.le, mul_lt_mul_of_pos_right hab hdt]
  exact mul_lt_mul_of_pos_left
    (arccos_lt_arccos (by linarith [show 0 < 1 / (1 + (b * dt) ^ 2 / 2) by positivity])
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))
      ((div_le_one (by positivity)).mpr (by linarith [sq_nonneg (a * dt)]))) (by positivity)

/-- Injectivity at $\omega_i$: for $\lambda \ge 0$, $\lambda^i = \omega_i \iff \lambda = \omega$. -/
theorem implicitAdjustedEig_eq_iff {ω lam : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt)
    (hlam0 : 0 ≤ lam) :
    implicitAdjustedEig (implicitTimeStep ω Nt) lam = implicitModifiedFreq ω Nt ↔ lam = ω := by
  rw [implicitModifiedFreq_eq_arccos hω hNt]
  exact ⟨fun h ↦ (implicitAdjustedEig_strictMono (implicitTimeStep_pos hω hNt)).injOn
    hlam0 hω.le h, fun h ↦ by rw [h]⟩

/-- Exact high-frequency limit $\lim_{\lambda \to \infty} \lambda^i = \omega_i N_t / 4$. -/
theorem tendsto_implicitAdjustedEig_atTop {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    Tendsto (implicitAdjustedEig (implicitTimeStep ω Nt)) atTop
      (𝓝 (implicitModifiedFreq ω Nt * (Nt : ℝ) / 4)) := by
  have hdt : 0 < implicitTimeStep ω Nt := implicitTimeStep_pos hω hNt
  have h3 : Tendsto (fun lam : ℝ ↦ 1 + (lam * implicitTimeStep ω Nt) ^ 2 / 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_id.atTop_mul_const hdt)).atTop_div_const two_pos)
  have h6 := (show Tendsto (fun lam : ℝ ↦ arccos (1 / (1 + (lam * implicitTimeStep ω Nt) ^ 2 / 2)))
      atTop (𝓝 (π / 2)) by simpa only [Function.comp_def, arccos_zero] using
      (continuous_arccos.tendsto 0).comp (tendsto_const_nhds.div_atTop h3)).const_mul
    (1 / implicitTimeStep ω Nt)
  rw [show (1 / implicitTimeStep ω Nt) * (π / 2) = implicitModifiedFreq ω Nt * (Nt : ℝ) / 4 by
    rw [← pi_div_two_mul_implicitTimeStep_eq hω hNt]; field_simp [hdt.ne']] at h6
  simpa only [implicitAdjustedEig_def] using h6

/-- The implicit discrete cosine filter evaluates to $1$ at $\omega_i$ ($N_t \ge 5$). -/
theorem implicitFilter_self_eq_one {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    uniformDiscreteFilter (implicitModifiedFreq ω Nt) (implicitTimeStep ω Nt) Nt
      (implicitModifiedFreq ω Nt) = 1 := by
  rw [uniformDiscreteFilter_apply]; have hmem := implicitModifiedFreq_mul_timeStep_mem_Ioo hω hNt
  refine discreteCosineFilter_uniformTrap_self (Np := 1) (by omega)
    (implicitTimeStep_pos hω hNt).ne' (implicitModifiedPeriod_eq hω hNt)
    (by rw [implicitModifiedFreq_mul_timeStep hω hNt, Nat.cast_one, mul_one]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)))
    ⟨hmem.1, by linarith [hmem.2, pi_pos]⟩ _

/-- Unconditional strict contraction $|\beta_d(\lambda^i)| < 1$ for $N_t \ge 5$, $\lambda \ge 0$,
and $\lambda \neq \omega$ (no CFL bound). -/
theorem abs_implicitFilter_lt_one {ω lam : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt)
    (hlam0 : 0 ≤ lam) (hne : lam ≠ ω) :
    |uniformDiscreteFilter (implicitModifiedFreq ω Nt) (implicitTimeStep ω Nt) Nt
      (implicitAdjustedEig (implicitTimeStep ω Nt) lam)| < 1 := by
  rw [uniformDiscreteFilter_apply]
  have hdt : 0 < implicitTimeStep ω Nt := implicitTimeStep_pos hω hNt
  have hdt_eq : implicitTimeStep ω Nt = waveHoltzPeriod (implicitModifiedFreq ω Nt) / (Nt : ℝ) := by
    rw [implicitModifiedPeriod_eq hω hNt,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have hmem := implicitAdjustedEig_mem_Ico hdt lam
  have hlt_pi : Real.pi / (2 * implicitTimeStep ω Nt) < Real.pi / implicitTimeStep ω Nt := by
    rw [div_lt_div_iff₀ (by positivity) hdt]; nlinarith [pi_pos]
  refine abs_discreteCosineFilter_opt_lt_one (implicitModifiedFreq_pos hω hNt) hNt rfl hdt_eq
    ⟨hmem.1, le_of_lt (lt_trans hmem.2 hlt_pi)⟩
    ((implicitAdjustedEig_eq_iff hω hNt hlam0).not.mpr hne)

/-- Exact modal solution $\widehat{W}^n$ to the fully discrete implicit wave ODE. -/
noncomputable def implicitModalWaveSol (ω lam vHat fHat : ℝ) (Nt : ℕ) (n : ℤ) : ℝ :=
  (vHat - fHat / (ω ^ 2 - lam ^ 2)) *
      cos (implicitAdjustedEig (implicitTimeStep ω Nt) lam * ((n : ℝ) * implicitTimeStep ω Nt)) +
    (fHat / (ω ^ 2 - lam ^ 2)) *
      cos (implicitModifiedFreq ω Nt * ((n : ℝ) * implicitTimeStep ω Nt))

theorem implicitModalWaveSol_def :
    implicitModalWaveSol = fun (ω lam vHat fHat : ℝ) (Nt : ℕ) (n : ℤ) ↦
      (vHat - fHat / (ω ^ 2 - lam ^ 2)) *
          cos (implicitAdjustedEig (implicitTimeStep ω Nt) lam *
            ((n : ℝ) * implicitTimeStep ω Nt)) +
        (fHat / (ω ^ 2 - lam ^ 2)) *
          cos (implicitModifiedFreq ω Nt * ((n : ℝ) * implicitTimeStep ω Nt)) := by rfl

@[simp] theorem implicitModalWaveSol_apply (ω lam vHat fHat : ℝ) (Nt : ℕ) (n : ℤ) :
    implicitModalWaveSol ω lam vHat fHat Nt n =
      (vHat - fHat / (ω ^ 2 - lam ^ 2)) *
          cos (implicitAdjustedEig (implicitTimeStep ω Nt) lam *
            ((n : ℝ) * implicitTimeStep ω Nt)) +
        (fHat / (ω ^ 2 - lam ^ 2)) *
          cos (implicitModifiedFreq ω Nt * ((n : ℝ) * implicitTimeStep ω Nt)) := by rfl

theorem implicitModalWaveSol_zero (ω lam vHat fHat : ℝ) (Nt : ℕ) :
    implicitModalWaveSol ω lam vHat fHat Nt 0 = vHat := by simp

theorem centeredDiff_implicitModalWaveSol_zero (ω lam vHat fHat : ℝ) (Nt : ℕ) :
    centeredDiff (implicitTimeStep ω Nt) (implicitModalWaveSol ω lam vHat fHat Nt) 0 = 0 := by
  simp [centeredDiff_apply, implicitModalWaveSol_apply]

/-- Exact implicit modal recurrence
$D_+ D_- \widehat{W}^n = \frac{1}{2}(-\lambda^2 (\widehat{W}^{n+1} + \widehat{W}^{n-1})) -
\widehat{f} \cos(\omega_i n \Delta t)\cos(\omega_i \Delta t)$. -/
theorem implicitModalWaveSol_recurrence {ω lam : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt)
    (hlam0 : 0 ≤ lam) (hne : lam ≠ ω) (vHat fHat : ℝ) (n : ℤ) :
    secondOrderDiff (implicitTimeStep ω Nt) (implicitModalWaveSol ω lam vHat fHat Nt) n =
      (1 / 2) * (-(lam ^ 2) * (implicitModalWaveSol ω lam vHat fHat Nt (n + 1) +
        implicitModalWaveSol ω lam vHat fHat Nt (n - 1))) -
      fHat * cos (implicitModifiedFreq ω Nt * ((n : ℝ) * implicitTimeStep ω Nt)) *
        cos (implicitModifiedFreq ω Nt * implicitTimeStep ω Nt) := by
  set dt := implicitTimeStep ω Nt; set ωi := implicitModifiedFreq ω Nt
  set lami := implicitAdjustedEig dt lam; set uHat := fHat / (ω ^ 2 - lam ^ 2)
  have hdt : 0 < dt := implicitTimeStep_pos hω hNt
  have hcos_lami : cos (lami * dt) = 1 / (1 + (lam * dt) ^ 2 / 2) := by
    rw [show lami * dt = arccos (1 / (1 + (lam * dt) ^ 2 / 2)) by
        simp only [lami, implicitAdjustedEig_apply]; field_simp [hdt.ne'],
      cos_arccos (by linarith [show (0 : ℝ) < 1 / (1 + (lam * dt) ^ 2 / 2) by positivity])
        ((div_le_one (by positivity)).mpr (by linarith [sq_nonneg (lam * dt)]))]
  have hhom : secondOrderDiff dt (fun k ↦ (vHat - uHat) * cos (lami * ((k : ℝ) * dt))) n =
      (1 / 2) * (-(lam ^ 2) *
        ((vHat - uHat) * cos (lami * (((n + 1 : ℤ) : ℝ) * dt)) +
          (vHat - uHat) * cos (lami * (((n - 1 : ℤ) : ℝ) * dt)))) := by
    have hden : 1 + (lam * dt) ^ 2 / 2 ≠ 0 := by positivity
    rw [secondOrderDiff_apply,
      show lami * (((n + 1 : ℤ) : ℝ) * dt) = lami * ((n : ℝ) * dt) + lami * dt by push_cast; ring,
      show lami * (((n - 1 : ℤ) : ℝ) * dt) = lami * ((n : ℝ) * dt) - lami * dt by push_cast; ring,
      cos_add, cos_sub]
    set c := cos (lami * ((n : ℝ) * dt)); set s := sin (lami * ((n : ℝ) * dt))
    set cd := cos (lami * dt); set sd := sin (lami * dt)
    rw [show (vHat - uHat) * (c * cd - s * sd) - 2 * ((vHat - uHat) * c) +
          (vHat - uHat) * (c * cd + s * sd) = (vHat - uHat) * c * (2 * cd - 2) by ring,
      show (1 / 2) * (-(lam ^ 2) * ((vHat - uHat) * (c * cd - s * sd) +
          (vHat - uHat) * (c * cd + s * sd))) = (vHat - uHat) * c * (-(lam ^ 2) * cd) by ring,
      show cd = 1 / (1 + (lam * dt) ^ 2 / 2) from hcos_lami]; field_simp [hdt.ne', hden]; ring
  have hpart :=
    (implicitTimePeriodic_iff_discreteHelmholtz hω hNt uHat fHat (-(lam ^ 2) * uHat)).mpr
      (by linarith [mul_div_cancel₀ fHat (sq_sub_sq_ne_zero hω hlam0 hne)]) n
  rw [show secondOrderDiff dt (implicitModalWaveSol ω lam vHat fHat Nt) n =
      secondOrderDiff dt (fun k ↦ (vHat - uHat) * cos (lami * ((k : ℝ) * dt))) n +
      secondOrderDiff dt (fun k ↦ uHat * cos (ωi * ((k : ℝ) * dt))) n by
      simp only [secondOrderDiff_apply, implicitModalWaveSol_apply]; ring,
    hhom, hpart, implicitModalWaveSol_apply, implicitModalWaveSol_apply]; ring

/-- First time-step identity for the implicit modal wave solution. -/
theorem implicitModalWaveSol_firstStep {ω lam : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt)
    (hlam0 : 0 ≤ lam) (hne : lam ≠ ω) (vHat fHat : ℝ) :
    (1 + (lam * implicitTimeStep ω Nt) ^ 2 / 2) * implicitModalWaveSol ω lam vHat fHat Nt 1 =
      implicitModalWaveSol ω lam vHat fHat Nt 0 - (implicitTimeStep ω Nt ^ 2 / 2 *
        cos (implicitModifiedFreq ω Nt * implicitTimeStep ω Nt)) * fHat := by
  have hdt : implicitTimeStep ω Nt ≠ 0 := (implicitTimeStep_pos hω hNt).ne'
  have hrec := implicitModalWaveSol_recurrence hω hNt hlam0 hne vHat fHat 0
  have hsym := (centeredDiff_zero_eq_zero_iff hdt _).mp
    (centeredDiff_implicitModalWaveSol_zero ω lam vHat fHat Nt)
  rw [secondOrderDiff_apply, zero_add, zero_sub, ← hsym] at hrec
  simp only [Int.cast_zero, zero_mul, mul_zero, cos_zero, mul_one] at hrec
  rw [div_eq_iff (pow_ne_zero 2 hdt)] at hrec; linarith

/-- Uniqueness of the implicit modal wave solution on $\mathbb{Z}$. -/
theorem implicitModalWaveSol_unique {ω lam vHat fHat : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt)
    (hlam0 : 0 ≤ lam) (hne : lam ≠ ω) {W : ℤ → ℝ}
    (hrec : ∀ n : ℤ, secondOrderDiff (implicitTimeStep ω Nt) W n =
      (1 / 2) * (-(lam ^ 2) * (W (n + 1) + W (n - 1))) -
      fHat * cos (implicitModifiedFreq ω Nt * ((n : ℝ) * implicitTimeStep ω Nt)) *
        cos (implicitModifiedFreq ω Nt * implicitTimeStep ω Nt))
    (h0 : W 0 = vHat) (hd0 : centeredDiff (implicitTimeStep ω Nt) W 0 = 0) :
    W = implicitModalWaveSol ω lam vHat fHat Nt := by
  set dt := implicitTimeStep ω Nt; set V := implicitModalWaveSol ω lam vHat fHat Nt
  have hdt : dt ≠ 0 := (implicitTimeStep_pos hω hNt).ne'
  have hW := (centeredDiff_zero_eq_zero_iff hdt W).mp hd0
  have hV := (centeredDiff_zero_eq_zero_iff hdt V).mp (centeredDiff_implicitModalWaveSol_zero ..)
  exact funext fun n ↦ sub_eq_zero.mp <|
    symmetric_int_recurrence_zero (a := 1 + (lam * dt) ^ 2 / 2) (by positivity) (b := 2)
      (fun k ↦ W k - V k) (fun m ↦ by
        have ha' := hrec m
        have hb' := implicitModalWaveSol_recurrence hω hNt hlam0 hne vHat fHat m
        rw [secondOrderDiff_apply, div_eq_iff (pow_ne_zero 2 hdt)] at ha' hb'
        change (1 + (lam * dt) ^ 2 / 2) * ((W (m + 1) - V (m + 1)) + (W (m - 1) - V (m - 1))) =
          2 * (W m - V m); linarith)
      (by simp [V, h0]) (by linarith) n

/-- Exact trapezoidal time-filter identity for `implicitModalWaveSol`. -/
theorem implicitModalFilter_eq (ω lam vHat fHat : ℝ) (Nt : ℕ) :
    scalarTrapFilter (implicitTimeStep ω Nt) (implicitModifiedFreq ω Nt) Nt
        (implicitModalWaveSol ω lam vHat fHat Nt) =
      uniformDiscreteFilter (implicitModifiedFreq ω Nt) (implicitTimeStep ω Nt) Nt
          (implicitAdjustedEig (implicitTimeStep ω Nt) lam) * vHat +
        (uniformDiscreteFilter (implicitModifiedFreq ω Nt) (implicitTimeStep ω Nt) Nt
            (implicitModifiedFreq ω Nt) -
          uniformDiscreteFilter (implicitModifiedFreq ω Nt) (implicitTimeStep ω Nt) Nt
            (implicitAdjustedEig (implicitTimeStep ω Nt) lam)) *
          (fHat / (ω ^ 2 - lam ^ 2)) :=
  scalarTrapFilter_cos_lincomb ..

/-- Error-propagation form of the implicit modal filter for $N_t \ge 5$. -/
theorem implicitModalFilter_sub_eq {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt)
    (lam vHat fHat : ℝ) :
    scalarTrapFilter (implicitTimeStep ω Nt) (implicitModifiedFreq ω Nt) Nt
        (implicitModalWaveSol ω lam vHat fHat Nt) - fHat / (ω ^ 2 - lam ^ 2) =
      uniformDiscreteFilter (implicitModifiedFreq ω Nt) (implicitTimeStep ω Nt) Nt
          (implicitAdjustedEig (implicitTimeStep ω Nt) lam) *
        (vHat - fHat / (ω ^ 2 - lam ^ 2)) := by
  rw [implicitModalFilter_eq, implicitFilter_self_eq_one hω hNt]; ring

section MatrixImplicit
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Implicit time-stepping linear system matrix $M = I - \frac{\Delta t^2}{2} L_{ph}$. -/
noncomputable def implicitSystemMatrix (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ) : Matrix I I ℝ :=
  (1 : Matrix I I ℝ) - (implicitTimeStep ω Nt ^ 2 / 2) • L_ph

omit [Fintype I] in
theorem implicitSystemMatrix_apply (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ) :
    implicitSystemMatrix L_ph ω Nt =
      (1 : Matrix I I ℝ) - (implicitTimeStep ω Nt ^ 2 / 2) • L_ph := by rfl

/-- Spectral diagonalization of `implicitSystemMatrix`. -/
theorem implicitSystemMatrix_eq_conj_diag {L_ph Φ : Matrix I I ℝ} {lam : I → ℝ} (hΦ : IsUnit Φ)
    (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹) (ω : ℝ) (Nt : ℕ) :
    implicitSystemMatrix L_ph ω Nt =
      Φ * diagonal (fun m ↦ 1 + (lam m * implicitTimeStep ω Nt) ^ 2 / 2) * Φ⁻¹ := by
  rw [implicitSystemMatrix_apply, hL,
    show (1 : Matrix I I ℝ) = Φ * diagonal (fun _ ↦ (1 : ℝ)) * Φ⁻¹ by
      rw [Matrix.diagonal_one, Matrix.mul_one, mat_mul_inv hΦ],
    ← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Exact spectral inverse of `implicitSystemMatrix` (unconditionally nonsingular). -/
theorem implicitSystemMatrix_inv_eq {L_ph Φ : Matrix I I ℝ} {lam : I → ℝ} (hΦ : IsUnit Φ)
    (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹) (ω : ℝ) (Nt : ℕ) :
    (implicitSystemMatrix L_ph ω Nt)⁻¹ =
      Φ * diagonal (fun m ↦ (1 + (lam m * implicitTimeStep ω Nt) ^ 2 / 2)⁻¹) * Φ⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [implicitSystemMatrix_eq_conj_diag hΦ hL ω Nt]
  set D1 := diagonal (fun m : I ↦ 1 + (lam m * implicitTimeStep ω Nt) ^ 2 / 2)
  set D2 := diagonal (fun m : I ↦ (1 + (lam m * implicitTimeStep ω Nt) ^ 2 / 2)⁻¹)
  have hD : D1 * D2 = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := I) (α := ℝ) using 1
    congr 1; ext m; exact mul_inv_cancel₀ (by positivity)
  calc (Φ * D1 * Φ⁻¹) * (Φ * D2 * Φ⁻¹) = Φ * D1 * (Φ⁻¹ * Φ) * D2 * Φ⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = Φ * (D1 * D2) * Φ⁻¹ := by rw [mat_inv_mul hΦ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hD, Matrix.mul_one, mat_mul_inv hΦ]

/-- Implicit second-order discrete wave time-stepper $W^n$ initialized at $W^0 = V$ with
zero initial centered velocity $D_0 W^0 = 0$. -/
noncomputable def implicitWaveStepSeq (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (V f : I → ℝ) : ℕ → (I → ℝ)
  | 0 => V
  | 1 =>
      let dt := implicitTimeStep ω Nt; let ωi := implicitModifiedFreq ω Nt
      (implicitSystemMatrix L_ph ω Nt)⁻¹ *ᵥ (V - (dt ^ 2 / 2 * cos (ωi * dt)) • f)
  | n + 2 =>
      let dt := implicitTimeStep ω Nt; let ωi := implicitModifiedFreq ω Nt
      let M := implicitSystemMatrix L_ph ω Nt
      M⁻¹ *ᵥ ((2 : ℝ) • implicitWaveStepSeq L_ph ω Nt V f (n + 1) -
        M *ᵥ implicitWaveStepSeq L_ph ω Nt V f n -
        (dt ^ 2 * cos (ωi * (((n + 1 : ℕ) : ℝ) * dt)) * cos (ωi * dt)) • f)

@[simp] theorem implicitWaveStepSeq_zero (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ) (V f : I → ℝ) :
    implicitWaveStepSeq L_ph ω Nt V f 0 = V := by rfl

theorem implicitWaveStepSeq_one (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ) (V f : I → ℝ) :
    implicitWaveStepSeq L_ph ω Nt V f 1 = (implicitSystemMatrix L_ph ω Nt)⁻¹ *ᵥ
      (V - (implicitTimeStep ω Nt ^ 2 / 2 *
        cos (implicitModifiedFreq ω Nt * implicitTimeStep ω Nt)) • f) := by rfl

theorem implicitWaveStepSeq_succ_succ (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (V f : I → ℝ) (n : ℕ) :
    implicitWaveStepSeq L_ph ω Nt V f (n + 2) =
      (implicitSystemMatrix L_ph ω Nt)⁻¹ *ᵥ
        ((2 : ℝ) • implicitWaveStepSeq L_ph ω Nt V f (n + 1) -
          implicitSystemMatrix L_ph ω Nt *ᵥ implicitWaveStepSeq L_ph ω Nt V f n -
          (implicitTimeStep ω Nt ^ 2 *
            cos (implicitModifiedFreq ω Nt * (((n + 1 : ℕ) : ℝ) * implicitTimeStep ω Nt)) *
            cos (implicitModifiedFreq ω Nt * implicitTimeStep ω Nt)) • f) := by rfl

/-- Single fully discrete implicit WaveHoltz fixed-point iteration step. -/
noncomputable def implicitWaveHoltzStep (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (f V : I → ℝ) : I → ℝ :=
  vecTrapFilter (implicitTimeStep ω Nt) (implicitModifiedFreq ω Nt) Nt
    (implicitWaveStepSeq L_ph ω Nt V f)

theorem implicitWaveHoltzStep_apply (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ) (f V : I → ℝ) :
    implicitWaveHoltzStep L_ph ω Nt f V =
      vecTrapFilter (implicitTimeStep ω Nt) (implicitModifiedFreq ω Nt) Nt
        (implicitWaveStepSeq L_ph ω Nt V f) := by rfl

/-- $k$-th iterate $V^{(k)}$ of the fully discrete implicit WaveHoltz fixed-point iteration. -/
noncomputable def implicitWaveHoltzIter (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (f V₀ : I → ℝ) (k : ℕ) : I → ℝ :=
  (implicitWaveHoltzStep L_ph ω Nt f)^[k] V₀

@[simp] theorem implicitWaveHoltzIter_zero (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (f V₀ : I → ℝ) : implicitWaveHoltzIter L_ph ω Nt f V₀ 0 = V₀ := by rfl

@[simp] theorem implicitWaveHoltzIter_succ (L_ph : Matrix I I ℝ) (ω : ℝ) (Nt : ℕ)
    (f V₀ : I → ℝ) (k : ℕ) :
    implicitWaveHoltzIter L_ph ω Nt f V₀ (k + 1) =
      implicitWaveHoltzStep L_ph ω Nt f (implicitWaveHoltzIter L_ph ω Nt f V₀ k) := by
  simp [implicitWaveHoltzIter, Function.iterate_succ_apply']

/-- Exact implicit WaveHoltz iteration matrix
$S_I = \Phi\,\mathrm{diag}\bigl(\beta_d(\lambda^i_{h,m})\bigr)\,\Phi^{-1}$. -/
noncomputable def implicitIterMatrix (Φ : Matrix I I ℝ) (lam : I → ℝ) (ω : ℝ) (Nt : ℕ) :
    Matrix I I ℝ :=
  Φ * diagonal (fun m ↦ uniformDiscreteFilter (implicitModifiedFreq ω Nt) (implicitTimeStep ω Nt)
    Nt (implicitAdjustedEig (implicitTimeStep ω Nt) (lam m))) * Φ⁻¹

theorem implicitIterMatrix_apply (Φ : Matrix I I ℝ) (lam : I → ℝ) (ω : ℝ) (Nt : ℕ) :
    implicitIterMatrix Φ lam ω Nt = Φ * diagonal (fun m ↦
      uniformDiscreteFilter (implicitModifiedFreq ω Nt) (implicitTimeStep ω Nt) Nt
        (implicitAdjustedEig (implicitTimeStep ω Nt) (lam m))) * Φ⁻¹ := by rfl

/-- Modal decomposition of `implicitWaveStepSeq` in the eigenvector basis $\Phi$. -/
theorem implicitWaveStepSeq_eq_modal {L_ph Φ : Matrix I I ℝ} {lam : I → ℝ} {ω : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hNt : 5 ≤ Nt) (hΦ : IsUnit Φ)
    (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹)
    (hlam0 : ∀ m, 0 ≤ lam m) (hnonres : ∀ m, lam m ≠ ω) (V f : I → ℝ) (n : ℕ) :
    Φ⁻¹ *ᵥ implicitWaveStepSeq L_ph ω Nt V f n =
      fun m ↦ implicitModalWaveSol ω (lam m) ((Φ⁻¹ *ᵥ V) m) ((Φ⁻¹ *ᵥ f) m) Nt n := by
  set dt := implicitTimeStep ω Nt; have hdt : dt ≠ 0 := (implicitTimeStep_pos hω hNt).ne'
  have hMinv : ∀ v : I → ℝ, Φ⁻¹ *ᵥ ((implicitSystemMatrix L_ph ω Nt)⁻¹ *ᵥ v) =
      diagonal (fun m ↦ (1 + (lam m * dt) ^ 2 / 2)⁻¹) *ᵥ (Φ⁻¹ *ᵥ v) := fun v ↦ by
    rw [implicitSystemMatrix_inv_eq hΦ hL ω Nt, inv_mulVec_conj_diag hΦ]
  have hM : ∀ v : I → ℝ, Φ⁻¹ *ᵥ (implicitSystemMatrix L_ph ω Nt *ᵥ v) =
      diagonal (fun m ↦ 1 + (lam m * dt) ^ 2 / 2) *ᵥ (Φ⁻¹ *ᵥ v) := fun v ↦ by
    rw [implicitSystemMatrix_eq_conj_diag hΦ hL ω Nt, inv_mulVec_conj_diag hΦ]
  refine modal_seq_ind Φ _ _ (fun m ↦ by simp) (fun m ↦ ?_) (fun k ih0 ih1 m ↦ ?_) n
  · rw [implicitWaveStepSeq_one, hMinv, Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := implicitModalWaveSol_firstStep hω hNt (hlam0 m) (hnonres m)
      ((Φ⁻¹ *ᵥ V) m) ((Φ⁻¹ *ᵥ f) m)
    rw [implicitModalWaveSol_zero] at h1; rw [← h1, inv_mul_cancel_left₀ (by positivity)]
  · rw [implicitWaveStepSeq_succ_succ, hMinv, Matrix.mulVec_sub, Matrix.mulVec_sub,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hM]
    simp only [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ih0 m, ih1 m]
    have hrec := implicitModalWaveSol_recurrence hω hNt (hlam0 m) (hnonres m)
      ((Φ⁻¹ *ᵥ V) m) ((Φ⁻¹ *ᵥ f) m) ((k + 1 : ℕ) : ℤ)
    rw [secondOrderDiff_apply, div_eq_iff (pow_ne_zero 2 hdt),
      show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by omega,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, Int.cast_natCast] at hrec
    have hlin : (1 + (lam m * dt) ^ 2 / 2) *
        implicitModalWaveSol ω (lam m) ((Φ⁻¹ *ᵥ V) m) ((Φ⁻¹ *ᵥ f) m) Nt ((k + 2 : ℕ) : ℤ) =
        2 * implicitModalWaveSol ω (lam m) ((Φ⁻¹ *ᵥ V) m) ((Φ⁻¹ *ᵥ f) m) Nt ((k + 1 : ℕ) : ℤ) -
        (1 + (lam m * dt) ^ 2 / 2) *
          implicitModalWaveSol ω (lam m) ((Φ⁻¹ *ᵥ V) m) ((Φ⁻¹ *ᵥ f) m) Nt (k : ℤ) -
        dt ^ 2 * cos (implicitModifiedFreq ω Nt * (((k + 1 : ℕ) : ℝ) * dt)) *
          cos (implicitModifiedFreq ω Nt * dt) * (Φ⁻¹ *ᵥ f) m := by linarith
    rw [← mul_sub, ← hlin, inv_mul_cancel_left₀ (by positivity)]

/-- Exact affine error propagation for a single implicit WaveHoltz step. -/
theorem implicitWaveHoltzStep_sub_sol {L_ph Φ : Matrix I I ℝ} {lam : I → ℝ} {ω : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hNt : 5 ≤ Nt) (hΦ : IsUnit Φ)
    (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹)
    (hlam0 : ∀ m, 0 ≤ lam m) (hnonres : ∀ m, lam m ≠ ω)
    {f U : I → ℝ} (hU : (L_ph + ω ^ 2 • (1 : Matrix I I ℝ)) *ᵥ U = f) (V : I → ℝ) :
    implicitWaveHoltzStep L_ph ω Nt f V - U = implicitIterMatrix Φ lam ω Nt *ᵥ (V - U) := by
  rw [implicitWaveHoltzStep_apply, implicitIterMatrix_apply]
  exact trapFilter_sub_sol hω hΦ hL hlam0 hnonres hU V _ _ _
    (implicitWaveStepSeq_eq_modal hω hNt hΦ hL hlam0 hnonres V f)
    (fun m ↦ implicitModalFilter_sub_eq hω hNt (lam m) ((Φ⁻¹ *ᵥ V) m) ((Φ⁻¹ *ᵥ f) m))

/-- **Theorem 3 (Fully Discrete Implicit WaveHoltz Convergence Rate)**:
for any diagonalizable operator $L_{ph} = \Phi\,\mathrm{diag}(-\lambda_{h,m}^2)\,\Phi^{-1}$
with $\lambda_{h,m} \ge 0$ and $\lambda_{h,m} \neq \omega$ ($N_t \ge 5$, with no CFL bound), the
implicit WaveHoltz iteration has strict contraction factor
$\mu_I = \max_m |\beta_d(\lambda^i_{h,m})| < 1$, converges globally to the unique discrete
Helmholtz solution $U$, and attains the exact rate $\mu_I^k$ on the maximizing eigenmode. -/
theorem fullyDiscreteImplicitWaveHoltz_convergence_rate [Nonempty I]
    {L_ph Φ : Matrix I I ℝ} {lam : I → ℝ} {ω : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hNt : 5 ≤ Nt) (hΦ : IsUnit Φ)
    (hL : L_ph = Φ * diagonal (fun m ↦ -(lam m) ^ 2) * Φ⁻¹)
    (hlam0 : ∀ m, 0 ≤ lam m) (hnonres : ∀ m, lam m ≠ ω) (f : I → ℝ) :
    WaveHoltzConvergenceRateProp L_ph Φ ω f (implicitWaveHoltzIter L_ph ω Nt f)
      (fun m ↦ uniformDiscreteFilter (implicitModifiedFreq ω Nt) (implicitTimeStep ω Nt) Nt
        (implicitAdjustedEig (implicitTimeStep ω Nt) (lam m))) :=
  spectral_fpi_convergence hω hΦ hL hlam0 hnonres
    (fun m ↦ abs_implicitFilter_lt_one hω hNt (hlam0 m) (hnonres m))
    f (implicitWaveHoltzStep L_ph ω Nt f) (fun _ V hU ↦ by
      simpa only [implicitIterMatrix_apply] using
        implicitWaveHoltzStep_sub_sol hω hNt hΦ hL hlam0 hnonres hU V)

end MatrixImplicit

/-! ### 4. Intended-domain non-vacuity witnesses on `Matrix.dirichletLaplacian1D` -/

private lemma dirichletLaplacian1D_three_diag :
    -(dirichletLaplacian1D 3 (1 / 4)) =
      dstOneMatrix 3 *
        diagonal (fun k : Fin 3 ↦ -(8 * sin (((k.1 + 1 : ℝ) * π) / 8)) ^ 2) *
        (dstOneMatrix 3)⁻¹ ∧
    (∀ k : Fin 3, 2 ≤ 8 * sin (((k.1 + 1 : ℝ) * π) / 8)) ∧
    (∀ k : Fin 3, 8 * sin (((k.1 + 1 : ℝ) * π) / 8) ≤ 8) := by
  refine ⟨?_, fun k ↦ ?_, fun k ↦ by nlinarith [sin_le_one (((k.1 + 1 : ℝ) * π) / 8)]⟩
  · rw [dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, dstOneMatrix_inv,
      ← Matrix.neg_mul, ← Matrix.mul_neg]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq, poissonTridiagEig_def]
      norm_num; ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  · have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k.1
    have hk3 : (k.1 : ℝ) + 1 ≤ 3 := by exact_mod_cast k.isLt
    have hsin := mul_le_sin (by positivity : 0 ≤ ((k.1 + 1 : ℝ) * π) / 8)
      (by nlinarith [pi_pos] : ((k.1 + 1 : ℝ) * π) / 8 ≤ π / 2)
    have hmul : 2 / π * (((k.1 + 1 : ℝ) * π) / 8) = ((k.1 : ℝ) + 1) / 4 := by
      field_simp [pi_ne_zero]; ring
    linarith

/-- Intended-domain non-vacuity witness instantiating Theorem 2 on
`-(Matrix.dirichletLaplacian1D 3 (1 / 4))` with $\omega = 1$ and $N_t = 40$. -/
theorem dirichletLaplacian1D_explicit_witness (f : Fin 3 → ℝ) :
    WaveHoltzConvergenceRateProp (-(dirichletLaplacian1D 3 (1 / 4))) (dstOneMatrix 3) 1 f
      (explicitWaveHoltzIter (-(dirichletLaplacian1D 3 (1 / 4))) 1 40 f)
      (fun m ↦ uniformDiscreteFilter (explicitModifiedFreq 1 40) (explicitTimeStep 1 40) 40
        (explicitAdjustedEig (explicitTimeStep 1 40) (8 * sin (((m.1 + 1 : ℝ) * π) / 8)))) := by
  obtain ⟨hdiag, hge, hle⟩ := dirichletLaplacian1D_three_diag
  have hdt_pos : 0 < explicitTimeStep 1 40 := explicitTimeStep_pos (by norm_num) (by omega)
  have hdt_lt : explicitTimeStep 1 40 < 1 / 5 := by
    rw [explicitTimeStep_apply]
    have hsin : sin (π / ((40 : ℕ) : ℝ)) < π / ((40 : ℕ) : ℝ) := sin_lt (by positivity)
    have hpi : π < 4 := pi_lt_four; norm_num at hsin ⊢; linarith
  exact fullyDiscreteExplicitWaveHoltz_convergence_rate (by norm_num) (by omega)
    (isUnit_dstOneMatrix 3) hdiag (fun k ↦ by linarith [hge k])
    (fun k ↦ by nlinarith [hge k, hle k, hdt_lt, hdt_pos]) (fun k ↦ by linarith [hge k]) f

/-- Intended-domain non-vacuity witness instantiating Theorem 3 on
`-(Matrix.dirichletLaplacian1D 3 (1 / 4))` with $\omega = 1$ and $N_t = 5$
(unconditionally stable with no CFL restriction). -/
theorem dirichletLaplacian1D_implicit_witness (f : Fin 3 → ℝ) :
    WaveHoltzConvergenceRateProp (-(dirichletLaplacian1D 3 (1 / 4))) (dstOneMatrix 3) 1 f
      (implicitWaveHoltzIter (-(dirichletLaplacian1D 3 (1 / 4))) 1 5 f)
      (fun m ↦ uniformDiscreteFilter (implicitModifiedFreq 1 5) (implicitTimeStep 1 5) 5
        (implicitAdjustedEig (implicitTimeStep 1 5) (8 * sin (((m.1 + 1 : ℝ) * π) / 8)))) := by
  obtain ⟨hdiag, hge, _⟩ := dirichletLaplacian1D_three_diag
  exact fullyDiscreteImplicitWaveHoltz_convergence_rate (by norm_num) (by omega)
    (isUnit_dstOneMatrix 3) hdiag (fun k ↦ by linarith [hge k]) (fun k ↦ by linarith [hge k]) f

end Papers.arxiv_2504_03074
