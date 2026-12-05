module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.CylinderAndSkinDepth
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Bulk Point-Gap Winding Numbers for the Stacked-QSH Bloch Hamiltonian

This module formalizes the continuous and discretized non-Hermitian point-gap winding invariants
and the bulk point-gap winding $\omega_{\mathrm{bulk}}(E_\ast = 0) = 0$ from Main text line 204
and Supplemental Material Section S5 (`arxiv_v3.tex`, lines
1489–1554, 1644–1658) under standard Lean axioms.

## Main declarations

1. **Continuous & discretized point-gap winding (Eqs. `eq:supp_w_def`, `eq:supp_w_bulk_disc`,
   `eq:supp_gap_bulk`)**: `pointGapWinding`, `unwrapAngleDiff`, `discretizedWinding`,
   `symmetricGrid`, `minSingularValue`, `bulkPointGap`, `windingNumber_eq_zero_of_even`,
   `windingNumber_eq_zero_of_real_periodic`, `discretizedWinding_eq_zero_of_even`,
   `discretizedWinding_eq_zero_of_real_pos`.
2. **Bulk point-gap winding $\omega_{\mathrm{bulk}}(E_\ast = 0) = 0$ (Eqs. `eq:supp_H_bulk`,
   `eq:supp_w_results`)**: `stackedQshBlochHam_sub_real_det_im_zero`,
   `stackedQshBlochHam_swap_transpose`, `stackedQshBlochHam_det_even_kx`,
   `stackedQshBlochHam_benchmark_det_pos`, `stackedQshBlochHam_benchmark_det_ne_zero`,
   `bulkPointGapWinding_stackedQsh_eq_zero`, `bulkPointGapWinding_benchmark_eq_zero`,
   `discretizedBulkWinding_benchmark_eq_zero`.

## Formalization notes

None (see `EdgeSurfaceGreen.lean` for the Section S5 onsite and edge-winding notes).
-/

public section

namespace Papers.arxiv_2507_17295

open scoped ComplexOrder Matrix

/-! ### Section 1: Continuous and Discretized Point-Gap Winding -/

section PointGapWindingGeneral

/-- Continuous point-gap winding $w(E_\ast)$ of $k \mapsto \det(H(k) - E_\ast \mathbb{1})$ over
$[-\pi, \pi]$ (Eq. `eq:supp_w_def`) via `TauCeti.Contour.windingNumber`. -/
noncomputable def pointGapWinding {n : Type*} [Fintype n] [DecidableEq n]
    (H : ℝ → Matrix n n ℂ) (E_star : ℂ) : ℂ :=
  TauCeti.Contour.windingNumber (fun k ↦ (H k - E_star • 1).det) (-Real.pi) Real.pi 0

/-- Definitional expansion of `pointGapWinding`. -/
theorem pointGapWinding_def {n : Type*} [Fintype n] [DecidableEq n]
    (H : ℝ → Matrix n n ℂ) (E_star : ℂ) :
    pointGapWinding H E_star =
      TauCeti.Contour.windingNumber (fun k ↦ (H k - E_star • 1).det) (-Real.pi) Real.pi 0 := by
  rfl

/-- Principal-branch phase unwrapping $\mathrm{unwrap}(\delta) = \arg(e^{i\delta}) \in (-\pi, \pi]$.
-/
noncomputable def unwrapAngleDiff (δ : ℝ) : ℝ :=
  (Complex.exp (Complex.I * δ)).arg

/-- Definitional expansion of `unwrapAngleDiff`. -/
theorem unwrapAngleDiff_def (δ : ℝ) :
    unwrapAngleDiff δ = (Complex.exp (Complex.I * δ)).arg := by
  rfl

/-- Unwrapping zero angle difference gives zero. -/
@[simp]
theorem unwrapAngleDiff_zero : unwrapAngleDiff 0 = 0 := by
  simp [unwrapAngleDiff_def]

/-- `unwrapAngleDiff` is the identity on $(-\pi, \pi]$. -/
theorem unwrapAngleDiff_eq_self {δ : ℝ} (hlo : -Real.pi < δ) (hhi : δ ≤ Real.pi) :
    unwrapAngleDiff δ = δ := by
  rw [unwrapAngleDiff_def, mul_comm, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨hlo, hhi⟩

/-- `unwrapAngleDiff` is invariant under integer multiples of $2\pi$. -/
theorem unwrapAngleDiff_add_two_pi_mul (δ : ℝ) (m : ℤ) :
    unwrapAngleDiff (δ + 2 * Real.pi * m) = unwrapAngleDiff δ := by
  rw [unwrapAngleDiff_def, unwrapAngleDiff_def]
  congr 1; push_cast
  have h : Complex.I * (δ + 2 * Real.pi * m) =
      Complex.I * δ + m * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `unwrapAngleDiff` is odd whenever $\mathrm{unwrap}(\delta) \neq \pi$. -/
theorem unwrapAngleDiff_neg {δ : ℝ} (h : unwrapAngleDiff δ ≠ Real.pi) :
    unwrapAngleDiff (-δ) = -unwrapAngleDiff δ := by
  rw [unwrapAngleDiff_def] at h
  rw [unwrapAngleDiff_def, unwrapAngleDiff_def]
  have hconj : Complex.exp (Complex.I * ↑(-δ)) =
    (starRingEnd ℂ) (Complex.exp (Complex.I * ↑δ)) := by
    rw [← Complex.exp_conj]; congr 1; simp
  rw [hconj, Complex.arg_conj]
  simp [h]

/-- `unwrapAngleDiff` is odd on $(-\pi, \pi)$. -/
theorem unwrapAngleDiff_neg_of_abs_lt_pi {δ : ℝ} (h : |δ| < Real.pi) :
    unwrapAngleDiff (-δ) = -unwrapAngleDiff δ := by
  rw [abs_lt] at h
  exact unwrapAngleDiff_neg (by rw [unwrapAngleDiff_eq_self h.1 h.2.le]; exact ne_of_lt h.2)

/-- Discretized point-gap winding (Eqs. `eq:supp_w_bulk_disc`, `eq:supp_w_edge_def`). -/
noncomputable def discretizedWinding (z : ℕ → ℂ) (N : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑ j : Fin N, unwrapAngleDiff ((z (j.val + 1)).arg - (z j.val).arg)

/-- Definitional expansion of `discretizedWinding`. -/
theorem discretizedWinding_def (z : ℕ → ℂ) (N : ℕ) :
    discretizedWinding z N =
      (2 * Real.pi)⁻¹ * ∑ j : Fin N, unwrapAngleDiff ((z (j.val + 1)).arg - (z j.val).arg) := by
  rfl

/-- Symmetric momentum grid $k_j = -\pi + 2\pi j / N$ on $[-\pi, \pi]$. -/
noncomputable def symmetricGrid (N j : ℕ) : ℝ :=
  -Real.pi + 2 * Real.pi * j / N

/-- Definitional expansion of `symmetricGrid`. -/
theorem symmetricGrid_def (N j : ℕ) :
    symmetricGrid N j = -Real.pi + 2 * Real.pi * j / N := by
  rfl

/-- Minimal singular value $\sigma_{\min}(M) = \inf_{\|v\|_2 = 1} \|M v\|_2$ (Eq.
`eq:supp_gap_bulk`). -/
noncomputable def minSingularValue {n : Type*} [Fintype n] (M : Matrix n n ℂ) : ℝ :=
  sInf {r : ℝ | ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧ r = ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖}

/-- Bulk point-gap size $\Delta_{\mathrm{bulk}}(E) = \inf_{k_x, k_y} \sigma_{\min}(H(k_x, k_y) -
E \mathbb{1})$ (Eq. `eq:supp_gap_bulk`). -/
noncomputable def bulkPointGap {n : Type*} [Fintype n] [DecidableEq n]
    (H : ℝ → ℝ → Matrix n n ℂ) (E : ℂ) : ℝ :=
  ⨅ kx : ℝ, ⨅ ky : ℝ, minSingularValue (H kx ky - E • 1)

/-- Continuous zero-winding theorem for even loops: if $\gamma : \mathbb{R} \to \mathbb{C}$ is
continuous and nonvanishing on $[-\pi, \pi]$ with interval-integrable derivative and
$\gamma(-k) = \gamma(k)$, then its winding number around $0$ over $[-\pi, \pi]$ is $0$. -/
theorem windingNumber_eq_zero_of_even {γ : ℝ → ℂ}
    (hcont : ContinuousOn γ (Set.uIcc (-Real.pi) Real.pi))
    (havoid : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi, γ k ≠ 0)
    (hderiv_int : IntervalIntegrable (fun k ↦ deriv γ k) MeasureTheory.volume (-Real.pi) Real.pi)
    (heven : ∀ k, γ (-k) = γ k) :
    TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi 0 = 0 := by
  have hint := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid hderiv_int
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont havoid hint]
  have hodd_deriv (k : ℝ) : deriv γ (-k) = -deriv γ k := by
    have hcomp : deriv (fun x ↦ γ (-x)) k = -deriv γ (-k) := by simpa using deriv_comp_neg γ k
    rw [show (fun x ↦ γ (-x)) = γ from funext heven] at hcomp
    exact neg_eq_iff_eq_neg.mp hcomp.symm
  have hodd (k : ℝ) : (γ (-k) - 0)⁻¹ * deriv γ (-k) = -((γ k - 0)⁻¹ * deriv γ k) := by
    rw [heven k, hodd_deriv k, mul_neg]
  have hint_zero : ∫ k in -Real.pi..Real.pi, (γ k - 0)⁻¹ * deriv γ k = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (f := fun k ↦ (γ k - 0)⁻¹ * deriv γ k)
    simp only [neg_neg] at hneg
    have hswap : ∫ k in -Real.pi..Real.pi, (γ (-k) - 0)⁻¹ * deriv γ (-k) =
        -(∫ k in -Real.pi..Real.pi, (γ k - 0)⁻¹ * deriv γ k) := by
      simp_rw [hodd]; exact intervalIntegral.integral_neg
    exact CharZero.eq_neg_self_iff.mp (hneg.symm.trans hswap)
  rw [hint_zero, mul_zero]

/-- Continuous zero-winding theorem for real-valued periodic loops: if $\gamma : \mathbb{R} \to
\mathbb{C}$ is differentiable on $[-\pi, \pi]$ with interval-integrable derivative, nonvanishing
and purely real ($\mathrm{Im}\,\gamma = 0$), and satisfies $\gamma(-\pi) = \gamma(\pi)$, then
its winding number around $0$ over $[-\pi, \pi]$ is $0$. -/
theorem windingNumber_eq_zero_of_real_periodic {γ : ℝ → ℂ}
    (hdiff : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi, DifferentiableAt ℝ γ k)
    (hderiv_int : IntervalIntegrable (fun k ↦ deriv γ k) MeasureTheory.volume (-Real.pi) Real.pi)
    (havoid : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi, γ k ≠ 0)
    (hreal : ∀ k, (γ k).im = 0)
    (hper : γ (-Real.pi) = γ Real.pi) :
    TauCeti.Contour.windingNumber γ (-Real.pi) Real.pi 0 = 0 := by
  have hcont : ContinuousOn γ (Set.uIcc (-Real.pi) Real.pi) :=
    fun k hk ↦ (hdiff k hk).continuousAt.continuousWithinAt
  have hint := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid hderiv_int
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont havoid hint]
  let r : ℝ → ℝ := fun k ↦ (γ k).re
  have hγ_eq (k : ℝ) : γ k = (r k : ℂ) := Complex.ext rfl (by simp [hreal k])
  have hF_deriv : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t ↦ (Real.log (r t) : ℂ)) ((γ k - 0)⁻¹ * deriv γ k) k := by
    intro k hk
    have hdk := (hdiff k hk).hasDerivAt
    have hr_d : HasDerivAt r (deriv γ k).re k :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt k hdk
    have him_d : HasDerivAt (fun t ↦ (γ t).im) (deriv γ k).im k :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt k hdk
    have him0 : (deriv γ k).im = 0 :=
      him_d.unique (by simpa [hreal] using hasDerivAt_const k (0 : ℝ))
    have hr_ne : r k ≠ 0 := fun h0 ↦ havoid k hk (by rw [hγ_eq k, h0, Complex.ofReal_zero])
    have hlog : HasDerivAt (fun t ↦ Real.log (r t)) ((deriv γ k).re / r k) k :=
      hr_d.log hr_ne
    have hof : HasDerivAt (fun t ↦ (Real.log (r t) : ℂ)) (((deriv γ k).re / r k : ℝ) : ℂ) k :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt k hlog
    convert hof using 1
    have hd_eq : deriv γ k = ((deriv γ k).re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [sub_zero, hγ_eq k, hd_eq, div_eq_inv_mul]
    push_cast; rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint,
    show r (-Real.pi) = r Real.pi from congrArg Complex.re hper, sub_self, mul_zero]

/-- Discretized zero-winding theorem on the symmetric grid for any even function $f(-k) = f(k)$
with no exact $\pi$ phase jump between adjacent samples. -/
theorem discretizedWinding_eq_zero_of_even {f : ℝ → ℂ} {N : ℕ}
    (heven : ∀ k, f (-k) = f k)
    (hno_pi : ∀ j : Fin N,
      unwrapAngleDiff ((f (symmetricGrid N (j.val + 1))).arg -
        (f (symmetricGrid N j.val)).arg) ≠ Real.pi) :
    discretizedWinding (fun j ↦ f (symmetricGrid N j)) N = 0 := by
  rw [discretizedWinding_def]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN_pos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  let a : Fin N → ℝ := fun j ↦
    unwrapAngleDiff ((f (symmetricGrid N (j.val + 1))).arg - (f (symmetricGrid N j.val)).arg)
  have hrev1 (j : Fin N) : symmetricGrid N (Fin.rev j).val = -symmetricGrid N (j.val + 1) := by
    rw [symmetricGrid_def, symmetricGrid_def, Fin.val_rev, Nat.cast_sub j.isLt]
    field_simp [hN_pos]; ring
  have hrev2 (j : Fin N) : symmetricGrid N ((Fin.rev j).val + 1) = -symmetricGrid N j.val := by
    rw [symmetricGrid_def, symmetricGrid_def, Fin.val_rev,
      show N - (j.val + 1) + 1 = N - j.val by omega, Nat.cast_sub (Nat.le_of_lt j.isLt)]
    field_simp [hN_pos]; ring
  have hrev_a (j : Fin N) : a (Fin.rev j) = -a j := by
    dsimp only [a]; rw [hrev2 j, hrev1 j, heven, heven,
      show (f (symmetricGrid N j.val)).arg - (f (symmetricGrid N (j.val + 1))).arg =
        -((f (symmetricGrid N (j.val + 1))).arg - (f (symmetricGrid N j.val)).arg) by ring]
    exact unwrapAngleDiff_neg (hno_pi j)
  have hsum : ∑ j : Fin N, a j = 0 := by
    have h1 : ∑ j : Fin N, a (Fin.rev j) = ∑ j : Fin N, a j := Equiv.sum_comp Fin.revPerm a
    have h2 : ∑ j : Fin N, a (Fin.rev j) = -(∑ j : Fin N, a j) := by
      simp_rw [hrev_a, Finset.sum_neg_distrib]
    linarith
  change (2 * Real.pi)⁻¹ * (∑ j : Fin N, a j) = 0
  rw [hsum, mul_zero]

/-- Discretized zero-winding corollary for strictly positive real sequences. -/
theorem discretizedWinding_eq_zero_of_real_pos {z : ℕ → ℂ} {N : ℕ}
    (hre : ∀ j, 0 < (z j).re) (him : ∀ j, (z j).im = 0) :
    discretizedWinding z N = 0 := by
  rw [discretizedWinding_def]
  have harg (j : ℕ) : (z j).arg = 0 := by
    have hz : z j = ((z j).re : ℂ) := Complex.ext rfl (by simp [him j])
    rw [hz, Complex.arg_ofReal_of_nonneg (le_of_lt (hre j))]
  simp [harg]

/-- Smoothness ($C^1$) of the determinant of a matrix-valued curve with $C^1$ entries. -/
theorem contDiff_det_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} (h : ∀ i j, ContDiff ℝ 1 (fun k ↦ M k i j)) :
    ContDiff ℝ 1 (fun k ↦ (M k).det) := by
  have heq : (fun k ↦ (M k).det) =
      fun k ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, M k (σ i) i := by
    ext k; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun σ _ ↦ ContDiff.mul contDiff_const (contDiff_prod fun i _ ↦ h (σ i) i)

end PointGapWindingGeneral

/-! ### Section 2: Bulk Point-Gap Winding $\omega_{\mathrm{bulk}}(E_\ast = 0) = 0$ -/

section BulkPointGapWinding

private lemma blochSwapMetric_mul_self_eq_one : blochSwapMetric * blochSwapMetric = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight, blochSwapMetric_apply, swapQshCopy_def]

private lemma mul_blochSwapMetric_apply' (A : Matrix (Fin 8) (Fin 8) ℂ) (a b : Fin 8) :
    (A * blochSwapMetric) a b = A a (swapQshCopy b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapQshCopy b)]
  · simp [blochSwapMetric_apply, swapQshCopy_involutive]
  · intro y _ hy
    have hby : b ≠ swapQshCopy y := fun h ↦ hy (by rw [h, swapQshCopy_involutive])
    simp [blochSwapMetric_apply, hby]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma blochSwapMetric_mul_apply' (A : Matrix (Fin 8) (Fin 8) ℂ) (a b : Fin 8) :
    (blochSwapMetric * A) a b = A (swapQshCopy a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapQshCopy a)]
  · simp [blochSwapMetric_apply]
  · intro y _ hy; simp [blochSwapMetric_apply, hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Reality of the bulk determinant $\det(H_{\mathrm{stacked-QSH}}(k_x, k_y) - E_\ast \mathbb{1})$
for every real reference energy $E_\ast \in \mathbb{R}$. -/
theorem stackedQshBlochHam_sub_real_det_im_zero (kx ky m₁ m₂ γ μ ν E_star : ℝ) :
    ((stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν - (E_star : ℂ) • 1).det).im = 0 := by
  set H := stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν
  obtain ⟨_, hη, hinter⟩ := stackedQshBlochHam_swap_conjTranspose kx ky m₁ m₂ γ μ ν
  change Hᴴ * blochSwapMetric = blochSwapMetric * H at hinter
  set M := H - (E_star : ℂ) • 1
  have hM : Mᴴ * blochSwapMetric = blochSwapMetric * M := by
    simp only [M, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hinter]
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_comm blochSwapMetric.det]
    at hdet
  have hstar := mul_right_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp hη).ne_zero hdet
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)

private lemma transpose_chernBlochHam (kx ky m γ : ℝ) :
    (chernBlochHam kx ky m γ)ᵀ = chernBlochHam (-kx) ky m (-γ) := by
  rw [chernBlochHam_def, chernBlochHam_def, QuantumInformation.pauliVecMat_transpose]
  congr 1
  · simp [Real.cos_neg]
  · simp only [Real.sin_neg, Complex.ofReal_neg]; ring

private lemma transpose_qshBlochHam (kx ky m₁ m₂ γ μ : ℝ) :
    (qshBlochHam kx ky m₁ m₂ γ μ)ᵀ = qshBlochHam (-kx) ky m₁ m₂ (-γ) μ := by
  have hc1 := transpose_chernBlochHam kx ky m₁ γ
  have hc2 := transpose_chernBlochHam kx ky (-m₂) (-γ)
  ext a b
  simp only [Matrix.transpose_apply, qshBlochHam_apply]
  rcases Fin.exists_fin_two.mp ⟨qshLayerIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨qshLayerIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, and_self, ↓reduceIte]
    exact congrFun (congrFun hc1 (qshSpinIdx a)) (qshSpinIdx b)
  · simp only [ha, hb, zero_ne_one, and_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hss : qshSpinIdx a = qshSpinIdx b <;> simp [hss, eq_comm]
  · simp only [ha, hb, one_ne_zero, and_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hss : qshSpinIdx a = qshSpinIdx b <;> simp [hss, eq_comm]
  · simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte, neg_neg]
    rw [neg_neg] at hc2
    exact congrFun (congrFun hc2 (qshSpinIdx a)) (qshSpinIdx b)

/-- Transpose-swap momentum-inversion symmetry:
$\eta_{\mathrm{Bloch}} H(k_x, k_y)^{\mathsf{T}} \eta_{\mathrm{Bloch}} = H(-k_x, k_y)$. -/
theorem stackedQshBlochHam_swap_transpose (kx ky m₁ m₂ γ μ ν : ℝ) :
    blochSwapMetric * (stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν)ᵀ * blochSwapMetric =
      stackedQshBlochHam (-kx) ky m₁ m₂ m₁ m₂ γ (-γ) μ ν := by
  have hq1 := transpose_qshBlochHam kx ky m₁ m₂ γ μ
  have hq2 := transpose_qshBlochHam kx ky m₁ m₂ (-γ) μ
  ext a b
  rw [mul_blochSwapMetric_apply', blochSwapMetric_mul_apply', Matrix.transpose_apply]
  simp only [stackedQshBlochHam_apply, stackCopyIdx_swapQshCopy, stackQshIdx_swapQshCopy,
    stackChernIdx_swapQshCopy, stackSpinIdx_swapQshCopy]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, ↓reduceIte, one_ne_zero, and_self]
    rw [neg_neg] at hq2
    exact congrFun (congrFun hq2 (stackQshIdx a)) (stackQshIdx b)
  · simp only [ha, hb, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, ne_eq,
      not_false_eq_true, true_and]
    by_cases hcc : stackChernIdx a = stackChernIdx b <;>
      by_cases hss : stackSpinIdx a = stackSpinIdx b <;>
      simp [hcc, hss, eq_comm]
  · simp only [ha, hb, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, ne_eq,
      not_false_eq_true, true_and]
    by_cases hcc : stackChernIdx a = stackChernIdx b <;>
      by_cases hss : stackSpinIdx a = stackSpinIdx b <;>
      simp [hcc, hss, eq_comm]
  · simp only [ha, hb, ↓reduceIte, one_ne_zero, and_self]
    exact congrFun (congrFun hq1 (stackQshIdx a)) (stackQshIdx b)

/-- Exact $k_x$-evenness of $\det(H_{\mathrm{stacked-QSH}}(k_x, k_y) - E_\ast \mathbb{1})$ for
every complex reference energy $E_\ast \in \mathbb{C}$ (real or regulated $E_\ast + i\eta$). -/
theorem stackedQshBlochHam_det_even_kx (kx ky m₁ m₂ γ μ ν : ℝ) (E_star : ℂ) :
    (stackedQshBlochHam (-kx) ky m₁ m₂ m₁ m₂ γ (-γ) μ ν - E_star • 1).det =
      (stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν - E_star • 1).det := by
  set H₁ := stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν
  set H₂ := stackedQshBlochHam (-kx) ky m₁ m₂ m₁ m₂ γ (-γ) μ ν
  have hconj : blochSwapMetric * (H₁ - E_star • 1)ᵀ * blochSwapMetric = H₂ - E_star • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_sub,
      Matrix.sub_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, blochSwapMetric_mul_self_eq_one]
    congr 1
    exact stackedQshBlochHam_swap_transpose kx ky m₁ m₂ γ μ ν
  rw [← hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm,
    ← Matrix.det_mul, blochSwapMetric_mul_self_eq_one, Matrix.det_one, one_mul]

private lemma chernBlochHam_entry_contDiff (ky m γ : ℝ) (i j : Fin 2) :
    ContDiff ℝ 1 (fun kx : ℝ ↦ chernBlochHam kx ky m γ i j) := by
  have hcos : ContDiff ℝ 1 (fun kx : ℝ ↦ (Real.cos kx : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hsin : ContDiff ℝ 1 (fun kx : ℝ ↦ (Real.sin kx : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ 1 (fun kx : ℝ ↦ chernBlochHam kx ky m γ 0 0)
    simp only [chernBlochHam_apply_zero_zero]; exact contDiff_const
  · change ContDiff ℝ 1 (fun kx : ℝ ↦ chernBlochHam kx ky m γ 0 1)
    simp only [chernBlochHam_apply_zero_one, Complex.ofReal_add]
    exact (((contDiff_const.add hcos).add contDiff_const).add contDiff_const).sub
      (contDiff_const.mul hsin)
  · change ContDiff ℝ 1 (fun kx : ℝ ↦ chernBlochHam kx ky m γ 1 0)
    simp only [chernBlochHam_apply_one_zero, Complex.ofReal_add]
    exact (((contDiff_const.add hcos).add contDiff_const).sub contDiff_const).add
      (contDiff_const.mul hsin)
  · change ContDiff ℝ 1 (fun kx : ℝ ↦ chernBlochHam kx ky m γ 1 1)
    simp only [chernBlochHam_apply_one_one]; exact contDiff_const

/-- Entrywise $C^1$ regularity of `stackedQshBlochHam` as a function of $k_x$. -/
theorem stackedQshBlochHam_entry_contDiff (ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) (a b : Fin 8) :
    ContDiff ℝ 1 (fun kx : ℝ ↦ stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν a b) := by
  have hq (m₁' m₂' γ' : ℝ) (i j : Fin 4) :
      ContDiff ℝ 1 (fun kx : ℝ ↦ qshBlochHam kx ky m₁' m₂' γ' μ i j) := by
    simp only [qshBlochHam_apply]; split_ifs
    · exact chernBlochHam_entry_contDiff ky m₁' γ' (qshSpinIdx i) (qshSpinIdx j)
    · exact chernBlochHam_entry_contDiff ky (-m₂') (-γ') (qshSpinIdx i) (qshSpinIdx j)
    · exact contDiff_const
    · exact contDiff_const
  simp only [stackedQshBlochHam_apply]; split_ifs
  · exact hq m₁ m₂ γ₁ (stackQshIdx a) (stackQshIdx b)
  · exact hq m₃ m₄ γ₂ (stackQshIdx a) (stackQshIdx b)
  · exact contDiff_const
  · exact contDiff_const

private def bipartiteEquiv : Fin 8 ≃ Fin 4 ⊕ Fin 4 where
  toFun
    | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inr 1 | 3 => Sum.inl 1
    | 4 => Sum.inl 2 | 5 => Sum.inr 2 | 6 => Sum.inr 3 | 7 => Sum.inl 3
  invFun
    | Sum.inl 0 => 0 | Sum.inl 1 => 3 | Sum.inl 2 => 4 | Sum.inl 3 => 7
    | Sum.inr 0 => 1 | Sum.inr 1 => 2 | Sum.inr 2 => 5 | Sum.inr 3 => 6
  left_inv a := by fin_cases a <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

private def swap4Equiv : Fin 4 ≃ Fin 4 where
  toFun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  invFun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma det_fin4_sparse (a b c d m : ℂ) :
    (!![a, m, 0, m; m, b, m, 0; 0, m, c, m; m, 0, m, d] : Matrix (Fin 4) (Fin 4) ℂ).det =
      a * b * c * d - m ^ 2 * (a + c) * (b + d) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.isValue,
    Fin.castSucc_zero, Fin.castSucc_one, Nat.reduceAdd]
  ring

private lemma det_fromBlocks_zero_diag_fin4 (U V : Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℂ) U V 0).det = V.det * U.det := by
  let P : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
    Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℂ) 1 1 0
  have hP_eq : P = (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ).submatrix
      (Equiv.sumComm (Fin 4) (Fin 4)) id := by
    ext (i | i) (j | j) <;> simp [P, Matrix.fromBlocks, Matrix.one_apply]
  have hP_det : P.det = 1 := by
    rw [hP_eq, Matrix.det_permute, Matrix.det_one, mul_one]
    have hsign : Equiv.Perm.sign (Equiv.sumComm (Fin 4) (Fin 4)) = 1 := by decide
    simp [hsign]
  have hd := congrArg Matrix.det
    (show P * Matrix.fromBlocks 0 U V 0 = Matrix.fromBlocks V 0 0 U by
      simp [P, Matrix.fromBlocks_multiply])
  rwa [Matrix.det_mul, hP_det, one_mul, Matrix.det_fromBlocks_zero₂₁] at hd

/-- Strict positivity of the benchmark bulk determinant $\det H_{\mathrm{stacked-QSH}}(k_x, 0)$
at $(m_1 = m_2 = 1, \gamma = 1/50, \mu = \nu = 1/2)$ for every $k_x \in \mathbb{R}$. -/
theorem stackedQshBlochHam_benchmark_det_pos (kx : ℝ) :
    0 < (stackedQshBlochHam kx 0 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2)).det.re ∧
      (stackedQshBlochHam kx 0 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2)).det.im = 0 := by
  set H := stackedQshBlochHam kx 0 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2)
  set c : ℝ := Real.cos kx; set s : ℝ := Real.sin kx
  set x : ℂ := ((2 + c : ℝ) : ℂ) - Complex.I * s
  set y : ℂ := (c : ℂ) + Complex.I * s; set g : ℂ := (1 / 50 : ℂ)
  let U : Matrix (Fin 4) (Fin 4) ℂ :=
    !![x + g, (1 / 2 : ℂ), 0, (1 / 2 : ℂ); (1 / 2 : ℂ), y + g, (1 / 2 : ℂ), 0;
       0, (1 / 2 : ℂ), x - g, (1 / 2 : ℂ); (1 / 2 : ℂ), 0, (1 / 2 : ℂ), y - g]
  let V : Matrix (Fin 4) (Fin 4) ℂ := Matrix.reindex swap4Equiv swap4Equiv Uᴴ
  have hblk : Matrix.reindex bipartiteEquiv bipartiteEquiv H = Matrix.fromBlocks 0 U V 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [H, U, V, bipartiteEquiv, swap4Equiv, stackedQshBlochHam_apply, stackCopyIdx_def,
        stackQshIdx_def, stackChernIdx_def, stackSpinIdx_def, qshBlochHam_apply, qshLayerIdx_def,
        qshSpinIdx_def, Real.cos_zero, Real.sin_zero, x, y, g, c, s,
        Matrix.conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  have hdet_eq : H.det = ((Complex.normSq U.det : ℝ) : ℂ) := by
    rw [← Matrix.det_reindex_self bipartiteEquiv H, hblk, det_fromBlocks_zero_diag_fin4]
    have hVdet : V.det = star U.det := by simp [V, Matrix.det_conjTranspose]
    rw [hVdet, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]
  have hUdet : U.det = (x ^ 2 - g ^ 2) * (y ^ 2 - g ^ 2) - x * y := by
    dsimp only [U]
    rw [det_fin4_sparse]
    ring
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq kx
  have hxy : x * y = ((2 * c + 1 : ℝ) : ℂ) + 2 * Complex.I * s := by
    have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    dsimp only [x, y]; push_cast
    linear_combination hcsC - (s : ℂ) ^ 2 * Complex.I_sq
  have hxy_sub_norm : ‖x * y - 1‖ = 2 := by
    rw [show x * y - 1 = (2 : ℂ) * ((c : ℂ) + Complex.I * s) by rw [hxy]; push_cast; ring,
      norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hsq : ‖(c : ℂ) + Complex.I * s‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hcs]
    have hu : ‖(c : ℂ) + Complex.I * s‖ = 1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · exact h1
      · linarith [norm_nonneg ((c : ℂ) + Complex.I * s)]
    rw [hu, mul_one]
  have hxy_norm : 1 ≤ ‖x * y‖ := by
    have hns : Complex.normSq (x * y) = 4 * c + 5 := by
      rw [hxy, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith [hcs]
    have h1 : (1 : ℝ) ≤ ‖x * y‖ ^ 2 := by
      rw [Complex.sq_norm, hns]; linarith [Real.neg_one_le_cos kx]
    nlinarith [norm_nonneg (x * y)]
  have hmain : 2 ≤ ‖(x * y) * (x * y - 1)‖ := by rw [norm_mul, hxy_sub_norm]; linarith
  have hx_sq : ‖x‖ ^ 2 ≤ 9 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [x, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
    nlinarith [hcs, Real.cos_le_one kx]
  have hy_sq : ‖y‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [y, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    nlinarith [hcs]
  have hpert : ‖g ^ 2 * (x ^ 2 + y ^ 2) - g ^ 4‖ < 1 := by
    have hg : ‖g‖ = 1 / 50 := by simp [g]
    have h2 : ‖x ^ 2 + y ^ 2‖ ≤ 10 := by
      calc ‖x ^ 2 + y ^ 2‖ ≤ ‖x ^ 2‖ + ‖y ^ 2‖ := norm_add_le _ _
        _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by rw [norm_pow, norm_pow]
        _ ≤ 10 := by linarith
    calc ‖g ^ 2 * (x ^ 2 + y ^ 2) - g ^ 4‖
        ≤ ‖g ^ 2 * (x ^ 2 + y ^ 2)‖ + ‖g ^ 4‖ := norm_sub_le _ _
      _ = ‖g‖ ^ 2 * ‖x ^ 2 + y ^ 2‖ + ‖g‖ ^ 4 := by rw [norm_mul, norm_pow, norm_pow]
      _ ≤ (1 / 50 : ℝ) ^ 2 * 10 + (1 / 50 : ℝ) ^ 4 := by rw [hg]; gcongr
      _ < 1 := by norm_num
  have hU_ne : U.det ≠ 0 := fun h0 ↦ by
    have hsplit : (x * y) * (x * y - 1) = g ^ 2 * (x ^ 2 + y ^ 2) - g ^ 4 := by
      linear_combination (hUdet ▸ h0 : (x ^ 2 - g ^ 2) * (y ^ 2 - g ^ 2) - x * y = 0)
    linarith [hsplit ▸ hmain]
  rw [hdet_eq]
  exact ⟨Complex.normSq_pos.mpr hU_ne, Complex.ofReal_im _⟩

/-- Nonvanishing of the benchmark bulk determinant $\det H_{\mathrm{stacked-QSH}}(k_x, 0)$ for
every $k_x \in \mathbb{R}$. -/
theorem stackedQshBlochHam_benchmark_det_ne_zero (kx : ℝ) :
    (stackedQshBlochHam kx 0 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2)).det ≠ 0 := fun h0 ↦ by
  have hpos := (stackedQshBlochHam_benchmark_det_pos kx).1
  rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Vanishing of the continuous bulk point-gap winding $\omega_{\mathrm{bulk}}(E_\ast) = 0$ for
any symmetric stacked-QSH parameters, any $k_y \in \mathbb{R}$, and any $E_\ast \in \mathbb{C}$
avoiding the bulk spectrum on $[-\pi, \pi]$. -/
theorem bulkPointGapWinding_stackedQsh_eq_zero (ky m₁ m₂ γ μ ν : ℝ) (E_star : ℂ)
    (havoid : ∀ kx ∈ Set.uIcc (-Real.pi) Real.pi,
      (stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν - E_star • 1).det ≠ 0) :
    pointGapWinding (fun kx ↦ stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν) E_star = 0 := by
  rw [pointGapWinding_def]
  have hcd : ContDiff ℝ 1
      (fun kx : ℝ ↦ (stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν - E_star • 1).det) :=
    contDiff_det_of_entries fun a b ↦
      (stackedQshBlochHam_entry_contDiff ky m₁ m₂ m₁ m₂ γ (-γ) μ ν a b).sub contDiff_const
  exact windingNumber_eq_zero_of_even hcd.continuous.continuousOn havoid
    ((hcd.continuous_deriv le_rfl).intervalIntegrable _ _)
    (fun kx ↦ stackedQshBlochHam_det_even_kx kx ky m₁ m₂ γ μ ν E_star)

/-- Benchmark continuous bulk winding $\omega_{\mathrm{bulk}}(0) = 0$ (Eq. `eq:supp_w_results`).
-/
theorem bulkPointGapWinding_benchmark_eq_zero :
    pointGapWinding
      (fun kx ↦ stackedQshBlochHam kx 0 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2)) 0 = 0 :=
  bulkPointGapWinding_stackedQsh_eq_zero 0 1 1 (1 / 50) (1 / 2) (1 / 2) 0
    fun kx _ ↦ by simpa using stackedQshBlochHam_benchmark_det_ne_zero kx

/-- Benchmark discretized bulk winding $\omega_{\mathrm{bulk}}(0) = 0$ for every grid size $N$
(Eqs. `eq:supp_w_bulk_disc`, `eq:supp_w_results`). -/
theorem discretizedBulkWinding_benchmark_eq_zero (N : ℕ) :
    discretizedWinding
      (fun j ↦ (stackedQshBlochHam (symmetricGrid N j) 0 1 1 1 1
        (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2) - (0 : ℂ) • 1).det) N = 0 :=
  discretizedWinding_eq_zero_of_real_pos
    (fun j ↦ by simpa using (stackedQshBlochHam_benchmark_det_pos (symmetricGrid N j)).1)
    (fun j ↦ by simpa using (stackedQshBlochHam_benchmark_det_pos (symmetricGrid N j)).2)

end BulkPointGapWinding

end Papers.arxiv_2507_17295
