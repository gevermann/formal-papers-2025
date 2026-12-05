module

/-
Source paper attribution (adapted work):
Title: Generalized rational Prony and Bernoulli methods
Creators: Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor, Péter Kovács
Source: arXiv:2510.03510 (2025-10-03 staged source; metadata offline),
  https://arxiv.org/abs/2510.03510
Copyright: Copyright © 2025 Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor,
  and Péter Kovács (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
Modifications: Adapted into an AI-generated Lean 4 formalization with module documentation.
Non-endorsement: The original authors do not endorse this formalization or its modifications.
-/

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.Analysis.Complex.HardySpace.TakenakaMalmquist
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# All-Pass Transfer Functions and Takenaka–Malmquist Conditioning

Formalizes Section 5.1 of Dózsa, Voigt, Szabó, Bokor, and Kovács (*Generalized rational Prony and
Bernoulli methods*, `arXiv:2510.03510`): continuous-time and discrete-time all-pass transfer
functions (`contAllPass`, finite Blaschke products, Hardy inner multipliers, and the $M = 200$
benchmark), structural comparison of `vandermondeConj` (`eq:residVander`) and
`tmTriangular`/`tmNormalizedTriangular` (`eq:lintrig`), and uniform pseudohyperbolic conditioning
vs. Vandermonde blowup near $\mathbb{T}$.

## Main declarations

* `Papers.arxiv_2510_03510.contAllPass`,
  `Papers.arxiv_2510_03510.mirror_pole_mem_openRightHalfPlane`,
  `Papers.arxiv_2510_03510.contAllPass_eq_zero_iff`,
  `Papers.arxiv_2510_03510.norm_contAllPass_imagAxis`,
  `Papers.arxiv_2510_03510.norm_contAllPass_le_one_closedRightHalfPlane`,
  `Papers.arxiv_2510_03510.norm_finiteBlaschkeProd_unitCircle`,
  `Papers.arxiv_2510_03510.isInnerMultiplier_allPassBlaschke`,
  `Papers.arxiv_2510_03510.norm_toeplitz_blaschkeBoundaryMultiplier_hardyBasis_zero`,
  `Papers.arxiv_2510_03510.diskFunction_toeplitz_allPassBlaschke`,
  `Papers.arxiv_2510_03510.allPassBenchContPoles`,
  `Papers.arxiv_2510_03510.allPassBenchDiscPoles`,
  `Papers.arxiv_2510_03510.allPassBench_witness`.
* `Papers.arxiv_2510_03510.vandermondeConj`,
  `Papers.arxiv_2510_03510.vandermondeConj_mulVec_eq`, `Papers.arxiv_2510_03510.tmTriangular`,
  `Papers.arxiv_2510_03510.tmTriangular_apply_eq_star_diskFunction`,
  `Papers.arxiv_2510_03510.tmTriangular_mulVec_eq`,
  `Papers.arxiv_2510_03510.tmNormalizedTriangular`,
  `Papers.arxiv_2510_03510.tmNormalizedTriangular_apply_eq_sqrt_mul`,
  `Papers.arxiv_2510_03510.tmTriangular_col_norm_sq`,
  `Papers.arxiv_2510_03510.tmNormalizedTriangular_col_norm_sq`,
  `Papers.arxiv_2510_03510.frobenius_norm_sq_tmNormalizedTriangular`,
  `Papers.arxiv_2510_03510.tmTriangular_upperTriangular`,
  `Papers.arxiv_2510_03510.tmNormalizedTriangular_upperTriangular`,
  `Papers.arxiv_2510_03510.det_tmTriangular`,
  `Papers.arxiv_2510_03510.det_tmNormalizedTriangular`,
  `Papers.arxiv_2510_03510.norm_det_tmNormalizedTriangular`,
  `Papers.arxiv_2510_03510.det_tmNormalizedTriangular_ne_zero_iff`,
  `Papers.arxiv_2510_03510.norm_det_vandermondeConj`,
  `Papers.arxiv_2510_03510.det_vandermondeConj_ne_zero_iff`.
* `Papers.arxiv_2510_03510.twoPoleLam`, `Papers.arxiv_2510_03510.twoPoleLam_mem_ball`,
  `Papers.arxiv_2510_03510.twoPoleLam_injective`,
  `Papers.arxiv_2510_03510.det_vandermondeConj_twoPole`,
  `Papers.arxiv_2510_03510.vandermondeConj_twoPole_mulVec`,
  `Papers.arxiv_2510_03510.inv_vandermondeConj_twoPole`,
  `Papers.arxiv_2510_03510.det_tmNormalizedTriangular_twoPole`,
  `Papers.arxiv_2510_03510.inv_tmNormalizedTriangular_twoPole`,
  `Papers.arxiv_2510_03510.twoPole_tm_vs_vandermonde`,
  `Papers.arxiv_2510_03510.euclid_norm_mulVec_le_frobenius`,
  `Papers.arxiv_2510_03510.twoPole_tm_vs_vandermonde_spectral`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2510.03510`): Section 5.1
  (`\label{sec:exp1}`, lines 721–779; Table `\label{tab:conds}`), Eq. `\eqref{eq:residVander}`
  (lines 364–382), Eq. `\eqref{eq:Blaschfac}` (lines 410–413), and Eq. `\eqref{eq:lintrig}`
  (lines 632–651).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_03510

open ComplexConjugate Metric
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Continuous-Time and Discrete-Time All-Pass Transfer Functions -/

section AllPassFunctions

/-- Continuous-time all-pass transfer function `∏ k, (s + conj (μ k)) / (s - μ k)`. -/
def contAllPass {M : ℕ} (μ : Fin M → ℂ) (s : ℂ) : ℂ :=
  ∏ k : Fin M, (s + starRingEnd ℂ (μ k)) / (s - μ k)

/-- Definitional unfolding of `Papers.arxiv_2510_03510.contAllPass`. -/
theorem contAllPass_def {M : ℕ} (μ : Fin M → ℂ) (s : ℂ) :
    contAllPass μ s = ∏ k : Fin M, (s + starRingEnd ℂ (μ k)) / (s - μ k) := rfl

private lemma sub_pole_ne_zero_closedRightHalfPlane {μ s : ℂ}
    (hμ : μ ∈ Complex.openLeftHalfPlane) (hs : s ∈ Complex.closedRightHalfPlane) : s - μ ≠ 0 := by
  intro h0; have hre : (s - μ).re = 0 := by rw [h0]; rfl
  rw [Complex.sub_re] at hre
  linarith [Complex.mem_openLeftHalfPlane_iff.mp hμ, Complex.mem_closedRightHalfPlane_iff.mp hs]

/-- Each mirror-image zero `-(starRingEnd ℂ (μ k))` lies in `Complex.openRightHalfPlane`, and
the `k`-th numerator vanishes iff `s = -(starRingEnd ℂ (μ k))`. -/
theorem mirror_pole_mem_openRightHalfPlane {M : ℕ} {μ : Fin M → ℂ}
    (hμ : ∀ k, μ k ∈ Complex.openLeftHalfPlane) (k : Fin M) (s : ℂ) :
    -(starRingEnd ℂ (μ k)) ∈ Complex.openRightHalfPlane ∧
      (s + starRingEnd ℂ (μ k) = 0 ↔ s = -(starRingEnd ℂ (μ k))) :=
  ⟨Complex.neg_star_mem_openRightHalfPlane_iff.mpr (hμ k), eq_neg_iff_add_eq_zero.symm⟩

/-- On `Complex.closedRightHalfPlane`, `contAllPass μ s = 0` iff `s` is a mirror-image zero. -/
theorem contAllPass_eq_zero_iff {M : ℕ} {μ : Fin M → ℂ}
    (hμ : ∀ k, μ k ∈ Complex.openLeftHalfPlane) {s : ℂ} (hs : s ∈ Complex.closedRightHalfPlane) :
    contAllPass μ s = 0 ↔ ∃ k : Fin M, s = -(starRingEnd ℂ (μ k)) := by
  rw [contAllPass_def, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨k, Finset.mem_univ k, ?_⟩⟩
  · rw [div_eq_zero_iff, or_iff_left (sub_pole_ne_zero_closedRightHalfPlane (hμ k) hs)] at hk
    exact ⟨k, (mirror_pole_mem_openRightHalfPlane hμ k s).2.mp hk⟩
  · rw [(mirror_pole_mem_openRightHalfPlane hμ k s).2.mpr hk, zero_div]

/-- Every continuous-time all-pass transfer function with poles in `Complex.openLeftHalfPlane` has
unit modulus everywhere on the imaginary axis `ω ↦ I * ω`. -/
theorem norm_contAllPass_imagAxis {M : ℕ} {μ : Fin M → ℂ}
    (hμ : ∀ k, μ k ∈ Complex.openLeftHalfPlane) (ω : ℝ) :
    ‖contAllPass μ (Complex.I * (ω : ℂ))‖ = 1 := by
  rw [contAllPass_def, norm_prod]; refine Finset.prod_eq_one fun k _ ↦ ?_
  have hden := sub_pole_ne_zero_closedRightHalfPlane (hμ k)
    (Complex.imagAxisParam_def ω ▸ Complex.imagAxisParam_mem_closedRightHalfPlane ω)
  have hnum : ‖Complex.I * (ω : ℂ) + starRingEnd ℂ (μ k)‖ = ‖Complex.I * (ω : ℂ) - μ k‖ := by
    rw [← norm_neg, show -(Complex.I * (ω : ℂ) + starRingEnd ℂ (μ k)) =
      starRingEnd ℂ (Complex.I * (ω : ℂ) - μ k) by
        simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring, Complex.norm_conj]
  rw [norm_div, hnum, div_self (norm_ne_zero_iff.mpr hden)]

/-- A continuous-time all-pass transfer function with poles in `Complex.openLeftHalfPlane` is
contractive (`‖contAllPass μ s‖ ≤ 1`) on `Complex.closedRightHalfPlane`. -/
theorem norm_contAllPass_le_one_closedRightHalfPlane {M : ℕ} {μ : Fin M → ℂ}
    (hμ : ∀ k, μ k ∈ Complex.openLeftHalfPlane) {s : ℂ} (hs : s ∈ Complex.closedRightHalfPlane) :
    ‖contAllPass μ s‖ ≤ 1 := by
  rw [contAllPass_def, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_).trans_eq
    Finset.prod_const_one
  have hsq : ‖s + starRingEnd ℂ (μ k)‖ ^ 2 ≤ ‖s - μ k‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Complex.mem_closedRightHalfPlane_iff.mp hs)
      (Complex.mem_openLeftHalfPlane_iff.mp (hμ k)).le]
  rw [norm_div, div_le_one (norm_pos_iff.mpr (sub_pole_ne_zero_closedRightHalfPlane (hμ k) hs))]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A discrete-time $M$-term finite Blaschke product with zeros in `ball 0 1` has unit modulus on
`sphere 0 1`. -/
theorem norm_finiteBlaschkeProd_unitCircle {M : ℕ} {α : Fin M → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖Complex.finiteBlaschkeProd α z‖ = 1 := Complex.norm_finiteBlaschkeProd_eq_one hα hz

/-- The boundary symbol `TauCeti.blaschkeBoundaryMultiplier α hα` is an inner multiplier. -/
theorem isInnerMultiplier_allPassBlaschke {M : ℕ} (α : Fin M → ℂ)
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.IsInnerMultiplier (TauCeti.blaschkeBoundaryMultiplier α hα) :=
  TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier α hα

/-- The Toeplitz image of `TauCeti.hardyBasis 0` under a finite Blaschke multiplier has norm `1`. -/
theorem norm_toeplitz_blaschkeBoundaryMultiplier_hardyBasis_zero {M : ℕ} (α : Fin M → ℂ)
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) :
    ‖TauCeti.toeplitz (TauCeti.blaschkeBoundaryMultiplier α hα) (TauCeti.hardyBasis 0)‖ = 1 := by
  rw [TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier
    (isInnerMultiplier_allPassBlaschke α hα), TauCeti.hardyBasis.orthonormal.1 0]

/-- The disk function of `toeplitz (blaschkeBoundaryMultiplier α hα) (hardyBasis 0)` equals
`Complex.finiteBlaschkeProd α` on `ball 0 1`. -/
theorem diskFunction_toeplitz_allPassBlaschke {M : ℕ} (α : Fin M → ℂ)
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (TauCeti.toeplitz (TauCeti.blaschkeBoundaryMultiplier α hα)
      (TauCeti.hardyBasis 0)).diskFunction z = Complex.finiteBlaschkeProd α z := by
  rw [TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier α hα _ (mem_ball_zero_iff.mp hz),
    TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

/-- Concrete $M = 200$ continuous-time all-pass poles in `Complex.openLeftHalfPlane`. -/
def allPassBenchContPoles (k : Fin 200) : ℂ := ⟨-((k : ℝ) + 1) / 200, (k : ℝ) / 200⟩

/-- Concrete $M = 200$ discretized all-pass poles `exp (0.1 * μ k)` (`T = 0.1`). -/
def allPassBenchDiscPoles (k : Fin 200) : ℂ :=
  Complex.exp ((1 / 10 : ℂ) * allPassBenchContPoles k)

private lemma norm_allPassBenchDiscPoles (k : Fin 200) :
    ‖allPassBenchDiscPoles k‖ = Real.exp (-(((k : ℝ) + 1) / 2000)) := by
  rw [allPassBenchDiscPoles, Complex.norm_exp]; congr 1
  simp only [allPassBenchContPoles, Complex.mul_re, Complex.div_ofNat]; norm_num; ring

/-- All 200 continuous-time and discrete-time benchmark poles satisfy their half-plane, disc,
injectivity, and unit-modulus all-pass identities. -/
theorem allPassBench_witness :
    (∀ k, allPassBenchContPoles k ∈ Complex.openLeftHalfPlane) ∧
      (∀ k, allPassBenchDiscPoles k ∈ Metric.ball (0 : ℂ) 1) ∧
      Function.Injective allPassBenchDiscPoles ∧
      (∀ ω : ℝ, ‖contAllPass allPassBenchContPoles (Complex.I * (ω : ℂ))‖ = 1) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Complex.finiteBlaschkeProd allPassBenchDiscPoles z‖ = 1) ∧
      ∃ h : ∀ k, allPassBenchDiscPoles k ∈ Metric.ball (0 : ℂ) 1,
        ‖TauCeti.toeplitz (TauCeti.blaschkeBoundaryMultiplier allPassBenchDiscPoles h)
          (TauCeti.hardyBasis 0)‖ = 1 := by
  have hc : ∀ k, allPassBenchContPoles k ∈ Complex.openLeftHalfPlane := fun k ↦ by
    rw [Complex.mem_openLeftHalfPlane_iff]; dsimp [allPassBenchContPoles]
    linarith [Nat.cast_nonneg (α := ℝ) k.1]
  have hd : ∀ k, allPassBenchDiscPoles k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, norm_allPassBenchDiscPoles, Real.exp_lt_one_iff]
    linarith [Nat.cast_nonneg (α := ℝ) k.1]
  refine ⟨hc, hd, fun i j hij ↦ Fin.ext ?_, fun ω ↦ norm_contAllPass_imagAxis hc ω,
    fun z hz ↦ norm_finiteBlaschkeProd_unitCircle hd hz,
    ⟨hd, norm_toeplitz_blaschkeBoundaryMultiplier_hardyBasis_zero allPassBenchDiscPoles hd⟩⟩
  have hn := congrArg norm hij; rw [norm_allPassBenchDiscPoles, norm_allPassBenchDiscPoles] at hn
  exact_mod_cast (by linarith [Real.exp_injective hn] : (i.1 : ℝ) = (j.1 : ℝ))

end AllPassFunctions

/-! ### 2. Vandermonde and Takenaka–Malmquist System Matrices -/

section StructuralComparison

/-- Conjugated transposed Vandermonde matrix `[conj (lam j) ^ i]` for rational residue
recovery. -/
def vandermondeConj {M : ℕ} (lam : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (Matrix.vandermonde (starRingEnd ℂ ∘ lam))ᵀ

/-- Definitional unfolding of `Papers.arxiv_2510_03510.vandermondeConj`. -/
theorem vandermondeConj_def {M : ℕ} (lam : Fin M → ℂ) :
    vandermondeConj lam = (Matrix.vandermonde (starRingEnd ℂ ∘ lam))ᵀ := rfl
@[simp] theorem vandermondeConj_apply {M : ℕ} (lam : Fin M → ℂ) (i j : Fin M) :
    vandermondeConj lam i j = (starRingEnd ℂ (lam j)) ^ (i : ℕ) := by
  rw [vandermondeConj_def, Matrix.transpose_apply, Matrix.vandermonde_apply, Function.comp_apply]

/-- Applying `vandermondeConj lam` to `c` computes the `m`-th Fourier coefficient of
`∑ k, c k • reproducingKernel ⟨lam k, hlam k⟩`. -/
theorem vandermondeConj_mulVec_eq {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) (m : Fin M) :
    (vandermondeConj lam *ᵥ c) m = TauCeti.hardyBasis.repr
      (∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩) m := by
  rw [Matrix.mulVec, dotProduct, map_sum]
  simp only [vandermondeConj_apply, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, mul_comm]

/-- Upper-triangular Takenaka–Malmquist expansion matrix with entries
`⟪takenakaMalmquistFin lam hlam n, reproducingKernel ⟨lam k, hlam k⟩⟫_ℂ`. -/
def tmTriangular {M : ℕ} (lam : Fin M → ℂ) (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) :
    Matrix (Fin M) (Fin M) ℂ := Matrix.of fun n k ↦ ⟪TauCeti.takenakaMalmquistFin lam hlam n,
  TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩⟫_ℂ

/-- Definitional unfolding of `Papers.arxiv_2510_03510.tmTriangular`. -/
theorem tmTriangular_def {M : ℕ} (lam : Fin M → ℂ) (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) :
    tmTriangular lam hlam = Matrix.of fun n k ↦ ⟪TauCeti.takenakaMalmquistFin lam hlam n,
      TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩⟫_ℂ := rfl
@[simp] theorem tmTriangular_apply {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (n k : Fin M) :
    tmTriangular lam hlam n k = ⟪TauCeti.takenakaMalmquistFin lam hlam n,
      TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩⟫_ℂ := rfl

/-- Reproducing-kernel formula for entries of `tmTriangular`: `starRingEnd ℂ (Φ_n(lam k))`. -/
theorem tmTriangular_apply_eq_star_diskFunction {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (n k : Fin M) : tmTriangular lam hlam n k =
      starRingEnd ℂ ((TauCeti.takenakaMalmquistFin lam hlam n).diskFunction (lam k)) := by
  rw [tmTriangular_apply, ← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel]

/-- Applying `tmTriangular lam hlam` to `c` yields the Takenaka–Malmquist Fourier coefficients of
`∑ k, c k • reproducingKernel ⟨lam k, hlam k⟩`. -/
theorem tmTriangular_mulVec_eq {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (c : Fin M → ℂ) (n : Fin M) :
    (tmTriangular lam hlam *ᵥ c) n = ⟪TauCeti.takenakaMalmquistFin lam hlam n,
      ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩⟫_ℂ := by
  rw [Matrix.mulVec, dotProduct, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tmTriangular_apply, inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace), mul_comm]

/-- Column-normalized Takenaka–Malmquist matrix pairing `takenakaMalmquistFin lam hlam n` with
unit-norm Szegő atoms `NormedSpace.normalize (reproducingKernel ⟨lam k, hlam k⟩)`. -/
def tmNormalizedTriangular {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun n k ↦ ⟪TauCeti.takenakaMalmquistFin lam hlam n,
    NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)⟫_ℂ

/-- Definitional unfolding of `Papers.arxiv_2510_03510.tmNormalizedTriangular`. -/
theorem tmNormalizedTriangular_def {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) :
    tmNormalizedTriangular lam hlam = Matrix.of fun n k ↦
      ⟪TauCeti.takenakaMalmquistFin lam hlam n,
        NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)⟫_ℂ := rfl
@[simp] theorem tmNormalizedTriangular_apply {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (n k : Fin M) :
    tmNormalizedTriangular lam hlam n k = ⟪TauCeti.takenakaMalmquistFin lam hlam n,
      NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩)⟫_ℂ := rfl

/-- Column-scaling relation between `tmNormalizedTriangular` and `tmTriangular`. -/
theorem tmNormalizedTriangular_apply_eq_sqrt_mul {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (n k : Fin M) :
    tmNormalizedTriangular lam hlam n k =
      (Real.sqrt (1 - ‖lam k‖ ^ 2) : ℂ) * tmTriangular lam hlam n k := by
  rw [tmNormalizedTriangular_apply, TauCeti.HardySpace.normalize_reproducingKernel,
    inner_smul_right (𝕜 := ℂ) (E := TauCeti.HardySpace), tmTriangular_apply]

/-- Parseval column energy identity for `tmTriangular` in `TauCeti.modelSpace`. -/
theorem tmTriangular_col_norm_sq {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (k : Fin M) :
    ∑ n : Fin M, ‖tmTriangular lam hlam n k‖ ^ 2 = (1 - ‖lam k‖ ^ 2)⁻¹ := by
  let b := TauCeti.takenakaMalmquistModelBasis lam hlam
  let x : TauCeti.modelSpace lam hlam := ⟨TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩,
    TauCeti.reproducingKernel_mem_modelSpace lam hlam k⟩
  have hterm : ∀ n : Fin M, ‖⟪b n, x⟫_ℂ‖ ^ 2 = ‖tmTriangular lam hlam n k‖ ^ 2 := fun n ↦ by
    congr 1; change ‖⟪((b n : TauCeti.modelSpace lam hlam) : TauCeti.HardySpace),
      (x : TauCeti.HardySpace)⟫_ℂ‖ = _; rw [TauCeti.coe_takenakaMalmquistModelBasis]; rfl
  have hparseval := OrthonormalBasis.sum_sq_norm_inner_right b x; simp_rw [hterm] at hparseval
  exact hparseval.trans (TauCeti.HardySpace.norm_reproducingKernel_sq ⟨lam k, hlam k⟩)

/-- Exact Parseval unit-column identity for `tmNormalizedTriangular`. -/
theorem tmNormalizedTriangular_col_norm_sq {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (k : Fin M) :
    ∑ n : Fin M, ‖tmNormalizedTriangular lam hlam n k‖ ^ 2 = 1 := by
  have hpos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hlam k))
  simp_rw [tmNormalizedTriangular_apply_eq_sqrt_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hpos.le,
    ← Finset.mul_sum, tmTriangular_col_norm_sq, mul_inv_cancel₀ hpos.ne']

/-- Exact Frobenius norm squared of `tmNormalizedTriangular` (`Matrix.Norms.Frobenius`):
`‖tmNormalizedTriangular lam hlam‖ ^ 2 = M`. -/
theorem frobenius_norm_sq_tmNormalizedTriangular {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) :
    ‖tmNormalizedTriangular lam hlam‖ ^ 2 = (M : ℝ) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp only [Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_comm]; simp_rw [tmNormalizedTriangular_col_norm_sq]; simp

/-- `tmTriangular lam hlam` is upper triangular (`IsUpperTriangular`). -/
theorem tmTriangular_upperTriangular {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) : (tmTriangular lam hlam).IsUpperTriangular := by
  intro n k hkn; change k < n at hkn
  rw [tmTriangular_apply_eq_star_diskFunction,
    TauCeti.takenakaMalmquistFin_diskFunction_eq_zero_of_lt lam hlam hkn, map_zero]

/-- `tmNormalizedTriangular lam hlam` is upper triangular (`IsUpperTriangular`). -/
theorem tmNormalizedTriangular_upperTriangular {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) :
    (tmNormalizedTriangular lam hlam).IsUpperTriangular := fun n k hkn ↦ by
  rw [tmNormalizedTriangular_apply_eq_sqrt_mul, tmTriangular_upperTriangular lam hlam hkn, mul_zero]

private lemma one_sub_star_mul_self {w : ℂ} :
    1 - starRingEnd ℂ w * w = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]

private lemma tmTriangular_diag {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) (n : Fin M) :
    tmTriangular lam hlam n n = starRingEnd ℂ (Complex.finiteBlaschkeProd
      (fun j : Fin n.1 ↦ lam ⟨j.1, j.2.trans n.2⟩) (lam n)) *
      (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ)⁻¹ := by
  have hpos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hlam n))
  have hsq_ne : (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hsq : ((1 - ‖lam n‖ ^ 2 : ℝ) : ℂ) =
      (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ) * (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hpos.le).symm
  rw [tmTriangular_apply_eq_star_diskFunction,
    TauCeti.diskFunction_takenakaMalmquistFin lam hlam n (mem_ball_zero_iff.mp (hlam n)),
    map_mul, map_div₀, Complex.conj_ofReal, one_sub_star_mul_self, Complex.conj_ofReal]
  congr 1; rw [div_eq_inv_mul, mul_comm, hsq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsq_ne, one_mul]

/-- Exact determinant formula for `tmTriangular lam hlam`. -/
theorem det_tmTriangular {M : ℕ} (lam : Fin M → ℂ) (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) :
    (tmTriangular lam hlam).det = ∏ n : Fin M, starRingEnd ℂ (Complex.finiteBlaschkeProd
      (fun j : Fin n.1 ↦ lam ⟨j.1, j.2.trans n.2⟩) (lam n)) *
      (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ)⁻¹ := by
  rw [Matrix.det_of_isUpperTriangular (tmTriangular_upperTriangular lam hlam)]
  exact Finset.prod_congr rfl fun n _ ↦ tmTriangular_diag lam hlam n

/-- Exact determinant formula for `tmNormalizedTriangular lam hlam`. -/
theorem det_tmNormalizedTriangular {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) :
    (tmNormalizedTriangular lam hlam).det = ∏ n : Fin M, starRingEnd ℂ
      (Complex.finiteBlaschkeProd (fun j : Fin n.1 ↦ lam ⟨j.1, j.2.trans n.2⟩) (lam n)) := by
  rw [Matrix.det_of_isUpperTriangular (tmNormalizedTriangular_upperTriangular lam hlam)]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hsq_ne : (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
      (mem_ball_zero_iff.mp (hlam n)))).ne'
  rw [tmNormalizedTriangular_apply_eq_sqrt_mul, tmTriangular_diag, mul_left_comm,
    mul_inv_cancel₀ hsq_ne, mul_one]

/-- Exact pseudohyperbolic product formula for `‖(tmNormalizedTriangular lam hlam).det‖`. -/
theorem norm_det_tmNormalizedTriangular {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) :
    ‖(tmNormalizedTriangular lam hlam).det‖ = ∏ n : Fin M, ∏ j : Fin n.1,
      TauCeti.pseudoHyperbolicExpr (lam n) (lam ⟨j.1, j.2.trans n.2⟩) := by
  rw [det_tmNormalizedTriangular, norm_prod]; refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [Complex.norm_conj, Complex.finiteBlaschkeProd_apply, norm_prod]
  exact Finset.prod_congr rfl fun j _ ↦ Complex.norm_blaschkeFactor_eq_pseudoHyperbolicExpr _ _

/-- `tmNormalizedTriangular lam hlam` is invertible iff `lam` is injective. -/
theorem det_tmNormalizedTriangular_ne_zero_iff {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ i, lam i ∈ Metric.ball (0 : ℂ) 1) :
    (tmNormalizedTriangular lam hlam).det ≠ 0 ↔ Function.Injective lam := by
  rw [← norm_ne_zero_iff, norm_det_tmNormalizedTriangular, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, Finset.prod_ne_zero_iff]
  refine ⟨fun h i j hij ↦ ?_, fun hinj n j ↦ ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (by simpa [Fin.ext_iff, hij] using h j ⟨i.1, Fin.lt_def.mp hlt⟩) id
    · rfl
    · exact absurd (by simpa [Fin.ext_iff, hij] using h i ⟨j.1, Fin.lt_def.mp hgt⟩) id
  · rw [ne_eq, TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball (hlam n) (hlam _)]
    intro heq; have hidx : n.1 = j.1 := congrArg Fin.val (hinj heq); omega

/-- Exact pairwise-distance product formula for `‖(vandermondeConj lam).det‖`. -/
theorem norm_det_vandermondeConj {M : ℕ} (lam : Fin M → ℂ) :
    ‖(vandermondeConj lam).det‖ = ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, ‖lam j - lam i‖ := by
  rw [vandermondeConj_def, Matrix.det_transpose, Matrix.det_vandermonde, norm_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [norm_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp only [Function.comp_apply, ← map_sub, Complex.norm_conj]

/-- `vandermondeConj lam` is invertible iff `lam` is injective. -/
theorem det_vandermondeConj_ne_zero_iff {M : ℕ} (lam : Fin M → ℂ) :
    (vandermondeConj lam).det ≠ 0 ↔ Function.Injective lam := by
  rw [vandermondeConj_def, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  exact ⟨fun h i j hij ↦ h (congrArg (starRingEnd ℂ) hij),
    fun h i j hij ↦ h ((starRingEnd ℂ).injective hij)⟩

end StructuralComparison

/-! ### 3. Uniform Pseudohyperbolic Conditioning vs. Vandermonde Blowup Near `𝕋` -/

section TwoPoleConditioning

/-- Two-pole family `lam_ε = ![1 - 2 * ε, 1 - ε]` approaching `1 ∈ 𝕋` as `ε → 0⁺`. -/
def twoPoleLam (ε : ℝ) : Fin 2 → ℂ := ![((1 - 2 * ε : ℝ) : ℂ), ((1 - ε : ℝ) : ℂ)]

/-- Definitional unfolding of `Papers.arxiv_2510_03510.twoPoleLam`. -/
theorem twoPoleLam_def (ε : ℝ) :
    twoPoleLam ε = ![((1 - 2 * ε : ℝ) : ℂ), ((1 - ε : ℝ) : ℂ)] := rfl
@[simp] theorem twoPoleLam_zero (ε : ℝ) : twoPoleLam ε 0 = ((1 - 2 * ε : ℝ) : ℂ) := rfl
@[simp] theorem twoPoleLam_one (ε : ℝ) : twoPoleLam ε 1 = ((1 - ε : ℝ) : ℂ) := rfl

/-- For `0 < ε < 1 / 2`, both poles of `twoPoleLam ε` lie strictly in `Metric.ball (0 : ℂ) 1`. -/
theorem twoPoleLam_mem_ball {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ i : Fin 2, twoPoleLam ε i ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Fin.forall_fin_two]; constructor <;>
    (rw [mem_ball_zero_iff]; simp only [twoPoleLam_zero, twoPoleLam_one, Complex.norm_real,
      Real.norm_eq_abs]; exact abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- For `0 < ε`, the two poles of `twoPoleLam ε` are distinct (`Function.Injective`). -/
theorem twoPoleLam_injective {ε : ℝ} (hε0 : 0 < ε) : Function.Injective (twoPoleLam ε) := by
  intro i j hij; have hre := congrArg Complex.re hij
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [twoPoleLam] at hre; linarith)

/-- Exact Vandermonde determinant collapse: `‖(vandermondeConj (twoPoleLam ε)).det‖ = ε`. -/
theorem det_vandermondeConj_twoPole {ε : ℝ} (hε0 : 0 < ε) :
    (vandermondeConj (twoPoleLam ε)).det = (ε : ℂ) ∧
      ‖(vandermondeConj (twoPoleLam ε)).det‖ = ε := by
  have hdet : (vandermondeConj (twoPoleLam ε)).det = (ε : ℂ) := by
    rw [vandermondeConj_def, Matrix.det_transpose, Matrix.det_fin_two]
    simp only [Matrix.vandermonde_apply, Function.comp_apply, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, twoPoleLam_zero, twoPoleLam_one, Complex.conj_ofReal]; push_cast; ring
  exact ⟨hdet, by rw [hdet, Complex.norm_real, Real.norm_of_nonneg hε0.le]⟩

/-- Action of `vandermondeConj (twoPoleLam ε)` on `![-1, 1]`. -/
theorem vandermondeConj_twoPole_mulVec (ε : ℝ) :
    vandermondeConj (twoPoleLam ε) *ᵥ ![-1, 1] = ![0, (ε : ℂ)] := by
  ext i; revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;> simp only [Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, vandermondeConj_apply, twoPoleLam_zero, twoPoleLam_one,
    Complex.conj_ofReal, Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> push_cast <;> ring

private lemma frobenius_norm_sq_fin2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ ^ 2 = ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp only [Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Fin.sum_univ_two]

/-- Explicit inverse and $\Omega(\varepsilon^{-1})$ Frobenius blowup of
`(vandermondeConj (twoPoleLam ε))⁻¹`. -/
theorem inv_vandermondeConj_twoPole {ε : ℝ} (hε0 : 0 < ε) :
    (vandermondeConj (twoPoleLam ε))⁻¹ *ᵥ ![0, 1] = ![-(ε : ℂ)⁻¹, (ε : ℂ)⁻¹] ∧
      Real.sqrt 2 / ε ≤ ‖(vandermondeConj (twoPoleLam ε))⁻¹‖ := by
  let Vinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ((1 - ε) / ε : ℝ) | 0, 1 => (-(1 / ε) : ℝ)
    | 1, 0 => (-(1 - 2 * ε) / ε : ℝ) | 1, 1 => (1 / ε : ℝ)
  have hinv : (vandermondeConj (twoPoleLam ε))⁻¹ = Vinv := Matrix.inv_eq_right_inv (by
    ext i j; revert i j; simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Vinv,
      vandermondeConj_apply, twoPoleLam_zero, twoPoleLam_one, Complex.conj_ofReal,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] <;>
      push_cast <;> field_simp [hε0.ne'] <;> ring)
  refine ⟨?_, (sq_le_sq₀ (div_nonneg (Real.sqrt_nonneg _) hε0.le) (norm_nonneg _)).mp ?_⟩
  · rw [hinv]; ext i; revert i; rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Vinv]
  · rw [hinv, frobenius_norm_sq_fin2]
    simp only [Vinv, Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs,
      one_div, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [div_nonneg (sq_nonneg (1 - ε)) (sq_nonneg ε),
      div_nonneg (sq_nonneg (-(1 - 2 * ε))) (sq_nonneg ε),
      show (2 : ℝ) / ε ^ 2 = 2 * ε⁻¹ ^ 2 by rw [inv_pow, div_eq_mul_inv]]

private lemma twoPole_tm_diag_zero {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    tmNormalizedTriangular (twoPoleLam ε) (twoPoleLam_mem_ball hε0 hε1) 0 0 = 1 := by
  rw [tmNormalizedTriangular_apply, TauCeti.takenakaMalmquistFin_zero,
    inner_self_eq_norm_sq_to_K, TauCeti.HardySpace.norm_normalize_reproducingKernel]; norm_num

private lemma twoPole_tm_diag_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    tmNormalizedTriangular (twoPoleLam ε) (twoPoleLam_mem_ball hε0 hε1) 1 1 =
      (((3 - 2 * ε)⁻¹ : ℝ) : ℂ) := by
  let lam := twoPoleLam ε; let hlam := twoPoleLam_mem_ball hε0 hε1
  have hsq_ne : (Real.sqrt (1 - ‖lam 1‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
      (mem_ball_zero_iff.mp (hlam 1)))).ne'
  rw [tmNormalizedTriangular_apply_eq_sqrt_mul, tmTriangular_diag, mul_left_comm,
    mul_inv_cancel₀ hsq_ne, mul_one, Complex.finiteBlaschkeProd_apply]
  change starRingEnd ℂ (∏ j : Fin 1, Complex.blaschkeFactor (lam ⟨j.1, by omega⟩) (lam 1)) = _
  rw [Fin.prod_univ_one, Complex.blaschkeFactor_def, map_div₀, map_sub, map_sub, map_one,
    map_mul, starRingEnd_self_apply]
  change (starRingEnd ℂ (lam 1) - starRingEnd ℂ (lam 0)) / (1 - lam 0 * starRingEnd ℂ (lam 1)) = _
  simp only [lam, twoPoleLam_zero, twoPoleLam_one, Complex.conj_ofReal]
  rw [show ((1 - ε : ℝ) : ℂ) - ((1 - 2 * ε : ℝ) : ℂ) = (ε : ℂ) by push_cast; ring,
    show (1 : ℂ) - ((1 - 2 * ε : ℝ) : ℂ) * ((1 - ε : ℝ) : ℂ) =
      (ε : ℂ) * ((3 - 2 * ε : ℝ) : ℂ) by push_cast; ring,
    div_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hε0.ne')]; push_cast; rfl

/-- Exact determinant and uniform `1 / 3 ≤ ‖T.det‖` lower bound on `twoPoleLam ε`. -/
theorem det_tmNormalizedTriangular_twoPole {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (tmNormalizedTriangular (twoPoleLam ε) (twoPoleLam_mem_ball hε0 hε1)).det =
        (((3 - 2 * ε)⁻¹ : ℝ) : ℂ) ∧
      1 / 3 ≤ ‖(tmNormalizedTriangular (twoPoleLam ε) (twoPoleLam_mem_ball hε0 hε1)).det‖ := by
  have hdet : (tmNormalizedTriangular (twoPoleLam ε) (twoPoleLam_mem_ball hε0 hε1)).det =
      (((3 - 2 * ε)⁻¹ : ℝ) : ℂ) := by
    rw [Matrix.det_of_isUpperTriangular
        (tmNormalizedTriangular_upperTriangular _ (twoPoleLam_mem_ball hε0 hε1)),
      Fin.prod_univ_two, twoPole_tm_diag_zero hε0 hε1, one_mul, twoPole_tm_diag_one hε0 hε1]
  have h3 : (0 : ℝ) < 3 - 2 * ε := by linarith
  refine ⟨hdet, ?_⟩
  rw [hdet, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h3.le), one_div]
  exact inv_anti₀ h3 (by linarith)

/-- Uniform inverse Frobenius and entrywise bounds on `(tmNormalizedTriangular (twoPoleLam ε) _)⁻¹`
for all `0 < ε < 1 / 2`. -/
theorem inv_tmNormalizedTriangular_twoPole {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let T := tmNormalizedTriangular (twoPoleLam ε) (twoPoleLam_mem_ball hε0 hε1)
    ‖T⁻¹‖ ≤ 3 * Real.sqrt 2 ∧ ∀ i j : Fin 2, ‖T⁻¹ i j‖ ≤ 3 := by
  intro T; have h3pos : 0 < 3 - 2 * ε := by linarith
  have h3le : 3 - 2 * ε ≤ 3 := by linarith
  have h00 : T 0 0 = 1 := twoPole_tm_diag_zero hε0 hε1
  have h10 : T 1 0 = 0 := tmNormalizedTriangular_upperTriangular _
    (twoPoleLam_mem_ball hε0 hε1) (show (0 : Fin 2) < 1 by decide)
  have h11 : T 1 1 = (((3 - 2 * ε)⁻¹ : ℝ) : ℂ) := twoPole_tm_diag_one hε0 hε1
  let Tinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -(T 0 1) * ((3 - 2 * ε : ℝ) : ℂ)
    | 1, 0 => 0 | 1, 1 => ((3 - 2 * ε : ℝ) : ℂ)
  have hinv : T⁻¹ = Tinv := Matrix.inv_eq_right_inv (by
    ext i j; revert i j; simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Tinv,
      Matrix.of_apply, h00, h10, h11, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    · ring
    · ring
    · ring
    · rw [zero_mul, zero_add]; exact_mod_cast inv_mul_cancel₀ h3pos.ne')
  have hcol : ‖T 0 1‖ ^ 2 + ‖T 1 1‖ ^ 2 = 1 := by
    simpa [T, Fin.sum_univ_two] using
      tmNormalizedTriangular_col_norm_sq (twoPoleLam ε) (twoPoleLam_mem_ball hε0 hε1) 1
  have h01_le : ‖T 0 1‖ ≤ 1 := by
    nlinarith [sq_nonneg ‖T 0 1‖, sq_nonneg ‖T 1 1‖, norm_nonneg (T 0 1)]
  have hfro_sq : ‖T⁻¹‖ ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
    rw [hinv, frobenius_norm_sq_fin2]
    simp only [Tinv, Matrix.of_apply, norm_one, norm_neg, norm_mul, norm_zero, Complex.norm_real,
      Real.norm_of_nonneg h3pos.le, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    rw [mul_pow, show ‖T 0 1‖ ^ 2 = 1 - ‖T 1 1‖ ^ 2 by linarith, h11, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr h3pos.le)]
    nlinarith [show (1 - (3 - 2 * ε)⁻¹ ^ 2) * (3 - 2 * ε) ^ 2 = (3 - 2 * ε) ^ 2 - 1 by
        field_simp [h3pos.ne'],
      show (3 * Real.sqrt 2) ^ 2 = 18 by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      mul_self_le_mul_self h3pos.le h3le]
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hfro_sq, fun i j ↦ ?_⟩
  rw [hinv]; revert i j; simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Tinv, Matrix.of_apply, norm_one, norm_neg,
    norm_mul, norm_zero, Complex.norm_real, Real.norm_of_nonneg h3pos.le]
  · norm_num
  · linarith [mul_le_mul h01_le h3le h3pos.le zero_le_one]
  · norm_num
  · exact h3le

/-- **Uniform pseudohyperbolic conditioning vs. Vandermonde collapse near $\mathbb{T}$.** For all
`0 < ε < 1 / 2` on `twoPoleLam ε = ![1 - 2 * ε, 1 - ε]`, `‖V.det‖ = ε` and `V⁻¹` blows up as
`Ω(ε⁻¹)`, while the normalized TM matrix satisfies `1 / 3 ≤ ‖T.det‖`, `‖T‖ ^ 2 = 2`,
`‖T⁻¹‖ ≤ 3 * Real.sqrt 2`, and `∀ i j, ‖T⁻¹ i j‖ ≤ 3`. -/
theorem twoPole_tm_vs_vandermonde {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let lam := twoPoleLam ε; let hlam := twoPoleLam_mem_ball hε0 hε1
    let V := vandermondeConj lam; let T := tmNormalizedTriangular lam hlam
    Function.Injective lam ∧ ‖V.det‖ = ε ∧ V *ᵥ ![-1, 1] = ![0, (ε : ℂ)] ∧
      V⁻¹ *ᵥ ![0, 1] = ![-(ε : ℂ)⁻¹, (ε : ℂ)⁻¹] ∧ Real.sqrt 2 / ε ≤ ‖V⁻¹‖ ∧
      1 / 3 ≤ ‖T.det‖ ∧ ‖T‖ ^ 2 = 2 ∧ ‖T⁻¹‖ ≤ 3 * Real.sqrt 2 ∧
      ∀ i j : Fin 2, ‖T⁻¹ i j‖ ≤ 3 := by
  have hinvV := inv_vandermondeConj_twoPole hε0
  have hdetT := det_tmNormalizedTriangular_twoPole hε0 hε1
  have hinvT := inv_tmNormalizedTriangular_twoPole hε0 hε1
  have hfroT := frobenius_norm_sq_tmNormalizedTriangular _ (twoPoleLam_mem_ball hε0 hε1)
  exact ⟨twoPoleLam_injective hε0, (det_vandermondeConj_twoPole hε0).2,
    vandermondeConj_twoPole_mulVec ε, hinvV.1, hinvV.2, hdetT.2, by simpa using hfroT,
    hinvT.1, hinvT.2⟩

/-- Euclidean ($\ell^2$) operator norm bound via the Frobenius norm:
`∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, ‖x j‖ ^ 2`. -/
theorem euclid_norm_mulVec_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (x : Fin n → ℂ) :
    ∑ i : Fin m, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j : Fin n, ‖x j‖ ^ 2 := by
  have hfro : ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp only [Real.rpow_two]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hfro, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : ‖(A *ᵥ x) i‖ ≤ ∑ j : Fin n, ‖A i j‖ * ‖x j‖ := by
    rw [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
  exact ((sq_le_sq₀ (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hrow).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖))

/-- **Spectral ($\ell^2$) operator-norm conditioning comparison (Table `tab:conds`).**
For all `0 < ε < 1 / 2` on `twoPoleLam ε = ![1 - 2 * ε, 1 - ε]`, `V = vandermondeConj lam`
satisfies `‖V‖_2 ≥ √2` (witnessed on `![1, 1]`, with exact `![1, 0]` energy `1 + (1 - 2 * ε) ^ 2`)
and `‖V⁻¹‖_2 ≥ √2 / ε` (witnessed on `![0, 1]`), so `κ₂(V) ≥ 2 / ε` diverges as `ε → 0⁺`,
whereas `T = tmNormalizedTriangular lam hlam` satisfies `‖T‖_2 ≤ √2` and `‖T⁻¹‖_2 ≤ 3 * √2`,
yielding uniform spectral condition number `κ₂(T) ≤ 6`. -/
theorem twoPole_tm_vs_vandermonde_spectral {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let lam := twoPoleLam ε; let hlam := twoPoleLam_mem_ball hε0 hε1
    let V := vandermondeConj lam; let T := tmNormalizedTriangular lam hlam
    ∑ i : Fin 2, ‖(V *ᵥ ![1, 0]) i‖ ^ 2 = 1 + (1 - 2 * ε) ^ 2 ∧
      2 * ∑ j : Fin 2, ‖(![1, 1] : Fin 2 → ℂ) j‖ ^ 2 ≤ ∑ i : Fin 2, ‖(V *ᵥ ![1, 1]) i‖ ^ 2 ∧
      ∑ i : Fin 2, ‖(V⁻¹ *ᵥ ![0, 1]) i‖ ^ 2 = 2 / ε ^ 2 ∧
      (∀ x : Fin 2 → ℂ, ∑ i : Fin 2, ‖(T *ᵥ x) i‖ ^ 2 ≤ 2 * ∑ j : Fin 2, ‖x j‖ ^ 2) ∧
      ∀ y : Fin 2 → ℂ, ∑ i : Fin 2, ‖(T⁻¹ *ᵥ y) i‖ ^ 2 ≤ 18 * ∑ j : Fin 2, ‖y j‖ ^ 2 := by
  intro lam hlam V T
  have hinvV := (inv_vandermondeConj_twoPole hε0).1
  have hfroT : ‖T‖ ^ 2 = 2 := by
    simpa [T] using frobenius_norm_sq_tmNormalizedTriangular lam hlam
  have hinvT := (inv_tmNormalizedTriangular_twoPole hε0 hε1).1
  have hinvT_sq : ‖T⁻¹‖ ^ 2 ≤ 18 := by
    have hsq := sq_le_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 2) |>.mpr hinvT
    linarith [show (3 * Real.sqrt 2) ^ 2 = 18 by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  refine ⟨?_, ?_, ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, V, lam, vandermondeConj_apply,
      twoPoleLam_zero, twoPoleLam_one, Complex.conj_ofReal, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero, norm_one, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have hlhs : ∑ j : Fin 2, ‖(![1, 1] : Fin 2 → ℂ) j‖ ^ 2 = 2 := by
      simp [Fin.sum_univ_two]; norm_num
    have hrhs : ∑ i : Fin 2, ‖(V *ᵥ ![1, 1]) i‖ ^ 2 = 4 + (2 - 3 * ε) ^ 2 := by
      have h0 : (V *ᵥ ![1, 1]) 0 = (2 : ℂ) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, V, lam]
        norm_num
      have h1 : (V *ᵥ ![1, 1]) 1 = ((2 - 3 * ε : ℝ) : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, V, lam, vandermondeConj_apply,
          twoPoleLam_zero, twoPoleLam_one, Complex.conj_ofReal, Fin.val_one, pow_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        push_cast; ring
      simp only [Fin.sum_univ_two, h0, h1, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hlhs, hrhs]; nlinarith [sq_nonneg (2 - 3 * ε)]
  · simp only [V, lam, hinvV, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε0.le, inv_pow, div_eq_mul_inv]
    ring
  · exact (euclid_norm_mulVec_le_frobenius T x).trans (by rw [hfroT])
  · exact (euclid_norm_mulVec_le_frobenius T⁻¹ y).trans
      (mul_le_mul_of_nonneg_right hinvT_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end TwoPoleConditioning

end Papers.arxiv_2510_03510
