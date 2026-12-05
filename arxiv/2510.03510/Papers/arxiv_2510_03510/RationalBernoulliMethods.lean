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

public import Papers.arxiv_2510_03510.AllPassConditioning
public import Papers.arxiv_2510_03510.GeneralizedBernoulli
public import Papers.arxiv_2510_03510.RationalProny

/-!
# Rational Prony and Bernoulli Methods

Formalizes Section 4 ("Rational Prony and Bernoulli methods") of Dózsa,
Voigt, Szabó, Bokor, and Kovács, *Generalized rational Prony and Bernoulli methods*
(`arXiv:2510.03510`), uniting the generalized operator-based Prony (GOP) framework
(`GeneralizedProny`) with Hardy-space rational models (`RationalProny`), Takenaka–Malmquist
triangular systems (`AllPassConditioning`), and generalized Bernoulli schemes
(`GeneralizedBernoulli`).

## Main declarations

- **Weighted $\mathcal{Z}$-transform**:
  `Papers.arxiv_2510_03510.weightedZTransform`,
  `Papers.arxiv_2510_03510.weightedZTransform_def`,
  `Papers.arxiv_2510_03510.weightedZTransform_eq_zTransform_scale`,
  `Papers.arxiv_2510_03510.weightedZTransform_one`,
  `Papers.arxiv_2510_03510.weightedZTransform_eq_zTransform_div`,
  `Papers.arxiv_2510_03510.star_div_mem_ball_of_norm_lt`,
  `Papers.arxiv_2510_03510.star_div_ofReal_mem_ball`,
  `Papers.arxiv_2510_03510.div_ofReal_mem_ball_of_norm_lt`,
  `Papers.arxiv_2510_03510.summable_weightedZTransform_exp`,
  `Papers.arxiv_2510_03510.weightedZTransform_exp_eq_sum`,
  `Papers.arxiv_2510_03510.weightedZTransform_exp_eq_diskFunction`.
- **Linear reduction & canonical construction**:
  `Papers.arxiv_2510_03510.exists_scale_bound`, `Papers.arxiv_2510_03510.diskShrink`,
  `Papers.arxiv_2510_03510.diskShrink_coe`,
  `Papers.arxiv_2510_03510.diskShrink_injective`,
  `Papers.arxiv_2510_03510.ratpron_exists_linearMap_scale`,
  `Papers.arxiv_2510_03510.ratpron_exists_linearMap_global_disk`,
  `Papers.arxiv_2510_03510.ratpronOpCanonical`,
  `Papers.arxiv_2510_03510.ratpronOpCanonical_def`,
  `Papers.arxiv_2510_03510.ratpronOpCanonical_atom`,
  `Papers.arxiv_2510_03510.ratpronOpCanonical_sum`,
  `Papers.arxiv_2510_03510.ratpronOpCanonical_mem_modelSpace`,
  `Papers.arxiv_2510_03510.weightedZTransform_canonicalEvalScheme_eq`,
  `Papers.arxiv_2510_03510.diskFunction_ratpronOpCanonical`,
  `Papers.arxiv_2510_03510.ratpronOpCanonical_injective_and_pole_injective`,
  `Papers.arxiv_2510_03510.ratpron_canonical_exists`,
  `Papers.arxiv_2510_03510.ratpron_canonical_residue_depends_on_atom`.
- **Exponential dual evaluation schemes**:
  `Papers.arxiv_2510_03510.expDual_atom_iff_sum`,
  `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_of_expDual_atom`,
  `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_of_expDual`,
  `Papers.arxiv_2510_03510.ratpronOpExpDual`, `Papers.arxiv_2510_03510.ratpronOpExpDual_def`,
  `Papers.arxiv_2510_03510.ratpronOpExpDual_atom`,
  `Papers.arxiv_2510_03510.ratpronOpExpDual_sum`,
  `Papers.arxiv_2510_03510.ratpronOpExpDual_mem_modelSpace`,
  `Papers.arxiv_2510_03510.ratpronOpExpDualOfScheme`,
  `Papers.arxiv_2510_03510.ratpronOpExpDualOfScheme_def`,
  `Papers.arxiv_2510_03510.weightedZTransform_expDual_eq`,
  `Papers.arxiv_2510_03510.diskFunction_ratpronOpExpDual`,
  `Papers.arxiv_2510_03510.ratpronOpExpDual_injective`.
- **Triangular linear parameter recovery**:
  `Papers.arxiv_2510_03510.rationalTransfer_eq_sum_tmBasis`,
  `Papers.arxiv_2510_03510.tmTriangular_system_eq`,
  `Papers.arxiv_2510_03510.tmTriangular_det_ne_zero_iff`,
  `Papers.arxiv_2510_03510.existsUnique_linearParams_of_tmTriangular`,
  `Papers.arxiv_2510_03510.existsUnique_linearParams_of_mem_modelSpace`,
  `Papers.arxiv_2510_03510.existsUnique_tmTriangular_of_mem_modelSpace`,
  `Papers.arxiv_2510_03510.tmTriangular_solve_eq_coeffs`.
- **Prony identification with Bernoulli schemes & witness**:
  `Papers.arxiv_2510_03510.pronbern_gbern_rate`,
  `Papers.arxiv_2510_03510.pronbern_recover_phi_param`,
  `Papers.arxiv_2510_03510.pronbern_recover_phi_param_of_two_le`,
  `Papers.arxiv_2510_03510.pronbern_unique_nonlinear_param`,
  `Papers.arxiv_2510_03510.pronbern_and_tmTriangular_full_recovery`,
  `Papers.arxiv_2510_03510.sec4_classical_prony_witness`.

## Source correspondence

- `arxiv_version.tex` (`arXiv:2510.03510`, Section 4,
  lines 495–715):
  - `\label{eq:zw}` (line 500): `Papers.arxiv_2510_03510.weightedZTransform`,
    `Papers.arxiv_2510_03510.weightedZTransform_eq_zTransform_scale`,
    `Papers.arxiv_2510_03510.summable_weightedZTransform_exp`,
    `Papers.arxiv_2510_03510.weightedZTransform_exp_eq_sum`,
    `Papers.arxiv_2510_03510.weightedZTransform_exp_eq_diskFunction`.
  - `\label{thm:ratpron}`, `\label{eq:h2form}` (lines 504–569):
    `Papers.arxiv_2510_03510.exists_scale_bound`,
    `Papers.arxiv_2510_03510.ratpron_exists_linearMap_scale`,
    `Papers.arxiv_2510_03510.ratpron_exists_linearMap_global_disk`,
    `Papers.arxiv_2510_03510.ratpronOpCanonical`,
    `Papers.arxiv_2510_03510.weightedZTransform_canonicalEvalScheme_eq`,
    `Papers.arxiv_2510_03510.diskFunction_ratpronOpCanonical`,
    `Papers.arxiv_2510_03510.ratpron_canonical_exists`,
    `Papers.arxiv_2510_03510.ratpron_canonical_residue_depends_on_atom`.
  - `\label{thm:samp}` (lines 577–617):
    `Papers.arxiv_2510_03510.isAdmissibleEvalScheme_of_expDual`,
    `Papers.arxiv_2510_03510.ratpronOpExpDual`,
    `Papers.arxiv_2510_03510.weightedZTransform_expDual_eq`,
    `Papers.arxiv_2510_03510.diskFunction_ratpronOpExpDual`.
  - `\label{thm:lin}`, `\label{eq:lintrig}` (lines 625–674):
    `Papers.arxiv_2510_03510.rationalTransfer_eq_sum_tmBasis`,
    `Papers.arxiv_2510_03510.tmTriangular_system_eq`,
    `Papers.arxiv_2510_03510.tmTriangular_det_ne_zero_iff`,
    `Papers.arxiv_2510_03510.existsUnique_linearParams_of_tmTriangular`,
    `Papers.arxiv_2510_03510.existsUnique_linearParams_of_mem_modelSpace`,
    `Papers.arxiv_2510_03510.existsUnique_tmTriangular_of_mem_modelSpace`,
    `Papers.arxiv_2510_03510.tmTriangular_solve_eq_coeffs`.
  - `\label{thm:pronbern}` (lines 684–715): `Papers.arxiv_2510_03510.pronbern_gbern_rate`,
    `Papers.arxiv_2510_03510.pronbern_recover_phi_param`,
    `Papers.arxiv_2510_03510.pronbern_unique_nonlinear_param`,
    `Papers.arxiv_2510_03510.pronbern_and_tmTriangular_full_recovery`,
    `Papers.arxiv_2510_03510.sec4_classical_prony_witness`.

## Formalization Notes

- In `arXiv:2510.03510` (`\label{thm:ratpron}`, Part (a)), the proof constructs
  `\varrho(\lambda) = \lambda / C_\Lambda`, which maps into `\mathbb{D}` on `\Lambda`
  (`ratpron_exists_linearMap_scale`) rather than globally on `\mathbb{C} \to \mathbb{D}`;
  using `z ↦ z / (1 + ‖z‖)` provides a globally injective map `ℂ → Metric.ball (0 : ℂ) 1`
  (`diskShrink`, `ratpron_exists_linearMap_global_disk`).
- In `arXiv:2510.03510` (`\label{thm:ratpron}`, Part (b)), the proof sets
  `\mu(c_k) := c_k \mathfrak{F}(v_{\lambda_k})`, which genuinely depends on the atom index `k`
  when `\mathfrak{F}(v_{\lambda_j}) ≠ \mathfrak{F}(v_{\lambda_k})`
  (`ratpron_canonical_residue_depends_on_atom`) and requires `\mathfrak{F}(v_{\lambda_k}) ≠ 0`
  for injectivity (`ratpronOpCanonical_injective_and_pole_injective`).
- In `arXiv:2510.03510` (`\label{thm:samp}`, proof display lines 597–615), `E_{\mathcal{F}}`
  is written with `c_k \varphi(\lambda_k)^m` and `\mathrm{diag}(c_1, \dots, c_M)` instead of
  `\mathcal{F}_m(v_{\lambda_k}) = \varphi(\lambda_k)^m` (`c_k = 1`); the admissibility
  statement (`isAdmissibleEvalScheme_of_expDual`) holds cleanly.
- In `arXiv:2510.03510` (`\label{eq:lintrig}` and `\label{thm:pronbern}`), matching
  Mathlib's `⟪·, ·⟫_ℂ` (`ℂ`-linear in the second slot) places `H` (or `G`) in the second slot,
  and the TM-Fourier convergence rate in `\label{thm:pronbern}` is
  `Papers.arxiv_2510_03510.bernRate` from Section 3 (`pronbern_gbern_rate`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_03510

open ComplexConjugate Filter Metric Set Topology
open scoped InnerProductSpace Matrix

/-! ### 1. Weighted $\mathcal{Z}$-transform (`eq:zw`) -/

section WeightedZTransform

/-- Weighted unilateral $\mathcal{Z}$-transform `𝒵_w[x](z) = ∑' n, x n * (z / w) ^ n`. -/
def weightedZTransform (w : ℂ) (x : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, x n * (z / w) ^ n

/-- Definitional unfolding of `Papers.arxiv_2510_03510.weightedZTransform`. -/
theorem weightedZTransform_def (w : ℂ) (x : ℕ → ℂ) (z : ℂ) :
    weightedZTransform w x z = ∑' n : ℕ, x n * (z / w) ^ n := rfl

/-- Scaling relation connecting `Papers.arxiv_2510_03510.weightedZTransform` to
`Papers.arxiv_2510_03510.zTransform`:
`weightedZTransform w x z = zTransform x (z / w)`. -/
theorem weightedZTransform_eq_zTransform_scale (w : ℂ) (x : ℕ → ℂ) (z : ℂ) :
    weightedZTransform w x z = zTransform x (z / w) := by
  rw [weightedZTransform_def, zTransform_def, Complex.wienerSeries_def]

/-- At unit weight `w = 1`, `Papers.arxiv_2510_03510.weightedZTransform` reduces to
`Papers.arxiv_2510_03510.zTransform`. -/
@[simp]
theorem weightedZTransform_one (x : ℕ → ℂ) (z : ℂ) :
    weightedZTransform 1 x z = zTransform x z := by
  rw [weightedZTransform_eq_zTransform_scale, div_one]

/-- Sequence-rescaling form of `Papers.arxiv_2510_03510.weightedZTransform`:
`weightedZTransform w x z = zTransform (fun n ↦ x n / w ^ n) z`. -/
theorem weightedZTransform_eq_zTransform_div (w : ℂ) (x : ℕ → ℂ) (z : ℂ) :
    weightedZTransform w x z = zTransform (fun n ↦ x n / w ^ n) z := by
  rw [weightedZTransform_def, zTransform_def, Complex.wienerSeries_def]
  refine tsum_congr fun n ↦ ?_
  rw [div_pow, mul_div_assoc', mul_div_right_comm]

/-- If `‖r‖ < ‖w‖`, then `starRingEnd ℂ (r / w)` lies in `Metric.ball (0 : ℂ) 1`. -/
theorem star_div_mem_ball_of_norm_lt {r w : ℂ} (hr : ‖r‖ < ‖w‖) :
    starRingEnd ℂ (r / w) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_conj, norm_div]
  exact (div_lt_one (lt_of_le_of_lt (norm_nonneg r) hr)).mpr hr

/-- Real-denominator specialization of `Papers.arxiv_2510_03510.star_div_mem_ball_of_norm_lt`:
if `‖r‖ < w` (`w : ℝ`), then `starRingEnd ℂ (r / (w : ℂ)) ∈ Metric.ball (0 : ℂ) 1`. -/
theorem star_div_ofReal_mem_ball {r : ℂ} {w : ℝ} (hr : ‖r‖ < w) :
    starRingEnd ℂ (r / (w : ℂ)) ∈ Metric.ball (0 : ℂ) 1 :=
  star_div_mem_ball_of_norm_lt (by
    rw [Complex.norm_real, Real.norm_of_nonneg (lt_of_le_of_lt (norm_nonneg r) hr).le]
    exact hr)

/-- If `‖z‖ < C` (`C : ℝ`), then `z / (C : ℂ)` lies in `Metric.ball (0 : ℂ) 1`. -/
theorem div_ofReal_mem_ball_of_norm_lt {z : ℂ} {C : ℝ} (hz : ‖z‖ < C) :
    z / (C : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  have hC : 0 < C := lt_of_le_of_lt (norm_nonneg z) hz
  rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hC.le]
  exact (div_lt_one hC).mpr hz

private lemma hasSum_weightedZTransform_exp {M : ℕ} (a r : Fin M → ℂ) {w : ℂ}
    (hr : ∀ k : Fin M, ‖r k‖ < ‖w‖) {x : ℕ → ℂ}
    (hx : ∀ n : ℕ, x n = ∑ k : Fin M, a k * (r k) ^ n) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ x n * (z / w) ^ n) (∑ k : Fin M, a k / (1 - (r k / w) * z)) := by
  have hz1 : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hterm : ∀ k : Fin M, HasSum (fun n : ℕ ↦ a k * ((r k / w) * z) ^ n)
      (a k / (1 - (r k / w) * z)) := fun k ↦ by
    have hwpos : 0 < ‖w‖ := lt_of_le_of_lt (norm_nonneg (r k)) (hr k)
    have hlt : ‖(r k / w) * z‖ < 1 := by
      rw [norm_mul, norm_div]
      exact (mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hwpos.le) hz1).trans_lt
        ((div_lt_one hwpos).mpr (hr k))
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one hlt).mul_left (a k)
  refine (hasSum_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).congr_fun fun n ↦ ?_
  rw [hx n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, ← mul_pow, show r k * (z / w) = (r k / w) * z by ring]

/-- For an exponential sum `x n = ∑ k, a k * (r k) ^ n` with `∀ k, ‖r k‖ < ‖w‖`, the
weighted $\mathcal{Z}$-transform series is summable everywhere on `Metric.closedBall (0 : ℂ) 1`. -/
theorem summable_weightedZTransform_exp {M : ℕ} (a r : Fin M → ℂ) {w : ℂ}
    (hr : ∀ k : Fin M, ‖r k‖ < ‖w‖) {x : ℕ → ℂ}
    (hx : ∀ n : ℕ, x n = ∑ k : Fin M, a k * (r k) ^ n) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    Summable fun n : ℕ ↦ x n * (z / w) ^ n :=
  (hasSum_weightedZTransform_exp a r hr hx hz).summable

/-- Closed-form rational partial-fraction evaluation of
`Papers.arxiv_2510_03510.weightedZTransform` on
`Metric.closedBall (0 : ℂ) 1` for exponential sums with `∀ k, ‖r k‖ < ‖w‖`. -/
theorem weightedZTransform_exp_eq_sum {M : ℕ} (a r : Fin M → ℂ) {w : ℂ}
    (hr : ∀ k : Fin M, ‖r k‖ < ‖w‖) {x : ℕ → ℂ}
    (hx : ∀ n : ℕ, x n = ∑ k : Fin M, a k * (r k) ^ n) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    weightedZTransform w x z = ∑ k : Fin M, a k / (1 - (r k / w) * z) := by
  rw [weightedZTransform_def]
  exact (hasSum_weightedZTransform_exp a r hr hx hz).tsum_eq

/-- Identification of `Papers.arxiv_2510_03510.weightedZTransform` on
`Metric.closedBall (0 : ℂ) 1` with the disk function of a finite linear combination of Szegő
reproducing kernels. -/
theorem weightedZTransform_exp_eq_diskFunction {M : ℕ} (a r : Fin M → ℂ) {w : ℂ}
    (hr : ∀ k : Fin M, ‖r k‖ < ‖w‖) {x : ℕ → ℂ}
    (hx : ∀ n : ℕ, x n = ∑ k : Fin M, a k * (r k) ^ n) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    weightedZTransform w x z =
      (∑ k : Fin M, a k • TauCeti.HardySpace.reproducingKernel
        ⟨starRingEnd ℂ (r k / w), star_div_mem_ball_of_norm_lt (hr k)⟩).diskFunction z := by
  let lam : Fin M → ℂ := fun k ↦ starRingEnd ℂ (r k / w)
  have hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ star_div_mem_ball_of_norm_lt (hr k)
  rw [← rationalTransfer_eq_sum_reproducingKernel a lam hlam,
    diskFunction_rationalTransfer a lam hlam hz,
    weightedZTransform_exp_eq_sum a r hr hx hz]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [lam, starRingEnd_self_apply]

end WeightedZTransform

/-! ### 2. Linear Reduction and Canonical Construction (`thm:ratpron`) -/

section RatPronTheorem

/-- Every finite complex family `Λ : Fin M → ℂ` admits a strictly positive strict norm bound
`C > 0`. -/
theorem exists_scale_bound {M : ℕ} (Λ : Fin M → ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Fin M, ‖Λ k‖ < C := by
  refine ⟨1 + ∑ k : Fin M, ‖Λ k‖, by positivity, fun k ↦ ?_⟩
  have hle : ‖Λ k‖ ≤ ∑ j : Fin M, ‖Λ j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (Λ j)) (Finset.mem_univ k)
  linarith

/-- Globally injective radial contraction `z ↦ z / (1 + ‖z‖)` mapping `ℂ` into
`Metric.ball (0 : ℂ) 1`. -/
def diskShrink (z : ℂ) : Metric.ball (0 : ℂ) 1 :=
  ⟨z / (1 + (‖z‖ : ℂ)), by
    have hnorm : ‖(1 : ℂ) + (‖z‖ : ℂ)‖ = 1 + ‖z‖ := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [Metric.mem_ball, dist_zero_right, norm_div, hnorm]
    exact (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Definitional coercion formula for `Papers.arxiv_2510_03510.diskShrink`. -/
@[simp]
theorem diskShrink_coe (z : ℂ) : (diskShrink z : ℂ) = z / (1 + (‖z‖ : ℂ)) := rfl

/-- `Papers.arxiv_2510_03510.diskShrink : ℂ → Metric.ball (0 : ℂ) 1` is globally injective. -/
theorem diskShrink_injective : Function.Injective diskShrink := by
  intro z₁ z₂ h
  have hval : z₁ / (1 + (‖z₁‖ : ℂ)) = z₂ / (1 + (‖z₂‖ : ℂ)) := congrArg Subtype.val h
  have h1 : 0 < 1 + ‖z₁‖ := by positivity
  have h2 : 0 < 1 + ‖z₂‖ := by positivity
  have hnorm_eq : ‖z₁‖ / (1 + ‖z₁‖) = ‖z₂‖ / (1 + ‖z₂‖) := by
    have hn := congrArg norm hval
    rwa [norm_div, norm_div,
      show ‖(1 : ℂ) + (‖z₁‖ : ℂ)‖ = 1 + ‖z₁‖ from by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg h1.le],
      show ‖(1 : ℂ) + (‖z₂‖ : ℂ)‖ = 1 + ‖z₂‖ from by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg h2.le]] at hn
  have hcross := (div_eq_div_iff h1.ne' h2.ne').mp hnorm_eq
  have hnr : ‖z₁‖ = ‖z₂‖ := by linarith
  have hden : (1 + (‖z₂‖ : ℂ)) ≠ 0 := by exact_mod_cast h2.ne'
  rw [hnr] at hval
  exact (div_left_inj₀ hden).mp hval

private lemma injective_constr_reproducingKernel {V : Type*} [AddCommGroup V] [Module ℂ V]
    {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v)
    {lam : Fin M → ℂ} (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1)
    (hlam_inj : Function.Injective lam) {w : Fin M → ℂ} (hw : ∀ k : Fin M, w k ≠ 0) :
    Function.Injective
      ((signalBasis hv).constr ℂ
        fun k ↦ w k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨c, rfl⟩ := eq_sum_smul_atom_of_mem f
  have hmap : ((signalBasis hv).constr ℂ
      (fun k ↦ w k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩))
      (∑ k : Fin M, c k • atom v k) =
      ∑ k : Fin M, (c k * w k) • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩ := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, ← signalBasis_apply hv k, Module.Basis.constr_basis, smul_smul]
  rw [hmap] at hf
  have hlin := Fintype.linearIndependent_iff.mp
    (TauCeti.linearIndependent_reproducingKernel hlam hlam_inj) (fun k ↦ c k * w k) hf
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [(mul_eq_zero.mp (hlin k)).resolve_right (hw k), zero_smul]

/-- Scaled Hardy-space linear reduction: for any `0 < C` with `∀ k, ‖Λ k‖ < C`, there exists an
injective `ℂ`-linear map `𝒢 : signalSpace v →ₗ[ℂ] HardySpace` sending `∑ k, c k • atom v k` to
`∑ k, c k • reproducingKernel ⟨Λ k / C, _⟩`, with `μ = id` and `ϱ z = z / C`. -/
theorem ratpron_exists_linearMap_scale {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} (hv : LinearIndependent ℂ v) {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ)
    {C : ℝ} (hC : 0 < C) (hbound : ∀ k : Fin M, ‖Λ k‖ < C) :
    ∃ 𝒢 : signalSpace v →ₗ[ℂ] TauCeti.HardySpace,
      Function.Injective 𝒢 ∧
      Function.Injective (fun z : ℂ ↦ z / (C : ℂ)) ∧
      ∀ c : Fin M → ℂ, 𝒢 (∑ k : Fin M, c k • atom v k) =
        ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel
          ⟨Λ k / (C : ℂ), div_ofReal_mem_ball_of_norm_lt (hbound k)⟩ := by
  let lam : Fin M → ℂ := fun k ↦ Λ k / (C : ℂ)
  have hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ div_ofReal_mem_ball_of_norm_lt (hbound k)
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hϱ_inj : Function.Injective (fun z : ℂ ↦ z / (C : ℂ)) :=
    fun z₁ z₂ h ↦ (div_left_inj₀ hC_ne).mp h
  have hlam_inj : Function.Injective lam := fun i j h ↦ hΛ (hϱ_inj h)
  let 𝒢 : signalSpace v →ₗ[ℂ] TauCeti.HardySpace :=
    (signalBasis hv).constr ℂ fun k ↦ (1 : ℂ) • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩
  have h𝒢_inj : Function.Injective 𝒢 :=
    injective_constr_reproducingKernel hv hlam hlam_inj fun _ ↦ one_ne_zero
  refine ⟨𝒢, h𝒢_inj, hϱ_inj, fun c ↦ ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [𝒢]
  rw [map_smul, ← signalBasis_apply hv k, Module.Basis.constr_basis, one_smul]

/-- Global disk linear reduction: there exist an injective `ℂ`-linear map
`𝒢 : signalSpace v →ₗ[ℂ] TauCeti.HardySpace`, an injective function `μ : ℂ → ℂ`, and an injective
function `ϱ : ℂ → Metric.ball (0 : ℂ) 1` such that
`𝒢 (∑ k, c k • atom v k) = ∑ k, μ (c k) • reproducingKernel (ϱ (Λ k))`. -/
theorem ratpron_exists_linearMap_global_disk {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} (hv : LinearIndependent ℂ v) {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) :
    ∃ (𝒢 : signalSpace v →ₗ[ℂ] TauCeti.HardySpace) (μ : ℂ → ℂ) (ϱ : ℂ → Metric.ball (0 : ℂ) 1),
      Function.Injective 𝒢 ∧ Function.Injective μ ∧ Function.Injective ϱ ∧
      ∀ c : Fin M → ℂ, 𝒢 (∑ k : Fin M, c k • atom v k) =
        ∑ k : Fin M, μ (c k) • TauCeti.HardySpace.reproducingKernel (ϱ (Λ k)) := by
  let lam : Fin M → ℂ := fun k ↦ (diskShrink (Λ k) : ℂ)
  have hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ (diskShrink (Λ k)).2
  have hlam_inj : Function.Injective lam :=
    fun i j h ↦ hΛ (diskShrink_injective (Subtype.ext h))
  let 𝒢 : signalSpace v →ₗ[ℂ] TauCeti.HardySpace :=
    (signalBasis hv).constr ℂ fun k ↦ (1 : ℂ) • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩
  have h𝒢_inj : Function.Injective 𝒢 :=
    injective_constr_reproducingKernel hv hlam hlam_inj fun _ ↦ one_ne_zero
  refine ⟨𝒢, id, diskShrink, h𝒢_inj, Function.injective_id, diskShrink_injective, fun c ↦ ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [𝒢, id]
  rw [map_smul, ← signalBasis_apply hv k, Module.Basis.constr_basis, one_smul]

/-- Explicit `ℂ`-linear Hardy-space reduction `ratpronOpCanonical` associated to a canonical
evaluation functional `𝔉 : signalSpace v →ₗ[ℂ] ℂ` and scaling `w : ℝ` with
`∀ k, ‖φ (Λ k)‖ < w`. -/
def ratpronOpCanonical {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ} {v : Fin M → V}
    (hv : LinearIndependent ℂ v) (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (𝔉 : signalSpace v →ₗ[ℂ] ℂ)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) :
    signalSpace v →ₗ[ℂ] TauCeti.HardySpace :=
  (signalBasis hv).constr ℂ fun k ↦
    𝔉 (atom v k) • TauCeti.HardySpace.reproducingKernel
      ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), star_div_ofReal_mem_ball (hbound k)⟩

/-- Definitional unfolding of `Papers.arxiv_2510_03510.ratpronOpCanonical`. -/
theorem ratpronOpCanonical_def {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ} {v : Fin M → V}
    (hv : LinearIndependent ℂ v) (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (𝔉 : signalSpace v →ₗ[ℂ] ℂ)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) :
    ratpronOpCanonical hv Λ φ 𝔉 w hbound =
      (signalBasis hv).constr ℂ fun k ↦
        𝔉 (atom v k) • TauCeti.HardySpace.reproducingKernel
          ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), star_div_ofReal_mem_ball (hbound k)⟩ := rfl

@[simp]
theorem ratpronOpCanonical_atom {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ} {v : Fin M → V}
    (hv : LinearIndependent ℂ v) (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (𝔉 : signalSpace v →ₗ[ℂ] ℂ)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) (k : Fin M) :
    ratpronOpCanonical hv Λ φ 𝔉 w hbound (atom v k) =
      𝔉 (atom v k) • TauCeti.HardySpace.reproducingKernel
        ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), star_div_ofReal_mem_ball (hbound k)⟩ := by
  conv_lhs => rw [ratpronOpCanonical_def, ← signalBasis_apply hv k, Module.Basis.constr_basis]

/-- Action of `Papers.arxiv_2510_03510.ratpronOpCanonical` on any linear combination of Prony
atoms. -/
theorem ratpronOpCanonical_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ} {v : Fin M → V}
    (hv : LinearIndependent ℂ v) (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (𝔉 : signalSpace v →ₗ[ℂ] ℂ)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) (c : Fin M → ℂ) :
    ratpronOpCanonical hv Λ φ 𝔉 w hbound (∑ k : Fin M, c k • atom v k) =
      ∑ k : Fin M, (c k * 𝔉 (atom v k)) • TauCeti.HardySpace.reproducingKernel
        ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), star_div_ofReal_mem_ball (hbound k)⟩ := by
  simp only [map_sum, map_smul, ratpronOpCanonical_atom, smul_smul]

/-- The image of `Papers.arxiv_2510_03510.ratpronOpCanonical` lies inside the finite-Blaschke
model space generated
by the mirror-image poles `k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))`. -/
theorem ratpronOpCanonical_mem_modelSpace {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} (hv : LinearIndependent ℂ v) (Λ : Fin M → ℂ) (φ : ℂ → ℂ)
    (𝔉 : signalSpace v →ₗ[ℂ] ℂ) (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w)
    (f : signalSpace v) :
    ratpronOpCanonical hv Λ φ 𝔉 w hbound f ∈
      TauCeti.modelSpace (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ)))
        (fun k ↦ star_div_ofReal_mem_ball (hbound k)) := by
  obtain ⟨c, rfl⟩ := eq_sum_smul_atom_of_mem f
  rw [ratpronOpCanonical_sum]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
    (TauCeti.reproducingKernel_mem_modelSpace
      (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) _ k)

/-- Summability and partial-fraction identity for the weighted $\mathcal{Z}$-transform of a
canonical evaluation scheme on `Metric.closedBall (0 : ℂ) 1`. -/
theorem weightedZTransform_canonicalEvalScheme_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ} {Ψ : signalSpace v →ₗ[ℂ] signalSpace v}
    (hΨ : IsIterationOp Λ φ Ψ) (𝔉 : signalSpace v →ₗ[ℂ] ℂ) (w : ℝ)
    (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) {f : signalSpace v} {c : Fin M → ℂ}
    (hf : f = ∑ k : Fin M, c k • atom v k) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    Summable (fun m : ℕ ↦ canonicalEvalScheme 𝔉 Ψ m f * (z / (w : ℂ)) ^ m) ∧
      weightedZTransform (w : ℂ) (fun m : ℕ ↦ canonicalEvalScheme 𝔉 Ψ m f) z =
        ∑ k : Fin M, (c k * 𝔉 (atom v k)) / (1 - (φ (Λ k) / (w : ℂ)) * z) := by
  have hx : ∀ m : ℕ, canonicalEvalScheme 𝔉 Ψ m f =
      ∑ k : Fin M, (c k * 𝔉 (atom v k)) * (φ (Λ k)) ^ m := fun m ↦ by
    rw [canonicalEvalScheme_apply, hf, iterOp_pow_sum_atom hΨ, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    ring
  have hr : ∀ k : Fin M, ‖φ (Λ k)‖ < ‖(w : ℂ)‖ := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (lt_of_le_of_lt (norm_nonneg _) (hbound k)).le]
    exact hbound k
  exact ⟨summable_weightedZTransform_exp (fun k ↦ c k * 𝔉 (atom v k)) (φ ∘ Λ) hr hx hz,
    weightedZTransform_exp_eq_sum (fun k ↦ c k * 𝔉 (atom v k)) (φ ∘ Λ) hr hx hz⟩

/-- On `Metric.closedBall (0 : ℂ) 1`, the disk function of
`Papers.arxiv_2510_03510.ratpronOpCanonical` equals the weighted $\mathcal{Z}$-transform of
`canonicalEvalScheme 𝔉 Ψ · f`. -/
theorem diskFunction_ratpronOpCanonical {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} (hv : LinearIndependent ℂ v) {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΨ : IsIterationOp Λ φ Ψ)
    (𝔉 : signalSpace v →ₗ[ℂ] ℂ) (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w)
    (f : signalSpace v) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (ratpronOpCanonical hv Λ φ 𝔉 w hbound f).diskFunction z =
      weightedZTransform (w : ℂ) (fun m : ℕ ↦ canonicalEvalScheme 𝔉 Ψ m f) z := by
  obtain ⟨c, rfl⟩ := eq_sum_smul_atom_of_mem f
  have hzw := (weightedZTransform_canonicalEvalScheme_eq hΨ 𝔉 w hbound
    (f := ∑ k : Fin M, c k • atom v k) (c := c) rfl hz).2
  rw [hzw, ratpronOpCanonical_sum]
  let lam : Fin M → ℂ := fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))
  have hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ star_div_ofReal_mem_ball (hbound k)
  rw [← rationalTransfer_eq_sum_reproducingKernel (fun k ↦ c k * 𝔉 (atom v k)) lam hlam,
    diskFunction_rationalTransfer (fun k ↦ c k * 𝔉 (atom v k)) lam hlam hz]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [lam, starRingEnd_self_apply]

/-- Under `hΛ : Function.Injective Λ`, `hΨ : IsIterationOp Λ φ Ψ`, and
`h𝔉 : ∀ k, 𝔉 (atom v k) ≠ 0`, `Papers.arxiv_2510_03510.ratpronOpCanonical` is injective, the
mirror-image pole map `k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))` is injective, and each `k`-th residue
map
`c ↦ c * 𝔉 (atom v k)` is injective. -/
theorem ratpronOpCanonical_injective_and_pole_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    {M : ℕ} {v : Fin M → V} (hv : LinearIndependent ℂ v) {Λ : Fin M → ℂ}
    (hΛ : Function.Injective Λ) {φ : ℂ → ℂ} {Ψ : signalSpace v →ₗ[ℂ] signalSpace v}
    (hΨ : IsIterationOp Λ φ Ψ) (𝔉 : signalSpace v →ₗ[ℂ] ℂ) (h𝔉 : ∀ k : Fin M, 𝔉 (atom v k) ≠ 0)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) :
    Function.Injective (ratpronOpCanonical hv Λ φ 𝔉 w hbound) ∧
      Function.Injective (fun k : Fin M ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) ∧
      ∀ k : Fin M, Function.Injective (fun c : ℂ ↦ c * 𝔉 (atom v k)) := by
  have hpole : Function.Injective (fun k : Fin M ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) := by
    intro i j hij
    have hw0 : (w : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_of_le_of_lt (norm_nonneg _) (hbound i)).ne'
    have hdiv : φ (Λ i) / (w : ℂ) = φ (Λ j) / (w : ℂ) := (starRingEnd ℂ).injective hij
    exact hΨ.comp_injective hΛ ((div_left_inj₀ hw0).mp hdiv)
  have hinj : Function.Injective (ratpronOpCanonical hv Λ φ 𝔉 w hbound) :=
    injective_constr_reproducingKernel hv (fun k ↦ star_div_ofReal_mem_ball (hbound k)) hpole h𝔉
  exact ⟨hinj, hpole, fun k ↦ mul_left_injective₀ (h𝔉 k)⟩

/-- Existential Hardy-space linear reduction for a canonical evaluation scheme: given `hv`,
an iteration operator `hΨ : IsIterationOp Λ φ Ψ`, and a linear functional
`𝔉 : signalSpace v →ₗ[ℂ] ℂ`, there exist a sufficiently large scaling `w > 0` and a `ℂ`-linear
map `𝒢 : signalSpace v →ₗ[ℂ] TauCeti.HardySpace` mapping `signalSpace v` into the mirror-pole
model space, matching `weightedZTransform (w : ℂ) (fun m ↦ canonicalEvalScheme 𝔉 Ψ m f)` on
`Metric.closedBall (0 : ℂ) 1`, expanding `f = ∑ k, c k • atom v k` as
`∑ k, (c k * 𝔉 (atom v k)) • reproducingKernel ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), _⟩`, and
being injective whenever `Λ` is injective and `∀ k, 𝔉 (atom v k) ≠ 0`. -/
theorem ratpron_canonical_exists {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} (hv : LinearIndependent ℂ v) {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {Ψ : signalSpace v →ₗ[ℂ] signalSpace v} (hΨ : IsIterationOp Λ φ Ψ)
    (𝔉 : signalSpace v →ₗ[ℂ] ℂ) :
    ∃ (w : ℝ) (𝒢 : signalSpace v →ₗ[ℂ] TauCeti.HardySpace),
      0 < w ∧
      ∃ hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w,
        (∀ f : signalSpace v,
          𝒢 f ∈ TauCeti.modelSpace (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ)))
            (fun k ↦ star_div_ofReal_mem_ball (hbound k))) ∧
        (∀ (f : signalSpace v) (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) 1 →
          (𝒢 f).diskFunction z =
            weightedZTransform (w : ℂ) (fun m : ℕ ↦ canonicalEvalScheme 𝔉 Ψ m f) z) ∧
        (∀ (f : signalSpace v) (c : Fin M → ℂ), f = ∑ k : Fin M, c k • atom v k →
          𝒢 f = ∑ k : Fin M, (c k * 𝔉 (atom v k)) • TauCeti.HardySpace.reproducingKernel
            ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), star_div_ofReal_mem_ball (hbound k)⟩) ∧
        (Function.Injective Λ → (∀ k : Fin M, 𝔉 (atom v k) ≠ 0) →
          Function.Injective 𝒢) := by
  obtain ⟨w, hw, hbound⟩ := exists_scale_bound (φ ∘ Λ)
  refine ⟨w, ratpronOpCanonical hv Λ φ 𝔉 w hbound, hw, hbound,
    ratpronOpCanonical_mem_modelSpace hv Λ φ 𝔉 w hbound,
    fun f z hz ↦ diskFunction_ratpronOpCanonical hv hΨ 𝔉 w hbound f hz, ?_, ?_⟩
  · rintro f c rfl
    exact ratpronOpCanonical_sum hv Λ φ 𝔉 w hbound c
  · intro hΛ h𝔉
    exact (ratpronOpCanonical_injective_and_pole_injective hv hΛ hΨ 𝔉 h𝔉 w hbound).1

/-- Counterexample witness on the infinite-dimensional space `ℕ → ℂ` showing that for a
canonical evaluation scheme, the residue scaling `c k * 𝔉 (atom v k)` genuinely depends on the
atom index `k` when `𝔉 (atom v 0) ≠ 𝔉 (atom v 1)`, so `ratpronOpCanonical` cannot use a single
`k`-independent map `μ : ℂ → ℂ`. -/
theorem ratpron_canonical_residue_depends_on_atom :
    let z : Fin 2 → ℂ := ![1 / 4, 1 / 2]
    let v := seqAtom z
    let Ψ := seqShiftIterOp z
    let 𝔉 : signalSpace v →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f.1 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hz : Function.Injective z := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
    have hbound : ∀ k : Fin 2, ‖id (z k)‖ < (1 : ℝ) := fun k ↦ by
      fin_cases k <;> simp [z] <;> norm_num
    LinearIndependent ℂ v ∧ IsIterationOp z id Ψ ∧
      IsAdmissibleEvalScheme v (canonicalEvalScheme 𝔉 Ψ) ∧
      (∀ k : Fin 2, 𝔉 (atom v k) ≠ 0) ∧
      (¬ ∃ μ : ℂ → ℂ, ∀ (c : Fin 2 → ℂ) (k : Fin 2), c k * 𝔉 (atom v k) = μ (c k)) ∧
      (¬ ∃ (μ : ℂ → ℂ) (ϱ : ℂ → Metric.ball (0 : ℂ) 1),
        ∀ (c : Fin 2 → ℂ),
          ratpronOpCanonical (seqAtom_linearIndependent hz) z id 𝔉 1 hbound
            (∑ k : Fin 2, c k • atom v k) =
            ∑ k : Fin 2, μ (c k) • TauCeti.HardySpace.reproducingKernel (ϱ (z k))) := by
  intro z v Ψ 𝔉 hz hbound
  have h𝔉0 : 𝔉 (atom v 0) = 1 / 4 := by simp [𝔉, v, z]
  have h𝔉1 : 𝔉 (atom v 1) = 1 / 2 := by simp [𝔉, v, z]
  have h𝔉ne : ∀ k : Fin 2, 𝔉 (atom v k) ≠ 0 := fun k ↦ by
    fin_cases k
    · dsimp; rw [h𝔉0]; norm_num
    · dsimp; rw [h𝔉1]; norm_num
  refine ⟨seqAtom_linearIndependent hz, isIterationOp_seqShiftIterOp z,
    isAdmissibleEvalScheme_canonical hz (isIterationOp_seqShiftIterOp z) 𝔉 h𝔉ne, h𝔉ne, ?_, ?_⟩
  · rintro ⟨μ, hμ⟩
    have h0 := hμ ![1, 1] 0
    have h1 := hμ ![1, 1] 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, h𝔉0, h𝔉1] at h0 h1
    norm_num [← h0] at h1
  · rintro ⟨μ, ϱ, hrep⟩
    have h0 := congrArg meanEval (hrep ![1, 0])
    have h1 := congrArg meanEval (hrep ![0, 1])
    rw [ratpronOpCanonical_sum] at h0 h1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
      zero_smul, map_add, map_smul, meanEval_reproducingKernel, smul_eq_mul, mul_one,
      add_zero, zero_add] at h0 h1
    rw [add_comm] at h1
    rw [← h1] at h0
    change 𝔉 (atom v 0) = 𝔉 (atom v 1) at h0
    rw [h𝔉0, h𝔉1] at h0
    norm_num at h0

end RatPronTheorem

/-! ### 3. Exponential Dual Evaluation Schemes (`thm:samp`) -/

section ExpDualSchemes

/-- Atom form and linear-combination form of an exponential dual evaluation scheme are equivalent
by `ℂ`-linearity of `ℱ m`. -/
theorem expDual_atom_iff_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ} (v : Fin M → V)
    (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ) :
    (∀ (m : ℕ) (k : Fin M), ℱ m (atom v k) = (φ (Λ k)) ^ m) ↔
      ∀ (m : ℕ) (c : Fin M → ℂ),
        ℱ m (∑ k : Fin M, c k • atom v k) = ∑ k : Fin M, c k * (φ (Λ k)) ^ m := by
  constructor
  · intro h m c
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, h m k]
  · intro h m k
    classical
    have h1 := h m (Pi.single k (1 : ℂ))
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
      Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)] at h1
    simpa using h1

/-- Atom-form admissibility of an exponential dual evaluation scheme. -/
theorem isAdmissibleEvalScheme_of_expDual_atom {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) {φ : ℂ → ℂ}
    (hφ : Set.InjOn φ (Set.range Λ)) {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (k : Fin M), ℱ m (atom v k) = (φ (Λ k)) ^ m) :
    IsAdmissibleEvalScheme v ℱ := by
  intro N hMN
  let E := evalMatrix v ℱ N
  let ETop := E.submatrix (Fin.castLE hMN) id
  have hETop : ETop = (Matrix.vandermonde (φ ∘ Λ))ᵀ := by
    ext i k
    simp [ETop, E, evalMatrix_apply, hℱ i.1 k, Matrix.vandermonde_apply]
  have hcomp : Function.Injective (φ ∘ Λ) :=
    fun i j hij ↦ hΛ (hφ ⟨i, rfl⟩ ⟨j, rfl⟩ hij)
  have hdet : ETop.det ≠ 0 := by
    rw [hETop, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hcomp
  have hrankTop : ETop.rank = M := by simpa using Matrix.rank_of_det_ne_zero hdet
  refine le_antisymm E.rank_le_width ?_
  conv_lhs => rw [← hrankTop]
  exact Matrix.rank_submatrix_le E (Fin.castLE hMN) id

/-- Any sequence of linear functionals `ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ` satisfying
`ℱ m (∑ k, c k • atom v k) = ∑ k, c k * (φ (Λ k)) ^ m` with `Λ` injective and `φ` injective on
`Set.range Λ` is an admissible evaluation scheme. -/
theorem isAdmissibleEvalScheme_of_expDual {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) {φ : ℂ → ℂ}
    (hφ : Set.InjOn φ (Set.range Λ)) {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (c : Fin M → ℂ),
      ℱ m (∑ k : Fin M, c k • atom v k) = ∑ k : Fin M, c k * (φ (Λ k)) ^ m) :
    IsAdmissibleEvalScheme v ℱ :=
  isAdmissibleEvalScheme_of_expDual_atom hΛ hφ ((expDual_atom_iff_sum v Λ φ ℱ).mpr hℱ)

/-- Linear Hardy-space reduction `ratpronOpExpDual` associated to an exponential dual evaluation
scheme, mapping `atom v k` to `reproducingKernel ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), _⟩`. -/
def ratpronOpExpDual {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ} {v : Fin M → V}
    (hv : LinearIndependent ℂ v) (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (w : ℝ)
    (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) :
    signalSpace v →ₗ[ℂ] TauCeti.HardySpace :=
  (signalBasis hv).constr ℂ fun k ↦
    TauCeti.HardySpace.reproducingKernel
      ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), star_div_ofReal_mem_ball (hbound k)⟩

/-- Definitional unfolding of `Papers.arxiv_2510_03510.ratpronOpExpDual`. -/
theorem ratpronOpExpDual_def {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ} {v : Fin M → V}
    (hv : LinearIndependent ℂ v) (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (w : ℝ)
    (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) :
    ratpronOpExpDual hv Λ φ w hbound =
      (signalBasis hv).constr ℂ fun k ↦
        TauCeti.HardySpace.reproducingKernel
          ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), star_div_ofReal_mem_ball (hbound k)⟩ := rfl

@[simp]
theorem ratpronOpExpDual_atom {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ} {v : Fin M → V}
    (hv : LinearIndependent ℂ v) (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (w : ℝ)
    (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) (k : Fin M) :
    ratpronOpExpDual hv Λ φ w hbound (atom v k) =
      TauCeti.HardySpace.reproducingKernel
        ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), star_div_ofReal_mem_ball (hbound k)⟩ := by
  conv_lhs => rw [ratpronOpExpDual_def, ← signalBasis_apply hv k, Module.Basis.constr_basis]

/-- Action of `Papers.arxiv_2510_03510.ratpronOpExpDual` on any linear combination of Prony atoms.
-/
theorem ratpronOpExpDual_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ} {v : Fin M → V}
    (hv : LinearIndependent ℂ v) (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (w : ℝ)
    (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) (c : Fin M → ℂ) :
    ratpronOpExpDual hv Λ φ w hbound (∑ k : Fin M, c k • atom v k) =
      ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel
        ⟨starRingEnd ℂ (φ (Λ k) / (w : ℂ)), star_div_ofReal_mem_ball (hbound k)⟩ := by
  simp only [map_sum, map_smul, ratpronOpExpDual_atom]

/-- The image of `Papers.arxiv_2510_03510.ratpronOpExpDual` lies in `TauCeti.modelSpace`. -/
theorem ratpronOpExpDual_mem_modelSpace {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} (hv : LinearIndependent ℂ v) (Λ : Fin M → ℂ) (φ : ℂ → ℂ) (w : ℝ)
    (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) (f : signalSpace v) :
    ratpronOpExpDual hv Λ φ w hbound f ∈
      TauCeti.modelSpace (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ)))
        (fun k ↦ star_div_ofReal_mem_ball (hbound k)) := by
  obtain ⟨c, rfl⟩ := eq_sum_smul_atom_of_mem f
  rw [ratpronOpExpDual_sum]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
    (TauCeti.reproducingKernel_mem_modelSpace
      (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) _ k)

/-- Weighted $\mathcal{Z}$-transform summability and rational expansion for an exponential dual
evaluation scheme on `Metric.closedBall (0 : ℂ) 1`. -/
theorem weightedZTransform_expDual_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} {Λ : Fin M → ℂ} {φ : ℂ → ℂ} {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (k : Fin M), ℱ m (atom v k) = (φ (Λ k)) ^ m) (w : ℝ)
    (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) {f : signalSpace v} {c : Fin M → ℂ}
    (hf : f = ∑ k : Fin M, c k • atom v k) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    Summable (fun m : ℕ ↦ ℱ m f * (z / (w : ℂ)) ^ m) ∧
      weightedZTransform (w : ℂ) (fun m : ℕ ↦ ℱ m f) z =
        ∑ k : Fin M, c k / (1 - (φ (Λ k) / (w : ℂ)) * z) := by
  have hx : ∀ m : ℕ, ℱ m f = ∑ k : Fin M, c k * (φ (Λ k)) ^ m := fun m ↦ by
    rw [hf]
    exact (expDual_atom_iff_sum v Λ φ ℱ).mp hℱ m c
  have hr : ∀ k : Fin M, ‖φ (Λ k)‖ < ‖(w : ℂ)‖ := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (lt_of_le_of_lt (norm_nonneg _) (hbound k)).le]
    exact hbound k
  exact ⟨summable_weightedZTransform_exp c (φ ∘ Λ) hr hx hz,
    weightedZTransform_exp_eq_sum c (φ ∘ Λ) hr hx hz⟩

/-- On `Metric.closedBall (0 : ℂ) 1`, the disk function of
`Papers.arxiv_2510_03510.ratpronOpExpDual` agrees with the weighted $\mathcal{Z}$-transform of
`fun m ↦ ℱ m f`. -/
theorem diskFunction_ratpronOpExpDual {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} (hv : LinearIndependent ℂ v) {Λ : Fin M → ℂ} {φ : ℂ → ℂ}
    {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (k : Fin M), ℱ m (atom v k) = (φ (Λ k)) ^ m) (w : ℝ)
    (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) (f : signalSpace v) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    (ratpronOpExpDual hv Λ φ w hbound f).diskFunction z =
      weightedZTransform (w : ℂ) (fun m : ℕ ↦ ℱ m f) z := by
  obtain ⟨c, rfl⟩ := eq_sum_smul_atom_of_mem f
  have hzw := (weightedZTransform_expDual_eq hℱ w hbound
    (f := ∑ k : Fin M, c k • atom v k) (c := c) rfl hz).2
  rw [hzw, ratpronOpExpDual_sum]
  let lam : Fin M → ℂ := fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))
  have hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ star_div_ofReal_mem_ball (hbound k)
  rw [← rationalTransfer_eq_sum_reproducingKernel c lam hlam,
    diskFunction_rationalTransfer c lam hlam hz]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [lam, starRingEnd_self_apply]

/-- Injectivity of `Papers.arxiv_2510_03510.ratpronOpExpDual` and of the mirror-image pole map
when `Λ` is injective
and `φ` is injective on `Set.range Λ`. -/
theorem ratpronOpExpDual_injective {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} (hv : LinearIndependent ℂ v) {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ)
    {φ : ℂ → ℂ} (hφ : Set.InjOn φ (Set.range Λ)) (w : ℝ)
    (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) :
    Function.Injective (ratpronOpExpDual hv Λ φ w hbound) ∧
      Function.Injective (fun k : Fin M ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) := by
  have hpole : Function.Injective (fun k : Fin M ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) := by
    intro i j hij
    have hw0 : (w : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_of_le_of_lt (norm_nonneg _) (hbound i)).ne'
    have hdiv : φ (Λ i) / (w : ℂ) = φ (Λ j) / (w : ℂ) := (starRingEnd ℂ).injective hij
    exact hΛ (hφ ⟨i, rfl⟩ ⟨j, rfl⟩ ((div_left_inj₀ hw0).mp hdiv))
  have hinj : Function.Injective (ratpronOpExpDual hv Λ φ w hbound) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨c, rfl⟩ := eq_sum_smul_atom_of_mem f
    rw [ratpronOpExpDual_sum] at hf
    have hlin := Fintype.linearIndependent_iff.mp
      (TauCeti.linearIndependent_reproducingKernel
        (fun k ↦ star_div_ofReal_mem_ball (hbound k)) hpole) c hf
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hlin k, zero_smul]
  exact ⟨hinj, hpole⟩

/-- Exponential-dual Hardy-space reduction `ratpronOpExpDual` deriving linear independence of
`v` directly from an exponential dual evaluation scheme via `isAdmissibleEvalScheme_of_expDual`. -/
def ratpronOpExpDualOfScheme {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) {φ : ℂ → ℂ}
    (hφ : Set.InjOn φ (Set.range Λ)) {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (c : Fin M → ℂ),
      ℱ m (∑ k : Fin M, c k • atom v k) = ∑ k : Fin M, c k * (φ (Λ k)) ^ m)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) :
    signalSpace v →ₗ[ℂ] TauCeti.HardySpace :=
  ratpronOpExpDual
    (linearIndependent_of_isAdmissibleEvalScheme (isAdmissibleEvalScheme_of_expDual hΛ hφ hℱ))
    Λ φ w hbound

/-- Definitional unfolding of `Papers.arxiv_2510_03510.ratpronOpExpDualOfScheme`. -/
theorem ratpronOpExpDualOfScheme_def {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) {φ : ℂ → ℂ}
    (hφ : Set.InjOn φ (Set.range Λ)) {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (c : Fin M → ℂ),
      ℱ m (∑ k : Fin M, c k • atom v k) = ∑ k : Fin M, c k * (φ (Λ k)) ^ m)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) :
    ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound =
      ratpronOpExpDual
        (linearIndependent_of_isAdmissibleEvalScheme (isAdmissibleEvalScheme_of_expDual hΛ hφ hℱ))
        Λ φ w hbound := rfl

end ExpDualSchemes

/-! ### 4. Triangular System for Linear Parameter Recovery (`thm:lin`, `eq:lintrig`) -/

section TriangularLinearRecovery

/-- Orthogonal expansion of `Papers.arxiv_2510_03510.rationalTransfer c lam hlam` in the finite
Takenaka–Malmquist
orthonormal basis `TauCeti.takenakaMalmquistFin lam hlam`. -/
theorem rationalTransfer_eq_sum_tmBasis {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    rationalTransfer c lam hlam =
      ∑ i : Fin M, ⟪TauCeti.takenakaMalmquistFin lam hlam i, rationalTransfer c lam hlam⟫_ℂ •
        TauCeti.takenakaMalmquistFin lam hlam i :=
  (TauCeti.sum_inner_smul_takenakaMalmquistFin_eq_of_mem_modelSpace lam hlam
    (rationalTransfer_mem_modelSpace c lam hlam)).symm

/-- Upper triangular Takenaka–Malmquist linear system satisfied by the linear parameters
`c : Fin M → ℂ` of `Papers.arxiv_2510_03510.rationalTransfer c lam hlam`. -/
theorem tmTriangular_system_eq {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    tmTriangular lam hlam *ᵥ c =
      fun i : Fin M ↦ ⟪TauCeti.takenakaMalmquistFin lam hlam i, rationalTransfer c lam hlam⟫_ℂ := by
  ext i
  rw [tmTriangular_mulVec_eq, rationalTransfer_eq_sum_reproducingKernel]

/-- Invertibility criterion for `Papers.arxiv_2510_03510.tmTriangular`: `(tmTriangular lam
hlam).det ≠ 0` if and
only if `lam` is injective. -/
theorem tmTriangular_det_ne_zero_iff {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) :
    (tmTriangular lam hlam).det ≠ 0 ↔ Function.Injective lam := by
  rw [det_tmTriangular, Finset.prod_ne_zero_iff]
  have hrad : ∀ n : Fin M,
      (starRingEnd ℂ (Complex.finiteBlaschkeProd
          (fun j : Fin n.1 ↦ lam ⟨j.1, j.2.trans n.2⟩) (lam n)) *
        (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ)⁻¹ ≠ 0) ↔
      ∀ j : Fin n.1, lam ⟨j.1, j.2.trans n.2⟩ ≠ lam n := fun n ↦ by
    have hpos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hlam n))
    have hsq : (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')
    rw [mul_ne_zero_iff, and_iff_left hsq, ne_eq, map_eq_zero, Complex.finiteBlaschkeProd_apply,
      Finset.prod_eq_zero_iff]
    constructor
    · intro h j heq
      apply h
      refine ⟨j, Finset.mem_univ j, ?_⟩
      rw [heq, Complex.blaschkeFactor_self]
    · rintro h ⟨j, -, hj⟩
      rw [Complex.blaschkeFactor_def, div_eq_zero_iff, sub_eq_zero] at hj
      rcases hj with heq | hden
      · exact h j heq.symm
      · exact TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hlam n) (hlam _) hden
  simp only [Finset.mem_univ, forall_true_left, hrad]
  constructor
  · intro h i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (h j ⟨i.1, Fin.lt_def.mp hlt⟩)
    · rfl
    · exact absurd hij.symm (h i ⟨j.1, Fin.lt_def.mp hgt⟩)
  · intro hinj n j heq
    have hidx : (⟨j.1, j.2.trans n.2⟩ : Fin M) = n := hinj heq
    have hj : j.1 = n.1 := congrArg Fin.val hidx
    omega

/-- When `lam : Fin M → ℂ` in `Metric.ball (0 : ℂ) 1` is injective, `c : Fin M → ℂ` is the unique
solution of the upper triangular Takenaka–Malmquist linear system
`tmTriangular lam hlam *ᵥ c' = fun i ↦ ⟪takenakaMalmquistFin lam hlam i,
rationalTransfer c lam hlam⟫_ℂ`. -/
theorem existsUnique_linearParams_of_tmTriangular {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam) :
    ∃! c' : Fin M → ℂ, tmTriangular lam hlam *ᵥ c' =
      fun i : Fin M ↦ ⟪TauCeti.takenakaMalmquistFin lam hlam i, rationalTransfer c lam hlam⟫_ℂ := by
  refine ⟨c, tmTriangular_system_eq c lam hlam, fun c' hc' ↦ ?_⟩
  rw [← tmTriangular_system_eq c lam hlam] at hc'
  exact Matrix.mulVec_injective_of_det_ne_zero
    ((tmTriangular_det_ne_zero_iff lam hlam).mpr hlam_inj) hc'

/-- For any `H ∈ TauCeti.modelSpace lam hlam` with injective poles
`lam : Fin M → Metric.ball (0 : ℂ) 1`, there exists a unique coefficient tuple `c : Fin M → ℂ`
representing `H = rationalTransfer c lam hlam` and solving the upper triangular
Takenaka–Malmquist linear system
`tmTriangular lam hlam *ᵥ c = fun i ↦ ⟪takenakaMalmquistFin lam hlam i, H⟫_ℂ`. -/
theorem existsUnique_linearParams_of_mem_modelSpace {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam)
    {H : TauCeti.HardySpace} (hH : H ∈ TauCeti.modelSpace lam hlam) :
    ∃! c : Fin M → ℂ,
      H = rationalTransfer c lam hlam ∧
      tmTriangular lam hlam *ᵥ c =
        fun i : Fin M ↦ ⟪TauCeti.takenakaMalmquistFin lam hlam i, H⟫_ℂ := by
  have hmem : H ∈ signalSpace (modelKernelAtom lam hlam) :=
    (signalSpace_modelKernelAtom_eq_modelSpace hlam hlam_inj).symm ▸ hH
  obtain ⟨c, hc⟩ := (mem_signalSpace_iff (modelKernelAtom lam hlam)).mp hmem
  simp only [modelKernelAtom_def, ← rationalTransfer_eq_sum_reproducingKernel] at hc
  refine ⟨c, ⟨hc, ?_⟩, fun c' hc' ↦ ?_⟩
  · rw [hc]
    exact tmTriangular_system_eq c lam hlam
  · have hc'_sys := hc'.2
    rw [hc, ← tmTriangular_system_eq c lam hlam] at hc'_sys
    exact Matrix.mulVec_injective_of_det_ne_zero
      ((tmTriangular_det_ne_zero_iff lam hlam).mpr hlam_inj) hc'_sys

/-- For any `H ∈ TauCeti.modelSpace lam hlam` with injective poles
`lam : Fin M → Metric.ball (0 : ℂ) 1`, the upper triangular Takenaka–Malmquist linear system
`tmTriangular lam hlam *ᵥ c = fun i ↦ ⟪takenakaMalmquistFin lam hlam i, H⟫_ℂ` has a unique
solution `c : Fin M → ℂ`. -/
theorem existsUnique_tmTriangular_of_mem_modelSpace {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam)
    {H : TauCeti.HardySpace} (hH : H ∈ TauCeti.modelSpace lam hlam) :
    ∃! c : Fin M → ℂ,
      tmTriangular lam hlam *ᵥ c =
        fun i : Fin M ↦ ⟪TauCeti.takenakaMalmquistFin lam hlam i, H⟫_ℂ := by
  obtain ⟨c, ⟨_, hsys⟩, _⟩ := existsUnique_linearParams_of_mem_modelSpace lam hlam hlam_inj hH
  refine ⟨c, hsys, fun c' hc' ↦ ?_⟩
  rw [← hsys] at hc'
  exact Matrix.mulVec_injective_of_det_ne_zero
    ((tmTriangular_det_ne_zero_iff lam hlam).mpr hlam_inj) hc'

/-- Characterization of the expansion coefficients of any `H ∈ TauCeti.modelSpace lam hlam`
with injective poles `lam`: `c` solves `tmTriangular lam hlam *ᵥ c = fun i ↦
⟪takenakaMalmquistFin lam hlam i, H⟫_ℂ` if and only if
`H = ∑ k, c k • reproducingKernel ⟨lam k, hlam k⟩`. -/
theorem tmTriangular_solve_eq_coeffs {M : ℕ} (lam : Fin M → ℂ)
    (hlam : ∀ k : Fin M, lam k ∈ Metric.ball (0 : ℂ) 1) (hlam_inj : Function.Injective lam)
    {H : TauCeti.HardySpace} (hH : H ∈ TauCeti.modelSpace lam hlam) (c : Fin M → ℂ) :
    (tmTriangular lam hlam *ᵥ c =
      fun i : Fin M ↦ ⟪TauCeti.takenakaMalmquistFin lam hlam i, H⟫_ℂ) ↔
      H = ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨lam k, hlam k⟩ := by
  constructor
  · intro hsys
    obtain ⟨c₀, ⟨hH₀, hsys₀⟩, _⟩ :=
      existsUnique_linearParams_of_mem_modelSpace lam hlam hlam_inj hH
    rw [← hsys₀] at hsys
    have hceq : c = c₀ := Matrix.mulVec_injective_of_det_ne_zero
      ((tmTriangular_det_ne_zero_iff lam hlam).mpr hlam_inj) hsys
    rw [hceq, hH₀, rationalTransfer_eq_sum_reproducingKernel]
  · rintro rfl
    ext i
    exact tmTriangular_mulVec_eq lam hlam c i

end TriangularLinearRecovery

/-! ### 5. Prony Signal Identification with Bernoulli Schemes (`thm:pronbern`) -/

section PronyBernoulli

/-- Sharp convergence rate for `2 ≤ M`: under an exponential dual evaluation scheme `ℱ` and scaling
`‖φ (Λ k)‖ < w`, if `ρ k := starRingEnd ℂ (φ (Λ k) / (w : ℂ))` has a `B_a`-dominant index `i₀`
with `c i₀ ≠ 0`, then `0 ≤ bernRate a ρ i₀ < 1` and the generalized Bernoulli ratios of
`G := ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f` converge at rate `O((bernRate a ρ i₀) ^ k)` to
`star (Φ_{n+1}^a (ρ i₀)) / star (Φ_n^a (ρ i₀))`. -/
theorem pronbern_gbern_rate {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ} (hM : 2 ≤ M)
    {v : Fin M → V} {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) {φ : ℂ → ℂ}
    (hφ : Set.InjOn φ (Set.range Λ)) {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (c : Fin M → ℂ),
      ℱ m (∑ k : Fin M, c k • atom v k) = ∑ k : Fin M, c k * (φ (Λ k)) ^ m)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) {f : signalSpace v} {c : Fin M → ℂ}
    (hf : f = ∑ k : Fin M, c k • atom v k) {i₀ : Fin M} (hc0 : c i₀ ≠ 0)
    {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (ha : ∀ j : Fin p, a j ∈ Metric.ball (0 : ℂ) 1)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a)
      (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) i₀)
    (n : ℕ) :
    (0 ≤ bernRate a (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) i₀ ∧
      bernRate a (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) i₀ < 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
        tmCoeff (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha)
          (ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f) (n + k * p) ≠ 0 ∧
        ‖bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha)
            (ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f) n p k -
          starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
            (TauCeti.periodicSeq_mem_ball hp ha) (n + 1)).diskFunction
              (starRingEnd ℂ (φ (Λ i₀) / (w : ℂ)))) /
          starRingEnd ℂ ((TauCeti.takenakaMalmquistSeq (TauCeti.periodicSeq hp a)
            (TauCeti.periodicSeq_mem_ball hp ha) n).diskFunction
              (starRingEnd ℂ (φ (Λ i₀) / (w : ℂ))))‖ ≤
          C * (bernRate a (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) i₀) ^ k := by
  let ρ : Fin M → ℂ := fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))
  have hρ : ∀ k : Fin M, ρ k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ star_div_ofReal_mem_ball (hbound k)
  have hG : ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f =
      ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨ρ k, hρ k⟩ := by
    rw [ratpronOpExpDualOfScheme_def, hf, ratpronOpExpDual_sum]
  exact gbern_rate hp a ha hM ρ hρ c i₀ hc0 hG hdom n

/-- Parameter recovery for all `M ≥ 1`: rescaling and conjugating
`Papers.arxiv_2510_03510.bernMobiusInv` applied to the generalized Bernoulli ratios of
`ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f` converges to
`φ (Λ i₀)` whenever `ρ i₀` is `B_a`-dominant with `c i₀ ≠ 0` and `B_a (ρ i₀) ≠ 0`. -/
theorem pronbern_recover_phi_param {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) {φ : ℂ → ℂ}
    (hφ : Set.InjOn φ (Set.range Λ)) {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (c : Fin M → ℂ),
      ℱ m (∑ k : Fin M, c k • atom v k) = ∑ k : Fin M, c k * (φ (Λ k)) ^ m)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) {f : signalSpace v} {c : Fin M → ℂ}
    (hf : f = ∑ k : Fin M, c k • atom v k) {i₀ : Fin M} (hc0 : c i₀ ≠ 0)
    {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (ha : ∀ j : Fin p, a j ∈ Metric.ball (0 : ℂ) 1)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a)
      (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) i₀)
    (hγ0 : Complex.finiteBlaschkeProd a (starRingEnd ℂ (φ (Λ i₀) / (w : ℂ))) ≠ 0)
    (n : ℕ) :
    Tendsto (fun k ↦ (w : ℂ) * starRingEnd ℂ
        (bernMobiusInv (TauCeti.periodicSeq hp a) n
          (bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha)
            (ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f) n p k)))
      atTop (𝓝 (φ (Λ i₀))) := by
  let ρ : Fin M → ℂ := fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))
  have hρ : ∀ k : Fin M, ρ k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ star_div_ofReal_mem_ball (hbound k)
  have hG : ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f =
      ∑ k : Fin M, c k • TauCeti.HardySpace.reproducingKernel ⟨ρ k, hρ k⟩ := by
    rw [ratpronOpExpDualOfScheme_def, hf, ratpronOpExpDual_sum]
  have hlim := gbern_recover_dominant_pole hp a ha ρ hρ c i₀ hc0 hG hdom hγ0 n
  have hw_ne : (w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_le_of_lt (norm_nonneg _) (hbound i₀)).ne'
  have htarget : (w : ℂ) * starRingEnd ℂ (ρ i₀) = φ (Λ i₀) := by
    simp only [ρ, starRingEnd_self_apply]
    exact mul_div_cancel₀ _ hw_ne
  have hcont : Continuous (fun z : ℂ ↦ (w : ℂ) * starRingEnd ℂ z) :=
    continuous_const.mul Complex.continuous_conj
  simpa only [htarget, Function.comp_def] using (hcont.tendsto (ρ i₀)).comp hlim

/-- Standalone `2 ≤ M` version of `Papers.arxiv_2510_03510.pronbern_recover_phi_param` without a
separate
`B_a (ρ i₀) ≠ 0` hypothesis. -/
theorem pronbern_recover_phi_param_of_two_le {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    (hM : 2 ≤ M) {v : Fin M → V} {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) {φ : ℂ → ℂ}
    (hφ : Set.InjOn φ (Set.range Λ)) {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (c : Fin M → ℂ),
      ℱ m (∑ k : Fin M, c k • atom v k) = ∑ k : Fin M, c k * (φ (Λ k)) ^ m)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) {f : signalSpace v} {c : Fin M → ℂ}
    (hf : f = ∑ k : Fin M, c k • atom v k) {i₀ : Fin M} (hc0 : c i₀ ≠ 0)
    {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (ha : ∀ j : Fin p, a j ∈ Metric.ball (0 : ℂ) 1)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a)
      (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) i₀)
    (n : ℕ) :
    Tendsto (fun k ↦ (w : ℂ) * starRingEnd ℂ
        (bernMobiusInv (TauCeti.periodicSeq hp a) n
          (bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha)
            (ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f) n p k)))
      atTop (𝓝 (φ (Λ i₀))) :=
  pronbern_recover_phi_param hΛ hφ hℱ w hbound hf hc0 hp a ha hdom
    (gamma_apply_ne_zero_of_two_le hM hdom) n

/-- Uniqueness of the nonlinear parameter identified by the generalized Bernoulli limit: because
`φ` is injective on `Set.range Λ` and `Λ` is injective, the limit uniquely identifies `Λ i₀`
(and `i₀`) among `Fin M`. -/
theorem pronbern_unique_nonlinear_param {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ}
    {v : Fin M → V} {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) {φ : ℂ → ℂ}
    (hφ : Set.InjOn φ (Set.range Λ)) {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (c : Fin M → ℂ),
      ℱ m (∑ k : Fin M, c k • atom v k) = ∑ k : Fin M, c k * (φ (Λ k)) ^ m)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) {f : signalSpace v} {c : Fin M → ℂ}
    (hf : f = ∑ k : Fin M, c k • atom v k) {i₀ : Fin M} (hc0 : c i₀ ≠ 0)
    {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (ha : ∀ j : Fin p, a j ∈ Metric.ball (0 : ℂ) 1)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a)
      (fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))) i₀)
    (hγ0 : Complex.finiteBlaschkeProd a (starRingEnd ℂ (φ (Λ i₀) / (w : ℂ))) ≠ 0)
    (n : ℕ) :
    Tendsto (fun k ↦ (w : ℂ) * starRingEnd ℂ
        (bernMobiusInv (TauCeti.periodicSeq hp a) n
          (bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha)
            (ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f) n p k)))
      atTop (𝓝 (φ (Λ i₀))) ∧
      (∀ j : Fin M, φ (Λ j) = φ (Λ i₀) → Λ j = Λ i₀ ∧ j = i₀) ∧
      (∀ j : Fin M,
        Tendsto (fun k ↦ (w : ℂ) * starRingEnd ℂ
            (bernMobiusInv (TauCeti.periodicSeq hp a) n
              (bernRatio (TauCeti.periodicSeq hp a) (TauCeti.periodicSeq_mem_ball hp ha)
                (ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f) n p k)))
          atTop (𝓝 (φ (Λ j))) → Λ j = Λ i₀ ∧ j = i₀) := by
  have hrec := pronbern_recover_phi_param hΛ hφ hℱ w hbound hf hc0 hp a ha hdom hγ0 n
  have huniq : ∀ j : Fin M, φ (Λ j) = φ (Λ i₀) → Λ j = Λ i₀ ∧ j = i₀ := fun j hj ↦
    ⟨hφ ⟨j, rfl⟩ ⟨i₀, rfl⟩ hj, hΛ (hφ ⟨j, rfl⟩ ⟨i₀, rfl⟩ hj)⟩
  refine ⟨hrec, huniq, fun j hj_lim ↦ ?_⟩
  exact huniq j (tendsto_nhds_unique hj_lim hrec)

/-- Full recovery combining `Papers.arxiv_2510_03510.ratpronOpExpDual` and
`Papers.arxiv_2510_03510.tmTriangular`: once the mirror-image poles `ρ k := starRingEnd ℂ (φ (Λ k)
/ (w : ℂ))` are identified, the upper triangular Takenaka–Malmquist system on `G :=
ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f`
uniquely recovers `c : Fin M → ℂ`. -/
theorem pronbern_and_tmTriangular_full_recovery {V : Type*} [AddCommGroup V] [Module ℂ V]
    {M : ℕ} {v : Fin M → V} {Λ : Fin M → ℂ} (hΛ : Function.Injective Λ) {φ : ℂ → ℂ}
    (hφ : Set.InjOn φ (Set.range Λ)) {ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ}
    (hℱ : ∀ (m : ℕ) (c : Fin M → ℂ),
      ℱ m (∑ k : Fin M, c k • atom v k) = ∑ k : Fin M, c k * (φ (Λ k)) ^ m)
    (w : ℝ) (hbound : ∀ k : Fin M, ‖φ (Λ k)‖ < w) {f : signalSpace v} {c : Fin M → ℂ}
    (hf : f = ∑ k : Fin M, c k • atom v k) :
    let ρ : Fin M → ℂ := fun k ↦ starRingEnd ℂ (φ (Λ k) / (w : ℂ))
    let hρ : ∀ k : Fin M, ρ k ∈ Metric.ball (0 : ℂ) 1 :=
      fun k ↦ star_div_ofReal_mem_ball (hbound k)
    let G : TauCeti.HardySpace := ratpronOpExpDualOfScheme hΛ hφ hℱ w hbound f
    G ∈ TauCeti.modelSpace ρ hρ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        G.diskFunction z = weightedZTransform (w : ℂ) (fun m : ℕ ↦ ℱ m f) z) ∧
      (tmTriangular ρ hρ).det ≠ 0 ∧
      (tmTriangular ρ hρ *ᵥ c = fun i : Fin M ↦ ⟪TauCeti.takenakaMalmquistFin ρ hρ i, G⟫_ℂ) ∧
      ∀ c' : Fin M → ℂ,
        (tmTriangular ρ hρ *ᵥ c' =
          fun i : Fin M ↦ ⟪TauCeti.takenakaMalmquistFin ρ hρ i, G⟫_ℂ) ↔ c' = c := by
  intro ρ hρ G
  let hv := linearIndependent_of_isAdmissibleEvalScheme
    (isAdmissibleEvalScheme_of_expDual hΛ hφ hℱ)
  have hG_rat : G = rationalTransfer c ρ hρ := by
    dsimp only [G]
    rw [ratpronOpExpDualOfScheme_def, hf, ratpronOpExpDual_sum,
      ← rationalTransfer_eq_sum_reproducingKernel c ρ hρ]
  have hρ_inj : Function.Injective ρ := (ratpronOpExpDual_injective hv hΛ hφ w hbound).2
  have hdet : (tmTriangular ρ hρ).det ≠ 0 := (tmTriangular_det_ne_zero_iff ρ hρ).mpr hρ_inj
  have hsys : tmTriangular ρ hρ *ᵥ c =
      fun i : Fin M ↦ ⟪TauCeti.takenakaMalmquistFin ρ hρ i, G⟫_ℂ := by
    rw [hG_rat]
    exact tmTriangular_system_eq c ρ hρ
  refine ⟨ratpronOpExpDual_mem_modelSpace hv Λ φ w hbound f,
    fun z hz ↦ diskFunction_ratpronOpExpDual hv ((expDual_atom_iff_sum v Λ φ ℱ).mpr hℱ)
      w hbound f hz,
    hdet, hsys, fun c' ↦ ⟨fun hc' ↦ ?_, fun heq ↦ by rw [heq, hsys]⟩⟩
  rw [← hsys] at hc'
  exact Matrix.mulVec_injective_of_det_ne_zero hdet hc'

/-- Joint non-degenerate witness on the infinite-dimensional space `ℕ → ℂ` with `M = 2` distinct
poles `Λ = ![1 / 5, 1]`, `φ = id`, `w = 2`, `ρ = ![1 / 10, 1 / 2]`, `p = 1`, `a = ![2 / 5]`, and
`c = ![1, 1]`: `ρ 0 = 1 / 10` is not classically dominant, yet is `B_a`-dominant with sharp rate
`bernRate a ρ 0 = 2 / 5 < 1`, the rescaled conjugated generalized Bernoulli scheme recovers
`Λ 0 = 1 / 5`, and the upper triangular Takenaka–Malmquist system uniquely recovers `c = ![1, 1]`.
-/
theorem sec4_classical_prony_witness :
    let Λ : Fin 2 → ℂ := ![1 / 5, 1]
    let v := seqAtom Λ
    let ℱ : ℕ → signalSpace v →ₗ[ℂ] ℂ :=
      canonicalEvalScheme (seqZeroEval Λ) (seqShiftIterOp Λ)
    let w : ℝ := 2
    let ρ : Fin 2 → ℂ := ![1 / 10, 1 / 2]
    let a : Fin 1 → ℂ := ![2 / 5]
    let c : Fin 2 → ℂ := ![1, 1]
    ¬ FiniteDimensional ℂ (ℕ → ℂ) ∧
      Function.Injective Λ ∧
      LinearIndependent ℂ v ∧
      IsAdmissibleEvalScheme v ℱ ∧
      ∃ (hv : LinearIndependent ℂ v) (hbound : ∀ k : Fin 2, ‖id (Λ k)‖ < w)
        (hρ : ∀ k : Fin 2, ρ k ∈ Metric.ball (0 : ℂ) 1)
        (ha : ∀ j : Fin 1, a j ∈ Metric.ball (0 : ℂ) 1),
        let f : signalSpace v := ∑ k : Fin 2, c k • atom v k
        let G : TauCeti.HardySpace := ratpronOpExpDual hv Λ id w hbound f
        let aPer := TauCeti.periodicSeq Nat.one_pos a
        let haPer := TauCeti.periodicSeq_mem_ball Nat.one_pos ha
        G ∈ TauCeti.modelSpace ρ hρ ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1,
            G.diskFunction z = weightedZTransform (w : ℂ) (fun m : ℕ ↦ ℱ m f) z) ∧
          ¬ IsDominant ρ 0 ∧
          IsGammaDominant (Complex.finiteBlaschkeProd a) ρ 0 ∧
          bernRate a ρ 0 = 2 / 5 ∧
          Tendsto (fun k ↦ (w : ℂ) * starRingEnd ℂ
              (bernMobiusInv aPer 0 (bernRatio aPer haPer G 0 1 k)))
            atTop (𝓝 (1 / 5 : ℂ)) ∧
          ∀ c' : Fin 2 → ℂ,
            (tmTriangular ρ hρ *ᵥ c' =
              fun i : Fin 2 ↦ ⟪TauCeti.takenakaMalmquistFin ρ hρ i, G⟫_ℂ) ↔ c' = c := by
  intro Λ v ℱ w ρ a c
  have hΛ : Function.Injective Λ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [Λ] at hij ⊢
  have hv : LinearIndependent ℂ v := seqAtom_linearIndependent hΛ
  have hℱ_atom : ∀ (m : ℕ) (k : Fin 2), ℱ m (atom v k) = (id (Λ k)) ^ m := fun m k ↦ by
    simp [ℱ, canonicalEvalScheme_apply, iterOp_pow_atom (isIterationOp_seqShiftIterOp Λ),
      seqZeroEval_apply, v]
  have hℱ_sum : ∀ (m : ℕ) (d : Fin 2 → ℂ),
      ℱ m (∑ k : Fin 2, d k • atom v k) = ∑ k : Fin 2, d k * (id (Λ k)) ^ m :=
    (expDual_atom_iff_sum v Λ id ℱ).mp hℱ_atom
  have hadm : IsAdmissibleEvalScheme v ℱ :=
    isAdmissibleEvalScheme_of_expDual hΛ (Set.injOn_id _) hℱ_sum
  have hbound : ∀ k : Fin 2, ‖id (Λ k)‖ < w := fun k ↦ by
    fin_cases k <;> simp [Λ, w]; norm_num
  have hρ_eq : (fun k : Fin 2 ↦ starRingEnd ℂ (id (Λ k) / (w : ℂ))) = ρ := by
    ext k
    fin_cases k <;> simp [Λ, w, ρ, map_div₀, map_inv₀, map_ofNat]; norm_num
  have hρ_ball : ∀ k : Fin 2, ρ k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
    rw [← hρ_eq]
    exact star_div_ofReal_mem_ball (hbound k)
  obtain ⟨ha, _, _, _, _, hdom_wit, hnotdom_wit, hrate_wit, _, _⟩ := gbern_two_pole_witness
  have hρ_wit : ρ = ![(1 / 10 : ℂ), (1 / 2 : ℂ)] := by
    ext k; fin_cases k <;> simp [ρ]
  have ha_wit : a = ![(2 / 5 : ℂ)] := by
    ext j; fin_cases j; simp [a]
  have hdom : IsGammaDominant (Complex.finiteBlaschkeProd a) ρ 0 := by
    simpa only [ha_wit, hρ_wit] using hdom_wit
  have hnotdom : ¬ IsDominant ρ 0 := by
    simpa only [hρ_wit] using hnotdom_wit
  have hrate : bernRate a ρ 0 = 2 / 5 := by
    simpa only [ha_wit, hρ_wit] using hrate_wit
  refine ⟨not_finiteDimensional_seqSpace, hΛ, hv, hadm, hv, hbound, hρ_ball, ha, ?_⟩
  intro f G aPer haPer
  have hdom' : IsGammaDominant (Complex.finiteBlaschkeProd a)
      (fun k ↦ starRingEnd ℂ (id (Λ k) / (w : ℂ))) 0 := by
    simpa only [hρ_eq] using hdom
  have hrec := pronbern_recover_phi_param_of_two_le (le_refl 2) hΛ (Set.injOn_id _) hℱ_sum
    w hbound (f := f) (c := c) (i₀ := 0) rfl (by simp [c]) Nat.one_pos a ha hdom' 0
  have hfull := pronbern_and_tmTriangular_full_recovery hΛ (Set.injOn_id _) hℱ_sum
    w hbound (f := f) (c := c) rfl
  rcases hfull with ⟨hmem, hdisk, _, _, htri⟩
  have hG_eq : G = ratpronOpExpDualOfScheme hΛ (Set.injOn_id _) hℱ_sum w hbound f := rfl
  have hmem' : G ∈ TauCeti.modelSpace ρ hρ_ball := by
    simpa only [hρ_eq, hG_eq] using hmem
  have hdisk' : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      G.diskFunction z = weightedZTransform (w : ℂ) (fun m : ℕ ↦ ℱ m f) z :=
    fun z hz ↦ by simpa only [hG_eq] using hdisk z (Metric.ball_subset_closedBall hz)
  have hrec' : Tendsto (fun k ↦ (w : ℂ) * starRingEnd ℂ
      (bernMobiusInv aPer 0 (bernRatio aPer haPer G 0 1 k))) atTop (𝓝 (1 / 5 : ℂ)) := by
    simpa only [hG_eq, id, Λ, Matrix.cons_val_zero] using hrec
  have htm_congr : ∀ {σ₁ σ₂ : Fin 2 → ℂ} (h₁ : ∀ k, σ₁ k ∈ Metric.ball (0 : ℂ) 1)
      (h₂ : ∀ k, σ₂ k ∈ Metric.ball (0 : ℂ) 1), σ₁ = σ₂ →
      tmTriangular σ₁ h₁ = tmTriangular σ₂ h₂ ∧
        TauCeti.takenakaMalmquistFin σ₁ h₁ = TauCeti.takenakaMalmquistFin σ₂ h₂ := by
    rintro σ₁ σ₂ h₁ h₂ rfl
    exact ⟨rfl, rfl⟩
  obtain ⟨htm_eq, hfin_eq⟩ :=
    htm_congr (fun k ↦ star_div_ofReal_mem_ball (hbound k)) hρ_ball hρ_eq
  have htri' : ∀ c' : Fin 2 → ℂ,
      (tmTriangular ρ hρ_ball *ᵥ c' =
        fun i : Fin 2 ↦ ⟪TauCeti.takenakaMalmquistFin ρ hρ_ball i, G⟫_ℂ) ↔ c' = c := by
    intro c'
    simpa only [htm_eq, hfin_eq, hG_eq] using htri c'
  exact ⟨hmem', hdisk', hnotdom, hdom, hrate, hrec', htri'⟩

end PronyBernoulli

end Papers.arxiv_2510_03510
