module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sahu, Emanuele Macca, Rathan
   Samala, "Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
   Source Term", arXiv:2510.08134, https://arxiv.org/abs/2510.08134, DOI:
   https://doi.org/10.1016/j.jcp.2026.115100. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08134.StabilityAnalysis
public import Papers.arxiv_2510_08134.CentralScheme
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Stability Region Witnesses, IMEX-RK2 Comparison, and PDE Amplification Bridge

Formalization of the second part of Section 4.2 (Stability Analysis) of S. Sahu, E. Macca, and
R. Samala, *Semi-Implicit Central scheme for Hyperbolic Systems of Balance Laws with Relaxed
Source Term* (`arXiv:2510.08134`, `manuscript.tex`), under standard Lean axioms:
exact real slice `S₁ ∩ ℝ = [-2, 0]`, boundary/interior/complex witnesses (`\eqref{S1}`),
Figure 1(b) (`\label{(fig:s2)}`) strict comparative inclusion of `stabilityRegionS1` inside the
explicit RK2 / IMEX-RK2 stability domain `Dahlquist.stabilityRegion (Dahlquist.expTaylorPoly 2)`
(`{z₁ : ℂ | ‖1 + z₁ + z₁ ^ 2 / 2‖ ≤ 1}`), $A$/$L$-stability and `O(z ^ 3)` vs `O(z ^ 2)` accuracy
of `csEbt2PdeAmp` vs `csEbt2Amp`, and the end-to-end Section 3 → Section 4.2 linear step stability
bridge.

## Main declarations

- **Real interval characterization, witnesses, and Figure 1(b) IMEX-RK2 comparison**:
  `ofReal_mem_stabilityRegionS1_iff`, `zero_mem_stabilityBoundaryS1`,
  `neg_two_mem_stabilityBoundaryS1`, `neg_one_mem_stabilityRegionS1`,
  `neg_one_notMem_stabilityBoundaryS1`, `neg_one_add_half_I_mem_stabilityRegionS1`,
  `I_notMem_stabilityRegionS1`, `neg_one_add_two_I_notMem_stabilityRegionS1`,
  `stabilityRegionS1_subset_explicitRk2`, `stabilityRegionS1_ssubset_explicitRk2`,
  `dahlquist_stabilityRegion_expTaylorPoly_two_eq`,
  `stabilityRegionS1_ssubset_dahlquist_expTaylorPoly_two`.
- **PDE-consistent (`Δt^2 / 2`) amplification, order comparison, and Sec. 3 → 4.2 bridge**:
  `re_nonpos_pdeDenom_ne_zero`, `isAStableAmplification_csEbt2PdeAmp_zero`,
  `tendsto_csEbt2PdeAmp_zero_cobounded`, `differentiableOn_csEbt2PdeAmp`,
  `tendsto_csEbt2PdeAmp_cobounded`, `exists_isMaxOn_imagAxis_csEbt2PdeAmp`,
  `csEbt2PdeAmp_zero_sub_exp_isBigO`, `csEbt2Amp_zero_sub_exp_sub_isBigO`,
  `not_csEbt2Amp_zero_sub_exp_isBigO`, `csEbt2Scalar_const_linear_step_stability`,
  `csEbt2Scalar_const_linear_step_witness`.

## Source correspondence

- `manuscript.tex` (Section 4.2):
  - `\eqref{S1}` and `\partial S_1`: `ofReal_mem_stabilityRegionS1_iff`,
    `zero_mem_stabilityBoundaryS1`, `neg_two_mem_stabilityBoundaryS1`,
    `neg_one_mem_stabilityRegionS1`, `neg_one_notMem_stabilityBoundaryS1`,
    `neg_one_add_half_I_mem_stabilityRegionS1`, `I_notMem_stabilityRegionS1`,
    `neg_one_add_two_I_notMem_stabilityRegionS1`.
  - Figure 1(b) (`\label{(fig:s2)}`, `explicit_parameter.eps`):
    `stabilityRegionS1_subset_explicitRk2`, `stabilityRegionS1_ssubset_explicitRk2`,
    `dahlquist_stabilityRegion_expTaylorPoly_two_eq`,
    `stabilityRegionS1_ssubset_dahlquist_expTaylorPoly_two`.
  - Spatially-constant PDE variant (`\Delta t^2 / 2`) vs `\eqref{27}` (`\Delta t^2 / 4`) and
    Sec. 3 → Sec. 4.2 bridge: `re_nonpos_pdeDenom_ne_zero`,
    `isAStableAmplification_csEbt2PdeAmp_zero`, `tendsto_csEbt2PdeAmp_zero_cobounded`,
    `differentiableOn_csEbt2PdeAmp`, `tendsto_csEbt2PdeAmp_cobounded`,
    `exists_isMaxOn_imagAxis_csEbt2PdeAmp`, `csEbt2PdeAmp_zero_sub_exp_isBigO`,
    `csEbt2Amp_zero_sub_exp_sub_isBigO`, `not_csEbt2Amp_zero_sub_exp_isBigO`,
    `csEbt2Scalar_const_linear_step_stability`, `csEbt2Scalar_const_linear_step_witness`.
-/

public section
namespace Papers.arxiv_2510_08134

open Set
open scoped Topology Filter Asymptotics

/-! ### 1. Exact Real Section `[-2, 0]`, Boundary/Complex Witnesses, and Figure 1(b) -/

section RealIntervalAndWitnesses

private lemma complex_one_sub_imag_ne_zero (t : ℝ) : ((1 : ℂ) - (t : ℂ) * Complex.I) ≠ 0 :=
  fun h ↦ by have hre := congrArg Complex.re h; simp at hre

private lemma csEbt2Amp_imag_two_mul (z₁ : ℂ) (t : ℝ) :
    csEbt2Amp z₁ (((2 * t : ℝ) : ℂ) * Complex.I) =
      (8 * (1 - (t : ℂ) * Complex.I) + 4 * z₁ * (2 + z₁) -
        4 * z₁ * (t : ℂ) * Complex.I * (1 - (t : ℂ) * Complex.I)) /
        (8 * ((1 : ℂ) - (t : ℂ) * Complex.I) ^ 3) := by
  rw [csEbt2Amp_eq_div (re_nonpos_sub_two_ne_zero (by simp)),
    show 2 - (((2 * t : ℝ) : ℂ) * Complex.I) = 2 * ((1 : ℂ) - (t : ℂ) * Complex.I) by
      push_cast; ring]
  push_cast; ring

private lemma csEbt2Amp_ofReal_imag_eq (r t : ℝ) :
    csEbt2Amp (r : ℂ) (((2 * t : ℝ) : ℂ) * Complex.I) =
      (((1 + r + r ^ 2 / 2 - r / 2 * t ^ 2 : ℝ) : ℂ) +
        ((-t * (1 + r / 2) : ℝ) : ℂ) * Complex.I) / ((1 : ℂ) - (t : ℂ) * Complex.I) ^ 3 := by
  rw [csEbt2Amp_imag_two_mul, show (8 * (1 - (t : ℂ) * Complex.I) + 4 * (r : ℂ) * (2 + (r : ℂ)) -
      4 * (r : ℂ) * (t : ℂ) * Complex.I * (1 - (t : ℂ) * Complex.I)) =
      8 * (((1 + r + r ^ 2 / 2 - r / 2 * t ^ 2 : ℝ) : ℂ) +
        ((-t * (1 + r / 2) : ℝ) : ℂ) * Complex.I) from by apply Complex.ext <;> simp [sq] <;> ring]
  field_simp [complex_one_sub_imag_ne_zero t]

private lemma norm_sq_one_sub_ofReal_mul_I (t : ℝ) :
    ‖(1 : ℂ) - (t : ℂ) * Complex.I‖ ^ 2 = 1 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

private lemma norm_sq_ofReal_add_ofReal_mul_I (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- The real slice `S₁ ∩ ℝ` equals the closed interval `[-2, 0]`. -/
theorem ofReal_mem_stabilityRegionS1_iff {r : ℝ} :
    (r : ℂ) ∈ stabilityRegionS1 ↔ r ∈ Set.Icc (-2 : ℝ) 0 := by
  constructor
  · intro hr
    have h0 := (mem_stabilityRegionS1_iff.mp hr) 0 (by simp)
    rw [csEbt2Amp_zero_right, show (1 + (r : ℂ) + (r : ℂ) ^ 2 / 2) =
      ((1 + r + r ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [sq_nonneg (r + 1)] : 0 ≤ 1 + r + r ^ 2 / 2)] at h0
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hr; rw [mem_stabilityRegionS1_iff_imagAxis]; intro y
    have hnorm_le : ‖csEbt2Amp (r : ℂ) (y * Complex.I)‖ ^ 2 ≤ 1 := by
      rw [show (y : ℂ) * Complex.I = (((2 * (y / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        csEbt2Amp_ofReal_imag_eq r (y / 2), norm_div, norm_pow, div_pow, ← pow_mul,
        show 3 * 2 = 2 * 3 by norm_num, pow_mul, norm_sq_one_sub_ofReal_mul_I,
        norm_sq_ofReal_add_ofReal_mul_I, div_le_one (pow_pos (by positivity) 3)]
      have hdiff : (1 + (y / 2) ^ 2) ^ 3 -
          ((1 + r + r ^ 2 / 2 - r / 2 * (y / 2) ^ 2) ^ 2 + (-(y / 2) * (1 + r / 2)) ^ 2) =
          (-(r * (r + 2)) / 4) * ((r + 1) ^ 2 + 3) +
            (y / 2) ^ 2 * ((2 * r ^ 2 * (2 + r) + (4 - r ^ 2) + 4) / 4) +
            (y / 2) ^ 4 * ((12 - r ^ 2) / 4) + (y / 2) ^ 6 := by ring
      have h1 : 0 ≤ (-(r * (r + 2)) / 4) * ((r + 1) ^ 2 + 3) :=
        mul_nonneg (by nlinarith [hr.1, hr.2]) (by positivity)
      have h2 : 0 ≤ (y / 2) ^ 2 * ((2 * r ^ 2 * (2 + r) + (4 - r ^ 2) + 4) / 4) :=
        mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg r, hr.1, hr.2])
      have h3 : 0 ≤ (y / 2) ^ 4 * ((12 - r ^ 2) / 4) :=
        mul_nonneg (by positivity) (by nlinarith [hr.1, hr.2])
      have h4 : 0 ≤ (y / 2) ^ 6 := by positivity
      linarith
    nlinarith [norm_nonneg (csEbt2Amp (r : ℂ) (y * Complex.I))]

/-- `0` lies on the boundary `stabilityBoundaryS1`. -/
theorem zero_mem_stabilityBoundaryS1 : (0 : ℂ) ∈ stabilityBoundaryS1 :=
  mem_stabilityBoundaryS1_iff.mpr
    ⟨fun y ↦ norm_csEbt2Amp_zero_le_one (y * Complex.I) (by simp), 0, by simp⟩

/-- `-2` lies on the boundary `stabilityBoundaryS1`. -/
theorem neg_two_mem_stabilityBoundaryS1 : (-2 : ℂ) ∈ stabilityBoundaryS1 := by
  refine mem_stabilityBoundaryS1_iff.mpr ⟨mem_stabilityRegionS1_iff_imagAxis.mp (by
    simpa using (ofReal_mem_stabilityRegionS1_iff (r := -2)).mpr ⟨le_rfl, by norm_num⟩), 0, ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, csEbt2Amp_zero_right]; norm_num

/-- Real interior witness: `-1 ∈ stabilityRegionS1`. -/
theorem neg_one_mem_stabilityRegionS1 : (-1 : ℂ) ∈ stabilityRegionS1 := by
  simpa using (ofReal_mem_stabilityRegionS1_iff (r := -1)).mpr ⟨by norm_num, by norm_num⟩

/-- Strict interior sharpness: `-1 ∉ stabilityBoundaryS1`. -/
theorem neg_one_notMem_stabilityBoundaryS1 : (-1 : ℂ) ∉ stabilityBoundaryS1 := by
  rw [mem_stabilityBoundaryS1_iff]; rintro ⟨_, y, hy⟩; let t : ℝ := y / 2
  have hlt : ‖csEbt2Amp (-1 : ℂ) (y * Complex.I)‖ ^ 2 < 1 := by
    have hamp := csEbt2Amp_ofReal_imag_eq (-1) t
    rw [show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by norm_num] at hamp
    rw [show (y : ℂ) * Complex.I = (((2 * t : ℝ) : ℂ) * Complex.I) by simp [t]; ring,
      hamp, norm_div, norm_pow, div_pow, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul,
      norm_sq_one_sub_ofReal_mul_I, norm_sq_ofReal_add_ofReal_mul_I, div_lt_one (by positivity)]
    have hdiff : (1 + t ^ 2) ^ 3 - ((1 + (-1 : ℝ) + (-1 : ℝ) ^ 2 / 2 -
        (-1 : ℝ) / 2 * t ^ 2) ^ 2 + (-t * (1 + (-1 : ℝ) / 2)) ^ 2) =
        3 / 4 + 9 / 4 * t ^ 2 + 11 / 4 * t ^ 4 + t ^ 6 := by ring
    linarith [show 0 < 3 / 4 + 9 / 4 * t ^ 2 + 11 / 4 * t ^ 4 + t ^ 6 by positivity]
  rw [hy, one_pow] at hlt; exact lt_irrefl 1 hlt

/-- Non-real complex stability witness: `-1 + (1 / 2) * I ∈ stabilityRegionS1`. -/
theorem neg_one_add_half_I_mem_stabilityRegionS1 :
    (-1 + (1 / 2 : ℝ) * Complex.I) ∈ stabilityRegionS1 := by
  rw [mem_stabilityRegionS1_iff_imagAxis]; intro y; let t : ℝ := y / 2
  have hamp : csEbt2Amp (-1 + (1 / 2 : ℝ) * Complex.I) (y * Complex.I) =
      (((3 + 2 * t + 4 * t ^ 2 : ℝ) : ℂ) + ((-(4 * t + 2 * t ^ 2) : ℝ) : ℂ) * Complex.I) /
        (8 * ((1 : ℂ) - (t : ℂ) * Complex.I) ^ 3) := by
    rw [show (y : ℂ) * Complex.I = (((2 * t : ℝ) : ℂ) * Complex.I) by simp [t]; ring,
      csEbt2Amp_imag_two_mul]; congr 1; apply Complex.ext <;> simp [sq] <;> ring
  have hsq : ‖csEbt2Amp (-1 + (1 / 2 : ℝ) * Complex.I) (y * Complex.I)‖ ^ 2 ≤ 1 := by
    rw [hamp, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, div_pow, mul_pow,
      show (8 : ℝ) ^ 2 = 64 by norm_num, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul,
      norm_sq_one_sub_ofReal_mul_I, norm_sq_ofReal_add_ofReal_mul_I, div_le_one (by positivity)]
    have hdiff : 64 * (1 + t ^ 2) ^ 3 -
        ((3 + 2 * t + 4 * t ^ 2) ^ 2 + (-(4 * t + 2 * t ^ 2)) ^ 2) =
        19 + (t - 6) ^ 2 + t ^ 2 * (131 + (4 * t - 4) ^ 2 + 156 * t ^ 2) + 64 * t ^ 6 := by ring
    linarith [show 0 ≤ 19 + (t - 6) ^ 2 + t ^ 2 * (131 + (4 * t - 4) ^ 2 + 156 * t ^ 2) +
      64 * t ^ 6 by positivity]
  nlinarith [norm_nonneg (csEbt2Amp (-1 + (1 / 2 : ℝ) * Complex.I) (y * Complex.I))]

/-- Figure 1(b) non-membership witness: `I ∉ stabilityRegionS1`. -/
theorem I_notMem_stabilityRegionS1 : Complex.I ∉ stabilityRegionS1 := by
  intro hmem; have h0 := (mem_stabilityRegionS1_iff.mp hmem) 0 (by simp)
  rw [csEbt2Amp_zero_right] at h0
  have hsq : ‖(1 : ℂ) + Complex.I + Complex.I ^ 2 / 2‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.I + Complex.I ^ 2 / 2)]
  rw [show (1 : ℂ) + Complex.I + Complex.I ^ 2 / 2 = ((1 / 2 : ℝ) : ℂ) + (1 : ℝ) * Complex.I by
    apply Complex.ext <;> simp [sq]; norm_num, norm_sq_ofReal_add_ofReal_mul_I] at hsq
  norm_num at hsq

/-- Figure 1(b) non-membership witness: `-1 + 2 * I ∉ stabilityRegionS1`. -/
theorem neg_one_add_two_I_notMem_stabilityRegionS1 :
    (-1 + 2 * Complex.I) ∉ stabilityRegionS1 := by
  intro hmem; have h0 := (mem_stabilityRegionS1_iff.mp hmem) 0 (by simp)
  rw [csEbt2Amp_zero_right, show (1 + (-1 + 2 * Complex.I) + (-1 + 2 * Complex.I) ^ 2 / 2 : ℂ) =
      ((-3 / 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [sq]; norm_num,
    Complex.norm_real, Real.norm_of_nonpos (by norm_num)] at h0
  norm_num at h0

/-- Figure 1(b) comparative enclosure: `stabilityRegionS1` is contained in the stability domain
`{z₁ : ℂ | ‖1 + z₁ + z₁ ^ 2 / 2‖ ≤ 1}` of the second-order explicit Runge–Kutta / IMEX-RK2
explicit stability polynomial. -/
theorem stabilityRegionS1_subset_explicitRk2 :
    stabilityRegionS1 ⊆ {z₁ : ℂ | ‖1 + z₁ + z₁ ^ 2 / 2‖ ≤ 1} := fun _ hz₁ ↦ by
  simpa [csEbt2Amp_zero_right] using (mem_stabilityRegionS1_iff.mp hz₁) 0 (by simp)

/-- Figure 1(b) strict comparative inclusion: `stabilityRegionS1` is a strict subset of the
explicit RK2 / IMEX-RK2 stability domain `{z₁ : ℂ | ‖1 + z₁ + z₁ ^ 2 / 2‖ ≤ 1}`, witnessed by the
Gaussian rational point `z₁ = -1 + (17 / 10) * I` evaluated at `z₂ = -(1 / 2) * I`. -/
theorem stabilityRegionS1_ssubset_explicitRk2 :
    stabilityRegionS1 ⊂ {z₁ : ℂ | ‖1 + z₁ + z₁ ^ 2 / 2‖ ≤ 1} := by
  refine ⟨stabilityRegionS1_subset_explicitRk2, fun hsub ↦ ?_⟩
  let z₁ : ℂ := -1 + ((17 / 10 : ℝ) : ℂ) * Complex.I
  have hrk : z₁ ∈ {z : ℂ | ‖1 + z + z ^ 2 / 2‖ ≤ 1} := by
    change ‖1 + z₁ + z₁ ^ 2 / 2‖ ≤ 1
    rw [show (1 + z₁ + z₁ ^ 2 / 2 : ℂ) = ((-189 / 200 : ℝ) : ℂ) by
      apply Complex.ext <;> simp [z₁, sq]; norm_num,
      Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
    norm_num
  have hmem := (mem_stabilityRegionS1_iff.mp (hsub hrk))
    (((2 * (-1 / 4 : ℝ) : ℝ) : ℂ) * Complex.I) (by simp)
  have hamp : csEbt2Amp z₁ (((2 * (-1 / 4 : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((-901 / 100 : ℝ) : ℂ) + ((23 / 40 : ℝ) : ℂ) * Complex.I) /
        (8 * ((1 : ℂ) - ((-1 / 4 : ℝ) : ℂ) * Complex.I) ^ 3) := by
    rw [csEbt2Amp_imag_two_mul]; congr 1
    apply Complex.ext <;> simp [z₁] <;> norm_num
  have hsq : ‖csEbt2Amp z₁ (((2 * (-1 / 4 : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (csEbt2Amp z₁ (((2 * (-1 / 4 : ℝ) : ℝ) : ℂ) * Complex.I))]
  rw [hamp, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, div_pow, mul_pow,
    show (8 : ℝ) ^ 2 = 64 by norm_num, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul,
    norm_sq_one_sub_ofReal_mul_I, norm_sq_ofReal_add_ofReal_mul_I] at hsq
  norm_num at hsq

/-- The upstream `Dahlquist.stabilityRegion (Dahlquist.expTaylorPoly 2)` carrier coincides
with `{z₁ : ℂ | ‖1 + z₁ + z₁ ^ 2 / 2‖ ≤ 1}`. -/
theorem dahlquist_stabilityRegion_expTaylorPoly_two_eq :
    Dahlquist.stabilityRegion (Dahlquist.expTaylorPoly 2) =
      {z₁ : ℂ | ‖1 + z₁ + z₁ ^ 2 / 2‖ ≤ 1} := by
  rw [Dahlquist.stabilityRegion_def, Dahlquist.expTaylorPoly_def]
  ext z₁
  simp only [Set.mem_ofPred_eq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, div_one]

/-- Figure 1(b) strict comparative inclusion on the upstream `Dahlquist` stability-region
carrier: `stabilityRegionS1 ⊂ Dahlquist.stabilityRegion (Dahlquist.expTaylorPoly 2)`. -/
theorem stabilityRegionS1_ssubset_dahlquist_expTaylorPoly_two :
    stabilityRegionS1 ⊂ Dahlquist.stabilityRegion (Dahlquist.expTaylorPoly 2) := by
  rw [dahlquist_stabilityRegion_expTaylorPoly_two_eq]
  exact stabilityRegionS1_ssubset_explicitRk2

end RealIntervalAndWitnesses

/-! ### 2. PDE-Consistent (`Δt^2 / 2`) Variant, Order Comparison, and Sec. 3 → 4.2 Bridge -/

section PdeComparison

private lemma one_le_norm_sq_pdeDenom {z₂ : ℂ} (hz₂ : z₂.re ≤ 0) :
    1 ≤ ‖1 - z₂ + z₂ ^ 2 / 2‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (1 - z₂ + z₂ ^ 2 / 2).re = 1 - z₂.re + (z₂.re ^ 2 - z₂.im ^ 2) / 2 := by simp [sq]
  have him : (1 - z₂ + z₂ ^ 2 / 2).im = z₂.im * (z₂.re - 1) := by simp [sq]; ring
  rw [hre, him, show (1 - z₂.re + (z₂.re ^ 2 - z₂.im ^ 2) / 2) *
        (1 - z₂.re + (z₂.re ^ 2 - z₂.im ^ 2) / 2) +
      z₂.im * (z₂.re - 1) * (z₂.im * (z₂.re - 1)) =
      (1 - z₂.re + z₂.re ^ 2 / 2) ^ 2 + z₂.im ^ 2 * (z₂.re ^ 2 / 2 - z₂.re) +
        z₂.im ^ 4 / 4 by ring]
  have h1 : 1 ≤ (1 - z₂.re + z₂.re ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg z₂.re]
  have h2 : 0 ≤ z₂.im ^ 2 * (z₂.re ^ 2 / 2 - z₂.re) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg z₂.re])
  have h3 : 0 ≤ z₂.im ^ 4 / 4 := by positivity
  linarith

private lemma norm_pdeDenom_lb {z₂ : ℂ} (hz₂ : 6 ≤ ‖z₂‖) :
    ‖z₂‖ ^ 2 / 4 ≤ ‖1 - z₂ + z₂ ^ 2 / 2‖ := by
  have h1 := norm_sub_norm_le (z₂ ^ 2 / 2) (z₂ - 1)
  rw [show z₂ ^ 2 / 2 - (z₂ - 1) = 1 - z₂ + z₂ ^ 2 / 2 from by ring,
    norm_div, norm_pow, Complex.norm_ofNat] at h1
  have h2 : ‖z₂ - 1‖ ≤ ‖z₂‖ + 1 := by simpa [norm_one] using norm_sub_le z₂ (1 : ℂ)
  nlinarith

/-- On the closed left half-plane `z₂.re ≤ 0`, `1 - z₂ + z₂ ^ 2 / 2 ≠ 0`. -/
theorem re_nonpos_pdeDenom_ne_zero {z₂ : ℂ} (hz₂ : z₂.re ≤ 0) :
    1 - z₂ + z₂ ^ 2 / 2 ≠ 0 := fun h ↦ by
  have h1 := one_le_norm_sq_pdeDenom hz₂
  rw [h, norm_zero, zero_pow two_ne_zero] at h1; norm_num at h1

/-- `csEbt2PdeAmp 0` is $A$-stable in the sense of `Dahlquist.IsAStableAmplification`. -/
theorem isAStableAmplification_csEbt2PdeAmp_zero :
    Dahlquist.IsAStableAmplification (csEbt2PdeAmp 0) := by
  rw [Dahlquist.isAStableAmplification_iff]; intro z₂ hz₂
  rw [csEbt2PdeAmp_zero_left, norm_inv]
  have hsq : 1 ≤ ‖1 - z₂ + z₂ ^ 2 / 2‖ ^ 2 := one_le_norm_sq_pdeDenom hz₂
  exact inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (1 - z₂ + z₂ ^ 2 / 2)])

/-- `csEbt2PdeAmp 0` vanishes at infinity (`L`-stability). -/
theorem tendsto_csEbt2PdeAmp_zero_cobounded :
    Filter.Tendsto (csEbt2PdeAmp 0) (Bornology.cobounded ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hzero : Filter.Tendsto (fun z₂ : ℂ ↦ 4 / ‖z₂‖ ^ 2) (Bornology.cobounded ℂ) (𝓝 0) := by
    have hinv : Filter.Tendsto (fun z₂ : ℂ ↦ ‖z₂‖⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
    simpa [sq, div_eq_mul_inv, mul_inv] using tendsto_const_nhds.mul (hinv.mul hinv)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_cobounded_le_norm 6] with z₂ (hz₂ : 6 ≤ ‖z₂‖)
  rw [csEbt2PdeAmp_zero_left, norm_inv]
  calc ‖1 - z₂ + z₂ ^ 2 / 2‖⁻¹ ≤ (‖z₂‖ ^ 2 / 4)⁻¹ :=
        inv_anti₀ (by nlinarith) (norm_pdeDenom_lb hz₂)
    _ = 4 / ‖z₂‖ ^ 2 := by ring

/-- For every fixed `z₁ : ℂ`, `csEbt2PdeAmp z₁` is complex-differentiable on `{z₂ | z₂.re ≤ 0}`. -/
theorem differentiableOn_csEbt2PdeAmp :
    ∀ z₁ : ℂ, DifferentiableOn ℂ (csEbt2PdeAmp z₁) {z₂ : ℂ | z₂.re ≤ 0} := fun z₁ ↦ by
  have hnum : DifferentiableOn ℂ
      (fun z₂ : ℂ ↦ 1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / 2) {z₂ : ℂ | z₂.re ≤ 0} :=
    (((differentiableOn_const 1).add ((differentiableOn_const z₁).mul
      ((differentiableOn_const (2 + z₁)).div ((differentiableOn_const 2).sub differentiableOn_id)
        fun _ hz₂ ↦ sub_ne_zero.mpr (re_nonpos_sub_two_ne_zero hz₂).symm))).sub
      (((differentiableOn_const z₁).mul differentiableOn_id).div_const 2))
  have hden : DifferentiableOn ℂ (fun z₂ : ℂ ↦ (1 - z₂ + z₂ ^ 2 / 2)⁻¹)
      {z₂ : ℂ | z₂.re ≤ 0} :=
    DifferentiableOn.inv (((differentiableOn_const 1).sub differentiableOn_id).add
      ((differentiableOn_id.pow 2).div_const 2)) fun _ hz₂ ↦ re_nonpos_pdeDenom_ne_zero hz₂
  exact (hnum.mul hden).congr fun z₂ _ ↦ csEbt2PdeAmp_def z₁ z₂

/-- For every fixed `z₁ : ℂ`, `csEbt2PdeAmp z₁ z₂ → 0` as `z₂ → ∞`. -/
theorem tendsto_csEbt2PdeAmp_cobounded :
    ∀ z₁ : ℂ, Filter.Tendsto (csEbt2PdeAmp z₁) (Bornology.cobounded ℂ) (𝓝 0) := fun z₁ ↦ by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hzero : Filter.Tendsto
      (fun z₂ : ℂ ↦ (4 * (1 / 6 + ‖z₁‖ * ‖2 + z₁‖ / 24 + ‖z₁‖ / ‖(2 : ℂ)‖)) / ‖z₂‖)
      (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_cobounded_le_norm 6] with z₂ (hz₂ : 6 ≤ ‖z₂‖)
  have hinv_le : ‖(1 - z₂ + z₂ ^ 2 / 2)⁻¹‖ ≤ 4 / ‖z₂‖ ^ 2 := by
    rw [norm_inv]
    calc ‖1 - z₂ + z₂ ^ 2 / 2‖⁻¹ ≤ (‖z₂‖ ^ 2 / 4)⁻¹ :=
          inv_anti₀ (by nlinarith) (norm_pdeDenom_lb hz₂)
      _ = 4 / ‖z₂‖ ^ 2 := by ring
  calc ‖csEbt2PdeAmp z₁ z₂‖
        = ‖1 + z₁ * ((2 + z₁) / (2 - z₂)) - z₁ * z₂ / 2‖ *
            ‖(1 - z₂ + z₂ ^ 2 / 2)⁻¹‖ := by rw [csEbt2PdeAmp_def, norm_mul]
    _ ≤ ((1 / 6 + ‖z₁‖ * ‖2 + z₁‖ / 24 + ‖z₁‖ / ‖(2 : ℂ)‖) * ‖z₂‖) * (4 / ‖z₂‖ ^ 2) :=
          mul_le_mul (norm_amp_num_le (k := 2) z₁ z₂ hz₂) hinv_le (norm_nonneg _) (by positivity)
    _ = (4 * (1 / 6 + ‖z₁‖ * ‖2 + z₁‖ / 24 + ‖z₁‖ / ‖(2 : ℂ)‖)) / ‖z₂‖ := by
          have hz_ne : ‖z₂‖ ≠ 0 := by linarith
          field_simp [hz_ne]

/-- Imaginary-axis maximum modulus principle for `csEbt2PdeAmp`. -/
theorem exists_isMaxOn_imagAxis_csEbt2PdeAmp :
    ∀ z₁ : ℂ, ∃ y₀ : ℝ, ∀ z₂ : ℂ, z₂.re ≤ 0 →
      ‖csEbt2PdeAmp z₁ z₂‖ ≤ ‖csEbt2PdeAmp z₁ (y₀ * Complex.I)‖ := fun z₁ ↦
  exists_isMaxOn_imagAxis_of_differentiableOn_lhp
    (differentiableOn_csEbt2PdeAmp z₁) (tendsto_csEbt2PdeAmp_cobounded z₁)

private lemma quad_exp_taylor_isBigO :
    (fun z : ℂ ↦ (1 + z + z ^ 2 / 2) - Complex.exp z) =O[𝓝 0] (fun z ↦ z ^ 3) := by
  refine (Complex.exp_sub_sum_range_isBigO_pow 3).neg_left.congr_left fun z ↦ ?_
  rw [show (3 : ℕ) = 1 + 1 + 1 by rfl]; simp [Finset.sum_range_succ]

private lemma norm_one_sub_add_quad_lb {z : ℂ} (hz : ‖z‖ < 1 / 2) (k : ℝ) (hk : 0 < k) :
    1 - (1 / 2 + 1 / (4 * k)) ≤ ‖1 - z + z ^ 2 / (k : ℂ)‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) (z - z ^ 2 / (k : ℂ))
  rw [show (1 : ℂ) - (z - z ^ 2 / (k : ℂ)) = 1 - z + z ^ 2 / (k : ℂ) from by ring, norm_one] at h1
  have h2 := norm_sub_le z (z ^ 2 / (k : ℂ))
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le] at h2
  have hsq : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hdiv : ‖z‖ ^ 2 / k ≤ 1 / (4 * k) := by
    rw [show 1 / (4 * k) = (1 / 4 : ℝ) / k from by ring]; exact div_le_div_of_nonneg_right hsq hk.le
  linarith

/-- Along `z₁ = 0`, `csEbt2PdeAmp 0 z` achieves second-order accuracy (`O(z ^ 3)` remainder
against `Complex.exp z`). -/
theorem csEbt2PdeAmp_zero_sub_exp_isBigO :
    (fun z : ℂ ↦ csEbt2PdeAmp 0 z - Complex.exp z) =O[𝓝 0] (fun z ↦ z ^ 3) := by
  have hrat : (fun z : ℂ ↦ csEbt2PdeAmp 0 z - (1 + z + z ^ 2 / 2)) =O[𝓝 0] (fun z ↦ z ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (1 / 3) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hden_lb : (3 / 8 : ℝ) ≤ ‖1 - z + z ^ 2 / 2‖ := by
      have hlb := norm_one_sub_add_quad_lb hz 2 two_pos; norm_num at hlb ⊢; exact hlb
    have hden_ne : (1 - z + z ^ 2 / 2 : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_lb)
    have hdiff : csEbt2PdeAmp 0 z - (1 + z + z ^ 2 / 2) =
        (-(z ^ 4 / 4)) / (1 - z + z ^ 2 / 2) := by
      rw [csEbt2PdeAmp_zero_left, eq_div_iff hden_ne, sub_mul, inv_mul_cancel₀ hden_ne]; ring
    rw [hdiff, norm_div, norm_neg, norm_div, Complex.norm_ofNat, norm_pow, norm_pow]
    calc ‖z‖ ^ 4 / 4 / ‖1 - z + z ^ 2 / 2‖
          ≤ (‖z‖ ^ 4 / 4) / (3 / 8) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_lb
      _ = (2 / 3 * ‖z‖) * ‖z‖ ^ 3 := by ring
      _ ≤ (1 / 3) * ‖z‖ ^ 3 := by gcongr; linarith
  exact (hrat.add quad_exp_taylor_isBigO).congr_left fun z ↦ by ring

/-- Along `z₁ = 0`, `csEbt2Amp 0 z` has a nonvanishing quadratic error term `(1 / 4) * z ^ 2`
relative to `Complex.exp z`. -/
theorem csEbt2Amp_zero_sub_exp_sub_isBigO :
    (fun z : ℂ ↦ csEbt2Amp 0 z - Complex.exp z - (1 / 4 : ℂ) * z ^ 2) =O[𝓝 0]
      (fun z ↦ z ^ 3) := by
  have hrat : (fun z : ℂ ↦ csEbt2Amp 0 z - (1 + z + (3 / 4 : ℂ) * z ^ 2)) =O[𝓝 0]
      (fun z ↦ z ^ 3) := by
    refine Asymptotics.IsBigO.of_bound (19 / 14) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hden_lb : (7 / 16 : ℝ) ≤ ‖1 - z + z ^ 2 / 4‖ := by
      have hlb := norm_one_sub_add_quad_lb hz 4 (by norm_num); norm_num at hlb ⊢; exact hlb
    have hden_ne : (1 - z + z ^ 2 / 4 : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_lb)
    have hdiff : csEbt2Amp 0 z - (1 + z + (3 / 4 : ℂ) * z ^ 2) =
        (z ^ 3 * (1 / 2 - (3 / 16 : ℂ) * z)) / (1 - z + z ^ 2 / 4) := by
      rw [csEbt2Amp_zero_left, eq_div_iff hden_ne, sub_mul, inv_mul_cancel₀ hden_ne]; ring
    have hlin_le : ‖(1 / 2 : ℂ) - (3 / 16 : ℂ) * z‖ ≤ 19 / 32 := by
      have htri := norm_sub_le (1 / 2 : ℂ) ((3 / 16 : ℂ) * z)
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, norm_mul,
        show ‖(3 / 16 : ℂ)‖ = 3 / 16 by norm_num] at htri; linarith
    rw [hdiff, norm_div, norm_mul, norm_pow]
    calc ‖z‖ ^ 3 * ‖(1 / 2 : ℂ) - (3 / 16 : ℂ) * z‖ / ‖1 - z + z ^ 2 / 4‖
          ≤ (‖z‖ ^ 3 * (19 / 32)) / (7 / 16) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlin_le (by positivity))
              (by norm_num) hden_lb
      _ = (19 / 14) * ‖z‖ ^ 3 := by ring
  exact (hrat.add quad_exp_taylor_isBigO).congr_left fun z ↦ by ring

/-- Sharpness witness: `csEbt2Amp 0 z - Complex.exp z` is not `O(z ^ 3)` at `0`. -/
theorem not_csEbt2Amp_zero_sub_exp_isBigO :
    ¬ ((fun z : ℂ ↦ csEbt2Amp 0 z - Complex.exp z) =O[𝓝 0] (fun z ↦ z ^ 3)) := by
  intro hO
  obtain ⟨C, hC⟩ := ((hO.sub csEbt2Amp_zero_sub_exp_sub_isBigO).congr_left
    fun z ↦ by ring : (fun z : ℂ ↦ (1 / 4 : ℂ) * z ^ 2) =O[𝓝 0] (fun z ↦ z ^ 3)).bound
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually hC)
  let m : ℕ := max N (Nat.ceil (4 * max C 0) + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hbound := hN m (le_max_left _ _)
  have hz_norm : ‖((1 / ((m : ℝ) + 1) : ℝ) : ℂ)‖ = 1 / ((m : ℝ) + 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, norm_pow, norm_pow, hz_norm, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num] at hbound
  have hdiv := div_le_div_of_nonneg_right hbound
    (by positivity : (0 : ℝ) < (1 / ((m : ℝ) + 1)) ^ 2).le
  have hmul : (1 / 4 : ℝ) ≤ C * (1 / ((m : ℝ) + 1)) := by
    calc (1 / 4 : ℝ) = (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) ^ 2 / (1 / ((m : ℝ) + 1)) ^ 2 := by
          field_simp
      _ ≤ C * (1 / ((m : ℝ) + 1)) ^ 3 / (1 / ((m : ℝ) + 1)) ^ 2 := hdiv
      _ = C * (1 / ((m : ℝ) + 1)) := by field_simp
  rw [mul_one_div, le_div_iff₀ hm_pos] at hmul
  have hreal : (Nat.ceil (4 * max C 0) : ℝ) + 1 ≤ m := by exact_mod_cast le_max_right N _
  linarith [Nat.le_ceil (4 * max C 0), le_max_left C 0]

/-- End-to-end PDE-to-ODE stability bridge: on a spatially constant linear scalar
balance law `f = 0`, `g u = lam₂ * u`, `ε = 1`, any constant-grid CS-EBT2 step is governed by
`csEbt2PdeAmp 0 (lam₂ * dt)` and contracts in modulus whenever `lam₂ * dt ≤ 0`. -/
theorem csEbt2Scalar_const_linear_step_stability {lam₂ dt dx u₀ uPred uNext : ℝ}
    (hlam : lam₂ * dt ≤ 0)
    (hp : IsCsEbt2ScalarPredictor 0 (fun u ↦ lam₂ * u) 1 dt dx u₀ u₀ u₀ uPred)
    (hc : IsCsEbt2ScalarCorrector 0 (fun u ↦ lam₂ * u) (fun _ ↦ lam₂) 1 dt dx
      u₀ u₀ 0 0 uPred uPred uNext) :
    (uNext : ℂ) = csEbt2PdeAmp 0 ((lam₂ * dt : ℝ) : ℂ) * (u₀ : ℂ) ∧
      ‖(uNext : ℂ)‖ ≤ ‖(u₀ : ℂ)‖ := by
  have hg_diff : DifferentiableAt ℝ (fun u : ℝ ↦ lam₂ * u) u₀ :=
    (differentiable_const lam₂ |>.mul differentiable_id) u₀
  have hderiv : deriv (fun u : ℝ ↦ lam₂ * u) = fun _ ↦ lam₂ := by ext u; simp
  have hp_ode := (isCsEbt2ScalarPredictor_const_iff_ode 0 (fun u ↦ lam₂ * u) 1 dt dx u₀ uPred).mp hp
  have hc_ode := (isCsEbt2ScalarCorrector_const_iff_odePde 0 1 dt dx hg_diff).mp (hderiv ▸ hc)
  have hz0 : (0 : ℝ → ℝ) = fun y ↦ (0 : ℝ) * y := funext fun y ↦ (zero_mul y).symm
  have hglin : (fun y : ℝ ↦ (1 : ℝ)⁻¹ * (lam₂ * y)) = fun y ↦ lam₂ * y := funext fun y ↦ by simp
  rw [hz0, hglin] at hp_ode hc_ode
  have hz_re : ((lam₂ * dt : ℝ) : ℂ).re ≤ 0 := by simpa using hlam
  have heq : (uNext : ℂ) = csEbt2PdeAmp 0 ((lam₂ * dt : ℝ) : ℂ) * (u₀ : ℂ) := by
    simpa using csEbt2PdeAmp_of_isCsEbt2Ode_real hp_ode hc_ode
      (fun h ↦ re_nonpos_sub_two_ne_zero hz_re (by exact_mod_cast h))
      (fun h ↦ re_nonpos_pdeDenom_ne_zero hz_re (by exact_mod_cast h))
  refine ⟨heq, ?_⟩
  have hamp : ‖csEbt2PdeAmp 0 ((lam₂ * dt : ℝ) : ℂ)‖ ≤ 1 :=
    (Dahlquist.isAStableAmplification_iff.mp isAStableAmplification_csEbt2PdeAmp_zero) _ hz_re
  calc ‖(uNext : ℂ)‖ = ‖csEbt2PdeAmp 0 ((lam₂ * dt : ℝ) : ℂ)‖ * ‖(u₀ : ℂ)‖ := by rw [heq, norm_mul]
    _ ≤ 1 * ‖(u₀ : ℂ)‖ := mul_le_mul_of_nonneg_right hamp (norm_nonneg _)
    _ = ‖(u₀ : ℂ)‖ := one_mul _

/-- Non-vacuity witness for `csEbt2Scalar_const_linear_step_stability` (`lam₂ = -1`, `dt = 1`). -/
theorem csEbt2Scalar_const_linear_step_witness :
    IsCsEbt2ScalarPredictor 0 (fun u ↦ -1 * u) 1 1 1 1 1 1 (2 / 3) ∧
      IsCsEbt2ScalarCorrector 0 (fun u ↦ -1 * u) (fun _ ↦ -1) 1 1 1
        1 1 0 0 (2 / 3) (2 / 3) (2 / 5) ∧
      ‖((2 / 5 : ℝ) : ℂ)‖ ≤ ‖(1 : ℂ)‖ := by
  refine ⟨by simp; norm_num, by simp [csEbt2SourceApprox_def]; norm_num, by norm_num⟩

end PdeComparison

end Papers.arxiv_2510_08134
