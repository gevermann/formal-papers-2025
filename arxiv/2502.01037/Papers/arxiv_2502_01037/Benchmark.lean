module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Junyong Eom, Gen Nakamura, Goro
   Nishimura, "Direct inversion scheme of time-domain fluorescence diffuse optical tomography by
   asymptotic analysis of peak time", arXiv:2502.01037, https://arxiv.org/abs/2502.01037.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01037.ForwardModel
public import Papers.arxiv_2502_01037.LargeLifetimePeak
public import Papers.arxiv_2502_01037.InversionScheme

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Biological-Tissue Parameters, Time-Jitter Model, and Benchmark Non-Vacuity

Formalization of the Section 3 biological-tissue parameters (`\eqref{phys_para}`) and the Section 5
time-jitter perturbation model (`\eqref{noisydata_add}`), relative reconstruction error
(`\eqref{equ_relerr_xc}`), zero-noise recovery, and joint benchmark non-vacuity and
large-lifetime-condition verification for Examples 5.1 and 5.2 from Chen, Eom, Nakamura, and
Nishimura (`arXiv:2502.01037`, CC BY 4.0) in Lean with standard Lean axioms.

## Source correspondence & errata (`arXiv.tex`)

- Section 3 (`\eqref{phys_para}`, lines 648–652): `tissueSpeed`, `tissueDiffusion`,
  `tissueAbsorption`, `tissueBoundaryCoeff`, `tissueParams_pos`.
- Section 5 (`\eqref{noisydata_add}`, `\eqref{equ_relerr_xc}`, Examples 5.1 & 5.2, lines 884–976):
  `noisyPeakTime`, `noisyPeakTime_zero_noise`, `abs_noisyPeakTime_sub_le`, `relReconError`,
  `relReconError_nonneg`, `relReconError_self`, `relReconError_noisyPeakTime_zero`,
  `benchmarkTarget20`, `benchmarkTarget30`, `benchmarkDetector`, `benchmarkSource`, and
  `benchmark_tissue_nonvacuity_and_recovery`.
- Minor source typo: in Section 5 line 961, the prose writes `x_c = (10, 10, 30)` while Table 4
  (line 970) reconstructs `x_c = (8, 7, 30)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_01037

/-! ### Section 3 & Section 5: Biological-tissue parameters, jitter, and benchmark non-vacuity -/

/-- Typical biological-tissue light speed `v = 0.219 mm/ps` (`\eqref{phys_para}`). -/
def tissueSpeed : ℝ := 0.219

/-- Typical biological-tissue diffusion coefficient `D = 1 / 3 mm` (`\eqref{phys_para}`). -/
def tissueDiffusion : ℝ := 1 / 3

/-- Typical biological-tissue absorption coefficient `μ_a = 0.1 mm⁻¹` (`\eqref{phys_para}`). -/
def tissueAbsorption : ℝ := 0.1

/-- Typical biological-tissue Robin boundary coefficient `β = 0.5493 mm⁻¹` (`\eqref{phys_para}`). -/
def tissueBoundaryCoeff : ℝ := 0.5493

/-- Positivity of the biological-tissue parameters in `\eqref{phys_para}`. -/
theorem tissueParams_pos :
    0 < tissueSpeed ∧ 0 < tissueDiffusion ∧ 0 < tissueAbsorption ∧
      0 < tissueBoundaryCoeff ∧ 0 < absorptionRate tissueSpeed tissueAbsorption := by
  rw [absorptionRate_def]
  dsimp [tissueSpeed, tissueDiffusion, tissueAbsorption, tissueBoundaryCoeff]
  norm_num

/-- Multiplicative uniform time-jitter perturbation
`t_{peak}^\delta := (1 + \hat\delta (2 u - 1)) t_{peak}` (`\eqref{noisydata_add}`). -/
def noisyPeakTime (δhat u tPeak : ℝ) : ℝ :=
  (1 + δhat * (2 * u - 1)) * tPeak

/-- Defining formula for `noisyPeakTime`. -/
theorem noisyPeakTime_def (δhat u tPeak : ℝ) :
    noisyPeakTime δhat u tPeak = (1 + δhat * (2 * u - 1)) * tPeak := by rfl

/-- Evaluation lemma for `noisyPeakTime`. -/
@[simp, grind =]
theorem noisyPeakTime_apply (δhat u tPeak : ℝ) :
    noisyPeakTime δhat u tPeak = (1 + δhat * (2 * u - 1)) * tPeak := by rfl

/-- At zero noise level `\hat\delta = 0`, `noisyPeakTime` equals `tPeak`. -/
@[grind =]
theorem noisyPeakTime_zero_noise (u tPeak : ℝ) : noisyPeakTime 0 u tPeak = tPeak := by
  simp

/-- Relative perturbation bound `|noisyPeakTime δhat u tPeak - tPeak| ≤ δhat * tPeak` for
`δhat ≥ 0`, `u ∈ [0, 1]`, and `tPeak ≥ 0`. -/
theorem abs_noisyPeakTime_sub_le {δhat u tPeak : ℝ} (hδ : 0 ≤ δhat) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ht : 0 ≤ tPeak) : |noisyPeakTime δhat u tPeak - tPeak| ≤ δhat * tPeak := by
  rw [noisyPeakTime_def, show (1 + δhat * (2 * u - 1)) * tPeak - tPeak =
    (δhat * (2 * u - 1)) * tPeak by ring, abs_mul, abs_mul, abs_of_nonneg hδ, abs_of_nonneg ht]
  have habs_u : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc δhat * |2 * u - 1| * tPeak
      ≤ δhat * 1 * tPeak :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_u hδ) ht
    _ = δhat * tPeak := by ring

/-- Relative target reconstruction error `RelErr = ‖x_c - x_c^{inv}‖ / ‖x_c‖`
(`\eqref{equ_relerr_xc}`). -/
def relReconError (xc xcInv : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖xc - xcInv‖ / ‖xc‖

/-- Defining formula for `relReconError`. -/
theorem relReconError_def (xc xcInv : EuclideanSpace ℝ (Fin 3)) :
    relReconError xc xcInv = ‖xc - xcInv‖ / ‖xc‖ := by rfl

/-- Evaluation lemma for `relReconError`. -/
@[simp, grind =]
theorem relReconError_apply (xc xcInv : EuclideanSpace ℝ (Fin 3)) :
    relReconError xc xcInv = ‖xc - xcInv‖ / ‖xc‖ := by rfl

/-- `relReconError` is always nonnegative. -/
theorem relReconError_nonneg (xc xcInv : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ relReconError xc xcInv := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact recovery yields zero relative reconstruction error. -/
@[grind =]
theorem relReconError_self (xc : EuclideanSpace ℝ (Fin 3)) :
    relReconError xc xc = 0 := by simp

/-- Under zero time jitter (`\hat\delta = 0`), three-S-D-pair sphere-radius reconstruction achieves
zero relative reconstruction error. -/
theorem relReconError_noisyPeakTime_zero {v D : ℝ} (hv : 0 < v) (hD : 0 < D)
    {xd xs xc : EuclideanSpace ℝ (Fin 3)} (hxd : xd ∈ boundaryPlane) (hxs : xs ∈ boundaryPlane)
    (hxc : xc ∈ upperHalfSpace) {θ₁ θ₂ : ℝ} (hortho : Real.cos (θ₁ - θ₂) = 0) :
    let r := sphereRadius v D (distParam v D xd xs xc) xd xs
    let p₁ := shiftedPair xd xs r θ₁
    let p₂ := shiftedPair xd xs r θ₂
    let r₁ := sphereRadius v D (distParam v D p₁.1 p₁.2 xc) p₁.1 p₁.2
    let r₂ := sphereRadius v D (distParam v D p₂.1 p₂.2 xc) p₂.1 p₂.2
    relReconError xc (reconstructTarget xd xs θ₁ θ₂ r r₁ r₂) = 0 := by
  intro r p₁ p₂ r₁ r₂
  rw [reconstructTarget_eq_target hv hD hxd hxs hxc hortho, relReconError_self]

/-- Benchmark target location `(8, 7, 20)` in Examples 5.1 and 5.2 (lines 903 and 940). -/
def benchmarkTarget20 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![8, 7, 20]

/-- Benchmark target location `(8, 7, 30)` in Examples 5.1 and 5.2 (lines 903 and 940). -/
def benchmarkTarget30 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![8, 7, 30]

/-- Initial benchmark detector location `(14, 10, 0)` in Section 3 and Examples 5.1–5.2. -/
def benchmarkDetector : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![14, 10, 0]

/-- Initial benchmark source location `(6, 10, 0)` in Section 3 and Examples 5.1–5.2. -/
def benchmarkSource : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![6, 10, 0]

private lemma benchmark_largeLifetimeCondition_of_dist_sq_lt
    {xc xd' xs' : EuclideanSpace ℝ (Fin 3)}
    (hdist : ‖xd' - xc‖ ^ 2 + ‖xs' - xc‖ ^ 2 < 8000) :
    LargeLifetimeCondition (absorptionRate tissueSpeed tissueAbsorption)
      (distParam tissueSpeed tissueDiffusion xd' xs' xc) 1000 := by
  set v := tissueSpeed
  set D := tissueDiffusion
  set k := absorptionRate v tissueAbsorption
  rw [largeLifetimeCondition_iff]
  have hk_val : k = 219 / 10000 := by
    dsimp [k]; rw [absorptionRate_def]
    dsimp [v, tissueSpeed, tissueAbsorption]; norm_num
  have hvd_val : v * D = 73 / 1000 := by
    dsimp [v, D, tissueSpeed, tissueDiffusion]; norm_num
  refine ⟨by rw [hk_val]; norm_num, ?_⟩
  have hκ_gt : (1 / 50 : ℝ) < k - (1000 : ℝ)⁻¹ := by rw [hk_val]; norm_num
  have hκ_pos : 0 < k - (1000 : ℝ)⁻¹ := by linarith only [hκ_gt]
  have hκ_rpow : (k - (1000 : ℝ)⁻¹) ^ (-(3 / 4 : ℝ)) ≤ 19 := by
    have h1 : (k - (1000 : ℝ)⁻¹) ^ (-(3 / 4 : ℝ)) ≤ (1 / 50 : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hκ_gt.le (by norm_num)
    have h2 : ((1 / 50 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ 19 ^ 4 := by
      rw [← Real.rpow_natCast ((1 / 50 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    have hnn : 0 ≤ (1 / 50 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hsq : ((1 / 50 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 ≤ 19 ^ 2 := by
      nlinarith only [h2, sq_nonneg (((1 / 50 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2)]
    nlinarith only [h1, hsq, hnn]
  let lam := distParam v D xd' xs' xc
  have hlam_sq : lam ^ 2 < 55000 := by
    dsimp [lam]
    rw [distParam_sq (by dsimp [v, tissueSpeed]; norm_num)
      (by dsimp [D, tissueDiffusion]; norm_num), mul_assoc, hvd_val, div_lt_iff₀ (by norm_num)]
    linarith only [hdist]
  have hlam_rpow : lam ^ (1 / 2 : ℝ) ≤ 16 := by
    have hlam_le256 : lam ≤ 256 := by
      have : lam ^ 2 ≤ 256 ^ 2 := by linarith only [hlam_sq]
      nlinarith only [this, distParam_nonneg v D xd' xs' xc]
    have h4 : lam ^ (1 / 2 : ℝ) ≤ (256 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (distParam_nonneg v D xd' xs' xc) hlam_le256 (by norm_num)
    have h5 : ((256 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 256 := by
      rw [← Real.rpow_natCast ((256 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith only [h4, h5, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 256) (1 / 2 : ℝ)]
  have hpi : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith only [Real.pi_lt_four]
  have hnn_κ : 0 ≤ (k - (1000 : ℝ)⁻¹) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg hκ_pos.le _
  have hnn_lam : 0 ≤ lam ^ (1 / 2 : ℝ) := Real.rpow_nonneg (distParam_nonneg v D xd' xs' xc) _
  have hprod1 : Real.sqrt Real.pi * (k - (1000 : ℝ)⁻¹) ^ (-(3 / 4 : ℝ)) < 38 := by
    by_cases hκ0 : (k - (1000 : ℝ)⁻¹) ^ (-(3 / 4 : ℝ)) = 0
    · rw [hκ0, mul_zero]; norm_num
    · have hκ_pos' : 0 < (k - (1000 : ℝ)⁻¹) ^ (-(3 / 4 : ℝ)) :=
        lt_of_le_of_ne hnn_κ (Ne.symm hκ0)
      calc Real.sqrt Real.pi * (k - (1000 : ℝ)⁻¹) ^ (-(3 / 4 : ℝ))
          < 2 * (k - (1000 : ℝ)⁻¹) ^ (-(3 / 4 : ℝ)) := mul_lt_mul_of_pos_right hpi hκ_pos'
        _ ≤ 2 * 19 := mul_le_mul_of_nonneg_left hκ_rpow zero_le_two
        _ = 38 := by norm_num
  have hprod2 : Real.sqrt Real.pi * (k - (1000 : ℝ)⁻¹) ^ (-(3 / 4 : ℝ)) * lam ^ (1 / 2 : ℝ) ≤
      38 * 16 :=
    mul_le_mul hprod1.le hlam_rpow hnn_lam (by norm_num)
  linarith only [hprod2]

/-- Joint non-vacuity and exact noise-free geometric recovery for the biological-tissue
parameters (`\eqref{phys_para}`), initial S-D pair `{(14, 10, 0), (6, 10, 0)}`, orthogonal axes
`θ₁ = 0, θ₂ = π / 2`, and targets `(8, 7, 20)` and `(8, 7, 30)` in Examples 5.1 and 5.2. -/
theorem benchmark_tissue_nonvacuity_and_recovery :
    let v := tissueSpeed
    let D := tissueDiffusion
    let k := absorptionRate v tissueAbsorption
    let xd := benchmarkDetector
    let xs := benchmarkSource
    0 < v ∧ 0 < D ∧ 0 < k ∧ 0 < tissueBoundaryCoeff ∧
      xd ∈ boundaryPlane ∧ xs ∈ boundaryPlane ∧
      benchmarkTarget20 ∈ upperHalfSpace ∧ benchmarkTarget30 ∈ upperHalfSpace ∧
      (∀ xc ∈ ({benchmarkTarget20, benchmarkTarget30} : Set (EuclideanSpace ℝ (Fin 3))),
        let r := sphereRadius v D (distParam v D xd xs xc) xd xs
        let p₁ := shiftedPair xd xs r 0
        let p₂ := shiftedPair xd xs r (Real.pi / 2)
        let r₁ := sphereRadius v D (distParam v D p₁.1 p₁.2 xc) p₁.1 p₁.2
        let r₂ := sphereRadius v D (distParam v D p₂.1 p₂.2 xc) p₂.1 p₂.2
        LargeLifetimeCondition k (distParam v D xd xs xc) 1000 ∧
          LargeLifetimeCondition k (distParam v D p₁.1 p₁.2 xc) 1000 ∧
          LargeLifetimeCondition k (distParam v D p₂.1 p₂.2 xc) 1000 ∧
          reconstructTarget xd xs 0 (Real.pi / 2) r r₁ r₂ = xc ∧
          relReconError xc (reconstructTarget xd xs 0 (Real.pi / 2) r r₁ r₂) = 0) := by
  intro v D k xd xs
  obtain ⟨hv, hD, hμa, hβ, hk⟩ := tissueParams_pos
  have hxd : xd ∈ boundaryPlane := by simp [xd, benchmarkDetector, mem_boundaryPlane_iff]
  have hxs : xs ∈ boundaryPlane := by simp [xs, benchmarkSource, mem_boundaryPlane_iff]
  have h20 : benchmarkTarget20 ∈ upperHalfSpace := by
    simp [benchmarkTarget20]
  have h30 : benchmarkTarget30 ∈ upperHalfSpace := by
    simp [benchmarkTarget30]
  refine ⟨hv, hD, hk, hβ, hxd, hxs, h20, h30, fun xc hxc ↦ ?_⟩
  intro r p₁ p₂ r₁ r₂
  have hortho : Real.cos ((0 : ℝ) - Real.pi / 2) = 0 := by simp
  have hrec : reconstructTarget xd xs 0 (Real.pi / 2) r r₁ r₂ = xc := by
    rcases Set.mem_insert_iff.mp hxc with rfl | hmem
    · exact reconstructTarget_eq_target hv hD hxd hxs h20 hortho
    · rw [Set.mem_singleton_iff] at hmem; rcases hmem with rfl
      exact reconstructTarget_eq_target hv hD hxd hxs h30 hortho
  have hrel : relReconError xc (reconstructTarget xd xs 0 (Real.pi / 2) r r₁ r₂) = 0 := by
    rw [hrec, relReconError_self]
  have hbound_pair : ∀ y : EuclideanSpace ℝ (Fin 3),
      ‖(xd + y) - xc‖ ^ 2 + ‖(xs + y) - xc‖ ^ 2 ≤
        2 * (‖xd - xc‖ ^ 2 + ‖xs - xc‖ ^ 2) + 4 * ‖y‖ ^ 2 := by
    intro y
    have h1 : ‖(xd + y) - xc‖ ^ 2 ≤ 2 * ‖xd - xc‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have : ‖(xd + y) - xc‖ ≤ ‖xd - xc‖ + ‖y‖ := by
        simpa [add_sub_right_comm] using norm_add_le (xd - xc) y
      nlinarith [norm_nonneg ((xd + y) - xc), norm_nonneg (xd - xc), norm_nonneg y,
        sq_nonneg (‖xd - xc‖ - ‖y‖)]
    have h2 : ‖(xs + y) - xc‖ ^ 2 ≤ 2 * ‖xs - xc‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      have : ‖(xs + y) - xc‖ ≤ ‖xs - xc‖ + ‖y‖ := by
        simpa [add_sub_right_comm] using norm_add_le (xs - xc) y
      nlinarith [norm_nonneg ((xs + y) - xc), norm_nonneg (xs - xc), norm_nonneg y,
        sq_nonneg (‖xs - xc‖ - ‖y‖)]
    linarith
  have hbase_lt : ‖xd - xc‖ ^ 2 + ‖xs - xc‖ ^ 2 < 2000 := by
    rcases Set.mem_insert_iff.mp hxc with rfl | hmem
    · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [xd, xs, benchmarkDetector, benchmarkSource, benchmarkTarget20, sq_abs]; norm_num
    · rw [Set.mem_singleton_iff] at hmem; rcases hmem with rfl
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [xd, xs, benchmarkDetector, benchmarkSource, benchmarkTarget30, sq_abs]; norm_num
  have hr_sq_lt : r ^ 2 < 1000 := by
    have hr_eq := sphereRadius_exact hv hD xd xs xc
    have hmid : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    dsimp [r]
    rw [hr_eq, hmid, norm_sub_midpoint_sq_eq hv hD xd xs xc, distParam_sq hv hD]
    have hcancel : tissueSpeed * tissueDiffusion *
        ((‖xd - xc‖ ^ 2 + ‖xs - xc‖ ^ 2) / (2 * tissueSpeed * tissueDiffusion)) =
        (‖xd - xc‖ ^ 2 + ‖xs - xc‖ ^ 2) / 2 := by
      field_simp [hv.ne', hD.ne']
    rw [hcancel]
    have hnonneg : 0 ≤ ‖xd - xs‖ ^ 2 / 4 := by positivity
    linarith only [hbase_lt, hnonneg]
  have hshift_lt : ∀ θ : ℝ,
      ‖(shiftedPair xd xs r θ).1 - xc‖ ^ 2 + ‖(shiftedPair xd xs r θ).2 - xc‖ ^ 2 < 8000 := by
    intro θ
    have hy : ‖r • planarDir θ‖ ^ 2 = r ^ 2 := by
      rw [norm_smul, norm_planarDir, mul_one, Real.norm_eq_abs, sq_abs]
    have hb := hbound_pair (r • planarDir θ)
    rw [hy] at hb
    rw [shiftedPair_apply]
    linarith only [hb, hbase_lt, hr_sq_lt]
  exact ⟨benchmark_largeLifetimeCondition_of_dist_sq_lt (by linarith),
    benchmark_largeLifetimeCondition_of_dist_sq_lt (hshift_lt 0),
    benchmark_largeLifetimeCondition_of_dist_sq_lt (hshift_lt (Real.pi / 2)),
    hrec, hrel⟩

end Papers.arxiv_2502_01037
