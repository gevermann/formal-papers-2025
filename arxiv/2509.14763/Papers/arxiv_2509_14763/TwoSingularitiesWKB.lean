module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesZKernel

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Composite Late-Term WKB + Boundary-Layer Template (`arXiv:2509.14763`, Section 5)

Defines the `z`-Taylor composite late-term sequences `(tsUComp, tsYComp, tsOmegaComp)` and linear
operator defect `tsCompDefect`, proves the holomorphic generating-function representation
`tsYPlusGen` with exact boundary-layer pole cancellation, establishes the global `tsW1` bound on
`tsYComp`, and proves that `tsOmegaComp b c n` matches `tsOscillatoryAsymptoticTerm b c n` to
leading order `Γ(n) / ‖χ_0‖^n`.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric Set Topology
open scoped NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Composite late-term sequences `tsUComp`, `tsYComp`, `tsOmegaComp`, and `tsCompDefect` -/

/-- Scaled inner-region amplitude `tsAmp m = -4 √2 π c_m` (`tsAmp m / Γ(m - 1) → 1`). -/
def tsAmp (m : ℕ) : ℝ :=
  -4 * Real.sqrt 2 * Real.pi * tsInnerCoeff m

/-- Positive-branch (`χ_0`) outer + boundary-layer Taylor coefficient sequence (`m ≥ 2`). -/
def tsUPlus (b c : ℝ) (m k : ℕ) : ℂ :=
  if k = 0 then 0
  else
    (tsAmp m : ℂ) *
        tsTaylorCoeff
          (fun z ↦ tsKW b c z * (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ)))) k +
      (tsAlpha2 b c / (k : ℂ)) * (((m - 1 : ℕ) : ℝ) * tsAmp m : ℂ) *
        ((Real.Gamma (m + k) / (Real.Gamma m * k.factorial) : ℝ) : ℂ) /
        tsSingulant₀ b c ^ (m + k)

/-- Composite `z`-Taylor outer approximation `tsUComp` (exact at `m = 0, 1`, conjugate-paired WKB +
boundary layer for `m ≥ 2`). -/
def tsUComp (b c : ℝ) (m k : ℕ) : ℂ :=
  if m = 0 then (if k = 0 then 1 else 0)
  else if m = 1 then tsU b c 1 k
  else tsUPlus b c m k + starRingEnd ℂ (tsUPlus b c m k)

/-- Composite branch-regularized derivative sequence `tsYComp`. -/
def tsYComp (b c : ℝ) (m j : ℕ) : ℂ :=
  if m = 0 then 0
  else if m = 1 then tsY b c 1 j
  else
    ∑ r ∈ Finset.range (j + 1),
      tsTaylorCoeff (tsP2 b c) r * (((j - r + 1 : ℕ) : ℂ) * tsUComp b c m (j - r + 1))

/-- Composite eigenvalue approximation `tsOmegaComp`. -/
def tsOmegaComp (b c : ℝ) (m : ℕ) : ℂ :=
  if m = 0 then 1
  else if m = 1 then (tsEigenvalue b c 1 : ℂ)
  else -tsYComp b c (m - 1) 0

/-- Linear transport-convolution residual `tsCompDefect b c m j` of
`(tsUComp, tsYComp, tsOmegaComp)` (`m ≥ 2`). -/
def tsCompDefect (b c : ℝ) (m j : ℕ) : ℂ :=
  tsYComp b c m j -
    (((j + 2 : ℕ) : ℂ) * tsYComp b c (m - 1) (j + 1) +
      (∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsYComp b c (m - 1) (j - r)) +
      (∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsUComp b c (m - 1) (j - r + 1)) +
      tsOmegaComp b c m * tsPCoeff b c (j + 1) +
      tsOmegaComp b c 1 *
        ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsUComp b c (m - 1) (j - r + 1))

theorem tsAmp_def (m : ℕ) : tsAmp m = -4 * Real.sqrt 2 * Real.pi * tsInnerCoeff m := by
  rw [tsAmp]

theorem tsUPlus_def (b c : ℝ) (m k : ℕ) :
    tsUPlus b c m k =
      if k = 0 then 0
      else
        (tsAmp m : ℂ) *
            tsTaylorCoeff
              (fun z ↦ tsKW b c z * (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ)))) k +
          (tsAlpha2 b c / (k : ℂ)) * (((m - 1 : ℕ) : ℝ) * tsAmp m : ℂ) *
            ((Real.Gamma (m + k) / (Real.Gamma m * k.factorial) : ℝ) : ℂ) /
            tsSingulant₀ b c ^ (m + k) := by
  rw [tsUPlus]

theorem tsUComp_def (b c : ℝ) (m k : ℕ) :
    tsUComp b c m k =
      if m = 0 then (if k = 0 then 1 else 0)
      else if m = 1 then tsU b c 1 k
      else tsUPlus b c m k + starRingEnd ℂ (tsUPlus b c m k) := by
  rw [tsUComp]

theorem tsYComp_def (b c : ℝ) (m j : ℕ) :
    tsYComp b c m j =
      if m = 0 then 0
      else if m = 1 then tsY b c 1 j
      else
        ∑ r ∈ Finset.range (j + 1),
          tsTaylorCoeff (tsP2 b c) r * (((j - r + 1 : ℕ) : ℂ) * tsUComp b c m (j - r + 1)) := by
  rw [tsYComp]

theorem tsOmegaComp_def (b c : ℝ) (m : ℕ) :
    tsOmegaComp b c m =
      if m = 0 then 1
      else if m = 1 then (tsEigenvalue b c 1 : ℂ)
      else -tsYComp b c (m - 1) 0 := by
  rw [tsOmegaComp]

theorem tsCompDefect_def (b c : ℝ) (m j : ℕ) :
    tsCompDefect b c m j =
      tsYComp b c m j -
        (((j + 2 : ℕ) : ℂ) * tsYComp b c (m - 1) (j + 1) +
          (∑ r ∈ Finset.range (j + 1), tsA1TildeCoeff b c r * tsYComp b c (m - 1) (j - r)) +
          (∑ r ∈ Finset.range (j + 1), tsA0Coeff b c r * tsUComp b c (m - 1) (j - r + 1)) +
          tsOmegaComp b c m * tsPCoeff b c (j + 1) +
          tsOmegaComp b c 1 *
            ∑ r ∈ Finset.range (j + 1), tsPCoeff b c r * tsUComp b c (m - 1) (j - r + 1)) := by
  rw [tsCompDefect]

/-- Exact 1-step recurrence `tsAmp (k + 2) = (k + 15 / (16 * (k + 2))) * tsAmp (k + 1)`. -/
theorem tsAmp_succ_succ (k : ℕ) :
    tsAmp (k + 2) = ((k : ℝ) + 15 / (16 * ((k + 2 : ℕ) : ℝ))) * tsAmp (k + 1) := by
  rw [tsAmp_def (k + 2), tsAmp_def (k + 1), show k + 2 = (k + 1) + 1 by omega,
    tsInnerCoeff_succ (k + 1)]
  have hk2 : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hk2 ⊢
  field_simp [hk2]
  ring

/-- Normalized inner-amplitude limit `tsAmp m / Γ(m - 1) → 1` as `m → ∞`. -/
theorem tendsto_tsAmp_div_gamma :
    Tendsto (fun m : ℕ ↦ tsAmp m / Real.Gamma ((m : ℝ) - 1)) atTop (𝓝 1) := by
  have h1 := tendsto_tsInnerCoeff_div_gamma.const_mul (-4 * Real.sqrt 2 * Real.pi)
  have hval : (-4 * Real.sqrt 2 * Real.pi) * (-1 / (4 * Real.sqrt 2 * Real.pi)) = 1 := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2, Real.pi_ne_zero]
  rw [hval] at h1
  refine h1.congr fun m ↦ ?_
  rw [tsAmp_def]
  ring

/-- Global factorial bound `|tsAmp m| ≤ C_amp * (m - 2)!` for all `m ≥ 2`. -/
theorem exists_tsAmp_bound :
    ∃ C_amp > 0, ∀ m : ℕ, 2 ≤ m → |tsAmp m| ≤ C_amp * ((m - 2).factorial : ℝ) := by
  have hlim := Metric.tendsto_atTop.mp tendsto_tsAmp_div_gamma 1 zero_lt_one
  obtain ⟨M₀, hM₀⟩ := hlim
  set M := max M₀ 2
  set C_fin : ℝ := ∑ m ∈ Finset.Icc 2 M, |tsAmp m|
  refine ⟨C_fin + 2, by dsimp only [C_fin]; positivity, fun m hm ↦ ?_⟩
  have hfac_pos : (1 : ℝ) ≤ ((m - 2).factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos _)
  by_cases hm_le : m ≤ M
  · have hmem : m ∈ Finset.Icc 2 M := Finset.mem_Icc.mpr ⟨hm, hm_le⟩
    have hle_sum : |tsAmp m| ≤ C_fin :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (tsAmp k)) hmem
    calc
      |tsAmp m| ≤ C_fin + 2 := by linarith
      _ = (C_fin + 2) * 1 := (mul_one _).symm
      _ ≤ (C_fin + 2) * ((m - 2).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfac_pos (by dsimp only [C_fin]; positivity)
  · have hm_gt : M₀ ≤ m := (le_max_left M₀ 2).trans (le_of_not_ge hm_le)
    have hdist := hM₀ m hm_gt
    rw [Real.dist_eq] at hdist
    have hgam_eq : Real.Gamma ((m : ℝ) - 1) = ((m - 2).factorial : ℝ) := by
      have hrw : (m : ℝ) - 1 = ((m - 2 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hm]; push_cast; ring
      rw [hrw, Real.Gamma_nat_eq_factorial]
    have hgam_pos : 0 < Real.Gamma ((m : ℝ) - 1) := by rw [hgam_eq]; positivity
    have habs_div : |tsAmp m| / Real.Gamma ((m : ℝ) - 1) ≤ 2 := by
      have h1 : |tsAmp m / Real.Gamma ((m : ℝ) - 1)| < 2 := by
        have := abs_sub_abs_le_abs_sub (tsAmp m / Real.Gamma ((m : ℝ) - 1)) 1
        rw [abs_one] at this; linarith
      rw [abs_div, abs_of_pos hgam_pos] at h1
      exact h1.le
    have hle2 : |tsAmp m| ≤ 2 * ((m - 2).factorial : ℝ) := by
      rw [← hgam_eq]
      exact (div_le_iff₀ hgam_pos).mp habs_div
    have hcf_nn : 0 ≤ C_fin := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    nlinarith

theorem tsYComp_im_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m j : ℕ) :
    (tsYComp b c m j).im = 0 := by
  rw [tsYComp_def]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · simp only [hm0, ↓reduceIte]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp only [↓reduceIte]; exact tsY_im_zero hb hc 1 j
    · simp only [hm1, ↓reduceIte]
      have hP2_im : ∀ r : ℕ, (tsTaylorCoeff (tsP2 b c) r).im = 0 := fun r ↦
        tsTaylorCoeff_im_zero_of_conj isOpen_univ (Set.mem_univ 0) (fun _ _ ↦ Set.mem_univ _)
          (differentiableOn_tsP2 b c Set.univ) (fun z _ ↦ tsP2_conj b c z) r
      have hU_im : ∀ k : ℕ, (tsUComp b c m k).im = 0 := by
        intro k
        rw [tsUComp_def]
        simp [hm0, hm1]
      have hterm_im : ∀ r ∈ Finset.range (j + 1),
          (tsTaylorCoeff (tsP2 b c) r *
            (((j - r + 1 : ℕ) : ℂ) * tsUComp b c m (j - r + 1))).im = 0 := by
        intro r _
        simp [Complex.mul_im, hP2_im r, hU_im (j - r + 1)]
      have him_sum : ∀ s : Finset ℕ,
          (∀ r ∈ s, (tsTaylorCoeff (tsP2 b c) r *
            (((j - r + 1 : ℕ) : ℂ) * tsUComp b c m (j - r + 1))).im = 0) →
          (∑ r ∈ s, tsTaylorCoeff (tsP2 b c) r *
            (((j - r + 1 : ℕ) : ℂ) * tsUComp b c m (j - r + 1))).im = 0 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Complex.add_im, hs a (Finset.mem_insert_self a s),
            ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)), add_zero]
      exact him_sum _ hterm_im

/-! ### Holomorphic generating function `tsYPlusGen` (`m ≥ 2`) and `tsYComp` global `tsW1` bound -/

/-- Positive-branch holomorphic generating function for `tsUReg` (`m ≥ 2`). -/
def tsURegPlus (b c : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (tsAmp m : ℂ) *
    (tsKW b c z * (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ))) -
      tsKW b c 0 / tsSingulant₀ b c ^ (m - 1))

/-- Positive-branch holomorphic generating function for the boundary-layer derivative (`m ≥ 2`). -/
def tsDBLPlus (b c : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  tsAlpha2 b c * (((m - 1 : ℕ) : ℝ) * tsAmp m : ℂ) *
    dslope (fun w ↦ (tsSingulant₀ b c - w) ^ (-((m : ℤ)))) 0 z

/-- Positive-branch holomorphic generating function `tsYPlusGen` for `tsYComp` (`m ≥ 2`). -/
def tsYPlusGen (b c : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  tsP2 b c z * (deriv (tsURegPlus b c m) z + tsDBLPlus b c m z)

theorem tsURegPlus_def (b c : ℝ) (m : ℕ) (z : ℂ) :
    tsURegPlus b c m z =
      (tsAmp m : ℂ) *
        (tsKW b c z * (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ))) -
          tsKW b c 0 / tsSingulant₀ b c ^ (m - 1)) := by
  rw [tsURegPlus]

theorem tsDBLPlus_def (b c : ℝ) (m : ℕ) (z : ℂ) :
    tsDBLPlus b c m z =
      tsAlpha2 b c * (((m - 1 : ℕ) : ℝ) * tsAmp m : ℂ) *
        dslope (fun w ↦ (tsSingulant₀ b c - w) ^ (-((m : ℤ)))) 0 z := by
  rw [tsDBLPlus]

theorem tsYPlusGen_def (b c : ℝ) (m : ℕ) (z : ℂ) :
    tsYPlusGen b c m z = tsP2 b c z * (deriv (tsURegPlus b c m) z + tsDBLPlus b c m z) := by
  rw [tsYPlusGen]

theorem differentiableOn_tsURegPlus {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    DifferentiableOn ℂ (tsURegPlus b c m) (tsShrunkPacMan b c) := by
  rw [funext (tsURegPlus_def b c m)]
  have hpow : DifferentiableOn ℂ
      (fun z ↦ (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (tsShrunkPacMan b c) :=
    fun z hz ↦ (((differentiableAt_const _).sub differentiableAt_id).zpow
      (Or.inl (tsSub_chi0_ne_zero hb hc hz).1)).differentiableWithinAt
  exact (((differentiableOn_tsKW hb hc).mul hpow).sub
    (differentiableOn_const _)).const_mul _

theorem differentiableOn_tsDBLPlus {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    DifferentiableOn ℂ (tsDBLPlus b c m) (tsShrunkPacMan b c) := by
  rw [funext (tsDBLPlus_def b c m)]
  have hpow : DifferentiableOn ℂ
      (fun w ↦ (tsSingulant₀ b c - w) ^ (-((m : ℤ)))) (tsShrunkPacMan b c) :=
    fun z hz ↦ (((differentiableAt_const _).sub differentiableAt_id).zpow
      (Or.inl (tsSub_chi0_ne_zero hb hc hz).1)).differentiableWithinAt
  have hds : DifferentiableOn ℂ
      (dslope (fun w ↦ (tsSingulant₀ b c - w) ^ (-((m : ℤ)))) 0) (tsShrunkPacMan b c) :=
    (Complex.differentiableOn_dslope
      ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))).mpr hpow
  exact hds.const_mul _

theorem differentiableOn_tsYPlusGen {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (m : ℕ) :
    DifferentiableOn ℂ (tsYPlusGen b c m) (tsShrunkPacMan b c) := by
  rw [funext (tsYPlusGen_def b c m)]
  have hdU : DifferentiableOn ℂ (deriv (tsURegPlus b c m)) (tsShrunkPacMan b c) := fun z hz ↦
    (((differentiableOn_tsURegPlus hb hc m).analyticAt
      ((isOpen_tsShrunkPacMan hb hc).mem_nhds hz)).deriv).differentiableAt.differentiableWithinAt
  exact (differentiableOn_tsP2 b c _).mul (hdU.add (differentiableOn_tsDBLPlus hb hc m))

/-- Taylor coefficient bridge `(k + 1) * tsUPlus b c m (k + 1) = [z^k] (U'_{m, reg} + D_{m, BL})`
for `m ≥ 1`. -/
theorem mul_succ_tsUPlus_eq_taylorCoeff {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) * tsUPlus b c m (k + 1) =
      tsTaylorCoeff (fun z ↦ deriv (tsURegPlus b c m) z + tsDBLPlus b c m z) k := by
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hχ_ne : tsSingulant₀ b c ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hU_an : AnalyticAt ℂ (tsURegPlus b c m) 0 :=
    (differentiableOn_tsURegPlus hb hc m).analyticAt hpac
  have hD_an : AnalyticAt ℂ (tsDBLPlus b c m) 0 :=
    (differentiableOn_tsDBLPlus hb hc m).analyticAt hpac
  have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
  have hpow_m1_an : AnalyticAt ℂ
      (fun z ↦ (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ)))) 0 :=
    (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
  have hpow_m_an : AnalyticAt ℂ (fun w ↦ (tsSingulant₀ b c - w) ^ (-((m : ℤ)))) 0 :=
    (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
  have hds_an : AnalyticAt ℂ
      (dslope (fun w ↦ (tsSingulant₀ b c - w) ^ (-((m : ℤ)))) 0) 0 := by
    have hpow : DifferentiableOn ℂ
        (fun w ↦ (tsSingulant₀ b c - w) ^ (-((m : ℤ)))) (tsShrunkPacMan b c) :=
      fun z hz ↦ (((differentiableAt_const _).sub differentiableAt_id).zpow
        (Or.inl (tsSub_chi0_ne_zero hb hc hz).1)).differentiableWithinAt
    exact ((Complex.differentiableOn_dslope hpac).mpr hpow).analyticAt hpac
  have hKWp_an : AnalyticAt ℂ
      (fun z ↦ tsKW b c z * (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ)))) 0 :=
    hKW_an.mul hpow_m1_an
  have hKWp_sub_an : AnalyticAt ℂ
      (fun z ↦ tsKW b c z * (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ))) -
        tsKW b c 0 / tsSingulant₀ b c ^ (m - 1)) 0 :=
    hKWp_an.sub analyticAt_const
  rw [tsTaylorCoeff_add hU_an.deriv hD_an k, tsTaylorCoeff_deriv,
    funext (tsURegPlus_def b c m),
    tsTaylorCoeff_const_mul _ hKWp_sub_an (k + 1),
    tsTaylorCoeff_sub hKWp_an analyticAt_const (k + 1),
    tsTaylorCoeff_const _ (k + 1)]
  simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
  rw [funext (tsDBLPlus_def b c m), tsTaylorCoeff_const_mul _ hds_an k,
    tsTaylorCoeff_dslope hpow_m_an k, tsTaylorCoeff_inv_sub_pow hχ_ne hm (k + 1),
    tsUPlus_def]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk1_ne]

/-- Exact representation `tsYComp b c m j = [z^j] tsYPlusGen + conj ([z^j] tsYPlusGen)`
(`m ≥ 2`). -/
theorem tsYComp_eq_add_conj_gen {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m)
    (j : ℕ) :
    tsYComp b c m j =
      tsTaylorCoeff (tsYPlusGen b c m) j +
        starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c m) j) := by
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
    (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
  have hsum_an : AnalyticAt ℂ (fun z ↦ deriv (tsURegPlus b c m) z + tsDBLPlus b c m z) 0 :=
    ((differentiableOn_tsURegPlus hb hc m).analyticAt hpac).deriv.add
      ((differentiableOn_tsDBLPlus hb hc m).analyticAt hpac)
  rw [funext (tsYPlusGen_def b c m), tsTaylorCoeff_mul hP2_an hsum_an j, tsYComp_def]
  simp only [show m ≠ 0 by omega, show m ≠ 1 by omega, ↓reduceIte]
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hP2_im := tsTaylorCoeff_im_zero_of_conj isOpen_univ (Set.mem_univ 0)
    (fun _ _ ↦ Set.mem_univ _) (differentiableOn_tsP2 b c Set.univ) (fun z _ ↦ tsP2_conj b c z) r
  have hP2_conj : starRingEnd ℂ (tsTaylorCoeff (tsP2 b c) r) = tsTaylorCoeff (tsP2 b c) r :=
    Complex.conj_eq_iff_im.mpr hP2_im
  rw [← mul_succ_tsUPlus_eq_taylorCoeff hb hc (by omega : 1 ≤ m) (j - r), tsUComp_def]
  simp only [show m ≠ 0 by omega, show m ≠ 1 by omega, ↓reduceIte]
  rw [map_mul, hP2_conj, map_mul, map_natCast]
  ring

/-- Inverse convolution `((r + 1) : ℂ) * tsUComp b c m (r + 1) =`
`∑_s tsP2InvCoeff s * tsYComp (r - s)` for all `m ≥ 1`. -/
theorem tsUComp_succ_eq_conv {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ((r + 1 : ℕ) : ℂ) * tsUComp b c m (r + 1) =
      ∑ s ∈ Finset.range (r + 1), tsP2InvCoeff b c s * tsYComp b c m (r - s) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [tsUComp_def]
    simp only [one_ne_zero, ↓reduceIte]
    rw [tsU_succ_eq_conv hb hc 1 r]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [tsYComp_def]; simp
  · have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
    have hP2_inv_an : AnalyticAt ℂ (fun z ↦ (tsP2 b c z)⁻¹) 0 :=
      ((differentiableOn_tsP2 b c _).inv fun z hz ↦ tsP2_ne_zero hb hc hz).analyticAt hpac
    have hY_an : AnalyticAt ℂ (tsYPlusGen b c m) 0 :=
      (differentiableOn_tsYPlusGen hb hc m).analyticAt hpac
    have hev : (fun z ↦ deriv (tsURegPlus b c m) z + tsDBLPlus b c m z) =ᶠ[𝓝 0]
        fun z ↦ (tsP2 b c z)⁻¹ * tsYPlusGen b c m z := by
      filter_upwards [hpac] with z hz
      rw [tsYPlusGen_def, inv_mul_cancel_left₀ (tsP2_ne_zero hb hc hz)]
    have hplus : ((r + 1 : ℕ) : ℂ) * tsUPlus b c m (r + 1) =
        ∑ s ∈ Finset.range (r + 1),
          tsP2InvCoeff b c s * tsTaylorCoeff (tsYPlusGen b c m) (r - s) := by
      rw [mul_succ_tsUPlus_eq_taylorCoeff hb hc (by omega) r, tsTaylorCoeff_congr_nhds hev,
        tsTaylorCoeff_mul hP2_inv_an hY_an r]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [← tsP2InvCoeff_def]
    have hP2Inv_im : ∀ s : ℕ, (tsP2InvCoeff b c s).im = 0 := fun s ↦ by
      rw [tsP2InvCoeff_def]
      exact tsTaylorCoeff_im_zero_of_conj (isOpen_tsShrunkPacMan hb hc)
        (zero_mem_tsShrunkPacMan hb hc) (fun _ hz ↦ conj_mem_tsShrunkPacMan hz)
        ((differentiableOn_tsP2 b c _).inv fun z hz ↦ tsP2_ne_zero hb hc hz)
        (fun z _ ↦ by simp only [Pi.inv_apply, tsP2_conj, map_inv₀]) s
    rw [tsUComp_def]
    simp only [show m ≠ 0 by omega, show m ≠ 1 by omega, ↓reduceIte]
    calc
      ((r + 1 : ℕ) : ℂ) * (tsUPlus b c m (r + 1) + starRingEnd ℂ (tsUPlus b c m (r + 1)))
        = ((r + 1 : ℕ) : ℂ) * tsUPlus b c m (r + 1) +
            starRingEnd ℂ (((r + 1 : ℕ) : ℂ) * tsUPlus b c m (r + 1)) := by
          rw [map_mul, map_natCast]; ring
      _ = ∑ s ∈ Finset.range (r + 1), tsP2InvCoeff b c s * tsYComp b c m (r - s) := by
          rw [hplus, map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_mul, Complex.conj_eq_iff_im.mpr (hP2Inv_im s),
            tsYComp_eq_add_conj_gen hb hc hm2 (r - s)]
          ring

/-- Exact algebraic formula for `z * tsYPlusGen b c m z` on `tsShrunkPacMan b c` (`m ≥ 2`), with
identical cancellation of the `(χ_0 - z)^{-m}` boundary-layer and `tsZ - α_2` terms. -/
theorem mul_id_tsYPlusGen_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m)
    {z : ℂ} (hz : z ∈ tsShrunkPacMan b c) :
    z * tsYPlusGen b c m z =
      (tsAmp m : ℂ) * tsP2 b c z *
        (deriv (fun w ↦ tsZ b c w * (tsSingulant₀ b c - w) ^ (-(((m - 1 : ℕ) : ℤ)))) z -
          tsKW b c z * (tsSingulant₀ b c - z) ^ (-(((m - 1 : ℕ) : ℤ))) -
          tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / tsSingulant₀ b c ^ m) := by
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  obtain ⟨hd1, _⟩ := tsSub_chi0_ne_zero hb hc hz
  have hpac_z := (isOpen_tsShrunkPacMan hb hc).mem_nhds hz
  have hd_KW : DifferentiableAt ℂ (tsKW b c) z :=
    (differentiableOn_tsKW hb hc).differentiableAt hpac_z
  have hd_Z : DifferentiableAt ℂ (tsZ b c) z :=
    (differentiableOn_tsZ hb hc).differentiableAt hpac_z
  have hd_pow : HasDerivAt (fun w ↦ (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))))
      (((m - 1 : ℕ) : ℂ) * (χ₀ - z) ^ (-((m : ℤ)))) z := by
    have hsub : HasDerivAt (fun w : ℂ ↦ χ₀ - w) (-1) z :=
      ((hasDerivAt_const z χ₀).sub (hasDerivAt_id' z)).congr_deriv (by ring)
    have hzpow := (hasDerivAt_zpow (-(((m - 1 : ℕ) : ℤ))) (χ₀ - z) (Or.inl hd1)).comp z hsub
    refine hzpow.congr_deriv ?_
    have hexp : -(((m - 1 : ℕ) : ℤ)) - 1 = -((m : ℤ)) := by omega
    rw [hexp]; push_cast; ring
  set f_kw : ℂ → ℂ := fun w ↦ tsKW b c w * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ)))
  have hdf_kw : DifferentiableAt ℂ f_kw z := hd_KW.mul hd_pow.differentiableAt
  have hd_UReg : deriv (tsURegPlus b c m) z = (tsAmp m : ℂ) * deriv f_kw z := by
    rw [funext (tsURegPlus_def b c m)]
    have h1 : HasDerivAt
        (fun w ↦ (tsAmp m : ℂ) * (f_kw w - tsKW b c 0 / χ₀ ^ (m - 1)))
        ((tsAmp m : ℂ) * (deriv f_kw z - 0)) z :=
      (hdf_kw.hasDerivAt.sub
        (hasDerivAt_const z (tsKW b c 0 / χ₀ ^ (m - 1)))).const_mul (tsAmp m : ℂ)
    have hd := h1.deriv
    rw [sub_zero] at hd
    exact hd
  -- Product rule on `w * f_kw w = (tsZ w - tsAlpha2) * (χ₀ - w)^{-(m - 1)}`
  have hprod_id : ∀ w : ℂ, w * f_kw w =
      tsZ b c w * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))) -
        tsAlpha2 b c * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))) := by
    intro w; dsimp only [f_kw]
    calc
      w * (tsKW b c w * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))))
        = (w * tsKW b c w) * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))) := by ring
      _ = (tsZ b c w - tsAlpha2 b c) * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))) := by
          rw [mul_tsKW_eq hb hc w]
      _ = tsZ b c w * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))) -
            tsAlpha2 b c * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))) := by ring
  have hd_lhs : HasDerivAt (fun w ↦ w * f_kw w) (f_kw z + z * deriv f_kw z) z := by
    have h1 : HasDerivAt (fun w ↦ id w * f_kw w) (1 * f_kw z + id z * deriv f_kw z) z :=
      (hasDerivAt_id z).mul hdf_kw.hasDerivAt
    simpa only [id_eq, one_mul] using h1
  have hd_Zpow : DifferentiableAt ℂ
      (fun w ↦ tsZ b c w * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ)))) z :=
    hd_Z.mul hd_pow.differentiableAt
  have hd_rhs : HasDerivAt
      (fun w ↦ tsZ b c w * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))) -
        tsAlpha2 b c * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))))
      (deriv (fun w ↦ tsZ b c w * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ)))) z -
        tsAlpha2 b c * (((m - 1 : ℕ) : ℂ) * (χ₀ - z) ^ (-((m : ℤ))))) z :=
    hd_Zpow.hasDerivAt.sub (hd_pow.const_mul (tsAlpha2 b c))
  rw [funext hprod_id] at hd_lhs
  have hz_df : z * deriv f_kw z =
      deriv (fun w ↦ tsZ b c w * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ)))) z -
        f_kw z - tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) * (χ₀ - z) ^ (-((m : ℤ))) := by
    have heq := hd_lhs.unique hd_rhs
    linear_combination heq
  have hz_DBL : z * tsDBLPlus b c m z =
      (tsAmp m : ℂ) * (tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) *
        ((χ₀ - z) ^ (-((m : ℤ))) - 1 / χ₀ ^ m)) := by
    rw [tsDBLPlus_def]
    have hds := sub_smul_dslope (fun w ↦ (χ₀ - w) ^ (-((m : ℤ)))) 0 z
    simp only [sub_zero, smul_eq_mul, zpow_neg, zpow_natCast, one_div] at hds ⊢
    calc
      z * (tsAlpha2 b c * (((m - 1 : ℕ) : ℝ) * tsAmp m : ℂ) *
          dslope (fun w ↦ ((χ₀ - w) ^ m)⁻¹) 0 z)
        = tsAlpha2 b c * (((m - 1 : ℕ) : ℝ) * tsAmp m : ℂ) *
            (z * dslope (fun w ↦ ((χ₀ - w) ^ m)⁻¹) 0 z) := by ring
      _ = tsAlpha2 b c * (((m - 1 : ℕ) : ℝ) * tsAmp m : ℂ) *
            (((χ₀ - z) ^ m)⁻¹ - (χ₀ ^ m)⁻¹) := by rw [hds]
      _ = (tsAmp m : ℂ) * (tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) *
            (((χ₀ - z) ^ m)⁻¹ - (χ₀ ^ m)⁻¹)) := by push_cast; ring
  rw [tsYPlusGen_def, show z * (tsP2 b c z * (deriv (tsURegPlus b c m) z + tsDBLPlus b c m z)) =
    tsP2 b c z * (z * deriv (tsURegPlus b c m) z + z * tsDBLPlus b c m z) by ring,
    hd_UReg, show z * ((tsAmp m : ℂ) * deriv f_kw z) = (tsAmp m : ℂ) * (z * deriv f_kw z) by ring,
    hz_df, hz_DBL]
  dsimp only [f_kw, χ₀]
  ring

theorem exists_tsGA_and_tsGB_coeff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_GAB > 0,
      (∀ r : ℕ, ‖tsTaylorCoeff (fun z ↦ tsP2 b c z * (deriv (tsZ b c) z - tsKW b c z)) r‖ ≤
        C_GAB / ‖tsSingulant₀ b c‖ ^ r) ∧
      (∀ r : ℕ,
        ‖tsTaylorCoeff
          (fun z ↦ ((1 - z / starRingEnd ℂ (tsSingulant₀ b c)) / tsSingulant₀ b c) *
            tsZSub b c z) r‖ ≤ C_GAB / ‖tsSingulant₀ b c‖ ^ r) := by
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := exists_tsA1TildeCoeff_bound hb hc
  obtain ⟨C_PZS, hCPZS_pos, hCPZS⟩ := exists_tsP2_mul_tsZSub_coeff_bound hb hc
  obtain ⟨C_ZSub, hCZSub_pos, hCZSub⟩ := exists_tsZSub_bound hb hc
  obtain ⟨C_ZW, hCZW_pos, hCZ, hCKW⟩ := exists_tsZ_and_tsKW_coeff_bound hb hc
  obtain ⟨hP2_coeff, hP2_vanish⟩ := tsP2_taylorCoeff_bound_and_vanish hb.ne' hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  set c_p : ℂ := χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set c_m : ℂ := (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
    starRingEnd ℂ χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set poly_Z : ℂ → ℂ := fun z ↦
    -(c_p / χ₀) * (1 - z / starRingEnd ℂ χ₀) + (c_m / starRingEnd ℂ χ₀) * (1 - z / χ₀)
  have hPZ_decomp : ∀ᶠ z in 𝓝 (0 : ℂ),
      tsP2 b c z * tsZ b c z = poly_Z z + tsP2 b c z * tsZSub b c z := by
    filter_upwards [hpac] with z hz
    obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1' : χ₀ - z ≠ 0 := hd1
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    have hc_ne : (4 * Real.sqrt 2 * Real.pi : ℂ) ≠ 0 := by
      have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (by norm_num) hs2) hpi
    dsimp only [poly_Z, c_p, c_m]
    rw [tsZSub_def, tsP2_def, hχ']
    generalize tsZ b c z = Zv
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hχ_ne, hχb_ne, hd1', hd2', hs2_ne, hpi_ne]
    ring
  set M_pZ : ℝ := (‖c_p‖ + ‖c_m‖) / ‖χ₀‖ + 1
  have hMpZ_pos : 0 < M_pZ := by dsimp only [M_pZ]; positivity
  have hpolyZ_coeff : ∀ r : ℕ,
      ‖tsTaylorCoeff poly_Z r‖ ≤ (if r ≤ 1 then M_pZ / ‖χ₀‖ ^ r else 0) := by
    intro r
    have hpZ_ex : poly_Z = fun z ↦
        (-(c_p / χ₀) + c_m / starRingEnd ℂ χ₀) +
          (c_p / (χ₀ * starRingEnd ℂ χ₀) - c_m / (starRingEnd ℂ χ₀ * χ₀)) * z := by
      ext z; dsimp only [poly_Z]; ring
    rcases r with _ | _ | r
    · simp only [Nat.zero_le, ↓reduceIte, pow_zero, div_one, tsTaylorCoeff_zero_idx]
      dsimp only [poly_Z, M_pZ]
      simp only [zero_div, sub_zero, mul_one]
      have ht := norm_add_le (-(c_p / χ₀)) (c_m / starRingEnd ℂ χ₀)
      have hn1 : ‖-(c_p / χ₀)‖ = ‖c_p‖ / ‖χ₀‖ := by
        rw [norm_neg, div_eq_mul_inv, norm_mul, norm_inv, ← div_eq_mul_inv]
      have hn2 : ‖c_m / starRingEnd ℂ χ₀‖ = ‖c_m‖ / ‖χ₀‖ := by
        rw [div_eq_mul_inv, norm_mul, norm_inv, Complex.norm_conj, ← div_eq_mul_inv]
      rw [hn1, hn2] at ht
      linarith [show ‖c_p‖ / ‖χ₀‖ + ‖c_m‖ / ‖χ₀‖ = (‖c_p‖ + ‖c_m‖) / ‖χ₀‖ by ring]
    · simp only [le_refl, ↓reduceIte]
      rw [pow_one]
      have hpZ_l : AnalyticAt ℂ
          (fun z ↦ (c_p / (χ₀ * starRingEnd ℂ χ₀) - c_m / (starRingEnd ℂ χ₀ * χ₀)) * z) 0 :=
        analyticAt_const.mul hid_an
      rw [hpZ_ex, tsTaylorCoeff_add analyticAt_const hpZ_l 1,
        tsTaylorCoeff_const _ 1, tsTaylorCoeff_const_mul _ hid_an 1]
      have hid1 : tsTaylorCoeff (fun z : ℂ ↦ z) 1 = 1 := by
        simp [tsTaylorCoeff_def, iteratedDeriv_succ]
      simp only [one_ne_zero, ↓reduceIte, hid1, zero_add, mul_one]
      have ht := norm_sub_le (c_p / (χ₀ * starRingEnd ℂ χ₀)) (c_m / (starRingEnd ℂ χ₀ * χ₀))
      have hn1 : ‖c_p / (χ₀ * starRingEnd ℂ χ₀)‖ = ‖c_p‖ / (‖χ₀‖ * ‖χ₀‖) := by
        rw [div_eq_mul_inv, norm_mul, norm_inv, norm_mul, Complex.norm_conj, ← div_eq_mul_inv]
      have hn2 : ‖c_m / (starRingEnd ℂ χ₀ * χ₀)‖ = ‖c_m‖ / (‖χ₀‖ * ‖χ₀‖) := by
        rw [div_eq_mul_inv, norm_mul, norm_inv, norm_mul, Complex.norm_conj, ← div_eq_mul_inv]
      rw [hn1, hn2] at ht
      calc
        ‖c_p / (χ₀ * starRingEnd ℂ χ₀) - c_m / (starRingEnd ℂ χ₀ * χ₀)‖
          ≤ ‖c_p‖ / (‖χ₀‖ * ‖χ₀‖) + ‖c_m‖ / (‖χ₀‖ * ‖χ₀‖) := ht
        _ = ((‖c_p‖ + ‖c_m‖) / ‖χ₀‖) / ‖χ₀‖ := by field_simp [hR₀.ne']
        _ ≤ M_pZ / ‖χ₀‖ := div_le_div_of_nonneg_right (by dsimp only [M_pZ]; linarith) hR₀.le
    · simp only [show ¬(r + 2 ≤ 1) by omega, ↓reduceIte]
      have hpZ_l : AnalyticAt ℂ
          (fun z ↦ (c_p / (χ₀ * starRingEnd ℂ χ₀) - c_m / (starRingEnd ℂ χ₀ * χ₀)) * z) 0 :=
        analyticAt_const.mul hid_an
      rw [hpZ_ex, tsTaylorCoeff_add analyticAt_const hpZ_l (r + 2),
        tsTaylorCoeff_const _ (r + 2), tsTaylorCoeff_const_mul _ hid_an (r + 2)]
      have hid2 : tsTaylorCoeff (fun z : ℂ ↦ z) (r + 2) = 0 := by
        rw [tsTaylorCoeff_def, iteratedDeriv_succ', iteratedDeriv_succ']
        simp
      simp [hid2]
  have hGA_ev : (fun z ↦ tsP2 b c z * (deriv (tsZ b c) z - tsKW b c z)) =ᶠ[𝓝 0] fun z ↦
      -tsA1Tilde b c z * poly_Z z - tsA1Tilde b c z * (tsP2 b c z * tsZSub b c z) -
        deriv (tsP2 b c) z * tsZ b c z - tsP2 b c z * tsKW b c z := by
    filter_upwards [hpac, hPZ_decomp] with z hz hpz
    have hd_Z : DifferentiableAt ℂ (tsZ b c) z :=
      (differentiableOn_tsZ hb hc).differentiableAt ((isOpen_tsShrunkPacMan hb hc).mem_nhds hz)
    have hd_P2 : DifferentiableAt ℂ (tsP2 b c) z :=
      (differentiableOn_tsP2 b c Set.univ).differentiableAt Filter.univ_mem
    have hprod_d : deriv (fun w ↦ tsP2 b c w * tsZ b c w) z =
        deriv (tsP2 b c) z * tsZ b c z + tsP2 b c z * deriv (tsZ b c) z :=
      (hd_P2.hasDerivAt.mul hd_Z.hasDerivAt).deriv
    have hint := deriv_tsP2_mul_add_tsA1Tilde hb hc hz hd_Z
    rw [tsZ_ode hb hc hz, mul_zero] at hint
    rw [hpz] at hint
    linear_combination -hprod_d + hint
  set C_GA : ℝ := 2 * C_A1 * M_pZ + 6 * C_A1 * C_PZS + (8 / ‖χ₀‖) * C_ZW + 6 * C_ZW + 1
  set C_GB : ℝ := (2 / ‖χ₀‖) * C_ZSub + 1
  set C_GAB : ℝ := max C_GA C_GB
  refine ⟨C_GAB, lt_max_of_lt_left (by dsimp only [C_GA]; positivity), fun r ↦ ?_, fun r ↦ ?_⟩
  · have hA1T_an : AnalyticAt ℂ (tsA1Tilde b c) 0 :=
      (differentiableOn_tsA1Tilde hb hc).analyticAt hpac
    have hpZ_an : AnalyticAt ℂ poly_Z 0 := by
      have hpZ_ex : poly_Z = fun z ↦
          (-(c_p / χ₀) + c_m / starRingEnd ℂ χ₀) +
            (c_p / (χ₀ * starRingEnd ℂ χ₀) - c_m / (starRingEnd ℂ χ₀ * χ₀)) * z := by
        ext z; dsimp only [poly_Z]; ring
      rw [hpZ_ex]
      exact analyticAt_const.add (analyticAt_const.mul hid_an)
    have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
      (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
    have hZS_an : AnalyticAt ℂ (tsZSub b c) 0 := (differentiableOn_tsZSub hb hc).analyticAt hpac
    have hZ_an : AnalyticAt ℂ (tsZ b c) 0 := (differentiableOn_tsZ hb hc).analyticAt hpac
    have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
    set t1 : ℂ → ℂ := fun z ↦ -tsA1Tilde b c z * poly_Z z
    set t2 : ℂ → ℂ := fun z ↦ tsA1Tilde b c z * (tsP2 b c z * tsZSub b c z)
    set t3 : ℂ → ℂ := fun z ↦ deriv (tsP2 b c) z * tsZ b c z
    set t4 : ℂ → ℂ := fun z ↦ tsP2 b c z * tsKW b c z
    have ht1_an : AnalyticAt ℂ t1 0 := hA1T_an.neg.mul hpZ_an
    have ht2_an : AnalyticAt ℂ t2 0 := hA1T_an.mul (hP2_an.mul hZS_an)
    have ht3_an : AnalyticAt ℂ t3 0 := hP2_an.deriv.mul hZ_an
    have ht4_an : AnalyticAt ℂ t4 0 := hP2_an.mul hKW_an
    rw [tsTaylorCoeff_congr_nhds hGA_ev]
    change ‖tsTaylorCoeff (fun z ↦ t1 z - t2 z - t3 z - t4 z) r‖ ≤ C_GAB / ‖χ₀‖ ^ r
    have ht12_an : AnalyticAt ℂ (fun z ↦ t1 z - t2 z) 0 := ht1_an.sub ht2_an
    have ht123_an : AnalyticAt ℂ (fun z ↦ t1 z - t2 z - t3 z) 0 := ht12_an.sub ht3_an
    rw [tsTaylorCoeff_sub ht123_an ht4_an r,
      tsTaylorCoeff_sub ht12_an ht3_an r, tsTaylorCoeff_sub ht1_an ht2_an r]
    have hb1 : ‖tsTaylorCoeff t1 r‖ ≤ (2 * C_A1 * M_pZ) / ‖χ₀‖ ^ r := by
      dsimp only [t1]
      have hneg_eq : (fun z ↦ -tsA1Tilde b c z * poly_Z z) =
          fun z ↦ -(poly_Z z * tsA1Tilde b c z) := by ext z; ring
      rw [hneg_eq, tsTaylorCoeff_neg, norm_neg, tsTaylorCoeff_mul hpZ_an hA1T_an r]
      refine (norm_sum_le _ _).trans ?_
      have ht_k : ∀ k ∈ Finset.range (r + 1),
          ‖tsTaylorCoeff poly_Z k * tsTaylorCoeff (tsA1Tilde b c) (r - k)‖ ≤
            (if k ≤ 1 then (C_A1 * M_pZ) / ‖χ₀‖ ^ r else 0) := by
        intro k hk
        have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpk := hpolyZ_coeff k
        by_cases hk1 : k ≤ 1
        · simp only [hk1, ↓reduceIte] at hpk ⊢
          rw [norm_mul, ← tsA1TildeCoeff_def]
          have ha1 : ‖tsA1TildeCoeff b c (r - k)‖ ≤ C_A1 / ‖χ₀‖ ^ (r - k) := by
            have hsq : 1 ≤ Real.sqrt (((r - k : ℕ) : ℝ) + 1) := by
              calc
                (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ ≤ Real.sqrt (((r - k : ℕ) : ℝ) + 1) :=
                  Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (r - k)])
            exact (hCA1 (r - k)).trans (div_le_div_of_nonneg_left hCA1_pos.le
              (pow_pos hR₀ (r - k)) (le_mul_of_one_le_left (pow_nonneg hR₀.le _) hsq))
          exact (mul_le_mul hpk ha1 (norm_nonneg _) (by positivity)).trans_eq (by
            have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (r - k) = ‖χ₀‖ ^ r := by
              rw [← pow_add, Nat.add_sub_of_le hk_le]
            field_simp [hR₀.ne']; rw [hp])
        · simp only [hk1, ↓reduceIte] at hpk ⊢
          rw [norm_mul, norm_le_zero_iff.mp hpk, norm_zero, zero_mul]
      refine (Finset.sum_le_sum ht_k).trans ?_
      rw [← Finset.sum_filter]
      have hsub : (Finset.range (r + 1)).filter (· ≤ 1) ⊆ Finset.range 2 := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
        (by simp [Finset.sum_const]; ring)
    have hb2 : ‖tsTaylorCoeff t2 r‖ ≤ (6 * C_A1 * C_PZS) / ‖χ₀‖ ^ r := by
      dsimp only [t2]
      have hPZS_an : AnalyticAt ℂ (fun z ↦ tsP2 b c z * tsZSub b c z) 0 := hP2_an.mul hZS_an
      rw [tsTaylorCoeff_mul hA1T_an hPZS_an r]
      refine (norm_sum_le _ _).trans ?_
      have ht_k : ∀ k ∈ Finset.range (r + 1),
          ‖tsTaylorCoeff (tsA1Tilde b c) k *
            tsTaylorCoeff (fun z ↦ tsP2 b c z * tsZSub b c z) (r - k)‖ ≤
          ((C_A1 * C_PZS) / ‖χ₀‖ ^ r) *
            ((1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1))) := by
        intro k hk
        have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, ← tsA1TildeCoeff_def]
        have hm := mul_le_mul (hCA1 k) (hCPZS (r - k)) (norm_nonneg _) (by positivity)
        refine hm.trans_eq ?_
        have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (r - k) = ‖χ₀‖ ^ r := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]
        have hs1 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hs2 : Real.sqrt (((r - k : ℕ) : ℝ) + 1) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hR₀.ne', hs1, hs2]; rw [hp]
      calc
        ∑ k ∈ Finset.range (r + 1),
            ‖tsTaylorCoeff (tsA1Tilde b c) k *
              tsTaylorCoeff (fun z ↦ tsP2 b c z * tsZSub b c z) (r - k)‖
          ≤ ((C_A1 * C_PZS) / ‖χ₀‖ ^ r) *
              ∑ k ∈ Finset.range (r + 1),
                (1 : ℝ) / (Real.sqrt ((k : ℝ) + 1) * Real.sqrt (((r - k : ℕ) : ℝ) + 1)) :=
            (Finset.sum_le_sum ht_k).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ ((C_A1 * C_PZS) / ‖χ₀‖ ^ r) * 6 :=
            mul_le_mul_of_nonneg_left (conv_inv_sqrt_le_six r) (by positivity)
        _ = (6 * C_A1 * C_PZS) / ‖χ₀‖ ^ r := by ring
    have hb3 : ‖tsTaylorCoeff t3 r‖ ≤ ((8 / ‖χ₀‖) * C_ZW) / ‖χ₀‖ ^ r := by
      dsimp only [t3]
      rw [tsTaylorCoeff_mul hP2_an.deriv hZ_an r]
      refine (norm_sum_le _ _).trans ?_
      have ht_k : ∀ k ∈ Finset.range (r + 1),
          ‖tsTaylorCoeff (deriv (tsP2 b c)) k * tsTaylorCoeff (tsZ b c) (r - k)‖ ≤
            (if k ≤ 1 then ((4 / ‖χ₀‖) * C_ZW) / ‖χ₀‖ ^ r else 0) := by
        intro k hk
        have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [tsTaylorCoeff_deriv]
        by_cases hk1 : k ≤ 1
        · simp only [hk1, ↓reduceIte]
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hk_le2 : ((k + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show k + 1 ≤ 2 by omega)
          have h1 : ((k + 1 : ℕ) : ℝ) * ‖tsTaylorCoeff (tsP2 b c) (k + 1)‖ ≤
              (4 / ‖χ₀‖) / ‖χ₀‖ ^ k := by
            calc
              ((k + 1 : ℕ) : ℝ) * ‖tsTaylorCoeff (tsP2 b c) (k + 1)‖
                ≤ 2 * (2 / ‖χ₀‖ ^ (k + 1)) :=
                  mul_le_mul hk_le2 (hP2_coeff (k + 1)) (norm_nonneg _) (by norm_num)
              _ = (4 / ‖χ₀‖) / ‖χ₀‖ ^ k := by rw [pow_succ]; field_simp [hR₀.ne']; ring
          exact (mul_le_mul h1 (hCZ (r - k)) (norm_nonneg _) (by positivity)).trans_eq (by
            have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (r - k) = ‖χ₀‖ ^ r := by
              rw [← pow_add, Nat.add_sub_of_le hk_le]
            field_simp [hR₀.ne']; rw [hp])
        · simp only [hk1, ↓reduceIte]
          rw [hP2_vanish (k + 1) (by omega), mul_zero, zero_mul, norm_zero]
      refine (Finset.sum_le_sum ht_k).trans ?_
      rw [← Finset.sum_filter]
      have hsub : (Finset.range (r + 1)).filter (· ≤ 1) ⊆ Finset.range 2 := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
        (by simp [Finset.sum_const]; ring)
    have hb4 : ‖tsTaylorCoeff t4 r‖ ≤ (6 * C_ZW) / ‖χ₀‖ ^ r := by
      dsimp only [t4]
      rw [tsTaylorCoeff_mul hP2_an hKW_an r]
      refine (norm_sum_le _ _).trans ?_
      have ht_k : ∀ k ∈ Finset.range (r + 1),
          ‖tsTaylorCoeff (tsP2 b c) k * tsTaylorCoeff (tsKW b c) (r - k)‖ ≤
            (if k ≤ 2 then (2 * C_ZW) / ‖χ₀‖ ^ r else 0) := by
        intro k hk
        have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk2 : k ≤ 2
        · simp only [hk2, ↓reduceIte]
          rw [norm_mul]
          exact (mul_le_mul (hP2_coeff k) (hCKW (r - k)) (norm_nonneg _)
            (by positivity)).trans_eq (by
            have hp : ‖χ₀‖ ^ k * ‖χ₀‖ ^ (r - k) = ‖χ₀‖ ^ r := by
              rw [← pow_add, Nat.add_sub_of_le hk_le]
            field_simp [hR₀.ne']; rw [hp])
        · simp only [hk2, ↓reduceIte]
          rw [hP2_vanish k (by omega), zero_mul, norm_zero]
      refine (Finset.sum_le_sum ht_k).trans ?_
      rw [← Finset.sum_filter]
      have hsub : (Finset.range (r + 1)).filter (· ≤ 2) ⊆ Finset.range 3 := by
        intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
        (by simp [Finset.sum_const]; ring)
    have htri1 := norm_sub_le (tsTaylorCoeff t1 r - tsTaylorCoeff t2 r - tsTaylorCoeff t3 r)
      (tsTaylorCoeff t4 r)
    have htri2 := norm_sub_le (tsTaylorCoeff t1 r - tsTaylorCoeff t2 r) (tsTaylorCoeff t3 r)
    have htri3 := norm_sub_le (tsTaylorCoeff t1 r) (tsTaylorCoeff t2 r)
    have hsum : (2 * C_A1 * M_pZ) / ‖χ₀‖ ^ r + (6 * C_A1 * C_PZS) / ‖χ₀‖ ^ r +
        ((8 / ‖χ₀‖) * C_ZW) / ‖χ₀‖ ^ r + (6 * C_ZW) / ‖χ₀‖ ^ r ≤ C_GAB / ‖χ₀‖ ^ r := by
      have hrw : (2 * C_A1 * M_pZ) / ‖χ₀‖ ^ r + (6 * C_A1 * C_PZS) / ‖χ₀‖ ^ r +
          ((8 / ‖χ₀‖) * C_ZW) / ‖χ₀‖ ^ r + (6 * C_ZW) / ‖χ₀‖ ^ r =
          (2 * C_A1 * M_pZ + 6 * C_A1 * C_PZS + (8 / ‖χ₀‖) * C_ZW + 6 * C_ZW) / ‖χ₀‖ ^ r := by
        ring
      rw [hrw]
      exact div_le_div_of_nonneg_right
        ((show _ ≤ C_GA by dsimp only [C_GA]; linarith).trans (le_max_left _ _))
        (pow_nonneg hR₀.le r)
    linarith
  · -- Bound `G_B z = ((1 - z / conj χ₀) / χ₀) * tsZSub z`
    set lin_f : ℂ → ℂ := fun z ↦ (1 / χ₀) - (1 / (χ₀ * starRingEnd ℂ χ₀)) * z
    have hlin_eq : (fun z ↦ ((1 - z / starRingEnd ℂ χ₀) / χ₀) * tsZSub b c z) =
        fun z ↦ lin_f z * tsZSub b c z := by ext z; dsimp only [lin_f]; ring
    have hlin_an : AnalyticAt ℂ lin_f 0 := analyticAt_const.sub (analyticAt_const.mul hid_an)
    have hZS_an : AnalyticAt ℂ (tsZSub b c) 0 := (differentiableOn_tsZSub hb hc).analyticAt hpac
    rw [hlin_eq, tsTaylorCoeff_mul hlin_an hZS_an r]
    refine (norm_sum_le _ _).trans ?_
    have ht_k : ∀ k ∈ Finset.range (r + 1),
        ‖tsTaylorCoeff lin_f k * tsTaylorCoeff (tsZSub b c) (r - k)‖ ≤
          (if k ≤ 1 then ((1 / ‖χ₀‖) * C_ZSub) / ‖χ₀‖ ^ r else 0) := by
      intro k hk
      have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hzs_le : ‖tsTaylorCoeff (tsZSub b c) (r - k)‖ ≤ C_ZSub / ‖χ₀‖ ^ (r - k) := by
        have hsq : 1 ≤ Real.sqrt (((r - k : ℕ) : ℝ) + 1) := by
          calc
            (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (((r - k : ℕ) : ℝ) + 1) :=
              Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (r - k)])
        exact (hCZSub (r - k)).trans (div_le_div_of_nonneg_left hCZSub_pos.le
          (pow_pos hR₀ (r - k)) (le_mul_of_one_le_left (pow_nonneg hR₀.le _) hsq))
      rcases k with _ | _ | k
      · simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, tsTaylorCoeff_zero_idx]
        rw [Nat.sub_zero] at hzs_le
        have hl0 : ‖lin_f 0‖ = 1 / ‖χ₀‖ := by
          dsimp only [lin_f]; simp
        rw [norm_mul, hl0]
        exact (mul_le_mul_of_nonneg_left hzs_le (by positivity)).trans_eq (by ring)
      · simp only [le_refl, ↓reduceIte]
        have hl1 : ‖tsTaylorCoeff lin_f 1‖ = (1 / ‖χ₀‖) / ‖χ₀‖ := by
          dsimp only [lin_f]
          have hlf1 : AnalyticAt ℂ (fun z ↦ (1 / (χ₀ * starRingEnd ℂ χ₀)) * z) 0 :=
            analyticAt_const.mul hid_an
          rw [tsTaylorCoeff_sub analyticAt_const hlf1 1,
            tsTaylorCoeff_const _ 1, tsTaylorCoeff_const_mul _ hid_an 1]
          have hid1 : tsTaylorCoeff (fun z : ℂ ↦ z) 1 = 1 := by
            simp [tsTaylorCoeff_def, iteratedDeriv_succ]
          simp only [one_ne_zero, ↓reduceIte, hid1, zero_sub, mul_one, norm_neg, norm_div,
            norm_one, norm_mul, Complex.norm_conj, div_div]
        rw [norm_mul, hl1]
        exact (mul_le_mul_of_nonneg_left hzs_le (by positivity)).trans_eq (by
          have hp : ‖χ₀‖ * ‖χ₀‖ ^ (r - 1) = ‖χ₀‖ ^ r := by
            rw [← pow_succ', show r - 1 + 1 = r by omega]
          field_simp [hR₀.ne']; rw [hp])
      · simp only [show ¬(k + 2 ≤ 1) by omega, ↓reduceIte]
        have hl2 : tsTaylorCoeff lin_f (k + 2) = 0 := by
          dsimp only [lin_f]
          have hlf1 : AnalyticAt ℂ (fun z ↦ (1 / (χ₀ * starRingEnd ℂ χ₀)) * z) 0 :=
            analyticAt_const.mul hid_an
          rw [tsTaylorCoeff_sub analyticAt_const hlf1 (k + 2),
            tsTaylorCoeff_const _ (k + 2), tsTaylorCoeff_const_mul _ hid_an (k + 2)]
          have hid2 : tsTaylorCoeff (fun z : ℂ ↦ z) (k + 2) = 0 := by
            rw [tsTaylorCoeff_def, iteratedDeriv_succ', iteratedDeriv_succ']
            simp
          simp [hid2]
        rw [hl2, zero_mul, norm_zero]
    refine (Finset.sum_le_sum ht_k).trans ?_
    rw [← Finset.sum_filter]
    have hsub : (Finset.range (r + 1)).filter (· ≤ 1) ⊆ Finset.range 2 := by
      intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    have h2 : ∑ _k ∈ (Finset.range (r + 1)).filter (· ≤ 1), ((1 / ‖χ₀‖) * C_ZSub) / ‖χ₀‖ ^ r ≤
        ((2 / ‖χ₀‖) * C_ZSub) / ‖χ₀‖ ^ r :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
        (by simp [Finset.sum_const]; ring)
    exact h2.trans (div_le_div_of_nonneg_right
      ((show _ ≤ C_GB by dsimp only [C_GB]; linarith).trans (le_max_right _ _))
      (pow_nonneg hR₀.le r))

/-- Global `tsW1` majorant `‖tsYComp b c m j‖ ≤ C_comp * tsW1 b c m j` for all `m ≥ 1, j ≥ 0`. -/
theorem exists_tsYComp_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_comp > 0, ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ,
      ‖tsYComp b c m j‖ ≤ C_comp * tsW1 b c m j := by
  obtain ⟨C_A0, hCA0_pos, hCA0⟩ := exists_tsA0Coeff_bound hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_tsPCoeff_bound hb hc
  obtain ⟨C_GAB, hCGAB_pos, hGA, hGB⟩ := exists_tsGA_and_tsGB_coeff_bound hb hc
  obtain ⟨hP2_coeff, _⟩ := tsP2_taylorCoeff_bound_and_vanish hb.ne' hc
  obtain ⟨C_amp, hCamp_pos, hCamp⟩ := exists_tsAmp_bound
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  set C_1 : ℝ := (C_A0 + ‖(tsEigenvalue b c 1 : ℂ)‖ * C_P) * ‖χ₀‖ + 1
  set c_p : ℂ := χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set c_m : ℂ := (((c : ℂ) - Complex.I * (b : ℂ)) / ((c : ℂ) + Complex.I * (b : ℂ))) *
    starRingEnd ℂ χ₀ / (4 * Real.sqrt 2 * Real.pi)
  set p0 : ℂ := -(c_p / χ₀) + c_m / starRingEnd ℂ χ₀
  set p1 : ℂ := c_p / (χ₀ * starRingEnd ℂ χ₀) - c_m / (starRingEnd ℂ χ₀ * χ₀)
  set C_ge2 : ℝ := 2 * C_amp * (2 * C_GAB * ‖χ₀‖ + ‖p0‖ + ‖p1‖ * ‖χ₀‖ +
    2 * ‖tsAlpha2 b c‖ + 1)
  set C_comp : ℝ := max C_1 C_ge2
  refine ⟨C_comp, lt_max_of_lt_left (by dsimp only [C_1]; positivity), fun m hm j ↦ ?_⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · -- `m = 1`
    rw [tsYComp_def]
    simp only [one_ne_zero, ↓reduceIte]
    rw [tsY_one_eq hb hc j, tsW1_def, show 1 + j = j + 1 by omega,
      div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j + 1)))]
    have ha0 := hCA0 (j + 1)
    have hp : ‖tsPCoeff b c (j + 1)‖ ≤ C_P / ‖χ₀‖ ^ (j + 1) := by
      have hsq : 1 ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) := by
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)])
      exact (hCP (j + 1)).trans (div_le_div_of_nonneg_left hCP_pos.le (pow_pos hR₀ (j + 1))
        (le_mul_of_one_le_left (pow_nonneg hR₀.le (j + 1)) hsq))
    have htri : ‖tsA0Coeff b c (j + 1) + (tsEigenvalue b c 1 : ℂ) * tsPCoeff b c (j + 1)‖ ≤
        C_A0 / ‖χ₀‖ ^ (j + 1) + ‖(tsEigenvalue b c 1 : ℂ)‖ * (C_P / ‖χ₀‖ ^ (j + 1)) := by
      have hn := norm_add_le (tsA0Coeff b c (j + 1))
        ((tsEigenvalue b c 1 : ℂ) * tsPCoeff b c (j + 1))
      rw [norm_mul] at hn
      have hm := mul_le_mul_of_nonneg_left hp (norm_nonneg (tsEigenvalue b c 1 : ℂ))
      linarith
    have hrw : C_A0 / ‖χ₀‖ ^ (j + 1) + ‖(tsEigenvalue b c 1 : ℂ)‖ * (C_P / ‖χ₀‖ ^ (j + 1)) =
        ((C_A0 + ‖(tsEigenvalue b c 1 : ℂ)‖ * C_P) * ‖χ₀‖) * (1 / ‖χ₀‖ ^ (j + 2)) := by
      rw [pow_succ ‖χ₀‖ (j + 1)]; field_simp [hR₀.ne']
    rw [hrw] at htri
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [hχ']
    exact htri.trans (mul_le_mul_of_nonneg_right
      ((show _ ≤ C_1 by dsimp only [C_1]; linarith).trans (le_max_left _ _)) (by positivity))
  · -- `m ≥ 2`: use `tsYComp_eq_add_conj_gen` and `[z^{j + 1}] (z * tsYPlusGen b c m z)`
    rw [tsYComp_eq_add_conj_gen hb hc hm2 j]
    have h2norm : ‖tsTaylorCoeff (tsYPlusGen b c m) j +
        starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c m) j)‖ ≤
        2 * ‖tsTaylorCoeff (tsYPlusGen b c m) j‖ := by
      have ht := norm_add_le (tsTaylorCoeff (tsYPlusGen b c m) j)
        (starRingEnd ℂ (tsTaylorCoeff (tsYPlusGen b c m) j))
      rwa [Complex.norm_conj, ← two_mul] at ht
    have hY_an : AnalyticAt ℂ (tsYPlusGen b c m) 0 :=
      (differentiableOn_tsYPlusGen hb hc m).analyticAt hpac
    refine h2norm.trans ?_
    rw [← tsTaylorCoeff_mul_id hY_an j]
    set G_A : ℂ → ℂ := fun z ↦ tsP2 b c z * (deriv (tsZ b c) z - tsKW b c z)
    set G_B : ℂ → ℂ := fun z ↦ ((1 - z / starRingEnd ℂ χ₀) / χ₀) * tsZSub b c z
    have hev_zY : (fun z ↦ z * tsYPlusGen b c m z) =ᶠ[𝓝 0] fun z ↦
        (tsAmp m : ℂ) * (G_A z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) +
          ((m - 1 : ℕ) : ℂ) * G_B z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) +
          ((m - 1 : ℕ) : ℂ) * (p0 + p1 * z) * (χ₀ - z) ^ (-((m : ℤ))) -
          (tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / χ₀ ^ m) * tsP2 b c z) := by
      filter_upwards [hpac] with z hz
      rw [mul_id_tsYPlusGen_eq hb hc hm2 hz]
      obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
      have hd_Z : DifferentiableAt ℂ (tsZ b c) z :=
        (differentiableOn_tsZ hb hc).differentiableAt ((isOpen_tsShrunkPacMan hb hc).mem_nhds hz)
      have hd_pow : HasDerivAt (fun w ↦ (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ))))
          (((m - 1 : ℕ) : ℂ) * (χ₀ - z) ^ (-((m : ℤ)))) z := by
        have hsub : HasDerivAt (fun w : ℂ ↦ χ₀ - w) (-1) z :=
          ((hasDerivAt_const z χ₀).sub (hasDerivAt_id' z)).congr_deriv (by ring)
        have hzpow := (hasDerivAt_zpow (-(((m - 1 : ℕ) : ℤ))) (χ₀ - z) (Or.inl hd1)).comp z hsub
        refine hzpow.congr_deriv ?_
        rw [show -(((m - 1 : ℕ) : ℤ)) - 1 = -((m : ℤ)) by omega]; push_cast; ring
      have hd_Zpow : deriv (fun w ↦ tsZ b c w * (χ₀ - w) ^ (-(((m - 1 : ℕ) : ℤ)))) z =
          deriv (tsZ b c) z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) +
            tsZ b c z * (((m - 1 : ℕ) : ℂ) * (χ₀ - z) ^ (-((m : ℤ)))) :=
        (hd_Z.hasDerivAt.mul hd_pow).deriv
      have hχ' : tsSingulant₀ b c = χ₀ := rfl
      rw [hχ', hd_Zpow]
      have hPZ_z : tsP2 b c z * tsZ b c z * (χ₀ - z) ^ (-((m : ℤ))) =
          (p0 + p1 * z) * (χ₀ - z) ^ (-((m : ℤ))) +
            G_B z * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) := by
        have hc_ne : (4 * Real.sqrt 2 * Real.pi : ℂ) ≠ 0 := by
          have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          exact mul_ne_zero (mul_ne_zero (by norm_num) hs2) hpi
        have hpow_rel : (χ₀ - z) * (χ₀ - z) ^ (-((m : ℤ))) =
            (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ))) := by
          rw [← zpow_one_add₀ hd1, show (1 : ℤ) + -((m : ℤ)) = -(((m - 1 : ℕ) : ℤ)) by omega]
        have hZ_sub : tsP2 b c z * tsZ b c z =
            (p0 + p1 * z) + ((1 - z / starRingEnd ℂ χ₀) / χ₀) * tsZSub b c z * (χ₀ - z) := by
          dsimp only [p0, p1, c_p, c_m]
          rw [tsZSub_def, tsP2_def, hχ']
          have hd1' : χ₀ - z ≠ 0 := hd1
          have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
          generalize tsZ b c z = Zv
          have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
          have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          field_simp [hχ_ne, hχb_ne, hd1', hd2', hs2_ne, hpi_ne]
          ring
        rw [hZ_sub, add_mul, mul_assoc (((1 - z / starRingEnd ℂ χ₀) / χ₀) * tsZSub b c z),
          hpow_rel]
      dsimp only [G_A]
      linear_combination (tsAmp m : ℂ) * ((m - 1 : ℕ) : ℂ) * hPZ_z
    -- Extract `[z^{j + 1}]` of each of the 4 analytic summands
    have hGA_an : AnalyticAt ℂ G_A 0 := by
      dsimp only [G_A]
      exact ((differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem).mul
        (((differentiableOn_tsZ hb hc).analyticAt hpac).deriv.sub
          ((differentiableOn_tsKW hb hc).analyticAt hpac))
    have hGB_an : AnalyticAt ℂ G_B 0 := by
      have hGB_ex : G_B = fun z ↦
          ((1 / χ₀) - (1 / (χ₀ * starRingEnd ℂ χ₀)) * z) * tsZSub b c z := by
        ext z; dsimp only [G_B]; ring
      rw [hGB_ex]
      exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul
        ((differentiableOn_tsZSub hb hc).analyticAt hpac)
    have hpm1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) 0 :=
      (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
    have hpm_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((m : ℤ)))) 0 :=
      (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
    have hP2_an : AnalyticAt ℂ (tsP2 b c) 0 :=
      (differentiableOn_tsP2 b c Set.univ).analyticAt Filter.univ_mem
    set S1 : ℂ → ℂ := fun z ↦
      (G_A z + ((m - 1 : ℕ) : ℂ) * G_B z) * (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))
    set S2 : ℂ → ℂ := fun z ↦
      ((m - 1 : ℕ) : ℂ) * (p0 * (χ₀ - z) ^ (-((m : ℤ))) + p1 * (z * (χ₀ - z) ^ (-((m : ℤ)))))
    set S3 : ℂ → ℂ := fun z ↦ (tsAlpha2 b c * ((m - 1 : ℕ) : ℂ) / χ₀ ^ m) * tsP2 b c z
    have hS1_an : AnalyticAt ℂ S1 0 := (hGA_an.add (analyticAt_const.mul hGB_an)).mul hpm1_an
    have hS2_an : AnalyticAt ℂ S2 0 :=
      analyticAt_const.mul ((analyticAt_const.mul hpm_an).add
        (analyticAt_const.mul (analyticAt_id.mul hpm_an)))
    have hS3_an : AnalyticAt ℂ S3 0 := analyticAt_const.mul hP2_an
    have hev_S : (fun z ↦ z * tsYPlusGen b c m z) =ᶠ[𝓝 0]
        fun z ↦ (tsAmp m : ℂ) * (S1 z + S2 z - S3 z) :=
      hev_zY.mono fun z hz ↦ by rw [hz]; dsimp only [S1, S2, S3]; ring
    have hS12_an : AnalyticAt ℂ (fun z ↦ S1 z + S2 z) 0 := hS1_an.add hS2_an
    have hS123_an : AnalyticAt ℂ (fun z ↦ S1 z + S2 z - S3 z) 0 := hS12_an.sub hS3_an
    rw [tsTaylorCoeff_congr_nhds hev_S,
      tsTaylorCoeff_const_mul _ hS123_an (j + 1),
      tsTaylorCoeff_sub hS12_an hS3_an (j + 1),
      tsTaylorCoeff_add hS1_an hS2_an (j + 1)]
    -- Bound 1: `‖(tsAmp m) * [z^{j+1}] S1‖ ≤ 2 * C_amp * C_GAB * ‖χ₀‖ * tsW1 b c m j`
    have hS1_le : ‖(tsAmp m : ℂ) * tsTaylorCoeff S1 (j + 1)‖ ≤
        (2 * C_amp * C_GAB * ‖χ₀‖) * tsW1 b c m j := by
      dsimp only [S1]
      have hGAB_an : AnalyticAt ℂ (fun z ↦ G_A z + ((m - 1 : ℕ) : ℂ) * G_B z) 0 :=
        hGA_an.add (analyticAt_const.mul hGB_an)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        tsTaylorCoeff_mul hGAB_an hpm1_an (j + 1)]
      have hB_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hgam_m1 : Real.Gamma ((m - 1 : ℕ) : ℝ) = ((m - 2).factorial : ℝ) := by
        rw [show ((m - 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) + 1 by
          exact_mod_cast (show m - 1 = (m - 2) + 1 by omega), Real.Gamma_nat_eq_factorial]
      have hterm : ∀ r ∈ Finset.range (j + 2),
          ‖tsTaylorCoeff (fun z ↦ G_A z + ((m - 1 : ℕ) : ℂ) * G_B z) r *
            tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1 - r)‖ ≤
          ((1 + ((m - 1 : ℕ) : ℝ)) * C_GAB / (Real.Gamma ((m - 1 : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j))) *
            (Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j + 1 - r : ℕ) : ℝ)) /
              (((j + 1 - r).factorial : ℕ) : ℝ)) := by
        intro r hr
        have hr_le : r ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hmGB_an : AnalyticAt ℂ (fun z ↦ ((m - 1 : ℕ) : ℂ) * G_B z) 0 :=
          analyticAt_const.mul hGB_an
        rw [norm_mul, tsTaylorCoeff_add hGA_an hmGB_an r,
          tsTaylorCoeff_const_mul _ hGB_an r,
          tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ m - 1) (j + 1 - r),
          norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_pow]
        have hg_ab : ‖tsTaylorCoeff G_A r + ((m - 1 : ℕ) : ℂ) * tsTaylorCoeff G_B r‖ ≤
            ((1 + ((m - 1 : ℕ) : ℝ)) * C_GAB) / ‖χ₀‖ ^ r := by
          have ht := norm_add_le (tsTaylorCoeff G_A r) (((m - 1 : ℕ) : ℂ) * tsTaylorCoeff G_B r)
          rw [norm_mul, Complex.norm_natCast] at ht
          have h1 := hGA r
          have h2 := mul_le_mul_of_nonneg_left (hGB r) (Nat.cast_nonneg (m - 1))
          calc
            ‖tsTaylorCoeff G_A r + ((m - 1 : ℕ) : ℂ) * tsTaylorCoeff G_B r‖
              ≤ C_GAB / ‖χ₀‖ ^ r + ((m - 1 : ℕ) : ℝ) * (C_GAB / ‖χ₀‖ ^ r) := ht.trans (by linarith)
            _ = ((1 + ((m - 1 : ℕ) : ℝ)) * C_GAB) / ‖χ₀‖ ^ r := by ring
        refine (mul_le_mul_of_nonneg_right hg_ab (by positivity)).trans_eq ?_
        have hp : ‖χ₀‖ ^ r * ‖χ₀‖ ^ (m - 1 + (j + 1 - r)) = ‖χ₀‖ ^ (m + j) := by
          rw [← pow_add, show r + (m - 1 + (j + 1 - r)) = m + j by omega]
        have hg_pos : Real.Gamma ((m - 1 : ℕ) : ℝ) ≠ 0 :=
          (Real.Gamma_pos_of_pos hB_pos).ne'
        have hf_ne : (((j + 1 - r).factorial : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hR₀.ne', hg_pos, hf_ne]; rw [hp]
      have hsum_s1 : ‖∑ r ∈ Finset.range (j + 2),
          tsTaylorCoeff (fun z ↦ G_A z + ((m - 1 : ℕ) : ℂ) * G_B z) r *
            tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1 - r)‖ ≤
          ((1 + ((m - 1 : ℕ) : ℝ)) * C_GAB / (Real.Gamma ((m - 1 : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j))) *
            (Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 1) /
              ((((j + 1).factorial : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ))) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
        have hrefl : ∑ r ∈ Finset.range (j + 2),
            Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j + 1 - r : ℕ) : ℝ)) /
              (((j + 1 - r).factorial : ℕ) : ℝ) =
            ∑ s ∈ Finset.range (j + 2),
              Real.Gamma (((m - 1 : ℕ) : ℝ) + (s : ℝ)) / (s.factorial : ℝ) :=
          Finset.sum_range_reflect
            (fun s ↦ Real.Gamma (((m - 1 : ℕ) : ℝ) + (s : ℝ)) / (s.factorial : ℝ)) (j + 2)
        rw [← Finset.mul_sum, hrefl, sum_gamma_div_factorial_eq hB_pos (j + 1)]
      have hgam_top : Real.Gamma (((m - 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 1) =
          ((m + j).factorial : ℝ) := by
        have hrw : ((m - 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) + 1 = ((m + j : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show (m - 1) + (j + 1) + 1 = (m + j) + 1 by omega)
        rw [hrw, Real.Gamma_nat_eq_factorial]
      rw [hgam_m1, hgam_top] at hsum_s1
      have hratio : (1 + ((m - 1 : ℕ) : ℝ)) / ((m - 1 : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hB_pos]
        have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        linarith
      calc
        |tsAmp m| * ‖∑ r ∈ Finset.range (j + 2),
            tsTaylorCoeff (fun z ↦ G_A z + ((m - 1 : ℕ) : ℂ) * G_B z) r *
              tsTaylorCoeff (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) (j + 1 - r)‖
          ≤ (C_amp * ((m - 2).factorial : ℝ)) *
              (((1 + ((m - 1 : ℕ) : ℝ)) * C_GAB / (((m - 2).factorial : ℝ) * ‖χ₀‖ ^ (m + j))) *
                (((m + j).factorial : ℝ) /
                  ((((j + 1).factorial : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ)))) :=
            mul_le_mul (hCamp m hm2) hsum_s1 (norm_nonneg _) (by positivity)
        _ = C_amp * C_GAB * ‖χ₀‖ * ((1 + ((m - 1 : ℕ) : ℝ)) / ((m - 1 : ℕ) : ℝ)) *
              tsW1 b c m j := by
            rw [tsW1_def, pow_succ ‖χ₀‖ (m + j)]
            have hf1 : (((m - 2).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf2 : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hf1, hf2, hB_pos.ne', hR₀.ne']
        _ ≤ (2 * C_amp * C_GAB * ‖χ₀‖) * tsW1 b c m j := by
            have hw1_pos := (tsW1_pos hb.ne' hc m j).le
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio (by positivity)) hw1_pos).trans_eq (by ring)
    -- Bound 2: `‖(tsAmp m) * [z^{j+1}] S2‖ ≤ C_amp * (‖p0‖ + ‖p1‖ * ‖χ₀‖) * tsW1 b c m j`
    have hS2_le : ‖(tsAmp m : ℂ) * tsTaylorCoeff S2 (j + 1)‖ ≤
        (C_amp * (‖p0‖ + ‖p1‖ * ‖χ₀‖)) * tsW1 b c m j := by
      dsimp only [S2]
      have hzpm_an : AnalyticAt ℂ (fun z ↦ z * (χ₀ - z) ^ (-((m : ℤ)))) 0 :=
        analyticAt_id.mul hpm_an
      have hp0_an : AnalyticAt ℂ (fun z ↦ p0 * (χ₀ - z) ^ (-((m : ℤ)))) 0 :=
        analyticAt_const.mul hpm_an
      have hp1_an : AnalyticAt ℂ (fun z ↦ p1 * (z * (χ₀ - z) ^ (-((m : ℤ))))) 0 :=
        analyticAt_const.mul hzpm_an
      have hp01_an : AnalyticAt ℂ
          (fun z ↦ p0 * (χ₀ - z) ^ (-((m : ℤ))) + p1 * (z * (χ₀ - z) ^ (-((m : ℤ))))) 0 :=
        hp0_an.add hp1_an
      rw [tsTaylorCoeff_const_mul _ hp01_an (j + 1),
        tsTaylorCoeff_add hp0_an hp1_an (j + 1),
        tsTaylorCoeff_const_mul _ hpm_an (j + 1),
        tsTaylorCoeff_const_mul _ hzpm_an (j + 1),
        tsTaylorCoeff_mul_id hpm_an j,
        tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ m) (j + 1),
        tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ m) j]
      have hgam_m : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
        rw [show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by
          exact_mod_cast (show m = (m - 1) + 1 by omega), Real.Gamma_nat_eq_factorial]
      have hgam_mj1 : Real.Gamma ((m : ℝ) + ((j + 1 : ℕ) : ℝ)) = ((m + j).factorial : ℝ) := by
        rw [show (m : ℝ) + ((j + 1 : ℕ) : ℝ) = ((m + j : ℕ) : ℝ) + 1 by push_cast; ring,
          Real.Gamma_nat_eq_factorial]
      have hgam_mj0 : Real.Gamma ((m : ℝ) + (j : ℝ)) = ((m + j - 1).factorial : ℝ) := by
        rw [show (m : ℝ) + (j : ℝ) = ((m + j - 1 : ℕ) : ℝ) + 1 by
          exact_mod_cast (show m + j = (m + j - 1) + 1 by omega), Real.Gamma_nat_eq_factorial]
      have hamp_m1 : |tsAmp m| * ((m - 1 : ℕ) : ℝ) ≤ C_amp * ((m - 1).factorial : ℝ) := by
        have hfac : ((m - 1).factorial : ℝ) = ((m - 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ) := by
          have : m - 1 = (m - 2) + 1 := by omega
          rw [this, Nat.factorial_succ, Nat.cast_mul, ← this]
        rw [hfac]
        exact (mul_le_mul_of_nonneg_right (hCamp m hm2) (Nat.cast_nonneg _)).trans_eq (by ring)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
        ← mul_assoc]
      have hsub_fac : ((m + j - 1).factorial : ℝ) / (j.factorial : ℝ) ≤
          ((m + j).factorial : ℝ) / (((j + 1).factorial : ℝ)) := by
        have h1 : (m + j).factorial = (m + j) * (m + j - 1).factorial := by
          conv_lhs => rw [show m + j = (m + j - 1) + 1 by omega, Nat.factorial_succ]
          rw [show m + j - 1 + 1 = m + j by omega]
        rw [h1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
        have hjf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
        have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hjf (mul_pos hj1 hjf)]
        have hle : ((j + 1 : ℕ) : ℝ) ≤ ((m + j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg ((m + j - 1).factorial))) hjf.le
        push_cast at hle hmul ⊢
        linarith
      have ht_sum := norm_add_le
        (p0 * (((Real.Gamma ((m : ℝ) + ((j + 1 : ℕ) : ℝ)) /
          (Real.Gamma (m : ℝ) * (((j + 1).factorial : ℕ) : ℝ)) : ℝ) : ℂ) / χ₀ ^ (m + (j + 1))))
        (p1 * (((Real.Gamma ((m : ℝ) + (j : ℝ)) /
          (Real.Gamma (m : ℝ) * (j.factorial : ℝ)) : ℝ) : ℂ) / χ₀ ^ (m + j)))
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_pow, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Complex.norm_pow,
        hgam_m, hgam_mj1, hgam_mj0, show m + (j + 1) = m + j + 1 by omega] at ht_sum
      have hp1_le : ‖p1‖ * ((((m + j - 1).factorial : ℝ) /
          (((m - 1).factorial : ℝ) * (j.factorial : ℝ))) / ‖χ₀‖ ^ (m + j)) ≤
          (‖p1‖ * ‖χ₀‖) * ((((m + j).factorial : ℝ) /
            (((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ))) /
            ‖χ₀‖ ^ (m + j + 1)) := by
        have hrw_a : (((m + j - 1).factorial : ℝ) /
            (((m - 1).factorial : ℝ) * (j.factorial : ℝ))) =
            (((m + j - 1).factorial : ℝ) / (j.factorial : ℝ)) / ((m - 1).factorial : ℝ) := by ring
        have hrw_b : (((m + j).factorial : ℝ) /
            (((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ))) =
            (((m + j).factorial : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) /
              ((m - 1).factorial : ℝ) := by ring
        rw [hrw_a, hrw_b]
        have hm1f : (0 : ℝ) < ((m - 1).factorial : ℝ) := by positivity
        have hd := div_le_div_of_nonneg_right hsub_fac hm1f.le
        calc
          ‖p1‖ * ((((m + j - 1).factorial : ℝ) / (j.factorial : ℝ) / ((m - 1).factorial : ℝ)) /
              ‖χ₀‖ ^ (m + j))
            ≤ ‖p1‖ * (((((m + j).factorial : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) /
                ((m - 1).factorial : ℝ)) / ‖χ₀‖ ^ (m + j)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hd (pow_nonneg hR₀.le _)) (norm_nonneg _)
          _ = (‖p1‖ * ‖χ₀‖) * (((((m + j).factorial : ℝ) / (((j + 1).factorial : ℕ) : ℝ)) /
                ((m - 1).factorial : ℝ)) / ‖χ₀‖ ^ (m + j + 1)) := by
              rw [pow_succ ‖χ₀‖ (m + j)]; field_simp [hR₀.ne']
      have hsum_p01 : ‖p0 * (((Real.Gamma ((m : ℝ) + ((j + 1 : ℕ) : ℝ)) /
              (Real.Gamma (m : ℝ) * (((j + 1).factorial : ℕ) : ℝ)) : ℝ) : ℂ) /
              χ₀ ^ (m + (j + 1))) +
            p1 * (((Real.Gamma ((m : ℝ) + (j : ℝ)) /
              (Real.Gamma (m : ℝ) * (j.factorial : ℝ)) : ℝ) : ℂ) / χ₀ ^ (m + j))‖ ≤
          (‖p0‖ + ‖p1‖ * ‖χ₀‖) *
            ((((m + j).factorial : ℝ) /
              (((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ))) /
              ‖χ₀‖ ^ (m + j + 1)) := by
        rw [hgam_m, hgam_mj1, hgam_mj0, show m + (j + 1) = m + j + 1 by omega]
        linarith [ht_sum, hp1_le]
      calc
        (|tsAmp m| * ((m - 1 : ℕ) : ℝ)) *
            ‖p0 * (((Real.Gamma ((m : ℝ) + ((j + 1 : ℕ) : ℝ)) /
                (Real.Gamma (m : ℝ) * (((j + 1).factorial : ℕ) : ℝ)) : ℝ) : ℂ) /
                χ₀ ^ (m + (j + 1))) +
              p1 * (((Real.Gamma ((m : ℝ) + (j : ℝ)) /
                (Real.Gamma (m : ℝ) * (j.factorial : ℝ)) : ℝ) : ℂ) / χ₀ ^ (m + j))‖
          ≤ (C_amp * ((m - 1).factorial : ℝ)) *
              ((‖p0‖ + ‖p1‖ * ‖χ₀‖) *
                ((((m + j).factorial : ℝ) /
                  (((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ))) /
                  ‖χ₀‖ ^ (m + j + 1))) :=
            mul_le_mul hamp_m1 hsum_p01 (norm_nonneg _) (by positivity)
        _ = (C_amp * (‖p0‖ + ‖p1‖ * ‖χ₀‖)) * tsW1 b c m j := by
            have hχ' : tsSingulant₀ b c = χ₀ := rfl
            rw [tsW1_def, hχ']
            have hm1f : (((m - 1).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hj1f : (((j + 1).factorial : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hm1f, hj1f, hR₀.ne']
    -- Bound 3: `‖(tsAmp m) * [z^{j+1}] S3‖ ≤ (2 * C_amp * ‖tsAlpha2‖ * ‖χ₀‖) * tsW1 b c m j`
    have hS3_le : ‖(tsAmp m : ℂ) * tsTaylorCoeff S3 (j + 1)‖ ≤
        (2 * C_amp * ‖tsAlpha2 b c‖) * tsW1 b c m j := by
      dsimp only [S3]
      rw [tsTaylorCoeff_const_mul _ hP2_an (j + 1), norm_mul, norm_mul, norm_div, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_pow]
      have hamp_m1 : |tsAmp m| * ((m - 1 : ℕ) : ℝ) ≤ C_amp * ((m - 1).factorial : ℝ) := by
        have hfac : ((m - 1).factorial : ℝ) = ((m - 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ) := by
          have : m - 1 = (m - 2) + 1 := by omega
          rw [this, Nat.factorial_succ, Nat.cast_mul, ← this]
        rw [hfac]
        exact (mul_le_mul_of_nonneg_right (hCamp m hm2) (Nat.cast_nonneg _)).trans_eq (by ring)
      have hfac_cmp : ((m - 1).factorial : ℝ) * (((j + 1).factorial : ℕ) : ℝ) ≤
          ((m + j).factorial : ℝ) := by
        exact_mod_cast (by
          have h := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ m + j by omega)
          rw [show m + j - (m - 1) = j + 1 by omega] at h
          have hc_pos : 1 ≤ (m + j).choose (m - 1) := Nat.choose_pos (by omega)
          nlinarith)
      calc
        |tsAmp m| * ((‖tsAlpha2 b c‖ * ((m - 1 : ℕ) : ℝ) / ‖χ₀‖ ^ m) *
            ‖tsTaylorCoeff (tsP2 b c) (j + 1)‖)
          ≤ |tsAmp m| * ((‖tsAlpha2 b c‖ * ((m - 1 : ℕ) : ℝ) / ‖χ₀‖ ^ m) *
              (2 / ‖χ₀‖ ^ (j + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hP2_coeff (j + 1)) (by positivity)) (abs_nonneg _)
        _ = (2 * ‖tsAlpha2 b c‖) * (|tsAmp m| * ((m - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (m + j + 1) := by
            have hp : ‖χ₀‖ ^ (m + j + 1) = ‖χ₀‖ ^ m * ‖χ₀‖ ^ (j + 1) := by
              rw [← pow_add, show m + (j + 1) = m + j + 1 by omega]
            rw [hp]
            field_simp [hR₀.ne']
        _ ≤ (2 * ‖tsAlpha2 b c‖) * (C_amp * ((m - 1).factorial : ℝ)) / ‖χ₀‖ ^ (m + j + 1) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hamp_m1 (by positivity)) (pow_nonneg hR₀.le _)
        _ ≤ (2 * C_amp * ‖tsAlpha2 b c‖) * tsW1 b c m j := by
            have hχ' : tsSingulant₀ b c = χ₀ := rfl
            rw [tsW1_def, hχ']
            have hj1f : (0 : ℝ) < (((j + 1).factorial : ℕ) : ℝ) := by positivity
            have hdiv : ((m - 1).factorial : ℝ) / ‖χ₀‖ ^ (m + j + 1) ≤
                ((m + j).factorial : ℝ) /
                  ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1)) := by
              rw [div_le_div_iff₀ (pow_pos hR₀ _) (mul_pos hj1f (pow_pos hR₀ _))]
              exact (mul_le_mul_of_nonneg_right hfac_cmp (pow_nonneg hR₀.le _)).trans_eq' (by ring)
            calc
              (2 * ‖tsAlpha2 b c‖) * (C_amp * ((m - 1).factorial : ℝ)) / ‖χ₀‖ ^ (m + j + 1)
                = (2 * C_amp * ‖tsAlpha2 b c‖) *
                    (((m - 1).factorial : ℝ) / ‖χ₀‖ ^ (m + j + 1)) := by ring
              _ ≤ (2 * C_amp * ‖tsAlpha2 b c‖) *
                    (((m + j).factorial : ℝ) /
                      ((((j + 1).factorial : ℕ) : ℝ) * ‖χ₀‖ ^ (m + j + 1))) :=
                  mul_le_mul_of_nonneg_left hdiv (by positivity)
    -- Combine all 3 pieces
    have htri1 : ‖(tsAmp m : ℂ) * (tsTaylorCoeff S1 (j + 1) + tsTaylorCoeff S2 (j + 1) -
        tsTaylorCoeff S3 (j + 1))‖ ≤
        ‖(tsAmp m : ℂ) * tsTaylorCoeff S1 (j + 1)‖ +
          ‖(tsAmp m : ℂ) * tsTaylorCoeff S2 (j + 1)‖ +
          ‖(tsAmp m : ℂ) * tsTaylorCoeff S3 (j + 1)‖ := by
      rw [mul_sub, mul_add]
      have ha := norm_sub_le ((tsAmp m : ℂ) * tsTaylorCoeff S1 (j + 1) +
        (tsAmp m : ℂ) * tsTaylorCoeff S2 (j + 1)) ((tsAmp m : ℂ) * tsTaylorCoeff S3 (j + 1))
      have hb := norm_add_le ((tsAmp m : ℂ) * tsTaylorCoeff S1 (j + 1))
        ((tsAmp m : ℂ) * tsTaylorCoeff S2 (j + 1))
      linarith
    have hw_pos := (tsW1_pos hb.ne' hc m j).le
    have htot : 2 * ‖(tsAmp m : ℂ) * (tsTaylorCoeff S1 (j + 1) + tsTaylorCoeff S2 (j + 1) -
        tsTaylorCoeff S3 (j + 1))‖ ≤ C_ge2 * tsW1 b c m j := by
      have hsum3 : 2 * (‖(tsAmp m : ℂ) * tsTaylorCoeff S1 (j + 1)‖ +
          ‖(tsAmp m : ℂ) * tsTaylorCoeff S2 (j + 1)‖ +
          ‖(tsAmp m : ℂ) * tsTaylorCoeff S3 (j + 1)‖) ≤ C_ge2 * tsW1 b c m j := by
        dsimp only [C_ge2]
        nlinarith [hS1_le, hS2_le, hS3_le]
      exact (mul_le_mul_of_nonneg_left htri1 zero_le_two).trans hsum3
    exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hw_pos)

/-- Leading-order asymptotic agreement between `tsOmegaComp b c n` and
`tsOscillatoryAsymptoticTerm b c n` as `n → ∞`. -/
theorem tendsto_tsOmegaComp_sub_asymptotic {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      (tsOmegaComp b c n - tsOscillatoryAsymptoticTerm b c n) /
        ((Real.Gamma n : ℂ) / (‖tsSingulant₀ b c‖ : ℂ) ^ n))
      atTop (𝓝 0) := by
  obtain ⟨C_amp, hCamp_pos, hCamp⟩ := exists_tsAmp_bound
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hpac := (isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)
  have hKW_an : AnalyticAt ℂ (tsKW b c) 0 := (differentiableOn_tsKW hb hc).analyticAt hpac
  set K_kw : ℝ := ‖tsKW b c 0‖ * ‖χ₀‖ + ‖tsTaylorCoeff (tsKW b c) 1‖ * ‖χ₀‖ ^ 2 + 1
  -- Show norm tends to `0` along `n = m + 1` (`n ≥ 3`)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hamp_shift : Tendsto
      (fun n : ℕ ↦ |tsAmp (n - 1) / Real.Gamma (((n - 1 : ℕ) : ℝ) - 1) - 1|) atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp tendsto_tsAmp_div_gamma
    simpa only [Real.norm_eq_abs, Function.comp_def] using h1.comp (tendsto_sub_atTop_nat 1)
  have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun m ↦ by simp [one_div]
    exact h1.comp (tendsto_sub_atTop_nat 1)
  set maj : ℕ → ℝ := fun n ↦
    2 * C_amp * K_kw * ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) +
      2 * ‖tsAlpha2 b c‖ * |tsAmp (n - 1) / Real.Gamma (((n - 1 : ℕ) : ℝ) - 1) - 1|
  have hmaj_zero : Tendsto maj atTop (𝓝 0) := by
    simpa [maj] using (hinv_n.const_mul (2 * C_amp * K_kw)).add
      (hamp_shift.const_mul (2 * ‖tsAlpha2 b c‖))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_zero
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  set m := n - 1
  have hm2 : 2 ≤ m := by omega
  have hn_eq : n = m + 1 := by omega
  have hY0 : tsOmegaComp b c n = -(tsUPlus b c m 1 + starRingEnd ℂ (tsUPlus b c m 1)) := by
    rw [tsOmegaComp_def]
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte, show n - 1 = m from rfl]
    rw [tsYComp_def]
    simp only [show m ≠ 0 by omega, show m ≠ 1 by omega, ↓reduceIte, Finset.range_one,
      Finset.sum_singleton, Nat.sub_zero, Nat.zero_add, Nat.cast_one, one_mul,
      tsTaylorCoeff_zero_idx, tsP2_def, zero_div, tsUComp_def]
    ring
  have hasymp : tsOscillatoryAsymptoticTerm b c n =
      -(tsAlpha2 b c * ((Real.Gamma ((m + 1 : ℕ) : ℝ) : ℂ) / χ₀ ^ (m + 1)) +
        starRingEnd ℂ (tsAlpha2 b c * ((Real.Gamma ((m + 1 : ℕ) : ℝ) : ℂ) / χ₀ ^ (m + 1)))) := by
    have hm_eq := tsOscillatoryAsymptoticTerm_eq_matched (b := b) hc n
    dsimp only at hm_eq
    rw [hm_eq, tsStokesMatching_alpha₂ hc, ← tsAlpha2_def, hn_eq]
    simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal]
    ring
  -- Evaluate `tsUPlus b c m 1`
  have hpm1_an : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-(((m - 1 : ℕ) : ℤ)))) 0 :=
    (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
  have hup1 : tsUPlus b c m 1 =
      (tsAmp m : ℂ) * (tsKW b c 0 * (((m - 1 : ℕ) : ℂ) / χ₀ ^ m) +
          tsTaylorCoeff (tsKW b c) 1 * (1 / χ₀ ^ (m - 1))) +
        tsAlpha2 b c * ((tsAmp m / Real.Gamma ((m : ℝ) - 1) : ℝ) : ℂ) *
          ((Real.Gamma ((m + 1 : ℕ) : ℝ) : ℂ) / χ₀ ^ (m + 1)) := by
    rw [tsUPlus_def]
    simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, div_one, Nat.factorial_one, mul_one]
    rw [tsTaylorCoeff_mul hKW_an hpm1_an 1, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.sub_zero, Nat.sub_self, tsTaylorCoeff_zero_idx,
      tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ m - 1) 1,
      tsTaylorCoeff_inv_sub_pow hχ_ne (by omega : 1 ≤ m - 1) 0]
    have hgm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgam1 : Real.Gamma (((m - 1 : ℕ) : ℝ) + (1 : ℝ)) /
        (Real.Gamma ((m - 1 : ℕ) : ℝ) * (1 : ℝ)) = ((m - 1 : ℕ) : ℝ) := by
      rw [mul_one, Real.Gamma_add_one hgm1_pos.ne']
      field_simp [(Real.Gamma_pos_of_pos hgm1_pos).ne']
    have hgam0 : Real.Gamma (((m - 1 : ℕ) : ℝ) + (0 : ℝ)) /
        (Real.Gamma ((m - 1 : ℕ) : ℝ) * (1 : ℝ)) = 1 := by
      rw [add_zero, mul_one, div_self (Real.Gamma_pos_of_pos hgm1_pos).ne']
    have hgm_ratio : (((m - 1 : ℕ) : ℝ) * tsAmp m) / Real.Gamma (m : ℝ) =
        tsAmp m / Real.Gamma ((m : ℝ) - 1) := by
      have hrw : (m : ℝ) = (((m - 1 : ℕ) : ℝ)) + 1 := by
        exact_mod_cast (show m = (m - 1) + 1 by omega)
      have hsub : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by linarith
      rw [hsub, hrw, Real.Gamma_add_one hgm1_pos.ne']
      field_simp [hgm1_pos.ne', (Real.Gamma_pos_of_pos hgm1_pos).ne']
    simp only [Nat.cast_one, Nat.factorial_one, Nat.cast_zero, Nat.factorial_zero]
    rw [hgam1, hgam0, show m - 1 + 1 = m by omega, show m - 1 + 0 = m - 1 by omega,
      Complex.ofReal_natCast, Complex.ofReal_one]
    have hgm_ne : Real.Gamma (m : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
    have hbl_eq : tsAlpha2 b c * (((m - 1 : ℕ) : ℂ) * (tsAmp m : ℂ)) *
        ((Real.Gamma ((m : ℝ) + 1) / Real.Gamma (m : ℝ) : ℝ) : ℂ) / χ₀ ^ (m + 1) =
        tsAlpha2 b c * ((tsAmp m / Real.Gamma ((m : ℝ) - 1) : ℝ) : ℂ) *
          ((Real.Gamma ((m + 1 : ℕ) : ℝ) : ℂ) / χ₀ ^ (m + 1)) := by
      have hrw_m1 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hrw_m1, ← hgm_ratio]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hgm_ne]
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    rw [hχ', hbl_eq]
  set E_plus : ℂ := tsUPlus b c m 1 -
    tsAlpha2 b c * ((Real.Gamma ((m + 1 : ℕ) : ℝ) : ℂ) / χ₀ ^ (m + 1))
  have hdiff_num : tsOmegaComp b c n - tsOscillatoryAsymptoticTerm b c n =
      -(E_plus + starRingEnd ℂ E_plus) := by
    rw [hY0, hasymp]; dsimp only [E_plus]; rw [map_sub]; ring
  have hscale_norm : ‖(Real.Gamma (n : ℝ) : ℂ) / (‖χ₀‖ : ℂ) ^ n‖ =
      (m.factorial : ℝ) / ‖χ₀‖ ^ (m + 1) := by
    rw [hn_eq, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le,
      Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₀.le,
      Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  rw [hdiff_num, norm_div, norm_neg, hscale_norm]
  have h2E : ‖E_plus + starRingEnd ℂ E_plus‖ ≤ 2 * ‖E_plus‖ := by
    have ht := norm_add_le E_plus (starRingEnd ℂ E_plus)
    rwa [Complex.norm_conj, ← two_mul] at ht
  have hE_bound : ‖E_plus‖ ≤
      (C_amp * K_kw * (1 / (m : ℝ)) +
        ‖tsAlpha2 b c‖ * |tsAmp m / Real.Gamma ((m : ℝ) - 1) - 1|) *
        ((m.factorial : ℝ) / ‖χ₀‖ ^ (m + 1)) := by
    have hE_eq : E_plus =
        (tsAmp m : ℂ) * (tsKW b c 0 * (((m - 1 : ℕ) : ℂ) / χ₀ ^ m) +
            tsTaylorCoeff (tsKW b c) 1 * (1 / χ₀ ^ (m - 1))) +
          tsAlpha2 b c * ((tsAmp m / Real.Gamma ((m : ℝ) - 1) - 1 : ℝ) : ℂ) *
            ((Real.Gamma ((m + 1 : ℕ) : ℝ) : ℂ) / χ₀ ^ (m + 1)) := by
      dsimp only [E_plus]; rw [hup1]; push_cast; ring
    rw [hE_eq]
    have ht1 : ‖(tsAmp m : ℂ) * (tsKW b c 0 * (((m - 1 : ℕ) : ℂ) / χ₀ ^ m) +
        tsTaylorCoeff (tsKW b c) 1 * (1 / χ₀ ^ (m - 1)))‖ ≤
        (C_amp * K_kw * (1 / (m : ℝ))) * ((m.factorial : ℝ) / ‖χ₀‖ ^ (m + 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hin := norm_add_le (tsKW b c 0 * (((m - 1 : ℕ) : ℂ) / χ₀ ^ m))
        (tsTaylorCoeff (tsKW b c) 1 * (1 / χ₀ ^ (m - 1)))
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_pow, norm_mul, norm_div,
        norm_one, Complex.norm_pow] at hin
      have hin2 : ‖tsKW b c 0‖ * (((m - 1 : ℕ) : ℝ) / ‖χ₀‖ ^ m) +
          ‖tsTaylorCoeff (tsKW b c) 1‖ * (1 / ‖χ₀‖ ^ (m - 1)) ≤
          (K_kw * ((m - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (m + 1) := by
        have hm1_one : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hp_m : ‖χ₀‖ ^ (m + 1) = ‖χ₀‖ ^ m * ‖χ₀‖ := pow_succ _ _
        have hp_m1 : ‖χ₀‖ ^ (m + 1) = ‖χ₀‖ ^ (m - 1) * ‖χ₀‖ ^ 2 := by
          rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
        have hr1 : ‖tsKW b c 0‖ * (((m - 1 : ℕ) : ℝ) / ‖χ₀‖ ^ m) =
            (‖tsKW b c 0‖ * ‖χ₀‖ * ((m - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (m + 1) := by
          rw [hp_m]; field_simp [hR₀.ne']
        have hr2 : ‖tsTaylorCoeff (tsKW b c) 1‖ * (1 / ‖χ₀‖ ^ (m - 1)) ≤
            (‖tsTaylorCoeff (tsKW b c) 1‖ * ‖χ₀‖ ^ 2 * ((m - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (m + 1) := by
          have heq : ‖tsTaylorCoeff (tsKW b c) 1‖ * (1 / ‖χ₀‖ ^ (m - 1)) =
              (‖tsTaylorCoeff (tsKW b c) 1‖ * ‖χ₀‖ ^ 2) / ‖χ₀‖ ^ (m + 1) := by
            rw [hp_m1]; field_simp [hR₀.ne']
          rw [heq]
          exact div_le_div_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) hm1_one) (by positivity)
        have hsum_num : ‖tsKW b c 0‖ * ‖χ₀‖ * ((m - 1 : ℕ) : ℝ) +
            ‖tsTaylorCoeff (tsKW b c) 1‖ * ‖χ₀‖ ^ 2 * ((m - 1 : ℕ) : ℝ) ≤
            K_kw * ((m - 1 : ℕ) : ℝ) := by
          dsimp only [K_kw]
          nlinarith [Nat.cast_nonneg (α := ℝ) (m - 1)]
        have hdiv_sum : (‖tsKW b c 0‖ * ‖χ₀‖ * ((m - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (m + 1) +
            (‖tsTaylorCoeff (tsKW b c) 1‖ * ‖χ₀‖ ^ 2 * ((m - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (m + 1) ≤
            (K_kw * ((m - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (m + 1) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hsum_num (by positivity)
        linarith
      have hfac_m : (m.factorial : ℝ) =
          (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((m - 2).factorial : ℝ) := by
        have hm_s : m = (m - 1) + 1 := by omega
        have hm1_s : m - 1 = (m - 2) + 1 := by omega
        conv_lhs => rw [hm_s, Nat.factorial_succ, hm1_s, Nat.factorial_succ]
        rw [← hm1_s, ← hm_s]
        push_cast; ring
      calc
        |tsAmp m| * ‖tsKW b c 0 * (((m - 1 : ℕ) : ℂ) / χ₀ ^ m) +
            tsTaylorCoeff (tsKW b c) 1 * (1 / χ₀ ^ (m - 1))‖
          ≤ (C_amp * ((m - 2).factorial : ℝ)) *
              ((K_kw * ((m - 1 : ℕ) : ℝ)) / ‖χ₀‖ ^ (m + 1)) :=
            mul_le_mul (hCamp m hm2) (hin.trans hin2) (norm_nonneg _) (by positivity)
        _ = (C_amp * K_kw * (1 / (m : ℝ))) * ((m.factorial : ℝ) / ‖χ₀‖ ^ (m + 1)) := by
            rw [hfac_m]
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hm_ne, hR₀.ne']
    have ht2 : ‖tsAlpha2 b c * ((tsAmp m / Real.Gamma ((m : ℝ) - 1) - 1 : ℝ) : ℂ) *
        ((Real.Gamma ((m + 1 : ℕ) : ℝ) : ℂ) / χ₀ ^ (m + 1))‖ =
        (‖tsAlpha2 b c‖ * |tsAmp m / Real.Gamma ((m : ℝ) - 1) - 1|) *
          ((m.factorial : ℝ) / ‖χ₀‖ ^ (m + 1)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real,
        Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial,
        Real.norm_of_nonneg (by positivity), Complex.norm_pow]
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2.le).trans_eq (by ring))
  have hsc_pos : 0 < (m.factorial : ℝ) / ‖χ₀‖ ^ (m + 1) := by positivity
  rw [div_le_iff₀ hsc_pos]
  calc
    ‖E_plus + starRingEnd ℂ E_plus‖ ≤ 2 * ‖E_plus‖ := h2E
    _ ≤ 2 * ((C_amp * K_kw * (1 / (m : ℝ)) +
          ‖tsAlpha2 b c‖ * |tsAmp m / Real.Gamma ((m : ℝ) - 1) - 1|) *
          ((m.factorial : ℝ) / ‖χ₀‖ ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left hE_bound zero_le_two
    _ = maj n * ((m.factorial : ℝ) / ‖χ₀‖ ^ (m + 1)) := by
        dsimp only [maj, m]; ring

end Papers.arxiv_2509_14763
