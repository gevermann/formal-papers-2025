module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, L. Estefania
   Murcia-Lozano, Nikolaos Pallikarakis, "Neumann series of Bessel functions in direct and
   inverse spherically symmetric transmission eigenvalue problems", arXiv:2507.16554 (v1),
   https://arxiv.org/abs/2507.16554v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SingularSturmLiouville.Basic
public import PaperLib.Analysis.SingularSturmLiouville.NeumannBesselConvergence
public import PaperLib.Analysis.SingularSturmLiouville.NeumannBesselSeries
public import Papers.arxiv_2507_16554.Defs
public import Papers.arxiv_2507_16554.DirectProblem

import PaperLib.Analysis.SingularSturmLiouville.TransmutationRepresentation
import Mathlib.Analysis.Complex.AbsMax
import Papers.arxiv_2507_16554.SturmLiouvilleBasis

/-!
# Unconditional NSBF Expansions and Uniform Strip Convergence for Sturm–Liouville Solutions

This module connects the Section 2 Sturm–Liouville fundamental solutions (`slPhi`, `slS`, `slT`)
unconditionally to the Fourier–Legendre / Goursat transmutation machinery of
`SingularSturmLiouville`, proving the pointwise expansions, horizontal-strip convergence bounds,
and alternating-sign coefficient convergence under standard Lean axioms:

1. Pointwise series representations of `φ(ρ, x)`, `S(ρ, x)`, and `T(ρ, x)` (both in the `ρ ≠ 0`
   `j_{2m+1}(ρ x) / ρ` form and in the globally holomorphic `dslope` form), together with the
   time-reversal identity `T(ρ, x) = -S_rev(ρ, L - x)`.
2. Uniform horizontal-strip remainder estimates on `|Im ρ| ≤ C` (`Th NSBF old`), together with
   non-weighted uniform strip convergence of `S_N` and `T_N` via the maximum modulus principle on
   the unit disk.
3. Corrected alternating-sign series `∑_{m=0}^∞ (-1)^m g_m(x)/x = ω(x)` and
   `∑_{m=0}^∞ (-1)^m s_m(x)/x = ω(x)` (`Eqsn`) and vanishing of the three truncation accuracy
   indicators (`RemarkEpsilon`).

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): Section 2 (`Th NSBF old`, `eq:TTrun`, `Eqsn`) and Section 4.1
  (`RemarkEpsilon`).

## Formalization Notes

* `Eqsn` (line 203) omits the alternating sign `(-1)^m`; the sharp corrected identity is proved in
  `tendsto_signed_slNsbfCosCoeff_div_eq_omega` and `tendsto_signed_slNsbfSinCoeff_div_eq_omega`
  (with concrete counterexamples to the unsigned statement in `ErrataCounterexamples.lean`).
-/

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2507_16554

public section

/-! ### Real- and Complex-Potential NSBF Coefficients -/

/-- Cosine-type NSBF coefficient `g_m(x)` for a real potential `q ∈ L²(0, L)` on `[0, L]`. -/
noncomputable def slNsbfCosCoeff (L : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) : ℂ :=
  SingularSturmLiouville.nsbfCosCoeff L (fun t ↦ (q t : ℂ)) x m

theorem slNsbfCosCoeff_apply (L : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    slNsbfCosCoeff L q x m = SingularSturmLiouville.nsbfCosCoeff L (fun t ↦ (q t : ℂ)) x m := by
  simp [slNsbfCosCoeff]

/-- Sine-type NSBF coefficient `s_m(x)` for a real potential `q ∈ L²(0, L)` on `[0, L]`. -/
noncomputable def slNsbfSinCoeff (L : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) : ℂ :=
  SingularSturmLiouville.nsbfSinCoeff L (fun t ↦ (q t : ℂ)) x m

theorem slNsbfSinCoeff_apply (L : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    slNsbfSinCoeff L q x m = SingularSturmLiouville.nsbfSinCoeff L (fun t ↦ (q t : ℂ)) x m := by
  simp [slNsbfSinCoeff]

/-- Right-endpoint NSBF coefficient `t_m(x) = -s_{m, rev}(L - x)` for `T(ρ, x)`. -/
noncomputable def slNsbfTCoeff (L : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) : ℂ :=
  -slNsbfSinCoeff L (fun u ↦ q (L - u)) (L - x) m

theorem slNsbfTCoeff_apply (L : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    slNsbfTCoeff L q x m = -slNsbfSinCoeff L (fun u ↦ q (L - u)) (L - x) m := by
  simp [slNsbfTCoeff]

@[simp, grind =]
theorem slNsbfCosCoeff_zero_x (L : ℝ) (q : ℝ → ℝ) (m : ℕ) : slNsbfCosCoeff L q 0 m = 0 := by
  simp [slNsbfCosCoeff]

@[simp, grind =]
theorem slNsbfSinCoeff_zero_x (L : ℝ) (q : ℝ → ℝ) (m : ℕ) : slNsbfSinCoeff L q 0 m = 0 := by
  simp [slNsbfSinCoeff]

@[simp, grind =]
theorem slNsbfTCoeff_right (L : ℝ) (q : ℝ → ℝ) (m : ℕ) : slNsbfTCoeff L q L m = 0 := by
  simp [slNsbfTCoeff]

theorem slNsbfCosCoeff_im_eq_zero (L : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    (slNsbfCosCoeff L q x m).im = 0 :=
  SingularSturmLiouville.nsbfCosCoeff_im_eq_zero L q x m

theorem slNsbfSinCoeff_im_eq_zero (L : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    (slNsbfSinCoeff L q x m).im = 0 :=
  SingularSturmLiouville.nsbfSinCoeff_im_eq_zero L q x m

theorem slNsbfTCoeff_im_eq_zero (L : ℝ) (q : ℝ → ℝ) (x : ℝ) (m : ℕ) :
    (slNsbfTCoeff L q x m).im = 0 := by
  simp [slNsbfTCoeff, slNsbfSinCoeff_im_eq_zero]

theorem slNsbfCosCoeff_zero_potential (L x : ℝ) (m : ℕ) :
    slNsbfCosCoeff L (fun _ ↦ 0) x m = 0 := by
  simpa [slNsbfCosCoeff] using SingularSturmLiouville.nsbfCosCoeff_zero_potential L x m

theorem slNsbfSinCoeff_zero_potential (L x : ℝ) (m : ℕ) :
    slNsbfSinCoeff L (fun _ ↦ 0) x m = 0 := by
  simpa [slNsbfSinCoeff] using SingularSturmLiouville.nsbfSinCoeff_zero_potential L x m

theorem slNsbfTCoeff_zero_potential (L x : ℝ) (m : ℕ) :
    slNsbfTCoeff L (fun _ ↦ 0) x m = 0 := by
  simp [slNsbfTCoeff, slNsbfSinCoeff_zero_potential]

theorem slNsbfCosCoeff_zero_eq {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    slNsbfCosCoeff L q x 0 = nsbfCoeffG0 L q x := by
  rw [slNsbfCosCoeff_apply, SingularSturmLiouville.nsbfCosCoeff_zero _ _ hx.1,
    SingularSturmLiouville.transmutedCos_eq_fundC hL hq 0 hx, nsbfCoeffG0_apply, slPhi_apply,
    slPrimitive_def]

theorem slNsbfSinCoeff_zero_eq {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    slNsbfSinCoeff L q x 0 = nsbfCoeffS0 L q x := by
  rw [slNsbfSinCoeff_apply, SingularSturmLiouville.nsbfSinCoeff_zero _ _ hx.1,
    SingularSturmLiouville.transmutedSinc_eq_fundS hL hq 0 (Ioc_subset_Icc_self hx),
    nsbfCoeffS0_apply, slS_apply, slPrimitive_def]

/-! ### Time-Reversal Symmetry for `T(ρ, x)` and Pointwise NSBF Series -/

private lemma memLp_rev {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) :
    MemLp (fun u ↦ q (L - u)) 2 (volume.restrict (Ioc 0 L)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ L - u) volume volume := by
    have hneg : MeasurePreserving (fun u : ℝ ↦ -1 * u) volume volume := by
      refine ⟨measurable_const_mul (-1), ?_⟩
      simp
    simpa [Function.comp_def, sub_eq_add_neg] using (measurePreserving_add_left volume L).comp hneg
  have hq_ind : MemLp ((Ioc 0 L).indicator q) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr hq
  have hae : (fun u ↦ (Ioc 0 L).indicator q (L - u)) =ᵐ[volume.restrict (Ioc 0 L)]
      fun u ↦ q (L - u) := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton L)] with u hu hmem
    have hmem' : L - u ∈ Ioc 0 L :=
      ⟨sub_pos.mpr (lt_of_le_of_ne hmem.2 hu), sub_le_self L hmem.1.le⟩
    exact Set.indicator_of_mem hmem' q
  have haesm : AEStronglyMeasurable (fun u ↦ q (L - u)) (volume.restrict (Ioc 0 L)) :=
    ((hq_ind.comp_measurePreserving hmp).restrict (Ioc 0 L)).aestronglyMeasurable.congr hae
  have hsq : IntervalIntegrable (fun t ↦ (q t) ^ 2) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr hq.integrable_sq
  have hrev_sq : IntervalIntegrable (fun u ↦ (q (L - u)) ^ 2) volume 0 L := by
    simpa [sub_self, sub_zero] using (hsq.comp_sub_left L).symm
  exact (memLp_two_iff_integrable_sq haesm).mpr
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp hrev_sq)

private lemma slPrimitive_rev_eq {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (s : ℝ) (hs : s ∈ Icc 0 L) :
    slPrimitive (fun u ↦ q (L - u)) s =
      SingularSturmLiouville.timeRevPotential L (slPrimitive q) s + slPrimitive q L := by
  have hint : IntervalIntegrable q volume 0 L := intervalIntegrable_of_memLp hL hq
  have hs' : L - s ∈ uIcc 0 L := uIcc_of_le hL ▸ ⟨sub_nonneg.mpr hs.2, sub_le_self L hs.1⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left hs')) (hint.mono_set (uIcc_subset_uIcc_right hs'))
  simp_rw [slPrimitive_def]
  rw [intervalIntegral.integral_comp_sub_left q L, sub_zero,
    SingularSturmLiouville.timeRevPotential_apply]
  linarith

/-- Time-reversal identity for the right-endpoint solution:
`T(ρ, x) = -S_rev(ρ, L - x)` for `0 ≤ L`, `q ∈ L²(0, L)`, and `x ∈ [0, L]`. -/
theorem slT_eq_neg_slS_rev {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    slT L q ρ x = -slS L (fun u ↦ q (L - u)) ρ (L - x) := by
  have hσ := memLp_slPrimitive hL hq
  have hσ_rev := SingularSturmLiouville.memLp_timeRevPotential hL hσ
  let tQ : ℝ → ℂ := fun t ↦
    slPhi L q ρ L * SingularSturmLiouville.fundSQuasi L (slPrimitive q) t (ρ ^ 2) -
      SingularSturmLiouville.fundCQuasi L (slPrimitive q) t (ρ ^ 2) * slS L q ρ L
  have hsol_rev : SingularSturmLiouville.IsSturmLiouvilleSol L
      (SingularSturmLiouville.timeRevPotential L (slPrimitive q)) (ρ ^ 2)
      (fun u ↦ slT L q ρ (L - u)) (fun u ↦ -tQ (L - u)) :=
    (isSturmLiouvilleSol_slT hL hq ρ).timeRev hσ
  have hLmem : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  have ht0 : slT L q ρ L = 0 := slT_right L q ρ
  have htQ0 : -tQ L = -1 := by
    have hW := SingularSturmLiouville.fund_wronskian_eq_one hL hσ hLmem (ρ ^ 2)
    rw [← slPhi_apply, ← slS_apply] at hW
    simp only [tQ]
    linear_combination -hW
  have hlx : L - x ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩
  have hlin := SingularSturmLiouville.eq_linear_comb_of_isSturmLiouvilleSol hσ_rev hsol_rev hlx
  rw [sub_zero, ht0, htQ0, zero_mul, neg_one_mul, zero_add, sub_sub_cancel] at hlin
  have hae : slPrimitive (fun u ↦ q (L - u)) =ᵐ[volume.restrict (Ioc 0 L)]
      fun s ↦ SingularSturmLiouville.timeRevPotential L (slPrimitive q) s + slPrimitive q L := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    exact Eventually.of_forall fun s hs ↦ slPrimitive_rev_eq hL hq s (Ioc_subset_Icc_self hs)
  have hgauge := SingularSturmLiouville.fundS_add_const hL hσ_rev (slPrimitive q L) hlx (ρ ^ 2)
  have hcongr := SingularSturmLiouville.fundS_eq_of_ae_eq hae (L - x) (ρ ^ 2)
  rw [slS_apply, hcongr, hgauge, ← hlin]

/-- **Complex-potential NSBF expansion of `φ(ρ, x)`** (`Th NSBF old`, complex `q ∈ L²(0, L)`). -/
theorem hasSum_transmutedCos_sphericalBesselJ_complex {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasSum
      (fun m : ℕ ↦
        SingularSturmLiouville.nsbfCosCoeff L q x m *
          Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)))
      (SingularSturmLiouville.transmutedCos L q ρ x - Complex.cos (ρ * (x : ℂ))) :=
  SingularSturmLiouville.hasSum_transmutedCos_sphericalBesselJ hL hq ρ hx

/-- **Complex-potential holomorphic NSBF expansion of `S(ρ, x)`** (`Th NSBF old`). -/
theorem hasSum_transmutedSinc_dslope_complex {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasSum
      (fun m : ℕ ↦
        SingularSturmLiouville.nsbfSinCoeff L q x m *
          sphericalBesselOddKernel m (x : ℂ) ρ)
      (SingularSturmLiouville.transmutedSinc L q ρ x - (x : ℂ) * complexSinc (ρ * (x : ℂ))) := by
  have h := SingularSturmLiouville.hasSum_transmutedSinc_dslope hL hq ρ hx
  simpa only [sphericalBesselOddKernel_def, complexSinc_def] using h

/-- **Complex-potential uniform horizontal-strip remainder estimate** (`Th NSBF old`). -/
theorem nsbf_uniform_strip_approx_complex {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) :
    ∃ eps : ℕ → ℝ → ℝ,
      (∀ x ∈ Icc 0 L, ∀ N : ℕ, 0 < eps N x) ∧
      (∀ x ∈ Icc 0 L, Tendsto (fun N : ℕ ↦ eps N x) atTop (nhds 0)) ∧
      ∀ C : ℝ, 0 < C → ∀ x ∈ Icc 0 L, ∀ N : ℕ, ∀ ρ : ℂ, |ρ.im| ≤ C →
        ‖ρ * SingularSturmLiouville.transmutedSinc L q ρ x -
            (Complex.sin (ρ * (x : ℂ)) +
              ∑ m ∈ Finset.range N,
                SingularSturmLiouville.nsbfSinCoeff L q x m *
                  Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)))‖ ≤
            eps N x * Real.sinh (C * x) / C ∧
          ‖SingularSturmLiouville.transmutedCos L q ρ x -
            (Complex.cos (ρ * (x : ℂ)) +
              ∑ m ∈ Finset.range N,
                SingularSturmLiouville.nsbfCosCoeff L q x m *
                  Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)))‖ ≤
            eps N x * Real.sinh (C * x) / C :=
  SingularSturmLiouville.nsbf_uniform_strip_approx hL hq

/-- **Unconditional NSBF expansion of `φ(ρ, x)`** (`Th NSBF old`). -/
theorem hasSum_slPhi_sphericalBesselJ {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasSum
      (fun m : ℕ ↦ slNsbfCosCoeff L q x m * Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)))
      (slPhi L q ρ x - Complex.cos (ρ * (x : ℂ))) := by
  have h := SingularSturmLiouville.hasSum_fundC_sphericalBesselJ hL hq ρ hx
  simpa only [slNsbfCosCoeff_apply, slPhi_apply, slPrimitive_def] using h

/-- Pointwise NSBF series identity `φ(ρ, x) = cos(ρ x) + ∑' m, g_m(x) j_{2m}(ρ x)`. -/
theorem slPhi_eq_cos_add_tsum {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    slPhi L q ρ x = Complex.cos (ρ * (x : ℂ)) +
      ∑' m : ℕ, slNsbfCosCoeff L q x m * Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)) := by
  linear_combination -(hasSum_slPhi_sphericalBesselJ hL hq ρ hx).tsum_eq

/-- **Unconditional NSBF expansion of `ρ S(ρ, x)`** (`Th NSBF old`). -/
theorem hasSum_mul_slS_sphericalBesselJ {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasSum
      (fun m : ℕ ↦ slNsbfSinCoeff L q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)))
      (ρ * slS L q ρ x - Complex.sin (ρ * (x : ℂ))) := by
  have h := SingularSturmLiouville.hasSum_mul_fundS_sphericalBesselJ hL hq ρ hx
  simpa only [slNsbfSinCoeff_apply, slS_apply, slPrimitive_def] using h

/-- **Unconditional NSBF expansion of `S(ρ, x)` for `ρ ≠ 0`** (`Th NSBF old`). -/
theorem hasSum_slS_sphericalBesselJ {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    HasSum
      (fun m : ℕ ↦
        (slNsbfSinCoeff L q x m / ρ) * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)))
      (slS L q ρ x - Complex.sin (ρ * (x : ℂ)) / ρ) := by
  have hqC : MemLp (fun t ↦ (q t : ℂ)) 2 (volume.restrict (Ioc 0 L)) := hq.ofReal
  have h := SingularSturmLiouville.hasSum_transmutedSinc_sphericalBesselJ hL hqC hρ hx
  simpa only [slNsbfSinCoeff_apply, slS_apply, slPrimitive_def,
    ← SingularSturmLiouville.transmutedSinc_eq_fundS hL hq ρ hx] using h

/-- **Holomorphic NSBF expansion of `S(ρ, x)` across all `ρ : ℂ`** (`Th NSBF old`). -/
theorem hasSum_slS_dslope {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasSum
      (fun m : ℕ ↦ slNsbfSinCoeff L q x m * sphericalBesselOddKernel m (x : ℂ) ρ)
      (slS L q ρ x - (x : ℂ) * complexSinc (ρ * (x : ℂ))) := by
  have hqC : MemLp (fun t ↦ (q t : ℂ)) 2 (volume.restrict (Ioc 0 L)) := hq.ofReal
  have h := SingularSturmLiouville.hasSum_transmutedSinc_dslope hL hqC ρ hx
  simpa only [slNsbfSinCoeff_apply, slS_apply, slPrimitive_def,
    ← SingularSturmLiouville.transmutedSinc_eq_fundS hL hq ρ hx,
    sphericalBesselOddKernel_def, complexSinc_def] using h

/-- Pointwise NSBF series identity `S(ρ, x) = sin(ρ x)/ρ + (1/ρ) ∑' m, s_m(x) j_{2m+1}(ρ x)`. -/
theorem slS_eq_sin_div_add_tsum {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    slS L q ρ x = Complex.sin (ρ * (x : ℂ)) / ρ + (1 / ρ) *
      ∑' m : ℕ, slNsbfSinCoeff L q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)) := by
  have hqC : MemLp (fun t ↦ (q t : ℂ)) 2 (volume.restrict (Ioc 0 L)) := hq.ofReal
  have h := SingularSturmLiouville.transmutedSinc_eq_sin_div_add_tsum hL hqC hρ hx
  simpa only [slNsbfSinCoeff_apply, slS_apply, slPrimitive_def,
    ← SingularSturmLiouville.transmutedSinc_eq_fundS hL hq ρ hx] using h

private lemma complexSinc_neg (z : ℂ) : complexSinc (-z) = complexSinc z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [complexSinc_of_ne_zero (neg_ne_zero.mpr hz), complexSinc_of_ne_zero hz, Complex.sin_neg,
      neg_div_neg_eq]

/-- Relating `nsbfPartialT` to `-nsbfPartialS` on the reversed spatial coordinate `L - x`. -/
theorem nsbfPartialT_eq_neg_nsbfPartialS (N : ℕ) (L : ℝ) (s_rev : ℕ → ℂ) (ρ : ℂ) (x : ℝ) :
    nsbfPartialT N L (fun m ↦ -s_rev m) ρ x = -nsbfPartialS N s_rev ρ (L - x) := by
  rw [nsbfPartialT_apply, nsbfPartialS_apply]
  have h1 : ((x - L : ℝ) : ℂ) * complexSinc (ρ * ((x - L : ℝ) : ℂ)) =
      -((L - x : ℝ) : ℂ) * complexSinc (ρ * ((L - x : ℝ) : ℂ)) := by
    rw [show ρ * ((x - L : ℝ) : ℂ) = -(ρ * ((L - x : ℝ) : ℂ)) by push_cast; ring, complexSinc_neg]
    push_cast; ring
  rw [h1]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- **Unconditional NSBF expansion of `ρ T(ρ, x)`** (`eq:TTrun`). -/
theorem hasSum_mul_slT_sphericalBesselJ {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasSum
      (fun m : ℕ ↦
        slNsbfTCoeff L q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * ((L - x : ℝ) : ℂ)))
      (ρ * slT L q ρ x - Complex.sin (ρ * ((x - L : ℝ) : ℂ))) := by
  have hlx : L - x ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩
  have h := (hasSum_mul_slS_sphericalBesselJ hL (memLp_rev hL hq) ρ hlx).neg
  rw [show ρ * slT L q ρ x - Complex.sin (ρ * ((x - L : ℝ) : ℂ)) =
      -(ρ * slS L (fun u ↦ q (L - u)) ρ (L - x) - Complex.sin (ρ * ((L - x : ℝ) : ℂ))) by
    rw [slT_eq_neg_slS_rev hL hq ρ hx,
      show ρ * ((x - L : ℝ) : ℂ) = -(ρ * ((L - x : ℝ) : ℂ)) by push_cast; ring, Complex.sin_neg]
    ring]
  refine h.congr_fun fun m ↦ ?_
  rw [slNsbfTCoeff_apply]; ring

/-- **Unconditional NSBF expansion of `T(ρ, x)` for `ρ ≠ 0`** (`eq:TTrun`). -/
theorem hasSum_slT_sphericalBesselJ {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    HasSum
      (fun m : ℕ ↦
        (slNsbfTCoeff L q x m / ρ) * Complex.sphericalBesselJ (2 * m + 1) (ρ * ((L - x : ℝ) : ℂ)))
      (slT L q ρ x - Complex.sin (ρ * ((x - L : ℝ) : ℂ)) / ρ) := by
  have h := (hasSum_mul_slT_sphericalBesselJ hL hq ρ hx).mul_left ρ⁻¹
  rw [show ρ⁻¹ * (ρ * slT L q ρ x - Complex.sin (ρ * ((x - L : ℝ) : ℂ))) =
      slT L q ρ x - Complex.sin (ρ * ((x - L : ℝ) : ℂ)) / ρ by field_simp [hρ]] at h
  exact h.congr_fun fun m ↦ by field_simp [hρ]

/-- **Holomorphic NSBF expansion of `T(ρ, x)` across all `ρ : ℂ`** (`eq:TTrun`). -/
theorem hasSum_slT_dslope {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasSum
      (fun m : ℕ ↦ slNsbfTCoeff L q x m * sphericalBesselOddKernel m ((L - x : ℝ) : ℂ) ρ)
      (slT L q ρ x - ((x - L : ℝ) : ℂ) * complexSinc (ρ * ((x - L : ℝ) : ℂ))) := by
  have hlx : L - x ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩
  have h := (hasSum_slS_dslope hL (memLp_rev hL hq) ρ hlx).neg
  rw [show slT L q ρ x - ((x - L : ℝ) : ℂ) * complexSinc (ρ * ((x - L : ℝ) : ℂ)) =
      -(slS L (fun u ↦ q (L - u)) ρ (L - x) -
        ((L - x : ℝ) : ℂ) * complexSinc (ρ * ((L - x : ℝ) : ℂ))) by
    rw [slT_eq_neg_slS_rev hL hq ρ hx,
      show ρ * ((x - L : ℝ) : ℂ) = -(ρ * ((L - x : ℝ) : ℂ)) by push_cast; ring, complexSinc_neg]
    push_cast; ring]
  refine h.congr_fun fun m ↦ ?_
  rw [slNsbfTCoeff_apply]; ring

/-- Pointwise NSBF series identity (`eq:TTrun`) for `T(ρ, x)` (`ρ ≠ 0`). -/
theorem slT_eq_sin_div_add_tsum {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    slT L q ρ x = Complex.sin (ρ * ((x - L : ℝ) : ℂ)) / ρ + (1 / ρ) *
      ∑' m : ℕ, slNsbfTCoeff L q x m *
        Complex.sphericalBesselJ (2 * m + 1) (ρ * ((L - x : ℝ) : ℂ)) := by
  have h := (hasSum_mul_slT_sphericalBesselJ hL hq ρ hx).tsum_eq
  have hmul : ρ * slT L q ρ x = Complex.sin (ρ * ((x - L : ℝ) : ℂ)) +
      ∑' m : ℕ, slNsbfTCoeff L q x m *
        Complex.sphericalBesselJ (2 * m + 1) (ρ * ((L - x : ℝ) : ℂ)) := by
    rw [h]; ring
  have hdiv := congrArg (· / ρ) hmul
  rw [mul_div_cancel_left₀ _ hρ, add_div] at hdiv
  simpa [div_eq_mul_inv, mul_comm] using hdiv

/-! ### Uniform Horizontal-Strip Remainder Bounds (`Th NSBF old`) -/

/-- For all `ρ : ℂ`, `ρ * S_N(ρ, x) = sin(ρ x) + ∑_{m < N} s_m j_{2m+1}(ρ x)`. -/
theorem mul_nsbfPartialS (N : ℕ) (s : ℕ → ℂ) (ρ : ℂ) (x : ℝ) :
    ρ * nsbfPartialS N s ρ x =
      Complex.sin (ρ * (x : ℂ)) +
        ∑ m ∈ Finset.range N, s m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)) := by
  by_cases hρ : ρ = 0
  · subst hρ
    simp [Complex.sphericalBesselJ_succ_zero_arg]
  · rw [nsbfPartialS_of_ne_zero N s hρ x]
    field_simp [hρ]

/-- **Uniform horizontal-strip NSBF remainder bound** (`Th NSBF old`, Theorem 1):
for `0 ≤ L` and `q ∈ L²(0, L)`, there exists `ε̃ N x > 0` with `ε̃ N x → 0` as `N → ∞` such that
`‖ρ S(ρ, x) - ρ S_N(ρ, x)‖ ≤ ε̃ N x sinh(C x) / C` and
`‖φ(ρ, x) - φ_N(ρ, x)‖ ≤ ε̃ N x sinh(C x) / C` on `|Im ρ| ≤ C`. -/
theorem sl_uniform_strip_approx {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) :
    ∃ eps : ℕ → ℝ → ℝ,
      (∀ x ∈ Icc 0 L, ∀ N : ℕ, 0 < eps N x) ∧
      (∀ x ∈ Icc 0 L, Tendsto (fun N : ℕ ↦ eps N x) atTop (nhds 0)) ∧
      ∀ C : ℝ, 0 < C → ∀ x ∈ Icc 0 L, ∀ N : ℕ, ∀ ρ : ℂ, |ρ.im| ≤ C →
        ‖ρ * slS L q ρ x - ρ * nsbfPartialS N (slNsbfSinCoeff L q x) ρ x‖ ≤
            eps N x * Real.sinh (C * x) / C ∧
          ‖slPhi L q ρ x - nsbfPartialPhi N (slNsbfCosCoeff L q x) ρ x‖ ≤
            eps N x * Real.sinh (C * x) / C := by
  obtain ⟨eps, hpos, hlim, hbd⟩ := SingularSturmLiouville.fund_uniform_strip_approx hL hq
  refine ⟨eps, hpos, hlim, fun C hC x hx N ρ hρ ↦ ?_⟩
  rw [slS_apply, slPhi_apply, slPrimitive_def, mul_nsbfPartialS, nsbfPartialPhi_apply]
  exact hbd C hC x hx N ρ hρ

/-- Unconditional witness of `HasUniformNsbfApprox` for every `q ∈ L²(0, L)`. -/
theorem hasUniformNsbfApprox_sl {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) :
    HasUniformNsbfApprox L q (fun m x ↦ slNsbfCosCoeff L q x m)
      (fun m x ↦ slNsbfSinCoeff L q x m) := by
  rw [hasUniformNsbfApprox_iff]
  obtain ⟨eps, _, hlim, hbd⟩ := sl_uniform_strip_approx hL hq
  intro C hC x hx ε hε
  let M : ℝ := Real.sinh (C * x) / C
  have htend : Tendsto (fun N : ℕ ↦ eps N x * M) atTop (nhds 0) := by
    simpa only [zero_mul] using (hlim x hx).mul_const M
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨N₀, fun N hN ρ hρ ↦ ?_⟩
  obtain ⟨hS, hPhi⟩ := hbd C hC x hx N ρ hρ
  have hlt : eps N x * M < ε := hN₀ N hN
  rw [mul_div_assoc] at hS hPhi
  exact ⟨hS.trans hlt.le, hPhi.trans hlt.le⟩

/-- Maximum-modulus passage from a bound on `‖ρ * f ρ‖` over `|Im ρ| ≤ max C 1` to a uniform
bound on `‖f ρ‖` over `|Im ρ| ≤ C` for entire functions `f`. -/
theorem norm_le_strip_of_mul_norm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C B : ℝ}
    (hB : ∀ ρ : ℂ, |ρ.im| ≤ max C 1 → ‖ρ * f ρ‖ ≤ B) :
    ∀ ρ : ℂ, |ρ.im| ≤ C → ‖f ρ‖ ≤ B := by
  intro ρ hρ
  by_cases hnorm : 1 ≤ ‖ρ‖
  · have hmul := hB ρ (hρ.trans (le_max_left C 1))
    rw [norm_mul] at hmul
    exact (le_mul_of_one_le_left (norm_nonneg (f ρ)) hnorm).trans hmul
  · push Not at hnorm
    have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖f z‖ ≤ B := fun z hz ↦ by
      rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hz
      have hzim : |z.im| ≤ max C 1 :=
        (Complex.abs_im_le_norm z).trans (hz.le.trans (le_max_right C 1))
      have hmul := hB z hzim
      simpa [norm_mul, hz, one_mul] using hmul
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hf.diffContOnCl hfront (subset_closure (mem_ball_zero_iff.mpr hnorm))

/-- Non-weighted uniform horizontal-strip remainder bound for `S(ρ, x) - S_N(ρ, x)` on
`|Im ρ| ≤ C`, derived from `sl_uniform_strip_approx` via the maximum modulus principle on
`Metric.ball 0 1`. -/
theorem slS_uniform_strip_approx {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) :
    ∃ eps : ℕ → ℝ → ℝ,
      (∀ x ∈ Icc 0 L, ∀ N : ℕ, 0 < eps N x) ∧
      (∀ x ∈ Icc 0 L, Tendsto (fun N : ℕ ↦ eps N x) atTop (nhds 0)) ∧
      ∀ C : ℝ, 0 < C → ∀ x ∈ Icc 0 L, ∀ N : ℕ, ∀ ρ : ℂ, |ρ.im| ≤ C →
        ‖slS L q ρ x - nsbfPartialS N (slNsbfSinCoeff L q x) ρ x‖ ≤
          eps N x * Real.sinh (max C 1 * x) / max C 1 := by
  obtain ⟨eps, hpos, hlim, hbd⟩ := sl_uniform_strip_approx hL hq
  refine ⟨eps, hpos, hlim, fun C hC x hx N ρ hρ ↦ ?_⟩
  have hdiff : Differentiable ℂ (fun z ↦ slS L q z x - nsbfPartialS N (slNsbfSinCoeff L q x) z x) :=
    (differentiable_slS hL hq hx).sub (differentiable_nsbfPartialS N _ x)
  have hmax : 0 < max C 1 := lt_of_lt_of_le hC (le_max_left C 1)
  refine norm_le_strip_of_mul_norm_le hdiff (fun z hz ↦ ?_) ρ hρ
  have h1 := (hbd (max C 1) hmax x hx N z hz).1
  rwa [← mul_sub] at h1

/-- Non-weighted uniform horizontal-strip remainder bound for `T(ρ, x) - T_N(ρ, x)` on
`|Im ρ| ≤ C` (`eq:TTrun`). -/
theorem slT_uniform_strip_approx {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) :
    ∃ eps : ℕ → ℝ → ℝ,
      (∀ x ∈ Icc 0 L, ∀ N : ℕ, 0 < eps N x) ∧
      (∀ x ∈ Icc 0 L, Tendsto (fun N : ℕ ↦ eps N x) atTop (nhds 0)) ∧
      ∀ C : ℝ, 0 < C → ∀ x ∈ Icc 0 L, ∀ N : ℕ, ∀ ρ : ℂ, |ρ.im| ≤ C →
        ‖slT L q ρ x - nsbfPartialT N L (slNsbfTCoeff L q x) ρ x‖ ≤
          eps N x * Real.sinh (max C 1 * (L - x)) / max C 1 := by
  obtain ⟨epsRev, hpos, hlim, hbd⟩ := slS_uniform_strip_approx hL (memLp_rev hL hq)
  refine ⟨fun N x ↦ epsRev N (L - x), fun x hx N ↦ hpos (L - x) ⟨sub_nonneg.mpr hx.2,
      sub_le_self L hx.1⟩ N,
    fun x hx ↦ hlim (L - x) ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩,
    fun C hC x hx N ρ hρ ↦ ?_⟩
  have hlx : L - x ∈ Icc 0 L := ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩
  have hTdiff : slT L q ρ x - nsbfPartialT N L (slNsbfTCoeff L q x) ρ x =
      -(slS L (fun u ↦ q (L - u)) ρ (L - x) -
        nsbfPartialS N (slNsbfSinCoeff L (fun u ↦ q (L - u)) (L - x)) ρ (L - x)) := by
    rw [slT_eq_neg_slS_rev hL hq ρ hx, show slNsbfTCoeff L q x =
        fun m ↦ -slNsbfSinCoeff L (fun u ↦ q (L - u)) (L - x) m from rfl,
      nsbfPartialT_eq_neg_nsbfPartialS]
    ring
  rw [hTdiff, norm_neg]
  exact hbd C hC (L - x) hlx N ρ hρ

/-! ### Corrected Alternating-Sign `Eqsn` and Truncation Indicator Convergence -/

/-- Corrected cosine series identity (`Eqsn` with alternating signs):
`∑_{m < N} (-1)^m g_m(x) / x → ω(x)` as `N → ∞` for `x ∈ (0, L]`. -/
theorem tendsto_signed_slNsbfCosCoeff_div_eq_omega {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m * slNsbfCosCoeff L q x m / (x : ℂ))
      atTop (nhds (nsbfOmega q x)) := by
  have hqC : MemLp (fun t ↦ (q t : ℂ)) 2 (volume.restrict (Ioc 0 L)) := hq.ofReal
  have h : Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        SingularSturmLiouville.nsbfMomentEven L (fun t ↦ (q t : ℂ)) x m / (x : ℂ))
      atTop (nhds (nsbfOmega q x)) := by
    convert SingularSturmLiouville.nsbfMomentEven_tendsto_half_integral hL hqC hx
    rw [nsbfOmega_apply, intervalIntegral.integral_ofReal]
    push_cast; rfl
  refine h.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [slNsbfCosCoeff_apply, SingularSturmLiouville.nsbfCosCoeff_def, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Corrected sine series identity (`Eqsn` with alternating signs):
`∑_{m < N} (-1)^m s_m(x) / x → ω(x)` as `N → ∞` for `x ∈ (0, L]`. -/
theorem tendsto_signed_slNsbfSinCoeff_div_eq_omega {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m * slNsbfSinCoeff L q x m / (x : ℂ))
      atTop (nhds (nsbfOmega q x)) := by
  have hqC : MemLp (fun t ↦ (q t : ℂ)) 2 (volume.restrict (Ioc 0 L)) := hq.ofReal
  have h : Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        SingularSturmLiouville.nsbfMomentOdd L (fun t ↦ (q t : ℂ)) x m / (x : ℂ))
      atTop (nhds (nsbfOmega q x)) := by
    convert SingularSturmLiouville.nsbfMomentOdd_tendsto_half_integral hL hqC hx
    rw [nsbfOmega_apply, intervalIntegral.integral_ofReal]
    push_cast; rfl
  refine h.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [slNsbfSinCoeff_apply, SingularSturmLiouville.nsbfSinCoeff_def, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Convergence `ε_{2,N}(x) → 0` for the signed cosine NSBF coefficients of `q ∈ L²(0, L)`. -/
theorem tendsto_signed_slNsbfIndicator2_zero {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    Tendsto
      (fun N ↦ nsbfIndicator2 N (fun m ↦ (-1 : ℂ) ^ m * slNsbfCosCoeff L q x m) q x)
      atTop (nhds 0) :=
  tendsto_nsbfIndicator2_zero_of_tendsto (tendsto_signed_slNsbfCosCoeff_div_eq_omega hL hq hx)

/-- Convergence `ε_{3,N}(x) → 0` for the signed sine NSBF coefficients of `q ∈ L²(0, L)`. -/
theorem tendsto_signed_slNsbfIndicator3_zero {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    Tendsto
      (fun N ↦ nsbfIndicator3 N (fun m ↦ (-1 : ℂ) ^ m * slNsbfSinCoeff L q x m) q x)
      atTop (nhds 0) :=
  tendsto_nsbfIndicator3_zero_of_tendsto (tendsto_signed_slNsbfSinCoeff_div_eq_omega hL hq hx)

/-- Convergence `ε_{1,N}(x) → 0` for the signed NSBF coefficients of `q ∈ L²(0, L)`. -/
theorem tendsto_signed_slNsbfIndicator1_zero {L : ℝ} (hL : 0 ≤ L) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    Tendsto
      (fun N ↦ nsbfIndicator1 N (fun m ↦ (-1 : ℂ) ^ m * slNsbfCosCoeff L q x m)
        (fun m ↦ (-1 : ℂ) ^ m * slNsbfSinCoeff L q x m))
      atTop (nhds 0) :=
  tendsto_nsbfIndicator1_zero_of_tendsto hx.1.ne'
    (tendsto_signed_slNsbfCosCoeff_div_eq_omega hL hq hx)
    (tendsto_signed_slNsbfSinCoeff_div_eq_omega hL hq hx)

end

end Papers.arxiv_2507_16554
