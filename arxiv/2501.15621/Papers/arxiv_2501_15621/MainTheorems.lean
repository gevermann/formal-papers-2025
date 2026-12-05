module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shikun Cui and Dmitry E. Pelinovsky, "Instability bands for periodic traveling waves in the
modified Korteweg-de Vries equation", arXiv:2501.15621 (v1), https://arxiv.org/abs/2501.15621.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_15621.DegenerateLimits
public import Papers.arxiv_2501_15621.FloquetInstability
public import Papers.arxiv_2501_15621.LaxPairSquaredEigenfunctions
public import Papers.arxiv_2501_15621.PeriodicWaveforms
public import Papers.arxiv_2501_15621.SpectralCorrespondence
public import Papers.arxiv_2501_15621.SpectralCorrespondenceReverse
public import Papers.arxiv_2501_15621.StabilitySpectra
public import Papers.arxiv_2501_15621.TravelingWaves

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Spectral Stability and Instability Theorems for Periodic mKdV Traveling Waves

This module assembles the headline PDE spectral stability and instability theorems of Cui and
Pelinovsky (`arXiv:2501.15621v1`) by combining the explicit elliptic traveling-wave waveforms,
bidirectional AKNS-to-linearized-mKdV spectral correspondence, Kamchatnov root factorization,
and global Floquet-integral positivity, all proved under standard Lean axioms:

1. **Theorem 1 (`theorem_stab`, `periodicWaveform1_invariant_and_stabilitySpectrum`)**:
   for the four-real-root periodic traveling wave `U = periodicWaveform1 u₁ u₂ u₃ u₄` with
   `u₄ ≤ u₃ < u₂ < u₁` satisfying the Vieta relations, whenever the genuine PDE Lax spectrum
   `laxSpectrum U` coincides with `dnLaxSpectrum λ₁ λ₂ λ₃`, the genuine PDE stability spectrum
   `stabilitySpectrum c U` coincides with the imaginary axis `i ℝ`.
2. **Theorem 2 (`exists_unstable_charPolyP_of_isConnected_root`, `theorem_instab`,
   `periodicWaveform2_invariant_and_instability`)**:
   for the two-real-root / complex-pair periodic traveling wave `U = periodicWaveform2 u₁ u₂ γ η`
   with `u₂ < u₁` and `η > 0` satisfying the complex Vieta relations, any connected band `S_plus`
   in `laxSpectrum U` connecting two distinct roots from `{±λ₂, ±λ₃}` automatically contains a
   point with `Im(P(λ)) ≠ 0` or `Re(P(λ)) > 0` (via `FloquetInstability` and Lax symmetries), so
   `stabilitySpectrum c U = i ℝ ∪ stabilitySpectrumOf c d b (S_plus ∪ S_minus)` contains strictly
   unstable eigenvalues `Re(Λ) > 0` off `i ℝ`.
3. **Unconditional non-degenerate non-vacuity witnesses** (`zero_mem_laxSpectrum_of_continuous`,
   `two_mul_b_mul_I_mem_stabilitySpectrum`, `periodicWaveform1_sec5_1_nonvacuity`,
   `periodicWaveform2_sec5_2_nonvacuity`): unconditional proofs that `0 ∈ laxSpectrum U` for
   every continuous profile `U`, `2 b i ∈ stabilitySpectrum c U` for every non-constant smooth
   even periodic profile, and concrete instantiations for both periodic wave families.
4. **Section 5 concrete parameter configurations** (`satisfiesVietaRelations_sec5_1`,
   `stabilitySpectrumOf_sec5_1_eq_imaginaryAxis`, `theorem_stab_sec5_1`,
   `satisfiesComplexVietaRelations_sec5_2_fig4`, `instability_sec5_2_fig4`,
   `satisfiesComplexVietaRelations_sec5_2_fig5`, `instability_sec5_2_fig5`,
   `cascadeWaveform_sec5_2_fig4`, `cascadeWaveform_sec5_2_fig5`): concrete verifications for the
   benchmark configurations of Sections 5.1 and 5.2, including the two-parameter instability
   cascade family.

## Source correspondence

* `MKDVstabilityPerWave.tex` (`arXiv:2501.15621v1`):
  - `\label{theorem-stab}`, `\label{Lax-dn}`: `theorem_stab`,
    `periodicWaveform1_invariant_and_stabilitySpectrum`.
  - `\label{theorem-instab}`, `\label{Lax-cn}`: `exists_unstable_charPolyP_of_isConnected_root`,
    `theorem_instab`, `periodicWaveform2_invariant_and_instability`.
  - `\label{sec_lax_periodic}`,
    `\label{fig_5}`: `satisfiesVietaRelations_sec5_1`,
    `stabilitySpectrumOf_sec5_1_eq_imaginaryAxis`, `theorem_stab_sec5_1`,
    `satisfiesComplexVietaRelations_sec5_2_fig4`, `instability_sec5_2_fig4`,
    `satisfiesComplexVietaRelations_sec5_2_fig5`, `instability_sec5_2_fig5`,
    `cascadeWaveform_sec5_2_fig4`, `cascadeWaveform_sec5_2_fig5`.

## Formalization Notes

None in this module; see `LaxPairSquaredEigenfunctions.lean`, `DegenerateLimits.lean`, and
`FloquetInstability.lean` for documented upstream notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_15621

open TauCeti.Real

/-! ### 1. Spectral Stability of the Four-Real-Root Periodic Traveling Wave -/

private lemma periodicWaveform1_nonconst {u₁ u₂ u₃ u₄ : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ < u₁) :
    ∃ x₁ x₂ : ℝ, periodicWaveform1 u₁ u₂ u₃ u₄ x₁ ≠ periodicWaveform1 u₁ u₂ u₃ u₄ x₂ := by
  refine ⟨0, legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹, ?_⟩
  rw [periodicWaveform1_zero (h₄₃.trans_lt h₃₂), periodicWaveform1_half_period h₄₃ h₃₂ h₂₁.le]
  exact h₂₁.ne'

private lemma periodicWaveform2_nonconst {u₁ u₂ γ η : ℝ} (hu : u₂ < u₁) (hη : 0 < η) :
    ∃ x₁ x₂ : ℝ, periodicWaveform2 u₁ u₂ γ η x₁ ≠ periodicWaveform2 u₁ u₂ γ η x₂ := by
  refine ⟨0, 2 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹, ?_⟩
  rw [periodicWaveform2_zero, periodicWaveform2_half_period hη]
  exact hu.ne

/-- Spectral stability of the four-real-root periodic traveling wave: for real roots
`u₄ ≤ u₃ < u₂ < u₁` satisfying the Vieta relations for `(c, b, d)`, if the genuine AKNS Lax
spectrum of `U = periodicWaveform1 u₁ u₂ u₃ u₄` is
`i ℝ ∪ [-λ₁, -λ₂] ∪ [-|λ₃|, |λ₃|] ∪ [λ₂, λ₁]`, then the genuine linearized mKdV stability
spectrum `stabilitySpectrum c U` equals the imaginary axis `i ℝ`. -/
theorem theorem_stab {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ < u₁)
    (hV : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d)
    (hLax : laxSpectrum (periodicWaveform1 u₁ u₂ u₃ u₄) =
      dnLaxSpectrum (kamchatnovLambda1 u₁ u₂) (kamchatnovLambda2 u₁ u₃)
        (kamchatnovLambda3 u₂ u₃)) :
    stabilitySpectrum c (periodicWaveform1 u₁ u₂ u₃ u₄) = imaginaryAxis := by
  have heq :
      stabilitySpectrumOf c d b (laxSpectrum (periodicWaveform1 u₁ u₂ u₃ u₄)) = imaginaryAxis := by
    rw [hLax]
    exact stabilitySpectrumOf_dnLaxSpectrum_eq_imaginaryAxis h₄₃ h₃₂.le h₂₁.le hV
  rw [stabilitySpectrum_eq_stabilitySpectrumOf_of_imaginaryAxis_subset
    (periodicWaveform1_period_pos h₄₃ h₃₂ h₂₁.le)
    (periodic_periodicWaveform1 h₄₃ h₃₂ h₂₁.le)
    (periodicWaveform1_neg u₁ u₂ u₃ u₄)
    (isTravelingProfile2_periodicWaveform1 h₄₃ h₃₂ h₂₁.le hV)
    (isFirstOrderInvariant_periodicWaveform1 h₄₃ h₃₂ h₂₁.le hV)
    (periodicWaveform1_nonconst h₄₃ h₃₂ h₂₁)
    heq.symm.subset]
  exact heq

/-- Combined PDE solution, first-order invariant, range, periodicity, and spectral stability for
the four-real-root periodic traveling wave `periodicWaveform1 u₁ u₂ u₃ u₄`. -/
theorem periodicWaveform1_invariant_and_stabilitySpectrum {u₁ u₂ u₃ u₄ c b d : ℝ}
    (h₄₃ : u₄ ≤ u₃) (h₃₂ : u₃ < u₂) (h₂₁ : u₂ < u₁)
    (hV : SatisfiesVietaRelations u₁ u₂ u₃ u₄ c b d)
    (hLax : laxSpectrum (periodicWaveform1 u₁ u₂ u₃ u₄) =
      dnLaxSpectrum (kamchatnovLambda1 u₁ u₂) (kamchatnovLambda2 u₁ u₃)
        (kamchatnovLambda3 u₂ u₃)) :
    IsMKdVSolution (travelingWave c (periodicWaveform1 u₁ u₂ u₃ u₄)) ∧
      IsFirstOrderInvariant c b d (periodicWaveform1 u₁ u₂ u₃ u₄) ∧
      Set.range (periodicWaveform1 u₁ u₂ u₃ u₄) = Set.Icc u₂ u₁ ∧
      Function.Periodic (periodicWaveform1 u₁ u₂ u₃ u₄)
        (2 * legendreK (realRootModulus u₁ u₂ u₃ u₄) * (realRootNu u₁ u₂ u₃ u₄)⁻¹) ∧
      stabilitySpectrum c (periodicWaveform1 u₁ u₂ u₃ u₄) = imaginaryAxis :=
  ⟨isMKdVSolution_periodicWaveform1 h₄₃ h₃₂ h₂₁.le hV,
    isFirstOrderInvariant_periodicWaveform1 h₄₃ h₃₂ h₂₁.le hV,
    range_periodicWaveform1_eq_Icc h₄₃ h₃₂ h₂₁.le,
    periodic_periodicWaveform1 h₄₃ h₃₂ h₂₁.le,
    theorem_stab h₄₃ h₃₂ h₂₁ hV hLax⟩

/-! ### 2. Spectral Instability of the Complex-Conjugate-Root Periodic Traveling Wave -/

private lemma exists_unstable_of_homeomorph_to_lambda2 {u₁ u₂ γ η c b d : ℝ} {S_plus : Set ℂ}
    {r : ℂ} (hu : u₂ < u₁) (hη : 0 < η)
    (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d)
    (hsub : S_plus ⊆ laxSpectrum (periodicWaveform2 u₁ u₂ γ η))
    (hacc : r ∈ closure (S_plus \ {r}))
    (e : ℂ ≃ₜ ℂ)
    (her : e r = complexKamchatnovLambda2 u₁ γ η)
    (heLax : ∀ z ∈ laxSpectrum (periodicWaveform2 u₁ u₂ γ η),
      e z ∈ laxSpectrum (periodicWaveform2 u₁ u₂ γ η))
    (heP : ∀ z : ℂ,
      ((charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (e z)).im ≠ 0 ∨
        0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (e z)).re) →
      (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) z).im ≠ 0 ∨
        0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) z).re) :
    ∃ lam ∈ S_plus,
      (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im ≠ 0 ∨
        0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re := by
  have hsub' : e '' S_plus ⊆ laxSpectrum (periodicWaveform2 u₁ u₂ γ η) := by
    rintro _ ⟨z, hz, rfl⟩
    exact heLax z (hsub hz)
  have hacc' : complexKamchatnovLambda2 u₁ γ η ∈
      closure ((e '' S_plus) \ {complexKamchatnovLambda2 u₁ γ η}) := by
    have hdiff : e '' (S_plus \ {r}) = (e '' S_plus) \ {e r} := by
      rw [Set.image_sdiff e.injective, Set.image_singleton]
    rw [← her, ← hdiff, ← e.image_closure]
    exact ⟨r, hacc, rfl⟩
  rw [complexKamchatnovLambda2_apply] at hacc'
  obtain ⟨_, ⟨lam, hlamS, rfl⟩, hP⟩ :=
    exists_unstable_charPolyP_on_laxSpectrum_accumulating_at_lambda2 hu hη hV hsub' hacc'
  exact ⟨lam, hlamS, heP lam hP⟩

/-- Any nontrivial connected subset `S_plus` of `laxSpectrum (periodicWaveform2 u₁ u₂ γ η)`
containing at least one of the four complex Kamchatnov roots `{±λ₂, ±λ₃}` must contain a point
`λ ∈ S_plus` where `Im(P(λ)) ≠ 0` or `Re(P(λ)) > 0`. -/
theorem exists_unstable_charPolyP_of_isConnected_root {u₁ u₂ γ η c b d : ℝ} {S_plus : Set ℂ}
    (hu : u₂ < u₁) (hη : 0 < η)
    (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d)
    (hsub : S_plus ⊆ laxSpectrum (periodicWaveform2 u₁ u₂ γ η))
    (hconn : IsConnected S_plus)
    (hnt : S_plus.Nontrivial)
    (hroot : ∃ r ∈ ({complexKamchatnovLambda2 u₁ γ η, -complexKamchatnovLambda2 u₁ γ η,
      complexKamchatnovLambda3 u₂ γ η, -complexKamchatnovLambda3 u₂ γ η} : Set ℂ), r ∈ S_plus) :
    ∃ lam ∈ S_plus,
      (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).im ≠ 0 ∨
        0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) lam).re := by
  obtain ⟨r, hr_set, hr_mem⟩ := hroot
  obtain ⟨w, hw_mem, hwr⟩ := hnt.exists_ne r
  have hacc : r ∈ closure (S_plus \ {r}) :=
    mem_closure_diff_singleton_of_isConnected hconn hr_mem hw_mem hwr.symm
  have hsum : u₁ + u₂ + 2 * γ = 0 := ((satisfiesComplexVietaRelations_iff ..).mp hV).1
  have hlam3 : complexKamchatnovLambda3 u₂ γ η =
      -starRingEnd ℂ (complexKamchatnovLambda2 u₁ γ η) :=
    complexKamchatnovLambda3_eq_neg_conj hsum
  have hconjP : ∀ z : ℂ,
      ((charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (starRingEnd ℂ z)).im ≠ 0 ∨
        0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (starRingEnd ℂ z)).re) →
      (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) z).im ≠ 0 ∨
        0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) z).re := by
    intro z hP
    rw [charPolyP_conj, Complex.conj_im, Complex.conj_re] at hP
    exact hP.elim (fun him ↦ Or.inl (neg_ne_zero.mp him)) Or.inr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr_set
  rcases hr_set with rfl | rfl | rfl | rfl
  · exact exists_unstable_of_homeomorph_to_lambda2 hu hη hV hsub hacc (Homeomorph.refl ℂ)
      rfl (fun _ hz ↦ hz) (fun _ hP ↦ hP)
  · exact exists_unstable_of_homeomorph_to_lambda2 hu hη hV hsub hacc (Homeomorph.neg ℂ)
      (neg_neg _) (fun _ hz ↦ neg_mem_laxSpectrum hz)
      (fun z hP ↦ by
        change (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (-z)).im ≠ 0 ∨
          0 < (charPolyP (c : ℂ) (d : ℂ) (b : ℂ) (-z)).re at hP
        rwa [charPolyP_neg] at hP)
  · refine exists_unstable_of_homeomorph_to_lambda2 hu hη hV hsub hacc
      ((Homeomorph.neg ℂ).trans Complex.conjCLE.toHomeomorph) ?_
      (fun _ hz ↦ conj_mem_laxSpectrum (neg_mem_laxSpectrum hz)) ?_
    · change starRingEnd ℂ (-complexKamchatnovLambda3 u₂ γ η) = complexKamchatnovLambda2 u₁ γ η
      rw [hlam3, neg_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
    · intro z hP
      have h1 := hconjP (-z) hP
      rwa [charPolyP_neg] at h1
  · refine exists_unstable_of_homeomorph_to_lambda2 hu hη hV hsub hacc
      Complex.conjCLE.toHomeomorph ?_ (fun _ hz ↦ conj_mem_laxSpectrum hz) hconjP
    change starRingEnd ℂ (-complexKamchatnovLambda3 u₂ γ η) = complexKamchatnovLambda2 u₁ γ η
    rw [hlam3, neg_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Spectral instability of the complex-conjugate-root periodic traveling wave: for real roots
`u₂ < u₁` and complex-conjugate roots `γ ± i η` (`η > 0`) satisfying the complex Vieta relations,
if the genuine AKNS Lax spectrum of `U = periodicWaveform2 u₁ u₂ γ η` has the form
`i ℝ ∪ [-|λ₁|, |λ₁|] ∪ S_plus ∪ S_minus` with `S_minus = -S_plus` and `S_plus` connected and
containing two distinct roots from `{±λ₂, ±λ₃}`, then:
1. `stabilitySpectrum c U = i ℝ ∪ stabilitySpectrumOf c d b (S_plus ∪ S_minus)`,
2. `stabilitySpectrumOf c d b (S_plus ∪ S_minus) = stabilitySpectrumOf c d b S_plus`,
3. `stabilitySpectrumOf c d b (S_plus ∪ S_minus)` is symmetric about `Λ = 0`,
4. `stabilitySpectrumOf c d b (S_plus ∪ S_minus)` is not contained in `i ℝ`, and
5. `stabilitySpectrum c U` contains a strictly unstable eigenvalue `Λ` with `Re(Λ) > 0`. -/
theorem theorem_instab {u₁ u₂ γ η c b d : ℝ} {S_plus S_minus : Set ℂ}
    (hu : u₂ < u₁) (hη : 0 < η)
    (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d)
    (hLax : laxSpectrum (periodicWaveform2 u₁ u₂ γ η) =
      cnLaxSpectrum (kamchatnovLambda1 u₁ u₂) S_plus S_minus)
    (hS_minus : S_minus = (fun lam : ℂ ↦ -lam) '' S_plus)
    (hS_conn : IsConnected S_plus)
    (hS_roots :
      ∃ r₁ ∈ ({complexKamchatnovLambda2 u₁ γ η, -complexKamchatnovLambda2 u₁ γ η,
          complexKamchatnovLambda3 u₂ γ η, -complexKamchatnovLambda3 u₂ γ η} : Set ℂ),
        ∃ r₂ ∈ ({complexKamchatnovLambda2 u₁ γ η, -complexKamchatnovLambda2 u₁ γ η,
          complexKamchatnovLambda3 u₂ γ η, -complexKamchatnovLambda3 u₂ γ η} : Set ℂ),
          r₁ ≠ r₂ ∧ r₁ ∈ S_plus ∧ r₂ ∈ S_plus) :
    stabilitySpectrum c (periodicWaveform2 u₁ u₂ γ η) =
      imaginaryAxis ∪ stabilitySpectrumOf c d b (S_plus ∪ S_minus) ∧
      stabilitySpectrumOf c d b (S_plus ∪ S_minus) = stabilitySpectrumOf c d b S_plus ∧
      (∀ Λ : ℂ, -Λ ∈ stabilitySpectrumOf c d b (S_plus ∪ S_minus) ↔
        Λ ∈ stabilitySpectrumOf c d b (S_plus ∪ S_minus)) ∧
      ¬ (stabilitySpectrumOf c d b (S_plus ∪ S_minus) ⊆ imaginaryAxis) ∧
      ∃ Λ ∈ stabilitySpectrum c (periodicWaveform2 u₁ u₂ γ η),
        0 < Λ.re ∧ Λ ∉ imaginaryAxis := by
  obtain ⟨r₁, hr₁_set, r₂, _, hne, hr₁_mem, hr₂_mem⟩ := hS_roots
  have hsub : S_plus ⊆ laxSpectrum (periodicWaveform2 u₁ u₂ γ η) := by
    intro lam hlam
    rw [hLax, mem_cnLaxSpectrum_iff]
    exact Or.inl (Or.inr hlam)
  have hS_plus := exists_unstable_charPolyP_of_isConnected_root hu hη hV hsub hS_conn
    ⟨r₁, hr₁_mem, r₂, hr₂_mem, hne⟩ ⟨r₁, hr₁_set, hr₁_mem⟩
  have hmain := stabilitySpectrumOf_cnLaxSpectrum_instability hV hS_minus hS_plus
  have him : imaginaryAxis ⊆
      stabilitySpectrumOf c d b (laxSpectrum (periodicWaveform2 u₁ u₂ γ η)) := by
    rw [hLax, hmain.1]
    exact Set.subset_union_left
  have heq : stabilitySpectrum c (periodicWaveform2 u₁ u₂ γ η) =
      stabilitySpectrumOf c d b (laxSpectrum (periodicWaveform2 u₁ u₂ γ η)) :=
    stabilitySpectrum_eq_stabilitySpectrumOf_of_imaginaryAxis_subset
      (periodicWaveform2_period_pos hη)
      (periodic_periodicWaveform2 hη)
      (periodicWaveform2_neg u₁ u₂ γ η)
      (isTravelingProfile2_periodicWaveform2 hη hV)
      (isFirstOrderInvariant_periodicWaveform2 hη hV)
      (periodicWaveform2_nonconst hu hη)
      him
  rw [heq, hLax]
  exact hmain

/-- Combined PDE solution, first-order invariant, range, periodicity, and spectral instability for
the complex-conjugate-root periodic traveling wave `periodicWaveform2 u₁ u₂ γ η`. -/
theorem periodicWaveform2_invariant_and_instability {u₁ u₂ γ η c b d : ℝ}
    {S_plus S_minus : Set ℂ}
    (hu : u₂ < u₁) (hη : 0 < η)
    (hV : SatisfiesComplexVietaRelations u₁ u₂ γ η c b d)
    (hLax : laxSpectrum (periodicWaveform2 u₁ u₂ γ η) =
      cnLaxSpectrum (kamchatnovLambda1 u₁ u₂) S_plus S_minus)
    (hS_minus : S_minus = (fun lam : ℂ ↦ -lam) '' S_plus)
    (hS_conn : IsConnected S_plus)
    (hS_roots :
      ∃ r₁ ∈ ({complexKamchatnovLambda2 u₁ γ η, -complexKamchatnovLambda2 u₁ γ η,
          complexKamchatnovLambda3 u₂ γ η, -complexKamchatnovLambda3 u₂ γ η} : Set ℂ),
        ∃ r₂ ∈ ({complexKamchatnovLambda2 u₁ γ η, -complexKamchatnovLambda2 u₁ γ η,
          complexKamchatnovLambda3 u₂ γ η, -complexKamchatnovLambda3 u₂ γ η} : Set ℂ),
          r₁ ≠ r₂ ∧ r₁ ∈ S_plus ∧ r₂ ∈ S_plus) :
    IsMKdVSolution (travelingWave c (periodicWaveform2 u₁ u₂ γ η)) ∧
      IsFirstOrderInvariant c b d (periodicWaveform2 u₁ u₂ γ η) ∧
      Set.range (periodicWaveform2 u₁ u₂ γ η) = Set.Icc u₂ u₁ ∧
      Function.Periodic (periodicWaveform2 u₁ u₂ γ η)
        (4 * legendreK (complexRootModulus u₁ u₂ γ η) * (complexRootMu u₁ u₂ γ η)⁻¹) ∧
      stabilitySpectrum c (periodicWaveform2 u₁ u₂ γ η) =
        imaginaryAxis ∪ stabilitySpectrumOf c d b (S_plus ∪ S_minus) ∧
      ¬ (stabilitySpectrumOf c d b (S_plus ∪ S_minus) ⊆ imaginaryAxis) ∧
      ∃ Λ ∈ stabilitySpectrum c (periodicWaveform2 u₁ u₂ γ η),
        0 < Λ.re ∧ Λ ∉ imaginaryAxis := by
  have hinst := theorem_instab hu hη hV hLax hS_minus hS_conn hS_roots
  exact ⟨isMKdVSolution_periodicWaveform2 hη hV,
    isFirstOrderInvariant_periodicWaveform2 hη hV,
    range_periodicWaveform2_eq_Icc hu.le hη,
    periodic_periodicWaveform2 hη,
    hinst.1, hinst.2.2.2.1, hinst.2.2.2.2⟩

/-! ### 3. Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- For every continuous real profile `U`, `λ = 0` belongs to `laxSpectrum U`, witnessed by the
bounded explicit solution `p(x) = cos(∫_0^x U)`, `q(x) = -sin(∫_0^x U)`. -/
theorem zero_mem_laxSpectrum_of_continuous {U : ℝ → ℝ} (hU : Continuous U) :
    (0 : ℂ) ∈ laxSpectrum U := by
  let θ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, U s
  let p : ℝ → ℂ := fun x ↦ (Real.cos (θ x) : ℂ)
  let q : ℝ → ℂ := fun x ↦ (-Real.sin (θ x) : ℂ)
  have hθ : ∀ x : ℝ, HasDerivAt θ (U x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hU.intervalIntegrable 0 x)
      (hU.stronglyMeasurableAtFilter _ _) hU.continuousAt
  rw [mem_laxSpectrum_iff_bounded]
  refine ⟨p, q, ⟨0, Or.inl ?_⟩, ?_, ?_, (isLaxODESolution_iff ..).mpr fun x ↦ ⟨?_, ?_⟩⟩
  · simp [p, θ]
  · rw [isBoundedScalar_iff]
    refine ⟨1, fun x ↦ ?_⟩
    dsimp [p]
    rw [Complex.norm_real]
    exact Real.abs_cos_le_one (θ x)
  · rw [isBoundedScalar_iff]
    refine ⟨1, fun x ↦ ?_⟩
    dsimp [q]
    rw [norm_neg, Complex.norm_real]
    exact Real.abs_sin_le_one (θ x)
  · have hd : HasDerivAt (fun y : ℝ ↦ Real.cos (θ y)) (-Real.sin (θ x) * U x) x :=
      (Real.hasDerivAt_cos (θ x)).comp x (hθ x)
    convert hd.ofReal_comp using 1
    dsimp [p, q]
    push_cast
    ring
  · have hd : HasDerivAt (fun y : ℝ ↦ Real.sin (θ y)) (Real.cos (θ x) * U x) x :=
      (Real.hasDerivAt_sin (θ x)).comp x (hθ x)
    convert hd.ofReal_comp.neg using 1
    dsimp [p, q]
    push_cast
    ring

/-- For every non-constant, smooth, even, `L`-periodic traveling-wave profile `U`, the purely
imaginary point `Λ = 2 b i` belongs to `stabilitySpectrum c U`. -/
theorem two_mul_b_mul_I_mem_stabilitySpectrum {c b d L : ℝ} {U : ℝ → ℝ}
    (hL : 0 < L) (hper : Function.Periodic U L) (heven : ∀ x : ℝ, U (-x) = U x)
    (hprof : IsTravelingProfile2 c b U) (hinv : IsFirstOrderInvariant c b d U)
    (hnc : ∃ x₁ x₂ : ℝ, U x₁ ≠ U x₂) :
    2 * (b : ℂ) * Complex.I ∈ stabilitySpectrum c U := by
  have h0 : (0 : ℂ) ∈ laxSpectrum U :=
    zero_mem_laxSpectrum_of_continuous ((isTravelingProfile2_iff c b U).mp hprof).1.continuous
  have hmem : 2 * (b : ℂ) * Complex.I ∈ stabilitySpectrumOf c d b (laxSpectrum U) := by
    rw [mem_stabilitySpectrumOf_iff]
    refine ⟨0, h0, ?_⟩
    rw [charPolyP_apply, mul_pow, mul_pow, Complex.I_sq]
    ring
  exact stabilitySpectrumOf_subset_stabilitySpectrum hL hper heven hprof hinv hnc hmem

/-! ### 4. Concrete Parameter Configurations -/

/-- Four-real-root benchmark configuration `u₁ = 1`, `u₂ = 1/2`, `u₃ = 0`, `u₄ = -3/2` with
`c = 7/4`, `b = -3/8`, `d = 0`. -/
theorem satisfiesVietaRelations_sec5_1 :
    SatisfiesVietaRelations (1 : ℝ) (1 / 2) 0 (-3 / 2) (7 / 4) (-3 / 8) 0 := by
  rw [satisfiesVietaRelations_iff]
  norm_num

/-- Unconditional non-vacuity witness for the four-real-root periodic traveling wave at
`(u₁, u₂, u₃, u₄) = (1, 1/2, 0, -3/2)`: it is a non-constant smooth periodic mKdV solution with
nonempty `laxSpectrum` and nonempty `stabilitySpectrum`. -/
theorem periodicWaveform1_sec5_1_nonvacuity :
    let U := periodicWaveform1 (1 : ℝ) (1 / 2) 0 (-3 / 2)
    IsMKdVSolution (travelingWave (7 / 4) U) ∧
      (∃ x₁ x₂ : ℝ, U x₁ ≠ U x₂) ∧
      (0 : ℂ) ∈ laxSpectrum U ∧
      2 * ((-3 / 8 : ℝ) : ℂ) * Complex.I ∈ stabilitySpectrum (7 / 4) U := by
  have h43 : (-3 / 2 : ℝ) ≤ 0 := by norm_num
  have h32 : (0 : ℝ) < 1 / 2 := by norm_num
  have h21 : (1 / 2 : ℝ) < 1 := by norm_num
  have hV := satisfiesVietaRelations_sec5_1
  have hprof := isTravelingProfile2_periodicWaveform1 h43 h32 h21.le hV
  have hinv := isFirstOrderInvariant_periodicWaveform1 h43 h32 h21.le hV
  have hnc := periodicWaveform1_nonconst h43 h32 h21
  exact ⟨isMKdVSolution_periodicWaveform1 h43 h32 h21.le hV, hnc,
    zero_mem_laxSpectrum_of_continuous ((isTravelingProfile2_iff ..).mp hprof).1.continuous,
    two_mul_b_mul_I_mem_stabilitySpectrum (periodicWaveform1_period_pos h43 h32 h21.le)
      (periodic_periodicWaveform1 h43 h32 h21.le) (periodicWaveform1_neg _ _ _ _)
      hprof hinv hnc⟩

/-- For the four-real-root configuration `(u₁, u₂, u₃, u₄) = (1, 1/2, 0, -3/2)`, the Kamchatnov
roots are `λ₁ = 3/4`, `λ₂ = 1/2`, `λ₃ = 1/4` and the algebraic stability spectrum of
`dnLaxSpectrum (3/4) (1/2) (1/4)` equals `imaginaryAxis`. -/
theorem stabilitySpectrumOf_sec5_1_eq_imaginaryAxis :
    kamchatnovLambda1 (1 : ℝ) (1 / 2) = 3 / 4 ∧
      kamchatnovLambda2 (1 : ℝ) 0 = 1 / 2 ∧
      kamchatnovLambda3 (1 / 2 : ℝ) 0 = 1 / 4 ∧
      stabilitySpectrumOf (7 / 4) 0 (-3 / 8) (dnLaxSpectrum (3 / 4) (1 / 2) (1 / 4)) =
        imaginaryAxis := by
  have h1 : kamchatnovLambda1 (1 : ℝ) (1 / 2) = 3 / 4 := by
    rw [kamchatnovLambda1_apply]; norm_num
  have h2 : kamchatnovLambda2 (1 : ℝ) 0 = 1 / 2 := by
    rw [kamchatnovLambda2_apply]; norm_num
  have h3 : kamchatnovLambda3 (1 / 2 : ℝ) 0 = 1 / 4 := by
    rw [kamchatnovLambda3_apply]; norm_num
  refine ⟨h1, h2, h3, ?_⟩
  have hthm := stabilitySpectrumOf_dnLaxSpectrum_eq_imaginaryAxis
    (by norm_num) (by norm_num) (by norm_num) satisfiesVietaRelations_sec5_1
  simpa only [h1, h2, h3] using hthm

/-- Genuine PDE spectral stability for the four-real-root benchmark configuration
`(u₁, u₂, u₃, u₄) = (1, 1/2, 0, -3/2)` when its AKNS Lax spectrum equals
`dnLaxSpectrum (3/4) (1/2) (1/4)`. -/
theorem theorem_stab_sec5_1
    (hLax : laxSpectrum (periodicWaveform1 (1 : ℝ) (1 / 2) 0 (-3 / 2)) =
      dnLaxSpectrum (3 / 4) (1 / 2) (1 / 4)) :
    stabilitySpectrum (7 / 4) (periodicWaveform1 (1 : ℝ) (1 / 2) 0 (-3 / 2)) = imaginaryAxis := by
  have h1 : kamchatnovLambda1 (1 : ℝ) (1 / 2) = 3 / 4 := by
    rw [kamchatnovLambda1_apply]; norm_num
  have h2 : kamchatnovLambda2 (1 : ℝ) 0 = 1 / 2 := by
    rw [kamchatnovLambda2_apply]; norm_num
  have h3 : kamchatnovLambda3 (1 / 2 : ℝ) 0 = 1 / 4 := by
    rw [kamchatnovLambda3_apply]; norm_num
  exact theorem_stab (by norm_num) (by norm_num) (by norm_num) satisfiesVietaRelations_sec5_1
    (by simpa only [h1, h2, h3] using hLax)

/-- First complex-pair benchmark configuration `u₁ = 1`, `u₂ = 1/5`, `γ = -3/5`, `η = 3/5`
with `c = 13/25`, `b = 39/125`, `d = -18/125`. -/
theorem satisfiesComplexVietaRelations_sec5_2_fig4 :
    SatisfiesComplexVietaRelations (1 : ℝ) (1 / 5) (-3 / 5) (3 / 5)
      (13 / 25) (39 / 125) (-18 / 125) := by
  rw [satisfiesComplexVietaRelations_iff]
  norm_num

/-- Unconditional non-vacuity witness for the complex-pair periodic traveling wave at
`(u₁, u₂, γ, η) = (1, 1/5, -3/5, 3/5)`: it is a non-constant smooth periodic mKdV solution with
nonempty `laxSpectrum` and nonempty `stabilitySpectrum`. -/
theorem periodicWaveform2_sec5_2_nonvacuity :
    let U := periodicWaveform2 (1 : ℝ) (1 / 5) (-3 / 5) (3 / 5)
    IsMKdVSolution (travelingWave (13 / 25) U) ∧
      (∃ x₁ x₂ : ℝ, U x₁ ≠ U x₂) ∧
      (0 : ℂ) ∈ laxSpectrum U ∧
      2 * ((39 / 125 : ℝ) : ℂ) * Complex.I ∈ stabilitySpectrum (13 / 25) U := by
  have hu : (1 / 5 : ℝ) < 1 := by norm_num
  have hη : (0 : ℝ) < 3 / 5 := by norm_num
  have hV := satisfiesComplexVietaRelations_sec5_2_fig4
  have hprof := isTravelingProfile2_periodicWaveform2 hη hV
  have hinv := isFirstOrderInvariant_periodicWaveform2 hη hV
  have hnc := periodicWaveform2_nonconst (γ := -3 / 5) hu hη
  exact ⟨isMKdVSolution_periodicWaveform2 hη hV, hnc,
    zero_mem_laxSpectrum_of_continuous ((isTravelingProfile2_iff ..).mp hprof).1.continuous,
    two_mul_b_mul_I_mem_stabilitySpectrum (periodicWaveform2_period_pos hη)
      (periodic_periodicWaveform2 hη) (periodicWaveform2_neg _ _ _ _)
      hprof hinv hnc⟩

/-- Concrete PDE spectral instability verification for the first complex-pair benchmark
configuration `(u₁, u₂, γ, η) = (1, 1/5, -3/5, 3/5)` (`λ₁ = 3/5`, `λ₂ = 1/5 + (3/10) i`,
`λ₃ = -1/5 + (3/10) i`). -/
theorem instability_sec5_2_fig4 {S_plus S_minus : Set ℂ}
    (hLax : laxSpectrum (periodicWaveform2 (1 : ℝ) (1 / 5) (-3 / 5) (3 / 5)) =
      cnLaxSpectrum (3 / 5) S_plus S_minus)
    (hS_minus : S_minus = (fun lam : ℂ ↦ -lam) '' S_plus)
    (hS_conn : IsConnected S_plus)
    (hS_roots :
      ∃ r₁ ∈ ({((1 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I,
          -(((1 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I),
          ((-1 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I,
          -((( -1 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I)} : Set ℂ),
        ∃ r₂ ∈ ({((1 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I,
          -(((1 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I),
          ((-1 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I,
          -((( -1 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I)} : Set ℂ),
          r₁ ≠ r₂ ∧ r₁ ∈ S_plus ∧ r₂ ∈ S_plus) :
    ¬ (stabilitySpectrumOf (13 / 25) (-18 / 125) (39 / 125) (S_plus ∪ S_minus) ⊆ imaginaryAxis) ∧
      ∃ Λ ∈ stabilitySpectrum (13 / 25) (periodicWaveform2 (1 : ℝ) (1 / 5) (-3 / 5) (3 / 5)),
        0 < Λ.re ∧ Λ ∉ imaginaryAxis := by
  have h1 : kamchatnovLambda1 (1 : ℝ) (1 / 5) = 3 / 5 := by
    rw [kamchatnovLambda1_apply]; norm_num
  have h2 : complexKamchatnovLambda2 (1 : ℝ) (-3 / 5) (3 / 5) =
      ((1 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I := by
    rw [complexKamchatnovLambda2_apply]; norm_num
  have h3 : complexKamchatnovLambda3 (1 / 5 : ℝ) (-3 / 5) (3 / 5) =
      ((-1 / 5 : ℝ) : ℂ) + ((3 / 10 : ℝ) : ℂ) * Complex.I := by
    rw [complexKamchatnovLambda3_apply]; norm_num
  have hinst := theorem_instab (by norm_num) (by norm_num)
    satisfiesComplexVietaRelations_sec5_2_fig4
    (by simpa only [h1] using hLax) hS_minus hS_conn
    (by simpa only [h2, h3] using hS_roots)
  exact ⟨hinst.2.2.2.1, hinst.2.2.2.2⟩

/-- Second complex-pair benchmark configuration `u₁ = 1`, `u₂ = -1/5`, `γ = -2/5`, `η = 1/5`
with `c = 16/25`, `b = 4/25`, `d = 1/25`. -/
theorem satisfiesComplexVietaRelations_sec5_2_fig5 :
    SatisfiesComplexVietaRelations (1 : ℝ) (-1 / 5) (-2 / 5) (1 / 5)
      (16 / 25) (4 / 25) (1 / 25) := by
  rw [satisfiesComplexVietaRelations_iff]
  norm_num

/-- Concrete PDE spectral instability verification for the second complex-pair benchmark
configuration `(u₁, u₂, γ, η) = (1, -1/5, -2/5, 1/5)` (`λ₁ = 2/5`, `λ₂ = 3/10 + (1/10) i`,
`λ₃ = -3/10 + (1/10) i`). -/
theorem instability_sec5_2_fig5 {S_plus S_minus : Set ℂ}
    (hLax : laxSpectrum (periodicWaveform2 (1 : ℝ) (-1 / 5) (-2 / 5) (1 / 5)) =
      cnLaxSpectrum (2 / 5) S_plus S_minus)
    (hS_minus : S_minus = (fun lam : ℂ ↦ -lam) '' S_plus)
    (hS_conn : IsConnected S_plus)
    (hS_roots :
      ∃ r₁ ∈ ({((3 / 10 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I,
          -(((3 / 10 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I),
          ((-3 / 10 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I,
          -((( -3 / 10 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I)} : Set ℂ),
        ∃ r₂ ∈ ({((3 / 10 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I,
          -(((3 / 10 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I),
          ((-3 / 10 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I,
          -((( -3 / 10 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I)} : Set ℂ),
          r₁ ≠ r₂ ∧ r₁ ∈ S_plus ∧ r₂ ∈ S_plus) :
    ¬ (stabilitySpectrumOf (16 / 25) (1 / 25) (4 / 25) (S_plus ∪ S_minus) ⊆ imaginaryAxis) ∧
      ∃ Λ ∈ stabilitySpectrum (16 / 25) (periodicWaveform2 (1 : ℝ) (-1 / 5) (-2 / 5) (1 / 5)),
        0 < Λ.re ∧ Λ ∉ imaginaryAxis := by
  have h1 : kamchatnovLambda1 (1 : ℝ) (-1 / 5) = 2 / 5 := by
    rw [kamchatnovLambda1_apply]; norm_num
  have h2 : complexKamchatnovLambda2 (1 : ℝ) (-2 / 5) (1 / 5) =
      ((3 / 10 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I := by
    rw [complexKamchatnovLambda2_apply]; norm_num
  have h3 : complexKamchatnovLambda3 (-1 / 5 : ℝ) (-2 / 5) (1 / 5) =
      ((-3 / 10 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I := by
    rw [complexKamchatnovLambda3_apply]; norm_num
  have hinst := theorem_instab (by norm_num) (by norm_num)
    satisfiesComplexVietaRelations_sec5_2_fig5
    (by simpa only [h1] using hLax) hS_minus hS_conn
    (by simpa only [h2, h3] using hS_roots)
  exact ⟨hinst.2.2.2.1, hinst.2.2.2.2⟩

/-- Concrete verification of the two-parameter instability-cascade family at `κ = 97/100`,
`ε = 1/10`: `cascadeWaveform (97/100) (1/10)` generates a classical mKdV traveling-wave solution
with nonzero real Kamchatnov root `λ₁ = ε / 2 = 1/20`. -/
theorem cascadeWaveform_sec5_2_fig4 :
    IsMKdVSolution
        (travelingWave
          (2 * (97 / 100 : ℝ) ^ 2 - 1 - (97 / 100) * (1 / 10) + 3 * (1 / 10) ^ 2 / 4)
          (cascadeWaveform (97 / 100) (1 / 10))) ∧
      kamchatnovLambda1 (-(97 / 100 : ℝ) + 1 / 10) (97 / 100) = 1 / 20 ∧
      kamchatnovLambda1 (-(97 / 100 : ℝ) + 1 / 10) (97 / 100) ≠ 0 := by
  refine ⟨isMKdVSolution_cascadeWaveform (by norm_num) (1 / 10), ?_, ?_⟩ <;>
    (rw [kamchatnovLambda1_apply]; norm_num)

/-- Concrete verification of the two-parameter instability-cascade family at `κ = 9/10`,
`ε = 1/5`: `cascadeWaveform (9/10) (1/5)` generates a classical mKdV traveling-wave solution with
nonzero real Kamchatnov root `λ₁ = ε / 2 = 1/10`. -/
theorem cascadeWaveform_sec5_2_fig5 :
    IsMKdVSolution
        (travelingWave
          (2 * (9 / 10 : ℝ) ^ 2 - 1 - (9 / 10) * (1 / 5) + 3 * (1 / 5) ^ 2 / 4)
          (cascadeWaveform (9 / 10) (1 / 5))) ∧
      kamchatnovLambda1 (-(9 / 10 : ℝ) + 1 / 5) (9 / 10) = 1 / 10 ∧
      kamchatnovLambda1 (-(9 / 10 : ℝ) + 1 / 5) (9 / 10) ≠ 0 := by
  refine ⟨isMKdVSolution_cascadeWaveform (by norm_num) (1 / 5), ?_, ?_⟩ <;>
    (rw [kamchatnovLambda1_apply]; norm_num)

end Papers.arxiv_2501_15621

end
