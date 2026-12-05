module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Gérard Fantolini,
   El-Hassan Youssfi, "On the Commutativity of the Berezin Transform", arXiv:2510.07887,
   https://arxiv.org/abs/2510.07887, DOI: https://doi.org/10.1007/s00013-026-02222-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2510_07887.BerezinTransform

import Mathlib.Tactic.TFAE
import Papers.arxiv_2510_07887.EvenMoments
import Papers.arxiv_2510_07887.NonEvenExponent

/-!
# Main Theorem: Commutativity of the Berezin Transform

Formalizes the main theorem (Theorem A) from Alexander Borichev, Gérard Fantolini, and El-Hassan
Youssfi, *On the Commutativity of the Berezin Transform* (`arXiv:2510.07887`, Section 1, lines
195–202; proof in Section 2, lines 508–510), under standard Lean axioms:

For any `m > 0`, with test functions `f_δ(z) = exp (-δ * ‖z‖ ^ m)` (`δ > 0`), the following four
statements are equivalent (`berezinTransform_comm_tfae`):
1. `B_{α,m} (B_{β,m} f) = B_{β,m} (B_{α,m} f)` for all `α, β > 0` and `f ∈ L∞(ℂ)`.
2. `B_{α,m} (B_{β,m} f_δ) = B_{β,m} (B_{α,m} f_δ)` for all `α, β, δ > 0`.
3. `(B_{α,m} (B_{β,m} f_δ))(0) = (B_{β,m} (B_{α,m} f_δ))(0)` for all `α, β, δ > 0`.
4. `m = 2`.

## Main declarations
- `Papers.arxiv_2510_07887.berezinTransform_comm_tfae`
- `Papers.arxiv_2510_07887.berezinTransform_comm_iff_eq_two`
- `Papers.arxiv_2510_07887.berezinTransform_comm_radialExp_iff_eq_two`
- `Papers.arxiv_2510_07887.berezinTransformFun_comm_zero_iff_eq_two`
- `Papers.arxiv_2510_07887.not_berezinTransformFun_comm_zero_of_ne_two`
- `Papers.arxiv_2510_07887.radialExpLp_ne_zero`
- `Papers.arxiv_2510_07887.berezinTransform_two_comm_radialExp_one`
- `Papers.arxiv_2510_07887.not_berezinTransform_comm_three`
- `Papers.arxiv_2510_07887.not_berezinTransform_comm_four`

## Source correspondence
From `BFY6.tex`:
- Abstract (lines 145–149) and Section 1, Theorem A (`\label{main}`, lines 195–202, proof lines
  508–510): `berezinTransform_comm_tfae`, `berezinTransform_comm_iff_eq_two`.

## Formalization Notes
None.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2510_07887

/-- **Main Theorem (Theorem A)**: For `m > 0` and radial exponential test functions
`f_δ(z) = exp (-δ * ‖z‖ ^ m)` (`radialExpLp m δ`, `δ > 0`), the following are equivalent:
1. `B_{α,m} (B_{β,m} f) = B_{β,m} (B_{α,m} f)` for all `α, β > 0` and all `f ∈ L∞(ℂ)`.
2. `B_{α,m} (B_{β,m} f_δ) = B_{β,m} (B_{α,m} f_δ)` for all `α, β, δ > 0`.
3. `(B_{α,m} (B_{β,m} f_δ))(0) = (B_{β,m} (B_{α,m} f_δ))(0)` for all `α, β, δ > 0`.
4. `m = 2`. -/
theorem berezinTransform_comm_tfae {m : ℝ} (hm : 0 < m) :
    [ ∀ α β : ℝ, 0 < α → 0 < β → ∀ f : Lp ℂ ∞ (volume : Measure ℂ),
        berezinTransform α m (berezinTransform β m f) =
          berezinTransform β m (berezinTransform α m f),
      ∀ α β δ : ℝ, 0 < α → 0 < β → 0 < δ →
        berezinTransform α m (berezinTransform β m (radialExpLp m δ)) =
          berezinTransform β m (berezinTransform α m (radialExpLp m δ)),
      ∀ α β δ : ℝ, 0 < α → 0 < β → 0 < δ →
        berezinTransformFun α m (berezinTransform β m (radialExpLp m δ)) 0 =
          berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0,
      m = 2 ].TFAE := by
  tfae_have 1 → 2 := fun h1 α β δ hα hβ _ ↦ h1 α β hα hβ (radialExpLp m δ)
  tfae_have 2 → 3 := fun h2 α β δ hα hβ hδ ↦
    (berezinTransform_comm_iff_berezinTransformFun_comm hα hβ hm (radialExpLp m δ)).mp
      (h2 α β δ hα hβ hδ) 0
  tfae_have 3 → 4 := by
    intro h3
    by_cases hm_even : ∃ p : ℕ, m = 2 * (p : ℝ)
    · rcases hm_even with ⟨p, hp_eq⟩
      have hp_pos : 0 < p := by
        by_contra hp0
        have hp_zero : p = 0 := Nat.eq_zero_of_not_pos hp0
        rw [hp_zero, Nat.cast_zero, mul_zero] at hp_eq
        linarith
      exact even_eq_two_of_comm_zero ⟨p, hp_pos, hp_eq⟩ fun α β δ hα hβ hδ ↦ h3 β α δ hβ hα hδ
    · have hm_ne : ∀ k : ℕ, m ≠ 2 * (k : ℝ) := fun k hk ↦ hm_even ⟨k, hk⟩
      exfalso
      exact not_comm_zero_of_not_even hm hm_ne zero_lt_one zero_lt_two (by norm_num)
        fun δ hδ ↦ h3 2 1 δ zero_lt_two zero_lt_one hδ
  tfae_have 4 → 1 := by
    rintro rfl α β hα hβ f
    exact berezinTransform_two_comm hα hβ f
  tfae_finish

/-- Equivalence between full `L∞(ℂ)` commutativity of `berezinTransform · m` and `m = 2`
(`0 < m`). -/
theorem berezinTransform_comm_iff_eq_two {m : ℝ} (hm : 0 < m) :
    (∀ α β : ℝ, 0 < α → 0 < β → ∀ f : Lp ℂ ∞ (volume : Measure ℂ),
      berezinTransform α m (berezinTransform β m f) =
        berezinTransform β m (berezinTransform α m f)) ↔ m = 2 :=
  (berezinTransform_comm_tfae hm).out 1 4

/-- Equivalence between commutativity on all radial exponential test functions `radialExpLp m δ`
(`δ > 0`) and `m = 2` (`0 < m`). -/
theorem berezinTransform_comm_radialExp_iff_eq_two {m : ℝ} (hm : 0 < m) :
    (∀ α β δ : ℝ, 0 < α → 0 < β → 0 < δ →
      berezinTransform α m (berezinTransform β m (radialExpLp m δ)) =
        berezinTransform β m (berezinTransform α m (radialExpLp m δ))) ↔ m = 2 :=
  (berezinTransform_comm_tfae hm).out 2 4

/-- Equivalence between commutativity at the origin on all `radialExpLp m δ` (`δ > 0`) and
`m = 2` (`0 < m`). -/
theorem berezinTransformFun_comm_zero_iff_eq_two {m : ℝ} (hm : 0 < m) :
    (∀ α β δ : ℝ, 0 < α → 0 < β → 0 < δ →
      berezinTransformFun α m (berezinTransform β m (radialExpLp m δ)) 0 =
        berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0) ↔ m = 2 :=
  (berezinTransform_comm_tfae hm).out 3 4

/-- For any `m > 0` with `m ≠ 2`, commutativity at the origin fails on the radial exponential
test family `radialExpLp m δ` (`δ > 0`). -/
theorem not_berezinTransformFun_comm_zero_of_ne_two {m : ℝ} (hm : 0 < m) (hm2 : m ≠ 2) :
    ¬ ∀ α β δ : ℝ, 0 < α → 0 < β → 0 < δ →
      berezinTransformFun α m (berezinTransform β m (radialExpLp m δ)) 0 =
        berezinTransformFun β m (berezinTransform α m (radialExpLp m δ)) 0 := by
  rw [berezinTransformFun_comm_zero_iff_eq_two hm]
  exact hm2

/-- Every radial exponential test class `radialExpLp m δ` (`0 < m`, `0 ≤ δ`) is nonzero in
`L∞(ℂ)`. -/
theorem radialExpLp_ne_zero {m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ) : radialExpLp m δ ≠ 0 := by
  intro h0
  have hae : radialExpTest m δ =ᵐ[volume] (0 : ℂ → ℂ) :=
    (coeFn_radialExpLp hδ).symm.trans (h0 ▸ Lp.coeFn_zero ℂ ∞ volume)
  have hcont : Continuous (radialExpTest m δ) := by
    rw [radialExpTest_def]
    have hnorm : Continuous fun z : ℂ ↦ ‖z‖ ^ m :=
      continuous_norm.rpow_const fun _ ↦ Or.inr hm.le
    fun_prop
  have hval := congrFun (Measure.eq_of_ae_eq hae hcont continuous_zero) 0
  rw [radialExpTest_apply, Pi.zero_apply, norm_zero, Real.zero_rpow hm.ne', mul_zero,
    Real.exp_zero, Complex.ofReal_one] at hval
  exact one_ne_zero hval

/-- Positive concrete check: at `m = 2`, `B_{1,2}` and `B_{2,2}` commute on the nonzero radial
exponential test function `radialExpLp 2 1`. -/
theorem berezinTransform_two_comm_radialExp_one :
    radialExpLp 2 1 ≠ 0 ∧
      berezinTransform 1 2 (berezinTransform 2 2 (radialExpLp 2 1)) =
        berezinTransform 2 2 (berezinTransform 1 2 (radialExpLp 2 1)) :=
  ⟨radialExpLp_ne_zero zero_lt_two zero_le_one,
    berezinTransform_two_comm zero_lt_one zero_lt_two (radialExpLp 2 1)⟩

/-- Negative concrete check (non-even exponent): at `m = 3`, the Berezin transforms do not commute
on `L∞(ℂ)`. -/
theorem not_berezinTransform_comm_three :
    ¬ ∀ α β : ℝ, 0 < α → 0 < β → ∀ f : Lp ℂ ∞ (volume : Measure ℂ),
      berezinTransform α 3 (berezinTransform β 3 f) =
        berezinTransform β 3 (berezinTransform α 3 f) := by
  rw [berezinTransform_comm_iff_eq_two (by norm_num)]
  norm_num

/-- Negative concrete check (even exponent `m > 2`): at `m = 4`, the Berezin transforms do not
commute on `L∞(ℂ)`. -/
theorem not_berezinTransform_comm_four :
    ¬ ∀ α β : ℝ, 0 < α → 0 < β → ∀ f : Lp ℂ ∞ (volume : Measure ℂ),
      berezinTransform α 4 (berezinTransform β 4 f) =
        berezinTransform β 4 (berezinTransform α 4 f) := by
  rw [berezinTransform_comm_iff_eq_two (by norm_num)]
  norm_num

end Papers.arxiv_2510_07887
