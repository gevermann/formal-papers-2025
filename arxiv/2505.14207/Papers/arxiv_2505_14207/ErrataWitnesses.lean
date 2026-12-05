module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, "Gabor frames
   for functions supported on a semi-axis", arXiv:2505.14207, https://arxiv.org/abs/2505.14207,
   DOI: https://doi.org/10.1016/j.acha.2026.101892. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_14207/README.md.
-/

public import PaperLib.Analysis.Gabor.SetFrame

import PaperLib.Analysis.Gabor.IrregularRonShen

/-!
# Disproof Witnesses for Semi-Axis Gabor Frames (`arXiv:2505.14207`)

Formal counterexamples illustrating two statement discrepancies in Yurii Belov and Aleksei
Kulikov, *Gabor frames for functions supported on a semi-axis*
(`GF_on_semiaxis.tex`):

1. **Inverted `β`-scaling in the semi-irregular Ron--Shen criterion** (`\label{newron}`, lines
   344–345): the source writes `(A / β) * ‖v‖² ≤ ‖G_x v‖² ≤ (B / β) * ‖v‖²` instead of
   `(β * A) * ‖v‖² ≤ ‖G_x v‖² ≤ (β * B) * ‖v‖²` and states that the best possible `A` and `B`
   are the optimal Gabor frame bounds. For `g = 1_{[0, 1/2)}`, `β = 2`, `Λ = (1/2)ℤ`, and
   `c = 0`, the pre-Gramian satisfies `‖G_x v‖² = ‖v‖²` identically, so `A = B = 2` are the
   sharpest constants for `(A / β, B / β)`, yet the true optimal Gabor frame bounds are
   `(1 / 2, 1 / 2)` and `g` is not a `(2, 2)`-frame (`not_newron_inv_beta_best_bound`).
2. **Missing non-vanishing hypothesis `μ ≠ 0` on the Cauchy-transform measure** (`\label{Fcor}`,
   lines 256–260): for `a = 1` and `μ = 0`, `μ` is a finite nonnegative measure supported on
   `[1, ∞)`, yet `g(x) = ∫_{[1, ∞)} (x - i t)⁻¹ dμ(t) = 0` identically, which never generates a
   Gabor frame even for `α = β = 1` (`not_fcor_zero_measure`).

## Main declarations

- `Papers.arxiv_2505_14207.not_newron_inv_beta_best_bound`
- `Papers.arxiv_2505_14207.not_fcor_zero_measure`

## Source correspondence

- `GF_on_semiaxis.tex`, lines 338–346 and
  lines 256–260.

## Formalization Notes

Two statement discrepancies in `GF_on_semiaxis.tex` are disproved
in this module; the repaired semi-irregular Ron--Shen characterization with `(β * A, β * B)`
scaling is proved in `PaperLib.Analysis.Gabor.IrregularRonShen`.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2505_14207

open Gabor

/-- Disproof of the `(A / β, B / β)` optimal-frame-bounds formula for `(0, β)`-invariant
semi-irregular Gabor systems: for `g = 1_{[0, 1/2)}`, `β = 2`, `Λ = (1 / 2)ℤ`, and `c = 0`,
`A = B = 2` are the sharpest constants satisfying the `(A / β, B / β)` pre-Gramian bounds for
every `x : ℝ` and `v ∈ ℓ²(ℤ)`, and `g` forms a tight `(1 / 2, 1 / 2)`-frame over `Λ × 2ℤ`, yet
`g` does not generate a Gabor set frame over `Λ × 2ℤ` with bounds `(2, 2)`. -/
theorem not_newron_inv_beta_best_bound :
    ∃ (g : ℝ → ℂ) (β : ℝ) (Λ : Set ℝ) (c : Λ → ℝ) (A B : ℝ),
      MemLp g 2 volume ∧ 0 < β ∧ Λ.Countable ∧ 0 < A ∧ A ≤ B ∧
      (∀ (x : ℝ) (v : ℤ → ℂ), Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
        (∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ∧
        Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
        (A / β) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
          (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
          (B / β) * (∑' k : ℤ, ‖v k‖ ^ 2)) ∧
      (∀ A' B' : ℝ,
        (∀ (x : ℝ) (v : ℤ → ℂ), Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
          (A' / β) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
            (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
          (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
            (B' / β) * (∑' k : ℤ, ‖v k‖ ^ 2)) →
        A' ≤ A ∧ B ≤ B') ∧
      IsGaborSetFrameWithBounds g (semiIrregularSet β Λ c) (1 / 2) (1 / 2) ∧
      ¬ IsGaborSetFrameWithBounds g (semiIrregularSet β Λ c) A B := by
  let g : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℂ))
  let Λ : Set ℝ := Set.range fun k : ℤ ↦ (1 / 2 : ℝ) * k
  let c : Λ → ℝ := 0
  have hfin : volume (Set.Ico (0 : ℝ) (1 / 2 : ℝ)) ≠ ⊤ := by
    rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_ne_top
  have hg_mem : MemLp g 2 volume := by
    have hconst := memLp_indicator_const (p := (2 : ℝ≥0∞)) (μ := (volume : Measure ℝ))
      (measurableSet_Ico (a := (0 : ℝ)) (b := (1 / 2 : ℝ))).nullMeasurableSet (1 : ℂ)
      (Or.inr hfin)
    simpa only [g] using hconst
  have hset : Set.range (fun km : ℤ × ℤ ↦ ((1 / 2 : ℝ) * km.1, (2 : ℝ) * km.2)) =
      semiIrregularSet 2 Λ 0 := by
    rw [semiIrregularSet_zero_eq_prod]; ext ⟨a, b⟩
    simp only [mem_range, Prod.mk.injEq, Prod.exists, mem_prod, Λ]
    exact ⟨fun ⟨k, m, ha, hb⟩ ↦ ⟨⟨k, ha⟩, ⟨m, hb⟩⟩,
      fun ⟨⟨k, ha⟩, ⟨m, hb⟩⟩ ↦ ⟨k, m, ha, hb⟩⟩
  have hgood : IsGaborSetFrameWithBounds g (semiIrregularSet 2 Λ c) (1 / 2) (1 / 2) := by
    simpa only [c, hset] using isGaborSetFrameWithBounds_indicator_Ico_half_two
  refine ⟨g, 2, Λ, c, 2, 2, hg_mem, by norm_num, Set.countable_range _, by norm_num, le_rfl,
    fun x v hv ↦ ?_, fun A' B' hbound ↦ ?_, hgood, fun hbad ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := semiIrregularPreGramian_indicator_Ico_half_two_norm_sq x v hv
    refine ⟨h1, h2, ?_, ?_⟩ <;> · rw [h3]; norm_num
  · let v₀ : ℤ → ℂ := fun k ↦ if k = 0 then 1 else 0
    have hv₀_sum : Summable (fun k : ℤ ↦ ‖v₀ k‖ ^ 2) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp [v₀, Finset.mem_singleton.not.mp hk]
    have hv₀_norm : ∑' k : ℤ, ‖v₀ k‖ ^ 2 = 1 := by
      rw [tsum_eq_single (0 : ℤ) fun k hk ↦ by simp [v₀, hk]]; simp [v₀]
    obtain ⟨h1, h2⟩ := hbound 0 v₀ hv₀_sum
    have hnorm := (semiIrregularPreGramian_indicator_Ico_half_two_norm_sq 0 v₀ hv₀_sum).2.2
    rw [hnorm, hv₀_norm, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · have hmem_eq : hbad.memLp_two.toLp g = hgood.memLp_two.toLp g :=
      MemLp.toLp_congr hbad.memLp_two hgood.memLp_two .rfl
    let f : Lp ℂ 2 (volume : Measure ℝ) :=
      indicatorConstLp (p := 2) (hs := measurableSet_Ico (a := (0 : ℝ)) (b := (1 / 2 : ℝ)))
        (hμs := hfin) (1 : ℂ)
    have hf_sq : ‖f‖ ^ 2 = 1 / 2 := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      simp only [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofNat, norm_one, one_mul,
        one_div]
      rw [ENNReal.toReal_ofReal (by norm_num), ← Real.rpow_two, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hlow := ((InnerProductSpace.isHilbertFrame_iff.mp hbad.isHilbertFrame).2.2 f).2.1
    have hup := ((InnerProductSpace.isHilbertFrame_iff.mp hgood.isHilbertFrame).2.2 f).2.2
    rw [hmem_eq] at hlow
    have hcontra : (2 : ℝ) * ‖f‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2 := hlow.trans hup
    rw [hf_sq] at hcontra
    linarith

/-- Disproof of the Cauchy-transform Gabor frame corollary when `μ ≠ 0` is omitted: for `a = 1`
and `μ = 0`, `μ` is a finite measure supported on `[1, ∞)`, yet `g(x) = ∫_{[1, ∞)} (x - i t)⁻¹ dμ`
vanishes identically and fails to generate a Gabor frame for every `(α, β)` (including `α = β = 1`
with `α * β ≤ 1`). -/
theorem not_fcor_zero_measure :
    ∃ (a : ℝ) (μ : Measure ℝ) (α β : ℝ),
      0 < a ∧ IsFiniteMeasure μ ∧ μ (Set.Ici a)ᶜ = 0 ∧
      0 < α ∧ 0 < β ∧ α * β ≤ 1 ∧
      let g : ℝ → ℂ := fun x ↦ ∫ t in Set.Ici a, ((x : ℂ) - Complex.I * (t : ℂ))⁻¹ ∂μ
      g = 0 ∧ ¬ IsGaborFrame g α β ∧ ∀ α' β' : ℝ, ¬ IsGaborFrame g α' β' := by
  refine ⟨1, 0, 1, 1, zero_lt_one, ⟨by simp⟩, by simp, zero_lt_one, zero_lt_one, by norm_num, ?_⟩
  have hg0 : (fun x : ℝ ↦ ∫ t in Set.Ici (1 : ℝ), ((x : ℂ) - Complex.I * (t : ℂ))⁻¹
      ∂(0 : Measure ℝ)) = 0 := funext fun x ↦ by simp
  refine ⟨hg0, ?_, fun α' β' ↦ ?_⟩ <;> · rw [hg0]; exact not_isGaborFrame_zero _ _

end Papers.arxiv_2505_14207
