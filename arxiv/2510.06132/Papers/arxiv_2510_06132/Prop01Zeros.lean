module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soufiane Atouani, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for 3-mass distributions", arXiv:2510.06132,
   https://arxiv.org/abs/2510.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06132.GeneralCharacterization

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Half-Line Positivity under Zero or One Critical Inflection Point

Formalization of Proposition 2.3 (`Prop01Zeros`) from Section 2 and Appendix A of
`arXiv:2510.06132`, together with the sharp strict-inequality repair at `σ^2 = Var[Y]` when
`g_Y''(·; σ^2)` has one zero on a half-line.

## Main declarations

* `Papers.arxiv_2510_06132.deriv_pos_and_gFun_pos_of_secondDeriv_nonneg`: positivity of `g_Y'`
  and `g_Y` on `(0, ∞)` when `g_Y'' ≥ 0` on `(0, ∞)` and `σ^2 > Var[Y]`.
* `Papers.arxiv_2510_06132.prop01Zeros_no_zero_pos`,
  `Papers.arxiv_2510_06132.prop01Zeros_no_zero_neg`: Proposition 2.3 (zero zeros on `ℝ_±^*`
  with `σ^2 ≥ Var[Y]`).
* `Papers.arxiv_2510_06132.prop01Zeros_atMostOne_pos`,
  `Papers.arxiv_2510_06132.prop01Zeros_atMostOne_neg`: Proposition 2.3 (at most one zero on
  `ℝ_±^*` with `σ^2 > Var[Y]`).

## Source correspondence

* `arxive.tex` (Section 2, Proposition `Prop01Zeros`;
  Appendix A proof).

## Formalization Notes

* `Prop01Zeros`: at `σ^2 = Var[Y]`, having exactly one zero on a half-line is insufficient
  (`p = 1/12` symmetric 3-mass counterexample in `Errata.lean`); positivity holds for zero zeros
  with `σ^2 ≥ Var[Y]` and for at most one zero with `σ^2 > Var[Y]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set

namespace Papers.arxiv_2510_06132

section Prop01Zeros

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}

/-- Auxiliary: if `g_Y''(t; s) ≥ 0` on `(0, ∞)` and `g_Y''(0; s) > 0`, then `g_Y'(·; s) > 0` and
`g_Y(·; s) > 0` on `(0, ∞)`. -/
lemma deriv_pos_and_gFun_pos_of_secondDeriv_nonneg [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    {s : ℝ} (hs : variance X P < s)
    (h2 : ∀ t > 0, 0 ≤ iteratedDeriv 2 (gFun X P s) t) :
    ∀ t > 0, 0 < deriv (gFun X P s) t ∧ 0 < gFun X P s t := by
  have hc := contDiff_gFun hexp s
  have hc1 : ContDiff ℝ 1 (deriv (gFun X P s)) := (hc.of_le (by simp)).deriv'
  have h2_0 : 0 < iteratedDeriv 2 (gFun X P s) 0 := by
    rw [iteratedDeriv_two_gFun_zero hexp s]
    linarith
  have hcont2 : ContinuousAt (iteratedDeriv 2 (gFun X P s)) 0 :=
    (hc.continuous_iteratedDeriv 2 (by simp)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont2
    (iteratedDeriv 2 (gFun X P s) 0 / 2) (by linarith)
  have h2_near : ∀ t ∈ Ico 0 δ, 0 < iteratedDeriv 2 (gFun X P s) t := by
    intro t ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    have hlt := hδ hdist
    rw [Real.dist_eq] at hlt
    linarith [abs_lt.mp hlt]
  have hd_mono : MonotoneOn (deriv (gFun X P s)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hc1.continuous.continuousOn
    · exact (hc1.differentiable (by simp)).differentiableOn
    · intro t ht
      have ht_pos : 0 < t := by simpa [interior_Ici] using ht
      have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [heq]
      exact h2 t ht_pos
  have hd_strict : StrictMonoOn (deriv (gFun X P s)) (Icc 0 (δ / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2)) hc1.continuous.continuousOn
    intro t ht
    have ht_mem : t ∈ Ioo 0 (δ / 2) := by simpa [interior_Icc] using ht
    have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
    rw [heq]
    exact h2_near t ⟨ht_mem.1.le, ht_mem.2.trans (by linarith)⟩
  have hd_pos : ∀ t > 0, 0 < deriv (gFun X P s) t := by
    intro t ht
    set u : ℝ := min t (δ / 2)
    have hu_pos : 0 < u := lt_min ht (by positivity)
    have hu_le_t : u ≤ t := min_le_left _ _
    have hu_le_d : u ≤ δ / 2 := min_le_right _ _
    have h0u : deriv (gFun X P s) 0 < deriv (gFun X P s) u :=
      hd_strict ⟨le_rfl, by positivity⟩ ⟨hu_pos.le, hu_le_d⟩ hu_pos
    have hut : deriv (gFun X P s) u ≤ deriv (gFun X P s) t :=
      hd_mono hu_pos.le ht.le hu_le_t
    rw [deriv_gFun_zero hexp s] at h0u
    linarith
  have hg_strict : StrictMonoOn (gFun X P s) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuous.continuousOn
    intro t ht
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    exact hd_pos t ht_pos
  intro t ht
  refine ⟨hd_pos t ht, ?_⟩
  have hlt := hg_strict (le_rfl : (0 : ℝ) ∈ Ici 0) ht.le ht
  simpa [gFun_zero] using hlt

/-- Proposition 2.3 (zero-zeros case on `ℝ_+^*`): if `σ^2 ≥ Var[Y]` and `g_Y''(·; σ^2)` has no
zero on `(0, ∞)`, then `g_Y(·; σ^2) > 0` on `(0, ∞)`. -/
theorem prop01Zeros_no_zero_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : variance X P ≤ s)
    (hno : ∀ lam > 0, iteratedDeriv 2 (gFun X P s) lam ≠ 0) :
    ∀ lam > 0, 0 < gFun X P s lam := by
  have hs_pos : 0 < s := by
    by_contra hle
    push Not at hle
    have hs0 : s = 0 := le_antisymm hle ((variance_nonneg X P).trans hs)
    have hvar0 : variance X P = 0 := le_antisymm (hs.trans hle) (variance_nonneg X P)
    have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ X ω - P[X]) P) := by
      rw [hexp, interior_univ]; trivial
    have hmemLp : MemLp (fun ω ↦ X ω - P[X]) 2 P := by
      simpa using memLp_tilted_mul h0 2
    have hX_meas : AEStronglyMeasurable X P := by
      simpa using hmemLp.aestronglyMeasurable.add_const P[X]
    have hvar_sub : Var[fun ω ↦ X ω - P[X]; P] = 0 := by
      rw [variance_sub_const hX_meas P[X], hvar0]
    have hae := ae_eq_integral_of_variance_eq_zero hmemLp hvar_sub
    have hintX : Integrable X P := by
      have heq : (fun ω ↦ X ω - P[X]) + (fun _ ↦ P[X]) = X :=
        funext fun ω ↦ sub_add_cancel _ _
      exact heq ▸ (hmemLp.integrable (by simp)).add (integrable_const _)
    have hmean0 : P[fun ω ↦ X ω - P[X]] = 0 := by
      rw [integral_sub hintX (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul, sub_self]
    rw [hmean0] at hae
    have hcgf0 : centeredCGF X P = 0 := by
      ext t
      rw [centeredCGF_def, cgf, Pi.zero_apply, mgf]
      have hint_exp : (fun ω ↦ Real.exp (t * (X ω - P[X]))) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
        hae.mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hint_exp, integral_const, probReal_univ, smul_eq_mul, one_mul,
        Real.log_one]
    have hg0 : gFun X P 0 = 0 := by
      ext t
      simp [gFun_def, hcgf0]
    have hzero : iteratedDeriv 2 (gFun X P 0) 1 = 0 := by
      simp [hg0]
    exact hno 1 one_pos (hs0 ▸ hzero)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((asymptInf_tendsto_deriv_gFun_atTop hexp ho hs_pos).eventually (eventually_gt_atTop (0 : ℝ)))
  have hR_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hgR_pos : 0 < deriv (gFun X P s) (max R 1) := hR _ (le_max_left _ _)
  have hc := contDiff_gFun hexp s
  have hc1 : ContDiff ℝ 1 (deriv (gFun X P s)) := (hc.of_le (by simp)).deriv'
  have hdiff : ∀ x ∈ Ioo 0 (max R 1),
      HasDerivAt (deriv (gFun X P s)) (iteratedDeriv 2 (gFun X P s) x) x := fun x _ ↦ by
    have heq : deriv (deriv (gFun X P s)) x = iteratedDeriv 2 (gFun X P s) x := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
    rw [← heq]
    exact ((hc1.differentiable (by simp)) x).hasDerivAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (deriv (gFun X P s))
    (iteratedDeriv 2 (gFun X P s)) hR_pos hc1.continuous.continuousOn hdiff
  rw [deriv_gFun_zero hexp s, sub_zero, sub_zero] at hc_eq
  have hc_pos : 0 < iteratedDeriv 2 (gFun X P s) c := by
    rw [hc_eq]
    exact div_pos hgR_pos hR_pos
  have h2_pos : ∀ t > 0, 0 < iteratedDeriv 2 (gFun X P s) t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hlt : iteratedDeriv 2 (gFun X P s) t < 0 := lt_of_le_of_ne hle (hno t ht)
    have hcont2 : Continuous (iteratedDeriv 2 (gFun X P s)) :=
      hc.continuous_iteratedDeriv 2 (by simp)
    rcases le_total t c with htc | hct
    · obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc htc hcont2.continuousOn
        ⟨hlt.le, hc_pos.le⟩
      exact hno z (lt_of_lt_of_le ht hz_mem.1) hz_eq
    · obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' hct hcont2.continuousOn
        ⟨hlt.le, hc_pos.le⟩
      exact hno z (lt_of_lt_of_le hc_mem.1 hz_mem.1) hz_eq
  have hd_strict : StrictMonoOn (deriv (gFun X P s)) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hc1.continuous.continuousOn
    intro t ht
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
    rw [heq]
    exact h2_pos t ht_pos
  have hg_strict : StrictMonoOn (gFun X P s) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuous.continuousOn
    intro t ht
    have ht_pos : 0 < t := by simpa [interior_Ici] using ht
    have hlt := hd_strict (le_rfl : (0 : ℝ) ∈ Ici 0) ht_pos.le ht_pos
    simpa [deriv_gFun_zero hexp s] using hlt
  intro lam hlam
  have hlt := hg_strict (le_rfl : (0 : ℝ) ∈ Ici 0) hlam.le hlam
  simpa [gFun_zero] using hlt

/-- Proposition 2.3 (zero-zeros case on `ℝ_-^*`): if `σ^2 ≥ Var[Y]` and `g_Y''(·; σ^2)` has no
zero on `(-∞, 0)`, then `g_Y(·; σ^2) > 0` on `(-∞, 0)`. -/
theorem prop01Zeros_no_zero_neg [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : variance X P ≤ s)
    (hno : ∀ lam < 0, iteratedDeriv 2 (gFun X P s) lam ≠ 0) :
    ∀ lam < 0, 0 < gFun X P s lam := by
  have hexp' := (integrableExpSet_sub_mean_neg_iff P X).mpr hexp
  have ho' := (tendsto_centeredCGF_div_sq_neg_iff P X).mpr ho
  have hvar' : variance (fun ω ↦ -X ω) P = variance X P := variance_neg (X := X) (μ := P)
  have hs' : variance (fun ω ↦ -X ω) P ≤ s := hvar'.symm ▸ hs
  have hno' : ∀ lam > 0, iteratedDeriv 2 (gFun (fun ω ↦ -X ω) P s) lam ≠ 0 := by
    intro lam hlam
    rw [iteratedDeriv_two_gFun_neg]
    exact hno (-lam) (neg_lt_zero.mpr hlam)
  have hres := prop01Zeros_no_zero_pos hexp' ho' hs' hno'
  intro lam hlam
  have hpos := hres (-lam) (neg_pos.mpr hlam)
  simpa [gFun_neg] using hpos

/-- Proposition 2.3 (repaired at-most-one-zero case on `ℝ_+^*`): if `σ^2 > Var[Y]` and
`g_Y''(·; σ^2)` has at most one zero on `(0, ∞)`, then `g_Y(·; σ^2) > 0` on `(0, ∞)`. -/
theorem prop01Zeros_atMostOne_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : variance X P < s)
    (hatmost : Set.Subsingleton {lam : ℝ | 0 < lam ∧ iteratedDeriv 2 (gFun X P s) lam = 0}) :
    ∀ lam > 0, 0 < gFun X P s lam := by
  have hs_pos : 0 < s := lt_of_le_of_lt (variance_nonneg X P) hs
  have hc := contDiff_gFun hexp s
  have hc1 : ContDiff ℝ 1 (deriv (gFun X P s)) := (hc.of_le (by simp)).deriv'
  have hcont2 : Continuous (iteratedDeriv 2 (gFun X P s)) :=
    hc.continuous_iteratedDeriv 2 (by simp)
  have h2_0 : 0 < iteratedDeriv 2 (gFun X P s) 0 := by
    rw [iteratedDeriv_two_gFun_zero hexp s]
    linarith
  have h2_nonneg : ∀ t > 0, 0 ≤ iteratedDeriv 2 (gFun X P s) t := by
    intro x₀ hx₀
    by_contra hneg
    push Not at hneg
    obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := intermediate_value_Icc' hx₀.le hcont2.continuousOn
      ⟨hneg.le, h2_0.le⟩
    rcases eq_or_lt_of_le hz₁_mem.1 with rfl | hz₁_pos
    · linarith
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((asymptInf_tendsto_deriv_gFun_atTop hexp ho hs_pos).eventually
        (eventually_gt_atTop (deriv (gFun X P s) x₀)))
    have hx₁_gt : x₀ < max R (x₀ + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hdiff : ∀ x ∈ Ioo x₀ (max R (x₀ + 1)),
        HasDerivAt (deriv (gFun X P s)) (iteratedDeriv 2 (gFun X P s) x) x := fun x _ ↦ by
      have heq : deriv (deriv (gFun X P s)) x = iteratedDeriv 2 (gFun X P s) x := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [← heq]
      exact ((hc1.differentiable (by simp)) x).hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (deriv (gFun X P s))
      (iteratedDeriv 2 (gFun X P s)) hx₁_gt hc1.continuous.continuousOn hdiff
    have hRc : deriv (gFun X P s) x₀ < deriv (gFun X P s) (max R (x₀ + 1)) :=
      hR _ (le_max_left _ _)
    have hc_pos : 0 < iteratedDeriv 2 (gFun X P s) c := by
      rw [hc_eq]
      exact div_pos (sub_pos.mpr hRc) (sub_pos.mpr hx₁_gt)
    obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := intermediate_value_Icc hc_mem.1.le hcont2.continuousOn
      ⟨hneg.le, hc_pos.le⟩
    have hz₂_gt : x₀ < z₂ := by
      rcases eq_or_lt_of_le hz₂_mem.1 with rfl | hlt
      · linarith
      · exact hlt
    have hz₁_in : z₁ ∈ {lam : ℝ | 0 < lam ∧ iteratedDeriv 2 (gFun X P s) lam = 0} :=
      ⟨hz₁_pos, hz₁_eq⟩
    have hz₂_in : z₂ ∈ {lam : ℝ | 0 < lam ∧ iteratedDeriv 2 (gFun X P s) lam = 0} :=
      ⟨hx₀.trans hz₂_gt, hz₂_eq⟩
    have heq_z : z₁ = z₂ := hatmost hz₁_in hz₂_in
    linarith [hz₁_mem.2]
  intro lam hlam
  exact (deriv_pos_and_gFun_pos_of_secondDeriv_nonneg hexp hs h2_nonneg lam hlam).2

/-- Proposition 2.3 (repaired at-most-one-zero case on `ℝ_-^*`): if `σ^2 > Var[Y]` and
`g_Y''(·; σ^2)` has at most one zero on `(-∞, 0)`, then `g_Y(·; σ^2) > 0` on `(-∞, 0)`. -/
theorem prop01Zeros_atMostOne_neg [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : variance X P < s)
    (hatmost : Set.Subsingleton {lam : ℝ | lam < 0 ∧ iteratedDeriv 2 (gFun X P s) lam = 0}) :
    ∀ lam < 0, 0 < gFun X P s lam := by
  have hexp' := (integrableExpSet_sub_mean_neg_iff P X).mpr hexp
  have ho' := (tendsto_centeredCGF_div_sq_neg_iff P X).mpr ho
  have hvar' : variance (fun ω ↦ -X ω) P = variance X P := variance_neg (X := X) (μ := P)
  have hs' : variance (fun ω ↦ -X ω) P < s := hvar'.symm ▸ hs
  have hatmost' :
      Set.Subsingleton
        {lam : ℝ | 0 < lam ∧ iteratedDeriv 2 (gFun (fun ω ↦ -X ω) P s) lam = 0} := by
    rintro a ⟨ha0, ha_eq⟩ b ⟨hb0, hb_eq⟩
    rw [iteratedDeriv_two_gFun_neg] at ha_eq hb_eq
    have hneg_eq : -a = -b := hatmost ⟨neg_lt_zero.mpr ha0, ha_eq⟩ ⟨neg_lt_zero.mpr hb0, hb_eq⟩
    linarith
  have hres := prop01Zeros_atMostOne_pos hexp' ho' hs' hatmost'
  intro lam hlam
  have hpos := hres (-lam) (neg_pos.mpr hlam)
  simpa [gFun_neg] using hpos

end Prop01Zeros

end Papers.arxiv_2510_06132
