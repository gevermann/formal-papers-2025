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

public import Papers.arxiv_2510_06132.Prop01Zeros

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Repaired Lemma A.1: Half-Line Critical Solutions for `σ^2 > Var[Y]`

Formalization of the positive and negative half-line structure results from Lemma A.1
(`LemmaNumber`) of `arXiv:2510.06132`, repaired so that:
1. the condition on `g_Y''(·; σ^2)` is at most two zeros on a half-line for `σ^2 > Var[Y]`
   (rather than vacuously quantifying two zeros across all `(Var[Y], ∞)`), and
2. any unique local minimum `λ_m(σ)` lies in `(λ_2(σ), ∞)` (rather than `(λ_1(σ), λ_2(σ))`).

## Main declarations

* `Papers.arxiv_2510_06132.lemmaNumber_pointwise_pos`: pointwise structure of any positive
  critical solution when `g_Y''(·; s)` has at most two positive zeros.
* `Papers.arxiv_2510_06132.lemmaNumber_repaired_pos`,
  `Papers.arxiv_2510_06132.lemmaNumber_repaired_neg`: repaired Lemma A.1 on `ℝ_+^*` and `ℝ_-^*`.

## Source correspondence

* `arxive.tex` (Appendix A, Lemma `LemmaNumber`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set

namespace Papers.arxiv_2510_06132

section LemmaNumberSection

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}

/-- Auxiliary: if `s > Var[X]` and `g_Y''(·; s)` has at most two zeros on `(0, ∞)` and takes a
strictly negative value at some `c > 0`, then `g_Y''(·; s)` has exact zeros `0 < z₁ < z₂` and is
positive on `[0, z₁) ∪ (z₂, ∞)` and negative on `(z₁, z₂)`. -/
private lemma secondDeriv_sign_of_two_zeros_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : variance X P < s)
    (h2 : ∃ z₁ z₂ : ℝ, ∀ lam > 0, iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂)
    (hneg : ∃ c > 0, iteratedDeriv 2 (gFun X P s) c < 0) :
    ∃ z₁ z₂ : ℝ, 0 < z₁ ∧ z₁ < z₂ ∧
      iteratedDeriv 2 (gFun X P s) z₁ = 0 ∧ iteratedDeriv 2 (gFun X P s) z₂ = 0 ∧
      (∀ t ∈ Ico 0 z₁, 0 < iteratedDeriv 2 (gFun X P s) t) ∧
      (∀ t ∈ Ioo z₁ z₂, iteratedDeriv 2 (gFun X P s) t < 0) ∧
      (∀ t ∈ Ioi z₂, 0 < iteratedDeriv 2 (gFun X P s) t) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (variance_nonneg X P) hs
  have hc := contDiff_gFun hexp s
  have hc1 : ContDiff ℝ 1 (deriv (gFun X P s)) := (hc.of_le (by simp)).deriv'
  have hcont2 : Continuous (iteratedDeriv 2 (gFun X P s)) :=
    hc.continuous_iteratedDeriv 2 (by simp)
  have h2_0 : 0 < iteratedDeriv 2 (gFun X P s) 0 := by
    rw [iteratedDeriv_two_gFun_zero hexp s]
    linarith
  obtain ⟨c, hc_pos, hc_neg⟩ := hneg
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' hc_pos.le hcont2.continuousOn
    ⟨hc_neg.le, h2_0.le⟩
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have ha_lt_c : a < c := by
    rcases eq_or_lt_of_le ha_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((asymptInf_tendsto_deriv_gFun_atTop hexp ho hs_pos).eventually
      (eventually_gt_atTop (deriv (gFun X P s) c)))
  have hc_lt_R : c < max R (c + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hdiff : ∀ x ∈ Ioo c (max R (c + 1)),
      HasDerivAt (deriv (gFun X P s)) (iteratedDeriv 2 (gFun X P s) x) x := fun x _ ↦ by
    have heq : deriv (deriv (gFun X P s)) x = iteratedDeriv 2 (gFun X P s) x := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
    rw [← heq]
    exact ((hc1.differentiable (by simp)) x).hasDerivAt
  obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope (deriv (gFun X P s))
    (iteratedDeriv 2 (gFun X P s)) hc_lt_R hc1.continuous.continuousOn hdiff
  have hd_pos : 0 < iteratedDeriv 2 (gFun X P s) d := by
    rw [hd_eq]
    exact div_pos (sub_pos.mpr (hR _ (le_max_left _ _))) (sub_pos.mpr hc_lt_R)
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc hd_mem.1.le hcont2.continuousOn
    ⟨hc_neg.le, hd_pos.le⟩
  have hc_lt_b : c < b := by
    rcases eq_or_lt_of_le hb_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hb_lt_d : b < d := by
    rcases eq_or_lt_of_le hb_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have hab_lt : a < b := ha_lt_c.trans hc_lt_b
  obtain ⟨z₁, z₂, hz⟩ := h2
  have hno_other : ∀ t > 0, iteratedDeriv 2 (gFun X P s) t = 0 → t = a ∨ t = b := by
    have ha_in := hz a ha_pos ha_eq
    have hb_in := hz b (ha_pos.trans hab_lt) hb_eq
    intro t ht_pos ht_eq
    have ht_in := hz t ht_pos ht_eq
    rcases ha_in with ha1 | ha2 <;> rcases hb_in with hb1 | hb2
    · exact absurd (ha1.trans hb1.symm) hab_lt.ne
    · rw [← ha1, ← hb2] at ht_in; exact ht_in
    · rw [← ha2, ← hb1] at ht_in; exact ht_in.symm
    · exact absurd (ha2.trans hb2.symm) hab_lt.ne
  refine ⟨a, b, ha_pos, hab_lt, ha_eq, hb_eq, ?_, ?_, ?_⟩
  · intro t ht
    by_contra hle
    push Not at hle
    have hlt : iteratedDeriv 2 (gFun X P s) t < 0 := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · rcases hno_other t ht_pos heq with hta | htb
        · linarith [ht.2, hta]
        · linarith [ht.2, hab_lt, htb]
    obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' ht.1 hcont2.continuousOn ⟨hlt.le, h2_0.le⟩
    have hw_pos : 0 < w := by
      rcases eq_or_lt_of_le hw_mem.1 with rfl | hltw
      · linarith
      · exact hltw
    rcases hno_other w hw_pos hw_eq with hwa | hwb
    · linarith [hw_mem.2, ht.2, hwa]
    · linarith [hw_mem.2, ht.2, hab_lt, hwb]
  · intro t ht
    by_contra hge
    push Not at hge
    have hgt : 0 < iteratedDeriv 2 (gFun X P s) t := by
      refine lt_of_le_of_ne hge fun heq ↦ ?_
      rcases hno_other t (ha_pos.trans ht.1) heq.symm with hta | htb
      · linarith [ht.1, hta]
      · linarith [ht.2, htb]
    rcases le_total t c with htc | hct
    · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' htc hcont2.continuousOn
        ⟨hc_neg.le, hgt.le⟩
      rcases hno_other w (ha_pos.trans (ht.1.trans_le hw_mem.1)) hw_eq with hwa | hwb
      · linarith [ht.1, hw_mem.1, hwa]
      · linarith [hw_mem.2, hc_lt_b, hwb]
    · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hct hcont2.continuousOn
        ⟨hc_neg.le, hgt.le⟩
      rcases hno_other w (hc_pos.trans_le hw_mem.1) hw_eq with hwa | hwb
      · linarith [ha_lt_c, hw_mem.1, hwa]
      · linarith [hw_mem.2, ht.2, hwb]
  · intro t ht
    have hbt : b < t := ht
    by_contra hle
    push Not at hle
    have hlt : iteratedDeriv 2 (gFun X P s) t < 0 := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      rcases hno_other t (ha_pos.trans (hab_lt.trans hbt)) heq with hta | htb
      · linarith [hab_lt, hbt, hta]
      · linarith [hbt, htb]
    rcases le_total t d with htd | hdt
    · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc htd hcont2.continuousOn
        ⟨hlt.le, hd_pos.le⟩
      rcases hno_other w (ha_pos.trans (hab_lt.trans (hbt.trans_le hw_mem.1))) hw_eq with
        hwa | hwb
      · linarith [hab_lt, hbt, hw_mem.1, hwa]
      · linarith [hbt, hw_mem.1, hwb]
    · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' hdt hcont2.continuousOn
        ⟨hlt.le, hd_pos.le⟩
      rcases hno_other w (hc_pos.trans (hc_lt_b.trans (hb_lt_d.trans_le hw_mem.1))) hw_eq with
        hwa | hwb
      · linarith [hab_lt, hb_lt_d, hw_mem.1, hwa]
      · linarith [hb_lt_d, hw_mem.1, hwb]

/-- Pointwise structure lemma (repaired Lemma A.1): for a fixed `s > Var[X]` such that
`g_Y''(·; s)` has at most two zeros on `(0, ∞)`, any positive solution `lam > 0` to
`g_Y(lam; s) = 0 = g_Y'(lam; s)` is the unique local and global minimum of `g_Y(·; s)` on `[0, ∞)`
and lies strictly above the second zero of `g_Y''(·; s)`. -/
theorem lemmaNumber_pointwise_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs : variance X P < s)
    (h2 : ∃ z₁ z₂ : ℝ, ∀ lam > 0, iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂) :
    ∀ lam > 0, gFun X P s lam = 0 ∧ deriv (gFun X P s) lam = 0 →
      IsLocalMin (gFun X P s) lam ∧
        (∀ t ≥ 0, 0 ≤ gFun X P s t) ∧
        (∀ t > 0, t ≠ lam → 0 < gFun X P s t) ∧
        (∀ a b, 0 < a → a < b → iteratedDeriv 2 (gFun X P s) a = 0 →
          iteratedDeriv 2 (gFun X P s) b = 0 → b < lam) := by
  have hc := contDiff_gFun hexp s
  have hc1 : ContDiff ℝ 1 (deriv (gFun X P s)) := (hc.of_le (by simp)).deriv'
  by_cases hneg : ∃ c > 0, iteratedDeriv 2 (gFun X P s) c < 0
  · obtain ⟨z₁, z₂, hz₁_pos, hz₁₂, hz₁_eq, hz₂_eq, hpos1, hneg12, hpos2⟩ :=
      secondDeriv_sign_of_two_zeros_pos hexp ho hs h2 hneg
    have hd_strict1 : StrictMonoOn (deriv (gFun X P s)) (Icc 0 z₁) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 z₁) hc1.continuous.continuousOn
      intro t ht
      have ht_mem : t ∈ Ioo 0 z₁ := by simpa [interior_Icc] using ht
      have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [heq]
      exact hpos1 t ⟨ht_mem.1.le, ht_mem.2⟩
    have hd_anti12 : StrictAntiOn (deriv (gFun X P s)) (Icc z₁ z₂) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc z₁ z₂) hc1.continuous.continuousOn
      intro t ht
      have ht_mem : t ∈ Ioo z₁ z₂ := by simpa [interior_Icc] using ht
      have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [heq]
      exact hneg12 t ht_mem
    have hd_strict2 : StrictMonoOn (deriv (gFun X P s)) (Ici z₂) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici z₂) hc1.continuous.continuousOn
      intro t ht
      have ht_mem : z₂ < t := by simpa [interior_Ici] using ht
      have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [heq]
      exact hpos2 t ht_mem
    have hd_pos_on_1 : ∀ t ∈ Ioc 0 z₁, 0 < deriv (gFun X P s) t := by
      intro t ht
      have hlt := hd_strict1 ⟨le_rfl, hz₁_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
      simpa [deriv_gFun_zero hexp s] using hlt
    intro lam hlam ⟨hg_eq, hd_eq⟩
    have hdz₂_neg : deriv (gFun X P s) z₂ < 0 := by
      by_contra hge
      push Not at hge
      have hd_nonneg : ∀ t > 0, 0 ≤ deriv (gFun X P s) t := by
        intro t ht
        rcases le_total t z₁ with ht1 | h1t
        · exact (hd_pos_on_1 t ⟨ht, ht1⟩).le
        · rcases le_total t z₂ with ht2 | h2t
          · rcases eq_or_lt_of_le ht2 with rfl | ht2_lt
            · exact hge
            · exact hge.trans (hd_anti12 ⟨h1t, ht2_lt.le⟩ ⟨hz₁₂.le, le_rfl⟩ ht2_lt).le
          · rcases eq_or_lt_of_le h2t with rfl | h2t_lt
            · exact hge
            · exact hge.trans (hd_strict2 (le_rfl : z₂ ∈ Ici z₂) h2t_lt.le h2t_lt).le
      have hg_mono : MonotoneOn (gFun X P s) (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hc.continuous.continuousOn
          (hc.differentiable (by simp)).differentiableOn
        intro t ht
        exact hd_nonneg t (by simpa [interior_Ici] using ht)
      have hg_pos : ∀ t > 0, 0 < gFun X P s t := by
        intro t ht
        set w : ℝ := min t (z₁ / 2)
        have hw_pos : 0 < w := lt_min ht (by positivity)
        have hg_strict1 : StrictMonoOn (gFun X P s) (Icc 0 (z₁ / 2)) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc 0 (z₁ / 2)) hc.continuous.continuousOn
          intro u hu
          have hu_mem : u ∈ Ioo 0 (z₁ / 2) := by simpa [interior_Icc] using hu
          exact hd_pos_on_1 u ⟨hu_mem.1, hu_mem.2.le.trans (by linarith)⟩
        have hlt := hg_strict1 ⟨le_rfl, by positivity⟩ ⟨hw_pos.le, min_le_right _ _⟩ hw_pos
        have hle := hg_mono hw_pos.le ht.le (min_le_left _ _)
        rw [gFun_zero] at hlt
        linarith
      exact (hg_pos lam hlam).ne' hg_eq
    have hlam_gt_z₂ : z₂ < lam := by
      by_contra hle
      push Not at hle
      rcases le_total lam z₁ with hlam1 | h1lam
      · exact (hd_pos_on_1 lam ⟨hlam, hlam1⟩).ne' hd_eq
      · have hd_lt : ∀ t ∈ Ico z₁ lam, 0 < deriv (gFun X P s) t := fun t ht ↦
          hd_eq ▸ hd_anti12 ⟨ht.1, ht.2.le.trans hle⟩ ⟨h1lam, hle⟩ ht.2
        have hg_strict1 : StrictMonoOn (gFun X P s) (Icc 0 lam) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc 0 lam) hc.continuous.continuousOn
          intro t ht
          have ht_mem : t ∈ Ioo 0 lam := by simpa [interior_Icc] using ht
          rcases le_total t z₁ with ht1 | h1t
          · exact hd_pos_on_1 t ⟨ht_mem.1, ht1⟩
          · exact hd_lt t ⟨h1t, ht_mem.2⟩
        have hlt := hg_strict1 ⟨le_rfl, hlam.le⟩ ⟨hlam.le, le_rfl⟩ hlam
        rw [gFun_zero, hg_eq] at hlt
        exact lt_irrefl 0 hlt
    have hd_neg_on_z₂lam : ∀ t ∈ Ico z₂ lam, deriv (gFun X P s) t < 0 := fun t ht ↦
      hd_eq ▸ hd_strict2 ht.1 hlam_gt_z₂.le ht.2
    have hd_pos_above : ∀ t ∈ Ioi lam, 0 < deriv (gFun X P s) t := fun t ht ↦
      hd_eq ▸ hd_strict2 hlam_gt_z₂.le (hlam_gt_z₂.le.trans (le_of_lt ht)) ht
    have hz₁_pos_d : 0 < deriv (gFun X P s) z₁ := hd_pos_on_1 z₁ ⟨hz₁_pos, le_rfl⟩
    obtain ⟨lam_l, hlam_l_mem, hlam_l_eq⟩ := intermediate_value_Icc' hz₁₂.le
      hc1.continuous.continuousOn ⟨hdz₂_neg.le, hz₁_pos_d.le⟩
    have hlam_l_lt_z₂ : lam_l < z₂ := by
      rcases eq_or_lt_of_le hlam_l_mem.2 with rfl | hlt
      · linarith
      · exact hlt
    have hz₁_lt_lam_l : z₁ < lam_l := by
      rcases eq_or_lt_of_le hlam_l_mem.1 with rfl | hlt
      · linarith
      · exact hlt
    have hd_pos_to_l : ∀ t ∈ Ioo 0 lam_l, 0 < deriv (gFun X P s) t := by
      intro t ht
      rcases le_total t z₁ with ht1 | h1t
      · exact hd_pos_on_1 t ⟨ht.1, ht1⟩
      · exact hlam_l_eq ▸ hd_anti12 ⟨h1t, ht.2.le.trans hlam_l_lt_z₂.le⟩
          ⟨hz₁_lt_lam_l.le, hlam_l_lt_z₂.le⟩ ht.2
    have hd_neg_l_to_m : ∀ t ∈ Ioo lam_l lam, deriv (gFun X P s) t < 0 := by
      intro t ht
      rcases lt_trichotomy t z₂ with ht2 | rfl | h2t
      · exact hlam_l_eq ▸ hd_anti12 ⟨hz₁_lt_lam_l.le, hlam_l_lt_z₂.le⟩
          ⟨hz₁_lt_lam_l.le.trans ht.1.le, ht2.le⟩ ht.1
      · exact hdz₂_neg
      · exact hd_neg_on_z₂lam t ⟨h2t.le, ht.2⟩
    have hlam_l_pos : 0 < lam_l := hz₁_pos.trans hz₁_lt_lam_l
    have hlam_l_lt_lam : lam_l < lam := hlam_l_lt_z₂.trans hlam_gt_z₂
    have hg_strict_0l : StrictMonoOn (gFun X P s) (Icc 0 lam_l) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 lam_l) hc.continuous.continuousOn
      intro t ht
      exact hd_pos_to_l t (by simpa [interior_Icc] using ht)
    have hg_anti_lm : StrictAntiOn (gFun X P s) (Icc lam_l lam) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc lam_l lam) hc.continuous.continuousOn
      intro t ht
      exact hd_neg_l_to_m t (by simpa [interior_Icc] using ht)
    have hg_strict_m : StrictMonoOn (gFun X P s) (Ici lam) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici lam) hc.continuous.continuousOn
      intro t ht
      exact hd_pos_above t (by simpa [interior_Ici] using ht)
    have hnonneg_all : ∀ t ≥ 0, 0 ≤ gFun X P s t := by
      intro t ht
      rcases le_total t lam_l with htl | hlt
      · have := hg_strict_0l.monotoneOn ⟨le_rfl, hlam_l_pos.le⟩ ⟨ht, htl⟩ ht
        rwa [gFun_zero] at this
      · rcases le_total t lam with htm | hmt
        · have := hg_anti_lm.antitoneOn ⟨hlt, htm⟩ ⟨hlam_l_lt_lam.le, le_rfl⟩ htm
          rwa [hg_eq] at this
        · have := hg_strict_m.monotoneOn (le_rfl : lam ∈ Ici lam) hmt hmt
          rwa [hg_eq] at this
    have hpos_away : ∀ t > 0, t ≠ lam → 0 < gFun X P s t := by
      intro t ht hne
      rcases le_total t lam_l with htl | hlt
      · have := hg_strict_0l ⟨le_rfl, hlam_l_pos.le⟩ ⟨ht.le, htl⟩ ht
        rwa [gFun_zero] at this
      · rcases lt_or_gt_of_ne hne with htm | hmt
        · have := hg_anti_lm ⟨hlt, htm.le⟩ ⟨hlam_l_lt_lam.le, le_rfl⟩ htm
          rwa [hg_eq] at this
        · have := hg_strict_m (le_rfl : lam ∈ Ici lam) hmt.le hmt
          rwa [hg_eq] at this
    have hloc : IsLocalMin (gFun X P s) lam := by
      refine Filter.Eventually.mono (Ioo_mem_nhds hlam_l_lt_lam (by linarith : lam < lam + 1))
        fun t ht ↦ ?_
      simpa [hg_eq] using hnonneg_all t (by linarith [hlam_l_pos, ht.1])
    refine ⟨hloc, hnonneg_all, hpos_away, fun a b ha_pos hab ha_eq hb_eq ↦ ?_⟩
    have hz_only : ∀ t > 0, iteratedDeriv 2 (gFun X P s) t = 0 → t = z₁ ∨ t = z₂ := by
      intro t ht hteq
      by_contra hne
      push Not at hne
      rcases lt_or_gt_of_ne hne.1 with h1 | h1
      · linarith [hpos1 t ⟨ht.le, h1⟩]
      · rcases lt_or_gt_of_ne hne.2 with h2' | h2'
        · linarith [hneg12 t ⟨h1, h2'⟩]
        · linarith [hpos2 t h2']
    rcases hz_only a ha_pos ha_eq with rfl | rfl <;>
      rcases hz_only b (ha_pos.trans hab) hb_eq with h | h
    · exact absurd h.symm hab.ne
    · exact h ▸ hlam_gt_z₂
    · linarith
    · exact absurd h.symm hab.ne
  · push Not at hneg
    intro lam hlam ⟨hg_eq, _⟩
    have hpos := (deriv_pos_and_gFun_pos_of_secondDeriv_nonneg hexp hs hneg lam hlam).2
    linarith

/-- Repaired Lemma A.1 on `ℝ_+^*`: assuming that for every `s > Var[X]`, `g_Y''(·; s)` has at most
two positive zeros, the simultaneous system `g_Y(λ; s) = 0 = g_Y'(λ; s)` has at most one solution
`(λ_c, s_c) ∈ ℝ_+^* × (Var[X], ∞)`, and when it exists it belongs to `L_c^* × S_c^*` and gives the
exact positivity threshold for `g_Y(·; s)` on `ℝ_+`. -/
theorem lemmaNumber_repaired_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    (h2 : ∀ s > variance X P,
      ∃ z₁ z₂ : ℝ, ∀ lam > 0, iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂) :
    (∀ lam₁ s₁ lam₂ s₂, 0 < lam₁ → variance X P < s₁ →
        gFun X P s₁ lam₁ = 0 → deriv (gFun X P s₁) lam₁ = 0 →
        0 < lam₂ → variance X P < s₂ →
        gFun X P s₂ lam₂ = 0 → deriv (gFun X P s₂) lam₂ = 0 →
        lam₁ = lam₂ ∧ s₁ = s₂) ∧
      (∀ lam s, 0 < lam → variance X P < s →
        gFun X P s lam = 0 → deriv (gFun X P s) lam = 0 →
        lam ∈ critLambdaSet X P ∧ s ∈ critProxySet X P ∧
          (∀ t ≥ variance X P, (∀ x ≥ 0, 0 ≤ gFun X P t x) ↔ s ≤ t)) ∧
      ((¬ ∃ lam s, 0 < lam ∧ variance X P < s ∧
          gFun X P s lam = 0 ∧ deriv (gFun X P s) lam = 0) →
        ∀ t ≥ variance X P, ∀ x ≥ 0, 0 ≤ gFun X P t x) := by
  have h_pt : ∀ lam s, 0 < lam → variance X P < s →
      gFun X P s lam = 0 → deriv (gFun X P s) lam = 0 →
      IsLocalMin (gFun X P s) lam ∧ (∀ t ≥ 0, 0 ≤ gFun X P s t) ∧
        (∀ t > 0, t ≠ lam → 0 < gFun X P s t) := by
    intro lam s hlam hs hg hd
    have hres := lemmaNumber_pointwise_pos hexp ho hs (h2 s hs) lam hlam ⟨hg, hd⟩
    exact ⟨hres.1, hres.2.1, hres.2.2.1⟩
  have huniq : ∀ lam₁ s₁ lam₂ s₂, 0 < lam₁ → variance X P < s₁ →
      gFun X P s₁ lam₁ = 0 → deriv (gFun X P s₁) lam₁ = 0 →
      0 < lam₂ → variance X P < s₂ →
      gFun X P s₂ lam₂ = 0 → deriv (gFun X P s₂) lam₂ = 0 →
      lam₁ = lam₂ ∧ s₁ = s₂ := by
    intro lam₁ s₁ lam₂ s₂ h1 hs1 hg1 hd1 h2_pos hs2 hg2 hd2
    have hp1 := h_pt lam₁ s₁ h1 hs1 hg1 hd1
    have hp2 := h_pt lam₂ s₂ h2_pos hs2 hg2 hd2
    have hdiff (a b t : ℝ) : gFun X P a t - gFun X P b t = 1 / 2 * t ^ 2 * (a - b) := by
      simp only [gFun_def]; ring
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have hge := hp1.2.1 lam₂ h2_pos.le
      have hd := hdiff s₂ s₁ lam₂
      have : 0 < 1 / 2 * lam₂ ^ 2 * (s₂ - s₁) := by positivity
      linarith
    · refine ⟨?_, rfl⟩
      by_contra hne
      have hpos := hp1.2.2 lam₂ h2_pos (Ne.symm hne)
      linarith
    · have hge := hp2.2.1 lam₁ h1.le
      have hd := hdiff s₁ s₂ lam₁
      have : 0 < 1 / 2 * lam₁ ^ 2 * (s₁ - s₂) := by positivity
      linarith
  refine ⟨huniq, ?_, ?_⟩
  · intro lam s hlam hs hg hd
    have hp := h_pt lam s hlam hs hg hd
    have hs_eq : deriv (centeredCGF X P) lam / lam = s := by
      rw [deriv_gFun hexp s lam] at hd
      have heq : deriv (centeredCGF X P) lam = lam * s := by linarith
      rw [heq, mul_div_cancel_left₀ _ hlam.ne']
    have hsys : lam * deriv (centeredCGF X P) lam - 2 * centeredCGF X P lam = 0 := by
      rw [deriv_gFun hexp s lam] at hd
      rw [gFun_def] at hg
      have heq : deriv (centeredCGF X P) lam = lam * s := by linarith
      rw [heq]
      linarith
    have hcrit : lam ∈ critLambdaSet X P := by
      rw [mem_critLambdaSet_iff]
      refine ⟨hlam.ne', hsys, ?_⟩
      simpa [hs_eq] using hp.1
    have hproxy : s ∈ critProxySet X P := ⟨lam, hcrit, hs_eq⟩
    refine ⟨hcrit, hproxy, fun t ht ↦ ⟨fun hnonneg ↦ ?_, fun hst x hx ↦ ?_⟩⟩
    · by_contra hlt
      push Not at hlt
      have hx := hnonneg lam hlam.le
      have hdiff : gFun X P s lam - gFun X P t lam = 1 / 2 * lam ^ 2 * (s - t) := by
        simp only [gFun_def]; ring
      have : 0 < 1 / 2 * lam ^ 2 * (s - t) := by positivity
      linarith
    · have hx0 := hp.2.1 x hx
      have hdiff : gFun X P t x - gFun X P s x = 1 / 2 * x ^ 2 * (t - s) := by
        simp only [gFun_def]; ring
      have : 0 ≤ 1 / 2 * x ^ 2 * (t - s) := by positivity
      linarith
  · intro hnosol t ht x hx
    have h_no_neg : ∀ u > variance X P, ∀ y > 0, 0 ≤ gFun X P u y := by
      intro u hu y hy
      by_contra hlt
      push Not at hlt
      obtain ⟨lc, hlc_pos, hlc_crit, hsc_gt⟩ :=
        exists_pos_critLambda_gt_of_neg_pos hexp ho hu ⟨y, hy, hlt⟩
      rw [mem_critLambdaSet_iff] at hlc_crit
      set sc : ℝ := deriv (centeredCGF X P) lc / lc
      have hg_lc : gFun X P sc lc = 0 := by
        rw [gFun_def]
        have heq : centeredCGF X P lc = 1 / 2 * lc ^ 2 * sc := by
          have := hlc_crit.2.1
          simp only [sc]
          field_simp [hlc_pos.ne']
          linarith
        linarith
      have hd_lc : deriv (gFun X P sc) lc = 0 := by
        rw [deriv_gFun hexp sc lc]
        simp only [sc]
        field_simp [hlc_pos.ne']
        ring
      exact hnosol ⟨lc, sc, hlc_pos, hu.trans hsc_gt, hg_lc, hd_lc⟩
    have h_strict : ∀ u > variance X P, ∀ y > 0, 0 < gFun X P u y := by
      intro u hu y hy
      refine lt_of_le_of_ne (h_no_neg u hu y hy) (Ne.symm fun hg0 ↦ ?_)
      have hloc : IsLocalMin (gFun X P u) y := by
        refine Filter.Eventually.mono (Ioo_mem_nhds hy (by linarith : y < y + 1)) fun w hw ↦ ?_
        rw [hg0]
        exact h_no_neg u hu w hw.1
      exact hnosol ⟨y, u, hy, hu, hg0, hloc.deriv_eq_zero⟩
    rcases eq_or_lt_of_le ht with rfl | ht_gt
    · rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp [gFun_zero]
      · have hseq (n : ℕ) : 0 ≤ gFun X P (variance X P + 1 / ((n : ℝ) + 1)) x :=
          (h_strict (variance X P + 1 / ((n : ℝ) + 1))
            (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) x hx_pos).le
        have htend : Tendsto (fun n : ℕ ↦ gFun X P (variance X P + 1 / ((n : ℝ) + 1)) x)
            atTop (𝓝 (gFun X P (variance X P) x)) := by
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [gFun_def] using
            (((tendsto_const_nhds.mul (tendsto_const_nhds.add h0))).sub tendsto_const_nhds)
        exact ge_of_tendsto htend (Eventually.of_forall hseq)
    · rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp [gFun_zero]
      · exact (h_strict t ht_gt x hx_pos).le

/-- Repaired Lemma A.1 on `ℝ_-^*`: reflection of `lemmaNumber_repaired_pos` via `X ↦ -X`. -/
theorem lemmaNumber_repaired_neg [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    (h2 : ∀ s > variance X P,
      ∃ z₁ z₂ : ℝ, ∀ lam < 0, iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂) :
    (∀ lam₁ s₁ lam₂ s₂, lam₁ < 0 → variance X P < s₁ →
        gFun X P s₁ lam₁ = 0 → deriv (gFun X P s₁) lam₁ = 0 →
        lam₂ < 0 → variance X P < s₂ →
        gFun X P s₂ lam₂ = 0 → deriv (gFun X P s₂) lam₂ = 0 →
        lam₁ = lam₂ ∧ s₁ = s₂) ∧
      (∀ lam s, lam < 0 → variance X P < s →
        gFun X P s lam = 0 → deriv (gFun X P s) lam = 0 →
        lam ∈ critLambdaSet X P ∧ s ∈ critProxySet X P ∧
          (∀ t ≥ variance X P, (∀ x ≤ 0, 0 ≤ gFun X P t x) ↔ s ≤ t)) ∧
      ((¬ ∃ lam s, lam < 0 ∧ variance X P < s ∧
          gFun X P s lam = 0 ∧ deriv (gFun X P s) lam = 0) →
        ∀ t ≥ variance X P, ∀ x ≤ 0, 0 ≤ gFun X P t x) := by
  have hexp' := (integrableExpSet_sub_mean_neg_iff P X).mpr hexp
  have ho' := (tendsto_centeredCGF_div_sq_neg_iff P X).mpr ho
  have hvar' : variance (fun ω ↦ -X ω) P = variance X P := variance_neg (X := X) (μ := P)
  have h2' : ∀ s > variance (fun ω ↦ -X ω) P,
      ∃ z₁ z₂ : ℝ, ∀ lam > 0,
        iteratedDeriv 2 (gFun (fun ω ↦ -X ω) P s) lam = 0 → lam = z₁ ∨ lam = z₂ := by
    intro s hs
    obtain ⟨w₁, w₂, hw⟩ := h2 s (hvar' ▸ hs)
    refine ⟨-w₁, -w₂, fun lam hlam heq ↦ ?_⟩
    rw [iteratedDeriv_two_gFun_neg] at heq
    rcases hw (-lam) (neg_lt_zero.mpr hlam) heq with h | h <;> [left; right] <;> linarith
  obtain ⟨huniq, hsol, hnosol⟩ := lemmaNumber_repaired_pos hexp' ho' h2'
  have hcgf_neg : centeredCGF (fun ω ↦ -X ω) P = fun t ↦ centeredCGF X P (-t) := by
    ext t; exact centeredCGF_neg P X t
  have hderiv_neg (t : ℝ) :
      deriv (centeredCGF (fun ω ↦ -X ω) P) t = -deriv (centeredCGF X P) (-t) := by
    rw [hcgf_neg, deriv_comp_neg]
  have hlam_iff (lam : ℝ) :
      -lam ∈ critLambdaSet (fun ω ↦ -X ω) P ↔ lam ∈ critLambdaSet X P := by
    simp only [mem_critLambdaSet_iff, hderiv_neg, centeredCGF_neg, neg_neg]
    constructor
    · rintro ⟨h0, heq, hmin⟩
      simp only [neg_mul, mul_neg, neg_neg] at heq
      refine ⟨fun h ↦ h0 (by simp [h]), heq, ?_⟩
      have hs : (-deriv (centeredCGF X P) lam / -lam) = deriv (centeredCGF X P) lam / lam := by
        simp [neg_div_neg_eq]
      rw [hs] at hmin
      have hmin' :=
        (isLocalMin_neg_iff (gFun_neg P X (deriv (centeredCGF X P) lam / lam))).mp hmin
      rwa [neg_neg] at hmin'
    · rintro ⟨h0, heq, hmin⟩
      refine ⟨neg_ne_zero.mpr h0, ?_, ?_⟩
      · simp only [neg_mul, mul_neg, neg_neg]
        exact heq
      · have hs : (-deriv (centeredCGF X P) lam / -lam) = deriv (centeredCGF X P) lam / lam := by
          simp [neg_div_neg_eq]
        rw [hs]
        exact (isLocalMin_neg_iff (gFun_neg P X _)).mpr (by simpa using hmin)
  refine ⟨?_, ?_, ?_⟩
  · intro lam₁ s₁ lam₂ s₂ h1 hs1 hg1 hd1 h2n hs2 hg2 hd2
    have ⟨hl, hs⟩ := huniq (-lam₁) s₁ (-lam₂) s₂ (neg_pos.mpr h1) (hvar'.symm ▸ hs1)
      (by simpa [gFun_neg] using hg1) (by simp [deriv_gFun_neg, hd1])
      (neg_pos.mpr h2n) (hvar'.symm ▸ hs2)
      (by simpa [gFun_neg] using hg2) (by simp [deriv_gFun_neg, hd2])
    exact ⟨by linarith, hs⟩
  · intro lam s hlam hs hg hd
    obtain ⟨hcrit', _, hiff⟩ := hsol (-lam) s (neg_pos.mpr hlam) (hvar'.symm ▸ hs)
      (by simpa [gFun_neg] using hg) (by simp [deriv_gFun_neg, hd])
    have hcrit := (hlam_iff lam).mp hcrit'
    have hs_eq : deriv (centeredCGF X P) lam / lam = s := by
      rw [deriv_gFun hexp s lam] at hd
      have heq : deriv (centeredCGF X P) lam = lam * s := by linarith
      rw [heq, mul_div_cancel_left₀ _ hlam.ne]
    refine ⟨hcrit, ⟨lam, hcrit, hs_eq⟩, fun t ht ↦ ?_⟩
    have h_eq : (∀ x ≤ 0, 0 ≤ gFun X P t x) ↔
        (∀ x ≥ 0, 0 ≤ gFun (fun ω ↦ -X ω) P t x) :=
      ⟨fun h x hx ↦ by simpa [gFun_neg] using h (-x) (neg_nonpos.mpr hx),
        fun h x hx ↦ by simpa [gFun_neg] using h (-x) (neg_nonneg.mpr hx)⟩
    rw [h_eq]
    exact hiff t (hvar'.symm ▸ ht)
  · intro hnosol' t ht x hx
    have hno' : ¬ ∃ lam s, 0 < lam ∧ variance (fun ω ↦ -X ω) P < s ∧
        gFun (fun ω ↦ -X ω) P s lam = 0 ∧ deriv (gFun (fun ω ↦ -X ω) P s) lam = 0 := by
      rintro ⟨lam, s, hlam, hs, hg, hd⟩
      refine hnosol' ⟨-lam, s, neg_lt_zero.mpr hlam, hvar' ▸ hs, ?_, ?_⟩
      · simpa [gFun_neg] using hg
      · rw [deriv_gFun_neg] at hd; exact neg_eq_zero.mp hd
    simpa [gFun_neg] using hnosol hno' t (hvar'.symm ▸ ht) (-x) (neg_nonneg.mpr hx)

end LemmaNumberSection

end Papers.arxiv_2510_06132
