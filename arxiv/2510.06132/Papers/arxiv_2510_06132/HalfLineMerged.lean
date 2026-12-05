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

public import Papers.arxiv_2510_06132.HalfLineAnalysis

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Repaired Lemma A.2 and Proposition 2.4 (`LemmaMerged`)

Formalization of Lemma A.2 (`LemmaNumber2`, absence of simultaneous zeros when `0 < σ^2 < Var[Y]`)
and Proposition 2.4 (`LemmaMerged`, unified threshold characterization on a half-line) from
Section 2 and Appendix A of `arXiv:2510.06132`.

## Main declarations

* `Papers.arxiv_2510_06132.lemmaNumber2_repaired_pos`,
  `Papers.arxiv_2510_06132.lemmaNumber2_repaired_neg`: repaired Lemma A.2 for
  `0 < σ^2 < Var[Y]`.
* `Papers.arxiv_2510_06132.lemmaMerged_repaired_pos`,
  `Papers.arxiv_2510_06132.lemmaMerged_repaired_neg`: repaired Proposition 2.4 (`LemmaMerged`).

## Source correspondence

* `arxive.tex` (Section 2, Proposition `LemmaMerged`;
  Appendix A, Lemma `LemmaNumber2`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set

namespace Papers.arxiv_2510_06132

section LemmaNumber2AndMerged

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}

/-- Auxiliary: if `0 < s < Var[X]` and `g_Y''(·; s)` has at most two zeros on `(0, ∞)`, then
there exists `cut > 0` such that `g_Y'(·; s) < 0` on `(0, cut]` and `g_Y'(·; s)` is strictly
increasing on `[cut, ∞)`. -/
private lemma exists_cut_of_lt_variance_atMostTwo_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs_pos : 0 < s) (hs : s < variance X P)
    (h2 : ∃ z₁ z₂ : ℝ, ∀ lam > 0, iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂) :
    ∃ cut > 0, (∀ t ∈ Ioc 0 cut, deriv (gFun X P s) t < 0) ∧
      StrictMonoOn (deriv (gFun X P s)) (Ici cut) := by
  have hc := contDiff_gFun hexp s
  have hc1 : ContDiff ℝ 1 (deriv (gFun X P s)) := (hc.of_le (by simp)).deriv'
  have hcont2 : Continuous (iteratedDeriv 2 (gFun X P s)) :=
    hc.continuous_iteratedDeriv 2 (by simp)
  have h2_0 : iteratedDeriv 2 (gFun X P s) 0 < 0 := by
    rw [iteratedDeriv_two_gFun_zero hexp s]
    linarith
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((asymptInf_tendsto_deriv_gFun_atTop hexp ho hs_pos).eventually (eventually_gt_atTop (0 : ℝ)))
  have hR_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hgR_pos : 0 < deriv (gFun X P s) (max R 1) := hR _ (le_max_left _ _)
  have hdiff : ∀ x ∈ Ioo 0 (max R 1),
      HasDerivAt (deriv (gFun X P s)) (iteratedDeriv 2 (gFun X P s) x) x := fun x _ ↦ by
    have heq : deriv (deriv (gFun X P s)) x = iteratedDeriv 2 (gFun X P s) x := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
    rw [← heq]
    exact ((hc1.differentiable (by simp)) x).hasDerivAt
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (deriv (gFun X P s))
    (iteratedDeriv 2 (gFun X P s)) hR_pos hc1.continuous.continuousOn hdiff
  rw [deriv_gFun_zero hexp s, sub_zero, sub_zero] at hc₁_eq
  have hc₁_pos : 0 < iteratedDeriv 2 (gFun X P s) c₁ := by
    rw [hc₁_eq]; exact div_pos hgR_pos hR_pos
  obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := intermediate_value_Icc hc₁_mem.1.le hcont2.continuousOn
    ⟨h2_0.le, hc₁_pos.le⟩
  have ha₀_pos : 0 < a₀ := by
    rcases eq_or_lt_of_le ha₀_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hno_upper_neg : ∀ m : ℝ, (∀ t > m, iteratedDeriv 2 (gFun X P s) t ≠ 0) →
      ∃ x > m, 0 < iteratedDeriv 2 (gFun X P s) x := by
    intro m _
    obtain ⟨R', hR'⟩ := eventually_atTop.mp
      ((asymptInf_tendsto_deriv_gFun_atTop hexp ho hs_pos).eventually
        (eventually_gt_atTop (deriv (gFun X P s) (max m 0 + 1))))
    set a := max m 0 + 1
    set b := max R' (a + 1)
    have hab : a < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hdiff' : ∀ x ∈ Ioo a b,
        HasDerivAt (deriv (gFun X P s)) (iteratedDeriv 2 (gFun X P s) x) x := fun x _ ↦ by
      have heq : deriv (deriv (gFun X P s)) x = iteratedDeriv 2 (gFun X P s) x := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [← heq]
      exact ((hc1.differentiable (by simp)) x).hasDerivAt
    obtain ⟨x, hx_mem, hx_eq⟩ := exists_hasDerivAt_eq_slope (deriv (gFun X P s))
      (iteratedDeriv 2 (gFun X P s)) hab hc1.continuous.continuousOn hdiff'
    refine ⟨x, lt_of_le_of_lt (le_max_left m 0) (by linarith [hx_mem.1]), ?_⟩
    rw [hx_eq]
    exact div_pos (sub_pos.mpr (hR' b (le_max_left _ _))) (sub_pos.mpr hab)
  have hneg_before : ∀ m₁ m₂ : ℝ, 0 < m₁ → m₁ < m₂ →
      (∀ t ∈ Ioo 0 m₁, iteratedDeriv 2 (gFun X P s) t ≠ 0) →
      ∀ t ∈ Ico 0 m₁, iteratedDeriv 2 (gFun X P s) t < 0 := by
    intro m₁ _ _ _ hno t ht
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · exact hno t ⟨ht_pos, ht.2⟩ heq.symm
    · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc ht.1 hcont2.continuousOn
        ⟨h2_0.le, hgt.le⟩
      have hw_pos : 0 < w := by
        rcases eq_or_lt_of_le hw_mem.1 with rfl | hlt
        · linarith
        · exact hlt
      have hw_lt : w < m₁ := hw_mem.2.trans_lt ht.2
      exact hno w ⟨hw_pos, hw_lt⟩ hw_eq
  have hpos_after : ∀ m : ℝ, (∀ t > m, iteratedDeriv 2 (gFun X P s) t ≠ 0) →
      ∀ t > m, 0 < iteratedDeriv 2 (gFun X P s) t := by
    intro m hno t ht
    obtain ⟨x, hx, hx_pos⟩ := hno_upper_neg m hno
    by_contra hle
    push Not at hle
    have hlt : iteratedDeriv 2 (gFun X P s) t < 0 := lt_of_le_of_ne hle (hno t ht)
    rcases le_total t x with htx | hxt
    · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc htx hcont2.continuousOn
        ⟨hlt.le, hx_pos.le⟩
      exact hno w (ht.trans_le hw_mem.1) hw_eq
    · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' hxt hcont2.continuousOn
        ⟨hlt.le, hx_pos.le⟩
      exact hno w (hx.trans_le hw_mem.1) hw_eq
  by_cases hother : ∃ b > 0, b ≠ a₀ ∧ iteratedDeriv 2 (gFun X P s) b = 0
  · obtain ⟨b, hb_pos, hba, hb_eq⟩ := hother
    obtain ⟨z₁, z₂, hz⟩ := h2
    set m₁ : ℝ := min a₀ b
    set m₂ : ℝ := max a₀ b
    have hm₁_pos : 0 < m₁ := lt_min ha₀_pos hb_pos
    have hm₁₂ : m₁ < m₂ := min_lt_max.mpr hba.symm
    have hm₁_eq : iteratedDeriv 2 (gFun X P s) m₁ = 0 := by
      rcases min_cases a₀ b with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [m₁, h, ha₀_eq, hb_eq]
    have hm₂_eq : iteratedDeriv 2 (gFun X P s) m₂ = 0 := by
      rcases max_cases a₀ b with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [m₂, h, ha₀_eq, hb_eq]
    have honly : ∀ t > 0, iteratedDeriv 2 (gFun X P s) t = 0 → t = m₁ ∨ t = m₂ := by
      have hm₁_in := hz m₁ hm₁_pos hm₁_eq
      have hm₂_in := hz m₂ (hm₁_pos.trans hm₁₂) hm₂_eq
      intro t ht hteq
      have ht_in := hz t ht hteq
      rcases hm₁_in with h1 | h1 <;> rcases hm₂_in with h2' | h2'
      · exact absurd (h1.trans h2'.symm) hm₁₂.ne
      · subst h1; subst h2'; exact ht_in
      · subst h1; subst h2'; exact ht_in.symm
      · exact absurd (h1.trans h2'.symm) hm₁₂.ne
    have hneg1 : ∀ t ∈ Ico 0 m₁, iteratedDeriv 2 (gFun X P s) t < 0 :=
      hneg_before m₁ m₂ hm₁_pos hm₁₂ fun t ht hteq ↦ by
        rcases honly t ht.1 hteq with rfl | rfl <;> linarith [ht.2, hm₁₂]
    have hpos_m₂ : ∀ t > m₂, 0 < iteratedDeriv 2 (gFun X P s) t :=
      hpos_after m₂ fun t ht hteq ↦ by
        rcases honly t (hm₁_pos.trans (hm₁₂.trans ht)) hteq with rfl | rfl <;> linarith [ht, hm₁₂]
    have hd_strict2 : StrictMonoOn (deriv (gFun X P s)) (Ici m₂) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici m₂) hc1.continuous.continuousOn
      intro t ht
      have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [heq]
      exact hpos_m₂ t (by simpa [interior_Ici] using ht)
    have hmid_ne : ∀ t ∈ Ioo m₁ m₂, iteratedDeriv 2 (gFun X P s) t ≠ 0 := by
      intro t ht hteq
      rcases honly t (hm₁_pos.trans ht.1) hteq with rfl | rfl <;> linarith [ht.1, ht.2]
    set mid : ℝ := (m₁ + m₂) / 2
    have hmid_mem : mid ∈ Ioo m₁ m₂ := by
      dsimp only [mid]
      exact ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (hmid_ne mid hmid_mem) with hmid_neg | hmid_pos
    · have hmid_all_neg : ∀ t ∈ Ioo m₁ m₂, iteratedDeriv 2 (gFun X P s) t < 0 := by
        intro t ht
        by_contra hge
        push Not at hge
        have hgt : 0 < iteratedDeriv 2 (gFun X P s) t := lt_of_le_of_ne hge (hmid_ne t ht).symm
        rcases le_total t mid with htm | hmt
        · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' htm hcont2.continuousOn
            ⟨hmid_neg.le, hgt.le⟩
          exact hmid_ne w ⟨ht.1.trans_le hw_mem.1, hw_mem.2.trans_lt hmid_mem.2⟩ hw_eq
        · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hmt hcont2.continuousOn
            ⟨hmid_neg.le, hgt.le⟩
          exact hmid_ne w ⟨hmid_mem.1.trans_le hw_mem.1, hw_mem.2.trans_lt ht.2⟩ hw_eq
      have hd_anti1 : StrictAntiOn (deriv (gFun X P s)) (Icc 0 m₁) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 m₁) hc1.continuous.continuousOn
        intro t ht
        have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
          rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
        rw [heq]
        have ht_mem : t ∈ Ioo 0 m₁ := by simpa [interior_Icc] using ht
        exact hneg1 t ⟨ht_mem.1.le, ht_mem.2⟩
      have hd_anti2 : StrictAntiOn (deriv (gFun X P s)) (Icc m₁ m₂) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc m₁ m₂) hc1.continuous.continuousOn
        intro t ht
        have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
          rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
        rw [heq]
        exact hmid_all_neg t (by simpa [interior_Icc] using ht)
      refine ⟨m₂, hm₁_pos.trans hm₁₂, fun t ht ↦ ?_, hd_strict2⟩
      rcases le_total t m₁ with ht1 | h1t
      · have hlt := hd_anti1 ⟨le_rfl, hm₁_pos.le⟩ ⟨ht.1.le, ht1⟩ ht.1
        simpa [deriv_gFun_zero hexp s] using hlt
      · have h0m₁ := hd_anti1 ⟨le_rfl, hm₁_pos.le⟩ ⟨hm₁_pos.le, le_rfl⟩ hm₁_pos
        rw [deriv_gFun_zero hexp s] at h0m₁
        rcases eq_or_lt_of_le h1t with rfl | h1t_lt
        · exact h0m₁
        · have hm₁t := hd_anti2 ⟨le_rfl, hm₁₂.le⟩ ⟨h1t, ht.2⟩ h1t_lt
          linarith
    · have hmid_all_pos : ∀ t ∈ Ioo m₁ m₂, 0 < iteratedDeriv 2 (gFun X P s) t := by
        intro t ht
        by_contra hle
        push Not at hle
        have hlt : iteratedDeriv 2 (gFun X P s) t < 0 := lt_of_le_of_ne hle (hmid_ne t ht)
        rcases le_total t mid with htm | hmt
        · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc htm hcont2.continuousOn
            ⟨hlt.le, hmid_pos.le⟩
          exact hmid_ne w ⟨ht.1.trans_le hw_mem.1, hw_mem.2.trans_lt hmid_mem.2⟩ hw_eq
        · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' hmt hcont2.continuousOn
            ⟨hlt.le, hmid_pos.le⟩
          exact hmid_ne w ⟨hmid_mem.1.trans_le hw_mem.1, hw_mem.2.trans_lt ht.2⟩ hw_eq
      have hd_anti1 : StrictAntiOn (deriv (gFun X P s)) (Icc 0 m₁) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 m₁) hc1.continuous.continuousOn
        intro t ht
        have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
          rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
        rw [heq]
        have ht_mem : t ∈ Ioo 0 m₁ := by simpa [interior_Icc] using ht
        exact hneg1 t ⟨ht_mem.1.le, ht_mem.2⟩
      have hd_strict12 : StrictMonoOn (deriv (gFun X P s)) (Icc m₁ m₂) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc m₁ m₂) hc1.continuous.continuousOn
        intro t ht
        have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
          rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
        rw [heq]
        exact hmid_all_pos t (by simpa [interior_Icc] using ht)
      refine ⟨m₁, hm₁_pos, fun t ht ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · have hlt := hd_anti1 ⟨le_rfl, hm₁_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
        simpa [deriv_gFun_zero hexp s] using hlt
      · rcases le_total y m₂ with hy2 | h2y
        · exact hd_strict12 ⟨hx, hxy.le.trans hy2⟩ ⟨hx.trans hxy.le, hy2⟩ hxy
        · rcases le_total m₂ x with h2x | hx2
          · exact hd_strict2 h2x h2y hxy
          · rcases eq_or_lt_of_le hx2 with rfl | hx_lt
            · exact hd_strict2 (le_rfl : m₂ ∈ Ici m₂) h2y hxy
            · have hxm₂ := hd_strict12 ⟨hx, hx2⟩ ⟨hm₁₂.le, le_rfl⟩ hx_lt
              rcases eq_or_lt_of_le h2y with rfl | hm₂y
              · exact hxm₂
              · exact hxm₂.trans (hd_strict2 (le_rfl : m₂ ∈ Ici m₂) h2y hm₂y)
  · push Not at hother
    have hneg1 : ∀ t ∈ Ico 0 a₀, iteratedDeriv 2 (gFun X P s) t < 0 :=
      hneg_before a₀ (a₀ + 1) ha₀_pos (by linarith) fun t ht heq ↦
        (hother t ht.1 (by linarith [ht.2]) heq)
    have hpos_a₀ : ∀ t > a₀, 0 < iteratedDeriv 2 (gFun X P s) t :=
      hpos_after a₀ fun t ht heq ↦ hother t (ha₀_pos.trans ht) ht.ne' heq
    have hd_anti1 : StrictAntiOn (deriv (gFun X P s)) (Icc 0 a₀) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 a₀) hc1.continuous.continuousOn
      intro t ht
      have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [heq]
      have ht_mem : t ∈ Ioo 0 a₀ := by simpa [interior_Icc] using ht
      exact hneg1 t ⟨ht_mem.1.le, ht_mem.2⟩
    have hd_strict2 : StrictMonoOn (deriv (gFun X P s)) (Ici a₀) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici a₀) hc1.continuous.continuousOn
      intro t ht
      have heq : deriv (deriv (gFun X P s)) t = iteratedDeriv 2 (gFun X P s) t := by
        rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
      rw [heq]
      exact hpos_a₀ t (by simpa [interior_Ici] using ht)
    refine ⟨a₀, ha₀_pos, fun t ht ↦ ?_, hd_strict2⟩
    have hlt := hd_anti1 ⟨le_rfl, ha₀_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
    simpa [deriv_gFun_zero hexp s] using hlt

/-- Repaired Lemma A.2 on `ℝ_+^*`: for `0 < s < Var[X]`, if `g_Y''(·; s)` has at most two
positive zeros, then there is no simultaneous solution `g_Y(λ; s) = 0 = g_Y'(λ; s)` with
`λ > 0`. -/
theorem lemmaNumber2_repaired_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs_pos : 0 < s) (hs : s < variance X P)
    (h2 : ∃ z₁ z₂ : ℝ, ∀ lam > 0, iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂) :
    ¬ ∃ lam > 0, gFun X P s lam = 0 ∧ deriv (gFun X P s) lam = 0 := by
  rintro ⟨lam, hlam, hg_eq, hd_eq⟩
  obtain ⟨cut, _, hd_neg, hd_strict⟩ :=
    exists_cut_of_lt_variance_atMostTwo_pos hexp ho hs_pos hs h2
  have hcut_lt_lam : cut < lam := by
    by_contra hle
    exact (hd_neg lam ⟨hlam, not_lt.mp hle⟩).ne hd_eq
  have hd_neg_before : ∀ t ∈ Ioo 0 lam, deriv (gFun X P s) t < 0 := by
    intro t ht
    rcases le_total t cut with htc | hct
    · exact hd_neg t ⟨ht.1, htc⟩
    · exact hd_eq ▸ hd_strict hct hcut_lt_lam.le ht.2
  have hc := contDiff_gFun hexp s
  have hg_anti : StrictAntiOn (gFun X P s) (Icc 0 lam) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 lam) hc.continuous.continuousOn
    intro t ht
    exact hd_neg_before t (by simpa [interior_Icc] using ht)
  have hlt := hg_anti ⟨le_rfl, hlam.le⟩ ⟨hlam.le, le_rfl⟩ hlam
  rw [gFun_zero, hg_eq] at hlt
  exact lt_irrefl 0 hlt

/-- Repaired Lemma A.2 on `ℝ_-^*`: reflection of `lemmaNumber2_repaired_pos` via `X ↦ -X`. -/
theorem lemmaNumber2_repaired_neg [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    {s : ℝ} (hs_pos : 0 < s) (hs : s < variance X P)
    (h2 : ∃ z₁ z₂ : ℝ, ∀ lam < 0, iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂) :
    ¬ ∃ lam < 0, gFun X P s lam = 0 ∧ deriv (gFun X P s) lam = 0 := by
  have hexp' := (integrableExpSet_sub_mean_neg_iff P X).mpr hexp
  have ho' := (tendsto_centeredCGF_div_sq_neg_iff P X).mpr ho
  have hvar' : variance (fun ω ↦ -X ω) P = variance X P := variance_neg (X := X) (μ := P)
  have h2' : ∃ z₁ z₂ : ℝ, ∀ lam > 0,
      iteratedDeriv 2 (gFun (fun ω ↦ -X ω) P s) lam = 0 → lam = z₁ ∨ lam = z₂ := by
    obtain ⟨w₁, w₂, hw⟩ := h2
    refine ⟨-w₁, -w₂, fun lam hlam heq ↦ ?_⟩
    rw [iteratedDeriv_two_gFun_neg] at heq
    rcases hw (-lam) (neg_lt_zero.mpr hlam) heq with h | h <;> [left; right] <;> linarith
  rintro ⟨lam, hlam, hg, hd⟩
  refine lemmaNumber2_repaired_pos hexp' ho' hs_pos (hvar'.symm ▸ hs) h2' ⟨-lam, neg_pos.mpr hlam,
    by simpa [gFun_neg] using hg, by simp [deriv_gFun_neg, hd]⟩

/-- Auxiliary: when `0 < Var[X]` and `g_Y''(·; u)` has at most two positive zeros for every `u > 0`,
there is no simultaneous solution `g_Y(λ; Var[X]) = 0 = g_Y'(λ; Var[X])` with `λ > 0`. -/
private lemma no_crit_at_variance_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    (hvar_pos : 0 < variance X P)
    (h2 : ∀ s > 0, ∃ z₁ z₂ : ℝ, ∀ lam > 0,
      iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂) :
    ¬ ∃ lam > 0, gFun X P (variance X P) lam = 0 ∧ deriv (gFun X P (variance X P)) lam = 0 := by
  rintro ⟨lc, hlc, hgc, hdc⟩
  set s := variance X P
  set g := gFun X P s
  have hc := contDiff_gFun hexp s
  have hc1 : ContDiff ℝ 1 (deriv g) := (hc.of_le (by simp)).deriv'
  have hc2 : Continuous (iteratedDeriv 2 g) := hc.continuous_iteratedDeriv 2 (by simp)
  have hd1_eq (t : ℝ) : deriv (deriv g) t = iteratedDeriv 2 g t := by
    rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one]
  have hd0 : deriv g 0 = 0 := deriv_gFun_zero hexp s
  obtain ⟨m, hm_mem, hdm⟩ := exists_deriv_eq_zero hlc hc.continuous.continuousOn
    (by simp [g, gFun_zero, hgc])
  obtain ⟨b₁, hb₁_mem, h2b₁⟩ := exists_deriv_eq_zero hm_mem.1 hc1.continuous.continuousOn
    (hd0.trans hdm.symm)
  obtain ⟨b₂, hb₂_mem, h2b₂⟩ := exists_deriv_eq_zero (sub_pos.mp (sub_pos.mpr hm_mem.2))
    hc1.continuous.continuousOn (hdm.trans hdc.symm)
  rw [hd1_eq] at h2b₁ h2b₂
  have hb₁₂ : b₁ < b₂ := hb₁_mem.2.trans hb₂_mem.1
  obtain ⟨z₁, z₂, hz⟩ := h2 s hvar_pos
  have honly : ∀ t > 0, iteratedDeriv 2 g t = 0 → t = b₁ ∨ t = b₂ := fun t ht hteq ↦ by
    rcases hz b₁ hb₁_mem.1 h2b₁ with h1 | h1 <;>
      rcases hz b₂ (hb₁_mem.1.trans hb₁₂) h2b₂ with h2' | h2'
    · exact absurd (h1.trans h2'.symm) hb₁₂.ne
    · subst h1; subst h2'; exact hz t ht hteq
    · subst h1; subst h2'; exact (hz t ht hteq).symm
    · exact absurd (h1.trans h2'.symm) hb₁₂.ne
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((asymptInf_tendsto_deriv_gFun_atTop hexp ho hvar_pos).eventually (eventually_gt_atTop (0 : ℝ)))
  set B := max R (lc + 1)
  have hlc_B : lc < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨c₃, hc₃_mem, hc₃_eq⟩ := exists_hasDerivAt_eq_slope (deriv g) (iteratedDeriv 2 g) hlc_B
    hc1.continuous.continuousOn fun x _ ↦ hd1_eq x ▸ ((hc1.differentiable (by simp)) x).hasDerivAt
  have hc₃_pos : 0 < iteratedDeriv 2 g c₃ := by
    rw [hc₃_eq, hdc, sub_zero]
    exact div_pos (hR B (le_max_left _ _)) (sub_pos.mpr hlc_B)
  have hb₂_lt_c₃ : b₂ < c₃ := hb₂_mem.2.trans hc₃_mem.1
  have hpos_after : ∀ t > b₂, 0 < iteratedDeriv 2 g t := fun t ht ↦ by
    by_contra hle; push Not at hle
    have hlt : iteratedDeriv 2 g t < 0 := lt_of_le_of_ne hle fun heq ↦ by
      rcases honly t ((hb₁_mem.1.trans hb₁₂).trans ht) heq with rfl | rfl <;> linarith
    rcases le_total t c₃ with htc | hct
    · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc htc hc2.continuousOn ⟨hlt.le, hc₃_pos.le⟩
      rcases honly w ((hb₁_mem.1.trans hb₁₂).trans (ht.trans_le hw_mem.1)) hw_eq with rfl | rfl <;>
        linarith [hw_mem.1]
    · obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' hct hc2.continuousOn ⟨hlt.le, hc₃_pos.le⟩
      rcases honly w ((hb₁_mem.1.trans hb₁₂).trans (hb₂_lt_c₃.trans_le hw_mem.1)) hw_eq with
        rfl | rfl <;> linarith [hw_mem.1]
  have hd_mono3 : StrictMonoOn (deriv g) (Ici b₂) :=
    strictMonoOn_of_deriv_pos (convex_Ici b₂) hc1.continuous.continuousOn fun t ht ↦
      hd1_eq t ▸ hpos_after t (interior_Ici.subset ht)
  have hdb₂_neg : deriv g b₂ < 0 := hdc ▸ hd_mono3 le_rfl hb₂_mem.2.le hb₂_mem.2
  set c₂ : ℝ := (b₁ + b₂) / 2
  have hc₂_mem : c₂ ∈ Ioo b₁ b₂ := ⟨by dsimp [c₂]; linarith, by dsimp [c₂]; linarith⟩
  have hmid_ne : ∀ t ∈ Ioo b₁ b₂, iteratedDeriv 2 g t ≠ 0 := fun t ht hteq ↦ by
    rcases honly t (hb₁_mem.1.trans ht.1) hteq with rfl | rfl <;> linarith [ht.1, ht.2]
  have hc₂_neg : iteratedDeriv 2 g c₂ < 0 := by
    rcases lt_or_gt_of_ne (hmid_ne c₂ hc₂_mem) with hneg | hpos
    · exact hneg
    · have hall_pos : ∀ t ∈ Ioo b₁ b₂, 0 < iteratedDeriv 2 g t := fun t ht ↦ by
        by_contra hle; push Not at hle
        have hlt := lt_of_le_of_ne hle (hmid_ne t ht)
        rcases le_total t c₂ with htc | hct
        · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc htc hc2.continuousOn ⟨hlt.le, hpos.le⟩
          exact hmid_ne w ⟨ht.1.trans_le hw.1, hw.2.trans_lt hc₂_mem.2⟩ hwe
        · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hct hc2.continuousOn ⟨hlt.le, hpos.le⟩
          exact hmid_ne w ⟨hc₂_mem.1.trans_le hw.1, hw.2.trans_lt ht.2⟩ hwe
      have hd_mono2 : StrictMonoOn (deriv g) (Icc b₁ b₂) :=
        strictMonoOn_of_deriv_pos (convex_Icc b₁ b₂) hc1.continuous.continuousOn fun t ht ↦
          hd1_eq t ▸ hall_pos t (interior_Icc.subset ht)
      linarith [hd_mono2 ⟨hb₁_mem.2.le, hb₂_mem.1.le⟩ ⟨hb₁₂.le, le_rfl⟩ hb₂_mem.1]
  have hall_neg2 : ∀ t ∈ Ioo b₁ b₂, iteratedDeriv 2 g t < 0 := fun t ht ↦ by
    by_contra hge; push Not at hge
    have hgt := lt_of_le_of_ne hge (hmid_ne t ht).symm
    rcases le_total t c₂ with htc | hct
    · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' htc hc2.continuousOn ⟨hc₂_neg.le, hgt.le⟩
      exact hmid_ne w ⟨ht.1.trans_le hw.1, hw.2.trans_lt hc₂_mem.2⟩ hwe
    · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hct hc2.continuousOn ⟨hc₂_neg.le, hgt.le⟩
      exact hmid_ne w ⟨hc₂_mem.1.trans_le hw.1, hw.2.trans_lt ht.2⟩ hwe
  set c₁ : ℝ := b₁ / 2
  have hc₁_mem : c₁ ∈ Ioo 0 b₁ := ⟨by dsimp [c₁]; linarith [hb₁_mem.1],
    by dsimp [c₁]; linarith [hb₁_mem.1]⟩
  have hlo_ne : ∀ t ∈ Ioo 0 b₁, iteratedDeriv 2 g t ≠ 0 := fun t ht hteq ↦ by
    rcases honly t ht.1 hteq with rfl | rfl <;> linarith [ht.2, hb₁₂]
  have hc₁_pos : 0 < iteratedDeriv 2 g c₁ := by
    rcases lt_or_gt_of_ne (hlo_ne c₁ hc₁_mem) with hneg | hpos
    · have hall_neg1 : ∀ t ∈ Ioo 0 b₁, iteratedDeriv 2 g t < 0 := fun t ht ↦ by
        by_contra hge; push Not at hge
        have hgt := lt_of_le_of_ne hge (hlo_ne t ht).symm
        rcases le_total t c₁ with htc | hct
        · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' htc hc2.continuousOn ⟨hneg.le, hgt.le⟩
          exact hlo_ne w ⟨ht.1.trans_le hw.1, hw.2.trans_lt hc₁_mem.2⟩ hwe
        · obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hct hc2.continuousOn ⟨hneg.le, hgt.le⟩
          exact hlo_ne w ⟨hc₁_mem.1.trans_le hw.1, hw.2.trans_lt ht.2⟩ hwe
      have hd_anti1 : StrictAntiOn (deriv g) (Icc 0 b₁) :=
        strictAntiOn_of_deriv_neg (convex_Icc 0 b₁) hc1.continuous.continuousOn fun t ht ↦
          hd1_eq t ▸ hall_neg1 t (interior_Icc.subset ht)
      have hd_anti2 : StrictAntiOn (deriv g) (Icc b₁ b₂) :=
        strictAntiOn_of_deriv_neg (convex_Icc b₁ b₂) hc1.continuous.continuousOn fun t ht ↦
          hd1_eq t ▸ hall_neg2 t (interior_Icc.subset ht)
      have hdb₁ := hd_anti1 ⟨le_rfl, hb₁_mem.1.le⟩ ⟨hb₁_mem.1.le, le_rfl⟩ hb₁_mem.1
      have hdm_lt := hd_anti2 ⟨le_rfl, hb₁₂.le⟩ ⟨hb₁_mem.2.le, hb₂_mem.1.le⟩ hb₁_mem.2
      linarith
    · exact hpos
  set δ : ℝ := min (s / 2) (min (iteratedDeriv 2 g c₁ / 2) (iteratedDeriv 2 g c₃ / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set u : ℝ := s - δ
  have hδ_le_s : δ ≤ s / 2 := min_le_left _ _
  have hδ_le_c1 : δ ≤ iteratedDeriv 2 g c₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_c3 : δ ≤ iteratedDeriv 2 g c₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hshift (t : ℝ) : iteratedDeriv 2 (gFun X P u) t = iteratedDeriv 2 g t - δ := by
    dsimp [g, u]; rw [iteratedDeriv_two_gFun hexp, iteratedDeriv_two_gFun hexp]; ring
  have hcu2 : Continuous (iteratedDeriv 2 (gFun X P u)) :=
    (contDiff_gFun hexp u).continuous_iteratedDeriv 2 (by simp)
  have hf0 : iteratedDeriv 2 (gFun X P u) 0 < 0 := by
    rw [hshift, show g = gFun X P s from rfl, iteratedDeriv_two_gFun_zero hexp, sub_self]; linarith
  have hf1 : 0 < iteratedDeriv 2 (gFun X P u) c₁ := by rw [hshift]; linarith
  have hf2 : iteratedDeriv 2 (gFun X P u) c₂ < 0 := by rw [hshift]; linarith
  have hf3 : 0 < iteratedDeriv 2 (gFun X P u) c₃ := by rw [hshift]; linarith
  have hc₁₂ : c₁ < c₂ := hc₁_mem.2.trans hc₂_mem.1
  have hc₂₃ : c₂ < c₃ := hc₂_mem.2.trans hb₂_lt_c₃
  obtain ⟨w₁, hw₁_mem, hw₁_eq⟩ := intermediate_value_Icc hc₁_mem.1.le hcu2.continuousOn
    ⟨hf0.le, hf1.le⟩
  obtain ⟨w₂, hw₂_mem, hw₂_eq⟩ := intermediate_value_Icc' hc₁₂.le hcu2.continuousOn
    ⟨hf2.le, hf1.le⟩
  obtain ⟨w₃, hw₃_mem, hw₃_eq⟩ := intermediate_value_Icc hc₂₃.le hcu2.continuousOn
    ⟨hf2.le, hf3.le⟩
  have hw₁_pos : 0 < w₁ := lt_of_le_of_ne hw₁_mem.1 fun h ↦ hf0.ne (h ▸ hw₁_eq)
  have hw₁₂ : w₁ < w₂ := (lt_of_le_of_ne hw₁_mem.2 fun h ↦ hf1.ne' (h ▸ hw₁_eq)).trans
    (lt_of_le_of_ne hw₂_mem.1 fun h ↦ hf1.ne' (h.symm ▸ hw₂_eq))
  have hw₂₃ : w₂ < w₃ := (lt_of_le_of_ne hw₂_mem.2 fun h ↦ hf2.ne (h ▸ hw₂_eq)).trans
    (lt_of_le_of_ne hw₃_mem.1 fun h ↦ hf2.ne (h.symm ▸ hw₃_eq))
  obtain ⟨y₁, y₂, hy⟩ := h2 u hu_pos
  rcases hy w₁ hw₁_pos hw₁_eq with h1 | h1 <;>
    rcases hy w₂ (hw₁_pos.trans hw₁₂) hw₂_eq with h2' | h2' <;>
    rcases hy w₃ ((hw₁_pos.trans hw₁₂).trans hw₂₃) hw₃_eq with h3 | h3 <;>
    linarith

/-- Repaired Proposition 2.6 (`LemmaMerged`) on `ℝ_+^*`: assuming `g_Y''(·; s)` has at most two
positive zeros for every `s > 0`, the equations `g_Y(λ; s) = 0 = g_Y'(λ; s)` have no solution on
`ℝ_+^* × (0, Var[X]]`, have at most one solution on `ℝ_+^* × ℝ_+^*` (always satisfying
`Var[X] < s`), and uniquely determine the nonnegativity threshold on `ℝ_+` across `t ≥ Var[X]`. -/
theorem lemmaMerged_repaired_pos [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    (h2 : ∀ s > 0,
      ∃ z₁ z₂ : ℝ, ∀ lam > 0, iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂) :
    (∀ lam s, 0 < lam → 0 < s → s ≤ variance X P →
        ¬ (gFun X P s lam = 0 ∧ deriv (gFun X P s) lam = 0)) ∧
      (∀ lam₁ s₁ lam₂ s₂, 0 < lam₁ → 0 < s₁ →
          gFun X P s₁ lam₁ = 0 → deriv (gFun X P s₁) lam₁ = 0 →
          0 < lam₂ → 0 < s₂ →
          gFun X P s₂ lam₂ = 0 → deriv (gFun X P s₂) lam₂ = 0 →
          lam₁ = lam₂ ∧ s₁ = s₂ ∧ variance X P < s₁) ∧
      (∀ lam s, 0 < lam → 0 < s →
          gFun X P s lam = 0 → deriv (gFun X P s) lam = 0 →
          ∀ t ≥ variance X P, (∀ x ≥ 0, 0 ≤ gFun X P t x) ↔ s ≤ t) ∧
      ((¬ ∃ lam s, 0 < lam ∧ 0 < s ∧
          gFun X P s lam = 0 ∧ deriv (gFun X P s) lam = 0) →
        ∀ t ≥ variance X P, ∀ x ≥ 0, 0 ≤ gFun X P t x) := by
  have h2_gt : ∀ s > variance X P,
      ∃ z₁ z₂ : ℝ, ∀ lam > 0, iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂ :=
    fun s hs ↦ h2 s (lt_of_le_of_lt (variance_nonneg X P) hs)
  obtain ⟨huniq, hsol, hnosol⟩ := lemmaNumber_repaired_pos hexp ho h2_gt
  have hno_le : ∀ lam s, 0 < lam → 0 < s → s ≤ variance X P →
      ¬ (gFun X P s lam = 0 ∧ deriv (gFun X P s) lam = 0) := by
    intro lam s hlam hs_pos hs_le ⟨hg, hd⟩
    rcases lt_or_eq_of_le hs_le with hs_lt | rfl
    · exact lemmaNumber2_repaired_pos hexp ho hs_pos hs_lt (h2 s hs_pos) ⟨lam, hlam, hg, hd⟩
    · exact no_crit_at_variance_pos hexp ho hs_pos h2 ⟨lam, hlam, hg, hd⟩
  have hgt_var : ∀ lam s, 0 < lam → 0 < s →
      gFun X P s lam = 0 → deriv (gFun X P s) lam = 0 → variance X P < s :=
    fun lam s hlam hs hg hd ↦ not_le.mp fun hle ↦ hno_le lam s hlam hs hle ⟨hg, hd⟩
  refine ⟨hno_le, fun lam₁ s₁ lam₂ s₂ hl₁ hs₁ hg₁ hd₁ hl₂ hs₂ hg₂ hd₂ ↦ ?_,
    fun lam s hlam hs hg hd ↦ ?_, fun hno ↦ hnosol fun ⟨lam, s, hlam, hs, hg, hd⟩ ↦
      hno ⟨lam, s, hlam, lt_of_le_of_lt (variance_nonneg X P) hs, hg, hd⟩⟩
  · have hv₁ := hgt_var lam₁ s₁ hl₁ hs₁ hg₁ hd₁
    have hv₂ := hgt_var lam₂ s₂ hl₂ hs₂ hg₂ hd₂
    obtain ⟨he1, he2⟩ := huniq lam₁ s₁ lam₂ s₂ hl₁ hv₁ hg₁ hd₁ hl₂ hv₂ hg₂ hd₂
    exact ⟨he1, he2, hv₁⟩
  · exact (hsol lam s hlam (hgt_var lam s hlam hs hg hd) hg hd).2.2

/-- Repaired Proposition 2.6 (`LemmaMerged`) on `ℝ_-^*`. -/
theorem lemmaMerged_repaired_neg [IsProbabilityMeasure P]
    (hexp : integrableExpSet (fun ω ↦ X ω - P[X]) P = Set.univ)
    (ho : Tendsto (fun lam ↦ centeredCGF X P lam / lam ^ 2) (atBot ⊔ atTop) (𝓝 0))
    (h2 : ∀ s > 0,
      ∃ z₁ z₂ : ℝ, ∀ lam < 0, iteratedDeriv 2 (gFun X P s) lam = 0 → lam = z₁ ∨ lam = z₂) :
    (∀ lam s, lam < 0 → 0 < s → s ≤ variance X P →
        ¬ (gFun X P s lam = 0 ∧ deriv (gFun X P s) lam = 0)) ∧
      (∀ lam₁ s₁ lam₂ s₂, lam₁ < 0 → 0 < s₁ →
          gFun X P s₁ lam₁ = 0 → deriv (gFun X P s₁) lam₁ = 0 →
          lam₂ < 0 → 0 < s₂ →
          gFun X P s₂ lam₂ = 0 → deriv (gFun X P s₂) lam₂ = 0 →
          lam₁ = lam₂ ∧ s₁ = s₂ ∧ variance X P < s₁) ∧
      (∀ lam s, lam < 0 → 0 < s →
          gFun X P s lam = 0 → deriv (gFun X P s) lam = 0 →
          ∀ t ≥ variance X P, (∀ x ≤ 0, 0 ≤ gFun X P t x) ↔ s ≤ t) ∧
      ((¬ ∃ lam s, lam < 0 ∧ 0 < s ∧
          gFun X P s lam = 0 ∧ deriv (gFun X P s) lam = 0) →
        ∀ t ≥ variance X P, ∀ x ≤ 0, 0 ≤ gFun X P t x) := by
  have hexp' := (integrableExpSet_sub_mean_neg_iff P X).mpr hexp
  have ho' := (tendsto_centeredCGF_div_sq_neg_iff P X).mpr ho
  have hvar' : variance (fun ω ↦ -X ω) P = variance X P := variance_neg (X := X) (μ := P)
  have h2' : ∀ s > 0, ∃ z₁ z₂ : ℝ, ∀ lam > 0,
      iteratedDeriv 2 (gFun (fun ω ↦ -X ω) P s) lam = 0 → lam = z₁ ∨ lam = z₂ := fun s hs ↦ by
    obtain ⟨w₁, w₂, hw⟩ := h2 s hs
    refine ⟨-w₁, -w₂, fun lam hlam heq ↦ ?_⟩
    rw [iteratedDeriv_two_gFun_neg] at heq
    rcases hw (-lam) (neg_lt_zero.mpr hlam) heq with h | h <;> [left; right] <;> linarith
  obtain ⟨hno, huniq, hsol, hnosol⟩ := lemmaMerged_repaired_pos hexp' ho' h2'
  rw [hvar'] at hno huniq hsol hnosol
  have hg_neg_eq (s x : ℝ) : gFun (fun ω ↦ -X ω) P s (-x) = gFun X P s x := by
    rw [gFun_neg, neg_neg]
  have hd_neg_eq (s x : ℝ) : deriv (gFun (fun ω ↦ -X ω) P s) (-x) = -deriv (gFun X P s) x := by
    rw [deriv_gFun_neg, neg_neg]
  refine ⟨fun lam s hl hs hle ⟨hg, hd⟩ ↦ hno (-lam) s (neg_pos.mpr hl) hs hle
      ⟨by rw [hg_neg_eq, hg], by rw [hd_neg_eq, hd, neg_zero]⟩,
    fun lam₁ s₁ lam₂ s₂ hl₁ hs₁ hg₁ hd₁ hl₂ hs₂ hg₂ hd₂ ↦ ?_,
    fun lam s hl hs hg hd t ht ↦ ?_,
    fun hnone t ht x hx ↦ ?_⟩
  · obtain ⟨he1, he2, hv₁⟩ := huniq (-lam₁) s₁ (-lam₂) s₂ (neg_pos.mpr hl₁) hs₁
      (by rw [hg_neg_eq, hg₁]) (by rw [hd_neg_eq, hd₁, neg_zero])
      (neg_pos.mpr hl₂) hs₂ (by rw [hg_neg_eq, hg₂]) (by rw [hd_neg_eq, hd₂, neg_zero])
    exact ⟨neg_injective he1, he2, hv₁⟩
  · rw [← hsol (-lam) s (neg_pos.mpr hl) hs (by rw [hg_neg_eq, hg])
      (by rw [hd_neg_eq, hd, neg_zero]) t ht]
    exact ⟨fun h x hx ↦ by simpa [gFun_neg] using h (-x) (neg_nonpos.mpr hx),
      fun h x hx ↦ by simpa [gFun_neg] using h (-x) (neg_nonneg.mpr hx)⟩
  · have hx' := hnosol (fun ⟨lam, s, hl, hs, hg, hd⟩ ↦ hnone ⟨-lam, s, neg_lt_zero.mpr hl, hs,
      by rw [← gFun_neg]; exact hg,
      by have h1 := deriv_gFun_neg P X s lam; linarith⟩)
      t ht (-x) (neg_nonneg.mpr hx)
    simpa [gFun_neg] using hx'

end LemmaNumber2AndMerged

end Papers.arxiv_2510_06132
