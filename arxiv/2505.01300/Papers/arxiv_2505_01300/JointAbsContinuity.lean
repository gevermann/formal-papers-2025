module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.BoundedVariationDiff

/-!
# Joint Absolute Continuity on Closed Rectangles

This module defines multivariate joint absolute continuity `IsJointAbsContinuousOn` on closed
rectangles `Icc a b ⊆ Fin n → ℝ`, establishes rectangle measure additivity for interior-disjoint
sub-rectangles, algebraic closure properties, congruence, sub-rectangle restriction, and proves that
indefinite rectangle integrals of integrable functions are jointly absolutely continuous.

## Main declarations

* `Papers.arxiv_2505_01300.IsJointAbsContinuousOn`,
  `Papers.arxiv_2505_01300.isJointAbsContinuousOn_def`,
  `Papers.arxiv_2505_01300.isJointAbsContinuousOn_iff`.
* `Papers.arxiv_2505_01300.measure_iUnion_Icc_eq_sum`,
  `Papers.arxiv_2505_01300.measureReal_iUnion_Icc_eq_sum`.
* `Papers.arxiv_2505_01300.isJointAbsContinuousOn_of_not_lt`,
  `Papers.arxiv_2505_01300.IsJointAbsContinuousOn.congr`,
  `Papers.arxiv_2505_01300.IsJointAbsContinuousOn.mono_rect`,
  `Papers.arxiv_2505_01300.IsJointAbsContinuousOn.add`,
  `Papers.arxiv_2505_01300.IsJointAbsContinuousOn.neg`,
  `Papers.arxiv_2505_01300.IsJointAbsContinuousOn.sub`,
  `Papers.arxiv_2505_01300.IsJointAbsContinuousOn.smul`,
  `Papers.arxiv_2505_01300.isJointAbsContinuousOn_const`.
* `Papers.arxiv_2505_01300.isJointAbsContinuousOn_setIntegral_Icc`.

## Source correspondence

Formalized from `main.tex` (Section 1, Definition 1.5 at
lines 96–102; indefinite-integral absolute continuity used in Section 2.3 and Appendix A.2 at
lines 574–630 and 1040–1056).
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal Function

namespace Papers.arxiv_2505_01300

section AbsContinuousDef

variable {n : ℕ}

/-! ### Definition and basic closure properties of joint absolute continuity -/

/-- A function `f : (Fin n → ℝ) → ℝ` is jointly absolutely continuous on the closed rectangle
`Icc a b` if for every `ε > 0` there exists `δ > 0` such that whenever finitely many closed
sub-rectangles `Icc (c k) (d k) ⊆ Icc a b` with pairwise disjoint interiors satisfy
`∑ k, volume.real (Icc (c k) (d k)) < δ`, we have `∑ k, |jointIncrement f (c k) (d k)| < ε`. -/
def IsJointAbsContinuousOn (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (m : ℕ) (c d : Fin m → Fin n → ℝ),
      (∀ k, c k ≤ d k) →
      (∀ k, Icc (c k) (d k) ⊆ Icc a b) →
      Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k))) →
      ∑ k : Fin m, volume.real (Icc (c k) (d k)) < δ →
      ∑ k : Fin m, |jointIncrement f (c k) (d k)| < ε

theorem isJointAbsContinuousOn_def (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    IsJointAbsContinuousOn f a b ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (m : ℕ) (c d : Fin m → Fin n → ℝ),
          (∀ k, c k ≤ d k) →
          (∀ k, Icc (c k) (d k) ⊆ Icc a b) →
          Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k))) →
          ∑ k : Fin m, volume.real (Icc (c k) (d k)) < δ →
          ∑ k : Fin m, |jointIncrement f (c k) (d k)| < ε :=
  Iff.rfl

@[simp, grind =]
theorem isJointAbsContinuousOn_iff (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    IsJointAbsContinuousOn f a b ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (m : ℕ) (c d : Fin m → Fin n → ℝ),
          (∀ k, c k ≤ d k) →
          (∀ k, Icc (c k) (d k) ⊆ Icc a b) →
          Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k))) →
          ∑ k : Fin m, volume.real (Icc (c k) (d k)) < δ →
          ∑ k : Fin m, |jointIncrement f (c k) (d k)| < ε :=
  Iff.rfl

private lemma volume_Icc_lt_top (a b : Fin n → ℝ) : volume (Icc a b) < ⊤ := by
  rw [Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Volume of a finite union of closed rectangles with pairwise disjoint interiors equals the sum
of their volumes. -/
theorem measure_iUnion_Icc_eq_sum {m : ℕ} (c d : Fin m → Fin n → ℝ)
    (hdisj : Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k)))) :
    volume (⋃ k, Icc (c k) (d k)) = ∑ k, volume (Icc (c k) (d k)) := by
  have hint_eq : ∀ k, volume (interior (Icc (c k) (d k))) = volume (Icc (c k) (d k)) := by
    intro k
    refine le_antisymm (measure_mono interior_subset) ?_
    calc
      volume (Icc (c k) (d k))
          ≤ volume (interior (Icc (c k) (d k))) +
              volume (Icc (c k) (d k) \ interior (Icc (c k) (d k))) :=
        (measure_mono (fun x hx ↦ by
          by_cases h : x ∈ interior (Icc (c k) (d k))
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩)).trans (measure_union_le _ _)
      _ = volume (interior (Icc (c k) (d k))) := by
        rw [volume_Icc_sdiff_interior, add_zero]
  have hnull_diff :
      volume ((⋃ k, Icc (c k) (d k)) \ ⋃ k, interior (Icc (c k) (d k))) = 0 := by
    refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
      (measure_iUnion_null fun k ↦ volume_Icc_sdiff_interior (c k) (d k))
    rcases mem_iUnion.mp hx₁ with ⟨k, hk⟩
    exact mem_iUnion.mpr ⟨k, hk, fun hk' ↦ hx₂ (mem_iUnion.mpr ⟨k, hk'⟩)⟩
  have hunion_eq : volume (⋃ k, Icc (c k) (d k)) = volume (⋃ k, interior (Icc (c k) (d k))) := by
    refine le_antisymm ?_ (measure_mono (iUnion_mono fun _ ↦ interior_subset))
    calc
      volume (⋃ k, Icc (c k) (d k))
          ≤ volume (⋃ k, interior (Icc (c k) (d k))) +
              volume ((⋃ k, Icc (c k) (d k)) \ ⋃ k, interior (Icc (c k) (d k))) :=
        (measure_mono (fun x hx ↦ by
          by_cases h : x ∈ ⋃ k, interior (Icc (c k) (d k))
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩)).trans (measure_union_le _ _)
      _ = volume (⋃ k, interior (Icc (c k) (d k))) := by rw [hnull_diff, add_zero]
  rw [hunion_eq, measure_iUnion hdisj (fun _ ↦ measurableSet_interior), tsum_fintype]
  exact Finset.sum_congr rfl fun k _ ↦ hint_eq k

/-- Real-valued volume of a finite union of closed rectangles with pairwise disjoint interiors
equals the sum of their real-valued volumes. -/
theorem measureReal_iUnion_Icc_eq_sum {m : ℕ} (c d : Fin m → Fin n → ℝ)
    (hdisj : Pairwise (Disjoint on fun k ↦ interior (Icc (c k) (d k)))) :
    volume.real (⋃ k, Icc (c k) (d k)) = ∑ k, volume.real (Icc (c k) (d k)) := by
  simp only [measureReal_def, measure_iUnion_Icc_eq_sum c d hdisj]
  exact ENNReal.toReal_sum fun k _ ↦ (volume_Icc_lt_top (c k) (d k)).ne

/-- If `f` is not on a valid rectangle (`¬ ∀ i, a i < b i`), then `f` is vacuously jointly
absolutely continuous on `Icc a b`. -/
theorem isJointAbsContinuousOn_of_not_lt (f : (Fin n → ℝ) → ℝ) {a b : Fin n → ℝ}
    (h : ¬∀ i, a i < b i) : IsJointAbsContinuousOn f a b := by
  rw [isJointAbsContinuousOn_iff]
  intro ε hε
  refine ⟨1, zero_lt_one, fun m c d hcd hsub _ _ ↦ ?_⟩
  push Not at h
  rcases h with ⟨i₀, hi₀⟩
  have hzero : ∑ k : Fin m, |jointIncrement f (c k) (d k)| = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hc := hsub k (left_mem_Icc.mpr (hcd k))
    have hd := hsub k (right_mem_Icc.mpr (hcd k))
    have heq : c k i₀ = d k i₀ :=
      (le_antisymm ((hc.2 i₀).trans hi₀) (hc.1 i₀)).trans
        (le_antisymm ((hd.2 i₀).trans hi₀) (hd.1 i₀)).symm
    rw [jointIncrement_eq_zero_of_eq f heq, abs_zero]
  rw [hzero]
  exact hε

/-- Joint absolute continuity is invariant under equality on `Icc a b`. -/
theorem IsJointAbsContinuousOn.congr {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointAbsContinuousOn f a b) (hfg : EqOn f g (Icc a b)) :
    IsJointAbsContinuousOn g a b := by
  rw [isJointAbsContinuousOn_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := hf ε hε
  refine ⟨δ, hδ, fun m c d hcd hsub hdisj hvol ↦ ?_⟩
  have heq : ∀ k, jointIncrement g (c k) (d k) = jointIncrement f (c k) (d k) := fun k ↦
    jointIncrement_congr (hcd k) (hfg.symm.mono (hsub k))
  simp_rw [heq]
  exact hspec m c d hcd hsub hdisj hvol

/-- Joint absolute continuity restricts to any sub-rectangle `Icc u v ⊆ Icc a b`. -/
theorem IsJointAbsContinuousOn.mono_rect {f : (Fin n → ℝ) → ℝ} {a b u v : Fin n → ℝ}
    (hf : IsJointAbsContinuousOn f a b) (hau : a ≤ u) (hvb : v ≤ b) :
    IsJointAbsContinuousOn f u v := by
  rw [isJointAbsContinuousOn_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := hf ε hε
  exact ⟨δ, hδ, fun m c d hcd hsub ↦
    hspec m c d hcd (fun k ↦ (hsub k).trans (Icc_subset_Icc hau hvb))⟩

/-- A finite sum of jointly absolutely continuous functions is jointly absolutely continuous. -/
theorem IsJointAbsContinuousOn.add {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointAbsContinuousOn f a b) (hg : IsJointAbsContinuousOn g a b) :
    IsJointAbsContinuousOn (f + g) a b := by
  rw [isJointAbsContinuousOn_iff] at hf hg ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hf_spec⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hg_spec⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun m c d hcd hsub hdisj hvol ↦ ?_⟩
  have h1 := hf_spec m c d hcd hsub hdisj (hvol.trans_le (min_le_left _ _))
  have h2 := hg_spec m c d hcd hsub hdisj (hvol.trans_le (min_le_right _ _))
  have hle : ∑ k : Fin m, |jointIncrement (f + g) (c k) (d k)| ≤
      ∑ k : Fin m, |jointIncrement f (c k) (d k)| +
        ∑ k : Fin m, |jointIncrement g (c k) (d k)| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by rw [jointIncrement_add]; exact abs_add_le _ _
  linarith

theorem isJointAbsContinuousOn_neg_iff (f : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ) :
    IsJointAbsContinuousOn (-f) a b ↔ IsJointAbsContinuousOn f a b := by
  simp only [isJointAbsContinuousOn_iff, jointIncrement_neg, abs_neg]

/-- Negation preserves joint absolute continuity on `Icc a b`. -/
theorem IsJointAbsContinuousOn.neg {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointAbsContinuousOn f a b) : IsJointAbsContinuousOn (-f) a b :=
  (isJointAbsContinuousOn_neg_iff f a b).mpr hf

/-- The difference of two jointly absolutely continuous functions is jointly absolutely continuous.
-/
theorem IsJointAbsContinuousOn.sub {f g : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointAbsContinuousOn f a b) (hg : IsJointAbsContinuousOn g a b) :
    IsJointAbsContinuousOn (f - g) a b := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Scalar multiplication preserves joint absolute continuity on `Icc a b`. -/
theorem IsJointAbsContinuousOn.smul {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IsJointAbsContinuousOn f a b) (c : ℝ) : IsJointAbsContinuousOn (c • f) a b := by
  by_cases hc : c = 0
  · subst hc
    rw [isJointAbsContinuousOn_iff]
    intro ε hε
    refine ⟨1, zero_lt_one, fun m u v _ _ _ _ ↦ ?_⟩
    have hz : ∀ k : Fin m, |jointIncrement ((0 : ℝ) • f) (u k) (v k)| = 0 := fun k ↦ by
      rw [jointIncrement_smul, zero_mul, abs_zero]
    simp_rw [hz, Finset.sum_const_zero]
    exact hε
  · rw [isJointAbsContinuousOn_iff] at hf ⊢
    intro ε hε
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨δ, hδ, hspec⟩ := hf (ε / |c|) (div_pos hε hc_pos)
    refine ⟨δ, hδ, fun m u v huv hsub hdisj hvol ↦ ?_⟩
    have hlt := hspec m u v huv hsub hdisj hvol
    have hsum_eq : ∑ k : Fin m, |jointIncrement (c • f) (u k) (v k)| =
        |c| * ∑ k : Fin m, |jointIncrement f (u k) (v k)| := by
      simp_rw [jointIncrement_smul, abs_mul, ← Finset.mul_sum]
    rw [hsum_eq]
    exact (lt_div_iff₀' hc_pos).mp hlt

/-- Every constant function is jointly absolutely continuous in positive dimension `0 < n`. -/
theorem isJointAbsContinuousOn_const (hn : 0 < n) (c : ℝ) (a b : Fin n → ℝ) :
    IsJointAbsContinuousOn (fun _ ↦ c) a b := by
  rw [isJointAbsContinuousOn_iff]
  intro ε hε
  exact ⟨1, zero_lt_one, fun m u v _ _ _ _ ↦ by simp [jointIncrement_const hn, hε]⟩

/-- The indefinite rectangle integral `y ↦ ∫ u in Icc a y, g u` of any integrable function `g` on
`Icc a b` is jointly absolutely continuous on `Icc a b`. -/
theorem isJointAbsContinuousOn_setIntegral_Icc {g : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hg : IntegrableOn g (Icc a b) volume) :
    IsJointAbsContinuousOn (fun y ↦ ∫ u in Icc a y, g u) a b := by
  by_cases hab : a ≤ b
  · let gInd := (Icc a b).indicator g
    have hg_abs : Integrable (fun u ↦ |gInd u|) volume :=
      (hg.integrable_indicator measurableSet_Icc).abs
    have htend : Tendsto (fun S : Set (Fin n → ℝ) ↦ ∫ u in S, |gInd u|)
        (Filter.comap volume (𝓝 0)) (𝓝 0) :=
      hg_abs.tendsto_setIntegral_nhds_zero tendsto_comap
    rw [isJointAbsContinuousOn_iff]
    intro ε hε
    obtain ⟨U, hU_nhds, hU_sub⟩ := (Metric.tendsto_nhds.mp htend ε hε).exists_mem
    rw [Filter.mem_comap] at hU_nhds
    rcases hU_nhds with ⟨V, hV, hVU⟩
    obtain ⟨t, ht_pos, ht_sub⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hV
    let δ : ℝ := if t = ⊤ then 1 else t.toReal
    have hδ_pos : 0 < δ := by
      by_cases ht : t = ⊤
      · simp [δ, ht]
      · simp only [δ, ht, ↓reduceIte]
        exact ENNReal.toReal_pos ht_pos.ne' ht
    refine ⟨δ, hδ_pos, fun m c d hcd hsub hdisj hvol ↦ ?_⟩
    let S : Set (Fin n → ℝ) := ⋃ k : Fin m, Icc (c k) (d k)
    have hS_vol : volume S < t := by
      have hreal : volume.real S < δ := by
        rw [measureReal_iUnion_Icc_eq_sum c d hdisj]
        exact hvol
      have hfin : volume S ≠ ⊤ := by
        rw [measure_iUnion_Icc_eq_sum c d hdisj]
        exact (ENNReal.sum_lt_top.mpr fun k _ ↦ volume_Icc_lt_top (c k) (d k)).ne
      by_cases ht : t = ⊤
      · rw [ht]; exact lt_top_iff_ne_top.mpr hfin
      · simp only [δ, ht, ↓reduceIte] at hreal
        rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal ht]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos ht_pos.ne' ht)).mpr hreal
    have hS_int : ∫ u in S, |gInd u| < ε := by
      have hmemU : S ∈ U := hVU (ht_sub hS_vol)
      have hd := hU_sub S hmemU
      have hnn : 0 ≤ ∫ u in S, |gInd u| := integral_nonneg fun _ ↦ abs_nonneg _
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    have hinc_le : ∑ k : Fin m, |jointIncrement (fun y ↦ ∫ u in Icc a y, g u) (c k) (d k)| ≤
        ∑ k : Fin m, ∫ u in Icc (c k) (d k), |gInd u| := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hck := hsub k (left_mem_Icc.mpr (hcd k))
      have hdk := hsub k (right_mem_Icc.mpr (hcd k))
      rw [jointIncrement_setIntegral_Icc_of_integrableOn hg hck hdk (hcd k)]
      have hcongr : ∫ u in Icc (c k) (d k), g u = ∫ u in Icc (c k) (d k), gInd u :=
        setIntegral_congr_fun measurableSet_Icc fun u hu ↦
          (indicator_of_mem (hsub k hu) g).symm
      rw [hcongr]
      exact Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    have hset_sum : (∑ k : Fin m, ∫ u in Icc (c k) (d k), |gInd u|) = ∫ u in S, |gInd u| := by
      have hcongr_k : ∀ k : Fin m,
          ∫ u in Icc (c k) (d k), |gInd u| = ∫ u in interior (Icc (c k) (d k)), |gInd u| := by
        intro k
        refine setIntegral_congr_set ?_
        have hae : (interior (Icc (c k) (d k)) : Set (Fin n → ℝ)) =ᵐ[volume] Icc (c k) (d k) := by
          rw [ae_eq_set]
          refine ⟨?_, ?_⟩
          · rw [Set.sdiff_eq_empty.mpr interior_subset, measure_empty]
          · exact volume_Icc_sdiff_interior (c k) (d k)
        exact hae.symm
      have hcongr_S : ∫ u in S, |gInd u| =
          ∫ u in ⋃ k : Fin m, interior (Icc (c k) (d k)), |gInd u| := by
        refine setIntegral_congr_set ?_
        rw [ae_eq_set]
        refine ⟨?_, ?_⟩
        · have hnull_diff :
              volume (S \ ⋃ k : Fin m, interior (Icc (c k) (d k))) = 0 := by
            refine measure_mono_null (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
              (measure_iUnion_null fun k ↦ volume_Icc_sdiff_interior (c k) (d k))
            rcases mem_iUnion.mp hx₁ with ⟨k, hk⟩
            exact mem_iUnion.mpr ⟨k, hk, fun hk' ↦ hx₂ (mem_iUnion.mpr ⟨k, hk'⟩)⟩
          exact hnull_diff
        · rw [Set.sdiff_eq_empty.mpr (iUnion_mono fun _ ↦ interior_subset), measure_empty]
      simp_rw [hcongr_k]
      rw [hcongr_S, integral_iUnion_fintype (fun _ ↦ measurableSet_interior) hdisj
        fun _ ↦ hg_abs.integrableOn]
    exact (hinc_le.trans_eq hset_sum).trans_lt hS_int
  · exact isJointAbsContinuousOn_of_not_lt _ fun hlt ↦ hab (fun i ↦ (hlt i).le)

end AbsContinuousDef

end Papers.arxiv_2505_01300
