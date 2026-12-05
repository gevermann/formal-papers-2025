module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479 (v2),
   https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.TranslationEquilibrium
public import Papers.arxiv_2512_04479.StabilityCore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Multi-Component Translated Equilibrium Family `T(θ)`

Constructs the multi-parameter translation family `multiTranslationFamily` over finitely many
pairwise disjoint unbroken interior components `(r i, s i)` (`r i, s i ∈ crackFaces hlam h`)
bordered by strictly disjoint broken windows `[q i, t i] ⊆ (0, lam)`. Proves admissibility,
equilibrium preservation (`IsEquilibrium`), total-energy invariance, crack-set invariance,
injectivity, `BarH2 lam` continuity, and exact `L²`-distance derivative formulas used in
Theorem 4.4.

## Main declarations

* `Papers.arxiv_2512_04479.exists_strictly_disjoint_translation_windows`.
* `Papers.arxiv_2512_04479.multiTranslationFamily`,
  `Papers.arxiv_2512_04479.multiTranslationFamily_zero`,
  `Papers.arxiv_2512_04479.invDefVal_multiTranslationFamily_on_Icc`,
  `Papers.arxiv_2512_04479.invDefVal_multiTranslationFamily_outside`,
  `Papers.arxiv_2512_04479.invDefStrain_multiTranslationFamily_on_Icc`,
  `Papers.arxiv_2512_04479.invDefStrain_multiTranslationFamily_outside`,
  `Papers.arxiv_2512_04479.invDefCurv_multiTranslationFamily_ae`,
  `Papers.arxiv_2512_04479.abs_invDefStrain_multiTranslationFamily_le`,
  `Papers.arxiv_2512_04479.multiTranslationFamily_mem_admissibleSet`,
  `Papers.arxiv_2512_04479.isEquilibrium_multiTranslationFamily`,
  `Papers.arxiv_2512_04479.invEnergy_multiTranslationFamily_eq`,
  `Papers.arxiv_2512_04479.crackSet_multiTranslationFamily_eq`,
  `Papers.arxiv_2512_04479.brokenSet_multiTranslationFamily_eq_of_mem_Icc`,
  `Papers.arxiv_2512_04479.multiTranslationFamily_injective`,
  `Papers.arxiv_2512_04479.continuousOn_multiTranslationFamily`,
  `Papers.arxiv_2512_04479.hasDerivAt_l2DistSq_multiTranslationFamily`.

## Source correspondence

* `1D_Dissipation.tex` (Section 4.3, `\label{thfam}` and
  `\label{suffth}`, lines 719–805): multi-component simultaneous translation of all interior
  unbroken intervals `(r_i, s_i)` (`r_i, s_i ∈ \mathcal{C}_h`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

section MultiTranslation

variable {lam : ℝ}

private local instance instIsFiniteMeasureIooMultiTrans : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, Measure.ae_ne volume b] with x hx hb hI
  rw [uIoc_of_le hab] at hI; exact hx ⟨hI.1, lt_of_le_of_ne hI.2 hb⟩

private lemma invDefCurv_sub_ae (g v : BarH2 lam) :
    invDefCurv (g - v) =ᵐ[volume.restrict (Ioo 0 lam)] fun y ↦ invDefCurv g y - invDefCurv v y := by
  have h1 := invDefCurv_smul_ae (-1 : ℝ) v
  rw [neg_one_smul] at h1
  filter_upwards [invDefCurv_add_ae g (-v), h1] with y ha hn
  rw [sub_eq_add_neg, ha, hn]; ring

private lemma measurePreserving_sub_right_Ioo (a b c : ℝ) :
    MeasurePreserving (fun y : ℝ ↦ y - c) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo (a - c) (b - c))) :=
  have hm : Measurable (fun y : ℝ ↦ y - c) := measurable_id.sub_const c
  ⟨hm, Measure.ext fun S hS ↦ by
    have hpre : (fun y : ℝ ↦ y - c) ⁻¹' S ∩ Ioo a b =
        (fun y : ℝ ↦ y - c) ⁻¹' (S ∩ Ioo (a - c) (b - c)) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [Measure.map_apply hm hS, Measure.restrict_apply hS, Measure.restrict_apply (hm hS), hpre,
      ← Measure.map_apply hm (hS.inter measurableSet_Ioo),
      (MeasureTheory.measurePreserving_sub_right (volume : Measure ℝ) c).map_eq]⟩

private lemma intervalIntegral_add_split {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∫ y in a..b, f y = (∫ y in a..c, f y) + ∫ y in c..b, f y :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (hac.trans hcb) ▸ ⟨hac, hcb⟩)))
    (hf.mono_set (uIcc_subset_uIcc (uIcc_of_le (hac.trans hcb) ▸ ⟨hac, hcb⟩)
      right_mem_uIcc))).symm

private lemma intervalIntegral_split3 (x₁ x₂ : ℝ) (h0 : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (h2l : x₂ ≤ lam)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 lam) :
    ∫ y in (0 : ℝ)..lam, f y =
      (∫ y in (0 : ℝ)..x₁, f y) + (∫ y in x₁..x₂, f y) + ∫ y in x₂..lam, f y := by
  have s1 := intervalIntegral_add_split h0 (h12.trans h2l) hf
  have s2 := intervalIntegral_add_split h12 h2l
    (hf.mono_set (uIcc_subset_uIcc (uIcc_of_le (h0.trans (h12.trans h2l)) ▸ ⟨h0, h12.trans h2l⟩)
      right_mem_uIcc))
  linarith

private lemma intervalIntegral_split3_gen {a x₁ x₂ b : ℝ} (ha1 : a ≤ x₁) (h12 : x₁ ≤ x₂)
    (h2b : x₂ ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ y in a..b, f y =
      (∫ y in a..x₁, f y) + (∫ y in x₁..x₂, f y) + ∫ y in x₂..b, f y := by
  have s1 := intervalIntegral_add_split ha1 (h12.trans h2b) hf
  have s2 := intervalIntegral_add_split h12 h2b
    (hf.mono_set (uIcc_subset_uIcc (uIcc_of_le (ha1.trans (h12.trans h2b)) ▸ ⟨ha1, h12.trans h2b⟩)
      right_mem_uIcc))
  linarith

private lemma brokenSet_Icc_of_Ioc {a b : ℝ} (hab : a < b) {h : BarH2 lam} (hlam : 0 < lam)
    (hB : Ioc a b ⊆ brokenSet hlam h) : Icc a b ⊆ brokenSet hlam h :=
  closure_Ioc hab.ne ▸ (closure_mono hB).trans (isClosed_brokenSet hlam h).closure_eq.subset

private lemma brokenSet_Icc_of_Ico {a b : ℝ} (hab : a < b) {h : BarH2 lam} (hlam : 0 < lam)
    (hB : Ico a b ⊆ brokenSet hlam h) : Icc a b ⊆ brokenSet hlam h :=
  closure_Ico hab.ne ▸ (closure_mono hB).trans (isClosed_brokenSet hlam h).closure_eq.subset

private lemma val_const_on_broken_Icc (hlam : 0 < lam) {h : BarH2 lam} {a b : ℝ} (hab : a ≤ b)
    (hB : Icc a b ⊆ brokenSet hlam h) {y : ℝ} (hy : y ∈ Icc a b) :
    invDefVal hlam h y = invDefVal hlam h a ∧ invDefVal hlam h y = invDefVal hlam h b := by
  have hi : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      invDefVal hlam h v - invDefVal hlam h u = 0 := fun hu hv huv ↦ by
    rw [← integral_invDefStrain_eq_sub hlam h
      ((mem_brokenSet_iff hlam h _).1 (hB hu)).1 ((mem_brokenSet_iff hlam h _).1 (hB hv)).1]
    exact (intervalIntegral.integral_congr fun z hz ↦ ((mem_brokenSet_iff hlam h z).1
      (hB ⟨hu.1.trans (uIcc_of_le huv ▸ hz).1, (uIcc_of_le huv ▸ hz).2.trans hv.2⟩)).2).trans
      intervalIntegral.integral_zero
  exact ⟨by linarith [hi (left_mem_Icc.2 hab) hy hy.1],
    by linarith [hi hy (right_mem_Icc.2 hab) hy.2]⟩

/-- **Disjoint Broken Windows Around Interior Unbroken Components**: given pairwise disjoint
unbroken intervals `(r i, s i) ⊆ goodSet hlam h` with both endpoints in `crackFaces hlam h`
under `HasNondegenerateCracks`, there exists a uniform margin `δ > 0` yielding strictly disjoint
closed windows `[q i, t i] ⊆ (0, lam)` with `q i = r i - δ`, `t i = s i + δ`,
`(q i, r i] ⊆ brokenSet hlam h`, and `[s i, t i) ⊆ brokenSet hlam h`. -/
theorem exists_strictly_disjoint_translation_windows (hlam : 0 < lam) {h : BarH2 lam}
    (hnd : HasNondegenerateCracks hlam h) {N : ℕ} (r s : Fin N → ℝ)
    (hrs : ∀ i, r i < s i)
    (hdisj : Pairwise fun i j ↦ Disjoint (Ioo (r i) (s i)) (Ioo (r j) (s j)))
    (hsub : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h)
    (hcr : ∀ i, r i ∈ crackFaces hlam h ∧ s i ∈ crackFaces hlam h) :
    ∃ δ > (0 : ℝ), ∃ q t : Fin N → ℝ,
      (∀ i, q i = r i - δ ∧ t i = s i + δ) ∧
      (∀ i, 0 < q i ∧ q i < r i ∧ r i < s i ∧ s i < t i ∧ t i < lam) ∧
      (∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h ∧ Ico (s i) (t i) ⊆ brokenSet hlam h) ∧
      (∀ i, 0 < q i - δ / 2 ∧ t i + δ / 2 < lam ∧
        Icc (q i - δ / 2) (r i) ⊆ brokenSet hlam h ∧
        Icc (s i) (t i + δ / 2) ⊆ brokenSet hlam h) ∧
      Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)) := by
  classical
  have hleft : ∀ i : Fin N, ∃ α > 0, Ioc (r i - α) (r i) ⊆ brokenSet hlam h := fun i ↦ by
    obtain ⟨α, hα, _, hor⟩ := (hasNondegenerateCracks_def hlam h).1 hnd (r i) (hcr i).1
    rcases hor with ⟨hBR, _⟩ | ⟨hBL, _⟩
    · exfalso
      let m := (r i + min (r i + α) (s i)) / 2
      have hmin : r i < min (r i + α) (s i) := lt_min (by linarith) (hrs i)
      have hm1 : r i < m := by dsimp [m]; linarith
      have hm2 : m < r i + α := by dsimp [m]; linarith [min_le_left (r i + α) (s i)]
      have hm3 : m < s i := by dsimp [m]; linarith [min_le_right (r i + α) (s i)]
      exact disjoint_left.1 (disjoint_brokenSet_goodSet hlam h)
        (hBR ⟨hm1.le, hm2⟩) (hsub i ⟨hm1, hm3⟩)
    · exact ⟨α, hα, hBL⟩
  have hright : ∀ i : Fin N, ∃ α > 0, Ico (s i) (s i + α) ⊆ brokenSet hlam h := fun i ↦ by
    obtain ⟨α, hα, _, hor⟩ := (hasNondegenerateCracks_def hlam h).1 hnd (s i) (hcr i).2
    rcases hor with ⟨hBR, _⟩ | ⟨hBL, _⟩
    · exact ⟨α, hα, hBR⟩
    · exfalso
      let m := (max (s i - α) (r i) + s i) / 2
      have hmax : max (s i - α) (r i) < s i := max_lt (by linarith) (hrs i)
      have hm1 : s i - α < m := by dsimp [m]; linarith [le_max_left (s i - α) (r i)]
      have hm2 : r i < m := by dsimp [m]; linarith [le_max_right (s i - α) (r i)]
      have hm3 : m < s i := by dsimp [m]; linarith
      exact disjoint_left.1 (disjoint_brokenSet_goodSet hlam h)
        (hBL ⟨hm1, hm3.le⟩) (hsub i ⟨hm2, hm3⟩)
  choose αL hαL hBL using hleft
  choose αR hαR hBR using hright
  have hgap : ∀ i j : Fin N, i ≠ j → s i < r j ∨ s j < r i := fun i j hij ↦ by
    have hd : ∀ m, m ∈ Ioo (r i) (s i) → m ∉ Ioo (r j) (s j) :=
      fun m hm1 hm2 ↦ disjoint_left.1 (hdisj hij) hm1 hm2
    have hle_or : s i ≤ r j ∨ s j ≤ r i := by
      by_contra hnot; push Not at hnot
      let m := (max (r i) (r j) + min (s i) (s j)) / 2
      have hm_lt : max (r i) (r j) < min (s i) (s j) :=
        max_lt (lt_min (hrs i) hnot.2) (lt_min hnot.1 (hrs j))
      have hm_i : m ∈ Ioo (r i) (s i) :=
        ⟨lt_of_le_of_lt (le_max_left (r i) (r j)) (by dsimp [m]; linarith),
         lt_of_lt_of_le (by dsimp [m]; linarith) (min_le_left (s i) (s j))⟩
      have hm_j : m ∈ Ioo (r j) (s j) :=
        ⟨lt_of_le_of_lt (le_max_right (r i) (r j)) (by dsimp [m]; linarith),
         lt_of_lt_of_le (by dsimp [m]; linarith) (min_le_right (s i) (s j))⟩
      exact hd m hm_i hm_j
    rcases hle_or with h1 | h2
    · rcases eq_or_lt_of_le h1 with heq | hlt
      · exfalso
        let m := (s i + min (s i + αR i) (s j)) / 2
        have hmin : s i < min (s i + αR i) (s j) :=
          lt_min (by linarith [hαR i]) (heq ▸ hrs j)
        have hm1 : s i < m := by dsimp [m]; linarith
        have hm2 : m < s i + αR i := by dsimp [m]; linarith [min_le_left (s i + αR i) (s j)]
        have hm3 : m < s j := by dsimp [m]; linarith [min_le_right (s i + αR i) (s j)]
        exact disjoint_left.1 (disjoint_brokenSet_goodSet hlam h)
          (hBR i ⟨hm1.le, hm2⟩) (hsub j ⟨heq ▸ hm1, hm3⟩)
      · exact Or.inl hlt
    · rcases eq_or_lt_of_le h2 with heq | hlt
      · exfalso
        let m := (s j + min (s j + αR j) (s i)) / 2
        have hmin : s j < min (s j + αR j) (s i) :=
          lt_min (by linarith [hαR j]) (heq ▸ hrs i)
        have hm1 : s j < m := by dsimp [m]; linarith
        have hm2 : m < s j + αR j := by dsimp [m]; linarith [min_le_left (s j + αR j) (s i)]
        have hm3 : m < s i := by dsimp [m]; linarith [min_le_right (s j + αR j) (s i)]
        exact disjoint_left.1 (disjoint_brokenSet_goodSet hlam h)
          (hBR j ⟨hm1.le, hm2⟩) (hsub i ⟨heq ▸ hm1, hm3⟩)
      · exact Or.inr hlt
  let gaps : Finset ℝ :=
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2).image
      fun p : Fin N × Fin N ↦ (max (r p.2 - s p.1) (r p.1 - s p.2)) / 3
  let S : Finset ℝ :=
    insert 1 ((Finset.univ.image αL) ∪ (Finset.univ.image αR) ∪
      (Finset.univ.image r) ∪ (Finset.univ.image fun i ↦ lam - s i) ∪ gaps)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  have hS_pos : ∀ x ∈ S, 0 < x := fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, gaps, Finset.mem_filter, Finset.mem_product] at hx
    rcases hx with rfl | ((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) |
      ⟨p, hne, rfl⟩)
    · exact zero_lt_one
    · exact hαL i
    · exact hαR i
    · exact (crackFaces_subset_Ioo hlam hnd (hcr i).1).1
    · exact sub_pos.2 (crackFaces_subset_Ioo hlam hnd (hcr i).2).2
    · rcases hgap p.1 p.2 hne with h1 | h2
      · exact div_pos ((sub_pos.2 h1).trans_le (le_max_left _ _)) (by norm_num)
      · exact div_pos ((sub_pos.2 h2).trans_le (le_max_right _ _)) (by norm_num)
  let δ : ℝ := (1 / 2) * S.inf' hS_ne id
  have hδ_pos : 0 < δ := by
    have hinf : 0 < S.inf' hS_ne id := (Finset.lt_inf'_iff hS_ne).2 fun x hx ↦ hS_pos x hx
    positivity
  have hδ_lt : ∀ x ∈ S, δ ≤ x / 2 ∧ δ < x := fun x hx ↦ by
    have hle : S.inf' hS_ne id ≤ x := Finset.inf'_le id hx
    have hpos := hS_pos x hx
    exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  let q : Fin N → ℝ := fun i ↦ r i - δ
  let t : Fin N → ℝ := fun i ↦ s i + δ
  have hr_mem : ∀ i, r i ∈ S := fun i ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))))
  have hls_mem : ∀ i, lam - s i ∈ S := fun i ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hL_mem : ∀ i, αL i ∈ S := fun i ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
  have hR_mem : ∀ i, αR i ∈ S := fun i ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
  refine ⟨δ, hδ_pos, q, t, fun i ↦ ⟨rfl, rfl⟩, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i j hij ↦ ?_⟩
  · exact ⟨by dsimp [q]; linarith [(hδ_lt _ (hr_mem i)).2], by dsimp [q]; linarith,
      hrs i, by dsimp [t]; linarith, by dsimp [t]; linarith [(hδ_lt _ (hls_mem i)).2]⟩
  · exact ⟨fun z hz ↦ hBL i ⟨by dsimp [q] at hz; linarith [hz.1, (hδ_lt _ (hL_mem i)).2], hz.2⟩,
      fun z hz ↦ hBR i ⟨hz.1, by dsimp [t] at hz; linarith [hz.2, (hδ_lt _ (hR_mem i)).2]⟩⟩
  · refine ⟨by dsimp [q]; linarith [(hδ_lt _ (hr_mem i)).1],
      by dsimp [t]; linarith [(hδ_lt _ (hls_mem i)).1], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · exact brokenSet_Icc_of_Ioc (by linarith [hαL i] : r i - αL i < r i) hlam (hBL i)
        ⟨by dsimp [q] at hz; linarith [hz.1, (hδ_lt _ (hL_mem i)).1], hz.2⟩
    · exact brokenSet_Icc_of_Ico (by linarith [hαR i] : s i < s i + αR i) hlam (hBR i)
        ⟨hz.1, by dsimp [t] at hz; linarith [hz.2, (hδ_lt _ (hR_mem i)).1]⟩
  · have hg_mem : (max (r j - s i) (r i - s j)) / 3 ∈ S := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩, rfl⟩
    have hδ_le := (hδ_lt _ hg_mem).1
    rcases hgap i j hij with h1 | h2
    · have hle : max (r j - s i) (r i - s j) = r j - s i :=
        max_eq_left (by linarith [hrs i, hrs j])
      rw [hle] at hδ_le
      exact Set.disjoint_left.2 fun z hz1 hz2 ↦ by dsimp [q, t] at hz1 hz2; linarith [hz1.2, hz2.1]
    · have hle : max (r j - s i) (r i - s j) = r i - s j :=
        max_eq_right (by linarith [hrs i, hrs j])
      rw [hle] at hδ_le
      exact Set.disjoint_left.2 fun z hz1 hz2 ↦ by dsimp [q, t] at hz1 hz2; linarith [hz1.1, hz2.2]

private lemma val_strain_eq_self_outside_Ioo_translation (hlam : 0 < lam) (h : BarH2 lam)
    (q r s t : ℝ) (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam h) (hB2 : Ico s t ⊆ brokenSet hlam h)
    {θ : ℝ} (hθ : θ ∈ Ioo (q - r) (t - s)) {y : ℝ} (hyIcc : y ∈ Icc 0 lam)
    (hy_out : y ∉ Ioo q t) :
    invDefVal hlam (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) y =
        invDefVal hlam h y ∧
      invDefStrain hlam (translationFamily hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 θ) y =
        invDefStrain hlam h y := by
  have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  have hv := invDefVal_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hyIcc
  have hs := invDefStrain_translationFamily hlam hq0 hqr hrs hst htl hB1 hB2 hθ hyIcc
  rw [translationFun_def] at hv; rw [translationStrainFun_def] at hs
  rcases le_or_gt y q with hyq | hyq
  · rw [ite_eq_left hyq] at hv hs; exact ⟨hv, hs⟩
  · have hty : t ≤ y := not_lt.1 fun hyt ↦ hy_out ⟨hyq, hyt⟩
    rcases eq_or_lt_of_le hty with rfl | hgt
    · rw [ite_eq_right hyq.not_ge, ite_eq_right (by linarith [hθ.2]),
        ite_eq_right (by linarith [hθ.2]), ite_eq_left le_rfl] at hv hs
      have hst_val := (val_const_on_broken_Icc hlam hst.le hB2' (left_mem_Icc.2 hst.le)).2
      have ht_str := ((mem_brokenSet_iff hlam h t).1 (hB2' (right_mem_Icc.2 hst.le))).2
      exact ⟨hv.trans hst_val, hs.trans ht_str.symm⟩
    · rw [ite_eq_right hyq.not_ge, ite_eq_right (by linarith [hθ.2]),
        ite_eq_right (by linarith [hθ.2]), ite_eq_right hgt.not_ge] at hv hs
      exact ⟨hv, hs⟩

private lemma translationFun_congr_window (hlam : 0 < lam) {v h : BarH2 lam}
    {q r s t : ℝ} (θ : ℝ) {y : ℝ} (hqr : q < r) (hrs : r < s) (hst : s < t)
    (hy : y ∈ Icc q t)
    (heqv : ∀ z ∈ Icc q t, invDefVal hlam v z = invDefVal hlam h z ∧
      invDefStrain hlam v z = invDefStrain hlam h z) :
    translationFun hlam v q r s t θ y = translationFun hlam h q r s t θ y ∧
      translationStrainFun hlam v q r s t θ y = translationStrainFun hlam h q r s t θ y := by
  rw [translationFun_def, translationFun_def, translationStrainFun_def, translationStrainFun_def]
  have hr_mem : r ∈ Icc q t := ⟨hqr.le, (hrs.trans hst).le⟩
  have hs_mem : s ∈ Icc q t := ⟨(hqr.trans hrs).le, hst.le⟩
  split_ifs with h₁ h₂ h₃ h₄
  · exact heqv y hy
  · exact ⟨(heqv r hr_mem).1, rfl⟩
  · have hyθ : y - θ ∈ Icc q t := ⟨by linarith [not_le.1 h₂, hqr], by linarith [h₃, hst]⟩
    exact heqv (y - θ) hyθ
  · exact ⟨(heqv s hs_mem).1, rfl⟩
  · exact False.elim (h₄ hy.2)

private lemma translation_curv_diff_ae (hlam : 0 < lam) (v h_orig : BarH2 lam)
    {q r s t θ : ℝ} (hq0 : 0 ≤ q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htl : t ≤ lam)
    (hB1 : Ioc q r ⊆ brokenSet hlam v) (hB2 : Ico s t ⊆ brokenSet hlam v)
    (hθ : θ ∈ Ioo (q - r) (t - s))
    (heqv : ∀ z ∈ Icc q t, invDefVal hlam v z = invDefVal hlam h_orig z ∧
      invDefStrain hlam v z = invDefStrain hlam h_orig z) :
    invDefCurv (translationFamily hlam v q r s t hq0 hqr hrs hst htl hB1 hB2 θ) =ᵐ[
        volume.restrict (Ioo 0 lam)]
      fun y ↦ invDefCurv v y +
        ((Ioo r s).indicator (invDefCurv h_orig) (y - θ) -
          (Ioo r s).indicator (invDefCurv h_orig) y) := by
  have hB1' := brokenSet_Icc_of_Ioc hqr hlam hB1
  have hB2' := brokenSet_Icc_of_Ico hst hlam hB2
  have hc_B1 := ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam v isClosed_Icc
    fun y hy ↦ ((mem_brokenSet_iff hlam v y).1 (hB1' hy)).2
  have hc_B2 := ae_eq_zero_invDefCurv_of_eq_zero_on_closed hlam v isClosed_Icc
    fun y hy ↦ ((mem_brokenSet_iff hlam v y).1 (hB2' hy)).2
  have hc_v := invDefCurv_translationFamily_ae hlam hq0 hqr hrs hst htl hB1 hB2 hθ
  have h_eq_vh : invDefCurv v =ᵐ[volume.restrict (Ioo q t)] invDefCurv h_orig := by
    have hqt_sub : Ioo q t ⊆ Ioo 0 lam := fun y hy ↦ ⟨hq0.trans_lt hy.1, hy.2.trans_le htl⟩
    filter_upwards
      [ae_restrict_of_ae_restrict_of_subset hqt_sub (ae_hasDerivAt_invDefStrain hlam v),
       ae_restrict_of_ae_restrict_of_subset hqt_sub (ae_hasDerivAt_invDefStrain hlam h_orig),
       ae_restrict_mem measurableSet_Ioo] with y hdv hdh hy
    have hnhds : invDefStrain hlam v =ᶠ[𝓝 y] invDefStrain hlam h_orig :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
        (heqv z (Ioo_subset_Icc_self hz)).2
    exact hdv.unique (hdh.congr_of_eventuallyEq hnhds)
  have h_shift_vh : (fun y ↦ invDefCurv v (y - θ)) =ᵐ[volume.restrict (Ioo (r + θ) (s + θ))]
      fun y ↦ invDefCurv h_orig (y - θ) := by
    have hsub_qt : Ioo (r + θ - θ) (s + θ - θ) ⊆ Ioo q t := fun y hy ↦
      ⟨by linarith [hy.1, hθ.1], by linarith [hy.2, hθ.2]⟩
    have hqmp := (measurePreserving_sub_right_Ioo (r + θ) (s + θ) θ).quasiMeasurePreserving
    exact hqmp.ae_eq_comp (ae_restrict_of_ae_restrict_of_subset hsub_qt h_eq_vh)
  have hB1_sub : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), y ∈ Icc q r → invDefCurv v y = 0 := by
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff'
      (measurableSet_Ioo.inter measurableSet_Icc)).1 hc_B1),
      ae_restrict_mem measurableSet_Ioo] with y hy hyIoo hyqr
    exact (hy ⟨hyIoo, hyqr⟩).trans (Pi.zero_apply y)
  have hB2_sub : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), y ∈ Icc s t → invDefCurv v y = 0 := by
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff'
      (measurableSet_Ioo.inter measurableSet_Icc)).1 hc_B2),
      ae_restrict_mem measurableSet_Ioo] with y hy hyIoo hyst
    exact (hy ⟨hyIoo, hyst⟩).trans (Pi.zero_apply y)
  have h_eq_qt : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      y ∈ Ioo q t → invDefCurv v y = invDefCurv h_orig y :=
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 h_eq_vh)
  have h_sh_rs : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      y ∈ Ioo (r + θ) (s + θ) → invDefCurv v (y - θ) = invDefCurv h_orig (y - θ) :=
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 h_shift_vh)
  have hae_pts : ∀ᵐ y ∂volume.restrict (Ioo 0 lam),
      y ≠ r ∧ y ≠ s ∧ y ≠ t ∧ y ≠ r + θ ∧ y ≠ s + θ :=
    ae_restrict_of_ae ((Measure.ae_ne volume r).and ((Measure.ae_ne volume s).and
      ((Measure.ae_ne volume t).and ((Measure.ae_ne volume (r + θ)).and
        (Measure.ae_ne volume (s + θ))))))
  filter_upwards [hc_v, hB1_sub, hB2_sub, h_eq_qt, h_sh_rs, hae_pts]
    with y hyc hy1 hy2 hy_qt hy_sh ⟨hrn, hsn, htn, _, hsθn⟩
  rw [hyc]
  by_cases h₁ : y ≤ q
  · rw [ite_eq_left h₁,
      Set.indicator_of_notMem (show y - θ ∉ Ioo r s from fun hm ↦ by linarith [hm.1, hθ.1]),
      Set.indicator_of_notMem (show y ∉ Ioo r s from fun hm ↦ by linarith [hm.1])]
    ring
  · by_cases h₂ : y ≤ r + θ
    · rw [ite_eq_right h₁, ite_eq_left h₂,
        Set.indicator_of_notMem (show y - θ ∉ Ioo r s from fun hm ↦ by linarith [hm.1])]
      rcases lt_or_gt_of_ne hrn with hr1 | hr2
      · rw [Set.indicator_of_notMem (show y ∉ Ioo r s from fun hm ↦ hr1.not_gt hm.1),
          hy1 ⟨(not_le.1 h₁).le, hr1.le⟩]; ring
      · rcases lt_or_gt_of_ne hsn with hs1 | hs2
        · rw [Set.indicator_of_mem (show y ∈ Ioo r s from ⟨hr2, hs1⟩),
            hy_qt ⟨not_le.1 h₁, by linarith [hs1, hst]⟩]; ring
        · rw [Set.indicator_of_notMem (show y ∉ Ioo r s from fun hm ↦ hs2.not_gt hm.2),
            hy2 ⟨hs2.le, by linarith [h₂, hθ.2]⟩]; ring
    · by_cases h₃ : y ≤ s + θ
      · have hy_rθs : y ∈ Ioo (r + θ) (s + θ) :=
          ⟨not_le.1 h₂, lt_of_le_of_ne h₃ hsθn⟩
        have hy_qt' : y ∈ Ioo q t := ⟨not_le.1 h₁, by linarith [h₃, hθ.2]⟩
        rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃, hy_sh hy_rθs,
          Set.indicator_of_mem (show y - θ ∈ Ioo r s from
            ⟨by linarith [hy_rθs.1], by linarith [hy_rθs.2]⟩)]
        rcases lt_or_gt_of_ne hrn with hr1 | hr2
        · rw [Set.indicator_of_notMem (show y ∉ Ioo r s from fun hm ↦ hr1.not_gt hm.1),
            hy1 ⟨hy_qt'.1.le, hr1.le⟩]; ring
        · rcases lt_or_gt_of_ne hsn with hs1 | hs2
          · rw [Set.indicator_of_mem (show y ∈ Ioo r s from ⟨hr2, hs1⟩), hy_qt hy_qt']; ring
          · rw [Set.indicator_of_notMem (show y ∉ Ioo r s from fun hm ↦ hs2.not_gt hm.2),
              hy2 ⟨hs2.le, hy_qt'.2.le⟩]; ring
      · by_cases h₄ : y ≤ t
        · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_left h₄,
            Set.indicator_of_notMem (show y - θ ∉ Ioo r s from fun hm ↦ by linarith [hm.2])]
          rcases lt_or_gt_of_ne hrn with hr1 | hr2
          · rw [Set.indicator_of_notMem (show y ∉ Ioo r s from fun hm ↦ hr1.not_gt hm.1),
              hy1 ⟨(not_le.1 h₁).le, hr1.le⟩]; ring
          · rcases lt_or_gt_of_ne hsn with hs1 | hs2
            · rw [Set.indicator_of_mem (show y ∈ Ioo r s from ⟨hr2, hs1⟩),
                hy_qt ⟨not_le.1 h₁, by linarith [hs1, hst]⟩]; ring
            · rw [Set.indicator_of_notMem (show y ∉ Ioo r s from fun hm ↦ hs2.not_gt hm.2),
                hy2 ⟨hs2.le, h₄⟩]; ring
        · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄,
            Set.indicator_of_notMem (show y - θ ∉ Ioo r s from fun hm ↦ by linarith [hm.2, hθ.2]),
            Set.indicator_of_notMem (show y ∉ Ioo r s from fun hm ↦ h₄ (hm.2.le.trans hst.le))]
          ring

private def multiStepAux {lam : ℝ} (hlam : 0 < lam) (h : BarH2 lam) {N : ℕ}
    (q r s t : Fin N → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i)
    (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    (hh : h ∈ admissibleSet hlam) (θ : Fin N → ℝ) (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) :
    (k : ℕ) → k ≤ N →
      { v : BarH2 lam //
        v ∈ admissibleSet hlam ∧
        (∀ y ∈ Icc 0 lam, ∀ j : Fin N, j.1 < k → y ∈ Icc (q j) (t j) →
          invDefVal hlam v y = translationFun hlam h (q j) (r j) (s j) (t j) (θ j) y ∧
          invDefStrain hlam v y = translationStrainFun hlam h (q j) (r j) (s j) (t j) (θ j) y) ∧
        (∀ y ∈ Icc 0 lam, (∀ j : Fin N, j.1 < k → y ∉ Ioo (q j) (t j)) →
          invDefVal hlam v y = invDefVal hlam h y ∧
          invDefStrain hlam v y = invDefStrain hlam h y) ∧
        invDefCurv v =ᵐ[volume.restrict (Ioo 0 lam)] fun y ↦
          invDefCurv h y + ∑ j : Fin N, if j.1 < k then
            (Ioo (r j) (s j)).indicator (invDefCurv h) (y - θ j) -
              (Ioo (r j) (s j)).indicator (invDefCurv h) y else 0 }
  | 0, _ =>
    ⟨h, hh, fun _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ _ _ ↦ ⟨rfl, rfl⟩,
      Eventually.of_forall fun y ↦ by simp⟩
  | k + 1, hk => by
    obtain ⟨v, hv_adm, hv_in, hv_out, hv_curv⟩ :=
      multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ k
        (Nat.le_of_succ_le hk)
    let i₀ : Fin N := ⟨k, hk⟩
    have hdisj_prev : ∀ j : Fin N, j.1 < k → Disjoint (Icc (q j) (t j)) (Icc (q i₀) (t i₀)) :=
      fun j hj ↦ hdisj (fun heq ↦ by rw [heq] at hj; exact lt_irrefl k hj)
    have heqv_i0 : ∀ y ∈ Icc (q i₀) (t i₀),
        invDefVal hlam v y = invDefVal hlam h y ∧
        invDefStrain hlam v y = invDefStrain hlam h y := fun y hy ↦
      hv_out y ⟨(hq0 i₀).trans hy.1, hy.2.trans (htl i₀)⟩ fun j hj hyIoo ↦
        disjoint_left.1 (hdisj_prev j hj) (Ioo_subset_Icc_self hyIoo) hy
    have hvB1 : Ioc (q i₀) (r i₀) ⊆ brokenSet hlam v := fun y hy ↦ by
      have hyIcc : y ∈ Icc 0 lam :=
        ⟨(hq0 i₀).trans hy.1.le, hy.2.trans ((hrs i₀).trans (hst i₀)).le |>.trans (htl i₀)⟩
      have hqt : y ∈ Icc (q i₀) (t i₀) :=
        ⟨hy.1.le, hy.2.trans ((hrs i₀).trans (hst i₀)).le⟩
      exact (mem_brokenSet_iff hlam v y).2
        ⟨hyIcc, (heqv_i0 y hqt).2.trans ((mem_brokenSet_iff hlam h y).1 (hB1 i₀ hy)).2⟩
    have hvB2 : Ico (s i₀) (t i₀) ⊆ brokenSet hlam v := fun y hy ↦ by
      have hyIcc : y ∈ Icc 0 lam :=
        ⟨(hq0 i₀).trans ((hqr i₀).trans (hrs i₀)).le |>.trans hy.1, hy.2.le.trans (htl i₀)⟩
      have hqt : y ∈ Icc (q i₀) (t i₀) :=
        ⟨((hqr i₀).trans (hrs i₀)).le.trans hy.1, hy.2.le⟩
      exact (mem_brokenSet_iff hlam v y).2
        ⟨hyIcc, (heqv_i0 y hqt).2.trans ((mem_brokenSet_iff hlam h y).1 (hB2 i₀ hy)).2⟩
    let v' := translationFamily hlam v (q i₀) (r i₀) (s i₀) (t i₀)
      (hq0 i₀) (hqr i₀) (hrs i₀) (hst i₀) (htl i₀) hvB1 hvB2 (θ i₀)
    have hv'_adm := translationFamily_mem_admissibleSet hlam hv_adm (hq0 i₀) (hqr i₀) (hrs i₀)
      (hst i₀) (htl i₀) hvB1 hvB2 (hθ i₀)
    refine ⟨v', hv'_adm, fun y hy j hj hyj ↦ ?_, fun y hy hnot ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj_lt | hj_eq
      · have hy_out_i0 : y ∉ Ioo (q i₀) (t i₀) := fun hm ↦
          disjoint_left.1 (hdisj_prev j hj_lt) hyj (Ioo_subset_Icc_self hm)
        have h1 := val_strain_eq_self_outside_Ioo_translation hlam v (q i₀) (r i₀) (s i₀) (t i₀)
          (hq0 i₀) (hqr i₀) (hrs i₀) (hst i₀) (htl i₀) hvB1 hvB2 (hθ i₀) hy hy_out_i0
        exact ⟨h1.1.trans (hv_in y hy j hj_lt hyj).1, h1.2.trans (hv_in y hy j hj_lt hyj).2⟩
      · have hji : j = i₀ := Fin.ext hj_eq
        subst hji
        have h1 := invDefVal_translationFamily hlam (hq0 i₀) (hqr i₀) (hrs i₀) (hst i₀)
          (htl i₀) hvB1 hvB2 (hθ i₀) hy
        have h2 := invDefStrain_translationFamily hlam (hq0 i₀) (hqr i₀) (hrs i₀) (hst i₀)
          (htl i₀) hvB1 hvB2 (hθ i₀) hy
        have hc := translationFun_congr_window hlam (θ i₀) (hqr i₀) (hrs i₀) (hst i₀) hyj heqv_i0
        exact ⟨h1.trans hc.1, h2.trans hc.2⟩
    · have hy_out_i0 : y ∉ Ioo (q i₀) (t i₀) := hnot i₀ (Nat.lt_succ_self k)
      have h1 := val_strain_eq_self_outside_Ioo_translation hlam v (q i₀) (r i₀) (s i₀) (t i₀)
        (hq0 i₀) (hqr i₀) (hrs i₀) (hst i₀) (htl i₀) hvB1 hvB2 (hθ i₀) hy hy_out_i0
      have h2 := hv_out y hy fun j hj ↦ hnot j (Nat.lt_succ_of_lt hj)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · have hc_diff := translation_curv_diff_ae hlam v h (hq0 i₀) (hqr i₀) (hrs i₀) (hst i₀)
        (htl i₀) hvB1 hvB2 (hθ i₀) heqv_i0
      filter_upwards [hc_diff, hv_curv] with y hyc hyv
      rw [hyc, hyv, add_assoc]
      congr 1
      have hsum : (∑ j : Fin N, if j.1 < k + 1 then
            (Ioo (r j) (s j)).indicator (invDefCurv h) (y - θ j) -
              (Ioo (r j) (s j)).indicator (invDefCurv h) y else 0) =
          (∑ j : Fin N, if j.1 < k then
            (Ioo (r j) (s j)).indicator (invDefCurv h) (y - θ j) -
              (Ioo (r j) (s j)).indicator (invDefCurv h) y else 0) +
          ((Ioo (r i₀) (s i₀)).indicator (invDefCurv h) (y - θ i₀) -
            (Ioo (r i₀) (s i₀)).indicator (invDefCurv h) y) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h1 : ∑ j ∈ Finset.univ.erase i₀, (if j.1 < k + 1 then
              (Ioo (r j) (s j)).indicator (invDefCurv h) (y - θ j) -
                (Ioo (r j) (s j)).indicator (invDefCurv h) y else 0) =
            ∑ j ∈ Finset.univ.erase i₀, (if j.1 < k then
              (Ioo (r j) (s j)).indicator (invDefCurv h) (y - θ j) -
                (Ioo (r j) (s j)).indicator (invDefCurv h) y else 0) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hne : j ≠ i₀ := (Finset.mem_erase.1 hj).1
            have hiff : j.1 < k + 1 ↔ j.1 < k :=
              ⟨fun hlt ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 hlt) (fun hkm ↦ hne (Fin.ext hkm)),
               Nat.lt_succ_of_lt⟩
            simp only [hiff]
        rw [h1, ite_eq_left (Nat.lt_succ_self k)]
        have h0 : (if i₀.1 < k then
            (Ioo (r i₀) (s i₀)).indicator (invDefCurv h) (y - θ i₀) -
              (Ioo (r i₀) (s i₀)).indicator (invDefCurv h) y else 0) = 0 :=
          ite_eq_right (lt_irrefl k)
        conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), h0, zero_add]
        ring
      exact hsum.symm

private lemma multiStepAux_isEquilibrium {ε : ℝ} {W_star : ℝ → ℝ} (hWs : ContDiff ℝ 2 W_star)
    (hlam : 0 < lam) {h : BarH2 lam} (heq : IsEquilibrium ε W_star hlam h) {N : ℕ}
    (q r s t : Fin N → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i)
    (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    (hh : h ∈ admissibleSet hlam) (θ : Fin N → ℝ)
    (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) :
    ∀ (k : ℕ) (hk : k ≤ N),
      IsEquilibrium ε W_star hlam
        (multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ k hk).1
  | 0, _ => heq
  | k + 1, hk => by
    have ih := multiStepAux_isEquilibrium hWs hlam heq q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj
      hh θ hθ k (Nat.le_of_succ_le hk)
    let i₀ : Fin N := ⟨k, hk⟩
    exact isEquilibrium_translationFamily hWs hlam ih (hq0 i₀) (hqr i₀) (hrs i₀) (hst i₀)
      (htl i₀) _ _ (hθ i₀)

private lemma multiStepAux_energy_crack (ε : ℝ) {W_star : ℝ → ℝ} (hWs : Continuous W_star)
    (hlam : 0 < lam) {h : BarH2 lam} {N : ℕ}
    (q r s t : Fin N → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i)
    (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    (hh : h ∈ admissibleSet hlam) (θ : Fin N → ℝ)
    (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) :
    ∀ (k : ℕ) (hk : k ≤ N),
      let v := (multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ k hk).1
      invEnergy ε W_star hlam v = invEnergy ε W_star hlam h ∧
        crackSet hlam v = crackSet hlam h
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
    obtain ⟨ih_en, ih_cr⟩ := multiStepAux_energy_crack ε hWs hlam q r s t hq0 hqr hrs hst htl
      hB1 hB2 hdisj hh θ hθ k (Nat.le_of_succ_le hk)
    let i₀ : Fin N := ⟨k, hk⟩
    exact ⟨(invEnergy_translationFamily_eq ε hWs hlam (hq0 i₀) (hqr i₀) (hrs i₀) (hst i₀)
        (htl i₀) _ _ (hθ i₀)).trans ih_en,
      (crackSet_translationFamily_eq hlam (hq0 i₀) (hqr i₀) (hrs i₀) (hst i₀) (htl i₀) _ _
        (hθ i₀)).trans ih_cr⟩

/-- **Multi-component translated family `T(θ)`**: simultaneously translates finitely many
disjoint unbroken regions `(r i, s i)` (`i : Fin N`) within strictly disjoint broken windows
`[q i, t i] ⊆ [0, lam]`, returning `h` when any coordinate lies outside `(q i - r i, t i - s i)`. -/
def multiTranslationFamily (hlam : 0 < lam) (h : BarH2 lam) (hh : h ∈ admissibleSet hlam)
    {N : ℕ} (q r s t : Fin N → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i)
    (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    (θ : Fin N → ℝ) : BarH2 lam := by
  classical
  exact if hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i) then
    (multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ N le_rfl).1
  else h

theorem invDefVal_multiTranslationFamily_on_Icc (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) (i : Fin N)
    {y : ℝ} (hy : y ∈ Icc (q i) (t i)) :
    invDefVal hlam (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ)
        y =
      translationFun hlam h (q i) (r i) (s i) (t i) (θ i) y := by
  classical
  rw [multiTranslationFamily, dite_eq_left hθ]
  exact ((multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ N le_rfl).2.2.1
    y ⟨(hq0 i).trans hy.1, hy.2.trans (htl i)⟩ i i.isLt hy).1

theorem invDefStrain_multiTranslationFamily_on_Icc (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) (i : Fin N)
    {y : ℝ} (hy : y ∈ Icc (q i) (t i)) :
    invDefStrain hlam
        (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ) y =
      translationStrainFun hlam h (q i) (r i) (s i) (t i) (θ i) y := by
  classical
  rw [multiTranslationFamily, dite_eq_left hθ]
  exact ((multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ N le_rfl).2.2.1
    y ⟨(hq0 i).trans hy.1, hy.2.trans (htl i)⟩ i i.isLt hy).2

theorem invDefVal_multiTranslationFamily_outside (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) {y : ℝ} (hy : y ∈ Icc 0 lam)
    (hout : ∀ i, y ∉ Ioo (q i) (t i)) :
    invDefVal hlam (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ)
        y =
      invDefVal hlam h y := by
  classical
  rw [multiTranslationFamily, dite_eq_left hθ]
  exact ((multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ N le_rfl).2.2.2.1
    y hy fun j _ ↦ hout j).1

theorem invDefStrain_multiTranslationFamily_outside (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) {y : ℝ} (hy : y ∈ Icc 0 lam)
    (hout : ∀ i, y ∉ Ioo (q i) (t i)) :
    invDefStrain hlam
        (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ) y =
      invDefStrain hlam h y := by
  classical
  rw [multiTranslationFamily, dite_eq_left hθ]
  exact ((multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ N le_rfl).2.2.2.1
    y hy fun j _ ↦ hout j).2

theorem invDefCurv_multiTranslationFamily_ae (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) :
    invDefCurv (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ) =ᵐ[
        volume.restrict (Ioo 0 lam)]
      fun y ↦ invDefCurv h y + ∑ j : Fin N,
        ((Ioo (r j) (s j)).indicator (invDefCurv h) (y - θ j) -
          (Ioo (r j) (s j)).indicator (invDefCurv h) y) := by
  classical
  rw [multiTranslationFamily, dite_eq_left hθ]
  filter_upwards
    [(multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ N le_rfl).2.2.2.2]
    with y hy
  simpa only [Fin.isLt, ite_true] using hy

theorem abs_invDefStrain_multiTranslationFamily_le (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    (θ : Fin N → ℝ) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    |invDefStrain hlam
        (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ) y| ≤
      ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖ * ‖h‖ := by
  classical
  by_cases hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)
  · by_cases hex : ∃ i, y ∈ Ioo (q i) (t i)
    · obtain ⟨i, hi⟩ := hex
      rw [invDefStrain_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
        hθ i (Ioo_subset_Icc_self hi), translationStrainFun_def]
      split_ifs
      · exact Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam h y
      · rw [abs_zero]; positivity
      · exact Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam h (y - θ i)
      · rw [abs_zero]; positivity
      · exact Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam h y
    · push Not at hex
      rw [invDefStrain_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
        hθ hy hex]
      exact Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam h y
  · rw [multiTranslationFamily, dite_eq_right hθ]
    exact Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam h y

theorem multiTranslationFamily_zero (hlam : 0 < lam) {h : BarH2 lam} (hh : h ∈ admissibleSet hlam)
    {N : ℕ} (q r s t : Fin N → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i)
    (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j))) :
    multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj 0 = h := by
  classical
  have hθ0 : ∀ i, (0 : Fin N → ℝ) i ∈ Ioo (q i - r i) (t i - s i) :=
    fun i ↦ ⟨sub_neg.2 (hqr i), sub_pos.2 (hst i)⟩
  rw [multiTranslationFamily, dite_eq_left hθ0]
  exact invDefVal_injective hlam fun y hy ↦ by
    by_cases hex : ∃ i, y ∈ Ioo (q i) (t i)
    · obtain ⟨i, hi⟩ := hex
      have h1 := ((multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh 0 hθ0 N
        le_rfl).2.2.1 y hy i i.isLt (Ioo_subset_Icc_self hi)).1
      rw [h1, translationFun_def]
      have hB1' := brokenSet_Icc_of_Ioc (hqr i) hlam (hB1 i)
      have hB2' := brokenSet_Icc_of_Ico (hst i) hlam (hB2 i)
      simp only [Pi.zero_apply, add_zero, sub_zero]
      split_ifs with h₁ h₂ h₃ h₄
      · rfl
      · exact (val_const_on_broken_Icc hlam (hqr i).le hB1'
          ⟨(not_le.1 h₁).le, h₂⟩).2.symm
      · rfl
      · exact (val_const_on_broken_Icc hlam (hst i).le hB2'
          ⟨(not_le.1 h₃).le, h₄⟩).1.symm
      · rfl
    · push Not at hex
      exact ((multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh 0 hθ0 N
        le_rfl).2.2.2.1 y hy fun j _ ↦ hex j).1

theorem multiTranslationFamily_mem_admissibleSet (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) :
    multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ ∈
      admissibleSet hlam := by
  classical
  rw [multiTranslationFamily, dite_eq_left hθ]
  exact (multiStepAux hlam h q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ N le_rfl).2.1

theorem isEquilibrium_multiTranslationFamily {ε : ℝ} {W_star : ℝ → ℝ}
    (hWs : ContDiff ℝ 2 W_star) (hlam : 0 < lam) {h : BarH2 lam}
    (heq : IsEquilibrium ε W_star hlam h) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) :
    IsEquilibrium ε W_star hlam
      (multiTranslationFamily hlam h ((isEquilibrium_def ε W_star hlam h).1 heq).1
        q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ) := by
  classical
  rw [multiTranslationFamily, dite_eq_left hθ]
  exact multiStepAux_isEquilibrium hWs hlam heq q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj
    ((isEquilibrium_def ε W_star hlam h).1 heq).1 θ hθ N le_rfl

theorem invEnergy_multiTranslationFamily_eq (ε : ℝ) {W_star : ℝ → ℝ} (hWs : Continuous W_star)
    (hlam : 0 < lam) {h : BarH2 lam} (hh : h ∈ admissibleSet hlam) {N : ℕ}
    {q r s t : Fin N → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i)
    (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) :
    invEnergy ε W_star hlam
        (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ) =
      invEnergy ε W_star hlam h := by
  classical
  rw [multiTranslationFamily, dite_eq_left hθ]
  exact (multiStepAux_energy_crack ε hWs hlam q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj
    hh θ hθ N le_rfl).1

theorem crackSet_multiTranslationFamily_eq (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ}
    {q r s t : Fin N → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i)
    (hst : ∀ i, s i < t i) (htl : ∀ i, t i ≤ lam)
    (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) :
    crackSet hlam
        (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ) =
      crackSet hlam h := by
  classical
  rw [multiTranslationFamily, dite_eq_left hθ]
  exact (multiStepAux_energy_crack 0 (W_star := fun _ ↦ (0 : ℝ)) continuous_const hlam q r s t
    hq0 hqr hrs hst htl hB1 hB2 hdisj hh θ hθ N le_rfl).2

theorem brokenSet_multiTranslationFamily_eq_of_mem_Icc (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h) (hG : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ : Fin N → ℝ} (hθ : ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)) (i : Fin N)
    {y : ℝ} (hy : y ∈ Icc (q i) (t i)) :
    y ∈ brokenSet hlam
        (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ) ↔
      y ≤ r i + θ i ∨ s i + θ i ≤ y := by
  have hyIcc : y ∈ Icc 0 lam := ⟨(hq0 i).trans hy.1, hy.2.trans (htl i)⟩
  rw [mem_brokenSet_iff, invDefStrain_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl
    hB1 hB2 hdisj hθ i hy, translationStrainFun_def]
  simp only [hyIcc, true_and]
  have hB1' := brokenSet_Icc_of_Ioc (hqr i) hlam (hB1 i)
  have hB2' := brokenSet_Icc_of_Ico (hst i) hlam (hB2 i)
  split_ifs with h₁ h₂ h₃ h₄
  · have hq_str : invDefStrain hlam h y = 0 :=
      ((mem_brokenSet_iff hlam h y).1 (hB1' ⟨hy.1, h₁.trans (hqr i).le⟩)).2
    exact ⟨fun _ ↦ Or.inl (by linarith [h₁, (hθ i).1]), fun _ ↦ hq_str⟩
  · exact ⟨fun _ ↦ Or.inl h₂, fun _ ↦ rfl⟩
  · refine ⟨fun h0 ↦ ?_, fun hor ↦ ?_⟩
    · rcases eq_or_lt_of_le h₃ with rfl | _
      · exact Or.inr le_rfl
      · exact False.elim (((mem_goodSet_iff hlam h (y - θ i)).1
          (hG i ⟨by linarith [not_le.1 h₂], by linarith⟩)).2 h0)
    · rcases hor with hle | hge
      · exact False.elim (h₂ hle)
      · rw [show y = s i + θ i by linarith [h₃, hge], add_sub_cancel_right]
        exact ((mem_brokenSet_iff hlam h (s i)).1 (hB2' (left_mem_Icc.2 (hst i).le))).2
  · exact ⟨fun _ ↦ Or.inr (not_le.1 h₃).le, fun _ ↦ rfl⟩
  · exact False.elim (h₄ hy.2)

theorem multiTranslationFamily_injective (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h) (hG : ∀ i, Ioo (r i) (s i) ⊆ goodSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    {θ₁ θ₂ : Fin N → ℝ} (hθ₁ : ∀ i, θ₁ i ∈ Ioo (q i - r i) (t i - s i))
    (hθ₂ : ∀ i, θ₂ i ∈ Ioo (q i - r i) (t i - s i))
    (heq : multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ₁ =
      multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ₂) :
    θ₁ = θ₂ := by
  ext i
  have hlt_absurd : ∀ {θa θb : Fin N → ℝ},
      (∀ j, θa j ∈ Ioo (q j - r j) (t j - s j)) →
      (∀ j, θb j ∈ Ioo (q j - r j) (t j - s j)) →
      θa i < θb i →
      invDefStrain hlam
          (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θa) =
        invDefStrain hlam
          (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θb) →
      False := fun {θa θb} hθa hθb hab hstr ↦ by
    let m : ℝ := (r i + θa i + min (r i + θb i) (s i + θa i)) / 2
    have hmin : r i + θa i < min (r i + θb i) (s i + θa i) :=
      lt_min (by linarith) (by linarith [hrs i])
    have hm1 : r i + θa i < m := by dsimp [m]; linarith
    have hm2 : m < r i + θb i := by dsimp [m]; linarith [min_le_left (r i + θb i) (s i + θa i)]
    have hm3 : m < s i + θa i := by dsimp [m]; linarith [min_le_right (r i + θb i) (s i + θa i)]
    have hm_qt : m ∈ Icc (q i) (t i) := ⟨by linarith [(hθa i).1], by linarith [(hθb i).2, hrs i]⟩
    have hs1 : invDefStrain hlam
          (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θa) m =
        invDefStrain hlam h (m - θa i) := by
      rw [invDefStrain_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
        hθa i hm_qt, translationStrainFun_def, ite_eq_right (by linarith [(hθa i).1]),
        ite_eq_right hm1.not_ge, ite_eq_left hm3.le]
    have hs2 : invDefStrain hlam
          (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θb) m =
        0 := by
      rw [invDefStrain_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
        hθb i hm_qt, translationStrainFun_def, ite_eq_right (by linarith [(hθa i).1]),
        ite_eq_left hm2.le]
    have heqm := congrFun hstr m
    rw [hs1, hs2] at heqm
    exact ((mem_goodSet_iff hlam h (m - θa i)).1 (hG i ⟨by linarith, by linarith⟩)).2 heqm
  have hstr_eq : invDefStrain hlam
        (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ₁) =
      invDefStrain hlam
        (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj θ₂) :=
    congrArg (invDefStrain hlam) heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_absurd hθ₁ hθ₂ hlt hstr_eq
  · exact hlt_absurd hθ₂ hθ₁ hgt hstr_eq.symm

theorem continuousOn_multiTranslationFamily (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j))) :
    ContinuousOn
      (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj)
      {θ : Fin N → ℝ | ∀ i, θ i ∈ Ioo (q i - r i) (t i - s i)} := by
  let T := multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj
  let u₁ : Fin N → ℝ → ℝ := fun j ↦ (Ioo (r j) (s j)).indicator (invDefCurv h)
  have hu₁_mem : ∀ j : Fin N, MemLp (u₁ j) 2 volume := fun j ↦
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2
      ((memLp_invDefCurv h).mono_measure (Measure.restrict_mono (s := Ioo (r j) (s j))
        (s' := Ioo 0 lam) (fun y hy ↦ ⟨(hq0 j).trans_lt ((hqr j).trans hy.1),
          (hy.2.trans (hst j)).trans_le (htl j)⟩) le_rfl))
  intro θ₀ hθ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε_tol hε_tol
  let C_p : ℝ := 2 * lam + 2 * lam ^ 2 + 1
  have hCp_pos : 0 < C_p := by dsimp [C_p]; positivity
  have hdiff_lim : ∀ j : Fin N, Tendsto (fun θ : Fin N → ℝ ↦
      (eLpNorm (fun y ↦ u₁ j (y - θ j) - u₁ j (y - θ₀ j)) 2 volume).toReal)
      (𝓝 θ₀) (𝓝 0) := fun j ↦ by
    let v_j : ℝ → ℝ := fun y ↦ u₁ j (y - θ₀ j)
    have hvj_mem : MemLp v_j 2 volume :=
      (hu₁_mem j).comp_measurePreserving (measurePreserving_sub_right volume (θ₀ j))
    have h_eLp : Tendsto (fun τ : ℝ ↦
        eLpNorm (fun y ↦ v_j (y + -(τ - θ₀ j)) - v_j y) 2 volume) (𝓝 (θ₀ j)) (𝓝 0) :=
      (hvj_mem.tendsto_eLpNorm_comp_add_sub (by norm_num) (by norm_num)).comp
        (by
          have hc : Continuous (fun τ : ℝ ↦ -(τ - θ₀ j)) := (continuous_id.sub continuous_const).neg
          simpa only [sub_self, neg_zero] using hc.tendsto (θ₀ j))
    have h_eLp' : Tendsto (fun θ : Fin N → ℝ ↦
        eLpNorm (fun y ↦ u₁ j (y - θ j) - u₁ j (y - θ₀ j)) 2 volume) (𝓝 θ₀) (𝓝 0) := by
      refine (h_eLp.comp (continuous_apply j |>.tendsto θ₀)).congr fun θ ↦ ?_
      dsimp only [Function.comp_def, v_j]
      congr 1; ext y; rw [show y + -(θ j - θ₀ j) - θ₀ j = y - θ j by ring]
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h_eLp'
  have hsum_lim : Tendsto (fun θ : Fin N → ℝ ↦ C_p * ∑ j : Fin N,
      (eLpNorm (fun y ↦ u₁ j (y - θ j) - u₁ j (y - θ₀ j)) 2 volume).toReal)
      (𝓝 θ₀) (𝓝 0) := by
    simpa only [Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum Finset.univ fun j _ ↦ hdiff_lim j).const_mul C_p
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.tendsto_nhds_nhds.1 hsum_lim ε_tol hε_tol
  refine ⟨δ, hδ_pos, fun θ hθ hθ_dist ↦ ?_⟩
  have hclose := hδ_lt hθ_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCp_pos.le
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))] at hclose
  have hT0_eq : invDefVal hlam (T θ) 0 = invDefVal hlam (T θ₀) 0 := by
    have h0_out : ∀ i, (0 : ℝ) ∉ Ioo (q i) (t i) := fun i hm ↦ (hq0 i).not_gt hm.1
    rw [invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj hθ
        (left_mem_Icc.2 hlam.le) h0_out,
      invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj hθ₀
        (left_mem_Icc.2 hlam.le) h0_out]
  have hTl_eq : invDefVal hlam (T θ) lam = invDefVal hlam (T θ₀) lam := by
    have hl_out : ∀ i, lam ∉ Ioo (q i) (t i) := fun i hm ↦ (htl i).not_gt hm.2
    rw [invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj hθ
        (right_mem_Icc.2 hlam.le) hl_out,
      invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj hθ₀
        (right_mem_Icc.2 hlam.le) hl_out]
  have htest : T θ - T θ₀ ∈ testSubmodule hlam := (mem_testSubmodule_iff hlam _).2
    ⟨by rw [invDefVal_sub, hT0_eq, sub_self], by rw [invDefVal_sub, hTl_eq, sub_self]⟩
  let d_j : Fin N → ℝ → ℝ := fun j y ↦ u₁ j (y - θ j) - u₁ j (y - θ₀ j)
  have h_ae_diff : invDefCurv (T θ - T θ₀) =ᵐ[volume.restrict (Ioo 0 lam)]
      fun y ↦ ∑ j : Fin N, d_j j y := by
    filter_upwards [invDefCurv_sub_ae (T θ) (T θ₀),
      invDefCurv_multiTranslationFamily_ae hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj hθ,
      invDefCurv_multiTranslationFamily_ae hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj hθ₀]
      with y hs h1 h2
    rw [hs, h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [d_j, u₁]; ring
  have hd_mem : ∀ j : Fin N, MemLp (d_j j) 2 volume := fun j ↦
    ((hu₁_mem j).comp_measurePreserving (measurePreserving_sub_right volume (θ j))).sub
      ((hu₁_mem j).comp_measurePreserving (measurePreserving_sub_right volume (θ₀ j)))
  have hd_sum_mem : MemLp (fun y ↦ ∑ j : Fin N, d_j j y) 2 (volume.restrict (Ioo 0 lam)) := by
    have hsub : ∀ s : Finset (Fin N),
        MemLp (fun y ↦ ∑ j ∈ s, d_j j y) 2 (volume.restrict (Ioo 0 lam)) := fun s ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact MemLp.zero
      | @insert a s has ih =>
        have hsum : (fun y ↦ ∑ j ∈ insert a s, d_j j y) = fun y ↦ d_j a y + ∑ j ∈ s, d_j j y :=
          funext fun y ↦ Finset.sum_insert has
        rw [hsum]
        exact ((hd_mem a).mono_measure Measure.restrict_le_self).add ih
    exact hsub Finset.univ
  have hint_eq : ∫ y in Ioo 0 lam, invDefCurv (T θ - T θ₀) y ^ 2 =
      ∫ y in Ioo 0 lam, (∑ j : Fin N, d_j j y) ^ 2 :=
    integral_congr_ae (h_ae_diff.mono fun y hy ↦ by dsimp only; rw [hy])
  have hsqrt_eq : Real.sqrt (∫ y in Ioo 0 lam, (∑ j : Fin N, d_j j y) ^ 2) =
      (eLpNorm (fun y ↦ ∑ j : Fin N, d_j j y) 2 (volume.restrict (Ioo 0 lam))).toReal := by
    have h1 := hd_sum_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have h2 : (∫ y in Ioo 0 lam, ‖∑ j : Fin N, d_j j y‖ ^ (2 : ℝ≥0∞).toReal) ^
        (2 : ℝ≥0∞).toReal⁻¹ = Real.sqrt (∫ y in Ioo 0 lam, (∑ j : Fin N, d_j j y) ^ 2) := by
      rw [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, sq_abs]
    rw [h1, h2, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have heLp_le_sum :
      (eLpNorm (fun y ↦ ∑ j : Fin N, d_j j y) 2 (volume.restrict (Ioo 0 lam))).toReal ≤
        ∑ j : Fin N, (eLpNorm (d_j j) 2 volume).toReal := by
    have htri : eLpNorm (fun y ↦ ∑ j : Fin N, d_j j y) 2 (volume.restrict (Ioo 0 lam)) ≤
        ∑ j : Fin N, eLpNorm (d_j j) 2 (volume.restrict (Ioo 0 lam)) := by
      have hfn : (fun y ↦ ∑ j : Fin N, d_j j y) = ∑ j : Fin N, d_j j := by
        ext y; simp
      rw [hfn]
      exact eLpNorm_sum_le one_le_two
    have hfin : ∑ j : Fin N, eLpNorm (d_j j) 2 volume ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ ↦ (hd_mem j).eLpNorm_lt_top.ne
    have hmono := htri.trans (Finset.sum_le_sum fun j _ ↦ eLpNorm_mono_measure (d_j j)
      Measure.restrict_le_self)
    exact (ENNReal.toReal_mono hfin hmono).trans_eq
      (ENNReal.toReal_sum fun j _ ↦ (hd_mem j).eLpNorm_lt_top.ne)
  have hnorm_le : ‖T θ - T θ₀‖ ≤
      C_p * ∑ j : Fin N, (eLpNorm (d_j j) 2 volume).toReal := by
    refine (poincare_barH2_test hlam htest).trans
      (mul_le_mul_of_nonneg_left ?_ hCp_pos.le)
    rw [hint_eq, hsqrt_eq]; exact heLp_le_sum
  rw [dist_eq_norm]
  exact hnorm_le.trans_lt hclose

theorem hasDerivAt_l2DistSq_multiTranslationFamily (hlam : 0 < lam) {h : BarH2 lam}
    (hh : h ∈ admissibleSet hlam) {N : ℕ} {q r s t : Fin N → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hqr : ∀ i, q i < r i) (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i)
    (htl : ∀ i, t i ≤ lam) (hB1 : ∀ i, Ioc (q i) (r i) ⊆ brokenSet hlam h)
    (hB2 : ∀ i, Ico (s i) (t i) ⊆ brokenSet hlam h)
    (hdisj : Pairwise fun i j ↦ Disjoint (Icc (q i) (t i)) (Icc (q j) (t j)))
    (g : BarH2 lam) (i : Fin N) {θ : Fin N → ℝ}
    (hθ : ∀ j, θ j ∈ Ioo (q j - r j) (t j - s j)) :
    HasDerivAt
      (fun τ : ℝ ↦ ∫ y in (0 : ℝ)..lam,
        (invDefVal hlam g y - invDefVal hlam
          (multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj
            (Function.update θ i τ)) y) ^ 2)
      (2 * ∫ z in (r i)..(s i),
        (invDefVal hlam g (z + θ i) - invDefVal hlam h z) * invDefStrain hlam h z)
      (θ i) := by
  let T := multiTranslationFamily hlam h hh q r s t hq0 hqr hrs hst htl hB1 hB2 hdisj
  have hB1' := brokenSet_Icc_of_Ioc (hqr i) hlam (hB1 i)
  have hB2' := brokenSet_Icc_of_Ico (hst i) hlam (hB2 i)
  let c₀ : ℝ := (∫ y in (0 : ℝ)..q i, (invDefVal hlam g y - invDefVal hlam (T θ) y) ^ 2) +
    (∫ y in t i..lam, (invDefVal hlam g y - invDefVal hlam (T θ) y) ^ 2) +
    (∫ y in (s i)..(t i), (invDefVal hlam g y - invDefVal hlam h (s i)) ^ 2)
  let φ₁ : ℝ → ℝ := fun y ↦ (invDefVal hlam g y - invDefVal hlam h (r i)) ^ 2
  let φ₃ : ℝ → ℝ := fun y ↦ (invDefVal hlam g y - invDefVal hlam h (s i)) ^ 2
  have hφ₁_cont : Continuous φ₁ :=
    ((continuous_invDefVal hlam g).sub continuous_const).pow 2
  have hφ₃_cont : Continuous φ₃ :=
    ((continuous_invDefVal hlam g).sub continuous_const).pow 2
  have hrewrite : ∀ τ ∈ Ioo (q i - r i) (t i - s i),
      (∫ y in (0 : ℝ)..lam,
        (invDefVal hlam g y - invDefVal hlam (T (Function.update θ i τ)) y) ^ 2) =
      c₀ + (∫ y in (q i)..(r i + τ), φ₁ y) +
        (∫ z in (r i)..(s i), (invDefVal hlam g (z + τ) - invDefVal hlam h z) ^ 2) -
        (∫ y in (s i)..(s i + τ), φ₃ y) := fun τ hτ ↦ by
    have hθ_upd : ∀ j, Function.update θ i τ j ∈ Ioo (q j - r j) (t j - s j) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hτ
      · simpa [hj] using hθ j
    let Tτ := T (Function.update θ i τ)
    have hF_int : IntervalIntegrable (fun y ↦ (invDefVal hlam g y - invDefVal hlam Tτ y) ^ 2)
        volume 0 lam :=
      (((continuous_invDefVal hlam g).sub (continuous_invDefVal hlam Tτ)).pow 2).intervalIntegrable
        0 lam
    have hqt_le : q i ≤ t i := ((hqr i).trans (hrs i)).trans (hst i) |>.le
    have hsp_lam := intervalIntegral_split3 (q i) (t i) (hq0 i) hqt_le (htl i) hF_int
    have h_0q : ∫ y in (0 : ℝ)..q i, (invDefVal hlam g y - invDefVal hlam Tτ y) ^ 2 =
        ∫ y in (0 : ℝ)..q i, (invDefVal hlam g y - invDefVal hlam (T θ) y) ^ 2 := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (hq0 i)] at hy
      have hyIcc : y ∈ Icc 0 lam := ⟨hy.1, hy.2.trans (hqt_le.trans (htl i))⟩
      by_cases hex : ∃ j, y ∈ Ioo (q j) (t j)
      · obtain ⟨j, hj⟩ := hex
        have hji : j ≠ i := fun heq ↦ by rw [heq] at hj; exact hj.1.not_ge hy.2
        have h1 := invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2
          hdisj hθ_upd j (Ioo_subset_Icc_self hj)
        have h2 := invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2
          hdisj hθ j (Ioo_subset_Icc_self hj)
        rw [h1, h2, Function.update_of_ne hji]
      · push Not at hex
        rw [invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
            hθ_upd hyIcc hex,
          invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
            hθ hyIcc hex]
    have h_tl : ∫ y in t i..lam, (invDefVal hlam g y - invDefVal hlam Tτ y) ^ 2 =
        ∫ y in t i..lam, (invDefVal hlam g y - invDefVal hlam (T θ) y) ^ 2 := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (htl i)] at hy
      have hyIcc : y ∈ Icc 0 lam := ⟨(hq0 i).trans (hqt_le.trans hy.1), hy.2⟩
      by_cases hex : ∃ j, y ∈ Ioo (q j) (t j)
      · obtain ⟨j, hj⟩ := hex
        have hji : j ≠ i := fun heq ↦ by rw [heq] at hj; exact hj.2.not_ge hy.1
        have h1 := invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2
          hdisj hθ_upd j (Ioo_subset_Icc_self hj)
        have h2 := invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2
          hdisj hθ j (Ioo_subset_Icc_self hj)
        rw [h1, h2, Function.update_of_ne hji]
      · push Not at hex
        rw [invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
            hθ_upd hyIcc hex,
          invDefVal_multiTranslationFamily_outside hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
            hθ hyIcc hex]
    have hsp_qt := intervalIntegral_split3_gen (by linarith [hτ.1] : q i ≤ r i + τ)
      (by linarith [hrs i] : r i + τ ≤ s i + τ) (by linarith [hτ.2] : s i + τ ≤ t i)
      (hF_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hlam.le ▸ ⟨hq0 i, hqt_le.trans (htl i)⟩)
        (uIcc_of_le hlam.le ▸ ⟨(hq0 i).trans hqt_le, htl i⟩)))
    have hp1 : ∫ y in (q i)..(r i + τ), (invDefVal hlam g y - invDefVal hlam Tτ y) ^ 2 =
        ∫ y in (q i)..(r i + τ), φ₁ y := by
      refine intervalIntegral_congr_Ioo (by linarith [hτ.1]) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hy_qt : y ∈ Icc (q i) (t i) := ⟨hy.1.le, by linarith [hy.2, hrs i, hτ.2]⟩
      rw [invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
        hθ_upd i hy_qt, Function.update_self, translationFun_def,
        ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]
    have hp2 : ∫ y in (r i + τ)..(s i + τ), (invDefVal hlam g y - invDefVal hlam Tτ y) ^ 2 =
        ∫ z in (r i)..(s i), (invDefVal hlam g (z + τ) - invDefVal hlam h z) ^ 2 := by
      have hc : ∫ y in (r i + τ)..(s i + τ), (invDefVal hlam g y - invDefVal hlam Tτ y) ^ 2 =
          ∫ y in (r i + τ)..(s i + τ), (invDefVal hlam g y - invDefVal hlam h (y - τ)) ^ 2 := by
        refine intervalIntegral_congr_Ioo (by linarith [hrs i]) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hy_qt : y ∈ Icc (q i) (t i) := ⟨by linarith [hy.1, hτ.1], by linarith [hy.2, hτ.2]⟩
        rw [invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
          hθ_upd i hy_qt, Function.update_self, translationFun_def,
          ite_eq_right (by linarith [hy.1, hτ.1]), ite_eq_right hy.1.not_ge, ite_eq_left hy.2.le]
      rw [hc, ← intervalIntegral.integral_comp_add_right
        (fun y ↦ (invDefVal hlam g y - invDefVal hlam h (y - τ)) ^ 2) τ]
      simp only [add_sub_cancel_right]
    have hp3 : ∫ y in (s i + τ)..(t i), (invDefVal hlam g y - invDefVal hlam Tτ y) ^ 2 =
        (∫ y in (s i)..(t i), φ₃ y) - ∫ y in (s i)..(s i + τ), φ₃ y := by
      have hc : ∫ y in (s i + τ)..(t i), (invDefVal hlam g y - invDefVal hlam Tτ y) ^ 2 =
          ∫ y in (s i + τ)..(t i), φ₃ y := by
        refine intervalIntegral_congr_Ioo (by linarith [hτ.2]) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hy_qt : y ∈ Icc (q i) (t i) :=
          ⟨by linarith [hy.1, hτ.1, hrs i], hy.2.le⟩
        rw [invDefVal_multiTranslationFamily_on_Icc hlam hh hq0 hqr hrs hst htl hB1 hB2 hdisj
          hθ_upd i hy_qt, Function.update_self, translationFun_def,
          ite_eq_right (by linarith [hy.1, hτ.1, hrs i]),
          ite_eq_right (by linarith [hy.1, hrs i]), ite_eq_right hy.1.not_ge,
          ite_eq_left hy.2.le]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hφ₃_cont.intervalIntegrable (μ := volume) (s i) (s i + τ))
        (hφ₃_cont.intervalIntegrable (μ := volume) (s i + τ) (t i))
      rw [hc]; linarith [hadd]
    dsimp only [c₀]
    linarith [hsp_lam, h_0q, h_tl, hsp_qt, hp1, hp2, hp3]
  have hd_p1 : HasDerivAt (fun τ : ℝ ↦ ∫ y in (q i)..(r i + τ), φ₁ y)
      (φ₁ (r i + θ i)) (θ i) := by
    have hr_int := intervalIntegral.integral_hasDerivAt_right
      (hφ₁_cont.intervalIntegrable (q i) (r i + θ i))
      (hφ₁_cont.stronglyMeasurableAtFilter volume (𝓝 (r i + θ i))) hφ₁_cont.continuousAt
    exact (hr_int.comp (θ i) ((hasDerivAt_id (θ i)).const_add (r i))).congr_deriv (mul_one _)
  have hd_p3 : HasDerivAt (fun τ : ℝ ↦ ∫ y in (s i)..(s i + τ), φ₃ y)
      (φ₃ (s i + θ i)) (θ i) := by
    have hs_int := intervalIntegral.integral_hasDerivAt_right
      (hφ₃_cont.intervalIntegrable (s i) (s i + θ i))
      (hφ₃_cont.stronglyMeasurableAtFilter volume (𝓝 (s i + θ i))) hφ₃_cont.continuousAt
    exact (hs_int.comp (θ i) ((hasDerivAt_id (θ i)).const_add (s i))).congr_deriv (mul_one _)
  let M_val : ℝ :=
    ‖(TauCeti.W1p.intervalRepresentativeL (p := 2) hlam).comp
      (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⟨Ioo 0 lam, isOpen_Ioo⟩) (p := 2) 1)‖
  let M_str : ℝ := ‖TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) hlam‖
  let K_dom : ℝ := 2 * (M_val * ‖g‖ + M_val * ‖h‖) * (M_str * ‖g‖) + 1
  have hθi_ball : Ioo (q i - r i) (t i - s i) ∈ 𝓝 (θ i) :=
    Ioo_mem_nhds (hθ i).1 (hθ i).2
  have hd_p2_raw := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := r i) (b := s i)
    (F := fun τ z ↦ (invDefVal hlam g (z + τ) - invDefVal hlam h z) ^ 2)
    (F' := fun τ z ↦
      2 * (invDefVal hlam g (z + τ) - invDefVal hlam h z) * invDefStrain hlam g (z + τ))
    (bound := fun _ ↦ K_dom) hθi_ball
    (Eventually.of_forall fun τ ↦
      (((continuous_invDefVal hlam g).comp (continuous_id.add continuous_const)).sub
        (continuous_invDefVal hlam h)).pow 2 |>.aestronglyMeasurable)
    ((((continuous_invDefVal hlam g).comp (continuous_id.add continuous_const)).sub
      (continuous_invDefVal hlam h)).pow 2 |>.intervalIntegrable (r i) (s i))
    (((continuous_const.mul (((continuous_invDefVal hlam g).comp
        (continuous_id.add continuous_const)).sub (continuous_invDefVal hlam h))).mul
      ((continuous_invDefStrain hlam g).comp (continuous_id.add continuous_const)))
      |>.aestronglyMeasurable)
    (by
      filter_upwards with z _ τ _
      have hg_bd : |invDefVal hlam g (z + τ)| ≤ M_val * ‖g‖ :=
        Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam g (z + τ)
      have hh_bd : |invDefVal hlam h z| ≤ M_val * ‖h‖ :=
        Real.norm_eq_abs _ ▸ norm_invDefVal_le hlam h z
      have hdg_bd : |invDefStrain hlam g (z + τ)| ≤ M_str * ‖g‖ :=
        Real.norm_eq_abs _ ▸ norm_invDefStrain_le hlam g (z + τ)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |invDefVal hlam g (z + τ) - invDefVal hlam h z| * |invDefStrain hlam g (z + τ)|
          ≤ 2 * (|invDefVal hlam g (z + τ)| + |invDefVal hlam h z|) *
              |invDefStrain hlam g (z + τ)| := by gcongr; exact abs_sub _ _
        _ ≤ 2 * (M_val * ‖g‖ + M_val * ‖h‖) * (M_str * ‖g‖) := by gcongr
        _ ≤ K_dom := by dsimp [K_dom]; linarith)
    intervalIntegrable_const
    (by
      filter_upwards [Measure.ae_ne volume (r i), Measure.ae_ne volume (s i)]
        with z hner hnes hz τ hτ
      have hz_Ioo : z ∈ Ioo (r i) (s i) := by
        rw [uIoc_of_le (hrs i).le] at hz
        exact ⟨hz.1, lt_of_le_of_ne hz.2 hnes⟩
      have hzt_Ioo : z + τ ∈ Ioo 0 lam := ⟨by linarith [hq0 i, hz_Ioo.1, hτ.1],
        by linarith [htl i, hz_Ioo.2, hτ.2]⟩
      have hd_g := ((hasDerivAt_invDefVal hlam g hzt_Ioo).comp τ
        ((hasDerivAt_id τ).const_add z)).congr_deriv (mul_one _)
      exact ((hd_g.sub_const (invDefVal hlam h z)).pow 2).congr_deriv
        (by dsimp [Function.comp_def]; ring))
  have hcancel : (φ₁ (r i + θ i) + ∫ z in (r i)..(s i),
        2 * (invDefVal hlam g (z + θ i) - invDefVal hlam h z) * invDefStrain hlam g (z + θ i)) -
      φ₃ (s i + θ i) =
      2 * ∫ z in (r i)..(s i),
        (invDefVal hlam g (z + θ i) - invDefVal hlam h z) * invDefStrain hlam h z := by
    let ψ : ℝ → ℝ := fun z ↦ (invDefVal hlam g (z + θ i) - invDefVal hlam h z) ^ 2
    let ψ' : ℝ → ℝ := fun z ↦
      2 * (invDefVal hlam g (z + θ i) - invDefVal hlam h z) *
        (invDefStrain hlam g (z + θ i) - invDefStrain hlam h z)
    have hψ_deriv : ∀ z ∈ uIcc (r i) (s i), HasDerivAt ψ (ψ' z) z := fun z hz ↦ by
      rw [uIcc_of_le (hrs i).le] at hz
      have hzt_Ioo : z + θ i ∈ Ioo 0 lam := ⟨by linarith [hq0 i, hz.1, (hθ i).1],
        by linarith [htl i, hz.2, (hθ i).2]⟩
      have hz_Ioo : z ∈ Ioo 0 lam := ⟨(hq0 i).trans_lt ((hqr i).trans_le hz.1),
        (hz.2.trans_lt (hst i)).trans_le (htl i)⟩
      have hdg := ((hasDerivAt_invDefVal hlam g hzt_Ioo).comp z
        ((hasDerivAt_id z).add_const (θ i))).congr_deriv (mul_one _)
      have hdh := hasDerivAt_invDefVal hlam h hz_Ioo
      exact ((hdg.sub hdh).pow 2).congr_deriv (by dsimp [ψ']; ring)
    have hψ'_int : IntervalIntegrable ψ' volume (r i) (s i) :=
      ((continuous_const.mul (((continuous_invDefVal hlam g).comp
        (continuous_id.add continuous_const)).sub (continuous_invDefVal hlam h))).mul
        (((continuous_invDefStrain hlam g).comp (continuous_id.add continuous_const)).sub
          (continuous_invDefStrain hlam h))).intervalIntegrable (r i) (s i)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ'_int
    have hi_g : IntervalIntegrable (fun z ↦
        2 * (invDefVal hlam g (z + θ i) - invDefVal hlam h z) * invDefStrain hlam g (z + θ i))
        volume (r i) (s i) :=
      ((continuous_const.mul (((continuous_invDefVal hlam g).comp
        (continuous_id.add continuous_const)).sub (continuous_invDefVal hlam h))).mul
        ((continuous_invDefStrain hlam g).comp (continuous_id.add continuous_const)))
        |>.intervalIntegrable (r i) (s i)
    have hi_h : IntervalIntegrable (fun z ↦
        2 * (invDefVal hlam g (z + θ i) - invDefVal hlam h z) * invDefStrain hlam h z)
        volume (r i) (s i) :=
      ((continuous_const.mul (((continuous_invDefVal hlam g).comp
        (continuous_id.add continuous_const)).sub (continuous_invDefVal hlam h))).mul
        (continuous_invDefStrain hlam h)).intervalIntegrable (r i) (s i)
    have hsplit : ∫ z in (r i)..(s i), ψ' z =
        (∫ z in (r i)..(s i),
          2 * (invDefVal hlam g (z + θ i) - invDefVal hlam h z) *
            invDefStrain hlam g (z + θ i)) -
        2 * ∫ z in (r i)..(s i),
          (invDefVal hlam g (z + θ i) - invDefVal hlam h z) * invDefStrain hlam h z := by
      have hsub := intervalIntegral.integral_sub hi_g hi_h
      have hc : ∫ z in (r i)..(s i), ψ' z =
          ∫ z in (r i)..(s i),
            (2 * (invDefVal hlam g (z + θ i) - invDefVal hlam h z) *
              invDefStrain hlam g (z + θ i) -
              2 * (invDefVal hlam g (z + θ i) - invDefVal hlam h z) *
                invDefStrain hlam h z) :=
        intervalIntegral.integral_congr fun z _ ↦ by dsimp [ψ']; ring
      have hc2 : ∫ z in (r i)..(s i),
            2 * (invDefVal hlam g (z + θ i) - invDefVal hlam h z) * invDefStrain hlam h z =
          2 * ∫ z in (r i)..(s i),
            (invDefVal hlam g (z + θ i) - invDefVal hlam h z) * invDefStrain hlam h z := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun z _ ↦ by ring
      rw [hc, hsub, hc2]
    dsimp only [φ₁, φ₃, ψ] at hftc ⊢; linarith
  have hcomb := (((hasDerivAt_const (θ i) c₀).add hd_p1).add hd_p2_raw.2).sub hd_p3
  rw [zero_add, hcancel] at hcomb
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [hθi_ball] with τ hτ
  exact hrewrite τ hτ

end MultiTranslation

end Papers.arxiv_2512_04479

end
