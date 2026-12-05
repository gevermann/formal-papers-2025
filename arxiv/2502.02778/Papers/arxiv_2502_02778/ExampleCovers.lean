module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Martínez-Montejano, Héctor Méndez,
   Yajaida N. Velázquez-Inzunza, "The hyperspace {\omega}(f) when f is a transitive dendrite
   mapping", arXiv:2502.02778, https://arxiv.org/abs/2502.02778v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02778.ExampleItin

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Non-Dyadic Cut-Point Closed Covers and Cone Coverings on $D_\infty$

This module develops the non-dyadic real density lemma and the closed cut-point decompositions
along beams of `DInfty`:

- `Papers.arxiv_2502_02778.exists_non_dyadic_in_Ioo`: every nonempty open real interval
  contains a non-dyadic point avoiding `Set.range dyadicSeq`.
- `Papers.arxiv_2502_02778.aboveClosed`, `Papers.arxiv_2502_02778.belowConePart`,
  `Papers.arxiv_2502_02778.belowClosed`, `Papers.arxiv_2502_02778.midClosed`,
  `Papers.arxiv_2502_02778.midCutClosed`: closed covers separating $D_\infty$ at any non-dyadic
  beam point `(beamAt p n).point t`, together with their closedness, intersection, covering,
  and connectedness identities inside `DInftySet`.
- `Papers.arxiv_2502_02778.DInftySet_inter_starCone_subset_iUnion_beamCone` and
  `Papers.arxiv_2502_02778.DInftySet_inter_beamCone_subset_coneCov`: closed beam/child-sector
  covering relations for $D_\infty$.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Section 4 dendrite topology of $D_\infty$ (`main.tex:397-490`):
  `Papers.arxiv_2502_02778.aboveClosed`, `Papers.arxiv_2502_02778.belowClosed`,
  `Papers.arxiv_2502_02778.midClosed`, `Papers.arxiv_2502_02778.midCutClosed`,
  `Papers.arxiv_2502_02778.DInftySet_inter_starCone_subset_iUnion_beamCone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace

section NonDyadicDensity

/-- Every nonempty open interval `(a, b)` contains a real point avoiding `Set.range dyadicSeq`. -/
lemma exists_non_dyadic_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, t ∉ Set.range dyadicSeq := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (b - a) / 2 by linarith)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let m : ℤ := Int.floor (a * (2 : ℝ) ^ k) + 1
  let t : ℝ := (3 * (m : ℝ) + 1) / (3 * (2 : ℝ) ^ k)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm_gt : a * (2 : ℝ) ^ k < m := by
    dsimp [m]
    push_cast
    exact Int.lt_floor_add_one _
  have hm_le : (m : ℝ) ≤ a * (2 : ℝ) ^ k + 1 := by
    dsimp [m]
    push_cast
    linarith [Int.floor_le (a * (2 : ℝ) ^ k)]
  have ha_lt : a < t := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have ht_lt : t < b := by
    have hpow : (1 : ℝ) / (2 : ℝ) ^ k < (b - a) / 2 := by
      simpa [one_div, inv_pow] using hk
    have h1 : t ≤ a + 4 / (3 * (2 : ℝ) ^ k) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : a * (3 * (2 : ℝ) ^ k) + 4 = (a + 4 / (3 * (2 : ℝ) ^ k)) * (3 * (2 : ℝ) ^ k) := by
        field_simp
      linarith
    have h2 : 4 / (3 * (2 : ℝ) ^ k) < b - a := by
      have hmul : (4 : ℝ) / (3 * (2 : ℝ) ^ k) = (4 / 3 : ℝ) * (1 / (2 : ℝ) ^ k) := by ring
      have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
      linarith
    linarith
  refine ⟨t, ⟨ha_lt, ht_lt⟩, ?_⟩
  rintro ⟨i, hi⟩
  rw [dyadicSeq_def] at hi
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ dyadicExp i := by positivity
  have hmulR : (dyadicOddNum i : ℝ) * (3 * (2 : ℝ) ^ k) =
      (3 * (m : ℝ) + 1) * (2 : ℝ) ^ dyadicExp i := by
    have hdiv := congrArg (· * ((2 : ℝ) ^ dyadicExp i * (3 * (2 : ℝ) ^ k))) hi
    have he1 : (dyadicOddNum i : ℝ) / (2 : ℝ) ^ dyadicExp i *
        ((2 : ℝ) ^ dyadicExp i * (3 * (2 : ℝ) ^ k)) =
        (dyadicOddNum i : ℝ) * (3 * (2 : ℝ) ^ k) := by
      field_simp
    have he2 : t * ((2 : ℝ) ^ dyadicExp i * (3 * (2 : ℝ) ^ k)) =
        (3 * (m : ℝ) + 1) * (2 : ℝ) ^ dyadicExp i := by
      dsimp [t]
      field_simp
    linarith
  have hint : (dyadicOddNum i : ℤ) * (3 * (2 : ℤ) ^ k) =
      (3 * m + 1) * (2 : ℤ) ^ dyadicExp i := by
    exact_mod_cast hmulR
  have hdvd : (3 : ℤ) ∣ (3 * m + 1) * (2 : ℤ) ^ dyadicExp i :=
    ⟨(dyadicOddNum i : ℤ) * (2 : ℤ) ^ k, by linarith⟩
  have hno : ∀ e : ℕ, ¬ ((3 : ℤ) ∣ (3 * m + 1) * (2 : ℤ) ^ e) := by
    intro e
    induction e with
    | zero =>
      rintro ⟨q, hq⟩
      omega
    | succ e ih =>
      rintro ⟨q, hq⟩
      rw [pow_succ, ← mul_assoc] at hq
      exact ih ⟨2 * q - (3 * m + 1) * (2 : ℤ) ^ e, by linarith⟩
  exact hno (dyadicExp i) hdvd

end NonDyadicDensity

section CutPointClosedCovers

/-- Closed upper part along beam `(p, n)` from coordinate `t` to `1`, together with all
child cones centered strictly above `t`. -/
noncomputable def aboveClosed (p : List (ℕ × ℕ)) (n : ℕ) (t : ℝ) : Set Plane :=
  (beamAt p n).point '' Set.Icc t 1 ∪
    ⋃ (i : ℕ), ⋃ (_ : t < dyadicSeq i), starCone (p ++ [(n, i)])

/-- Closed lower beam part along beam `(p, n)` from `0` to `t`, together with all
child cones centered strictly below `t`. -/
noncomputable def belowConePart (p : List (ℕ × ℕ)) (n : ℕ) (t : ℝ) : Set Plane :=
  (beamAt p n).point '' Set.Icc 0 t ∪
    ⋃ (i : ℕ), ⋃ (_ : dyadicSeq i < t), starCone (p ++ [(n, i)])

/-- Full closed lower set separating `DInfty` below coordinate `t` along beam `(p, n)`. -/
noncomputable def belowClosed (p : List (ℕ × ℕ)) (n : ℕ) (t : ℝ) : Set Plane :=
  closure (DUnionSet \ (beamAt p n).cone) ∪ belowConePart p n t

/-- Closed middle slice along beam `(p, n)` between `t₁` and `t₂`, together with all
child cones centered strictly between `t₁` and `t₂`. -/
noncomputable def midClosed (p : List (ℕ × ℕ)) (n : ℕ) (t₁ t₂ : ℝ) : Set Plane :=
  (beamAt p n).point '' Set.Icc t₁ t₂ ∪
    ⋃ (i : ℕ), ⋃ (_ : t₁ < dyadicSeq i ∧ dyadicSeq i < t₂), starCone (p ++ [(n, i)])

/-- Closed middle slice along beam `(p, n)` between `t₁` and `t₂`, omitting child cone `i₀`. -/
noncomputable def midCutClosed (p : List (ℕ × ℕ)) (n : ℕ) (t₁ t₂ : ℝ) (i₀ : ℕ) : Set Plane :=
  (beamAt p n).point '' Set.Icc t₁ t₂ ∪
    ⋃ (i : ℕ), ⋃ (_ : t₁ < dyadicSeq i ∧ dyadicSeq i < t₂ ∧ i ≠ i₀), starCone (p ++ [(n, i)])

lemma aboveClosed_def (p : List (ℕ × ℕ)) (n : ℕ) (t : ℝ) :
    aboveClosed p n t = (beamAt p n).point '' Set.Icc t 1 ∪
      ⋃ (i : ℕ), ⋃ (_ : t < dyadicSeq i), starCone (p ++ [(n, i)]) :=
  (rfl)

@[simp, grind =]
lemma mem_aboveClosed_iff {p : List (ℕ × ℕ)} {n : ℕ} {t : ℝ} {z : Plane} :
    z ∈ aboveClosed p n t ↔ z ∈ (beamAt p n).point '' Set.Icc t 1 ∨
      ∃ i : ℕ, t < dyadicSeq i ∧ z ∈ starCone (p ++ [(n, i)]) := by
  rw [aboveClosed_def, mem_union, mem_iUnion]
  simp only [mem_iUnion, exists_prop]

lemma belowConePart_def (p : List (ℕ × ℕ)) (n : ℕ) (t : ℝ) :
    belowConePart p n t = (beamAt p n).point '' Set.Icc 0 t ∪
      ⋃ (i : ℕ), ⋃ (_ : dyadicSeq i < t), starCone (p ++ [(n, i)]) :=
  (rfl)

@[simp, grind =]
lemma mem_belowConePart_iff {p : List (ℕ × ℕ)} {n : ℕ} {t : ℝ} {z : Plane} :
    z ∈ belowConePart p n t ↔ z ∈ (beamAt p n).point '' Set.Icc 0 t ∨
      ∃ i : ℕ, dyadicSeq i < t ∧ z ∈ starCone (p ++ [(n, i)]) := by
  rw [belowConePart_def, mem_union, mem_iUnion]
  simp only [mem_iUnion, exists_prop]

lemma belowClosed_def (p : List (ℕ × ℕ)) (n : ℕ) (t : ℝ) :
    belowClosed p n t = closure (DUnionSet \ (beamAt p n).cone) ∪ belowConePart p n t :=
  (rfl)

@[simp, grind =]
lemma mem_belowClosed_iff {p : List (ℕ × ℕ)} {n : ℕ} {t : ℝ} {z : Plane} :
    z ∈ belowClosed p n t ↔
      z ∈ closure (DUnionSet \ (beamAt p n).cone) ∨ z ∈ belowConePart p n t := by
  rw [belowClosed_def, mem_union]

lemma midClosed_def (p : List (ℕ × ℕ)) (n : ℕ) (t₁ t₂ : ℝ) :
    midClosed p n t₁ t₂ = (beamAt p n).point '' Set.Icc t₁ t₂ ∪
      ⋃ (i : ℕ), ⋃ (_ : t₁ < dyadicSeq i ∧ dyadicSeq i < t₂), starCone (p ++ [(n, i)]) :=
  (rfl)

@[simp, grind =]
lemma mem_midClosed_iff {p : List (ℕ × ℕ)} {n : ℕ} {t₁ t₂ : ℝ} {z : Plane} :
    z ∈ midClosed p n t₁ t₂ ↔ z ∈ (beamAt p n).point '' Set.Icc t₁ t₂ ∨
      ∃ i : ℕ, (t₁ < dyadicSeq i ∧ dyadicSeq i < t₂) ∧ z ∈ starCone (p ++ [(n, i)]) := by
  rw [midClosed_def, mem_union, mem_iUnion]
  simp only [mem_iUnion, exists_prop]

lemma midCutClosed_def (p : List (ℕ × ℕ)) (n : ℕ) (t₁ t₂ : ℝ) (i₀ : ℕ) :
    midCutClosed p n t₁ t₂ i₀ = (beamAt p n).point '' Set.Icc t₁ t₂ ∪
      ⋃ (i : ℕ), ⋃ (_ : t₁ < dyadicSeq i ∧ dyadicSeq i < t₂ ∧ i ≠ i₀),
        starCone (p ++ [(n, i)]) :=
  (rfl)

@[simp, grind =]
lemma mem_midCutClosed_iff {p : List (ℕ × ℕ)} {n : ℕ} {t₁ t₂ : ℝ} {i₀ : ℕ} {z : Plane} :
    z ∈ midCutClosed p n t₁ t₂ i₀ ↔ z ∈ (beamAt p n).point '' Set.Icc t₁ t₂ ∨
      ∃ i : ℕ, (t₁ < dyadicSeq i ∧ dyadicSeq i < t₂ ∧ i ≠ i₀) ∧
        z ∈ starCone (p ++ [(n, i)]) := by
  rw [midCutClosed_def, mem_union, mem_iUnion]
  simp only [mem_iUnion, exists_prop]

private lemma tendsto_two_mul_childRad (p : List (ℕ × ℕ)) (n : ℕ) :
    Tendsto (fun i : ℕ ↦ 2 * (beamAt p n).childRad i) atTop (nhds 0) := by
  have hpow : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun i : ℕ ↦ ((1 / 4 : ℝ) * (beamAt p n).len) * (1 / 2 : ℝ) ^ i)
      atTop (nhds (((1 / 4 : ℝ) * (beamAt p n).len) * 0)) :=
    tendsto_const_nhds.mul hpow
  rw [mul_zero] at hmul
  refine squeeze_zero (fun i ↦ mul_nonneg (by norm_num) ((beamAt p n).childRad_pos i).le)
    (fun i ↦ ?_) hmul
  have hr1 := (beamAt p n).childRad_le_half_pow i
  linarith

private lemma isClosed_point_image_Icc_union_pred (p : List (ℕ × ℕ)) (n : ℕ)
    {a b : ℝ} (hab : a ≤ b)
    (P : ℕ → Prop) (hP_mem : ∀ i, P i → dyadicSeq i ∈ Set.Icc a b) :
    IsClosed ((beamAt p n).point '' Set.Icc a b ∪
      ⋃ (i : ℕ), ⋃ (_ : P i), starCone (p ++ [(n, i)])) := by
  classical
  let A : Set Plane := (beamAt p n).point '' Set.Icc a b
  have hA_closed : IsClosed A :=
    (isCompact_Icc.image (beamAt p n).continuous_point).isClosed
  have hba : (beamAt p n).point a ∈ A := ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  have heq : A ∪ ⋃ (i : ℕ), ⋃ (_ : P i), starCone (p ++ [(n, i)]) =
      A ∪ ⋃ i : ℕ, (if P i then starCone (p ++ [(n, i)]) else {(beamAt p n).point a}) := by
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hz | ⟨i, hi, hzi⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨i, by simp only [hi, ↓reduceIte]; exact hzi⟩
    · rintro (hz | ⟨i, hzi⟩)
      · exact Or.inl hz
      · by_cases hi : P i
        · simp only [hi, ↓reduceIte] at hzi
          exact Or.inr ⟨i, hi, hzi⟩
        · simp only [hi, ↓reduceIte, mem_singleton_iff] at hzi
          exact Or.inl (hzi ▸ hba)
  rw [heq]
  refine isClosed_union_of_dist_tendsto hA_closed
    (fun i ↦ by split_ifs <;> [exact starCone_isClosed _; exact isClosed_singleton])
    (tendsto_two_mul_childRad p n) fun i z hz ↦ ?_
  by_cases hi : P i
  · simp only [hi, ↓reduceIte] at hz
    rw [starCone_append_singleton] at hz
    refine ⟨(beamAt p n).childCenter i,
      ⟨dyadicSeq i, hP_mem i hi, (Beam.childCenter_def _ _).symm⟩, ?_⟩
    have hcb := ((beamAt p n).childSector i).cone_subset_closedBall hz
    rw [Beam.childSector_base, Beam.childSector_len] at hcb
    exact Metric.mem_closedBall.mp hcb
  · simp only [hi, ↓reduceIte, mem_singleton_iff] at hz
    have hpos := (beamAt p n).childRad_pos i
    exact ⟨(beamAt p n).point a, hba, by rw [hz, dist_self]; positivity⟩

lemma isClosed_aboveClosed (p : List (ℕ × ℕ)) (n : ℕ) {t : ℝ} (ht1 : t ≤ 1) :
    IsClosed (aboveClosed p n t) :=
  isClosed_point_image_Icc_union_pred p n ht1 (fun i ↦ t < dyadicSeq i)
    fun i hi ↦ ⟨hi.le, (dyadicSeq_lt_one i).le⟩

lemma isClosed_belowConePart (p : List (ℕ × ℕ)) (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    IsClosed (belowConePart p n t) :=
  isClosed_point_image_Icc_union_pred p n ht0 (fun i ↦ dyadicSeq i < t)
    fun i hi ↦ ⟨(dyadicSeq_pos i).le, hi.le⟩

lemma isClosed_belowClosed (p : List (ℕ × ℕ)) (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    IsClosed (belowClosed p n t) :=
  isClosed_closure.union (isClosed_belowConePart p n ht0)

lemma isClosed_midClosed (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) :
    IsClosed (midClosed p n t₁ t₂) :=
  isClosed_point_image_Icc_union_pred p n ht₁₂
    (fun i ↦ t₁ < dyadicSeq i ∧ dyadicSeq i < t₂)
    fun _ hi ↦ ⟨hi.1.le, hi.2.le⟩

lemma isClosed_midCutClosed (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (i₀ : ℕ) :
    IsClosed (midCutClosed p n t₁ t₂ i₀) :=
  isClosed_point_image_Icc_union_pred p n ht₁₂
    (fun i ↦ t₁ < dyadicSeq i ∧ dyadicSeq i < t₂ ∧ i ≠ i₀)
    fun _ hi ↦ ⟨hi.1.le, hi.2.1.le⟩

lemma aboveClosed_subset_beamCone (p : List (ℕ × ℕ)) (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    aboveClosed p n t ⊆ (beamAt p n).cone := by
  rintro z (⟨s, hs, rfl⟩ | hz)
  · exact (beamAt p n).segment_subset_cone
      ((beamAt p n).point_mem_segment ⟨ht0.trans hs.1, hs.2⟩)
  · obtain ⟨i, -, hzi⟩ := mem_iUnion₂.mp hz
    exact starCone_cons_subset_cone p n i hzi

lemma belowConePart_subset_beamCone (p : List (ℕ × ℕ)) (n : ℕ) {t : ℝ} (ht1 : t ≤ 1) :
    belowConePart p n t ⊆ (beamAt p n).cone := by
  rintro z (⟨s, hs, rfl⟩ | hz)
  · exact (beamAt p n).segment_subset_cone
      ((beamAt p n).point_mem_segment ⟨hs.1, hs.2.trans ht1⟩)
  · obtain ⟨i, -, hzi⟩ := mem_iUnion₂.mp hz
    exact starCone_cons_subset_cone p n i hzi

lemma midClosed_subset_beamCone (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁)
    (ht₂1 : t₂ ≤ 1) : midClosed p n t₁ t₂ ⊆ (beamAt p n).cone := by
  rintro z (⟨s, hs, rfl⟩ | hz)
  · exact (beamAt p n).segment_subset_cone
      ((beamAt p n).point_mem_segment ⟨ht₁0.trans hs.1, hs.2.trans ht₂1⟩)
  · obtain ⟨i, -, hzi⟩ := mem_iUnion₂.mp hz
    exact starCone_cons_subset_cone p n i hzi

lemma midCutClosed_subset_midClosed (p : List (ℕ × ℕ)) (n : ℕ) (t₁ t₂ : ℝ) (i₀ : ℕ) :
    midCutClosed p n t₁ t₂ i₀ ⊆ midClosed p n t₁ t₂ := by
  rintro z (hz | hz)
  · exact Or.inl hz
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    exact Or.inr (mem_iUnion₂.mpr ⟨i, ⟨hi.1, hi.2.1⟩, hzi⟩)

lemma starCenter_notMem_aboveClosed (p : List (ℕ × ℕ)) (n : ℕ) {t : ℝ} (ht0 : 0 < t) :
    starCenter p ∉ aboveClosed p n t := by
  rintro (⟨s, hs, hs_eq⟩ | hz)
  · rw [← beamAt_base_eq_starCenter p n, ← (beamAt p n).point_zero] at hs_eq
    have h0 : s = 0 := (beamAt p n).point_injective hs_eq
    linarith [hs.1]
  · obtain ⟨i, -, hzi⟩ := mem_iUnion₂.mp hz
    exact starCenter_notMem_starCone_append p (n, i) [] hzi

lemma starCenter_notMem_midClosed (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ} (ht₁0 : 0 < t₁) :
    starCenter p ∉ midClosed p n t₁ t₂ := by
  rintro (⟨s, hs, hs_eq⟩ | hz)
  · rw [← beamAt_base_eq_starCenter p n, ← (beamAt p n).point_zero] at hs_eq
    have h0 : s = 0 := (beamAt p n).point_injective hs_eq
    linarith [hs.1]
  · obtain ⟨i, -, hzi⟩ := mem_iUnion₂.mp hz
    exact starCenter_notMem_starCone_append p (n, i) [] hzi

private lemma pred_above_inter_pred_below_empty (p : List (ℕ × ℕ)) (n : ℕ)
    {P Q : ℕ → Prop} (hPQ : ∀ i j, P i → Q j → i ≠ j)
    (P_seg Q_seg : Set ℝ) (hP_sub : P_seg ⊆ Set.Icc (0 : ℝ) 1)
    (hQ_sub : Q_seg ⊆ Set.Icc (0 : ℝ) 1)
    (hP_not : ∀ i, P i → dyadicSeq i ∉ Q_seg)
    (hQ_not : ∀ j, Q j → dyadicSeq j ∉ P_seg) :
    ((beamAt p n).point '' P_seg ∪ ⋃ i, ⋃ (_ : P i), starCone (p ++ [(n, i)])) ∩
      ((beamAt p n).point '' Q_seg ∪ ⋃ j, ⋃ (_ : Q j), starCone (p ++ [(n, j)])) ⊆
      (beamAt p n).point '' (P_seg ∩ Q_seg) := by
  rintro z ⟨hzP, hzQ⟩
  rcases hzP with ⟨s, hs, rfl⟩ | hzP
  · rcases hzQ with ⟨s', hs', hs_eq⟩ | hzQ
    · obtain hss' := (beamAt p n).point_injective hs_eq
      exact ⟨s, ⟨hs, hss' ▸ hs'⟩, rfl⟩
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hzQ
      have hinter := starCone_inter_beamAt_segment_eq_singleton p n j
      have hseg := (beamAt p n).point_mem_segment (hP_sub hs)
      have hpt : (beamAt p n).point s = starCenter (p ++ [(n, j)]) :=
        mem_singleton_iff.mp (hinter ▸ ⟨hzj, hseg⟩)
      rw [starCenter_append_singleton, Beam.childCenter_def] at hpt
      have hseq : s = dyadicSeq j := (beamAt p n).point_injective hpt
      exact absurd (hseq ▸ hs) (hQ_not j hj)
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hzP
    rcases hzQ with ⟨s', hs', rfl⟩ | hzQ
    · have hinter := starCone_inter_beamAt_segment_eq_singleton p n i
      have hseg := (beamAt p n).point_mem_segment (hQ_sub hs')
      have hpt : (beamAt p n).point s' = starCenter (p ++ [(n, i)]) :=
        mem_singleton_iff.mp (hinter ▸ ⟨hzi, hseg⟩)
      rw [starCenter_append_singleton, Beam.childCenter_def] at hpt
      have hseq : s' = dyadicSeq i := (beamAt p n).point_injective hpt
      exact absurd (hseq ▸ hs') (hP_not i hi)
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hzQ
      have hij : i ≠ j := hPQ i j hi hj
      rw [starCone_append_singleton] at hzi hzj
      exact absurd hzj (disjoint_left.mp ((beamAt p n).childSector_cone_disjoint hij) hzi)

lemma aboveClosed_inter_belowClosed (p : List (ℕ × ℕ)) (n : ℕ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    aboveClosed p n t ∩ belowClosed p n t = {(beamAt p n).point t} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨Or.inl ⟨t, ⟨le_rfl, ht1⟩, rfl⟩, Or.inr (Or.inl ⟨t, ⟨ht0.le, le_rfl⟩, rfl⟩)⟩)
  rintro z ⟨hzA, hz_cl | hzB⟩
  · have hz_ctr : z = starCenter p :=
      mem_singleton_iff.mp (closure_DUnionSet_sdiff_beamCone_inter p n
        ⟨hz_cl, aboveClosed_subset_beamCone p n ht0.le hzA⟩)
    exact absurd (hz_ctr ▸ hzA) (starCenter_notMem_aboveClosed p n ht0)
  · have hsub := pred_above_inter_pred_below_empty p n
      (P := fun i ↦ t < dyadicSeq i) (Q := fun j ↦ dyadicSeq j < t)
      (fun i j hi hj heq ↦ by linarith [heq ▸ hi])
      (Set.Icc t 1) (Set.Icc 0 t)
      (fun _ h ↦ ⟨ht0.le.trans h.1, h.2⟩) (fun _ h ↦ ⟨h.1, h.2.trans ht1⟩)
      (fun _ hi h ↦ absurd h.2 (not_le.mpr hi))
      (fun _ hj h ↦ absurd h.1 (not_le.mpr hj))
      ⟨hzA, hzB⟩
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hsub
    have hst : s = t := le_antisymm hs2.2 hs1.1
    simp [hst]

lemma midClosed_inter_belowClosed (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    midClosed p n t₁ t₂ ∩ belowClosed p n t₁ = {(beamAt p n).point t₁} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨Or.inl ⟨t₁, ⟨le_rfl, ht₁₂⟩, rfl⟩, Or.inr (Or.inl ⟨t₁, ⟨ht₁0.le, le_rfl⟩, rfl⟩)⟩)
  rintro z ⟨hzM, hz_cl | hzB⟩
  · have hz_ctr : z = starCenter p :=
      mem_singleton_iff.mp (closure_DUnionSet_sdiff_beamCone_inter p n
        ⟨hz_cl, midClosed_subset_beamCone p n ht₁0.le ht₂1 hzM⟩)
    exact absurd (hz_ctr ▸ hzM) (starCenter_notMem_midClosed p n ht₁0)
  · have hsub := pred_above_inter_pred_below_empty p n
      (P := fun i ↦ t₁ < dyadicSeq i ∧ dyadicSeq i < t₂) (Q := fun j ↦ dyadicSeq j < t₁)
      (fun i j hi hj heq ↦ by linarith [heq ▸ hi.1])
      (Set.Icc t₁ t₂) (Set.Icc 0 t₁)
      (fun _ h ↦ ⟨ht₁0.le.trans h.1, h.2.trans ht₂1⟩)
      (fun _ h ↦ ⟨h.1, h.2.trans (ht₁₂.trans ht₂1)⟩)
      (fun _ hi h ↦ absurd h.2 (not_le.mpr hi.1))
      (fun _ hj h ↦ absurd h.1 (not_le.mpr hj))
      ⟨hzM, hzB⟩
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hsub
    simp [le_antisymm hs2.2 hs1.1]

lemma midClosed_inter_aboveClosed (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    midClosed p n t₁ t₂ ∩ aboveClosed p n t₂ = {(beamAt p n).point t₂} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨Or.inl ⟨t₂, ⟨ht₁₂, le_rfl⟩, rfl⟩, Or.inl ⟨t₂, ⟨le_rfl, ht₂1⟩, rfl⟩⟩)
  intro z hz
  have hsub := pred_above_inter_pred_below_empty p n
    (P := fun i ↦ t₁ < dyadicSeq i ∧ dyadicSeq i < t₂) (Q := fun j ↦ t₂ < dyadicSeq j)
    (fun i j hi hj heq ↦ by linarith [heq ▸ hi.2])
    (Set.Icc t₁ t₂) (Set.Icc t₂ 1)
    (fun _ h ↦ ⟨ht₁0.trans h.1, h.2.trans ht₂1⟩) (fun _ h ↦ ⟨ht₁0.trans (ht₁₂.trans h.1), h.2⟩)
    (fun _ hi h ↦ absurd h.1 (not_le.mpr hi.2))
    (fun _ hj h ↦ absurd h.2 (not_le.mpr hj))
    hz
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hsub
  simp [le_antisymm hs1.2 hs2.1]

lemma belowClosed_inter_aboveClosed_disjoint (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂1 : t₂ ≤ 1) :
    Disjoint (belowClosed p n t₁) (aboveClosed p n t₂) := by
  rw [disjoint_left]
  rintro z (hz_cl | hzB) hzA
  · have hz_ctr : z = starCenter p :=
      mem_singleton_iff.mp (closure_DUnionSet_sdiff_beamCone_inter p n
        ⟨hz_cl, aboveClosed_subset_beamCone p n (ht₁0.trans ht₁₂.le) hzA⟩)
    exact starCenter_notMem_aboveClosed p n (lt_of_le_of_lt ht₁0 ht₁₂) (hz_ctr ▸ hzA)
  · have hsub := pred_above_inter_pred_below_empty p n
      (P := fun i ↦ dyadicSeq i < t₁) (Q := fun j ↦ t₂ < dyadicSeq j)
      (fun i j hi hj heq ↦ by linarith [heq ▸ hi])
      (Set.Icc 0 t₁) (Set.Icc t₂ 1)
      (fun _ h ↦ ⟨h.1, h.2.trans (ht₁₂.le.trans ht₂1)⟩)
      (fun _ h ↦ ⟨ht₁0.trans (ht₁₂.le.trans h.1), h.2⟩)
      (fun _ hi h ↦ absurd h.1 (not_le.mpr (hi.trans ht₁₂)))
      (fun _ hj h ↦ absurd h.2 (not_le.mpr (ht₁₂.trans hj)))
      ⟨hzB, hzA⟩
    obtain ⟨s, ⟨hs1, hs2⟩, -⟩ := hsub
    linarith [hs1.2, hs2.1]

lemma starCone_inter_midCutClosed (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (_ht₁₂ : t₁ ≤ t₂) (ht₂1 : t₂ ≤ 1) (i₀ : ℕ)
    (hi₀ : t₁ < dyadicSeq i₀ ∧ dyadicSeq i₀ < t₂) :
    starCone (p ++ [(n, i₀)]) ∩ midCutClosed p n t₁ t₂ i₀ = {starCenter (p ++ [(n, i₀)])} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨starCenter_mem_starCone _, Or.inl ⟨dyadicSeq i₀, ⟨hi₀.1.le, hi₀.2.le⟩,
      by rw [starCenter_append_singleton, Beam.childCenter_def]⟩⟩)
  rintro z ⟨hz_sc, ⟨s, hs, rfl⟩ | hz⟩
  · have hinter := starCone_inter_beamAt_segment_eq_singleton p n i₀
    exact hinter ▸ ⟨hz_sc, (beamAt p n).point_mem_segment ⟨ht₁0.trans hs.1, hs.2.trans ht₂1⟩⟩
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    rw [starCone_append_singleton] at hz_sc hzi
    exact absurd hzi (disjoint_left.mp ((beamAt p n).childSector_cone_disjoint hi.2.2.symm) hz_sc)

private lemma DUnionSet_inter_beamCone_subset_coneCov (p : List (ℕ × ℕ)) (n : ℕ) :
    DUnionSet ∩ (beamAt p n).cone ⊆
      (beamAt p n).segment ∪ ⋃ i : ℕ, starCone (p ++ [(n, i)]) := by
  intro z ⟨hzD, hzc⟩
  obtain ⟨q, m, hzm⟩ := mem_DUnionSet_iff.mp hzD
  by_cases hpq : p <+: q
  · obtain ⟨r, rfl⟩ := hpq
    cases r with
    | nil =>
      rw [List.append_nil] at hzm
      by_cases hmn : m = n
      · exact Or.inl (hmn ▸ hzm)
      · have hctr : z = starCenter p :=
          mem_singleton_iff.mp
            (beamAt_cone_inter p hmn ▸ ⟨(beamAt p m).segment_subset_cone hzm, hzc⟩)
        exact Or.inl (hctr ▸ starCenter_mem_beamAt_segment p n)
    | cons a r' =>
      by_cases han : a.1 = n
      · refine Or.inr (mem_iUnion.mpr ⟨a.2, ?_⟩)
        have h1 : z ∈ starCone ((p ++ [a]) ++ r') := by
          simpa [List.append_assoc] using beamAt_segment_subset_starCone (p ++ a :: r') m hzm
        have h2 := starCone_append_subset (p ++ [a]) r' h1
        rwa [← han, Prod.eta]
      · have h1 : z ∈ starCone (p ++ a :: r') := beamAt_segment_subset_starCone _ m hzm
        exact absurd h1
          (disjoint_left.mp (beamAt_cone_disjoint_starCone_append p (Ne.symm han)) hzc)
  · have hz_sc : z ∈ starCone p := beamAt_cone_subset_starCone p n hzc
    by_cases hqp : q <+: p
    · obtain ⟨r, rfl⟩ := hqp
      cases r with
      | nil =>
        simp only [List.append_nil] at hzm hzc ⊢
        by_cases hmn : m = n
        · exact Or.inl (hmn ▸ hzm)
        · have hctr : z = starCenter q :=
            mem_singleton_iff.mp
              (beamAt_cone_inter q hmn ▸ ⟨(beamAt q m).segment_subset_cone hzm, hzc⟩)
          exact Or.inl (hctr ▸ starCenter_mem_beamAt_segment q n)
      | cons hd tl =>
        by_cases hcond : hd.1 = m ∧ tl = []
        · rcases hcond with ⟨h1, rfl⟩
          have hinter := starCone_inter_beamAt_segment_eq_singleton q hd.1 hd.2
          have hhd : hd = (hd.1, hd.2) := Prod.eta hd
          have hz_eq : z = starCenter (q ++ [hd]) :=
            mem_singleton_iff.mp (hhd ▸ (hinter ▸ ⟨hhd.symm ▸ hz_sc, h1 ▸ hzm⟩))
          exact Or.inl (hz_eq ▸ starCenter_mem_beamAt_segment (q ++ [hd]) n)
        · have hcond' : hd.1 ≠ m ∨ tl ≠ [] := by
            by_cases h1 : hd.1 = m
            · exact Or.inr fun htl ↦ hcond ⟨h1, htl⟩
            · exact Or.inl h1
          exact absurd hzm (disjoint_left.mp (starCone_disjoint_beamAt_segment_of q m hcond') hz_sc)
    · exact absurd (beamAt_segment_subset_starCone q m hzm)
        (disjoint_left.mp (starCone_disjoint_of_incomparable hpq hqp) hz_sc)

private lemma isClosed_union_beamCone (p : List (ℕ × ℕ)) :
    IsClosed (⋃ n : ℕ, (beamAt p n).cone) := by
  have heq : (⋃ n : ℕ, (beamAt p n).cone) =
      ({starCenter p} : Set Plane) ∪ ⋃ n : ℕ, (beamAt p n).cone := by
    ext z
    simp only [mem_union, mem_singleton_iff, mem_iUnion]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h0 ↦
      ⟨0, h0 ▸ (beamAt p 0).segment_subset_cone (starCenter_mem_beamAt_segment p 0)⟩) id⟩
  rw [heq]
  have hr : Tendsto (fun n : ℕ ↦ 2 * (beamAt p n).len) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun n : ℕ ↦
        (4 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p)) * (1 / 2 : ℝ) ^ n)
        atTop (nhds ((4 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p)) * 0)) :=
      tendsto_const_nhds.mul hpow
    rw [mul_zero] at hmul
    have h4 : Tendsto (fun n : ℕ ↦ 4 * (1 / 2 : ℝ) ^ (5 * p.length + coordSum p + n))
        atTop (nhds 0) :=
      hmul.congr fun n ↦ by rw [mul_assoc, ← pow_add]
    exact squeeze_zero (fun n ↦ mul_nonneg (by norm_num) (beamAt p n).len_pos.le)
      (fun n ↦ by have hl := beamAt_len_le p n; linarith) h4
  refine isClosed_union_of_dist_tendsto isClosed_singleton (fun n ↦ (beamAt p n).isClosed_cone)
    hr fun n z hz ↦ ?_
  refine ⟨starCenter p, rfl, ?_⟩
  rw [← beamAt_base_eq_starCenter p n]
  exact Metric.mem_closedBall.mp ((beamAt p n).cone_subset_closedBall hz)

private lemma DUnionSet_inter_starCone_subset_iUnion_beamCone (p : List (ℕ × ℕ)) :
    DUnionSet ∩ starCone p ⊆ ⋃ n : ℕ, (beamAt p n).cone := by
  intro z hz
  obtain ⟨q, m, hzm⟩ := mem_DUnionSet_iff.mp hz.1
  have hzc : z ∈ starCone p := hz.2
  by_cases hpq : p <+: q
  · obtain ⟨r, rfl⟩ := hpq
    cases r with
    | nil =>
      rw [List.append_nil] at hzm
      exact mem_iUnion.mpr ⟨m, (beamAt p m).segment_subset_cone hzm⟩
    | cons a r' =>
      refine mem_iUnion.mpr ⟨a.1, ?_⟩
      have h1 : z ∈ starCone ((p ++ [a]) ++ r') := by
        simpa [List.append_assoc] using beamAt_segment_subset_starCone (p ++ a :: r') m hzm
      have h2 := starCone_append_subset (p ++ [a]) r' h1
      simpa [Prod.eta] using starCone_cons_subset_cone p a.1 a.2 h2
  · by_cases hqp : q <+: p
    · obtain ⟨r, rfl⟩ := hqp
      cases r with
      | nil =>
        simp only [List.append_nil] at hzm ⊢
        exact mem_iUnion.mpr ⟨m, (beamAt q m).segment_subset_cone hzm⟩
      | cons hd tl =>
        by_cases hcond : hd.1 = m ∧ tl = []
        · rcases hcond with ⟨h1, rfl⟩
          have hinter := starCone_inter_beamAt_segment_eq_singleton q hd.1 hd.2
          have hhd : hd = (hd.1, hd.2) := Prod.eta hd
          have hz_eq : z = starCenter (q ++ [hd]) :=
            mem_singleton_iff.mp (hhd ▸ (hinter ▸ ⟨hhd.symm ▸ hzc, h1 ▸ hzm⟩))
          exact mem_iUnion.mpr ⟨0, hz_eq ▸
            (beamAt (q ++ [hd]) 0).segment_subset_cone (starCenter_mem_beamAt_segment _ 0)⟩
        · have hcond' : hd.1 ≠ m ∨ tl ≠ [] := by
            by_cases h1 : hd.1 = m
            · exact Or.inr fun htl ↦ hcond ⟨h1, htl⟩
            · exact Or.inl h1
          exact absurd hzm (disjoint_left.mp (starCone_disjoint_beamAt_segment_of q m hcond') hzc)
    · exact absurd (beamAt_segment_subset_starCone q m hzm)
        (disjoint_left.mp (starCone_disjoint_of_incomparable hpq hqp) hzc)

lemma DInftySet_inter_starCone_subset_iUnion_beamCone (p : List (ℕ × ℕ)) :
    DInftySet ∩ starCone p ⊆ ⋃ n : ℕ, (beamAt p n).cone := by
  rw [← closure_DUnionSet_inter_starCone p]
  exact closure_minimal (DUnionSet_inter_starCone_subset_iUnion_beamCone p)
    (isClosed_union_beamCone p)

lemma DInftySet_inter_beamCone_subset_coneCov (p : List (ℕ × ℕ)) (n : ℕ) :
    DInftySet ∩ (beamAt p n).cone ⊆
      (beamAt p n).segment ∪ ⋃ i : ℕ, starCone (p ++ [(n, i)]) := by
  rw [← closure_DUnionSet_inter_beamCone p n]
  refine closure_minimal (DUnionSet_inter_beamCone_subset_coneCov p n) ?_
  have hcl := isClosed_point_image_Icc_union_pred p n zero_le_one (fun _ ↦ True)
    (fun i _ ↦ ⟨(dyadicSeq_pos i).le, (dyadicSeq_lt_one i).le⟩)
  convert hcl using 1
  ext z
  simp [Beam.segment_def]

lemma DInftySet_subset_belowClosed_union_aboveClosed (p : List (ℕ × ℕ)) (n : ℕ) {t : ℝ}
    (ht_nd : t ∉ Set.range dyadicSeq) :
    DInftySet ⊆ belowClosed p n t ∪ aboveClosed p n t := by
  intro z hzD
  have hcov : DInftySet =
      closure (DUnionSet ∩ (beamAt p n).cone) ∪ closure (DUnionSet \ (beamAt p n).cone) := by
    rw [DInftySet_def, ← closure_union]
    congr 1
    ext w
    simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
    by_cases hw : w ∈ (beamAt p n).cone <;> tauto
  have hzD' := (Set.ext_iff.mp hcov z).mp hzD
  rcases hzD' with hz_in | hz_out
  · rw [closure_DUnionSet_inter_beamCone p n] at hz_in
    rcases DInftySet_inter_beamCone_subset_coneCov p n hz_in with hz_seg | hz_sc
    · obtain ⟨s, hs, rfl⟩ := (beamAt p n).mem_segment_iff_exists.mp hz_seg
      rcases le_total s t with hst | hts
      · exact Or.inl (Or.inr (Or.inl ⟨s, ⟨hs.1, hst⟩, rfl⟩))
      · exact Or.inr (Or.inl ⟨s, ⟨hts, hs.2⟩, rfl⟩)
    · obtain ⟨i, hzi⟩ := mem_iUnion.mp hz_sc
      rcases lt_trichotomy (dyadicSeq i) t with hlt | heq | hgt
      · exact Or.inl (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, hlt, hzi⟩)))
      · exact absurd ⟨i, heq⟩ ht_nd
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, hgt, hzi⟩))
  · exact Or.inl (Or.inl hz_out)

lemma DInftySet_subset_below_mid_above (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ}
    (ht₁_nd : t₁ ∉ Set.range dyadicSeq) (ht₂_nd : t₂ ∉ Set.range dyadicSeq) :
    DInftySet ⊆ belowClosed p n t₁ ∪ midClosed p n t₁ t₂ ∪ aboveClosed p n t₂ := by
  intro z hzD
  rcases DInftySet_subset_belowClosed_union_aboveClosed p n ht₁_nd hzD with
      hz_lo | (⟨s, hs, rfl⟩ | hz_sc)
  · exact Or.inl (Or.inl hz_lo)
  · rcases le_total s t₂ with hst | hts
    · exact Or.inl (Or.inr (Or.inl ⟨s, ⟨hs.1, hst⟩, rfl⟩))
    · exact Or.inr (Or.inl ⟨s, ⟨hts, hs.2⟩, rfl⟩)
  · obtain ⟨i, hi1, hzi⟩ := mem_iUnion₂.mp hz_sc
    rcases lt_trichotomy (dyadicSeq i) t₂ with hi2 | heq | hi2
    · exact Or.inl (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, ⟨hi1, hi2⟩, hzi⟩)))
    · exact absurd ⟨i, heq⟩ ht₂_nd
    · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, hi2, hzi⟩))

lemma DInftySet_subset_below_midCut_star_above (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ}
    (ht₁_nd : t₁ ∉ Set.range dyadicSeq) (ht₂_nd : t₂ ∉ Set.range dyadicSeq) (i₀ : ℕ) :
    DInftySet ⊆ belowClosed p n t₁ ∪ midCutClosed p n t₁ t₂ i₀ ∪
      starCone (p ++ [(n, i₀)]) ∪ aboveClosed p n t₂ := by
  intro z hzD
  rcases DInftySet_subset_below_mid_above p n ht₁_nd ht₂_nd hzD with
      (hz_lo | (⟨s, hs, rfl⟩ | hz_sc)) | hz_hi
  · exact Or.inl (Or.inl (Or.inl hz_lo))
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨s, hs, rfl⟩)))
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz_sc
    by_cases hii₀ : i = i₀
    · exact Or.inl (Or.inr (hii₀ ▸ hzi))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i, ⟨hi.1, hi.2, hii₀⟩, hzi⟩))))
  · exact Or.inr hz_hi

private lemma isConnected_DInftySet_inter_seg_union_pred (p : List (ℕ × ℕ)) (n : ℕ)
    {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (P : ℕ → Prop) (hP_mem : ∀ i, P i → dyadicSeq i ∈ Set.Icc a b) :
    IsConnected (DInftySet ∩ ((beamAt p n).point '' Set.Icc a b ∪
      ⋃ (i : ℕ), ⋃ (_ : P i), starCone (p ++ [(n, i)]))) := by
  classical
  let seg : Set Plane := (beamAt p n).point '' Set.Icc a b
  have hseg_sub : seg ⊆ DInftySet := by
    rintro _ ⟨s, hs, rfl⟩
    exact DUnionSet_subset_DInftySet (beamAt_segment_subset_DUnionSet p n
      ((beamAt p n).point_mem_segment ⟨ha0.trans hs.1, hs.2.trans hb1⟩))
  have hseg_conn : IsConnected seg :=
    (isConnected_Icc hab).image (beamAt p n).point (beamAt p n).continuous_point.continuousOn
  have heq : DInftySet ∩ (seg ∪ ⋃ (i : ℕ), ⋃ (_ : P i), starCone (p ++ [(n, i)])) =
      seg ∪ ⋃ (i : ℕ), ⋃ (_ : P i), (DInftySet ∩ starCone (p ++ [(n, i)])) := by
    ext z
    simp only [mem_inter_iff, mem_union, mem_iUnion]
    constructor
    · rintro ⟨hzD, hz_seg | ⟨i, hi, hzi⟩⟩
      · exact Or.inl hz_seg
      · exact Or.inr ⟨i, hi, hzD, hzi⟩
    · rintro (hz_seg | ⟨i, hi, hzD, hzi⟩)
      · exact ⟨hseg_sub hz_seg, Or.inl hz_seg⟩
      · exact ⟨hzD, Or.inr ⟨i, hi, hzi⟩⟩
  rw [heq]
  refine ⟨⟨(beamAt p n).point a, Or.inl ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩, ?_⟩
  have hunion : seg ∪ ⋃ (i : ℕ), ⋃ (_ : P i), (DInftySet ∩ starCone (p ++ [(n, i)])) =
      ⋃ i : ℕ, (if P i then seg ∪ (DInftySet ∩ starCone (p ++ [(n, i)])) else seg) := by
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hz | ⟨i, hi, hzi⟩)
      · exact ⟨0, by split_ifs <;> [exact Or.inl hz; exact hz]⟩
      · exact ⟨i, by simp only [hi, ↓reduceIte]; exact Or.inr hzi⟩
    · rintro ⟨i, hzi⟩
      by_cases hi : P i
      · simp only [hi, ↓reduceIte] at hzi
        rcases hzi with hz | hzi
        · exact Or.inl hz
        · exact Or.inr ⟨i, hi, hzi⟩
      · simp only [hi, ↓reduceIte] at hzi
        exact Or.inl hzi
  rw [hunion]
  refine isPreconnected_iUnion ⟨(beamAt p n).point a, mem_iInter.mpr fun i ↦ ?_⟩ fun i ↦ ?_
  · split_ifs
    · exact Or.inl ⟨a, ⟨le_rfl, hab⟩, rfl⟩
    · exact ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  · by_cases hi : P i
    · simp only [hi, ↓reduceIte]
      have hsc_conn := isConnected_DInfty_inter_starCone (p ++ [(n, i)])
      refine hseg_conn.isPreconnected.union' ⟨starCenter (p ++ [(n, i)]), ?_, ?_⟩
        hsc_conn.isPreconnected
      · rw [starCenter_append_singleton, Beam.childCenter_def]
        exact ⟨dyadicSeq i, hP_mem i hi, rfl⟩
      · exact ⟨DUnionSet_subset_DInftySet (starCenter_mem_DUnionSet _), starCenter_mem_starCone _⟩
    · simp only [hi, ↓reduceIte]
      exact hseg_conn.isPreconnected

lemma isConnected_DInftySet_inter_aboveClosed (p : List (ℕ × ℕ)) (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : IsConnected (DInftySet ∩ aboveClosed p n t) :=
  isConnected_DInftySet_inter_seg_union_pred p n ht1 ht0 le_rfl (fun i ↦ t < dyadicSeq i)
    fun i hi ↦ ⟨hi.le, (dyadicSeq_lt_one i).le⟩

lemma isConnected_DInftySet_inter_belowConePart (p : List (ℕ × ℕ)) (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : IsConnected (DInftySet ∩ belowConePart p n t) :=
  isConnected_DInftySet_inter_seg_union_pred p n ht0 le_rfl ht1 (fun i ↦ dyadicSeq i < t)
    fun i hi ↦ ⟨(dyadicSeq_pos i).le, hi.le⟩

lemma isConnected_DInftySet_inter_midClosed (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂1 : t₂ ≤ 1) :
    IsConnected (DInftySet ∩ midClosed p n t₁ t₂) :=
  isConnected_DInftySet_inter_seg_union_pred p n ht₁₂ ht₁0 ht₂1
    (fun i ↦ t₁ < dyadicSeq i ∧ dyadicSeq i < t₂)
    fun _ hi ↦ ⟨hi.1.le, hi.2.le⟩

lemma isConnected_DInftySet_inter_midCutClosed (p : List (ℕ × ℕ)) (n : ℕ) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂1 : t₂ ≤ 1) (i₀ : ℕ) :
    IsConnected (DInftySet ∩ midCutClosed p n t₁ t₂ i₀) :=
  isConnected_DInftySet_inter_seg_union_pred p n ht₁₂ ht₁0 ht₂1
    (fun i ↦ t₁ < dyadicSeq i ∧ dyadicSeq i < t₂ ∧ i ≠ i₀)
    fun _ hi ↦ ⟨hi.1.le, hi.2.1.le⟩

end CutPointClosedCovers

end Papers.arxiv_2502_02778
