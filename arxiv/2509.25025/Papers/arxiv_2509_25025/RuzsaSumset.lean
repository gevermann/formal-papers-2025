module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Huixi Li, and Zihan Zhang,
   "Note on a conjecture of Sárközy on special sequences", arXiv:2509.25025,
   https://arxiv.org/abs/2509.25025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.Raikov

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Ruzsa's Multi-Fold Sumset Lemma and Circle Open-Arc Covers

This module formalizes Ruzsa's multi-fold sumset hitting lemma derived from Raikov's theorem on the
additive unit circle `UnitAddCircle = ℝ ⧸ ℤ`, together with its `(0, 1)` fractional-part
formulation and helper lemmas on open-arc projections and pullbacks for `arXiv:2509.25025` (*Note
on a conjecture of Sárközy on special sequences* by Yuchen Ding, Huixi Li, and Zihan Zhang).

## Main declarations

* `Papers.«arxiv-2509.25025».raikov_sumset_measure`,
  `Papers.«arxiv-2509.25025».raikov_sumset_measure_real`: Raikov's sumset measure inequality on
  `UnitAddCircle = ℝ ⧸ ℤ` (extended-nonnegative and real-valued forms).
* `Papers.«arxiv-2509.25025».exists_fin_sum_mem_unitAddCircle_of_isOpen`: `k`-fold sumset hitting
  lemma on `UnitAddCircle` via iterated application of Raikov's theorem.
* `Papers.«arxiv-2509.25025».exists_fin_sum_fract_mem_of_isOpen`,
  `Papers.«arxiv-2509.25025».exists_fin_sum_fract_mem_of_isOpen_witness`: `(0, 1)` fractional-part
  form of the `k`-fold sumset lemma and a concrete non-vacuity instantiation witness.
* `Papers.«arxiv-2509.25025».isOpen_coe_image_unitAddCircle`,
  `Papers.«arxiv-2509.25025».volume_coe_image_eq_of_subset_Ioo_of_isOpen`,
  `Papers.«arxiv-2509.25025».coe_unitAddCircle_eq_iff`,
  `Papers.«arxiv-2509.25025».exists_finite_open_arc_cover_subset`,
  `Papers.«arxiv-2509.25025».pullback_finset_open_arcs_eq_biUnion`: open-arc projection, measure
  preservation, compactness extraction, and `(0, 1)` interval-pullback utilities.

## Source correspondence

Corresponds to `Sarkozy-conjecture-DLZ.tex` (`arXiv:2509.25025`):

* `\label{proposition}`: `Papers.«arxiv-2509.25025».raikov_sumset_measure` and
  `Papers.«arxiv-2509.25025».raikov_sumset_measure_real` (recalling
  `MeasureTheory.min_add_innerMeasure_le_volume_add` and
  `MeasureTheory.min_real_add_innerMeasure_le_volume_real_add` from
  `PaperLib.MeasureTheory.Group.Raikov`).
* `\label{Brunn-M}`: `Papers.«arxiv-2509.25025».exists_fin_sum_mem_unitAddCircle_of_isOpen`,
  `Papers.«arxiv-2509.25025».exists_fin_sum_fract_mem_of_isOpen`, and
  `Papers.«arxiv-2509.25025».exists_fin_sum_fract_mem_of_isOpen_witness`.
* `\label{eq:new-1}` (compact-cover pullback utilities):
  `Papers.«arxiv-2509.25025».exists_finite_open_arc_cover_subset` and
  `Papers.«arxiv-2509.25025».pullback_finset_open_arcs_eq_biUnion`.

## Formalization notes

None directly in `\label{Brunn-M}`; the open-arc pullback infrastructure supports the compact
closure replacement of outer-measure finite interval covering in
`Papers.«arxiv-2509.25025».MainTheorem` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2509_25025

open scoped Pointwise

/-! ### Ruzsa's multi-fold sumset lemma on `UnitAddCircle` and `(0, 1)` -/

/-- Proposition 1 (Raikov's sumset measure inequality on `UnitAddCircle = ℝ ⧸ ℤ`,
`Sarkozy-conjecture-DLZ.tex:159-164`): for any nonempty subsets `𝒜, ℬ ⊆ UnitAddCircle`,
`min (volume 𝒜 + innerMeasure volume ℬ) 1 ≤ volume (𝒜 + ℬ)`. -/
theorem raikov_sumset_measure {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    min (MeasureTheory.volume 𝒜 + MeasureTheory.innerMeasure MeasureTheory.volume ℬ) 1 ≤
      MeasureTheory.volume (𝒜 + ℬ) :=
  MeasureTheory.min_add_innerMeasure_le_volume_add h𝒜 hℬ

/-- Real-valued form of Proposition 1 (Raikov's sumset measure inequality on
`UnitAddCircle = ℝ ⧸ ℤ`, `Sarkozy-conjecture-DLZ.tex:159-164`): for any nonempty subsets
`𝒜, ℬ ⊆ UnitAddCircle`,
`min (volume.real 𝒜 + (innerMeasure volume ℬ).toReal) 1 ≤ volume.real (𝒜 + ℬ)`. -/
theorem raikov_sumset_measure_real {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    min (MeasureTheory.volume.real 𝒜 +
        (MeasureTheory.innerMeasure MeasureTheory.volume ℬ).toReal) 1 ≤
      MeasureTheory.volume.real (𝒜 + ℬ) :=
  MeasureTheory.min_real_add_innerMeasure_le_volume_real_add h𝒜 hℬ

private def sumAddNeg (𝒜 ℬ : Set UnitAddCircle) : ℕ → Set UnitAddCircle
  | 0 => -ℬ
  | j + 1 => 𝒜 + sumAddNeg 𝒜 ℬ j

private lemma isOpen_sumAddNeg {𝒜 ℬ : Set UnitAddCircle} (hℬ : IsOpen ℬ) :
    ∀ j : ℕ, IsOpen (sumAddNeg 𝒜 ℬ j)
  | 0 => hℬ.neg
  | j + 1 => by
    have ih : IsOpen (sumAddNeg 𝒜 ℬ j) := isOpen_sumAddNeg hℬ j
    have heq : 𝒜 + sumAddNeg 𝒜 ℬ j =
        ⋃ a ∈ 𝒜, (fun x : UnitAddCircle ↦ x - a) ⁻¹' sumAddNeg 𝒜 ℬ j := by
      ext x
      simp only [Set.mem_add, Set.mem_iUnion, Set.mem_preimage, exists_prop]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha, s, hs, rfl⟩
        exact ⟨a, ha, by simpa using hs⟩
      · rintro ⟨a, ha, hx⟩
        exact ⟨a, ha, x - a, hx, add_sub_cancel a x⟩
    rw [sumAddNeg, heq]
    exact isOpen_biUnion fun a _ ↦ ih.preimage (continuous_sub_right a)

private lemma nonempty_of_volume_real_pos {X : Set UnitAddCircle}
    (hX : 0 < MeasureTheory.volume.real X) : X.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  simp [hne] at hX

private lemma nonempty_sumAddNeg {𝒜 ℬ : Set UnitAddCircle} (h𝒜 : 𝒜.Nonempty)
    (hℬ : ℬ.Nonempty) : ∀ j : ℕ, (sumAddNeg 𝒜 ℬ j).Nonempty
  | 0 => hℬ.neg
  | j + 1 => h𝒜.add (nonempty_sumAddNeg h𝒜 hℬ j)

private lemma mem_sumAddNeg_iff {𝒜 ℬ : Set UnitAddCircle} :
    ∀ (j : ℕ) (x : UnitAddCircle),
      x ∈ sumAddNeg 𝒜 ℬ j ↔
        ∃ (α : Fin j → UnitAddCircle) (b : UnitAddCircle),
          b ∈ ℬ ∧ (∀ i, α i ∈ 𝒜) ∧ x = (∑ i, α i) - b
  | 0, x => by
    simp only [sumAddNeg, Set.mem_neg, Finset.univ_eq_empty, Finset.sum_empty, zero_sub]
    refine ⟨fun hx ↦ ⟨Fin.elim0, -x, hx, fun i ↦ i.elim0, (neg_neg x).symm⟩, ?_⟩
    rintro ⟨_, b, hb, _, rfl⟩
    simpa using hb
  | j + 1, x => by
    simp only [sumAddNeg, Set.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, y, hy, rfl⟩
      obtain ⟨α', b, hb, hα', rfl⟩ := (mem_sumAddNeg_iff j y).mp hy
      refine ⟨Fin.cons a α', b, hb, Fin.cases ha hα', ?_⟩
      rw [Fin.sum_univ_succ]
      simp [Fin.cons_zero, Fin.cons_succ]
      abel
    · rintro ⟨α, b, hb, hα, rfl⟩
      refine ⟨α 0, hα 0, (∑ i : Fin j, α i.succ) - b,
        (mem_sumAddNeg_iff j _).mpr ⟨fun i ↦ α i.succ, b, hb, fun i ↦ hα i.succ, rfl⟩, ?_⟩
      rw [Fin.sum_univ_succ]
      abel

private lemma volume_real_neg_unitAddCircle (ℬ : Set UnitAddCircle) :
    MeasureTheory.volume.real (-ℬ) = MeasureTheory.volume.real ℬ := by
  simp [MeasureTheory.Measure.real]

private lemma min_mul_add_le_volume_real_sumAddNeg {𝒜 ℬ : Set UnitAddCircle}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (hℬ_open : IsOpen ℬ) :
    ∀ j : ℕ,
      min ((j : ℝ) * MeasureTheory.volume.real 𝒜 + MeasureTheory.volume.real ℬ) 1 ≤
        MeasureTheory.volume.real (sumAddNeg 𝒜 ℬ j)
  | 0 => by
    simp only [Nat.cast_zero, zero_mul, zero_add, sumAddNeg, volume_real_neg_unitAddCircle]
    exact min_le_left _ _
  | j + 1 => by
    have ih := min_mul_add_le_volume_real_sumAddNeg h𝒜 hℬ hℬ_open j
    have hne := nonempty_sumAddNeg h𝒜 hℬ j
    have hm : MeasurableSet (sumAddNeg 𝒜 ℬ j) :=
      (isOpen_sumAddNeg (𝒜 := 𝒜) hℬ_open j).measurableSet
    have hstep := MeasureTheory.min_real_add_le_volume_real_add_of_measurableSet h𝒜 hne hm
    have h𝒜_nn : 0 ≤ MeasureTheory.volume.real 𝒜 := MeasureTheory.measureReal_nonneg
    have hle_min :
        min (((j + 1 : ℕ) : ℝ) * MeasureTheory.volume.real 𝒜 + MeasureTheory.volume.real ℬ) 1 ≤
          min (MeasureTheory.volume.real 𝒜 + MeasureTheory.volume.real (sumAddNeg 𝒜 ℬ j)) 1 := by
      rcases le_total ((j : ℝ) * MeasureTheory.volume.real 𝒜 + MeasureTheory.volume.real ℬ) 1 with
          hle | hge
      · rw [min_eq_left hle] at ih
        refine min_le_min_right 1 ?_
        push_cast
        linarith
      · rw [min_eq_right hge] at ih
        have h1 : 1 ≤ MeasureTheory.volume.real 𝒜 + MeasureTheory.volume.real (sumAddNeg 𝒜 ℬ j) :=
          by linarith
        rw [min_eq_right h1]
        exact min_le_right _ _
    exact hle_min.trans hstep

/-- Circle form of Ruzsa's multi-fold sumset lemma derived from Raikov's theorem: for `k ≥ 2`,
`0 < β < 1`, and subsets `𝒜, ℬ ⊆ UnitAddCircle` with `ℬ` open, `β / k < volume.real 𝒜`, and
`1 - β ≤ volume.real ℬ`, there exist `α₁, ..., αₖ ∈ 𝒜` such that `α₁ + ... + αₖ ∈ ℬ`. -/
theorem exists_fin_sum_mem_unitAddCircle_of_isOpen
    {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {𝒜 ℬ : Set UnitAddCircle} (h𝒜 : β / (k : ℝ) < MeasureTheory.volume.real 𝒜)
    (hℬ_open : IsOpen ℬ) (hℬ : 1 - β ≤ MeasureTheory.volume.real ℬ) :
    ∃ α : Fin k → UnitAddCircle, (∀ i, α i ∈ 𝒜) ∧ ∑ i, α i ∈ ℬ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h𝒜_pos : 0 < MeasureTheory.volume.real 𝒜 := lt_trans (div_pos hβ0 hk_pos) h𝒜
  have hℬ_pos : 0 < MeasureTheory.volume.real ℬ := lt_of_lt_of_le (sub_pos.mpr hβ1) hℬ
  have h𝒜_ne : 𝒜.Nonempty := nonempty_of_volume_real_pos h𝒜_pos
  have hℬ_ne : ℬ.Nonempty := nonempty_of_volume_real_pos hℬ_pos
  by_contra hnot
  have h0_not : (0 : UnitAddCircle) ∉ sumAddNeg 𝒜 ℬ k := by
    intro h0
    obtain ⟨α, b, hb, hα, heq⟩ := (mem_sumAddNeg_iff k 0).mp h0
    have hsum_eq : ∑ i, α i = b := sub_eq_zero.mp heq.symm
    exact hnot ⟨α, hα, hsum_eq ▸ hb⟩
  have hk_eq : k = (k - 1) + 1 := by omega
  have hneg_sub : -𝒜 ⊆ (sumAddNeg 𝒜 ℬ (k - 1))ᶜ := by
    intro x hx_neg hx
    have hx_mem : -x ∈ 𝒜 := hx_neg
    apply h0_not
    rw [hk_eq]
    exact ⟨-x, hx_mem, x, hx, neg_add_cancel x⟩
  have hS_meas : MeasurableSet (sumAddNeg 𝒜 ℬ (k - 1)) :=
    (isOpen_sumAddNeg hℬ_open (k - 1)).measurableSet
  have hcompl_le :
      MeasureTheory.volume.real 𝒜 ≤ 1 - MeasureTheory.volume.real (sumAddNeg 𝒜 ℬ (k - 1)) := by
    have hneg_le := MeasureTheory.measureReal_mono hneg_sub
      (MeasureTheory.measure_ne_top (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) _)
    rw [volume_real_neg_unitAddCircle, MeasureTheory.measureReal_compl hS_meas] at hneg_le
    simpa [MeasureTheory.Measure.real] using hneg_le
  have hlt_one : MeasureTheory.volume.real (sumAddNeg 𝒜 ℬ (k - 1)) < 1 := by linarith
  have hmin := min_mul_add_le_volume_real_sumAddNeg h𝒜_ne hℬ_ne hℬ_open (k - 1)
  have hmin_lt :
      min (((k - 1 : ℕ) : ℝ) * MeasureTheory.volume.real 𝒜 + MeasureTheory.volume.real ℬ) 1 < 1 :=
    lt_of_le_of_lt hmin hlt_one
  have hbranch :
      ((k - 1 : ℕ) : ℝ) * MeasureTheory.volume.real 𝒜 + MeasureTheory.volume.real ℬ ≤
        MeasureTheory.volume.real (sumAddNeg 𝒜 ℬ (k - 1)) := by
    rcases lt_or_ge
        (((k - 1 : ℕ) : ℝ) * MeasureTheory.volume.real 𝒜 + MeasureTheory.volume.real ℬ) 1 with
        hlt | hge
    · rwa [min_eq_left hlt.le] at hmin
    · rw [min_eq_right hge] at hmin_lt
      exact absurd hmin_lt (lt_irrefl 1)
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have hk1 : 1 ≤ k := by omega
    rw [Nat.cast_sub hk1, Nat.cast_one]
  rw [hk1_cast] at hbranch
  have hsum_gt : 1 < (k : ℝ) * MeasureTheory.volume.real 𝒜 + MeasureTheory.volume.real ℬ := by
    have hk𝒜 : β < MeasureTheory.volume.real 𝒜 * (k : ℝ) := (div_lt_iff₀ hk_pos).mp h𝒜
    linarith
  linarith

/-- The image in `UnitAddCircle` of an open subset of `ℝ` is open. -/
lemma isOpen_coe_image_unitAddCircle {B : Set ℝ} (hB : IsOpen B) :
    IsOpen (((↑) : ℝ → UnitAddCircle) '' B) :=
  QuotientAddGroup.isOpenMap_coe _ hB

private lemma volume_real_le_coe_image_of_subset_Ioo {A : Set ℝ}
    (hA_sub : A ⊆ Set.Ioo (0 : ℝ) 1) :
    MeasureTheory.volume.real A ≤
      MeasureTheory.volume.real (((↑) : ℝ → UnitAddCircle) '' A) := by
  let 𝒜 : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' A
  obtain ⟨S, h𝒜S, hSm, hSvol⟩ := MeasureTheory.exists_measurable_superset MeasureTheory.volume 𝒜
  have hproj := AddCircle.add_projection_respects_measure (1 : ℝ) 0 hSm
  rw [zero_add] at hproj
  have hA_pre : A ⊆ QuotientAddGroup.mk ⁻¹' S ∩ Set.Ioc (0 : ℝ) 1 := fun x hx ↦
    ⟨h𝒜S ⟨x, hx, rfl⟩, Set.Ioo_subset_Ioc_self (hA_sub hx)⟩
  have hvol_le : MeasureTheory.volume A ≤ MeasureTheory.volume 𝒜 := by
    calc MeasureTheory.volume A ≤ MeasureTheory.volume (QuotientAddGroup.mk ⁻¹' S ∩ Set.Ioc 0 1) :=
          MeasureTheory.measure_mono hA_pre
      _ = MeasureTheory.volume S := hproj.symm
      _ = MeasureTheory.volume 𝒜 := hSvol
  have h𝒜_ne_top : MeasureTheory.volume 𝒜 ≠ ⊤ := MeasureTheory.measure_ne_top _ 𝒜
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  exact ENNReal.toReal_mono h𝒜_ne_top hvol_le

/-- Quotient projection preserves Lebesgue measure on open subsets of `(0, 1)`. -/
lemma volume_coe_image_eq_of_subset_Ioo_of_isOpen {B : Set ℝ}
    (hB_sub : B ⊆ Set.Ioo (0 : ℝ) 1) (hB_open : IsOpen B) :
    MeasureTheory.volume (((↑) : ℝ → UnitAddCircle) '' B) = MeasureTheory.volume B := by
  let ℬ : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' B
  have hℬ_meas : MeasurableSet ℬ := (isOpen_coe_image_unitAddCircle hB_open).measurableSet
  have hproj := AddCircle.add_projection_respects_measure (1 : ℝ) 0 hℬ_meas
  rw [zero_add] at hproj
  have hinter : QuotientAddGroup.mk ⁻¹' ℬ ∩ Set.Ioc (0 : ℝ) 1 = B := by
    ext x
    refine ⟨fun ⟨⟨y, hyB, hyx⟩, hxIoc⟩ ↦ ?_, fun hxB ↦ ⟨⟨x, hxB, rfl⟩,
      Set.Ioo_subset_Ioc_self (hB_sub hxB)⟩⟩
    have hyIoc : y ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
      simpa only [zero_add] using Set.Ioo_subset_Ioc_self (hB_sub hyB)
    have hxIoc' : x ∈ Set.Ioc (0 : ℝ) (0 + 1) := by simpa only [zero_add] using hxIoc
    have heq : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hyIoc hxIoc').mp hyx
    exact heq ▸ hyB
  rw [hproj, hinter]

/-- Fractional-part `(0, 1)` form of Ruzsa's multi-fold sumset lemma: for `k ≥ 2`, `0 < β < 1`,
`A, B ⊆ (0, 1)` with `B` open, `β / k < volume.real A`, and `1 - β ≤ volume.real B`, there exist
`α₁, ..., αₖ ∈ A` such that `Int.fract (∑ i, αᵢ) ∈ B`. -/
theorem exists_fin_sum_fract_mem_of_isOpen
    {k : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {A B : Set ℝ} (hA_sub : A ⊆ Set.Ioo (0 : ℝ) 1) (hB_sub : B ⊆ Set.Ioo (0 : ℝ) 1)
    (hA_meas : β / (k : ℝ) < MeasureTheory.volume.real A) (hB_open : IsOpen B)
    (hB_meas : 1 - β ≤ MeasureTheory.volume.real B) :
    ∃ α : Fin k → ℝ, (∀ i, α i ∈ A) ∧ Int.fract (∑ i, α i) ∈ B := by
  let 𝒜 : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' A
  let ℬ : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' B
  have h𝒜_meas : β / (k : ℝ) < MeasureTheory.volume.real 𝒜 :=
    lt_of_lt_of_le hA_meas (volume_real_le_coe_image_of_subset_Ioo hA_sub)
  have hℬ_open : IsOpen ℬ := isOpen_coe_image_unitAddCircle hB_open
  have hℬ_vol : MeasureTheory.volume.real ℬ = MeasureTheory.volume.real B := by
    simp only [ℬ, MeasureTheory.Measure.real,
      volume_coe_image_eq_of_subset_Ioo_of_isOpen hB_sub hB_open]
  have hℬ_meas : 1 - β ≤ MeasureTheory.volume.real ℬ := hℬ_vol ▸ hB_meas
  obtain ⟨γ, hγ𝒜, hγℬ⟩ :=
    exists_fin_sum_mem_unitAddCircle_of_isOpen hk hβ0 hβ1 h𝒜_meas hℬ_open hℬ_meas
  choose α hαA hα_eq using fun i ↦ hγ𝒜 i
  obtain ⟨b, hbB, hb_eq⟩ := hγℬ
  have hsum_coe : ((Int.fract (∑ i, α i) : ℝ) : UnitAddCircle) = (b : UnitAddCircle) := by
    rw [AddCircle.coe_fract]
    calc ((∑ i, α i : ℝ) : UnitAddCircle)
        = ∑ i, (α i : UnitAddCircle) :=
          map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) α Finset.univ
      _ = ∑ i, γ i := by simp_rw [hα_eq]
      _ = (b : UnitAddCircle) := hb_eq.symm
  have hfract_Ico : Int.fract (∑ i, α i) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hb_Ico : b ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact Set.Ioo_subset_Ico_self (hB_sub hbB)
  have hfract_eq : Int.fract (∑ i, α i) = b :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hfract_Ico hb_Ico).mp hsum_coe
  exact ⟨α, hαA, hfract_eq ▸ hbB⟩

/-- Non-vacuity witness for `Papers.«arxiv-2509.25025».exists_fin_sum_fract_mem_of_isOpen`
at `k = 2`, `β = 1 / 2`, and `A = B = (1 / 4, 3 / 4) ⊆ (0, 1)`. -/
theorem exists_fin_sum_fract_mem_of_isOpen_witness :
    ∃ α : Fin 2 → ℝ, (∀ i, α i ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)) ∧
      Int.fract (∑ i, α i) ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
  have hsub : Set.Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo (by norm_num) (by norm_num)
  have hvol : MeasureTheory.volume.real (Set.Ioo (1 / 4 : ℝ) (3 / 4)) = 1 / 2 := by
    rw [Real.volume_real_Ioo_of_le (by norm_num)]
    norm_num
  exact exists_fin_sum_fract_mem_of_isOpen (k := 2) (β := 1 / 2)
    le_rfl (by norm_num) (by norm_num) hsub hsub
    (by rw [hvol]; norm_num) isOpen_Ioo (by rw [hvol]; norm_num)

/-! ### Helper lemmas for compact closure and open-arc pullbacks in `MainTheorem` -/

/-- Equality in `UnitAddCircle` holds if and only if the representatives differ by an integer. -/
lemma coe_unitAddCircle_eq_iff (x y : ℝ) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔ ∃ m : ℤ, x - y = (m : ℝ) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

private lemma preimage_coe_image_Ioo_inter_Ioo {c r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    let n : ℤ := ⌊c - r⌋
    let a' : ℝ := c - r - n
    let b' : ℝ := c + r - n
    (((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c - r) (c + r))) ∩
        Set.Ioo (0 : ℝ) 1 =
      (Set.Ioo a' b' ∩ Set.Ioo (0 : ℝ) 1) ∪
        (Set.Ioo (a' - 1) (b' - 1) ∩ Set.Ioo (0 : ℝ) 1) := by
  intro n a' b'
  have ha'0 : 0 ≤ a' := sub_nonneg.mpr (Int.floor_le (c - r))
  have ha'1 : a' < 1 := by
    dsimp only [a', n]
    linarith [Int.lt_floor_add_one (c - r)]
  have hb'_eq : b' = a' + 2 * r := by dsimp only [a', b']; ring
  have hb'_lt : b' < 3 / 2 := by linarith
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨x, ⟨hxc1, hxc2⟩, hxy⟩, hy0, hy1⟩
    obtain ⟨m, hm⟩ := (coe_unitAddCircle_eq_iff x y).mp hxy
    have hym_lo : c - r - (m : ℝ) < y := by linarith
    have hym_hi : y < c + r - (m : ℝ) := by linarith
    have hm_ge : n ≤ m := by
      by_contra hlt
      have hm1 : (m : ℝ) ≤ (n : ℝ) - 1 := by
        have : m ≤ n - 1 := by omega
        exact_mod_cast this
      linarith
    have hm_le : m ≤ n + 1 := by
      by_contra hgt
      have hm2 : (n : ℝ) + 2 ≤ (m : ℝ) := by
        have : n + 2 ≤ m := by omega
        exact_mod_cast this
      linarith
    have hcases : m = n ∨ m = n + 1 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, hy0, hy1⟩
    · refine Or.inr ⟨⟨?_, ?_⟩, hy0, hy1⟩
      · dsimp only [a']; linarith
      · dsimp only [b']; linarith [show c + r - ((n : ℝ) + 1) = c + r - ↑(n + 1) by push_cast; ring]
  · rintro (⟨⟨hya, hyb⟩, hy0, hy1⟩ | ⟨⟨hya, hyb⟩, hy0, hy1⟩)
    · refine ⟨⟨y + (n : ℝ), ⟨by dsimp only [a'] at hya; linarith,
          by dsimp only [b'] at hyb; linarith⟩, ?_⟩, hy0, hy1⟩
      exact (coe_unitAddCircle_eq_iff (y + (n : ℝ)) y).mpr ⟨n, by ring⟩
    · refine ⟨⟨y + ((n : ℝ) + 1), ⟨by dsimp only [a'] at hya; linarith,
          by dsimp only [b'] at hyb; linarith⟩, ?_⟩, hy0, hy1⟩
      exact (coe_unitAddCircle_eq_iff (y + ((n : ℝ) + 1)) y).mpr ⟨n + 1, by push_cast; ring⟩

/-- A compact subset `K` of an open set `U ⊆ UnitAddCircle` can be covered by finitely many short
open arcs contained in `U` of radius `r ∈ (0, 1 / 4)`. -/
lemma exists_finite_open_arc_cover_subset {K U : Set UnitAddCircle}
    (hKc : IsCompact K) (hUo : IsOpen U) (hKU : K ⊆ U) :
    ∃ S : Finset (ℝ × ℝ),
      (∀ cr ∈ S, 0 < cr.2 ∧ cr.2 < 1 / 4) ∧
      (∀ cr ∈ S, ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (cr.1 - cr.2) (cr.1 + cr.2) ⊆ U) ∧
      K ⊆ ⋃ cr ∈ S, ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (cr.1 - cr.2) (cr.1 + cr.2) := by
  classical
  have hpre_open : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' U) :=
    hUo.preimage (AddCircle.continuous_mk' 1)
  have hex_arc : ∀ x ∈ K, ∃ cr : ℝ × ℝ,
      0 < cr.2 ∧ cr.2 < 1 / 4 ∧
      x ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (cr.1 - cr.2) (cr.1 + cr.2) ∧
      ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (cr.1 - cr.2) (cr.1 + cr.2) ⊆ U := by
    intro x hxK
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open c (hKU hxK)
    set r : ℝ := min (δ / 2) (1 / 8)
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
    have hr_lt : r < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    have hIoo_sub : Set.Ioo (c - r) (c + r) ⊆ ((↑) : ℝ → UnitAddCircle) ⁻¹' U := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hr_le : r ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨(c, r), hr_pos, hr_lt, ⟨c, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hIoo_sub hy
  let arc : UnitAddCircle → Set UnitAddCircle := fun x ↦
    if hx : x ∈ K then
      ((↑) : ℝ → UnitAddCircle) '' Set.Ioo ((hex_arc x hx).choose.1 - (hex_arc x hx).choose.2)
        ((hex_arc x hx).choose.1 + (hex_arc x hx).choose.2)
    else ∅
  have harc_open : ∀ x : UnitAddCircle, IsOpen (arc x) := fun x ↦ by
    dsimp only [arc]
    split_ifs
    · exact isOpen_coe_image_unitAddCircle isOpen_Ioo
    · exact isOpen_empty
  have hK_cov : K ⊆ ⋃ x : UnitAddCircle, arc x := fun x hx ↦ by
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    simp only [arc, hx, ↓reduceDIte]
    exact (hex_arc x hx).choose_spec.2.2.1
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover arc harc_open hK_cov
  let t' : Finset UnitAddCircle := t.filter (· ∈ K)
  let pick : UnitAddCircle → ℝ × ℝ := fun x ↦
    if hx : x ∈ K then (hex_arc x hx).choose else (0, 1 / 8)
  let S : Finset (ℝ × ℝ) := t'.image pick
  refine ⟨S, ?_, ?_, ?_⟩
  · intro cr hcr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hcr
    have hxK : x ∈ K := (Finset.mem_filter.mp hx).2
    have hspec := (hex_arc x hxK).choose_spec
    simp only [pick, hxK, ↓reduceDIte]
    exact ⟨hspec.1, hspec.2.1⟩
  · intro cr hcr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hcr
    have hxK : x ∈ K := (Finset.mem_filter.mp hx).2
    have hspec := (hex_arc x hxK).choose_spec
    simp only [pick, hxK, ↓reduceDIte]
    exact hspec.2.2.2
  · intro x hxK
    have hx_cov := ht hxK
    simp only [Set.mem_iUnion, exists_prop] at hx_cov
    obtain ⟨y, hyt, hxy⟩ := hx_cov
    have hyK : y ∈ K := by
      by_contra hnot
      simp only [arc, hnot, ↓reduceDIte] at hxy
      exact hxy
    have hyt' : y ∈ t' := Finset.mem_filter.mpr ⟨hyt, hyK⟩
    have hcrS : pick y ∈ S := Finset.mem_image_of_mem pick hyt'
    refine Set.mem_iUnion₂.mpr ⟨pick y, hcrS, ?_⟩
    simp only [pick, hyK, ↓reduceDIte]
    simpa only [arc, hyK, ↓reduceDIte] using hxy

/-- The `(0, 1)` preimage of a finite union of short open arcs on `UnitAddCircle` is a finite union
of order-connected subsets of `(0, 1)`. -/
lemma pullback_finset_open_arcs_eq_biUnion {S : Finset (ℝ × ℝ)}
    (hS : ∀ cr ∈ S, 0 < cr.2 ∧ cr.2 < 1 / 4) :
    let V : Set UnitAddCircle :=
      ⋃ cr ∈ S, ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (cr.1 - cr.2) (cr.1 + cr.2)
    let J : Finset (Set ℝ) :=
      (S.image fun cr ↦
        Set.Ioo (cr.1 - cr.2 - ⌊cr.1 - cr.2⌋) (cr.1 + cr.2 - ⌊cr.1 - cr.2⌋) ∩ Set.Ioo 0 1) ∪
      (S.image fun cr ↦
        Set.Ioo (cr.1 - cr.2 - ⌊cr.1 - cr.2⌋ - 1) (cr.1 + cr.2 - ⌊cr.1 - cr.2⌋ - 1) ∩
          Set.Ioo 0 1)
    (∀ I ∈ J, I.OrdConnected ∧ I ⊆ Set.Ioo (0 : ℝ) 1) ∧
      (((↑) : ℝ → UnitAddCircle) ⁻¹' V) ∩ Set.Ioo (0 : ℝ) 1 = ⋃ I ∈ J, I := by
  intro V J
  refine ⟨?_, ?_⟩
  · intro I hI
    rcases Finset.mem_union.mp hI with hI₁ | hI₂
    · obtain ⟨cr, _, rfl⟩ := Finset.mem_image.mp hI₁
      exact ⟨Set.ordConnected_Ioo.inter Set.ordConnected_Ioo, Set.inter_subset_right⟩
    · obtain ⟨cr, _, rfl⟩ := Finset.mem_image.mp hI₂
      exact ⟨Set.ordConnected_Ioo.inter Set.ordConnected_Ioo, Set.inter_subset_right⟩
  · ext y
    simp only [V, J, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨cr, hcr, hycr⟩, hy01⟩
      have heq := preimage_coe_image_Ioo_inter_Ioo (c := cr.1) (hS cr hcr).1 (hS cr hcr).2
      have hy_in : y ∈ (Set.Ioo (cr.1 - cr.2 - ⌊cr.1 - cr.2⌋)
            (cr.1 + cr.2 - ⌊cr.1 - cr.2⌋) ∩ Set.Ioo (0 : ℝ) 1) ∪
          (Set.Ioo (cr.1 - cr.2 - ⌊cr.1 - cr.2⌋ - 1) (cr.1 + cr.2 - ⌊cr.1 - cr.2⌋ - 1) ∩
            Set.Ioo (0 : ℝ) 1) := by
        rw [← heq]
        exact ⟨hycr, hy01⟩
      rcases hy_in with hy₁ | hy₂
      · exact ⟨_, Or.inl ⟨cr, hcr, rfl⟩, hy₁⟩
      · exact ⟨_, Or.inr ⟨cr, hcr, rfl⟩, hy₂⟩
    · rintro ⟨I, (⟨cr, hcr, rfl⟩ | ⟨cr, hcr, rfl⟩), hyI⟩
      · have heq := preimage_coe_image_Ioo_inter_Ioo (c := cr.1) (hS cr hcr).1 (hS cr hcr).2
        have hy_pre : y ∈ (((↑) : ℝ → UnitAddCircle) ⁻¹'
            (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (cr.1 - cr.2) (cr.1 + cr.2))) ∩
            Set.Ioo (0 : ℝ) 1 := by
          rw [heq]
          exact Or.inl hyI
        exact ⟨⟨cr, hcr, hy_pre.1⟩, hy_pre.2⟩
      · have heq := preimage_coe_image_Ioo_inter_Ioo (c := cr.1) (hS cr hcr).1 (hS cr hcr).2
        have hy_pre : y ∈ (((↑) : ℝ → UnitAddCircle) ⁻¹'
            (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (cr.1 - cr.2) (cr.1 + cr.2))) ∩
            Set.Ioo (0 : ℝ) 1 := by
          rw [heq]
          exact Or.inr hyI
        exact ⟨⟨cr, hcr, hy_pre.1⟩, hy_pre.2⟩

end Papers.arxiv_2509_25025
