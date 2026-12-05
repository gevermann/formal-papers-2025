module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Tao Hou, Dmitriy Morozov,
   "Apex Representatives", arXiv:2502.17704 (v1), https://arxiv.org/abs/2502.17704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2502_17704.Setup

import Mathlib.Data.List.Sort

/-!
# Lifting Base Cycles to Prism Chains

Formalization of Section 4 (`Lifting`) and Appendix A (`Lifting Algorithm`) of Tamal K. Dey,
Tao Hou, and Dmitriy Morozov, *Apex Representatives* (`arXiv:2502.17704v1`): `zRestrict`,
`chooseTime`, `liftCycleZero`, `liftCycleEasy` (`alg:lift-cycle`), `liftCycle`
(`alg:lift-cycle-reinterpreted`), `liftCycleEasy_eq_liftCycle`, step prism-membership,
`clm:lifted-boundary` over `[Ring R]` and `[CharP R 2]`, quadrant cycle corollaries
(`OC`/`CO`/`CC`/`OO`), and support-preservation lemmas, all under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17704

open CategoryTheory Limits Opposite AlgebraicTopology

open SemiSimplicialSet (boundary face chainComplex boundary_single_one
  boundary_boundary_apply chainComplex_d)
open SemiSimplicialSet.Subcomplex (chainSubcomplex_level)
open ZigzagDeltaComplex (aliveAt_iff mem_atTime_iff mem_sublevel_iff mem_superlevel_iff
  mem_intervalSubcomplex_iff sublevelChains_level superlevelChains_level intervalChains_level
  isBaseRelCycleOC_iff isBaseRelCycleCO_iff isBaseRelCycleCC_iff)
open ChainSubcomplex (isRelCycle_iff_succ isRelCycle_zero_iff level_top level_bot level_sup)

universe v u

/-! ### 1. Interval Restriction `zRestrict` and Time Choice -/

section IntervalRestriction
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

private theorem sum_filter_mul_eq_ite {α M : Type*} [Ring M] (z : α →₀ M) (P : α → Prop)
    [DecidablePred P] (g : α → M) (a : α) (h0 : ∀ σ, σ ≠ a → g σ = 0) :
    (∑ τ ∈ z.support.filter P, z τ * g τ) = if P a then z a * g a else 0 := by
  classical
  split_ifs with hP
  · exact Finset.sum_eq_single a (fun σ _ hσa ↦ by rw [h0 σ hσa, mul_zero]) fun h ↦ by
      by_cases ha : a ∈ z.support
      · exact absurd (Finset.mem_filter.mpr ⟨ha, hP⟩) h
      · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
  · exact Finset.sum_eq_zero fun σ hσ ↦ by
      rw [h0 σ fun h ↦ hP (h ▸ (Finset.mem_filter.mp hσ).2), mul_zero]

/-- Restriction `z_x^y` of `z` to simplices `τ` with `t τ ∈ [min x y, max x y]` (`Section 4`). -/
def zRestrict {p : ℕ} (z : K.Chain R p) (t : K.Simplex p → ℤ) (x y : ℤ) : K.Chain R p :=
  ∑ τ ∈ z.support.filter (fun τ ↦ min x y ≤ t τ ∧ t τ ≤ max x y), z τ • Finsupp.single τ 1
/-- Definitional unfolding of `zRestrict`. -/
theorem zRestrict_def {p : ℕ} (z : K.Chain R p) (t : K.Simplex p → ℤ) (x y : ℤ) :
    zRestrict K R z t x y = ∑ τ ∈ z.support.filter (fun τ ↦ min x y ≤ t τ ∧ t τ ≤ max x y),
      z τ • Finsupp.single τ 1 := by rw [zRestrict]
/-- Coefficient of `zRestrict` on a simplex `τ`. -/
@[simp] theorem zRestrict_apply {p : ℕ} (z : K.Chain R p) (t : K.Simplex p → ℤ) (x y : ℤ)
    (τ : K.Simplex p) :
    zRestrict K R z t x y τ = if min x y ≤ t τ ∧ t τ ≤ max x y then z τ else 0 := by
  classical
  rw [zRestrict_def, Finset.sum_apply']; simp_rw [Finsupp.smul_apply, smul_eq_mul]
  rw [sum_filter_mul_eq_ite z _ _ τ fun σ hστ ↦ by simp [hστ], Finsupp.single_eq_same, mul_one]
/-- Symmetry of `zRestrict` in `x` and `y`. -/
theorem zRestrict_comm {p : ℕ} (z : K.Chain R p) (t : K.Simplex p → ℤ) (x y : ℤ) :
    zRestrict K R z t x y = zRestrict K R z t y x := by
  ext τ; simp only [zRestrict_apply, min_comm x y, max_comm x y]
/-- `zRestrict` equals `z` when every simplex in `z.support` has `t τ ∈ [min x y, max x y]`. -/
theorem zRestrict_eq_self {p : ℕ} {z : K.Chain R p} {t : K.Simplex p → ℤ} {x y : ℤ}
    (hz : ∀ τ ∈ z.support, min x y ≤ t τ ∧ t τ ≤ max x y) : zRestrict K R z t x y = z := by
  ext τ; rw [zRestrict_apply]
  by_cases hτ : τ ∈ z.support
  · exact ite_eq_left_iff.mpr fun h ↦ absurd (hz τ hτ) h
  · simp [Finsupp.notMem_support_iff.mp hτ]
/-- Support of `zRestrict` is contained in `z.support`. -/
theorem zRestrict_support_subset {p : ℕ} (z : K.Chain R p) (t : K.Simplex p → ℤ) (x y : ℤ) :
    (zRestrict K R z t x y).support ⊆ z.support := fun τ hτ ↦ by
  rw [Finsupp.mem_support_iff, zRestrict_apply] at hτ; rw [Finsupp.mem_support_iff]
  split_ifs at hτ <;> [exact hτ; exact False.elim (hτ rfl)]
/-- Membership in the support of `zRestrict`. -/
theorem mem_support_zRestrict_iff {p : ℕ} (z : K.Chain R p) (t : K.Simplex p → ℤ)
    (x y : ℤ) (τ : K.Simplex p) :
    τ ∈ (zRestrict K R z t x y).support ↔ τ ∈ z.support ∧ min x y ≤ t τ ∧ t τ ≤ max x y := by
  rw [Finsupp.mem_support_iff, zRestrict_apply, Finsupp.mem_support_iff]; split_ifs with h
  · exact ⟨fun hne ↦ ⟨hne, h⟩, fun hmem ↦ hmem.1⟩
  · exact ⟨fun hne ↦ absurd rfl hne, fun hmem ↦ absurd hmem.2 h⟩

/-- Any `τ` appearing in `∂(single σ 1)` is a face of `σ`. -/
theorem exists_face_eq_of_boundary_single_ne_zero {q : ℕ} (σ : K.Simplex (q + 1))
    (τ : K.Simplex q) (h : boundary K.complex R q (Finsupp.single σ 1) τ ≠ 0) :
    ∃ r : Fin (q + 2), face K.complex r σ = τ := by
  by_contra hno; push Not at hno; apply h
  rw [boundary_single_one, Finset.sum_apply']
  exact Finset.sum_eq_zero fun r _ ↦ by simp [hno r]

/-- If every coface of `σ` in `z.support` has time in `[min x y, max x y]`, then
`∂(zRestrict z t x y) σ = ∂ z σ`. -/
theorem boundary_zRestrict_apply_eq_of_forall {q : ℕ} {z : K.Chain R (q + 1)}
    {t : K.Simplex (q + 1) → ℤ} {x y : ℤ} {σ : K.Simplex q}
    (h : ∀ τ ∈ z.support, boundary K.complex R q (Finsupp.single τ 1) σ ≠ 0 →
      min x y ≤ t τ ∧ t τ ≤ max x y) :
    boundary K.complex R q (zRestrict K R z t x y) σ = boundary K.complex R q z σ := by
  classical
  have hsub : z - zRestrict K R z t x y = ∑ τ ∈ z.support.filter
      (fun τ ↦ ¬ (min x y ≤ t τ ∧ t τ ≤ max x y)), z τ • Finsupp.single τ 1 := by
    ext τ; rw [Finsupp.sub_apply, zRestrict_apply, Finset.sum_apply']
    simp_rw [Finsupp.smul_apply, smul_eq_mul]
    rw [sum_filter_mul_eq_ite z _ _ τ fun σ' hστ ↦ by simp [hστ], Finsupp.single_eq_same,
      mul_one]; split_ifs <;> simp
  have hdiff : boundary K.complex R q (z - zRestrict K R z t x y) σ = 0 := by
    rw [hsub, map_sum, Finset.sum_apply']; refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    obtain ⟨hs, hnot⟩ := Finset.mem_filter.mp hτ
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
      show boundary K.complex R q (Finsupp.single τ 1) σ = 0 from
        by_contra fun hne ↦ hnot (h τ hs hne), mul_zero]
  rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at hdiff; exact hdiff.symm

/-- When `min x y ≤ K.minTime σ` and `z ∈ K_{-1}^{max x y}`, `∂(zRestrict z t x y) σ = ∂ z σ`. -/
theorem boundary_zRestrict_apply_eq_of_minTime_ge {q : ℕ} {z : K.Chain R (q + 1)}
    {t : K.Simplex (q + 1) → ℤ} {x y : ℤ} {σ : K.Simplex q} (hmin : min x y ≤ K.minTime σ)
    (hz : z ∈ (K.sublevelChains R (max x y)).level (q + 1))
    (ht_inter : ∀ τ ∈ z.support,
      min x y ≤ K.maxTime τ → K.minTime τ ≤ max x y → min x y ≤ t τ ∧ t τ ≤ max x y) :
    boundary K.complex R q (zRestrict K R z t x y) σ = boundary K.complex R q z σ := by
  refine boundary_zRestrict_apply_eq_of_forall K R fun τ hτ hne ↦ ?_
  obtain ⟨r, hr⟩ := exists_face_eq_of_boundary_single_ne_zero K R τ σ hne
  rw [sublevelChains_level, Finsupp.mem_supported] at hz
  have hτsub : K.minTime τ ≤ max x y := by simpa [mem_sublevel_iff] using hz hτ
  have := hr ▸ K.face_minTime_lt r τ; have := K.minTime_lt_maxTime τ
  exact ht_inter τ hτ (by omega) hτsub

/-- When `K.maxTime σ ≤ max x y` and `z ∈ K_{min x y}^{n+1}`, `∂(zRestrict z t x y) σ = ∂ z σ`. -/
theorem boundary_zRestrict_apply_eq_of_maxTime_le {q : ℕ} {z : K.Chain R (q + 1)}
    {t : K.Simplex (q + 1) → ℤ} {x y : ℤ} {σ : K.Simplex q} (hmax : K.maxTime σ ≤ max x y)
    (hz : z ∈ (K.superlevelChains R (min x y)).level (q + 1))
    (ht_inter : ∀ τ ∈ z.support,
      min x y ≤ K.maxTime τ → K.minTime τ ≤ max x y → min x y ≤ t τ ∧ t τ ≤ max x y) :
    boundary K.complex R q (zRestrict K R z t x y) σ = boundary K.complex R q z σ := by
  refine boundary_zRestrict_apply_eq_of_forall K R fun τ hτ hne ↦ ?_
  obtain ⟨r, hr⟩ := exists_face_eq_of_boundary_single_ne_zero K R τ σ hne
  rw [superlevelChains_level, Finsupp.mem_supported] at hz
  have hτsup : min x y ≤ K.maxTime τ := by simpa [mem_superlevel_iff] using hz hτ
  have := hr ▸ K.face_maxTime_lt r τ; have := K.minTime_lt_maxTime τ
  exact ht_inter τ hτ hτsup (by omega)

/-- Every chain in `K[b, d]` equals `zRestrict` whenever `t` hits `T(τ) ∩ [b, d]`. -/
theorem zRestrict_eq_self_of_mem_intervalChains {p : ℕ} {z : K.Chain R p}
    {t : K.Simplex p → ℤ} {b d : ℤ} (hz : z ∈ (K.intervalChains R b d).level p)
    (ht_inter : ∀ τ ∈ z.support,
      min b d ≤ K.maxTime τ → K.minTime τ ≤ max b d → min b d ≤ t τ ∧ t τ ≤ max b d) :
    zRestrict K R z t b d = z := by
  refine zRestrict_eq_self K R fun τ hτ ↦ ?_
  rw [intervalChains_level, Finsupp.mem_supported] at hz
  have hmem := hz hτ; rw [mem_intervalSubcomplex_iff] at hmem
  exact ht_inter τ hτ ((min_le_left b d).trans hmem.1) (hmem.2.trans (le_max_right b d))

/-- Deterministic time choice `chooseTime K b d τ ∈ T(τ) ∩ [b, d]` when nonempty, else `b - 1`. -/
def chooseTime (b d : ℤ) {p : ℕ} (τ : K.Simplex p) : ℤ :=
  if b ≤ K.maxTime τ ∧ K.minTime τ ≤ d then max b (K.minTime τ) else b - 1
/-- Definitional unfolding of `chooseTime`. -/
theorem chooseTime_def (b d : ℤ) {p : ℕ} (τ : K.Simplex p) :
    chooseTime K b d τ =
      if b ≤ K.maxTime τ ∧ K.minTime τ ≤ d then max b (K.minTime τ) else b - 1 := by
  rw [chooseTime]
/-- `chooseTime K b d τ ∈ [b, d]` iff `T(τ) ∩ [b, d]` is nonempty (for `b ≤ d`). -/
theorem chooseTime_mem_iff {b d : ℤ} (hbd : b ≤ d) {p : ℕ} (τ : K.Simplex p) :
    (b ≤ chooseTime K b d τ ∧ chooseTime K b d τ ≤ d) ↔ (b ≤ K.maxTime τ ∧ K.minTime τ ≤ d) := by
  rw [chooseTime_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ ⟨le_max_left _ _, max_le hbd h.2⟩⟩
  · exact ⟨fun h1 ↦ False.elim (by omega), fun h2 ↦ absurd h2 h⟩
/-- Whenever `chooseTime K b d τ ∈ [b, d]`, `τ` is alive at `chooseTime K b d τ`. -/
theorem aliveAt_chooseTime {b d : ℤ} (hbd : b ≤ d) {p : ℕ} (τ : K.Simplex p)
    (hmem : b ≤ chooseTime K b d τ ∧ chooseTime K b d τ ≤ d) :
    K.aliveAt τ (chooseTime K b d τ) := by
  have hinter := (chooseTime_mem_iff K hbd τ).mp hmem
  rw [chooseTime_def, ite_eq_left_iff.mpr fun h ↦ absurd hinter h, aliveAt_iff]
  exact ⟨le_max_right _ _, max_le hinter.1 (K.minTime_lt_maxTime τ).le⟩

end IntervalRestriction

/-! ### 2. Sorted Active Simplices and Easy Lifting Algorithm `liftCycleEasy` -/

section EasyAlgorithm
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

/-- Sorted list of active simplices `τ ∈ z.support` with `t τ ∈ [min s f, max s f]`. -/
def orderedSimplices {p : ℕ} (z : K.Chain R p) (s f : ℤ) (t : K.Simplex p → ℤ) :
    List (K.Simplex p) :=
  (z.support.filter (fun τ ↦ min s f ≤ t τ ∧ t τ ≤ max s f)).toList.mergeSort
    (fun τ₁ τ₂ ↦ if s ≤ f then decide (t τ₁ ≤ t τ₂) else decide (t τ₂ ≤ t τ₁))
/-- Definitional unfolding of `orderedSimplices`. -/
theorem orderedSimplices_def {p : ℕ} (z : K.Chain R p) (s f : ℤ) (t : K.Simplex p → ℤ) :
    orderedSimplices K R z s f t =
      (z.support.filter (fun τ ↦ min s f ≤ t τ ∧ t τ ≤ max s f)).toList.mergeSort
        (fun τ₁ τ₂ ↦ if s ≤ f then decide (t τ₁ ≤ t τ₂) else decide (t τ₂ ≤ t τ₁)) := by
  rw [orderedSimplices]
/-- `orderedSimplices` contains no duplicate simplices. -/
theorem orderedSimplices_nodup {p : ℕ} (z : K.Chain R p) (s f : ℤ) (t : K.Simplex p → ℤ) :
    (orderedSimplices K R z s f t).Nodup := by
  rw [orderedSimplices_def, List.nodup_mergeSort]; exact Finset.nodup_toList _
/-- Membership in `orderedSimplices`. -/
@[simp] theorem mem_orderedSimplices_iff {p : ℕ} (z : K.Chain R p) (s f : ℤ)
    (t : K.Simplex p → ℤ) (τ : K.Simplex p) :
    τ ∈ orderedSimplices K R z s f t ↔ τ ∈ z.support ∧ min s f ≤ t τ ∧ t τ ≤ max s f := by
  rw [orderedSimplices_def, List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter]

private theorem pairwise_orderedSimplices_aux {p : ℕ} (z : K.Chain R p) (s f : ℤ)
    (t : K.Simplex p → ℤ) :
    (orderedSimplices K R z s f t).Pairwise
      (fun τ₁ τ₂ ↦ if s ≤ f then t τ₁ ≤ t τ₂ else t τ₂ ≤ t τ₁) := by
  let r : K.Simplex p → K.Simplex p → Prop :=
    fun τ₁ τ₂ ↦ if s ≤ f then t τ₁ ≤ t τ₂ else t τ₂ ≤ t τ₁
  let _ : DecidableRel r := fun _ _ ↦ inferInstanceAs (Decidable (if s ≤ f then _ else _))
  let _ : Std.Total r := ⟨fun _ _ ↦ by dsimp only [r]; split_ifs <;> exact le_total _ _⟩
  let _ : IsTrans _ r := ⟨fun _ _ _ h₁ h₂ ↦ by
    dsimp only [r] at h₁ h₂ ⊢; split_ifs at h₁ h₂ ⊢; exacts [h₁.trans h₂, h₂.trans h₁]⟩
  have hdec : (fun τ₁ τ₂ ↦ decide (r τ₁ τ₂)) =
      (fun τ₁ τ₂ ↦ if s ≤ f then decide (t τ₁ ≤ t τ₂) else decide (t τ₂ ≤ t τ₁)) := by
    funext τ₁ τ₂; by_cases hsf : s ≤ f <;> simp [r, hsf]
  rw [orderedSimplices_def, ← hdec]; exact List.pairwise_mergeSort' r _

/-- When `s ≤ f`, `orderedSimplices` is sorted in non-decreasing order of `t`. -/
theorem pairwise_orderedSimplices_le {p : ℕ} (z : K.Chain R p) {s f : ℤ} (hsf : s ≤ f)
    (t : K.Simplex p → ℤ) : (orderedSimplices K R z s f t).Pairwise fun τ₁ τ₂ ↦ t τ₁ ≤ t τ₂ :=
  (pairwise_orderedSimplices_aux K R z s f t).imp fun h ↦ by simpa [hsf] using h
/-- When `f < s`, `orderedSimplices` is sorted in non-increasing order of `t`. -/
theorem pairwise_orderedSimplices_ge {p : ℕ} (z : K.Chain R p) {s f : ℤ} (hfs : f < s)
    (t : K.Simplex p → ℤ) : (orderedSimplices K R z s f t).Pairwise fun τ₁ τ₂ ↦ t τ₂ ≤ t τ₁ :=
  (pairwise_orderedSimplices_aux K R z s f t).imp fun h ↦ by
    simpa [show ¬ s ≤ f by omega] using h

private theorem sum_map_orderedSimplices {p : ℕ} {M : Type*} [AddCommMonoid M]
    (z : K.Chain R p) (s f : ℤ) (t : K.Simplex p → ℤ) (g : K.Simplex p → M) :
    ((orderedSimplices K R z s f t).map g).sum =
      ∑ τ ∈ z.support.filter (fun τ ↦ min s f ≤ t τ ∧ t τ ≤ max s f), g τ := by
  classical
  have hperm := List.mergeSort_perm
    (z.support.filter (fun τ ↦ min s f ≤ t τ ∧ t τ ≤ max s f)).toList
    (fun τ₁ τ₂ ↦ if s ≤ f then decide (t τ₁ ≤ t τ₂) else decide (t τ₂ ≤ t τ₁))
  rw [orderedSimplices_def, (hperm.map g).sum_eq, ← List.sum_toFinset g (Finset.nodup_toList _)]
  congr 1; ext τ; simp

/-- Summing `z τ • single τ 1` over `orderedSimplices` equals `zRestrict K R z t s f`. -/
theorem sum_orderedSimplices_eq_zRestrict {p : ℕ} (z : K.Chain R p) (s f : ℤ)
    (t : K.Simplex p → ℤ) :
    ((orderedSimplices K R z s f t).map fun τ ↦ z τ • Finsupp.single τ (1 : R)).sum =
      zRestrict K R z t s f := by rw [sum_map_orderedSimplices, zRestrict_def]

/-- Lifting a `0`-chain `z` on `[min s f, max s f]` directly to a vertical `0`-prism chain. -/
def liftCycleZero (z : K.Chain R 0) (s f : ℤ) (t : K.Simplex 0 → ℤ) : PrismChain K R 0 :=
  ∑ τ ∈ z.support.filter (fun τ ↦ min s f ≤ t τ ∧ t τ ≤ max s f), z τ • vertSingle K R τ (t τ)
/-- Definitional unfolding of `liftCycleZero`. -/
theorem liftCycleZero_def (z : K.Chain R 0) (s f : ℤ) (t : K.Simplex 0 → ℤ) :
    liftCycleZero K R z s f t = ∑ τ ∈ z.support.filter (fun τ ↦ min s f ≤ t τ ∧ t τ ≤ max s f),
      z τ • vertSingle K R τ (t τ) := by rw [liftCycleZero]
/-- Coordinate of `liftCycleZero` on a vertical `0`-cell. -/
@[simp] theorem liftCycleZero_apply_vert (z : K.Chain R 0) (s f : ℤ) (t : K.Simplex 0 → ℤ)
    (τ : K.Simplex 0) (t₀ : ℤ) (hmin : K.minTime τ ≤ t₀) (hmax : t₀ ≤ K.maxTime τ) :
    liftCycleZero K R z s f t (PrismCell.vert τ t₀ hmin hmax) =
      if min s f ≤ t τ ∧ t τ ≤ max s f ∧ t τ = t₀ then z τ else 0 := by
  classical
  rw [liftCycleZero_def, Finset.sum_apply']; simp_rw [Finsupp.smul_apply, smul_eq_mul]
  rw [sum_filter_mul_eq_ite z _ _ τ fun σ hστ ↦ by simp [vertSingle_apply_vert, hστ]]
  simp only [vertSingle_apply_vert, true_and]
  by_cases h1 : min s f ≤ t τ <;> by_cases h2 : t τ ≤ max s f <;> by_cases h3 : t τ = t₀ <;>
    simp [h1, h2, h3]
/-- Vertical coordinate `τ × t τ` of `liftCycleZero` when `t τ ∈ [min s f, max s f]`. -/
theorem liftCycleZero_apply_vert_self (z : K.Chain R 0) (s f : ℤ) (t : K.Simplex 0 → ℤ)
    (τ : K.Simplex 0) (htmin : min s f ≤ t τ) (htmax : t τ ≤ max s f)
    (hmin : K.minTime τ ≤ t τ) (hmax : t τ ≤ K.maxTime τ) :
    liftCycleZero K R z s f t (PrismCell.vert τ (t τ) hmin hmax) = z τ := by
  rw [liftCycleZero_apply_vert, ite_eq_left_iff.mpr fun h ↦ absurd ⟨htmin, htmax, rfl⟩ h]
/-- `liftCycleZero` is supported inside `prismInterlevel K R (min s f) (max s f)`. -/
theorem liftCycleZero_mem_prismInterlevel (z : K.Chain R 0) (s f : ℤ) (t : K.Simplex 0 → ℤ) :
    liftCycleZero K R z s f t ∈ (prismInterlevel K R (min s f) (max s f)).level 0 := by
  rw [liftCycleZero_def, prismInterlevel_level]
  refine Submodule.sum_mem _ fun τ hτ ↦ Submodule.smul_mem _ _ ?_
  have ht := (Finset.mem_filter.mp hτ).2; rw [vertSingle_def]; split_ifs
  · exact Finsupp.single_mem_supported R 1 ⟨by simpa using ht.1, by simpa using ht.2⟩
  · exact zero_mem _
/-- Every `0`-chain `liftCycleZero` is closed in `prismChainComplex`. -/
theorem prismChainComplex_d_liftCycleZero (z : K.Chain R 0) (s f : ℤ) (t : K.Simplex 0 → ℤ)
    (r : ℕ) : ((prismChainComplex K R).d 0 r).hom (liftCycleZero K R z s f t) = 0 := by
  rw [(prismChainComplex K R).shape 0 r (by simp)]; rfl

/-- Single state transition step `(pz, w, l) ↦ (pz', w', t τ)` in `alg:lift-cycle`. -/
def liftStep (q : ℕ) (z : K.Chain R (q + 1)) (t : K.Simplex (q + 1) → ℤ)
    (st : PrismChain K R (q + 1) × K.Chain R q × ℤ) (τ : K.Simplex (q + 1)) :
    PrismChain K R (q + 1) × K.Chain R q × ℤ :=
  let (pz, w, l) := st
  (pz + z τ • vertSingle K R τ (t τ) + (if l = t τ then 0 else horizSegLift K R l (t τ) q w),
   w + z τ • boundary K.complex R q (Finsupp.single τ 1), t τ)
/-- Definitional unfolding of `liftStep`. -/
theorem liftStep_def (q : ℕ) (z : K.Chain R (q + 1)) (t : K.Simplex (q + 1) → ℤ)
    (pz : PrismChain K R (q + 1)) (w : K.Chain R q) (l : ℤ) (τ : K.Simplex (q + 1)) :
    liftStep K R q z t (pz, w, l) τ = (pz + z τ • vertSingle K R τ (t τ) +
        (if l = t τ then 0 else horizSegLift K R l (t τ) q w),
      w + z τ • boundary K.complex R q (Finsupp.single τ 1), t τ) := by rw [liftStep]
/-- Folded state `(pzEnd, wFinal, lEnd)` produced by `alg:lift-cycle`. -/
def liftCycleEasyState (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ) (t : K.Simplex (q + 1) → ℤ)
    (wInit : K.Chain R q) : PrismChain K R (q + 1) × K.Chain R q × ℤ :=
  (orderedSimplices K R z s f t).foldl (liftStep K R q z t) (0, wInit, s)
/-- Definitional unfolding of `liftCycleEasyState`. -/
theorem liftCycleEasyState_def (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) :
    liftCycleEasyState K R q z s f t wInit =
      (orderedSimplices K R z s f t).foldl (liftStep K R q z t) (0, wInit, s) := by
  rw [liftCycleEasyState]
/-- Lifted `(q + 1)`-prism chain `pz` computed by `alg:lift-cycle` (`Lift-Cycle-easy`). -/
def liftCycleEasy (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ) (t : K.Simplex (q + 1) → ℤ)
    (wInit : K.Chain R q) : PrismChain K R (q + 1) :=
  let st := liftCycleEasyState K R q z s f t wInit
  st.1 + (if st.2.2 = f then 0 else horizSegLift K R st.2.2 f q st.2.1)
/-- Definitional unfolding of `liftCycleEasy`. -/
theorem liftCycleEasy_def (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) :
    liftCycleEasy K R q z s f t wInit = let st := liftCycleEasyState K R q z s f t wInit
      st.1 + (if st.2.2 = f then 0 else horizSegLift K R st.2.2 f q st.2.1) := by
  rw [liftCycleEasy]
/-- Final boundary `wFinal` accumulated by `alg:lift-cycle`. -/
def liftCycleEasyFinalW (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) : K.Chain R q :=
  (liftCycleEasyState K R q z s f t wInit).2.1
/-- Definitional unfolding of `liftCycleEasyFinalW`. -/
theorem liftCycleEasyFinalW_def (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) :
    liftCycleEasyFinalW K R q z s f t wInit =
      (liftCycleEasyState K R q z s f t wInit).2.1 := by rw [liftCycleEasyFinalW]

private theorem foldl_liftStep_w (q : ℕ) (z : K.Chain R (q + 1)) (t : K.Simplex (q + 1) → ℤ)
    (L : List (K.Simplex (q + 1))) (pz : PrismChain K R (q + 1)) (w : K.Chain R q) (l : ℤ) :
    (L.foldl (liftStep K R q z t) (pz, w, l)).2.1 =
      w + boundary K.complex R q (L.map fun τ ↦ z τ • Finsupp.single τ 1).sum := by
  induction L generalizing pz w l with
  | nil => simp
  | cons τ L' ih =>
      rw [List.foldl_cons, liftStep_def, ih, List.map_cons, List.sum_cons, map_add, map_smul]
      abel

private theorem foldl_liftStep_l (q : ℕ) (z : K.Chain R (q + 1)) (t : K.Simplex (q + 1) → ℤ)
    (L : List (K.Simplex (q + 1))) (pz : PrismChain K R (q + 1)) (w : K.Chain R q) (l : ℤ) :
    (L.foldl (liftStep K R q z t) (pz, w, l)).2.2 = L.getLast?.elim l t := by
  induction L generalizing pz w l with
  | nil => rfl
  | cons τ L' ih =>
      rw [List.foldl_cons, liftStep_def, ih]; cases L' with
      | nil => simp
      | cons τ' L'' =>
          rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil τ' L'')]
          rfl

/-- Formula for the final boundary: `wFinal = wInit + ∂(z_s^f)` (`clm:lifted-boundary`). -/
theorem liftCycleEasyFinalW_eq (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) :
    liftCycleEasyFinalW K R q z s f t wInit =
      wInit + boundary K.complex R q (zRestrict K R z t s f) := by
  rw [liftCycleEasyFinalW_def, liftCycleEasyState_def, foldl_liftStep_w,
    sum_orderedSimplices_eq_zRestrict]

/-- Vertical cell coordinate of `liftCycleEasy`. -/
@[simp] theorem liftCycleEasy_apply_vert (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q)
    (τ : K.Simplex (q + 1)) (t₀ : ℤ) (hmin : K.minTime τ ≤ t₀) (hmax : t₀ ≤ K.maxTime τ) :
    liftCycleEasy K R q z s f t wInit (PrismCell.vert τ t₀ hmin hmax) =
      if min s f ≤ t τ ∧ t τ ≤ max s f ∧ t τ = t₀ then z τ else 0 := by
  classical
  have hhoriz (l₁ l₂ : ℤ) (w₁ : K.Chain R q) : (if l₁ = l₂ then (0 : PrismChain K R (q + 1)) else
      horizSegLift K R l₁ l₂ q w₁) (PrismCell.vert τ t₀ hmin hmax) = 0 := by split_ifs <;> simp
  have hfold : ∀ (L : List (K.Simplex (q + 1))) pz w l,
      (L.foldl (liftStep K R q z t) (pz, w, l)).1 (PrismCell.vert τ t₀ hmin hmax) =
        pz (PrismCell.vert τ t₀ hmin hmax) + (L.map fun τ' ↦
          z τ' • vertSingle K R τ' (t τ') (PrismCell.vert τ t₀ hmin hmax)).sum := fun L ↦ by
    induction L with | nil => intros; simp | cons τ' L' ih =>
      intro pz w l; rw [List.foldl_cons, liftStep_def, ih, List.map_cons, List.sum_cons,
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, hhoriz, add_zero, add_assoc]
  rw [liftCycleEasy_def, liftCycleEasyState_def, Finsupp.add_apply, hhoriz, add_zero, hfold,
    Finsupp.zero_apply, zero_add, sum_map_orderedSimplices]
  simp_rw [smul_eq_mul]
  rw [sum_filter_mul_eq_ite z _ _ τ fun σ hστ ↦ by simp [vertSingle_apply_vert, hστ]]
  simp only [vertSingle_apply_vert, true_and]
  by_cases h1 : min s f ≤ t τ <;> by_cases h2 : t τ ≤ max s f <;> by_cases h3 : t τ = t₀ <;>
    simp [h1, h2, h3]

/-- Vertical coordinate `τ × t τ` of `liftCycleEasy` when `t τ ∈ [min s f, max s f]`. -/
theorem liftCycleEasy_apply_vert_self (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) (τ : K.Simplex (q + 1))
    (htmin : min s f ≤ t τ) (htmax : t τ ≤ max s f)
    (hmin : K.minTime τ ≤ t τ) (hmax : t τ ≤ K.maxTime τ) :
    liftCycleEasy K R q z s f t wInit (PrismCell.vert τ (t τ) hmin hmax) = z τ := by
  rw [liftCycleEasy_apply_vert, ite_eq_left_iff.mpr fun h ↦ absurd ⟨htmin, htmax, rfl⟩ h]

/-- `liftCycleEasy` is always supported inside `prismInterlevel K R (min s f) (max s f)`. -/
theorem liftCycleEasy_mem_prismInterlevel (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) :
    liftCycleEasy K R q z s f t wInit ∈
      (prismInterlevel K R (min s f) (max s f)).level (q + 1) := by
  have hfold_mem : ∀ (L : List (K.Simplex (q + 1))),
      (∀ τ ∈ L, min s f ≤ t τ ∧ t τ ≤ max s f) → ∀ pz w l,
      pz ∈ (prismInterlevel K R (min s f) (max s f)).level (q + 1) → min s f ≤ l ∧ l ≤ max s f →
      (L.foldl (liftStep K R q z t) (pz, w, l)).1 ∈
        (prismInterlevel K R (min s f) (max s f)).level (q + 1) ∧
        min s f ≤ (L.foldl (liftStep K R q z t) (pz, w, l)).2.2 ∧
        (L.foldl (liftStep K R q z t) (pz, w, l)).2.2 ≤ max s f := fun L ↦ by
    induction L with | nil => exact fun _ _ _ _ hpz hl ↦ ⟨hpz, hl⟩ | cons τ L' ih =>
      intro hL pz w l hpz hl; have hτ := hL τ (List.mem_cons_self ..)
      rw [List.foldl_cons, liftStep_def]
      refine ih (fun σ hσ ↦ hL σ (List.mem_cons_of_mem _ hσ)) _ _ _ (add_mem (add_mem hpz
        (Submodule.smul_mem _ _ ?_)) ?_) hτ
      · rw [prismInterlevel_level, vertSingle_def]; split_ifs
        exacts [Finsupp.single_mem_supported R 1 ⟨by simpa using hτ.1, by simpa using hτ.2⟩,
          zero_mem _]
      · split_ifs
        exacts [zero_mem _, horizSegLift_mem_prismInterlevel K R hl.1 hl.2 hτ.1 hτ.2 q w]
  rw [liftCycleEasy_def, liftCycleEasyState_def]
  have hfold := hfold_mem (orderedSimplices K R z s f t)
    (fun τ hτ ↦ ((mem_orderedSimplices_iff K R z s f t τ).mp hτ).2) 0 wInit s (zero_mem _)
    ⟨min_le_left _ _, le_max_left _ _⟩
  refine add_mem hfold.1 ?_; split_ifs
  exacts [zero_mem _, horizSegLift_mem_prismInterlevel K R hfold.2.1 hfold.2.2
    (min_le_right _ _) (le_max_right _ _) q _]

end EasyAlgorithm

/-! ### 3. Reinterpreted Algorithm `liftCycle` and Equivalence -/

section ReinterpretedAlgorithm
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

/-- Finite set of `q`-simplices in `wInit` or faces of active simplices of `z`. -/
def activeFaces {q : ℕ} (z : K.Chain R (q + 1)) (s f : ℤ) (t : K.Simplex (q + 1) → ℤ)
    (wInit : K.Chain R q) : Finset (K.Simplex q) :=
  let _ := Classical.decEq (K.Simplex q)
  wInit.support ∪ (z.support.filter (fun τ ↦ min s f ≤ t τ ∧ t τ ≤ max s f)).biUnion
    (fun τ ↦ Finset.univ.image fun r : Fin (q + 2) ↦ face K.complex r τ)
/-- Definitional unfolding of `activeFaces`. -/
theorem activeFaces_def {q : ℕ} (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) :
    activeFaces K R z s f t wInit = let _ := Classical.decEq (K.Simplex q)
      wInit.support ∪ (z.support.filter (fun τ ↦ min s f ≤ t τ ∧ t τ ≤ max s f)).biUnion
        (fun τ ↦ Finset.univ.image fun r : Fin (q + 2) ↦ face K.complex r τ) := by
  rw [activeFaces]
/-- Membership characterization for `activeFaces`. -/
@[simp] theorem mem_activeFaces_iff {q : ℕ} (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) (σ : K.Simplex q) :
    σ ∈ activeFaces K R z s f t wInit ↔
      σ ∈ wInit.support ∨ ∃ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f ∧
        ∃ r : Fin (q + 2), face K.complex r τ = σ := by
  classical
  rw [activeFaces_def]; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.imp id fun ⟨τ, ⟨h1, h2, h3⟩, r, hr⟩ ↦ ⟨τ, h1, h2, h3, r, hr⟩,
    fun h ↦ h.imp id fun ⟨τ, h1, h2, h3, r, hr⟩ ↦ ⟨τ, ⟨h1, h2, h3⟩, r, hr⟩⟩

/-- Single coface transition step `(pz, c, l) ↦ (pz', c', t τ)` for `σ`. -/
def liftSigmaStep (q : ℕ) (z : K.Chain R (q + 1)) (t : K.Simplex (q + 1) → ℤ)
    (σ : K.Simplex q) (st : PrismChain K R (q + 1) × R × ℤ) (τ : K.Simplex (q + 1)) :
    PrismChain K R (q + 1) × R × ℤ :=
  let (pz, c, l) := st
  (pz + (if l = t τ then 0 else c • horizSegSingle K R σ l (t τ)),
   c + z τ * boundary K.complex R q (Finsupp.single τ 1) σ, t τ)
/-- Definitional unfolding of `liftSigmaStep`. -/
theorem liftSigmaStep_def (q : ℕ) (z : K.Chain R (q + 1)) (t : K.Simplex (q + 1) → ℤ)
    (σ : K.Simplex q) (pz : PrismChain K R (q + 1)) (c : R) (l : ℤ)
    (τ : K.Simplex (q + 1)) :
    liftSigmaStep K R q z t σ (pz, c, l) τ =
      (pz + (if l = t τ then 0 else c • horizSegSingle K R σ l (t τ)),
       c + z τ * boundary K.complex R q (Finsupp.single τ 1) σ, t τ) := by rw [liftSigmaStep]
/-- Accumulated horizontal prism chain contributed by `σ` in `alg:lift-cycle-reinterpreted`. -/
def liftSigma (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ) (t : K.Simplex (q + 1) → ℤ)
    (wInit : K.Chain R q) (σ : K.Simplex q) : PrismChain K R (q + 1) :=
  let _ := Classical.propDecidable
  let cofaces := (orderedSimplices K R z s f t).filter
    (fun τ ↦ decide (∃ r : Fin (q + 2), face K.complex r τ = σ))
  let st := cofaces.foldl (liftSigmaStep K R q z t σ) (0, wInit σ, s)
  st.1 + (if st.2.2 = f then 0 else st.2.1 • horizSegSingle K R σ st.2.2 f)
/-- Definitional unfolding of `liftSigma`. -/
theorem liftSigma_def (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ) (t : K.Simplex (q + 1) → ℤ)
    (wInit : K.Chain R q) (σ : K.Simplex q) :
    liftSigma K R q z s f t wInit σ = let _ := Classical.propDecidable
      let cofaces := (orderedSimplices K R z s f t).filter
        (fun τ ↦ decide (∃ r : Fin (q + 2), face K.complex r τ = σ))
      let st := cofaces.foldl (liftSigmaStep K R q z t σ) (0, wInit σ, s)
      st.1 + (if st.2.2 = f then 0 else st.2.1 • horizSegSingle K R σ st.2.2 f) := by
  rw [liftSigma]
/-- Lifted `(q + 1)`-prism chain computed by `alg:lift-cycle-reinterpreted`. -/
def liftCycle (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ) (t : K.Simplex (q + 1) → ℤ)
    (wInit : K.Chain R q) : PrismChain K R (q + 1) :=
  (∑ τ ∈ z.support.filter (fun τ ↦ min s f ≤ t τ ∧ t τ ≤ max s f),
      z τ • vertSingle K R τ (t τ)) +
    ∑ σ ∈ activeFaces K R z s f t wInit, liftSigma K R q z s f t wInit σ
/-- Definitional unfolding of `liftCycle`. -/
theorem liftCycle_def (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ) (t : K.Simplex (q + 1) → ℤ)
    (wInit : K.Chain R q) :
    liftCycle K R q z s f t wInit =
      (∑ τ ∈ z.support.filter (fun τ ↦ min s f ≤ t τ ∧ t τ ≤ max s f),
          z τ • vertSingle K R τ (t τ)) +
        ∑ σ ∈ activeFaces K R z s f t wInit, liftSigma K R q z s f t wInit σ := by
  rw [liftCycle]

private def segContrib (q : ℕ) (z : K.Chain R (q + 1)) (t : K.Simplex (q + 1) → ℤ)
    (σ : K.Simplex q) (L : List (K.Simplex (q + 1))) (c : R) (l f : ℤ) :
    PrismChain K R (q + 1) :=
  let st := L.foldl (liftSigmaStep K R q z t σ) (0, c, l)
  st.1 + st.2.1 • horizSegSingle K R σ st.2.2 f

private theorem foldl_liftSigmaStep_c (q : ℕ) (z : K.Chain R (q + 1))
    (t : K.Simplex (q + 1) → ℤ) (σ : K.Simplex q) (L : List (K.Simplex (q + 1)))
    (pz : PrismChain K R (q + 1)) (c : R) (l : ℤ) :
    (L.foldl (liftSigmaStep K R q z t σ) (pz, c, l)).2.1 =
      c + (L.map fun τ ↦ z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum := by
  induction L generalizing pz c l with
  | nil => simp
  | cons τ L' ih =>
      rw [List.foldl_cons, liftSigmaStep_def, ih, List.map_cons, List.sum_cons, add_assoc]

private theorem foldl_liftSigmaStep_l (q : ℕ) (z : K.Chain R (q + 1))
    (t : K.Simplex (q + 1) → ℤ) (σ : K.Simplex q) (L : List (K.Simplex (q + 1)))
    (pz : PrismChain K R (q + 1)) (c : R) (l : ℤ) :
    (L.foldl (liftSigmaStep K R q z t σ) (pz, c, l)).2.2 = L.getLast?.elim l t := by
  induction L generalizing pz c l with
  | nil => rfl
  | cons τ L' ih =>
      rw [List.foldl_cons, liftSigmaStep_def, ih]; cases L' with
      | nil => simp
      | cons τ' L'' =>
          rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil τ' L'')]
          rfl

private theorem segContrib_cons (q : ℕ) (z : K.Chain R (q + 1)) (t : K.Simplex (q + 1) → ℤ)
    (σ : K.Simplex q) (τ : K.Simplex (q + 1)) (L : List (K.Simplex (q + 1))) (c : R)
    (l f : ℤ) :
    segContrib K R q z t σ (τ :: L) c l f = c • horizSegSingle K R σ l (t τ) +
      segContrib K R q z t σ L
        (c + z τ * boundary K.complex R q (Finsupp.single τ 1) σ) (t τ) f := by
  have hfst : ∀ (M : List (K.Simplex (q + 1))) pz c₀ l₀,
      (M.foldl (liftSigmaStep K R q z t σ) (pz, c₀, l₀)).1 =
        pz + (M.foldl (liftSigmaStep K R q z t σ) (0, c₀, l₀)).1 := fun M ↦ by
    induction M with | nil => intros; simp | cons _ _ ih =>
      intro pz c₀ l₀; simp only [List.foldl_cons, liftSigmaStep_def]
      rw [ih (pz + _), ih (0 + _), zero_add, add_assoc]
  have hsnd : ∀ (M : List (K.Simplex (q + 1))) pz₁ pz₂ c₀ l₀,
      (M.foldl (liftSigmaStep K R q z t σ) (pz₁, c₀, l₀)).2 =
        (M.foldl (liftSigmaStep K R q z t σ) (pz₂, c₀, l₀)).2 := fun M ↦ by
    induction M with | nil => intros; rfl | cons _ _ ih =>
      intros; simp only [List.foldl_cons, liftSigmaStep_def]; exact ih _ _ _ _
  simp only [segContrib, List.foldl_cons, liftSigmaStep_def]
  rw [hfst L (0 + _), hsnd L (0 + _) 0, zero_add, add_assoc]
  split_ifs with h <;> [rw [h, horizSegSingle_self, smul_zero]; rfl]

private theorem segContrib_filter (q : ℕ) (z : K.Chain R (q + 1))
    (t : K.Simplex (q + 1) → ℤ) (σ : K.Simplex q) (L : List (K.Simplex (q + 1)))
    (p : K.Simplex (q + 1) → Bool)
    (hp : ∀ τ ∈ L, p τ = false → boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (c : R) (l f : ℤ) :
    segContrib K R q z t σ (L.filter p) c l f = segContrib K R q z t σ L c l f := by
  have heq_l : ∀ M c₀ l₁ l₂, segContrib K R q z t σ M c₀ l₁ f - c₀ • horizSegSingle K R σ l₁ f =
      segContrib K R q z t σ M c₀ l₂ f - c₀ • horizSegSingle K R σ l₂ f := fun M c₀ l₁ l₂ ↦ by
    cases M with | nil => simp [segContrib] | cons τ M' =>
      rw [segContrib_cons, segContrib_cons]
      have hsub (l₀ : ℤ) : c₀ • horizSegSingle K R σ l₀ (t τ) - c₀ • horizSegSingle K R σ l₀ f =
          - (c₀ • horizSegSingle K R σ (t τ) f) := by
        rw [← smul_sub, ← horizSegSingle_add_horizSegSingle K R σ l₀ (t τ) f,
          sub_add_cancel_left, smul_neg]
      simp_rw [add_sub_right_comm, hsub]
  induction L generalizing c l with
  | nil => simp
  | cons τ L' ih =>
      have hp' := fun τ' hτ' ↦ hp τ' (List.mem_cons_of_mem _ hτ')
      by_cases hpt : p τ = true
      · rw [List.filter_cons_of_pos hpt, segContrib_cons, segContrib_cons, ih hp']
      · have hbd := hp τ (List.mem_cons_self ..) (Bool.eq_false_iff.mpr hpt)
        rw [List.filter_cons_of_neg hpt, segContrib_cons, hbd, mul_zero, add_zero, ih hp']
        rw [sub_eq_iff_eq_add.mp (heq_l L' c (t τ) l), add_comm (c • _), add_assoc,
          add_comm _ (c • horizSegSingle K R σ l (t τ)), ← smul_add,
          horizSegSingle_add_horizSegSingle, sub_add_cancel]

private theorem liftCycleEasy_split_eq (q : ℕ) (z : K.Chain R (q + 1)) (f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (S : Finset (K.Simplex q)) (L : List (K.Simplex (q + 1)))
    (pz : PrismChain K R (q + 1)) (w : K.Chain R q) (l : ℤ) (hw : w.support ⊆ S)
    (hL : ∀ τ ∈ L, (boundary K.complex R q (Finsupp.single τ 1)).support ⊆ S) :
    let st := L.foldl (liftStep K R q z t) (pz, w, l)
    st.1 + (if st.2.2 = f then 0 else horizSegLift K R st.2.2 f q st.2.1) =
      pz + (L.map fun τ ↦ z τ • vertSingle K R τ (t τ)).sum +
        ∑ σ ∈ S, segContrib K R q z t σ L (w σ) l f := by
  have hseg : ∀ l₁ l₂ (w₀ : K.Chain R q), w₀.support ⊆ S →
      horizSegLift K R l₁ l₂ q w₀ = ∑ σ ∈ S, w₀ σ • horizSegSingle K R σ l₁ l₂ := by
    classical
    intro l₁ l₂ w₀ hw₀; rw [horizSegLift_def, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_subset hw₀ fun σ _ hσ ↦ by rw [Finsupp.notMem_support_iff.mp hσ, zero_smul]
  induction L generalizing pz w l with
  | nil =>
      rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]; dsimp only
      have hsum : ∑ σ ∈ S, segContrib K R q z t σ [] (w σ) l f = horizSegLift K R l f q w := by
        rw [hseg l f w hw]; exact Finset.sum_congr rfl fun σ _ ↦ by simp [segContrib]
      rw [hsum]; split_ifs with hlf <;> [rw [hlf, horizSegLift_self, LinearMap.zero_apply]; rfl]
  | cons τ L' ih =>
      simp only [List.foldl_cons, liftStep_def, List.map_cons, List.sum_cons]
      have hbd_supp : (w + z τ • boundary K.complex R q (Finsupp.single τ 1)).support ⊆ S := by
        classical
        intro σ hσ; rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h1 | h2
        exacts [hw h1, hL τ (List.mem_cons_self ..) (Finsupp.support_smul h2)]
      rw [ih _ _ _ hbd_supp fun τ' hτ' ↦ hL τ' (List.mem_cons_of_mem _ hτ')]
      have hite : (if l = t τ then (0 : PrismChain K R (q + 1)) else
          horizSegLift K R l (t τ) q w) = horizSegLift K R l (t τ) q w := by
        split_ifs with hlt <;> [rw [hlt, horizSegLift_self, LinearMap.zero_apply]; rfl]
      rw [hite, hseg l (t τ) w hw, show ∑ σ ∈ S, segContrib K R q z t σ (τ :: L') (w σ) l f =
        ∑ σ ∈ S, w σ • horizSegSingle K R σ l (t τ) + ∑ σ ∈ S, segContrib K R q z t σ L'
          ((w + z τ • boundary K.complex R q (Finsupp.single τ 1)) σ) (t τ) f from by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun σ _ ↦ by
          rw [segContrib_cons, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]]
      abel

/-- Equivalence of Appendix A (`liftCycleEasy`) and Section 4 (`liftCycle`). -/
theorem liftCycleEasy_eq_liftCycle (q : ℕ) (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) :
    liftCycleEasy K R q z s f t wInit = liftCycle K R q z s f t wInit := by
  rw [liftCycleEasy_def, liftCycleEasyState_def, liftCycle_def]
  rw [liftCycleEasy_split_eq K R q z f t (activeFaces K R z s f t wInit)
    (orderedSimplices K R z s f t) 0 wInit s
    (fun σ hσ ↦ (mem_activeFaces_iff K R z s f t wInit σ).mpr (Or.inl hσ))
    (fun τ hτ σ hσ ↦ by
      rw [mem_orderedSimplices_iff] at hτ; rw [Finsupp.mem_support_iff] at hσ
      obtain ⟨r, hr⟩ := exists_face_eq_of_boundary_single_ne_zero K R τ σ hσ
      exact (mem_activeFaces_iff K R z s f t wInit σ).mpr
        (Or.inr ⟨τ, hτ.1, hτ.2.1, hτ.2.2, r, hr⟩)),
    zero_add]
  congr 1
  · exact sum_map_orderedSimplices K R z s f t fun τ ↦ z τ • vertSingle K R τ (t τ)
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_; let _ := Classical.propDecidable
    have hliftsig : liftSigma K R q z s f t wInit σ = segContrib K R q z t σ
        ((orderedSimplices K R z s f t).filter fun τ ↦
          decide (∃ r : Fin (q + 2), face K.complex r τ = σ)) (wInit σ) s f := by
      rw [liftSigma_def]; dsimp only [segContrib]
      split_ifs with h <;> [rw [h, horizSegSingle_self, smul_zero]; rfl]
    rw [hliftsig]; refine (segContrib_filter K R q z t σ (orderedSimplices K R z s f t) _
      (fun τ _ hneg ↦ by
        by_contra hne; obtain ⟨r, hr⟩ := exists_face_eq_of_boundary_single_ne_zero K R τ σ hne
        simp only [decide_eq_false_iff_not] at hneg; exact hneg ⟨r, hr⟩) (wInit σ) s f).symm

end ReinterpretedAlgorithm

/-! ### 4. Prism Membership of Steps and Lifted Boundary Formula (`clm:lifted-boundary`) -/

section PrismMembershipAndBoundary
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

private theorem mem_of_getLast?_eq_some {α : Type*} {L : List α} {x : α}
    (h : L.getLast? = some x) : x ∈ L := by
  induction L with | nil => simp at h | cons a L' ih =>
    cases L' with | nil => simp_all | cons _ _ =>
      rw [List.getLast?_cons_cons] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem pairwise_split_endpoints {α : Type*} {r : ℤ → ℤ → Prop} {t : α → ℤ}
    {L₁ L₂ : List α} {s f : ℤ} (hp : (L₁ ++ L₂).Pairwise fun τ₁ τ₂ ↦ r (t τ₁) (t τ₂))
    (hrefl : ∀ a, r a a) (hsf : r s f)
    (hmem₁ : ∀ τ ∈ L₁, r s (t τ) ∧ r (t τ) f) (hmem₂ : ∀ τ ∈ L₂, r s (t τ) ∧ r (t τ) f) :
    let l₁ := L₁.getLast?.elim s t; let next := L₂.head?.elim f t
    r s l₁ ∧ r next f ∧ r l₁ next ∧ (∀ τ ∈ L₁, r s (t τ) ∧ r (t τ) l₁) ∧
      (∀ τ ∈ L₂, r next (t τ)) := by
  dsimp only
  have hp1 := hp.sublist (List.sublist_append_left L₁ L₂)
  have hp2 := hp.sublist (List.sublist_append_right L₁ L₂)
  have hlast_rel : ∀ (L : List α), L.Pairwise (fun τ₁ τ₂ ↦ r (t τ₁) (t τ₂)) →
      ∀ {τ τlast}, L.getLast? = some τlast → τ ∈ L → r (t τ) (t τlast) := fun L ↦ by
    induction L with | nil => intros _ _ _ h _; simp at h | cons a L' ih =>
      intro hpa τ τlast hlast hτ; cases L' with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq, List.mem_singleton] at hlast hτ
          subst hτ hlast; exact hrefl _
      | cons _ _ =>
          rw [List.getLast?_cons_cons] at hlast; rw [List.pairwise_cons] at hpa
          rcases List.mem_cons.mp hτ with rfl | hτ'
          exacts [hpa.1 _ (mem_of_getLast?_eq_some hlast), ih hpa.2 hlast hτ']
  refine ⟨?_, ?_, ?_, fun τ hτ ↦ ⟨(hmem₁ τ hτ).1, ?_⟩, fun τ hτ ↦ ?_⟩
  · cases h : L₁.getLast? <;> [exact hrefl _; exact (hmem₁ _ (mem_of_getLast?_eq_some h)).1]
  · cases h : L₂.head? <;> [exact hrefl _; exact (hmem₂ _ (List.mem_of_head? h)).2]
  · cases h1 : L₁.getLast? <;> cases h2 : L₂.head?
    exacts [hsf, (hmem₂ _ (List.mem_of_head? h2)).1, (hmem₁ _ (mem_of_getLast?_eq_some h1)).2,
      (List.pairwise_append.mp hp).2.2 _ (mem_of_getLast?_eq_some h1) _ (List.mem_of_head? h2)]
  · cases h : L₁.getLast? with
    | none => exact False.elim (List.ne_nil_of_mem hτ (List.getLast?_eq_none_iff.mp h))
    | some _ => exact hlast_rel L₁ hp1 h hτ
  · cases L₂ with | nil => simp at hτ | cons _ _ =>
      rcases List.mem_cons.mp hτ with rfl | hb'
      exacts [hrefl _, (List.pairwise_cons.mp hp2).1 τ hb']

private theorem outside_boundary_eq_zero_of_superlevel {q : ℕ} {z : K.Chain R (q + 1)}
    {s f : ℤ} {t : K.Simplex (q + 1) → ℤ} (hz : z ∈ (K.superlevelChains R s).level (q + 1))
    (ht_inter : ∀ τ ∈ z.support, s ≤ K.maxTime τ → K.minTime τ ≤ f → s ≤ t τ ∧ t τ ≤ f) :
    ∀ τ ∈ z.support, t τ < s ∨ f < t τ → ∀ σ : K.Simplex q, s ≤ K.maxTime σ →
      K.maxTime σ < f → boundary K.complex R q (Finsupp.single τ 1) σ = 0 := by
  intro τ hτ _ σ _ hσmax; by_contra hne
  obtain ⟨r, hr⟩ := exists_face_eq_of_boundary_single_ne_zero K R τ σ hne
  rw [superlevelChains_level, Finsupp.mem_supported] at hz
  have hτsup : s ≤ K.maxTime τ := by simpa [mem_superlevel_iff] using hz hτ
  have := hr ▸ K.face_maxTime_lt r τ; have := K.minTime_lt_maxTime τ
  have := ht_inter τ hτ hτsup (by omega); omega

private theorem outside_boundary_eq_zero_of_sublevel {q : ℕ} {z : K.Chain R (q + 1)}
    {s f : ℤ} {t : K.Simplex (q + 1) → ℤ} (hz : z ∈ (K.sublevelChains R s).level (q + 1))
    (ht_inter : ∀ τ ∈ z.support, f ≤ K.maxTime τ → K.minTime τ ≤ s → f ≤ t τ ∧ t τ ≤ s) :
    ∀ τ ∈ z.support, t τ < f ∨ s < t τ → ∀ σ : K.Simplex q, f < K.minTime σ →
      K.minTime σ ≤ s → boundary K.complex R q (Finsupp.single τ 1) σ = 0 := by
  intro τ hτ _ σ hσmin _; by_contra hne
  obtain ⟨r, hr⟩ := exists_face_eq_of_boundary_single_ne_zero K R τ σ hne
  rw [sublevelChains_level, Finsupp.mem_supported] at hz
  have hτsub : K.minTime τ ≤ s := by simpa [mem_sublevel_iff] using hz hτ
  have := hr ▸ K.face_minTime_lt r τ; have := K.minTime_lt_maxTime τ
  have := ht_inter τ hτ (by omega) hτsub; omega

private theorem sublist_contradiction {q : ℕ} {z : K.Chain R (q + 1)} {s f : ℤ}
    {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q} (C₁ C₂ : List (K.Simplex (q + 1)))
    (hsub : List.Sublist (C₁ ++ C₂) (orderedSimplices K R z s f t)) (σ : K.Simplex q)
    (hother : ∀ τ ∈ orderedSimplices K R z s f t, τ ∉ C₁ ++ C₂ →
      boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (hC₂_zero : ∀ τ ∈ C₂, boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (hfull : boundary K.complex R q z σ = boundary K.complex R q (zRestrict K R z t s f) σ)
    (hzero : (wInit + boundary K.complex R q z) σ = 0) :
    wInit σ + (C₁.map fun τ ↦ z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum = 0 := by
  classical
  have happly : ∀ L : List (K.Simplex (q + 1)),
      boundary K.complex R q (L.map fun τ ↦ z τ • Finsupp.single τ (1 : R)).sum σ =
        (L.map fun τ ↦ z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum := fun L ↦ by
    induction L with | nil => simp | cons τ L' ih =>
      simp only [List.map_cons, List.sum_cons, map_add, map_smul, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul, ih]
  have hnd := orderedSimplices_nodup K R z s f t
  have hzres : boundary K.complex R q (zRestrict K R z t s f) σ =
      ((C₁ ++ C₂).map fun τ ↦ z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum := by
    rw [← sum_orderedSimplices_eq_zRestrict K R z s f t, happly, ← List.sum_toFinset _ hnd,
      ← List.sum_toFinset _ (hnd.sublist hsub)]
    exact (Finset.sum_subset (fun τ hτ ↦ List.mem_toFinset.mpr
      (hsub.subset (List.mem_toFinset.mp hτ))) fun τ h1 h2 ↦ by
        rw [List.mem_toFinset] at h1 h2; rw [hother τ h1 h2, mul_zero]).symm
  rw [List.map_append, List.sum_append, List.sum_eq_zero (l := C₂.map _) fun x hx ↦ by
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx; rw [hC₂_zero τ hτ, mul_zero], add_zero] at hzres
  rw [← hzres, ← hfull, ← Finsupp.add_apply]; exact hzero

private theorem sigma_alive_in_prefix {q : ℕ} {z : K.Chain R (q + 1)} (s f : ℤ)
    {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q} {C₁ C₂ : List (K.Simplex (q + 1))}
    (hsub : List.Sublist (C₁ ++ C₂) (orderedSimplices K R z s f t))
    (hwInit : wInit ∈ (K.intervalChains R s s).level q)
    (ht_alive : ∀ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f → K.aliveAt τ (t τ))
    {σ : K.Simplex q} (hcnz : wInit σ + (C₁.map fun τ ↦
      z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum ≠ 0) :
    ∃ t₀ : ℤ, (t₀ = s ∨ ∃ τ ∈ C₁, t τ = t₀) ∧ K.minTime σ ≤ t₀ ∧ t₀ ≤ K.maxTime σ := by
  have hor : wInit σ ≠ 0 ∨ ∃ τ ∈ C₁, boundary K.complex R q (Finsupp.single τ 1) σ ≠ 0 := by
    by_contra hno; push Not at hno; apply hcnz; rw [hno.1, zero_add]
    exact List.sum_eq_zero fun x hx ↦ by
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hx; rw [hno.2 τ hτ, mul_zero]
  rcases hor with hinit | ⟨τ, hτ, hface⟩
  · rw [intervalChains_level, Finsupp.mem_supported] at hwInit
    have hmem := hwInit (Finsupp.mem_support_iff.mpr hinit)
    rw [mem_intervalSubcomplex_iff] at hmem; exact ⟨s, Or.inl rfl, hmem.2, hmem.1⟩
  · obtain ⟨r, hr⟩ := exists_face_eq_of_boundary_single_ne_zero K R τ σ hface
    have hm := (mem_orderedSimplices_iff K R z s f t τ).mp
      (hsub.subset (List.mem_append_left C₂ hτ))
    have ha := (aliveAt_iff K τ (t τ)).mp (ht_alive τ hm.1 hm.2)
    exact ⟨t τ, Or.inr ⟨τ, hτ, rfl⟩, (hr ▸ K.face_minTime_le r τ).trans ha.1,
      ha.2.trans (hr ▸ K.face_maxTime_ge r τ)⟩

private theorem sublist_coeff_in_prism_of_le {q : ℕ} {z : K.Chain R (q + 1)} {s f : ℤ}
    (hsf : s ≤ f) {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hwInit : wInit ∈ (K.intervalChains R s s).level q)
    (ht_alive : ∀ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f → K.aliveAt τ (t τ))
    (houtside : ∀ τ ∈ z.support, t τ < s ∨ f < t τ → ∀ σ : K.Simplex q, s ≤ K.maxTime σ →
      K.maxTime σ < f → boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (hbdry : ∀ σ : K.Simplex q, s ≤ K.maxTime σ → K.maxTime σ < f →
      (wInit + boundary K.complex R q z) σ = 0)
    (C₁ C₂ : List (K.Simplex (q + 1)))
    (hsub : List.Sublist (C₁ ++ C₂) (orderedSimplices K R z s f t)) (σ : K.Simplex q)
    (hother : ∀ τ ∈ orderedSimplices K R z s f t, τ ∉ C₁ ++ C₂ →
      boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (hcnz : wInit σ + (C₁.map fun τ ↦
      z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum ≠ 0) :
    let l₁ := C₁.getLast?.elim s t; let next := C₂.head?.elim f t
    K.minTime σ ≤ min l₁ next ∧ max l₁ next ≤ K.maxTime σ := by
  have hm : ∀ {τ}, τ ∈ orderedSimplices K R z s f t → s ≤ t τ ∧ t τ ≤ f := fun h ↦ by
    simpa [hsf] using ((mem_orderedSimplices_iff K R z s f t _).mp h).2
  obtain ⟨hs_l₁, hnext_f, hl₁_next, hC₁_le, hC₂_ge⟩ := pairwise_split_endpoints
    ((pairwise_orderedSimplices_le K R z hsf t).sublist hsub) (fun _ ↦ le_rfl) hsf
    (fun _ h ↦ hm (hsub.subset (List.mem_append_left C₂ h)))
    (fun _ h ↦ hm (hsub.subset (List.mem_append_right C₁ h)))
  obtain ⟨t₀, hpref, hmin0, hmax0⟩ := sigma_alive_in_prefix K R s f hsub hwInit ht_alive hcnz
  have hmin_le : K.minTime σ ≤ C₁.getLast?.elim s t := by
    rcases hpref with rfl | ⟨τ, hτ, rfl⟩; exacts [hmin0.trans hs_l₁, hmin0.trans (hC₁_le τ hτ).2]
  have hs_max : s ≤ K.maxTime σ := by
    rcases hpref with rfl | ⟨τ, hτ, rfl⟩; exacts [hmax0, (hC₁_le τ hτ).1.trans hmax0]
  have hnext_le_max : C₂.head?.elim f t ≤ K.maxTime σ := by
    by_contra hlt; rw [not_le] at hlt; have hσltf : K.maxTime σ < f := hlt.trans_le hnext_f
    refine hcnz (sublist_contradiction K R C₁ C₂ hsub σ hother ?_ ?_ (hbdry σ hs_max hσltf))
    · intro τ hτ; by_contra hne_τ
      obtain ⟨r, hr⟩ := exists_face_eq_of_boundary_single_ne_zero K R τ σ hne_τ
      have hmτ := (mem_orderedSimplices_iff K R z s f t τ).mp
        (hsub.subset (List.mem_append_right C₁ hτ))
      have := (aliveAt_iff K τ (t τ)).mp (ht_alive τ hmτ.1 hmτ.2)
      have := hr ▸ K.face_maxTime_ge r τ; have := hC₂_ge τ hτ; omega
    · refine (boundary_zRestrict_apply_eq_of_forall K R fun τ hτ hne_τ ↦ ?_).symm
      by_contra hnout; simp only [hsf, min_eq_left, max_eq_right] at hnout
      exact hne_τ (houtside τ hτ (by omega) σ hs_max hσltf)
  dsimp only; rw [min_eq_left hl₁_next, max_eq_right hl₁_next]; exact ⟨hmin_le, hnext_le_max⟩

private theorem sublist_coeff_in_prism_of_lt {q : ℕ} {z : K.Chain R (q + 1)} {s f : ℤ}
    (hfs : f < s) {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hwInit : wInit ∈ (K.intervalChains R s s).level q)
    (ht_alive : ∀ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f → K.aliveAt τ (t τ))
    (houtside : ∀ τ ∈ z.support, t τ < f ∨ s < t τ → ∀ σ : K.Simplex q, f < K.minTime σ →
      K.minTime σ ≤ s → boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (hbdry : ∀ σ : K.Simplex q, f < K.minTime σ → K.minTime σ ≤ s →
      (wInit + boundary K.complex R q z) σ = 0)
    (C₁ C₂ : List (K.Simplex (q + 1)))
    (hsub : List.Sublist (C₁ ++ C₂) (orderedSimplices K R z s f t)) (σ : K.Simplex q)
    (hother : ∀ τ ∈ orderedSimplices K R z s f t, τ ∉ C₁ ++ C₂ →
      boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (hcnz : wInit σ + (C₁.map fun τ ↦
      z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum ≠ 0) :
    let l₁ := C₁.getLast?.elim s t; let next := C₂.head?.elim f t
    K.minTime σ ≤ min l₁ next ∧ max l₁ next ≤ K.maxTime σ := by
  have hm : ∀ {τ}, τ ∈ orderedSimplices K R z s f t → t τ ≤ s ∧ f ≤ t τ := fun h ↦ by
    have hh := ((mem_orderedSimplices_iff K R z s f t _).mp h).2
    rw [min_eq_right hfs.le, max_eq_left hfs.le] at hh; exact ⟨hh.2, hh.1⟩
  obtain ⟨hl₁_s, hf_next, hnext_l₁, hC₁_ge, hC₂_le⟩ := pairwise_split_endpoints
    (r := fun a b ↦ b ≤ a) ((pairwise_orderedSimplices_ge K R z hfs t).sublist hsub)
    (fun _ ↦ le_rfl) hfs.le (fun _ h ↦ hm (hsub.subset (List.mem_append_left C₂ h)))
    (fun _ h ↦ hm (hsub.subset (List.mem_append_right C₁ h)))
  obtain ⟨t₀, hpref, hmin0, hmax0⟩ := sigma_alive_in_prefix K R s f hsub hwInit ht_alive hcnz
  have hl₁_max : C₁.getLast?.elim s t ≤ K.maxTime σ := by
    rcases hpref with rfl | ⟨τ, hτ, rfl⟩; exacts [hl₁_s.trans hmax0, (hC₁_ge τ hτ).2.trans hmax0]
  have hmin_s : K.minTime σ ≤ s := by
    rcases hpref with rfl | ⟨τ, hτ, rfl⟩; exacts [hmin0, hmin0.trans (hC₁_ge τ hτ).1]
  have hmin_next : K.minTime σ ≤ C₂.head?.elim f t := by
    by_contra hgt; rw [not_le] at hgt; have hf_min : f < K.minTime σ := hf_next.trans_lt hgt
    refine hcnz (sublist_contradiction K R C₁ C₂ hsub σ hother ?_ ?_ (hbdry σ hf_min hmin_s))
    · intro τ hτ; by_contra hne_τ
      obtain ⟨r, hr⟩ := exists_face_eq_of_boundary_single_ne_zero K R τ σ hne_τ
      have hmτ := (mem_orderedSimplices_iff K R z s f t τ).mp
        (hsub.subset (List.mem_append_right C₁ hτ))
      have := (aliveAt_iff K τ (t τ)).mp (ht_alive τ hmτ.1 hmτ.2)
      have := hr ▸ K.face_minTime_le r τ; have := hC₂_le τ hτ; omega
    · refine (boundary_zRestrict_apply_eq_of_forall K R fun τ hτ hne_τ ↦ ?_).symm
      by_contra hnout; simp only [min_eq_right hfs.le, max_eq_left hfs.le] at hnout
      exact hne_τ (houtside τ hτ (by omega) σ hf_min hmin_s)
  dsimp only; rw [min_eq_right hnext_l₁, max_eq_left hnext_l₁]; exact ⟨hmin_next, hl₁_max⟩

private theorem foldl_liftStep_w_apply {q : ℕ} (z : K.Chain R (q + 1)) (t : K.Simplex (q + 1) → ℤ)
    (L : List (K.Simplex (q + 1))) (wInit : K.Chain R q) (s : ℤ) (σ : K.Simplex q) :
    (L.foldl (liftStep K R q z t) (0, wInit, s)).2.1 σ =
      wInit σ + (L.map fun τ ↦ z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum := by
  rw [foldl_liftStep_w, Finsupp.add_apply, map_list_sum, List.map_map]; congr 1
  induction L with | nil => simp | cons τ L' ih =>
    rw [List.map_cons, List.sum_cons, Function.comp_apply, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, ih, List.map_cons, List.sum_cons]

/-- Prism membership of every horizontal segment in `liftCycleEasy` when `s ≤ f`
(`Appendix A`, Claim `alg:lift-cycle`). -/
theorem liftCycleEasy_step_in_prism_of_le {q : ℕ} {z : K.Chain R (q + 1)} {s f : ℤ}
    (hsf : s ≤ f) {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hwInit : wInit ∈ (K.intervalChains R s s).level q)
    (ht_alive : ∀ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f → K.aliveAt τ (t τ))
    (houtside : ∀ τ ∈ z.support, t τ < s ∨ f < t τ → ∀ σ : K.Simplex q, s ≤ K.maxTime σ →
      K.maxTime σ < f → boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (hbdry : ∀ σ : K.Simplex q, s ≤ K.maxTime σ → K.maxTime σ < f →
      (wInit + boundary K.complex R q z) σ = 0)
    (L₁ L₂ : List (K.Simplex (q + 1))) (hsplit : L₁ ++ L₂ = orderedSimplices K R z s f t) :
    let st := L₁.foldl (liftStep K R q z t) (0, wInit, s); let next := L₂.head?.elim f t
    st.2.2 ≠ next → ∀ σ ∈ st.2.1.support,
      K.minTime σ ≤ min st.2.2 next ∧ max st.2.2 next ≤ K.maxTime σ := by
  intro st next _ σ hσ
  have hcnz : wInit σ + (L₁.map fun τ ↦
      z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum ≠ 0 := by
    rw [← foldl_liftStep_w_apply]; exact Finsupp.mem_support_iff.mp hσ
  rw [foldl_liftStep_l]
  exact sublist_coeff_in_prism_of_le K R hsf hwInit ht_alive houtside hbdry L₁ L₂
    (hsplit ▸ List.Sublist.refl _) σ (fun τ hτ hnot ↦ False.elim (hnot (hsplit ▸ hτ))) hcnz

/-- Prism membership of every horizontal segment in `liftCycleEasy` when `f < s`
(`Appendix A`, Claim `alg:lift-cycle`). -/
theorem liftCycleEasy_step_in_prism_of_lt {q : ℕ} {z : K.Chain R (q + 1)} {s f : ℤ}
    (hfs : f < s) {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hwInit : wInit ∈ (K.intervalChains R s s).level q)
    (ht_alive : ∀ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f → K.aliveAt τ (t τ))
    (houtside : ∀ τ ∈ z.support, t τ < f ∨ s < t τ → ∀ σ : K.Simplex q, f < K.minTime σ →
      K.minTime σ ≤ s → boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (hbdry : ∀ σ : K.Simplex q, f < K.minTime σ → K.minTime σ ≤ s →
      (wInit + boundary K.complex R q z) σ = 0)
    (L₁ L₂ : List (K.Simplex (q + 1))) (hsplit : L₁ ++ L₂ = orderedSimplices K R z s f t) :
    let st := L₁.foldl (liftStep K R q z t) (0, wInit, s); let next := L₂.head?.elim f t
    st.2.2 ≠ next → ∀ σ ∈ st.2.1.support,
      K.minTime σ ≤ min st.2.2 next ∧ max st.2.2 next ≤ K.maxTime σ := by
  intro st next _ σ hσ
  have hcnz : wInit σ + (L₁.map fun τ ↦
      z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum ≠ 0 := by
    rw [← foldl_liftStep_w_apply]; exact Finsupp.mem_support_iff.mp hσ
  rw [foldl_liftStep_l]
  exact sublist_coeff_in_prism_of_lt K R hfs hwInit ht_alive houtside hbdry L₁ L₂
    (hsplit ▸ List.Sublist.refl _) σ (fun τ hτ hnot ↦ False.elim (hnot (hsplit ▸ hτ))) hcnz

private theorem liftCycle_step_other {q : ℕ} (z : K.Chain R (q + 1)) (s f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (σ : K.Simplex q) (C₁ C₂ : List (K.Simplex (q + 1)))
    (hsplit : let _ := Classical.propDecidable
      C₁ ++ C₂ = (orderedSimplices K R z s f t).filter
        (fun τ ↦ decide (∃ r : Fin (q + 2), face K.complex r τ = σ))) :
    List.Sublist (C₁ ++ C₂) (orderedSimplices K R z s f t) ∧
      (∀ τ ∈ orderedSimplices K R z s f t, τ ∉ C₁ ++ C₂ →
        boundary K.complex R q (Finsupp.single τ 1) σ = 0) := by
  let _ := Classical.propDecidable
  refine ⟨by rw [show C₁ ++ C₂ = _ from hsplit]; exact List.filter_sublist, fun τ hτ hnot ↦ ?_⟩
  rw [show C₁ ++ C₂ = _ from hsplit, List.mem_filter] at hnot
  by_contra hne_τ; obtain ⟨r, hr⟩ := exists_face_eq_of_boundary_single_ne_zero K R τ σ hne_τ
  exact hnot ⟨hτ, decide_eq_true ⟨r, hr⟩⟩

/-- Prism membership of every horizontal segment in `liftCycle` when `s ≤ f` (`Section 4`). -/
theorem liftCycle_step_in_prism_of_le {q : ℕ} {z : K.Chain R (q + 1)} {s f : ℤ}
    (hsf : s ≤ f) {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hwInit : wInit ∈ (K.intervalChains R s s).level q)
    (ht_alive : ∀ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f → K.aliveAt τ (t τ))
    (houtside : ∀ τ ∈ z.support, t τ < s ∨ f < t τ → ∀ σ : K.Simplex q, s ≤ K.maxTime σ →
      K.maxTime σ < f → boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (hbdry : ∀ σ : K.Simplex q, s ≤ K.maxTime σ → K.maxTime σ < f →
      (wInit + boundary K.complex R q z) σ = 0)
    (σ : K.Simplex q) (C₁ C₂ : List (K.Simplex (q + 1)))
    (hsplit : let _ := Classical.propDecidable
      C₁ ++ C₂ = (orderedSimplices K R z s f t).filter
        (fun τ ↦ decide (∃ r : Fin (q + 2), face K.complex r τ = σ))) :
    let st := C₁.foldl (liftSigmaStep K R q z t σ) (0, wInit σ, s); let next := C₂.head?.elim f t
    st.2.2 ≠ next → st.2.1 ≠ 0 →
      K.minTime σ ≤ min st.2.2 next ∧ max st.2.2 next ≤ K.maxTime σ := by
  intro st next _ hcnz
  obtain ⟨hsub, hother⟩ := liftCycle_step_other K R z s f t σ C₁ C₂ hsplit
  have hc₁ : wInit σ + (C₁.map fun τ ↦
      z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum ≠ 0 := by
    rw [← foldl_liftSigmaStep_c]; exact hcnz
  rw [foldl_liftSigmaStep_l]; exact sublist_coeff_in_prism_of_le K R hsf hwInit ht_alive houtside
    hbdry C₁ C₂ hsub σ hother hc₁

/-- Prism membership of every horizontal segment in `liftCycle` when `f < s` (`Section 4`). -/
theorem liftCycle_step_in_prism_of_lt {q : ℕ} {z : K.Chain R (q + 1)} {s f : ℤ}
    (hfs : f < s) {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hwInit : wInit ∈ (K.intervalChains R s s).level q)
    (ht_alive : ∀ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f → K.aliveAt τ (t τ))
    (houtside : ∀ τ ∈ z.support, t τ < f ∨ s < t τ → ∀ σ : K.Simplex q, f < K.minTime σ →
      K.minTime σ ≤ s → boundary K.complex R q (Finsupp.single τ 1) σ = 0)
    (hbdry : ∀ σ : K.Simplex q, f < K.minTime σ → K.minTime σ ≤ s →
      (wInit + boundary K.complex R q z) σ = 0)
    (σ : K.Simplex q) (C₁ C₂ : List (K.Simplex (q + 1)))
    (hsplit : let _ := Classical.propDecidable
      C₁ ++ C₂ = (orderedSimplices K R z s f t).filter
        (fun τ ↦ decide (∃ r : Fin (q + 2), face K.complex r τ = σ))) :
    let st := C₁.foldl (liftSigmaStep K R q z t σ) (0, wInit σ, s); let next := C₂.head?.elim f t
    st.2.2 ≠ next → st.2.1 ≠ 0 →
      K.minTime σ ≤ min st.2.2 next ∧ max st.2.2 next ≤ K.maxTime σ := by
  intro st next _ hcnz
  obtain ⟨hsub, hother⟩ := liftCycle_step_other K R z s f t σ C₁ C₂ hsplit
  have hc₁ : wInit σ + (C₁.map fun τ ↦
      z τ * boundary K.complex R q (Finsupp.single τ 1) σ).sum ≠ 0 := by
    rw [← foldl_liftSigmaStep_c]; exact hcnz
  rw [foldl_liftSigmaStep_l]; exact sublist_coeff_in_prism_of_lt K R hfs hwInit ht_alive houtside
    hbdry C₁ C₂ hsub σ hother hc₁

private theorem prismBoundary_horizSegLift_of_cycle (l₁ l₂ : ℤ) {q : ℕ} {w : K.Chain R q}
    (hq : ((chainComplex K.complex R).d q (q - 1)).hom w = 0)
    (hmem : ∀ σ ∈ w.support, K.minTime σ ≤ min l₁ l₂ ∧ max l₁ l₂ ≤ K.maxTime σ) :
    prismBoundary K R q (horizSegLift K R l₁ l₂ q w) =
      vertLift K R l₂ q w - vertLift K R l₁ q w := by
  cases q with
  | zero => exact prismBoundary_horizSegLift_zero K R l₁ l₂ hmem
  | succ m =>
      rw [Nat.succ_sub_one, chainComplex_d] at hq
      have hbd : boundary K.complex R m w = 0 := hq
      rw [prismBoundary_horizSegLift_succ K R l₁ l₂ m hmem, hbd, map_zero, sub_zero]

private theorem prismBoundary_foldl_liftStep (q : ℕ) (z : K.Chain R (q + 1)) (f : ℤ)
    (t : K.Simplex (q + 1) → ℤ) (L : List (K.Simplex (q + 1)))
    (pz : PrismChain K R (q + 1)) (w : K.Chain R q) (l : ℤ)
    (hq : ((chainComplex K.complex R).d q (q - 1)).hom w = 0)
    (hL_alive : ∀ τ ∈ L, K.aliveAt τ (t τ))
    (hsteps : ∀ L₁ L₂ : List (K.Simplex (q + 1)), L₁ ++ L₂ = L →
      let st := L₁.foldl (liftStep K R q z t) (0, w, l); let next := L₂.head?.elim f t
      st.2.2 ≠ next → ∀ σ ∈ st.2.1.support,
        K.minTime σ ≤ min st.2.2 next ∧ max st.2.2 next ≤ K.maxTime σ) :
    let stEnd := L.foldl (liftStep K R q z t) (pz, w, l)
    prismBoundary K R q (stEnd.1 + if stEnd.2.2 = f then 0 else
        horizSegLift K R stEnd.2.2 f q stEnd.2.1) =
      prismBoundary K R q pz + vertLift K R f q stEnd.2.1 - vertLift K R l q w := by
  have hsnd_indep : ∀ (M : List (K.Simplex (q + 1))) pz₁ pz₂ w₀ l₀,
      (M.foldl (liftStep K R q z t) (pz₁, w₀, l₀)).2 =
        (M.foldl (liftStep K R q z t) (pz₂, w₀, l₀)).2 := fun M ↦ by
    induction M with | nil => intros; rfl | cons _ _ ih =>
      intros; simp only [List.foldl_cons, liftStep_def]; exact ih _ _ _ _
  induction L generalizing pz w l with
  | nil =>
      dsimp only [List.foldl_nil]; rw [map_add]; by_cases hlf : l = f
      · subst hlf; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlf]
        rw [prismBoundary_horizSegLift_of_cycle K R l f hq (hsteps [] [] rfl hlf)]; abel
  | cons τ L' ih =>
      simp only [List.foldl_cons, liftStep_def]
      have hτ_alive : K.aliveAt τ (t τ) := hL_alive τ (List.mem_cons_self ..)
      have hq' : ((chainComplex K.complex R).d q (q - 1)).hom
          (w + z τ • boundary K.complex R q (Finsupp.single τ 1)) = 0 := by
        cases q with
        | zero => rw [(chainComplex K.complex R).shape 0 0 (by simp)]; rfl
        | succ m =>
            rw [Nat.succ_sub_one, chainComplex_d] at hq ⊢
            change boundary K.complex R m _ = 0
            rw [map_add, map_smul, show boundary K.complex R m w = 0 from hq,
              boundary_boundary_apply, smul_zero, add_zero]
      rw [ih _ _ _ hq' (fun τ' hτ' ↦ hL_alive τ' (List.mem_cons_of_mem _ hτ'))
        fun L₁' L₂' hsp ↦ by
          have hmain := hsteps (τ :: L₁') L₂' (by rw [List.cons_append, hsp])
          simp only [List.foldl_cons, liftStep_def] at hmain; rwa [hsnd_indep L₁' _ 0] at hmain]
      have hmem_at : Finsupp.single τ (1 : R) ∈
          ((K.atTime (t τ)).chainSubcomplex R).level (q + 1) := by
        rw [chainSubcomplex_level]; exact Finsupp.single_mem_supported R 1
          ((mem_atTime_iff K (t τ) τ).mpr ((aliveAt_iff K τ (t τ)).mp hτ_alive))
      have hbd_vert : prismBoundary K R q (z τ • vertSingle K R τ (t τ)) =
          vertLift K R (t τ) q (z τ • boundary K.complex R q (Finsupp.single τ 1)) := by
        rw [map_smul, map_smul, ← one_smul R (vertSingle K R τ (t τ)), ← vertLift_single,
          prismBoundary_vertLift K R (t τ) q hmem_at]
      have hbd_horiz : prismBoundary K R q (if l = t τ then 0 else horizSegLift K R l (t τ) q w) =
          vertLift K R (t τ) q w - vertLift K R l q w := by
        by_cases hlt : l = t τ
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, map_zero, hlt, sub_self]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
          exact prismBoundary_horizSegLift_of_cycle K R l (t τ) hq (hsteps [] (τ :: L') rfl hlt)
      rw [map_add, map_add, hbd_vert, hbd_horiz, map_add (vertLift K R (t τ) q)]; abel

/-- General step-based boundary formula for `liftCycleEasy` (`clm:lifted-boundary`). -/
theorem prismBoundary_liftCycleEasy_of_steps {q : ℕ} {z : K.Chain R (q + 1)} {s f : ℤ}
    {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hq : ((chainComplex K.complex R).d q (q - 1)).hom wInit = 0)
    (ht_alive : ∀ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f → K.aliveAt τ (t τ))
    (hsteps : ∀ L₁ L₂ : List (K.Simplex (q + 1)), L₁ ++ L₂ = orderedSimplices K R z s f t →
      let st := L₁.foldl (liftStep K R q z t) (0, wInit, s); let next := L₂.head?.elim f t
      st.2.2 ≠ next → ∀ σ ∈ st.2.1.support,
        K.minTime σ ≤ min st.2.2 next ∧ max st.2.2 next ≤ K.maxTime σ) :
    prismBoundary K R q (liftCycleEasy K R q z s f t wInit) =
      vertLift K R f q (liftCycleEasyFinalW K R q z s f t wInit) - vertLift K R s q wInit := by
  rw [liftCycleEasy_def, liftCycleEasyFinalW_def, liftCycleEasyState_def]
  have hL_alive : ∀ τ ∈ orderedSimplices K R z s f t, K.aliveAt τ (t τ) := fun τ hτ ↦
    ht_alive τ ((mem_orderedSimplices_iff K R z s f t τ).mp hτ).1
      ((mem_orderedSimplices_iff K R z s f t τ).mp hτ).2
  simpa using prismBoundary_foldl_liftStep K R q z f t (orderedSimplices K R z s f t)
    0 wInit s hq hL_alive hsteps

/-- When `s = f`, `liftCycleEasy` collapses to `vertLift s (zRestrict z t s s)`. -/
theorem liftCycleEasy_self (q : ℕ) (z : K.Chain R (q + 1)) (s : ℤ) (t : K.Simplex (q + 1) → ℤ)
    (wInit : K.Chain R q) :
    liftCycleEasy K R q z s s t wInit = vertLift K R s (q + 1) (zRestrict K R z t s s) := by
  rw [liftCycleEasy_def, liftCycleEasyState_def]
  have hconst : ∀ (L : List (K.Simplex (q + 1))), (∀ τ ∈ L, t τ = s) → ∀ pz w,
      (L.foldl (liftStep K R q z t) (pz, w, s)).1 =
        pz + (L.map fun τ ↦ z τ • vertSingle K R τ s).sum ∧
        (L.foldl (liftStep K R q z t) (pz, w, s)).2.2 = s := fun L ↦ by
    induction L with | nil => intros; simp | cons τ L' ih =>
      intro hL pz w
      have hih := ih (fun τ' hτ' ↦ hL τ' (List.mem_cons_of_mem _ hτ'))
        (pz + z τ • vertSingle K R τ s) (w + z τ • boundary K.complex R q (Finsupp.single τ 1))
      simpa [List.foldl_cons, liftStep_def, hL τ (List.mem_cons_self ..), add_assoc] using hih
  have hfold := hconst (orderedSimplices K R z s s t) (fun τ hτ ↦ by
    have hm := ((mem_orderedSimplices_iff K R z s s t τ).mp hτ).2; omega) 0 wInit
  dsimp only
  rw [hfold.1, hfold.2, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add, add_zero,
    ← sum_orderedSimplices_eq_zRestrict K R z s s t, map_list_sum, List.map_map]
  congr 1; exact List.map_congr_left fun τ _ ↦ by simp

/-- Boundary formula when `s = f` (`clm:lifted-boundary`). -/
theorem prismBoundary_liftCycleEasy_self {q : ℕ} (z : K.Chain R (q + 1)) (s : ℤ)
    {t : K.Simplex (q + 1) → ℤ} (wInit : K.Chain R q)
    (ht_alive : ∀ τ ∈ z.support, min s s ≤ t τ ∧ t τ ≤ max s s → K.aliveAt τ (t τ)) :
    prismBoundary K R q (liftCycleEasy K R q z s s t wInit) =
      vertLift K R s q (liftCycleEasyFinalW K R q z s s t wInit) - vertLift K R s q wInit := by
  rw [liftCycleEasy_self, liftCycleEasyFinalW_eq, map_add, add_sub_cancel_left]
  refine prismBoundary_vertLift K R s q ?_; rw [chainSubcomplex_level, Finsupp.mem_supported]
  intro τ hτ; rw [Finset.mem_coe, mem_support_zRestrict_iff] at hτ
  have hts : t τ = s := le_antisymm (by simpa using hτ.2.2) (by simpa using hτ.2.1)
  exact (mem_atTime_iff K s τ).mpr ((aliveAt_iff K τ s).mp (hts ▸ ht_alive τ hτ.1 hτ.2))

/-- Lifted boundary formula (`clm:lifted-boundary`) when `s ≤ f`. -/
theorem prismBoundary_liftCycleEasy_of_le {q : ℕ} {z : K.Chain R (q + 1)} {s f : ℤ}
    (hsf : s ≤ f) {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hq : ((chainComplex K.complex R).d q (q - 1)).hom wInit = 0)
    (hwInit : wInit ∈ (K.intervalChains R s s).level q)
    (ht_alive : ∀ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f → K.aliveAt τ (t τ))
    (ht_inter : ∀ τ ∈ z.support,
      min s f ≤ K.maxTime τ → K.minTime τ ≤ max s f → min s f ≤ t τ ∧ t τ ≤ max s f)
    (hz : z ∈ (K.superlevelChains R s).level (q + 1))
    (hbdry : ∀ σ : K.Simplex q, s ≤ K.maxTime σ → K.maxTime σ < f →
      (wInit + boundary K.complex R q z) σ = 0) :
    prismBoundary K R q (liftCycleEasy K R q z s f t wInit) =
      vertLift K R f q (liftCycleEasyFinalW K R q z s f t wInit) - vertLift K R s q wInit :=
  prismBoundary_liftCycleEasy_of_steps K R hq ht_alive (liftCycleEasy_step_in_prism_of_le K R hsf
    hwInit ht_alive (outside_boundary_eq_zero_of_superlevel K R hz fun τ hτ h1 h2 ↦ by
      simpa [hsf] using ht_inter τ hτ (by simpa [hsf] using h1) (by simpa [hsf] using h2)) hbdry)

/-- Lifted boundary formula (`clm:lifted-boundary`) when `f < s`. -/
theorem prismBoundary_liftCycleEasy_of_lt {q : ℕ} {z : K.Chain R (q + 1)} {s f : ℤ}
    (hfs : f < s) {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hq : ((chainComplex K.complex R).d q (q - 1)).hom wInit = 0)
    (hwInit : wInit ∈ (K.intervalChains R s s).level q)
    (ht_alive : ∀ τ ∈ z.support, min s f ≤ t τ ∧ t τ ≤ max s f → K.aliveAt τ (t τ))
    (ht_inter : ∀ τ ∈ z.support,
      min s f ≤ K.maxTime τ → K.minTime τ ≤ max s f → min s f ≤ t τ ∧ t τ ≤ max s f)
    (hz : z ∈ (K.sublevelChains R s).level (q + 1))
    (hbdry : ∀ σ : K.Simplex q, f < K.minTime σ → K.minTime σ ≤ s →
      (wInit + boundary K.complex R q z) σ = 0) :
    prismBoundary K R q (liftCycleEasy K R q z s f t wInit) =
      vertLift K R f q (liftCycleEasyFinalW K R q z s f t wInit) - vertLift K R s q wInit :=
  prismBoundary_liftCycleEasy_of_steps K R hq ht_alive
    (liftCycleEasy_step_in_prism_of_lt K R hfs hwInit ht_alive
      (outside_boundary_eq_zero_of_sublevel K R hz fun τ hτ h1 h2 ↦ by
        simpa [min_eq_right hfs.le, max_eq_left hfs.le] using ht_inter τ hτ
          (by simpa [min_eq_right hfs.le] using h1) (by simpa [max_eq_left hfs.le] using h2))
      hbdry)

/-- Lifted boundary formula (`clm:lifted-boundary`) over `[CharP R 2]`:
`∂ pz = wInit × s + wFinal × f`. -/
theorem prismBoundary_liftCycleEasy_charTwo [CharP R 2] {q : ℕ} {z : K.Chain R (q + 1)}
    {s f : ℤ} {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hbd : prismBoundary K R q (liftCycleEasy K R q z s f t wInit) =
      vertLift K R f q (liftCycleEasyFinalW K R q z s f t wInit) - vertLift K R s q wInit) :
    prismBoundary K R q (liftCycleEasy K R q z s f t wInit) =
      vertLift K R s q wInit + vertLift K R f q (liftCycleEasyFinalW K R q z s f t wInit) := by
  rw [hbd, add_comm]; ext c; simp only [Finsupp.add_apply, sub_eq_add_neg]; congr 1
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  exact (eq_neg_of_add_eq_zero_right (by rw [← two_mul, h2, zero_mul])).symm

/-- Boundary of `liftCycle` equals `prismBoundary` of `liftCycleEasy` (`clm:lifted-boundary`). -/
theorem prismBoundary_liftCycle_eq_prismBoundary_liftCycleEasy (q : ℕ) (z : K.Chain R (q + 1))
    (s f : ℤ) (t : K.Simplex (q + 1) → ℤ) (wInit : K.Chain R q) :
    prismBoundary K R q (liftCycle K R q z s f t wInit) =
      prismBoundary K R q (liftCycleEasy K R q z s f t wInit) := by
  rw [liftCycleEasy_eq_liftCycle]

end PrismMembershipAndBoundary

/-! ### 5. Quadrant Cycle Corollaries and Support Preservation -/

section QuadrantCorollariesAndSupport
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

private theorem vertLift_eq_zero_of_not_alive (t : ℤ) (p : ℕ) (c : K.Chain R p)
    (ht : ∀ σ : K.Simplex p, ¬ K.aliveAt σ t) : vertLift K R t p c = 0 := by
  rw [vertLift_def, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun σ _ ↦ by rw [vertSingle_of_not_aliveAt K R σ t (ht σ), smul_zero]

private theorem vertLift_mem_prismInterlevel_le (b : ℤ) (p : ℕ) (c : K.Chain R p) :
    vertLift K R b p c ∈ (prismInterlevel K R (-1) b).level p := by
  by_cases hb : (-1 : ℤ) ≤ b
  · exact vertLift_mem_prismInterlevel K R hb le_rfl p c
  · rw [vertLift_eq_zero_of_not_alive K R b p c fun σ ↦ by
      rw [aliveAt_iff]; have := K.minTime_nonneg σ; omega]; exact zero_mem _

private theorem vertLift_mem_prismInterlevel_ge (d : ℤ) (p : ℕ) (c : K.Chain R p) :
    vertLift K R d p c ∈ (prismInterlevel K R d ((K.length : ℤ) + 1)).level p := by
  by_cases hd : d ≤ (K.length : ℤ) + 1
  · exact vertLift_mem_prismInterlevel K R le_rfl hd p c
  · rw [vertLift_eq_zero_of_not_alive K R d p c fun σ ↦ by
      rw [aliveAt_iff]; have := K.maxTime_le_length σ; omega]; exact zero_mem _

private theorem prismInterlevel_subset_OC {b d : ℤ} (hbd : b ≤ d) (p : ℕ) :
    (prismInterlevel K R (min d b) (max d b)).level p ≤
      (prismInterlevel K R (-1) d).level p := fun _ hx ↦ by
  rw [prismInterlevel_level, Finsupp.mem_supported] at hx ⊢
  intro c hc; obtain ⟨_, h2⟩ := hx hc; rw [max_eq_left hbd] at h2
  have := c.zero_le_timeMin; exact ⟨by omega, h2⟩

private theorem prismInterlevel_subset_CO {b d : ℤ} (hbd : b ≤ d) (p : ℕ) :
    (prismInterlevel K R (min b d) (max b d)).level p ≤
      (prismInterlevel K R b ((K.length : ℤ) + 1)).level p := fun _ hx ↦ by
  rw [prismInterlevel_level, Finsupp.mem_supported] at hx ⊢
  intro c hc; obtain ⟨h1, _⟩ := hx hc; rw [min_eq_left hbd] at h1
  have := c.timeMax_le_length; exact ⟨h1, by omega⟩

/-- Boundary formula for lifting a relative `(q + 1)`-cycle in `K(b, d]` (`OC`). -/
theorem prismBoundary_liftCycleEasy_OC {q : ℕ} {b d : ℤ} (hbd : b ≤ d) {z : K.Chain R (q + 1)}
    (hz : K.IsBaseRelCycleOC R b d (q + 1) z) {t : K.Simplex (q + 1) → ℤ}
    (ht_alive : ∀ τ ∈ z.support, min d b ≤ t τ ∧ t τ ≤ max d b → K.aliveAt τ (t τ))
    (ht_inter : ∀ τ ∈ z.support,
      min d b ≤ K.maxTime τ → K.minTime τ ≤ max d b → min d b ≤ t τ ∧ t τ ≤ max d b) :
    prismBoundary K R q (liftCycleEasy K R q z d b t 0) =
      vertLift K R b q (boundary K.complex R q (zRestrict K R z t d b)) := by
  rw [isBaseRelCycleOC_iff, isRelCycle_iff_succ, chainComplex_d] at hz
  have hfin : liftCycleEasyFinalW K R q z d b t 0 =
      boundary K.complex R q (zRestrict K R z t d b) := by rw [liftCycleEasyFinalW_eq, zero_add]
  rcases eq_or_lt_of_le hbd with rfl | hlt
  · rw [prismBoundary_liftCycleEasy_self K R z b 0 ht_alive, hfin, map_zero, sub_zero]
  · have hbdry : ∀ σ : K.Simplex q, b < K.minTime σ → K.minTime σ ≤ d →
        ((0 : K.Chain R q) + boundary K.complex R q z) σ = 0 := fun σ hσ _ ↦ by
      rw [zero_add]; by_contra hne
      have hmem : boundary K.complex R q z ∈ (K.sublevelChains R b).level q := hz.2
      rw [sublevelChains_level, Finsupp.mem_supported] at hmem
      have : K.minTime σ ≤ b := by
        simpa [mem_sublevel_iff] using hmem (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [prismBoundary_liftCycleEasy_of_lt K R hlt (map_zero _) (zero_mem _) ht_alive ht_inter
      hz.1 hbdry, hfin, map_zero, sub_zero]

/-- `liftCycleEasy` lifts a relative `(q + 1)`-cycle in `K(b, d]` to `K̄(b, d]` (`OC`). -/
theorem liftCycleEasy_isRelCycle_OC {q : ℕ} {b d : ℤ} (hbd : b ≤ d) {z : K.Chain R (q + 1)}
    (hz : K.IsBaseRelCycleOC R b d (q + 1) z) {t : K.Simplex (q + 1) → ℤ}
    (ht_alive : ∀ τ ∈ z.support, min d b ≤ t τ ∧ t τ ≤ max d b → K.aliveAt τ (t τ))
    (ht_inter : ∀ τ ∈ z.support,
      min d b ≤ K.maxTime τ → K.minTime τ ≤ max d b → min d b ≤ t τ ∧ t τ ≤ max d b) :
    ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) d) (prismInterlevel K R (-1) b) (q + 1)
      (liftCycleEasy K R q z d b t 0) := by
  rw [isRelCycle_iff_succ, prismChainComplex_d]
  refine ⟨prismInterlevel_subset_OC K R hbd (q + 1)
    (liftCycleEasy_mem_prismInterlevel K R q z d b t 0), ?_⟩
  change prismBoundary K R q (liftCycleEasy K R q z d b t 0) ∈ _
  rw [prismBoundary_liftCycleEasy_OC K R hbd hz ht_alive ht_inter]
  exact vertLift_mem_prismInterlevel_le K R b q _

/-- `liftCycleZero` lifts any `0`-chain in `K(b, d]` to a relative `0`-cycle in `K̄(b, d]`
(`OC`). -/
theorem liftCycleZero_isRelCycle_OC {b d : ℤ} (hbd : b ≤ d) (z : K.Chain R 0)
    (t : K.Simplex 0 → ℤ) :
    ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) d) (prismInterlevel K R (-1) b) 0
      (liftCycleZero K R z d b t) := by
  rw [isRelCycle_zero_iff]
  exact prismInterlevel_subset_OC K R hbd 0 (liftCycleZero_mem_prismInterlevel K R z d b t)

/-- Boundary formula for lifting a relative `(q + 1)`-cycle in `K[b, d)` (`CO`). -/
theorem prismBoundary_liftCycleEasy_CO {q : ℕ} {b d : ℤ} (hbd : b ≤ d) {z : K.Chain R (q + 1)}
    (hz : K.IsBaseRelCycleCO R b d (q + 1) z) {t : K.Simplex (q + 1) → ℤ}
    (ht_alive : ∀ τ ∈ z.support, min b d ≤ t τ ∧ t τ ≤ max b d → K.aliveAt τ (t τ))
    (ht_inter : ∀ τ ∈ z.support,
      min b d ≤ K.maxTime τ → K.minTime τ ≤ max b d → min b d ≤ t τ ∧ t τ ≤ max b d) :
    prismBoundary K R q (liftCycleEasy K R q z b d t 0) =
      vertLift K R d q (boundary K.complex R q (zRestrict K R z t b d)) := by
  rw [isBaseRelCycleCO_iff, isRelCycle_iff_succ, chainComplex_d] at hz
  have hfin : liftCycleEasyFinalW K R q z b d t 0 =
      boundary K.complex R q (zRestrict K R z t b d) := by rw [liftCycleEasyFinalW_eq, zero_add]
  have hbdry : ∀ σ : K.Simplex q, b ≤ K.maxTime σ → K.maxTime σ < d →
      ((0 : K.Chain R q) + boundary K.complex R q z) σ = 0 := fun σ _ hσ ↦ by
    rw [zero_add]; by_contra hne
    have hmem : boundary K.complex R q z ∈ (K.superlevelChains R d).level q := hz.2
    rw [superlevelChains_level, Finsupp.mem_supported] at hmem
    have : d ≤ K.maxTime σ := by
      simpa [mem_superlevel_iff] using hmem (Finsupp.mem_support_iff.mpr hne)
    omega
  rw [prismBoundary_liftCycleEasy_of_le K R hbd (map_zero _) (zero_mem _) ht_alive ht_inter
    hz.1 hbdry, hfin, map_zero, sub_zero]

/-- `liftCycleEasy` lifts a relative `(q + 1)`-cycle in `K[b, d)` to `K̄[b, d)` (`CO`). -/
theorem liftCycleEasy_isRelCycle_CO {q : ℕ} {b d : ℤ} (hbd : b ≤ d) {z : K.Chain R (q + 1)}
    (hz : K.IsBaseRelCycleCO R b d (q + 1) z) {t : K.Simplex (q + 1) → ℤ}
    (ht_alive : ∀ τ ∈ z.support, min b d ≤ t τ ∧ t τ ≤ max b d → K.aliveAt τ (t τ))
    (ht_inter : ∀ τ ∈ z.support,
      min b d ≤ K.maxTime τ → K.minTime τ ≤ max b d → min b d ≤ t τ ∧ t τ ≤ max b d) :
    ChainSubcomplex.IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1)
      (liftCycleEasy K R q z b d t 0) := by
  rw [isRelCycle_iff_succ, prismChainComplex_d]
  refine ⟨prismInterlevel_subset_CO K R hbd (q + 1)
    (liftCycleEasy_mem_prismInterlevel K R q z b d t 0), ?_⟩
  change prismBoundary K R q (liftCycleEasy K R q z b d t 0) ∈ _
  rw [prismBoundary_liftCycleEasy_CO K R hbd hz ht_alive ht_inter]
  exact vertLift_mem_prismInterlevel_ge K R d q _

/-- `liftCycleZero` lifts any `0`-chain in `K[b, d)` to a relative `0`-cycle in `K̄[b, d)`
(`CO`). -/
theorem liftCycleZero_isRelCycle_CO {b d : ℤ} (hbd : b ≤ d) (z : K.Chain R 0)
    (t : K.Simplex 0 → ℤ) :
    ChainSubcomplex.IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) 0 (liftCycleZero K R z b d t) := by
  rw [isRelCycle_zero_iff]
  exact prismInterlevel_subset_CO K R hbd 0 (liftCycleZero_mem_prismInterlevel K R z b d t)

/-- Boundary vanishing for lifting an absolute `(q + 1)`-cycle in `K[b, d]` (`CC`). -/
theorem prismBoundary_liftCycleEasy_CC {q : ℕ} {b d : ℤ} (hbd : b ≤ d) {z : K.Chain R (q + 1)}
    (hz : K.IsBaseRelCycleCC R b d (q + 1) z) {t : K.Simplex (q + 1) → ℤ}
    (ht_alive : ∀ τ ∈ z.support, min d b ≤ t τ ∧ t τ ≤ max d b → K.aliveAt τ (t τ))
    (ht_inter : ∀ τ ∈ z.support,
      min d b ≤ K.maxTime τ → K.minTime τ ≤ max d b → min d b ≤ t τ ∧ t τ ≤ max d b) :
    prismBoundary K R q (liftCycleEasy K R q z d b t 0) = 0 := by
  rw [isBaseRelCycleCC_iff, isRelCycle_iff_succ, chainComplex_d, level_bot,
    Submodule.mem_bot] at hz
  have hbdz : boundary K.complex R q z = 0 := hz.2
  have hz_oc : K.IsBaseRelCycleOC R b d (q + 1) z := by
    rw [isBaseRelCycleOC_iff, isRelCycle_iff_succ, chainComplex_d]
    refine ⟨?_, by change boundary K.complex R q z ∈ _; rw [hbdz]; exact zero_mem _⟩
    rw [intervalChains_level] at hz; rw [sublevelChains_level]
    exact Finsupp.supported_mono (fun τ hτ ↦ by
      rw [mem_intervalSubcomplex_iff] at hτ; exact (K.mem_sublevel_iff d τ).mpr hτ.2) hz.1
  rw [prismBoundary_liftCycleEasy_OC K R hbd hz_oc ht_alive ht_inter, zRestrict_comm,
    zRestrict_eq_self_of_mem_intervalChains K R hz.1
      (by simpa [min_comm b d, max_comm b d] using ht_inter), hbdz, map_zero]

/-- `liftCycleEasy` lifts an absolute `(q + 1)`-cycle in `K[b, d]` to `K̄[b, d]` (`CC`). -/
theorem liftCycleEasy_isRelCycle_CC {q : ℕ} {b d : ℤ} (hbd : b ≤ d) {z : K.Chain R (q + 1)}
    (hz : K.IsBaseRelCycleCC R b d (q + 1) z) {t : K.Simplex (q + 1) → ℤ}
    (ht_alive : ∀ τ ∈ z.support, min d b ≤ t τ ∧ t τ ≤ max d b → K.aliveAt τ (t τ))
    (ht_inter : ∀ τ ∈ z.support,
      min d b ≤ K.maxTime τ → K.minTime τ ≤ max d b → min d b ≤ t τ ∧ t τ ≤ max d b) :
    ChainSubcomplex.IsRelCycle (prismInterlevel K R b d) ⊥ (q + 1)
      (liftCycleEasy K R q z d b t 0) := by
  rw [isRelCycle_iff_succ, prismChainComplex_d, level_bot, Submodule.mem_bot]
  refine ⟨?_, prismBoundary_liftCycleEasy_CC K R hbd hz ht_alive ht_inter⟩
  have hmem := liftCycleEasy_mem_prismInterlevel K R q z d b t 0
  rwa [min_eq_right hbd, max_eq_left hbd] at hmem

/-- `liftCycleZero` lifts any `0`-chain in `K[b, d]` to a `0`-cycle in `K̄[b, d]` (`CC`). -/
theorem liftCycleZero_isRelCycle_CC {b d : ℤ} (hbd : b ≤ d) (z : K.Chain R 0)
    (t : K.Simplex 0 → ℤ) :
    ChainSubcomplex.IsRelCycle (prismInterlevel K R b d) ⊥ 0 (liftCycleZero K R z d b t) := by
  rw [isRelCycle_zero_iff]; have hmem := liftCycleZero_mem_prismInterlevel K R z d b t
  rwa [min_eq_right hbd, max_eq_left hbd] at hmem

/-- Boundary formula for lifting in the open-open quadrant `K(b, d)` (`OO`, `s = b, f = d`). -/
theorem prismBoundary_liftCycleEasy_OO {q : ℕ} {b d : ℤ} (hbd : b ≤ d) {z : K.Chain R (q + 1)}
    {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hq : ((chainComplex K.complex R).d q (q - 1)).hom wInit = 0)
    (hwInit : wInit ∈ (K.intervalChains R b b).level q)
    (hz : z ∈ (K.superlevelChains R b).level (q + 1))
    (hbdry : wInit + boundary K.complex R q z ∈ (K.superlevelChains R d).level q)
    (ht_alive : ∀ τ ∈ z.support, min b d ≤ t τ ∧ t τ ≤ max b d → K.aliveAt τ (t τ))
    (ht_inter : ∀ τ ∈ z.support,
      min b d ≤ K.maxTime τ → K.minTime τ ≤ max b d → min b d ≤ t τ ∧ t τ ≤ max b d) :
    prismBoundary K R q (liftCycleEasy K R q z b d t wInit) =
      vertLift K R d q (liftCycleEasyFinalW K R q z b d t wInit) - vertLift K R b q wInit := by
  refine prismBoundary_liftCycleEasy_of_le K R hbd hq hwInit ht_alive ht_inter hz
    fun σ _ hσ ↦ by
      by_contra hne; rw [superlevelChains_level, Finsupp.mem_supported] at hbdry
      have : d ≤ K.maxTime σ := by
        simpa [mem_superlevel_iff] using hbdry (Finsupp.mem_support_iff.mpr hne)
      omega

/-- `liftCycleEasy` lifts `(z, wInit)` to a relative `(q + 1)`-cycle in `K̄(b, d)` (`OO`). -/
theorem liftCycleEasy_isRelCycle_OO {q : ℕ} {b d : ℤ} (hbd : b ≤ d) {z : K.Chain R (q + 1)}
    {t : K.Simplex (q + 1) → ℤ} {wInit : K.Chain R q}
    (hq : ((chainComplex K.complex R).d q (q - 1)).hom wInit = 0)
    (hwInit : wInit ∈ (K.intervalChains R b b).level q)
    (hz : z ∈ (K.superlevelChains R b).level (q + 1))
    (hbdry : wInit + boundary K.complex R q z ∈ (K.superlevelChains R d).level q)
    (ht_alive : ∀ τ ∈ z.support, min b d ≤ t τ ∧ t τ ≤ max b d → K.aliveAt τ (t τ))
    (ht_inter : ∀ τ ∈ z.support,
      min b d ≤ K.maxTime τ → K.minTime τ ≤ max b d → min b d ≤ t τ ∧ t τ ≤ max b d) :
    ChainSubcomplex.IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1)
      (liftCycleEasy K R q z b d t wInit) := by
  rw [isRelCycle_iff_succ, prismChainComplex_d, level_top, level_sup]
  refine ⟨Submodule.mem_top, ?_⟩
  change prismBoundary K R q (liftCycleEasy K R q z b d t wInit) ∈ _
  rw [prismBoundary_liftCycleEasy_OO K R hbd hq hwInit hz hbdry ht_alive ht_inter]
  exact sub_mem (Submodule.mem_sup_right (vertLift_mem_prismInterlevel_ge K R d q _))
    (Submodule.mem_sup_left (vertLift_mem_prismInterlevel_le K R b q _))

/-- `liftCycleZero` lifts any `0`-chain to a relative `0`-cycle in `K̄(b, d)` (`OO`). -/
theorem liftCycleZero_isRelCycle_OO (b d : ℤ) (z : K.Chain R 0) (t : K.Simplex 0 → ℤ) :
    ChainSubcomplex.IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) 0
      (liftCycleZero K R z b d t) := by
  rw [isRelCycle_zero_iff, level_top]; exact Submodule.mem_top

/-- Coefficient of the initial boundary cell `σ × s` in `∂(liftCycleEasy ...)` when `s ≠ f`. -/
theorem prismBoundary_liftCycleEasy_apply_vert_start {q : ℕ} {pz : PrismChain K R (q + 1)}
    {s f : ℤ} (hsf : s ≠ f) {wInit wFinal : K.Chain R q}
    (hbd : prismBoundary K R q pz = vertLift K R f q wFinal - vertLift K R s q wInit)
    (σ : K.Simplex q) (hmin : K.minTime σ ≤ s) (hmax : s ≤ K.maxTime σ) :
    prismBoundary K R q pz (PrismCell.vert σ s hmin hmax) = - wInit σ := by
  rw [hbd, Finsupp.sub_apply, vertLift_apply_vert, vertLift_apply_vert,
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hsf),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_sub]

/-- Coefficient of the final boundary cell `σ × f` in `∂(liftCycleEasy ...)` when `s ≠ f`. -/
theorem prismBoundary_liftCycleEasy_apply_vert_finish {q : ℕ} {pz : PrismChain K R (q + 1)}
    {s f : ℤ} (hsf : s ≠ f) {wInit wFinal : K.Chain R q}
    (hbd : prismBoundary K R q pz = vertLift K R f q wFinal - vertLift K R s q wInit)
    (σ : K.Simplex q) (hmin : K.minTime σ ≤ f) (hmax : f ≤ K.maxTime σ) :
    prismBoundary K R q pz (PrismCell.vert σ f hmin hmax) = wFinal σ := by
  rw [hbd, Finsupp.sub_apply, vertLift_apply_vert, vertLift_apply_vert,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hsf), sub_zero]

end QuadrantCorollariesAndSupport

end Papers.arxiv_2502_17704
end
