module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Kemajou-Brown, Romario Gildas Foko
   Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla, "Optimal
   Control of Covid-19 Interventions in Public Health Management", arXiv:2505.18209,
   https://arxiv.org/abs/2505.18209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Order.Interval.Finite

/-!
# Interval Function Spaces, Control Systems, and Control-Affine Vector Fields

Formalizes the function spaces $C([a, b])$, $C^1([a, b])$, $PC([a, b])$, and $PC^1([a, b])$ together
with general control systems and control-affine vector fields from the preliminaries of
Kemajou-Brown et al. (`arXiv:2505.18209v1`), proved under standard Lean axioms.

## Main declarations

- `contSpace`, `c1Space`, `IsPiecewiseContinuousOn`, `pcSpace`, `pc1Space`: interval function
  spaces on `[a, b]` valued in arbitrary topological or real normed spaces.
- `isPiecewiseContinuousOn_iff_exists_partition`, `IsPiecewiseContinuousOn.intervalIntegrable`,
  `IsPiecewiseContinuousOn.isBounded_image`, `IsPiecewiseContinuousOn.aestronglyMeasurable`,
  `pc1Space_deriv_mem_pcSpace`, `heaviside_mem_pcSpace_not_contSpace`,
  `absShift_mem_pc1Space_not_c1Space`.
- `IsControlSystem`, `IsControlAffineField`, `IsControlAffineField.isControlSystem`,
  `isControlAffineField_of_basis_sum`, `witness_controlAffineSystem_euclid2`.

## Source correspondence

- `Optimal_Control_Max.tex` (`\label{prelim}`, lines 127–159):
  function spaces `(i)`–`(iv)` (`contSpace`, `c1Space`, `pcSpace`, `pc1Space`), Definition of
  Control System (`IsControlSystem`), and Definition of Control-Affine System
  (`IsControlAffineField`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2505_18209

/-! ### Function spaces on `[a, b]` (`C`, `C¹`, `PC`, `PC¹`) -/

section FunctionSpaces

/-- Space `C([a, b]; F)` of functions `ℝ → F` continuous on `[a, b]`. -/
def contSpace (F : Type*) [TopologicalSpace F] (a b : ℝ) : Set (ℝ → F) :=
  {h | ContinuousOn h (Icc a b)}

lemma contSpace_def (F : Type*) [TopologicalSpace F] (a b : ℝ) :
    contSpace F a b = {h | ContinuousOn h (Icc a b)} := by rfl

@[simp, grind =]
lemma mem_contSpace_iff {F : Type*} [TopologicalSpace F] {a b : ℝ} {h : ℝ → F} :
    h ∈ contSpace F a b ↔ ContinuousOn h (Icc a b) := by rfl

/-- Characterization of `C([a, b]; F)` via continuity of the domain restriction to `Icc a b`. -/
theorem mem_contSpace_iff_continuous_domRestrict {F : Type*} [TopologicalSpace F] {a b : ℝ}
    {h : ℝ → F} : h ∈ contSpace F a b ↔ Continuous ((Icc a b).domRestrict h) := by
  rw [mem_contSpace_iff]
  exact continuousOn_iff_continuous_domRestrict

/-- Space `C¹([a, b]; F)` of functions `ℝ → F` continuously differentiable on `[a, b]`. -/
def c1Space (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : ℝ) : Set (ℝ → F) :=
  {h | ContDiffOn ℝ 1 h (Icc a b)}

lemma c1Space_def (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : ℝ) :
    c1Space F a b = {h | ContDiffOn ℝ 1 h (Icc a b)} := by rfl

@[simp, grind =]
lemma mem_c1Space_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
    {h : ℝ → F} : h ∈ c1Space F a b ↔ ContDiffOn ℝ 1 h (Icc a b) := by rfl

/-- Every `C¹([a, b]; F)` function is continuous on `[a, b]`. -/
theorem c1Space_subset_contSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) : c1Space F a b ⊆ contSpace F a b := by
  intro _ hh; exact hh.continuousOn

/-- Equivalence for `h ∈ C¹([a, b]; F)` (`a < b`) in terms of `derivWithin h (Icc a b)`. -/
theorem mem_c1Space_iff_derivWithin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) {h : ℝ → F} :
    h ∈ c1Space F a b ↔ ContinuousOn h (Icc a b) ∧
      ContinuousOn (derivWithin h (Icc a b)) (Icc a b) ∧
        ∀ t ∈ Ioo a b, DifferentiableAt ℝ h t := by
  refine ⟨fun hh ↦ ⟨hh.continuousOn,
      hh.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl,
      fun t ht ↦ (hh.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)⟩,
    fun ⟨hc, hdc, hdiff⟩ ↦ ?_⟩
  let J : ℕ → ℝ → F := fun j ↦ match j with | 0 => h | _ => derivWithin h (Icc a b)
  refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (eqOn_refl _ _)
    (fun j _ ↦ by cases j <;> assumption) fun j hj t ht ↦ ?_
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
  change HasDerivAt h (derivWithin h (Icc a b) t) t
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]; exact (hdiff t ht).hasDerivAt

/-- Sufficient criterion for `C¹([a, b]; F)` via ordinary `deriv h` on `[a, b]`. -/
theorem mem_c1Space_of_continuousOn_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {h : ℝ → F} (hc : ContinuousOn h (Icc a b)) (hdc : ContinuousOn (deriv h) (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ h t) : h ∈ c1Space F a b := by
  let J : ℕ → ℝ → F := fun j ↦ match j with | 0 => h | _ => deriv h
  refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (eqOn_refl _ _)
    (fun j _ ↦ by cases j <;> assumption) fun j hj t ht ↦ ?_
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0; exact (hdiff t ht).hasDerivAt

/-- A curve `h : ℝ → F` is piecewise continuous on `[[a, b]]` if a finite breakpoint set
`p ⊆ (min a b, max a b)` cuts `[[a, b]]` into continuous pieces on open subintervals. -/
def IsPiecewiseContinuousOn {F : Type*} [TopologicalSpace F] (h : ℝ → F) (a b : ℝ) : Prop :=
  ∃ p : Finset ℝ, (p : Set ℝ) ⊆ Ioo (min a b) (max a b) ∧
    ∀ c d : ℝ, Icc c d ⊆ uIcc a b → Disjoint (p : Set ℝ) (Ioo c d) →
      ∃ g : ℝ → F, ContinuousOn g (Icc c d) ∧ EqOn h g (Ioo c d)

lemma isPiecewiseContinuousOn_def {F : Type*} [TopologicalSpace F] (h : ℝ → F) (a b : ℝ) :
    IsPiecewiseContinuousOn h a b =
      (∃ p : Finset ℝ, (p : Set ℝ) ⊆ Ioo (min a b) (max a b) ∧
        ∀ c d : ℝ, Icc c d ⊆ uIcc a b → Disjoint (p : Set ℝ) (Ioo c d) →
          ∃ g : ℝ → F, ContinuousOn g (Icc c d) ∧ EqOn h g (Ioo c d)) := by rfl

@[simp, grind =]
lemma isPiecewiseContinuousOn_iff {F : Type*} [TopologicalSpace F] {h : ℝ → F} {a b : ℝ} :
    IsPiecewiseContinuousOn h a b ↔
      ∃ p : Finset ℝ, (p : Set ℝ) ⊆ Ioo (min a b) (max a b) ∧
        ∀ c d : ℝ, Icc c d ⊆ uIcc a b → Disjoint (p : Set ℝ) (Ioo c d) →
          ∃ g : ℝ → F, ContinuousOn g (Icc c d) ∧ EqOn h g (Ioo c d) := by rfl

/-- Space `PC([a, b]; F)` of piecewise continuous functions `ℝ → F` on `[a, b]`. -/
def pcSpace (F : Type*) [TopologicalSpace F] (a b : ℝ) : Set (ℝ → F) :=
  {h | IsPiecewiseContinuousOn h a b}

lemma pcSpace_def (F : Type*) [TopologicalSpace F] (a b : ℝ) :
    pcSpace F a b = {h | IsPiecewiseContinuousOn h a b} := by rfl

@[simp, grind =]
lemma mem_pcSpace_iff {F : Type*} [TopologicalSpace F] {a b : ℝ} {h : ℝ → F} :
    h ∈ pcSpace F a b ↔ IsPiecewiseContinuousOn h a b := by rfl

/-- Equivalence between `IsPiecewiseContinuousOn h a b` (`a < b`) and existence of a finite
strictly increasing partition `a = x₀ < x₁ < ⋯ < xₙ = b`. -/
theorem isPiecewiseContinuousOn_iff_exists_partition {F : Type*} [TopologicalSpace F]
    {a b : ℝ} (hab : a < b) {h : ℝ → F} :
    IsPiecewiseContinuousOn h a b ↔
      ∃ (n : ℕ) (x : Fin (n + 2) → ℝ), x 0 = a ∧ x (Fin.last (n + 1)) = b ∧ StrictMono x ∧
        ∀ i : Fin (n + 1), ∃ g : ℝ → F, ContinuousOn g (Icc (x i.castSucc) (x i.succ)) ∧
          EqOn h g (Ioo (x i.castSucc) (x i.succ)) := by
  classical
  constructor
  · rintro ⟨p, hp_sub, hpiece⟩
    rw [min_eq_left hab.le, max_eq_right hab.le] at hp_sub
    let s : Finset ℝ := insert a (insert b p)
    have ha_s : a ∈ s := Finset.mem_insert_self a _
    have hb_s : b ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
    have hcard : 2 ≤ s.card := by
      have hsub : ({a, b} : Finset ℝ) ⊆ s := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact ha_s
        · exact Finset.mem_singleton.mp hz' ▸ hb_s
      simpa [Finset.card_pair hab.ne] using Finset.card_le_card hsub
    let n : ℕ := s.card - 2; have hn_eq : s.card = n + 2 := by omega
    let emb : Fin (n + 2) ↪o ℝ := s.orderEmbOfFin hn_eq
    have hx_mem : ∀ z ∈ s, ∃ i : Fin (n + 2), emb i = z := fun z hz ↦
      ⟨(s.orderIsoOfFin hn_eq).symm ⟨z, hz⟩, by
        change ((s.orderIsoOfFin hn_eq) ((s.orderIsoOfFin hn_eq).symm ⟨z, hz⟩) : ℝ) = z; simp⟩
    have hx0 : emb 0 = a := by
      obtain ⟨k, hk⟩ := hx_mem a ha_s
      have ha_le : ∀ z ∈ s, a ≤ z := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz₁; · rfl
        rcases Finset.mem_insert.mp hz₁ with rfl | hz₂; exacts [hab.le, (hp_sub hz₂).1.le]
      exact (le_antisymm (emb.le_iff_le.mp (hk ▸ ha_le _ (s.orderEmbOfFin_mem hn_eq 0)))
        (Fin.zero_le k)) ▸ hk
    have hxlast : emb (Fin.last (n + 1)) = b := by
      obtain ⟨k, hk⟩ := hx_mem b hb_s
      have hle_b : ∀ z ∈ s, z ≤ b := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz₁; · exact hab.le
        rcases Finset.mem_insert.mp hz₁ with rfl | hz₂; exacts [le_rfl, (hp_sub hz₂).2.le]
      exact (le_antisymm (Fin.le_last k)
        (emb.le_iff_le.mp (hk ▸ hle_b _ (s.orderEmbOfFin_mem hn_eq (Fin.last (n + 1)))))) ▸ hk
    refine ⟨n, emb, hx0, hxlast, emb.strictMono, fun i ↦ hpiece (emb i.castSucc) (emb i.succ)
      (by rw [uIcc_of_le hab.le]
          exact Icc_subset_Icc (hx0 ▸ emb.monotone (Fin.zero_le _))
            (hxlast ▸ emb.monotone (Fin.le_last _)))
      (Set.disjoint_left.mpr fun q hqp hqIoo ↦ by
        obtain ⟨kf, hkq⟩ := hx_mem q (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqp))
        rw [← hkq] at hqIoo
        have h1 := emb.lt_iff_lt.mp hqIoo.1; have h2 := emb.lt_iff_lt.mp hqIoo.2
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega)⟩
  · rintro ⟨n, x, hx0, hxlast, _, hpiece⟩
    let p : Finset ℝ := (Finset.univ.image x).filter (· ∈ Ioo a b)
    refine ⟨p, fun z hz ↦ by
        rw [min_eq_left hab.le, max_eq_right hab.le]
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2, fun c d hcd hdisj ↦ ?_⟩
    rcases le_or_gt d c with hdc | hcd_lt
    · exact ⟨fun _ ↦ h c, continuousOn_const, fun _ ht ↦ (not_le_of_gt (ht.1.trans ht.2) hdc).elim⟩
    · rw [uIcc_of_le hab.le] at hcd
      have hac : a ≤ c := (hcd ⟨le_rfl, hcd_lt.le⟩).1
      have hdb : d ≤ b := (hcd ⟨hcd_lt.le, le_rfl⟩).2
      let S : Finset (Fin (n + 2)) := Finset.univ.filter (fun i ↦ x i ≤ c)
      let i : Fin (n + 2) := S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hx0]⟩⟩
      have hi_le : x i ≤ c := (Finset.mem_filter.mp (S.max'_mem _)).2
      have hi_lt : i.1 < n + 1 := by
        by_contra hge
        have heq : i = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [heq, hxlast] at hi_le; linarith
      let j : Fin (n + 1) := ⟨i.1, hi_lt⟩
      have hc_lt : c < x j.succ := by
        by_contra hle; push Not at hle
        have hle_max : j.succ ≤ i :=
          Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        rw [Fin.le_def, Fin.val_succ] at hle_max; dsimp only [j] at hle_max; omega
      have hd_le : d ≤ x j.succ := by
        by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem x (Finset.mem_univ _), hac.trans_lt hc_lt, hlt.trans_le hdb⟩))
          ⟨hc_lt, hlt⟩
      obtain ⟨g, hg_cont, hg_eq⟩ := hpiece j
      exact ⟨g, hg_cont.mono (Icc_subset_Icc hi_le hd_le),
        fun t ht ↦ hg_eq (Ioo_subset_Ioo hi_le hd_le ht)⟩

/-- Every continuous function on `[a, b]` (`a ≤ b`) is piecewise continuous on `[a, b]`. -/
theorem contSpace_subset_pcSpace {F : Type*} [TopologicalSpace F] {a b : ℝ} (hab : a ≤ b) :
    contSpace F a b ⊆ pcSpace F a b := by
  intro h hh
  exact ⟨∅, by simp, fun c d hcd _ ↦ ⟨h, hh.mono (uIcc_of_le hab ▸ hcd), fun _ _ ↦ rfl⟩⟩

/-- Every piecewise continuous function on `[[a, b]]` into a normed group is
interval-integrable on `a..b`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable {F : Type*} [NormedAddCommGroup F]
    {h : ℝ → F} {a b : ℝ} (hh : IsPiecewiseContinuousOn h a b) :
    IntervalIntegrable h volume a b := by
  obtain ⟨p, -, hpiece⟩ := hh
  have hmin_max : IntervalIntegrable h volume (min a b) (max a b) := by
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := uIcc a b)
      (Q := fun c d ↦ IntervalIntegrable h volume c d) (fun c d hcd hsub hdisj ↦ ?_)
      (fun _ _ _ _ _ _ h1 h2 ↦ h1.trans h2) min_le_max Icc_min_max.subset
    obtain ⟨g, hg_cont, hg_eq⟩ := hpiece c d hsub hdisj
    refine (hg_cont.intervalIntegrable_of_Icc hcd).congr_ae ?_
    rw [uIoc_of_le hcd, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hg_eq ht).symm
  rcases le_total a b with hab | hba
  · rwa [min_eq_left hab, max_eq_right hab] at hmin_max
  · rw [min_eq_right hba, max_eq_left hba] at hmin_max; exact hmin_max.symm

/-- Every piecewise continuous function on `[[a, b]]` into a normed group has bounded image
on `[[a, b]]`. -/
theorem IsPiecewiseContinuousOn.isBounded_image {F : Type*} [NormedAddCommGroup F]
    {h : ℝ → F} {a b : ℝ} (hh : IsPiecewiseContinuousOn h a b) :
    Bornology.IsBounded (h '' uIcc a b) := by
  obtain ⟨p, -, hpiece⟩ := hh; rw [← Icc_min_max]
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := uIcc a b)
    (Q := fun c d ↦ Bornology.IsBounded (h '' Icc c d)) ?_ ?_ min_le_max Icc_min_max.subset
  · intro c d _ hsub hdisj; obtain ⟨g, hg_cont, hg_eq⟩ := hpiece c d hsub hdisj
    refine ((isCompact_Icc.image_of_continuousOn hg_cont).isBounded.union
      (Set.toFinite {h c, h d}).isBounded).subset ?_
    rintro y ⟨t, ht, rfl⟩
    rcases eq_or_ne t c with rfl | htc; · simp
    rcases eq_or_ne t d with rfl | htd; · simp
    exact Or.inl ⟨t, ht, (hg_eq ⟨ht.1.lt_of_ne' htc, ht.2.lt_of_ne htd⟩).symm⟩
  · intro c m d hcm hmd _ h1 h2
    rw [← Icc_union_Icc_eq_Icc hcm hmd, image_union]; exact h1.union h2

/-- Every piecewise continuous function on `[a, b]` (`a ≤ b`) into a normed group is
`AEStronglyMeasurable` on `Icc a b`. -/
theorem IsPiecewiseContinuousOn.aestronglyMeasurable {F : Type*} [NormedAddCommGroup F]
    {h : ℝ → F} {a b : ℝ} (hab : a ≤ b) (hh : IsPiecewiseContinuousOn h a b) :
    AEStronglyMeasurable h (volume.restrict (Icc a b)) := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← uIoc_of_le hab]
  exact hh.intervalIntegrable.aestronglyMeasurable_restrict_uIoc

/-- Space `PC¹([a, b]; F)` of piecewise `C¹` functions `ℝ → F` on `[a, b]`. -/
def pc1Space (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : ℝ) : Set (ℝ → F) :=
  {h | TauCeti.IsPiecewiseC1On h a b}

lemma pc1Space_def (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : ℝ) :
    pc1Space F a b = {h | TauCeti.IsPiecewiseC1On h a b} := by rfl

@[simp, grind =]
lemma mem_pc1Space_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ}
    {h : ℝ → F} : h ∈ pc1Space F a b ↔ TauCeti.IsPiecewiseC1On h a b := by rfl

/-- Every `C¹([a, b]; F)` function (`a ≤ b`) belongs to `PC¹([a, b]; F)`. -/
theorem c1Space_subset_pc1Space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a ≤ b) : c1Space F a b ⊆ pc1Space F a b := by
  intro _ hh
  exact TauCeti.IsPiecewiseC1On.of_contDiffOn (uIcc_of_le hab ▸ hh)

/-- Every `PC¹([a, b]; F)` function (`a ≤ b`) is continuous on `[a, b]`. -/
theorem pc1Space_subset_contSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a ≤ b) : pc1Space F a b ⊆ contSpace F a b := fun _ hh ↦ by
  rw [mem_contSpace_iff, ← uIcc_of_le hab]; exact hh.continuousOn

/-- Every `PC¹([a, b]; F)` function is piecewise continuous on `[[a, b]]`. -/
theorem pc1Space_subset_pcSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) : pc1Space F a b ⊆ pcSpace F a b := by
  intro h hh
  exact ⟨∅, by simp, fun c d hcd _ ↦ ⟨h, hh.continuousOn.mono hcd, fun _ _ ↦ rfl⟩⟩

/-- For any `h ∈ PC¹([a, b]; F)`, its derivative `deriv h` belongs to `PC([a, b]; F)`. -/
theorem pc1Space_deriv_mem_pcSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {h : ℝ → F} (hh : h ∈ pc1Space F a b) : deriv h ∈ pcSpace F a b := by
  obtain ⟨p, hp_sub, hC1⟩ := hh.exists_breakpoints
  refine ⟨p, hp_sub, fun c d hcd hdisj ↦ ?_⟩
  rcases le_or_gt d c with hdc | hcd_lt
  · exact ⟨fun _ ↦ deriv h c, continuousOn_const, fun _ ht ↦
      (not_le_of_gt (ht.1.trans ht.2) hdc).elim⟩
  · exact ⟨derivWithin h (Icc c d),
      (hC1 c d hcd hdisj).continuousOn_derivWithin (uniqueDiffOn_Icc hcd_lt) le_rfl,
      fun t ht ↦ (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm⟩

/-- Separation witness: `t ↦ if t < 1/2 then 0 else 1` belongs to `PC([0, 1]) \ C([0, 1])`. -/
theorem heaviside_mem_pcSpace_not_contSpace :
    let h : ℝ → ℝ := fun t ↦ if t < (1 / 2 : ℝ) then 0 else 1
    h ∈ pcSpace ℝ 0 1 ∧ h ∉ contSpace ℝ 0 1 := by
  intro h; refine ⟨?_, fun hcont ↦ ?_⟩
  · refine ⟨{(1 / 2 : ℝ)}, by simp; norm_num, fun c d hcd hdisj ↦ ?_⟩
    rw [uIcc_of_le zero_le_one] at hcd
    have hnot : (1 / 2 : ℝ) ∉ Ioo c d := fun hm ↦
      Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (Finset.mem_singleton_self _)) hm
    rcases le_or_gt d c with hdc | _
    · exact ⟨fun _ ↦ 0, continuousOn_const, fun _ ht ↦ (not_le_of_gt (ht.1.trans ht.2) hdc).elim⟩
    · rcases le_or_gt d (1 / 2 : ℝ) with hd_le | hd_gt
      · exact ⟨fun _ ↦ 0, continuousOn_const, fun t ht ↦
          ite_eq_left_iff.mpr fun hge ↦ (hge (ht.2.trans_le hd_le)).elim⟩
      · have hc_ge : (1 / 2 : ℝ) ≤ c := by by_contra hc; push Not at hc; exact hnot ⟨hc, hd_gt⟩
        exact ⟨fun _ ↦ 1, continuousOn_const, fun t ht ↦
          ite_eq_right_iff.mpr fun hlt ↦ (not_le_of_gt hlt (hc_ge.trans ht.1.le)).elim⟩
  · let d : ℕ → ℝ := fun n ↦ 1 / (n + 3 : ℝ)
    let u : ℕ → ℝ := fun n ↦ 1 / 2 - d n
    have hd_pos : ∀ n : ℕ, 0 < d n := fun n ↦ by dsimp only [d]; positivity
    have hd_le : ∀ n : ℕ, d n ≤ 1 / 3 := fun n ↦ by
      dsimp only [d]
      rw [one_div_le_one_div (by positivity : (0 : ℝ) < n + 3) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hu_mem : ∀ n : ℕ, u n ∈ Icc (0 : ℝ) 1 := fun n ↦
      ⟨by dsimp only [u]; linarith [hd_le n], by dsimp only [u]; linarith [hd_pos n]⟩
    have hu_tend : Tendsto u atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa only [u, d, sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hlim : Tendsto (fun n ↦ h (u n)) atTop (𝓝 (h (1 / 2 : ℝ))) :=
      (hcont (1 / 2 : ℝ) (by norm_num)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
          (Eventually.of_forall hu_mem))
    have hzero : (fun n ↦ h (u n)) = fun _ ↦ 0 := funext fun n ↦ by
      have hp := hd_pos n
      exact ite_eq_left_iff.mpr fun hge ↦ (hge (by dsimp only [u]; linarith)).elim
    rw [hzero] at hlim
    have h01 := tendsto_nhds_unique tendsto_const_nhds hlim; simp [h] at h01

/-- Separation witness: `t ↦ |t - 1/2|` belongs to `PC¹([0, 1]) \ C¹([0, 1])`. -/
theorem absShift_mem_pc1Space_not_c1Space :
    let h : ℝ → ℝ := fun t ↦ |t - (1 / 2 : ℝ)|
    h ∈ pc1Space ℝ 0 1 ∧ h ∉ c1Space ℝ 0 1 := by
  intro h; refine ⟨?_, fun hc1 ↦ ?_⟩
  · refine TauCeti.IsPiecewiseC1On.of_breakpoints (continuous_abs.comp (continuous_id.sub
        continuous_const)).continuousOn {(1 / 2 : ℝ)} (by simp; norm_num) fun c d hcd hdisj ↦ ?_
    rw [uIcc_of_le zero_le_one] at hcd
    rcases le_or_gt d c with hdc | _
    · rcases eq_or_lt_of_le hdc with rfl | hlt
      · intro t ht; rw [Set.Icc_self, mem_singleton_iff] at ht; subst ht
        rw [Set.Icc_self]; exact contDiffWithinAt_singleton
      · exact fun _ ht ↦ (not_le_of_gt hlt (ht.1.trans ht.2)).elim
    · have hnot : (1 / 2 : ℝ) ∉ Ioo c d := fun hm ↦
        Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (Finset.mem_singleton_self _)) hm
      rcases le_or_gt d (1 / 2 : ℝ) with hd_le | hd_gt
      · exact (contDiff_const (c := (1 / 2 : ℝ)).sub contDiff_id).contDiffOn.congr fun t ht ↦ by
          dsimp only [h]; rw [abs_of_nonpos (sub_nonpos.mpr (ht.2.trans hd_le)), id_eq]; ring
      · have hc_ge : (1 / 2 : ℝ) ≤ c := by by_contra hc; push Not at hc; exact hnot ⟨hc, hd_gt⟩
        exact (contDiff_id.sub contDiff_const).contDiffOn.congr fun t ht ↦ by
          dsimp only [h]; rw [abs_of_nonneg (sub_nonneg.mpr (hc_ge.trans ht.1)), id_eq]
  · have hsl := hasDerivAt_iff_tendsto_slope.mp
      ((hc1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))).hasDerivAt
    have hsl_seq : ∀ c : ℝ, c ≠ 0 →
        Tendsto (fun n : ℕ ↦ slope h (1 / 2 : ℝ) (1 / 2 + c / (n + 1 : ℝ))) atTop
          (𝓝 (deriv h (1 / 2 : ℝ))) := fun c hc ↦
      hsl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
              ((tendsto_const_nhds (x := c)).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        (Eventually.of_forall fun n h_eq ↦ by
          rw [mem_singleton_iff] at h_eq
          have hdiv : c / (n + 1 : ℝ) = 0 := by linarith
          exact hc ((div_eq_zero_iff.mp hdiv).resolve_right (by positivity))))
    have hp_val : ∀ n : ℕ, slope h (1 / 2 : ℝ) (1 / 2 + (1 : ℝ) / (n + 1 : ℝ)) = 1 := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      rw [slope_def_field]; dsimp only [h]
      rw [add_sub_cancel_left, sub_self, abs_zero, sub_zero, abs_of_pos hpos, div_self hpos.ne']
    have hm_val : ∀ n : ℕ, slope h (1 / 2 : ℝ) (1 / 2 + (-1 : ℝ) / (n + 1 : ℝ)) = -1 := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      rw [slope_def_field]; dsimp only [h]
      rw [show (1 / 2 + (-1 : ℝ) / (n + 1 : ℝ)) - 1 / 2 = -(1 / (n + 1 : ℝ)) by ring,
        sub_self, abs_zero, sub_zero, abs_neg, abs_of_pos hpos]; field_simp [hpos.ne']
    have hp := hsl_seq 1 one_ne_zero; have hm := hsl_seq (-1) (by norm_num)
    simp_rw [hp_val] at hp; simp_rw [hm_val] at hm
    have h12 := (tendsto_nhds_unique tendsto_const_nhds hp).trans
      (tendsto_nhds_unique hm tendsto_const_nhds); norm_num at h12

end FunctionSpaces

/-! ### Control systems and control-affine systems -/

section ControlSystems

/-- A control system `Σ = (χ, Ω, f)` consists of an open state space `χ ⊆ E`, a control set
`Ω ⊆ U`, and dynamics `f : E → U → E` continuous on `χ ×ˢ closure Ω` and `C¹` in `x` on `χ` for
each fixed `u ∈ closure Ω`. -/
def IsControlSystem {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] (χ : Set E) (Ω : Set U) (f : E → U → E) : Prop :=
  IsOpen χ ∧ ContinuousOn (Function.uncurry f) (χ ×ˢ closure Ω) ∧
    ∀ u ∈ closure Ω, ContDiffOn ℝ 1 (fun x ↦ f x u) χ

lemma isControlSystem_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] (χ : Set E) (Ω : Set U) (f : E → U → E) :
    IsControlSystem χ Ω f = (IsOpen χ ∧ ContinuousOn (Function.uncurry f) (χ ×ˢ closure Ω) ∧
      ∀ u ∈ closure Ω, ContDiffOn ℝ 1 (fun x ↦ f x u) χ) := by rfl

@[simp, grind =]
lemma isControlSystem_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace U] {χ : Set E} {Ω : Set U} {f : E → U → E} :
    IsControlSystem χ Ω f ↔ IsOpen χ ∧ ContinuousOn (Function.uncurry f) (χ ×ˢ closure Ω) ∧
      ∀ u ∈ closure Ω, ContDiffOn ℝ 1 (fun x ↦ f x u) χ := by rfl

/-- A control-affine system on an open set `χ ⊆ E` satisfies `f x u = f₀ x + f₁ x u` on `χ` with
`f₀ : E → E` and `f₁ : E → (U →L[ℝ] E)` of class `C¹` on `χ`. -/
def IsControlAffineField {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (χ : Set E) (f : E → U → E)
    (f₀ : E → E) (f₁ : E → (U →L[ℝ] E)) : Prop :=
  IsOpen χ ∧ ContDiffOn ℝ 1 f₀ χ ∧ ContDiffOn ℝ 1 f₁ χ ∧ ∀ x ∈ χ, ∀ u : U, f x u = f₀ x + f₁ x u

lemma isControlAffineField_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (χ : Set E) (f : E → U → E)
    (f₀ : E → E) (f₁ : E → (U →L[ℝ] E)) :
    IsControlAffineField χ f f₀ f₁ = (IsOpen χ ∧ ContDiffOn ℝ 1 f₀ χ ∧ ContDiffOn ℝ 1 f₁ χ ∧
      ∀ x ∈ χ, ∀ u : U, f x u = f₀ x + f₁ x u) := by rfl

@[simp, grind =]
lemma isControlAffineField_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {χ : Set E} {f : E → U → E}
    {f₀ : E → E} {f₁ : E → (U →L[ℝ] E)} :
    IsControlAffineField χ f f₀ f₁ ↔ IsOpen χ ∧ ContDiffOn ℝ 1 f₀ χ ∧ ContDiffOn ℝ 1 f₁ χ ∧
      ∀ x ∈ χ, ∀ u : U, f x u = f₀ x + f₁ x u := by rfl

/-- Every `IsControlAffineField χ f f₀ f₁` defines a control system `IsControlSystem χ Ω f`. -/
theorem IsControlAffineField.isControlSystem {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {χ : Set E} {f : E → U → E} {f₀ : E → E} {f₁ : E → (U →L[ℝ] E)}
    (hf : IsControlAffineField χ f f₀ f₁) (Ω : Set U) : IsControlSystem χ Ω f := by
  obtain ⟨hχ, hf₀, hf₁, heq⟩ := hf
  refine ⟨hχ, ((hf₀.continuousOn.comp continuous_fst.continuousOn
      (fun p (hp : p ∈ χ ×ˢ closure Ω) ↦ hp.1)).add ((hf₁.continuousOn.comp
        continuous_fst.continuousOn (fun p (hp : p ∈ χ ×ˢ closure Ω) ↦ hp.1)).clm_apply
          continuousOn_snd)).congr fun p (hp : p ∈ χ ×ˢ closure Ω) ↦ heq p.1 hp.1 p.2,
    fun u _ ↦ (hf₀.add ((ContinuousLinearMap.apply ℝ E u).contDiff.comp_contDiffOn hf₁)).congr
      fun x hx ↦ heq x hx u⟩

/-- Finite-sum control-affine vector field `F₀ x + ∑ k : Fin m, u k • F k x` with `C¹`
coefficients `F₀, F k` on open `χ` satisfies `IsControlAffineField`. -/
theorem isControlAffineField_of_basis_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {χ : Set E} (hχ : IsOpen χ) {F₀ : E → E} {F : Fin m → E → E}
    (hF₀ : ContDiffOn ℝ 1 F₀ χ) (hF : ∀ k : Fin m, ContDiffOn ℝ 1 (F k) χ) :
    IsControlAffineField χ (fun x (u : Fin m → ℝ) ↦ F₀ x + ∑ k : Fin m, u k • F k x)
      F₀ (fun x ↦ ∑ k : Fin m, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).smulRight
        (F k x)) := by
  exact ⟨hχ, hF₀, ContDiffOn.sum fun k _ ↦ (ContinuousLinearMap.smulRightL ℝ (Fin m → ℝ) E
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k)).contDiff.comp_contDiffOn (hF k),
    fun x _ u ↦ by simp⟩

/-- Non-vacuity witness: a two-compartment bilinear control-affine system on the positive
orthant. -/
theorem witness_controlAffineSystem_euclid2 :
    let χ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ 0 < x 1}
    let Ω : Set ℝ := Icc 0 1
    let f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 0 * x 1, x 0 * x 1 - x 1]
    let f₁ : EuclideanSpace ℝ (Fin 2) → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ ContinuousLinearMap.smulRight (.id ℝ ℝ) (WithLp.toLp 2 ![x 0 * x 1, -x 0 * x 1])
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun x u ↦ f₀ x + f₁ x u
    IsControlAffineField χ f f₀ f₁ ∧ IsControlSystem χ Ω f := by
  intro χ Ω f₀ f₁ f
  let coord (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hχ : IsOpen χ := (isOpen_lt continuous_const (coord 0).continuous).inter
    (isOpen_lt continuous_const (coord 1).continuous)
  let e : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> rfl
      continuous_toFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      continuous_invFun := (coord 0).continuous.prodMk (coord 1).continuous }
  have hca : IsControlAffineField χ f f₀ f₁ := ⟨hχ,
    (e.toContinuousLinearMap.contDiff.comp ((((coord 0).contDiff.neg.mul (coord 1).contDiff)).prodMk
      (((coord 0).contDiff.mul (coord 1).contDiff).sub (coord 1).contDiff))).contDiffOn,
    (((ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin 2))) (.id ℝ ℝ)).contDiff.comp
      (e.toContinuousLinearMap.contDiff.comp (((coord 0).contDiff.mul (coord 1).contDiff).prodMk
        ((coord 0).contDiff.neg.mul (coord 1).contDiff)))).contDiffOn, fun _ _ _ ↦ rfl⟩
  exact ⟨hca, hca.isControlSystem Ω⟩

end ControlSystems

end Papers.arxiv_2505_18209
