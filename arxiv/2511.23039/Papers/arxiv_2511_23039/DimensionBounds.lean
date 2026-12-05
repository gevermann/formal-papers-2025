module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Tenenbaum, "On measure estimates
   arising from Hausdorff distance convergence", arXiv:2511.23039 (v1),
   https://arxiv.org/abs/2511.23039. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2511_23039.Fattening

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Hausdorff Measure and Dimension Upper Bounds from Interval Approximations

Formalization of the end of Section 3 (lines 370–414) of Lior Tenenbaum, *"On measure estimates
arising from Hausdorff distance convergence"* (`HausMeasSub1.tex`, `arXiv:2511.23039v1`), over
canonical `Mathlib` carriers and `Papers.arxiv_2511_23039.fattening` under standard Lean axioms.

## Main declarations

- Interval cover criterion (Equation (3.5)): `IsIntervalCover`,
  `hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers`,
  `hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers_ereal`,
  `hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers_ennreal`,
  `hausdorffMeasure_lt_top_and_dimH_le_of_isIntervalCover`.
- Disjoint interval merging & fattenings: `fattening_iUnion`, `fattening_Icc`,
  `fattening_iUnion_Icc`, `exists_disjoint_interval_decomp`,
  `volume_iUnion_Icc_of_pairwise_lt`, `volume_real_iUnion_Icc_of_pairwise_lt`.
- Lemma 3.5(a): `hausdorffMeasure_and_dimH_le_of_fattening_volume_bound`,
  `hausdorffMeasure_and_dimH_le_of_fattening_volume_limsup`,
  `hausdorffMeasure_and_dimH_le_of_fattening_volume_bound_nonemptyCompacts`,
  `tendsto_hausdorffDist_zero_of_fattening_volume_bound`.
- Lemma 3.5(b): `maxIntervalWidth`,
  `hausdorffMeasure_and_dimH_le_of_maxWidth_bound`,
  `hausdorffMeasure_and_dimH_le_of_maxWidth_limsup`,
  `hausdorffMeasure_and_dimH_le_of_maxWidth_bound_nonemptyCompacts`.
- Non-vacuity witness: `cantorQuarterLeft`, `cantorQuarterRight`, `cantorQuarterApprox`,
  `cantorQuarterSet`, `cantorQuarterSet_dim_le_via_fattening`,
  `cantorQuarterSet_dim_le_via_maxWidth`, `cantorQuarterSet_infinite`.

## Source correspondence

`HausMeasSub1.tex` (`arXiv:2511.23039v1`): Equation (3.5)
(`hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers`); Lemma 3.5 part (a)
(`hausdorffMeasure_and_dimH_le_of_fattening_volume_bound`, omitting the redundant
`d_H(A_n, A) → 0` hypothesis, which is recovered as
`tendsto_hausdorffDist_zero_of_fattening_volume_bound`) and part (b)
(`hausdorffMeasure_and_dimH_le_of_maxWidth_bound`, generalized to `0 ≤ α`). See `README.md`
(`## Formalization Notes`) for minor typographical notes.
-/

@[expose] public section

namespace Papers.arxiv_2511_23039

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Finite Interval Covers and Hausdorff Dimension Criterion -/

section IntervalCovers

/-- A finite family of closed intervals `[a i, b i]` is an `η`-interval cover of `E ⊆ ℝ` if
`a i ≤ b i`, each interval has length `b i - a i ≤ η`, and `E ⊆ ⋃ i, Set.Icc (a i) (b i)`. -/
def IsIntervalCover (E : Set ℝ) {m : ℕ} (a b : Fin m → ℝ) (η : ℝ) : Prop :=
  (∀ i, a i ≤ b i) ∧ (∀ i, b i - a i ≤ η) ∧ E ⊆ ⋃ i, Set.Icc (a i) (b i)

/-- Definitional unfolding of `IsIntervalCover`. -/
theorem isIntervalCover_def (E : Set ℝ) {m : ℕ} (a b : Fin m → ℝ) (η : ℝ) :
    IsIntervalCover E a b η ↔
      (∀ i, a i ≤ b i) ∧ (∀ i, b i - a i ≤ η) ∧ E ⊆ ⋃ i, Set.Icc (a i) (b i) := Iff.rfl

/-- Characterization of `IsIntervalCover`. -/
@[simp, grind =]
theorem isIntervalCover_iff {E : Set ℝ} {m : ℕ} {a b : Fin m → ℝ} {η : ℝ} :
    IsIntervalCover E a b η ↔
      (∀ i, a i ≤ b i) ∧ (∀ i, b i - a i ≤ η) ∧ E ⊆ ⋃ i, Set.Icc (a i) (b i) := Iff.rfl

private lemma ediam_Icc_eq_volume (u v : ℝ) :
    Metric.ediam (Set.Icc u v) = volume (Set.Icc u v) := by
  rw [Real.ediam_Icc, Real.volume_Icc]

private lemma volume_real_Icc {u v : ℝ} (huv : u ≤ v) :
    volume.real (Set.Icc u v) = v - u := by
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]

private lemma eventually_le_of_ereal_limsup_lt_top {f : ℕ → ℝ}
    (h : Filter.limsup (fun n ↦ (f n : EReal)) atTop < ⊤) :
    ∃ C : ℝ, ∀ᶠ n in atTop, f n ≤ C := by
  obtain ⟨C, hC, _⟩ := EReal.exists_between_coe_real h
  exact ⟨C, (Filter.eventually_lt_of_limsup_lt hC).mono fun _ hn ↦
    (EReal.coe_lt_coe_iff.mp hn).le⟩

/-- `ENNReal` `limsup` interval-cover criterion: if a sequence of finite interval covers of
`E ⊆ ℝ` has mesh `η n → 0` and finite `limsup` of `α`-powers of interval volumes, then
`μH[α] E < ⊤` and `dimH E ≤ α`. -/
theorem hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers_ennreal (E : Set ℝ) (α : ℝ≥0)
    {q : ℕ → ℕ} (a b : ∀ n, Fin (q n) → ℝ) {η : ℕ → ℝ}
    (hcov : ∀ᶠ n in atTop, E ⊆ ⋃ i, Set.Icc (a n i) (b n i))
    (hdiam : ∀ᶠ n in atTop, ∀ i, b n i - a n i ≤ η n)
    (hη : Tendsto η atTop (𝓝 0))
    (hlim : Filter.limsup
      (fun n ↦ ∑ i : Fin (q n), (volume (Set.Icc (a n i) (b n i))) ^ (α : ℝ)) atTop < ⊤) :
    μH[(α : ℝ)] E < ⊤ ∧ dimH E ≤ α := by
  have hr : Tendsto (fun n ↦ ENNReal.ofReal (η n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hη
  have hed : ∀ᶠ n in atTop, ∀ i, Metric.ediam (Set.Icc (a n i) (b n i)) ≤ ENNReal.ofReal (η n) :=
    hdiam.mono fun n hn i ↦ by
      rw [Real.ediam_Icc]
      exact ENNReal.ofReal_le_ofReal (hn i)
  have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (α : ℝ) E
    (fun n ↦ ENNReal.ofReal (η n)) hr (fun n i ↦ Set.Icc (a n i) (b n i)) hed hcov
  have hlt : μH[(α : ℝ)] E < ⊤ := by
    calc μH[(α : ℝ)] E
        ≤ Filter.liminf (fun n ↦ ∑ i : Fin (q n),
            Metric.ediam (Set.Icc (a n i) (b n i)) ^ (α : ℝ)) atTop := hle
      _ = Filter.liminf (fun n ↦ ∑ i : Fin (q n),
            (volume (Set.Icc (a n i) (b n i))) ^ (α : ℝ)) atTop := by
          simp_rw [ediam_Icc_eq_volume]
      _ ≤ Filter.limsup (fun n ↦ ∑ i : Fin (q n),
            (volume (Set.Icc (a n i) (b n i))) ^ (α : ℝ)) atTop := Filter.liminf_le_limsup
      _ < ⊤ := hlim
  exact ⟨hlt, dimH_le_of_hausdorffMeasure_ne_top hlt.ne⟩

/-- Eventual-bound interval-cover criterion: if `E ⊆ ⋃ i, [a n i, b n i]` eventually with
`a n i ≤ b n i`, `b n i - a n i ≤ η n → 0`, and `∑ i, (b n i - a n i) ^ α ≤ C` eventually, then
`μH[α] E < ⊤` and `dimH E ≤ α`. -/
theorem hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers (E : Set ℝ) (α : ℝ≥0)
    {q : ℕ → ℕ} (a b : ∀ n, Fin (q n) → ℝ) {η : ℕ → ℝ}
    (hab : ∀ᶠ n in atTop, ∀ i, a n i ≤ b n i)
    (hcov : ∀ᶠ n in atTop, E ⊆ ⋃ i, Set.Icc (a n i) (b n i))
    (hdiam : ∀ᶠ n in atTop, ∀ i, b n i - a n i ≤ η n)
    (hη : Tendsto η atTop (𝓝 0))
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop, ∑ i : Fin (q n), (b n i - a n i) ^ (α : ℝ) ≤ C) :
    μH[(α : ℝ)] E < ⊤ ∧ dimH E ≤ α := by
  obtain ⟨C, hC⟩ := hbound
  have hev : ∀ᶠ n in atTop,
      ∑ i : Fin (q n), (volume (Set.Icc (a n i) (b n i))) ^ (α : ℝ) ≤ ENNReal.ofReal C := by
    filter_upwards [hab, hC] with n hnab hnC
    calc ∑ i : Fin (q n), (volume (Set.Icc (a n i) (b n i))) ^ (α : ℝ)
        = ∑ i : Fin (q n), ENNReal.ofReal ((b n i - a n i) ^ (α : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.volume_Icc, ENNReal.ofReal_rpow_of_nonneg
            (sub_nonneg.mpr (hnab i)) α.coe_nonneg]
      _ = ENNReal.ofReal (∑ i : Fin (q n), (b n i - a n i) ^ (α : ℝ)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            Real.rpow_nonneg (sub_nonneg.mpr (hnab i)) _]
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hnC
  have hlim : Filter.limsup
      (fun n ↦ ∑ i : Fin (q n), (volume (Set.Icc (a n i) (b n i))) ^ (α : ℝ)) atTop < ⊤ :=
    (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt ENNReal.ofReal_lt_top
  exact hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers_ennreal E α a b hcov hdiam hη hlim

/-- `EReal` `limsup` interval-cover criterion for Hausdorff measure and dimension. -/
theorem hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers_ereal (E : Set ℝ) (α : ℝ≥0)
    {q : ℕ → ℕ} (a b : ∀ n, Fin (q n) → ℝ) {η : ℕ → ℝ}
    (hab : ∀ᶠ n in atTop, ∀ i, a n i ≤ b n i)
    (hcov : ∀ᶠ n in atTop, E ⊆ ⋃ i, Set.Icc (a n i) (b n i))
    (hdiam : ∀ᶠ n in atTop, ∀ i, b n i - a n i ≤ η n)
    (hη : Tendsto η atTop (𝓝 0))
    (hlim : Filter.limsup
      (fun n ↦ ((∑ i : Fin (q n), (b n i - a n i) ^ (α : ℝ) : ℝ) : EReal)) atTop < ⊤) :
    μH[(α : ℝ)] E < ⊤ ∧ dimH E ≤ α :=
  hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers E α a b hab hcov hdiam hη
    (eventually_le_of_ereal_limsup_lt_top hlim)

/-- `IsIntervalCover` criterion for Hausdorff measure and dimension using `volume.real`. -/
theorem hausdorffMeasure_lt_top_and_dimH_le_of_isIntervalCover (E : Set ℝ) (α : ℝ≥0)
    {q : ℕ → ℕ} (a b : ∀ n, Fin (q n) → ℝ) {η : ℕ → ℝ}
    (hcov : ∀ᶠ n in atTop, IsIntervalCover E (a n) (b n) (η n))
    (hη : Tendsto η atTop (𝓝 0))
    (hlim : Filter.limsup (fun n ↦ ((∑ i : Fin (q n),
      (volume.real (Set.Icc (a n i) (b n i))) ^ (α : ℝ) : ℝ) : EReal)) atTop < ⊤) :
    μH[(α : ℝ)] E < ⊤ ∧ dimH E ≤ α := by
  have hab : ∀ᶠ n in atTop, ∀ i, a n i ≤ b n i := hcov.mono fun _ h ↦ h.1
  have hsub : ∀ᶠ n in atTop, E ⊆ ⋃ i, Set.Icc (a n i) (b n i) := hcov.mono fun _ h ↦ h.2.2
  have hdiam : ∀ᶠ n in atTop, ∀ i, b n i - a n i ≤ η n := hcov.mono fun _ h ↦ h.2.1
  obtain ⟨C, hC⟩ := eventually_le_of_ereal_limsup_lt_top hlim
  have hC' : ∀ᶠ n in atTop, ∑ i : Fin (q n), (b n i - a n i) ^ (α : ℝ) ≤ C := by
    filter_upwards [hab, hC] with n hnab hnC
    simpa only [volume_real_Icc (hnab _)] using hnC
  exact hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers E α a b hab hsub hdiam hη ⟨C, hC'⟩

end IntervalCovers

/-! ### Fattenings and Disjoint Merged-Interval Decomposition -/

section IntervalDecomposition

/-- Fattenings commute with arbitrary unions. -/
theorem fattening_iUnion {X : Type*} [MetricSpace X] {ι : Type*} (δ : ℝ) (S : ι → Set X) :
    fattening δ (⋃ i, S i) = ⋃ i, fattening δ (S i) := by
  ext x
  simp only [mem_fattening_iff, Set.mem_iUnion]
  exact ⟨fun ⟨a, ⟨i, hi⟩, hxa⟩ ↦ ⟨i, a, hi, hxa⟩, fun ⟨i, a, hi, hxa⟩ ↦ ⟨a, ⟨i, hi⟩, hxa⟩⟩

/-- Closed `δ`-fattening of a nonempty closed interval `[a, b]` (`a ≤ b`, `0 ≤ δ`). -/
theorem fattening_Icc {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) :
    fattening δ (Set.Icc a b) = Set.Icc (a - δ) (b + δ) := by
  ext x
  simp only [mem_fattening_iff, Set.mem_Icc, Real.dist_eq]
  constructor
  · rintro ⟨c, ⟨hac, hcb⟩, hxc⟩
    rw [abs_le] at hxc
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hax, hxb⟩
    rcases le_total x a with hxa | hax'
    · exact ⟨a, ⟨le_rfl, hab⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rcases le_total x b with hxb' | hbx
      · exact ⟨x, ⟨hax', hxb'⟩, by simpa using hδ⟩
      · exact ⟨b, ⟨hab, le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Closed `δ`-fattening of a finite union of closed intervals (`a i ≤ b i`, `0 ≤ δ`). -/
theorem fattening_iUnion_Icc {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ i, a i ≤ b i) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    fattening δ (⋃ i, Set.Icc (a i) (b i)) = ⋃ i, Set.Icc (a i - δ) (b i + δ) := by
  rw [fattening_iUnion]
  refine Set.iUnion_congr fun i ↦ fattening_Icc (hab i) hδ

private lemma union_Icc_eq_Icc_max {l r u v : ℝ} (hlu : l ≤ u) (hur : u ≤ r) :
    Set.Icc l r ∪ Set.Icc u v = Set.Icc l (max r v) := by
  ext x
  simp only [Set.mem_union, Set.mem_Icc, le_max_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨hlu.trans h1, Or.inr h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · rcases le_total x r with hxr | hrx
      · exact Or.inl ⟨h1, hxr⟩
      · exact Or.inr ⟨hur.trans hrx, h2⟩

private lemma absorb_interval_exists :
    ∀ (qs : List (ℝ × ℝ)) (p : ℝ × ℝ),
      (∀ q ∈ qs, q.1 ≤ q.2) →
      qs.Pairwise (fun x y ↦ x.2 < y.1) →
      p.1 ≤ p.2 →
      (∀ q ∈ qs, p.1 ≤ q.1) →
      ∃ M : List (ℝ × ℝ),
        M.length ≤ qs.length + 1 ∧
        (∀ r ∈ M, r.1 ≤ r.2) ∧
        M.Pairwise (fun x y ↦ x.2 < y.1) ∧
        (∀ r ∈ M, r.1 = p.1 ∨ ∃ q ∈ qs, r.1 = q.1) ∧
        (⋃ r ∈ M, Set.Icc r.1 r.2) = Set.Icc p.1 p.2 ∪ ⋃ q ∈ qs, Set.Icc q.1 q.2 := by
  intro qs
  induction qs with
  | nil =>
    intro p _ _ hp _
    refine ⟨[p], by simp, ?_, ?_, ?_, ?_⟩
    · intro r hr; simp only [List.mem_singleton] at hr; rwa [hr]
    · simp
    · intro r hr; simp only [List.mem_singleton] at hr; exact Or.inl (congrArg Prod.fst hr)
    · simp
  | cons q qs ih =>
    intro p hqs_valid hqs_sep hp hp_le
    have hq_valid : q.1 ≤ q.2 := hqs_valid q List.mem_cons_self
    have hqs'_valid : ∀ r ∈ qs, r.1 ≤ r.2 := fun r hr ↦ hqs_valid r (List.mem_cons_of_mem q hr)
    have hq_sep : ∀ r ∈ qs, q.2 < r.1 := (List.pairwise_cons.mp hqs_sep).1
    have hqs'_sep : qs.Pairwise (fun x y ↦ x.2 < y.1) := (List.pairwise_cons.mp hqs_sep).2
    have hp_q : p.1 ≤ q.1 := hp_le q List.mem_cons_self
    have hp_qs : ∀ r ∈ qs, p.1 ≤ r.1 := fun r hr ↦ hp_le r (List.mem_cons_of_mem q hr)
    rcases lt_or_ge p.2 q.1 with hlt | hle
    · refine ⟨p :: q :: qs, by simp, ?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hp
        · exact hqs_valid r hr'
      · refine List.pairwise_cons.mpr ⟨fun r hr' ↦ ?_, hqs_sep⟩
        rcases List.mem_cons.mp hr' with rfl | hr''
        · exact hlt
        · exact hlt.trans (hq_valid.trans_lt (hq_sep r hr''))
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact Or.inl rfl
        · exact Or.inr ⟨r, hr', rfl⟩
      · simp [Set.iUnion_or, Set.iUnion_union_distrib]
    · obtain ⟨M, hlen, hvalid, hsep, hleft, hunion⟩ :=
        ih (p.1, max p.2 q.2) hqs'_valid hqs'_sep (hp.trans (le_max_left _ _)) hp_qs
      refine ⟨M, hlen.trans (by simp), hvalid, hsep, ?_, ?_⟩
      · intro r hr
        rcases hleft r hr with h | ⟨x, hx, hrx⟩
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_of_mem q hx, hrx⟩
      · rw [hunion, ← union_Icc_eq_Icc_max hp_q hle, Set.union_assoc]
        simp [Set.iUnion_or, Set.iUnion_union_distrib]

private lemma merge_sorted_intervals_exists :
    ∀ L : List (ℝ × ℝ),
      L.Pairwise (fun x y ↦ x.1 ≤ y.1) →
      (∀ x ∈ L, x.1 ≤ x.2) →
      ∃ M : List (ℝ × ℝ),
        M.length ≤ L.length ∧
        (∀ r ∈ M, r.1 ≤ r.2) ∧
        M.Pairwise (fun x y ↦ x.2 < y.1) ∧
        (∀ r ∈ M, ∃ x ∈ L, r.1 = x.1) ∧
        (⋃ x ∈ L, Set.Icc x.1 x.2) = ⋃ r ∈ M, Set.Icc r.1 r.2 := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact ⟨[], le_rfl, by simp, by simp, by simp, by simp⟩
  | cons p L ih =>
    intro hL_sort hL_valid
    have hp_valid : p.1 ≤ p.2 := hL_valid p List.mem_cons_self
    have hL'_valid : ∀ x ∈ L, x.1 ≤ x.2 := fun x hx ↦ hL_valid x (List.mem_cons_of_mem p hx)
    have hp_L : ∀ x ∈ L, p.1 ≤ x.1 := (List.pairwise_cons.mp hL_sort).1
    have hL'_sort : L.Pairwise (fun x y ↦ x.1 ≤ y.1) := (List.pairwise_cons.mp hL_sort).2
    obtain ⟨M₀, hlen₀, hvalid₀, hsep₀, hleft₀, hunion₀⟩ := ih hL'_sort hL'_valid
    have hp_M₀ : ∀ r ∈ M₀, p.1 ≤ r.1 := fun r hr ↦
      let ⟨x, hx, hrx⟩ := hleft₀ r hr
      hrx ▸ hp_L x hx
    obtain ⟨M, hlen, hvalid, hsep, hleft, hunion⟩ :=
      absorb_interval_exists M₀ p hvalid₀ hsep₀ hp_valid hp_M₀
    refine ⟨M, hlen.trans (by simp [hlen₀]), hvalid, hsep, ?_, ?_⟩
    · intro r hr
      rcases hleft r hr with h | ⟨q, hq, hrq⟩
      · exact ⟨p, List.mem_cons_self, h⟩
      · obtain ⟨x, hx, hqx⟩ := hleft₀ q hq
        exact ⟨x, List.mem_cons_of_mem p hx, hrq.trans hqx⟩
    · rw [hunion, ← hunion₀]
      simp [Set.iUnion_or, Set.iUnion_union_distrib]

/-- Decomposition of a finite union of closed intervals into at most `m` strictly separated
(hence pairwise disjoint) closed intervals covering the same union. -/
theorem exists_disjoint_interval_decomp {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ i, a i ≤ b i) :
    ∃ (m' : ℕ) (a' b' : Fin m' → ℝ),
      m' ≤ m ∧ (∀ j, a' j ≤ b' j) ∧ (∀ j₁ j₂, j₁ < j₂ → b' j₁ < a' j₂) ∧
        (⋃ i, Set.Icc (a i) (b i)) = ⋃ j, Set.Icc (a' j) (b' j) := by
  classical
  let r : (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun x y ↦ x.1 ≤ y.1
  let _ : Std.Total r := ⟨fun x y ↦ le_total x.1 y.1⟩
  let _ : IsTrans (ℝ × ℝ) r := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  let raw : List (ℝ × ℝ) := List.ofFn fun i ↦ (a i, b i)
  let L : List (ℝ × ℝ) := raw.insertionSort r
  have hL_sort : L.Pairwise r := List.pairwise_insertionSort r raw
  have hL_valid : ∀ x ∈ L, x.1 ≤ x.2 := by
    intro x hx
    rw [List.mem_insertionSort] at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hab i
  obtain ⟨M, hlen, hvalid, hsep, _, hunion⟩ := merge_sorted_intervals_exists L hL_sort hL_valid
  refine ⟨M.length, fun j ↦ M[j].1, fun j ↦ M[j].2, ?_, ?_, ?_, ?_⟩
  · simpa [raw, L, List.length_insertionSort] using hlen
  · intro j
    exact hvalid M[j] (List.getElem_mem j.isLt)
  · intro j₁ j₂ hj
    exact (List.pairwise_iff_getElem.mp hsep) j₁.1 j₂.1 j₁.isLt j₂.isLt hj
  · have hraw_union : (⋃ i, Set.Icc (a i) (b i)) = ⋃ x ∈ L, Set.Icc x.1 x.2 := by
      ext y
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨(a i, b i), (List.mem_insertionSort r).mpr ?_, hi⟩
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      · rintro ⟨x, hx, hy⟩
        rw [List.mem_insertionSort] at hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact ⟨i, hy⟩
    rw [hraw_union, hunion]
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hy⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      exact ⟨⟨k, hk⟩, hy⟩
    · rintro ⟨j, hy⟩
      exact ⟨M[j], List.getElem_mem j.isLt, hy⟩

/-- Disjointness of strictly separated closed intervals. -/
theorem pairwise_disjoint_Icc_of_pairwise_lt {m' : ℕ} {a' b' : Fin m' → ℝ}
    (hsep : ∀ j₁ j₂, j₁ < j₂ → b' j₁ < a' j₂) :
    Pairwise (Function.onFun Disjoint fun j ↦ Set.Icc (a' j) (b' j)) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_iff_forall_ne]
  rintro x hx₁ _ hx₂ rfl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hx₁.2, hx₂.1, hsep j₁ j₂ hlt]
  · linarith [hx₁.1, hx₂.2, hsep j₂ j₁ hgt]

/-- Lebesgue measure of a union of strictly separated closed intervals is the sum of their
lengths in `ℝ≥0∞`. -/
theorem volume_iUnion_Icc_of_pairwise_lt {m' : ℕ} {a' b' : Fin m' → ℝ}
    (hsep : ∀ j₁ j₂, j₁ < j₂ → b' j₁ < a' j₂) :
    volume (⋃ j, Set.Icc (a' j) (b' j)) = ∑ j, ENNReal.ofReal (b' j - a' j) := by
  rw [measure_iUnion (pairwise_disjoint_Icc_of_pairwise_lt hsep) (fun _ ↦ measurableSet_Icc),
    tsum_fintype]
  simp only [Real.volume_Icc]

/-- Real Lebesgue measure of a union of strictly separated closed intervals is the sum of their
lengths in `ℝ`. -/
theorem volume_real_iUnion_Icc_of_pairwise_lt {m' : ℕ} {a' b' : Fin m' → ℝ}
    (hab' : ∀ j, a' j ≤ b' j) (hsep : ∀ j₁ j₂, j₁ < j₂ → b' j₁ < a' j₂) :
    volume.real (⋃ j, Set.Icc (a' j) (b' j)) = ∑ j, (b' j - a' j) := by
  rw [measureReal_def, volume_iUnion_Icc_of_pairwise_lt hsep,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hab' j)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hab' j))]

/-- Each interval in a strictly separated union has length bounded by the total real Lebesgue
measure of the union. -/
theorem sub_le_volume_real_iUnion_Icc_of_pairwise_lt {m' : ℕ} {a' b' : Fin m' → ℝ}
    (hab' : ∀ j, a' j ≤ b' j) (hsep : ∀ j₁ j₂, j₁ < j₂ → b' j₁ < a' j₂) (j : Fin m') :
    b' j - a' j ≤ volume.real (⋃ k, Set.Icc (a' k) (b' k)) := by
  rw [volume_real_iUnion_Icc_of_pairwise_lt hab' hsep]
  exact Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (hab' k)) (Finset.mem_univ j)

end IntervalDecomposition

/-! ### Fattening-Volume Dimension Upper Bound -/

section LemmaDimLast

/-- If `A ⊆ ℝ` is nonempty and compact, `A_n` is a union of `q n` closed intervals with
`q n → ∞`, `δ_n = d_H(A_n, A)`, and `volume.real (fattening δ_n A_n) * (q n)^β` is eventually
bounded above (`β > 0`), then `μH[1 / (1 + β)] A < ⊤` and
`dimH A ≤ ENNReal.ofReal (1 / (1 + β))`. -/
theorem hausdorffMeasure_and_dimH_le_of_fattening_volume_bound
    {q : ℕ → ℕ} (a b : ∀ n, Fin (q n) → ℝ) (hab : ∀ n i, a n i ≤ b n i)
    {A : Set ℝ} (hA_cpct : IsCompact A) (hA_ne : A.Nonempty)
    {β : ℝ} (hβ : 0 < β) (hq : Tendsto q atTop atTop)
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      volume.real (fattening (Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) A)
        (⋃ i, Set.Icc (a n i) (b n i))) * (q n : ℝ) ^ β ≤ C) :
    μH[1 / (1 + β)] A < ⊤ ∧ dimH A ≤ ENNReal.ofReal (1 / (1 + β)) := by
  classical
  let A_n : ℕ → Set ℝ := fun n ↦ ⋃ i : Fin (q n), Set.Icc (a n i) (b n i)
  let δ : ℕ → ℝ := fun n ↦ Metric.hausdorffDist (A_n n) A
  let α : ℝ := 1 / (1 + β)
  have hα_pos : 0 < α := by positivity
  let α_nn : ℝ≥0 := ⟨α, hα_pos.le⟩
  obtain ⟨C, hC⟩ := hbound
  have hdecomp : ∀ n, ∃ (m' : ℕ) (a' b' : Fin m' → ℝ),
      m' ≤ q n ∧ (∀ j, a' j ≤ b' j) ∧ (∀ j₁ j₂, j₁ < j₂ → b' j₁ < a' j₂) ∧
        fattening (δ n) (A_n n) = ⋃ j, Set.Icc (a' j) (b' j) := fun n ↦ by
    have hδ_nn : 0 ≤ δ n := Metric.hausdorffDist_nonneg
    have hfat := fattening_iUnion_Icc (hab n) hδ_nn
    obtain ⟨m', a', b', hm', hab', hsep', hunion⟩ :=
      exists_disjoint_interval_decomp (fun i ↦ a n i - δ n) (fun i ↦ b n i + δ n)
        (fun i ↦ by linarith [hab n i])
    exact ⟨m', a', b', hm', hab', hsep', hfat.trans hunion⟩
  choose m' a' b' hm' hab' hsep' hfat_eq using hdecomp
  have hq_pos : ∀ᶠ n in atTop, 0 < q n :=
    (hq.eventually (eventually_ge_atTop 1)).mono fun _ hn ↦ hn
  have hcov : ∀ᶠ n in atTop, A ⊆ ⋃ j, Set.Icc (a' n j) (b' n j) := by
    filter_upwards [hq_pos] with n hqn
    have hAne : (A_n n).Nonempty :=
      ⟨a n ⟨0, hqn⟩, Set.mem_iUnion.mpr ⟨⟨0, hqn⟩, Set.left_mem_Icc.mpr (hab n _)⟩⟩
    have hA_cpct_n : IsCompact (A_n n) := isCompact_iUnion fun _ ↦ isCompact_Icc
    rw [← hfat_eq n]
    exact subset_fattening_of_hausdorffDist_le hA_cpct_n hAne hA_ne hA_cpct.isBounded le_rfl
  let η : ℕ → ℝ := fun n ↦ C / (q n : ℝ) ^ β
  have hdiam : ∀ᶠ n in atTop, ∀ j, b' n j - a' n j ≤ η n := by
    filter_upwards [hq_pos, hC] with n hqn hnC j
    have hq_r_pos : (0 : ℝ) < (q n : ℝ) ^ β := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hqn) β
    calc b' n j - a' n j
        ≤ volume.real (⋃ k, Set.Icc (a' n k) (b' n k)) :=
          sub_le_volume_real_iUnion_Icc_of_pairwise_lt (hab' n) (hsep' n) j
      _ = volume.real (fattening (δ n) (A_n n)) := by rw [hfat_eq n]
      _ ≤ C / (q n : ℝ) ^ β := (le_div_iff₀ hq_r_pos).mpr hnC
  have hη : Tendsto η atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop.comp hq)).const_div_atTop C
  have hsum_bound : ∀ᶠ n in atTop, ∑ j : Fin (m' n), (b' n j - a' n j) ^ (α_nn : ℝ) ≤ C ^ α := by
    filter_upwards [hC] with n hnC
    let p : ℝ := 1 + β
    let p' : ℝ := (1 + β) / β
    have hp_gt : 1 < p := by dsimp [p]; linarith
    have hp_inv : p⁻¹ + p'⁻¹ = 1 := by
      dsimp [p, p']
      field_simp [hβ.ne']
    have hpq : Real.HolderConjugate p p' := Real.holderConjugate_iff.mpr ⟨hp_gt, hp_inv⟩
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
      (f := fun j : Fin (m' n) ↦ (b' n j - a' n j) ^ α) (g := fun _ : Fin (m' n) ↦ (1 : ℝ))
      hpq (fun j _ ↦ Real.rpow_nonneg (sub_nonneg.mpr (hab' n j)) _) (fun _ _ ↦ zero_le_one)
    have h_lhs : ∑ j : Fin (m' n), (b' n j - a' n j) ^ (α_nn : ℝ) =
        ∑ j : Fin (m' n), (b' n j - a' n j) ^ α * (1 : ℝ) := by
      simp only [mul_one]
      rfl
    have h_fp : ∑ j : Fin (m' n), ((b' n j - a' n j) ^ α) ^ p =
        volume.real (fattening (δ n) (A_n n)) := by
      rw [hfat_eq n, volume_real_iUnion_Icc_of_pairwise_lt (hab' n) (hsep' n)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hαp : α = p⁻¹ := one_div p
      rw [hαp, Real.rpow_inv_rpow (sub_nonneg.mpr (hab' n j)) (by positivity : p ≠ 0)]
    have h_gp' : (∑ _j : Fin (m' n), (1 : ℝ) ^ p') ^ (1 / p') = (m' n : ℝ) ^ (β * α) := by
      have h1p' : 1 / p' = β * α := by
        dsimp [p', α]
        field_simp [hβ.ne']
      simp [h1p']
    have h_m_le : (m' n : ℝ) ^ (β * α) ≤ ((q n : ℝ) ^ β) ^ α := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hm' n)) (by positivity)
    calc ∑ j : Fin (m' n), (b' n j - a' n j) ^ (α_nn : ℝ)
        = ∑ j : Fin (m' n), (b' n j - a' n j) ^ α * (1 : ℝ) := h_lhs
      _ ≤ (∑ j : Fin (m' n), ((b' n j - a' n j) ^ α) ^ p) ^ (1 / p) *
            (∑ _j : Fin (m' n), (1 : ℝ) ^ p') ^ (1 / p') := hholder
      _ = (volume.real (fattening (δ n) (A_n n))) ^ α * (m' n : ℝ) ^ (β * α) := by
            rw [h_fp, h_gp']
      _ ≤ (volume.real (fattening (δ n) (A_n n))) ^ α * ((q n : ℝ) ^ β) ^ α :=
            mul_le_mul_of_nonneg_left h_m_le (Real.rpow_nonneg measureReal_nonneg _)
      _ = (volume.real (fattening (δ n) (A_n n)) * (q n : ℝ) ^ β) ^ α := by
            rw [← Real.mul_rpow measureReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      _ ≤ C ^ α := Real.rpow_le_rpow
            (mul_nonneg measureReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            hnC hα_pos.le
  have hres := hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers A α_nn a' b'
    (Eventually.of_forall hab') hcov hdiam hη ⟨C ^ α, hsum_bound⟩
  have h_enn : (α_nn : ℝ≥0∞) = ENNReal.ofReal α := (ENNReal.ofReal_eq_coe_nnreal hα_pos.le).symm
  rw [show (α_nn : ℝ) = α from rfl, h_enn] at hres
  exact hres

/-- `EReal` `limsup < ⊤` form of `hausdorffMeasure_and_dimH_le_of_fattening_volume_bound`. -/
theorem hausdorffMeasure_and_dimH_le_of_fattening_volume_limsup
    {q : ℕ → ℕ} (a b : ∀ n, Fin (q n) → ℝ) (hab : ∀ n i, a n i ≤ b n i)
    {A : Set ℝ} (hA_cpct : IsCompact A) (hA_ne : A.Nonempty)
    {β : ℝ} (hβ : 0 < β) (hq : Tendsto q atTop atTop)
    (hlim : Filter.limsup (fun n ↦
      ((volume.real (fattening (Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) A)
        (⋃ i, Set.Icc (a n i) (b n i))) * (q n : ℝ) ^ β : ℝ) : EReal)) atTop < ⊤) :
    μH[1 / (1 + β)] A < ⊤ ∧ dimH A ≤ ENNReal.ofReal (1 / (1 + β)) :=
  hausdorffMeasure_and_dimH_le_of_fattening_volume_bound a b hab hA_cpct hA_ne hβ hq
    (eventually_le_of_ereal_limsup_lt_top hlim)

/-- `TopologicalSpace.NonemptyCompacts ℝ` form of
`hausdorffMeasure_and_dimH_le_of_fattening_volume_bound`. -/
theorem hausdorffMeasure_and_dimH_le_of_fattening_volume_bound_nonemptyCompacts
    {q : ℕ → ℕ} (a b : ∀ n, Fin (q n) → ℝ) (hab : ∀ n i, a n i ≤ b n i)
    (A : TopologicalSpace.NonemptyCompacts ℝ)
    {β : ℝ} (hβ : 0 < β) (hq : Tendsto q atTop atTop)
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      volume.real (fattening (Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) (A : Set ℝ))
        (⋃ i, Set.Icc (a n i) (b n i))) * (q n : ℝ) ^ β ≤ C) :
    μH[1 / (1 + β)] (A : Set ℝ) < ⊤ ∧ dimH (A : Set ℝ) ≤ ENNReal.ofReal (1 / (1 + β)) :=
  hausdorffMeasure_and_dimH_le_of_fattening_volume_bound a b hab A.isCompact A.nonempty hβ hq hbound

/-- Eventual boundedness of `volume.real (fattening δ_n A_n) * (q n)^β` with `q n → ∞` and
`β > 0` automatically forces `d_H(A_n, A) → 0`. -/
theorem tendsto_hausdorffDist_zero_of_fattening_volume_bound
    {q : ℕ → ℕ} (a b : ∀ n, Fin (q n) → ℝ) (hab : ∀ n i, a n i ≤ b n i)
    (A : Set ℝ) {β : ℝ} (hβ : 0 < β) (hq : Tendsto q atTop atTop)
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      volume.real (fattening (Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) A)
        (⋃ i, Set.Icc (a n i) (b n i))) * (q n : ℝ) ^ β ≤ C) :
    Tendsto (fun n ↦ Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) A) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbound
  have hq_pos : ∀ᶠ n in atTop, 0 < q n :=
    (hq.eventually (eventually_ge_atTop 1)).mono fun _ hn ↦ hn
  have hle : ∀ᶠ n in atTop,
      Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) A ≤ (C / 2) / (q n : ℝ) ^ β := by
    filter_upwards [hq_pos, hC] with n hqn hnC
    let δn := Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) A
    have hδ_nn : 0 ≤ δn := Metric.hausdorffDist_nonneg
    have hsub : Set.Icc (a n ⟨0, hqn⟩ - δn) (a n ⟨0, hqn⟩ + δn) ⊆
        fattening δn (⋃ i, Set.Icc (a n i) (b n i)) := by
      intro x hx
      refine mem_fattening_iff.mpr ⟨a n ⟨0, hqn⟩,
        Set.mem_iUnion.mpr ⟨⟨0, hqn⟩, Set.left_mem_Icc.mpr (hab n _)⟩, ?_⟩
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfin : volume (fattening δn (⋃ i, Set.Icc (a n i) (b n i))) ≠ ⊤ := by
      rw [fattening_iUnion_Icc (hab n) hδ_nn]
      exact (isCompact_iUnion fun _ ↦ isCompact_Icc).measure_lt_top.ne
    have h2δ : 2 * δn ≤ volume.real (fattening δn (⋃ i, Set.Icc (a n i) (b n i))) := by
      have hm := measureReal_mono hsub hfin
      rw [volume_real_Icc (by linarith)] at hm
      linarith
    have hq_r_pos : (0 : ℝ) < (q n : ℝ) ^ β := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hqn) β
    have hvol : volume.real (fattening δn (⋃ i, Set.Icc (a n i) (b n i))) ≤ C / (q n : ℝ) ^ β :=
      (le_div_iff₀ hq_r_pos).mpr hnC
    linarith [show C / (q n : ℝ) ^ β / 2 = (C / 2) / (q n : ℝ) ^ β by ring]
  have hlim : Tendsto (fun n ↦ (C / 2) / (q n : ℝ) ^ β) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop.comp hq)).const_div_atTop (C / 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ Metric.hausdorffDist_nonneg) hle

end LemmaDimLast

/-! ### Direct Max-Width Dimension Upper Bound -/

section LemmaDimDirect

/-- Maximum interval length `max_i (b i - a i)` over a nonempty finite family of intervals
(defaulting to `0` if `m = 0`). -/
noncomputable def maxIntervalWidth {m : ℕ} (a b : Fin m → ℝ) : ℝ :=
  if hm : 0 < m then
    Finset.sup' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ b i - a i)
  else 0

/-- Definitional unfolding of `maxIntervalWidth`. -/
theorem maxIntervalWidth_def {m : ℕ} (a b : Fin m → ℝ) :
    maxIntervalWidth a b =
      if hm : 0 < m then
        Finset.sup' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ b i - a i)
      else 0 := rfl

/-- Characterization of `maxIntervalWidth` for `0 < m`. -/
@[simp]
theorem maxIntervalWidth_eq_sup' {m : ℕ} (hm : 0 < m) (a b : Fin m → ℝ) :
    maxIntervalWidth a b =
      Finset.sup' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ b i - a i) := by
  rw [maxIntervalWidth_def, dite_eq_left hm]

/-- Every interval length `b i - a i` is bounded by `maxIntervalWidth a b`. -/
theorem le_maxIntervalWidth {m : ℕ} (a b : Fin m → ℝ) (i : Fin m) :
    b i - a i ≤ maxIntervalWidth a b := by
  rw [maxIntervalWidth_eq_sup' i.pos]
  exact Finset.le_sup' (fun j ↦ b j - a j) (Finset.mem_univ i)

/-- Nonnegativity of `maxIntervalWidth` when `∀ i, a i ≤ b i`. -/
theorem maxIntervalWidth_nonneg {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ i, a i ≤ b i) :
    0 ≤ maxIntervalWidth a b := by
  rw [maxIntervalWidth_def]
  split_ifs with hm
  · exact (sub_nonneg.mpr (hab ⟨0, hm⟩)).trans
      (Finset.le_sup' (fun j ↦ b j - a j) (Finset.mem_univ ⟨0, hm⟩))
  · exact le_rfl

/-- If `A_n = ⋃ i, [a n i, b n i]` (`q n > 0`) converges to nonempty compact `A` in Hausdorff
distance, `r n = max_i (b n i - a n i) → 0`, and `(2 * δ_n + r_n)^α * q_n` is eventually bounded
(`0 ≤ α`), then `μH[α] A < ⊤` and `dimH A ≤ ENNReal.ofReal α`. -/
theorem hausdorffMeasure_and_dimH_le_of_maxWidth_bound
    {q : ℕ → ℕ} (hq : ∀ n, 0 < q n)
    (a b : ∀ n, Fin (q n) → ℝ) (hab : ∀ n i, a n i ≤ b n i)
    {A : Set ℝ} (hA_cpct : IsCompact A) (hA_ne : A.Nonempty)
    (h_tendsto : Tendsto
      (fun n ↦ Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) A) atTop (𝓝 0))
    {α : ℝ} (hα : 0 ≤ α)
    (hr_tendsto : Tendsto (fun n ↦ maxIntervalWidth (a n) (b n)) atTop (𝓝 0))
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      (2 * Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) A +
        maxIntervalWidth (a n) (b n)) ^ α * (q n : ℝ) ≤ C) :
    μH[α] A < ⊤ ∧ dimH A ≤ ENNReal.ofReal α := by
  let A_n : ℕ → Set ℝ := fun n ↦ ⋃ i : Fin (q n), Set.Icc (a n i) (b n i)
  let δ : ℕ → ℝ := fun n ↦ Metric.hausdorffDist (A_n n) A
  let r : ℕ → ℝ := fun n ↦ maxIntervalWidth (a n) (b n)
  let α_nn : ℝ≥0 := ⟨α, hα⟩
  obtain ⟨C, hC⟩ := hbound
  have hcov : ∀ᶠ n in atTop, A ⊆ ⋃ i, Set.Icc (a n i - δ n) (b n i + δ n) :=
    Eventually.of_forall fun n ↦ by
      have hAne : (A_n n).Nonempty :=
        ⟨a n ⟨0, hq n⟩, Set.mem_iUnion.mpr ⟨⟨0, hq n⟩, Set.left_mem_Icc.mpr (hab n _)⟩⟩
      have hA_cpct_n : IsCompact (A_n n) := isCompact_iUnion fun _ ↦ isCompact_Icc
      rw [← fattening_iUnion_Icc (hab n) Metric.hausdorffDist_nonneg]
      exact subset_fattening_of_hausdorffDist_le hA_cpct_n hAne hA_ne hA_cpct.isBounded le_rfl
  have hab' : ∀ᶠ n in atTop, ∀ i, a n i - δ n ≤ b n i + δ n :=
    Eventually.of_forall fun n i ↦ by
      have hδ_nn : 0 ≤ δ n := Metric.hausdorffDist_nonneg
      linarith [hab n i]
  have hdiam : ∀ᶠ n in atTop, ∀ i, (b n i + δ n) - (a n i - δ n) ≤ 2 * δ n + r n :=
    Eventually.of_forall fun n i ↦ by linarith [le_maxIntervalWidth (a n) (b n) i]
  have hη : Tendsto (fun n ↦ 2 * δ n + r n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ)).mul h_tendsto).add hr_tendsto
  have hsum_bound : ∀ᶠ n in atTop,
      ∑ i : Fin (q n), ((b n i + δ n) - (a n i - δ n)) ^ (α_nn : ℝ) ≤ C := by
    filter_upwards [hC] with n hnC
    calc ∑ i : Fin (q n), ((b n i + δ n) - (a n i - δ n)) ^ (α_nn : ℝ)
        ≤ ∑ _i : Fin (q n), (2 * δ n + r n) ^ α := by
          refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow ?_ ?_ hα
          · have hδ_nn : 0 ≤ δ n := Metric.hausdorffDist_nonneg
            linarith [hab n i]
          · linarith [le_maxIntervalWidth (a n) (b n) i]
      _ = (2 * δ n + r n) ^ α * (q n : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ C := hnC
  have hres := hausdorffMeasure_lt_top_and_dimH_le_of_intervalCovers A α_nn
    (fun n i ↦ a n i - δ n) (fun n i ↦ b n i + δ n) hab' hcov hdiam hη ⟨C, hsum_bound⟩
  have h_enn : (α_nn : ℝ≥0∞) = ENNReal.ofReal α := (ENNReal.ofReal_eq_coe_nnreal hα).symm
  rw [show (α_nn : ℝ) = α from rfl, h_enn] at hres
  exact hres

/-- `EReal` `limsup < ⊤` form of `hausdorffMeasure_and_dimH_le_of_maxWidth_bound`. -/
theorem hausdorffMeasure_and_dimH_le_of_maxWidth_limsup
    {q : ℕ → ℕ} (hq : ∀ n, 0 < q n)
    (a b : ∀ n, Fin (q n) → ℝ) (hab : ∀ n i, a n i ≤ b n i)
    {A : Set ℝ} (hA_cpct : IsCompact A) (hA_ne : A.Nonempty)
    (h_tendsto : Tendsto
      (fun n ↦ Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) A) atTop (𝓝 0))
    {α : ℝ} (hα : 0 ≤ α)
    (hr_tendsto : Tendsto (fun n ↦ maxIntervalWidth (a n) (b n)) atTop (𝓝 0))
    (hlim : Filter.limsup (fun n ↦ (((2 * Metric.hausdorffDist
      (⋃ i, Set.Icc (a n i) (b n i)) A + maxIntervalWidth (a n) (b n)) ^ α *
        (q n : ℝ) : ℝ) : EReal)) atTop < ⊤) :
    μH[α] A < ⊤ ∧ dimH A ≤ ENNReal.ofReal α :=
  hausdorffMeasure_and_dimH_le_of_maxWidth_bound hq a b hab hA_cpct hA_ne h_tendsto hα hr_tendsto
    (eventually_le_of_ereal_limsup_lt_top hlim)

/-- `TopologicalSpace.NonemptyCompacts ℝ` form of
`hausdorffMeasure_and_dimH_le_of_maxWidth_bound`. -/
theorem hausdorffMeasure_and_dimH_le_of_maxWidth_bound_nonemptyCompacts
    {q : ℕ → ℕ} (hq : ∀ n, 0 < q n)
    (a b : ∀ n, Fin (q n) → ℝ) (hab : ∀ n i, a n i ≤ b n i)
    (A : TopologicalSpace.NonemptyCompacts ℝ)
    (h_tendsto : Tendsto
      (fun n ↦ Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) (A : Set ℝ)) atTop (𝓝 0))
    {α : ℝ} (hα : 0 ≤ α)
    (hr_tendsto : Tendsto (fun n ↦ maxIntervalWidth (a n) (b n)) atTop (𝓝 0))
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      (2 * Metric.hausdorffDist (⋃ i, Set.Icc (a n i) (b n i)) (A : Set ℝ) +
        maxIntervalWidth (a n) (b n)) ^ α * (q n : ℝ) ≤ C) :
    μH[α] (A : Set ℝ) < ⊤ ∧ dimH (A : Set ℝ) ≤ ENNReal.ofReal α :=
  hausdorffMeasure_and_dimH_le_of_maxWidth_bound hq a b hab A.isCompact A.nonempty h_tendsto hα
    hr_tendsto hbound

end LemmaDimDirect

/-! ### Non-Vacuity Witness: Quarter-Scale Cantor Set Approximations -/

section NonVacuityWitness

/-- Left endpoint of the `i`-th interval at stage `n` of the `1/4`-Cantor set construction. -/
noncomputable def cantorQuarterLeft : (n : ℕ) → Fin (2 ^ n) → ℝ
  | 0, _ => 0
  | n + 1, i =>
      cantorQuarterLeft n ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using i.isLt)⟩ +
        if i.1 % 2 = 0 then 0 else 3 * (1 / 4 : ℝ) ^ (n + 1)

/-- Definitional unfolding of `cantorQuarterLeft`. -/
theorem cantorQuarterLeft_def (n : ℕ) (i : Fin (2 ^ n)) :
    cantorQuarterLeft n i = match n, i with
      | 0, _ => 0
      | k + 1, j =>
          cantorQuarterLeft k ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using j.isLt)⟩ +
            if j.1 % 2 = 0 then 0 else 3 * (1 / 4 : ℝ) ^ (k + 1) := by
  cases n <;> rfl

/-- Right endpoint of the `i`-th interval at stage `n` of the `1/4`-Cantor set construction. -/
noncomputable def cantorQuarterRight (n : ℕ) (i : Fin (2 ^ n)) : ℝ :=
  cantorQuarterLeft n i + (1 / 4 : ℝ) ^ n

/-- Definitional unfolding of `cantorQuarterRight`. -/
theorem cantorQuarterRight_def (n : ℕ) (i : Fin (2 ^ n)) :
    cantorQuarterRight n i = cantorQuarterLeft n i + (1 / 4 : ℝ) ^ n := rfl

/-- Stage-`n` union of `2 ^ n` closed intervals of width `4 ^ (-n)` approximating the `1/4`-Cantor
set. -/
noncomputable def cantorQuarterApprox (n : ℕ) : Set ℝ :=
  ⋃ i : Fin (2 ^ n), Set.Icc (cantorQuarterLeft n i) (cantorQuarterRight n i)

/-- Definitional unfolding of `cantorQuarterApprox`. -/
theorem cantorQuarterApprox_def (n : ℕ) :
    cantorQuarterApprox n =
      ⋃ i : Fin (2 ^ n), Set.Icc (cantorQuarterLeft n i) (cantorQuarterRight n i) := rfl

/-- The `1/4`-Cantor set, defined as the nested intersection `⋂ n, cantorQuarterApprox n`. -/
noncomputable def cantorQuarterSet : Set ℝ := ⋂ n : ℕ, cantorQuarterApprox n

/-- Definitional unfolding of `cantorQuarterSet`. -/
theorem cantorQuarterSet_def : cantorQuarterSet = ⋂ n : ℕ, cantorQuarterApprox n := rfl

private lemma cantorQuarterLeft_le_right (n : ℕ) (i : Fin (2 ^ n)) :
    cantorQuarterLeft n i ≤ cantorQuarterRight n i := by
  rw [cantorQuarterRight_def]
  have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
  linarith

private lemma cantorQuarterApprox_succ_subset (n : ℕ) :
    cantorQuarterApprox (n + 1) ⊆ cantorQuarterApprox n := by
  intro x hx
  rw [cantorQuarterApprox_def, Set.mem_iUnion] at hx ⊢
  obtain ⟨i, hxi⟩ := hx
  let j : Fin (2 ^ n) := ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using i.isLt)⟩
  refine ⟨j, ?_⟩
  rw [cantorQuarterRight_def, cantorQuarterLeft_def] at hxi
  rw [cantorQuarterRight_def]
  rcases Nat.mod_two_eq_zero_or_one i.1 with hmod | hmod
  · simp only [hmod, ↓reduceIte, add_zero] at hxi
    have hpow : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ n := by
      rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n by positivity]
    exact ⟨hxi.1, hxi.2.trans (add_le_add_right hpow _)⟩
  · simp only [hmod, one_ne_zero, ↓reduceIte] at hxi
    have hpow : (0 : ℝ) ≤ 3 * (1 / 4 : ℝ) ^ (n + 1) := by positivity
    have hsum : 3 * (1 / 4 : ℝ) ^ (n + 1) + (1 / 4 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) ^ n := by
      rw [pow_succ]; ring
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

private lemma cantorQuarterApprox_antitone : Antitone cantorQuarterApprox :=
  antitone_nat_of_succ_le cantorQuarterApprox_succ_subset

private lemma cantorQuarterLeft_two_mul (k : ℕ) (i : Fin (2 ^ k)) :
    cantorQuarterLeft (k + 1)
        ⟨2 * i.1, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left i.isLt zero_lt_two⟩ =
      cantorQuarterLeft k i := by
  rw [cantorQuarterLeft_def]
  simp only [Nat.mul_mod_right, ↓reduceIte, add_zero]
  exact congrArg (cantorQuarterLeft k) (Fin.ext (Nat.mul_div_right i.1 zero_lt_two))

private lemma cantorQuarterLeft_mem_approx :
    ∀ m n, n ≤ m → ∀ i : Fin (2 ^ n),
      ∃ j : Fin (2 ^ m), cantorQuarterLeft m j = cantorQuarterLeft n i := by
  intro m
  induction m with
  | zero =>
    intro n hn i
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    exact ⟨i, rfl⟩
  | succ m ih =>
    intro n hn i
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact ⟨i, rfl⟩
    · obtain ⟨j, hj⟩ := ih n (Nat.lt_succ_iff.mp hlt) i
      exact ⟨⟨2 * j.1, by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left j.isLt zero_lt_two⟩,
        (cantorQuarterLeft_two_mul m j).trans hj⟩

private lemma cantorQuarterLeft_mem_set (n : ℕ) (i : Fin (2 ^ n)) :
    cantorQuarterLeft n i ∈ cantorQuarterSet := by
  rw [cantorQuarterSet_def, Set.mem_iInter]
  intro m
  rcases le_total m n with hmn | hnm
  · refine cantorQuarterApprox_antitone hmn ?_
    exact Set.mem_iUnion.mpr ⟨i, Set.left_mem_Icc.mpr (cantorQuarterLeft_le_right n i)⟩
  · obtain ⟨j, hj⟩ := cantorQuarterLeft_mem_approx m n hnm i
    rw [← hj]
    exact Set.mem_iUnion.mpr ⟨j, Set.left_mem_Icc.mpr (cantorQuarterLeft_le_right m j)⟩

/-- `cantorQuarterSet` is compact. -/
theorem isCompact_cantorQuarterSet : IsCompact cantorQuarterSet := by
  have hcl : IsClosed cantorQuarterSet :=
    isClosed_iInter fun n ↦ (isCompact_iUnion (fun _ ↦ isCompact_Icc)).isClosed
  have h0 : IsCompact (cantorQuarterApprox 0) := isCompact_iUnion fun _ ↦ isCompact_Icc
  exact h0.of_isClosed_subset hcl (Set.iInter_subset _ 0)

/-- `cantorQuarterSet` is nonempty (`0 ∈ cantorQuarterSet`). -/
theorem cantorQuarterSet_nonempty : cantorQuarterSet.Nonempty :=
  ⟨cantorQuarterLeft 0 ⟨0, by norm_num⟩, cantorQuarterLeft_mem_set 0 ⟨0, by norm_num⟩⟩

private lemma cantorQuarterLeft_zero (n : ℕ) :
    cantorQuarterLeft n ⟨0, pow_pos zero_lt_two n⟩ = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cantorQuarterLeft_def]
    simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte, add_zero]
    exact ih

/-- `cantorQuarterSet` is infinite (contains `3 * (1 / 4) ^ (n + 1)` for all `n`). -/
theorem cantorQuarterSet_infinite : cantorQuarterSet.Infinite := by
  let f : ℕ → ℝ := fun n ↦ 3 * (1 / 4 : ℝ) ^ (n + 1)
  have hf_mem : ∀ n, f n ∈ cantorQuarterSet := fun n ↦ by
    have hlt : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero n)
    have hval : cantorQuarterLeft (n + 1) ⟨1, hlt⟩ = f n := by
      rw [cantorQuarterLeft_def]
      simp only [Nat.reduceDiv, Nat.one_mod, one_ne_zero, ↓reduceIte]
      have h0 : cantorQuarterLeft n ⟨0, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hlt)⟩ =
          0 := cantorQuarterLeft_zero n
      rw [h0, zero_add]
    rw [← hval]
    exact cantorQuarterLeft_mem_set (n + 1) ⟨1, hlt⟩
  have hf_inj : Function.Injective f := by
    have hanti : StrictAnti f := fun m n hmn ↦ by
      dsimp [f]
      exact mul_lt_mul_of_pos_left
        (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)) (by norm_num)
    exact hanti.injective
  exact (Set.infinite_range_of_injective hf_inj).mono (Set.range_subset_iff.mpr hf_mem)

/-- Hausdorff distance bound `d_H(cantorQuarterApprox n, cantorQuarterSet) ≤ (1 / 4) ^ n`. -/
theorem hausdorffDist_cantorQuarterApprox_le (n : ℕ) :
    Metric.hausdorffDist (cantorQuarterApprox n) cantorQuarterSet ≤ (1 / 4 : ℝ) ^ n := by
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · intro x hx
    rw [cantorQuarterApprox_def, Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    refine ⟨cantorQuarterLeft n i, cantorQuarterLeft_mem_set n i, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxi.1)]
    rw [cantorQuarterRight_def] at hxi
    linarith [hxi.2]
  · intro y hy
    refine ⟨y, Set.mem_iInter.mp (by simpa only [cantorQuarterSet_def] using hy) n, ?_⟩
    simp only [dist_self]
    positivity

private lemma cantorQuarter_maxWidth (n : ℕ) :
    maxIntervalWidth (cantorQuarterLeft n) (cantorQuarterRight n) = (1 / 4 : ℝ) ^ n := by
  have hpos : 0 < 2 ^ n := pow_pos zero_lt_two n
  rw [maxIntervalWidth_eq_sup' hpos]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · rw [cantorQuarterRight_def]; linarith
  · have h := Finset.le_sup'
      (fun i : Fin (2 ^ n) ↦ cantorQuarterRight n i - cantorQuarterLeft n i)
      (Finset.mem_univ (⟨0, hpos⟩ : Fin (2 ^ n)))
    simpa [cantorQuarterRight_def] using h

/-- Fattening-volume dimension upper bound specialized to the `1 / 4`-Cantor set at `β = 1`,
yielding `μH[1 / 2] cantorQuarterSet < ⊤` and `dimH cantorQuarterSet ≤ ENNReal.ofReal (1 / 2)`. -/
theorem cantorQuarterSet_dim_le_via_fattening :
    μH[1 / 2] cantorQuarterSet < ⊤ ∧ dimH cantorQuarterSet ≤ ENNReal.ofReal (1 / 2) := by
  have hq : Tendsto (fun n ↦ (2 ^ n : ℕ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨b, fun n hn ↦ hn.trans (Nat.lt_two_pow_self (n := n)).le⟩
  have hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      volume.real (fattening (Metric.hausdorffDist
        (⋃ i, Set.Icc (cantorQuarterLeft n i) (cantorQuarterRight n i)) cantorQuarterSet)
        (⋃ i, Set.Icc (cantorQuarterLeft n i) (cantorQuarterRight n i))) *
        ((2 ^ n : ℕ) : ℝ) ^ (1 : ℝ) ≤ C := by
    refine ⟨3, Eventually.of_forall fun n ↦ ?_⟩
    let r : ℝ := (1 / 4 : ℝ) ^ n
    have hr_nn : 0 ≤ r := by positivity
    have hδ_le : Metric.hausdorffDist (cantorQuarterApprox n) cantorQuarterSet ≤ r :=
      hausdorffDist_cantorQuarterApprox_le n
    have hsub : fattening (Metric.hausdorffDist (cantorQuarterApprox n) cantorQuarterSet)
        (cantorQuarterApprox n) ⊆
        ⋃ i : Fin (2 ^ n), Set.Icc (cantorQuarterLeft n i - r) (cantorQuarterRight n i + r) := by
      rw [← fattening_iUnion_Icc (cantorQuarterLeft_le_right n) hr_nn]
      exact fattening_mono_radius hδ_le (cantorQuarterApprox n)
    have hfin : volume (⋃ i : Fin (2 ^ n),
        Set.Icc (cantorQuarterLeft n i - r) (cantorQuarterRight n i + r)) ≠ ⊤ :=
      (isCompact_iUnion fun _ ↦ isCompact_Icc).measure_lt_top.ne
    have hvol_le : volume (⋃ i : Fin (2 ^ n),
        Set.Icc (cantorQuarterLeft n i - r) (cantorQuarterRight n i + r)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n * (3 * r)) := by
      calc volume (⋃ i : Fin (2 ^ n),
            Set.Icc (cantorQuarterLeft n i - r) (cantorQuarterRight n i + r))
          ≤ ∑ i : Fin (2 ^ n), volume
              (Set.Icc (cantorQuarterLeft n i - r) (cantorQuarterRight n i + r)) :=
            (measure_iUnion_le _).trans_eq (tsum_fintype _)
        _ = ∑ _i : Fin (2 ^ n), ENNReal.ofReal (3 * r) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.volume_Icc, cantorQuarterRight_def]
            congr 1; ring
        _ = ENNReal.ofReal ((2 : ℝ) ^ n * (3 * r)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            simp only [Nat.cast_pow, Nat.cast_ofNat]
    have hreal : volume.real (fattening (Metric.hausdorffDist (cantorQuarterApprox n)
        cantorQuarterSet) (cantorQuarterApprox n)) ≤ (2 : ℝ) ^ n * (3 * r) := by
      calc volume.real (fattening (Metric.hausdorffDist (cantorQuarterApprox n) cantorQuarterSet)
              (cantorQuarterApprox n))
          ≤ volume.real (⋃ i : Fin (2 ^ n),
              Set.Icc (cantorQuarterLeft n i - r) (cantorQuarterRight n i + r)) :=
            measureReal_mono hsub hfin
        _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ n * (3 * r))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
        _ = (2 : ℝ) ^ n * (3 * r) := ENNReal.toReal_ofReal (by positivity)
    have hprod : ((2 : ℝ) ^ n * (3 * r)) * ((2 ^ n : ℕ) : ℝ) ^ (1 : ℝ) = 3 := by
      have h4 : r * (2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
        dsimp [r]
        rw [← mul_pow, ← mul_pow]
        norm_num
      simp only [Real.rpow_one, Nat.cast_pow, Nat.cast_ofNat]
      linarith
    calc volume.real (fattening (Metric.hausdorffDist
            (⋃ i, Set.Icc (cantorQuarterLeft n i) (cantorQuarterRight n i)) cantorQuarterSet)
            (⋃ i, Set.Icc (cantorQuarterLeft n i) (cantorQuarterRight n i))) *
            ((2 ^ n : ℕ) : ℝ) ^ (1 : ℝ)
        ≤ ((2 : ℝ) ^ n * (3 * r)) * ((2 ^ n : ℕ) : ℝ) ^ (1 : ℝ) := by
          gcongr
          simpa [cantorQuarterApprox_def] using hreal
      _ = 3 := hprod
  simpa only [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using
    hausdorffMeasure_and_dimH_le_of_fattening_volume_bound cantorQuarterLeft cantorQuarterRight
      cantorQuarterLeft_le_right isCompact_cantorQuarterSet cantorQuarterSet_nonempty
      zero_lt_one hq hbound

/-- Direct max-width dimension upper bound specialized to the `1 / 4`-Cantor set at `α = 1 / 2`,
yielding `μH[1 / 2] cantorQuarterSet < ⊤` and `dimH cantorQuarterSet ≤ ENNReal.ofReal (1 / 2)`. -/
theorem cantorQuarterSet_dim_le_via_maxWidth :
    μH[1 / 2] cantorQuarterSet < ⊤ ∧ dimH cantorQuarterSet ≤ ENNReal.ofReal (1 / 2) := by
  have hr_lim : Tendsto (fun n ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr_tendsto : Tendsto
      (fun n ↦ maxIntervalWidth (cantorQuarterLeft n) (cantorQuarterRight n)) atTop (𝓝 0) :=
    hr_lim.congr fun n ↦ (cantorQuarter_maxWidth n).symm
  have h_tendsto : Tendsto (fun n ↦ Metric.hausdorffDist
      (⋃ i, Set.Icc (cantorQuarterLeft n i) (cantorQuarterRight n i)) cantorQuarterSet)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_lim
      (fun _ ↦ Metric.hausdorffDist_nonneg)
      (fun n ↦ by simpa [cantorQuarterApprox_def] using hausdorffDist_cantorQuarterApprox_le n)
  have hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      (2 * Metric.hausdorffDist (⋃ i, Set.Icc (cantorQuarterLeft n i) (cantorQuarterRight n i))
        cantorQuarterSet + maxIntervalWidth (cantorQuarterLeft n) (cantorQuarterRight n)) ^
        (1 / 2 : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ C := by
    refine ⟨(3 : ℝ) ^ (1 / 2 : ℝ), Eventually.of_forall fun n ↦ ?_⟩
    have hle : 2 * Metric.hausdorffDist (cantorQuarterApprox n) cantorQuarterSet +
        maxIntervalWidth (cantorQuarterLeft n) (cantorQuarterRight n) ≤ 3 * (1 / 4 : ℝ) ^ n := by
      rw [cantorQuarter_maxWidth n]
      linarith [hausdorffDist_cantorQuarterApprox_le n]
    have hpow : ((1 / 4 : ℝ) ^ n) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ n := by
      have hsq : (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ (2 : ℝ) := by
        rw [Real.rpow_two, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      rw [hsq, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (2 * Metric.hausdorffDist (⋃ i, Set.Icc (cantorQuarterLeft n i) (cantorQuarterRight n i))
            cantorQuarterSet + maxIntervalWidth (cantorQuarterLeft n) (cantorQuarterRight n)) ^
            (1 / 2 : ℝ) * ((2 ^ n : ℕ) : ℝ)
        ≤ (3 * (1 / 4 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
          gcongr
          · have hnn : 0 ≤ 2 * Metric.hausdorffDist (cantorQuarterApprox n) cantorQuarterSet +
                maxIntervalWidth (cantorQuarterLeft n) (cantorQuarterRight n) :=
              add_nonneg (mul_nonneg (by norm_num) Metric.hausdorffDist_nonneg)
                (maxIntervalWidth_nonneg (cantorQuarterLeft_le_right n))
            simpa [cantorQuarterApprox_def] using hnn
          · simpa [cantorQuarterApprox_def] using hle
          · simp
      _ = (3 : ℝ) ^ (1 / 2 : ℝ) * (((1 / 4 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ n) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
      _ = (3 : ℝ) ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by rw [hpow]
      _ = (3 : ℝ) ^ (1 / 2 : ℝ) := by rw [← mul_pow]; norm_num
  exact hausdorffMeasure_and_dimH_le_of_maxWidth_bound (fun n ↦ pow_pos zero_lt_two n)
    cantorQuarterLeft cantorQuarterRight cantorQuarterLeft_le_right isCompact_cantorQuarterSet
    cantorQuarterSet_nonempty h_tendsto (by norm_num) hr_tendsto hbound

end NonVacuityWitness

end Papers.arxiv_2511_23039
