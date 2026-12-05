module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.MutualInformation
public import Papers.arxiv_2508_05469.EmpiricalType
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Tail Partition and Product-Sample Collision Bounds

This module formalizes the heavy/light atom tail-partition identities and product-measure
birthday-collision bounds used in the worst-case lower bound analysis from
`Lets_Measure.tex` (`arXiv:2508.05469v4`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2508_05469.convexOn_tvGen`: convexity of `t ↦ |t - 1| / 2` on `[0, ∞)`.
* `Papers.arxiv_2508_05469.measureReal_compl_partition`: partition of `P.fst` into heavy and
  light atoms.
* `Papers.arxiv_2508_05469.PureSample`: predicate asserting no repeated light first coordinates.
* `Papers.arxiv_2508_05469.pi_not_pureSample_le`: birthday-type product-measure collision bound
  outside a heavy-atom set `H`.
* `Papers.arxiv_2508_05469.compl_small_le_of_fst_min`: failure-probability upper bound when all
  positive first-marginal atoms are bounded below by `1 / M`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2508_05469

/-- Convexity on `[0, ∞)` of the normalized total-variation $f$-divergence generator
`t ↦ |t - 1| / 2`. -/
theorem convexOn_tvGen : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ |t - 1| / 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ u v hu hv _ ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
    rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linarith]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
  linarith

/-- Every subset of a countable discrete measurable space is measurable. -/
theorem measurableSet_of_countable {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (s : Set X) : MeasurableSet s := by
  rw [← Set.biUnion_of_singleton s]
  exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ ↦ measurableSet_singleton _

/-- Every function out of a countable discrete measurable space is measurable. -/
theorem measurable_of_countable {X Y : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (g : X → Y) : Measurable g :=
  fun s _ ↦ measurableSet_of_countable (g ⁻¹' s)

/-- On a countable discrete measurable space, a set whose singletons all have zero measure has
zero measure. -/
theorem measure_eq_zero_of_forall_singleton_eq_zero {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) (s : Set X)
    (hs : ∀ x ∈ s, μ {x} = 0) : μ s = 0 := by
  rw [← Measure.sum_smul_dirac μ, Measure.sum_apply _ (measurableSet_of_countable s)]
  refine tsum_eq_zero_iff.mpr fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp [hs x hx]
  · simp [Measure.dirac_apply' _ (measurableSet_of_countable s), hx]

/-- Partition identity for the first marginal `P.fst` into heavy atoms (`≥ c`) and positive light
atoms (`0 < · < c`). -/
theorem measureReal_compl_partition {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (P : Measure (α × β)) [IsProbabilityMeasure P] (c : ℝ) :
    let H : Set α := {x : α | c ≤ P.fst.real {x}}
    let T : Set α := {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < c}
    P.fst (H ∪ T)ᶜ = 0 ∧
      P.fst.real Hᶜ = P.fst.real T ∧
      P.fst.real H = 1 - P.fst.real T := by
  let H : Set α := {x : α | c ≤ P.fst.real {x}}
  let T : Set α := {x : α | 0 < P.fst.real {x} ∧ P.fst.real {x} < c}
  have hout : P.fst (H ∪ T)ᶜ = 0 := by
    refine measure_eq_zero_of_forall_singleton_eq_zero P.fst (H ∪ T)ᶜ fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, not_and,
      H, T] at hx
    have hle : P.fst.real {x} ≤ 0 := by
      by_contra hpos
      exact (hx.2 (lt_of_not_ge hpos)).elim hx.1
    have hreal0 : P.fst.real {x} = 0 := le_antisymm hle measureReal_nonneg
    rw [← ofReal_measureReal (μ := P.fst) (s := {x}), hreal0, ENNReal.ofReal_zero]
  have hH_compl : Hᶜ = T ∪ (H ∪ T)ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_le, H, T]
    constructor
    · intro hx
      by_cases hpos : 0 < P.fst.real {x}
      · exact Or.inl ⟨hpos, hx⟩
      · exact Or.inr (not_or.mpr ⟨not_le.mpr hx, fun h ↦ hpos h.1⟩)
    · rintro (⟨_, hlt⟩ | hnot)
      · exact hlt
      · exact not_le.mp (not_or.mp hnot).1
  have hdisj : Disjoint T (H ∪ T)ᶜ := by
    rw [Set.disjoint_left]
    intro x hxT hxC
    exact hxC (Or.inr hxT)
  have hfst_compl : P.fst Hᶜ = P.fst T := by
    rw [hH_compl, measure_union hdisj (measurableSet_of_countable _), hout, add_zero]
  have hreal_compl : P.fst.real Hᶜ = P.fst.real T := by
    rw [measureReal_def, hfst_compl, measureReal_def]
  have hreal_H : P.fst.real H = 1 - P.fst.real T := by
    have hc1 := probReal_compl_eq_one_sub (μ := P.fst) (measurableSet_of_countable H)
    linarith
  exact ⟨hout, hreal_compl, hreal_H⟩

/-- Decomposition of the complement measure `ν Hᶜ` on a countable discrete space into the sum of
singleton masses outside `H`. -/
theorem tsum_singleton_eq_measureReal_compl {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν]
    (H : Set α) :
    ν Hᶜ = (∑' x : {x : α // x ∉ H}, ν {x.1}) ∧
      Summable (fun x : {x : α // x ∉ H} ↦ ν.real {x.1}) ∧
      ν.real Hᶜ = ∑' x : {x : α // x ∉ H}, ν.real {x.1} := by
  have hunion : Hᶜ = ⋃ x : {x : α // x ∉ H}, ({x.1} : Set α) := by
    ext a
    simp
  have hdisj : Pairwise (Disjoint on fun x : {x : α // x ∉ H} ↦ ({x.1} : Set α)) := by
    intro x y hxy
    rw [Function.onFun, Set.disjoint_singleton]
    exact fun h ↦ hxy (Subtype.ext h)
  have hmeas : ∀ x : {x : α // x ∉ H}, MeasurableSet ({x.1} : Set α) := fun _ ↦
    measurableSet_singleton _
  have hts : ν Hᶜ = ∑' x : {x : α // x ∉ H}, ν {x.1} := by
    rw [hunion, measure_iUnion hdisj hmeas]
  have hs_ne_top : (∑' x : {x : α // x ∉ H}, ν {x.1}) ≠ ∞ := by
    rw [← hts]
    exact measure_ne_top ν Hᶜ
  have hsum : Summable (fun x : {x : α // x ∉ H} ↦ ν.real {x.1}) :=
    ENNReal.summable_toReal hs_ne_top
  have hreal : ν.real Hᶜ = ∑' x : {x : α // x ∉ H}, ν.real {x.1} := by
    have hts_real : (∑' x : {x : α // x ∉ H}, ν {x.1}).toReal =
        ∑' x : {x : α // x ∉ H}, ν.real {x.1} :=
      ENNReal.tsum_toReal_eq (fun x ↦ measure_ne_top ν {x.1})
    rw [measureReal_def, hts, hts_real]
  exact ⟨hts, hsum, hreal⟩

/-- Nonnegativity of the discrete uniform-support ceiling `(1 / M) * f M + (1 - 1 / M) * f 0` for
any convex generator `f` on `[0, ∞)` with `f 1 = 0` and `M ≥ 1`. -/
theorem ceiling_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    {M : ℕ} (hM : 1 ≤ M) :
    0 ≤ (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hM_ge : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hsec := secant_sub_zero_div_mono hf zero_lt_one hM_ge
  rw [hf1, zero_sub, div_one] at hsec
  have hident : f 0 + (f M - f 0) / (M : ℝ) =
      (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0 := by
    field_simp [hM_pos.ne']
    ring
  linarith

/-- Upper bound `N^2 / 2` on the number of strictly ordered pairs `(i, j)` in `Fin N × Fin N`. -/
theorem pair_filter_card_le {N : ℕ} :
    ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
  let pairs : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  have hdisj : Disjoint pairs (pairs.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1
    rw [Finset.mem_image] at hp2
    rcases hp2 with ⟨q, hq, hqp⟩
    rw [Finset.mem_filter] at hq
    have hlt1 : p.1 < p.2 := hp1.2
    have hlt2 : p.2 < p.1 := by
      rw [← hqp]
      exact hq.2
    exact (lt_asymm hlt1 hlt2).elim
  have hcard_swap : (pairs.image Prod.swap).card = pairs.card :=
    Finset.card_image_of_injective pairs Prod.swap_injective
  have hcard_union : 2 * pairs.card ≤ N * N := by
    calc
      2 * pairs.card = pairs.card + (pairs.image Prod.swap).card := by rw [hcard_swap]; ring
      _ = (pairs ∪ pairs.image Prod.swap).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_le_univ _
      _ = N * N := by simp
  have hcard_real : (2 : ℝ) * (pairs.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hcast : ((2 * pairs.card : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := Nat.cast_le.mpr hcard_union
    push_cast at hcast
    linarith
  linarith

/-- A sample `S : Fin N → α × β` is *pure* outside a set `H : Set α` if all sample indices whose
first coordinates fall outside `H` have pairwise distinct first coordinates. -/
@[expose] def PureSample {α β : Type*} {N : ℕ} (H : Set α) (S : Fin N → α × β) : Prop :=
  ∀ r₁ r₂ : Fin N, r₁ < r₂ → (S r₁).1 ∉ H → (S r₂).1 ∉ H → (S r₁).1 ≠ (S r₂).1

/-- Unfolded characterization of `PureSample`. -/
theorem pureSample_def {α β : Type*} {N : ℕ} (H : Set α) (S : Fin N → α × β) :
    PureSample H S ↔
      ∀ r₁ r₂ : Fin N, r₁ < r₂ → (S r₁).1 ∉ H → (S r₂).1 ∉ H → (S r₁).1 ≠ (S r₂).1 :=
  Iff.rfl

/-- Injectivity of first coordinates outside `H` for a pure sample. -/
theorem pureSample_inj {α β : Type*} {N : ℕ} {H : Set α} {S : Fin N → α × β}
    (hS : PureSample H S) {r₁ r₂ : Fin N} (hr₁ : (S r₁).1 ∉ H) (hr₂ : (S r₂).1 ∉ H)
    (heq : (S r₁).1 = (S r₂).1) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact False.elim (hS r₁ r₂ hlt hr₁ hr₂ heq)
  · rfl
  · exact False.elim (hS r₂ r₁ hgt hr₂ hr₁ heq.symm)

/-- Birthday-type product-measure bound on the probability of a collision among light first
coordinates (`x ∉ H`). -/
theorem pi_not_pureSample_le {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (Q : Measure (α × β)) [IsProbabilityMeasure Q] (H : Set α) (N : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (hbound : ∀ x ∉ H, Q.fst.real {x} ≤ b) :
    (Measure.pi fun _ : Fin N ↦ Q).real {S | ¬ PureSample H S} ≤
      ((N : ℝ) ^ 2 / 2) * (b * Q.fst.real Hᶜ) := by
  classical
  let μpi : Measure (Fin N → α × β) := Measure.pi fun _ : Fin N ↦ Q
  let pairs : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  let pairEvent : Fin N × Fin N → Set (Fin N → α × β) := fun p ↦
    {S | (S p.1).1 ∉ H ∧ (S p.2).1 ∉ H ∧ (S p.1).1 = (S p.2).1}
  have hcover : {S : Fin N → α × β | ¬ PureSample H S} ⊆ ⋃ p ∈ pairs, pairEvent p := by
    intro S hS
    simp only [PureSample, not_forall, not_not] at hS
    rcases hS with ⟨r₁, r₂, hlt, hr₁, hr₂, heq⟩
    refine Set.mem_iUnion.mpr ⟨(r₁, r₂), Set.mem_iUnion.mpr ?_⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ⟨hr₁, hr₂, heq⟩⟩
  have hunion : μpi.real {S | ¬ PureSample H S} ≤ ∑ p ∈ pairs, μpi.real (pairEvent p) :=
    (measureReal_mono hcover (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le pairs pairEvent)
  have hpair_le : ∀ p ∈ pairs, μpi.real (pairEvent p) ≤ b * Q.fst.real Hᶜ := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := hlt.ne
    let atomEvent : {x : α // x ∉ H} → Set (Fin N → α × β) := fun x ↦
      {S | (S p.1).1 = x.1 ∧ (S p.2).1 = x.1}
    have hsplit : pairEvent p = ⋃ x : {x : α // x ∉ H}, atomEvent x := by
      ext S
      simp only [pairEvent, atomEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨h1, _, heq⟩
        exact ⟨(S p.1).1, h1, rfl, heq.symm⟩
      · rintro ⟨x, hx, h1, h2⟩
        refine ⟨h1 ▸ hx, h2 ▸ hx, h1.trans h2.symm⟩
    have hdisj : Pairwise (Disjoint on atomEvent) := by
      intro x y hxy
      rw [Function.onFun, Set.disjoint_left]
      intro S hx hy
      exact hxy (Subtype.ext (hx.1.symm.trans hy.1))
    have hmeas_atom : ∀ x : {x : α // x ∉ H}, MeasurableSet (atomEvent x) := fun x ↦
      measurableSet_of_countable (atomEvent x)
    have hatom_eq : ∀ x : {x : α // x ∉ H}, μpi (atomEvent x) = Q.fst {x.1} * Q.fst {x.1} := by
      intro x
      let s : Fin N → Set (α × β) := fun r ↦
        if r = p.1 ∨ r = p.2 then Prod.fst ⁻¹' {x.1} else Set.univ
      have hset : atomEvent x = Set.univ.pi s := by
        ext S
        simp only [atomEvent, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, s]
        constructor
        · rintro ⟨h1, h2⟩ r
          split_ifs with hr
          · rcases hr with rfl | rfl <;> simpa using ‹_›
          · exact Set.mem_univ _
        · intro h
          refine ⟨?_, ?_⟩
          · have h1 := h p.1
            simp only [true_or, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at h1
            exact h1
          · have h2 := h p.2
            simp only [or_true, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff] at h2
            exact h2
      rw [hset, Measure.pi_pi]
      have hprod1 : (∏ r : Fin N, Q (s r)) = Q (s p.1) * ∏ r ∈ Finset.univ.erase p.1, Q (s r) :=
        (Finset.mul_prod_erase Finset.univ (fun r ↦ Q (s r)) (Finset.mem_univ p.1)).symm
      have hp2_mem : p.2 ∈ Finset.univ.erase p.1 :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p.2⟩
      have hprod2 : (∏ r ∈ Finset.univ.erase p.1, Q (s r)) =
          Q (s p.2) * ∏ r ∈ (Finset.univ.erase p.1).erase p.2, Q (s r) :=
        (Finset.mul_prod_erase (Finset.univ.erase p.1) (fun r ↦ Q (s r)) hp2_mem).symm
      have hrest : (∏ r ∈ (Finset.univ.erase p.1).erase p.2, Q (s r)) = 1 := by
        refine Finset.prod_eq_one fun r hr ↦ ?_
        have hr2 : r ≠ p.2 := (Finset.mem_erase.mp hr).1
        have hr1 : r ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have hnot : ¬ (r = p.1 ∨ r = p.2) := not_or.mpr ⟨hr1, hr2⟩
        simp [s, hnot, measure_univ]
      have hs1 : Q (s p.1) = Q.fst {x.1} := by
        simp [s, Measure.fst_apply (measurableSet_singleton x.1)]
      have hs2 : Q (s p.2) = Q.fst {x.1} := by
        simp [s, Measure.fst_apply (measurableSet_singleton x.1)]
      rw [hprod1, hprod2, hrest, mul_one, hs1, hs2]
    have hμ_pair : μpi (pairEvent p) = ∑' x : {x : α // x ∉ H}, Q.fst {x.1} * Q.fst {x.1} := by
      rw [hsplit, measure_iUnion hdisj hmeas_atom]
      exact tsum_congr hatom_eq
    have hreal_pair : μpi.real (pairEvent p) =
        ∑' x : {x : α // x ∉ H}, Q.fst.real {x.1} * Q.fst.real {x.1} := by
      rw [measureReal_def, hμ_pair,
        ENNReal.tsum_toReal_eq (fun x ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
          (measure_ne_top _ _))]
      exact tsum_congr fun x ↦ by rw [ENNReal.toReal_mul]; rfl
    obtain ⟨_, hsum_fst, hreal_Hc⟩ := tsum_singleton_eq_measureReal_compl Q.fst H
    have hsum_bd : Summable (fun x : {x : α // x ∉ H} ↦ b * Q.fst.real {x.1}) :=
      hsum_fst.mul_left b
    have hpt : ∀ x : {x : α // x ∉ H},
        Q.fst.real {x.1} * Q.fst.real {x.1} ≤ b * Q.fst.real {x.1} := fun x ↦
      mul_le_mul_of_nonneg_right (hbound x.1 x.2) measureReal_nonneg
    have hsum_sq :
        Summable (fun x : {x : α // x ∉ H} ↦ Q.fst.real {x.1} * Q.fst.real {x.1}) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
        hpt hsum_bd
    rw [hreal_pair]
    calc
      ∑' x : {x : α // x ∉ H}, Q.fst.real {x.1} * Q.fst.real {x.1}
          ≤ ∑' x : {x : α // x ∉ H}, b * Q.fst.real {x.1} :=
            hsum_sq.tsum_le_tsum hpt hsum_bd
      _ = b * ∑' x : {x : α // x ∉ H}, Q.fst.real {x.1} := tsum_mul_left
      _ = b * Q.fst.real Hᶜ := by rw [← hreal_Hc]
  calc
    μpi.real {S | ¬ PureSample H S}
        ≤ ∑ p ∈ pairs, μpi.real (pairEvent p) := hunion
    _ ≤ ∑ _ ∈ pairs, (b * Q.fst.real Hᶜ) := Finset.sum_le_sum hpair_le
    _ = (pairs.card : ℝ) * (b * Q.fst.real Hᶜ) := by simp
    _ ≤ ((N : ℝ) ^ 2 / 2) * (b * Q.fst.real Hᶜ) :=
          mul_le_mul_of_nonneg_right pair_filter_card_le
            (mul_nonneg hb measureReal_nonneg)

/-- If every positive atom of `Q.fst` has mass at least `1 / M`, any valid empirical lower bound
`B` exceeds the `M`-point uniform ceiling `(1 / M) * f M + (1 - 1 / M) * f 0` with probability
at most `δ`. -/
theorem compl_small_le_of_fst_min {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (B : EmpiricalJointType α β → ℝ → ℝ) {δ : ℝ} {M N : ℕ} (hM : 1 ≤ M)
    (hB : ∀ (Q : Measure (α × β)) [IsProbabilityMeasure Q],
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real
        {S | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q})
    (Q : Measure (α × β)) [IsProbabilityMeasure Q]
    (hmin : ∀ x : α, Q.fst {x} ≠ 0 → (1 : ℝ) / M ≤ Q.fst.real {x}) :
    (Measure.pi fun _ : Fin N ↦ Q).real
        {S | B (empiricalJointType S) δ ≤
          (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0}ᶜ ≤ δ := by
  let C : ℝ := (1 / (M : ℝ)) * f M + (1 - 1 / (M : ℝ)) * f 0
  let Small : Set (Fin N → α × β) := {S | B (empiricalJointType S) δ ≤ C}
  have hC_nn : 0 ≤ C := ceiling_nonneg hf hf1 hM
  have hfmi_le : fMutualInfo f Q ≤ ENNReal.ofReal C :=
    fMutualInfo_le_of_forall_fst_singleton_ge hf hf1 hcont0
      (lt_of_lt_of_le Nat.zero_lt_one hM) Q hmin
  have hsub :
      {S : Fin N → α × β | ENNReal.ofReal (B (empiricalJointType S) δ) ≤ fMutualInfo f Q}
        ⊆ Small := by
    intro S hS
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp (hS.trans hfmi_le)
  have hsmall : 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ Q).real Small :=
    (hB Q).trans (measureReal_mono hsub (measure_ne_top _ _))
  rw [probReal_compl_eq_one_sub (measurableSet_of_countable Small)]
  linarith

end Papers.arxiv_2508_05469
