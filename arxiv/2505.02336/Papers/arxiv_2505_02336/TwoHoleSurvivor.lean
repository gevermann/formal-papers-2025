module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02336.Symbolic

import Mathlib.Data.Nat.Log

/-!
# Two-Hole Moving-Hole Survivor Sets and Moran Dimension Lower Bounds

Symbolic, geometric, and open/closed dynamical survivor sets avoiding two moving length-`m` blocks
at every shift step for base-`b` expansions (`arXiv:2505.02336`), together with countable
`b`-adic-rational symmetric-difference equivalences, periodic-block Moran subsets of exact
Hausdorff dimension `1 - ℓ / q`, and the quantitative two-hole Hausdorff-dimension lower bound.

## Main declarations

* Two-hole survivor sets & non-vacuity witnesses:
  `MovingHole.twoHoleSymbolicSurvivor`, `MovingHole.twoHoleSurvivorSet`,
  `MovingHole.twoHoleDynSurvivorSet`, `MovingHole.twoHoleClosedDynSurvivorSet`,
  `MovingHole.twoHoleSymbolicSurvivor_nonempty`,
  `MovingHole.exists_not_mem_twoHoleSymbolicSurvivor`,
  `MovingHole.twoHoleSurvivorSet_nonempty`,
  `MovingHole.exists_mem_Ico_not_mem_twoHoleSurvivorSet`.
* Countable symmetric-difference & Hausdorff-dimension equivalences:
  `MovingHole.countable_symmDiff_twoHoleSurvivorSet_twoHoleClosedDynSurvivorSet`,
  `MovingHole.countable_symmDiff_twoHoleSurvivorSet_twoHoleDynSurvivorSet`,
  `MovingHole.dimH_twoHoleClosedDynSurvivorSet_eq`,
  `MovingHole.dimH_twoHoleDynSurvivorSet_eq`.
* Periodic-block Moran sets & quantitative two-hole lower bound:
  `MovingHole.periodicBlockCylinder`, `MovingHole.dimH_image_baseProj_periodicBlockCylinder`,
  `MovingHole.le_dimH_twoHoleSurvivorSet`, `MovingHole.le_dimH_twoHoleClosedDynSurvivorSet`,
  `MovingHole.le_dimH_twoHoleDynSurvivorSet`, `MovingHole.tendsto_twoHoleLowerBound_atTop`,
  `MovingHole.eq_one_of_twoHoleLowerBound_le_dimH`,
  `MovingHole.subset_Ico_basicInterval_union`,
  `MovingHole.exists_two_basicIntervals_cover_of_diam_lt`.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  - Lemma `\label{lem:notsharplowerbound}` and Equation `\label{eq:construt-subset}`:
    `MovingHole.twoHoleSymbolicSurvivor`, `MovingHole.twoHoleSurvivorSet`,
    `MovingHole.periodicBlockCylinder`, `MovingHole.dimH_image_baseProj_periodicBlockCylinder`,
    `MovingHole.le_dimH_twoHoleSurvivorSet`, `MovingHole.tendsto_twoHoleLowerBound_atTop`,
    `MovingHole.eq_one_of_twoHoleLowerBound_le_dimH`.
  - Equation `\label{eq:dec3-4}` and surrounding countable-difference equivalence:
    `MovingHole.twoHoleDynSurvivorSet`, `MovingHole.twoHoleClosedDynSurvivorSet`,
    `MovingHole.countable_symmDiff_twoHoleSurvivorSet_twoHoleClosedDynSurvivorSet`,
    `MovingHole.countable_symmDiff_twoHoleSurvivorSet_twoHoleDynSurvivorSet`,
    `MovingHole.dimH_twoHoleClosedDynSurvivorSet_eq`,
    `MovingHole.dimH_twoHoleDynSurvivorSet_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Topology

namespace MovingHole

/-! ### 1. Symbolic, geometric, and dynamical two-hole survivor sets -/

section TwoHoleDefs

/-- Symbolic two-hole survivor set of sequences in `ℕ → Fin b` avoiding both `ω k` and `τ k` at
every shift position `k`. -/
def twoHoleSymbolicSurvivor {b m : ℕ} (ω τ : ℕ → Fin m → Fin b) : Set (ℕ → Fin b) :=
  {d | ∀ k : ℕ, subword d k m ≠ ω k ∧ subword d k m ≠ τ k}

theorem twoHoleSymbolicSurvivor_def {b m : ℕ} (ω τ : ℕ → Fin m → Fin b) :
    twoHoleSymbolicSurvivor ω τ = {d | ∀ k : ℕ, subword d k m ≠ ω k ∧ subword d k m ≠ τ k} := rfl

@[simp, grind =]
theorem mem_twoHoleSymbolicSurvivor_iff {b m : ℕ} (ω τ : ℕ → Fin m → Fin b) (d : ℕ → Fin b) :
    d ∈ twoHoleSymbolicSurvivor ω τ ↔ ∀ k : ℕ, subword d k m ≠ ω k ∧ subword d k m ≠ τ k :=
  Iff.rfl

/-- `twoHoleSymbolicSurvivor ω τ` equals the intersection of `symbolicSurvivor ω` and
`symbolicSurvivor τ`. -/
theorem twoHoleSymbolicSurvivor_eq_inter {b m : ℕ} (ω τ : ℕ → Fin m → Fin b) :
    twoHoleSymbolicSurvivor ω τ = symbolicSurvivor ω ∩ symbolicSurvivor τ := by
  ext d
  simp only [mem_twoHoleSymbolicSurvivor_iff, mem_inter_iff, mem_symbolicSurvivor_iff, forall_and]

/-- Geometric two-hole survivor set `K^{ω,τ} = π_b(twoHoleSymbolicSurvivor ω τ)`. -/
noncomputable def twoHoleSurvivorSet (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) : Set ℝ :=
  baseProj b '' twoHoleSymbolicSurvivor ω τ

theorem twoHoleSurvivorSet_def (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) :
    twoHoleSurvivorSet b ω τ = baseProj b '' twoHoleSymbolicSurvivor ω τ := rfl

@[simp, grind =]
theorem mem_twoHoleSurvivorSet_iff (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) (x : ℝ) :
    x ∈ twoHoleSurvivorSet b ω τ ↔ ∃ d ∈ twoHoleSymbolicSurvivor ω τ, baseProj b d = x :=
  Iff.rfl

/-- Every point of `twoHoleSurvivorSet b ω τ` lies in `Set.Icc (0 : ℝ) 1`. -/
theorem twoHoleSurvivorSet_subset_Icc (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) :
    twoHoleSurvivorSet b ω τ ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro _ ⟨d, -, rfl⟩
  exact baseProj_mem_Icc b d

/-- Open-interior dynamical two-hole survivor set in `[0, 1)` whose `timesModOne b` orbit avoids
`interior (basicInterval b (ω k))` and `interior (basicInterval b (τ k))` at every step `k`. -/
noncomputable def twoHoleDynSurvivorSet (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ,
    (timesModOne b)^[k] x ∉ interior (basicInterval b (ω k)) ∧
      (timesModOne b)^[k] x ∉ interior (basicInterval b (τ k))}

theorem twoHoleDynSurvivorSet_def (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) :
    twoHoleDynSurvivorSet b ω τ = {x ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ,
      (timesModOne b)^[k] x ∉ interior (basicInterval b (ω k)) ∧
        (timesModOne b)^[k] x ∉ interior (basicInterval b (τ k))} := rfl

@[simp, grind =]
theorem mem_twoHoleDynSurvivorSet_iff (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) (x : ℝ) :
    x ∈ twoHoleDynSurvivorSet b ω τ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k : ℕ,
      (timesModOne b)^[k] x ∉ interior (basicInterval b (ω k)) ∧
        (timesModOne b)^[k] x ∉ interior (basicInterval b (τ k)) := Iff.rfl

/-- `twoHoleDynSurvivorSet b ω τ` equals the intersection of `dynSurvivorSet b ω` and
`dynSurvivorSet b τ`. -/
theorem twoHoleDynSurvivorSet_eq_inter (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) :
    twoHoleDynSurvivorSet b ω τ = dynSurvivorSet b ω ∩ dynSurvivorSet b τ := by
  ext x
  simp only [mem_twoHoleDynSurvivorSet_iff, mem_inter_iff, mem_dynSurvivorSet_iff]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨⟨hx, fun k ↦ (h k).1⟩, ⟨hx, fun k ↦ (h k).2⟩⟩,
    fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hx, fun k ↦ ⟨h1 k, h2 k⟩⟩⟩

/-- Closed-interval dynamical two-hole survivor set in `[0, 1)` whose `timesModOne b` orbit avoids
`basicInterval b (ω k) ∪ basicInterval b (τ k)` at every step `k`. -/
noncomputable def twoHoleClosedDynSurvivorSet (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ,
    (timesModOne b)^[k] x ∉ basicInterval b (ω k) ∪ basicInterval b (τ k)}

theorem twoHoleClosedDynSurvivorSet_def (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) :
    twoHoleClosedDynSurvivorSet b ω τ = {x ∈ Set.Ico (0 : ℝ) 1 | ∀ k : ℕ,
      (timesModOne b)^[k] x ∉ basicInterval b (ω k) ∪ basicInterval b (τ k)} := rfl

@[simp, grind =]
theorem mem_twoHoleClosedDynSurvivorSet_iff (b : ℕ) {m : ℕ} (ω τ : ℕ → Fin m → Fin b) (x : ℝ) :
    x ∈ twoHoleClosedDynSurvivorSet b ω τ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ k : ℕ,
      (timesModOne b)^[k] x ∉ basicInterval b (ω k) ∪ basicInterval b (τ k) := Iff.rfl

/-- `twoHoleClosedDynSurvivorSet b ω τ` is contained in `twoHoleDynSurvivorSet b ω τ`. -/
theorem twoHoleClosedDynSurvivorSet_subset_twoHoleDynSurvivorSet (b : ℕ) {m : ℕ}
    (ω τ : ℕ → Fin m → Fin b) :
    twoHoleClosedDynSurvivorSet b ω τ ⊆ twoHoleDynSurvivorSet b ω τ :=
  fun _ ⟨hx, havoid⟩ ↦ ⟨hx, fun k ↦ ⟨fun h ↦ havoid k (Or.inl (interior_subset h)),
    fun h ↦ havoid k (Or.inr (interior_subset h))⟩⟩

/-- Non-vacuity witness: for `3 ≤ b` and `1 ≤ m`, `twoHoleSymbolicSurvivor ω τ` is nonempty. -/
theorem twoHoleSymbolicSurvivor_nonempty {b m : ℕ} (hb : 3 ≤ b) (hm : 1 ≤ m)
    (ω τ : ℕ → Fin m → Fin b) : (twoHoleSymbolicSurvivor ω τ).Nonempty := by
  have hex : ∀ i : ℕ, ∃ a : Fin b, m ≤ i + 1 →
      a ≠ ω (i + 1 - m) ⟨m - 1, by omega⟩ ∧ a ≠ τ (i + 1 - m) ⟨m - 1, by omega⟩ := fun i ↦ by
    by_cases hmi : m ≤ i + 1
    · let a₁ := ω (i + 1 - m) ⟨m - 1, by omega⟩
      let a₂ := τ (i + 1 - m) ⟨m - 1, by omega⟩
      have hcard : 1 < (Finset.univ.erase a₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨a, ha₁, ha₂⟩ := Finset.exists_mem_ne hcard a₂
      exact ⟨a, fun _ ↦ ⟨(Finset.mem_erase.mp ha₁).1, ha₂⟩⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ absurd h hmi⟩
  choose d hd using hex
  refine ⟨d, fun k ↦ ⟨fun hω ↦ ?_, fun hτ ↦ ?_⟩⟩
  · have hv := congr_fun hω ⟨m - 1, by omega⟩; rw [subword_apply] at hv
    have hk := (hd (k + (m - 1)) (by omega)).1
    rw [show k + (m - 1) + 1 - m = k by omega] at hk; exact hk hv
  · have hv := congr_fun hτ ⟨m - 1, by omega⟩; rw [subword_apply] at hv
    have hk := (hd (k + (m - 1)) (by omega)).2
    rw [show k + (m - 1) + 1 - m = k by omega] at hk; exact hk hv

/-- Non-tautology witness on nontrivial alphabets (`2 ≤ b`): there exist constant hole sequences
and a digit sequence outside `twoHoleSymbolicSurvivor`. -/
theorem exists_not_mem_twoHoleSymbolicSurvivor {b m : ℕ} (hb : 2 ≤ b) :
    ∃ (ω τ : ℕ → Fin m → Fin b) (d : ℕ → Fin b), d ∉ twoHoleSymbolicSurvivor ω τ := by
  let z : Fin b := ⟨0, by omega⟩
  exact ⟨fun _ _ ↦ z, fun _ _ ↦ z, fun _ ↦ z, fun h ↦ (h 0).1 (by funext j; simp [z])⟩

/-- Geometric non-vacuity witness: for `3 ≤ b` and `1 ≤ m`, `twoHoleSurvivorSet b ω τ` is
nonempty. -/
theorem twoHoleSurvivorSet_nonempty {b m : ℕ} (hb : 3 ≤ b) (hm : 1 ≤ m)
    (ω τ : ℕ → Fin m → Fin b) : (twoHoleSurvivorSet b ω τ).Nonempty :=
  (twoHoleSymbolicSurvivor_nonempty hb hm ω τ).image (baseProj b)

/-- Geometric non-tautology witness: for `2 ≤ b`, there exist hole sequences `ω, τ` and a point
`x ∈ Set.Ico (0 : ℝ) 1` outside `twoHoleSurvivorSet b ω τ`. -/
theorem exists_mem_Ico_not_mem_twoHoleSurvivorSet {b m : ℕ} (hb : 2 ≤ b) :
    ∃ (ω τ : ℕ → Fin m → Fin b) (x : ℝ),
      x ∈ Set.Ico (0 : ℝ) 1 ∧ x ∉ twoHoleSurvivorSet b ω τ := by
  let z : Fin b := ⟨0, by omega⟩
  refine ⟨fun _ _ ↦ z, fun _ _ ↦ z, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
  rintro ⟨d, hd, hd0⟩
  refine (hd 0).1 ?_
  funext j
  rw [subword_apply, zero_add]
  apply Fin.ext
  by_contra hne
  have hdj_pos : 1 ≤ (d j.1).1 := Nat.one_le_iff_ne_zero.mpr hne
  have hdecomp := baseProj_eq_add_shift b d (j.1 + 1)
  have hble_pos : 0 < basicLeftEnd b (prefixWord (j.1 + 1) d) := by
    rw [basicLeftEnd_apply]
    refine Finset.sum_pos' (fun i _ ↦ by positivity) ⟨⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [prefixWord_apply]
    have h1 : (1 : ℝ) ≤ ((d j.1).1 : ℝ) := by exact_mod_cast hdj_pos
    exact div_pos (zero_lt_one.trans_le h1) (by positivity)
  have hshift_nn : 0 ≤ (((b : ℝ) ^ (j.1 + 1))⁻¹) * baseProj b (shift^[j.1 + 1] d) :=
    mul_nonneg (by positivity) (baseProj_mem_Icc b _).1
  linarith

end TwoHoleDefs

/-! ### 2. Countable symmetric differences and Hausdorff-dimension equality -/

section CountableSymmDiff

private noncomputable def badicRationals (b : ℕ) : Set ℝ :=
  ⋃ (n : ℕ) (z : ℤ), {(z : ℝ) / (b : ℝ) ^ n}

private lemma countable_badicRationals (b : ℕ) : (badicRationals b).Countable :=
  Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _

private lemma baseProj_shift_mem_Ioo_of_notMem_badicRationals {b : ℕ} (hb : 2 ≤ b)
    {d : ℕ → Fin b} (hnot : baseProj b d ∉ badicRationals b) (k : ℕ) :
    baseProj b (shift^[k] d) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hicc := baseProj_mem_Icc b (shift^[k] d)
  have heq := baseProj_eq_add_shift b d k
  refine ⟨lt_of_le_of_ne hicc.1 fun h0 ↦ hnot ?_, lt_of_le_of_ne hicc.2 fun h1 ↦ hnot ?_⟩
  · rw [← h0, mul_zero, add_zero, basicLeftEnd_eq_wordNatVal_div (by omega)] at heq
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨(wordNatVal (prefixWord k d) : ℤ), by simpa using heq⟩⟩
  · rw [h1, mul_one, basicLeftEnd_eq_wordNatVal_div (by omega), inv_eq_one_div, ← add_div] at heq
    exact mem_iUnion.mpr
      ⟨k, mem_iUnion.mpr ⟨(wordNatVal (prefixWord k d) : ℤ) + 1, by push_cast; simpa using heq⟩⟩

private lemma timesModOne_iterate_baseProj_of_notMem_badicRationals {b : ℕ} (hb : 2 ≤ b)
    {d : ℕ → Fin b} (hnot : baseProj b d ∉ badicRationals b) (k : ℕ) :
    (timesModOne b)^[k] (baseProj b d) = baseProj b (shift^[k] d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, timesModOne_apply]
    have hstep := baseProj_eq_add_shift b (shift^[k] d) 1
    have hsh : shift^[1] (shift^[k] d) = shift^[k + 1] d := funext fun i ↦ by
      simp only [shift_iterate_apply]; exact congrArg d (by omega)
    have hble : basicLeftEnd b (prefixWord 1 (shift^[k] d)) = ((d k).1 : ℝ) / (b : ℝ) := by
      simp [basicLeftEnd_apply, prefixWord_apply, shift_iterate_apply]
    rw [hsh, hble, pow_one] at hstep
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (b : ℝ) * baseProj b (shift^[k] d) =
        (((d k).1 : ℤ) : ℝ) + baseProj b (shift^[k + 1] d) := by
      rw [hstep, mul_add, mul_div_cancel₀ _ hb0, mul_inv_cancel_left₀ hb0]; push_cast; rfl
    rw [hmul, Int.fract_intCast_add]
    have hmem := baseProj_shift_mem_Ioo_of_notMem_badicRationals hb hnot (k + 1)
    exact Int.fract_eq_self.mpr ⟨hmem.1.le, hmem.2⟩

private lemma baseProj_shift_mem_interior_basicInterval {b m : ℕ} (hb : 2 ≤ b)
    {d : ℕ → Fin b} (hnot : baseProj b d ∉ badicRationals b) (k : ℕ) :
    baseProj b (shift^[k] d) ∈ interior (basicInterval b (subword d k m)) := by
  have hdecomp := baseProj_eq_add_shift b (shift^[k] d) m
  have hpref : prefixWord m (shift^[k] d) = subword d k m := funext fun j ↦ by
    simp [prefixWord_apply, shift_iterate_apply, subword_apply]
  have hsh : shift^[m] (shift^[k] d) = shift^[k + m] d := funext fun i ↦ by
    simp only [shift_iterate_apply]; exact congrArg d (by omega)
  rw [hpref, hsh] at hdecomp
  have hmem := baseProj_shift_mem_Ioo_of_notMem_badicRationals hb hnot (k + m)
  have hpow : (0 : ℝ) < ((b : ℝ) ^ m)⁻¹ := by positivity
  rw [interior_basicInterval, hdecomp]
  exact ⟨by linarith [mul_pos hpow hmem.1], by linarith [mul_lt_of_lt_one_right hpow hmem.2]⟩

private lemma twoHoleSurvivorSet_diff_subset_closed {b m : ℕ} (hb : 2 ≤ b)
    (ω τ : ℕ → Fin m → Fin b) :
    twoHoleSurvivorSet b ω τ \ badicRationals b ⊆ twoHoleClosedDynSurvivorSet b ω τ := by
  rintro x ⟨⟨d, hd, rfl⟩, hnot⟩
  have hxIoo := baseProj_shift_mem_Ioo_of_notMem_badicRationals hb hnot 0
  simp only [Function.iterate_zero, id_eq] at hxIoo
  refine ⟨⟨hxIoo.1.le, hxIoo.2⟩, fun k hmem ↦ ?_⟩
  rw [timesModOne_iterate_baseProj_of_notMem_badicRationals hb hnot k] at hmem
  have hint := baseProj_shift_mem_interior_basicInterval (m := m) hb hnot k
  rcases hmem with hω | hτ
  · exact (Set.disjoint_iff.mp (disjoint_interior_basicInterval_of_ne (by omega) (hd k).1))
      ⟨hint, hω⟩
  · exact (Set.disjoint_iff.mp (disjoint_interior_basicInterval_of_ne (by omega) (hd k).2))
      ⟨hint, hτ⟩

private lemma twoHoleDynSurvivorSet_diff_subset_survivor {b m : ℕ} (hb : 2 ≤ b)
    (ω τ : ℕ → Fin m → Fin b) :
    twoHoleDynSurvivorSet b ω τ \ badicRationals b ⊆ twoHoleSurvivorSet b ω τ := by
  rintro x ⟨⟨hxIco, hdyn⟩, hnot⟩
  have hx_cyl : x ∈ baseProj b '' {d : ℕ → Fin b | prefixWord 0 d = Fin.elim0} := by
    rw [image_baseProj_cylinder_eq_basicInterval hb Fin.elim0, basicInterval_def]
    simpa [basicLeftEnd_apply] using Ico_subset_Icc_self hxIco
  obtain ⟨d, -, rfl⟩ := hx_cyl
  refine ⟨d, fun k ↦ ⟨fun hω ↦ (hdyn k).1 ?_, fun hτ ↦ (hdyn k).2 ?_⟩, rfl⟩
  · rw [timesModOne_iterate_baseProj_of_notMem_badicRationals hb hnot k, ← hω]
    exact baseProj_shift_mem_interior_basicInterval hb hnot k
  · rw [timesModOne_iterate_baseProj_of_notMem_badicRationals hb hnot k, ← hτ]
    exact baseProj_shift_mem_interior_basicInterval hb hnot k

/-- For `2 ≤ b`, `twoHoleSurvivorSet b ω τ` and `twoHoleClosedDynSurvivorSet b ω τ` differ by at
most a countable set of `b`-adic rationals. -/
theorem countable_symmDiff_twoHoleSurvivorSet_twoHoleClosedDynSurvivorSet {b m : ℕ} (hb : 2 ≤ b)
    (ω τ : ℕ → Fin m → Fin b) :
    (symmDiff (twoHoleSurvivorSet b ω τ) (twoHoleClosedDynSurvivorSet b ω τ)).Countable := by
  refine (countable_badicRationals b).mono fun x hx ↦ ?_
  by_contra hnot
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · exact hx2 (twoHoleSurvivorSet_diff_subset_closed hb ω τ ⟨hx1, hnot⟩)
  · exact hx2 (twoHoleDynSurvivorSet_diff_subset_survivor hb ω τ
      ⟨twoHoleClosedDynSurvivorSet_subset_twoHoleDynSurvivorSet b ω τ hx1, hnot⟩)

/-- For `2 ≤ b`, `twoHoleSurvivorSet b ω τ` and `twoHoleDynSurvivorSet b ω τ` differ by at most a
countable set of `b`-adic rationals. -/
theorem countable_symmDiff_twoHoleSurvivorSet_twoHoleDynSurvivorSet {b m : ℕ} (hb : 2 ≤ b)
    (ω τ : ℕ → Fin m → Fin b) :
    (symmDiff (twoHoleSurvivorSet b ω τ) (twoHoleDynSurvivorSet b ω τ)).Countable := by
  refine (countable_badicRationals b).mono fun x hx ↦ ?_
  by_contra hnot
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · exact hx2 (twoHoleClosedDynSurvivorSet_subset_twoHoleDynSurvivorSet b ω τ
      (twoHoleSurvivorSet_diff_subset_closed hb ω τ ⟨hx1, hnot⟩))
  · exact hx2 (twoHoleDynSurvivorSet_diff_subset_survivor hb ω τ ⟨hx1, hnot⟩)

private lemma dimH_eq_of_countable_symmDiff {A B : Set ℝ} (h : (symmDiff A B).Countable) :
    dimH A = dimH B := by
  have hAB : dimH (A \ B) = 0 := (h.mono fun _ hx ↦ Or.inl hx).dimH_zero
  have hBA : dimH (B \ A) = 0 := (h.mono fun _ hx ↦ Or.inr hx).dimH_zero
  refine le_antisymm ?_ ?_
  · calc dimH A ≤ dimH ((A \ B) ∪ B) := dimH_mono fun x hx ↦ by
          by_cases hxB : x ∈ B; exacts [Or.inr hxB, Or.inl ⟨hx, hxB⟩]
      _ = max (dimH (A \ B)) (dimH B) := dimH_union _ _
      _ = dimH B := by rw [hAB, zero_max]
  · calc dimH B ≤ dimH ((B \ A) ∪ A) := dimH_mono fun x hx ↦ by
          by_cases hxA : x ∈ A; exacts [Or.inr hxA, Or.inl ⟨hx, hxA⟩]
      _ = max (dimH (B \ A)) (dimH A) := dimH_union _ _
      _ = dimH A := by rw [hBA, zero_max]

/-- For `2 ≤ b`, `twoHoleClosedDynSurvivorSet b ω τ` and `twoHoleSurvivorSet b ω τ` have equal
Hausdorff dimension. -/
theorem dimH_twoHoleClosedDynSurvivorSet_eq {b m : ℕ} (hb : 2 ≤ b) (ω τ : ℕ → Fin m → Fin b) :
    dimH (twoHoleClosedDynSurvivorSet b ω τ) = dimH (twoHoleSurvivorSet b ω τ) :=
  (dimH_eq_of_countable_symmDiff
    (countable_symmDiff_twoHoleSurvivorSet_twoHoleClosedDynSurvivorSet hb ω τ)).symm

/-- For `2 ≤ b`, `twoHoleDynSurvivorSet b ω τ` and `twoHoleSurvivorSet b ω τ` have equal
Hausdorff dimension. -/
theorem dimH_twoHoleDynSurvivorSet_eq {b m : ℕ} (hb : 2 ≤ b) (ω τ : ℕ → Fin m → Fin b) :
    dimH (twoHoleDynSurvivorSet b ω τ) = dimH (twoHoleSurvivorSet b ω τ) :=
  (dimH_eq_of_countable_symmDiff
    (countable_symmDiff_twoHoleSurvivorSet_twoHoleDynSurvivorSet hb ω τ)).symm

end CountableSymmDiff

/-! ### 3. Periodic-block Moran subsets and quantitative two-hole Hausdorff-dimension bound -/

section MoranLowerBound

/-- Symbolic periodic-block Moran cylinder `Λ` consisting of digit sequences `c : ℕ → Fin b` whose
length-`ℓ` subword starting at `(j + 1) * q` equals `w j` for every `j : ℕ`. -/
def periodicBlockCylinder {b : ℕ} (q ℓ : ℕ) (w : ℕ → Fin ℓ → Fin b) : Set (ℕ → Fin b) :=
  {c | ∀ j : ℕ, subword c ((j + 1) * q) ℓ = w j}

theorem periodicBlockCylinder_def {b : ℕ} (q ℓ : ℕ) (w : ℕ → Fin ℓ → Fin b) :
    periodicBlockCylinder q ℓ w = {c | ∀ j : ℕ, subword c ((j + 1) * q) ℓ = w j} := rfl

@[simp, grind =]
theorem mem_periodicBlockCylinder_iff {b : ℕ} (q ℓ : ℕ) (w : ℕ → Fin ℓ → Fin b) (c : ℕ → Fin b) :
    c ∈ periodicBlockCylinder q ℓ w ↔ ∀ j : ℕ, subword c ((j + 1) * q) ℓ = w j := Iff.rfl

private lemma two_mul_succ_add_one_lt_three_pow {r : ℕ} (hr : 4 ≤ r) :
    2 * (r + 1) + 1 < 3 ^ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hpow : 3 ^ (4 + (d + 1)) = 3 * 3 ^ (4 + d) := by rw [← Nat.add_assoc, pow_succ']
    omega

private lemma exists_inv_pow_bracket_base {B : ℕ} (hB : 2 ≤ B) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ N : ℕ, (((B : ℝ) ^ (N + 1))⁻¹ ≤ r) ∧ r < ((B : ℝ) ^ N)⁻¹ := by
  classical
  have hB_inv_lt1 : (B : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < B))
  have hlim : Tendsto (fun N : ℕ ↦ ((B : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hB_inv_lt1
  have hex : ∃ K : ℕ, ((B : ℝ) ^ K)⁻¹ ≤ r :=
    let ⟨K, hK⟩ := (hlim.eventually (gt_mem_nhds hr0)).exists; ⟨K, hK.le⟩
  let K : ℕ := Nat.find hex
  have hK_le : ((B : ℝ) ^ K)⁻¹ ≤ r := Nat.find_spec hex
  have hK_pos : 1 ≤ K := by
    by_contra! h0
    have hK0 : K = 0 := by omega
    rw [hK0, pow_zero, inv_one] at hK_le; linarith
  exact ⟨K - 1, by rw [Nat.sub_add_cancel hK_pos]; exact hK_le,
    not_le.mp (Nat.find_min hex (by omega))⟩

private lemma exists_thickening_rpow_le {d η B s : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (hB : 0 < B) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ (ρ : ℝ) ≤ B ∧ (d + 2 * (ρ : ℝ)) ^ s ≤ d ^ s + η := by
  have hcont : ContinuousAt (fun x : ℝ ↦ (d + 2 * x) ^ s) 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr hs).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη
  let ρr : ℝ := min (δ / 2) B
  have hρr : 0 < ρr := lt_min (half_pos hδ_pos) hB
  refine ⟨Real.toNNReal ρr, Real.toNNReal_pos.mpr hρr,
    by rw [Real.coe_toNNReal _ hρr.le]; exact min_le_right _ _, ?_⟩
  rw [Real.coe_toNNReal _ hρr.le]
  have hd0 := hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρr]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  rw [mul_zero, add_zero, Real.dist_eq, abs_lt] at hd0; linarith [hd0.2]

private def moranSeqEmbed {b q ℓ : ℕ} (hq : 0 < q) (fixedDigit : ℕ → Fin ℓ → Fin b)
    (f : ℕ → Fin (q - ℓ) → Fin b) (n : ℕ) : Fin b :=
  if h : n % q < ℓ then fixedDigit (n / q) ⟨n % q, h⟩
  else f (n / q) ⟨n % q - ℓ, by have := Nat.mod_lt n hq; omega⟩

private def moranWordEmbed {b q ℓ N : ℕ} (hq : 0 < q) (fixedDigit : ℕ → Fin ℓ → Fin b)
    (g : Fin N → Fin (q - ℓ) → Fin b) (i : Fin (N * q)) : Fin b :=
  if h : i.1 % q < ℓ then fixedDigit (i.1 / q) ⟨i.1 % q, h⟩
  else g ⟨i.1 / q, (Nat.div_lt_iff_lt_mul hq).mpr i.2⟩
    ⟨i.1 % q - ℓ, by have := Nat.mod_lt i.1 hq; omega⟩

private lemma moranWordEmbed_injective {b q ℓ N : ℕ} (hq : 0 < q) (hℓq : ℓ < q)
    (fixedDigit : ℕ → Fin ℓ → Fin b) :
    Function.Injective (moranWordEmbed hq fixedDigit (N := N)) := by
  intro g₁ g₂ h; funext p r
  have hmod : (p.1 * q + (ℓ + r.1)) % q = ℓ + r.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv : (p.1 * q + (ℓ + r.1)) / q = p.1 := by
    rw [mul_comm p.1 q, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hbound : p.1 * q + (ℓ + r.1) < N * q :=
    calc p.1 * q + (ℓ + r.1) < p.1 * q + q := by omega
      _ = (p.1 + 1) * q := by ring
      _ ≤ N * q := Nat.mul_le_mul_right q p.2
  have hv := congr_fun h ⟨p.1 * q + (ℓ + r.1), hbound⟩
  dsimp only [moranWordEmbed] at hv
  simp only [hmod, show ¬ (ℓ + r.1 < ℓ) by omega, ↓reduceDIte] at hv
  have hp_eq : (⟨(p.1 * q + (ℓ + r.1)) / q,
      (Nat.div_lt_iff_lt_mul hq).mpr hbound⟩ : Fin N) = p := Fin.ext hdiv
  have hr_eq : (⟨ℓ + r.1 - ℓ, by
      have := Nat.mod_lt (p.1 * q + (ℓ + r.1)) hq; omega⟩ : Fin (q - ℓ)) = r :=
    Fin.ext (by dsimp; omega)
  simpa only [hp_eq, hr_eq] using hv

private lemma sum_inv_pow_moranBlock_cover {b q ℓ : ℕ} (hb : 3 ≤ b) (hℓq : ℓ < q)
    (fixedDigit : ℕ → Fin ℓ → Fin b) {I : Finset ℕ} {U : ℕ → Set ℝ} {Nn : ℕ → ℕ}
    (hcov : Set.range (baseProj b ∘ moranSeqEmbed (by omega : 0 < q) fixedDigit) ⊆ ⋃ n ∈ I, U n)
    (hdiam : ∀ n ∈ I, ∀ x ∈ U n, ∀ y ∈ U n, dist x y < (((b : ℝ) ^ q) ^ Nn n)⁻¹) :
    1 ≤ ∑ n ∈ I, 2 * (((b : ℝ) ^ (q - ℓ)) ^ Nn n)⁻¹ := by
  classical
  have hq_pos : 0 < q := by omega
  let S : ∀ n : ℕ, Finset (Fin (Nn n) → Fin (q - ℓ) → Fin b) := fun n ↦
    Finset.univ.filter fun g₀ ↦
      (U n ∩ basicInterval b (moranWordEmbed hq_pos fixedDigit g₀)).Nonempty
  have hS_card : ∀ n ∈ I, (S n).card ≤ 2 := fun n hnI ↦ by
    have hinj_le : (S n).card ≤
        (Finset.univ.filter fun w : Fin (Nn n * q) → Fin b ↦
          (U n ∩ basicInterval b w).Nonempty).card := by
      refine Finset.card_le_card_of_injOn (moranWordEmbed hq_pos fixedDigit) (fun g₀ hg₀ ↦ ?_)
        fun g₁ _ g₂ _ h ↦ moranWordEmbed_injective hq_pos hℓq fixedDigit h
      rw [Finset.mem_coe, Finset.mem_filter] at hg₀ ⊢
      exact ⟨Finset.mem_univ _, hg₀.2⟩
    refine hinj_le.trans (card_filter_inter_basicInterval_le_two (by omega) (U n)
      fun x hx y hy ↦ ?_)
    simpa only [pow_mul, mul_comm (Nn n) q] using hdiam n hnI x hx y hy
  let Nmax : ℕ := I.sup Nn
  have hNn_le : ∀ n ∈ I, Nn n ≤ Nmax := fun n hn ↦ Finset.le_sup hn
  let fiber : ∀ n : ℕ, (Fin (Nn n) → Fin (q - ℓ) → Fin b) →
      Finset (Fin Nmax → Fin (q - ℓ) → Fin b) := fun n g₀ ↦
    Finset.univ.filter fun g ↦ ∀ (p : Fin (Nn n)) (hp : p.1 < Nmax), g ⟨p.1, hp⟩ = g₀ p
  have huniv_sub : (Finset.univ : Finset (Fin Nmax → Fin (q - ℓ) → Fin b)) ⊆
      I.biUnion fun n ↦ (S n).biUnion (fiber n) := by
    intro g _
    let f : ℕ → Fin (q - ℓ) → Fin b := fun p ↦
      if hp : p < Nmax then g ⟨p, hp⟩ else fun _ ↦ ⟨0, by omega⟩
    obtain ⟨n, hnI, hyU⟩ := mem_iUnion₂.mp (hcov ⟨f, rfl⟩)
    have hle := hNn_le n hnI
    let g₀ : Fin (Nn n) → Fin (q - ℓ) → Fin b := fun p ↦ g ⟨p.1, p.2.trans_le hle⟩
    have hpre : prefixWord (Nn n * q) (moranSeqEmbed hq_pos fixedDigit f) =
        moranWordEmbed hq_pos fixedDigit g₀ := by
      ext i; rw [prefixWord_apply]; dsimp only [moranSeqEmbed, moranWordEmbed, g₀]
      split_ifs with hmod
      · rfl
      · simp [f, ((Nat.div_lt_iff_lt_mul hq_pos).mpr i.2).trans_le hle]
    have hg₀S : g₀ ∈ S n := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, baseProj b (moranSeqEmbed hq_pos fixedDigit f), hyU,
        hpre ▸ baseProj_mem_basicInterval b (moranSeqEmbed hq_pos fixedDigit f) (Nn n * q)⟩
    exact Finset.mem_biUnion.mpr ⟨n, hnI, Finset.mem_biUnion.mpr ⟨g₀, hg₀S,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩⟩⟩
  have hfiber_card : ∀ n ∈ I, ∀ g₀ ∈ S n,
      (fiber n g₀).card ≤ (b ^ (q - ℓ)) ^ (Nmax - Nn n) := fun n hnI g₀ _ ↦ by
    have hle := hNn_le n hnI
    let glue : (Fin (Nmax - Nn n) → Fin (q - ℓ) → Fin b) →
        (Fin Nmax → Fin (q - ℓ) → Fin b) := fun e p ↦
      if hp : p.1 < Nn n then g₀ ⟨p.1, hp⟩ else e ⟨p.1 - Nn n, by omega⟩
    have hsub_img : fiber n g₀ ⊆ Finset.univ.image glue := fun g hg ↦ by
      have hg_prop := (Finset.mem_filter.mp hg).2
      refine Finset.mem_image.mpr ⟨fun j ↦ g ⟨Nn n + j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      funext p r; dsimp only [glue]; split_ifs with hp
      · exact (congr_fun (hg_prop ⟨p.1, hp⟩ p.2) r).symm
      · exact congr_fun (congrArg g (Fin.ext (by dsimp; omega))) r
    calc (fiber n g₀).card ≤ (Finset.univ.image glue).card := Finset.card_le_card hsub_img
      _ ≤ (Finset.univ : Finset (Fin (Nmax - Nn n) → Fin (q - ℓ) → Fin b)).card :=
          Finset.card_image_le
      _ = (b ^ (q - ℓ)) ^ (Nmax - Nn n) := by simp
  have hcard_nat : (b ^ (q - ℓ)) ^ Nmax ≤ ∑ n ∈ I, 2 * (b ^ (q - ℓ)) ^ (Nmax - Nn n) :=
    calc (b ^ (q - ℓ)) ^ Nmax
        = (Finset.univ : Finset (Fin Nmax → Fin (q - ℓ) → Fin b)).card := by simp
      _ ≤ (I.biUnion fun n ↦ (S n).biUnion (fiber n)).card := Finset.card_le_card huniv_sub
      _ ≤ ∑ n ∈ I, ((S n).biUnion (fiber n)).card := Finset.card_biUnion_le
      _ ≤ ∑ n ∈ I, ∑ g₀ ∈ S n, (fiber n g₀).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ n ∈ I, ∑ _g₀ ∈ S n, (b ^ (q - ℓ)) ^ (Nmax - Nn n) :=
          Finset.sum_le_sum fun n hnI ↦ Finset.sum_le_sum (hfiber_card n hnI)
      _ ≤ ∑ n ∈ I, 2 * (b ^ (q - ℓ)) ^ (Nmax - Nn n) :=
          Finset.sum_le_sum fun n hnI ↦ by
            rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hS_card n hnI)
  let B_free : ℝ := (b : ℝ) ^ (q - ℓ)
  have hBf_pos : 0 < B_free := by dsimp only [B_free]; positivity
  have hcard_real : B_free ^ Nmax ≤ ∑ n ∈ I, 2 * B_free ^ (Nmax - Nn n) := by
    dsimp only [B_free]; exact_mod_cast hcard_nat
  have hdiv := (div_le_div_iff_of_pos_right (pow_pos hBf_pos Nmax)).mpr hcard_real
  rw [div_self (pow_pos hBf_pos Nmax).ne', Finset.sum_div] at hdiv
  refine hdiv.trans_eq (Finset.sum_congr rfl fun n hnI ↦ ?_)
  rw [show B_free ^ Nmax = B_free ^ (Nmax - Nn n) * B_free ^ (Nn n) by
    rw [← pow_add, Nat.sub_add_cancel (hNn_le n hnI)]]
  change _ = 2 * (B_free ^ Nn n)⁻¹
  field_simp [hBf_pos.ne']

private lemma le_dimH_range_moranBlock {b q ℓ : ℕ} (hb : 3 ≤ b) (hℓq : ℓ < q)
    (fixedDigit : ℕ → Fin ℓ → Fin b) :
    ENNReal.ofReal (1 - (ℓ : ℝ) / (q : ℝ)) ≤
      dimH (Set.range (baseProj b ∘ moranSeqEmbed (by omega : 0 < q) fixedDigit)) := by
  classical
  have hq_pos : 0 < q := by omega
  have hb_pos : (0 : ℝ) < b := by positivity
  let s : ℝ := 1 - (ℓ : ℝ) / (q : ℝ)
  have hs_pos : 0 < s := by
    dsimp only [s]; rw [sub_pos, div_lt_one (by exact_mod_cast hq_pos)]; exact_mod_cast hℓq
  have hbsq : ((b : ℝ) ^ q) ^ s = (b : ℝ) ^ (q - ℓ) := by
    rw [← Real.rpow_natCast (b : ℝ) q, ← Real.rpow_mul hb_pos.le]
    have hmul : (q : ℝ) * s = ((q - ℓ : ℕ) : ℝ) := by
      dsimp only [s]
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      rw [Nat.cast_sub hℓq.le]; field_simp [hq0]
    rw [hmul, Real.rpow_natCast]
  let K₀ : Set ℝ := Set.range (baseProj b ∘ moranSeqEmbed hq_pos fixedDigit)
  have hcont_embed : Continuous (moranSeqEmbed hq_pos fixedDigit) := continuous_pi fun n ↦ by
    dsimp only [moranSeqEmbed]; split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp (continuous_apply _)
  have hK₀_comp : IsCompact K₀ := isCompact_range ((continuous_baseProj b).comp hcont_embed)
  let B_free : ℝ := (b : ℝ) ^ (q - ℓ)
  have hBf_pos : 0 < B_free := by dsimp only [B_free]; positivity
  let C₀ : ℝ := (2 * B_free)⁻¹
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  suffices hmeas : ENNReal.ofReal (C₀ / 2) ≤ μH[s] K₀ by
    let d : ℝ≥0 := Real.toNNReal s
    have hd_coe : (d : ℝ) = s := Real.coe_toNNReal s hs_pos.le
    have hne : μH[(d : ℝ)] K₀ ≠ 0 := by
      rw [hd_coe]; exact ((ENNReal.ofReal_pos.mpr (half_pos hC₀_pos)).trans_le hmeas).ne'
    have hle := le_dimH_of_hausdorffMeasure_ne_zero hne
    rwa [← ENNReal.ofReal_coe_nnreal, hd_coe] at hle
  rw [Measure.hausdorffMeasure_apply]
  let r_init : ℝ := ((b : ℝ) ^ q)⁻¹
  have hr_init_pos : 0 < r_init := by dsimp only [r_init]; positivity
  have hr_init_le : r_init ≤ 1 / 3 := by
    dsimp only [r_init]; rw [one_div]; exact inv_anti₀ (by norm_num) (calc
      (3 : ℝ) ≤ (b : ℝ) ^ 1 := by rw [pow_one]; exact_mod_cast hb
      _ ≤ (b : ℝ) ^ q := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hq_pos)
  refine le_iSup₂_of_le (ENNReal.ofReal r_init) (ENNReal.ofReal_pos.mpr hr_init_pos)
    (le_iInf₂ fun u hK₀u ↦ le_iInf fun hu_diam ↦ ?_)
  by_contra! hsum_lt
  let d : ℕ → ℝ := fun n ↦ (ediam (u n)).toReal
  have hd_nn : ∀ n, 0 ≤ d n := fun _ ↦ ENNReal.toReal_nonneg
  have hd_le : ∀ n, d n ≤ r_init := fun n ↦
    ENNReal.toReal_le_of_le_ofReal hr_init_pos.le (hu_diam n)
  choose ρn hρn_pos hρn_le hρn_pow using fun n : ℕ ↦ exists_thickening_rpow_le (d := d n) hs_pos.le
    (show 0 < (C₀ / 2) * (1 / 2 : ℝ) ^ (n + 1) by positivity) (show 0 < r_init / 4 by positivity)
  let U : ℕ → Set ℝ := fun n ↦ thickening (ρn n : ℝ) (u n)
  have hU_cov : K₀ ⊆ ⋃ n, U n := fun y hy ↦ let ⟨n, hn⟩ := mem_iUnion.mp (hK₀u hy)
    mem_iUnion.mpr ⟨n, self_subset_thickening (NNReal.coe_pos.mpr (hρn_pos n)) _ hn⟩
  obtain ⟨I₀, hI₀⟩ := hK₀_comp.elim_finite_subcover U (fun _ ↦ isOpen_thickening) hU_cov
  let I : Finset ℕ := I₀.filter fun n ↦ (K₀ ∩ U n).Nonempty
  have hI_cov : K₀ ⊆ ⋃ n ∈ I, U n := fun y hy ↦ let ⟨n, hnI₀, hyU⟩ := mem_iUnion₂.mp (hI₀ hy)
    mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨hnI₀, ⟨y, hy, hyU⟩⟩, hyU⟩
  let D : ℕ → ℝ := fun n ↦ d n + 2 * (ρn n : ℝ)
  have hD_pos : ∀ n, 0 < D n := fun n ↦ by
    dsimp only [D]; linarith [hd_nn n, NNReal.coe_pos.mpr (hρn_pos n)]
  have hD_lt1 : ∀ n, D n < 1 := fun n ↦ by
    dsimp only [D]; linarith [hd_le n, hρn_le n, hr_init_le]
  have hediam_U : ∀ n, ediam (U n) ≤ ENNReal.ofReal (D n) := fun n ↦ by
    refine (ediam_thickening_le (ρn n)).trans_eq ?_
    have hed_ne : ediam (u n) ≠ ⊤ := ((hu_diam n).trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hed_ne, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (hd_nn n) (by positivity)]
  have hBq_ge2 : 2 ≤ b ^ q := (by norm_num : 2 ≤ 3 ^ 1).trans
    ((Nat.pow_le_pow_right (by norm_num) hq_pos).trans (Nat.pow_le_pow_left hb q))
  choose Nn hNn_lo hNn_hi using fun n ↦ exists_inv_pow_bracket_base hBq_ge2 (hD_pos n) (hD_lt1 n)
  have hsum_inv : 1 ≤ ∑ n ∈ I, 2 * (B_free ^ Nn n)⁻¹ :=
    sum_inv_pow_moranBlock_cover hb hℓq fixedDigit hI_cov fun n _ x hx y hy ↦ by
      have hed := edist_le_ediam_of_mem hx hy; rw [edist_dist] at hed
      exact ((ENNReal.ofReal_le_ofReal_iff (hD_pos n).le).mp
        (hed.trans (hediam_U n))).trans_lt (by simpa only [Nat.cast_pow] using hNn_hi n)
  have hterm_D : ∀ n ∈ I, 2 * (B_free ^ Nn n)⁻¹ ≤ (2 * B_free) * (D n) ^ s := fun n _ ↦ by
    have hlo_n : (((b : ℝ) ^ q) ^ (Nn n + 1))⁻¹ ≤ D n := by
      simpa only [Nat.cast_pow] using hNn_lo n
    have hrpow_le : ((((b : ℝ) ^ q) ^ (Nn n + 1))⁻¹) ^ s ≤ (D n) ^ s :=
      Real.rpow_le_rpow (by positivity) hlo_n hs_pos.le
    have hpow_eq : ((((b : ℝ) ^ q) ^ (Nn n + 1))⁻¹) ^ s = (B_free ^ (Nn n + 1))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast ((b : ℝ) ^ q),
        ← Real.rpow_mul (by positivity), mul_comm ((Nn n + 1 : ℕ) : ℝ) s,
        Real.rpow_mul (by positivity), Real.rpow_natCast, hbsq]
    rw [hpow_eq, pow_succ, mul_inv] at hrpow_le
    have hmul := mul_le_mul_of_nonneg_left hrpow_le (by positivity : 0 ≤ 2 * B_free)
    have hlhs : 2 * B_free * ((B_free ^ Nn n)⁻¹ * B_free⁻¹) = 2 * (B_free ^ Nn n)⁻¹ := by
      field_simp [hBf_pos.ne']
    linarith
  have hC₀_le_D : C₀ ≤ ∑ n ∈ I, (D n) ^ s := by
    rw [show C₀ = (2 * B_free)⁻¹ from rfl, inv_le_iff_one_le_mul₀' (by positivity), Finset.mul_sum]
    exact hsum_inv.trans (Finset.sum_le_sum hterm_D)
  have hsum_tail : (∑ n ∈ I, (C₀ / 2) * (1 / 2 : ℝ) ^ (n + 1)) ≤ C₀ / 2 := by
    rw [← Finset.mul_sum]
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 1)
    have htsum_eq : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
      have h0 : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      simp_rw [pow_succ']; rw [tsum_mul_left, h0]; norm_num
    exact mul_le_of_le_one_right (by positivity)
      ((hgeom.sum_le_tsum I fun _ _ ↦ by positivity).trans_eq htsum_eq)
  have hsum_real_lt : (∑ n ∈ I, (d n) ^ s) < C₀ / 2 := by
    have hu_ne : ∀ n ∈ I, (u n).Nonempty := fun n hn ↦ by
      obtain ⟨y, _, hyU⟩ := (Finset.mem_filter.mp hn).2
      exact (thickening_nonempty_iff_of_pos (NNReal.coe_pos.mpr (hρn_pos n))).mp ⟨y, hyU⟩
    have hterm_eq : ∀ n ∈ I, ENNReal.ofReal ((d n) ^ s) =
        ⨆ _ : (u n).Nonempty, ediam (u n) ^ s := fun n hn ↦ by
      rw [iSup_pos (hu_ne n hn)]
      have hed_ne : ediam (u n) ≠ ⊤ := ((hu_diam n).trans_lt ENNReal.ofReal_lt_top).ne
      rw [← ENNReal.ofReal_toReal hed_ne, ENNReal.ofReal_rpow_of_nonneg (hd_nn n) hs_pos.le]
    have hlt_enn := ((Finset.sum_congr rfl hterm_eq).trans_le (sum_le_tsum I)).trans_lt hsum_lt
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (hd_nn _) _] at hlt_enn
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt_enn
  exact lt_irrefl C₀ <| hC₀_le_D.trans_lt <|
    ((Finset.sum_le_sum fun n _ ↦ hρn_pow n).trans_eq Finset.sum_add_distrib).trans_lt <|
      (add_lt_add_of_lt_of_le hsum_real_lt hsum_tail).trans_eq (add_halves C₀)

private lemma dimH_image_baseProj_periodicBlockCylinder_le {b q ℓ : ℕ} (hb : 2 ≤ b)
    (hℓq : ℓ < q) (w : ℕ → Fin ℓ → Fin b) :
    dimH (baseProj b '' periodicBlockCylinder q ℓ w) ≤
      ENNReal.ofReal (1 - (ℓ : ℝ) / (q : ℝ)) := by
  have hq_pos : 0 < q := by omega
  have hb_pos : (0 : ℝ) < b := by positivity
  let s : ℝ := 1 - (ℓ : ℝ) / (q : ℝ)
  have hs_pos : 0 < s := by
    dsimp only [s]; rw [sub_pos, div_lt_one (by exact_mod_cast hq_pos)]; exact_mod_cast hℓq
  have hbsq : ((b : ℝ) ^ q) ^ s = (b : ℝ) ^ (q - ℓ) := by
    rw [← Real.rpow_natCast (b : ℝ) q, ← Real.rpow_mul hb_pos.le]
    have hmul : (q : ℝ) * s = ((q - ℓ : ℕ) : ℝ) := by
      dsimp only [s]
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      rw [Nat.cast_sub hℓq.le]; field_simp [hq0]
    rw [hmul, Real.rpow_natCast]
  let d_nn : ℝ≥0 := Real.toNNReal s
  have hd_coe : (d_nn : ℝ) = s := Real.coe_toNNReal s hs_pos.le
  change dimH (baseProj b '' periodicBlockCylinder q ℓ w) ≤ ENNReal.ofReal s
  rw [← hd_coe, ENNReal.ofReal_coe_nnreal]
  refine dimH_le_of_hausdorffMeasure_ne_top ?_
  rw [hd_coe]
  let ι : ℕ → Type := fun n ↦ (Fin q → Fin b) × (Fin n → Fin (q - ℓ) → Fin b)
  let wordOf : ∀ n : ℕ, ι n → (Fin ((n + 1) * q) → Fin b) := fun n ⟨c₀, g⟩ i ↦
    if hp0 : i.1 / q = 0 then c₀ ⟨i.1, by have := Nat.div_eq_zero_iff.mp hp0; omega⟩
    else if hmod : i.1 % q < ℓ then w (i.1 / q - 1) ⟨i.1 % q, hmod⟩
    else g ⟨i.1 / q - 1, by
        have hlt : i.1 / q < n + 1 := (Nat.div_lt_iff_lt_mul hq_pos).mpr i.2
        have hpos : 0 < i.1 / q := Nat.pos_of_ne_zero hp0
        omega⟩
      ⟨i.1 % q - ℓ, by have := Nat.mod_lt i.1 hq_pos; omega⟩
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((b : ℝ) ^ ((n + 1) * q))⁻¹)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hb_inv : ((b : ℝ) ^ q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀
      (by exact_mod_cast (by omega : 1 < b)) hq_pos.ne')
    have hreal : Tendsto (fun n : ℕ ↦ (((b : ℝ) ^ ((n + 1) * q))⁻¹)) atTop (𝓝 0) := by
      have hp : (fun n : ℕ ↦ (((b : ℝ) ^ ((n + 1) * q))⁻¹)) =
          fun n : ℕ ↦ (((b : ℝ) ^ q)⁻¹) ^ (n + 1) := funext fun n ↦ by
        rw [mul_comm (n + 1) q, pow_mul, inv_pow]
      rw [hp]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb_inv).comp
        (tendsto_add_atTop_nat 1)
    exact (ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).comp hreal
  let t : ∀ n : ℕ, ι n → Set ℝ := fun n p ↦ basicInterval b (wordOf n p)
  have ht_diam : ∀ n : ℕ, ∀ p : ι n, ediam (t n p) ≤ r n := fun n p ↦ by
    refine ediam_le fun x hx y hy ↦ ?_
    dsimp only [t] at hx hy
    rw [mem_basicInterval_iff] at hx hy
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hcov : ∀ n : ℕ, baseProj b '' periodicBlockCylinder q ℓ w ⊆ ⋃ p : ι n, t n p := by
    rintro n _ ⟨c, hc, rfl⟩
    let p : ι n := (prefixWord q c, fun j r ↦ c ((j.1 + 1) * q + (ℓ + r.1)))
    have hpre : prefixWord ((n + 1) * q) c = wordOf n p := by
      funext i; rw [prefixWord_apply]; dsimp only [wordOf, p]
      split_ifs with hp0 hmod
      · rfl
      · have hpos : 1 ≤ i.1 / q := Nat.one_le_iff_ne_zero.mpr hp0
        have hval := congr_fun (hc (i.1 / q - 1)) ⟨i.1 % q, hmod⟩
        rw [subword_apply, Nat.sub_add_cancel hpos] at hval
        have hidx : i.1 / q * q + i.1 % q = i.1 := by
          linarith [Nat.div_add_mod i.1 q, mul_comm q (i.1 / q)]
        rw [hidx] at hval; exact hval
      · have hpos : 1 ≤ i.1 / q := Nat.one_le_iff_ne_zero.mpr hp0
        have hidx : (i.1 / q - 1 + 1) * q + (ℓ + (i.1 % q - ℓ)) = i.1 := by
          rw [Nat.sub_add_cancel hpos, show ℓ + (i.1 % q - ℓ) = i.1 % q by omega]
          linarith [Nat.div_add_mod i.1 q, mul_comm q (i.1 / q)]
        exact congrArg c hidx.symm
    exact mem_iUnion.mpr
      ⟨p, show baseProj b c ∈ basicInterval b (wordOf n p) from
        hpre ▸ baseProj_mem_basicInterval b c ((n + 1) * q)⟩
  have hmeas_le := Measure.hausdorffMeasure_le_liminf_sum s
    (baseProj b '' periodicBlockCylinder q ℓ w) r hr_lim t (Eventually.of_forall ht_diam)
    (Eventually.of_forall hcov)
  have hsum_le : ∀ n : ℕ, (∑ p : ι n, ediam (t n p) ^ s) ≤ ENNReal.ofReal ((b : ℝ) ^ ℓ) := by
    intro n
    calc (∑ p : ι n, ediam (t n p) ^ s)
        ≤ ∑ _p : ι n, (r n) ^ s := Finset.sum_le_sum fun p _ ↦
            ENNReal.rpow_le_rpow (ht_diam n p) hs_pos.le
      _ = (Fintype.card (ι n) : ℝ≥0∞) * (r n) ^ s := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((b : ℝ) ^ ℓ) := by
            have hcard : Fintype.card (ι n) = b ^ q * (b ^ (q - ℓ)) ^ n := by simp [ι]
            dsimp only [r]
            rw [hcard, ← ENNReal.ofReal_natCast,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hs_pos.le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hrpow : (((b : ℝ) ^ ((n + 1) * q))⁻¹) ^ s =
                (((b : ℝ) ^ (q - ℓ)) ^ (n + 1))⁻¹ := by
              rw [mul_comm (n + 1) q, pow_mul, Real.inv_rpow (by positivity),
                ← Real.rpow_natCast ((b : ℝ) ^ q), ← Real.rpow_mul (by positivity),
                mul_comm ((n + 1 : ℕ) : ℝ) s, Real.rpow_mul (by positivity),
                Real.rpow_natCast, hbsq]
            rw [hrpow, pow_succ, mul_inv]; push_cast
            have hsub_pow : (b : ℝ) ^ q = (b : ℝ) ^ (q - ℓ) * (b : ℝ) ^ ℓ := by
              rw [← pow_add, Nat.sub_add_cancel hℓq.le]
            rw [hsub_pow]; field_simp [hb_pos.ne']
  have hliminf_le : liminf (fun n : ℕ ↦ ∑ p : ι n, ediam (t n p) ^ s) atTop ≤
      ENNReal.ofReal ((b : ℝ) ^ ℓ) :=
    liminf_le_of_le (by isBoundedDefault) fun _ hb₁ ↦
      let ⟨n, hn⟩ := hb₁.exists; hn.trans (hsum_le n)
  exact ((hmeas_le.trans hliminf_le).trans_lt ENNReal.ofReal_lt_top).ne

/-- Exact Hausdorff dimension of the projected periodic-block Moran set: for `3 ≤ b`, `ℓ < q`,
and any sequence of blocks `w : ℕ → Fin ℓ → Fin b`,
`dimH (baseProj b '' periodicBlockCylinder q ℓ w) = ENNReal.ofReal (1 - (ℓ : ℝ) / (q : ℝ))`. -/
theorem dimH_image_baseProj_periodicBlockCylinder {b q ℓ : ℕ} (hb : 3 ≤ b) (hℓq : ℓ < q)
    (w : ℕ → Fin ℓ → Fin b) :
    dimH (baseProj b '' periodicBlockCylinder q ℓ w) =
      ENNReal.ofReal (1 - (ℓ : ℝ) / (q : ℝ)) := by
  refine le_antisymm (dimH_image_baseProj_periodicBlockCylinder_le (by omega) hℓq w) ?_
  have hq_pos : 0 < q := by omega
  let fixedDigit : ℕ → Fin ℓ → Fin b := fun p ↦
    if p = 0 then fun _ ↦ ⟨0, by omega⟩ else w (p - 1)
  have hsub : Set.range (baseProj b ∘ moranSeqEmbed hq_pos fixedDigit) ⊆
      baseProj b '' periodicBlockCylinder q ℓ w := by
    rintro _ ⟨f, rfl⟩
    refine ⟨moranSeqEmbed hq_pos fixedDigit f, fun j ↦ ?_, rfl⟩
    funext t; rw [subword_apply]
    have hmod : ((j + 1) * q + t.1) % q = t.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (t.2.trans hℓq)]
    have hdiv : ((j + 1) * q + t.1) / q = j + 1 := by
      rw [mul_comm (j + 1) q, Nat.mul_add_div hq_pos,
        Nat.div_eq_of_lt (t.2.trans hℓq), Nat.add_zero]
    dsimp only [moranSeqEmbed]; simp only [hmod, t.2, ↓reduceDIte]; rw [hdiv]; simp [fixedDigit]
  exact (le_dimH_range_moranBlock hb hℓq fixedDigit).trans (dimH_mono hsub)

/-- Quantitative Hausdorff-dimension lower bound for `twoHoleSurvivorSet b ω τ`: for `3 ≤ b`,
`10 ≤ m`, and any pair of hole sequences `ω, τ : ℕ → Fin m → Fin b`,
`ENNReal.ofReal (1 - (2 / (m - 2)) * (Real.log m / Real.log b + 1)) ≤
dimH (twoHoleSurvivorSet b ω τ)`. -/
theorem le_dimH_twoHoleSurvivorSet {b m : ℕ} (hb : 3 ≤ b) (hm : 10 ≤ m)
    (ω τ : ℕ → Fin m → Fin b) :
    ENNReal.ofReal (1 - (2 / ((m : ℝ) - 2)) * (Real.log m / Real.log b + 1)) ≤
      dimH (twoHoleSurvivorSet b ω τ) := by
  classical
  let q : ℕ := m / 2
  have h2q_le : 2 * q ≤ m := by omega
  have hm_le : m ≤ 2 * q + 1 := by omega
  let ℓ : ℕ := Nat.log b m + 1
  have hℓ_pos : 1 ≤ ℓ := Nat.le_add_left 1 _
  have hb_pow_le : b ^ (ℓ - 1) ≤ m := Nat.pow_log_le_self b (by omega)
  have hm_lt_pow : m < b ^ ℓ := Nat.lt_pow_succ_log_self (by omega) m
  have hℓq : ℓ < q := by
    by_cases hℓ4 : ℓ ≤ 4
    · omega
    · have h3_le : 3 ^ (ℓ - 1) ≤ b ^ (ℓ - 1) := Nat.pow_le_pow_left hb (ℓ - 1)
      have hgt := two_mul_succ_add_one_lt_three_pow (by omega : 4 ≤ ℓ - 1)
      rw [Nat.sub_add_cancel hℓ_pos] at hgt; omega
  have hex_block : ∀ j : ℕ, ∃ w : Fin ℓ → Fin b, ∀ i : Fin q,
      w ≠ (fun t : Fin ℓ ↦ ω (j * q + i.1) ⟨q - i.1 + t.1, by omega⟩) ∧
      w ≠ (fun t : Fin ℓ ↦ τ (j * q + i.1) ⟨q - i.1 + t.1, by omega⟩) := fun j ↦ by
    let Fω : Finset (Fin ℓ → Fin b) := Finset.univ.image fun i : Fin q ↦
      fun t : Fin ℓ ↦ ω (j * q + i.1) ⟨q - i.1 + t.1, by omega⟩
    let Fτ : Finset (Fin ℓ → Fin b) := Finset.univ.image fun i : Fin q ↦
      fun t : Fin ℓ ↦ τ (j * q + i.1) ⟨q - i.1 + t.1, by omega⟩
    have hcard_lt : (Fω ∪ Fτ).card < (Finset.univ : Finset (Fin ℓ → Fin b)).card :=
      calc (Fω ∪ Fτ).card ≤ Fω.card + Fτ.card := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin q)).card + (Finset.univ : Finset (Fin q)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * q := by simp; omega
        _ < b ^ ℓ := h2q_le.trans_lt hm_lt_pow
        _ = (Finset.univ : Finset (Fin ℓ → Fin b)).card := by simp
    obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact ⟨w, fun i ↦ ⟨fun h1 ↦ hw_not (Finset.mem_union.mpr (Or.inl
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h1.symm⟩))),
      fun h2 ↦ hw_not (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h2.symm⟩)))⟩⟩
  choose d_block hd_block using hex_block
  have hsub_surv : baseProj b '' periodicBlockCylinder q ℓ d_block ⊆
      twoHoleSurvivorSet b ω τ := Set.image_mono fun c hc k ↦ by
    let j : ℕ := k / q
    let i : Fin q := ⟨k % q, Nat.mod_lt k (by omega)⟩
    have hk_eq : k = j * q + i.1 := by
      dsimp only [j, i]; linarith [Nat.div_add_mod k q, mul_comm q (k / q)]
    have hmatch : (fun t : Fin ℓ ↦ subword c k m ⟨q - i.1 + t.1, by omega⟩) = d_block j := by
      funext t; rw [subword_apply]
      have hidx : k + (q - i.1 + t.1) = (j + 1) * q + t.1 := by
        rw [hk_eq]; have := i.2; ring_nf; omega
      rw [hidx, ← subword_apply c ((j + 1) * q) ℓ t, hc j]
    have hspec := hd_block j i
    refine ⟨fun hω ↦ hspec.1 ?_, fun hτ ↦ hspec.2 ?_⟩
    · rw [← hmatch]; funext t; rw [hω]; exact congrArg (fun n ↦ ω n ⟨q - i.1 + t.1, by omega⟩) hk_eq
    · rw [← hmatch]; funext t; rw [hτ]; exact congrArg (fun n ↦ τ n ⟨q - i.1 + t.1, by omega⟩) hk_eq
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    ((dimH_image_baseProj_periodicBlockCylinder hb hℓq d_block).symm.trans_le (dimH_mono hsub_surv))
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hℓ_le : (ℓ : ℝ) ≤ Real.log m / Real.log b + 1 := by
    have hpow_r : (b : ℝ) ^ (ℓ - 1) ≤ (m : ℝ) := by exact_mod_cast hb_pow_le
    have hlog_le := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog_le
    have hdiv := (le_div_iff₀ hlogb).mpr hlog_le
    have hsub1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ_pos, Nat.cast_one]
    linarith
  have hm10 : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hq_inv_le : 1 / (q : ℝ) ≤ 2 / ((m : ℝ) - 2) := by
    have h2q_gt : (m : ℝ) - 2 ≤ 2 * (q : ℝ) := by
      have : (m : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast hm_le
      linarith
    have hq_pos_r : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [show (1 : ℝ) / (q : ℝ) = 2 / (2 * (q : ℝ)) by field_simp]
    exact div_le_div_of_nonneg_left zero_le_two (by linarith) h2q_gt
  have hmul : (ℓ : ℝ) / (q : ℝ) ≤ (2 / ((m : ℝ) - 2)) * (Real.log m / Real.log b + 1) := by
    rw [show (ℓ : ℝ) / (q : ℝ) = (1 / (q : ℝ)) * (ℓ : ℝ) by ring]
    exact mul_le_mul hq_inv_le hℓ_le (Nat.cast_nonneg ℓ) (div_nonneg zero_le_two (by linarith))
  linarith

/-- Quantitative Hausdorff-dimension lower bound for `twoHoleClosedDynSurvivorSet b ω τ` when
`3 ≤ b` and `10 ≤ m`. -/
theorem le_dimH_twoHoleClosedDynSurvivorSet {b m : ℕ} (hb : 3 ≤ b) (hm : 10 ≤ m)
    (ω τ : ℕ → Fin m → Fin b) :
    ENNReal.ofReal (1 - (2 / ((m : ℝ) - 2)) * (Real.log m / Real.log b + 1)) ≤
      dimH (twoHoleClosedDynSurvivorSet b ω τ) :=
  (dimH_twoHoleClosedDynSurvivorSet_eq (by omega) ω τ).symm ▸
    le_dimH_twoHoleSurvivorSet hb hm ω τ

/-- Quantitative Hausdorff-dimension lower bound for `twoHoleDynSurvivorSet b ω τ` when
`3 ≤ b` and `10 ≤ m`. -/
theorem le_dimH_twoHoleDynSurvivorSet {b m : ℕ} (hb : 3 ≤ b) (hm : 10 ≤ m)
    (ω τ : ℕ → Fin m → Fin b) :
    ENNReal.ofReal (1 - (2 / ((m : ℝ) - 2)) * (Real.log m / Real.log b + 1)) ≤
      dimH (twoHoleDynSurvivorSet b ω τ) :=
  (dimH_twoHoleDynSurvivorSet_eq (by omega) ω τ).symm ▸
    le_dimH_twoHoleSurvivorSet hb hm ω τ

/-- For `2 ≤ b`, the two-hole dimension lower bound
`1 - (2 / (m - 2)) * (Real.log m / Real.log b + 1)` converges to `1` as `m → ∞`. -/
theorem tendsto_twoHoleLowerBound_atTop {b : ℕ} (hb : 2 ≤ b) :
    Tendsto (fun m : ℕ ↦ 1 - (2 / ((m : ℝ) - 2)) * (Real.log m / Real.log b + 1))
      atTop (𝓝 1) := by
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  suffices h0 : Tendsto (fun m : ℕ ↦ (2 / ((m : ℝ) - 2)) * (Real.log m / Real.log b + 1))
      atTop (𝓝 0) by simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hsqrt_atTop : Tendsto (fun m : ℕ ↦ Real.sqrt m) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨⌈max B 0 ^ 2⌉₊, fun m hm ↦ by
      calc B ≤ max B 0 := le_max_left B 0
        _ = Real.sqrt (max B 0 ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
        _ ≤ Real.sqrt m := Real.sqrt_le_sqrt (Nat.ceil_le.mp hm)⟩
  have hup : Tendsto (fun m : ℕ ↦ (8 / Real.log b) * (Real.sqrt m)⁻¹ + 4 * (m : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun m : ℕ ↦ (Real.sqrt m)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_atTop
    have hm_inv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (hsq.const_mul (8 / Real.log b)).add (hm_inv.const_mul 4)
  refine squeeze_zero' ((eventually_ge_atTop 4).mono fun m hm ↦ ?_)
    ((eventually_ge_atTop 4).mono fun m hm ↦ ?_) hup
  · have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hm2 : 0 < (m : ℝ) - 2 := by linarith
    have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
    positivity
  · have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < m := by linarith
    have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hlog_le : Real.log m ≤ 2 * Real.sqrt m := by
      have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
      rw [Real.log_sqrt hm_pos.le] at h1; linarith
    have hdiv_le : 2 / ((m : ℝ) - 2) ≤ 4 * (m : ℝ)⁻¹ := by
      rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) hm_pos]; linarith
    have hlog_div : Real.log m / Real.log b + 1 ≤ 2 * Real.sqrt m / Real.log b + 1 := by
      linarith [div_le_div_of_nonneg_right hlog_le hlogb.le]
    have hlog_pos : 0 ≤ Real.log m / Real.log b + 1 := by
      have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
      positivity
    refine (mul_le_mul hdiv_le hlog_div hlog_pos (by positivity)).trans_eq ?_
    have hsq_div : Real.sqrt m * (m : ℝ)⁻¹ = (Real.sqrt m)⁻¹ := by
      have hmul_sq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
      field_simp [hm_pos.ne', hsqrt_pos.ne']; linarith
    calc (4 * (m : ℝ)⁻¹) * (2 * Real.sqrt m / Real.log b + 1)
        = (8 / Real.log b) * (Real.sqrt m * (m : ℝ)⁻¹) + 4 * (m : ℝ)⁻¹ := by ring
      _ = (8 / Real.log b) * (Real.sqrt m)⁻¹ + 4 * (m : ℝ)⁻¹ := by rw [hsq_div]

/-- Any subset `S : Set ℝ` whose Hausdorff dimension is bounded below by the two-hole dimension
lower bound for every `m ≥ 10` (with `2 ≤ b`) has full Hausdorff dimension `dimH S = 1`. -/
theorem eq_one_of_twoHoleLowerBound_le_dimH {b : ℕ} (hb : 2 ≤ b) {S : Set ℝ}
    (h : ∀ m : ℕ, 10 ≤ m →
      ENNReal.ofReal (1 - (2 / ((m : ℝ) - 2)) * (Real.log m / Real.log b + 1)) ≤ dimH S) :
    dimH S = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ S)).trans_eq Real.dimH_univ) ?_
  have hlim : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal (1 - (2 / ((m : ℝ) - 2)) * (Real.log m / Real.log b + 1))) atTop (𝓝 1) :=
    (ENNReal.continuous_ofReal.tendsto' 1 1 ENNReal.ofReal_one).comp
      (tendsto_twoHoleLowerBound_atTop hb)
  exact le_of_tendsto hlim ((eventually_ge_atTop 10).mono h)

/-- For `2 ≤ b` and any depth `m : ℕ`, `[0, 1)` is covered by the length-`m` base-`b` basic
intervals `basicInterval b c`. -/
theorem subset_Ico_basicInterval_union {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    Set.Ico (0 : ℝ) 1 ⊆ ⋃ c : Fin m → Fin b, basicInterval b c := by
  intro x hx
  have hx_cyl : x ∈ baseProj b '' {d : ℕ → Fin b | prefixWord 0 d = Fin.elim0} := by
    rw [image_baseProj_cylinder_eq_basicInterval hb Fin.elim0, basicInterval_def]
    simpa [basicLeftEnd_apply] using Ico_subset_Icc_self hx
  obtain ⟨d, -, rfl⟩ := hx_cyl
  exact mem_iUnion.mpr ⟨prefixWord m d, baseProj_mem_basicInterval b d m⟩

/-- For `2 ≤ b` and any bounded subset `S ⊆ ℝ` with `Metric.diam S < ((b : ℝ) ^ m)⁻¹`, the trace
`S ∩ Set.Ico (0 : ℝ) 1` is covered by at most two length-`m` basic intervals. -/
theorem exists_two_basicIntervals_cover_of_diam_lt {b m : ℕ} (hb : 2 ≤ b)
    {S : Set ℝ} (hS_bdd : Bornology.IsBounded S) (hdiam : Metric.diam S < ((b : ℝ) ^ m)⁻¹) :
    ∃ c₁ c₂ : Fin m → Fin b, S ∩ Set.Ico (0 : ℝ) 1 ⊆ basicInterval b c₁ ∪ basicInterval b c₂ := by
  classical
  let S' : Set ℝ := S ∩ Set.Ico (0 : ℝ) 1
  let F : Finset (Fin m → Fin b) := Finset.univ.filter fun c ↦ (S' ∩ basicInterval b c).Nonempty
  have hF_card : F.card ≤ 2 :=
    card_filter_inter_basicInterval_le_two (by omega) S' fun x hx y hy ↦
      (Metric.dist_le_diam_of_mem hS_bdd hx.1 hy.1).trans_lt hdiam
  have hF_pair : ∃ c₁ c₂ : Fin m → Fin b, ∀ c ∈ F, c = c₁ ∨ c = c₂ := by
    rcases F.eq_empty_or_nonempty with hF0 | ⟨c₁, hc₁⟩
    · exact ⟨fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, by omega⟩,
        fun c hc ↦ absurd (hF0 ▸ hc) (Finset.notMem_empty c)⟩
    · have hF' : (F.erase c₁).card ≤ 1 := by rw [Finset.card_erase_of_mem hc₁]; omega
      rcases (F.erase c₁).eq_empty_or_nonempty with h0 | ⟨c₂, hc₂⟩
      · exact ⟨c₁, c₁, fun c hc ↦ Or.inl (by
          by_contra hne; exact Finset.notMem_empty c (h0 ▸ Finset.mem_erase.mpr ⟨hne, hc⟩))⟩
      · exact ⟨c₁, c₂, fun c hc ↦ or_iff_not_imp_left.mpr fun hne ↦
          Finset.card_le_one_iff.mp hF' (Finset.mem_erase.mpr ⟨hne, hc⟩) hc₂⟩
  obtain ⟨c₁, c₂, hpair⟩ := hF_pair
  refine ⟨c₁, c₂, fun x hx ↦ ?_⟩
  obtain ⟨c, hxc⟩ := mem_iUnion.mp (subset_Ico_basicInterval_union hb m hx.2)
  rcases hpair c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, x, hx, hxc⟩) with rfl | rfl
  · exact Or.inl hxc
  · exact Or.inr hxc

end MoranLowerBound

end MovingHole
