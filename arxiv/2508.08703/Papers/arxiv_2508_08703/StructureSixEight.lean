module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Skottova, Raphael Steiner, "Critical
   edge sets in vertex-critical graphs", arXiv:2508.08703, https://arxiv.org/abs/2508.08703.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08703.LocalPeriodicity

import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Structure of Expected Colorings for `k ∈ {6, 8}`

This module formalizes Appendix B (`sec:68`, lines 1062–1449 of
`main.tex`, `arXiv:2508.08703`) under standard Lean axioms,
establishing Claim `structure-claim` in the cases `k = 6` and `k = 8`.

Working modulo `n := periodLen k m = 2 * (k - 1) * m`, we introduce the equivalence-class coloring
`classColor`, the rings `ringSet k m i` (`R_i`), and consecutive double rings
`doubleRingSet k m i` (`Q_i = R_i ∪ R_{i + 1}`), and prove:
- `distanceEdgeSubclaim`: equivalence-class adjacency coloring criterion.
- `fourTwoSubclaim`: exact color-occurrence count `2` in every `Q_j` and candidate restriction.
- `twoColorsSubclaim`: two-color recurrence `φ_e i ∈ {φ_e (i - 2), φ_e (i + 2m - 2)}`.
- `sameChoiceSubclaim`: ring-level invariance of starting points modulo `2 * m`.
- `eachColorRingSubclaim`: every color appears once in each ring `R_x`.
- `structureClaim_six_eight`: existence of even/odd starting-point residues `tEven` and `tOdd`
  modulo `2 * m` characterizing `expectedColor k m q φ i ≠ expectedColor k m q φ (i - 2)`.

## Main declarations

- `Papers.arxiv_2508_08703.classColor`, `Papers.arxiv_2508_08703.ringSet`,
  `Papers.arxiv_2508_08703.doubleRingSet`
- `Papers.arxiv_2508_08703.distanceEdgeSubclaim`,
  `Papers.arxiv_2508_08703.fourTwoSubclaim`,
  `Papers.arxiv_2508_08703.twoColorsSubclaim`,
  `Papers.arxiv_2508_08703.sameChoiceSubclaim`,
  `Papers.arxiv_2508_08703.eachColorRingSubclaim`,
  `Papers.arxiv_2508_08703.structureClaim_six_eight`
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph Finset

/-! ### 1. Equivalence Classes, Rings, and Double Rings -/

section Rings

/-- Color of an equivalence class `z : ZMod (periodLen k m)` induced by `expectedColor`. -/
def classColor (k m q : ℕ) (φ : ZMod (orderN k m q) → Fin (k - 1))
    (z : ZMod (periodLen k m)) : Fin (k - 1) :=
  expectedColor k m q φ (z.val : ℤ)

/-- Definitional expansion of `classColor`. -/
lemma classColor_def (k m q : ℕ) (φ : ZMod (orderN k m q) → Fin (k - 1))
    (z : ZMod (periodLen k m)) :
    classColor k m q φ z = expectedColor k m q φ (z.val : ℤ) :=
  rfl

/-- Evaluating `classColor` on an integer residue `(i : ZMod (periodLen k m))` recovers
`expectedColor k m q φ i`. -/
theorem classColor_intCast {k m q : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (φ : ZMod (orderN k m q) → Fin (k - 1)) (i : ℤ) :
    classColor k m q φ (i : ZMod (periodLen k m)) = expectedColor k m q φ i := by
  have : NeZero (periodLen k m) := ⟨(periodLen_pos hk hm).ne'⟩
  rw [classColor_def]
  apply expectedColor_periodic_int
  rw [← ZMod.intCast_eq_intCast_iff]
  simp

private lemma intCast_zmod_val_eq {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (z : ZMod (periodLen k m)) :
    ((z.val : ℤ) : ZMod (periodLen k m)) = z := by
  have : NeZero (periodLen k m) := ⟨(periodLen_pos hk hm).ne'⟩
  simp

/-- The ring `R_i` of equivalence classes in `ZMod (periodLen k m)` whose representatives are
congruent to `i` modulo `2 * m`. -/
def ringSet (k m : ℕ) (i : ℤ) : Finset (ZMod (periodLen k m)) :=
  ((Finset.range (periodLen k m)).image (Nat.cast : ℕ → ZMod (periodLen k m))).filter
    fun z ↦ (z.val : ℤ) % ((2 * m : ℕ) : ℤ) = i % ((2 * m : ℕ) : ℤ)

/-- Definitional expansion of `ringSet`. -/
lemma ringSet_def (k m : ℕ) (i : ℤ) :
    ringSet k m i =
      ((Finset.range (periodLen k m)).image (Nat.cast : ℕ → ZMod (periodLen k m))).filter
        fun z ↦ (z.val : ℤ) % ((2 * m : ℕ) : ℤ) = i % ((2 * m : ℕ) : ℤ) :=
  rfl

/-- Membership characterization for `ringSet k m i` when `periodLen k m` is positive. -/
theorem mem_ringSet_iff {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {i : ℤ}
    {z : ZMod (periodLen k m)} :
    z ∈ ringSet k m i ↔ (z.val : ℤ) ≡ i [ZMOD (2 * m : ℕ)] := by
  have : NeZero (periodLen k m) := ⟨(periodLen_pos hk hm).ne'⟩
  simp only [ringSet, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Int.ModEq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨z.val, ZMod.val_lt z, ZMod.natCast_zmod_val z⟩, h⟩⟩

/-- Integer residue membership in `ringSet k m i`. -/
theorem intCast_mem_ringSet_iff {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) {i j : ℤ} :
    (j : ZMod (periodLen k m)) ∈ ringSet k m i ↔ j ≡ i [ZMOD (2 * m : ℕ)] := by
  have : NeZero (periodLen k m) := ⟨(periodLen_pos hk hm).ne'⟩
  rw [mem_ringSet_iff hk hm]
  have hmod_n : (((j : ZMod (periodLen k m)).val : ℤ)) ≡ j [ZMOD periodLen k m] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simp
  have hmod_2m : (((j : ZMod (periodLen k m)).val : ℤ)) ≡ j [ZMOD (2 * m : ℕ)] :=
    hmod_n.of_dvd (Int.natCast_dvd_natCast.mpr (two_mul_dvd_periodLen (by omega)))
  exact ⟨fun h ↦ hmod_2m.symm.trans h, fun h ↦ hmod_2m.trans h⟩

/-- Rings depend only on the residue of `i` modulo `2 * m`. -/
theorem ringSet_eq_of_modEq {k m : ℕ} {i j : ℤ} (h : i ≡ j [ZMOD (2 * m : ℕ)]) :
    ringSet k m i = ringSet k m j := by
  ext z
  simp only [ringSet, Finset.mem_filter]
  have heq : i % ((2 * m : ℕ) : ℤ) = j % ((2 * m : ℕ) : ℤ) := h
  rw [heq]

/-- Consecutive rings `R_i` and `R_{i + 1}` are disjoint whenever `1 ≤ m`. -/
theorem disjoint_ringSet_succ {k m : ℕ} (hm : 1 ≤ m) (i : ℤ) :
    Disjoint (ringSet k m i) (ringSet k m (i + 1)) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  simp only [ringSet, Finset.mem_filter] at h1 h2
  have hmod : i ≡ i + 1 [ZMOD (2 * m : ℕ)] := h1.2.symm.trans h2.2
  rw [Int.modEq_iff_dvd] at hmod
  have hdvd : (2 * (m : ℤ)) ∣ 1 := by simpa [show i + 1 - i = 1 by ring] using hmod
  have hle : 2 * (m : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hdvd
  omega

/-- Union `Q_i = R_i ∪ R_{i + 1}` of two consecutive rings in `ZMod (periodLen k m)`. -/
def doubleRingSet (k m : ℕ) (i : ℤ) : Finset (ZMod (periodLen k m)) :=
  ringSet k m i ∪ ringSet k m (i + 1)

/-- Definitional expansion of `doubleRingSet`. -/
lemma doubleRingSet_def (k m : ℕ) (i : ℤ) :
    doubleRingSet k m i = ringSet k m i ∪ ringSet k m (i + 1) :=
  rfl

/-- Membership characterization for `doubleRingSet`. -/
theorem mem_doubleRingSet_iff {k m : ℕ} {i : ℤ} {z : ZMod (periodLen k m)} :
    z ∈ doubleRingSet k m i ↔ z ∈ ringSet k m i ∨ z ∈ ringSet k m (i + 1) :=
  Finset.mem_union

/-- Double rings depend only on the residue of `i` modulo `2 * m`. -/
theorem doubleRingSet_eq_of_modEq {k m : ℕ} {i j : ℤ} (h : i ≡ j [ZMOD (2 * m : ℕ)]) :
    doubleRingSet k m i = doubleRingSet k m j := by
  rw [doubleRingSet_def, doubleRingSet_def, ringSet_eq_of_modEq h,
    ringSet_eq_of_modEq (h.add_right 1)]

private def ringMap (k m : ℕ) (i : ℤ) (t : Fin (k - 1)) : ZMod (periodLen k m) :=
  ((i + 2 * (m : ℤ) * t.val : ℤ) : ZMod (periodLen k m))

private lemma periodLen_int_of_even {k m : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    (periodLen k m : ℤ) = 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) := by
  rw [periodLen_of_even heven]
  push_cast
  rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]
  ring

private lemma ringMap_injective {k m : ℕ} (hk : 2 ≤ k) (heven : Even k) (hm : 1 ≤ m)
    (i : ℤ) : Function.Injective (ringMap k m i) := by
  intro t₁ t₂ h
  dsimp [ringMap] at h
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, periodLen_int_of_even (by omega) heven] at h
  have hsub : (i + 2 * (m : ℤ) * t₂.val) - (i + 2 * (m : ℤ) * t₁.val) =
      2 * (m : ℤ) * ((t₂.val : ℤ) - t₁.val) := by ring
  rw [hsub] at h
  have h2m : (0 : ℤ) < 2 * (m : ℤ) := by omega
  have hdvd : ((k - 1 : ℕ) : ℤ) ∣ ((t₂.val : ℤ) - t₁.val) :=
    (mul_dvd_mul_iff_left h2m.ne').mp h
  have hlt1 : t₁.val < k - 1 := t₁.isLt
  have hlt2 : t₂.val < k - 1 := t₂.isLt
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by nlinarith
  subst hq0
  exact Fin.ext (by omega)

private lemma image_ringMap_eq {k m : ℕ} (hk : 2 ≤ k) (heven : Even k) (hm : 1 ≤ m)
    (i : ℤ) :
    Finset.univ.image (ringMap k m i) = ringSet k m i := by
  ext z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, -, rfl⟩
    dsimp [ringMap]
    rw [intCast_mem_ringSet_iff hk hm, Int.modEq_iff_dvd]
    exact ⟨-(t.val : ℤ), by push_cast; ring⟩
  · intro hz
    rw [mem_ringSet_iff hk hm, Int.modEq_iff_dvd] at hz
    obtain ⟨q, hq⟩ := hz
    have hcast : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
    rw [hcast] at hq
    have hq' : (z.val : ℤ) - i = 2 * (m : ℤ) * (-q) := by linarith
    have hk1_pos : (0 : ℤ) < ((k - 1 : ℕ) : ℤ) := by omega
    set r : ℤ := (-q) % ((k - 1 : ℕ) : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ hk1_pos.ne'
    have hr_lt : r < ((k - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ hk1_pos
    let t : Fin (k - 1) := ⟨r.toNat, by omega⟩
    refine ⟨t, Finset.mem_univ t, ?_⟩
    dsimp [ringMap]
    have ht_eq : (t.val : ℤ) = r := by dsimp [t]; omega
    have hmod_k1 : (-q) - (t.val : ℤ) = ((k - 1 : ℕ) : ℤ) * ((-q) / ((k - 1 : ℕ) : ℤ)) := by
      rw [ht_eq]; linarith [Int.mul_ediv_add_emod (-q) ((k - 1 : ℕ) : ℤ)]
    have hmod_n : (z.val : ℤ) - (i + 2 * (m : ℤ) * t.val) =
        (periodLen k m : ℤ) * ((-q) / ((k - 1 : ℕ) : ℤ)) := by
      rw [periodLen_int_of_even (by omega) heven]
      calc (z.val : ℤ) - (i + 2 * (m : ℤ) * t.val)
          = 2 * (m : ℤ) * ((-q) - (t.val : ℤ)) := by linarith [hq']
        _ = 2 * (m : ℤ) * (((k - 1 : ℕ) : ℤ) * ((-q) / ((k - 1 : ℕ) : ℤ))) := by rw [hmod_k1]
        _ = 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) * ((-q) / ((k - 1 : ℕ) : ℤ)) := by ring
    rw [← intCast_zmod_val_eq hk hm z, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    exact ⟨(-q) / ((k - 1 : ℕ) : ℤ), hmod_n⟩

/-- Every ring `R_i` has cardinality `k - 1` when `2 ≤ k` is even and `1 ≤ m`. -/
theorem card_ringSet {k m : ℕ} (hk : 2 ≤ k) (heven : Even k) (hm : 1 ≤ m) (i : ℤ) :
    (ringSet k m i).card = k - 1 := by
  rw [← image_ringMap_eq hk heven hm i,
    Finset.card_image_of_injective _ (ringMap_injective hk heven hm i),
    Finset.card_univ, Fintype.card_fin]

/-- Every double ring `Q_i` has cardinality `2 * (k - 1)` when `2 ≤ k` is even and `1 ≤ m`. -/
theorem card_doubleRingSet {k m : ℕ} (hk : 2 ≤ k) (heven : Even k) (hm : 1 ≤ m) (i : ℤ) :
    (doubleRingSet k m i).card = 2 * (k - 1) := by
  rw [doubleRingSet_def, Finset.card_union_of_disjoint (disjoint_ringSet_succ hm i),
    card_ringSet hk heven hm i, card_ringSet hk heven hm (i + 1)]
  ring

private lemma mem_ringSet_exists {k m : ℕ} (hk : 2 ≤ k) (heven : Even k) (hm : 1 ≤ m)
    {i : ℤ} {z : ZMod (periodLen k m)} (hz : z ∈ ringSet k m i) :
    ∃ t : Fin (k - 1), z = ((i + 2 * (m : ℤ) * t.val : ℤ) : ZMod (periodLen k m)) := by
  rw [← image_ringMap_eq hk heven hm i, Finset.mem_image] at hz
  obtain ⟨t, -, rfl⟩ := hz
  exact ⟨t, rfl⟩

private lemma mem_doubleRingSet_exists {k m : ℕ} (hk : 2 ≤ k) (heven : Even k) (hm : 1 ≤ m)
    {i : ℤ} {z : ZMod (periodLen k m)} (hz : z ∈ doubleRingSet k m i) :
    ∃ (t : Fin (k - 1)) (b : Fin 2),
      z = ((i + 2 * (m : ℤ) * t.val + b.val : ℤ) : ZMod (periodLen k m)) := by
  rw [mem_doubleRingSet_iff] at hz
  rcases hz with h1 | h2
  · obtain ⟨t, rfl⟩ := mem_ringSet_exists hk heven hm h1
    exact ⟨t, 0, by simp⟩
  · obtain ⟨t, rfl⟩ := mem_ringSet_exists hk heven hm h2
    refine ⟨t, 1, ?_⟩
    congr 1; simp only [Fin.val_one, Nat.cast_one]; ring

end Rings

/-! ### 2. Distance Helpers and Equivalence-Class Adjacency -/

section DistanceAndSubclaims

private lemma mem_distSet_one {k m q : ℕ} (hm : 1 ≤ m) : 1 ∈ distSet k m q :=
  mem_distSet_iff.mpr (Or.inl (mem_distSet1_iff.mpr ⟨by decide, by omega⟩))

private lemma mem_distSet_two_mul_add_one {k m q j : ℕ} (hj : j < m) :
    2 * j + 1 ∈ distSet k m q :=
  mem_distSet_iff.mpr (Or.inl (mem_distSet1_iff.mpr ⟨⟨j, rfl⟩, by omega⟩))

private lemma mem_distSet_two_mul_sub_one {k m q : ℕ} (hm : 1 ≤ m) :
    2 * m - 1 ∈ distSet k m q := by
  rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
  exact mem_distSet_two_mul_add_one (by omega)

private lemma mem_distSet2_of_even {k m q d : ℕ} (heven : Even k) (hq : 6 ≤ q)
    (hlo : 2 * m ≤ d) (hhi : d ≤ (k - 4) * m + 2) :
    d ∈ distSet k m q := by
  refine mem_distSet_iff.mpr (Or.inr (Or.inl (mem_distSet2_iff.mpr ⟨0, by omega, ?_⟩)))
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr heven)]
  simp [hlo, hhi]

private lemma mem_distSet3_of_even {k m q d : ℕ} (heven : Even k) (hq : 6 ≤ q)
    (hlo : (k + 2) * m - 1 ≤ d) (hhi : d ≤ (2 * k - 4) * m + 1) :
    d ∈ distSet k m q :=
  mem_distSet_iff.mpr (Or.inr (Or.inr (mem_distSet3_iff.mpr
    ⟨heven, 0, by omega, by simpa using hlo, by simpa using hhi⟩)))

private lemma six_or_eight_even {k : ℕ} (hk : k = 6 ∨ k = 8) : Even k := by
  rcases hk with rfl | rfl <;> decide

private lemma modEq_two_mul_add_sub_two_add_one {k m : ℕ} (heven : Even k) (x : ℤ) :
    x + ((k : ℤ) - 2) * m + 1 ≡ x + 1 [ZMOD (2 * m : ℕ)] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨r, hr⟩ := heven
  refine ⟨-((r : ℤ) - 1), ?_⟩
  have hkr : (k : ℤ) = 2 * r := by exact_mod_cast (show k = 2 * r by omega)
  rw [hkr]; push_cast; ring

private lemma modEq_two_mul_add_mul_add_one {k m : ℕ} (heven : Even k) (x : ℤ) :
    x + (k : ℤ) * m + 1 ≡ x + 1 [ZMOD (2 * m : ℕ)] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨r, hr⟩ := heven
  refine ⟨-(r : ℤ), ?_⟩
  have hkr : (k : ℤ) = 2 * r := by exact_mod_cast (show k = 2 * r by omega)
  rw [hkr]; push_cast; ring

/-- Equivalence-class distance coloring lemma: if `d ∈ distSet k m q` and `i - j` is congruent to
`d` or `periodLen k m - d` modulo `periodLen k m`, then `i` and `j` receive different expected
colors. -/
theorem distanceEdgeSubclaim {k m q d : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (hd : d ∈ distSet k m q) {i j : ℤ}
    (hmod : i - j ≡ (d : ℤ) [ZMOD periodLen k m] ∨
      i - j ≡ (periodLen k m : ℤ) - d [ZMOD periodLen k m]) :
    expectedColor k m q φ i ≠ expectedColor k m q φ j := by
  apply expectedColor_ne_of_dist hk hm hq hq_even φ hunaffected hd
  rcases hmod with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩))

private lemma classColor_ne_of_zmod_sub {k m q d : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (hd : d ∈ distSet k m q) {z₁ z₂ : ZMod (periodLen k m)}
    (hsub : z₁ - z₂ = (d : ZMod (periodLen k m)) ∨ z₂ - z₁ = (d : ZMod (periodLen k m))) :
    classColor k m q φ z₁ ≠ classColor k m q φ z₂ := by
  have hcast := intCast_zmod_val_eq (by omega : 2 ≤ k) hm
  apply expectedColor_ne_of_dist hk hm hq hq_even φ hunaffected hd
  rcases hsub with h | h
  · left
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_sub, hcast, hcast, Int.cast_natCast, h]
  · right
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_sub, hcast, hcast, Int.cast_neg, Int.cast_natCast,
      ← neg_sub, h]

/-- First part of the four-two characterization: any equivalence class in `Q_i` distinct from
`(i : ZMod (periodLen k m))` having the same color as `expectedColor k m q φ i` lies among
the four classes `i + (k - 2) * m`, `i + (k - 2) * m + 1`, `i + k * m`, `i + k * m + 1`. -/
theorem fourTwoSubclaim_mem {k m q : ℕ} (hk : k = 6 ∨ k = 8) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i : ℤ} {z : ZMod (periodLen k m)} (hz : z ∈ doubleRingSet k m i)
    (hne : z ≠ (i : ZMod (periodLen k m)))
    (hcol : classColor k m q φ z = expectedColor k m q φ i) :
    z ∈ ({((i + ((k : ℤ) - 2) * m : ℤ) : ZMod (periodLen k m)),
          ((i + ((k : ℤ) - 2) * m + 1 : ℤ) : ZMod (periodLen k m)),
          ((i + (k : ℤ) * m : ℤ) : ZMod (periodLen k m)),
          ((i + (k : ℤ) * m + 1 : ℤ) : ZMod (periodLen k m))} :
          Finset (ZMod (periodLen k m))) := by
  have heven : Even k := six_or_eight_even hk
  obtain ⟨t, b, rfl⟩ := mem_doubleRingSet_exists (by omega) heven hm hz
  rw [classColor_intCast (by omega) hm] at hcol
  have hne_dist : ∀ d : ℕ, d ∈ distSet k m q → 2 * m * t.val + b.val = d → False := by
    intro d hd hdeq
    have hdiff : (i + 2 * (m : ℤ) * t.val + b.val) - i = (d : ℤ) := by
      have : (2 * (m : ℤ) * t.val + b.val : ℤ) = (d : ℤ) := by exact_mod_cast hdeq
      linarith
    exact distanceEdgeSubclaim (by omega) hm hq hq_even φ hunaffected hd
      (Or.inl (by rw [hdiff])) hcol
  have ht_lt : t.val < k - 1 := t.isLt
  have hb_lt : b.val < 2 := b.isLt
  have hsplit : (t.val = 0 ∧ b.val = 0) ∨ (t.val = 0 ∧ b.val = 1) ∨
      (1 ≤ t.val ∧ 2 * t.val ≤ k - 4) ∨ 2 * t.val = k - 2 ∨ 2 * t.val = k ∨
      (k + 2 ≤ 2 * t.val ∧ t.val ≤ k - 2) := by
    rcases hk with rfl | rfl <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hsplit with ⟨ht0, hb0⟩ | ⟨ht0, hb1⟩ | ⟨ht1, ht_hi⟩ | htm2 | htk | ⟨ht_lo, ht_hi⟩
  · exact absurd (by simp [ht0, hb0]) hne
  · exact False.elim (hne_dist 1 (mem_distSet_one hm) (by simp [ht0, hb1]))
  · refine False.elim (hne_dist (2 * m * t.val + b.val) ?_ rfl)
    refine mem_distSet2_of_even heven hq
      (Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ ht1)) ?_
    have h1 : 2 * m * t.val ≤ (k - 4) * m := by
      calc 2 * m * t.val = (2 * t.val) * m := by ring
        _ ≤ (k - 4) * m := Nat.mul_le_mul_right m ht_hi
    omega
  · have hmul : 2 * (m : ℤ) * t.val = ((k : ℤ) - 2) * m := by
      have hz : ((2 * t.val : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      push_cast at hz
      calc 2 * (m : ℤ) * t.val = ((2 : ℤ) * t.val) * m := by ring
        _ = ((k : ℤ) - 2) * m := by rw [hz]
    rcases (by omega : b.val = 0 ∨ b.val = 1) with hb0 | hb1
    · left; congr 1; linarith [show (b.val : ℤ) = 0 by exact_mod_cast hb0]
    · right; left; congr 1; linarith [show (b.val : ℤ) = 1 by exact_mod_cast hb1]
  · have hmul : 2 * (m : ℤ) * t.val = (k : ℤ) * m := by
      have hz : (2 * t.val : ℤ) = (k : ℤ) := by exact_mod_cast htk
      calc 2 * (m : ℤ) * t.val = (2 * t.val : ℤ) * m := by ring
        _ = (k : ℤ) * m := by rw [hz]
    rcases (by omega : b.val = 0 ∨ b.val = 1) with hb0 | hb1
    · right; right; left; congr 1; linarith [show (b.val : ℤ) = 0 by exact_mod_cast hb0]
    · right; right; right; congr 1; linarith [show (b.val : ℤ) = 1 by exact_mod_cast hb1]
  · refine False.elim (hne_dist (2 * m * t.val + b.val) ?_ rfl)
    refine mem_distSet3_of_even heven hq ?_ ?_
    · have h1 : (k + 2) * m ≤ 2 * m * t.val := by
        calc (k + 2) * m ≤ (2 * t.val) * m := Nat.mul_le_mul_right m ht_lo
          _ = 2 * m * t.val := by ring
      omega
    · have h1 : 2 * m * t.val ≤ (2 * k - 4) * m := by
        calc 2 * m * t.val = (2 * t.val) * m := by ring
          _ ≤ (2 * k - 4) * m := Nat.mul_le_mul_right m (by omega)
      omega

private lemma four_cand_pairwise_ne_color {k m q : ℕ} (hk : k = 6 ∨ k = 8) (hm : 1 ≤ m)
    (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (x : ℤ) :
    let p₁ : ZMod (periodLen k m) := ((x + ((k : ℤ) - 2) * m : ℤ) : ZMod (periodLen k m))
    let p₂ : ZMod (periodLen k m) := ((x + ((k : ℤ) - 2) * m + 1 : ℤ) : ZMod (periodLen k m))
    let p₃ : ZMod (periodLen k m) := ((x + (k : ℤ) * m : ℤ) : ZMod (periodLen k m))
    let p₄ : ZMod (periodLen k m) := ((x + (k : ℤ) * m + 1 : ℤ) : ZMod (periodLen k m))
    ∀ u ∈ ({p₁, p₂, p₃, p₄} : Finset (ZMod (periodLen k m))),
      ∀ v ∈ ({p₁, p₂, p₃, p₄} : Finset (ZMod (periodLen k m))),
        u ≠ v → classColor k m q φ u ≠ classColor k m q φ v := by
  have heven : Even k := six_or_eight_even hk
  have hd_pair : ∀ a b : ℕ, (a = 0 ∨ a = 1 ∨ a = 2 * m ∨ a = 2 * m + 1) →
      (b = 0 ∨ b = 1 ∨ b = 2 * m ∨ b = 2 * m + 1) → a < b → b - a ∈ distSet k m q := by
    intro a b ha hb hab
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals try omega
    · exact mem_distSet_one hm
    · exact mem_distSet2_of_even heven hq le_rfl (by rcases hk with rfl | rfl <;> omega)
    · exact mem_distSet2_of_even heven hq (by omega) (by rcases hk with rfl | rfl <;> omega)
    · exact mem_distSet_two_mul_sub_one hm
    · exact mem_distSet2_of_even heven hq le_rfl (by rcases hk with rfl | rfl <;> omega)
    · rw [show (2 * m + 1) - 2 * m = 1 by omega]; exact mem_distSet_one hm
  intro p₁ p₂ p₃ p₄ u hu v hv huv
  let off : Fin 4 → ℕ := ![0, 1, 2 * m, 2 * m + 1]
  have hoff_mem : ∀ i : Fin 4, off i = 0 ∨ off i = 1 ∨ off i = 2 * m ∨ off i = 2 * m + 1 := by
    intro i; fin_cases i <;> simp [off]
  have hex_off : ∀ w ∈ ({p₁, p₂, p₃, p₄} : Finset (ZMod (periodLen k m))),
      ∃ i : Fin 4, w = ((x + ((k : ℤ) - 2) * m + (off i : ℤ) : ℤ) : ZMod (periodLen k m)) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [off, p₁]⟩
    · exact ⟨1, by simp [off, p₂]⟩
    · refine ⟨2, ?_⟩; dsimp [off, p₃]; congr 1; ring
    · refine ⟨3, ?_⟩; dsimp [off, p₄]; congr 1; ring
  obtain ⟨iu, rfl⟩ := hex_off u hu
  obtain ⟨iv, rfl⟩ := hex_off v hv
  have hne_idx : iu ≠ iv := fun h ↦ huv (by rw [h])
  have hoff_lt : off iu < off iv ∨ off iv < off iu := by
    fin_cases iu <;> fin_cases iv <;> simp_all [off] <;> omega
  rcases hoff_lt with hlt | hlt
  · apply classColor_ne_of_zmod_sub (by omega) hm hq hq_even φ hunaffected
      (hd_pair _ _ (hoff_mem iu) (hoff_mem iv) hlt)
    right
    rw [← Int.cast_natCast (R := ZMod (periodLen k m)), Nat.cast_sub hlt.le]
    push_cast; ring
  · apply classColor_ne_of_zmod_sub (by omega) hm hq hq_even φ hunaffected
      (hd_pair _ _ (hoff_mem iv) (hoff_mem iu) hlt)
    left
    rw [← Int.cast_natCast (R := ZMod (periodLen k m)), Nat.cast_sub hlt.le]
    push_cast; ring

private lemma fourTwoSubclaim_card_le_two {k m q : ℕ} (hk : k = 6 ∨ k = 8) (hm : 1 ≤ m)
    (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (j : ℤ) (c : Fin (k - 1)) :
    ((doubleRingSet k m j).filter (fun z ↦ classColor k m q φ z = c)).card ≤ 2 := by
  have heven : Even k := six_or_eight_even hk
  set S : Finset (ZMod (periodLen k m)) :=
    (doubleRingSet k m j).filter (fun z ↦ classColor k m q φ z = c)
  by_cases hex : ∃ z₀ ∈ ringSet k m j, classColor k m q φ z₀ = c
  · obtain ⟨z₀, hz₀_mem, hz₀_col⟩ := hex
    have hz₀_S : z₀ ∈ S :=
      Finset.mem_filter.mpr ⟨mem_doubleRingSet_iff.mpr (Or.inl hz₀_mem), hz₀_col⟩
    set x : ℤ := (z₀.val : ℤ)
    have hx_mod : x ≡ j [ZMOD (2 * m : ℕ)] := (mem_ringSet_iff (by omega) hm).mp hz₀_mem
    have hx_cast : (x : ZMod (periodLen k m)) = z₀ := intCast_zmod_val_eq (by omega) hm z₀
    have hx_col : expectedColor k m q φ x = c := by
      rw [← classColor_intCast (by omega) hm φ x, hx_cast, hz₀_col]
    have hQ_eq : doubleRingSet k m j = doubleRingSet k m x :=
      doubleRingSet_eq_of_modEq hx_mod.symm
    have herase_le : (S.erase z₀).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      by_contra hne_y
      rw [Finset.mem_erase, Finset.mem_filter] at hy₁ hy₂
      have hy₁_cand := fourTwoSubclaim_mem hk hm hq hq_even φ hunaffected
        (hQ_eq ▸ hy₁.2.1) (hx_cast ▸ hy₁.1) (hy₁.2.2.trans hx_col.symm)
      have hy₂_cand := fourTwoSubclaim_mem hk hm hq hq_even φ hunaffected
        (hQ_eq ▸ hy₂.2.1) (hx_cast ▸ hy₂.1) (hy₂.2.2.trans hx_col.symm)
      exact four_cand_pairwise_ne_color hk hm hq hq_even φ hunaffected x
        y₁ hy₁_cand y₂ hy₂_cand hne_y (hy₁.2.2.trans hy₂.2.2.symm)
    have hcard_S : S.card = (S.erase z₀).card + 1 := (Finset.card_erase_add_one hz₀_S).symm
    omega
  · by_cases hS_empty : S = ∅
    · simp [hS_empty]
    · obtain ⟨z₀, hz₀_S⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
      have hz₀_mem' := Finset.mem_filter.mp hz₀_S
      have hz₀_R1 : z₀ ∈ ringSet k m (j + 1) := by
        rcases mem_doubleRingSet_iff.mp hz₀_mem'.1 with hR0 | hR1
        · exact absurd ⟨z₀, hR0, hz₀_mem'.2⟩ hex
        · exact hR1
      set x : ℤ := (z₀.val : ℤ)
      have hx_mod : x ≡ j + 1 [ZMOD (2 * m : ℕ)] := (mem_ringSet_iff (by omega) hm).mp hz₀_R1
      have hx_cast : (x : ZMod (periodLen k m)) = z₀ := intCast_zmod_val_eq (by omega) hm z₀
      have hx_col : expectedColor k m q φ x = c := by
        rw [← classColor_intCast (by omega) hm φ x, hx_cast, hz₀_mem'.2]
      have hRx_eq : ringSet k m (j + 1) = ringSet k m x := ringSet_eq_of_modEq hx_mod.symm
      have herase_le : (S.erase z₀).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro y₁ hy₁ y₂ hy₂
        by_contra hne_y
        have hy_two : ∀ y ∈ S.erase z₀,
            y = ((x + ((k : ℤ) - 2) * m : ℤ) : ZMod (periodLen k m)) ∨
            y = ((x + (k : ℤ) * m : ℤ) : ZMod (periodLen k m)) := by
          intro y hy
          rw [Finset.mem_erase, Finset.mem_filter] at hy
          have hy_R1 : y ∈ ringSet k m (j + 1) := by
            rcases mem_doubleRingSet_iff.mp hy.2.1 with hR0 | hR1
            · exact absurd ⟨y, hR0, hy.2.2⟩ hex
            · exact hR1
          have hy_Rx : y ∈ ringSet k m x := hRx_eq ▸ hy_R1
          have hy_cand := fourTwoSubclaim_mem hk hm hq hq_even φ hunaffected
            (mem_doubleRingSet_iff.mpr (Or.inl hy_Rx)) (hx_cast ▸ hy.1)
            (hy.2.2.trans hx_col.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_cand
          have hdisj := Finset.disjoint_left.mp (disjoint_ringSet_succ hm x) hy_Rx
          rcases hy_cand with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact absurd ((intCast_mem_ringSet_iff (by omega) hm).mpr
              (modEq_two_mul_add_sub_two_add_one heven x)) (h2 ▸ hdisj)
          · exact Or.inr h3
          · exact absurd ((intCast_mem_ringSet_iff (by omega) hm).mpr
              (modEq_two_mul_add_mul_add_one heven x)) (h4 ▸ hdisj)
        have hcol_ne :
            classColor k m q φ ((x + ((k : ℤ) - 2) * m : ℤ) : ZMod (periodLen k m)) ≠
            classColor k m q φ ((x + (k : ℤ) * m : ℤ) : ZMod (periodLen k m)) := by
          apply classColor_ne_of_zmod_sub (by omega) hm hq hq_even φ hunaffected
            (mem_distSet2_of_even heven hq le_rfl (by rcases hk with rfl | rfl <;> omega))
          right; push_cast; ring
        have hy₁_col : classColor k m q φ y₁ = c :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp hy₁).2).2
        have hy₂_col : classColor k m q φ y₂ = c :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp hy₂).2).2
        rcases hy_two y₁ hy₁ with h1 | h1 <;> rcases hy_two y₂ hy₂ with h2 | h2
        · exact hne_y (h1.trans h2.symm)
        · exact hcol_ne (h1 ▸ h2 ▸ hy₁_col.trans hy₂_col.symm)
        · exact hcol_ne (h2 ▸ h1 ▸ hy₂_col.trans hy₁_col.symm)
        · exact hne_y (h1.trans h2.symm)
      have hcard_S : S.card = (S.erase z₀).card + 1 := (Finset.card_erase_add_one hz₀_S).symm
      omega

/-- Second part of the four-two characterization: every color `c : Fin (k - 1)` appears on
exactly `2` equivalence classes in every double ring `Q_j`. -/
theorem fourTwoSubclaim_card {k m q : ℕ} (hk : k = 6 ∨ k = 8) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (j : ℤ) (c : Fin (k - 1)) :
    ((doubleRingSet k m j).filter (fun z ↦ classColor k m q φ z = c)).card = 2 := by
  have heven : Even k := six_or_eight_even hk
  have hsum : ∑ c' : Fin (k - 1),
      ((doubleRingSet k m j).filter (fun z ↦ classColor k m q φ z = c')).card =
      ∑ _c' : Fin (k - 1), 2 := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (doubleRingSet k m j) Finset.univ
      (fun z ↦ classColor k m q φ z)]
    simp only [Finset.mem_univ, Finset.filter_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [card_doubleRingSet (by omega) heven hm j, Nat.mul_comm]
  have hiff := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun c' : Fin (k - 1) ↦
      ((doubleRingSet k m j).filter (fun z ↦ classColor k m q φ z = c')).card)
    (g := fun _ : Fin (k - 1) ↦ 2)
    (fun c' _ ↦ fourTwoSubclaim_card_le_two hk hm hq hq_even φ hunaffected j c')
  exact hiff.mp hsum c (Finset.mem_univ c)

/-- Combined four-two characterization on double rings `Q_i`. -/
theorem fourTwoSubclaim {k m q : ℕ} (hk : k = 6 ∨ k = 8) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q))) :
    (∀ (i : ℤ) (z : ZMod (periodLen k m)), z ∈ doubleRingSet k m i →
      z ≠ (i : ZMod (periodLen k m)) →
      classColor k m q φ z = expectedColor k m q φ i →
      z ∈ ({((i + ((k : ℤ) - 2) * m : ℤ) : ZMod (periodLen k m)),
            ((i + ((k : ℤ) - 2) * m + 1 : ℤ) : ZMod (periodLen k m)),
            ((i + (k : ℤ) * m : ℤ) : ZMod (periodLen k m)),
            ((i + (k : ℤ) * m + 1 : ℤ) : ZMod (periodLen k m))} :
            Finset (ZMod (periodLen k m)))) ∧
    (∀ (j : ℤ) (c : Fin (k - 1)),
      ((doubleRingSet k m j).filter (fun z ↦ classColor k m q φ z = c)).card = 2) :=
  ⟨fun _ _ hz hne hcol ↦ fourTwoSubclaim_mem hk hm hq hq_even φ hunaffected hz hne hcol,
   fun j c ↦ fourTwoSubclaim_card hk hm hq hq_even φ hunaffected j c⟩

/-- Two-color options for `expectedColor`: every `i : ℤ` agrees in expected color with either
`i - 2` or `i + 2 * m - 2`. -/
theorem twoColorsSubclaim {k m q : ℕ} (hk : k = 6 ∨ k = 8) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (i : ℤ) :
    expectedColor k m q φ i = expectedColor k m q φ (i - 2) ∨
      expectedColor k m q φ i = expectedColor k m q φ (i + 2 * (m : ℤ) - 2) := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne1, hne2⟩
  have heven : Even k := six_or_eight_even hk
  set c : Fin (k - 1) := expectedColor k m q φ i
  have hcard1 := fourTwoSubclaim_card hk hm hq hq_even φ hunaffected (i - 2) c
  have hcard2 := fourTwoSubclaim_card hk hm hq hq_even φ hunaffected (i - 1) c
  have hsplit1 : ((doubleRingSet k m (i - 2)).filter (fun z ↦ classColor k m q φ z = c)).card =
      ((ringSet k m (i - 2)).filter (fun z ↦ classColor k m q φ z = c)).card +
      ((ringSet k m (i - 1)).filter (fun z ↦ classColor k m q φ z = c)).card := by
    rw [doubleRingSet_def, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_ringSet_succ hm _))]
    congr 2; ext z; simp [show (i - 2) + 1 = i - 1 by ring]
  have hsplit2 : ((doubleRingSet k m (i - 1)).filter (fun z ↦ classColor k m q φ z = c)).card =
      ((ringSet k m (i - 1)).filter (fun z ↦ classColor k m q φ z = c)).card +
      ((ringSet k m i).filter (fun z ↦ classColor k m q φ z = c)).card := by
    rw [doubleRingSet_def, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_ringSet_succ hm _))]
    congr 2; ext z; simp [show (i - 1) + 1 = i by ring]
  have hi_mem_Ri : (i : ZMod (periodLen k m)) ∈
      (ringSet k m i).filter (fun z ↦ classColor k m q φ z = c) :=
    Finset.mem_filter.mpr
      ⟨(intCast_mem_ringSet_iff (by omega) hm).mpr Int.ModEq.rfl,
        classColor_intCast (by omega) hm φ i⟩
  have hRi_pos : 0 < ((ringSet k m i).filter (fun z ↦ classColor k m q φ z = c)).card :=
    Finset.card_pos.mpr ⟨_, hi_mem_Ri⟩
  have hRm2_pos : 0 < ((ringSet k m (i - 2)).filter (fun z ↦ classColor k m q φ z = c)).card := by
    omega
  obtain ⟨zx, hzx_mem⟩ := Finset.card_pos.mp hRm2_pos
  rw [Finset.mem_filter] at hzx_mem
  have hzx_Q : zx ∈ (doubleRingSet k m (i - 2)).filter (fun z ↦ classColor k m q φ z = c) :=
    Finset.mem_filter.mpr ⟨mem_doubleRingSet_iff.mpr (Or.inl hzx_mem.1), hzx_mem.2⟩
  have herase_pos :
      0 < (((doubleRingSet k m (i - 2)).filter
        (fun z ↦ classColor k m q φ z = c)).erase zx).card := by
    rw [Finset.card_erase_of_mem hzx_Q, hcard1]; decide
  obtain ⟨zy, hzy_mem⟩ := Finset.card_pos.mp herase_pos
  rw [Finset.mem_erase, Finset.mem_filter] at hzy_mem
  set x : ℤ := (zx.val : ℤ)
  have hx_mod : x ≡ i - 2 [ZMOD (2 * m : ℕ)] := (mem_ringSet_iff (by omega) hm).mp hzx_mem.1
  have hx_cast : (x : ZMod (periodLen k m)) = zx := intCast_zmod_val_eq (by omega) hm zx
  have hx_col : expectedColor k m q φ x = c := by
    rw [← classColor_intCast (by omega) hm φ x, hx_cast, hzx_mem.2]
  have hQ_eq : doubleRingSet k m (i - 2) = doubleRingSet k m x :=
    doubleRingSet_eq_of_modEq hx_mod.symm
  have hi_Rx2 : (i : ZMod (periodLen k m)) ∈ ringSet k m (x + 2) := by
    rw [intCast_mem_ringSet_iff (by omega) hm]
    simpa [show i - 2 + 2 = i by ring] using (hx_mod.symm).add_right 2
  obtain ⟨t, ht_eq⟩ := mem_ringSet_exists (by omega) heven hm hi_Rx2
  have hi_col_t :
      expectedColor k m q φ (x + 2 + 2 * (m : ℤ) * t.val) = expectedColor k m q φ x := by
    have ht_eq' : (i : ZMod (periodLen k m)) =
        ((x + 2 + 2 * (m : ℤ) * t.val : ℤ) : ZMod (periodLen k m)) := by
      simpa [add_assoc] using ht_eq
    rw [← expectedColor_periodic_int ((ZMod.intCast_eq_intCast_iff _ _ _).mp ht_eq')]
    exact hx_col.symm
  have hi_two : (i : ZMod (periodLen k m)) =
      ((x + 2 + ((k : ℤ) - 2) * m : ℤ) : ZMod (periodLen k m)) ∨
      (i : ZMod (periodLen k m)) = ((x + 2 + (k : ℤ) * m : ℤ) : ZMod (periodLen k m)) := by
    have hne_d : ∀ d : ℕ, d ∈ distSet k m q → 2 * m * t.val + 2 = d → False := by
      intro d hd hdeq
      have hdiff : (x + 2 + 2 * (m : ℤ) * t.val) - x = (d : ℤ) := by
        have : (2 * (m : ℤ) * t.val + 2 : ℤ) = (d : ℤ) := by exact_mod_cast hdeq
        linarith
      exact distanceEdgeSubclaim (by omega) hm hq hq_even φ hunaffected hd
        (Or.inl (by rw [hdiff])) hi_col_t
    have ht_lt : t.val < k - 1 := t.isLt
    have hsplit : t.val = 0 ∨ (1 ≤ t.val ∧ 2 * t.val ≤ k - 4) ∨ 2 * t.val = k - 2 ∨
        2 * t.val = k ∨ (k + 2 ≤ 2 * t.val ∧ t.val < k - 2) ∨ t.val = k - 2 := by
      rcases hk with rfl | rfl <;> omega
    rcases hsplit with ht0 | ⟨ht1, ht_hi⟩ | htm2 | htk | ⟨ht_lo, ht_hi⟩ | htl
    · have ht' : (i : ZMod (periodLen k m)) = ((x + 2 : ℤ) : ZMod (periodLen k m)) := by
        simpa [ht0] using ht_eq
      have hx_i2 : x ≡ i - 2 [ZMOD periodLen k m] := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_sub, Int.cast_ofNat, ht']; push_cast; ring
      exact absurd (hx_col.symm.trans (expectedColor_periodic_int hx_i2)) hne1
    · refine False.elim (hne_d (2 * m * t.val + 2) ?_ rfl)
      refine mem_distSet2_of_even heven hq
        (le_trans (Nat.le_mul_of_pos_right _ ht1) (Nat.le_add_right _ _)) ?_
      have h1 : 2 * m * t.val ≤ (k - 4) * m := by
        calc 2 * m * t.val = (2 * t.val) * m := by ring
          _ ≤ (k - 4) * m := Nat.mul_le_mul_right m ht_hi
      omega
    · left
      have hmul : 2 * (m : ℤ) * t.val = ((k : ℤ) - 2) * m := by
        have hz : ((2 * t.val : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
        push_cast at hz
        calc 2 * (m : ℤ) * t.val = ((2 : ℤ) * t.val) * m := by ring
          _ = ((k : ℤ) - 2) * m := by rw [hz]
      rw [ht_eq]; congr 1; linarith
    · right
      have hmul : 2 * (m : ℤ) * t.val = (k : ℤ) * m := by
        have hz : (2 * t.val : ℤ) = (k : ℤ) := by exact_mod_cast htk
        calc 2 * (m : ℤ) * t.val = (2 * t.val : ℤ) * m := by ring
          _ = (k : ℤ) * m := by rw [hz]
      rw [ht_eq]; congr 1; linarith
    · refine False.elim (hne_d (2 * m * t.val + 2) ?_ rfl)
      refine mem_distSet3_of_even heven hq ?_ ?_
      · have h1 : (k + 2) * m ≤ 2 * m * t.val := by
          calc (k + 2) * m ≤ (2 * t.val) * m := Nat.mul_le_mul_right m ht_lo
            _ = 2 * m * t.val := by ring
        omega
      · have h1 : 2 * m * t.val ≤ (2 * k - 6) * m := by
          calc 2 * m * t.val = (2 * t.val) * m := by ring
            _ ≤ (2 * k - 6) * m := Nat.mul_le_mul_right m (by omega)
        have hm2 : (2 * k - 6) * m + 2 * m = (2 * k - 4) * m := by
          rw [← Nat.add_mul, show 2 * k - 6 + 2 = 2 * k - 4 by rcases hk with rfl | rfl <;> omega]
        omega
    · have ht_mod : (x + 2 + 2 * (m : ℤ) * t.val) ≡ x + 2 - 2 * m [ZMOD periodLen k m] := by
        rw [Int.modEq_iff_dvd, htl, periodLen_int_of_even (by omega) heven]
        refine ⟨-1, ?_⟩
        rw [show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega,
          show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]
        ring
      have hi_mod : i ≡ x + 2 - 2 * m [ZMOD periodLen k m] :=
        ((ZMod.intCast_eq_intCast_iff _ _ _).mp ht_eq).trans (by simpa [add_assoc] using ht_mod)
      rw [Int.modEq_iff_dvd] at hi_mod
      obtain ⟨q', hq'⟩ := hi_mod
      have hx_i2m : x ≡ i + 2 * (m : ℤ) - 2 [ZMOD periodLen k m] :=
        Int.modEq_iff_dvd.mpr ⟨-q', by linarith⟩
      exact absurd (hx_col.symm.trans (expectedColor_periodic_int hx_i2m)) hne2
  have hzy_cand := fourTwoSubclaim_mem hk hm hq hq_even φ hunaffected
    (hQ_eq ▸ hzy_mem.2.1) (hx_cast ▸ hzy_mem.1) (hzy_mem.2.2.trans hx_col.symm)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzy_cand
  have hcol_izy : classColor k m q φ (i : ZMod (periodLen k m)) = classColor k m q φ zy :=
    (classColor_intCast (by omega) hm φ i).trans hzy_mem.2.2.symm
  have hne_dist_zy : ∀ d : ℕ, d ∈ distSet k m q →
      ((i : ZMod (periodLen k m)) - zy = (d : ZMod (periodLen k m)) ∨
        zy - (i : ZMod (periodLen k m)) = (d : ZMod (periodLen k m))) → False :=
    fun d hd hsub ↦ classColor_ne_of_zmod_sub (by omega) hm hq hq_even φ hunaffected hd hsub
      hcol_izy
  have hzy_ne2 : zy = (i : ZMod (periodLen k m)) - 2 → False := by
    intro h
    have heq : zy = ((i - 2 : ℤ) : ZMod (periodLen k m)) := by rw [h]; push_cast; ring
    have hcol2 : c = expectedColor k m q φ (i - 2) := by
      rw [← hzy_mem.2.2, heq, classColor_intCast (by omega) hm]
    exact hne1 hcol2
  have hzy_ne2m2 : zy = (i : ZMod (periodLen k m)) + 2 * (m : ZMod (periodLen k m)) - 2 →
      False := by
    intro h
    have heq : zy = ((i + 2 * (m : ℤ) - 2 : ℤ) : ZMod (periodLen k m)) := by
      rw [h]; push_cast; ring
    have hcol2 : c = expectedColor k m q φ (i + 2 * (m : ℤ) - 2) := by
      rw [← hzy_mem.2.2, heq, classColor_intCast (by omega) hm]
    exact hne2 hcol2
  rcases hi_two with hi1 | hi2 <;> rcases hzy_cand with hz1 | hz2 | hz3 | hz4
  · apply hzy_ne2; rw [hz1, hi1]; push_cast; ring
  · refine hne_dist_zy 1 (mem_distSet_one hm) (Or.inl ?_); rw [hi1, hz2]; push_cast; ring
  · apply hzy_ne2m2; rw [hz3, hi1]; push_cast; ring
  · refine hne_dist_zy (2 * m - 1) (mem_distSet_two_mul_sub_one hm) (Or.inr ?_)
    rw [hi1, hz4, Nat.cast_sub (by omega)]; push_cast; ring
  · refine hne_dist_zy (2 * m + 2)
      (mem_distSet2_of_even heven hq (by omega) (by rcases hk with rfl | rfl <;> omega))
      (Or.inl ?_)
    rw [hi2, hz1]; push_cast; ring
  · refine hne_dist_zy (2 * m + 1)
      (mem_distSet2_of_even heven hq (by omega) (by rcases hk with rfl | rfl <;> omega))
      (Or.inl ?_)
    rw [hi2, hz2]; push_cast; ring
  · apply hzy_ne2; rw [hz3, hi2]; push_cast; ring
  · refine hne_dist_zy 1 (mem_distSet_one hm) (Or.inl ?_); rw [hi2, hz4]; push_cast; ring

/-- Starting-point invariance modulo `2 * m`: if `i ≡ j [ZMOD (2 * m : ℕ)]`, then
`expectedColor k m q φ i = expectedColor k m q φ (i - 2)` holds if and only if
`expectedColor k m q φ j = expectedColor k m q φ (j - 2)`. -/
theorem sameChoiceSubclaim {k m q : ℕ} (hk : k = 6 ∨ k = 8) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i j : ℤ} (hmod : i ≡ j [ZMOD (2 * m : ℕ)]) :
    expectedColor k m q φ i = expectedColor k m q φ (i - 2) ↔
      expectedColor k m q φ j = expectedColor k m q φ (j - 2) := by
  have heven : Even k := six_or_eight_even hk
  have hstep : ∀ x : ℤ,
      expectedColor k m q φ x ≠ expectedColor k m q φ (x - 2) →
      expectedColor k m q φ (x + 2 * (m : ℤ)) ≠
        expectedColor k m q φ (x + 2 * (m : ℤ) - 2) := by
    intro x hne heq
    rcases twoColorsSubclaim hk hm hq hq_even φ hunaffected x with h1 | h2
    · exact hne h1
    · exact distanceEdgeSubclaim (by omega) hm hq hq_even φ hunaffected
        (mem_distSet2_of_even heven hq le_rfl (by rcases hk with rfl | rfl <;> omega))
        (Or.inl (show (x + 2 * (m : ℤ)) - x ≡ ((2 * m : ℕ) : ℤ) [ZMOD periodLen k m] by
          push_cast; rw [show x + 2 * (m : ℤ) - x = 2 * (m : ℤ) by ring]))
        (heq.trans h2.symm)
  have hiter : ∀ (a : ℕ) (x : ℤ),
      expectedColor k m q φ x ≠ expectedColor k m q φ (x - 2) →
      expectedColor k m q φ (x + 2 * (m : ℤ) * a) ≠
        expectedColor k m q φ (x + 2 * (m : ℤ) * a - 2) := by
    intro a
    induction a with
    | zero => intro x h; simpa using h
    | succ a ih =>
      intro x h
      simpa [Nat.cast_add, Nat.cast_one, mul_add, add_assoc] using
        hstep (x + 2 * (m : ℤ) * a) (ih x h)
  have hdir : ∀ {x y : ℤ}, x ≡ y [ZMOD (2 * m : ℕ)] →
      expectedColor k m q φ x ≠ expectedColor k m q φ (x - 2) →
      expectedColor k m q φ y ≠ expectedColor k m q φ (y - 2) := by
    intro x y hxy hne
    rw [Int.modEq_iff_dvd] at hxy
    obtain ⟨t, ht⟩ := hxy
    have hcast : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
    rw [hcast] at ht
    have ht' : y - x = 2 * (m : ℤ) * t := by linarith
    have hk1_pos : (0 : ℤ) < ((k - 1 : ℕ) : ℤ) := by omega
    set r : ℤ := t % ((k - 1 : ℕ) : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ hk1_pos.ne'
    let a : ℕ := r.toNat
    have ha_eq : (a : ℤ) = r := by dsimp [a]; omega
    have hmod_n' : x + 2 * (m : ℤ) * a ≡ y [ZMOD periodLen k m] := by
      rw [Int.modEq_iff_dvd, periodLen_int_of_even (by omega) heven]
      refine ⟨t / ((k - 1 : ℕ) : ℤ), ?_⟩
      have ht_sub : t - (a : ℤ) = ((k - 1 : ℕ) : ℤ) * (t / ((k - 1 : ℕ) : ℤ)) := by
        rw [ha_eq]; dsimp [r]; linarith [Int.mul_ediv_add_emod t ((k - 1 : ℕ) : ℤ)]
      calc y - (x + 2 * (m : ℤ) * a)
          = 2 * (m : ℤ) * (t - (a : ℤ)) := by linarith [ht']
        _ = 2 * (m : ℤ) * ((k - 1 : ℕ) : ℤ) * (t / ((k - 1 : ℕ) : ℤ)) := by
            rw [ht_sub]; ring
    rw [← expectedColor_periodic_int hmod_n', ← expectedColor_periodic_int (hmod_n'.sub_right 2)]
    exact hiter a x hne
  exact not_iff_not.mp ⟨fun h ↦ hdir hmod h, fun h ↦ hdir hmod.symm h⟩

/-- Every color `c : Fin (k - 1)` appears on exactly one equivalence class in each ring
`ringSet k m x`. -/
theorem eachColorRingSubclaim {k m q : ℕ} (hk : k = 6 ∨ k = 8) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (c : Fin (k - 1)) (x : ℤ) :
    ((ringSet k m x).filter (fun z ↦ classColor k m q φ z = c)).card = 1 := by
  have heven : Even k := six_or_eight_even hk
  have hle_one : ∀ c' : Fin (k - 1),
      ((ringSet k m x).filter (fun z ↦ classColor k m q φ z = c')).card ≤ 1 := by
    intro c'
    by_contra hgt
    obtain ⟨z₁, hz₁, z₂, hz₂, hz_ne⟩ := Finset.one_lt_card.mp (by omega :
      1 < ((ringSet k m x).filter (fun z ↦ classColor k m q φ z = c')).card)
    rw [Finset.mem_filter] at hz₁ hz₂
    set i₀ : ℤ := (z₁.val : ℤ)
    set j₀ : ℤ := (z₂.val : ℤ)
    have hi₀_mod : i₀ ≡ x [ZMOD (2 * m : ℕ)] := (mem_ringSet_iff (by omega) hm).mp hz₁.1
    have hi₀_cast : (i₀ : ZMod (periodLen k m)) = z₁ := intCast_zmod_val_eq (by omega) hm z₁
    have hj₀_cast : (j₀ : ZMod (periodLen k m)) = z₂ := intCast_zmod_val_eq (by omega) hm z₂
    have hi₀_col : expectedColor k m q φ i₀ = c' := by
      rw [← classColor_intCast (by omega) hm φ i₀, hi₀_cast, hz₁.2]
    have hj₀_col : expectedColor k m q φ j₀ = c' := by
      rw [← classColor_intCast (by omega) hm φ j₀, hj₀_cast, hz₂.2]
    have hz₂_Ri₀ : z₂ ∈ ringSet k m i₀ := (ringSet_eq_of_modEq hi₀_mod.symm) ▸ hz₂.1
    have hz₂_cand := fourTwoSubclaim_mem hk hm hq hq_even φ hunaffected
      (mem_doubleRingSet_iff.mpr (Or.inl hz₂_Ri₀)) (hi₀_cast ▸ hz_ne.symm)
      (hz₂.2.trans hi₀_col.symm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂_cand
    have hdisj := Finset.disjoint_left.mp (disjoint_ringSet_succ hm i₀) hz₂_Ri₀
    have hij_or : (j₀ : ZMod (periodLen k m)) =
          ((i₀ + ((k : ℤ) - 2) * m : ℤ) : ZMod (periodLen k m)) ∨
        (j₀ : ZMod (periodLen k m)) = ((i₀ + (k : ℤ) * m : ℤ) : ZMod (periodLen k m)) := by
      rw [hj₀_cast]
      rcases hz₂_cand with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact absurd ((intCast_mem_ringSet_iff (by omega) hm).mpr
          (modEq_two_mul_add_sub_two_add_one heven i₀)) (h2 ▸ hdisj)
      · exact Or.inr h3
      · exact absurd ((intCast_mem_ringSet_iff (by omega) hm).mpr
          (modEq_two_mul_add_mul_add_one heven i₀)) (h4 ▸ hdisj)
    have hex_pair : ∃ i j : ℤ,
        expectedColor k m q φ i = c' ∧ expectedColor k m q φ j = c' ∧
          j ≡ i + ((k : ℤ) - 2) * m [ZMOD periodLen k m] := by
      rcases hij_or with h | h
      · exact ⟨i₀, j₀, hi₀_col, hj₀_col, (ZMod.intCast_eq_intCast_iff _ _ _).mp h⟩
      · refine ⟨j₀, i₀, hj₀_col, hi₀_col, ?_⟩
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_add, h]
        have hn_eq : ((periodLen k m : ℤ) : ZMod (periodLen k m)) = 0 := by simp
        have hsum : (k : ℤ) * m + ((k : ℤ) - 2) * m = (periodLen k m : ℤ) := by
          rw [periodLen_int_of_even (by omega) heven,
            show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega]; ring
        push_cast
        rw [show (i₀ : ZMod (periodLen k m)) + (k : ZMod (periodLen k m)) * m +
              ((k : ZMod (periodLen k m)) - 2) * m =
            (i₀ : ZMod (periodLen k m)) + (((k : ℤ) * m + ((k : ℤ) - 2) * m : ℤ) :
              ZMod (periodLen k m)) by push_cast; ring, hsum, hn_eq, add_zero]
    obtain ⟨i, j, hi_c, hj_c, hij_mod⟩ := hex_pair
    have hij_2m : j ≡ i [ZMOD (2 * m : ℕ)] := by
      have hdvd : (((2 * m : ℕ) : ℤ)) ∣ (periodLen k m : ℤ) :=
        Int.natCast_dvd_natCast.mpr (two_mul_dvd_periodLen (by omega))
      refine (hij_mod.of_dvd hdvd).trans ?_
      have h1 := modEq_two_mul_add_sub_two_add_one (m := m) heven i
      rw [Int.modEq_iff_dvd] at h1 ⊢
      obtain ⟨r, hr⟩ := h1
      exact ⟨r, by linarith⟩
    have hind : ∀ l : ℕ,
        expectedColor k m q φ (i + 2 * (l : ℤ)) = c' ∧
          expectedColor k m q φ (j + 2 * (l : ℤ)) = c' := by
      intro l
      induction l with
      | zero => simpa using ⟨hi_c, hj_c⟩
      | succ l ih =>
        rcases ih with ⟨ih_i, ih_j⟩
        have hopt := twoColorsSubclaim hk hm hq hq_even φ hunaffected
          (j + 2 * (l : ℤ) + 2 - 2 * (m : ℤ))
        have hdiff_mod : (j + 2 * (l : ℤ) + 2 - 2 * (m : ℤ)) - (i + 2 * (l : ℤ)) ≡
            (((k - 4) * m + 2 : ℕ) : ℤ) [ZMOD periodLen k m] := by
          rw [show (j + 2 * (l : ℤ) + 2 - 2 * (m : ℤ)) - (i + 2 * (l : ℤ)) =
            j - i + 2 - 2 * (m : ℤ) by ring]
          refine (((hij_mod.sub_right i).add_right 2).sub_right (2 * (m : ℤ))).trans ?_
          rw [Int.modEq_iff_dvd]
          refine ⟨0, ?_⟩
          push_cast; rw [show ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 by omega]; ring
        have hne_mid : expectedColor k m q φ (j + 2 * (l : ℤ) + 2 - 2 * (m : ℤ)) ≠
            expectedColor k m q φ (i + 2 * (l : ℤ)) :=
          distanceEdgeSubclaim (by omega) hm hq hq_even φ hunaffected
            (mem_distSet2_of_even heven hq (by rcases hk with rfl | rfl <;> omega) le_rfl)
            (Or.inl hdiff_mod)
        have hmid_eq : expectedColor k m q φ (j + 2 * (l : ℤ) + 2 - 2 * (m : ℤ)) =
            expectedColor k m q φ (j + 2 * (l : ℤ) + 2 - 2 * (m : ℤ) - 2) := by
          rcases hopt with h1 | h2
          · exact h1
          · rw [show j + 2 * (l : ℤ) + 2 - 2 * (m : ℤ) + 2 * (m : ℤ) - 2 =
              j + 2 * (l : ℤ) by ring] at h2
            exact absurd (h2.trans (ih_j.trans ih_i.symm)) hne_mid
        have hmod_j : j + 2 * (l : ℤ) + 2 - 2 * (m : ℤ) ≡
            j + 2 * ((l + 1 : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := by
          rw [Int.modEq_iff_dvd]; exact ⟨1, by push_cast; ring⟩
        have hj_next := (sameChoiceSubclaim hk hm hq hq_even φ hunaffected hmod_j).mp hmid_eq
        have hi_next := (sameChoiceSubclaim hk hm hq hq_even φ hunaffected
          (hmod_j.trans (hij_2m.add_right _))).mp hmid_eq
        rw [show j + 2 * ((l + 1 : ℕ) : ℤ) - 2 = j + 2 * (l : ℤ) by push_cast; ring] at hj_next
        rw [show i + 2 * ((l + 1 : ℕ) : ℤ) - 2 = i + 2 * (l : ℤ) by push_cast; ring] at hi_next
        exact ⟨hi_next.trans ih_i, hj_next.trans ih_j⟩
    exact distanceEdgeSubclaim (by omega) hm hq hq_even φ hunaffected
      (mem_distSet2_of_even heven hq le_rfl (by rcases hk with rfl | rfl <;> omega))
      (Or.inl (show (i + 2 * (m : ℤ)) - i ≡ ((2 * m : ℕ) : ℤ) [ZMOD periodLen k m] by
        push_cast; rw [show i + 2 * (m : ℤ) - i = 2 * (m : ℤ) by ring]))
      ((hind m).1.trans hi_c.symm)
  have hsum : ∑ c' : Fin (k - 1),
      ((ringSet k m x).filter (fun z ↦ classColor k m q φ z = c')).card =
      ∑ _c' : Fin (k - 1), 1 := by
    rw [Finset.sum_card_fiberwise_eq_card_filter (ringSet k m x) Finset.univ
      (fun z ↦ classColor k m q φ z)]
    simp only [Finset.mem_univ, Finset.filter_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    exact card_ringSet (by omega) heven hm x
  have hiff := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun c' : Fin (k - 1) ↦
      ((ringSet k m x).filter (fun z ↦ classColor k m q φ z = c')).card)
    (g := fun _ : Fin (k - 1) ↦ 1) (fun c' _ ↦ hle_one c')
  exact hiff.mp hsum c (Finset.mem_univ c)

end DistanceAndSubclaims

/-! ### 3. Main Structure Claim for `k ∈ {6, 8}` -/

section StructureClaim

private lemma walk_eq_of_no_start {k m q : ℕ} (φ : ZMod (orderN k m q) → Fin (k - 1))
    (u : ℤ) (j : ℤ) (d : ℕ)
    (hstep : ∀ r : ℕ, r < d →
      expectedColor k m q φ (u + 2 * ((r : ℤ) + 1) + 2 * (m : ℤ) * j) =
        expectedColor k m q φ (u + 2 * (r : ℤ) + 2 * (m : ℤ) * j)) :
    expectedColor k m q φ (u + 2 * (d : ℤ) + 2 * (m : ℤ) * j) =
      expectedColor k m q φ (u + 2 * (m : ℤ) * j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := hstep d (Nat.lt_succ_self d)
    have h2 := ih (fun r hr ↦ hstep r (Nat.lt_succ_of_lt hr))
    push_cast at h1 ⊢
    exact h1.trans h2

private lemma exists_unique_start_of_parity {k m q : ℕ} (hk : k = 6 ∨ k = 8) (hm : 1 ≤ m)
    (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (x : ℤ) :
    ∃ t : ℤ, t ≡ x [ZMOD 2] ∧
      ∀ y : ℤ, y ≡ x [ZMOD 2] →
        (expectedColor k m q φ y ≠ expectedColor k m q φ (y - 2) ↔
          ∃ a : ℤ, y = t + 2 * (m : ℤ) * a) := by
  classical
  have heven : Even k := six_or_eight_even hk
  let candSet : Finset ℤ := (Finset.range m).image fun j : ℕ ↦ x + 2 * ((j : ℤ) + 1)
  let startSet : Finset ℤ :=
    candSet.filter fun t ↦ expectedColor k m q φ t ≠ expectedColor k m q φ (t - 2)
  set s : ℕ := startSet.card
  let emb : Fin s ↪o ℤ := startSet.orderEmbOfFin rfl
  let seq : ℕ → ℤ := fun i ↦ if hi : 1 ≤ i ∧ i ≤ s then emb ⟨i - 1, by omega⟩ else x
  have hcand_spec : ∀ y : ℤ, y ∈ candSet ↔ x + 2 ≤ y ∧ y ≤ x + 2 * (m : ℤ) ∧ y ≡ x [ZMOD 2] := by
    intro y
    simp only [candSet, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, by omega, Int.modEq_iff_dvd.mpr ⟨-((j : ℤ) + 1), by ring⟩⟩
    · rintro ⟨hlo, hhi, hmod⟩
      obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hmod
      exact ⟨((-d) - 1).toNat, by omega, by omega⟩
  have hseq_zero : seq 0 = x := by simp [seq]
  have hseq_mem : ∀ i : ℕ, 1 ≤ i → i ≤ s → seq i ∈ startSet := by
    intro i hi1 hi2
    have hseq_eq : seq i = emb ⟨i - 1, by omega⟩ := by
      dsimp [seq]; split_ifs with h <;> [rfl; omega]
    rw [hseq_eq]
    exact Finset.orderEmbOfFin_mem startSet rfl ⟨i - 1, by omega⟩
  have hseq_bounds : ∀ i : ℕ, i ≤ s → x ≤ seq i ∧ seq i ≤ x + 2 * (m : ℤ) ∧ seq i ≡ x [ZMOD 2] := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [hseq_zero]; exact ⟨le_rfl, by omega, Int.ModEq.rfl⟩
    · have hsp := (hcand_spec (seq i)).mp (Finset.mem_filter.mp (hseq_mem i hi_pos hi)).1
      exact ⟨by omega, hsp.2.1, hsp.2.2⟩
  have hseq_lt : ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ ≤ s → seq i₁ < seq i₂ := by
    intro i₁ i₂ h12 hi₂
    rcases Nat.eq_zero_or_pos i₁ with rfl | hi₁_pos
    · rw [hseq_zero]
      linarith [(hcand_spec (seq i₂)).mp (Finset.mem_filter.mp (hseq_mem i₂ h12 hi₂)).1 |>.1]
    · have h1 : seq i₁ = emb ⟨i₁ - 1, by omega⟩ := by
        dsimp [seq]; split_ifs with h <;> [rfl; omega]
      have h2 : seq i₂ = emb ⟨i₂ - 1, by omega⟩ := by
        dsimp [seq]; split_ifs with h <;> [rfl; omega]
      rw [h1, h2, emb.lt_iff_lt]; simp only [Fin.mk_lt_mk]; omega
  have hmem_start_seq : ∀ y ∈ startSet, ∃ i : ℕ, 1 ≤ i ∧ i ≤ s ∧ y = seq i := by
    intro y hy
    rw [← Finset.image_orderEmbOfFin_univ startSet rfl, Finset.mem_image] at hy
    obtain ⟨u, -, hu⟩ := hy
    refine ⟨u.val + 1, by omega, u.isLt, ?_⟩
    rw [← hu]
    dsimp [seq]; split_ifs with h <;> [rfl; omega]
  have hs_pos : 1 ≤ s := by
    by_contra hs0
    have hs_eq : s = 0 := by omega
    have hempty : startSet = ∅ := Finset.card_eq_zero.mp hs_eq
    have hno : ∀ r : ℕ, r < m →
        expectedColor k m q φ (x + 2 * ((r : ℤ) + 1) + 2 * (m : ℤ) * 0) =
          expectedColor k m q φ (x + 2 * (r : ℤ) + 2 * (m : ℤ) * 0) := by
      intro r hr
      have hmem_cand : x + 2 * ((r : ℤ) + 1) ∈ candSet :=
        Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩
      have hnmem : x + 2 * ((r : ℤ) + 1) ∉ startSet := by simp [hempty]
      have heq : expectedColor k m q φ (x + 2 * ((r : ℤ) + 1)) =
          expectedColor k m q φ (x + 2 * ((r : ℤ) + 1) - 2) := by
        by_contra hne; exact hnmem (Finset.mem_filter.mpr ⟨hmem_cand, hne⟩)
      simpa [show x + 2 * ((r : ℤ) + 1) - 2 = x + 2 * (r : ℤ) by ring] using heq
    have hwalk := walk_eq_of_no_start φ x 0 m hno
    simp only [mul_zero, add_zero] at hwalk
    exact distanceEdgeSubclaim (by omega) hm hq hq_even φ hunaffected
      (mem_distSet2_of_even heven hq le_rfl (by rcases hk with rfl | rfl <;> omega))
      (Or.inl (show (x + 2 * (m : ℤ)) - x ≡ ((2 * m : ℕ) : ℤ) [ZMOD periodLen k m] by
        push_cast; rw [show x + 2 * (m : ℤ) - x = 2 * (m : ℤ) by ring])) hwalk
  have hbetween : ∀ i : ℕ, 1 ≤ i → i ≤ s → ∀ y : ℤ,
      seq (i - 1) < y → y < seq i → y ≡ x [ZMOD 2] →
      expectedColor k m q φ y = expectedColor k m q φ (y - 2) := by
    intro i hi1 hi2 y hy1 hy2 hy_mod
    have hlo : x + 2 ≤ y := by
      have hb := (hseq_bounds (i - 1) (by omega)).1
      obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp
        (by simpa using hy_mod.sub (hseq_bounds (i - 1) (by omega)).2.2 :
          y - seq (i - 1) ≡ 0 [ZMOD 2])
      omega
    have hy_cand : y ∈ candSet :=
      (hcand_spec y).mpr ⟨hlo, by linarith [(hseq_bounds i hi2).2.1], hy_mod⟩
    have hy_nmem : y ∉ startSet := by
      intro hy_start
      obtain ⟨u, hu1, hu2, rfl⟩ := hmem_start_seq y hy_start
      have hu_gt : i - 1 < u := by
        by_contra hle
        rcases eq_or_lt_of_le (by omega : u ≤ i - 1) with rfl | hlt
        · exact lt_irrefl _ hy1
        · exact lt_asymm hy1 (hseq_lt u (i - 1) hlt (by omega))
      have hu_lt : u < i := by
        by_contra hle
        rcases eq_or_lt_of_le (by omega : i ≤ u) with rfl | hlt
        · exact lt_irrefl _ hy2
        · exact lt_asymm hy2 (hseq_lt i u hlt hu2)
      omega
    by_contra hne
    exact hy_nmem (Finset.mem_filter.mpr ⟨hy_cand, hne⟩)
  have hnext_line : ∀ i : ℕ, 1 ≤ i → i ≤ s → ∀ j : ℤ,
      expectedColor k m q φ (seq i + 2 * (m : ℤ) * j) =
        expectedColor k m q φ (seq (i - 1) + 2 * (m : ℤ) * (j + 1)) := by
    intro i hi1 hi2 j
    obtain ⟨q₀, hq₀⟩ := Int.modEq_iff_dvd.mp (by
      simpa using (hseq_bounds i hi2).2.2.sub (hseq_bounds (i - 1) (by omega)).2.2 :
        seq i - seq (i - 1) ≡ 0 [ZMOD 2])
    have hlt_seq := hseq_lt (i - 1) i (by omega) hi2
    let d : ℕ := ((-q₀) - 1).toNat
    have hd_eq : seq i - 2 = seq (i - 1) + 2 * (d : ℤ) := by dsimp [d]; omega
    have hstep_walk : ∀ r : ℕ, r < d →
        expectedColor k m q φ (seq (i - 1) + 2 * ((r : ℤ) + 1) + 2 * (m : ℤ) * (j + 1)) =
          expectedColor k m q φ (seq (i - 1) + 2 * (r : ℤ) + 2 * (m : ℤ) * (j + 1)) := by
      intro r hr
      set y : ℤ := seq (i - 1) + 2 * ((r : ℤ) + 1)
      have hy_mod : y ≡ x [ZMOD 2] :=
        (Int.modEq_iff_dvd.mpr ⟨-((r : ℤ) + 1), by dsimp [y]; ring⟩).trans
          (hseq_bounds (i - 1) (by omega)).2.2
      have hyeq := hbetween i hi1 hi2 y (by dsimp [y]; omega) (by dsimp [y]; omega) hy_mod
      have hmod2m : y ≡ y + 2 * (m : ℤ) * (j + 1) [ZMOD (2 * m : ℕ)] :=
        Int.modEq_iff_dvd.mpr ⟨j + 1, by push_cast; ring⟩
      simpa [y, show y + 2 * (m : ℤ) * (j + 1) - 2 =
        seq (i - 1) + 2 * (r : ℤ) + 2 * (m : ℤ) * (j + 1) by dsimp [y]; ring] using
        (sameChoiceSubclaim hk hm hq hq_even φ hunaffected hmod2m).mp hyeq
    have hwalk := walk_eq_of_no_start φ (seq (i - 1)) (j + 1) d hstep_walk
    rw [← hd_eq] at hwalk
    have hsi_start : expectedColor k m q φ (seq i) ≠ expectedColor k m q φ (seq i - 2) :=
      (Finset.mem_filter.mp (hseq_mem i hi1 hi2)).2
    have hmod_si : seq i ≡ seq i + 2 * (m : ℤ) * j [ZMOD (2 * m : ℕ)] :=
      Int.modEq_iff_dvd.mpr ⟨j, by push_cast; ring⟩
    have hsi_shift_start : expectedColor k m q φ (seq i + 2 * (m : ℤ) * j) ≠
        expectedColor k m q φ (seq i + 2 * (m : ℤ) * j - 2) :=
      (not_iff_not.mpr (sameChoiceSubclaim hk hm hq hq_even φ hunaffected hmod_si)).mp hsi_start
    rcases twoColorsSubclaim hk hm hq hq_even φ hunaffected (seq i + 2 * (m : ℤ) * j) with h1 | h2
    · exact absurd h1 hsi_shift_start
    · have h2' : expectedColor k m q φ (seq i + 2 * (m : ℤ) * j) =
          expectedColor k m q φ (seq i - 2 + 2 * (m : ℤ) * (j + 1)) := by
        simpa [show seq i + 2 * (m : ℤ) * j + 2 * (m : ℤ) - 2 =
          seq i - 2 + 2 * (m : ℤ) * (j + 1) by ring] using h2
      exact h2'.trans hwalk
  have hstart_colors : ∀ i : ℕ, i ≤ s → ∀ j : ℤ,
      expectedColor k m q φ (seq i + 2 * (m : ℤ) * j) =
        expectedColor k m q φ (x + 2 * (m : ℤ) * (j + (i : ℤ))) := by
    intro i
    induction i with
    | zero => intro _ j; simp [hseq_zero]
    | succ i ih =>
      intro hi j
      have h1 := hnext_line (i + 1) (by omega) hi j
      have h2 := ih (by omega) (j + 1)
      simp only [Nat.add_sub_cancel] at h1
      rw [h1, h2]; congr 1; push_cast; ring
  have hs_mod : (k - 1) ∣ (s - 1) := by
    have hlast_mod : x + 2 * (m : ℤ) - seq s ≡ 0 [ZMOD 2] := by
      obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp (hseq_bounds s le_rfl).2.2
      exact Int.modEq_iff_dvd.mpr ⟨-(m + d), by linarith⟩
    obtain ⟨q₀, hq₀⟩ := Int.modEq_iff_dvd.mp hlast_mod
    have hle_last := (hseq_bounds s le_rfl).2.1
    let d : ℕ := (-q₀).toNat
    have hd_eq : x + 2 * (m : ℤ) = seq s + 2 * (d : ℤ) := by dsimp [d]; omega
    have hstep_top : ∀ r : ℕ, r < d →
        expectedColor k m q φ (seq s + 2 * ((r : ℤ) + 1) + 2 * (m : ℤ) * 0) =
          expectedColor k m q φ (seq s + 2 * (r : ℤ) + 2 * (m : ℤ) * 0) := by
      intro r hr
      set y : ℤ := seq s + 2 * ((r : ℤ) + 1)
      have hy_gt : seq s < y := by dsimp [y]; omega
      have hy_mod : y ≡ x [ZMOD 2] :=
        (Int.modEq_iff_dvd.mpr ⟨-((r : ℤ) + 1), by dsimp [y]; ring⟩).trans
          (hseq_bounds s le_rfl).2.2
      have hy_cand : y ∈ candSet :=
        (hcand_spec y).mpr ⟨by linarith [(hseq_bounds s le_rfl).1], by dsimp [y]; omega, hy_mod⟩
      have hy_nmem : y ∉ startSet := by
        intro hy_start
        obtain ⟨u, hu1, hu2, hyu⟩ := hmem_start_seq y hy_start
        rw [hyu] at hy_gt
        rcases eq_or_lt_of_le hu2 with rfl | hlt
        · exact lt_irrefl _ hy_gt
        · exact lt_asymm hy_gt (hseq_lt u s hlt le_rfl)
      have heq : expectedColor k m q φ y = expectedColor k m q φ (y - 2) := by
        by_contra hne; exact hy_nmem (Finset.mem_filter.mpr ⟨hy_cand, hne⟩)
      simpa [y, show y - 2 = seq s + 2 * (r : ℤ) by dsimp [y]; ring] using heq
    have hwalk_top := walk_eq_of_no_start φ (seq s) 0 d hstep_top
    rw [mul_zero, add_zero, add_zero, ← hd_eq] at hwalk_top
    have hcol_s := hstart_colors s le_rfl 0
    simp only [mul_zero, add_zero, zero_add] at hcol_s
    have hcol_eq : expectedColor k m q φ (x + 2 * (m : ℤ) * (s : ℤ)) =
        expectedColor k m q φ (x + 2 * (m : ℤ) * 1) := by
      simpa [mul_one] using hcol_s.symm.trans hwalk_top.symm
    have hcard_le : ((ringSet k m x).filter
        (fun z ↦ classColor k m q φ z = expectedColor k m q φ (x + 2 * (m : ℤ) * 1))).card ≤ 1 :=
      (eachColorRingSubclaim hk hm hq hq_even φ hunaffected
        (expectedColor k m q φ (x + 2 * (m : ℤ) * 1)) x).le
    have hz1_mem : ((x + 2 * (m : ℤ) * 1 : ℤ) : ZMod (periodLen k m)) ∈
        (ringSet k m x).filter
          (fun z ↦ classColor k m q φ z = expectedColor k m q φ (x + 2 * (m : ℤ) * 1)) :=
      Finset.mem_filter.mpr ⟨(intCast_mem_ringSet_iff (by omega) hm).mpr
        (Int.modEq_iff_dvd.mpr ⟨-1, by push_cast; ring⟩), classColor_intCast (by omega) hm φ _⟩
    have hzs_mem : ((x + 2 * (m : ℤ) * (s : ℤ) : ℤ) : ZMod (periodLen k m)) ∈
        (ringSet k m x).filter
          (fun z ↦ classColor k m q φ z = expectedColor k m q φ (x + 2 * (m : ℤ) * 1)) :=
      Finset.mem_filter.mpr ⟨(intCast_mem_ringSet_iff (by omega) hm).mpr
        (Int.modEq_iff_dvd.mpr ⟨-(s : ℤ), by push_cast; ring⟩),
        (classColor_intCast (by omega) hm φ _).trans hcol_eq⟩
    have hz_eq := Finset.card_le_one.mp hcard_le _ hzs_mem _ hz1_mem
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, periodLen_of_even heven] at hz_eq
    have hsub : (x + 2 * (m : ℤ) * 1) - (x + 2 * (m : ℤ) * (s : ℤ)) =
        2 * (m : ℤ) * (1 - (s : ℤ)) := by ring
    rw [hsub, show (2 * (k - 1) * m : ℕ) = 2 * m * (k - 1) by ring, Nat.cast_mul,
      Nat.cast_mul] at hz_eq
    have hdvd_z : ((k - 1 : ℕ) : ℤ) ∣ (1 - (s : ℤ)) :=
      (mul_dvd_mul_iff_left (by omega : (2 * (m : ℤ)) ≠ 0)).mp (by simpa [mul_assoc] using hz_eq)
    have hdvd_z' : ((k - 1 : ℕ) : ℤ) ∣ (((s - 1 : ℕ) : ℤ)) := by
      have hneg := dvd_neg.mpr hdvd_z
      rwa [show -(1 - (s : ℤ)) = ((s - 1 : ℕ) : ℤ) by omega] at hneg
    exact Int.natCast_dvd_natCast.mp hdvd_z'
  have hs_le : s ≤ 1 := by
    by_contra hgt
    have hs_ge_k : k ≤ s := by
      obtain ⟨q₀, hq₀⟩ := hs_mod
      have hq₀_pos : 1 ≤ q₀ := by
        rcases Nat.eq_zero_or_pos q₀ with rfl | hpos
        · simp at hq₀; omega
        · exact hpos
      have hk1_le : k - 1 ≤ (k - 1) * q₀ := Nat.le_mul_of_pos_right _ hq₀_pos
      omega
    have hcard_pos : 0 < ((ringSet k m x).filter
        (fun z ↦ classColor k m q φ z = expectedColor k m q φ (x + 1))).card := by
      rw [eachColorRingSubclaim hk hm hq hq_even φ hunaffected (expectedColor k m q φ (x + 1)) x]
      decide
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter] at hz₀
    obtain ⟨u, rfl⟩ := mem_ringSet_exists (by omega) heven hm hz₀.1
    have hu_col : expectedColor k m q φ (x + 2 * (m : ℤ) * u.val) =
        expectedColor k m q φ (x + 1) := by
      rw [← classColor_intCast (by omega) hm]; exact hz₀.2
    have hu_pos : 1 ≤ u.val := by
      by_contra hu0
      rw [show u.val = 0 by omega, Nat.cast_zero, mul_zero, add_zero] at hu_col
      exact distanceEdgeSubclaim (by omega) hm hq hq_even φ hunaffected (mem_distSet_one hm)
        (Or.inl (show (x + 1) - x ≡ ((1 : ℕ) : ℤ) [ZMOD periodLen k m] by simp)) hu_col.symm
    have hu_le_s : u.val ≤ s := by have hult : u.val < k - 1 := u.isLt; omega
    have hcol_tu := hstart_colors u.val hu_le_s 0
    simp only [mul_zero, add_zero, zero_add] at hcol_tu
    have htu_cand : seq u.val ∈ candSet :=
      (Finset.mem_filter.mp (hseq_mem u.val hu_pos hu_le_s)).1
    simp only [candSet, Finset.mem_image, Finset.mem_range] at htu_cand
    obtain ⟨j₀, hj₀, htu_eq⟩ := htu_cand
    have hdiff_tu : seq u.val - (x + 1) = (((2 * j₀ + 1 : ℕ) : ℤ)) := by
      rw [← htu_eq]; push_cast; ring
    exact distanceEdgeSubclaim (by omega) hm hq hq_even φ hunaffected
      (mem_distSet_two_mul_add_one hj₀)
      (Or.inl (show seq u.val - (x + 1) ≡ ((2 * j₀ + 1 : ℕ) : ℤ) [ZMOD periodLen k m] by
        rw [hdiff_tu])) (hcol_tu.trans hu_col)
  have hs_eq1 : s = 1 := le_antisymm hs_le hs_pos
  have ht_mem : seq 1 ∈ startSet := hseq_mem 1 le_rfl (by omega)
  have hstart_eq : startSet = {seq 1} :=
    Finset.card_eq_one.mp hs_eq1 |>.elim fun t₀ ht₀ ↦ by
      have ht_in : seq 1 ∈ ({t₀} : Finset ℤ) := ht₀ ▸ ht_mem
      rw [Finset.mem_singleton] at ht_in
      rwa [← ht_in] at ht₀
  refine ⟨seq 1, (hseq_bounds 1 (by omega)).2.2, fun y hy_mod ↦ ?_⟩
  have h2m_pos : (0 : ℤ) < 2 * (m : ℤ) := by omega
  set qy : ℤ := (y - x - 2) / (2 * (m : ℤ))
  set ry : ℤ := (y - x - 2) % (2 * (m : ℤ))
  have hry_nn : 0 ≤ ry := Int.emod_nonneg _ h2m_pos.ne'
  have hry_lt : ry < 2 * (m : ℤ) := Int.emod_lt_of_pos _ h2m_pos
  have hy_decomp : y = x + 2 + ry + 2 * (m : ℤ) * qy := by
    have hdiv := Int.mul_ediv_add_emod (y - x - 2) (2 * (m : ℤ))
    dsimp [qy, ry]; linarith
  set y' : ℤ := x + 2 + ry
  have hy'_mod_y : y ≡ y' [ZMOD (2 * m : ℕ)] :=
    Int.modEq_iff_dvd.mpr ⟨-qy, by dsimp [y']; linarith [hy_decomp]⟩
  have hy'_mod_x : y' ≡ x [ZMOD 2] :=
    (hy'_mod_y.symm.of_dvd (by
      rw [show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; ring]; exact ⟨(m : ℤ), by ring⟩)).trans
      hy_mod
  have hry_even : (2 : ℤ) ∣ ry := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hy'_mod_x
    exact ⟨-(t + 1), by dsimp [y'] at ht; linarith⟩
  have hry_le : ry ≤ 2 * (m : ℤ) - 2 := by obtain ⟨t, ht⟩ := hry_even; omega
  have hy'_cand : y' ∈ candSet :=
    (hcand_spec y').mpr ⟨by dsimp [y']; omega, by dsimp [y']; omega, hy'_mod_x⟩
  have hiff_start : expectedColor k m q φ y ≠ expectedColor k m q φ (y - 2) ↔ y' = seq 1 := by
    have hsc : expectedColor k m q φ y ≠ expectedColor k m q φ (y - 2) ↔
        expectedColor k m q φ y' ≠ expectedColor k m q φ (y' - 2) :=
      not_iff_not.mpr (sameChoiceSubclaim hk hm hq hq_even φ hunaffected hy'_mod_y)
    rw [hsc]
    constructor
    · intro hne
      have hy'_mem : y' ∈ startSet := Finset.mem_filter.mpr ⟨hy'_cand, hne⟩
      rwa [hstart_eq, Finset.mem_singleton] at hy'_mem
    · intro hy'
      rw [hy']
      exact (Finset.mem_filter.mp ht_mem).2
  rw [hiff_start]
  constructor
  · intro hy'_eq; exact ⟨qy, by linarith [hy_decomp, hy'_eq]⟩
  · rintro ⟨a, ha⟩
    have hy'_mod_seq : y' ≡ seq 1 [ZMOD (2 * m : ℕ)] :=
      hy'_mod_y.symm.trans (Int.modEq_iff_dvd.mpr ⟨-a, by push_cast; linarith⟩)
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hy'_mod_seq
    have hbt := (hcand_spec (seq 1)).mp (Finset.mem_filter.mp ht_mem).1
    have hc0 : c = 0 := by
      have hcast : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
      nlinarith [hbt.1, hbt.2.1, hry_nn, hry_lt]
    subst hc0; linarith

/-- **Local structure claim for `k ∈ {6, 8}`**: there exist an even integer `tEven` and an odd
integer `tOdd` such that `expectedColor k m q φ i ≠ expectedColor k m q φ (i - 2)` holds if and
only if `i ≡ tEven [ZMOD 2 * m]` or `i ≡ tOdd [ZMOD 2 * m]`. -/
theorem structureClaim_six_eight {k m q : ℕ} (hk : k = 6 ∨ k = 8) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q))) :
    ∃ tEven tOdd : ℤ, Even tEven ∧ Odd tOdd ∧
      ∀ i : ℤ, expectedColor k m q φ i ≠ expectedColor k m q φ (i - 2) ↔
        ∃ a : ℤ, i = tEven + 2 * (m : ℤ) * a ∨ i = tOdd + 2 * (m : ℤ) * a := by
  obtain ⟨tEven, htEven_mod, hEven⟩ :=
    exists_unique_start_of_parity hk hm hq hq_even φ hunaffected 0
  obtain ⟨tOdd, htOdd_mod, hOdd⟩ :=
    exists_unique_start_of_parity hk hm hq hq_even φ hunaffected 1
  have htEven : Even tEven := Int.even_iff.mpr (by simpa [Int.ModEq] using htEven_mod)
  have htOdd : Odd tOdd := Int.odd_iff.mpr (by simpa [Int.ModEq] using htOdd_mod)
  refine ⟨tEven, tOdd, htEven, htOdd, fun i ↦ ?_⟩
  rcases Int.even_or_odd i with hi_even | hi_odd
  · rw [hEven i (by simpa [Int.ModEq] using Int.even_iff.mp hi_even)]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, Or.inl ha⟩, fun ⟨a, ha⟩ ↦ ha.elim (fun h ↦ ⟨a, h⟩) fun h ↦ ?_⟩
    obtain ⟨r, hr⟩ := htOdd
    have hodd_rhs : Odd (tOdd + 2 * (m : ℤ) * a) := ⟨r + (m : ℤ) * a, by linarith⟩
    exact absurd (h ▸ hodd_rhs) (Int.not_odd_iff_even.mpr hi_even)
  · rw [hOdd i (by simpa [Int.ModEq] using Int.odd_iff.mp hi_odd)]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, Or.inr ha⟩, fun ⟨a, ha⟩ ↦ ha.elim (fun h ↦ ?_) fun h ↦ ⟨a, h⟩⟩
    obtain ⟨r, hr⟩ := htEven
    have heven_rhs : Even (tEven + 2 * (m : ℤ) * a) := ⟨r + (m : ℤ) * a, by linarith⟩
    exact absurd (h ▸ heven_rhs) (Int.not_even_iff_odd.mpr hi_odd)

end StructureClaim

end Papers.arxiv_2508_08703
