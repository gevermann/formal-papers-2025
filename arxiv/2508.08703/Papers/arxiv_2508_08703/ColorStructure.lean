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

public import Papers.arxiv_2508_08703.StructureSixEight

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Color Structure and Two-Color Bounds on `G_{k, m, q}`

This module formalizes the color-block equivalence structure (`equiv-structure`), the general
local structure theorem for `k ≥ 6` (`structure-claim`), the two-color-options claim
(`two-colors-claim`), and the parity-concentration lemma (`2m-claim`) for proper `(k - 1)`-colorings
of edge-deleted subgraphs of `critCirculant k m q` (`arXiv:2508.08703`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_08703.InColorBlocks`: union of two step-`2` blocks modulo `periodLen k m`.
- `Papers.arxiv_2508_08703.equivStructure_of_ge_seven_ne_eight`: block form for `k ≥ 7`, `k ≠ 8`.
- `Papers.arxiv_2508_08703.structureClaim`: local jump structure of `expectedColor` (`k ≥ 6`).
- `Papers.arxiv_2508_08703.equivStructure_even_of_ge_six`: two-block structure for even `k ≥ 6`.
- `Papers.arxiv_2508_08703.twoColorsClaim`: two-color bound `φ i ∈ {expectedColor i, ...}`.
- `Papers.arxiv_2508_08703.twoMClaim`: parity concentration on `2 * m` consecutive vertices.
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph Finset

/-! ### 1. Color Blocks and Auxiliary Helpers -/

section Helpers

/-- Membership of `i` in the union of two `m`-term step-`2` blocks modulo `periodLen k m`
starting at `t₁` and `t₂`. -/
def InColorBlocks (k m : ℕ) (t₁ t₂ i : ℤ) : Prop :=
  ∃ f : ℕ, f < m ∧
    ((i ≡ t₁ + 2 * (f : ℤ) [ZMOD periodLen k m]) ∨
      (i ≡ t₂ + 2 * (f : ℤ) [ZMOD periodLen k m]))

/-- Definitional expansion of `InColorBlocks`. -/
lemma inColorBlocks_def (k m : ℕ) (t₁ t₂ i : ℤ) :
    InColorBlocks k m t₁ t₂ i =
      (∃ f : ℕ, f < m ∧
        ((i ≡ t₁ + 2 * (f : ℤ) [ZMOD periodLen k m]) ∨
          (i ≡ t₂ + 2 * (f : ℤ) [ZMOD periodLen k m]))) :=
  rfl

/-- Logical characterization of `InColorBlocks`. -/
@[grind =]
theorem inColorBlocks_iff {k m : ℕ} {t₁ t₂ i : ℤ} :
    InColorBlocks k m t₁ t₂ i ↔
      ∃ f : ℕ, f < m ∧
        ((i ≡ t₁ + 2 * (f : ℤ) [ZMOD periodLen k m]) ∨
          (i ≡ t₂ + 2 * (f : ℤ) [ZMOD periodLen k m])) :=
  Iff.rfl

private lemma inColorBlocks_congr_starts {k m : ℕ} {t₁ t₂ s₁ s₂ i : ℤ}
    (h1 : t₁ ≡ s₁ [ZMOD periodLen k m]) (h2 : t₂ ≡ s₂ [ZMOD periodLen k m]) :
    InColorBlocks k m t₁ t₂ i ↔ InColorBlocks k m s₁ s₂ i :=
  ⟨fun ⟨f, hf, h⟩ ↦ ⟨f, hf, h.elim (fun p ↦ Or.inl (p.trans (h1.add_right _)))
      (fun p ↦ Or.inr (p.trans (h2.add_right _)))⟩,
    fun ⟨f, hf, h⟩ ↦ ⟨f, hf, h.elim (fun p ↦ Or.inl (p.trans (h1.symm.add_right _)))
      (fun p ↦ Or.inr (p.trans (h2.symm.add_right _)))⟩⟩

private lemma mem_distSet1_of_odd {k m q d : ℕ} (hodd : Odd d) (hlt : d < 2 * m) :
    d ∈ distSet k m q :=
  mem_distSet_iff.mpr (Or.inl (mem_distSet1_iff.mpr ⟨hodd, hlt⟩))

private lemma mem_distSet2_odd {k m q d q' : ℕ} (hodd : Odd k) (hq : q' < q / 2)
    (hlo : 2 * m + q' * periodLen k m ≤ d)
    (hhi : d ≤ (k - 3) * m + 1 + q' * periodLen k m) :
    d ∈ distSet k m q := by
  refine mem_distSet_iff.mpr (Or.inr (Or.inl (mem_distSet2_iff.mpr ⟨q', hq, ?_⟩)))
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
  exact ⟨hlo, hhi⟩

private lemma mem_distSet2_odd_zero {k m q d : ℕ} (hodd : Odd k) (hq : 2 ≤ q)
    (hlo : 2 * m ≤ d) (hhi : d ≤ (k - 3) * m + 1) : d ∈ distSet k m q :=
  mem_distSet2_odd hodd (q' := 0) (by omega) (by simpa using hlo) (by simpa using hhi)

private lemma mem_distSet2_even {k m q d q' : ℕ} (heven : Even k) (hq : q' < q / 2)
    (hlo : 2 * m + q' * periodLen k m ≤ d)
    (hhi : d ≤ (k - 4) * m + 2 + q' * periodLen k m) :
    d ∈ distSet k m q := by
  refine mem_distSet_iff.mpr (Or.inr (Or.inl (mem_distSet2_iff.mpr ⟨q', hq, ?_⟩)))
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr heven)]
  exact ⟨hlo, hhi⟩

private lemma mem_distSet2_even_zero {k m q d : ℕ} (heven : Even k) (hq : 2 ≤ q)
    (hlo : 2 * m ≤ d) (hhi : d ≤ (k - 4) * m + 2) : d ∈ distSet k m q :=
  mem_distSet2_even heven (q' := 0) (by omega) (by simpa using hlo) (by simpa using hhi)

private lemma mem_distSet3_even {k m q d q' : ℕ} (heven : Even k) (hq : q' < q / 2)
    (hlo : (k + 2) * m - 1 + q' * periodLen k m ≤ d)
    (hhi : d ≤ (2 * k - 4) * m + 1 + q' * periodLen k m) :
    d ∈ distSet k m q :=
  mem_distSet_iff.mpr (Or.inr (Or.inr (mem_distSet3_iff.mpr ⟨heven, q', hq, hlo, hhi⟩)))

private lemma two_mul_mem_distSet {k m q : ℕ} (hk : 6 ≤ k) (hq : 6 ≤ q) :
    2 * m ∈ distSet k m q := by
  rcases Nat.even_or_odd k with heven | hodd
  · exact mem_distSet2_even_zero heven (by omega) le_rfl
      (le_trans (Nat.mul_le_mul_right m (by omega)) (Nat.le_add_right _ _))
  · have hk7 : 7 ≤ k := hk.lt_or_eq.resolve_right fun h ↦ absurd (h ▸ hodd) (by decide)
    exact mem_distSet2_odd_zero hodd (by omega) le_rfl
      (le_trans (Nat.mul_le_mul_right m (by omega)) (Nat.le_add_right _ _))

private lemma exists_mem_Ico_modEq {n : ℕ} (hn : 0 < n) (a x : ℤ) :
    ∃ y : ℤ, a ≤ y ∧ y < a + (n : ℤ) ∧ y ≡ x [ZMOD n] := by
  let y : ℤ := a + (x - a) % (n : ℤ)
  have h1 : 0 ≤ (x - a) % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have h2 : (x - a) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨y, by omega, by omega, ?_⟩
  simpa [y, add_sub_cancel] using (Int.mod_modEq (x - a) n).add_left a

private lemma eq_of_mem_Ico_modEq {n : ℕ} {a x y : ℤ}
    (hx1 : a ≤ x) (hx2 : x < a + (n : ℤ)) (hy1 : a ≤ y) (hy2 : y < a + (n : ℤ))
    (hmod : x ≡ y [ZMOD n]) : x = y := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
  have hn : 0 < (n : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  subst hq0; linarith

private lemma expectedColor_ne_of_int_dist {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {x y : ℤ} (hyx : y ≤ x) (hd : (x - y).toNat ∈ distSet k m q) :
    expectedColor k m q φ x ≠ expectedColor k m q φ y := by
  refine expectedColor_ne_of_dist hk hm hq hq_even φ hunaffected hd (Or.inl ?_)
  rw [show (((x - y).toNat : ℕ) : ℤ) = x - y by omega]

private lemma exists_expectedColor_eq {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (c : Fin (k - 1)) : ∃ j : ℤ, expectedColor k m q φ j = c := by
  have hk_div : 0 < periodLen k m / (k - 1) := by
    rw [periodLen_def]; split_ifs
    · rw [Nat.mul_div_right _ (by omega)]; exact hm
    · rw [show 2 * (k - 1) * m = (k - 1) * (2 * m) by ring, Nat.mul_div_right _ (by omega)]
      omega
  have hcnt := expectedColor_count_Ico hk hm hq hq_even φ hunaffected 1 c
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.Ico (1 : ℤ)
    (1 + periodLen k m)).filter (fun x ↦ expectedColor k m q φ x = c)).card)
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

private lemma block_const_of_structure {k m q : ℕ}
    {φ : ZMod (orderN k m q) → Fin (k - 1)} {tEven tOdd : ℤ}
    (htEven : Even tEven) (htOdd : Odd tOdd)
    (hstruct : ∀ i : ℤ, expectedColor k m q φ i ≠ expectedColor k m q φ (i - 2) ↔
      ∃ a : ℤ, i = tEven + 2 * (m : ℤ) * a ∨ i = tOdd + 2 * (m : ℤ) * a)
    {t : ℤ} (ht_even : Even t → t ≡ tEven [ZMOD (2 * m : ℕ)])
    (ht_odd : Odd t → t ≡ tOdd [ZMOD (2 * m : ℕ)]) :
    ∀ f : ℕ, f < m →
      expectedColor k m q φ (t + 2 * (f : ℤ)) = expectedColor k m q φ t := by
  intro f hf; induction f with
  | zero => simp
  | succ f ih =>
    have hno : expectedColor k m q φ (t + 2 * ((f + 1 : ℕ) : ℤ)) =
        expectedColor k m q φ (t + 2 * ((f + 1 : ℕ) : ℤ) - 2) := by
      by_contra hne; obtain ⟨a, ha⟩ := (hstruct _).mp hne
      have hpar : ∀ s : ℤ, t + 2 * ((f + 1 : ℕ) : ℤ) = s + 2 * (m : ℤ) * a →
          t % 2 = s % 2 := fun s heq ↦ by
        have := congrArg (· % 2) heq
        rwa [show 2 * ((f + 1 : ℕ) : ℤ) = 2 * ((f : ℤ) + 1) by push_cast; ring,
          Int.add_mul_emod_self_left, show 2 * (m : ℤ) * a = 2 * ((m : ℤ) * a) by ring,
          Int.add_mul_emod_self_left] at this
      have hkill : ∀ s : ℤ, t ≡ s [ZMOD (2 * m : ℕ)] →
          t + 2 * ((f + 1 : ℕ) : ℤ) = s + 2 * (m : ℤ) * a → False := fun s hmod heq ↦ by
        obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hmod
        rw [show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; ring] at hb
        have hpos : (0 : ℤ) < 2 * ((f + 1 : ℕ) : ℤ) := by positivity
        have h2f : 2 * ((f + 1 : ℕ) : ℤ) = 2 * (m : ℤ) * (a + b) := by linarith
        have hab1 : 1 ≤ a + b := by nlinarith
        have : 2 * (m : ℤ) ≤ 2 * (m : ℤ) * (a + b) := by nlinarith
        omega
      rcases Int.even_or_odd t with hte | hto
      · rcases ha with h | h
        · exact hkill tEven (ht_even hte) h
        · have := hpar tOdd h; rw [Int.even_iff.mp hte, Int.odd_iff.mp htOdd] at this; omega
      · rcases ha with h | h
        · have := hpar tEven h; rw [Int.odd_iff.mp hto, Int.even_iff.mp htEven] at this; omega
        · exact hkill tOdd (ht_odd hto) h
    rw [show t + 2 * ((f + 1 : ℕ) : ℤ) - 2 = t + 2 * (f : ℤ) by push_cast; ring] at hno
    exact hno.trans (ih (by omega))

end Helpers

/-! ### 2. Equivalence-Class Block Structure for `k ≥ 7`, `k ≠ 8` -/

section EquivStructure

private lemma equivStructure_odd_of_ge_seven {k m q : ℕ} (hk : 7 ≤ k) (hodd : Odd k)
    (hm : 1 ≤ m) (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (c : Fin (k - 1)) :
    ∃ t : ℤ, ∀ i : ℤ, expectedColor k m q φ i = c ↔ InColorBlocks k m t t i := by
  set n := periodLen k m
  have hn_eq : n = (k - 1) * m := periodLen_of_odd hodd
  have hn_pos : 0 < n := periodLen_pos (by omega) hm
  obtain ⟨j, hj⟩ := exists_expectedColor_eq (by omega) hm hq hq_even φ hunaffected c
  let I : Finset ℤ := Finset.Ico (j + 2 * (m : ℤ)) (j + 2 * (m : ℤ) + n)
  let S_c : Finset ℤ := I.filter (fun l ↦ expectedColor k m q φ l = c)
  have hcard : S_c.card = m := by
    have hcnt := expectedColor_count_Ico (by omega) hm hq hq_even φ hunaffected (j + 2 * (m : ℤ)) c
    change S_c.card = periodLen k m / (k - 1) at hcnt
    rw [hcnt, periodLen_of_odd hodd, Nat.mul_div_right _ (by omega)]
  have hn_z : (n : ℤ) = ((k : ℤ) - 3) * m + 2 * (m : ℤ) := by
    rw [hn_eq, Nat.cast_mul, Nat.cast_sub (by omega)]; ring
  have hk3_z : (((k - 3) * m + 1 : ℕ) : ℤ) = ((k : ℤ) - 3) * m + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
  have hB : ∀ l ∈ S_c,
      j + (n : ℤ) - 2 * (m : ℤ) + 2 ≤ l ∧ l ≤ j + (n : ℤ) + 2 * (m : ℤ) - 1 := by
    intro l hl; rw [Finset.mem_filter, Finset.mem_Ico] at hl
    have hno : ¬ (l - j ≤ ((k : ℤ) - 3) * m + 1) := fun hle ↦
      expectedColor_ne_of_int_dist (by omega) hm hq hq_even φ hunaffected (by omega)
        (mem_distSet2_odd_zero hodd (by omega) (by omega) (by omega)) (hl.2.trans hj.symm)
    omega
  have hne : S_c.Nonempty := Finset.card_pos.mp (by omega)
  let t : ℤ := S_c.min' hne
  have ht_col : expectedColor k m q φ t = c := (Finset.mem_filter.mp (Finset.min'_mem S_c hne)).2
  have ht_B := hB t (Finset.min'_mem S_c hne)
  have hsub_img : S_c ⊆ (Finset.range m).image (fun f : ℕ ↦ t + 2 * (f : ℤ)) := by
    intro l hl; have hlt : t ≤ l := Finset.min'_le S_c l hl
    have hl_B := hB l hl; have hl_col : expectedColor k m q φ l = c := (Finset.mem_filter.mp hl).2
    set d : ℕ := (l - t).toNat
    have hd_lt : d < 2 * m := by
      by_contra hge
      have hhi : d ≤ (k - 3) * m + 1 := by
        have : 4 * m ≤ (k - 3) * m := Nat.mul_le_mul_right m (by omega); omega
      exact expectedColor_ne_of_int_dist (by omega) hm hq hq_even φ hunaffected hlt
        (mem_distSet2_odd_zero hodd (by omega) (by omega) hhi) (hl_col.trans ht_col.symm)
    have hd_even : d % 2 = 0 := by
      by_contra hodd_d
      exact expectedColor_ne_of_int_dist (by omega) hm hq hq_even φ hunaffected hlt
        (mem_distSet1_of_odd (Nat.odd_iff.mpr (by omega)) hd_lt) (hl_col.trans ht_col.symm)
    exact Finset.mem_image.mpr ⟨d / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hSc_eq : S_c = (Finset.range m).image (fun f : ℕ ↦ t + 2 * (f : ℤ)) :=
    Finset.eq_of_subset_of_card_le hsub_img
      (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range, hcard])
  refine ⟨t, fun i ↦ ?_⟩
  obtain ⟨i', hi'1, hi'2, hi'_mod⟩ := exists_mem_Ico_modEq hn_pos (j + 2 * (m : ℤ)) i
  rw [expectedColor_periodic_int hi'_mod.symm]; constructor
  · intro hi'c
    have hmem : i' ∈ S_c := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi'1, hi'2⟩, hi'c⟩
    obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp (hSc_eq ▸ hmem)
    exact ⟨f, Finset.mem_range.mp hf, Or.inl (by rw [hfeq]; exact hi'_mod.symm)⟩
  · rintro ⟨f, hf, hmod | hmod⟩ <;>
    · have hf_mem : t + 2 * (f : ℤ) ∈ S_c :=
        hSc_eq ▸ Finset.mem_image.mpr ⟨f, Finset.mem_range.mpr hf, rfl⟩
      have hf_I := Finset.mem_Ico.mp (Finset.mem_filter.mp hf_mem).1
      rw [eq_of_mem_Ico_modEq hi'1 hi'2 hf_I.1 hf_I.2 (hi'_mod.trans hmod)]
      exact (Finset.mem_filter.mp hf_mem).2

private lemma even_ten_subset_image {k m q : ℕ} (hk : 10 ≤ k) (heven : Even k) (hm : 1 ≤ m)
    (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (c : Fin (k - 1)) {S : Finset ℤ} (hS_col : ∀ x ∈ S, expectedColor k m q φ x = c)
    (hS_span : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y - x < 6 * (m : ℤ)) (hne : S.Nonempty) :
    S ⊆ (Finset.range m).image (fun f : ℕ ↦ S.min' hne + 2 * (f : ℤ)) := by
  let t := S.min' hne
  have ht_col : expectedColor k m q φ t = c := hS_col t (Finset.min'_mem S hne)
  intro l hl; have hlt : t ≤ l := Finset.min'_le S l hl
  have hdiff := hS_span t (Finset.min'_mem S hne) l hl hlt
  set d : ℕ := (l - t).toNat
  have hd_lt : d < 2 * m := by
    by_contra hge
    have hhi : d ≤ (k - 4) * m + 2 := by
      have : 6 * m ≤ (k - 4) * m := Nat.mul_le_mul_right m (by omega); omega
    exact expectedColor_ne_of_int_dist (by omega) hm hq hq_even φ hunaffected hlt
      (mem_distSet2_even_zero heven (by omega) (by omega) hhi) ((hS_col l hl).trans ht_col.symm)
  have hd_even : d % 2 = 0 := by
    by_contra hodd_d
    exact expectedColor_ne_of_int_dist (by omega) hm hq hq_even φ hunaffected hlt
      (mem_distSet1_of_odd (Nat.odd_iff.mpr (by omega)) hd_lt) ((hS_col l hl).trans ht_col.symm)
  exact Finset.mem_image.mpr ⟨d / 2, Finset.mem_range.mpr (by omega), by omega⟩

private lemma equivStructure_even_of_ge_ten {k m q : ℕ} (hk : 10 ≤ k) (heven : Even k)
    (hm : 1 ≤ m) (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (c : Fin (k - 1)) :
    ∃ t₁ t₂ : ℤ, ¬ (t₁ ≡ t₂ [ZMOD periodLen k m]) ∧ t₁ ≠ t₂ ∧
      ∀ i : ℤ, expectedColor k m q φ i = c ↔ InColorBlocks k m t₁ t₂ i := by
  set n := periodLen k m
  have hn_eq : n = 2 * (k - 1) * m := periodLen_of_even heven
  have hn_pos : 0 < n := periodLen_pos (by omega) hm
  have hn_z : (n : ℤ) = (2 * (k : ℤ) - 2) * (m : ℤ) := by
    rw [hn_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  obtain ⟨j, hj⟩ := exists_expectedColor_eq (by omega) hm hq hq_even φ hunaffected c
  let I : Finset ℤ := Finset.Ico (j + 2 * (m : ℤ)) (j + 2 * (m : ℤ) + n)
  let S_c : Finset ℤ := I.filter (fun l ↦ expectedColor k m q φ l = c)
  have hcard : S_c.card = 2 * m := by
    have hcnt := expectedColor_count_Ico (by omega) hm hq hq_even φ hunaffected (j + 2 * (m : ℤ)) c
    change S_c.card = periodLen k m / (k - 1) at hcnt
    rw [hcnt, periodLen_of_even heven, show 2 * (k - 1) * m = (k - 1) * (2 * m) by ring,
      Nat.mul_div_right _ (by omega)]
  let C₁ : Finset ℤ := Finset.Ico (j + ((k : ℤ) - 4) * m + 3) (j + ((k : ℤ) + 2) * m - 1)
  let C₂ : Finset ℤ := Finset.Ico (j + (2 * (k : ℤ) - 4) * m + 2) (j + 2 * (k : ℤ) * m)
  have hk4_z : (((k - 4) * m + 2 : ℕ) : ℤ) = ((k : ℤ) - 4) * m + 2 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
  have hk2_z : (((k + 2) * m - 1 : ℕ) : ℤ) = ((k : ℤ) + 2) * m - 1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ (k + 2) * m), Nat.cast_mul, Nat.cast_add]; norm_num
  have h2k4_z : (((2 * k - 4) * m + 1 : ℕ) : ℤ) = (2 * (k : ℤ) - 4) * m + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  have hsub_C : S_c ⊆ C₁ ∪ C₂ := by
    intro l hl; rw [Finset.mem_filter, Finset.mem_Ico] at hl
    have hno1 : ¬ (l - j ≤ ((k : ℤ) - 4) * m + 2) := fun hle ↦
      expectedColor_ne_of_int_dist (by omega) hm hq hq_even φ hunaffected (by omega)
        (mem_distSet2_even_zero heven (by omega) (by omega) (by omega)) (hl.2.trans hj.symm)
    have hno2 : ¬ (((k : ℤ) + 2) * m - 1 ≤ l - j ∧ l - j ≤ (2 * (k : ℤ) - 4) * m + 1) := by
      rintro ⟨hlo, hhi⟩
      have hd : (l - j).toNat ∈ distSet k m q := by
        refine mem_distSet3_even heven (q' := 0) (by omega) ?_ ?_ <;>
          (simp only [Nat.zero_mul, add_zero]; omega)
      exact expectedColor_ne_of_int_dist (by omega) hm hq hq_even φ hunaffected (by omega) hd
        (hl.2.trans hj.symm)
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    have hhi_l : l - j < 2 * (k : ℤ) * m := by linarith [hn_z, hl.1.2]
    omega
  have hdisj_C : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]; intro l h1 h2; rw [Finset.mem_Ico] at h1 h2
    have : ((k : ℤ) + 2) * m ≤ (2 * (k : ℤ) - 4) * m := by nlinarith
    omega
  let S₁ : Finset ℤ := S_c ∩ C₁; let S₂ : Finset ℤ := S_c ∩ C₂
  let hcol : ∀ S : Finset ℤ, S ⊆ S_c → ∀ x ∈ S, expectedColor k m q φ x = c :=
    fun _ hsub _ hx ↦ (Finset.mem_filter.mp (hsub hx)).2
  have hS1_col := hcol S₁ Finset.inter_subset_left
  have hS2_col := hcol S₂ Finset.inter_subset_left
  have hS1_span : ∀ x ∈ S₁, ∀ y ∈ S₁, x ≤ y → y - x < 6 * (m : ℤ) := fun x hx y hy _ ↦ by
    have := Finset.mem_Ico.mp (Finset.mem_inter.mp hx).2
    have := Finset.mem_Ico.mp (Finset.mem_inter.mp hy).2
    linarith [show (((k : ℤ) + 2) * m - 1) - (((k : ℤ) - 4) * m + 3) = 6 * (m : ℤ) - 4 by ring]
  have hS2_span : ∀ x ∈ S₂, ∀ y ∈ S₂, x ≤ y → y - x < 6 * (m : ℤ) := fun x hx y hy _ ↦ by
    have := Finset.mem_Ico.mp (Finset.mem_inter.mp hx).2
    have := Finset.mem_Ico.mp (Finset.mem_inter.mp hy).2
    linarith [show (2 * (k : ℤ) * m) - ((2 * (k : ℤ) - 4) * m + 2) = 4 * (m : ℤ) - 2 by ring,
      (by omega : (1 : ℤ) ≤ m)]
  have hcard_le : ∀ S : Finset ℤ, (∀ x ∈ S, expectedColor k m q φ x = c) →
      (∀ x ∈ S, ∀ y ∈ S, x ≤ y → y - x < 6 * (m : ℤ)) → S.card ≤ m := fun S hcol hspan ↦ by
    by_cases hne : S.Nonempty
    · calc S.card ≤ ((Finset.range m).image (fun f : ℕ ↦ S.min' hne + 2 * (f : ℤ))).card :=
            Finset.card_le_card (even_ten_subset_image hk heven hm hq hq_even φ hunaffected c
              hcol hspan hne)
        _ ≤ (Finset.range m).card := Finset.card_image_le
        _ = m := Finset.card_range m
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le m
  have hSc_union : S_c = S₁ ∪ S₂ := by
    ext l; simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hl ↦ (Finset.mem_union.mp (hsub_C hl)).elim (fun h ↦ Or.inl ⟨hl, h⟩)
      (fun h ↦ Or.inr ⟨hl, h⟩), fun h ↦ h.elim And.left And.left⟩
  have hS_sum : S₁.card + S₂.card = 2 * m := by
    rw [← Finset.card_union_of_disjoint
      (hdisj_C.mono Finset.inter_subset_right Finset.inter_subset_right), ← hSc_union, hcard]
  have hS1_le := hcard_le S₁ hS1_col hS1_span; have hS2_le := hcard_le S₂ hS2_col hS2_span
  have hS1_eq : S₁.card = m := by omega
  have hS2_eq : S₂.card = m := by omega
  have hne1 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  have hne2 : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let t₁ := S₁.min' hne1; let t₂ := S₂.min' hne2
  have hS_img : ∀ (S : Finset ℤ) (t : ℤ), (∀ x ∈ S, expectedColor k m q φ x = c) →
      (∀ x ∈ S, ∀ y ∈ S, x ≤ y → y - x < 6 * (m : ℤ)) →
      ∀ (hne : S.Nonempty), t = S.min' hne → S.card = m →
      S = (Finset.range m).image (fun f : ℕ ↦ t + 2 * (f : ℤ)) := fun S t hcol hspan hne ht hc ↦ by
    subst ht
    exact Finset.eq_of_subset_of_card_le (even_ten_subset_image hk heven hm hq hq_even φ
      hunaffected c hcol hspan hne)
      (by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range, hc])
  have hS1_img := hS_img S₁ t₁ hS1_col hS1_span hne1 rfl hS1_eq
  have hS2_img := hS_img S₂ t₂ hS2_col hS2_span hne2 rfl hS2_eq
  have ht1_C1 := Finset.mem_Ico.mp (Finset.mem_inter.mp (Finset.min'_mem S₁ hne1)).2
  have ht2_C2 := Finset.mem_Ico.mp (Finset.mem_inter.mp (Finset.min'_mem S₂ hne2)).2
  have ht1_lt_t2 : t₁ < t₂ := by
    linarith [ht1_C1.2, ht2_C2.1, (by nlinarith : ((k : ℤ) + 2) * m ≤ (2 * (k : ℤ) - 4) * m)]
  have ht2_sub_lt : t₂ - t₁ < (n : ℤ) := by
    have : ((k : ℤ) - 6) * (m : ℤ) ≥ 4 := by nlinarith
    have : (2 * (k : ℤ) * m) - (((k : ℤ) - 4) * m + 3) < (n : ℤ) := by linarith [hn_z]
    omega
  have hnot_mod : ¬ (t₁ ≡ t₂ [ZMOD n]) := fun hmod ↦
    by have := eq_of_mem_Ico_modEq (a := t₁) le_rfl (by omega) (by omega) (by omega) hmod; omega
  refine ⟨t₁, t₂, hnot_mod, ht1_lt_t2.ne, fun i ↦ ?_⟩
  obtain ⟨i', hi'1, hi'2, hi'_mod⟩ := exists_mem_Ico_modEq hn_pos (j + 2 * (m : ℤ)) i
  rw [expectedColor_periodic_int hi'_mod.symm]; constructor
  · intro hi'c
    have hmem : i' ∈ S_c := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi'1, hi'2⟩, hi'c⟩
    rcases Finset.mem_union.mp (hSc_union ▸ hmem) with h1 | h2
    · obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp (hS1_img ▸ h1)
      exact ⟨f, Finset.mem_range.mp hf, Or.inl (by rw [hfeq]; exact hi'_mod.symm)⟩
    · obtain ⟨f, hf, hfeq⟩ := Finset.mem_image.mp (hS2_img ▸ h2)
      exact ⟨f, Finset.mem_range.mp hf, Or.inr (by rw [hfeq]; exact hi'_mod.symm)⟩
  · have hblk : ∀ t : ℤ, (∀ f < m, t + 2 * (f : ℤ) ∈ S_c) →
        ∀ f < m, i ≡ t + 2 * (f : ℤ) [ZMOD n] → expectedColor k m q φ i' = c :=
      fun t ht f hf hmod ↦ by
        have hf_I := Finset.mem_Ico.mp (Finset.mem_filter.mp (ht f hf)).1
        rw [eq_of_mem_Ico_modEq hi'1 hi'2 hf_I.1 hf_I.2 (hi'_mod.trans hmod)]
        exact (Finset.mem_filter.mp (ht f hf)).2
    rintro ⟨f, hf, hmod | hmod⟩
    · exact hblk t₁ (fun g hg ↦ hSc_union ▸ Finset.mem_union_left _ (hS1_img ▸
        Finset.mem_image.mpr ⟨g, Finset.mem_range.mpr hg, rfl⟩)) f hf hmod
    · exact hblk t₂ (fun g hg ↦ hSc_union ▸ Finset.mem_union_right _ (hS2_img ▸
        Finset.mem_image.mpr ⟨g, Finset.mem_range.mpr hg, rfl⟩)) f hf hmod

/-- For `k ≥ 7` with `k ≠ 8`, every color class of `expectedColor` consists of one (for odd `k`)
or two (for even `k`) `m`-term step-`2` blocks modulo `periodLen k m`. -/
theorem equivStructure_of_ge_seven_ne_eight {k m q : ℕ} (hk : 7 ≤ k) (hk8 : k ≠ 8) (hm : 1 ≤ m)
    (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (c : Fin (k - 1)) :
    ∃ t₁ t₂ : ℤ,
      (Odd k → t₁ = t₂) ∧
      (Even k → ¬ (t₁ ≡ t₂ [ZMOD periodLen k m]) ∧ t₁ ≠ t₂) ∧
      ∀ i : ℤ, expectedColor k m q φ i = c ↔ InColorBlocks k m t₁ t₂ i := by
  rcases Nat.even_or_odd k with heven | hodd
  · have hk10 : 10 ≤ k := by have := Nat.even_iff.mp heven; omega
    obtain ⟨t₁, t₂, hnot, hne, hiff⟩ :=
      equivStructure_even_of_ge_ten hk10 heven hm hq hq_even φ hunaffected c
    exact ⟨t₁, t₂, fun h ↦ absurd h (Nat.not_odd_iff_even.mpr heven), fun _ ↦ ⟨hnot, hne⟩, hiff⟩
  · obtain ⟨t, hiff⟩ := equivStructure_odd_of_ge_seven hk hodd hm hq hq_even φ hunaffected c
    exact ⟨t, t, fun _ ↦ rfl, fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd), hiff⟩

end EquivStructure

/-! ### 3. General Structure Theorem (`k ≥ 6`) and Even Block Structure (`k ≥ 6`) -/

section StructureAndEvenEquiv

private lemma structureClaim_of_ge_seven_ne_eight {k m q : ℕ} (hk : 7 ≤ k) (hk8 : k ≠ 8)
    (hm : 1 ≤ m) (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q))) :
    ∃ tEven tOdd : ℤ, Even tEven ∧ Odd tOdd ∧
      ∀ i : ℤ, expectedColor k m q φ i ≠ expectedColor k m q φ (i - 2) ↔
        ∃ a : ℤ, i = tEven + 2 * (m : ℤ) * a ∨ i = tOdd + 2 * (m : ℤ) * a := by
  have h2m_ne : ∀ j : ℤ, expectedColor k m q φ (j + 2 * (m : ℤ)) ≠ expectedColor k m q φ j :=
    fun j ↦ expectedColor_ne_of_int_dist (by omega) hm hq hq_even φ hunaffected (by omega)
      (by rw [add_sub_cancel_left, show (2 * (m : ℤ)).toNat = 2 * m by omega]
          exact two_mul_mem_distSet (by omega) hq)
  have hex_jump : ∀ j : ℤ, ∃ t : ℤ, j + 2 ≤ t ∧ t ≤ j + 2 * (m : ℤ) ∧ t ≡ j [ZMOD 2] ∧
      expectedColor k m q φ t ≠ expectedColor k m q φ (t - 2) := by
    intro j; by_contra hno; push Not at hno
    have hconst : ∀ r : ℕ, r ≤ m →
        expectedColor k m q φ (j + 2 * (r : ℤ)) = expectedColor k m q φ j := by
      intro r; induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hstep := hno (j + 2 * ((r + 1 : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
          (Int.modEq_iff_dvd.mpr ⟨-((r + 1 : ℕ) : ℤ), by ring⟩)
        rw [show j + 2 * ((r + 1 : ℕ) : ℤ) - 2 = j + 2 * (r : ℤ) by push_cast; ring] at hstep
        exact hstep.trans (ih (by omega))
    exact h2m_ne j (hconst m le_rfl)
  have hgap_ge : ∀ i j : ℤ, i < j → i ≡ j [ZMOD 2] →
      expectedColor k m q φ i ≠ expectedColor k m q φ (i - 2) →
      expectedColor k m q φ j ≠ expectedColor k m q φ (j - 2) →
      2 * (m : ℤ) ≤ j - i := by
    intro i j hij hpar hi_jump hj_jump; by_contra hlt
    have h2dvd : (2 : ℤ) ∣ (j - i) := Int.modEq_iff_dvd.mp hpar
    let f₁ : ℕ := ((j - i) / 2).toNat; let f₂ : ℕ := f₁ - 1
    have hf1_pos : 1 ≤ f₁ := by omega
    have hf1_lt : f₁ < m := by omega
    have hj_eq : j = i + 2 * (f₁ : ℤ) := by omega
    have hj2_eq : j - 2 = i + 2 * (f₂ : ℤ) := by omega
    obtain ⟨t₁, t₂, -, -, hiff⟩ := equivStructure_of_ge_seven_ne_eight
      hk hk8 hm hq hq_even φ hunaffected (expectedColor k m q φ i)
    have hkill : ∀ t : ℤ, ∀ f : ℕ, f < m → i ≡ t + 2 * (f : ℤ) [ZMOD periodLen k m] →
        (∀ g : ℕ, g < m → expectedColor k m q φ (t + 2 * (g : ℤ)) =
          expectedColor k m q φ i) → False := by
      intro t f hf hmod hblk
      have hf0 : f = 0 := by
        by_contra hf_ne; have hf1 : 1 ≤ f := Nat.pos_of_ne_zero hf_ne
        have hm2 := hmod.sub_right 2
        rw [show t + 2 * (f : ℤ) - 2 = t + 2 * ((f - 1 : ℕ) : ℤ) by
          rw [Nat.cast_sub hf1]; push_cast; ring] at hm2
        exact hi_jump ((expectedColor_periodic_int hm2).trans (hblk (f - 1) (by omega))).symm
      rw [hf0, Nat.cast_zero, mul_zero, add_zero] at hmod
      have hjc := (expectedColor_periodic_int (hj_eq ▸ hmod.add_right _)).trans (hblk f₁ hf1_lt)
      have hj2c :=
        (expectedColor_periodic_int (hj2_eq ▸ hmod.add_right _)).trans (hblk f₂ (by omega))
      exact hj_jump (hjc.trans hj2c.symm)
    obtain ⟨f, hf, hmod | hmod⟩ := (hiff i).mp rfl
    · exact hkill t₁ f hf hmod fun g hg ↦ (hiff _).mpr ⟨g, hg, Or.inl Int.ModEq.rfl⟩
    · exact hkill t₂ f hf hmod fun g hg ↦ (hiff _).mpr ⟨g, hg, Or.inr Int.ModEq.rfl⟩
  have hiff_of_base : ∀ t : ℤ,
      expectedColor k m q φ t ≠ expectedColor k m q φ (t - 2) →
      ∀ y : ℤ, y ≡ t [ZMOD 2] →
        (expectedColor k m q φ y ≠ expectedColor k m q φ (y - 2) ↔
          ∃ a : ℤ, y = t + 2 * (m : ℤ) * a) := by
    intro t ht_jump
    have hstep_pos : ∀ x : ℤ, expectedColor k m q φ x ≠ expectedColor k m q φ (x - 2) →
        expectedColor k m q φ (x + 2 * (m : ℤ)) ≠
          expectedColor k m q φ (x + 2 * (m : ℤ) - 2) := fun x hx ↦ by
      obtain ⟨z, _, _, hz_mod, hz_jump⟩ := hex_jump x
      have := hgap_ge x z (by omega) hz_mod.symm hx hz_jump
      rwa [show x + 2 * (m : ℤ) = z by omega]
    have hstep_neg : ∀ x : ℤ, expectedColor k m q φ x ≠ expectedColor k m q φ (x - 2) →
        expectedColor k m q φ (x - 2 * (m : ℤ)) ≠
          expectedColor k m q φ (x - 2 * (m : ℤ) - 2) := fun x hx ↦ by
      obtain ⟨z, _, _, hz_mod, hz_jump⟩ := hex_jump (x - 2 * (m : ℤ) - 2)
      have := hgap_ge z x (by omega)
        (hz_mod.trans (Int.modEq_iff_dvd.mpr ⟨(m : ℤ) + 1, by ring⟩)) hz_jump hx
      rwa [show x - 2 * (m : ℤ) = z by omega]
    have hall : ∀ a : ℤ, expectedColor k m q φ (t + 2 * (m : ℤ) * a) ≠
        expectedColor k m q φ (t + 2 * (m : ℤ) * a - 2) := by
      intro a; induction a using Int.induction_on with
      | zero => simpa using ht_jump
      | succ n ih => simpa [mul_add, add_assoc] using hstep_pos (t + 2 * (m : ℤ) * n) ih
      | pred n ih =>
        rw [show t + 2 * (m : ℤ) * (-(n : ℤ) - 1) = (t + 2 * (m : ℤ) * -(n : ℤ)) - 2 * (m : ℤ) by
          ring]
        exact hstep_neg (t + 2 * (m : ℤ) * -(n : ℤ)) ih
    intro y hy_mod; constructor
    · intro hy_jump
      have h2m_pos : (0 : ℤ) < 2 * (m : ℤ) := by omega
      let a : ℤ := (y - t) / (2 * (m : ℤ)); let r : ℤ := (y - t) % (2 * (m : ℤ))
      have hr_nn : 0 ≤ r := Int.emod_nonneg _ h2m_pos.ne'
      have hr_lt : r < 2 * (m : ℤ) := Int.emod_lt_of_pos _ h2m_pos
      have hy_eq : y = t + 2 * (m : ℤ) * a + r := by
        have := Int.mul_ediv_add_emod (y - t) (2 * (m : ℤ)); dsimp [a, r]; linarith
      have hr0 : r = 0 := by
        by_contra hr_ne
        have := hgap_ge (t + 2 * (m : ℤ) * a) y (by omega)
          ((Int.modEq_iff_dvd.mpr ⟨-(m : ℤ) * a, by ring⟩).trans hy_mod.symm) (hall a) hy_jump
        omega
      exact ⟨a, by omega⟩
    · rintro ⟨a, rfl⟩; exact hall a
  obtain ⟨tEven, -, -, htEven_mod, htEven_jump⟩ := hex_jump (-2)
  obtain ⟨tOdd, -, -, htOdd_mod, htOdd_jump⟩ := hex_jump (-1)
  have htEven : Even tEven := Int.even_iff.mpr (by simpa [Int.ModEq] using htEven_mod)
  have htOdd : Odd tOdd := Int.odd_iff.mpr (by simpa [Int.ModEq] using htOdd_mod)
  refine ⟨tEven, tOdd, htEven, htOdd, fun i ↦ ?_⟩
  have hnot_par : ∀ s a : ℤ, i = s + 2 * (m : ℤ) * a → i % 2 = s % 2 := fun s a h ↦ by
    rw [h, show 2 * (m : ℤ) * a = 2 * ((m : ℤ) * a) by ring, Int.add_mul_emod_self_left]
  rcases Int.even_or_odd i with hi_even | hi_odd
  · rw [hiff_of_base tEven htEven_jump i ((Int.even_iff.mp hi_even).trans
      (Int.even_iff.mp htEven).symm)]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Or.inl ha⟩, fun ⟨a, ha⟩ ↦ ha.elim (fun h ↦ ⟨a, h⟩) fun h ↦ by
      have := hnot_par tOdd a h; rw [Int.even_iff.mp hi_even, Int.odd_iff.mp htOdd] at this; omega⟩
  · rw [hiff_of_base tOdd htOdd_jump i ((Int.odd_iff.mp hi_odd).trans
      (Int.odd_iff.mp htOdd).symm)]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Or.inr ha⟩, fun ⟨a, ha⟩ ↦ ha.elim (fun h ↦ by
      have := hnot_par tEven a h; rw [Int.odd_iff.mp hi_odd, Int.even_iff.mp htEven] at this
      omega) fun h ↦ ⟨a, h⟩⟩

/-- Local transition characterization of `expectedColor` for all `k ≥ 6`: `expectedColor i`
differs from `expectedColor (i - 2)` if and only if `i ≡ tEven` or `i ≡ tOdd` modulo `2 * m`. -/
theorem structureClaim {k m q : ℕ} (hk : 6 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q) (hq_even : Even q)
    {G' : SimpleGraph (ZMod (orderN k m q))} (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q))) :
    ∃ tEven tOdd : ℤ, Even tEven ∧ Odd tOdd ∧
      ∀ i : ℤ, expectedColor k m q φ i ≠ expectedColor k m q φ (i - 2) ↔
        ∃ a : ℤ, i = tEven + 2 * (m : ℤ) * a ∨ i = tOdd + 2 * (m : ℤ) * a := by
  by_cases h68 : k = 6 ∨ k = 8
  · exact structureClaim_six_eight h68 hm hq hq_even φ hunaffected
  · exact structureClaim_of_ge_seven_ne_eight (by omega) (fun h ↦ h68 (.inr h))
      hm hq hq_even φ hunaffected

/-- For every even `k ≥ 6` and every color `c`, the color class of `c` under `expectedColor`
consists of exactly two incongruent `m`-term step-`2` blocks modulo `periodLen k m`. -/
theorem equivStructure_even_of_ge_six {k m q : ℕ} (hk : 6 ≤ k) (heven : Even k) (hm : 1 ≤ m)
    (hq : 6 ≤ q) (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))}
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (c : Fin (k - 1)) :
    ∃ t₁ t₂ : ℤ, ¬ (t₁ ≡ t₂ [ZMOD periodLen k m]) ∧ t₁ ≠ t₂ ∧
      ∀ i : ℤ, expectedColor k m q φ i = c ↔ InColorBlocks k m t₁ t₂ i := by
  classical
  set n := periodLen k m
  have hn_eq : n = 2 * (k - 1) * m := periodLen_of_even heven
  have hn_pos : 0 < n := periodLen_pos (by omega) hm
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨tEven, tOdd, htEven, htOdd, hstruct⟩ := structureClaim hk hm hq hq_even φ hunaffected
  let startPt : Fin 2 × Fin (k - 1) → ℤ :=
    fun pa ↦ (if pa.1 = 0 then tEven else tOdd) + 2 * (m : ℤ) * pa.2.val
  have hstart_mod : ∀ pa : Fin 2 × Fin (k - 1),
      (Even (startPt pa) → startPt pa ≡ tEven [ZMOD (2 * m : ℕ)]) ∧
        (Odd (startPt pa) → startPt pa ≡ tOdd [ZMOD (2 * m : ℕ)]) := fun ⟨p, a⟩ ↦ by
    have hpar : ∀ b : ℤ, (b + 2 * (m : ℤ) * a.val) % 2 = b % 2 := fun b ↦ by
      rw [show 2 * (m : ℤ) * a.val = 2 * ((m : ℤ) * a.val) by ring, Int.add_mul_emod_self_left]
    fin_cases p <;> constructor <;> intro h <;> dsimp [startPt] at h ⊢
    · exact Int.modEq_iff_dvd.mpr ⟨-(a.val : ℤ), by ring⟩
    · have := Int.odd_iff.mp h; rw [hpar, Int.even_iff.mp htEven] at this; omega
    · have := Int.even_iff.mp h; rw [hpar, Int.odd_iff.mp htOdd] at this; omega
    · exact Int.modEq_iff_dvd.mpr ⟨-(a.val : ℤ), by ring⟩
  have hblock_const : ∀ (pa : Fin 2 × Fin (k - 1)) (f : ℕ), f < m →
      expectedColor k m q φ (startPt pa + 2 * (f : ℤ)) =
        expectedColor k m q φ (startPt pa) := fun pa ↦
    block_const_of_structure htEven htOdd hstruct (hstart_mod pa).1 (hstart_mod pa).2
  let blockElt : Fin 2 × Fin (k - 1) × Fin m → ZMod n :=
    fun paf ↦ ((startPt (paf.1, paf.2.1) + 2 * (paf.2.2.val : ℤ) : ℤ) : ZMod n)
  have hbij : Function.Bijective blockElt := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card, hn_eq]; ring⟩
    rintro ⟨p₁, a₁, f₁⟩ ⟨p₂, a₂, f₂⟩ heq
    dsimp [blockElt] at heq
    rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at heq
    obtain ⟨q₀, hq₀⟩ := heq
    have hpar_eq : ∀ b : ℤ, ∀ a : Fin (k - 1), ∀ f : Fin m,
        (b + 2 * (m : ℤ) * a.val + 2 * (f.val : ℤ)) % 2 = b % 2 := fun b a f ↦ by
      rw [show b + 2 * (m : ℤ) * a.val + 2 * (f.val : ℤ) =
        b + 2 * ((m : ℤ) * a.val + f.val) by ring, Int.add_mul_emod_self_left]
    have hpar : (startPt (p₁, a₁) + 2 * (f₁.val : ℤ)) % 2 =
        (startPt (p₂, a₂) + 2 * (f₂.val : ℤ)) % 2 := by
      have : ((n : ℤ) * q₀) % 2 = 0 := by
        have : (n : ℤ) = 2 * (((k - 1) * m : ℕ) : ℤ) := by rw [hn_eq]; push_cast; ring
        rw [this, mul_assoc]; omega
      omega
    have htEven_mod := Int.even_iff.mp htEven; have htOdd_mod := Int.odd_iff.mp htOdd
    have hp : p₁ = p₂ := by
      fin_cases p₁ <;> fin_cases p₂ <;> dsimp [startPt] at hpar ⊢ <;>
        rw [hpar_eq, hpar_eq] at hpar <;> omega
    subst hp
    have hb : ∀ (a : Fin (k - 1)) (f : Fin m),
        0 ≤ 2 * (m : ℤ) * a.val + 2 * (f.val : ℤ) ∧
          2 * (m : ℤ) * a.val + 2 * (f.val : ℤ) < (n : ℤ) := fun a f ↦ by
      have ha : (a.val : ℤ) ≤ (k : ℤ) - 2 := by have := a.isLt; omega
      have hf : (f.val : ℤ) ≤ (m : ℤ) - 1 := by have := f.isLt; omega
      have : 2 * (m : ℤ) * a.val ≤ 2 * (m : ℤ) * ((k : ℤ) - 2) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      have hn_z : (n : ℤ) = 2 * (m : ℤ) * ((k : ℤ) - 1) := by
        rw [hn_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
      exact ⟨by positivity, by linarith⟩
    have h1 := hb a₁ f₁; have h2 := hb a₂ f₂
    have hval_eq : 2 * (m : ℤ) * a₁.val + 2 * (f₁.val : ℤ) =
        2 * (m : ℤ) * a₂.val + 2 * (f₂.val : ℤ) := by
      dsimp [startPt] at hq₀; have : q₀ = 0 := by nlinarith
      subst this; linarith
    have ha_eq : a₁ = a₂ := Fin.ext (by have := f₁.isLt; have := f₂.isLt; nlinarith)
    have hf_eq : f₁ = f₂ := Fin.ext (by rw [ha_eq] at hval_eq; omega)
    rw [ha_eq, hf_eq]
  have hcol_zmod : ((Finset.univ : Finset (ZMod n)).filter
      (fun z ↦ expectedColor k m q φ (z.val : ℤ) = c)).card = 2 * m := by
    have hbij_ico : ((Finset.univ : Finset (ZMod n)).filter
        (fun z ↦ expectedColor k m q φ (z.val : ℤ) = c)).card =
        ((Finset.Ico (0 : ℤ) n).filter (fun x ↦ expectedColor k m q φ x = c)).card := by
      refine Finset.card_bij (fun z _ ↦ (z.val : ℤ)) (fun z hz ↦ ?_)
        (fun _ _ _ _ heq ↦ ZMod.val_injective n (Int.ofNat.inj heq)) (fun x hx ↦ ?_)
      · rw [Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt z)⟩, hz.2⟩
      · rw [Finset.mem_filter, Finset.mem_Ico] at hx
        have hv : ((x.toNat : ZMod n).val : ℤ) = x := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
        exact ⟨(x.toNat : ZMod n),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]; exact hx.2⟩, hv⟩
    rw [hbij_ico]
    have hcnt := expectedColor_count_Ico (by omega) hm hq hq_even φ hunaffected 0 c
    rw [zero_add] at hcnt
    change #({x ∈ Ico 0 ↑n | expectedColor k m q (⇑φ) x = c}) = periodLen k m / (k - 1) at hcnt
    rw [hcnt, periodLen_of_even heven, show 2 * (k - 1) * m = (k - 1) * (2 * m) by ring,
      Nat.mul_div_right _ (by omega)]
  let P_c : Finset (Fin 2 × Fin (k - 1)) :=
    Finset.univ.filter (fun pa ↦ expectedColor k m q φ (startPt pa) = c)
  have hblock_col : ∀ paf : Fin 2 × Fin (k - 1) × Fin m,
      expectedColor k m q φ ((blockElt paf).val : ℤ) =
        expectedColor k m q φ (startPt (paf.1, paf.2.1)) := fun ⟨p, a, f⟩ ↦ by
    have hmod : (((blockElt (p, a, f)).val : ℤ)) ≡ startPt (p, a) + 2 * (f.val : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [expectedColor_periodic_int hmod]; exact hblock_const (p, a) f.val f.isLt
  have hcard_prod : P_c.card * m = 2 * m := by
    have h1 : (P_c ×ˢ (Finset.univ : Finset (Fin m))).card = P_c.card * m := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h2 : (P_c ×ˢ (Finset.univ : Finset (Fin m))).card =
        ((Finset.univ : Finset (ZMod n)).filter
          (fun z ↦ expectedColor k m q φ (z.val : ℤ) = c)).card := by
      refine Finset.card_bij (fun ⟨pa, f⟩ _ ↦ blockElt (pa.1, pa.2, f)) ?_ ?_ ?_
      · rintro ⟨pa, f⟩ hmem; rw [Finset.mem_product, Finset.mem_filter] at hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblock_col (pa.1, pa.2, f)).trans hmem.1.2⟩
      · rintro ⟨⟨p₁, a₁⟩, f₁⟩ _ ⟨⟨p₂, a₂⟩, f₂⟩ _ heq; have := hbij.1 heq; cases this; rfl
      · intro z hz; rw [Finset.mem_filter] at hz; obtain ⟨⟨p, a, f⟩, rfl⟩ := hbij.2 z
        exact ⟨((p, a), f), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [← hblock_col (p, a, f)]; exact hz.2⟩, Finset.mem_univ _⟩, rfl⟩
    rw [← h1, h2, hcol_zmod]
  obtain ⟨pa₁, pa₂, hne_pa, hPc_eq⟩ :=
    Finset.card_eq_two.mp (Nat.eq_of_mul_eq_mul_right hm hcard_prod)
  let t₁ : ℤ := startPt pa₁; let t₂ : ℤ := startPt pa₂
  have ht1_col : expectedColor k m q φ t₁ = c :=
    (Finset.mem_filter.mp (hPc_eq ▸ by simp : pa₁ ∈ P_c)).2
  have ht2_col : expectedColor k m q φ t₂ = c :=
    (Finset.mem_filter.mp (hPc_eq ▸ by simp : pa₂ ∈ P_c)).2
  have hnot_mod : ¬ (t₁ ≡ t₂ [ZMOD n]) := fun hmod ↦ by
    have h0 : blockElt (pa₁.1, pa₁.2, ⟨0, hm⟩) = blockElt (pa₂.1, pa₂.2, ⟨0, hm⟩) := by
      dsimp [blockElt]; rw [ZMod.intCast_eq_intCast_iff]; simpa [t₁, t₂] using hmod
    rcases pa₁ with ⟨p₁, a₁⟩; rcases pa₂ with ⟨p₂, a₂⟩
    have hEq := hbij.1 h0; cases hEq; exact hne_pa rfl
  refine ⟨t₁, t₂, hnot_mod, fun h ↦ hnot_mod (h ▸ Int.ModEq.rfl), fun i ↦ ⟨fun hic ↦ ?_, ?_⟩⟩
  · obtain ⟨⟨p, a, f⟩, hblk⟩ := hbij.2 (i : ZMod n)
    have himod : i ≡ startPt (p, a) + 2 * (f.val : ℤ) [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]; exact hblk.symm
    have hstart_col : expectedColor k m q φ (startPt (p, a)) = c := by
      rw [← hblock_const (p, a) f.val f.isLt, ← expectedColor_periodic_int himod]; exact hic
    have hmem_Pc : (p, a) ∈ P_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstart_col⟩
    rw [hPc_eq, Finset.mem_insert, Finset.mem_singleton] at hmem_Pc
    rcases hmem_Pc with h1 | h2
    · exact ⟨f.val, f.isLt, Or.inl (by rwa [h1] at himod)⟩
    · exact ⟨f.val, f.isLt, Or.inr (by rwa [h2] at himod)⟩
  · rintro ⟨f, hf, hmod | hmod⟩
    · rw [expectedColor_periodic_int hmod, hblock_const pa₁ f hf, ht1_col]
    · rw [expectedColor_periodic_int hmod, hblock_const pa₂ f hf, ht2_col]

end StructureAndEvenEquiv

/-! ### 4. Two Color Options (`two-colors-claim`) -/

section TwoColorsClaim

private lemma twoColors_odd {k m q : ℕ} (hk : 5 ≤ k) (hodd : Odd k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))} (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i i₀ : ℤ} {q' : ℕ} (hi₀_lo : (periodLen k m : ℤ) + 1 ≤ i₀)
    (hi₀_hi : i₀ ≤ 2 * (periodLen k m : ℤ)) (hi₀_mod : i₀ ≡ i [ZMOD periodLen k m])
    (hq'_lt : q' < q / 2) (hi_eq : i = i₀ + (q' : ℤ) * (periodLen k m : ℤ)) :
    φ (i : ZMod (orderN k m q)) = expectedColor k m q φ i ∨
      φ (i : ZMod (orderN k m q)) = expectedColor k m q φ (i - 1) := by
  set n := periodLen k m
  have hn_eq : n = (k - 1) * m := periodLen_of_odd hodd
  obtain ⟨t, ht⟩ := id hodd
  have hk1 : k - 1 = 2 * t := by omega
  have ht2 : 2 ≤ t := by omega
  let v : Fin t × Fin 2 → ℤ := fun p ↦ i₀ - 2 * (m : ℤ) * p.1.val - p.2.val
  have hv_range : ∀ p : Fin t × Fin 2, 1 ≤ v p ∧ v p ≤ 3 * (n : ℤ) := fun ⟨a, b⟩ ↦ by
    have ha : 2 * (a.val : ℤ) ≤ (k : ℤ) - 3 := by have := a.isLt; omega
    have hb : (b.val : ℤ) ≤ 1 := by have := b.isLt; omega
    have hn_z : (n : ℤ) = ((k : ℤ) - 1) * m := by
      rw [hn_eq, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    dsimp [v]; constructor <;> nlinarith
  have hpair_dist : ∀ (a₁ a₂ : Fin t) (b₁ b₂ : Fin 2), a₁ ≤ a₂ → (a₁ = a₂ → b₁ ≠ b₂) →
      (v (a₁, b₁) - v (a₂, b₂)).natAbs ∈ distSet k m q := by
    intro a₁ a₂ b₁ b₂ ha12 hne
    rcases eq_or_lt_of_le ha12 with rfl | hlt
    · have hne_b := hne rfl
      have h1 : (v (a₁, b₁) - v (a₁, b₂)).natAbs = 1 := by
        fin_cases b₁ <;> fin_cases b₂ <;> simp [v] at hne_b ⊢
      rw [h1]; exact mem_distSet1_of_odd (by decide) (by omega)
    · set da := a₂.val - a₁.val
      have hda1 : 1 ≤ da := by omega
      have hda_hi : da ≤ t - 1 := by have := a₂.isLt; omega
      have ha2_eq : (a₂.val : ℤ) = (a₁.val : ℤ) + da := by omega
      have hdiff : v (a₁, b₁) - v (a₂, b₂) = 2 * (m : ℤ) * da + ((b₂.val : ℤ) - b₁.val) := by
        dsimp [v]; rw [ha2_eq]; ring
      rw [hdiff]
      by_cases hcase : da = 1 ∧ b₁ = 1 ∧ b₂ = 0
      · rcases hcase with ⟨hda1', rfl, rfl⟩
        rw [hda1', show 2 * (m : ℤ) * (1 : ℕ) + ((0 : Fin 2).val - (1 : Fin 2).val) =
          2 * (m : ℤ) - 1 by simp; ring, show (2 * (m : ℤ) - 1).natAbs = 2 * m - 1 by omega]
        exact mem_distSet1_of_odd ⟨m - 1, by omega⟩ (by omega)
      · have h2m_nn : (0 : ℤ) ≤ 2 * (m : ℤ) * da := by positivity
        have hb1_le : b₁.val ≤ 1 := Nat.le_pred_of_lt b₁.isLt
        have hb2_le : b₂.val ≤ 1 := Nat.le_pred_of_lt b₂.isLt
        have hlo : 2 * m ≤ (2 * (m : ℤ) * da + ((b₂.val : ℤ) - b₁.val)).natAbs := by
          by_cases hda_eq : da = 1
          · rw [hda_eq]; fin_cases b₁ <;> fin_cases b₂ <;> simp at hcase ⊢ <;> omega
          · have h4m : 4 * (m : ℤ) ≤ 2 * (m : ℤ) * da := by
              have : (2 : ℤ) ≤ da := by omega
              nlinarith
            omega
        have hhi : (2 * (m : ℤ) * da + ((b₂.val : ℤ) - b₁.val)).natAbs ≤ (k - 3) * m + 1 := by
          have hk3_z : 2 * (m : ℤ) * da ≤ (((k - 3) * m : ℕ) : ℤ) := by
            exact_mod_cast (by rw [mul_right_comm]; exact
              Nat.mul_le_mul_right m (by omega : 2 * da ≤ k - 3))
          omega
        exact mem_distSet2_odd_zero hodd (by omega) hlo hhi
  have hinj : Function.Injective (fun p : Fin t × Fin 2 ↦ φ (v p : ZMod (orderN k m q))) := by
    intro p₁ p₂ hcol; by_contra hne
    have hdist : (v p₁ - v p₂).natAbs ∈ distSet k m q := by
      rcases le_total p₁.1 p₂.1 with h12 | h21
      · exact hpair_dist p₁.1 p₂.1 p₁.2 p₂.2 h12 (fun h h2 ↦ hne (Prod.ext h h2))
      · rw [← Int.natAbs_neg, neg_sub]
        exact hpair_dist p₂.1 p₁.1 p₂.2 p₁.2 h21 (fun h h2 ↦ hne (Prod.ext h.symm h2.symm))
    have hadjG := critCirculant_adj_of_int (by omega) hm (by omega) hq_even hdist
    have hv1 := hv_range p₁; have hv1_nat : ((v p₁).toNat : ℤ) = v p₁ := by omega
    have huna : IsUnaffected (critCirculant k m q) G' (v p₁ : ZMod (orderN k m q)) := by
      rw [← hv1_nat, Int.cast_natCast]; exact hunaffected (v p₁).toNat (by omega) (by omega)
    exact φ.valid ((huna.adj_iff _).mp hadjG) hcol
  have hsurj : Function.Surjective (fun p : Fin t × Fin 2 ↦ φ (v p : ZMod (orderN k m q))) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
      simp [Fintype.card_prod, Fintype.card_fin, hk1, Nat.mul_comm]⟩).2
  obtain ⟨⟨a, b⟩, hcol_ab⟩ := hsurj (φ (i : ZMod (orderN k m q)))
  dsimp only at hcol_ab
  have ha0 : a.val = 0 := by
    by_contra hne0
    have ha1 : 1 ≤ a.val := Nat.pos_of_ne_zero hne0
    have ha_le : a.val ≤ t - 1 := Nat.le_pred_of_lt a.isLt
    have hb_le : b.val ≤ 1 := Nat.le_pred_of_lt b.isLt
    have hd_lo : 2 * m ≤ 2 * m * a.val + b.val := by nlinarith
    have hd_hi : 2 * m * a.val + b.val ≤ (k - 3) * m + 1 := by
      have : 2 * a.val ≤ k - 3 := by omega
      nlinarith
    have hdiff : i - v (a, b) = (2 * (m : ℤ) * a.val + b.val) + (q' : ℤ) * (n : ℤ) := by
      dsimp [v]; rw [hi_eq]; ring
    have hnat : (i - v (a, b)).natAbs = 2 * m * a.val + b.val + q' * n := by
      have h1 : 0 ≤ i - v (a, b) := by
        rw [hdiff]; exact add_nonneg (by positivity) (by positivity)
      have h2 : ((i - v (a, b)).natAbs : ℤ) = ((2 * m * a.val + b.val + q' * n : ℕ) : ℤ) := by
        rw [Int.ofNat_natAbs_of_nonneg h1, hdiff]; push_cast; ring
      exact Int.ofNat.inj h2
    have hdist : (i - v (a, b)).natAbs ∈ distSet k m q := by
      rw [hnat]
      exact mem_distSet2_odd hodd hq'_lt (by change 2 * m + q' * n ≤ _; omega)
        (by change _ ≤ (k - 3) * m + 1 + q' * n; omega)
    have hadjG := critCirculant_adj_of_int (by omega) hm (by omega) hq_even hdist
    have hvr := hv_range (a, b); have hv_nat : ((v (a, b)).toNat : ℤ) = v (a, b) := by omega
    have huna : IsUnaffected (critCirculant k m q) G' (v (a, b) : ZMod (orderN k m q)) := by
      rw [← hv_nat, Int.cast_natCast]; exact hunaffected (v (a, b)).toNat (by omega) (by omega)
    exact φ.valid ((huna.adj_iff _).mp hadjG.symm) hcol_ab
  have hvr := hv_range (a, b)
  rw [(expectedColor_eq_of_mem_Icc hk hm hq hq_even φ hunaffected hvr.1 hvr.2).symm] at hcol_ab
  rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
  · left; rw [← hcol_ab, show v (a, 0) = i₀ by dsimp [v]; rw [ha0]; simp]
    exact expectedColor_periodic_int hi₀_mod
  · right; rw [← hcol_ab, show v (a, 1) = i₀ - 1 by dsimp [v]; rw [ha0]; simp]
    exact expectedColor_periodic_int (hi₀_mod.sub_right 1)

private lemma twoColors_even_start_mod {k m q : ℕ} (hm : 1 ≤ m)
    {φ : ZMod (orderN k m q) → Fin (k - 1)} {c : Fin (k - 1)} {tEven tOdd : ℤ}
    (htEven : Even tEven) (htOdd : Odd tOdd)
    (hstruct : ∀ i : ℤ, expectedColor k m q φ i ≠ expectedColor k m q φ (i - 2) ↔
      ∃ a : ℤ, i = tEven + 2 * (m : ℤ) * a ∨ i = tOdd + 2 * (m : ℤ) * a)
    {t : ℤ} (ht_col : ∀ f : ℕ, f < m → expectedColor k m q φ (t + 2 * (f : ℤ)) = c) :
    (Even t → t ≡ tEven [ZMOD (2 * m : ℕ)]) ∧ (Odd t → t ≡ tOdd [ZMOD (2 * m : ℕ)]) := by
  have hsub : ∀ s : ℤ, s ≡ t [ZMOD 2] →
      expectedColor k m q φ s ≠ expectedColor k m q φ (s - 2) → t ≡ s [ZMOD (2 * m : ℕ)] := by
    intro s hpar hs_jump
    have h2m_pos : (0 : ℤ) < 2 * (m : ℤ) := by omega
    let r : ℤ := (s - t) % (2 * (m : ℤ))
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ h2m_pos.ne'
    have hr_lt : r < 2 * (m : ℤ) := Int.emod_lt_of_pos _ h2m_pos
    have hr_even : (2 : ℤ) ∣ r := by
      obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hpar
      have hdiv := Int.mul_ediv_add_emod (s - t) (2 * (m : ℤ))
      exact ⟨-d - (m : ℤ) * ((s - t) / (2 * (m : ℤ))), by dsimp [r]; linarith⟩
    let f : ℕ := (r / 2).toNat
    have hmod2m : t + 2 * (f : ℤ) ≡ s [ZMOD (2 * m : ℕ)] := by
      have h1 : (s - t) % (2 * (m : ℤ)) ≡ s - t [ZMOD (2 * m : ℕ)] :=
        Int.mod_modEq (s - t) ((2 * m : ℕ) : ℤ)
      rw [show 2 * (f : ℤ) = r by omega]; simpa [add_sub_cancel] using h1.add_left t
    have hf0 : f = 0 := by
      by_contra hf_ne; have hf1 : 1 ≤ f := Nat.pos_of_ne_zero hf_ne
      have hcol_eq : expectedColor k m q φ (t + 2 * (f : ℤ)) =
          expectedColor k m q φ (t + 2 * (f : ℤ) - 2) := by
        rw [ht_col f (by omega), show t + 2 * (f : ℤ) - 2 = t + 2 * ((f - 1 : ℕ) : ℤ) by
          rw [Nat.cast_sub hf1]; push_cast; ring, ht_col (f - 1) (by omega)]
      obtain ⟨a, ha⟩ := (hstruct s).mp hs_jump; obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hmod2m
      have hjump : expectedColor k m q φ (t + 2 * (f : ℤ)) ≠
          expectedColor k m q φ (t + 2 * (f : ℤ) - 2) := (hstruct _).mpr (by
        rcases ha with rfl | rfl
        · exact ⟨a - b, Or.inl (by push_cast at hb; linarith)⟩
        · exact ⟨a - b, Or.inr (by push_cast at hb; linarith)⟩)
      exact hjump hcol_eq
    simpa [hf0] using hmod2m
  refine ⟨fun hte ↦ hsub tEven ((Int.even_iff.mp htEven).trans (Int.even_iff.mp hte).symm)
      ((hstruct tEven).mpr ⟨0, Or.inl (by ring)⟩),
    fun hto ↦ hsub tOdd ((Int.odd_iff.mp htOdd).trans (Int.odd_iff.mp hto).symm)
      ((hstruct tOdd).mpr ⟨0, Or.inr (by ring)⟩)⟩

private lemma twoColors_even {k m q : ℕ} (hk : 6 ≤ k) (heven : Even k) (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN k m q))} (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i i₀ : ℤ} {q' : ℕ} (hi₀_lo : (periodLen k m : ℤ) + 1 ≤ i₀)
    (hi₀_hi : i₀ ≤ 2 * (periodLen k m : ℤ)) (hi₀_mod : i₀ ≡ i [ZMOD periodLen k m])
    (hq'_pos : 1 ≤ q') (hq'_lt : q' < q / 2)
    (hi_eq : i = i₀ + (q' : ℤ) * (periodLen k m : ℤ)) :
    φ (i : ZMod (orderN k m q)) = expectedColor k m q φ i ∨
      φ (i : ZMod (orderN k m q)) = expectedColor k m q φ (i - 1) := by
  set n := periodLen k m
  have hn_eq : n = 2 * (k - 1) * m := periodLen_of_even heven
  have hn_z : (n : ℤ) = (2 * (k : ℤ) - 2) * (m : ℤ) := by
    rw [hn_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  set c : Fin (k - 1) := φ (i : ZMod (orderN k m q))
  have hne_nb : ∀ j : ℤ,
      ((i₀ - ((k : ℤ) - 4) * m - 2 ≤ j ∧ j ≤ i₀ - 2 * (m : ℤ)) ∨
        (i₀ + 2 * (m : ℤ) - 1 ≤ j ∧ j ≤ i₀ + ((k : ℤ) - 4) * m + 1)) →
      expectedColor k m q φ j ≠ c := by
    intro j hj_range
    have hj_lo : 1 ≤ j := by
      have : (n : ℤ) + 1 - ((k : ℤ) - 4) * m - 2 = ((k : ℤ) + 2) * m - 1 := by linarith [hn_z]
      have : 8 * (m : ℤ) ≤ ((k : ℤ) + 2) * m := by nlinarith
      omega
    have hj_hi : j ≤ 3 * (n : ℤ) := by
      have : ((k : ℤ) - 4) * m + 1 ≤ (n : ℤ) := by
        have : 0 ≤ ((k : ℤ) + 2) * m - 1 := by nlinarith
        linarith [hn_z]
      omega
    rw [expectedColor_eq_of_mem_Icc (by omega) hm hq hq_even φ hunaffected hj_lo hj_hi]
    have hdist : (i - j).natAbs ∈ distSet k m q := by
      rcases hj_range with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hnat : (i - j).natAbs = (i₀ - j).toNat + q' * n := by rw [hi_eq]; omega
        rw [hnat]
        have hk4 : (((k - 4) * m + 2 : ℕ) : ℤ) = ((k : ℤ) - 4) * m + 2 := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
        exact mem_distSet2_even heven hq'_lt (Nat.add_le_add_right (by omega) _)
          (Nat.add_le_add_right (by rw [← Int.ofNat_le, hk4]; omega) _)
      · have hsub_pos : 1 ≤ (n : ℤ) - (j - i₀) := by
          have : 1 ≤ ((k : ℤ) + 2) * m - 1 := by nlinarith
          linarith [hn_z]
        have hq1 : ((q' : ℤ) * (n : ℤ)) = (n : ℤ) + ((q' - 1 : ℕ) : ℤ) * (n : ℤ) := by
          rw [Nat.cast_sub hq'_pos]; push_cast; ring
        have hnat : (i - j).natAbs = (n - (j - i₀).toNat) + (q' - 1) * n := by
          rw [hi_eq, hq1]; omega
        have hcast_d : ((n - (j - i₀).toNat : ℕ) : ℤ) = (n : ℤ) - (j - i₀) := by omega
        have hk2 : (((k + 2) * m - 1 : ℕ) : ℤ) = ((k : ℤ) + 2) * m - 1 := by
          rw [Nat.cast_sub (by nlinarith : 1 ≤ (k + 2) * m), Nat.cast_mul, Nat.cast_add]; norm_num
        have h2k4 : (((2 * k - 4) * m + 1 : ℕ) : ℤ) = (2 * (k : ℤ) - 4) * m + 1 := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
        have hlo_n : (k + 2) * m - 1 ≤ n - (j - i₀).toNat := by
          rw [← Int.ofNat_le, hcast_d, hk2]; linarith [hn_z]
        have hhi_n : n - (j - i₀).toNat ≤ (2 * k - 4) * m + 1 := by
          rw [← Int.ofNat_le, hcast_d, h2k4]; linarith [hn_z]
        rw [hnat]
        exact mem_distSet3_even heven (q' := q' - 1) (by omega)
          (Nat.add_le_add_right hlo_n _) (Nat.add_le_add_right hhi_n _)
    have hadjG := critCirculant_adj_of_int (by omega) hm (by omega) hq_even hdist
    have hj_nat : (j.toNat : ℤ) = j := by omega
    have huna : IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)) := by
      rw [← hj_nat, Int.cast_natCast]; exact hunaffected j.toNat (by omega) (by omega)
    exact fun heq ↦ φ.valid ((huna.adj_iff _).mp hadjG.symm) heq
  obtain ⟨t₁', t₂', hnot_mod', _, hiff'⟩ :=
    equivStructure_even_of_ge_six hk heven hm hq hq_even φ hunaffected c
  let L : ℤ := i₀ - ((k : ℤ) - 4) * m - 2
  have hn_pos : 0 < n := periodLen_pos (by omega) hm
  obtain ⟨s₁, hs1_lo, hs1_hi, hs1_mod⟩ := exists_mem_Ico_modEq hn_pos L t₁'
  obtain ⟨s₂, hs2_lo, hs2_hi, hs2_mod⟩ := exists_mem_Ico_modEq hn_pos L t₂'
  have hs_ne : s₁ ≠ s₂ := fun h ↦ hnot_mod' (hs1_mod.symm.trans (h ▸ hs2_mod))
  let t₁ : ℤ := min s₁ s₂; let t₂ : ℤ := max s₁ s₂
  have ht_lt : t₁ < t₂ := by rcases lt_or_gt_of_ne hs_ne with h | h <;> simp [t₁, t₂, h.le, h]
  have hiff : ∀ l : ℤ, expectedColor k m q φ l = c ↔ InColorBlocks k m t₁ t₂ l := fun l ↦ by
    rw [hiff' l]
    rcases le_total s₁ s₂ with h | h
    · simpa [t₁, t₂, min_eq_left h, max_eq_right h] using
        inColorBlocks_congr_starts hs1_mod.symm hs2_mod.symm
    · simpa [t₁, t₂, min_eq_right h, max_eq_left h] using
        (inColorBlocks_congr_starts hs1_mod.symm hs2_mod.symm).trans
          ⟨fun ⟨f, hf, p⟩ ↦ ⟨f, hf, p.symm⟩, fun ⟨f, hf, p⟩ ↦ ⟨f, hf, p.symm⟩⟩
  have ht_bounds : ∀ t ∈ ({t₁, t₂} : Finset ℤ), L ≤ t ∧ t < L + (n : ℤ) := fun t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact min_rec' (fun x ↦ L ≤ x ∧ x < L + n) ⟨hs1_lo, hs1_hi⟩ ⟨hs2_lo, hs2_hi⟩
    · rw [Finset.mem_singleton.mp ht]
      exact max_rec' (fun x ↦ L ≤ x ∧ x < L + n) ⟨hs1_lo, hs1_hi⟩ ⟨hs2_lo, hs2_hi⟩
  have ht_block_col : ∀ t ∈ ({t₁, t₂} : Finset ℤ), ∀ f : ℕ, f < m →
      expectedColor k m q φ (t + 2 * (f : ℤ)) = c := fun t ht f hf ↦ (hiff _).mpr
    ((Finset.mem_insert.mp ht).elim (fun h ↦ ⟨f, hf, Or.inl (h ▸ Int.ModEq.rfl)⟩)
      (fun h ↦ ⟨f, hf, Or.inr (Finset.mem_singleton.mp h ▸ Int.ModEq.rfl)⟩))
  have hLn : L + (n : ℤ) = i₀ + ((k : ℤ) + 2) * m - 2 := by dsimp [L]; linarith [hn_z]
  have ht_in_T : ∀ t ∈ ({t₁, t₂} : Finset ℤ),
      (i₀ - 2 * (m : ℤ) + 1 ≤ t ∧ t ≤ i₀) ∨
        (i₀ + ((k : ℤ) - 4) * m + 2 ≤ t ∧ t ≤ i₀ + (k : ℤ) * m - 1) := by
    intro t ht; obtain ⟨ht_lo, ht_hi⟩ := ht_bounds t ht
    rw [hLn] at ht_hi; dsimp [L] at ht_lo; by_contra hbad
    have hjump_nb : ∀ t0 B : ℤ, t0 ≡ t [ZMOD n] → 1 ≤ B - t0 → B - t0 ≤ 2 * (m : ℤ) - 2 →
        ∃ w : ℤ, B ≤ w ∧ w ≤ B + 1 ∧ expectedColor k m q φ w = c := by
      intro t0 B hmod h1 h2
      let w := if (B - t0) % 2 = 0 then B else B + 1
      have hwe : (w - t0) % 2 = 0 := by dsimp [w]; split_ifs <;> omega
      have hwr : 2 ≤ w - t0 ∧ w - t0 ≤ 2 * (m : ℤ) - 2 := by dsimp [w]; split_ifs <;> omega
      let f : ℕ := ((w - t0) / 2).toNat
      have hw_mod : w ≡ t + 2 * (f : ℤ) [ZMOD n] :=
        (show w = t0 + 2 * (f : ℤ) by omega) ▸ hmod.add_right _
      refine ⟨w, by dsimp [w]; split_ifs <;> omega, by dsimp [w]; split_ifs <;> omega, ?_⟩
      rw [expectedColor_periodic_int hw_mod]; exact ht_block_col t ht f (by omega)
    have hnot1 : ¬ (i₀ - ((k : ℤ) - 4) * m - 2 ≤ t ∧ t ≤ i₀ - 2 * (m : ℤ)) := fun h ↦
      hne_nb t (Or.inl h) (by simpa using ht_block_col t ht 0 hm)
    have hnot2 : ¬ (i₀ + 1 ≤ t ∧ t ≤ i₀ + 2 * (m : ℤ) - 2) := fun ⟨hlo, hhi⟩ ↦ by
      have hkm : 2 * (m : ℤ) ≤ ((k : ℤ) - 4) * m := by nlinarith
      obtain ⟨w, hw1, hw2, hwc⟩ :=
        hjump_nb t (i₀ + 2 * (m : ℤ) - 1) Int.ModEq.rfl (by omega) (by omega)
      exact hne_nb w (Or.inr ⟨by omega, by omega⟩) hwc
    have hnot3 : ¬ (i₀ + 2 * (m : ℤ) - 1 ≤ t ∧ t ≤ i₀ + ((k : ℤ) - 4) * m + 1) := fun h ↦
      hne_nb t (Or.inr h) (by simpa using ht_block_col t ht 0 hm)
    have hnot4 : ¬ (i₀ + (k : ℤ) * m ≤ t ∧ t < i₀ + ((k : ℤ) + 2) * m - 2) := fun ⟨hlo, hhi⟩ ↦ by
      have hkm : 2 * (m : ℤ) ≤ ((k : ℤ) - 4) * m := by nlinarith
      have : ((k : ℤ) - 2) * m = ((k : ℤ) - 4) * m + 2 * m := by ring
      obtain ⟨w, hw1, hw2, hwc⟩ := hjump_nb (t - n) (i₀ - ((k : ℤ) - 4) * m - 2)
        (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩) (by linarith [hn_z]) (by linarith [hn_z])
      exact hne_nb w (Or.inl ⟨by omega, by omega⟩) hwc
    omega
  obtain ⟨tEven, tOdd, htEven, htOdd, hstruct⟩ := structureClaim hk hm hq hq_even φ hunaffected
  have hstart_2m : ∀ t ∈ ({t₁, t₂} : Finset ℤ),
      (Even t → t ≡ tEven [ZMOD (2 * m : ℕ)]) ∧ (Odd t → t ≡ tOdd [ZMOD (2 * m : ℕ)]) :=
    fun t ht ↦ twoColors_even_start_mod hm htEven htOdd hstruct (ht_block_col t ht)
  have hdiff_ge4m : 4 * (m : ℤ) ≤ t₂ - t₁ := by
    by_cases hpar : Even (t₂ - t₁)
    · have hmod2m : t₁ ≡ t₂ [ZMOD (2 * m : ℕ)] := by
        have hs1 := hstart_2m t₁ (by simp); have hs2 := hstart_2m t₂ (by simp)
        rcases Int.even_or_odd t₁ with h1 | h1
        · exact (hs1.1 h1).trans (hs2.1 (Int.even_iff.mpr (by
            have := Int.even_iff.mp h1; have := Int.even_iff.mp hpar; omega))).symm
        · exact (hs1.2 h1).trans (hs2.2 (Int.odd_iff.mpr (by
            have := Int.odd_iff.mp h1; have := Int.even_iff.mp hpar; omega))).symm
      obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hmod2m
      rw [show ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; ring] at ha
      have ha_pos : 1 ≤ a := by nlinarith
      have ha_ne1 : a ≠ 1 := fun ha1 ↦ by
        simp only [ha1, mul_one] at ha
        exact expectedColor_ne_of_int_dist (by omega) hm hq hq_even φ hunaffected ht_lt.le
          (by rw [ha, show (2 * (m : ℤ)).toNat = 2 * m by omega]; exact two_mul_mem_distSet hk hq)
          ((by simpa using ht_block_col t₂ (by simp) 0 hm : expectedColor k m q φ t₂ = c).trans
            (by simpa using ht_block_col t₁ (by simp) 0 hm : expectedColor k m q φ t₁ = c).symm)
      have ha2 : 2 ≤ a := by omega
      nlinarith
    · by_contra hlt
      have ht1_m : expectedColor k m q φ (t₁ + 2 * (m : ℤ) - 2) = c := by
        have := ht_block_col t₁ (by simp) (m - 1) (by omega)
        rwa [Nat.cast_sub hm, Nat.cast_one, mul_sub, mul_one, ← add_sub_assoc] at this
      have ht2_col : expectedColor k m q φ t₂ = c := by simpa using ht_block_col t₂ (by simp) 0 hm
      let d : ℤ := t₂ - (t₁ + 2 * (m : ℤ) - 2)
      have hd_odd : Odd d.natAbs := by
        obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp hpar
        exact Int.natAbs_odd.mpr ⟨r - (m : ℤ) + 1, by dsimp [d]; linarith⟩
      have hd_abs : d.natAbs ≤ 2 * m + 1 := by dsimp [d]; omega
      have hd_mem : d.natAbs ∈ distSet k m q := by
        by_cases hd_lt : d.natAbs < 2 * m
        · exact mem_distSet1_of_odd hd_odd hd_lt
        · have hhi : d.natAbs ≤ (k - 4) * m + 2 := by
            have : 2 * m ≤ (k - 4) * m := Nat.mul_le_mul_right m (by omega); omega
          exact mem_distSet2_even_zero heven (by omega) (by omega) hhi
      have hne : expectedColor k m q φ t₂ ≠ expectedColor k m q φ (t₁ + 2 * (m : ℤ) - 2) := by
        refine expectedColor_ne_of_dist (by omega) hm hq hq_even φ hunaffected hd_mem ?_
        rcases le_or_gt 0 d with hd_nn | hd_neg
        · left; dsimp [d]; rw [Int.ofNat_natAbs_of_nonneg hd_nn]
        · right; rw [show (d.natAbs : ℤ) = -d by omega]; dsimp [d]; ring_nf; exact Int.ModEq.rfl
      exact hne (ht2_col.trans ht1_m.symm)
  have ht1_T1 : i₀ - 2 * (m : ℤ) + 1 ≤ t₁ ∧ t₁ ≤ i₀ := by
    have hmul_k4 : ((k : ℤ) - 4) * m = (k : ℤ) * m - 4 * m := by ring
    have hk4_ge : 2 * (m : ℤ) ≤ ((k : ℤ) - 4) * m := by nlinarith
    rcases ht_in_T t₁ (by simp) with h1 | h1
    · exact h1
    · exfalso; rcases ht_in_T t₂ (by simp) with h2 | h2 <;> omega
  have ht1_col : expectedColor k m q φ t₁ = c := by simpa using ht_block_col t₁ (by simp) 0 hm
  have hs1 := hstart_2m t₁ (by simp)
  by_cases hpar : t₁ % 2 = i₀ % 2
  · let f : ℕ := ((i₀ - t₁) / 2).toNat
    have hcol_i₀ : expectedColor k m q φ i₀ = c := by
      rw [show i₀ = t₁ + 2 * (f : ℤ) by omega,
        block_const_of_structure htEven htOdd hstruct hs1.1 hs1.2 f (by omega), ht1_col]
    left; rw [← hcol_i₀]; exact expectedColor_periodic_int hi₀_mod
  · let f : ℕ := ((i₀ - 1 - t₁) / 2).toNat
    have hcol_i₀ : expectedColor k m q φ (i₀ - 1) = c := by
      rw [show i₀ - 1 = t₁ + 2 * (f : ℤ) by omega,
        block_const_of_structure htEven htOdd hstruct hs1.1 hs1.2 f (by omega), ht1_col]
    right; rw [← hcol_i₀]; exact expectedColor_periodic_int (hi₀_mod.sub_right 1)

/-- For `k ≥ 5` and every vertex index `1 ≤ i ≤ orderN k m q / 2`, the color `φ i` equals either
`expectedColor k m q φ i` or `expectedColor k m q φ (i - 1)`. -/
theorem twoColorsClaim {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 6 ≤ q) (hq_even : Even q)
    {G' : SimpleGraph (ZMod (orderN k m q))} (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ (orderN k m q : ℤ) / 2) :
    φ (i : ZMod (orderN k m q)) = expectedColor k m q φ i ∨
      φ (i : ZMod (orderN k m q)) = expectedColor k m q φ (i - 1) := by
  by_cases hi3 : i ≤ 3 * (periodLen k m : ℤ)
  · left; exact (expectedColor_eq_of_mem_Icc hk hm hq hq_even φ hunaffected hi1 hi3).symm
  · set n := periodLen k m
    have hn_pos : 0 < n := periodLen_pos (by omega) hm
    let i₀ : ℤ := (i - 1) % (n : ℤ) + 1 + (n : ℤ)
    have hmod_nn : 0 ≤ (i - 1) % (n : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod_lt : (i - 1) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hi₀_mod : i₀ ≡ i [ZMOD n] :=
      (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩ :
        ((i - 1) % (n : ℤ) + 1) + (n : ℤ) ≡ (i - 1) % (n : ℤ) + 1 [ZMOD n]).trans
        (by simpa [sub_add_cancel] using (Int.mod_modEq (i - 1) n).add_right 1)
    let q' : ℕ := ((i - i₀) / (n : ℤ)).toNat
    have hi_eq : i = i₀ + (q' : ℤ) * (n : ℤ) := by
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hi₀_mod
      have hdiv : (i - i₀) / (n : ℤ) = t := by rw [ht, Int.mul_ediv_cancel_left _ (by omega)]
      have ht_pos : 1 ≤ t := by nlinarith
      rw [show (q' : ℤ) = t by dsimp [q']; rw [hdiv]; omega]; linarith
    have hq'_pos : 1 ≤ q' := by
      have : (n : ℤ) < (q' : ℤ) * (n : ℤ) := by omega
      nlinarith
    have hq'_lt : q' < q / 2 := by
      obtain ⟨t, ht⟩ := hq_even
      have hN_half : (orderN k m q : ℤ) / 2 = (t : ℤ) * (n : ℤ) := by
        rw [orderN_def, ht, show t + t = 2 * t by ring]; push_cast
        rw [show ((2 * t : ℤ) * n + 1) = 1 + (t * n) * 2 by ring,
          Int.add_mul_ediv_right _ _ (by decide)]
        norm_num
      have hqt : (q' : ℤ) * (n : ℤ) < (t : ℤ) * (n : ℤ) := by linarith
      have : (q' : ℤ) < (t : ℤ) := by nlinarith
      omega
    rcases Nat.even_or_odd k with heven | hodd
    · have hk6 : 6 ≤ k := hk.lt_or_eq.resolve_right fun h ↦ absurd (h ▸ heven) (by decide)
      exact twoColors_even hk6 heven hm hq hq_even φ hunaffected (by omega) (by omega) hi₀_mod
        hq'_pos hq'_lt hi_eq
    · exact twoColors_odd hk hodd hm hq hq_even φ hunaffected (by omega) (by omega) hi₀_mod
        hq'_lt hi_eq

end TwoColorsClaim

/-! ### 5. Parity Concentration on `2 * m` Consecutive Vertices (`2m-claim`) -/

section TwoMClaim

private lemma twoMClaim_of_parity_gt {k m q r : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) (hq : 2 ≤ q)
    (hq_even : Even q) (R : Finset (Sym2 (ZMod (orderN k m q)))) (hR : R.card ≤ r)
    (φ : ((critCirculant k m q).deleteEdges
      (R : Set (Sym2 (ZMod (orderN k m q))))).Coloring (Fin (k - 1)))
    {a : ℤ} (ha1 : 1 ≤ a) (ha2 : a + 2 * (m : ℤ) - 1 ≤ (orderN k m q : ℤ) / 2)
    (c : Fin (k - 1)) (p : ℤ)
    (hgt : r < (((Finset.Ico a (a + 2 * (m : ℤ))).filter
      (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c)).filter (fun j : ℤ ↦ j % 2 = p)).card) :
    ∀ y ∈ (Finset.Ico a (a + 2 * (m : ℤ))).filter
      (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c), y % 2 = p := by
  let N := orderN k m q; let I : Finset ℤ := Finset.Ico a (a + 2 * (m : ℤ))
  let S_c : Finset ℤ := I.filter (fun j : ℤ ↦ φ (j : ZMod N) = c)
  let S_p : Finset ℤ := S_c.filter (fun j : ℤ ↦ j % 2 = p)
  intro y hy; by_contra hne_p
  let e : ℤ → Sym2 (ZMod N) := fun x ↦ s((x : ZMod N), (y : ZMod N))
  have hcast_inj : ∀ u ∈ I, ∀ v ∈ I, (u : ZMod N) = (v : ZMod N) → u = v := fun u hu v hv heq ↦ by
    rw [Finset.mem_Ico] at hu hv; rw [ZMod.intCast_eq_intCast_iff] at heq
    exact eq_of_mem_Ico_modEq (n := N) (a := 1) (by omega) (by omega) (by omega) (by omega) heq
  have hinj : Set.InjOn e (S_p : Set ℤ) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hcast_inj x₁ hx₁.1.1 x₂ hx₂.1.1 h1
    · exact absurd ((hcast_inj x₁ hx₁.1.1 y (Finset.mem_filter.mp hy).1 h1) ▸ hx₁.2) hne_p
  have hcard_lt : R.card < (S_p.image e).card := by
    rw [Finset.card_image_of_injOn hinj]; exact lt_of_le_of_lt hR hgt
  obtain ⟨ed, hed_img, hed_nR⟩ := Finset.not_subset.mp fun hsub ↦
    not_lt_of_ge (Finset.card_le_card hsub) hcard_lt
  obtain ⟨x, hx_mem, rfl⟩ := Finset.mem_image.mp hed_img
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hx_mem
  rw [Finset.mem_filter, Finset.mem_Ico] at hy
  have hadjG : (critCirculant k m q).Adj (x : ZMod N) (y : ZMod N) := critCirculant_adj_of_int
    hk hm hq hq_even (mem_distSet1_of_odd (Int.natAbs_odd.mpr (Int.odd_iff.mpr (by omega)))
      (by omega))
  exact φ.valid (deleteEdges_adj.mpr ⟨hadjG, hed_nR⟩) (hx_mem.1.2.trans hy.2.symm)

/-- If more than `2 * r` indices in `[a, a + 2 * m)` (`1 ≤ a`, `a + 2 * m - 1 ≤ orderN k m q / 2`)
have color `c` under a proper `(k - 1)`-coloring of `critCirculant k m q - R` (`R.card ≤ r`),
then all indices of color `c` in `[a, a + 2 * m)` share the same parity. -/
theorem twoMClaim {k m q r : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) (hq : 2 ≤ q) (hq_even : Even q)
    {R : Finset (Sym2 (ZMod (orderN k m q)))} (hR : R.card ≤ r)
    {G' : SimpleGraph (ZMod (orderN k m q))}
    (hG' : G' = (critCirculant k m q).deleteEdges (R : Set (Sym2 (ZMod (orderN k m q)))))
    (φ : G'.Coloring (Fin (k - 1))) {a : ℤ} (ha1 : 1 ≤ a)
    (ha2 : a + 2 * (m : ℤ) - 1 ≤ (orderN k m q : ℤ) / 2) (c : Fin (k - 1))
    (hcnt : 2 * r < ((Finset.Ico a (a + 2 * (m : ℤ))).filter
      (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c)).card) :
    ∀ x ∈ Finset.Ico a (a + 2 * (m : ℤ)), ∀ y ∈ Finset.Ico a (a + 2 * (m : ℤ)),
      φ (x : ZMod (orderN k m q)) = c → φ (y : ZMod (orderN k m q)) = c → x % 2 = y % 2 := by
  subst hG'
  let S_c : Finset ℤ := (Finset.Ico a (a + 2 * (m : ℤ))).filter
    (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c)
  change 2 * r < S_c.card at hcnt
  let S₀ : Finset ℤ := S_c.filter (fun j : ℤ ↦ j % 2 = 0)
  let S₁ : Finset ℤ := S_c.filter (fun j : ℤ ↦ j % 2 = 1)
  have hsum : S₀.card + S₁.card = S_c.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j h0 h1 ↦ by
      rw [Finset.mem_filter] at h0 h1; omega)]
    congr 1; ext j; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hj ↦
      (Int.emod_two_eq_zero_or_one j).elim (fun h ↦ Or.inl ⟨hj, h⟩) (fun h ↦ Or.inr ⟨hj, h⟩)⟩
  have hall : ∀ p : ℤ, r < (S_c.filter (fun j : ℤ ↦ j % 2 = p)).card →
      ∀ z ∈ S_c, z % 2 = p :=
    twoMClaim_of_parity_gt hk hm hq hq_even R hR φ ha1 ha2 c
  intro x hx y hy hxc hyc
  rcases (by omega : r < S₀.card ∨ r < S₁.card) with h0 | h1
  · exact (hall 0 h0 x (Finset.mem_filter.mpr ⟨hx, hxc⟩)).trans
      (hall 0 h0 y (Finset.mem_filter.mpr ⟨hy, hyc⟩)).symm
  · exact (hall 1 h1 x (Finset.mem_filter.mpr ⟨hx, hxc⟩)).trans
      (hall 1 h1 y (Finset.mem_filter.mpr ⟨hy, hyc⟩)).symm

end TwoMClaim

end Papers.arxiv_2508_08703
