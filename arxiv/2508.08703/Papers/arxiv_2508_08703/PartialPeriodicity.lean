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

public import Papers.arxiv_2508_08703.ColorStructure

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Periodicity of `(k - 1)`-Colorings on Consecutive Sets

This module formalizes Lemma `partial-periodicity-lemma` from Section 4 of Skottova and Steiner
(*Critical edge sets in vertex-critical graphs*, `arXiv:2508.08703`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_08703.partialPeriodicity_canonical`: canonical interval case where
  `[1, 3 * periodLen k m]` is unaffected and `φ` agrees with `expectedColor k m q φ` on `[1, l']`.
- `Papers.arxiv_2508_08703.partialPeriodicityLemma`: Lemma `partial-periodicity-lemma` for
  arbitrary consecutive vertex sets `S ⊆ S'`.

## Source correspondence

Corresponds to `main.tex` lines 387–389, 458–470, and 744–821.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph Finset

/-! ### 1. Arithmetic, Parity-Counting, and Automorphism Pullback Helpers -/

section Helpers

private lemma four_mul_le_periodLen {k m : ℕ} (hk : 5 ≤ k) : 4 * m ≤ periodLen k m := by
  rw [periodLen_def]
  split_ifs with hodd
  · exact Nat.mul_le_mul_right m (by omega)
  · have : 8 * m ≤ 2 * (k - 1) * m := by
      have : 8 ≤ 2 * (k - 1) := by omega
      exact Nat.mul_le_mul_right m this
    omega

private lemma orderN_quarter_add_periodLen_le_half {k m q : ℕ} (hq : 12 ≤ q) (hq_div : 4 ∣ q) :
    (orderN k m q - 1) / 4 + periodLen k m ≤ orderN k m q / 2 := by
  obtain ⟨t, rfl⟩ := hq_div
  have ht : 3 ≤ t := by omega
  have hq1 : (orderN k m (4 * t) - 1) / 4 = t * periodLen k m := by
    rw [orderN_def, Nat.add_sub_cancel, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
  have hq2 : orderN k m (4 * t) / 2 = 2 * t * periodLen k m := by
    rw [orderN_def, show 4 * t * periodLen k m + 1 = 1 + 2 * (2 * t * periodLen k m) by ring,
      Nat.add_mul_div_left _ _ (by decide)]
    simp
  rw [hq1, hq2, ← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma orderN_quarter_lt_half {k m q : ℕ} (hk : 5 ≤ k) (hm : 1 ≤ m) (hq : 12 ≤ q)
    (hq_div : 4 ∣ q) :
    (orderN k m q - 1) / 4 < orderN k m q / 2 := by
  have hpos : 0 < periodLen k m := periodLen_pos (by omega) hm
  have hle := orderN_quarter_add_periodLen_le_half (k := k) (m := m) hq hq_div
  omega

private lemma two_mul_card_filter_parity_le (a : ℤ) (L : ℕ) (p : ℤ) :
    2 * ((Finset.Ico a (a + (L : ℤ))).filter (fun j : ℤ ↦ j % 2 = p)).card ≤ L + 1 := by
  let S := (Finset.Ico a (a + (L : ℤ))).filter (fun j : ℤ ↦ j % 2 = p)
  have hdisj : Disjoint S (S.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_image] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    rw [Finset.mem_filter] at hx hy
    omega
  have hsub : S ∪ S.image (· + 1) ⊆ Finset.Ico a (a + (L : ℤ) + 1) := by
    intro x hx
    rw [Finset.mem_Ico]
    rcases Finset.mem_union.mp hx with h | h
    · rw [Finset.mem_filter, Finset.mem_Ico] at h
      omega
    · rw [Finset.mem_image] at h
      obtain ⟨y, hy, rfl⟩ := h
      rw [Finset.mem_filter, Finset.mem_Ico] at hy
      omega
  have hcard : S.card + (S.image (· + 1)).card ≤ (Finset.Ico a (a + (L : ℤ) + 1)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun x y h ↦ by omega), Int.card_Ico] at hcard
  have hcard_eq : (a + (L : ℤ) + 1 - a).toNat = L + 1 := by omega
  rw [hcard_eq] at hcard
  dsimp only [S] at hcard
  omega

private lemma card_filter_le_two_mul_of_adj {k m q r : ℕ} (hk : 4 ≤ k) (hm : 1 ≤ m) (hq : 2 ≤ q)
    (hq_even : Even q) {R : Finset (Sym2 (ZMod (orderN k m q)))} (hR : R.card ≤ r)
    {G' : SimpleGraph (ZMod (orderN k m q))}
    (hG' : G' = (critCirculant k m q).deleteEdges (R : Set (Sym2 (ZMod (orderN k m q)))))
    (φ : G'.Coloring (Fin (k - 1))) {a i : ℤ} (ha1 : 1 ≤ a)
    (ha2 : a + 2 * (m : ℤ) - 1 ≤ (orderN k m q : ℤ) / 2)
    (hi_lo : a ≤ i) (hi_hi : i + 1 < a + 2 * (m : ℤ)) (c : Fin (k - 1))
    (hc0 : φ (i : ZMod (orderN k m q)) = c)
    (hc1 : φ ((i + 1 : ℤ) : ZMod (orderN k m q)) = c) :
    ((Finset.Ico a (a + 2 * (m : ℤ))).filter
      (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c)).card ≤ 2 * r := by
  by_contra hgt
  have hpar := twoMClaim hk hm hq hq_even hR hG' φ ha1 ha2 c (by omega)
    i (Finset.mem_Ico.mpr ⟨hi_lo, by omega⟩) (i + 1) (Finset.mem_Ico.mpr ⟨by omega, hi_hi⟩)
    hc0 hc1
  omega

private def pullbackColoring {k m q : ℕ} (e : critCirculant k m q ≃g critCirculant k m q)
    {R : Finset (Sym2 (ZMod (orderN k m q)))}
    (φ : ((critCirculant k m q).deleteEdges
      (R : Set (Sym2 (ZMod (orderN k m q))))).Coloring (Fin (k - 1))) :
    ((critCirculant k m q).deleteEdges
      ((R.image (Sym2.map e) : Finset (Sym2 (ZMod (orderN k m q)))) :
        Set (Sym2 (ZMod (orderN k m q))))).Coloring (Fin (k - 1)) :=
  Coloring.mk (fun y ↦ φ (e.symm y)) fun {u v} huv ↦ by
    rw [deleteEdges_adj] at huv
    apply φ.valid
    rw [deleteEdges_adj]
    refine ⟨e.symm.map_rel_iff.mpr huv.1, fun hmem ↦ huv.2 ?_⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨s(e.symm u, e.symm v), hmem, ?_⟩
    simp

private lemma pullbackColoring_comp {k m q : ℕ} (e : critCirculant k m q ≃g critCirculant k m q)
    {R : Finset (Sym2 (ZMod (orderN k m q)))}
    (φ : ((critCirculant k m q).deleteEdges
      (R : Set (Sym2 (ZMod (orderN k m q))))).Coloring (Fin (k - 1)))
    (x : ZMod (orderN k m q)) :
    pullbackColoring e φ (e x) = φ x := by
  change φ (e.symm (e x)) = φ x
  rw [e.symm_apply_apply]

private lemma isUnaffected_pullback {k m q : ℕ}
    (e : critCirculant k m q ≃g critCirculant k m q)
    {R : Finset (Sym2 (ZMod (orderN k m q)))} {x : ZMod (orderN k m q)}
    (hx : IsUnaffected (critCirculant k m q)
      ((critCirculant k m q).deleteEdges (R : Set (Sym2 (ZMod (orderN k m q))))) x) :
    IsUnaffected (critCirculant k m q)
      ((critCirculant k m q).deleteEdges
        ((R.image (Sym2.map e) : Finset (Sym2 (ZMod (orderN k m q)))) :
          Set (Sym2 (ZMod (orderN k m q))))) (e x) := by
  intro w
  rw [deleteEdges_adj]
  refine ⟨fun hadj ↦ ⟨hadj, fun hmem ↦ ?_⟩, fun h ↦ h.1⟩
  rw [Finset.mem_coe, Finset.mem_image] at hmem
  obtain ⟨ed, hed, hed_eq⟩ := hmem
  have hadj_x : (critCirculant k m q).Adj x (e.symm w) := by
    simpa using e.symm.map_rel_iff.mpr hadj
  have hed_x : ed = s(x, e.symm w) := by
    have := congrArg (Sym2.map e.symm) hed_eq
    simpa [Sym2.map_map] using this
  have hadj_del := (hx.adj_iff (e.symm w)).mp hadj_x
  rw [deleteEdges_adj] at hadj_del
  exact hadj_del.2 (hed_x ▸ hed)

end Helpers

/-! ### 2. Case 1 (`6 ≤ k`) and Case 2 (`k = 5`) for the Canonical Case -/

section CanonicalCases

private lemma structure_block_const {k m q : ℕ}
    {φ : ZMod (orderN k m q) → Fin (k - 1)} {tEven tOdd : ℤ}
    (htEven : Even tEven) (htOdd : Odd tOdd)
    (hstruct : ∀ i : ℤ, expectedColor k m q φ i ≠ expectedColor k m q φ (i - 2) ↔
      ∃ a : ℤ, i = tEven + 2 * (m : ℤ) * a ∨ i = tOdd + 2 * (m : ℤ) * a)
    {s : ℤ} (hs : (2 * (m : ℤ)) ∣ (s - if Even s then tEven else tOdd))
    (f : ℕ) (hf : f < m) :
    expectedColor k m q φ (s + 2 * (f : ℤ)) = expectedColor k m q φ s := by
  induction f with
  | zero => simp
  | succ f ih =>
    have hstep : expectedColor k m q φ (s + 2 * ((f + 1 : ℕ) : ℤ)) =
        expectedColor k m q φ (s + 2 * ((f + 1 : ℕ) : ℤ) - 2) := by
      by_contra hne
      obtain ⟨a, ha⟩ := (hstruct _).mp hne
      obtain ⟨b, hb⟩ := hs
      rcases Int.even_or_odd s with hse | hso
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hse h)] at hb
        rcases ha with ha | ha
        · have hm_pos : (0 : ℤ) < m := by omega
          have hf_pos : (0 : ℤ) < ((f + 1 : ℕ) : ℤ) := by positivity
          have : 2 * ((f + 1 : ℕ) : ℤ) = 2 * (m : ℤ) * (a - b) := by linarith
          have : 1 ≤ a - b := by nlinarith
          have : 2 * (m : ℤ) ≤ 2 * (m : ℤ) * (a - b) := by nlinarith
          omega
        · have hpar := congrArg (· % 2) ha
          rw [show 2 * ((f + 1 : ℕ) : ℤ) = 2 * ((f : ℤ) + 1) by push_cast; ring,
            Int.add_mul_emod_self_left, show 2 * (m : ℤ) * a = 2 * ((m : ℤ) * a) by ring,
            Int.add_mul_emod_self_left, Int.even_iff.mp hse, Int.odd_iff.mp htOdd] at hpar
          omega
      · have hsne : ¬ Even s := Int.not_even_iff_odd.mpr hso
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsne)] at hb
        rcases ha with ha | ha
        · have hpar := congrArg (· % 2) ha
          rw [show 2 * ((f + 1 : ℕ) : ℤ) = 2 * ((f : ℤ) + 1) by push_cast; ring,
            Int.add_mul_emod_self_left, show 2 * (m : ℤ) * a = 2 * ((m : ℤ) * a) by ring,
            Int.add_mul_emod_self_left, Int.odd_iff.mp hso, Int.even_iff.mp htEven] at hpar
          omega
        · have hm_pos : (0 : ℤ) < m := by omega
          have hf_pos : (0 : ℤ) < ((f + 1 : ℕ) : ℤ) := by positivity
          have : 2 * ((f + 1 : ℕ) : ℤ) = 2 * (m : ℤ) * (a - b) := by linarith
          have : 1 ≤ a - b := by nlinarith
          have : 2 * (m : ℤ) ≤ 2 * (m : ℤ) * (a - b) := by nlinarith
          omega
    rw [show s + 2 * ((f + 1 : ℕ) : ℤ) - 2 = s + 2 * (f : ℤ) by push_cast; ring] at hstep
    exact hstep.trans (ih (by omega))

private lemma canonical_contra_ge_six {k m q r : ℕ} (hk : 6 ≤ k) (hm : 18 * r + 2 < m)
    (hq : 24 * r + 12 ≤ q) (hq_div : 4 ∣ q)
    {R : Finset (Sym2 (ZMod (orderN k m q)))} (hR : R.card ≤ r)
    {G' : SimpleGraph (ZMod (orderN k m q))}
    (hG' : G' = (critCirculant k m q).deleteEdges (R : Set (Sym2 (ZMod (orderN k m q)))))
    (φ : G'.Coloring (Fin (k - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    {i : ℤ} (hi_lo : 3 * (periodLen k m : ℤ) ≤ i)
    (hi_hi : i + 1 ≤ ((orderN k m q - 1) / 4 : ℕ))
    (hic : φ (i : ZMod (orderN k m q)) = expectedColor k m q φ i)
    (hi1c : φ ((i + 1 : ℤ) : ZMod (orderN k m q)) = expectedColor k m q φ i) :
    False := by
  have hq_even : Even q := by obtain ⟨t, rfl⟩ := hq_div; exact ⟨2 * t, by ring⟩
  have h4m : 4 * m ≤ periodLen k m := four_mul_le_periodLen (by omega)
  have hN_le := orderN_quarter_add_periodLen_le_half (k := k) (m := m) (by omega) hq_div
  obtain ⟨tEven, tOdd, htEven, htOdd, hstruct⟩ :=
    structureClaim hk (by omega) (by omega) hq_even φ hunaffected
  let tSame : ℤ := if Even i then tEven else tOdd
  let tOther : ℤ := if Even i then tOdd else tEven
  let t₀ : ℤ := i - (i - tSame) % (2 * (m : ℤ))
  have hmod_nn : 0 ≤ (i - tSame) % (2 * (m : ℤ)) := Int.emod_nonneg _ (by omega)
  have hmod_lt : (i - tSame) % (2 * (m : ℤ)) < 2 * (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have htSame_par : tSame % 2 = i % 2 := by
    have hev := Int.even_iff.mp htEven
    have hodd := Int.odd_iff.mp htOdd
    dsimp [tSame]
    split_ifs with h
    · rw [Int.even_iff.mp h, hev]
    · rw [Int.odd_iff.mp (Int.not_even_iff_odd.mp h), hodd]
  have hpar_i_tSame : (i - tSame) % 2 = 0 := by omega
  have hmod_even : ((i - tSame) % (2 * (m : ℤ))) % 2 = 0 := by
    rw [Int.emod_emod_of_dvd (i - tSame) ⟨(m : ℤ), by ring⟩, hpar_i_tSame]
  have ht₀_lo : i - 2 * (m : ℤ) + 2 ≤ t₀ := by dsimp [t₀]; omega
  have ht₀_hi : t₀ ≤ i := by dsimp [t₀]; omega
  have ht₀_par : t₀ % 2 = i % 2 := by dsimp [t₀]; omega
  have ht₀_dvd : (2 * (m : ℤ)) ∣ (t₀ - if Even t₀ then tEven else tOdd) := by
    have hdiv := Int.mul_ediv_add_emod (i - tSame) (2 * (m : ℤ))
    have ht₀_sub : t₀ - tSame = 2 * (m : ℤ) * ((i - tSame) / (2 * (m : ℤ))) := by
      dsimp [t₀]; linarith
    have hev_iff : Even t₀ ↔ Even i := by rw [Int.even_iff, Int.even_iff, ht₀_par]
    rcases Int.even_or_odd i with he | ho
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hev_iff.mpr he) h)]
      dsimp [tSame] at ht₀_sub
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h)] at ht₀_sub
      exact ⟨(i - tEven) / (2 * (m : ℤ)), ht₀_sub⟩
    · have hne : ¬ Even t₀ := fun h ↦ absurd (hev_iff.mp h) (Int.not_even_iff_odd.mpr ho)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      dsimp [tSame] at ht₀_sub
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Int.not_even_iff_odd.mpr ho))] at ht₀_sub
      exact ⟨(i - tOdd) / (2 * (m : ℤ)), ht₀_sub⟩
  let c : Fin (k - 1) := expectedColor k m q φ i
  have hexp_t₀ : expectedColor k m q φ t₀ = c := by
    let fi : ℕ := ((i - t₀) / 2).toNat
    have hfi_lt : fi < m := by omega
    have hi_eq : i = t₀ + 2 * (fi : ℤ) := by omega
    exact (hi_eq ▸ structure_block_const htEven htOdd hstruct ht₀_dvd fi hfi_lt).symm
  have hexp_even : ∀ j : ℤ, t₀ ≤ j → j < t₀ + 2 * (m : ℤ) → j % 2 = t₀ % 2 →
      expectedColor k m q φ j = c := by
    intro j hj1 hj2 hjpar
    let fj : ℕ := ((j - t₀) / 2).toNat
    have hfj_lt : fj < m := by omega
    have hj_eq : j = t₀ + 2 * (fj : ℤ) := by omega
    rw [hj_eq, structure_block_const htEven htOdd hstruct ht₀_dvd fj hfj_lt, hexp_t₀]
  let t₁ : ℤ := t₀ + (tOther - t₀) % (2 * (m : ℤ))
  have h1_nn : 0 ≤ (tOther - t₀) % (2 * (m : ℤ)) := Int.emod_nonneg _ (by omega)
  have h1_lt : (tOther - t₀) % (2 * (m : ℤ)) < 2 * (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have htOther_par : tOther % 2 ≠ t₀ % 2 := by
    have hev := Int.even_iff.mp htEven
    have hodd := Int.odd_iff.mp htOdd
    dsimp [tOther]
    split_ifs with h
    · rw [hodd, ht₀_par, Int.even_iff.mp h]; decide
    · rw [hev, ht₀_par, Int.odd_iff.mp (Int.not_even_iff_odd.mp h)]; decide
  have h1_mod2 : ((tOther - t₀) % (2 * (m : ℤ))) % 2 = (tOther - t₀) % 2 :=
    Int.emod_emod_of_dvd (tOther - t₀) ⟨(m : ℤ), by ring⟩
  have ht₁_par : t₁ % 2 ≠ t₀ % 2 := by
    have ht1_m : t₁ % 2 = (t₀ % 2 + ((tOther - t₀) % (2 * (m : ℤ))) % 2) % 2 := Int.add_emod _ _ _
    rw [h1_mod2] at ht1_m
    omega
  have ht₁_lo : t₀ + 1 ≤ t₁ := by
    have hne0 : (tOther - t₀) % (2 * (m : ℤ)) ≠ 0 := fun hz ↦ by
      have : t₁ % 2 = t₀ % 2 := by dsimp [t₁]; rw [hz, add_zero]
      exact ht₁_par this
    change t₀ + 1 ≤ t₀ + (tOther - t₀) % (2 * (m : ℤ))
    omega
  have ht₁_hi : t₁ < t₀ + 2 * (m : ℤ) := by
    change t₀ + (tOther - t₀) % (2 * (m : ℤ)) < t₀ + 2 * (m : ℤ)
    omega
  have ht₁_dvd : (2 * (m : ℤ)) ∣ (t₁ - if Even t₁ then tEven else tOdd) := by
    have hdiv := Int.mul_ediv_add_emod (tOther - t₀) (2 * (m : ℤ))
    have ht₁_sub : t₁ - tOther = -(2 * (m : ℤ)) * ((tOther - t₀) / (2 * (m : ℤ))) := by
      dsimp [t₁]; linarith
    rcases Int.even_or_odd i with he | ho
    · have ht₁_odd : Odd t₁ := Int.odd_iff.mpr (by
        have : t₀ % 2 = 0 := ht₀_par.trans (Int.even_iff.mp he)
        omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Int.not_even_iff_odd.mpr ht₁_odd))]
      rw [show tOther = tOdd from ite_eq_left_iff.mpr (fun h ↦ absurd he h)] at ht₁_sub
      exact ⟨-((tOdd - t₀) / (2 * (m : ℤ))), by linarith⟩
    · have ht₁_ev : Even t₁ := Int.even_iff.mpr (by
        have : t₀ % 2 = 1 := ht₀_par.trans (Int.odd_iff.mp ho)
        omega)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht₁_ev h)]
      rw [show tOther = tEven from
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Int.not_even_iff_odd.mpr ho))] at ht₁_sub
      exact ⟨-((tEven - t₀) / (2 * (m : ℤ))), by linarith⟩
  have ht₁_sub_dvd :
      (2 * (m : ℤ)) ∣ ((t₁ - 2 * (m : ℤ)) - if Even (t₁ - 2 * (m : ℤ)) then tEven else tOdd) := by
    have hev : Even (t₁ - 2 * (m : ℤ)) ↔ Even t₁ := by simp [Int.even_sub]
    obtain ⟨b, hb⟩ := ht₁_dvd
    by_cases ht1_ev : Even t₁
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht1_ev h)] at hb
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hev.mpr ht1_ev) h)]
      exact ⟨b - 1, by linarith⟩
    · have hne2 : ¬ Even (t₁ - 2 * (m : ℤ)) := fun h ↦ ht1_ev (hev.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht1_ev)] at hb
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]
      exact ⟨b - 1, by linarith⟩
  have hSbar_lo : 1 ≤ t₀ := by omega
  have hSbar_hi : t₀ + 2 * (m : ℤ) - 1 ≤ (orderN k m q : ℤ) / 2 := by omega
  have htwoC : ∀ j : ℤ, t₀ + 1 ≤ j → j < t₀ + 2 * (m : ℤ) →
      φ (j : ZMod (orderN k m q)) = expectedColor k m q φ j ∨
        φ (j : ZMod (orderN k m q)) = expectedColor k m q φ (j - 1) := fun j hj1 hj2 ↦
    twoColorsClaim (by omega) (by omega) (by omega) hq_even φ hunaffected (by omega) (by omega)
  let T₁ := Finset.Ico (t₀ + 1) t₁
  let T₂ := Finset.Ico t₁ (t₀ + 2 * (m : ℤ))
  have ht₁_sub_le : t₁ - 2 * (m : ℤ) ≤ t₀ := by linarith
  have hT₁_col : ∀ j ∈ T₁,
      φ (j : ZMod (orderN k m q)) = c ∨
        φ (j : ZMod (orderN k m q)) = expectedColor k m q φ (t₁ - 2 * (m : ℤ)) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hexp_odd1 : ∀ x : ℤ, t₁ - 2 * (m : ℤ) ≤ x → x < t₁ → x % 2 = t₁ % 2 →
        expectedColor k m q φ x = expectedColor k m q φ (t₁ - 2 * (m : ℤ)) := by
      intro x hx1 hx2 hxpar
      let fx : ℕ := ((x - (t₁ - 2 * (m : ℤ))) / 2).toNat
      have hfx_lt : fx < m := by omega
      have hx_eq : x = (t₁ - 2 * (m : ℤ)) + 2 * (fx : ℤ) := by omega
      rw [hx_eq, structure_block_const htEven htOdd hstruct ht₁_sub_dvd fx hfx_lt]
    rcases htwoC j hj.1 (by linarith) with h | h
    · rw [h]
      by_cases hpar : j % 2 = t₀ % 2
      · left; exact hexp_even j (by linarith) (by linarith) hpar
      · right; exact hexp_odd1 j (by linarith) hj.2 (by omega)
    · rw [h]
      by_cases hpar : (j - 1) % 2 = t₀ % 2
      · left; exact hexp_even (j - 1) (by linarith) (by linarith) hpar
      · right; exact hexp_odd1 (j - 1) (by linarith) (by linarith) (by omega)
  have hT₂_col : ∀ j ∈ T₂,
      φ (j : ZMod (orderN k m q)) = c ∨
        φ (j : ZMod (orderN k m q)) = expectedColor k m q φ t₁ := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hexp_odd2 : ∀ x : ℤ, t₁ ≤ x → x < t₀ + 2 * (m : ℤ) → x % 2 = t₁ % 2 →
        expectedColor k m q φ x = expectedColor k m q φ t₁ := by
      intro x hx1 hx2 hxpar
      let fx : ℕ := ((x - t₁) / 2).toNat
      have hfx_lt : fx < m := by omega
      have hx_eq : x = t₁ + 2 * (fx : ℤ) := by omega
      rw [hx_eq, structure_block_const htEven htOdd hstruct ht₁_dvd fx hfx_lt]
    rcases htwoC j (by linarith) hj.2 with h | h
    · rw [h]
      by_cases hpar : j % 2 = t₀ % 2
      · left; exact hexp_even j (by linarith) hj.2 hpar
      · right; exact hexp_odd2 j hj.1 hj.2 (by omega)
    · rw [h]
      by_cases hpar : (j - 1) % 2 = t₀ % 2
      · left; exact hexp_even (j - 1) (by linarith) (by linarith) hpar
      · have hj_ne : j ≠ t₁ := fun heq ↦ by subst heq; omega
        right; exact hexp_odd2 (j - 1) (by omega) (by linarith) (by omega)
  have hT_ex : ∃ a : ℤ, ∃ c' : Fin (k - 1),
      t₀ + 1 ≤ a ∧ a + (m : ℤ) ≤ t₀ + 2 * (m : ℤ) ∧
      ∀ j ∈ Finset.Ico a (a + (m : ℤ)),
        φ (j : ZMod (orderN k m q)) = c ∨ φ (j : ZMod (orderN k m q)) = c' := by
    by_cases hlen : (m : ℤ) ≤ t₁ - (t₀ + 1)
    · refine ⟨t₀ + 1, expectedColor k m q φ (t₁ - 2 * (m : ℤ)), le_rfl, by linarith,
        fun j hj ↦ ?_⟩
      exact hT₁_col j (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hj).1, by linarith [(Finset.mem_Ico.mp hj).2]⟩)
    · refine ⟨t₁, expectedColor k m q φ t₁, ht₁_lo, by linarith, fun j hj ↦ ?_⟩
      exact hT₂_col j (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hj).1, by linarith [(Finset.mem_Ico.mp hj).2]⟩)
  obtain ⟨a, c', ha_lo, ha_hi, ha_col⟩ := hT_ex
  let Sbar := Finset.Ico t₀ (t₀ + 2 * (m : ℤ))
  have hc_le : (Sbar.filter (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c)).card ≤ 2 * r :=
    card_filter_le_two_mul_of_adj (by omega) (by omega) (by omega) hq_even hR hG' φ hSbar_lo
      hSbar_hi ht₀_hi (by linarith) c (hic.trans rfl) (hi1c.trans rfl)
  let T' := Finset.Ico a (a + (m : ℤ))
  have hT'_sub : T' ⊆ Sbar := Finset.Ico_subset_Ico (by linarith) ha_hi
  have hT'_c_le : (T'.filter (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c)).card ≤ 2 * r :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hT'_sub)).trans hc_le
  have hT'_part : T'.card ≤
      (T'.filter (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c)).card +
      (T'.filter (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c')).card := by
    calc T'.card
        ≤ (T'.filter (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c) ∪
            T'.filter (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c')).card := by
          refine Finset.card_le_card fun j hj ↦ ?_
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases ha_col j hj with h | h
          · exact Or.inl ⟨hj, h⟩
          · exact Or.inr ⟨hj, h⟩
      _ ≤ _ := Finset.card_union_le _ _
  have hT'_card : T'.card = m := by simp [T', Int.card_Ico]
  let S_c' := T'.filter (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c')
  have hSc'_ge : m - 2 * r ≤ S_c'.card := by dsimp only [S_c']; omega
  have hSc'_sub_Sbar : S_c'.card ≤
      (Sbar.filter (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c')).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hT'_sub)
  have hSc'_gt : 2 * r < (Sbar.filter (fun j : ℤ ↦ φ (j : ZMod (orderN k m q)) = c')).card := by
    omega
  have hne_c' : S_c'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hne_c'
  have hsame_par : ∀ j ∈ S_c', j % 2 = x₀ % 2 := fun j hj ↦
    twoMClaim (by omega) (by omega) (by omega) hq_even hR hG' φ hSbar_lo hSbar_hi c' hSc'_gt
      j (hT'_sub (Finset.filter_subset _ _ hj)) x₀ (hT'_sub (Finset.filter_subset _ _ hx₀))
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hx₀).2
  have hSc'_sub_par : S_c' ⊆ T'.filter (fun j : ℤ ↦ j % 2 = x₀ % 2) := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.filter_subset _ _ hj, hsame_par j hj⟩
  have hpar_le := two_mul_card_filter_parity_le a m (x₀ % 2)
  have : 2 * S_c'.card ≤ m + 1 :=
    (Nat.mul_le_mul_left 2 (Finset.card_le_card hSc'_sub_par)).trans hpar_le
  omega

private lemma expectedColor_ne_of_parity_ne_five {m q : ℕ} (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN 5 m q))}
    (φ : G'.Coloring (Fin (5 - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen 5 m →
      IsUnaffected (critCirculant 5 m q) G' (j : ZMod (orderN 5 m q)))
    {x y : ℤ} (hpar : x % 2 ≠ y % 2) :
    expectedColor 5 m q φ x ≠ expectedColor 5 m q φ y := by
  have hn : periodLen 5 m = 4 * m := periodLen_of_odd (by decide)
  let d : ℤ := (x - y) % (4 * (m : ℤ))
  have hd_nn : 0 ≤ d := Int.emod_nonneg _ (by omega)
  have hd_lt : d < 4 * (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hd_mod2 : d % 2 = (x - y) % 2 :=
    Int.emod_emod_of_dvd (x - y) ⟨2 * (m : ℤ), by ring⟩
  have hd_odd : d % 2 = 1 := by omega
  by_cases hd2m : d < 2 * (m : ℤ)
  · have hd_mem : d.toNat ∈ distSet 5 m q :=
      mem_distSet_iff.mpr (Or.inl (mem_distSet1_iff.mpr ⟨Nat.odd_iff.mpr (by omega), by omega⟩))
    refine expectedColor_ne_of_dist (by omega) hm hq hq_even φ hunaffected hd_mem (Or.inl ?_)
    rw [hn, show ((d.toNat : ℕ) : ℤ) = d by omega]
    exact (Int.mod_modEq (x - y) (4 * m : ℕ)).symm
  · let d' : ℤ := 4 * (m : ℤ) - d
    have hd'_mem : d'.toNat ∈ distSet 5 m q :=
      mem_distSet_iff.mpr (Or.inl (mem_distSet1_iff.mpr ⟨Nat.odd_iff.mpr (by omega), by omega⟩))
    refine expectedColor_ne_of_dist (by omega) hm hq hq_even φ hunaffected hd'_mem (Or.inr ?_)
    rw [hn, show -((d'.toNat : ℕ) : ℤ) = d - 4 * (m : ℤ) by dsimp [d']; omega]
    exact ((Int.mod_modEq (x - y) (4 * m : ℕ)).symm).trans
      (Int.modEq_iff_dvd.mpr ⟨-1, by dsimp [d]; ring⟩)

private lemma expectedColor_parity_two_colors_five {m q : ℕ} (hm : 1 ≤ m) (hq : 6 ≤ q)
    (hq_even : Even q) {G' : SimpleGraph (ZMod (orderN 5 m q))}
    (φ : G'.Coloring (Fin (5 - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen 5 m →
      IsUnaffected (critCirculant 5 m q) G' (j : ZMod (orderN 5 m q)))
    {p : ℤ} {c₁ : Fin (5 - 1)} (hc₁ : ∃ z : ℤ, z % 2 = p % 2 ∧ expectedColor 5 m q φ z = c₁) :
    ∃ c₂ : Fin (5 - 1), c₂ ≠ c₁ ∧
      (∀ x : ℤ, x % 2 = p % 2 → expectedColor 5 m q φ x = c₁ ∨ expectedColor 5 m q φ x = c₂) ∧
      (∀ x : ℤ, expectedColor 5 m q φ x = c₂ → x % 2 = p % 2) := by
  classical
  have hn : periodLen 5 m = 4 * m := periodLen_of_odd (by decide)
  let I : Finset ℤ := Finset.Ico (0 : ℤ) (4 * (m : ℤ))
  let I_p : Finset ℤ := I.filter (fun z : ℤ ↦ z % 2 = p % 2)
  let C_p : Finset (Fin (5 - 1)) :=
    Finset.univ.filter (fun d : Fin (5 - 1) ↦ ∃ z ∈ I, z % 2 = p % 2 ∧ expectedColor 5 m q φ z = d)
  have hcount : ∀ d : Fin (5 - 1), (I.filter (fun z ↦ expectedColor 5 m q φ z = d)).card = m := by
    intro d
    have hcnt := expectedColor_count_Ico (k := 5) (m := m) (q := q) (by omega) hm hq hq_even
      φ hunaffected 0 d
    rw [zero_add, hn] at hcnt
    simpa [I] using hcnt
  have hpart : I_p = C_p.biUnion (fun d ↦ I.filter (fun z ↦ expectedColor 5 m q φ z = d)) := by
    ext z
    simp only [I_p, C_p, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzI, hzpar⟩
      exact ⟨expectedColor 5 m q φ z, ⟨z, hzI, hzpar, rfl⟩, hzI, rfl⟩
    · rintro ⟨d, ⟨w, _, hwpar, hwd⟩, hzI, hzd⟩
      refine ⟨hzI, ?_⟩
      by_contra hne
      exact expectedColor_ne_of_parity_ne_five hm hq hq_even φ hunaffected (by omega)
        (hzd.trans hwd.symm)
  have hdisj : (C_p : Set (Fin (5 - 1))).PairwiseDisjoint
      (fun d ↦ I.filter (fun z ↦ expectedColor 5 m q φ z = d)) := by
    intro d₁ _ d₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_filter] at hz₁ hz₂
    exact hne (hz₁.2.symm.trans hz₂.2)
  have hIp_card : I_p.card = C_p.card * m := by
    rw [hpart, Finset.card_biUnion hdisj]
    simp only [hcount, Finset.sum_const, smul_eq_mul]
  have hIp_2m : I_p.card = 2 * m := by
    have h1 : 2 * I_p.card ≤ 4 * m + 1 := by
      simpa [I_p, I, Nat.cast_mul, Nat.cast_ofNat] using
        two_mul_card_filter_parity_le 0 (4 * m) (p % 2)
    have h2 : 2 * (I.filter (fun z : ℤ ↦ z % 2 = 1 - p % 2)).card ≤ 4 * m + 1 := by
      simpa [I, Nat.cast_mul, Nat.cast_ofNat] using
        two_mul_card_filter_parity_le 0 (4 * m) (1 - p % 2)
    have hsum : I_p.card + (I.filter (fun z : ℤ ↦ z % 2 = 1 - p % 2)).card = I.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 ↦ by
        rw [Finset.mem_filter] at h1 h2; omega)]
      congr 1; ext z
      simp only [I_p, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hz ↦ by
        rcases (by omega : z % 2 = p % 2 ∨ z % 2 = 1 - p % 2) with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩⟩
    have hI_card : I.card = 4 * m := by simp [I, Int.card_Ico]; omega
    omega
  have hCp_card : C_p.card = 2 := by
    have : C_p.card * m = 2 * m := hIp_card.symm.trans hIp_2m
    exact Nat.eq_of_mul_eq_mul_right hm this
  have hc₁_mem : c₁ ∈ C_p := by
    obtain ⟨z, hzpar, hzc⟩ := hc₁
    let z' : ℤ := z % (4 * (m : ℤ))
    have hz'_nn : 0 ≤ z' := Int.emod_nonneg _ (by omega)
    have hz'_lt : z' < 4 * (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hz'_mod : z' ≡ z [ZMOD periodLen 5 m] := by
      rw [hn]; exact Int.mod_modEq z (4 * m : ℕ)
    have hz'_mod2 : z' % 2 = z % 2 := Int.emod_emod_of_dvd z ⟨2 * (m : ℤ), by ring⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z', Finset.mem_Ico.mpr ⟨hz'_nn, hz'_lt⟩,
      hz'_mod2.trans hzpar, (expectedColor_periodic_int hz'_mod).trans hzc⟩
  obtain ⟨c₂, hc₂_mem, hne_c⟩ := Finset.exists_mem_ne (by omega : 1 < C_p.card) c₁
  have hCp_eq : C_p = {c₁, c₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun d hd ↦ by
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hc₁_mem
      · rw [Finset.mem_singleton.mp hd]; exact hc₂_mem) (by
        rw [Finset.card_insert_of_notMem (by simp [hne_c.symm]),
          Finset.card_singleton, hCp_card])).symm
  refine ⟨c₂, hne_c, fun x hxpar ↦ ?_, fun x hxc₂ ↦ ?_⟩
  · let x' : ℤ := x % (4 * (m : ℤ))
    have hx'_nn : 0 ≤ x' := Int.emod_nonneg _ (by omega)
    have hx'_lt : x' < 4 * (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hx'_mod : x' ≡ x [ZMOD periodLen 5 m] := by
      rw [hn]; exact Int.mod_modEq x (4 * m : ℕ)
    have hx'_mod2 : x' % 2 = x % 2 := Int.emod_emod_of_dvd x ⟨2 * (m : ℤ), by ring⟩
    have hmem : expectedColor 5 m q φ x ∈ C_p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', Finset.mem_Ico.mpr ⟨hx'_nn, hx'_lt⟩,
        hx'_mod2.trans hxpar, expectedColor_periodic_int hx'_mod⟩
    rw [hCp_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  · obtain ⟨z, _, hzpar, hzc₂⟩ := (Finset.mem_filter.mp hc₂_mem).2
    by_contra hne
    exact expectedColor_ne_of_parity_ne_five hm hq hq_even φ hunaffected (by omega)
      (hxc₂.trans hzc₂.symm)

private lemma canonical_contra_five {m q r : ℕ} (hm : 18 * r + 2 < m)
    (hq : 24 * r + 12 ≤ q) (hq_div : 4 ∣ q)
    {R : Finset (Sym2 (ZMod (orderN 5 m q)))} (hR : R.card ≤ r)
    {G' : SimpleGraph (ZMod (orderN 5 m q))}
    (hG' : G' = (critCirculant 5 m q).deleteEdges (R : Set (Sym2 (ZMod (orderN 5 m q)))))
    (φ : G'.Coloring (Fin (5 - 1)))
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen 5 m →
      IsUnaffected (critCirculant 5 m q) G' (j : ZMod (orderN 5 m q)))
    {i : ℤ} (hi_lo : 3 * (periodLen 5 m : ℤ) ≤ i)
    (hi_hi : i + 1 ≤ ((orderN 5 m q - 1) / 4 : ℕ))
    (hmin : ∀ j : ℤ, 1 ≤ j → j ≤ i →
      φ (j : ZMod (orderN 5 m q)) = expectedColor 5 m q φ j)
    (hi1_ne : φ ((i + 1 : ℤ) : ZMod (orderN 5 m q)) ≠ expectedColor 5 m q φ (i + 1))
    (hi1c : φ ((i + 1 : ℤ) : ZMod (orderN 5 m q)) = expectedColor 5 m q φ i) :
    False := by
  have hq_even : Even q := by obtain ⟨t, rfl⟩ := hq_div; exact ⟨2 * t, by ring⟩
  have hn : periodLen 5 m = 4 * m := periodLen_of_odd (by decide)
  have hN_le := orderN_quarter_add_periodLen_le_half (k := 5) (m := m) (by omega) hq_div
  let c : Fin (5 - 1) := expectedColor 5 m q φ i
  let c₁ : Fin (5 - 1) := expectedColor 5 m q φ (i - 1)
  have hic : φ (i : ZMod (orderN 5 m q)) = c := hmin i (by omega) le_rfl
  have hi1_col : φ ((i + 1 : ℤ) : ZMod (orderN 5 m q)) = c := hi1c
  have hc_ne_c₁ : c ≠ c₁ :=
    expectedColor_ne_of_parity_ne_five (by omega) (by omega) hq_even φ hunaffected (by omega)
  obtain ⟨c₂, hc₂_ne_c₁, hc₂_odd, hc₂_par⟩ :=
    expectedColor_parity_two_colors_five (by omega) (by omega) hq_even φ hunaffected (p := i - 1)
      ⟨i - 1, rfl, rfl⟩
  have hc₂_ne_c : c₂ ≠ c := fun heq ↦ by
    have := hc₂_par i (heq.symm.trans rfl)
    omega
  let S_L := Finset.Ico (i - 2 * (m : ℤ) + 2) ((i - 2 * (m : ℤ) + 2) + 2 * (m : ℤ))
  let S_R := Finset.Ico (i - 1) ((i - 1) + 2 * (m : ℤ))
  have hSL_lo : 1 ≤ i - 2 * (m : ℤ) + 2 := by omega
  have hSL_hi : (i - 2 * (m : ℤ) + 2) + 2 * (m : ℤ) - 1 ≤ (orderN 5 m q : ℤ) / 2 := by omega
  have hSR_lo : 1 ≤ i - 1 := by omega
  have hSR_hi : (i - 1) + 2 * (m : ℤ) - 1 ≤ (orderN 5 m q : ℤ) / 2 := by omega
  have hSL_c_le : (S_L.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c)).card ≤ 2 * r :=
    card_filter_le_two_mul_of_adj (by decide) (by omega) (by omega) hq_even hR hG' φ hSL_lo
      hSL_hi (by omega) (by omega) c hic hi1_col
  have hr1 : 1 ≤ r := by
    have hsub2 : ({i, i + 1} : Finset ℤ) ⊆
        S_L.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨⟨by omega, by omega⟩, hic⟩
      · rw [Finset.mem_singleton.mp hj]
        exact ⟨⟨by omega, by omega⟩, hi1_col⟩
    have hcard2 : 2 ≤ (S_L.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c)).card := by
      simpa [Finset.card_pair (by omega : i ≠ i + 1)] using Finset.card_le_card hsub2
    omega
  have hSR_c_le : (S_R.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c)).card ≤ 2 * r :=
    card_filter_le_two_mul_of_adj (by decide) (by omega) (by omega) hq_even hR hG' φ hSR_lo
      hSR_hi (by omega) (by omega) c hic hi1_col
  have hSL_exp_le :
      (S_L.filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c)).card ≤ 2 * r - 1 := by
    have hsub : S_L.filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c) ⊆
        (S_L.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c)).erase (i + 1) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      have hj_ne : j ≠ i + 1 := fun h ↦ hi1_ne (hi1_col.trans (h ▸ hj.2).symm)
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨hj_ne, hj.1, ?_⟩
      rw [hmin j (by omega) (by omega), hj.2]
    have hi1_mem : i + 1 ∈ S_L.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hi1_col⟩
    have hcard_er := Finset.card_erase_of_mem hi1_mem
    have := Finset.card_le_card hsub
    omega
  let I_big := Finset.Ico (i - 2 * (m : ℤ) + 2) (i - 2 * (m : ℤ) + 2 + periodLen 5 m)
  have hI_big_cnt : (I_big.filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c)).card = m := by
    have h := expectedColor_count_Ico (k := 5) (m := m) (q := q) (by omega) (by omega) (by omega)
      hq_even φ hunaffected (i - 2 * (m : ℤ) + 2) c
    rw [hn, Nat.mul_div_right _ (by decide)] at h
    exact h
  have hU_ge : m - 3 ≤ ((S_L ∪ S_R).filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c)).card := by
    have hsub : I_big.filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c) ⊆
        (S_L ∪ S_R).filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c) ∪
          {i + 2 * (m : ℤ) - 1, i + 2 * (m : ℤ), i + 2 * (m : ℤ) + 1} := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
      rw [hn] at hj
      by_cases hlt : j < i + 2 * (m : ℤ) - 1
      · left
        refine ⟨?_, hj.2⟩
        by_cases h1 : j < i + 2
        · exact Or.inl ⟨hj.1.1, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · right
        have h3 : j = i + 2 * (m : ℤ) - 1 ∨ j = i + 2 * (m : ℤ) ∨ j = i + 2 * (m : ℤ) + 1 := by
          omega
        rcases h3 with rfl | rfl | rfl <;> simp
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : ({i + 2 * (m : ℤ) - 1, i + 2 * (m : ℤ), i + 2 * (m : ℤ) + 1} : Finset ℤ).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by exact Nat.succ_le_succ Finset.card_le_two)
    omega
  let S_c := S_R.filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c)
  have hSc_ge : (m : ℤ) - 2 * r - 1 ≤ (S_c.card : ℤ) := by
    have hsub_u : (S_L ∪ S_R).filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c) ⊆
        S_L.filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c) ∪ (S_c.erase i) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_union] at hj
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
      by_cases hjL : j ∈ S_L
      · exact Or.inl ⟨hjL, hj.2⟩
      · have hjR : j ∈ S_R := hj.1.resolve_left hjL
        have hj_ne : j ≠ i := fun h ↦ hjL (h ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        exact Or.inr ⟨hj_ne, hjR, hj.2⟩
    have hi_mem_Sc : i ∈ S_c := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
    have hcard_er := Finset.card_erase_of_mem hi_mem_Sc
    have h1 := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    omega
  have hSc_c_le : (S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c)).card ≤ 2 * r - 1 := by
    have hsub : S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c) ⊆
        (S_R.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c)).erase (i + 1) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_filter] at hj
      have hj_ne : j ≠ i + 1 := fun h ↦ hi1_ne (hi1_col.trans (h ▸ hj.1.2).symm)
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨hj_ne, hj.1.1, hj.2⟩
    have hi1_mem : i + 1 ∈ S_R.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hi1_col⟩
    have hcard_er := Finset.card_erase_of_mem hi1_mem
    have := Finset.card_le_card hsub
    omega
  have hSc_c1_le :
      (S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₁)).card ≤ 2 * r - 1 := by
    by_contra hgt
    let B := insert (i - 1) (S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₁))
    have him1_nmem : i - 1 ∉ S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₁) := by
      intro hmem
      rw [Finset.mem_filter, Finset.mem_filter] at hmem
      exact hc_ne_c₁ hmem.1.2.symm
    have hB_sub : B ⊆ S_R.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₁) := by
      intro j hj
      rw [Finset.mem_filter]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hmin (i - 1) (by omega) (by omega)⟩
      · rw [Finset.mem_filter, Finset.mem_filter] at hj
        exact ⟨hj.1.1, hj.2⟩
    have hB_gt : 2 * r < (S_R.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₁)).card := by
      have := Finset.card_le_card hB_sub
      rw [Finset.card_insert_of_notMem him1_nmem] at this
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega :
      0 < (S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₁)).card)
    have hj₀_filt := Finset.mem_filter.mp hj₀
    have hj₀_Sc := Finset.mem_filter.mp hj₀_filt.1
    have hj₀_R : j₀ ∈ S_R := hj₀_Sc.1
    have him1_R : i - 1 ∈ S_R := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hpar_eq := twoMClaim (k := 5) (m := m) (q := q) (r := r)
      (by decide) (by omega) (by omega) hq_even hR hG' φ hSR_lo hSR_hi c₁ hB_gt
      (i - 1) him1_R j₀ hj₀_R (hmin (i - 1) (by omega) (by omega)) hj₀_filt.2
    exact expectedColor_ne_of_parity_ne_five (by omega) (by omega) hq_even φ hunaffected
      (by omega) hj₀_Sc.2
  have htwoC : ∀ j ∈ S_R,
      φ (j : ZMod (orderN 5 m q)) = expectedColor 5 m q φ j ∨
        φ (j : ZMod (orderN 5 m q)) = expectedColor 5 m q φ (j - 1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact twoColorsClaim (by omega) (by omega) (by omega) hq_even φ hunaffected
      (by omega) (by omega)
  have hSc_c2_ge : (m : ℤ) - 6 * r + 1 ≤
      ((S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₂)).card : ℤ) := by
    have hsub : S_c ⊆ S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c) ∪
        S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₁) ∪
        S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₂) := by
      intro j hj
      have hj_par : (j - 1) % 2 = (i - 1) % 2 := by
        have : ¬ (j % 2 ≠ i % 2) := fun hne ↦
          expectedColor_ne_of_parity_ne_five (by omega) (by omega) hq_even φ hunaffected hne
            (Finset.mem_filter.mp hj).2
        omega
      rcases htwoC j (Finset.filter_subset _ _ hj) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hj, h.trans (Finset.mem_filter.mp hj).2⟩))
      · rcases hc₂_odd (j - 1) hj_par with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hj, h.trans h1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h.trans h2⟩)
    have hcard_le := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    omega
  have hSR_exp_c2 : (m : ℤ) - 6 * r + 1 ≤
      ((S_R.filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c₂)).card : ℤ) := by
    let T₂ := (S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₂)).image (· - 1)
    have hT₂_sub : T₂ ⊆ S_R.filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c₂) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hj
      have hj_ne : j ≠ i - 1 := fun h ↦ hc_ne_c₁ (hj.1.2.symm.trans (h ▸ rfl))
      have hexp : expectedColor 5 m q φ (j - 1) = c₂ := by
        rcases htwoC j (Finset.mem_Ico.mpr hj.1.1) with h | h
        · exfalso; exact hc₂_ne_c (hj.2.symm.trans (h.trans hj.1.2))
        · exact h.symm.trans hj.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hexp⟩
    have hT₂_card : T₂.card = (S_c.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₂)).card :=
      Finset.card_image_of_injective _ (fun x y h ↦ by omega)
    have := Finset.card_le_card hT₂_sub
    omega
  let S₁ := S_R.filter (fun j : ℤ ↦
    expectedColor 5 m q φ j = c ∨ expectedColor 5 m q φ (j - 1) = c)
  let S₂ := S_R.filter (fun j : ℤ ↦
    expectedColor 5 m q φ j = c₂ ∨ expectedColor 5 m q φ (j - 1) = c₂)
  have hS₁_ge : 2 * ((m : ℤ) - 2 * r - 1) - 1 ≤ (S₁.card : ℤ) := by
    let Sh₁ := (S_c.erase (i + 2 * (m : ℤ) - 2)).image (· + 1)
    have hdisj : Disjoint S_c Sh₁ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2
      obtain ⟨y, hy, rfl⟩ := hx2
      have hx_c := (Finset.mem_filter.mp hx1).2
      have hy_c := (Finset.mem_filter.mp (Finset.erase_subset _ _ hy)).2
      exact expectedColor_ne_of_parity_ne_five (by omega) (by omega) hq_even φ hunaffected
        (by omega) (hx_c.trans hy_c.symm)
    have hsub : S_c ∪ Sh₁ ⊆ S₁ := by
      intro x hx
      rw [Finset.mem_filter]
      rcases Finset.mem_union.mp hx with h | h
      · rw [Finset.mem_filter] at h
        exact ⟨h.1, Or.inl h.2⟩
      · rw [Finset.mem_image] at h
        obtain ⟨y, hy, rfl⟩ := h
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Ico] at hy
        exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Or.inr (by simpa using hy.2.2)⟩
    have hcard_sh : Sh₁.card = (S_c.erase (i + 2 * (m : ℤ) - 2)).card :=
      Finset.card_image_of_injective _ (fun x y h ↦ by omega)
    have hcard_er : S_c.card - 1 ≤ (S_c.erase (i + 2 * (m : ℤ) - 2)).card :=
      Finset.pred_card_le_card_erase
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_sh] at h1
    omega
  have hS₂_ge : 2 * ((m : ℤ) - 6 * r + 1) ≤ (S₂.card : ℤ) := by
    let S_c2 := S_R.filter (fun j : ℤ ↦ expectedColor 5 m q φ j = c₂)
    let Sh₂ := S_c2.image (· + 1)
    have hdisj : Disjoint S_c2 Sh₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx2
      obtain ⟨y, hy, rfl⟩ := hx2
      have hx_c := (Finset.mem_filter.mp hx1).2
      have hy_c := (Finset.mem_filter.mp hy).2
      exact expectedColor_ne_of_parity_ne_five (by omega) (by omega) hq_even φ hunaffected
        (by omega) (hx_c.trans hy_c.symm)
    have hsub : S_c2 ∪ Sh₂ ⊆ S₂ := by
      intro x hx
      rw [Finset.mem_filter]
      rcases Finset.mem_union.mp hx with h | h
      · rw [Finset.mem_filter] at h
        exact ⟨h.1, Or.inl h.2⟩
      · rw [Finset.mem_image] at h
        obtain ⟨y, hy, rfl⟩ := h
        rw [Finset.mem_filter, Finset.mem_Ico] at hy
        have hy_ne : y ≠ i + 2 * (m : ℤ) - 2 := fun heq ↦ by
          have := hc₂_par y hy.2
          subst heq; omega
        exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Or.inr (by simpa using hy.2)⟩
    have hcard_sh : Sh₂.card = S_c2.card := Finset.card_image_of_injective _ (fun x y h ↦ by omega)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_sh] at h1
    dsimp only [S_c2] at h1
    omega
  let S_star := S₁ ∩ S₂
  have hS_star_ge : 2 * (m : ℤ) - 16 * r - 1 ≤ (S_star.card : ℤ) := by
    have hiu := Finset.card_inter_add_card_union S₁ S₂
    have hu_sub : S₁ ∪ S₂ ⊆ S_R := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    have hSR_card : S_R.card = 2 * m := by simp [S_R, Int.card_Ico]; omega
    have hu_le : (S₁ ∪ S₂).card ≤ 2 * m := (Finset.card_le_card hu_sub).trans hSR_card.le
    dsimp only [S_star]
    omega
  have hS_star_col : ∀ j ∈ S_star,
      φ (j : ZMod (orderN 5 m q)) = c ∨ φ (j : ZMod (orderN 5 m q)) = c₂ := by
    intro j hj
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hj
    rcases htwoC j hj.1.1 with h | h
    · rcases hj.1.2 with hc_j | hc_jm
      · left; exact h.trans hc_j
      · rcases hj.2.2 with hc2_j | hc2_jm
        · right; exact h.trans hc2_j
        · exfalso; exact hc₂_ne_c (hc2_jm.symm.trans hc_jm)
    · rcases hj.1.2 with hc_j | hc_jm
      · rcases hj.2.2 with hc2_j | hc2_jm
        · exfalso; exact hc₂_ne_c (hc2_j.symm.trans hc_j)
        · right; exact h.trans hc2_jm
      · left; exact h.trans hc_jm
  let S_R_c2 := S_R.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c₂)
  have hSR_c2_ge : 2 * (m : ℤ) - 18 * r - 1 ≤ (S_R_c2.card : ℤ) := by
    have hsub : S_star ⊆ S_R.filter (fun j : ℤ ↦ φ (j : ZMod (orderN 5 m q)) = c) ∪ S_R_c2 := by
      intro j hj
      have hj_R : j ∈ S_R := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hS_star_col j hj with h | h
      · exact Or.inl ⟨hj_R, h⟩
      · exact Or.inr ⟨hj_R, h⟩
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have hSR_c2_gt : 2 * r < S_R_c2.card := by omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S_R_c2.card)
  have hsame_par : ∀ j ∈ S_R_c2, j % 2 = x₀ % 2 := fun j hj ↦
    twoMClaim (k := 5) (m := m) (q := q) (r := r)
      (by decide) (by omega) (by omega) hq_even hR hG' φ hSR_lo hSR_hi c₂ hSR_c2_gt
      j (Finset.filter_subset _ _ hj) x₀ (Finset.filter_subset _ _ hx₀)
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hx₀).2
  have hsub_par : S_R_c2 ⊆ S_R.filter (fun j : ℤ ↦ j % 2 = x₀ % 2) := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.filter_subset _ _ hj, hsame_par j hj⟩
  have hpar_le := two_mul_card_filter_parity_le (i - 1) (2 * m) (x₀ % 2)
  have hSR_eq : S_R = Finset.Ico (i - 1) (i - 1 + ((2 * m : ℕ) : ℤ)) := by
    simp only [S_R]; push_cast; rfl
  have h2_le : 2 * S_R_c2.card ≤ 2 * m + 1 := by
    rw [← hSR_eq] at hpar_le
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub_par)).trans hpar_le
  omega

/-- Canonical interval case of partial periodicity: if `[1, 3 * periodLen k m]` is unaffected in
`G' = critCirculant k m q - R` and `l' ≤ (orderN k m q - 1) / 4`, then every proper
`(k - 1)`-coloring `φ` of `G'` agrees with `expectedColor k m q φ` on `[1, l']`. -/
theorem partialPeriodicity_canonical {k m q r l' : ℕ} (hk : 5 ≤ k) (hm : 18 * r + 2 < m)
    (hq : 24 * r + 12 ≤ q) (hq_div : 4 ∣ q)
    {R : Finset (Sym2 (ZMod (orderN k m q)))} (hR : R.card ≤ r)
    {G' : SimpleGraph (ZMod (orderN k m q))}
    (hG' : G' = (critCirculant k m q).deleteEdges (R : Set (Sym2 (ZMod (orderN k m q)))))
    (hl' : l' ≤ (orderN k m q - 1) / 4)
    (hunaffected : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * periodLen k m →
      IsUnaffected (critCirculant k m q) G' (j : ZMod (orderN k m q)))
    (φ : G'.Coloring (Fin (k - 1))) :
    ∀ j : ℤ, 1 ≤ j → j ≤ (l' : ℤ) →
      φ (j : ZMod (orderN k m q)) = expectedColor k m q φ j := by
  classical
  have hq_even : Even q := by obtain ⟨t, rfl⟩ := hq_div; exact ⟨2 * t, by ring⟩
  have hn_pos : 0 < periodLen k m := periodLen_pos (by omega) (by omega)
  by_contra hbad
  push Not at hbad
  obtain ⟨j_ex, hj1, hj2, hjne⟩ := hbad
  let Bad : Finset ℕ := (Finset.Icc 1 l').filter
    (fun j : ℕ ↦ φ (j : ZMod (orderN k m q)) ≠ expectedColor k m q φ (j : ℤ))
  have hBad_ne : Bad.Nonempty := by
    refine ⟨j_ex.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    have hcast : (j_ex.toNat : ℤ) = j_ex := by omega
    rw [← Int.cast_natCast (R := ZMod (orderN k m q)), hcast]
    exact hjne
  let j₀ : ℕ := Bad.min' hBad_ne
  have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem Bad hBad_ne)
  have hj₀_Icc := Finset.mem_Icc.mp hj₀_mem.1
  have hj₀_ne : φ (j₀ : ZMod (orderN k m q)) ≠ expectedColor k m q φ (j₀ : ℤ) := hj₀_mem.2
  have hj₀_gt : 3 * periodLen k m < j₀ := by
    by_contra hle
    have hj₀_le : (j₀ : ℤ) ≤ 3 * (periodLen k m : ℤ) := by exact_mod_cast Nat.le_of_not_lt hle
    have hj₀_ge : (1 : ℤ) ≤ (j₀ : ℤ) := by exact_mod_cast hj₀_Icc.1
    exact hj₀_ne (expectedColor_eq_of_mem_Icc hk (by omega) (by omega) hq_even φ hunaffected
      hj₀_ge hj₀_le).symm
  let i : ℤ := (j₀ : ℤ) - 1
  have hi_lo : 3 * (periodLen k m : ℤ) ≤ i := by omega
  have hi_hi : i + 1 ≤ ((orderN k m q - 1) / 4 : ℕ) := by omega
  have hmin : ∀ j : ℤ, 1 ≤ j → j ≤ i →
      φ (j : ZMod (orderN k m q)) = expectedColor k m q φ j := by
    intro j hj_lo hj_hi
    by_contra hne
    have hmem : j.toNat ∈ Bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hcast : (j.toNat : ℤ) = j := by omega
      rw [← Int.cast_natCast (R := ZMod (orderN k m q)), hcast]
      exact hne
    have hle := Finset.min'_le Bad j.toNat hmem
    change j₀ ≤ j.toNat at hle
    omega
  have hi1_hi : i + 1 ≤ (orderN k m q : ℤ) / 2 := by
    have hlt : (orderN k m q - 1) / 4 < orderN k m q / 2 :=
      orderN_quarter_lt_half hk (by omega) (by omega) hq_div
    have hle_nat : j₀ ≤ orderN k m q / 2 := hj₀_Icc.2.trans (hl'.trans hlt.le)
    have hle_z : (j₀ : ℤ) ≤ ((orderN k m q / 2 : ℕ) : ℤ) := by exact_mod_cast hle_nat
    change ((j₀ : ℤ) - 1) + 1 ≤ _
    omega
  have hi1c : φ ((i + 1 : ℤ) : ZMod (orderN k m q)) = expectedColor k m q φ i := by
    have h2 := twoColorsClaim hk (by omega) (by omega) hq_even φ hunaffected (by omega) hi1_hi
    have hj₀_eq : ((i + 1 : ℤ) : ZMod (orderN k m q)) = (j₀ : ZMod (orderN k m q)) := by
      simp [i]
    rcases h2 with h | h
    · exact absurd (by simpa [i, hj₀_eq] using h) hj₀_ne
    · rwa [add_sub_cancel_right] at h
  rcases eq_or_lt_of_le hk with rfl | hk6
  · exact canonical_contra_five hm hq hq_div hR hG' φ hunaffected hi_lo hi_hi hmin
      (by simpa [i] using hj₀_ne) hi1c
  · exact canonical_contra_ge_six hk6 hm hq hq_div hR hG' φ hunaffected hi_lo hi_hi
      (hmin i (by omega) le_rfl) hi1c

end CanonicalCases

/-! ### 3. General Consecutive Reduction and Main Theorem -/

section MainTheorem

/-- Partial periodicity of proper `(k - 1)`-colorings on consecutive intervals containing an
unaffected consecutive segment: if `S ⊆ S'` are consecutive vertex sets in
`G' = critCirculant k m q - R` with `R.card ≤ r`, `3 * periodLen k m ≤ l`,
`l' ≤ (orderN k m q - 1) / 4`, and every vertex of `S` is unaffected, then every proper
`(k - 1)`-coloring of `G'` is `periodLen k m`-periodic on `S'`. -/
theorem partialPeriodicityLemma {k m q r l l' : ℕ} (hk : 5 ≤ k) (hm : 18 * r + 2 < m)
    (hq : 24 * r + 12 ≤ q) (hq_div : 4 ∣ q)
    {R : Finset (Sym2 (ZMod (orderN k m q)))} (hR : R.card ≤ r)
    {G' : SimpleGraph (ZMod (orderN k m q))}
    (hG' : G' = (critCirculant k m q).deleteEdges (R : Set (Sym2 (ZMod (orderN k m q)))))
    {S S' : Set (ZMod (orderN k m q))}
    (hS : IsConsecutiveVerts (orderN k m q) S l) (hl : 3 * periodLen k m ≤ l)
    (hS_unaff : ∀ v ∈ S, IsUnaffected (critCirculant k m q) G' v)
    (hS' : IsConsecutiveVerts (orderN k m q) S' l') (hl' : l' ≤ (orderN k m q - 1) / 4)
    (hsub : S ⊆ S') (φ : G'.Coloring (Fin (k - 1))) :
    IsPeriodicColoring (periodLen k m) S' φ := by
  subst hG'
  let N := orderN k m q
  let n := periodLen k m
  have hn_pos : 0 < n := periodLen_pos (by omega) (by omega)
  have hl1 : 1 ≤ l := by omega
  have hl_le_l' : l ≤ l' := by
    obtain ⟨idx, hinj, rfl, -⟩ := hS
    obtain ⟨idx', hinj', rfl, -⟩ := hS'
    have hfin_sub : Finset.univ.image idx ⊆ Finset.univ.image idx' := by
      intro x hx
      rw [Finset.mem_image] at hx ⊢
      obtain ⟨a, _, rfl⟩ := hx
      have ha : idx a ∈ Set.range idx' := hsub (Set.mem_range_self a)
      obtain ⟨b, hb⟩ := ha
      exact ⟨b, Finset.mem_univ b, hb⟩
    have hcard_le := Finset.card_le_card hfin_sub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj',
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hcard_le
    exact hcard_le
  have hl'1 : 1 ≤ l' := hl1.trans hl_le_l'
  have hl'_half : l' < N / 2 :=
    lt_of_le_of_lt hl' (orderN_quarter_lt_half hk (by omega) (by omega) hq_div)
  have hN3 : 3 ≤ N := by omega
  obtain ⟨c, rev, hfS'⟩ := hS'.exists_shift_neg_eq_Icc hN3 hl'1
  obtain ⟨a, ha1, ha_hi, hfS⟩ := hS.shift_neg_subinterval hN3 hl1 hl'_half hsub hfS'
  let e₁ : critCirculant k m q ≃g critCirculant k m q :=
    (if rev then critCirculantNegIso k m q else SimpleGraph.Iso.refl).trans
      (critCirculantShiftIso k m q c)
  have he₁_apply : ∀ x : ZMod N, e₁ x = if rev then -x + c else x + c := fun x ↦ by
    cases rev <;> simp [e₁]
  let R₁ := R.image (Sym2.map e₁)
  have hR₁ : R₁.card ≤ r := Finset.card_image_le.trans hR
  let φ₁ := pullbackColoring e₁ φ
  have hφ₁_apply : ∀ x : ZMod N, φ₁ (e₁ x) = φ x := pullbackColoring_comp e₁ φ
  have hS₁_unaff : ∀ j : ℤ, a ≤ j → j ≤ a + (l : ℤ) - 1 →
      IsUnaffected (critCirculant k m q)
        ((critCirculant k m q).deleteEdges (R₁ : Set (Sym2 (ZMod N)))) (j : ZMod N) := by
    intro j hj1 hj2
    have hj_mem : (j : ZMod N) ∈ (fun x ↦ if rev then -x + c else x + c) '' S := by
      rw [hfS]
      exact ⟨j, ⟨hj1, hj2⟩, rfl⟩
    obtain ⟨v, hvS, hv_eq⟩ := hj_mem
    have hve : e₁ v = (j : ZMod N) := (he₁_apply v).trans hv_eq
    rw [← hve]
    exact isUnaffected_pullback e₁ (hS_unaff v hvS)
  have hstep_n : ∀ j : ℤ, 1 ≤ j → j + (n : ℤ) ≤ (l' : ℤ) →
      φ₁ (j : ZMod N) = φ₁ ((j + (n : ℤ) : ℤ) : ZMod N) := by
    intro j hj1 hj2
    by_cases haj : a ≤ j
    · let e₂ : critCirculant k m q ≃g critCirculant k m q :=
        critCirculantShiftIso k m q ((1 - a : ℤ) : ZMod N)
      have he₂_apply : ∀ t : ℤ, e₂ (t : ZMod N) = ((t - a + 1 : ℤ) : ZMod N) := fun t ↦ by
        simp only [e₂, critCirculantShiftIso_apply]; push_cast; ring
      let R₂ := R₁.image (Sym2.map e₂)
      let φ₂ := pullbackColoring e₂ φ₁
      have hR₂ : R₂.card ≤ r := Finset.card_image_le.trans hR₁
      have h2_unaff : ∀ u : ℕ, 1 ≤ u → u ≤ 3 * n →
          IsUnaffected (critCirculant k m q)
            ((critCirculant k m q).deleteEdges (R₂ : Set (Sym2 (ZMod N)))) (u : ZMod N) := by
        intro u hu1 hu2
        have hrew : ((u : ℕ) : ZMod N) = e₂ ((a + (u : ℤ) - 1 : ℤ) : ZMod N) := by
          rw [he₂_apply]; push_cast; ring_nf
        rw [hrew]
        exact isUnaffected_pullback e₂ (hS₁_unaff (a + (u : ℤ) - 1) (by omega) (by omega))
      let l₂ : ℕ := (l' - a + 1).toNat
      have hl₂ : l₂ ≤ (N - 1) / 4 := by omega
      have hcan := partialPeriodicity_canonical hk hm hq hq_div hR₂ rfl hl₂ h2_unaff φ₂
      have hu1 : 1 ≤ j - a + 1 := by omega
      have hu2 : j - a + 1 + (n : ℤ) ≤ (l₂ : ℤ) := by omega
      have hφ₂_1 := hcan (j - a + 1) hu1 (by omega)
      have hφ₂_2 := hcan (j - a + 1 + (n : ℤ)) (by omega) hu2
      have hexp : expectedColor k m q φ₂ (j - a + 1 + (n : ℤ)) =
          expectedColor k m q φ₂ (j - a + 1) := expectedColor_add_periodLen k m q _ _
      calc φ₁ (j : ZMod N)
          = φ₂ (e₂ (j : ZMod N)) := (pullbackColoring_comp e₂ φ₁ _).symm
        _ = φ₂ ((j - a + 1 : ℤ) : ZMod N) := by rw [he₂_apply]
        _ = expectedColor k m q φ₂ (j - a + 1) := hφ₂_1
        _ = expectedColor k m q φ₂ (j - a + 1 + (n : ℤ)) := hexp.symm
        _ = φ₂ ((j - a + 1 + (n : ℤ) : ℤ) : ZMod N) := hφ₂_2.symm
        _ = φ₂ (e₂ ((j + (n : ℤ) : ℤ) : ZMod N)) := by
              rw [he₂_apply]; congr 1; push_cast; ring
        _ = φ₁ ((j + (n : ℤ) : ℤ) : ZMod N) := pullbackColoring_comp e₂ φ₁ _
    · let e₃ : critCirculant k m q ≃g critCirculant k m q :=
        (critCirculantNegIso k m q).trans (critCirculantShiftIso k m q ((a + (l : ℤ) : ℤ) : ZMod N))
      have he₃_apply : ∀ t : ℤ, e₃ (t : ZMod N) = ((a + (l : ℤ) - t : ℤ) : ZMod N) := fun t ↦ by
        simp only [e₃, RelIso.trans_apply, critCirculantNegIso_apply, critCirculantShiftIso_apply]
        push_cast; ring
      let R₃ := R₁.image (Sym2.map e₃)
      let φ₃ := pullbackColoring e₃ φ₁
      have hR₃ : R₃.card ≤ r := Finset.card_image_le.trans hR₁
      have h3_unaff : ∀ u : ℕ, 1 ≤ u → u ≤ 3 * n →
          IsUnaffected (critCirculant k m q)
            ((critCirculant k m q).deleteEdges (R₃ : Set (Sym2 (ZMod N)))) (u : ZMod N) := by
        intro u hu1 hu2
        have hrew : ((u : ℕ) : ZMod N) = e₃ ((a + (l : ℤ) - (u : ℤ) : ℤ) : ZMod N) := by
          rw [he₃_apply]; push_cast; ring_nf
        rw [hrew]
        exact isUnaffected_pullback e₃ (hS₁_unaff (a + (l : ℤ) - (u : ℤ)) (by omega) (by omega))
      let l₃ : ℕ := (a + (l : ℤ) - 1).toNat
      have hl₃ : l₃ ≤ (N - 1) / 4 := by omega
      have hcan := partialPeriodicity_canonical hk hm hq hq_div hR₃ rfl hl₃ h3_unaff φ₃
      have hj_bnd : j + (n : ℤ) ≤ a + (l : ℤ) - 1 := by omega
      have hu1 : a + (l : ℤ) - j ≤ (l₃ : ℤ) := by omega
      have hu2 : 1 ≤ a + (l : ℤ) - (j + (n : ℤ)) := by omega
      have hφ₃_1 := hcan (a + (l : ℤ) - j) (by omega) hu1
      have hφ₃_2 := hcan (a + (l : ℤ) - (j + (n : ℤ))) hu2 (by omega)
      have hexp : expectedColor k m q φ₃ (a + (l : ℤ) - j) =
          expectedColor k m q φ₃ (a + (l : ℤ) - (j + (n : ℤ))) := by
        rw [show a + (l : ℤ) - (j + (n : ℤ)) = (a + (l : ℤ) - j) - (n : ℤ) by ring,
          expectedColor_sub_periodLen]
      calc φ₁ (j : ZMod N)
          = φ₃ (e₃ (j : ZMod N)) := (pullbackColoring_comp e₃ φ₁ _).symm
        _ = φ₃ ((a + (l : ℤ) - j : ℤ) : ZMod N) := by rw [he₃_apply]
        _ = expectedColor k m q φ₃ (a + (l : ℤ) - j) := hφ₃_1
        _ = expectedColor k m q φ₃ (a + (l : ℤ) - (j + (n : ℤ))) := hexp
        _ = φ₃ ((a + (l : ℤ) - (j + (n : ℤ)) : ℤ) : ZMod N) := hφ₃_2.symm
        _ = φ₃ (e₃ ((j + (n : ℤ) : ℤ) : ZMod N)) := by rw [he₃_apply]
        _ = φ₁ ((j + (n : ℤ) : ℤ) : ZMod N) := pullbackColoring_comp e₃ φ₁ _
  have hper₁ : IsPeriodicColoring n
      ((fun x ↦ if rev then -x + c else x + c) '' S') φ₁ := by
    rw [hfS']
    rintro _ ⟨j₁, ⟨hj1_lo, hj1_hi⟩, rfl⟩ _ ⟨j₂, ⟨hj2_lo, hj2_hi⟩, rfl⟩ hdist
    have hdiff_le : (j₁ - j₂).natAbs ≤ N / 2 := by omega
    have hcd := cyclicDist_int_eq (N := N) hdiff_le
    rw [hdist] at hcd
    rcases le_total j₁ j₂ with h12 | h21
    · have h2eq : j₂ = j₁ + (n : ℤ) := by omega
      rw [h2eq]
      exact hstep_n j₁ hj1_lo (by omega)
    · have h1eq : j₁ = j₂ + (n : ℤ) := by omega
      rw [h1eq]
      exact (hstep_n j₂ hj2_lo (by omega)).symm
  have hcomp := IsPeriodicColoring.comp_shift_neg c rev hper₁
  have hfun_eq : (fun x ↦ φ₁ (if rev then -x + c else x + c)) = ⇑φ := by
    ext x
    rw [← he₁_apply x, hφ₁_apply]
  rwa [hfun_eq] at hcomp

end MainTheorem

end Papers.arxiv_2508_08703
