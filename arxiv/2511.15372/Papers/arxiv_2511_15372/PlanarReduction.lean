module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Peter Sziklai, Zsuzsa
   Weiner, "A note on short minimal codes from subgeometries", arXiv:2511.15372,
   https://arxiv.org/abs/2511.15372v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.PlanarBlockingSet
public import PaperLib.LinearAlgebra.LinearSet.SmallBlockingModulo
public import Papers.arxiv_2511_15372.ProductSubfield

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Small Minimal Blocking Property and Non-Blocking Proposition (`arXiv:2511.15372`)

This module formalizes Section 3 (`\label{Sec:k=4}`, lines 354–440) of Sam Adriaensen,
Peter Sziklai, and Zsuzsa Weiner, *"A note on short minimal codes from subgeometries"*
(`arXiv:2511.15372`):

1. **Exact cardinality formulas for `k = 4`**:
   `r = Nat.card (subfieldProductUnits F L 4) = (q ^ 4 - 1) * (q ^ 2 + q + 1)` and
   `(bSet F L 4).ncard = r ^ 2 + 3 * r + 3`, satisfying
   `2 * (bSet F L 4).ncard < 3 * (q ^ 12 + 1)` for all `7 ≤ q`.
2. **Lemma (`main.tex:380-402`)**: for `7 ≤ q`, if `bSet F L 4` is a `2`-blocking set of
   `ℙ L (Fin 3 → L)`, then it is a small minimal `2`-blocking set (`IsMinimalBlockingSet 2` and
   `IsSmallPlanarBlockingSet L`).
3. **Proposition (`main.tex:406-440`)**: `bSet F L 4` is **not** a `2`-blocking set of
   `ℙ L (Fin 3 → L)` whenever `q = 7` or `q > 9` is odd.
4. **Cited planar blocking-set results (`Res:Essential`, `Res:Mod`, `res:interval`)** and the
   Baer subplane counterexample `baer_subplane_four_counterexample_radical`.

## Main declarations

* `Papers.arxiv_2511_15372.natCard_subfieldProductUnits_four`
* `Papers.arxiv_2511_15372.ncard_bSet_four_eq`
* `Papers.arxiv_2511_15372.ncard_bSet_four_int_eq`
* `Papers.arxiv_2511_15372.bSet_four_isSmallMinimalBlockingSet`
* `Papers.arxiv_2511_15372.bSet_four_not_isBlockingSet`
* `Papers.arxiv_2511_15372.res_essential`, `Papers.arxiv_2511_15372.res_mod`,
  `Papers.arxiv_2511_15372.res_interval`,
  `Papers.arxiv_2511_15372.baer_subplane_four_counterexample_radical`

## Source correspondence

* `main.tex` (`arXiv:2511.15372`):
  * Result `\label{Res:Essential}` (lines 354–358): `res_essential`.
  * Result `\label{Res:Mod}` (lines 360–364): `res_mod`.
  * Result `\label{res:interval}` (lines 366–376): `res_interval`.
  * Equations (387–389): `natCard_subfieldProductUnits_four`, `ncard_bSet_four_eq`,
    `ncard_bSet_four_lt_small`.
  * Lemma (lines 380–402): `bSet_four_isSmallMinimalBlockingSet`.
  * Proposition (lines 406–440): `bSet_four_not_isBlockingSet`, `ncard_bSet_four_int_eq`.

## Formalization Notes

See `README.md#formalization-notes` and `baer_subplane_four_counterexample_radical` regarding
the omitted discriminant condition `4 ≤ p^e` in the radical upper bound of cited Result
`res:interval` (`[Sző97, Theorem 5.6]`). The proof of `bSet_four_not_isBlockingSet` uses the
exact quadratic bound `|B|^2 + q^{24} * p^e > (q^{12} * p^e + 1) * |B|` (which holds
unconditionally for all `e ≥ 1` and agrees with the radical bound for `p^e = q ≥ 7`).
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_15372

section BSetFourMinimal

variable {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

private lemma ringChar_eq_of_algebra : ringChar L = ringChar F := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hq : (ringChar L).Prime := CharP.char_is_prime L (ringChar L)
  have hcast : ((ringChar F : ℕ) : L) = 0 := by
    rw [← map_natCast (algebraMap F L), ringChar.Nat.cast_ringChar, map_zero]
  have hdvd : ringChar L ∣ ringChar F := ringChar.dvd hcast
  exact ((hp.dvd_iff_eq hq.ne_one).mp hdvd).symm

/-- Exact formula `r = (q^4 - 1) * (q^2 + q + 1)` for `k = 4` (`q = Nat.card F`). -/
theorem natCard_subfieldProductUnits_four (hdeg : Module.finrank F L = 12) :
    Nat.card (subfieldProductUnits F L 4) =
      (Nat.card F ^ 4 - 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have hmul := mul_natCard_subfieldProductUnits (F := F) (L := L) (k := 4) hdeg
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hfac : Nat.card F ^ 3 - 1 = (Nat.card F - 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
    zify [hq.le, Nat.one_le_pow 3 (Nat.card F) (by omega)]
    ring
  rw [show 4 - 1 = 3 by omega, hfac] at hmul
  have h1 : (Nat.card F - 1) * Nat.card (subfieldProductUnits F L 4) =
      (Nat.card F - 1) * ((Nat.card F ^ 4 - 1) * (Nat.card F ^ 2 + Nat.card F + 1)) := by
    calc (Nat.card F - 1) * Nat.card (subfieldProductUnits F L 4)
        = (Nat.card F - 1) * (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F ^ 4 - 1) := hmul
      _ = (Nat.card F - 1) * ((Nat.card F ^ 4 - 1) * (Nat.card F ^ 2 + Nat.card F + 1)) := by
          ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card F - 1) h1

/-- Exact formula `(bSet F L 4).ncard = r^2 + 3 * r + 3` for `r = |R^*|`. -/
theorem ncard_bSet_four_eq :
    (bSet F L 4).ncard =
      Nat.card (subfieldProductUnits F L 4) ^ 2 +
        3 * Nat.card (subfieldProductUnits F L 4) + 3 := by
  have hmul := mul_ncard_bSet_eq (F := F) (L := L) 4
  set r := Nat.card (subfieldProductUnits F L 4)
  have hr : 0 < r := Finite.card_pos
  have hpow : (r + 1) ^ (4 - 1) - 1 = r * (r ^ 2 + 3 * r + 3) := by
    rw [show 4 - 1 = 3 by omega]
    zify [Nat.one_le_pow 3 (r + 1) (by omega)]
    ring
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_left hr hmul

/-- Exact polynomial expansion of `(bSet F L 4).ncard` in `ℤ` (`main.tex:411`). -/
theorem ncard_bSet_four_int_eq (hdeg : Module.finrank F L = 12) :
    ((bSet F L 4).ncard : ℤ) =
      (Nat.card F : ℤ) ^ 12 + 2 * (Nat.card F : ℤ) ^ 11 + 3 * (Nat.card F : ℤ) ^ 10 +
        2 * (Nat.card F : ℤ) ^ 9 - (Nat.card F : ℤ) ^ 8 - 4 * (Nat.card F : ℤ) ^ 7 -
        3 * (Nat.card F : ℤ) ^ 6 - (Nat.card F : ℤ) ^ 5 + 2 * (Nat.card F : ℤ) ^ 4 +
        2 * (Nat.card F : ℤ) ^ 3 - (Nat.card F : ℤ) + 1 := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  rw [ncard_bSet_four_eq (F := F) (L := L), natCard_subfieldProductUnits_four hdeg]
  zify [hq.le, Nat.one_le_pow 4 (Nat.card F) (by omega)]
  ring

/-- For `7 ≤ Nat.card F`, `bSet F L 4` satisfies `2 * (bSet F L 4).ncard < 3 * (Nat.card L + 1)`.
-/
theorem ncard_bSet_four_lt_small (hdeg : Module.finrank F L = 12) (hq7 : 7 ≤ Nat.card F) :
    2 * (bSet F L 4).ncard < 3 * (Nat.card L + 1) := by
  have hcardL : Nat.card L = Nat.card F ^ 12 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := L), hdeg]
  rw [hcardL]
  have hint := ncard_bSet_four_int_eq (F := F) (L := L) hdeg
  set q : ℤ := (Nat.card F : ℤ)
  obtain ⟨m, hm₀, hm⟩ : ∃ m : ℤ, 0 ≤ m ∧ q = m + 7 := ⟨q - 7, by omega, by ring⟩
  zify
  change 2 * ((bSet F L 4).ncard : ℤ) < 3 * (q ^ 12 + 1)
  rw [hint, hm]
  have hpos : 0 < 3 * ((m + 7) ^ 12 + 1) - 2 * ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 +
      3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9 - (m + 7) ^ 8 - 4 * (m + 7) ^ 7 -
      3 * (m + 7) ^ 6 - (m + 7) ^ 5 + 2 * (m + 7) ^ 4 + 2 * (m + 7) ^ 3 - (m + 7) + 1) := by
    have hid : 3 * ((m + 7) ^ 12 + 1) - 2 * ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 +
        3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9 - (m + 7) ^ 8 - 4 * (m + 7) ^ 7 -
        3 * (m + 7) ^ 6 - (m + 7) ^ 5 + 2 * (m + 7) ^ 4 + 2 * (m + 7) ^ 3 - (m + 7) + 1) =
        ((m + 7) ^ 9 * (m ^ 3 + 17 * m ^ 2 + 85 * m + 101) -
          4 * (m + 7) ^ 4 - 4 * (m + 7) ^ 3) +
        2 * (m + 7) ^ 5 * ((m + 7) ^ 3 + 4 * (m + 7) ^ 2 + 3 * (m + 7) + 1) +
        2 * (m + 7) + 1 := by ring
    have hlow : 0 ≤ (m + 7) ^ 9 * (m ^ 3 + 17 * m ^ 2 + 85 * m + 101) -
        4 * (m + 7) ^ 4 - 4 * (m + 7) ^ 3 := by
      have hfac : (m + 7) ^ 9 * (m ^ 3 + 17 * m ^ 2 + 85 * m + 101) -
          4 * (m + 7) ^ 4 - 4 * (m + 7) ^ 3 =
          (m + 7) ^ 3 * ((m + 7) ^ 6 * (m ^ 3 + 17 * m ^ 2 + 85 * m + 101) -
            4 * (m + 7) - 4) := by ring
      have h1 : (7 : ℤ) ^ 5 ≤ (m + 7) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have h2 : (101 : ℤ) ≤ m ^ 3 + 17 * m ^ 2 + 85 * m + 101 := by
        have : 0 ≤ m ^ 3 + 17 * m ^ 2 + 85 * m := by positivity
        linarith
      have h3 : (1697507 : ℤ) ≤ (m + 7) ^ 5 * (m ^ 3 + 17 * m ^ 2 + 85 * m + 101) := by
        have h3' := mul_le_mul h1 h2 (by norm_num) (by positivity)
        norm_num at h3'
        exact h3'
      have h4 : 5 * (m + 7) ≤ ((m + 7) ^ 5 * (m ^ 3 + 17 * m ^ 2 + 85 * m + 101)) * (m + 7) :=
        mul_le_mul_of_nonneg_right (by linarith [h3]) (by linarith [hm₀])
      have h5 : 4 * (m + 7) + 4 ≤ (m + 7) ^ 6 * (m ^ 3 + 17 * m ^ 2 + 85 * m + 101) := by
        calc 4 * (m + 7) + 4 ≤ 5 * (m + 7) := by linarith
          _ ≤ ((m + 7) ^ 5 * (m ^ 3 + 17 * m ^ 2 + 85 * m + 101)) * (m + 7) := h4
          _ = (m + 7) ^ 6 * (m ^ 3 + 17 * m ^ 2 + 85 * m + 101) := by ring
      rw [hfac]
      exact mul_nonneg (by positivity) (by linarith)
    rw [hid]
    have ht2 : 0 ≤ 2 * (m + 7) ^ 5 * ((m + 7) ^ 3 + 4 * (m + 7) ^ 2 + 3 * (m + 7) + 1) := by
      positivity
    linarith [ht2, hm₀]
  linarith

private lemma ncard_bSet_four_inter_rep_zero_le_aux {i j₁ j₂ : Fin 3}
    (hj₁i : j₁ ≠ i) (hj₂i : j₂ ≠ i) (hj₁₂ : j₁ ≠ j₂)
    (hcov : ∀ m : Fin 3, m = i ∨ m = j₁ ∨ m = j₂) :
    (bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep i = 0}).ncard ≤
      Nat.card (subfieldProductUnits F L 4) + 2 := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hsingle_ne : (Pi.single j₁ (1 : L) : Fin 3 → L) ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : L) ≠ 0) (by simpa using congrFun h0 j₁)
  have hpair_ne : ∀ u : subfieldProduct F L 4,
      (Pi.single j₁ (u : L) + Pi.single j₂ (1 : L) : Fin 3 → L) ≠ 0 := fun u h0 ↦ by
    have h2 := congrFun h0 j₂
    simp [Pi.single_eq_of_ne hj₁₂.symm] at h2
  let g : Option (subfieldProduct F L 4) → ℙ L (Fin 3 → L) := fun o ↦
    match o with
    | none => mk L (Pi.single j₁ 1) hsingle_ne
    | some u => mk L (Pi.single j₁ (u : L) + Pi.single j₂ 1) (hpair_ne u)
  have hsurj : bSet F L 4 ∩ {P | P.rep i = 0} ⊆ Set.range g := by
    rintro P ⟨⟨v, hvR, hv0, rfl⟩, hrepi⟩
    obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep L v hv0
    have hvi : v i = 0 := by
      have h1 := congrFun hc i
      rw [hrepi, Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_eq_zero] at h1
      exact h1.resolve_left c.ne_zero
    by_cases hvj₂ : v j₂ = 0
    · refine ⟨none, ?_⟩
      have hvj₁ : v j₁ ≠ 0 := fun h1 ↦ hv0 (funext fun m ↦ by
        rcases hcov m with rfl | rfl | rfl <;> simp [hvi, h1, hvj₂])
      refine (mk_eq_mk_iff L (Pi.single j₁ 1) v hsingle_ne hv0).mpr
        ⟨(Units.mk0 (v j₁) hvj₁)⁻¹, ?_⟩
      ext m
      rcases hcov m with rfl | rfl | rfl
      · simp [hvi, Pi.single_eq_of_ne hj₁i.symm]
      · simp [Units.smul_def, inv_mul_cancel₀ hvj₁]
      · simp [hvj₂, Pi.single_eq_of_ne hj₁₂.symm]
    · let u_val : L := v j₁ * (v j₂)⁻¹
      have huR : u_val ∈ subfieldProduct F L 4 :=
        mul_mem_subfieldProduct F L (hvR j₁) (inv_mem_subfieldProduct F L (hvR j₂))
      refine ⟨some ⟨u_val, huR⟩, ?_⟩
      refine (mk_eq_mk_iff L _ v (hpair_ne ⟨u_val, huR⟩) hv0).mpr
        ⟨(Units.mk0 (v j₂) hvj₂)⁻¹, ?_⟩
      ext m
      rcases hcov m with rfl | rfl | rfl
      · simp [hvi, Pi.single_eq_of_ne hj₁i.symm, Pi.single_eq_of_ne hj₂i.symm]
      · simp [u_val, Units.smul_def, Pi.single_eq_of_ne hj₁₂, mul_comm]
      · simp [Units.smul_def, Pi.single_eq_of_ne hj₁₂.symm, inv_mul_cancel₀ hvj₂]
  let _ : Fintype (subfieldProduct F L 4) := Fintype.ofFinite _
  let _ : Fintype (subfieldProductUnits F L 4) := Fintype.ofFinite _
  have hcard_R : Nat.card (subfieldProduct F L 4) =
      Nat.card (subfieldProductUnits F L 4) + 1 := by
    let α_opt : Option (subfieldProductUnits F L 4) ≃ subfieldProduct F L 4 :=
      { toFun := fun o ↦ match o with
          | none => ⟨0, zero_mem_subfieldProduct F L 4⟩
          | some u => ⟨(u.1 : L), u.2⟩
        invFun := fun z ↦
          if hz : (z : L) = 0 then none else some ⟨Units.mk0 (z : L) hz, z.2⟩
        left_inv := fun o ↦ by cases o <;> simp
        right_inv := fun z ↦ by
          by_cases hz : (z : L) = 0
          · simp only [hz, ↓reduceDIte]; ext; exact hz.symm
          · simp [hz] }
    rw [Nat.card_congr α_opt.symm, Nat.card_eq_fintype_card, Fintype.card_option,
      ← Nat.card_eq_fintype_card]
  calc (bSet F L 4 ∩ {P | P.rep i = 0}).ncard
      ≤ (Set.range g).ncard := Set.ncard_le_ncard hsurj (Set.toFinite _)
    _ = (g '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Option (subfieldProduct F L 4))).ncard :=
        Set.ncard_image_le (Set.toFinite _)
    _ = Nat.card (Option (subfieldProduct F L 4)) := Set.ncard_univ _
    _ = Nat.card (subfieldProductUnits F L 4) + 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_option,
          ← Nat.card_eq_fintype_card, hcard_R]

private lemma ncard_bSet_four_inter_rep_zero_le (i : Fin 3) :
    (bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep i = 0}).ncard ≤
      Nat.card (subfieldProductUnits F L 4) + 2 := by
  fin_cases i
  · exact ncard_bSet_four_inter_rep_zero_le_aux (j₁ := 1) (j₂ := 2)
      (by decide) (by decide) (by decide) (by decide)
  · exact ncard_bSet_four_inter_rep_zero_le_aux (j₁ := 0) (j₂ := 2)
      (by decide) (by decide) (by decide) (by decide)
  · exact ncard_bSet_four_inter_rep_zero_le_aux (j₁ := 0) (j₂ := 1)
      (by decide) (by decide) (by decide) (by decide)

/-- **Lemma (`main.tex:380-402`)**: for `7 ≤ Nat.card F`, if `bSet F L 4` is a `2`-blocking set of
`ℙ L (Fin 3 → L)`, then it is a small minimal `2`-blocking set. -/
theorem bSet_four_isSmallMinimalBlockingSet (hdeg : Module.finrank F L = 12)
    (hq7 : 7 ≤ Nat.card F) (hblk : IsBlockingSet 2 (bSet F L 4)) :
    IsMinimalBlockingSet 2 (bSet F L 4) ∧ IsSmallPlanarBlockingSet L (bSet F L 4) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hlt_small := ncard_bSet_four_lt_small hdeg hq7
  have hsmall : IsSmallPlanarBlockingSet L (bSet F L 4) :=
    isSmallPlanarBlockingSet_iff.mpr ⟨hblk, hlt_small⟩
  refine ⟨?_, hsmall⟩
  have hcardL : Nat.card L = Nat.card F ^ 12 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := L), hdeg]
  have hle2q : (bSet F L 4).ncard ≤ 2 * Nat.card L := by
    have hqL : 1 < Nat.card L := Finite.one_lt_card
    omega
  have hdim3 : Module.finrank L (Fin 3 → L) = 3 := by
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  obtain ⟨hB'_min, _⟩ := exists_unique_minimal_blockingSet_of_ncard_le_two_mul hdim3 hblk hle2q
  set B' : Set (ℙ L (Fin 3 → L)) := {P ∈ bSet F L 4 | IsEssentialPoint 2 (bSet F L 4) P}
  have hB'_sub : B' ⊆ bSet F L 4 := fun _ hP ↦ hP.1
  -- Weight invariance of `B'` via `Lm:Stabiliser`.
  have hB'_weight : ∀ {P Q : ℙ L (Fin 3 → L)},
      P ∈ B' → Q ∈ bSet F L 4 → pointWeight P = pointWeight Q → Q ∈ B' := by
    intro P Q hPB' hQb hw
    obtain ⟨e, he_bSet, he_P⟩ := lm_stabiliser_linearEquiv (F := F) (L := L) hPB'.1 hQb hw
    refine ⟨hQb, isEssentialPoint_iff.mpr ⟨hQb, fun hblk_rem ↦ hPB'.2.not_isBlockingSet_sdiff ?_⟩⟩
    have himg : mapEquiv e '' (bSet F L 4 \ {P}) = bSet F L 4 \ {Q} := by
      rw [Set.image_sdiff (mapEquiv e).injective, he_bSet, Set.image_singleton, he_P]
    rw [← himg] at hblk_rem
    exact (isBlockingSet_mapEquiv_image_iff e).mp hblk_rem
  -- Step 1: every point of weight `1` lies in `B'`.
  have hw1_in_B' : ∀ P ∈ bSet F L 4, pointWeight P = 1 → P ∈ B' := by
    intro P hPb hw1
    obtain ⟨hcnt_P, hother⟩ := lm_weight_one_secant_count (F := F) (L := L) (k := 4) hw1
    have hr_val := natCard_subfieldProductUnits_four (F := F) (L := L) hdeg
    have hr_lt : Nat.card (subfieldProductUnits F L 4) + 1 < Nat.card L := by
      rw [hr_val, hcardL]
      have hq : 1 < Nat.card F := Finite.one_lt_card
      zify [hq.le, Nat.one_le_pow 4 (Nat.card F) (by omega)]
      obtain ⟨m, hm₀, hm⟩ : ∃ m : ℤ, 0 ≤ m ∧ (Nat.card F : ℤ) = m + 7 :=
        ⟨(Nat.card F : ℤ) - 7, by omega, by ring⟩
      rw [hm]
      have hpos : 0 < (m + 7) ^ 12 -
          (((m + 7) ^ 4 - 1) * ((m + 7) ^ 2 + (m + 7) + 1) + 1) := by
        have hid : (m + 7) ^ 12 -
            (((m + 7) ^ 4 - 1) * ((m + 7) ^ 2 + (m + 7) + 1) + 1) =
            (m + 7) ^ 4 * ((m + 7) ^ 8 - (m + 7) ^ 2 - (m + 7) - 1) +
            (m + 7) ^ 2 + (m + 7) := by ring
        have hq1 : (m + 7) + 1 ≤ (m + 7) ^ 2 := by nlinarith
        have hq2 : 2 * (m + 7) ^ 2 ≤ (m + 7) ^ 3 := by nlinarith
        have hq3 : (m + 7) ^ 3 ≤ (m + 7) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
        rw [hid]
        have ha : 0 ≤ (m + 7) ^ 4 * ((m + 7) ^ 8 - (m + 7) ^ 2 - (m + 7) - 1) :=
          mul_nonneg (by positivity) (by linarith)
        linarith [sq_nonneg (m + 7)]
      linarith
    have hsec_lt : {M ∈ linePencil P | IsSecantLine M (bSet F L 4)}.ncard <
        (linePencil P).ncard := by
      rw [hcnt_P, ncard_linePencil, hdim3]
      change qSum (Nat.card (subfieldProductUnits F L 4) + 1) 2 < qSum (Nat.card L) 2
      rw [qSum_succ, qSum_one, pow_one, qSum_succ, qSum_one, pow_one]
      have hsq : (Nat.card (subfieldProductUnits F L 4) + 1) ^ 2 < Nat.card L ^ 2 :=
        Nat.pow_lt_pow_left hr_lt two_ne_zero
      omega
    have hex_tang : ∃ M ∈ linePencil P, ¬ IsSecantLine M (bSet F L 4) := by
      by_contra hall; push Not at hall
      have hsub : linePencil P ⊆ {M ∈ linePencil P | IsSecantLine M (bSet F L 4)} :=
        fun M hM ↦ ⟨hM, hall M hM⟩
      exact not_le_of_gt hsec_lt (Set.ncard_le_ncard hsub (Set.toFinite _))
    obtain ⟨M, hMP, hMnotsec⟩ := hex_tang
    exact ⟨hPb, isEssentialPoint_of_isTangentLineAt (hother M hMP hMnotsec)⟩
  -- Step 2: every point of weight `3` lies in `B'` (otherwise `|B'| ≤ 3r + 6 < q^{12} + 1`,
  -- contradicting Bose–Burton).
  have hw3_in_B' : ∀ P ∈ bSet F L 4, pointWeight P = 3 → P ∈ B' := by
    intro P₀ hP₀b hw3
    by_contra hP₀_not
    have hno_w3 : ∀ P ∈ B', pointWeight P ≠ 3 := fun P hPB' hwP3 ↦
      hP₀_not (hB'_weight hPB' hP₀b (hwP3.trans hw3.symm))
    let W12 : Set (ℙ L (Fin 3 → L)) :=
      (bSet F L 4 ∩ {P | P.rep 0 = 0}) ∪
        ((bSet F L 4 ∩ {P | P.rep 1 = 0}) ∪ (bSet F L 4 ∩ {P | P.rep 2 = 0}))
    have hB'_sub_W12 : B' ⊆ W12 := by
      intro P hPB'
      have hw_le : pointWeight P ≤ 3 := by simpa using pointWeight_le_card (ι := Fin 3) P
      have hw_pos : 1 ≤ pointWeight P := one_le_pointWeight P
      have hw_ne3 : pointWeight P ≠ 3 := hno_w3 P hPB'
      have hex_zero : ∃ i : Fin 3, P.rep i = 0 := by
        by_contra hall; push Not at hall
        have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ P.rep i ≠ 0) = Finset.univ := by
          ext i; simp [hall i]
        have hw3' : pointWeight P = 3 := by
          rw [pointWeight_def, hfilt, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i, hi⟩ := hex_zero
      fin_cases i
      · exact Or.inl ⟨hPB'.1, hi⟩
      · exact Or.inr (Or.inl ⟨hPB'.1, hi⟩)
      · exact Or.inr (Or.inr ⟨hPB'.1, hi⟩)
    have hB'_le : B'.ncard ≤ 3 * (Nat.card (subfieldProductUnits F L 4) + 2) := by
      have h0 := ncard_bSet_four_inter_rep_zero_le (F := F) (L := L) 0
      have h1 := ncard_bSet_four_inter_rep_zero_le (F := F) (L := L) 1
      have h2 := ncard_bSet_four_inter_rep_zero_le (F := F) (L := L) 2
      have hsum : (bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 0 = 0}).ncard +
          ((bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 1 = 0}).ncard +
            (bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 2 = 0}).ncard) ≤
          3 * (Nat.card (subfieldProductUnits F L 4) + 2) := by
        calc (bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 0 = 0}).ncard +
              ((bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 1 = 0}).ncard +
                (bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 2 = 0}).ncard)
            ≤ (Nat.card (subfieldProductUnits F L 4) + 2) +
                ((Nat.card (subfieldProductUnits F L 4) + 2) +
                  (Nat.card (subfieldProductUnits F L 4) + 2)) :=
                Nat.add_le_add h0 (Nat.add_le_add h1 h2)
          _ = 3 * (Nat.card (subfieldProductUnits F L 4) + 2) := by ring
      calc B'.ncard ≤ W12.ncard := Set.ncard_le_ncard hB'_sub_W12 (Set.toFinite _)
        _ ≤ (bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 0 = 0}).ncard +
            ((bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 1 = 0}) ∪
              (bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 2 = 0})).ncard :=
            Set.ncard_union_le _ _
        _ ≤ (bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 0 = 0}).ncard +
            ((bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 1 = 0}).ncard +
              (bSet F L 4 ∩ {P : ℙ L (Fin 3 → L) | P.rep 2 = 0}).ncard) :=
            Nat.add_le_add_left (Set.ncard_union_le _ _) _
        _ ≤ 3 * (Nat.card (subfieldProductUnits F L 4) + 2) := hsum
    have hbb := bose_burton_card_le (K := L) (V := Fin 3 → L) (k := 2) (B := B')
      (by omega) (by rw [hdim3]; omega) hB'_min.isBlockingSet
    rw [hdim3, show 3 - 2 + 1 = 2 by omega, qSum_succ, qSum_one, pow_one, hcardL] at hbb
    rw [natCard_subfieldProductUnits_four hdeg] at hB'_le
    have hq : 1 < Nat.card F := Finite.one_lt_card
    zify [hq.le, Nat.one_le_pow 4 (Nat.card F) (by omega)] at hB'_le hbb
    obtain ⟨m, hm₀, hm⟩ : ∃ m : ℤ, 0 ≤ m ∧ (Nat.card F : ℤ) = m + 7 :=
      ⟨(Nat.card F : ℤ) - 7, by omega, by ring⟩
    rw [hm] at hB'_le hbb
    have hpos : 0 < 1 + (m + 7) ^ 12 -
        3 * (((m + 7) ^ 4 - 1) * ((m + 7) ^ 2 + (m + 7) + 1) + 2) := by
      have hid : 1 + (m + 7) ^ 12 -
          3 * (((m + 7) ^ 4 - 1) * ((m + 7) ^ 2 + (m + 7) + 1) + 2) =
          m ^ 12 + 84 * m ^ 11 + 3234 * m ^ 10 + 75460 * m ^ 9 + 1188495 * m ^ 8 +
          13311144 * m ^ 7 + 108707673 * m ^ 6 + 652245927 * m ^ 5 + 2853574182 * m ^ 4 +
          8877771406 * m ^ 3 + 18643247220 * m ^ 2 + 23727578304 * m + 13840876796 := by ring
      rw [hid]; positivity
    linarith
  -- Step 3: every point of weight `2` lies in `B'` via `Lm:Weight 1` and `Res:Mod`.
  have hw2_in_B' : ∀ P ∈ bSet F L 4, pointWeight P = 2 → P ∈ B' := by
    intro P hPb hw2
    let v₂ : Fin 3 → L := ![0, 1, 1]
    have hv₂0 : v₂ ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : L) ≠ 0) (by simpa [v₂] using congrFun h0 1)
    let P₂ : ℙ L (Fin 3 → L) := mk L v₂ hv₂0
    have hP₂b : P₂ ∈ bSet F L 4 := ⟨v₂, fun i ↦ by fin_cases i <;> simp [v₂], hv₂0, rfl⟩
    have hwP₂ : pointWeight P₂ = 2 := by
      rw [pointWeight_mk]
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ v₂ i ≠ 0) = {1, 2} := by
        ext i; fin_cases i <;> simp [v₂]
      rw [hfilt, Finset.card_pair (by decide)]
    suffices hP₂B' : P₂ ∈ B' from hB'_weight hP₂B' hPb (hwP₂.trans hw2.symm)
    by_contra hP₂_not
    let v₁ : Fin 3 → L := ![1, 0, 0]
    have hv₁0 : v₁ ≠ 0 := fun h0 ↦
      (one_ne_zero : (1 : L) ≠ 0) (by simpa [v₁] using congrFun h0 0)
    let P₁ : ℙ L (Fin 3 → L) := mk L v₁ hv₁0
    have hP₁b : P₁ ∈ bSet F L 4 := ⟨v₁, fun i ↦ by fin_cases i <;> simp [v₁], hv₁0, rfl⟩
    have hwP₁ : pointWeight P₁ = 1 := by
      rw [pointWeight_mk]
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ v₁ i ≠ 0) = {0} := by
        ext i; fin_cases i <;> simp [v₁]
      rw [hfilt, Finset.card_singleton]
    have hP₁P₂ : P₁ ≠ P₂ := by
      intro heq
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' L v₁ v₂ hv₁0 hv₂0).mp heq
      have h0 := congrFun hc 0
      simp [v₁, v₂] at h0
    let M : Projectivization.Subspace L (Fin 3 → L) := joinLine P₁ P₂
    have hMdim : Module.finrank L M.submodule = 2 :=
      finrank_submodule_joinLine_eq_two_iff.mpr hP₁P₂
    have hMsec : IsSecantLine M (bSet F L 4) := by
      refine ⟨hMdim, ?_⟩
      have hsub : ({P₁, P₂} : Set _) ⊆ (M : Set _) ∩ bSet F L 4 := by
        rintro X (rfl | rfl)
        · exact ⟨mem_joinLine_left P₁ P₂, hP₁b⟩
        · exact ⟨mem_joinLine_right P₁ P₂, hP₂b⟩
      have h2 : ({P₁, P₂} : Set _).ncard = 2 := Set.ncard_pair hP₁P₂
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    have hM_card : ((M : Set _) ∩ bSet F L 4).ncard =
        Nat.card (subfieldProductUnits F L 4) + 2 :=
      lm_weight_one_secant_card (F := F) (L := L) (k := 4) hwP₁ (mem_joinLine_left P₁ P₂) hMsec
    have hM_diff_sub : ((M : Set _) ∩ bSet F L 4) \ {P₂} ⊆ (M : Set _) ∩ B' := by
      rintro X ⟨⟨hXM, hXb⟩, hXP₂⟩
      refine ⟨hXM, ?_⟩
      by_cases hXP₁ : X = P₁
      · subst hXP₁; exact hw1_in_B' P₁ hP₁b hwP₁
      · have hX_mem : X.rep ∈ M.submodule :=
          (Subspace.mem_submodule_iff M X.rep_ne_zero).mpr (X.mk_rep.symm ▸ hXM)
        rw [submodule_joinLine, submodule_mk, submodule_mk, Submodule.mem_sup] at hX_mem
        obtain ⟨u, hu, w, hw, huw⟩ := hX_mem
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have ha0 : a ≠ 0 := by
          intro ha; apply hXP₂; rw [← X.mk_rep]
          have hb0 : b ≠ 0 := fun hb ↦ X.rep_ne_zero
            (by rw [← huw, ha, hb, zero_smul, zero_smul, add_zero])
          exact (mk_eq_mk_iff L X.rep v₂ X.rep_ne_zero hv₂0).mpr
            ⟨Units.mk0 b hb0, by simp [← huw, ha]⟩
        have hb0 : b ≠ 0 := by
          intro hb; apply hXP₁; rw [← X.mk_rep]
          exact (mk_eq_mk_iff L X.rep v₁ X.rep_ne_zero hv₁0).mpr
            ⟨Units.mk0 a ha0, by simp [← huw, hb]⟩
        have hw3 : pointWeight X = 3 := by
          rw [pointWeight_def]
          have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ X.rep i ≠ 0) = Finset.univ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hi := congrFun huw i
            rw [← hi]
            fin_cases i
            · simpa [v₁, v₂] using ha0
            · simpa [v₁, v₂] using hb0
            · simpa [v₁, v₂] using hb0
          rw [hfilt, Finset.card_univ, Fintype.card_fin]
        exact hw3_in_B' X hXb hw3
    have hMB'_eq : (M : Set _) ∩ B' = ((M : Set _) ∩ bSet F L 4) \ {P₂} := by
      refine Set.Subset.antisymm ?_ hM_diff_sub
      rintro X ⟨hXM, hXB'⟩
      exact ⟨⟨hXM, hB'_sub hXB'⟩, fun hXP₂ ↦ hP₂_not (Set.mem_singleton_iff.mp hXP₂ ▸ hXB')⟩
    have hMB'_card : ((M : Set _) ∩ B').ncard =
        Nat.card (subfieldProductUnits F L 4) + 1 := by
      have hsubP₂ : ({P₂} : Set (ℙ L (Fin 3 → L))) ⊆ (M : Set _) ∩ bSet F L 4 :=
        Set.singleton_subset_iff.mpr ⟨mem_joinLine_right P₁ P₂, hP₂b⟩
      rw [hMB'_eq, Set.ncard_sdiff hsubP₂ (Set.toFinite _), Set.ncard_singleton, hM_card]
      omega
    have hmod := ringChar_dvd_line_inter_ncard_sub_one_of_small_minimal hdim3 hB'_min
      (by
        have hlt : B'.ncard ≤ (bSet F L 4).ncard := Set.ncard_le_ncard hB'_sub (Set.toFinite _)
        omega)
      M hMdim
    rw [hMB'_card, Nat.add_sub_cancel, ringChar_eq_of_algebra (F := F) (L := L)] at hmod
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have hp_dvd_q : ringChar F ∣ Nat.card F := by
      have : Fact (ringChar F).Prime := ⟨hp⟩
      let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
      rw [Module.natCard_eq_pow_finrank (K := ZMod (ringChar F)) (V := F), Nat.card_zmod]
      exact dvd_pow_self _ Module.finrank_pos.ne'
    have hq_dvd_r1 : Nat.card F ∣ Nat.card (subfieldProductUnits F L 4) + 1 := by
      rw [natCard_subfieldProductUnits_four hdeg]
      have hq : 1 < Nat.card F := Finite.one_lt_card
      zify [hq.le, Nat.one_le_pow 4 (Nat.card F) (by omega)]
      refine ⟨(Nat.card F : ℤ) ^ 5 + (Nat.card F : ℤ) ^ 4 + (Nat.card F : ℤ) ^ 3 -
        (Nat.card F : ℤ) - 1, ?_⟩
      ring
    have hp_dvd_r1 : ringChar F ∣ Nat.card (subfieldProductUnits F L 4) + 1 :=
      dvd_trans hp_dvd_q hq_dvd_r1
    have hp_dvd_one : ringChar F ∣ 1 := by
      have h := Nat.dvd_sub hp_dvd_r1 hmod
      rwa [Nat.add_sub_cancel_left] at h
    exact hp.not_dvd_one hp_dvd_one
  refine isMinimalBlockingSet_iff.mpr ⟨hblk, fun P hPb ↦ ?_⟩
  have hw_le : pointWeight P ≤ 3 := by simpa using pointWeight_le_card (ι := Fin 3) P
  have hw_pos : 1 ≤ pointWeight P := one_le_pointWeight P
  have hw_cases : pointWeight P = 1 ∨ pointWeight P = 2 ∨ pointWeight P = 3 := by omega
  rcases hw_cases with hw1 | hw2 | hw3
  · exact (hw1_in_B' P hPb hw1).2
  · exact (hw2_in_B' P hPb hw2).2
  · exact (hw3_in_B' P hPb hw3).2

end BSetFourMinimal

section NonBlockingProposition

variable {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

/-- **Proposition (`main.tex:406-440`)**: `bSet F L 4` is **not** a `2`-blocking set of
`ℙ L (Fin 3 → L)` whenever `q = Nat.card F` satisfies `q = 7` or `q > 9` is odd. -/
theorem bSet_four_not_isBlockingSet (hdeg : Module.finrank F L = 12)
    (hq : Nat.card F = 7 ∨ (9 < Nat.card F ∧ Odd (Nat.card F))) :
    ¬ IsBlockingSet 2 (bSet F L 4) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  intro hblk
  have hq7 : 7 ≤ Nat.card F := by
    rcases hq with hq7 | ⟨h9, _⟩ <;> omega
  obtain ⟨hmin, hsmall⟩ := bSet_four_isSmallMinimalBlockingSet (F := F) (L := L) hdeg hq7 hblk
  have hcardL : Nat.card L = Nat.card F ^ 12 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := L), hdeg]
  have hgt_line : Nat.card L + 1 < (bSet F L 4).ncard := by
    rw [hcardL]
    have hint := ncard_bSet_four_int_eq (F := F) (L := L) hdeg
    zify
    rw [hint]
    obtain ⟨m, hm₀, hm⟩ : ∃ m : ℤ, 0 ≤ m ∧ (Nat.card F : ℤ) = m + 7 :=
      ⟨(Nat.card F : ℤ) - 7, by omega, by ring⟩
    rw [hm]
    have hpos : 0 < ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9 -
        (m + 7) ^ 8 - 4 * (m + 7) ^ 7 - 3 * (m + 7) ^ 6 - (m + 7) ^ 5 +
        2 * (m + 7) ^ 4 + 2 * (m + 7) ^ 3 - (m + 7) + 1) - ((m + 7) ^ 12 + 1) := by
      have hid : ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9 -
          (m + 7) ^ 8 - 4 * (m + 7) ^ 7 - 3 * (m + 7) ^ 6 - (m + 7) ^ 5 +
          2 * (m + 7) ^ 4 + 2 * (m + 7) ^ 3 - (m + 7) + 1) - ((m + 7) ^ 12 + 1) =
          2 * m ^ 11 + 157 * m ^ 10 + 5602 * m ^ 9 + 119930 * m ^ 8 + 1711608 * m ^ 7 +
          17098351 * m ^ 6 + 121995369 * m ^ 5 + 621674286 * m ^ 4 + 2217326498 * m ^ 3 +
          5271623196 * m ^ 2 + 7518636096 * m + 4873363201 := by ring
      rw [hid]; positivity
    linarith
  have hdim3 : Module.finrank L (Fin 3 → L) = 3 := by
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  obtain ⟨e, he1, hdvd_all, hlow, hquad, _⟩ :=
    exists_pow_small_minimal_blockingSet_bounds hdim3 hmin hsmall.two_mul_ncard_lt hgt_line
  have hchar_eq : ringChar L = ringChar F := ringChar_eq_of_algebra (F := F) (L := L)
  rw [hchar_eq] at hdvd_all hlow hquad
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨h, hh⟩ : ∃ h : ℕ, Nat.card F = p ^ h :=
    ⟨Module.finrank (ZMod p) F, by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]⟩
  -- Every secant through a weight-1 point meets `B(4, q)` in `r + 2` points, so `p^e ∣ r + 1`.
  let v₁ : Fin 3 → L := ![1, 0, 0]
  have hv₁0 : v₁ ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : L) ≠ 0) (by simpa [v₁] using congrFun h0 0)
  let P₁ : ℙ L (Fin 3 → L) := mk L v₁ hv₁0
  have hwP₁ : pointWeight P₁ = 1 := by
    rw [pointWeight_mk]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ v₁ i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp [v₁]
    rw [hfilt, Finset.card_singleton]
  have hex_sec : ∃ M ∈ linePencil P₁, IsSecantLine M (bSet F L 4) := by
    by_contra hall; push Not at hall
    have hemp : {M ∈ linePencil P₁ | IsSecantLine M (bSet F L 4)} = ∅ := by
      ext M; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact hall M
    have hcnt := (lm_weight_one_secant_count (F := F) (L := L) (k := 4) hwP₁).1
    rw [hemp, Set.ncard_empty, show (4 - 2 : ℕ) = 2 by omega,
      qSum_succ, qSum_one, pow_one] at hcnt
    omega
  obtain ⟨M, hMP₁, hMsec⟩ := hex_sec
  have hdvd_r1 : p ^ e ∣ Nat.card (subfieldProductUnits F L 4) + 1 := by
    have h1 := hdvd_all M hMP₁.2
    rw [lm_weight_one_secant_card (F := F) (L := L) (k := 4) hwP₁ hMP₁.1 hMsec,
      show Nat.card (subfieldProductUnits F L 4) + 2 - 1 =
        Nat.card (subfieldProductUnits F L 4) + 1 by omega] at h1
    exact h1
  set K_quot : ℕ := Nat.card F ^ 5 + Nat.card F ^ 4 + Nat.card F ^ 3 - Nat.card F - 1
  have hsub_K1 : Nat.card F + 1 ≤ Nat.card F ^ 5 + Nat.card F ^ 4 + Nat.card F ^ 3 := by
    have h1 : Nat.card F ≤ Nat.card F ^ 3 := Nat.le_self_pow (by omega) _
    have h2 : 1 ≤ Nat.card F ^ 4 := Nat.one_le_pow 4 _ Finite.card_pos
    omega
  have hr1_fac : Nat.card (subfieldProductUnits F L 4) + 1 = Nat.card F * K_quot := by
    rw [natCard_subfieldProductUnits_four hdeg]
    have hq : 1 < Nat.card F := Finite.one_lt_card
    dsimp only [K_quot]
    have hsub_a : Nat.card F ≤ Nat.card F ^ 5 + Nat.card F ^ 4 + Nat.card F ^ 3 := by omega
    have hsub_b : 1 ≤ Nat.card F ^ 5 + Nat.card F ^ 4 + Nat.card F ^ 3 - Nat.card F := by omega
    zify [hq.le, Nat.one_le_pow 4 (Nat.card F) (by omega), hsub_a, hsub_b]
    ring
  have hcop : Nat.Coprime (p ^ e) K_quot := by
    refine Nat.Coprime.pow_left e ?_
    rw [hp.coprime_iff_not_dvd]
    intro hpdvd
    have hp_dvd_q : p ∣ Nat.card F := hh ▸ dvd_pow_self p (by
      intro hh0; rw [hh0, pow_zero] at hh; exact (Finite.one_lt_card (α := F)).ne hh.symm)
    have hq_dvd_K1 : Nat.card F ∣ K_quot + 1 := by
      refine ⟨Nat.card F ^ 4 + Nat.card F ^ 3 + Nat.card F ^ 2 - 1, ?_⟩
      dsimp only [K_quot]
      have hsub_a : Nat.card F ≤ Nat.card F ^ 5 + Nat.card F ^ 4 + Nat.card F ^ 3 := by omega
      have hsub_b : 1 ≤ Nat.card F ^ 5 + Nat.card F ^ 4 + Nat.card F ^ 3 - Nat.card F := by omega
      have hsub_c : 1 ≤ Nat.card F ^ 4 + Nat.card F ^ 3 + Nat.card F ^ 2 := by
        have hq : 1 < Nat.card F := Finite.one_lt_card
        have : 1 ≤ Nat.card F ^ 2 := Nat.one_le_pow 2 (Nat.card F) (by omega)
        omega
      zify [hsub_a, hsub_b, hsub_c]
      ring
    have hp_dvd_one : p ∣ 1 := by
      have h := Nat.dvd_sub (dvd_trans hp_dvd_q hq_dvd_K1) hpdvd
      rwa [Nat.add_sub_cancel_left] at h
    exact hp.not_dvd_one hp_dvd_one
  have hpe_dvd_q : p ^ e ∣ Nat.card F :=
    hcop.dvd_of_dvd_mul_right (hr1_fac ▸ hdvd_r1)
  have he_le_h : e ≤ h := by
    rw [hh] at hpe_dvd_q
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpe_dvd_q
  by_cases heh : e = h
  · -- Case 1: `p^e = q`. Contradicts the quadratic upper bound `|B|^2 + q^{25} > (q^{13} + 1) |B|`.
    have hpe_eq_q : p ^ e = Nat.card F := by rw [heh, hh]
    rw [hcardL, hpe_eq_q] at hquad
    have hint := ncard_bSet_four_int_eq (F := F) (L := L) hdeg
    zify at hquad
    rw [hint] at hquad
    obtain ⟨m, hm₀, hm⟩ : ∃ m : ℤ, 0 ≤ m ∧ (Nat.card F : ℤ) = m + 7 :=
      ⟨(Nat.card F : ℤ) - 7, by omega, by ring⟩
    rw [hm] at hquad
    set Bz : ℤ := (m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9 -
      (m + 7) ^ 8 - 4 * (m + 7) ^ 7 - 3 * (m + 7) ^ 6 - (m + 7) ^ 5 + 2 * (m + 7) ^ 4 +
      2 * (m + 7) ^ 3 - (m + 7) + 1
    have hBz_low : (m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 ≤ Bz := by
      have hid : Bz - ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10) =
          2 * m ^ 9 + 125 * m ^ 8 + 3468 * m ^ 7 + 56053 * m ^ 6 + 581601 * m ^ 5 +
          4017036 * m ^ 4 + 18466688 * m ^ 3 + 54478291 * m ^ 2 + 93572408 * m + 71283969 := by
        dsimp only [Bz]; ring
      have hdiff : 0 ≤ Bz - ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10) := by
        rw [hid]; positivity
      linarith
    have hBz_high : Bz ≤
        (m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9 := by
      have hid : ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9) - Bz =
          m ^ 8 + 60 * m ^ 7 + 1571 * m ^ 6 + 23451 * m ^ 5 + 218328 * m ^ 4 +
          1298344 * m ^ 3 + 4816805 * m ^ 2 + 10194010 * m + 9423245 := by
        dsimp only [Bz]; ring
      have hdiff : 0 ≤
          ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9) - Bz := by
        rw [hid]; positivity
      linarith
    have hprod_ge : ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10) *
        ((m + 7) ^ 13 + 1 -
          ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9)) ≥
        (m + 7) ^ 25 := by
      have hid : ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10) *
          ((m + 7) ^ 13 + 1 -
            ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9)) -
          (m + 7) ^ 25 =
          (m + 7) ^ 19 * (m ^ 5 + 34 * m ^ 4 + 452 * m ^ 3 + 2912 * m ^ 2 +
            8954 * m + 10193) +
          (m + 7) ^ 10 * ((m + 7) ^ 2 + 2 * (m + 7) + 3) := by ring
      have hdiff : 0 ≤ ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10) *
          ((m + 7) ^ 13 + 1 -
            ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9)) -
          (m + 7) ^ 25 := by
        rw [hid]; positivity
      linarith
    have hBz_pos : 0 < Bz := by
      have : 0 < (m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 := by positivity
      linarith
    have hrem_ge : (m + 7) ^ 13 + 1 -
        ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9) ≤
        (m + 7) ^ 13 + 1 - Bz := by linarith
    have hrem_pos : 0 < (m + 7) ^ 13 + 1 -
        ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9) := by
      have hid : (m + 7) ^ 13 + 1 -
          ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9) =
          (m + 7) ^ 9 * (m ^ 4 + 27 * m ^ 3 + 271 * m ^ 2 + 1194 * m + 1937) + 1 := by ring
      rw [hid]; positivity
    have hmul_le : ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10) *
        ((m + 7) ^ 13 + 1 -
          ((m + 7) ^ 12 + 2 * (m + 7) ^ 11 + 3 * (m + 7) ^ 10 + 2 * (m + 7) ^ 9)) ≤
        Bz * ((m + 7) ^ 13 + 1 - Bz) :=
      mul_le_mul hBz_low hrem_ge hrem_pos.le hBz_pos.le
    have hquad' : ((m + 7) ^ 12 * (m + 7) + 1) * Bz < Bz ^ 2 + ((m + 7) ^ 12) ^ 2 * (m + 7) :=
      hquad
    have hid : ((m + 7) ^ 12 * (m + 7) + 1) * Bz - Bz ^ 2 = Bz * ((m + 7) ^ 13 + 1 - Bz) := by
      ring
    have hpow25 : ((m + 7) ^ 12) ^ 2 * (m + 7) = (m + 7) ^ 25 := by ring
    linarith
  · -- Case 2: `e < h`, so `p * p^e ≤ q`, `2 ≤ h`, `3 ≤ p`, and `(p, q) ≠ (3, 9)`.
    have he_lt_h : e < h := Nat.lt_of_le_of_ne he_le_h heh
    have h2_le_h : 2 ≤ h := by omega
    have hp_odd : Odd p := by
      rcases hq with hq7' | ⟨_, hq_odd⟩
      · have h7 : p ^ h = 7 := hh.symm.trans hq7'
        have hp3' : 3 ≤ p := by
          have := hp.two_le
          by_contra hlt
          have hp2 : p = 2 := by omega
          rw [hp2] at h7
          have hdvd : 2 ∣ 2 ^ h := dvd_pow_self 2 (by omega : h ≠ 0)
          rw [h7] at hdvd
          omega
        have h9 : 9 ≤ p ^ h := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3' 2
            _ ≤ p ^ h := Nat.pow_le_pow_right hp.pos h2_le_h
        omega
      · exact hq_odd.of_dvd_nat (hh ▸ dvd_pow_self p (by omega))
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      have hp_ne2 : p ≠ 2 := fun h2 ↦
        Nat.not_odd_iff_even.mpr (by rw [h2]; exact even_two) hp_odd
      omega
    have hnot_3_9 : ¬ (p = 3 ∧ Nat.card F = 9) := by
      rintro ⟨hp3_eq, hq9⟩
      rcases hq with hq7' | ⟨hq_gt9, _⟩ <;> omega
    have hps_le_q : p * p ^ e ≤ Nat.card F := by
      rw [hh, ← pow_succ']
      exact Nat.pow_le_pow_right hp.pos (by omega)
    rw [hcardL] at hlow
    have hlow_mul : p * Nat.card F ^ 12 ≤
        (Nat.card F + 2 * p) * ((bSet F L 4).ncard - (Nat.card F ^ 12 + 1)) := by
      have h1 : p * ((p ^ e + 2) * ((bSet F L 4).ncard - (Nat.card F ^ 12 + 1))) ≤
          (Nat.card F + 2 * p) * ((bSet F L 4).ncard - (Nat.card F ^ 12 + 1)) := by
        have hcoeff : p * (p ^ e + 2) ≤ Nat.card F + 2 * p := by linarith
        have hm := Nat.mul_le_mul_right ((bSet F L 4).ncard - (Nat.card F ^ 12 + 1)) hcoeff
        rwa [Nat.mul_assoc] at hm
      exact le_trans (Nat.mul_le_mul_left p hlow) h1
    have hint := ncard_bSet_four_int_eq (F := F) (L := L) hdeg
    have hge_line : Nat.card F ^ 12 + 1 ≤ (bSet F L 4).ncard := by
      rw [← hcardL]; exact hgt_line.le
    zify [hge_line] at hlow_mul
    rw [hint] at hlow_mul
    have hcases : (p = 3 ∧ 27 ≤ Nat.card F) ∨ (5 ≤ p ∧ 25 ≤ Nat.card F) := by
      by_cases hp_eq3 : p = 3
      · left; refine ⟨hp_eq3, ?_⟩
        have h3_le_h : 3 ≤ h := by
          by_contra hh_lt3
          have hh2 : h = 2 := by omega
          apply hnot_3_9
          exact ⟨hp_eq3, by rw [hh, hp_eq3, hh2]; norm_num⟩
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ p ^ 3 := by rw [hp_eq3]
          _ ≤ p ^ h := Nat.pow_le_pow_right hp.pos h3_le_h
          _ = Nat.card F := hh.symm
      · right
        have hp5 : 5 ≤ p := by
          have hp_ne4 : p ≠ 4 := fun h4 ↦
            Nat.not_odd_iff_even.mpr (by rw [h4]; decide) hp_odd
          omega
        refine ⟨hp5, ?_⟩
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
          _ ≤ p ^ h := Nat.pow_le_pow_right hp.pos h2_le_h
          _ = Nat.card F := hh.symm
    rcases hcases with ⟨hp_eq3, hq27⟩ | ⟨hp5, hq25⟩
    · obtain ⟨m, hm₀, hm⟩ : ∃ m : ℤ, 0 ≤ m ∧ (Nat.card F : ℤ) = m + 27 :=
        ⟨(Nat.card F : ℤ) - 27, by omega, by ring⟩
      have hp3z : (p : ℤ) = 3 := by exact_mod_cast hp_eq3
      rw [hp3z, hm] at hlow_mul
      have hpos : 0 < 3 * (m + 27) ^ 12 - ((m + 27) + 2 * 3) *
          (((m + 27) ^ 12 + 2 * (m + 27) ^ 11 + 3 * (m + 27) ^ 10 + 2 * (m + 27) ^ 9 -
            (m + 27) ^ 8 - 4 * (m + 27) ^ 7 - 3 * (m + 27) ^ 6 - (m + 27) ^ 5 +
            2 * (m + 27) ^ 4 + 2 * (m + 27) ^ 3 - (m + 27) + 1) -
            ((m + 27) ^ 12 + 1)) := by
        have hid : 3 * (m + 27) ^ 12 - ((m + 27) + 2 * 3) *
            (((m + 27) ^ 12 + 2 * (m + 27) ^ 11 + 3 * (m + 27) ^ 10 + 2 * (m + 27) ^ 9 -
              (m + 27) ^ 8 - 4 * (m + 27) ^ 7 - 3 * (m + 27) ^ 6 - (m + 27) ^ 5 +
              2 * (m + 27) ^ 4 + 2 * (m + 27) ^ 3 - (m + 27) + 1) -
              ((m + 27) ^ 12 + 1)) =
            m ^ 12 + 309 * m ^ 11 + 43639 * m ^ 10 + 3723424 * m ^ 9 + 213689107 * m ^ 8 +
            8686175697 * m ^ 7 + 256288576276 * m ^ 6 + 5526732118405 * m ^ 5 +
            86377209381769 * m ^ 4 + 953164064794470 * m ^ 3 + 7039484676184258 * m ^ 2 +
            31184521677944619 * m + 62510136720049170 := by ring
        rw [hid]; positivity
      linarith
    · obtain ⟨k, hk₀, hk⟩ : ∃ k : ℤ, 0 ≤ k ∧ (p : ℤ) = k + 5 :=
        ⟨(p : ℤ) - 5, by omega, by ring⟩
      obtain ⟨m, hm₀, hm⟩ : ∃ m : ℤ, 0 ≤ m ∧ (Nat.card F : ℤ) = m + 25 :=
        ⟨(Nat.card F : ℤ) - 25, by omega, by ring⟩
      rw [hk, hm] at hlow_mul
      have hpos : 0 < (k + 5) * (m + 25) ^ 12 - ((m + 25) + 2 * (k + 5)) *
          (((m + 25) ^ 12 + 2 * (m + 25) ^ 11 + 3 * (m + 25) ^ 10 + 2 * (m + 25) ^ 9 -
            (m + 25) ^ 8 - 4 * (m + 25) ^ 7 - 3 * (m + 25) ^ 6 - (m + 25) ^ 5 +
            2 * (m + 25) ^ 4 + 2 * (m + 25) ^ 3 - (m + 25) + 1) -
            ((m + 25) ^ 12 + 1)) := by
        have hid : (k + 5) * (m + 25) ^ 12 - ((m + 25) + 2 * (k + 5)) *
            (((m + 25) ^ 12 + 2 * (m + 25) ^ 11 + 3 * (m + 25) ^ 10 + 2 * (m + 25) ^ 9 -
              (m + 25) ^ 8 - 4 * (m + 25) ^ 7 - 3 * (m + 25) ^ 6 - (m + 25) ^ 5 +
              2 * (m + 25) ^ 4 + 2 * (m + 25) ^ 3 - (m + 25) + 1) -
              ((m + 25) ^ 12 + 1)) =
            k * (m ^ 12 + 296 * m ^ 11 + 40144 * m ^ 10 + 3298496 * m ^ 9 +
              182877227 * m ^ 8 + 7207410408 * m ^ 7 + 207041661406 * m ^ 6 +
              4367851855902 * m ^ 5 + 67161885290871 * m ^ 4 + 734050033137096 * m ^ 3 +
              5412954801078450 * m ^ 2 + 24179799183336252 * m + 49480793719078175) +
            (3 * m ^ 12 + 877 * m ^ 11 + 117393 * m ^ 10 + 9513856 * m ^ 9 +
              519876989 * m ^ 8 + 20177856593 * m ^ 7 + 570338596306 * m ^ 6 +
              11828042506533 * m ^ 5 + 178603736697853 * m ^ 4 + 1914810255829030 * m ^ 3 +
              13833362760931626 * m ^ 2 + 60456691527884435 * m + 120855830391485250) := by
          ring
        rw [hid]; positivity
      linarith

end NonBlockingProposition

section CitedPlanarBlockingResults

/-- **Cited Result (`Res:Essential`, `main.tex:354-358`, `[Sző97, §3]`)**: a `2`-blocking set `B`
in a finite projective plane `ℙ K V` (`Module.finrank K V = 3`) with `B.ncard ≤ 2 * Nat.card K`
contains a unique minimal `2`-blocking set, namely `{p ∈ B | IsEssentialPoint 2 B p}`. -/
theorem res_essential {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hblk : IsBlockingSet 2 B) (hcard : B.ncard ≤ 2 * Nat.card K) :
    IsMinimalBlockingSet 2 {p ∈ B | IsEssentialPoint 2 B p} ∧
      ∀ B' : Set (ℙ K V), B' ⊆ B → IsMinimalBlockingSet 2 B' →
        B' = {p ∈ B | IsEssentialPoint 2 B p} :=
  exists_unique_minimal_blockingSet_of_ncard_le_two_mul hdim hblk hcard

/-- **Cited Result (`Res:Mod`, `main.tex:360-364`, `[Sző97, Corollary 4.8]`)**: every projective
line meets a small minimal `2`-blocking set `B` in `ℙ K V` (`Module.finrank K V = 3`) in
`1 [MOD ringChar K]` points. -/
theorem res_mod {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hmin : IsMinimalBlockingSet 2 B) (hsmall : 2 * B.ncard < 3 * (Nat.card K + 1))
    (L : Projectivization.Subspace K V) (hL : Module.finrank K L.submodule = 2) :
    ((L : Set (ℙ K V)) ∩ B).ncard ≡ 1 [MOD ringChar K] :=
  line_inter_ncard_modEq_one_of_small_minimal hdim hmin hsmall L hL

/-- **Cited Result (`res:interval`, `main.tex:366-376`, `[Sző97, Theorem 5.6]`)**: size interval
bounds for a small minimal non-trivial `2`-blocking set `B` in `ℙ K V` (`Module.finrank K V = 3`),
with explicit discriminant guard `4 * q^2 * p^e ≤ (q * p^e + 1)^2` on the radical upper bound
(see `README.md#formalization-notes` and `baer_subplane_four_counterexample_radical`). -/
theorem res_interval {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hmin : IsMinimalBlockingSet 2 B) (hsmall : 2 * B.ncard < 3 * (Nat.card K + 1))
    (hgt : Nat.card K + 1 < B.ncard) :
    ∃ e : ℕ, 1 ≤ e ∧
      (∀ L : Projectivization.Subspace K V, Module.finrank K L.submodule = 2 →
        ringChar K ^ e ∣ ((L : Set (ℙ K V)) ∩ B).ncard - 1) ∧
      Nat.card K ≤ (ringChar K ^ e + 2) * (B.ncard - (Nat.card K + 1)) ∧
      (Nat.card K * ringChar K ^ e + 1) * B.ncard <
        B.ncard ^ 2 + Nat.card K ^ 2 * ringChar K ^ e ∧
      (4 * Nat.card K ^ 2 * ringChar K ^ e ≤ (Nat.card K * ringChar K ^ e + 1) ^ 2 →
        2 * (B.ncard : ℝ) ≤ (Nat.card K * ringChar K ^ e + 1 : ℝ) -
          Real.sqrt ((Nat.card K * ringChar K ^ e + 1 : ℝ) ^ 2 -
            4 * (Nat.card K : ℝ) ^ 2 * (ringChar K ^ e : ℝ))) :=
  exists_pow_small_minimal_blockingSet_bounds hdim hmin hsmall hgt

/-- **Counterexample to unguarded radical bound in `res:interval`
(`README.md#formalization-notes`)**: the Baer
subplane `PG(2, 2) ⊂ PG(2, 4)` (`B.ncard = 7` in `ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2)`)
satisfies all hypotheses of `res:interval` and the quadratic bound at `e = 1`, while violating the
radical upper bound for every `e ≥ 1`. -/
theorem baer_subplane_four_counterexample_radical :
    ∃ U : Submodule (ZMod 2) (Fin 3 → GaloisField 2 2),
      IsSubgeometry (GaloisField 2 2) U ∧
      IsMinimalBlockingSet 2 (linearSet (GaloisField 2 2) U) ∧
      2 * (linearSet (GaloisField 2 2) U).ncard <
        3 * (Nat.card (GaloisField 2 2) + 1) ∧
      Nat.card (GaloisField 2 2) + 1 <
        (linearSet (GaloisField 2 2) U).ncard ∧
      (Nat.card (GaloisField 2 2) * ringChar (GaloisField 2 2) ^ 1 + 1) *
          (linearSet (GaloisField 2 2) U).ncard <
        (linearSet (GaloisField 2 2) U).ncard ^ 2 +
          Nat.card (GaloisField 2 2) ^ 2 * ringChar (GaloisField 2 2) ^ 1 ∧
      ∀ e : ℕ, 1 ≤ e →
        ¬ (2 * ((linearSet (GaloisField 2 2) U).ncard : ℝ) ≤
            (Nat.card (GaloisField 2 2) * ringChar (GaloisField 2 2) ^ e + 1 : ℝ) -
              Real.sqrt ((Nat.card (GaloisField 2 2) *
                  ringChar (GaloisField 2 2) ^ e + 1 : ℝ) ^ 2 -
                4 * (Nat.card (GaloisField 2 2) : ℝ) ^ 2 *
                  (ringChar (GaloisField 2 2) ^ e : ℝ))) :=
  exists_baer_subplane_four_counterexample_radical

end CitedPlanarBlockingResults

end Papers.arxiv_2511_15372
