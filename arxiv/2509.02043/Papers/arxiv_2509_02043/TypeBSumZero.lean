module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043, https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02043.BoxCounting
public import Papers.arxiv_2509_02043.ShiArrangement
public import Papers.arxiv_2509_02043.TypeBBasic
public import Papers.arxiv_2509_02043.TypeCPairDiff

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Type B Sum-Zero-Hyperplane Restriction of the Shi Arrangement

Formalizes the characteristic quasi-polynomials of the `{x_i + x_j = 0}` restriction and deletion
of the type `B` Shi arrangement `B_m` for `i < j` (Higashitani–Nakashima 2024, Theorem 1.3,
recalled in Theorem 1.5 of Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, and Satoshi
Ono, *Characteristic quasi-polynomials of deletions of Shi arrangements of type C and type D*,
`arXiv:2509.02043`), under standard Lean axioms. For `i.1 = 0` (`i = 1` in 1-based indexing) and
odd `q`, the `ℕ`-valued formula simplifies `(q - 2 * m + 1) ^ (j.1 - 0) * (1 - (q - 2 * m + 1) ^
(-1))` to `(q - 2 * m) ^ (m - j.1) * (q - 2 * m + 1) ^ (j.1 - 1)`.

## Main declarations

- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeB_sumHyp_zero`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeB_erase_sumHyp_zero`: restriction and deletion
  formulas for `B_m` on `{x_i + x_j = 0}`.

## Source correspondence

- `main.tex` lines 184–207 (`\label{typeB}`, recalling `[HN2024]`
  Theorem 1.3): lines 195–199 for `{x_i + x_j = 0}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

open Finset

/-! ### 1. Hyperplane distinctness, boundary, half-modulus, and counting helpers -/

private lemma coordHyp_ne_sumHyp {m : ℕ} (k : Fin m) {i j : Fin m} (hij : i < j)
    (c₁ c₂ : ℤ) : coordHyp k c₁ ≠ sumHyp i j c₂ := by
  intro h; rw [coordHyp_def, sumHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, _⟩ | ⟨hα, _⟩ <;>
    have hvi := LinearMap.congr_fun hα (Pi.single i (1 : ℤ)) <;>
    have hvj := LinearMap.congr_fun hα (Pi.single j (1 : ℤ)) <;>
    simp only [LinearMap.proj_apply, LinearMap.neg_apply, LinearMap.add_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hij.ne, Pi.single_eq_of_ne hij.ne'] at hvi hvj <;>
    (by_cases hki : k = i
     · subst hki; simp_all [hij.ne]
     · simp_all)

private lemma mem_modHypRestrictionSet_shiTypeB_sumHyp_zero_iff {m q : ℕ} {i j : Fin m}
    (hij : i < j) (x : Fin m → ZMod q) :
    x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 0) q ↔
      x i + x j = 0 ∧ (∀ s : Fin m, x s ≠ 0 ∧ x s ≠ 1) ∧
      (∀ a b : Fin m, a < b →
        x a - x b ≠ 0 ∧ x a - x b ≠ 1 ∧ ((a ≠ i ∨ b ≠ j) → x a + x b ≠ 0) ∧ x a + x b ≠ 1) := by
  have hD {a b : Fin m} (hab : a < b) {H}
      (hH : H = diffHyp a b 0 ∨ H = diffHyp a b 1 ∨ H = sumHyp a b 0 ∨ H = sumHyp a b 1) :
      H ∈ shiTypeB m := mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, hH⟩))
  have hmem := hD hij (Or.inr (Or.inr (Or.inl rfl)))
  rw [mem_modHypRestrictionSet_iff_of_irred
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hmem hH' hne)]
  simp only [mem_modHyperplaneSet_sumHyp, Int.cast_zero]
  refine ⟨fun ⟨hxij, hall⟩ ↦ ⟨hxij, fun s ↦ ⟨?_, ?_⟩, fun a b hab ↦ ⟨?_, ?_, fun hne ↦ ?_, ?_⟩⟩,
    fun ⟨hxij, h1, hpair⟩ ↦ ⟨hxij, fun H' hH' hne ↦ ?_⟩⟩
  · simpa using hall (coordHyp s 0) (mem_shiTypeB_iff.mpr (Or.inl ⟨s, Or.inl rfl⟩))
      (coordHyp_ne_sumHyp s hij 0 0)
  · simpa using hall (coordHyp s 1) (mem_shiTypeB_iff.mpr (Or.inl ⟨s, Or.inr rfl⟩))
      (coordHyp_ne_sumHyp s hij 1 0)
  · simpa using hall (diffHyp a b 0) (hD hab (Or.inl rfl)) (shiPair_diffHyp_ne_sumHyp hab hij 0 0)
  · simpa using hall (diffHyp a b 1) (hD hab (Or.inr (Or.inl rfl)))
      (shiPair_diffHyp_ne_sumHyp hab hij 1 0)
  · simpa using hall (sumHyp a b 0) (hD hab (Or.inr (Or.inr (Or.inl rfl))))
      (by rw [ne_eq, shiPair_sumHyp_eq_sumHyp_iff hab hij]; tauto)
  · simpa using hall (sumHyp a b 1) (hD hab (Or.inr (Or.inr (Or.inr rfl))))
      (by rw [ne_eq, shiPair_sumHyp_eq_sumHyp_iff hab hij]; simp)
  · rcases mem_shiTypeB_iff.mp hH' with ⟨s, rfl | rfl⟩ | hD
    · simpa using (h1 s).1
    · simpa using (h1 s).2
    · obtain ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD
      · simpa using (hpair a b hab).1
      · simpa using (hpair a b hab).2.1
      · simpa using (hpair a b hab).2.2.1
          (by by_contra h'; push Not at h'; exact hne (by simp [h']))
      · simpa using (hpair a b hab).2.2.2

private abbrev SumZeroCoreSet (n q : ℕ) (i j : Fin n) (cHalf : Prop) (P_T : Fin n → Prop) :=
  {y : Fin n → ZMod q //
    y i + y j = 0 ∧ (∀ s : Fin n, y s ≠ 0 ∧ y s ≠ 1 ∧ 2 * y s ≠ 0) ∧
    (∀ a b : Fin n, a < b →
      y a - y b ≠ 0 ∧ y a - y b ≠ 1 ∧ ((a ≠ i ∨ b ≠ j) → y a + y b ≠ 0) ∧ y a + y b ≠ 1) ∧
    (cHalf → ∀ s : Fin n, y s + halfMod q ≠ 1 ∧ (P_T s → halfMod q - y s ≠ 1))}

private lemma three_le_of_distinct {m : ℕ} {i j k : Fin m} (hij : i < j) (hki : k ≠ i)
    (hkj : k ≠ j) : 3 ≤ m := by
  have h := Finset.card_le_univ ({i, j, k} : Finset (Fin m))
  rwa [card_insert_of_notMem (by simp [hij.ne, hki.symm]), card_pair hkj.symm,
    Fintype.card_fin] at h

private lemma circleVal_symm {q : ℕ} (hq0 : 0 < q) {z : ZMod q} (hz : 2 * z ≠ 0) :
    circleVal q ((circleEquiv q hq0).symm ⟨z, hz⟩) = z := by
  rw [← circleEquiv_apply q hq0]
  exact congrArg Subtype.val ((circleEquiv q hq0).apply_symm_apply ⟨z, hz⟩)

private lemma neg_circleVal (q : ℕ) (p : Fin ((q - 1) / 2) × Bool) :
    -circleVal q p = circleVal q (p.1, !p.2) := by
  rcases p with ⟨c, (_ | _)⟩ <;> simp [circleVal_def]

private lemma circleVal_typeB_conds {q : ℕ} (hq : 3 ≤ q) (p : Fin ((q - 1) / 2) × Bool) :
    (circleVal q p ≠ 0 ∧ circleVal q p ≠ 1 ∧ 2 * circleVal q p ≠ 0) ↔
      ¬ (p.1.1 = 0 ∧ p.2 = true) :=
  ⟨fun h hp ↦ h.2.1 ((circleVal_eq_one_iff hq).mpr hp), fun h ↦
    ⟨fun h0 ↦ two_mul_circleVal_ne_zero (by omega) p (by rw [h0, mul_zero]),
      fun h1 ↦ h ((circleVal_eq_one_iff hq).mp h1), two_mul_circleVal_ne_zero (by omega) p⟩⟩

private lemma halfMod_add_circleVal_eq_one_iff_last {q : ℕ} (he : Even q) (hq : 4 ≤ q)
    {p : Fin ((q - 1) / 2) × Bool} :
    circleVal q p + halfMod q = 1 ↔ p.1.1 = (q - 1) / 2 - 1 ∧ p.2 = false := by
  have := p.1.2; rw [add_comm, halfMod_def, halfMod_add_circleVal_eq_one_iff he hq]
  exact and_congr_left fun _ ↦ by omega

private lemma halfMod_sub_circleVal_eq_one_iff_last {q : ℕ} (he : Even q) (hq : 4 ≤ q)
    {p : Fin ((q - 1) / 2) × Bool} :
    halfMod q - circleVal q p = 1 ↔ p.1.1 = (q - 1) / 2 - 1 ∧ p.2 = true := by
  have := p.1.2; rw [halfMod_def, halfMod_sub_circleVal_eq_one_iff he hq]
  exact and_congr_left fun _ ↦ by omega

private lemma circleVal_halfMod_conds {q : ℕ} (he : Even q) (hq : 4 ≤ q)
    {p : Fin ((q - 1) / 2) × Bool} {P : Prop} :
    (circleVal q p + halfMod q ≠ 1 ∧ (P → halfMod q - circleVal q p ≠ 1)) ↔
      ¬ (p.1.1 = (q - 1) / 2 - 1 ∧ p.2 = false) ∧
      (P → ¬ (p.1.1 = (q - 1) / 2 - 1 ∧ p.2 = true)) := by
  rw [ne_eq, halfMod_add_circleVal_eq_one_iff_last he hq,
    ne_eq, halfMod_sub_circleVal_eq_one_iff_last he hq]

private lemma sumHyp_zero_after_j_iff {m q : ℕ} {i j : Fin m} (hij : i < j) (hq2 : 2 ≤ q)
    (hL : Fintype.card {s : Fin m // s ≠ j} ≤ (q - 1) / 2)
    (box : {s : Fin m // s ≠ j} →
      Fin ((q - 1) / 2 - Fintype.card {s : Fin m // s ≠ j} + 1) × Bool)
    (hA : ∀ s : {s : Fin m // s ≠ j}, i < s.1 → box s ≠ box ⟨i, hij.ne⟩) :
    (∀ s : {s : Fin m // s ≠ j}, j < s.1 →
      circleVal q (((boxEquiv hL box).1 ⟨i, hij.ne⟩).1, !((boxEquiv hL box).1 ⟨i, hij.ne⟩).2) -
        circleVal q ((boxEquiv hL box).1 s) ≠ 1) ↔
    (∀ s : {s : Fin m // s ≠ j}, j < s.1 →
      box s ≠ ((box ⟨i, hij.ne⟩).1, !(box ⟨i, hij.ne⟩).2)) := by
  let i₀ : {s : Fin m // s ≠ j} := ⟨i, hij.ne⟩
  have hvalid := (isValidColConfig_def _ _).mp (boxEquiv hL box).2
  let p₀ : Fin ((q - 1) / 2) × Bool :=
    (((boxEquiv hL box).1 i₀).1, !((boxEquiv hL box).1 i₀).2)
  have hle_col : ∀ {a b : {s : Fin m // s ≠ j}},
      colBefore box a b → (box a).1.1 ≤ (box b).1.1 := fun hcb ↦ by
    rw [colBefore_def] at hcb
    rcases hcb with hlt | ⟨heq', _⟩ <;> [exact Nat.le_of_lt hlt; exact (congrArg Fin.val heq').le]
  refine ⟨fun hcol s hjs heq ↦ ?_, fun hbox s hjs h1 ↦ ?_⟩
  · let T := univ.filter fun u : {s : Fin m // s ≠ j} ↦ j < u.1 ∧ box u = ((box i₀).1, !(box i₀).2)
    obtain ⟨u, huT, hmax⟩ := exists_max_image T id ⟨s, mem_filter.mpr ⟨mem_univ _, hjs, heq⟩⟩
    obtain ⟨hju, hbu⟩ := (mem_filter.mp huT).2
    have hcolne : p₀.1 ≠ ((boxEquiv hL box).1 u).1 :=
      hvalid.1 i₀ u (fun h ↦ (lt_trans hij hju).ne (congrArg Subtype.val h))
    refine hcol u hju ((circleVal_sub_eq_one_iff_of_col_ne hq2 hcolne).mpr ?_)
    have hbu1 : (box u).1 = (box i₀).1 := by rw [hbu]
    have hno_between (a b : {s : Fin m // s ≠ j})
        (ha : (box a).1 = (box i₀).1 ∧ (box a).2 = true)
        (hb : (box b).1 = (box i₀).1 ∧ (box b).2 = false)
        (hmaxa : ∀ c, box c = box a → ¬ a < c) (hmaxb : ∀ c, box c = box b → ¬ b < c) :
        ∀ c, ¬ (colBefore box a c ∧ colBefore box c b) := fun c ⟨hac, hcb⟩ ↦ by
      have hbc1 : (box c).1 = (box i₀).1 :=
        Fin.ext (by have := hle_col hac; have := hle_col hcb; omega)
      rw [colBefore_def] at hac hcb; cases hc2 : (box c).2
      · rcases hcb with hlt | ⟨_, ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hlt⟩⟩ <;>
          first | exact lt_irrefl _ (hb.1 ▸ hbc1 ▸ hlt) | exact Bool.noConfusion (hc2.symm.trans h)
                | exact hmaxb c (Prod.ext (hbc1.trans hb.1.symm) (hc2.trans hb.2.symm)) hlt
      · rcases hac with hlt | ⟨_, ⟨_, h⟩ | ⟨_, _, hlt⟩ | ⟨h, _, _⟩⟩ <;>
          first | exact lt_irrefl _ (ha.1 ▸ hbc1 ▸ hlt) | exact Bool.noConfusion (hc2.symm.trans h)
                | exact Bool.noConfusion (ha.2.symm.trans h)
                | exact hmaxa c (Prod.ext (hbc1.trans ha.1.symm) (hc2.trans ha.2.symm)) hlt
    have hmaxu : ∀ c, box c = box u → ¬ u < c := fun c hc huc ↦
      not_le_of_gt huc (hmax c (mem_filter.mpr ⟨mem_univ _, lt_trans hju huc, hc.trans hbu⟩))
    have hmaxi : ∀ c, box c = box i₀ → ¬ i₀ < c := fun c hc hic ↦ hA c hic hc
    cases hi2 : (box i₀).2
    · refine Or.inl ⟨by simp [p₀, hi2], by simp [hbu, hi2],
        (boxEquiv_col_succ_iff hL box u i₀).mpr ⟨by rw [hbu1], (colBefore_def box u i₀).mpr
          (Or.inr ⟨by rw [hbu1], Or.inl ⟨by simp [hbu, hi2], hi2⟩⟩),
          hno_between u i₀ ⟨hbu1, by simp [hbu, hi2]⟩ ⟨rfl, hi2⟩ hmaxu hmaxi⟩⟩
    · refine Or.inr ⟨by simp [p₀, hi2], by simp [hbu, hi2],
        (boxEquiv_col_succ_iff hL box i₀ u).mpr ⟨by rw [hbu1], (colBefore_def box i₀ u).mpr
          (Or.inr ⟨by rw [hbu1], Or.inl ⟨hi2, by simp [hbu, hi2]⟩⟩),
          hno_between i₀ u ⟨rfl, hi2⟩ ⟨hbu1, by simp [hbu, hi2]⟩ hmaxi hmaxu⟩⟩
  · rw [circleVal_sub_eq_one_iff_of_col_ne hq2 (p₁ := p₀)
        (hvalid.1 i₀ s fun h ↦ (lt_trans hij hjs).ne (congrArg Subtype.val h))] at h1
    rcases h1 with ⟨hi, hs, hsucc⟩ | ⟨hi, hs, hsucc⟩ <;>
      [have hblk := ((boxEquiv_col_succ_iff hL box s i₀).mp hsucc).1;
       have hblk := ((boxEquiv_col_succ_iff hL box i₀ s).mp hsucc).1.symm] <;>
    · dsimp only [p₀] at hi; rw [boxEquiv_side] at hs hi
      exact hbox s hjs (Prod.ext hblk (by cases hb : (box i₀).2 <;> simp_all))

private lemma sigma_subtype_pi_ext {A B C : Type} {P : A → B → C → Prop}
    {Q : (a : A) → ((b : B) → {c : C // P a b c}) → Prop} {a₁ a₂ : A} (ha : a₁ = a₂)
    {g₁ : {f : (b : B) → {c : C // P a₁ b c} // Q a₁ f}}
    {g₂ : {f : (b : B) → {c : C // P a₂ b c} // Q a₂ f}} (hf : ∀ b, (g₁.1 b).1 = (g₂.1 b).1) :
    (⟨a₁, g₁⟩ : Σ a, {f : (b : B) → {c : C // P a b c} // Q a f}) = ⟨a₂, g₂⟩ := by
  subst ha; congr 1; apply Subtype.ext; funext b; exact Subtype.ext (hf b)

private lemma natCard_sigma_const {A : Type*} {B : A → Type*} [Finite A] [∀ a, Finite (B a)]
    {c : ℕ} (hc : ∀ a, Nat.card (B a) = c) : Nat.card (Σ a, B a) = Nat.card A * c := by
  have := Fintype.ofFinite A; have : ∀ a, Fintype (B a) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_sigma, sum_congr rfl (fun a _ ↦ hc a), sum_const, card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul]

private lemma natCard_sigma_add_compl {A : Type*} {B : A → Type*} [Finite A] [∀ a, Finite (B a)]
    (a₀ : A) {c : ℕ} (hc : ∀ a ≠ a₀, Nat.card (B a) = c) :
    Nat.card (Σ a, B a) = Nat.card (B a₀) + (Nat.card A - 1) * c := by
  have := Classical.decEq A; have := Fintype.ofFinite A
  have : ∀ a, Fintype (B a) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_sigma, ← add_sum_erase univ _ (mem_univ a₀),
    sum_congr rfl (fun a ha ↦ hc a (mem_erase.mp ha).1), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

private lemma natCard_avoid3 {U : Type*} [Finite U] {u₁ u₂ u₃ : U}
    (P₁ P₂ P₃ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃]
    (h12 : P₁ → P₂ → u₁ ≠ u₂) (h13 : P₁ → P₃ → u₁ ≠ u₃) (h23 : P₂ → P₃ → u₂ ≠ u₃) :
    Nat.card {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂) ∧ (P₃ → u ≠ u₃)} =
      Nat.card U - ((if P₁ then 1 else 0) + (if P₂ then 1 else 0) + if P₃ then 1 else 0) := by
  have := Classical.decEq U; have := Fintype.ofFinite U
  let S (P : Prop) [Decidable P] (u : U) : Finset U := if P then {u} else ∅
  have hS (P : Prop) [Decidable P] (u : U) : (S P u).card = if P then 1 else 0 := by
    dsimp only [S]; split_ifs <;> simp
  have hd {P Q : Prop} [Decidable P] [Decidable Q] {a b : U}
      (hab : P → Q → a ≠ b) : Disjoint (S P a) (S Q b) :=
    disjoint_left.mpr fun x hx hy ↦ by dsimp only [S] at hx hy; split_ifs at hx hy <;> simp_all
  have heq : {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂) ∧ (P₃ → u ≠ u₃)} ≃
      {u : U // u ∉ S P₁ u₁ ∪ S P₂ u₂ ∪ S P₃ u₃} := Equiv.subtypeEquivRight fun u ↦ by
    dsimp only [S]; by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;> simp [h1, h2, h3]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_coe, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd h13, hd h23⟩),
    card_union_of_disjoint (hd h12), hS, hS, hS, Nat.card_eq_fintype_card]

private lemma natCard_avoid2 {U : Type*} [Finite U] {u₁ u₂ : U}
    (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂] (h12 : P₁ → P₂ → u₁ ≠ u₂) :
    Nat.card {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂)} =
      Nat.card U - ((if P₁ then 1 else 0) + if P₂ then 1 else 0) := by
  simpa using (Nat.card_congr (Equiv.subtypeEquivRight fun (_ : U) ↦ by simp :
    _ ≃ {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂) ∧ (False → u ≠ u₂)})).trans
    (natCard_avoid3 P₁ P₂ False h12 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim))

private lemma sum_split_three_regions {m : ℕ} {i j : Fin m} (hij : i < j) (f : Fin m → ℕ) :
    ∑ k ∈ univ.filter (fun k : Fin m ↦ k ≠ i ∧ k ≠ j), f k =
      (∑ t : Fin i.1, f ⟨t.1, by have := t.2; have := i.2; omega⟩) +
      (∑ t : Fin (j.1 - i.1 - 1), f ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) +
      (∑ t : Fin (m - j.1 - 1), f ⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) := by
  classical
  let Seg (a b : ℕ) := univ.filter fun k : Fin m ↦ a ≤ k.1 ∧ k.1 < b
  have hbij (a d b : ℕ) (hdb : a + d = b) (hbm : b ≤ m) :
      ∑ k ∈ Seg a b, f k = ∑ t : Fin d, f ⟨a + t.1, by have := t.2; omega⟩ :=
    sum_bij (fun k hk ↦ ⟨k.1 - a, by have := (mem_filter.mp hk).2; omega⟩)
      (fun _ _ ↦ mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ Fin.ext (by
        have := (mem_filter.mp hk₁).2; have := (mem_filter.mp hk₂).2
        have := congrArg Fin.val heq; dsimp only at this; omega))
      (fun t _ ↦ ⟨⟨a + t.1, by have := t.2; omega⟩, mem_filter.mpr
        ⟨mem_univ _, Nat.le_add_right _ _, by dsimp only; have := t.2; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun k hk ↦ congrArg f (Fin.ext (by have := (mem_filter.mp hk).2; dsimp only; omega)))
  have h1 := hbij 0 i.1 i.1 (Nat.zero_add _) i.2.le; simp only [Nat.zero_add] at h1
  rw [show (univ.filter fun k : Fin m ↦ k ≠ i ∧ k ≠ j) =
        Seg 0 i.1 ∪ Seg (i.1 + 1) j.1 ∪ Seg (j.1 + 1) m by
      ext k; simp only [Seg, mem_filter, mem_univ, true_and, mem_union]; have := hij; omega,
    sum_union (disjoint_union_left.mpr
      ⟨disjoint_filter.mpr fun _ _ h1 h3 ↦ by have := hij; omega,
       disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega⟩),
    sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega), h1,
    hbij (i.1 + 1) (j.1 - i.1 - 1) j.1 (by have := hij; omega) j.2.le,
    hbij (j.1 + 1) (m - j.1 - 1) m (by have := j.2; omega) le_rfl]

private lemma prod_filter_split_cut {n : ℕ} {i j : Fin n} (hij : i < j) (cut : ℕ)
    (vLT1 vLT2 vM1 vM2 vGT1 vGT2 : ℕ) (f : {s : Fin n // s ≠ i ∧ s ≠ j} → ℕ)
    (h1 : ∀ s, s.1 < i → s.1.1 < cut → f s = vLT1)
    (h2 : ∀ s, s.1 < i → cut ≤ s.1.1 → f s = vLT2)
    (h3 : ∀ s, i < s.1 → s.1 < j → s.1.1 < cut → f s = vM1)
    (h4 : ∀ s, i < s.1 → s.1 < j → cut ≤ s.1.1 → f s = vM2)
    (h5 : ∀ s, j < s.1 → s.1.1 < cut → f s = vGT1)
    (h6 : ∀ s, j < s.1 → cut ≤ s.1.1 → f s = vGT2) :
    ∏ s : {s : Fin n // s ≠ i ∧ s ≠ j}, f s =
      vLT1 ^ min i.1 cut * vLT2 ^ (i.1 - cut) *
      vM1 ^ (min j.1 cut - (i.1 + 1)) * vM2 ^ (j.1 - max (i.1 + 1) cut) *
      vGT1 ^ (min n cut - (j.1 + 1)) * vGT2 ^ (n - max (j.1 + 1) cut) := by
  classical
  let β := {s : Fin n // s ≠ i ∧ s ≠ j}
  let Seg (a b : ℕ) : Finset β := univ.filter fun s : β ↦ a ≤ s.1.1 ∧ s.1.1 < b
  have pSeg (a b v : ℕ) (hbm : b ≤ n) (hr : ∀ r : Fin n, a ≤ r.1 → r.1 < b → r ≠ i ∧ r ≠ j)
      (hf : ∀ s ∈ Seg a b, f s = v) : ∏ s ∈ Seg a b, f s = v ^ (b - a) := by
    have hbij : (Seg a b).card = (Ico a b).card := card_bij (fun s _ ↦ s.1.1)
      (fun s hs ↦ mem_Ico.mpr (mem_filter.mp hs).2) (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h))
      fun t ht ↦ by
        rw [mem_Ico] at ht; have htm : t < n := lt_of_lt_of_le ht.2 hbm
        exact ⟨⟨⟨t, htm⟩, hr ⟨t, htm⟩ ht.1 ht.2⟩, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩
    rw [prod_congr rfl hf, prod_const, hbij, Nat.card_Ico]
  have pSplit (a b v1 v2 : ℕ) (hbm : b ≤ n)
      (hr : ∀ r : Fin n, a ≤ r.1 → r.1 < b → r ≠ i ∧ r ≠ j)
      (hf1 : ∀ s ∈ Seg a (min b cut), f s = v1) (hf2 : ∀ s ∈ Seg (max a cut) b, f s = v2) :
      ∏ s ∈ Seg a b, f s = v1 ^ (min b cut - a) * v2 ^ (b - max a cut) := by
    rw [← prod_filter_mul_prod_filter_not (Seg a b) (fun s : β ↦ s.1.1 < cut),
      show (Seg a b).filter (fun s : β ↦ s.1.1 < cut) = Seg a (min b cut) by
        ext s; simp only [Seg, mem_filter, mem_univ, true_and]; omega,
      show (Seg a b).filter (fun s : β ↦ ¬ s.1.1 < cut) = Seg (max a cut) b by
        ext s; simp only [Seg, mem_filter, mem_univ, true_and]; omega,
      pSeg a (min b cut) v1 (le_trans (min_le_left _ _) hbm) (fun r ha hb ↦
        hr r ha (lt_of_lt_of_le hb (min_le_left _ _))) hf1,
      pSeg (max a cut) b v2 hbm (fun r ha hb ↦ hr r (le_trans (le_max_left _ _) ha) hb) hf2]
  have p1 := pSplit 0 i.1 vLT1 vLT2 i.2.le
    (fun r _ h ↦ ⟨Fin.ne_of_lt h, Fin.ne_of_lt (lt_trans h hij)⟩)
    (fun s hs ↦ by have := (mem_filter.mp hs).2; exact h1 s (by omega) (by omega))
    (fun s hs ↦ by have := (mem_filter.mp hs).2; exact h2 s (by omega) (by omega))
  have p2 := pSplit (i.1 + 1) j.1 vM1 vM2 j.2.le
    (fun r h1 h2 ↦ ⟨Fin.ne_of_gt (Fin.lt_def.mpr h1), Fin.ne_of_lt h2⟩)
    (fun s hs ↦ by have := (mem_filter.mp hs).2; exact h3 s (by omega) (by omega) (by omega))
    (fun s hs ↦ by have := (mem_filter.mp hs).2; exact h4 s (by omega) (by omega) (by omega))
  have p3 := pSplit (j.1 + 1) n vGT1 vGT2 le_rfl
    (fun r h1 _ ↦ ⟨Fin.ne_of_gt (lt_trans hij (Fin.lt_def.mpr h1)),
      Fin.ne_of_gt (Fin.lt_def.mpr h1)⟩)
    (fun s hs ↦ by have := (mem_filter.mp hs).2; exact h5 s (by omega) (by omega))
    (fun s hs ↦ by have := (mem_filter.mp hs).2; exact h6 s (by omega) (by omega))
  simp only [Nat.sub_zero, max_eq_right (Nat.zero_le _)] at p1
  rw [show (univ : Finset β) = Seg 0 i.1 ∪ Seg (i.1 + 1) j.1 ∪ Seg (j.1 + 1) n by
      ext s; simp only [Seg, mem_univ, mem_union, mem_filter, true_and, true_iff]
      have h1 : s.1.1 ≠ i.1 := fun h ↦ s.2.1 (Fin.ext h)
      have h2 : s.1.1 ≠ j.1 := fun h ↦ s.2.2 (Fin.ext h); have := s.1.2; have := hij; omega,
    prod_union (disjoint_union_left.mpr
      ⟨disjoint_filter.mpr fun _ _ h1 h2 ↦ by have := hij; omega,
       disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩),
    prod_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega), p1, p2, p3]; ring

private noncomputable def removeCoord_sumHyp_at_halfMod_equiv {m q : ℕ} {i j k : Fin m}
    (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) (hq : 2 * m + 1 ≤ q) (he : Even q) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 0) q ∧ x k = halfMod q} ≃
    SumZeroCoreSet (m - 1) q ((finRemoveOrderIso k).symm ⟨i, hki.symm⟩)
      ((finRemoveOrderIso k).symm ⟨j, hkj.symm⟩) True (fun r ↦ k.1 ≤ r.1) :=
  let iso := finRemoveOrderIso k
  let i' := iso.symm ⟨i, hki.symm⟩; let j' := iso.symm ⟨j, hkj.symm⟩
  have hq8 : 8 ≤ q := by
    have := three_le_of_distinct hij hki hkj; rcases he with ⟨t, rfl⟩; omega
  have hisoi : (iso i').1 = i := congrArg Subtype.val (iso.apply_symm_apply ⟨i, hki.symm⟩)
  have hisoj : (iso j').1 = j := congrArg Subtype.val (iso.apply_symm_apply ⟨j, hkj.symm⟩)
  have hi_ne (a : Fin (m - 1)) : (iso a).1 ≠ i ↔ a ≠ i' := by
    rw [← hisoi]; exact (Subtype.val_injective.comp iso.injective).ne_iff
  have hj_ne (b : Fin (m - 1)) : (iso b).1 ≠ j ↔ b ≠ j' := by
    rw [← hisoj]; exact (Subtype.val_injective.comp iso.injective).ne_iff
  { toFun := fun ⟨x, hxR, hxk⟩ ↦ by
      have hx := (mem_modHypRestrictionSet_shiTypeB_sumHyp_zero_iff hij x).mp hxR
      let y : Fin (m - 1) → ZMod q := fun r ↦ x (iso r).1
      have hy2 (r : Fin (m - 1)) : 2 * y r ≠ 0 := fun h2 ↦ by
        rcases (two_mul_eq_zero_iff_even he (by omega)).mp h2 with h0 | hh
        · exact (hx.2.1 (iso r).1).1 h0
        · rw [← halfMod_def] at hh; dsimp only [y] at hh
          rcases lt_or_gt_of_ne (iso r).2 with hlt | hlt <;>
            exact (hx.2.2 _ _ hlt).1 (by rw [hh, hxk, sub_self])
      refine ⟨y, by dsimp only [y]; rw [hisoi, hisoj]; exact hx.1,
        fun r ↦ ⟨(hx.2.1 _).1, (hx.2.1 _).2, hy2 r⟩, fun a b hab ↦ ?_, fun _ r ↦ ⟨?_, ?_⟩⟩
      · have hp := hx.2.2 (iso a).1 (iso b).1 (iso.lt_iff_lt.mpr hab)
        exact ⟨hp.1, hp.2.1, fun h ↦ hp.2.2.1 (Or.imp (hi_ne a).mpr (hj_ne b).mpr h), hp.2.2.2⟩
      · rcases lt_or_gt_of_ne (iso r).2 with hlt | hlt
        · exact fun h ↦ (hx.2.2 (iso r).1 k hlt).2.2.2 (by dsimp only [y] at h; rwa [hxk])
        · exact fun h ↦ (hx.2.2 k (iso r).1 hlt).2.2.2 (by dsimp only [y] at h; rwa [hxk, add_comm])
      · exact fun hkr h ↦ (hx.2.2 k (iso r).1 ((finRemoveOrderIso_gt_iff k r).mpr hkr)).2.1
          (by dsimp only [y] at h; rwa [hxk])
    invFun := fun ⟨y, hyij, hy1, hypair, hyh⟩ ↦ by
      let x : Fin m → ZMod q := fun s ↦ if h : s = k then halfMod q else y (iso.symm ⟨s, h⟩)
      have hxs (r : Fin (m - 1)) : x (iso r).1 = y r := by
        simp only [x, (iso r).2, ↓reduceDIte, Subtype.coe_eta, iso.symm_apply_apply]
      have hxk : x k = halfMod q := by simp [x]
      have hk2 : 2 * halfMod q = 0 := by rw [two_mul]; exact halfMod_add_self he (by omega)
      have hnz (r) : y r - halfMod q ≠ 0 := fun h ↦ (hy1 r).2.2 (sub_eq_zero.mp h ▸ hk2)
      have hadd0 (r) : y r + halfMod q ≠ 0 := fun h ↦
        (hy1 r).2.2 (by rw [eq_neg_of_add_eq_zero_left h, neg_halfMod he (by omega)]; exact hk2)
      refine ⟨x, (mem_modHypRestrictionSet_shiTypeB_sumHyp_zero_iff hij x).mpr
          ⟨by rw [← hisoi, ← hisoj, hxs i', hxs j', hyij], fun s ↦ ?_, fun a b hab ↦ ?_⟩, hxk⟩
      · by_cases hsk : s = k
        · subst s; rw [hxk]; exact ⟨halfMod_ne_zero he (by omega), halfMod_ne_one he (by omega)⟩
        · simp only [x, hsk, ↓reduceDIte]; exact ⟨(hy1 _).1, (hy1 _).2.1⟩
      · by_cases hak : a = k
        · subst a; let r := iso.symm ⟨b, hab.ne'⟩
          have hrb : (iso r).1 = b := congrArg Subtype.val (iso.apply_symm_apply _)
          rw [hxk, ← hrb, hxs]; exact ⟨fun h ↦ hnz r (by rw [sub_eq_zero.mp h, sub_self]),
            (hyh trivial r).2 ((finRemoveOrderIso_gt_iff k r).mp (hrb ▸ hab)),
            fun _ ↦ by rw [add_comm]; exact hadd0 r, by rw [add_comm]; exact (hyh trivial r).1⟩
        · by_cases hbk : b = k
          · subst b; let r := iso.symm ⟨a, hak⟩
            have hra : (iso r).1 = a := congrArg Subtype.val (iso.apply_symm_apply _)
            rw [hxk, ← hra, hxs]; exact ⟨hnz r, by
              rw [sub_eq_add_neg, neg_halfMod he (by omega)]; exact (hyh trivial r).1,
              fun _ ↦ hadd0 r, (hyh trivial r).1⟩
          · let a' := iso.symm ⟨a, hak⟩; let b' := iso.symm ⟨b, hbk⟩
            have hp := hypair a' b' (iso.symm.lt_iff_lt.mpr hab)
            have ha'v : (iso a').1 = a := congrArg Subtype.val (iso.apply_symm_apply _)
            have hb'v : (iso b').1 = b := congrArg Subtype.val (iso.apply_symm_apply _)
            simp only [x, hak, hbk, ↓reduceDIte]
            exact ⟨hp.1, hp.2.1, fun h ↦ hp.2.2.1 (Or.imp (fun h' ↦ (hi_ne a').mp (ha'v ▸ h'))
              (fun h' ↦ (hj_ne b').mp (hb'v ▸ h')) h), hp.2.2.2⟩
    left_inv := fun ⟨x, _, hxk⟩ ↦ Subtype.ext <| funext fun s ↦ by
      dsimp only; split_ifs with h <;> [exact h ▸ hxk.symm;
        exact congrArg x (congrArg Subtype.val (iso.apply_symm_apply ⟨s, h⟩))]
    right_inv := fun _ ↦ Subtype.ext <| funext fun r ↦ by
      simp only [(iso r).2, ↓reduceDIte, Subtype.coe_eta, iso.symm_apply_apply] }

private noncomputable def card_shiTypeB_sumHyp_no_halfMod_equiv {m q : ℕ} {i j : Fin m}
    (hij : i < j) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 0) q ∧ ∀ s, 2 * x s ≠ 0} ≃
    SumZeroCoreSet m q i j False (fun _ ↦ False) :=
  ⟨fun ⟨x, hxR, h2⟩ ↦
      have hx := (mem_modHypRestrictionSet_shiTypeB_sumHyp_zero_iff hij x).mp hxR
      ⟨x, hx.1, fun s ↦ ⟨(hx.2.1 s).1, (hx.2.1 s).2, h2 s⟩, hx.2.2, False.elim⟩,
    fun ⟨y, hyij, hy1, hypair, _⟩ ↦
      ⟨y, (mem_modHypRestrictionSet_shiTypeB_sumHyp_zero_iff hij y).mpr
        ⟨hyij, fun s ↦ ⟨(hy1 s).1, (hy1 s).2.1⟩, hypair⟩, fun s ↦ (hy1 s).2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_shiTypeB_sumHyp_odd_eq {m q : ℕ} {i j : Fin m} (hij : i < j) (ho : Odd q) :
    Nat.card (modHypRestrictionSet (shiTypeB m) (sumHyp i j 0) q) =
      Nat.card (SumZeroCoreSet m q i j False (fun _ ↦ False)) :=
  Nat.card_congr <| Equiv.trans ⟨fun ⟨x, hxR⟩ ↦ ⟨x, hxR, fun s h2 ↦
      (((mem_modHypRestrictionSet_shiTypeB_sumHyp_zero_iff hij x).mp hxR).2.1 s).1
        ((two_mul_eq_zero_iff_odd ho).mp h2)⟩,
    fun ⟨x, hxR, _⟩ ↦ ⟨x, hxR⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (card_shiTypeB_sumHyp_no_halfMod_equiv hij)

private lemma card_shiTypeB_sumHyp_even_no_halfMod_eq {m q : ℕ} {i j : Fin m} (hij : i < j)
    (he : Even q) (hq2 : 2 ≤ q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 0) q ∧ ∀ r, x r ≠ halfMod q} =
      Nat.card (SumZeroCoreSet m q i j False (fun _ ↦ False)) :=
  Nat.card_congr <| Equiv.trans ⟨fun ⟨x, hxR, hnh⟩ ↦ ⟨x, hxR, fun r h2 ↦
      ((two_mul_eq_zero_iff_even he hq2).mp h2).elim
        (((mem_modHypRestrictionSet_shiTypeB_sumHyp_zero_iff hij x).mp hxR).2.1 r).1
        fun hh ↦ hnh r (by rwa [halfMod_def])⟩,
    fun ⟨x, hxR, h2⟩ ↦ ⟨x, hxR, fun r hh ↦
      h2 r (by rw [hh, halfMod_def]; exact (two_mul_eq_zero_iff_even he hq2).mpr (Or.inr rfl))⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ (card_shiTypeB_sumHyp_no_halfMod_equiv hij)

/-! ### 2. Restriction and deletion on `{x_i + x_j = 0}` -/

private lemma natCard_sumHyp_zero_core {n q : ℕ} {i j : Fin n} (hij : i < j)
    (hq : 2 * n + 1 ≤ q) (cHalf : Prop) [Decidable cHalf]
    (hcHalf : cHalf → Even q ∧ 2 * n + 3 ≤ q)
    (P_T : Fin n → Prop) [DecidablePred P_T] (hPT_up : ∀ a b : Fin n, P_T a → a ≤ b → P_T b) :
    Nat.card (SumZeroCoreSet n q i j cHalf P_T) =
      if Odd q then
        if i.1 = 0 then
          (q - 2 * n) ^ (n - j.1) * (q - 2 * n + 1) ^ (j.1 - 1)
        else
          (q - 2 * n) ^ (n - (j.1 + 1)) * (q - 2 * n + 1) ^ (j.1 - i.1) *
            ((q - 2 * n + 2) ^ i.1 - (q - 2 * n + 1) ^ (i.1 - 1))
      else
        (q - 2 * n - 2 * (if cHalf then 1 else 0)) *
          ∏ s : {s : Fin n // s ≠ i ∧ s ≠ j},
            (q - 2 * n + 1 - (if cHalf then 1 else 0) -
              (if cHalf ∧ P_T s.1 then 1 else 0) - (if i < s.1 then 1 else 0) -
              (if j < s.1 then 1 else 0)) := by
  classical
  have hn2 : 2 ≤ n := by have := hij; have := j.2; omega
  have hq5 : 5 ≤ q := by omega
  have hq0 : 0 < q := by omega
  let α := {s : Fin n // s ≠ j}; let i₀ : α := ⟨i, hij.ne⟩; let M := (q - 1) / 2
  have hcardα : Fintype.card α = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hL : Fintype.card α ≤ M := by rw [hcardα]; omega
  let K := M - Fintype.card α
  have hK1 : 1 ≤ K := by rcases Nat.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    (dsimp only [K, M]; rw [hcardα]; omega)
  let ColCond (f : {f : α → Fin M × Bool // IsValidColConfig M f}) : Prop :=
    (∀ a : α, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
    ¬ ((f.1 i₀).1.1 = 0 ∧ (f.1 i₀).2 = false) ∧
    (Odd q → ¬ ((f.1 i₀).1.1 = M - 1 ∧ (f.1 i₀).2 = false)) ∧
    (cHalf → ∀ a : α, ¬ ((f.1 a).1.1 = M - 1 ∧ (f.1 a).2 = false)) ∧
    (cHalf → ∀ a : α, P_T a.1 → ¬ ((f.1 a).1.1 = M - 1 ∧ (f.1 a).2 = true)) ∧
    (cHalf → ¬ ((f.1 i₀).1.1 = M - 1 ∧ (f.1 i₀).2 = true)) ∧
    (∀ s : α, i < s.1 → circleVal q (f.1 s) - circleVal q (f.1 i₀) ≠ 1) ∧
    (∀ s : α, j < s.1 → circleVal q ((f.1 i₀).1, !(f.1 i₀).2) - circleVal q (f.1 s) ≠ 1)
  have e1 : SumZeroCoreSet n q i j cHalf P_T ≃
      {f : {f : α → Fin M × Bool // IsValidColConfig M f} // ColCond f} :=
    { toFun := fun ⟨y, hyij, hy1, hypair, hyh⟩ ↦ by
        have hyj : y j = -y i := eq_neg_of_add_eq_zero_right hyij
        let f : α → Fin M × Bool := fun a ↦ (circleEquiv q hq0).symm ⟨y a.1, (hy1 a.1).2.2⟩
        have hfval (a : α) : circleVal q (f a) = y a.1 := circleVal_symm hq0 _
        have hfj : circleVal q ((f i₀).1, !(f i₀).2) = y j := by rw [← neg_circleVal, hfval, hyj]
        have hvalid : IsValidColConfig M f := by
          rw [isValidColConfig_iff_circleVal (by omega)]
          refine ⟨fun a b hab ↦ ?_,
            fun a b hab ↦ by rw [hfval, hfval]; exact (hypair a.1 b.1 hab).2.1⟩
          rw [hfval, hfval]
          rcases lt_or_gt_of_ne (fun h ↦ hab (Subtype.ext h)) with hlt | hlt
          · have hp := hypair a.1 b.1 hlt
            exact ⟨sub_ne_zero.mp hp.1, hp.2.2.1 (Or.inr b.2), hp.2.2.2⟩
          · have hp := hypair b.1 a.1 hlt; exact ⟨(sub_ne_zero.mp hp.1).symm,
              by rw [add_comm]; exact hp.2.2.1 (Or.inr a.2), by rw [add_comm]; exact hp.2.2.2⟩
        refine ⟨⟨f, hvalid⟩,
          fun a h1 ↦ (hy1 a.1).2.1
            (by rw [← hfval a]; exact (circleVal_eq_one_iff (by omega)).mpr h1),
          fun ⟨h0, hF⟩ ↦ (hy1 j).2.1
            (by rw [← hfj]; exact (circleVal_eq_one_iff (by omega)).mpr ⟨h0, by simpa using hF⟩),
          fun ho hlast ↦ (two_mul_ne_one_iff_last_false (by omega) (f i₀)).mp
            (by simpa [hfval, hyj, two_mul] using (hypair i j hij).2.1) ho hlast,
          fun hc a hlast ↦ (hyh hc a.1).1 <| by
            rw [← hfval a]
            exact (halfMod_add_circleVal_eq_one_iff_last (hcHalf hc).1 (by omega)).mpr hlast,
          fun hc a hPa hlast ↦ (hyh hc a.1).2 hPa <| by
            rw [← hfval a]
            exact (halfMod_sub_circleVal_eq_one_iff_last (hcHalf hc).1 (by omega)).mpr hlast,
          fun hc hlast ↦ (hyh hc j).1 <| by
            rw [hyj, add_comm, ← sub_eq_add_neg, ← hfval i₀]
            exact (halfMod_sub_circleVal_eq_one_iff_last (hcHalf hc).1 (by omega)).mpr
              ⟨by simpa [M] using hlast.1, hlast.2⟩,
          fun s his ↦ by
            rw [hfval, hfval, show y s.1 - y i = y s.1 + y j by rw [hyj]; ring]
            exact (lt_or_gt_of_ne s.2).elim (fun h ↦ (hypair s.1 j h).2.2.2)
              fun h ↦ by rw [add_comm]; exact (hypair j s.1 h).2.2.2,
          fun s hjs ↦ by rw [hfj, hfval]; exact (hypair j s.1 hjs).2.1⟩
      invFun := fun ⟨⟨f, hf⟩, h0T, h0F, hLF, hcF, hcT, hcTi, hA, hB⟩ ↦ by
        let y : Fin n → ZMod q := fun s ↦
          if h : s = j then -circleVal q (f i₀) else circleVal q (f ⟨s, h⟩)
        have hyα (a : α) : y a.1 = circleVal q (f a) := by simp [y, a.2]
        have hyj : y j = -circleVal q (f i₀) := by simp [y]
        have hv := (isValidColConfig_iff_circleVal (by omega) f).mp hf
        refine ⟨y, by rw [hyα i₀, hyj, add_neg_cancel], fun s ↦ ?_, fun a b hab ↦ ?_, fun hc s ↦ ?_⟩
        · by_cases hsj : s = j
          · subst s; rw [hyj, neg_circleVal]
            exact (circleVal_typeB_conds (by omega) _).mpr fun ⟨h1, h2⟩ ↦
              h0F ⟨h1, by revert h2; cases (f i₀).2 <;> simp⟩
          · rw [hyα ⟨s, hsj⟩]; exact (circleVal_typeB_conds (by omega) _).mpr (h0T ⟨s, hsj⟩)
        · by_cases haj : a = j
          · subst a; have hbj : b ≠ j := hab.ne'
            have hbi : i₀ < ⟨b, hbj⟩ := show i < b from lt_trans hij hab
            have hp := hv.1 i₀ ⟨b, hbj⟩ hbi.ne; rw [hyj, hyα ⟨b, hbj⟩]
            exact ⟨by rw [sub_eq_add_neg, ← neg_add, neg_ne_zero]; exact hp.2.1,
              by rw [neg_circleVal]; exact hB ⟨b, hbj⟩ hab,
              fun _ ↦ by rw [ne_eq, neg_add_eq_zero]; exact hp.1,
              by rw [neg_add_eq_sub]; exact hA ⟨b, hbj⟩ hbi⟩
          · by_cases hbj : b = j
            · subst b; rw [hyα ⟨a, haj⟩, hyj]
              by_cases hai : a = i
              · subst a; refine ⟨by
                    rw [sub_neg_eq_add, ← two_mul]; exact two_mul_circleVal_ne_zero hq0 _,
                  by rw [sub_neg_eq_add, ← two_mul]
                     exact (two_mul_ne_one_iff_last_false (by omega) _).mpr hLF,
                  fun h ↦ (h.elim (fun h ↦ h rfl) (fun h ↦ h rfl)).elim,
                  by rw [add_neg_cancel]; exact (zmod_one_ne_zero_of_two_le (by omega)).symm⟩
              · have hp := hv.1 ⟨a, haj⟩ i₀ (fun h ↦ hai (congrArg Subtype.val h))
                refine ⟨by rw [sub_neg_eq_add]; exact hp.2.1,
                  by rw [sub_neg_eq_add]; exact hp.2.2,
                  fun _ ↦ by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hp.1, by
                    rw [← sub_eq_add_neg]
                    exact (lt_or_gt_of_ne hai).elim (hv.2 ⟨a, haj⟩ i₀) fun hlt ↦ hA ⟨a, haj⟩ hlt⟩
            · rw [hyα ⟨a, haj⟩, hyα ⟨b, hbj⟩]
              have hp := hv.1 ⟨a, haj⟩ ⟨b, hbj⟩ (fun h ↦ hab.ne (congrArg Subtype.val h))
              exact ⟨sub_ne_zero.mpr hp.1, hv.2 ⟨a, haj⟩ ⟨b, hbj⟩ hab, fun _ ↦ hp.2.1, hp.2.2⟩
        · have he := (hcHalf hc).1
          by_cases hsj : s = j
          · subst s; rw [hyj]
            exact ⟨fun h ↦ hcTi hc ((halfMod_sub_circleVal_eq_one_iff_last he (by omega)).mp
                (by rwa [neg_add_eq_sub] at h)),
              fun _ h ↦ hcF hc i₀ ((halfMod_add_circleVal_eq_one_iff_last he (by omega)).mp
                (by rwa [sub_neg_eq_add, add_comm] at h))⟩
          · rw [hyα ⟨s, hsj⟩]
            exact (circleVal_halfMod_conds he (by omega)).mpr ⟨hcF hc ⟨s, hsj⟩, hcT hc ⟨s, hsj⟩⟩
      left_inv := fun ⟨y, hyij, hy1, _, _⟩ ↦ Subtype.ext <| funext fun s ↦ by
        by_cases hsj : s = j
        · subst s; simp only [↓reduceDIte]
          rw [circleVal_symm hq0 (hy1 i).2.2]; exact (eq_neg_of_add_eq_zero_right hyij).symm
        · simp only [hsj, ↓reduceDIte]; exact circleVal_symm hq0 (hy1 s).2.2
      right_inv := fun f ↦ Subtype.ext <| Subtype.ext <| funext fun a ↦ by
        dsimp only; simp only [a.2, ↓reduceDIte]
        exact (circleEquiv q hq0).injective (Subtype.ext (by simp)) }
  let b0T : Fin (K + 1) × Bool := (⟨0, by omega⟩, true)
  let b0F : Fin (K + 1) × Bool := (⟨0, by omega⟩, false)
  let bLF : Fin (K + 1) × Bool := (Fin.last K, false)
  let bLT : Fin (K + 1) × Bool := (Fin.last K, true)
  let opp (u : Fin (K + 1) × Bool) : Fin (K + 1) × Bool := (u.1, !u.2)
  let BoxCond (box : α → Fin (K + 1) × Bool) : Prop :=
    (∀ a : α, box a ≠ b0T) ∧ box i₀ ≠ b0F ∧
    (Odd q → box i₀ = bLF → ∃ s : α, s < i₀ ∧ box s = bLF) ∧
    (cHalf → ∀ a : α, box a ≠ bLF) ∧ (cHalf → ∀ a : α, P_T a.1 → box a ≠ bLT) ∧
    (cHalf → box i₀ ≠ bLT) ∧ (∀ s : α, i < s.1 → box s ≠ box i₀) ∧
    (∀ s : α, j < s.1 → box s ≠ opp (box i₀))
  have e2 : {f : {f : α → Fin M × Bool // IsValidColConfig M f} // ColCond f} ≃
      {box : α → Fin (K + 1) × Bool // BoxCond box} :=
    (boxEquiv hL).symm.subtypeEquiv fun f ↦ by
      set box := (boxEquiv hL).symm f; rw [← (boxEquiv hL).apply_symm_apply f]
      have h0T := boxEquiv_avoid_zero_true_iff hL box
      have h0F := boxEquiv_col_zero_false_iff_of_no_zero_true hL box
      have hLF := boxEquiv_col_last_false_iff hL (by omega) box i₀
      have hlast := boxEquiv_avoid_last_upper_iff hL (by omega) box (fun a : α ↦ P_T a.1)
        (fun _ _ hPa hab ↦ hPT_up _ _ hPa hab)
      have hA_iff := boxEquiv_sub_ne_one_iff (by omega) hL box i₀ (fun s : α ↦ i < s.1)
        (fun _ hs ↦ hs) (fun _ _ _ hic _ ↦ hic)
      have hB_iff := sumHyp_zero_after_j_iff hij (by omega) hL box
      have hLF' : (Odd q → ¬ (((boxEquiv hL box).1 i₀).1.1 = M - 1 ∧
          ((boxEquiv hL box).1 i₀).2 = false)) ↔
          (Odd q → box i₀ = bLF → ∃ s : α, s < i₀ ∧ box s = bLF) := imp_congr_right fun _ ↦ by
        rw [hLF, not_and, not_forall]; exact imp_congr_right fun _ ↦
          exists_congr fun s ↦ by rw [not_imp, not_le, and_comm]
      dsimp only [ColCond, BoxCond]; constructor
      · rintro ⟨h0c, h0Fc, hLFc, hFc, hTc, hTic, hAc, hBc⟩
        have h0b := h0T.mp h0c; have hAb := hA_iff.mp hAc
        have hFb : cHalf → ∀ a : α, box a ≠ bLF := fun hc ↦ (hlast.mp ⟨hFc hc, hTc hc⟩).1
        exact ⟨h0b, fun hi₀ ↦ h0Fc ((h0F h0b i₀).mpr ⟨hi₀, fun a' ha' ↦
            not_lt.mp fun hlt ↦ hAb a' hlt (ha'.trans hi₀.symm)⟩), hLF'.mp hLFc, hFb,
          fun hc ↦ (hlast.mp ⟨hFc hc, hTc hc⟩).2, fun hc hi₀ ↦ hTic hc
            ((boxEquiv_col_last_true_iff_of_no_last_false hL (by omega) box (hFb hc) i₀).mpr
              ⟨hi₀, fun a' ha' ↦ not_lt.mp fun hlt ↦ hAb a' hlt (ha'.trans hi₀.symm)⟩),
          hAb, (hB_iff hAb).mp hBc⟩
      · rintro ⟨h0b, h0Fb, hLFb, hFb, hTb, hTib, hAb, hBb⟩
        exact ⟨h0T.mpr h0b, fun h ↦ h0Fb ((h0F h0b i₀).mp h).1, hLF'.mpr hLFb,
          fun hc ↦ (hlast.mpr ⟨hFb hc, hTb hc⟩).1, fun hc ↦ (hlast.mpr ⟨hFb hc, hTb hc⟩).2,
          fun hc h ↦ hTib hc ((boxEquiv_col_last_true_iff_of_no_last_false hL (by omega) box
            (hFb hc) i₀).mp h).1, hA_iff.mpr hAb, (hB_iff hAb).mpr hBb⟩
  let U := {u : Fin (K + 1) × Bool // u ≠ b0T ∧ (cHalf → u ≠ bLF)}
  let β := {s : Fin n // s ≠ i ∧ s ≠ j}
  have hb0FT : b0F ≠ b0T := by simp [b0F, b0T]
  have hbLFT : bLF ≠ b0T := by simp [bLF, b0T]
  have hbLF0F : bLF ≠ b0F := by simp [bLF, b0F, Fin.ext_iff]; omega
  have hbLT0T : bLT ≠ b0T := by simp [bLT, b0T, Fin.ext_iff]; omega
  have heqU : Nat.card U = 2 * (K + 1) - 1 - (if cHalf then 1 else 0) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp :
        _ ≃ {u : Fin (K + 1) × Bool // (True → u ≠ b0T) ∧ (cHalf → u ≠ bLF)}),
      natCard_avoid2 True cHalf (fun _ _ ↦ hbLFT.symm), Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; simp only [ite_true]; omega
  let U₀ := {u : U // u.1 ≠ b0F ∧ (cHalf → u.1 ≠ bLT)}
  let Fib (u₀ : U₀) (s : β) := {u : U //
    (cHalf → P_T s.1 → u.1 ≠ bLT) ∧ (i < s.1 → u ≠ u₀.1) ∧ (j < s.1 → u.1 ≠ opp u₀.1.1)}
  let FiberPred (u₀ : U₀) (g : (s : β) → Fib u₀ s) : Prop :=
    Odd q → u₀.1.1 = bLF → ∃ s : β, s.1 < i ∧ (g s).1.1 = bLF
  have e3 : {box : α → Fin (K + 1) × Bool // BoxCond box} ≃
      Σ u₀ : U₀, {g : (s : β) → Fib u₀ s // FiberPred u₀ g} :=
    { toFun := fun ⟨box, h0T, h0F, hLF, hcF, hcT, hcTi, hA, hB⟩ ↦
        ⟨⟨⟨box i₀, h0T i₀, fun hc ↦ hcF hc i₀⟩, h0F, hcTi⟩,
          ⟨fun s ↦ ⟨⟨box ⟨s.1, s.2.2⟩, h0T _, fun hc ↦ hcF hc _⟩,
            fun hc hPs ↦ hcT hc _ hPs, fun his heq ↦ hA _ his (congrArg Subtype.val heq),
            fun hjs ↦ hB _ hjs⟩,
          fun ho hu ↦ let ⟨s, hsi, hsF⟩ := hLF ho hu
            ⟨⟨s.1, (show s.1 < i from hsi).ne, s.2⟩, hsi, hsF⟩⟩⟩
      invFun := fun ⟨u₀, g, hP⟩ ↦
        ⟨fun a ↦ if h : a.1 = i then u₀.1.1 else (g ⟨a.1, h, a.2⟩).1.1,
         fun a ↦ by by_cases h : a.1 = i <;> simp [h, u₀.1.2.1, fun h' ↦ (g ⟨a.1, h', a.2⟩).1.2.1],
         by simp only [i₀, ↓reduceDIte]; exact u₀.2.1,
         fun ho hbi ↦ let ⟨s, hsi, hsF⟩ := hP ho (by simpa [i₀] using hbi)
           ⟨⟨s.1, s.2.2⟩, hsi, by simp only [s.2.1, ↓reduceDIte]; exact hsF⟩,
         fun hc a ↦ by
           by_cases h : a.1 = i <;> simp [h, u₀.1.2.2 hc, fun h' ↦ (g ⟨a.1, h', a.2⟩).1.2.2 hc],
         fun hc a hPa ↦ by
           by_cases h : a.1 = i <;> simp [h, u₀.2.2 hc, fun h' ↦ (g ⟨a.1, h', a.2⟩).2.1 hc hPa],
         fun hc ↦ by simp only [i₀, ↓reduceDIte]; exact u₀.2.2 hc,
         fun s his heq ↦ (g ⟨s.1, his.ne', s.2⟩).2.2.1 his
           (Subtype.ext (by simp only [his.ne', ↓reduceDIte, i₀] at heq; exact heq)),
         fun s hjs heq ↦ (g ⟨s.1, (lt_trans hij hjs).ne', s.2⟩).2.2.2 hjs
           (by simp only [(lt_trans hij hjs).ne', ↓reduceDIte, i₀] at heq; exact heq)⟩
      left_inv := fun ⟨box, _⟩ ↦ Subtype.ext <| funext fun a ↦ by
        by_cases h : a.1 = i <;> simp only [h, ↓reduceDIte] <;>
          [exact congrArg box (Subtype.ext h.symm); exact congrArg box rfl]
      right_inv := fun ⟨u₀, g, _⟩ ↦ sigma_subtype_pi_ext (P := fun (u₀ : U₀) (s : β) (u : U) ↦
          (cHalf → P_T s.1 → u.1 ≠ bLT) ∧ (i < s.1 → u ≠ u₀.1) ∧ (j < s.1 → u.1 ≠ opp u₀.1.1))
          (Q := FiberPred) (Subtype.ext (Subtype.ext (by simp [i₀])))
          (fun s ↦ by dsimp only; simp only [s.2.1, ↓reduceDIte]; rfl) }
  let oppU (u₀ : U₀) : U := ⟨opp u₀.1.1,
    fun h ↦ u₀.2.1 (by cases hb : u₀.1.1.2 <;> simp_all [opp, b0T, b0F, Prod.ext_iff]),
    fun hc h ↦ u₀.2.2 hc (by cases hb : u₀.1.1.2 <;> simp_all [opp, bLF, bLT, Prod.ext_iff])⟩
  have hopp_ne (u₀ : U₀) : u₀.1 ≠ oppU u₀ := fun h ↦ by
    have := congrArg (fun x : U ↦ x.1.2) h; cases hb : u₀.1.1.2 <;> simp [oppU, opp, hb] at this
  rw [Nat.card_congr (e1.trans (e2.trans e3))]
  by_cases ho : Odd q
  · have hnc : ¬ cHalf := fun hc ↦ Nat.not_even_iff_odd.mpr ho (hcHalf hc).1
    have hKeq : 2 * (K + 1) = q - 2 * n + 3 := by
      rcases ho with ⟨t, rfl⟩; dsimp only [K, M]; rw [hcardα]; omega
    have hUcard : Nat.card U = q - 2 * n + 2 := by
      rw [heqU, hKeq, ite_eq_right_iff.mpr fun h ↦ absurd h hnc]; omega
    let uF : U := ⟨b0F, hb0FT, fun hc ↦ (hnc hc).elim⟩
    have hU0card : Nat.card U₀ = q - 2 * n + 1 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun u ↦
          ⟨fun h ↦ ⟨fun _ heq ↦ h.1 (congrArg Subtype.val heq), False.elim⟩,
           fun h ↦ ⟨fun h' ↦ h.1 trivial (Subtype.ext h'), fun hc ↦ (hnc hc).elim⟩⟩ :
          _ ≃ {u : U // (True → u ≠ uF) ∧ (False → u ≠ uF)}),
        natCard_avoid2 True False (fun _ h ↦ h.elim), hUcard]; simp
    let u₀LF : U₀ := ⟨⟨bLF, hbLFT, fun hc ↦ (hnc hc).elim⟩, hbLF0F, fun hc ↦ (hnc hc).elim⟩
    have hFib3 (u₀ : U₀) (P : β → Prop) [DecidablePred P] (a : ℕ) (ha : a ≤ 2)
        (h1 : ∀ s : β, s.1 < i → (if P s then 1 else 0) = 2 - a)
        (h2 : ∀ s : β, i < s.1 → s.1 < j → P s) (h3 : ∀ s : β, j < s.1 → P s) :
        Nat.card ((s : β) → {u : U // (P s → u ≠ u₀.1) ∧ (j < s.1 → u ≠ oppU u₀)}) =
          (q - 2 * n + a) ^ i.1 * (q - 2 * n + 1) ^ (j.1 - i.1 - 1) *
            (q - 2 * n) ^ (n - (j.1 + 1)) := by
      rw [Nat.card_pi]; refine shiPair_prod_three_regions hij _ _ _ _
        (fun s h ↦ by
          rw [natCard_avoid2 (P s) (j < s.1) (fun _ _ ↦ hopp_ne u₀), hUcard, h1 s h]
          simp [not_lt.mpr (lt_trans h hij).le]; omega)
        (fun s h1' h2' ↦ by
          rw [natCard_avoid2 (P s) (j < s.1) (fun _ _ ↦ hopp_ne u₀), hUcard]
          simp [h2 s h1' h2', not_lt.mpr h2'.le])
        (fun s h ↦ by
          rw [natCard_avoid2 (P s) (j < s.1) (fun _ _ ↦ hopp_ne u₀), hUcard]; simp [h3 s h, h])
    have hGcard (u₀ : U₀) : Nat.card ((s : β) → Fib u₀ s) =
        (q - 2 * n + 2) ^ i.1 * (q - 2 * n + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * n) ^ (n - (j.1 + 1)) := by
      have he1 : ((s : β) → Fib u₀ s) ≃
          ((s : β) → {u : U // (i < s.1 → u ≠ u₀.1) ∧ (j < s.1 → u ≠ oppU u₀)}) :=
        Equiv.piCongrRight fun s ↦ Equiv.subtypeEquivRight fun _ ↦
          ⟨fun h ↦ ⟨h.2.1, fun h2 heq ↦ h.2.2 h2 (congrArg Subtype.val heq)⟩,
           fun h ↦ ⟨fun hc ↦ (hnc hc).elim, h.1, fun h2 heq ↦ h.2 h2 (Subtype.ext heq)⟩⟩
      rw [Nat.card_congr he1]
      exact hFib3 u₀ (fun s ↦ i < s.1) 2 le_rfl (fun _ h ↦ by simp [not_lt.mpr h.le])
        (fun _ h _ ↦ h) (fun _ h ↦ lt_trans hij h)
    have hcompl : Nat.card {g : (s : β) → Fib u₀LF s // ∀ s : β, s.1 < i → (g s).1.1 ≠ bLF} =
        (q - 2 * n + 1) ^ i.1 * (q - 2 * n + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * n) ^ (n - (j.1 + 1)) := by
      rw [Nat.card_congr (⟨fun ⟨g, hg⟩ s ↦ ⟨(g s).1, fun h heq ↦
            h.elim (fun h1 ↦ (g s).2.2.1 h1 heq) (fun h1 ↦ hg s h1 (congrArg Subtype.val heq)),
            fun h2 heq ↦ (g s).2.2.2 h2 (congrArg Subtype.val heq)⟩,
          fun g ↦ ⟨fun s ↦ ⟨(g s).1, fun hc ↦ (hnc hc).elim,
            fun h1 ↦ (g s).2.1 (Or.inl h1), fun h2 heq ↦ (g s).2.2 h2 (Subtype.ext heq)⟩,
            fun s h1 heq ↦ (g s).2.1 (Or.inr h1) (Subtype.ext heq)⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ ((s : β) →
            {u : U // ((i < s.1 ∨ s.1 < i) → u ≠ u₀LF.1) ∧ (j < s.1 → u ≠ oppU u₀LF)}))]
      exact hFib3 u₀LF (fun s ↦ i < s.1 ∨ s.1 < i) 1 (by omega)
        (fun _ h ↦ by simp [h]) (fun _ h _ ↦ Or.inl h) (fun _ h ↦ Or.inl (lt_trans hij h))
    have hequLF : Nat.card {g // FiberPred u₀LF g} =
        ((q - 2 * n + 2) ^ i.1 - (q - 2 * n + 1) ^ i.1) *
          (q - 2 * n + 1) ^ (j.1 - i.1 - 1) * (q - 2 * n) ^ (n - (j.1 + 1)) := by
      have := Fintype.ofFinite ((s : β) → Fib u₀LF s)
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [FiberPred, ho, u₀LF] :
          {g // FiberPred u₀LF g} ≃ {g : (s : β) → Fib u₀LF s // ¬ ∀ s, s.1 < i → (g s).1.1 ≠ bLF}),
        Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, hGcard, hcompl, mul_assoc ((q - 2 * n + 2) ^ i.1),
        mul_assoc ((q - 2 * n + 1) ^ i.1), ← Nat.sub_mul, ← mul_assoc]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ho h, natCard_sigma_add_compl u₀LF fun u₀ hne ↦ by
        rw [Nat.card_congr (⟨Subtype.val,
            fun g ↦ ⟨g, fun _ hu ↦ (hne (Subtype.ext (Subtype.ext hu))).elim⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ ((s : β) → Fib u₀ s)), hGcard],
      hU0card, hequLF, show q - 2 * n + 1 - 1 = q - 2 * n by omega]
    set T := q - 2 * n
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h), hi0]
      simp only [pow_zero, Nat.sub_self, zero_mul, zero_add, Nat.sub_zero, one_mul]
      rw [show T * ((T + 1) ^ (j.1 - 1) * T ^ (n - (j.1 + 1))) =
          T ^ (n - (j.1 + 1) + 1) * (T + 1) ^ (j.1 - 1) by rw [pow_succ]; ring,
        show n - (j.1 + 1) + 1 = n - j.1 by have := j.2; omega]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]
      have hcomb : ((T + 2) ^ i.1 - (T + 1) ^ i.1) + T * (T + 2) ^ i.1 =
          (T + 1) * ((T + 2) ^ i.1 - (T + 1) ^ (i.1 - 1)) := by
        rw [← Nat.sub_add_comm (Nat.pow_le_pow_left (by omega) _),
          show (T + 2) ^ i.1 + T * (T + 2) ^ i.1 = (T + 1) * (T + 2) ^ i.1 by ring,
          Nat.mul_sub, ← pow_succ', show i.1 - 1 + 1 = i.1 by omega]
      rw [mul_assoc ((T + 2) ^ i.1 - (T + 1) ^ i.1), mul_assoc ((T + 2) ^ i.1), ← mul_assoc T,
        ← add_mul, hcomb, show (T + 1) ^ (j.1 - i.1) = (T + 1) * (T + 1) ^ (j.1 - i.1 - 1) by
          rw [← pow_succ', show j.1 - i.1 - 1 + 1 = j.1 - i.1 by have := hij; omega]]; ring
  · have he : Even q := Nat.not_odd_iff_even.mp ho
    have hKeq : 2 * (K + 1) = q - 2 * n + 2 := by
      rcases he with ⟨t, rfl⟩; dsimp only [K, M]; rw [hcardα]; omega
    have hUcard : Nat.card U = q - 2 * n + 1 - (if cHalf then 1 else 0) := by rw [heqU, hKeq]; omega
    let uF : U := ⟨b0F, hb0FT, fun _ ↦ hbLF0F.symm⟩
    let uT : U := ⟨bLT, hbLT0T, fun _ ↦ by simp [bLT, bLF]⟩
    have hU₀ : Nat.card U₀ = q - 2 * n - 2 * (if cHalf then 1 else 0) := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun u ↦
          ⟨fun h ↦ ⟨fun _ heq ↦ h.1 (congrArg Subtype.val heq),
              fun hc heq ↦ h.2 hc (congrArg Subtype.val heq)⟩,
           fun h ↦ ⟨fun h' ↦ h.1 trivial (Subtype.ext h'), fun hc h' ↦ h.2 hc (Subtype.ext h')⟩⟩ :
          _ ≃ {u : U // (True → u ≠ uF) ∧ (cHalf → u ≠ uT)}), natCard_avoid2 True cHalf
          (fun _ _ h ↦ by have := congrArg Subtype.val h; simp [uF, uT, b0F, bLT] at this),
        hUcard]; by_cases hc : cHalf <;> simp [hc]
    have hfib (u₀ : U₀) :
        Nat.card {g : (s : β) → Fib u₀ s // FiberPred u₀ g} =
          ∏ s : β, (q - 2 * n + 1 - (if cHalf then 1 else 0) -
            (if cHalf ∧ P_T s.1 then 1 else 0) - (if i < s.1 then 1 else 0) -
            (if j < s.1 then 1 else 0)) := by
      rw [Nat.card_congr (⟨fun ⟨g, _⟩ s ↦ ⟨(g s).1, fun ⟨hc, hP⟩ heq ↦
            (g s).2.1 hc hP (congrArg Subtype.val heq), fun h1 ↦ (g s).2.2.1 h1,
            fun h2 heq ↦ (g s).2.2.2 h2 (congrArg Subtype.val heq)⟩,
          fun g ↦ ⟨fun s ↦ ⟨(g s).1, fun hc hP heq ↦ (g s).2.1 ⟨hc, hP⟩ (Subtype.ext heq),
              fun h1 ↦ (g s).2.2.1 h1, fun h2 heq ↦ (g s).2.2.2 h2 (Subtype.ext heq)⟩,
            fun hodd ↦ (ho hodd).elim⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ ((s : β) →
            {u : U // (cHalf ∧ P_T s.1 → u ≠ uT) ∧
              (i < s.1 → u ≠ u₀.1) ∧ (j < s.1 → u ≠ oppU u₀)})), Nat.card_pi]
      refine prod_congr rfl fun s _ ↦ ?_
      rw [natCard_avoid3 (u₁ := uT) (u₂ := u₀.1) (u₃ := oppU u₀)
          (cHalf ∧ P_T s.1) (i < s.1) (j < s.1)
          (fun ⟨hc, _⟩ _ heq ↦ u₀.2.2 hc (congrArg Subtype.val heq).symm)
          (fun ⟨hc, _⟩ _ heq ↦ u₀.1.2.2 hc (Prod.ext (congrArg (fun x : U ↦ x.1.1) heq).symm
            (by have hs : bLT.2 = !(u₀.1.1.2) := congrArg (fun x : U ↦ x.1.2) heq
                cases hb : u₀.1.1.2 <;> simp_all [bLF, bLT])))
          (fun _ _ ↦ hopp_ne u₀), hUcard]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ho, natCard_sigma_const hfib, hU₀]

private lemma card_shiTypeB_sumHyp_zero_at_halfMod {m q : ℕ} {i j k : Fin m} (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) (hq : 2 * m + 1 ≤ q) (he : Even q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 0) q ∧ x k = halfMod q} =
      if k < i then
        (q - 2 * m - 1) ^ (m - (j.1 + 1)) * (q - 2 * m) ^ (j.1 - i.1) *
          (q - 2 * m + 1) ^ (i.1 - 1 - k.1) * (q - 2 * m + 2) ^ k.1
      else if k < j then
        (q - 2 * m - 1) ^ (m - (j.1 + 1)) * (q - 2 * m + 2) ^ i.1 *
          ((q - 2 * m) * (q - 2 * m + 1) ^ (k.1 - i.1 - 1) * (q - 2 * m) ^ (j.1 - k.1 - 1))
      else
        (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
          ((q - 2 * m) ^ (k.1 - j.1) * (q - 2 * m - 1) ^ (m - (k.1 + 1))) := by
  classical
  have hm3 := three_le_of_distinct hij hki hkj
  have hq2m : 2 * m + 2 ≤ q := by rcases he with ⟨t, rfl⟩; omega
  let iso := finRemoveOrderIso k
  let i' := iso.symm ⟨i, hki.symm⟩; let j' := iso.symm ⟨j, hkj.symm⟩
  have hij' : i' < j' := iso.symm.lt_iff_lt.mpr hij
  have hisoi : (iso i').1 = i := congrArg Subtype.val (iso.apply_symm_apply ⟨i, hki.symm⟩)
  have hisoj : (iso j').1 = j := congrArg Subtype.val (iso.apply_symm_apply ⟨j, hkj.symm⟩)
  rw [Nat.card_congr (removeCoord_sumHyp_at_halfMod_equiv hij hki hkj hq he),
    natCard_sumHyp_zero_core hij' (by omega) True (fun _ ↦ ⟨he, by omega⟩)
      (fun r : Fin (m - 1) ↦ k.1 ≤ r.1) (fun _ _ ha hab ↦ le_trans ha hab),
    ite_eq_right_iff.mpr fun ho ↦ absurd he (Nat.not_even_iff_odd.mpr ho)]
  simp only [↓reduceIte, true_and, mul_one, show q - 2 * (m - 1) - 2 = q - 2 * m by omega,
    show q - 2 * (m - 1) + 1 - 1 = q - 2 * m + 2 by omega]
  have hi'v : i'.1 = if i.1 < k.1 then i.1 else i.1 - 1 := by
    have hv := finRemoveOrderIso_val k i'; rw [hisoi] at hv; split_ifs at hv ⊢ <;> omega
  have hj'v : j'.1 = if j.1 < k.1 then j.1 else j.1 - 1 := by
    have hv := finRemoveOrderIso_val k j'; rw [hisoj] at hv; split_ifs at hv ⊢ <;> omega
  rw [prod_filter_split_cut hij' k.1 (q - 2 * m + 2) (q - 2 * m + 1) (q - 2 * m + 1)
    (q - 2 * m) (q - 2 * m) (q - 2 * m - 1) _
    (fun s h1 h2 ↦ by simp [not_le.mpr h2, not_lt.mpr h1.le, not_lt.mpr (lt_trans h1 hij').le])
    (fun s h1 h2 ↦ by simp [h2, not_lt.mpr h1.le, not_lt.mpr (lt_trans h1 hij').le])
    (fun s h1 h2 h3 ↦ by simp [not_le.mpr h3, h1, not_lt.mpr h2.le])
    (fun s h1 h2 h3 ↦ by simp [h3, h1, not_lt.mpr h2.le])
    (fun s h1 h2 ↦ by simp [not_le.mpr h2, lt_trans hij' h1, h1])
    (fun s h1 h2 ↦ by simp [h2, lt_trans hij' h1, h1])]
  have := hij; have := j.2; have := k.2
  by_cases hki_lt : k < i
  · have h1 : i'.1 = i.1 - 1 ∧ j'.1 = j.1 - 1 := by rw [hi'v, hj'v]; split_ifs <;> omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hki_lt h), h1.1, h1.2,
      show min (i.1 - 1) k.1 = k.1 by omega, show min (j.1 - 1) k.1 - (i.1 - 1 + 1) = 0 by omega,
      show j.1 - 1 - max (i.1 - 1 + 1) k.1 = j.1 - i.1 - 1 by omega,
      show min (m - 1) k.1 - (j.1 - 1 + 1) = 0 by omega,
      show m - 1 - max (j.1 - 1 + 1) k.1 = m - (j.1 + 1) by omega,
      show (q - 2 * m) ^ (j.1 - i.1) = (q - 2 * m) * (q - 2 * m) ^ (j.1 - i.1 - 1) by
        rw [← pow_succ', show j.1 - i.1 - 1 + 1 = j.1 - i.1 by omega]]; ring
  · have hik_lt : i < k := lt_of_le_of_ne (not_lt.mp hki_lt) hki.symm
    have hi'eq : i'.1 = i.1 := by rw [hi'v]; split_ifs <;> omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki_lt)]
    by_cases hkj_lt : k < j
    · have hj'eq : j'.1 = j.1 - 1 := by rw [hj'v]; split_ifs <;> omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkj_lt h), hi'eq, hj'eq,
        show min i.1 k.1 = i.1 by omega, show i.1 - k.1 = 0 by omega,
        show min (j.1 - 1) k.1 - (i.1 + 1) = k.1 - i.1 - 1 by omega,
        show j.1 - 1 - max (i.1 + 1) k.1 = j.1 - k.1 - 1 by omega,
        show min (m - 1) k.1 - (j.1 - 1 + 1) = 0 by omega,
        show m - 1 - max (j.1 - 1 + 1) k.1 = m - (j.1 + 1) by omega]; simp [pow_zero]; ring
    · have hjk_lt : j < k := lt_of_le_of_ne (not_lt.mp hkj_lt) hkj.symm
      have hj'eq : j'.1 = j.1 := by rw [hj'v]; split_ifs <;> omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj_lt), hi'eq, hj'eq,
        show min i.1 k.1 = i.1 by omega, show i.1 - k.1 = 0 by omega,
        show min j.1 k.1 - (i.1 + 1) = j.1 - i.1 - 1 by omega,
        show j.1 - max (i.1 + 1) k.1 = 0 by omega,
        show min (m - 1) k.1 - (j.1 + 1) = k.1 - j.1 - 1 by omega,
        show m - 1 - max (j.1 + 1) k.1 = m - (k.1 + 1) by omega,
        show (q - 2 * m) ^ (k.1 - j.1) = (q - 2 * m) * (q - 2 * m) ^ (k.1 - j.1 - 1) by
          rw [← pow_succ', show k.1 - j.1 - 1 + 1 = k.1 - j.1 by omega]]; simp [pow_zero]; ring

/-- Characteristic quasi-polynomial of the type `B` Shi arrangement restricted to `{x_i + x_j = 0}`
for `i < j` and `q ≥ 2 m + 1`. -/
theorem resCharQuasiPoly_shiTypeB_sumHyp_zero {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeB m) (sumHyp i j 0) q =
      if Odd q then
        if i.1 = 0 then
          (q - 2 * m) ^ (m - j.1) * (q - 2 * m + 1) ^ (j.1 - 1)
        else
          (q - 2 * m) ^ (m - (j.1 + 1)) * (q - 2 * m + 1) ^ (j.1 - i.1) *
            ((q - 2 * m + 2) ^ i.1 - (q - 2 * m + 1) ^ (i.1 - 1))
      else
        (q - 2 * m) ^ (m - j.1) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) * (q - 2 * m + 2) ^ i.1 := by
  classical
  have hq0 : 0 < q := by omega
  rw [resCharQuasiPoly_def]
  by_cases ho : Odd q
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ho h, card_shiTypeB_sumHyp_odd_eq hij ho,
      natCard_sumHyp_zero_core hij hq False (fun h ↦ h.elim) (fun _ ↦ False) (fun _ _ h ↦ h.elim),
      ite_eq_left_iff.mpr fun h ↦ absurd ho h]
  · have he : Even q := Nat.not_odd_iff_even.mp ho
    have hq2m : 2 * m + 2 ≤ q := by rcases he with ⟨t, rfl⟩; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ho]
    let U := Finset.univ.filter fun k : Fin m ↦ k ≠ i ∧ k ≠ j
    rw [natCard_split_halfMod hq0 (modHypRestrictionSet (shiTypeB m) (sumHyp i j 0) q) U
      (fun x hxR r _ s _ hxr hxs ↦ by
        by_contra hne; have hx := (mem_modHypRestrictionSet_shiTypeB_sumHyp_zero_iff hij x).mp hxR
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact (hx.2.2 r s hlt).1 (by rw [hxr, hxs, sub_self])
        · exact (hx.2.2 s r hlt).1 (by rw [hxr, hxs, sub_self]))
      (fun x hxR r hxr ↦ by
        have hx := (mem_modHypRestrictionSet_shiTypeB_sumHyp_zero_iff hij x).mp hxR
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hri ↦ (hx.2.2 i j hij).1 ?_,
          fun hrj ↦ (hx.2.2 i j hij).1 ?_⟩
        · rw [eq_neg_of_add_eq_zero_right hx.1, ← hri, hxr, neg_halfMod he (by omega), sub_self]
        · rw [eq_neg_of_add_eq_zero_left hx.1, ← hrj, hxr, neg_halfMod he (by omega), sub_self]),
      card_shiTypeB_sumHyp_even_no_halfMod_eq hij he (by omega),
      natCard_sumHyp_zero_core hij hq False (fun h ↦ h.elim) (fun _ ↦ False) (fun _ _ h ↦ h.elim),
      ite_eq_right_iff.mpr fun h ↦ absurd h ho]
    simp only [↓reduceIte, mul_zero, Nat.sub_zero, false_and]
    rw [shiPair_prod_three_regions hij (q - 2 * m + 1) (q - 2 * m) (q - 2 * m - 1) _
      (fun s hsi ↦ by simp [not_lt.mpr hsi.le, not_lt.mpr (lt_trans hsi hij).le])
      (fun s his hsj ↦ by simp [his, not_lt.mpr hsj.le])
      (fun s hjs ↦ by simp [lt_trans hij hjs, hjs])]
    let f : Fin m → ℕ := fun k ↦ Nat.card {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 0) q ∧ x k = halfMod q}
    rw [show ∑ k ∈ U, f k = _ from sum_split_three_regions hij f]
    set T := q - 2 * m
    set S₀ := T * ((T + 1) ^ i.1 * T ^ (j.1 - i.1 - 1) * (T - 1) ^ (m - (j.1 + 1)))
    set S₁ := ∑ t : Fin i.1, f ⟨t.1, by have := t.2; have := i.2; omega⟩
    set S₂ := ∑ t : Fin (j.1 - i.1 - 1), f ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩
    set S₃ := ∑ t : Fin (m - j.1 - 1), f ⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩
    have hpowji : T ^ (j.1 - i.1) = T * T ^ (j.1 - i.1 - 1) := by
      rw [← pow_succ', show j.1 - i.1 - 1 + 1 = j.1 - i.1 by have := hij; omega]
    have hS1 : S₁ = (T - 1) ^ (m - (j.1 + 1)) * T ^ (j.1 - i.1) *
        ∑ t : Fin i.1, (T + 2) ^ t.1 * (T + 1) ^ (i.1 - 1 - t.1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hti : (⟨t.1, by have := t.2; have := i.2; omega⟩ : Fin m) < i := t.2
      dsimp only [f]; rw [card_shiTypeB_sumHyp_zero_at_halfMod hij hti.ne
        (lt_trans hti hij).ne hq he, ite_eq_left_iff.mpr fun h ↦ absurd hti h]; dsimp only [T]
      ring
    have hS2 : S₂ = (T - 1) ^ (m - (j.1 + 1)) * (T + 2) ^ i.1 * T *
        ∑ t : Fin (j.1 - i.1 - 1), (T + 1) ^ t.1 * T ^ (j.1 - i.1 - 1 - 1 - t.1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hit : i < (⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩ : Fin m) :=
        Fin.lt_def.mpr (by dsimp only; omega)
      have htj : (⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩ : Fin m) < j :=
        Fin.lt_def.mpr (by dsimp only; have := t.2; omega)
      dsimp only [f]; rw [card_shiTypeB_sumHyp_zero_at_halfMod hij hit.ne' htj.ne hq he,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hit.le),
        ite_eq_left_iff.mpr fun h ↦ absurd htj h, show (i.1 + 1 + t.1) - i.1 - 1 = t.1 by omega,
        show j.1 - (i.1 + 1 + t.1) - 1 = j.1 - i.1 - 1 - 1 - t.1 by omega]; dsimp only [T]; ring
    have hT : (T - 1) + 1 = T := by dsimp only [T]; omega
    have hS3 : S₃ = T * (T + 1) ^ (j.1 - i.1 - 1) * (T + 2) ^ i.1 *
        ∑ t : Fin (m - j.1 - 1), ((T - 1) + 1) ^ t.1 * (T - 1) ^ (m - j.1 - 1 - 1 - t.1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hjt : j < (⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩ : Fin m) :=
        Fin.lt_def.mpr (by dsimp only; omega)
      dsimp only [f]; rw [card_shiTypeB_sumHyp_zero_at_halfMod hij (lt_trans hij hjt).ne'
        hjt.ne' hq he, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (lt_trans hij hjt).le),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hjt.le),
        show j.1 + 1 + t.1 - j.1 = t.1 + 1 by omega,
        show m - (j.1 + 1 + t.1 + 1) = m - j.1 - 1 - 1 - t.1 by omega, pow_succ, hT]
      dsimp only [T]; ring
    have h123 : S₀ + S₁ + S₂ =
        T * (T + 1) ^ (j.1 - i.1 - 1) * (T + 2) ^ i.1 * (T - 1) ^ (m - j.1 - 1) := by
      rw [show S₀ = (T - 1) ^ (m - (j.1 + 1)) * T ^ (j.1 - i.1) * (T + 1) ^ i.1 by
          dsimp only [S₀]; rw [hpowji]; ring,
        hS1, ← mul_add, add_comm ((T + 1) ^ i.1), sum_geom_step (T + 1) i.1, hS2,
        show (T - 1) ^ (m - (j.1 + 1)) * T ^ (j.1 - i.1) * (T + 2) ^ i.1 =
          (T - 1) ^ (m - (j.1 + 1)) * (T + 2) ^ i.1 * T * T ^ (j.1 - i.1 - 1) by
            rw [hpowji]; ring,
        ← mul_add, add_comm (T ^ (j.1 - i.1 - 1)), sum_geom_step T (j.1 - i.1 - 1),
        show m - (j.1 + 1) = m - j.1 - 1 by omega]; ring
    have hfin : T ^ (m - j.1) = T * T ^ (m - j.1 - 1) := by
      rw [← pow_succ', show m - j.1 - 1 + 1 = m - j.1 by have := j.2; omega]
    rw [← add_assoc, ← add_assoc]; change S₀ + S₁ + S₂ + S₃ = _
    rw [h123, hS3, ← mul_add, add_comm ((T - 1) ^ (m - j.1 - 1)),
      sum_geom_step (T - 1) (m - j.1 - 1), hT, hfin]; ring

/-- Characteristic quasi-polynomial of the deletion `B_m \ {x_i + x_j = 0}` for `i < j` and
`q ≥ 2 m + 1`. -/
theorem charQuasiPoly_shiTypeB_erase_sumHyp_zero {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeB m).erase (sumHyp i j 0)) q =
      (q - 2 * m) ^ m + resCharQuasiPoly (shiTypeB m) (sumHyp i j 0) q := by
  have hmem : sumHyp i j 0 ∈ shiTypeB m := mem_shiTypeB_iff.mpr
    (Or.inr (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inr (Or.inl rfl))⟩))
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hmem hH' hne) (by omega),
    charQuasiPoly_shiTypeB hq]

end Papers.arxiv_2509_02043
