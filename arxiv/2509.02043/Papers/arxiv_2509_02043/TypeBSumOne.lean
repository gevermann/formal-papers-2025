module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043 (v3), https://arxiv.org/abs/2509.02043.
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
# Type B Sum-One-Hyperplane Restriction of the Shi Arrangement

Formalizes the characteristic quasi-polynomials of the `{x_i + x_j = 1}` restriction and deletion
of the type `B` Shi arrangement `B_m` for `i < j` (Higashitani–Nakashima 2024, Theorem 1.3,
recalled in Theorem 1.5 of Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, and Satoshi
Ono, *Characteristic quasi-polynomials of deletions of Shi arrangements of type C and type D*,
`arXiv:2509.02043v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeB_sumHyp_one`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeB_erase_sumHyp_one`: restriction and deletion
  formulas for `B_m` on `{x_i + x_j = 1}`.

## Source correspondence

- `main_ver2.tex` lines 199–222 (`\label{typeB}`, recalling
  `[HN2024]` Theorem 1.3): lines 215–219 for `{x_i + x_j = 1}`.
-/

public section

namespace Papers.arxiv_2509_02043

open Finset

/-! ### 1. Hyperplane distinctness, boundary, and counting helpers -/

private lemma coordHyp_ne_sumHyp {m : ℕ} (k : Fin m) {i j : Fin m} (hij : i < j)
    (c₁ c₂ : ℤ) : coordHyp k c₁ ≠ sumHyp i j c₂ := by
  intro h; rw [coordHyp_def, sumHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, _⟩ | ⟨hα, _⟩ <;>
    have hv := LinearMap.congr_fun hα (Pi.single (if k = i then j else i) (1 : ℤ)) <;>
    by_cases hki : k = i <;> simp [hki, hij.ne, hij.ne'] at hv

private lemma mem_modHypRestrictionSet_shiTypeB_sumHyp_one_iff {m q : ℕ} {i j : Fin m}
    (hij : i < j) (x : Fin m → ZMod q) :
    x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q ↔
      x i + x j = 1 ∧ (∀ s : Fin m, x s ≠ 0 ∧ x s ≠ 1) ∧
      (∀ a b : Fin m, a < b →
        x a - x b ≠ 0 ∧ x a - x b ≠ 1 ∧ x a + x b ≠ 0 ∧ ((a ≠ i ∨ b ≠ j) → x a + x b ≠ 1)) := by
  have hD {a b : Fin m} (hab : a < b) {H} (hH : H = diffHyp a b 0 ∨ H = diffHyp a b 1 ∨
      H = sumHyp a b 0 ∨ H = sumHyp a b 1) : H ∈ shiTypeB m :=
    mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, hH⟩))
  have hmem : sumHyp i j 1 ∈ shiTypeB m := hD hij (Or.inr (Or.inr (Or.inr rfl)))
  rw [mem_modHypRestrictionSet_iff_of_irred
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hmem hH' hne)]
  simp only [mem_modHyperplaneSet_sumHyp, Int.cast_one]
  have hB {s : Fin m} {c : ℤ} (hc : c = 0 ∨ c = 1) : coordHyp s c ∈ shiTypeB m :=
    mem_shiTypeB_iff.mpr (Or.inl ⟨s, by rcases hc with rfl | rfl <;> tauto⟩)
  refine ⟨fun ⟨hxij, hall⟩ ↦ ⟨hxij, fun s ↦ ⟨?_, ?_⟩, fun a b hab ↦ ⟨?_, ?_, ?_, fun hne ↦ ?_⟩⟩,
      fun ⟨hxij, h1, hpair⟩ ↦ ⟨hxij, fun H' hH' hne ↦ ?_⟩⟩
  · simpa using hall _ (hB (Or.inl rfl)) (coordHyp_ne_sumHyp s hij 0 1)
  · simpa using hall _ (hB (Or.inr rfl)) (coordHyp_ne_sumHyp s hij 1 1)
  · simpa using hall _ (hD hab (Or.inl rfl)) (shiPair_diffHyp_ne_sumHyp hab hij 0 1)
  · simpa using hall _ (hD hab (Or.inr (Or.inl rfl))) (shiPair_diffHyp_ne_sumHyp hab hij 1 1)
  · simpa using hall _ (hD hab (Or.inr (Or.inr (Or.inl rfl))))
      (by rw [ne_eq, shiPair_sumHyp_eq_sumHyp_iff hab hij]; simp)
  · simpa using hall _ (hD hab (Or.inr (Or.inr (Or.inr rfl))))
      (by rw [ne_eq, shiPair_sumHyp_eq_sumHyp_iff hab hij]; tauto)
  · rcases mem_shiTypeB_iff.mp hH' with ⟨s, hc⟩ | hD'
    · rcases hc with rfl | rfl <;> [simpa using (h1 s).1; simpa using (h1 s).2]
    · obtain ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD' <;>
        [simpa using (hpair a b hab).1; simpa using (hpair a b hab).2.1;
         simpa using (hpair a b hab).2.2.1;
         simpa using (hpair a b hab).2.2.2 (not_and_or.mp fun ⟨ha, hb⟩ ↦ hne (by rw [ha, hb]))]

private abbrev SumOneCoreSet (n q : ℕ) (i j : Fin n) (cHalf : Prop) (P_T : Fin n → Prop) :=
  {y : Fin n → ZMod q //
    y i + y j = 1 ∧ (∀ s : Fin n, y s ≠ 0 ∧ y s ≠ 1 ∧ 2 * y s ≠ 0) ∧
    (∀ a b : Fin n, a < b →
      y a - y b ≠ 0 ∧ y a - y b ≠ 1 ∧ y a + y b ≠ 0 ∧ ((a ≠ i ∨ b ≠ j) → y a + y b ≠ 1)) ∧
    (cHalf → ∀ s : Fin n, y s + halfMod q ≠ 1 ∧ (P_T s → halfMod q - y s ≠ 1))}

private lemma three_le_of_distinct {m : ℕ} {i j k : Fin m} (hij : i < j) (hki : k ≠ i)
    (hkj : k ≠ j) : 3 ≤ m := by
  have := Finset.card_le_univ ({i, j, k} : Finset (Fin m))
  rw [card_insert_of_notMem (by simp [hij.ne, hki.symm]), card_pair hkj.symm] at this
  simpa using this

private lemma circleVal_symm {q : ℕ} (hq0 : 0 < q) {z : ZMod q} (hz : 2 * z ≠ 0) :
    circleVal q ((circleEquiv q hq0).symm ⟨z, hz⟩) = z :=
  (circleEquiv_apply q hq0 _).symm.trans
    (congrArg Subtype.val ((circleEquiv q hq0).apply_symm_apply ⟨z, hz⟩))

private lemma circleEquiv_symm_val {q : ℕ} (hq0 : 0 < q) (p : Fin ((q - 1) / 2) × Bool)
    (hp : 2 * circleVal q p ≠ 0) : (circleEquiv q hq0).symm ⟨circleVal q p, hp⟩ = p :=
  (circleEquiv q hq0).injective (Subtype.ext (by simp))

private lemma circleVal_typeB_conds {q : ℕ} (hq : 3 ≤ q) (p : Fin ((q - 1) / 2) × Bool) :
    (circleVal q p ≠ 0 ∧ circleVal q p ≠ 1 ∧ 2 * circleVal q p ≠ 0) ↔
      ¬ (p.1.1 = 0 ∧ p.2 = true) :=
  ⟨fun h hp ↦ h.2.1 ((circleVal_eq_one_iff hq).mpr hp), fun h ↦
    ⟨fun h0 ↦ two_mul_circleVal_ne_zero (by omega) p (by rw [h0, mul_zero]),
      fun h1 ↦ h ((circleVal_eq_one_iff hq).mp h1), two_mul_circleVal_ne_zero (by omega) p⟩⟩

private lemma circleVal_halfMod_conds {q : ℕ} (he : Even q) (hq : 4 ≤ q)
    {p : Fin ((q - 1) / 2) × Bool} {P : Prop} :
    (circleVal q p + halfMod q ≠ 1 ∧ (P → halfMod q - circleVal q p ≠ 1)) ↔
      ¬ (p.1.1 = (q - 1) / 2 - 1 ∧ p.2 = false) ∧
      (P → ¬ (p.1.1 = (q - 1) / 2 - 1 ∧ p.2 = true)) := by
  have hp := p.1.2
  rw [ne_eq, add_comm, halfMod_def, halfMod_add_circleVal_eq_one_iff he hq,
    ne_eq, halfMod_sub_circleVal_eq_one_iff he hq]
  exact and_congr (not_congr (and_congr_left fun _ ↦ by omega))
    (imp_congr_right fun _ ↦ not_congr (and_congr_left fun _ ↦ by omega))

private lemma no_zero_true_iff_of_boundary {ι : Type*} [Finite ι] [LinearOrder ι]
    {M K : ℕ} (hK : 0 < K) {f : ι → Fin M × Bool} {box : ι → Fin K × Bool}
    (hside : ∀ r, (f r).2 = (box r).2)
    (hzero : ∀ r, (f r).1.1 = 0 ↔ (box r).1.1 = 0 ∧ ∀ r', ¬ colBefore box r' r) :
    (∀ r, ¬ ((f r).1.1 = 0 ∧ (f r).2 = true)) ↔ ∀ r, box r ≠ (⟨0, hK⟩, true) := by
  have := Fintype.ofFinite ι; refine ⟨fun hf r hr ↦ ?_, fun hbox r ⟨h1, h2⟩ ↦
    hbox r (Prod.ext (Fin.ext ((hzero r).mp h1).1) ((hside r).symm.trans h2))⟩
  obtain ⟨u, huS, hmin⟩ := exists_min_image (univ.filter fun s ↦ box s = (⟨0, hK⟩, true)) id
    ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  have hu : box u = (⟨0, hK⟩, true) := (mem_filter.mp huS).2
  refine hf u ⟨(hzero u).mpr ⟨by simp [hu], fun r' hcb ↦ ?_⟩, by rw [hside, hu]⟩
  rcases (colBefore_def box r' u).mp hcb with
    hlt | ⟨heq, ⟨_, huf⟩ | ⟨hrt, _, hlt⟩ | ⟨_, huf, _⟩⟩ <;> try simp [hu] at huf
  · simp only [hu, Fin.lt_def] at hlt; omega
  · exact not_le_of_gt hlt (hmin r' (mem_filter.mpr ⟨mem_univ _, Prod.ext (by rw [heq, hu]) hrt⟩))

private lemma no_last_upper_iff_of_boundary {ι : Type*} [Finite ι] [LinearOrder ι]
    {M K : ℕ} {f : ι → Fin M × Bool} {box : ι → Fin (K + 1) × Bool}
    (hside : ∀ r, (f r).2 = (box r).2)
    (hlast : ∀ r, (f r).1.1 = M - 1 ↔ (box r).1.1 = K ∧ ∀ r', ¬ colBefore box r r')
    (hnoF : ∀ r, box r ≠ (Fin.last K, false)) (P : ι → Prop) (hup : ∀ a b, P a → a ≤ b → P b) :
    (∀ r, P r → ¬ ((f r).1.1 = M - 1 ∧ (f r).2 = true)) ↔
      ∀ r, P r → box r ≠ (Fin.last K, true) := by
  have := Fintype.ofFinite ι
  refine ⟨fun hf r hPr hr ↦ ?_, fun hbox r hPr ⟨h1, h2⟩ ↦ hbox r hPr (Prod.ext
    (Fin.ext (by simpa [Fin.val_last] using ((hlast r).mp h1).1)) ((hside r).symm.trans h2))⟩
  obtain ⟨u, huS, hmax⟩ := exists_max_image (univ.filter fun s ↦ box s = (Fin.last K, true)) id
    ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  have hu : box u = (Fin.last K, true) := (mem_filter.mp huS).2
  refine hf u (hup r u hPr (hmax r (mem_filter.mpr ⟨mem_univ _, hr⟩)))
    ⟨(hlast u).mpr ⟨by simp [hu, Fin.val_last], fun r' hcb ↦ ?_⟩, by rw [hside, hu]⟩
  rcases (colBefore_def box u r').mp hcb with
    hlt | ⟨heq, ⟨_, hrf⟩ | ⟨_, hrt, hlt⟩ | ⟨huf, _⟩⟩ <;> try simp [hu] at huf
  · have := (box r').1.2; simp only [hu, Fin.lt_def, Fin.val_last] at hlt; omega
  · exact hnoF r' (Prod.ext (by rw [← heq, hu]) hrf)
  · exact not_le_of_gt hlt
      (hmax r' (mem_filter.mpr ⟨mem_univ _, Prod.ext (by rw [← heq, hu]) hrt⟩))

private lemma natCard_sigma_const {A : Type*} {B : A → Type*} [Finite A] [∀ a, Finite (B a)]
    {c : ℕ} (hc : ∀ a, Nat.card (B a) = c) : Nat.card (Σ a, B a) = Nat.card A * c := by
  have := Fintype.ofFinite A; have : ∀ a, Fintype (B a) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_sigma, sum_congr rfl (fun a _ ↦ hc a), sum_const, card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul]

private lemma natCard_avoid3 {U : Type*} [Finite U] {u₁ u₂ u₃ : U}
    (P₁ P₂ P₃ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃]
    (h12 : P₁ → P₂ → u₁ ≠ u₂) (h13 : P₁ → P₃ → u₁ ≠ u₃) (h23 : P₂ → P₃ → u₂ ≠ u₃) :
    Nat.card {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂) ∧ (P₃ → u ≠ u₃)} =
      Nat.card U - ((if P₁ then 1 else 0) + (if P₂ then 1 else 0) + if P₃ then 1 else 0) := by
  have := Classical.decEq U; have := Fintype.ofFinite U
  let S (P : Prop) [Decidable P] (u : U) : Finset U := if P then {u} else ∅
  have hS (P : Prop) [Decidable P] (u : U) : (S P u).card = if P then 1 else 0 := by
    dsimp only [S]; split_ifs <;> simp
  have hd {P Q : Prop} [Decidable P] [Decidable Q] {a b : U} (hab : P → Q → a ≠ b) :
      Disjoint (S P a) (S Q b) := disjoint_left.mpr fun x hx hy ↦ by
    dsimp only [S] at hx hy; split_ifs at hx hy <;> simp_all
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ by
        dsimp only [S]; by_cases P₁ <;> by_cases P₂ <;> by_cases P₃ <;> simp_all :
        {u : U // _} ≃ {u : U // u ∉ S P₁ u₁ ∪ S P₂ u₂ ∪ S P₃ u₃}),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe,
    card_union_of_disjoint (disjoint_union_left.mpr ⟨hd h13, hd h23⟩),
    card_union_of_disjoint (hd h12), hS, hS, hS, Nat.card_eq_fintype_card]

private lemma natCard_avoid2 {U : Type*} [Finite U] {u₁ u₂ : U}
    (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂] (h12 : P₁ → P₂ → u₁ ≠ u₂) :
    Nat.card {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂)} =
      Nat.card U - ((if P₁ then 1 else 0) + if P₂ then 1 else 0) := by
  simpa using (Nat.card_congr (Equiv.subtypeEquivRight fun (_ : U) ↦ by simp)).trans
    (natCard_avoid3 (u₃ := u₁) P₁ P₂ False h12 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim))

private lemma boxEquiv_avoid_last_false_lower_iff {α : Type*} [Fintype α] [LinearOrder α]
    {M : ℕ} (hL : Fintype.card α ≤ M) (hM : 0 < M)
    (box : α → Fin (M - Fintype.card α + 1) × Bool) (P : α → Prop)
    (hdn : ∀ a b, P b → a ≤ b → P a) :
    (∀ a, P a → ¬ (((boxEquiv hL box).1 a).1.1 = M - 1 ∧ ((boxEquiv hL box).1 a).2 = false)) ↔
      ∀ a, P a → box a ≠ (Fin.last (M - Fintype.card α), false) := by
  refine ⟨fun h a hPa hba ↦ ?_, fun h a hPa hf ↦
    h a hPa ((boxEquiv_col_last_false_iff hL hM box a).mp hf).1⟩
  obtain ⟨aMin, haMinS, hmin⟩ := exists_min_image (univ.filter fun r ↦
    box r = (Fin.last (M - Fintype.card α), false)) id ⟨a, mem_filter.mpr ⟨mem_univ _, hba⟩⟩
  exact h aMin (hdn aMin a hPa (hmin a (mem_filter.mpr ⟨mem_univ _, hba⟩)))
    ((boxEquiv_col_last_false_iff hL hM box aMin).mpr ⟨(mem_filter.mp haMinS).2,
      fun r hr ↦ hmin r (mem_filter.mpr ⟨mem_univ _, hr⟩)⟩)

private lemma sum_split_three_regions {m : ℕ} {i j : Fin m} (hij : i < j) (f : Fin m → ℕ) :
    ∑ k ∈ univ.filter (fun k : Fin m ↦ k ≠ i ∧ k ≠ j), f k =
      (∑ t : Fin i.1, f ⟨t.1, lt_trans t.2 i.2⟩) +
      (∑ t : Fin (j.1 - i.1 - 1), f ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) +
      (∑ t : Fin (m - j.1 - 1), f ⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) := by
  classical
  have hbij (a d : ℕ) (hdm : a + d ≤ m) (P : Fin m → Prop) [DecidablePred P]
      (hiff : ∀ r : Fin m, P r ↔ a ≤ r.1 ∧ r.1 < a + d) :
      ∑ k ∈ univ.filter P, f k =
        ∑ t : Fin d, f ⟨a + t.1, lt_of_lt_of_le (Nat.add_lt_add_left t.2 a) hdm⟩ :=
    sum_bij (fun k hk ↦ ⟨k.1 - a, by have := (hiff k).mp (mem_filter.mp hk).2; omega⟩)
      (fun _ _ ↦ mem_univ _) (fun k₁ h₁ k₂ h₂ e ↦ Fin.ext (by
        have := (hiff k₁).mp (mem_filter.mp h₁).2; have := (hiff k₂).mp (mem_filter.mp h₂).2
        have := congrArg Fin.val e; dsimp at this; omega))
      (fun t _ ↦ ⟨⟨a + t.1, lt_of_lt_of_le (Nat.add_lt_add_left t.2 a) hdm⟩,
        mem_filter.mpr ⟨mem_univ _, (hiff _).mpr ⟨Nat.le_add_right _ _, by dsimp; omega⟩⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun k hk ↦ congrArg f
        (Fin.ext (by have := (hiff k).mp (mem_filter.mp hk).2; dsimp; omega)))
  have hU : (univ.filter fun k : Fin m ↦ k ≠ i ∧ k ≠ j) =
      (univ.filter (· < i)) ∪ (univ.filter fun k ↦ i < k ∧ k < j) ∪ (univ.filter (j < ·)) := by
    ext k; simp only [mem_filter, mem_union, mem_univ, true_and, ne_eq, Fin.ext_iff, Fin.lt_def]
    have := hij; omega
  rw [hU, sum_union (disjoint_union_left.mpr ⟨disjoint_filter.mpr fun _ _ h1 h3 ↦
        lt_asymm (lt_trans h1 hij) h3, disjoint_filter.mpr fun _ _ h2 h3 ↦ lt_asymm h2.2 h3⟩),
    sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2.1),
    hbij 0 i.1 (by omega) (· < i) (fun r ↦ by simp only [Fin.lt_def]; omega),
    hbij (i.1 + 1) (j.1 - i.1 - 1) (by have := hij; have := j.2; omega)
      (fun k ↦ i < k ∧ k < j) (fun r ↦ by simp only [Fin.lt_def]; omega),
    hbij (j.1 + 1) (m - j.1 - 1) (by have := j.2; omega) (fun r : Fin m ↦ j < r)
      (fun r ↦ by simp only [Fin.lt_def]; have := r.2; omega)]; simp only [Nat.zero_add]

private lemma prod_filter_split_cut {n : ℕ} {i j : Fin n} (hij : i < j) (cut : ℕ)
    (vLT1 vLT2 vM1 vM2 vGT1 vGT2 : ℕ) (f : {s : Fin n // s ≠ i ∧ s ≠ j} → ℕ)
    (h1 : ∀ s, s.1 < i → s.1.1 < cut → f s = vLT1) (h2 : ∀ s, s.1 < i → cut ≤ s.1.1 → f s = vLT2)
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
  have pSplit (a b v1 v2 : ℕ) (hbm : b ≤ n) (hr : ∀ r ∈ Ico a b, r ≠ i.1 ∧ r ≠ j.1)
      (hf1 : ∀ s : β, s.1.1 ∈ Ico a b → s.1.1 < cut → f s = v1)
      (hf2 : ∀ s : β, s.1.1 ∈ Ico a b → cut ≤ s.1.1 → f s = v2) :
      ∏ s ∈ univ.filter (fun s : β ↦ s.1.1 ∈ Ico a b), f s =
        v1 ^ (min b cut - a) * v2 ^ (b - max a cut) := by
    have pIco (l u v : ℕ) (hul : l ≤ u → a ≤ l ∧ u ≤ b)
        (hf : ∀ s : β, s.1.1 ∈ Ico l u → f s = v) :
        ∏ s ∈ univ.filter (fun s : β ↦ s.1.1 ∈ Ico l u), f s = v ^ (u - l) := by
      rw [prod_congr rfl fun s hs ↦ hf s (mem_filter.mp hs).2, prod_const, ← Nat.card_Ico]
      refine congrArg (v ^ ·) <| card_bij (fun s _ ↦ s.1.1) (fun _ h ↦ (mem_filter.mp h).2)
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h)) fun t ht ↦ ?_
      have htu := mem_Ico.mp ht; have ⟨hal, hub⟩ := hul (le_of_lt (lt_of_le_of_lt htu.1 htu.2))
      have hne := hr t (mem_Ico.mpr ⟨hal.trans htu.1, htu.2.trans_le hub⟩)
      exact ⟨⟨⟨t, lt_of_lt_of_le (htu.2.trans_le hub) hbm⟩, Fin.ne_of_val_ne hne.1,
        Fin.ne_of_val_ne hne.2⟩, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩
    rw [← prod_filter_mul_prod_filter_not _ (fun s : β ↦ s.1.1 < cut),
      show (univ.filter fun s : β ↦ s.1.1 ∈ Ico a b).filter (fun s : β ↦ s.1.1 < cut) =
        univ.filter fun s : β ↦ s.1.1 ∈ Ico a (min b cut) by ext s; simp [lt_min_iff]; tauto,
      show (univ.filter fun s : β ↦ s.1.1 ∈ Ico a b).filter (fun s : β ↦ ¬ s.1.1 < cut) =
        univ.filter fun s : β ↦ s.1.1 ∈ Ico (max a cut) b by ext s; simp [max_le_iff]; tauto,
      pIco a (min b cut) v1 (fun _ ↦ ⟨le_rfl, min_le_left _ _⟩) (fun s hs ↦ hf1 s
        (Ico_subset_Ico_right (min_le_left _ _) hs) (by have := (mem_Ico.mp hs).2; omega)),
      pIco (max a cut) b v2 (fun _ ↦ ⟨le_max_left _ _, le_rfl⟩) (fun s hs ↦ hf2 s
        (Ico_subset_Ico_left (le_max_left _ _) hs) (by have := (mem_Ico.mp hs).1; omega))]
  rw [show (univ : Finset β) = (univ.filter fun s : β ↦ s.1.1 ∈ Ico 0 i.1) ∪
      (univ.filter fun s : β ↦ s.1.1 ∈ Ico (i.1 + 1) j.1) ∪
      (univ.filter fun s : β ↦ s.1.1 ∈ Ico (j.1 + 1) n) by
      ext s; simp only [mem_univ, mem_union, mem_filter, mem_Ico, true_and, true_iff]
      have := Fin.val_ne_of_ne s.2.1; have := Fin.val_ne_of_ne s.2.2; have := s.1.2; omega,
    prod_union (disjoint_union_left.mpr ⟨disjoint_filter.mpr fun _ _ a b ↦ by
        rw [mem_Ico] at a b; have := hij; omega,
      disjoint_filter.mpr fun _ _ a b ↦ by rw [mem_Ico] at a b; omega⟩),
    prod_union (disjoint_filter.mpr fun _ _ a b ↦ by rw [mem_Ico] at a b; omega),
    pSplit 0 i.1 vLT1 vLT2 i.2.le (fun r h ↦ by rw [mem_Ico] at h; have := hij; omega)
      (fun s hs ↦ h1 s (mem_Ico.mp hs).2) (fun s hs ↦ h2 s (mem_Ico.mp hs).2),
    pSplit (i.1 + 1) j.1 vM1 vM2 j.2.le (fun r h ↦ by rw [mem_Ico] at h; omega)
      (fun s hs ↦ h3 s (mem_Ico.mp hs).1 (mem_Ico.mp hs).2)
      (fun s hs ↦ h4 s (mem_Ico.mp hs).1 (mem_Ico.mp hs).2),
    pSplit (j.1 + 1) n vGT1 vGT2 le_rfl (fun r h ↦ by rw [mem_Ico] at h; have := hij; omega)
      (fun s hs ↦ h5 s (mem_Ico.mp hs).1) (fun s hs ↦ h6 s (mem_Ico.mp hs).1)]
  simp only [Nat.sub_zero, max_eq_right (Nat.zero_le _)]; ring

private noncomputable def removeCoord_sumHyp_one_at_halfMod_equiv {m q : ℕ} {i j k : Fin m}
    (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) (hq : 2 * m + 1 ≤ q) (he : Even q) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q ∧ x k = halfMod q} ≃
    SumOneCoreSet (m - 1) q ((finRemoveOrderIso k).symm ⟨i, hki.symm⟩)
      ((finRemoveOrderIso k).symm ⟨j, hkj.symm⟩) True (fun r ↦ k.1 ≤ r.1) :=
  let iso := finRemoveOrderIso k
  let i' := iso.symm ⟨i, hki.symm⟩; let j' := iso.symm ⟨j, hkj.symm⟩
  have hq8 : 8 ≤ q := by have := three_le_of_distinct hij hki hkj; rcases he with ⟨t, rfl⟩; omega
  have hval {s} (hs : s ≠ k) : (iso (iso.symm ⟨s, hs⟩)).1 = s :=
    congrArg Subtype.val (iso.apply_symm_apply ⟨s, hs⟩)
  have hisoi := hval hki.symm; have hisoj := hval hkj.symm
  have hne {s s'} (hs' : (iso s').1 = s) (a) : (iso a).1 ≠ s ↔ a ≠ s' := by
    rw [← hs']; exact (Subtype.coe_injective.comp iso.injective).ne_iff
  { toFun := fun ⟨x, hxR, hxk⟩ ↦ by
      have hx := (mem_modHypRestrictionSet_shiTypeB_sumHyp_one_iff hij x).mp hxR
      let y : Fin (m - 1) → ZMod q := fun r ↦ x (iso r).1
      have hy2 (r) : 2 * y r ≠ 0 := fun h2 ↦
        ((two_mul_eq_zero_iff_even he (by omega)).mp h2).elim (hx.2.1 _).1 fun hh ↦ by
          rw [← halfMod_def, ← hxk] at hh
          rcases lt_or_gt_of_ne (iso r).2 with h | h <;>
            [exact (hx.2.2 _ k h).1 (sub_eq_zero.mpr hh);
             exact (hx.2.2 k _ h).1 (sub_eq_zero.mpr hh.symm)]
      refine ⟨y, by dsimp [y]; rw [hisoi, hisoj]; exact hx.1,
        fun r ↦ ⟨(hx.2.1 _).1, (hx.2.1 _).2, hy2 r⟩, fun a b hab ↦ ?_, fun _ r ↦ ⟨?_, ?_⟩⟩
      · have hp := hx.2.2 (iso a).1 (iso b).1 (iso.lt_iff_lt.mpr hab)
        exact ⟨hp.1, hp.2.1, hp.2.2.1,
          fun h ↦ hp.2.2.2 (Or.imp (hne hisoi a).mpr (hne hisoj b).mpr h)⟩
      · rcases lt_or_gt_of_ne (iso r).2 with h | h <;> intro h1
        · exact (hx.2.2 _ k h).2.2.2 (Or.inr hkj) (by dsimp [y] at h1; rwa [hxk])
        · exact (hx.2.2 k _ h).2.2.2 (Or.inl hki) (by dsimp [y] at h1; rwa [hxk, add_comm])
      · exact fun hkr h ↦ (hx.2.2 k _ ((finRemoveOrderIso_gt_iff k r).mpr hkr)).2.1
          (by dsimp [y] at h; rwa [hxk])
    invFun := fun ⟨y, hyij, hy1, hypair, hyh⟩ ↦ by
      let x : Fin m → ZMod q := fun s ↦ if h : s = k then halfMod q else y (iso.symm ⟨s, h⟩)
      have hxk : x k = halfMod q := by simp [x]
      have hk2 : 2 * halfMod q = 0 := by
        rw [halfMod_def]; exact (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl)
      have hnz (r) : y r - halfMod q ≠ 0 := fun h ↦ (hy1 r).2.2 (sub_eq_zero.mp h ▸ hk2)
      have hadd0 (r) : y r + halfMod q ≠ 0 := fun h ↦
        (hy1 r).2.2 (by rw [eq_neg_of_add_eq_zero_left h, neg_halfMod he (by omega)]; exact hk2)
      refine ⟨x, (mem_modHypRestrictionSet_shiTypeB_sumHyp_one_iff hij x).mpr
          ⟨by simp only [x, hki.symm, hkj.symm, ↓reduceDIte]; exact hyij, fun s ↦ ?_,
           fun a b hab ↦ ?_⟩, hxk⟩
      · by_cases hsk : s = k
        · subst s; rw [hxk]; exact ⟨halfMod_ne_zero he (by omega), halfMod_ne_one he (by omega)⟩
        · simp only [x, hsk, ↓reduceDIte]; exact ⟨(hy1 _).1, (hy1 _).2.1⟩
      · by_cases hak : a = k
        · subst a; let r := iso.symm ⟨b, hab.ne'⟩
          rw [hxk, show x b = y r by simp [x, hab.ne', r]]
          exact ⟨fun h ↦ hnz r (by rw [sub_eq_zero.mp h, sub_self]),
            (hyh trivial r).2 ((finRemoveOrderIso_gt_iff k r).mp
              (by rw [hval hab.ne']; exact hab)),
            add_comm (halfMod q) (y r) ▸ hadd0 r,
            fun _ ↦ add_comm (halfMod q) (y r) ▸ (hyh trivial r).1⟩
        · by_cases hbk : b = k
          · subst b; let r := iso.symm ⟨a, hak⟩
            rw [hxk, show x a = y r by simp [x, hak, r]]
            exact ⟨hnz r,
              by rw [sub_eq_add_neg, neg_halfMod he (by omega)]; exact (hyh trivial r).1,
              hadd0 r, fun _ ↦ (hyh trivial r).1⟩
          · have hp := hypair (iso.symm ⟨a, hak⟩) (iso.symm ⟨b, hbk⟩) (iso.symm.lt_iff_lt.mpr hab)
            simp only [x, hak, hbk, ↓reduceDIte]
            exact ⟨hp.1, hp.2.1, hp.2.2.1, fun h ↦ hp.2.2.2 (Or.imp
              (fun ha ↦ (hne hisoi _).mp (by rw [hval hak]; exact ha))
              (fun hb ↦ (hne hisoj _).mp (by rw [hval hbk]; exact hb)) h)⟩
    left_inv := fun ⟨x, _, hxk⟩ ↦ Subtype.ext <| funext fun s ↦ by
      dsimp; split_ifs with h <;> [exact h ▸ hxk.symm; exact congrArg x (hval h)]
    right_inv := fun ⟨_, _, _, _, _⟩ ↦ Subtype.ext <| funext fun r ↦ by simp [(iso r).2] }

private lemma card_shiTypeB_sumHyp_one_no_halfMod {m q : ℕ} {i j : Fin m} (hij : i < j)
    (P : (Fin m → ZMod q) → Prop)
    (hP : ∀ x, P x ↔ x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q ∧ ∀ r, 2 * x r ≠ 0) :
    Nat.card {x : Fin m → ZMod q // P x} =
      Nat.card (SumOneCoreSet m q i j False (fun _ ↦ False)) :=
  Nat.card_congr
    { toFun := fun ⟨x, hxP⟩ ↦
        have ⟨hxR, hx2⟩ := (hP x).mp hxP
        have hx := (mem_modHypRestrictionSet_shiTypeB_sumHyp_one_iff hij x).mp hxR
        ⟨x, hx.1, fun s ↦ ⟨(hx.2.1 s).1, (hx.2.1 s).2, hx2 s⟩, hx.2.2, fun h ↦ h.elim⟩
      invFun := fun ⟨y, hyij, hy1, hypair, _⟩ ↦
        ⟨y, (hP y).mpr ⟨(mem_modHypRestrictionSet_shiTypeB_sumHyp_one_iff hij y).mpr
          ⟨hyij, fun s ↦ ⟨(hy1 s).1, (hy1 s).2.1⟩, hypair⟩, fun s ↦ (hy1 s).2.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-! ### 2. Restriction and deletion on `{x_i + x_j = 1}` -/

private def SumOneColCond (n q : ℕ) (i j : Fin n) (cHalf : Prop) (P_T : Fin n → Prop)
    (f : {f : Fin n → Fin ((q - 1) / 2) × Bool //
      IsShiftAntipodalColConfig ((q - 1) / 2) i j f}) : Prop :=
  (∀ r : Fin n, ¬ ((f.1 r).1.1 = 0 ∧ (f.1 r).2 = true)) ∧
  (cHalf → ∀ r : Fin n, ¬ ((f.1 r).1.1 = (q - 1) / 2 - 1 ∧ (f.1 r).2 = false)) ∧
  (cHalf → ∀ r : Fin n, P_T r → ¬ ((f.1 r).1.1 = (q - 1) / 2 - 1 ∧ (f.1 r).2 = true))

private noncomputable def sumOneCore_toFun {n q : ℕ} {i j : Fin n} (hij : i < j)
    (hq : 2 * n + 1 ≤ q) {cHalf : Prop} (hcHalf : cHalf → Even q ∧ 2 * n + 3 ≤ q)
    {P_T : Fin n → Prop} (y : SumOneCoreSet n q i j cHalf P_T) :
    {f : {f : Fin n → Fin ((q - 1) / 2) × Bool //
      IsShiftAntipodalColConfig ((q - 1) / 2) i j f} //
      SumOneColCond n q i j cHalf P_T f} :=
  have hq5 : 5 ≤ q := by have := hij; have := j.2; omega
  have hq0 : 0 < q := by omega
  let f : Fin n → Fin ((q - 1) / 2) × Bool :=
    fun r ↦ (circleEquiv q hq0).symm ⟨y.1 r, (y.2.2.1 r).2.2⟩
  have hfval (r) : circleVal q (f r) = y.1 r := circleVal_symm hq0 _
  have hcolne {a b : Fin n} (hab : a ≠ b) : (f a).1 ≠ (f b).1 := by
    rw [← circleVal_ne_and_add_ne_zero_iff hq0, hfval, hfval]
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨sub_ne_zero.mp (y.2.2.2.1 a b h).1, (y.2.2.2.1 a b h).2.2.1⟩
    · exact ⟨(sub_ne_zero.mp (y.2.2.2.1 b a h).1).symm,
        add_comm (y.1 a) (y.1 b) ▸ (y.2.2.2.1 b a h).2.2.1⟩
  have hsub {a b} (hab : a < b) :=
    circleVal_sub_eq_one_iff_of_col_ne (by omega) (hcolne hab.ne)
  have hhm (hc : cHalf) (r) :=
    (circleVal_halfMod_conds (hcHalf hc).1 (by have := (hcHalf hc).2; omega) (P := P_T r)).mp
      ⟨by rw [hfval]; exact (y.2.2.2.2 hc r).1, fun h ↦ by rw [hfval]; exact (y.2.2.2.2 hc r).2 h⟩
  ⟨⟨f, (isShiftAntipodalColConfig_def ((q - 1) / 2) i j f).mpr
      ⟨fun _ _ ↦ hcolne,
        (circleVal_add_eq_one_iff_of_col_ne (by omega) (hcolne hij.ne)).mp
          (hfval i ▸ hfval j ▸ y.2.1),
        fun a b hset ha hb heq ↦ by
          have hab : a ≠ b := fun h ↦ by subst h; nomatch ha.symm.trans hb
          have h1 : y.1 a + y.1 b = 1 := hfval a ▸ hfval b ▸
            (circleVal_add_eq_one_iff_of_col_ne (by omega) (hcolne hab)).mpr
              (Or.inl ⟨ha, hb, heq⟩)
          rcases lt_or_gt_of_ne hab with h | h
          · exact (y.2.2.2.1 a b h).2.2.2
              (not_and_or.mp fun h' ↦ hset (by rw [h'.1, h'.2])) h1
          · exact (y.2.2.2.1 b a h).2.2.2
              (not_and_or.mp fun ⟨hb', ha'⟩ ↦ hset (by rw [hb', ha', Finset.pair_comm]))
              (add_comm (y.1 a) (y.1 b) ▸ h1),
        fun a b hab ha hb e ↦
          (y.2.2.2.1 a b hab).2.1 (hfval a ▸ hfval b ▸ (hsub hab).mpr (Or.inl ⟨ha, hb, e⟩)),
        fun a b hab ha hb e ↦
          (y.2.2.2.1 a b hab).2.1 (hfval a ▸ hfval b ▸ (hsub hab).mpr (Or.inr ⟨ha, hb, e⟩))⟩⟩,
    fun r h1 ↦ (y.2.2.1 r).2.1 (hfval r ▸ (circleVal_eq_one_iff (by omega)).mpr h1),
    fun hc r ↦ (hhm hc r).1, fun hc r hPr ↦ (hhm hc r).2 hPr⟩

private def sumOneCore_invFun {n q : ℕ} {i j : Fin n} (hij : i < j) (hq : 2 * n + 1 ≤ q)
    {cHalf : Prop} (hcHalf : cHalf → Even q ∧ 2 * n + 3 ≤ q) {P_T : Fin n → Prop}
    (f : {f : {f : Fin n → Fin ((q - 1) / 2) × Bool //
      IsShiftAntipodalColConfig ((q - 1) / 2) i j f} //
      SumOneColCond n q i j cHalf P_T f}) :
    SumOneCoreSet n q i j cHalf P_T :=
  have hq5 : 5 ≤ q := by have := hij; have := j.2; omega
  have hq0 : 0 < q := by omega
  ⟨fun r ↦ circleVal q (f.1.1 r), by
    obtain ⟨h1, hpair, h2, h3, h4⟩ :=
      (isShiftAntipodalColConfig_def ((q - 1) / 2) i j f.1.1).mp f.1.2
    refine ⟨(circleVal_add_eq_one_iff_of_col_ne (by omega) (h1 i j hij.ne)).mpr hpair,
      fun r ↦ (circleVal_typeB_conds (by omega) _).mpr (f.2.1 r), fun a b hab ↦ ?_,
      fun hc r ↦ (circleVal_halfMod_conds (hcHalf hc).1
        (by omega)).mpr ⟨f.2.2.1 hc r, f.2.2.2 hc r⟩⟩
    obtain ⟨hne, hadd0⟩ := (circleVal_ne_and_add_ne_zero_iff hq0).mpr (h1 a b hab.ne)
    refine ⟨sub_ne_zero.mpr hne, fun hsub1 ↦ ((circleVal_sub_eq_one_iff_of_col_ne (by omega)
        (h1 a b hab.ne)).mp hsub1).elim (fun ⟨ha, hb, e⟩ ↦ h3 a b hab ha hb e)
        fun ⟨ha, hb, e⟩ ↦ h4 a b hab ha hb e, hadd0, fun hneij hadd1 ↦ ?_⟩
    have hset : ({a, b} : Finset (Fin n)) ≠ {i, j} := fun hs ↦ by
      have ha : a = i ∨ a = j := by have h := hs ▸ mem_insert_self a {b}; simpa using h
      have hb : b = i ∨ b = j := by
        have h := hs ▸ mem_insert_of_mem (mem_singleton_self b); simpa using h
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact hab.ne rfl | exact lt_asymm hab hij | exact hneij.elim (· rfl) (· rfl)
    exact ((circleVal_add_eq_one_iff_of_col_ne (by omega) (h1 a b hab.ne)).mp hadd1).elim
      (fun ⟨ha, hb, e⟩ ↦ h2 a b hset ha hb e)
      fun ⟨hb, ha, e⟩ ↦ h2 b a (Finset.pair_comm a b ▸ hset) hb ha e⟩

private noncomputable def sumOneCore_equiv {n q : ℕ} {i j : Fin n} (hij : i < j)
    (hq : 2 * n + 1 ≤ q) {cHalf : Prop} (hcHalf : cHalf → Even q ∧ 2 * n + 3 ≤ q)
    (P_T : Fin n → Prop) :
    SumOneCoreSet n q i j cHalf P_T ≃
      {f : {f : Fin n → Fin ((q - 1) / 2) × Bool //
        IsShiftAntipodalColConfig ((q - 1) / 2) i j f} //
        SumOneColCond n q i j cHalf P_T f} where
  toFun := sumOneCore_toFun hij hq hcHalf
  invFun := sumOneCore_invFun hij hq hcHalf
  left_inv := fun ⟨_, _, hy1, _, _⟩ ↦ by
    have hq0 : 0 < q := by have := hij; have := j.2; omega
    exact Subtype.ext <| funext fun r ↦ circleVal_symm hq0 (hy1 r).2.2
  right_inv := fun f ↦ by
    have hq0 : 0 < q := by have := hij; have := j.2; omega
    exact Subtype.ext <| Subtype.ext <| funext fun r ↦ circleEquiv_symm_val hq0 (f.1.1 r) _

private def SumOneBoxCond (n K : ℕ) (i j : Fin n) (cHalf : Prop) (P_T : Fin n → Prop)
    (box : {box : Fin n → Fin (K + 1) × Bool // IsShiftAntipodalBox i j box}) : Prop :=
  (∀ r : Fin n, box.1 r ≠ (⟨0, Nat.zero_lt_succ K⟩, true)) ∧
  (cHalf → ∀ r : Fin n, box.1 r ≠ (Fin.last K, false)) ∧
  (cHalf → ∀ r : Fin n, P_T r → box.1 r ≠ (Fin.last K, true))

private noncomputable def sumOneCore_boxEquiv {n q : ℕ} {i j : Fin n} (hij : i < j)
    (hq : 2 * n + 1 ≤ q) (cHalf : Prop) (P_T : Fin n → Prop)
    (hPT_up : ∀ a b : Fin n, P_T a → a ≤ b → P_T b) :
    {f : {f : Fin n → Fin ((q - 1) / 2) × Bool //
      IsShiftAntipodalColConfig ((q - 1) / 2) i j f} //
      SumOneColCond n q i j cHalf P_T f} ≃
      {box : {box : Fin n → Fin ((q - 1) / 2 - n + 1 + 1) × Bool //
        IsShiftAntipodalBox i j box} //
        SumOneBoxCond n ((q - 1) / 2 - n + 1) i j cHalf P_T box} :=
  have hmM : n ≤ (q - 1) / 2 := by have := hij; have := j.2; omega
  (shiftAntipodalBoxEquiv i j hij hmM).subtypeEquiv fun f ↦ by
    let K := (q - 1) / 2 - n + 1
    have hs := fun r ↦ (shiftAntipodalBoxEquiv_side i j hij hmM f r).symm
    have hcl := shiftAntipodalBoxEquiv_col_eq_last_iff i j hij hmM f
    have hF := no_last_false_iff_of_boundary (K := K) hs hcl
    have hU := no_last_upper_iff_of_boundary (K := K) hs hcl
    change SumOneColCond n q i j cHalf P_T f ↔ SumOneBoxCond n K i j cHalf P_T _
    dsimp only [SumOneColCond, SumOneBoxCond]
    exact and_congr (no_zero_true_iff_of_boundary (Nat.zero_lt_succ K) hs
      (shiftAntipodalBoxEquiv_col_eq_zero_iff i j hij hmM f))
      ⟨fun ⟨hcF, hcT⟩ ↦ ⟨fun hc ↦ hF.mp (hcF hc),
         fun hc ↦ (hU (hF.mp (hcF hc)) P_T hPT_up).mp (hcT hc)⟩,
       fun ⟨hcF, hcT⟩ ↦ ⟨fun hc ↦ hF.mpr (hcF hc),
         fun hc ↦ (hU (hcF hc) P_T hPT_up).mpr (hcT hc)⟩⟩

private abbrev SumOneU (K : ℕ) (cHalf : Prop) :=
  {u : Fin (K + 1) × Bool // u ≠ (⟨0, Nat.zero_lt_succ K⟩, true) ∧ (cHalf →
    u ≠ (Fin.last K, false))}

private abbrev SumOneChoiceP (K : ℕ) (cHalf PTi PTj : Prop) :=
  {p : Fin K × Bool // cHalf → (if p.2 = false then PTj else PTi) → p.1.1 + 1 ≠ K}

private def SumOneULow (K : ℕ) (cHalf : Prop) (b : Fin K) : SumOneU K cHalf :=
  ⟨(b.castSucc, false),
    fun h ↦ Bool.noConfusion (congrArg Prod.snd h),
    fun _ h ↦ by
      have hv := congrArg (fun x : Fin (K + 1) × Bool ↦ x.1.1) h
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      have := b.2; omega⟩

private def SumOneUHigh (K : ℕ) (cHalf : Prop) (b : Fin K) : SumOneU K cHalf :=
  ⟨(b.succ, true),
    fun h ↦ by
      have hv := congrArg (fun x : Fin (K + 1) × Bool ↦ x.1.1) h
      simp only [Fin.val_succ] at hv; omega,
    fun _ h ↦ Bool.noConfusion (congrArg Prod.snd h)⟩

private def SumOneUT (K : ℕ) (hK1 : 1 ≤ K) (cHalf : Prop) : SumOneU K cHalf :=
  ⟨(Fin.last K, true),
    fun h ↦ by
      have hv := congrArg (fun p : Fin (K + 1) × Bool ↦ p.1.1) h
      simp only [Fin.val_last] at hv; omega,
    fun _ h ↦ Bool.noConfusion (congrArg Prod.snd h)⟩

private def SumOneFiberPred {n K : ℕ} (hK1 : 1 ≤ K) (i j : Fin n) (cHalf : Prop)
    (P_T : Fin n → Prop) (p : SumOneChoiceP K cHalf (P_T i) (P_T j))
    (s : {s : Fin n // s ≠ i ∧ s ≠ j}) (u : SumOneU K cHalf) : Prop :=
  (cHalf ∧ P_T s.1 → u ≠ SumOneUT K hK1 cHalf) ∧
  ((if p.1.2 = false then s.1 < i else s.1 < j) → u ≠ SumOneULow K cHalf p.1.1) ∧
  ((if p.1.2 = false then s.1 < j else s.1 < i) → u ≠ SumOneUHigh K cHalf p.1.1)

private def sumOne_toFun {n K : ℕ} (hK1 : 1 ≤ K) {i j : Fin n} (cHalf : Prop)
    (P_T : Fin n → Prop)
    (x : {box : {box : Fin n → Fin (K + 1) × Bool // IsShiftAntipodalBox i j box} //
      SumOneBoxCond n K i j cHalf P_T box}) :
    Σ p : SumOneChoiceP K cHalf (P_T i) (P_T j),
      (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
        {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u} :=
  let box := x.1.1
  have hcond := ((isShiftAntipodalBox_def i j box).mp x.1.2).2
  let ab := if (box i).2 = false then (i, j) else (j, i)
  have h_ab2 : (box ab.2).2 = true := by
    have hside := ((isShiftAntipodalBox_def i j box).mp x.1.2).1
    dsimp [ab]; split_ifs <;> [cases hj2 : (box j).2; cases hi2 : (box i).2] <;> simp_all
  let p0 : Fin K × Bool := (⟨(box ab.1).1.1, by
    have := (box ab.2).1.2; have := hcond.1; dsimp [ab] at *; omega⟩, (box i).2)
  have hp0 : cHalf → (if p0.2 = false then P_T j else P_T i) → p0.1.1 + 1 ≠ K :=
    fun hc hP heq ↦ x.2.2.2 hc ab.2
      (by dsimp [ab, p0] at hP ⊢; split_ifs at hP ⊢ <;> exact hP)
      (Prod.ext (Fin.ext (by
        have := Fin.val_last K; have := hcond.1; dsimp [p0, ab] at *; dsimp [box] at *
        omega)) h_ab2)
  ⟨⟨p0, hp0⟩, fun s ↦ ⟨⟨box s.1, x.2.1 s.1, fun hc ↦ x.2.2.1 hc s.1⟩,
    fun ⟨hc, hPs⟩ heq ↦ x.2.2.2 hc s.1 hPs (congrArg Subtype.val heq),
    fun hlt heq ↦ not_le_of_gt (by dsimp [p0] at hlt; split_ifs at hlt ⊢ <;> exact hlt) <|
      hcond.2.1 s.1 <| (congrArg Subtype.val heq).trans (Prod.ext (Fin.ext rfl) rfl),
    fun hlt heq ↦ not_le_of_gt (by dsimp [p0] at hlt; split_ifs at hlt ⊢ <;> exact hlt) <|
      hcond.2.2 s.1 <| (congrArg Subtype.val heq).trans
        (Prod.ext (Fin.ext (by simpa [SumOneUHigh] using hcond.1.symm)) rfl)⟩⟩

private def sumOne_invBox {n K : ℕ} {i j : Fin n} (hK1 : 1 ≤ K) {cHalf : Prop}
    {P_T : Fin n → Prop} (p : SumOneChoiceP K cHalf (P_T i) (P_T j))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u})
    (r : Fin n) : Fin (K + 1) × Bool :=
  if hri : r = i then
    if p.1.2 = false then (SumOneULow K cHalf p.1.1).1 else (SumOneUHigh K cHalf p.1.1).1
  else if hrj : r = j then
    if p.1.2 = false then (SumOneUHigh K cHalf p.1.1).1 else (SumOneULow K cHalf p.1.1).1
  else (g ⟨r, hri, hrj⟩).1.1

private lemma sumOne_invBox_i {n K : ℕ} {i j : Fin n} (hK1 : 1 ≤ K) {cHalf : Prop}
    {P_T : Fin n → Prop} (p : SumOneChoiceP K cHalf (P_T i) (P_T j))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u}) :
    sumOne_invBox hK1 p g i =
      if p.1.2 = false then (SumOneULow K cHalf p.1.1).1
      else (SumOneUHigh K cHalf p.1.1).1 := by
  simp [sumOne_invBox]

private lemma sumOne_invBox_j {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    {cHalf : Prop} {P_T : Fin n → Prop} (p : SumOneChoiceP K cHalf (P_T i) (P_T j))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u}) :
    sumOne_invBox hK1 p g j =
      if p.1.2 = false then (SumOneUHigh K cHalf p.1.1).1
      else (SumOneULow K cHalf p.1.1).1 := by
  simp [sumOne_invBox, hij.ne']

private lemma sumOne_invBox_ne {n K : ℕ} {i j : Fin n} (hK1 : 1 ≤ K) {cHalf : Prop}
    {P_T : Fin n → Prop} (p : SumOneChoiceP K cHalf (P_T i) (P_T j))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u})
    {r : Fin n} (hri : r ≠ i) (hrj : r ≠ j) :
    sumOne_invBox hK1 p g r = (g ⟨r, hri, hrj⟩).1.1 := by
  simp [sumOne_invBox, hri, hrj]

private lemma sumOne_invBox_isShiftAntipodal {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    {cHalf : Prop} {P_T : Fin n → Prop} (p : SumOneChoiceP K cHalf (P_T i) (P_T j))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u}) :
    IsShiftAntipodalBox i j (sumOne_invBox hK1 p g) := by
  rw [isShiftAntipodalBox_def]
  cases hp2 : p.1.2 <;>
    simp only [sumOne_invBox_i, sumOne_invBox_j hij, hp2, Bool.true_eq_false, ↓reduceIte,
      ne_eq, Bool.false_eq_true, not_false_eq_true, SumOneULow, SumOneUHigh, Fin.val_succ,
      Fin.val_castSucc, true_and] <;>
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩ <;>
    (by_cases hri : r = i
     · subst r; first | exact le_rfl | simp [sumOne_invBox_i, hp2, SumOneULow, SumOneUHigh] at hr
     · by_cases hrj : r = j
       · subst r; first | exact le_rfl | exact hij.le
       · by_contra! hlt
         have hfg := (g ⟨r, hri, hrj⟩).2; dsimp only [SumOneFiberPred] at hfg
         rw [sumOne_invBox_ne hK1 p g hri hrj] at hr
         first
         | exact hfg.2.1 (by simp [hp2, hlt]) (Subtype.ext hr)
         | exact hfg.2.2 (by simp [hp2, hlt]) (Subtype.ext hr))

private lemma sumOne_invBox_avoid_i {n K : ℕ} {i j : Fin n} (hK1 : 1 ≤ K) {cHalf : Prop}
    {P_T : Fin n → Prop} (p : SumOneChoiceP K cHalf (P_T i) (P_T j))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u}) :
    sumOne_invBox hK1 p g i ≠ (⟨0, Nat.zero_lt_succ K⟩, true) ∧
      (cHalf → sumOne_invBox hK1 p g i ≠ (Fin.last K, false)) ∧
      (cHalf → P_T i → sumOne_invBox hK1 p g i ≠ (Fin.last K, true)) := by
  rw [sumOne_invBox_i]
  cases hp2 : p.1.2
  · simp only [↓reduceIte]
    refine ⟨(SumOneULow K cHalf p.1.1).2.1, (SumOneULow K cHalf p.1.1).2.2,
      fun _ _ heq ↦ Bool.noConfusion (congrArg Prod.snd heq)⟩
  · simp only [Bool.true_eq_false, ↓reduceIte]
    refine ⟨(SumOneUHigh K cHalf p.1.1).2.1, (SumOneUHigh K cHalf p.1.1).2.2,
      fun hc hPr heq ↦ ?_⟩
    have hv := congrArg (fun x : Fin (K + 1) × Bool ↦ x.1.1) heq
    simp only [SumOneUHigh, Fin.val_succ, Fin.val_last] at hv
    exact p.2 hc (by simp only [hp2, Bool.true_eq_false, ↓reduceIte]; exact hPr) hv

private lemma sumOne_invBox_avoid_j {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    {cHalf : Prop} {P_T : Fin n → Prop} (p : SumOneChoiceP K cHalf (P_T i) (P_T j))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u}) :
    sumOne_invBox hK1 p g j ≠ (⟨0, Nat.zero_lt_succ K⟩, true) ∧
      (cHalf → sumOne_invBox hK1 p g j ≠ (Fin.last K, false)) ∧
      (cHalf → P_T j → sumOne_invBox hK1 p g j ≠ (Fin.last K, true)) := by
  rw [sumOne_invBox_j hij]
  cases hp2 : p.1.2
  · simp only [↓reduceIte]
    refine ⟨(SumOneUHigh K cHalf p.1.1).2.1, (SumOneUHigh K cHalf p.1.1).2.2,
      fun hc hPr heq ↦ ?_⟩
    have hv := congrArg (fun x : Fin (K + 1) × Bool ↦ x.1.1) heq
    simp only [SumOneUHigh, Fin.val_succ, Fin.val_last] at hv
    exact p.2 hc (by simp only [hp2, ↓reduceIte]; exact hPr) hv
  · simp only [Bool.true_eq_false, ↓reduceIte]
    refine ⟨(SumOneULow K cHalf p.1.1).2.1, (SumOneULow K cHalf p.1.1).2.2,
      fun _ _ heq ↦ Bool.noConfusion (congrArg Prod.snd heq)⟩

private lemma sumOne_invBox_cond {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    {cHalf : Prop} {P_T : Fin n → Prop} (p : SumOneChoiceP K cHalf (P_T i) (P_T j))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u}) :
    SumOneBoxCond n K i j cHalf P_T
      ⟨sumOne_invBox hK1 p g, sumOne_invBox_isShiftAntipodal hij hK1 p g⟩ := by
  have hin (r : Fin n) :
      sumOne_invBox hK1 p g r ≠ (⟨0, Nat.zero_lt_succ K⟩, true) ∧
      (cHalf → sumOne_invBox hK1 p g r ≠ (Fin.last K, false)) ∧
      (cHalf → P_T r → sumOne_invBox hK1 p g r ≠ (Fin.last K, true)) := by
    rcases eq_or_ne r i with rfl | hri
    · exact sumOne_invBox_avoid_i hK1 p g
    rcases eq_or_ne r j with rfl | hrj
    · exact sumOne_invBox_avoid_j hij hK1 p g
    rw [sumOne_invBox_ne hK1 p g hri hrj]
    exact ⟨(g ⟨r, hri, hrj⟩).1.2.1, (g ⟨r, hri, hrj⟩).1.2.2,
      fun hc hP heq ↦ (g ⟨r, hri, hrj⟩).2.1 ⟨hc, hP⟩ (Subtype.ext heq)⟩
  exact ⟨fun r ↦ (hin r).1, fun hc r ↦ (hin r).2.1 hc, fun hc r hP ↦ (hin r).2.2 hc hP⟩

private def sumOne_invFun {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    (cHalf : Prop) (P_T : Fin n → Prop)
    (y : Σ p : SumOneChoiceP K cHalf (P_T i) (P_T j),
      (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
        {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u}) :
    {box : {box : Fin n → Fin (K + 1) × Bool // IsShiftAntipodalBox i j box} //
      SumOneBoxCond n K i j cHalf P_T box} :=
  ⟨⟨sumOne_invBox hK1 y.1 y.2, sumOne_invBox_isShiftAntipodal hij hK1 y.1 y.2⟩,
    sumOne_invBox_cond hij hK1 y.1 y.2⟩

private lemma sumOne_left_inv {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    (cHalf : Prop) (P_T : Fin n → Prop)
    (x : {box : {box : Fin n → Fin (K + 1) × Bool // IsShiftAntipodalBox i j box} //
      SumOneBoxCond n K i j cHalf P_T box}) :
    sumOne_invFun hij hK1 cHalf P_T (sumOne_toFun hK1 cHalf P_T x) = x := by
  obtain ⟨⟨box, hshift⟩, h0, hcF, hcT⟩ := x
  refine Subtype.ext <| Subtype.ext <| funext fun r ↦ ?_
  obtain ⟨hside, hcond⟩ := (isShiftAntipodalBox_def i j box).mp hshift
  dsimp only [sumOne_invFun, sumOne_toFun]
  by_cases hri : r = i
  · subst r; rw [sumOne_invBox_i]
    by_cases hbi : (box i).2 = false
    · simp only [hbi, ↓reduceIte, SumOneULow]; exact Prod.ext (Fin.ext rfl) hbi.symm
    · have hbt : (box i).2 = true := Bool.eq_true_of_not_eq_false hbi
      dsimp only at hcond ⊢; simp only [hbi] at hcond ⊢
      simp only [SumOneUHigh]; exact Prod.ext (Fin.ext hcond.1.symm) hbt.symm
  · by_cases hrj : r = j
    · subst r; rw [sumOne_invBox_j hij]
      by_cases hbi : (box i).2 = false <;> by_cases hbj : (box j).2 = false
      · exact (hside (hbi.trans hbj.symm)).elim
      · have hbjt := Bool.eq_true_of_not_eq_false hbj
        dsimp only at hcond ⊢; simp only [hbi, ↓reduceIte] at hcond ⊢
        simp only [SumOneUHigh]; exact Prod.ext (Fin.ext hcond.1.symm) hbjt.symm
      · simp only [hbi, SumOneULow]; exact Prod.ext (Fin.ext rfl) hbj.symm
      · exact (hside ((Bool.eq_true_of_not_eq_false hbi).trans
          (Bool.eq_true_of_not_eq_false hbj).symm)).elim
    · rw [sumOne_invBox_ne _ _ _ hri hrj]

private lemma sumOne_right_inv {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    (cHalf : Prop) (P_T : Fin n → Prop)
    (y : Σ p : SumOneChoiceP K cHalf (P_T i) (P_T j),
      (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
        {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u}) :
    sumOne_toFun hK1 cHalf P_T (sumOne_invFun hij hK1 cHalf P_T y) = y := by
  rcases y with ⟨⟨⟨p1, hp2⟩, hp⟩, g⟩
  dsimp only [sumOne_toFun, sumOne_invFun]
  refine sigma_pi_subtype_ext (P := SumOneFiberPred hK1 i j cHalf P_T) ?_
    fun s ↦ Subtype.ext (sumOne_invBox_ne hK1 _ _ s.2.1 s.2.2)
  refine Subtype.ext (Prod.ext (Fin.ext ?_) ?_)
  · cases hp2
    · simp [sumOne_invBox_i, SumOneULow]
    · simp [sumOne_invBox_i, sumOne_invBox_j hij, SumOneULow, SumOneUHigh]
  · cases hp2
    · simp [sumOne_invBox_i, SumOneULow]
    · simp [sumOne_invBox_i, SumOneUHigh]

private def sumOneBoxEquivSigma {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    (cHalf : Prop) (P_T : Fin n → Prop) :
    {box : {box : Fin n → Fin (K + 1) × Bool // IsShiftAntipodalBox i j box} //
      SumOneBoxCond n K i j cHalf P_T box} ≃
      Σ p : SumOneChoiceP K cHalf (P_T i) (P_T j),
        (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
          {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u} where
  toFun := sumOne_toFun hK1 cHalf P_T
  invFun := sumOne_invFun hij hK1 cHalf P_T
  left_inv := sumOne_left_inv hij hK1 cHalf P_T
  right_inv := sumOne_right_inv hij hK1 cHalf P_T

private lemma natCard_sumOneU (K : ℕ) (cHalf : Prop) [Decidable cHalf] :
    Nat.card (SumOneU K cHalf) = 2 * (K + 1) - 1 - (if cHalf then 1 else 0) := by
  have hb0F : (⟨0, Nat.zero_lt_succ K⟩, true) ≠ (Fin.last K, false) :=
    fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp :
        SumOneU K cHalf ≃
          {u : Fin (K + 1) × Bool //
            (True → u ≠ (⟨0, Nat.zero_lt_succ K⟩, true)) ∧ (cHalf → u ≠ (Fin.last K, false))}),
    natCard_avoid2 True cHalf (fun _ _ ↦ hb0F), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  simp only [ite_true]; omega

private lemma natCard_sumOneChoiceP (K : ℕ) (hK1 : 1 ≤ K) (cHalf PTi PTj : Prop)
    [Decidable cHalf] [Decidable PTi] [Decidable PTj] :
    Nat.card (SumOneChoiceP K cHalf PTi PTj) =
      2 * K - (if cHalf ∧ PTi then 1 else 0) - (if cHalf ∧ PTj then 1 else 0) := by
  have hc : (cHalf ∧ PTj → cHalf ∧ PTi →
      ((⟨K - 1, by omega⟩ : Fin K), false) ≠ ((⟨K - 1, by omega⟩ : Fin K), true)) :=
    fun _ _ h ↦ Bool.noConfusion (congrArg Prod.snd h)
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun p ↦ ⟨fun h ↦
      ⟨fun ⟨hc', hPj⟩ e ↦ h hc' (by simp [e, hPj]) (by simp [e]; omega),
       fun ⟨hc', hPi⟩ e ↦ h hc' (by simp [e, hPi]) (by simp [e]; omega)⟩,
      fun ⟨h1, h2⟩ hc' hP heq ↦ by
        have hp1 : p.1 = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp; have := p.1.2; omega)
        cases hp2 : p.2
        · simp only [hp2, ↓reduceIte] at hP; exact h1 ⟨hc', hP⟩ (Prod.ext hp1 hp2)
        · simp only [hp2, Bool.true_eq_false, ↓reduceIte] at hP
          exact h2 ⟨hc', hP⟩ (Prod.ext hp1 hp2)⟩ :
      SumOneChoiceP K cHalf PTi PTj ≃
        {p : Fin K × Bool //
          (cHalf ∧ PTj → p ≠ (⟨K - 1, by omega⟩, false)) ∧
          (cHalf ∧ PTi → p ≠ (⟨K - 1, by omega⟩, true))}),
    natCard_avoid2 _ _ hc, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

private lemma natCard_sumOneFiberAt {n K : ℕ} (hK1 : 1 ≤ K) {i j : Fin n}
    {cHalf : Prop} [Decidable cHalf] {P_T : Fin n → Prop} [DecidablePred P_T]
    (hPT_up : ∀ a b : Fin n, P_T a → a ≤ b → P_T b)
    (p : SumOneChoiceP K cHalf (P_T i) (P_T j)) (s : {s : Fin n // s ≠ i ∧ s ≠ j}) :
    Nat.card {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u} =
      Nat.card (SumOneU K cHalf) - (if cHalf ∧ P_T s.1 then 1 else 0) -
        (if s.1 < i then 1 else 0) - (if s.1 < j then 1 else 0) := by
  dsimp only [SumOneFiberPred]
  cases hp2 : p.1.2
  · simp only [↓reduceIte]
    rw [natCard_avoid3 _ _ _ (fun _ _ h ↦ Bool.noConfusion (congrArg (fun u ↦ u.1.2) h))
      (fun ⟨hc, hPs⟩ hlt heq ↦ by
        have hv := congrArg (fun u ↦ u.1.1.1) heq
        simp only [SumOneUT, Fin.val_last, SumOneUHigh, Fin.val_succ] at hv
        exact p.2 hc (by simp only [hp2, ↓reduceIte]; exact hPT_up _ _ hPs hlt.le) hv.symm)
      (fun _ _ h ↦ Bool.noConfusion (congrArg (fun u ↦ u.1.2) h))]
    omega
  · simp only [Bool.true_eq_false, ↓reduceIte]
    rw [natCard_avoid3 _ _ _ (fun _ _ h ↦ Bool.noConfusion (congrArg (fun u ↦ u.1.2) h))
      (fun ⟨hc, hPs⟩ hlt heq ↦ by
        have hv := congrArg (fun u ↦ u.1.1.1) heq
        simp only [SumOneUT, Fin.val_last, SumOneUHigh, Fin.val_succ] at hv
        exact p.2 hc (by
          simp only [hp2, Bool.true_eq_false, ↓reduceIte]; exact hPT_up _ _ hPs hlt.le) hv.symm)
      (fun _ _ h ↦ Bool.noConfusion (congrArg (fun u ↦ u.1.2) h))]
    omega

private lemma natCard_sumOneFiber {n K : ℕ} (hK1 : 1 ≤ K) {i j : Fin n}
    {cHalf : Prop} [Decidable cHalf] {P_T : Fin n → Prop} [DecidablePred P_T]
    (hPT_up : ∀ a b : Fin n, P_T a → a ≤ b → P_T b)
    (p : SumOneChoiceP K cHalf (P_T i) (P_T j)) :
    Nat.card ((s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : SumOneU K cHalf // SumOneFiberPred hK1 i j cHalf P_T p s u}) =
      ∏ s : {s : Fin n // s ≠ i ∧ s ≠ j},
        (Nat.card (SumOneU K cHalf) - (if cHalf ∧ P_T s.1 then 1 else 0) -
          (if s.1 < i then 1 else 0) - (if s.1 < j then 1 else 0)) := by
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun s _ ↦ natCard_sumOneFiberAt hK1 hPT_up p s

private lemma natCard_sumHyp_one_core {n q : ℕ} {i j : Fin n} (hij : i < j)
    (hq : 2 * n + 1 ≤ q) (cHalf : Prop) [Decidable cHalf]
    (hcHalf : cHalf → Even q ∧ 2 * n + 3 ≤ q)
    (P_T : Fin n → Prop) [DecidablePred P_T] (hPT_up : ∀ a b : Fin n, P_T a → a ≤ b → P_T b) :
    Nat.card (SumOneCoreSet n q i j cHalf P_T) =
      if Odd q then
        (q - 2 * n) ^ i.1 * (q - 2 * n + 1) ^ (j.1 - i.1) *
          (q - 2 * n + 2) ^ (n - (j.1 + 1))
      else
        (q - 2 * n - (if cHalf ∧ P_T i then 1 else 0) - (if cHalf ∧ P_T j then 1 else 0)) *
          ∏ s : {s : Fin n // s ≠ i ∧ s ≠ j},
            (q - 2 * n + 1 - (if cHalf then 1 else 0) -
              (if cHalf ∧ P_T s.1 then 1 else 0) -
              (if s.1 < i then 1 else 0) - (if s.1 < j then 1 else 0)) := by
  have hK1 : 1 ≤ (q - 1) / 2 - n + 1 := by omega
  let e := (sumOneCore_equiv hij hq hcHalf P_T).trans
    ((sumOneCore_boxEquiv hij hq cHalf P_T hPT_up).trans
      (sumOneBoxEquivSigma hij hK1 cHalf P_T))
  rw [Nat.card_congr e, natCard_sigma_const (natCard_sumOneFiber hK1 hPT_up),
    natCard_sumOneChoiceP _ hK1 cHalf (P_T i) (P_T j)]
  by_cases ho : Odd q
  · have hnc : ¬ cHalf := fun hc ↦ Nat.not_even_iff_odd.mpr ho (hcHalf hc).1
    have h2K : 2 * ((q - 1) / 2 - n + 1) = q - 2 * n + 1 := by rcases ho with ⟨t, rfl⟩; omega
    have hU : Nat.card (SumOneU ((q - 1) / 2 - n + 1) False) = q - 2 * n + 2 := by
      rw [natCard_sumOneU]; simp; omega
    simp only [ho, ↓reduceIte, hnc, false_and, Nat.sub_zero, h2K, hU]
    rw [shiPair_prod_three_regions hij (q - 2 * n) (q - 2 * n + 1) (q - 2 * n + 2) _
      (fun s hsi ↦ by simp [hsi, lt_trans hsi hij])
      (fun s his hsj ↦ by simp [lt_asymm his, hsj])
      (fun s hjs ↦ by simp [lt_asymm (lt_trans hij hjs), lt_asymm hjs])]
    have hexp : 1 + (j.1 - i.1 - 1) = j.1 - i.1 := by have := hij; omega
    (conv_rhs => rw [← hexp, pow_add, pow_one]); ring
  · have he : Even q := Nat.not_odd_iff_even.mp ho
    have h2K : 2 * ((q - 1) / 2 - n + 1) = q - 2 * n := by rcases he with ⟨t, rfl⟩; omega
    have hU : Nat.card (SumOneU ((q - 1) / 2 - n + 1) cHalf) =
        q - 2 * n + 1 - (if cHalf then 1 else 0) := by rw [natCard_sumOneU]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ho, h2K, hU]

private lemma card_shiTypeB_sumHyp_one_at_halfMod {m q : ℕ} {i j k : Fin m} (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) (hq : 2 * m + 1 ≤ q) (he : Even q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q ∧ x k = halfMod q} =
      if k < i then
        (q - 2 * m) ^ (k.1 + 1) * (q - 2 * m - 1) ^ (i.1 - 1 - k.1) *
          (q - 2 * m) ^ (j.1 - i.1 - 1) * (q - 2 * m + 1) ^ (m - (j.1 + 1))
      else if k < j then
        (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (k.1 - i.1) *
          (q - 2 * m) ^ (j.1 - 1 - k.1) * (q - 2 * m + 1) ^ (m - (j.1 + 1))
      else
        (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * m + 2) ^ (k.1 - j.1) * (q - 2 * m + 1) ^ (m - (k.1 + 1)) := by
  classical
  have hm3 := three_le_of_distinct hij hki hkj; let iso := finRemoveOrderIso k
  let i' := iso.symm ⟨i, hki.symm⟩; let j' := iso.symm ⟨j, hkj.symm⟩
  have hij' : i' < j' := iso.symm.lt_iff_lt.mpr hij
  have hisoi : (iso i').1 = i := congrArg Subtype.val (iso.apply_symm_apply ⟨i, hki.symm⟩)
  have hisoj : (iso j').1 = j := congrArg Subtype.val (iso.apply_symm_apply ⟨j, hkj.symm⟩)
  rw [Nat.card_congr (removeCoord_sumHyp_one_at_halfMod_equiv hij hki hkj hq he),
    natCard_sumHyp_one_core hij' (by omega) True (fun _ ↦ ⟨he, by omega⟩)
      (fun r : Fin (m - 1) ↦ k.1 ≤ r.1) (fun _ _ ha hab ↦ le_trans ha hab),
    ite_eq_right_iff.mpr fun ho ↦ absurd he (Nat.not_even_iff_odd.mpr ho)]; set T := q - 2 * m
  simp only [↓reduceIte, true_and, show q - 2 * (m - 1) = T + 2 by omega]
  have hi'v : i'.1 = if i.1 < k.1 then i.1 else i.1 - 1 := by
    have hv := finRemoveOrderIso_val k i'; rw [hisoi] at hv; split_ifs at hv ⊢ <;> omega
  have hj'v : j'.1 = if j.1 < k.1 then j.1 else j.1 - 1 := by
    have hv := finRemoveOrderIso_val k j'; rw [hisoj] at hv; split_ifs at hv ⊢ <;> omega
  have hPi_iff : k.1 ≤ i'.1 ↔ k < i := by
    rw [← finRemoveOrderIso_gt_iff k i']; exact iff_of_eq (congrArg (k < ·) hisoi)
  have hPj_iff : k.1 ≤ j'.1 ↔ k < j := by
    rw [← finRemoveOrderIso_gt_iff k j']; exact iff_of_eq (congrArg (k < ·) hisoj)
  rw [prod_filter_split_cut hij' k.1 T (T - 1) (T + 1) T (T + 2) (T + 1) _
    (fun _ hsi hsk ↦ by simp [not_le.mpr hsk, hsi, lt_trans hsi hij'])
    (fun _ hsi hks ↦ by simp [hks, hsi, lt_trans hsi hij'])
    (fun _ his hsj hsk ↦ by simp [not_le.mpr hsk, lt_asymm his, hsj])
    (fun _ his hsj hks ↦ by simp [hks, lt_asymm his, hsj])
    (fun _ hjs hsk ↦ by simp [not_le.mpr hsk, lt_asymm (lt_trans hij' hjs), lt_asymm hjs])
    (fun _ hjs hks ↦ by simp [hks, lt_asymm (lt_trans hij' hjs), lt_asymm hjs])]
  have hijv : i.1 < j.1 := hij; have hj2 := j.2; have hk2 := k.2
  by_cases hki_lt : k < i
  · have hkj_lt := lt_trans hki_lt hij
    simp only [hki_lt, hkj_lt, ↓reduceIte, hPi_iff, hPj_iff]
    simp only [hi'v, hj'v, Nat.not_lt_of_gt hki_lt, Nat.not_lt_of_gt hkj_lt, ↓reduceIte]
    rw [show min (i.1 - 1) k.1 = k.1 by omega, show T + 2 - 1 - 1 = T by omega,
      show min (j.1 - 1) k.1 - (i.1 - 1 + 1) = 0 by omega,
      show min (m - 1) k.1 - (j.1 - 1 + 1) = 0 by omega,
      show j.1 - 1 - max (i.1 - 1 + 1) k.1 = j.1 - i.1 - 1 by omega,
      show m - 1 - max (j.1 - 1 + 1) k.1 = m - (j.1 + 1) by omega, pow_succ]; ring
  · have hik_lt := lt_of_le_of_ne (not_lt.mp hki_lt) hki.symm
    by_cases hkj_lt : k < j
    · simp only [hki_lt, hkj_lt, ↓reduceIte, hPi_iff, hPj_iff]
      simp only [hi'v, hj'v, Fin.lt_def.mp hik_lt, Nat.not_lt_of_gt hkj_lt, ↓reduceIte]
      rw [show min i.1 k.1 = i.1 by omega, show i.1 - k.1 = 0 by omega,
        show min (j.1 - 1) k.1 - (i.1 + 1) = k.1 - (i.1 + 1) by omega,
        show j.1 - 1 - max (i.1 + 1) k.1 = j.1 - 1 - k.1 by omega,
        show min (m - 1) k.1 - (j.1 - 1 + 1) = 0 by omega, show T + 2 - 0 - 1 = T + 1 by omega,
        show m - 1 - max (j.1 - 1 + 1) k.1 = m - (j.1 + 1) by omega,
        show k.1 - i.1 = 1 + (k.1 - (i.1 + 1)) by omega, pow_add, pow_one]; ring
    · have hjk_lt := lt_of_le_of_ne (not_lt.mp hkj_lt) hkj.symm
      simp only [hki_lt, hkj_lt, ↓reduceIte, hPi_iff, hPj_iff, Nat.sub_zero]
      simp only [hi'v, hj'v, Fin.lt_def.mp hik_lt, Fin.lt_def.mp hjk_lt, ↓reduceIte]
      rw [show min i.1 k.1 = i.1 by omega, show i.1 - k.1 = 0 by omega,
        show min j.1 k.1 - (i.1 + 1) = j.1 - i.1 - 1 by omega,
        show j.1 - max (i.1 + 1) k.1 = 0 by omega,
        show min (m - 1) k.1 - (j.1 + 1) = k.1 - (j.1 + 1) by omega,
        show m - 1 - max (j.1 + 1) k.1 = m - (k.1 + 1) by omega,
        show k.1 - j.1 = 1 + (k.1 - (j.1 + 1)) by omega, pow_add, pow_one]; ring

private def sumOneHalfLift {α : Type*} {M : ℕ} (g' : α → Fin (M - 1) × Bool) (r : α) :
    Fin M × Bool :=
  (⟨(g' r).1.1, by have := (g' r).1.2; omega⟩, (g' r).2)

private lemma isValidColConfig_sumOneHalfLift {α : Type*} [LinearOrder α] {M : ℕ}
    (g' : α → Fin (M - 1) × Bool) :
    IsValidColConfig (M - 1) g' ↔ IsValidColConfig M (sumOneHalfLift g') := by
  simp only [isValidColConfig_def, sumOneHalfLift, ne_eq, Fin.ext_iff]

private lemma sumOneHalfModI_xj {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q) {x : Fin m → ZMod q}
    (hxR : x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q) (hxi : x i = halfMod q) :
    x j = circleVal q (⟨(q - 1) / 2 - 1, by
      have := j.2; rcases he with ⟨t, rfl⟩; omega⟩, false) := by
  have hq6 : 6 ≤ q := by have := j.2; rcases he with ⟨t, rfl⟩; omega
  have hq0 : 0 < q := by omega
  have hx := (mem_modHypRestrictionSet_shiTypeB_sumHyp_one_iff hij x).mp hxR
  have h2j : 2 * x j ≠ 0 := fun h2 ↦ ((two_mul_eq_zero_iff_even he (by omega)).mp h2).elim
    (hx.2.1 j).1 fun hh ↦ by
      rw [← halfMod_def] at hh
      exact zmod_one_ne_zero_of_two_le (by omega)
        (hx.1.symm.trans (by rw [hxi, hh, halfMod_add_self he (by omega)]))
  have hadd := (halfMod_def (q := q) ▸ halfMod_add_circleVal_eq_one_iff he (by omega)).mp
    (by rw [circleVal_symm hq0 h2j, ← hxi]; exact hx.1)
  exact (circleVal_symm hq0 h2j).symm.trans
    (congrArg (circleVal q) (Prod.ext (Fin.ext (by dsimp; omega)) hadd.2))

private def SumOneHalfGCond (m q : ℕ) (i j : Fin m)
    (g' : {g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool //
      IsValidColConfig ((q - 1) / 2 - 1) g'}) : Prop :=
  (∀ r : {r : Fin m // r ≠ i ∧ r ≠ j}, ¬ ((g'.1 r).1.1 = 0 ∧ (g'.1 r).2 = true)) ∧
  (∀ r : {r : Fin m // r ≠ i ∧ r ≠ j}, r.1 < j →
    ¬ ((g'.1 r).1.1 = (q - 1) / 2 - 1 - 1 ∧ (g'.1 r).2 = false))

private noncomputable def sumOneHalfI_toFun {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q)
    (x : {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q ∧ x i = halfMod q}) :
    {g' : {g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool //
      IsValidColConfig ((q - 1) / 2 - 1) g'} // SumOneHalfGCond m q i j g'} :=
  have hq6 : 6 ≤ q := by have := j.2; rcases he with ⟨t, rfl⟩; omega
  have hq0 : 0 < q := by omega
  let pJ : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, false)
  have hx := (mem_modHypRestrictionSet_shiTypeB_sumHyp_one_iff hij x.1).mp x.2.1
  have hxj := sumOneHalfModI_xj hij hq he x.2.1 x.2.2
  have h2r (r : {r : Fin m // r ≠ i ∧ r ≠ j}) : 2 * x.1 r.1 ≠ 0 := fun h2 ↦
    ((two_mul_eq_zero_iff_even he (by omega)).mp h2).elim (hx.2.1 r.1).1 fun hh ↦ by
      have hxi : x.1 i = halfMod q := x.2.2
      have hh' : x.1 r.1 = x.1 i := hh.trans ((halfMod_def (q := q)).symm.trans hxi.symm)
      rcases lt_or_gt_of_ne r.2.1 with h | h <;>
        [exact (hx.2.2 r.1 i h).1 (sub_eq_zero.mpr hh');
         exact (hx.2.2 i r.1 h).1 (sub_eq_zero.mpr hh'.symm)]
  let g : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2) × Bool :=
    fun r ↦ (circleEquiv q hq0).symm ⟨x.1 r.1, h2r r⟩
  have hgval (r : {r : Fin m // r ≠ i ∧ r ≠ j}) : circleVal q (g r) = x.1 r.1 :=
    circleVal_symm hq0 _
  have hgnp (r : {r : Fin m // r ≠ i ∧ r ≠ j}) : (g r).1 ≠ pJ.1 := by
    rw [← circleVal_ne_and_add_ne_zero_iff hq0, hgval, ← hxj]
    rcases lt_or_gt_of_ne r.2.2 with h | h <;>
      [exact ⟨sub_ne_zero.mp (hx.2.2 r.1 j h).1, (hx.2.2 r.1 j h).2.2.1⟩;
       exact ⟨(sub_ne_zero.mp (hx.2.2 j r.1 h).1).symm,
         add_comm (x.1 r.1) (x.1 j) ▸ (hx.2.2 j r.1 h).2.2.1⟩]
  let g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool := fun r ↦
    (⟨(g r).1.1, by
      have := (g r).1.2; have := Fin.val_ne_of_ne (hgnp r); dsimp [pJ] at this; omega⟩,
      (g r).2)
  ⟨⟨g', by
    rw [isValidColConfig_sumOneHalfLift, show sumOneHalfLift g' = g from
        funext fun r ↦ Prod.ext (Fin.ext rfl) rfl, isValidColConfig_iff_circleVal (by omega)]
    refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ hgval a ▸ hgval b ▸ (hx.2.2 a.1 b.1 hab).2.1⟩
    rw [hgval, hgval]
    rcases lt_or_gt_of_ne (fun h ↦ hab (Subtype.ext h)) with h | h
    · exact ⟨sub_ne_zero.mp (hx.2.2 a.1 b.1 h).1, (hx.2.2 a.1 b.1 h).2.2.1,
        (hx.2.2 a.1 b.1 h).2.2.2 (Or.inl a.2.1)⟩
    · exact ⟨(sub_ne_zero.mp (hx.2.2 b.1 a.1 h).1).symm,
        add_comm (x.1 a.1) _ ▸ (hx.2.2 b.1 a.1 h).2.2.1,
        add_comm (x.1 a.1) _ ▸ (hx.2.2 b.1 a.1 h).2.2.2 (Or.inl b.2.1)⟩⟩,
    fun r h1 ↦ (hx.2.1 r.1).2 (hgval r ▸ (circleVal_eq_one_iff (by omega)).mpr h1),
    fun r hrj hlast ↦ (hx.2.2 r.1 j hrj).2.1 <| hgval r ▸ hxj ▸
      (circleVal_sub_eq_one_iff_of_col_ne (by omega) (hgnp r)).mpr
        (Or.inr ⟨hlast.2, rfl, by have := hlast.1; simp only [g', pJ] at this ⊢; omega⟩)⟩

private def sumOneHalfI_invMap {m q : ℕ} (i j : Fin m) (hq6 : 6 ≤ q)
    (g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool) (r : Fin m) : ZMod q :=
  if hri : r = i then halfMod q
  else if hrj : r = j then circleVal q (⟨(q - 1) / 2 - 1, by omega⟩, false)
  else circleVal q (sumOneHalfLift g' ⟨r, hri, hrj⟩)

private lemma sumOneHalfI_invMap_i {m q : ℕ} (i j : Fin m) (hq6 : 6 ≤ q)
    (g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool) :
    sumOneHalfI_invMap i j hq6 g' i = halfMod q := by
  simp [sumOneHalfI_invMap]

private lemma sumOneHalfI_invMap_j {m q : ℕ} {i j : Fin m} (hij : i < j) (hq6 : 6 ≤ q)
    (g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool) :
    sumOneHalfI_invMap i j hq6 g' j =
      circleVal q (⟨(q - 1) / 2 - 1, by omega⟩, false) := by
  simp [sumOneHalfI_invMap, hij.ne']

private lemma sumOneHalfI_invMap_ne {m q : ℕ} {i j : Fin m} (hq6 : 6 ≤ q)
    (g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool)
    {r : Fin m} (hri : r ≠ i) (hrj : r ≠ j) :
    sumOneHalfI_invMap i j hq6 g' r = circleVal q (sumOneHalfLift g' ⟨r, hri, hrj⟩) := by
  simp [sumOneHalfI_invMap, hri, hrj]

private lemma sumOneHalfI_inv_hm {q : ℕ} (he : Even q) (hq6 : 6 ≤ q)
    (p : Fin ((q - 1) / 2) × Bool) (hp : p.1.1 < (q - 1) / 2 - 1) :
    circleVal q p - halfMod q ≠ 1 ∧
      halfMod q + circleVal q p ≠ 1 ∧
      halfMod q - circleVal q p ≠ 1 := by
  rw [ne_eq, ne_eq, ne_eq, halfMod_def, circleVal_sub_halfMod_eq_one_iff he (by omega),
    halfMod_add_circleVal_eq_one_iff he (by omega),
    halfMod_sub_circleVal_eq_one_iff he (by omega)]
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; omega)

private lemma sumOneHalfI_inv_pJ {q : ℕ} (hq6 : 6 ≤ q)
    (p : Fin ((q - 1) / 2) × Bool) (hp : p.1.1 < (q - 1) / 2 - 1) :
    let pJ : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, false)
    circleVal q p + circleVal q pJ ≠ 1 ∧
      circleVal q pJ - circleVal q p ≠ 1 ∧
      (circleVal q p - circleVal q pJ = 1 →
        p.1.1 = (q - 1) / 2 - 1 - 1 ∧ p.2 = false) := by
  intro pJ
  have hne : p.1 ≠ pJ.1 := Fin.ne_of_lt hp
  refine ⟨fun h ↦ ((circleVal_add_eq_one_iff_of_col_ne (by omega) hne).mp h).elim
      (fun ⟨_, h2, _⟩ ↦ Bool.noConfusion h2)
      fun ⟨_, _, hc⟩ ↦ by dsimp only [pJ] at hc; omega,
    fun h ↦ ((circleVal_sub_eq_one_iff_of_col_ne (by omega) hne.symm).mp h).elim
      (fun ⟨h1, _⟩ ↦ Bool.noConfusion h1)
      fun ⟨_, _, hc⟩ ↦ by dsimp only [pJ] at hc; omega,
    fun h ↦ ((circleVal_sub_eq_one_iff_of_col_ne (by omega) hne).mp h).elim
      (fun ⟨_, h2, _⟩ ↦ Bool.noConfusion h2)
      fun ⟨h1, _, hc⟩ ↦ ⟨by dsimp only [pJ] at hc; omega, h1⟩⟩

private lemma sumOneHalfI_inv_coord {m q : ℕ} {i j : Fin m} (hij : i < j) (he : Even q)
    (hq6 : 6 ≤ q)
    (g' : {g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool //
      IsValidColConfig ((q - 1) / 2 - 1) g'})
    (hg' : SumOneHalfGCond m q i j g') (s : Fin m) :
    sumOneHalfI_invMap i j hq6 g'.1 s ≠ 0 ∧ sumOneHalfI_invMap i j hq6 g'.1 s ≠ 1 := by
  have hq0 : 0 < q := by omega
  rcases eq_or_ne s i with rfl | hsi
  · rw [sumOneHalfI_invMap_i]
    exact ⟨halfMod_ne_zero he (by omega), halfMod_ne_one he (by omega)⟩
  rcases eq_or_ne s j with rfl | hsj
  · rw [sumOneHalfI_invMap_j hij]
    exact ⟨fun h ↦ two_mul_circleVal_ne_zero hq0 _ (by rw [h, mul_zero]),
      fun h ↦ Bool.noConfusion ((circleVal_eq_one_iff (by omega)).mp h).2⟩
  rw [sumOneHalfI_invMap_ne hq6 _ hsi hsj]
  have hc := (circleVal_typeB_conds (q := q) (by omega)
    (sumOneHalfLift g'.1 ⟨s, hsi, hsj⟩)).mpr (hg'.1 ⟨s, hsi, hsj⟩)
  exact ⟨hc.1, hc.2.1⟩

private lemma sumOneHalfI_inv_pair {m q : ℕ} {i j : Fin m} (hij : i < j) (he : Even q)
    (hq6 : 6 ≤ q)
    (g' : {g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool //
      IsValidColConfig ((q - 1) / 2 - 1) g'})
    (hg' : SumOneHalfGCond m q i j g') {a b : Fin m} (hab : a < b) :
    let x := sumOneHalfI_invMap i j hq6 g'.1
    x a - x b ≠ 0 ∧ x a - x b ≠ 1 ∧ x a + x b ≠ 0 ∧ ((a ≠ i ∨ b ≠ j) → x a + x b ≠ 1) := by
  have hq0 : 0 < q := by omega
  let pJ : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, false)
  have hpJ1 : halfMod q + circleVal q pJ = 1 :=
    (halfMod_def (q := q) ▸ halfMod_add_circleVal_eq_one_iff he (by omega)).mpr
      ⟨by dsimp [pJ]; omega, rfl⟩
  have hpJ_sub1 : halfMod q - circleVal q pJ ≠ 1 := fun h ↦ Bool.noConfusion
    ((halfMod_def (q := q) ▸ halfMod_sub_circleVal_eq_one_iff he (by omega)).mp h).2
  have hv := (isValidColConfig_iff_circleVal (by omega) _).mp
    ((isValidColConfig_sumOneHalfLift g'.1).mp g'.2)
  dsimp only
  by_cases hai : a = i
  · subst a
    by_cases hbj : b = j
    · subst b
      rw [sumOneHalfI_invMap_i, sumOneHalfI_invMap_j hij]
      exact ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) pJ), hpJ_sub1,
        hpJ1.symm ▸ zmod_one_ne_zero_of_two_le (by omega), fun h ↦ by tauto⟩
    · let r : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨b, hab.ne', hbj⟩
      have hm := sumOneHalfI_inv_hm he hq6 (sumOneHalfLift g'.1 r) (g'.1 r).1.2
      rw [sumOneHalfI_invMap_i, sumOneHalfI_invMap_ne hq6 _ hab.ne' hbj]
      exact ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) _), hm.2.2,
        halfMod_add_circleVal_ne_zero he (by omega) _, fun _ ↦ hm.2.1⟩
  · by_cases haj : a = j
    · subst a
      let r : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨b, (lt_trans hij hab).ne', hab.ne'⟩
      have hp := sumOneHalfI_inv_pJ hq6 (sumOneHalfLift g'.1 r) (g'.1 r).1.2
      obtain ⟨hne, hadd0⟩ := (circleVal_ne_and_add_ne_zero_iff hq0
        (p₁ := pJ) (p₂ := sumOneHalfLift g'.1 r)).mpr (Fin.ne_of_lt (g'.1 r).1.2).symm
      rw [sumOneHalfI_invMap_j hij, sumOneHalfI_invMap_ne hq6 _ (lt_trans hij hab).ne' hab.ne']
      exact ⟨sub_ne_zero.mpr hne, hp.2.1, hadd0,
        fun _ h1 ↦ hp.1 (add_comm (circleVal q pJ) (circleVal q (sumOneHalfLift g'.1 r)) ▸ h1)⟩
    · by_cases hbi : b = i
      · subst b
        let r : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨a, hai, (lt_trans hab hij).ne⟩
        have hm := sumOneHalfI_inv_hm he hq6 (sumOneHalfLift g'.1 r) (g'.1 r).1.2
        rw [sumOneHalfI_invMap_ne hq6 _ hai (lt_trans hab hij).ne, sumOneHalfI_invMap_i]
        exact ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) _).symm, hm.1,
          add_comm _ (halfMod q) ▸ halfMod_add_circleVal_ne_zero he (by omega) _,
          fun _ h1 ↦ hm.2.1 (add_comm _ (halfMod q) ▸ h1)⟩
      · by_cases hbj : b = j
        · subst b
          let r : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨a, hai, haj⟩
          have hp := sumOneHalfI_inv_pJ hq6 (sumOneHalfLift g'.1 r) (g'.1 r).1.2
          obtain ⟨hne, hadd0⟩ := (circleVal_ne_and_add_ne_zero_iff hq0
            (p₁ := sumOneHalfLift g'.1 r) (p₂ := pJ)).mpr (Fin.ne_of_lt (g'.1 r).1.2)
          rw [sumOneHalfI_invMap_ne hq6 _ hai haj, sumOneHalfI_invMap_j hij]
          exact ⟨sub_ne_zero.mpr hne, fun h1 ↦ hg'.2 r hab (hp.2.2 h1), hadd0, fun _ ↦ hp.1⟩
        · let a' : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨a, hai, haj⟩
          let b' : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨b, hbi, hbj⟩
          have hp := hv.1 a' b' (fun h ↦ hab.ne (congrArg Subtype.val h))
          rw [sumOneHalfI_invMap_ne hq6 _ hai haj, sumOneHalfI_invMap_ne hq6 _ hbi hbj]
          exact ⟨sub_ne_zero.mpr hp.1, hv.2 a' b' hab, hp.2.1, fun _ ↦ hp.2.2⟩

private def sumOneHalfI_invFun {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q)
    (g' : {g' : {g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool //
      IsValidColConfig ((q - 1) / 2 - 1) g'} // SumOneHalfGCond m q i j g'}) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q ∧ x i = halfMod q} :=
  have hq6 : 6 ≤ q := by have := j.2; rcases he with ⟨t, rfl⟩; omega
  have hpJ1 : halfMod q + circleVal q (⟨(q - 1) / 2 - 1, by omega⟩, false) = 1 :=
    (halfMod_def (q := q) ▸ halfMod_add_circleVal_eq_one_iff he (by omega)).mpr
      ⟨by dsimp; omega, rfl⟩
  ⟨sumOneHalfI_invMap i j hq6 g'.1.1,
    (mem_modHypRestrictionSet_shiTypeB_sumHyp_one_iff hij _).mpr
      ⟨by rw [sumOneHalfI_invMap_i, sumOneHalfI_invMap_j hij]; exact hpJ1,
        sumOneHalfI_inv_coord hij he hq6 g'.1 g'.2,
        fun _ _ hab ↦ sumOneHalfI_inv_pair hij he hq6 g'.1 g'.2 hab⟩,
    sumOneHalfI_invMap_i i j hq6 g'.1.1⟩

private lemma sumOneHalfI_left_inv {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q)
    (x : {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q ∧ x i = halfMod q}) :
    sumOneHalfI_invFun hij hq he (sumOneHalfI_toFun hij hq he x) = x := by
  have hq6 : 6 ≤ q := by have := j.2; rcases he with ⟨t, rfl⟩; omega
  have hq0 : 0 < q := by omega
  refine Subtype.ext <| funext fun s ↦ ?_
  dsimp only [sumOneHalfI_invFun, sumOneHalfI_toFun]
  rcases eq_or_ne s i with rfl | hsi
  · rw [sumOneHalfI_invMap_i, x.2.2]
  rcases eq_or_ne s j with rfl | hsj
  · rw [sumOneHalfI_invMap_j hij]; exact (sumOneHalfModI_xj hij hq he x.2.1 x.2.2).symm
  rw [sumOneHalfI_invMap_ne hq6 _ hsi hsj]
  exact circleVal_symm hq0 _

private lemma sumOneHalfI_right_inv {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q)
    (g' : {g' : {g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool //
      IsValidColConfig ((q - 1) / 2 - 1) g'} // SumOneHalfGCond m q i j g'}) :
    sumOneHalfI_toFun hij hq he (sumOneHalfI_invFun hij hq he g') = g' := by
  have hq6 : 6 ≤ q := by have := j.2; rcases he with ⟨t, rfl⟩; omega
  have hq0 : 0 < q := by omega
  refine Subtype.ext <| Subtype.ext <| funext fun r ↦ ?_
  have hs := circleEquiv_symm_val hq0 (sumOneHalfLift g'.1.1 r)
    (two_mul_circleVal_ne_zero hq0 _)
  have hp0 : 2 * sumOneHalfI_invMap i j hq6 g'.1.1 r.1 ≠ 0 := by
    rw [sumOneHalfI_invMap_ne hq6 _ r.2.1 r.2.2]; exact two_mul_circleVal_ne_zero hq0 _
  have h_eq : (circleEquiv q hq0).symm ⟨sumOneHalfI_invMap i j hq6 g'.1.1 r.1, hp0⟩ =
      sumOneHalfLift g'.1.1 r :=
    (congrArg (circleEquiv q hq0).symm
      (Subtype.ext (sumOneHalfI_invMap_ne hq6 _ r.2.1 r.2.2))).trans hs
  dsimp only [sumOneHalfI_toFun, sumOneHalfI_invFun]
  exact Prod.ext (Fin.ext (congrArg (·.1.1) h_eq))
    (congrArg (Prod.snd (α := Fin ((q - 1) / 2))) h_eq)

private noncomputable def sumOneHalfI_equiv {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q ∧ x i = halfMod q} ≃
      {g' : {g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool //
        IsValidColConfig ((q - 1) / 2 - 1) g'} // SumOneHalfGCond m q i j g'} where
  toFun := sumOneHalfI_toFun hij hq he
  invFun := sumOneHalfI_invFun hij hq he
  left_inv := sumOneHalfI_left_inv hij hq he
  right_inv := sumOneHalfI_right_inv hij hq he

private noncomputable def sumOneHalfI_boxEquiv {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q) :
    {g' : {g' : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool //
      IsValidColConfig ((q - 1) / 2 - 1) g'} // SumOneHalfGCond m q i j g'} ≃
      {box : {r : Fin m // r ≠ i ∧ r ≠ j} →
          Fin ((q - 1) / 2 - 1 - Fintype.card {r : Fin m // r ≠ i ∧ r ≠ j} + 1) × Bool //
        ∀ r : {r : Fin m // r ≠ i ∧ r ≠ j},
          box r ≠ (⟨0, Nat.zero_lt_succ _⟩, true) ∧
          (r.1 < j →
            box r ≠ (Fin.last ((q - 1) / 2 - 1 - Fintype.card {r : Fin m // r ≠ i ∧ r ≠ j}),
              false))} :=
  have hq6 : 6 ≤ q := by have := j.2; rcases he with ⟨t, rfl⟩; omega
  have hM' : 0 < (q - 1) / 2 - 1 := by omega
  have hL' : Fintype.card {r : Fin m // r ≠ i ∧ r ≠ j} ≤ (q - 1) / 2 - 1 := by
    rw [card_subtype_ne_two hij.ne, Fintype.card_fin]; omega
  (boxEquiv hL').symm.subtypeEquiv fun g' ↦ by
    set box := (boxEquiv hL').symm g'
    dsimp only [SumOneHalfGCond]
    rw [← (boxEquiv hL').apply_symm_apply g', boxEquiv_avoid_zero_true_iff hL' box,
      boxEquiv_avoid_last_false_lower_iff hL' hM' box (fun r ↦ r.1 < j)
        (fun _ _ hb hab ↦ lt_of_le_of_lt hab hb)]
    exact forall_and.symm

private lemma card_shiTypeB_sumHyp_one_at_halfMod_i {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q ∧ x i = halfMod q} =
      (q - 2 * m) ^ (j.1 - 1) * (q - 2 * m + 1) ^ (m - 1 - j.1) := by
  classical
  have hq6 : 6 ≤ q := by have := j.2; rcases he with ⟨t, rfl⟩; omega
  let β := {r : Fin m // r ≠ i ∧ r ≠ j}
  have hcardβ : Fintype.card β = m - 2 := by rw [card_subtype_ne_two hij.ne, Fintype.card_fin]
  let K' := (q - 1) / 2 - 1 - Fintype.card β
  let b0' : Fin (K' + 1) × Bool := (⟨0, Nat.zero_lt_succ K'⟩, true)
  let bF' : Fin (K' + 1) × Bool := (Fin.last K', false)
  have hb0F' : b0' ≠ bF' := by simp [b0', bF']
  have h2K' : 2 * (K' + 1) = q - 2 * m + 2 := by
    rcases he with ⟨t, rfl⟩; dsimp only [K']; rw [hcardβ]; omega
  rw [Nat.card_congr ((sumOneHalfI_equiv hij hq he).trans (sumOneHalfI_boxEquiv hij hq he)),
    natCard_pi_pred (fun (r : β) (u : Fin (K' + 1) × Bool) ↦ u ≠ b0' ∧ (r.1 < j → u ≠ bF')),
    shiPair_prod_three_regions hij (q - 2 * m) (q - 2 * m) (q - 2 * m + 1) _
      (fun s hsi ↦ by simp [lt_trans hsi hij, card_compl_two hb0F', h2K'])
      (fun s _ hsj ↦ by simp [hsj, card_compl_two hb0F', h2K'])
      (fun s hjs ↦ by simp [lt_asymm hjs, card_compl_one b0', h2K']),
    ← pow_add, show i.1 + (j.1 - i.1 - 1) = j.1 - 1 by have := hij; omega,
    show m - (j.1 + 1) = m - 1 - j.1 by omega]

/-- Characteristic quasi-polynomial of `B_m` restricted to `{x_i + x_j = 1}` for `i < j` and
`q ≥ 2 m + 1`. -/
theorem resCharQuasiPoly_shiTypeB_sumHyp_one {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeB m) (sumHyp i j 1) q =
      if Odd q then
        (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1) *
          (q - 2 * m + 2) ^ (m - (j.1 + 1))
      else
        (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
          ((q - 2 * m + 2) ^ (m - j.1) - (q - 2 * m + 1) ^ (m - (j.1 + 1))) := by
  classical
  rw [resCharQuasiPoly_def]
  by_cases ho : Odd q
  · rw [card_shiTypeB_sumHyp_one_no_halfMod hij _ fun x ↦ ⟨fun hxR ↦ ⟨hxR, fun s h2 ↦
        (((mem_modHypRestrictionSet_shiTypeB_sumHyp_one_iff hij x).mp hxR).2.1 s).1
          ((two_mul_eq_zero_iff_odd ho).mp h2)⟩, And.left⟩,
      natCard_sumHyp_one_core hij hq False False.elim (fun _ ↦ False) (fun _ _ h ↦ h.elim)]
    simp only [ho, ↓reduceIte]
  · have he : Even q := Nat.not_odd_iff_even.mp ho; have hq0 : 0 < q := by omega
    have hiff (x : Fin m → ZMod q) := mem_modHypRestrictionSet_shiTypeB_sumHyp_one_iff hij x
    let U := Finset.univ.filter fun k : Fin m ↦ k ≠ j
    rw [natCard_split_halfMod hq0 (modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q) U
      (fun x hxR r _ s _ hxr hxs ↦ by
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;>
          exact (((hiff x).mp hxR).2.2 _ _ h).1 (by rw [hxr, hxs, sub_self]))
      (fun x hxR r hxr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hrj ↦ by
        have hx := (hiff x).mp hxR; have hxj : x j = halfMod q := hrj ▸ hxr
        exact (hx.2.2 i j hij).2.1 <| by
          rw [eq_sub_of_add_eq (hxj ▸ hx.1 : x i + halfMod q = 1), hxj, sub_sub,
            halfMod_add_self he (by omega), sub_zero]⟩),
      card_shiTypeB_sumHyp_one_no_halfMod hij _ fun x ↦ ⟨fun ⟨hxR, hnh⟩ ↦ ⟨hxR, fun r h2 ↦
        (halfMod_def (q := q) ▸ (two_mul_eq_zero_iff_even he (by omega)).mp h2).elim
          (((hiff x).mp hxR).2.1 r).1 (hnh r)⟩,
        fun ⟨hxR, h2⟩ ↦ ⟨hxR, fun r hh ↦ h2 r (by
          rw [hh, halfMod_def]
          exact (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl))⟩⟩,
      natCard_sumHyp_one_core hij hq False False.elim (fun _ ↦ False) (fun _ _ h ↦ h.elim)]
    simp only [ho, ↓reduceIte, false_and, Nat.sub_zero]
    rw [shiPair_prod_three_regions hij (q - 2 * m - 1) (q - 2 * m) (q - 2 * m + 1) _
      (fun s hsi ↦ by simp [hsi, lt_trans hsi hij])
      (fun s his hsj ↦ by simp [lt_asymm his, hsj])
      (fun s hjs ↦ by simp [lt_asymm (lt_trans hij hjs), lt_asymm hjs])]
    let f : Fin m → ℕ := fun k ↦ Nat.card {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (sumHyp i j 1) q ∧ x k = halfMod q}
    rw [show ∑ k ∈ U, f k = f i + ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), f k by
      rw [← Finset.add_sum_erase U f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.ne⟩)]
      congr 1; exact Finset.sum_congr (by ext k; simp [U]) fun _ _ ↦ rfl,
      sum_split_three_regions hij f]; set T := q - 2 * m
    have hT1 : (T - 1) + 1 = T := by rcases he with ⟨t, rfl⟩; omega
    have hji1 : 1 + (j.1 - i.1 - 1) = j.1 - i.1 := by have := hij; omega
    set S1 := ∑ t : Fin i.1, f ⟨t.1, lt_trans t.2 i.2⟩
    set S2 := ∑ t : Fin (j.1 - i.1 - 1), f ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩
    set S3 := ∑ t : Fin (m - j.1 - 1), f ⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩
    set A := T * ((T - 1) ^ i.1 * T ^ (j.1 - i.1 - 1) * (T + 1) ^ (m - (j.1 + 1)))
    have h12 : A + S1 = T ^ j.1 * (T + 1) ^ (m - (j.1 + 1)) := by
      have hS1 : S1 = T ^ (j.1 - i.1) * (T + 1) ^ (m - (j.1 + 1)) *
          ∑ t : Fin i.1, ((T - 1) + 1) ^ t.1 * (T - 1) ^ (i.1 - 1 - t.1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hti : (⟨t.1, lt_trans t.2 i.2⟩ : Fin m) < i := t.2; dsimp only [f]
        rw [card_shiTypeB_sumHyp_one_at_halfMod hij hti.ne (lt_trans hti hij).ne hq he, hT1]
        simp only [hti, ↓reduceIte, T]; (conv_rhs => rw [← hji1, pow_add, pow_one])
        rw [pow_succ]; ring
      rw [hS1, show A = T ^ (j.1 - i.1) * (T + 1) ^ (m - (j.1 + 1)) * (T - 1) ^ i.1 by
          dsimp [A]; (conv_rhs => rw [← hji1, pow_add, pow_one]); ring,
        ← mul_add, add_comm ((T - 1) ^ i.1) _, sum_geom_step (T - 1) i.1, hT1, mul_right_comm,
        ← pow_add, show j.1 - i.1 + i.1 = j.1 by have := hij; omega]
    have h12i : T ^ j.1 * (T + 1) ^ (m - (j.1 + 1)) + f i =
        T ^ (j.1 - 1) * (T + 1) ^ (m - j.1) := by
      rw [show f i = _ from card_shiTypeB_sumHyp_one_at_halfMod_i hij hq he,
        show m - 1 - j.1 = m - (j.1 + 1) by omega,
        show T ^ j.1 = T ^ (j.1 - 1) * T by
          rw [← pow_succ, Nat.sub_add_cancel (by have := hij; omega)],
        show (T + 1) ^ (m - j.1) = (T + 1) ^ (m - (j.1 + 1)) * (T + 1) by
          rw [← pow_succ, show m - (j.1 + 1) + 1 = m - j.1 by have := j.2; omega]]
      dsimp only [T]; ring
    have h12i3 : T ^ (j.1 - 1) * (T + 1) ^ (m - j.1) + S2 =
        T ^ i.1 * (T + 1) ^ (j.1 - i.1 - 1) * (T + 1) ^ (m - j.1) := by
      have hS2 : S2 = T ^ i.1 * (T + 1) ^ (m - j.1) *
          ∑ t : Fin (j.1 - i.1 - 1), (T + 1) ^ t.1 * T ^ (j.1 - i.1 - 1 - 1 - t.1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        let r : Fin m := ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩
        have hit : i < r := Fin.lt_def.mpr (by dsimp [r]; omega)
        have htj : r < j := Fin.lt_def.mpr (by dsimp [r]; have := t.2; omega)
        rw [show f r = _ from card_shiTypeB_sumHyp_one_at_halfMod hij hit.ne' htj.ne hq he]
        simp only [lt_asymm hit, htj, ↓reduceIte, r, T]
        rw [show i.1 + 1 + t.1 - i.1 = t.1 + 1 by omega,
          show j.1 - 1 - (i.1 + 1 + t.1) = j.1 - i.1 - 1 - 1 - t.1 by omega,
          show m - j.1 = 1 + (m - (j.1 + 1)) by have := j.2; omega,
          pow_add, pow_add, pow_one]; ring
      rw [hS2, show T ^ (j.1 - 1) = T ^ i.1 * T ^ (j.1 - i.1 - 1) by
          rw [← pow_add, show i.1 + (j.1 - i.1 - 1) = j.1 - 1 by have := hij; omega],
        mul_right_comm (T ^ i.1), ← mul_add, add_comm (T ^ (j.1 - i.1 - 1)) _,
        sum_geom_step T (j.1 - i.1 - 1)]; ring
    have hS3 : S3 = T ^ i.1 * (T + 1) ^ (j.1 - i.1 - 1) *
        ((T + 2) * ∑ t : Fin (m - j.1 - 1), (T + 2) ^ t.1 * (T + 1) ^ (m - j.1 - 2 - t.1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      let r : Fin m := ⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩
      have hjt : j < r := Fin.lt_def.mpr (by dsimp [r]; omega); dsimp only [f]
      rw [card_shiTypeB_sumHyp_one_at_halfMod hij (lt_trans hij hjt).ne' hjt.ne' hq he]
      simp only [lt_asymm (lt_trans hij hjt), lt_asymm hjt, ↓reduceIte, r, T]
      rw [show j.1 + 1 + t.1 - j.1 = t.1 + 1 by omega,
        show m - (j.1 + 1 + t.1 + 1) = m - j.1 - 2 - t.1 by omega, pow_succ]; ring
    rw [show A + (f i + (S1 + S2 + S3)) = (((A + S1) + f i) + S2) + S3 by ring, h12, h12i,
      h12i3, hS3, ← mul_add, sum_geom_step_tail T (m - j.1) (by have := j.2; omega),
      show m - j.1 - 1 = m - (j.1 + 1) by omega]

/-- Characteristic quasi-polynomial of the deletion `B_m \ {x_i + x_j = 1}` for `i < j` and
`q ≥ 2 m + 1`. -/
theorem charQuasiPoly_shiTypeB_erase_sumHyp_one {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeB m).erase (sumHyp i j 1)) q =
      (q - 2 * m) ^ m + resCharQuasiPoly (shiTypeB m) (sumHyp i j 1) q := by
  have hmem : sumHyp i j 1 ∈ shiTypeB m :=
    mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inr (Or.inr rfl))⟩))
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hmem hH' hne) (by omega),
    charQuasiPoly_shiTypeB hq]

end Papers.arxiv_2509_02043
