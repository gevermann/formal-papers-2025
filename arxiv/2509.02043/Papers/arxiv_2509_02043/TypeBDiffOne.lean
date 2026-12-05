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
# Type B Difference-One-Hyperplane Restriction of the Shi Arrangement

Formalizes the characteristic quasi-polynomials of the `{x_i - x_j = 1}` restriction and
deletion of the type `B` Shi arrangement `B_m` for `i < j` (Theorem 1.5 of Akihiro Higashitani,
Masato Konoike, Norihiro Nakashima, and Satoshi Ono, *Characteristic quasi-polynomials of
deletions of Shi arrangements of type C and type D*, `arXiv:2509.02043v3`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeB_diffHyp_one`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeB_erase_diffHyp_one`: restriction and deletion
  formulas for `B_m` on `{x_i - x_j = 1}`.

## Source correspondence

- `main_ver2.tex` lines 199–222 (`\label{typeB}`, line 209).
-/

public section

namespace Papers.arxiv_2509_02043

open Finset

/-! ### 1. Hyperplane distinctness, boundary, half-modulus, and counting helpers -/

private lemma coordHyp_ne_diffHyp {m : ℕ} (k : Fin m) {i j : Fin m} (hij : i < j)
    (c₁ c₂ : ℤ) : coordHyp k c₁ ≠ diffHyp i j c₂ := by
  intro h; rw [coordHyp_def, diffHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, _⟩ | ⟨hα, _⟩ <;>
    have hvi := LinearMap.congr_fun hα (Pi.single i (1 : ℤ)) <;>
    have hvj := LinearMap.congr_fun hα (Pi.single j (1 : ℤ)) <;>
    simp only [LinearMap.proj_apply, LinearMap.neg_apply, HyperplaneArrangement.braidForm_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne hij.ne, Pi.single_eq_of_ne hij.ne'] at hvi hvj <;>
    (by_cases hki : k = i <;> [subst hki; skip] <;> simp_all [hij.ne])

private lemma diffHyp_eq_diffHyp_iff {m : ℕ} {a b i j : Fin m} (hab : a < b) (hij : i < j)
    {c₁ c₂ : ℤ} : diffHyp a b c₁ = diffHyp i j c₂ ↔ a = i ∧ b = j ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ by subst ha hb hc; rfl⟩
  rw [diffHyp_def, diffHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, hc⟩ | ⟨hα, _⟩ <;>
    have hva := LinearMap.congr_fun hα (Pi.single a (1 : ℤ)) <;>
    have hvb := LinearMap.congr_fun hα (Pi.single b (1 : ℤ)) <;>
    simp only [HyperplaneArrangement.braidForm_apply, LinearMap.neg_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.ne, Pi.single_eq_of_ne hab.ne'] at hva hvb
  · exact ⟨by_contra fun e ↦ by by_cases haj : a = j <;> simp [haj, hij.ne', e] at hva,
      by_contra fun e ↦ by by_cases hbi : b = i <;> simp [hbi, hij.ne, e] at hvb, hc⟩
  · have : a = j := by_contra fun e ↦ by by_cases hai : a = i <;> simp [hai, hij.ne, e] at hva
    have : b = i := by_contra fun e ↦ by by_cases hbj : b = j <;> simp [hbj, hij.ne', e] at hvb
    subst_vars; exact (lt_asymm hab hij).elim

private lemma mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff {m q : ℕ} {i j : Fin m}
    (hij : i < j) (x : Fin m → ZMod q) :
    x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ↔
      x i - x j = 1 ∧ (∀ s : Fin m, x s ≠ 0 ∧ x s ≠ 1) ∧
      (∀ a b : Fin m, a < b → x a - x b ≠ 0 ∧ ((a ≠ i ∨ b ≠ j) → x a - x b ≠ 1) ∧
        x a + x b ≠ 0 ∧ x a + x b ≠ 1) := by
  let mkB (s : Fin m) {H'} (h) : H' ∈ shiTypeB m := mem_shiTypeB_iff.mpr (Or.inl ⟨s, h⟩)
  let mkD (a b : Fin m) (hab : a < b) {H'} (h) : H' ∈ shiTypeB m :=
    mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, h⟩))
  have hmem := mkD i j hij (Or.inr (Or.inl rfl))
  rw [mem_modHypRestrictionSet_iff_of_irred
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hmem hH' hne)]
  simp only [mem_modHyperplaneSet_diffHyp, Int.cast_one]
  refine ⟨fun ⟨hxij, hall⟩ ↦ ⟨hxij, fun s ↦ ⟨?_, ?_⟩, fun a b hab ↦ ⟨?_, fun hne ↦ ?_,
      ?_, ?_⟩⟩, fun ⟨hxij, h1, hpair⟩ ↦ ⟨hxij, fun H' hH' hne ↦ ?_⟩⟩
  · simpa using hall _ (mkB s (Or.inl rfl)) (coordHyp_ne_diffHyp s hij 0 1)
  · simpa using hall _ (mkB s (Or.inr rfl)) (coordHyp_ne_diffHyp s hij 1 1)
  · simpa using hall _ (mkD a b hab (Or.inl rfl)) (by simp [diffHyp_eq_diffHyp_iff hab hij])
  · simpa using hall _ (mkD a b hab (Or.inr (Or.inl rfl)))
      (by simp [diffHyp_eq_diffHyp_iff hab hij]; tauto)
  · simpa using hall _ (mkD a b hab (Or.inr (Or.inr (Or.inl rfl))))
      (shiPair_diffHyp_ne_sumHyp hij hab 1 0).symm
  · simpa using hall _ (mkD a b hab (Or.inr (Or.inr (Or.inr rfl))))
      (shiPair_diffHyp_ne_sumHyp hij hab 1 1).symm
  · rcases mem_shiTypeB_iff.mp hH' with ⟨s, rfl | rfl⟩ | hD; · simpa using (h1 s).1
    · simpa using (h1 s).2
    · obtain ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD <;> first
        | simpa using (hpair a b hab).1 | simpa using (hpair a b hab).2.2.1
        | simpa using (hpair a b hab).2.2.2
        | simpa using (hpair a b hab).2.1 (not_and_or.mp fun h ↦ hne (by simp [h]))

private abbrev DiffOneCoreSet (n q : ℕ) (i j : Fin n) (cHalf : Prop) (P_T : Fin n → Prop) :=
  {y : Fin n → ZMod q //
    y i - y j = 1 ∧ (∀ s : Fin n, y s ≠ 0 ∧ y s ≠ 1 ∧ 2 * y s ≠ 0) ∧
    (∀ a b : Fin n, a < b →
      y a - y b ≠ 0 ∧ ((a ≠ i ∨ b ≠ j) → y a - y b ≠ 1) ∧ y a + y b ≠ 0 ∧ y a + y b ≠ 1) ∧
    (cHalf → ∀ s : Fin n, y s + halfMod q ≠ 1 ∧ (P_T s → halfMod q - y s ≠ 1))}

private lemma pair_ne_and_sum_ne {n q : ℕ} {i j : Fin n} {x : Fin n → ZMod q}
    (hp : ∀ a b : Fin n, a < b → x a - x b ≠ 0 ∧ ((a ≠ i ∨ b ≠ j) → x a - x b ≠ 1) ∧
      x a + x b ≠ 0 ∧ x a + x b ≠ 1) {a b : Fin n} (hab : a ≠ b) :
    (x a ≠ x b ∧ x a + x b ≠ 0) ∧ x a + x b ≠ 1 := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨⟨sub_ne_zero.mp (hp a b h).1, (hp a b h).2.2.1⟩, (hp a b h).2.2.2⟩
  · exact ⟨⟨(sub_ne_zero.mp (hp b a h).1).symm, by rw [add_comm]; exact (hp b a h).2.2.1⟩,
      by rw [add_comm]; exact (hp b a h).2.2.2⟩

private lemma three_le_of_distinct {m : ℕ} {i j k : Fin m} (hij : i < j) (hki : k ≠ i)
    (hkj : k ≠ j) : 3 ≤ m := by
  have := card_le_univ ({i, j, k} : Finset (Fin m))
  rwa [card_insert_of_notMem (by simp [hij.ne, hki.symm]), card_pair hkj.symm,
    Fintype.card_fin] at this

private lemma circleVal_symm {q : ℕ} (hq0 : 0 < q) {z : ZMod q} (hz : 2 * z ≠ 0) :
    circleVal q ((circleEquiv q hq0).symm ⟨z, hz⟩) = z := by
  rw [← circleEquiv_apply q hq0]
  exact congrArg Subtype.val ((circleEquiv q hq0).apply_symm_apply ⟨z, hz⟩)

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
  have := p.1.2; rw [ne_eq, add_comm, halfMod_def, halfMod_add_circleVal_eq_one_iff he hq,
    ne_eq, halfMod_sub_circleVal_eq_one_iff he hq]; refine and_congr ?_ (imp_congr_right fun _ ↦
    ?_) <;> exact not_congr (and_congr_left fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)

private lemma halfMod_circleVal_ne_one_of_lt {q : ℕ} (he : Even q) (hq : 4 ≤ q)
    (p : Fin ((q - 1) / 2) × Bool) (hp : p.1.1 < (q - 1) / 2 - 1) :
    halfMod q - circleVal q p ≠ 1 ∧ circleVal q p - halfMod q ≠ 1 ∧
      halfMod q + circleVal q p ≠ 1 := by
  have := p.1.2; rw [ne_eq, ne_eq, ne_eq, halfMod_def, halfMod_sub_circleVal_eq_one_iff he hq,
    circleVal_sub_halfMod_eq_one_iff he hq, halfMod_add_circleVal_eq_one_iff he hq]; omega

private lemma circleVal_last_true_pair {q : ℕ} (hq : 4 ≤ q) (p : Fin ((q - 1) / 2) × Bool)
    (hp : p.1.1 < (q - 1) / 2 - 1) :
    let pJ : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, true)
    (circleVal q p ≠ circleVal q pJ ∧ circleVal q p + circleVal q pJ ≠ 0) ∧
    circleVal q p - circleVal q pJ ≠ 1 ∧
    (circleVal q pJ - circleVal q p = 1 ↔ p.1.1 = (q - 1) / 2 - 2 ∧ p.2 = true) ∧
    (circleVal q p + circleVal q pJ = 1 ↔ p.1.1 = (q - 1) / 2 - 2 ∧ p.2 = false) := by
  intro pJ; have hne : p.1 ≠ pJ.1 := Fin.ne_of_lt hp
  refine ⟨(circleVal_ne_and_add_ne_zero_iff (by omega)).mpr hne, ?_, ?_, ?_⟩
  · rw [ne_eq, circleVal_sub_eq_one_iff_of_col_ne (by omega) hne]
    rintro (⟨_, _, h1⟩ | ⟨_, h2, _⟩) <;> [exact absurd h1 (by dsimp [pJ]; omega); cases h2]
  all_goals first | rw [circleVal_sub_eq_one_iff_of_col_ne (by omega) hne.symm]
                  | rw [circleVal_add_eq_one_iff_of_col_ne (by omega) hne]
  all_goals simp only [pJ, Bool.true_eq_false, false_and, or_false, true_and]; exact
    ⟨fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩⟩

private lemma no_zero_true_iff_of_boundary {ι : Type*} [Finite ι] [LinearOrder ι]
    {M K : ℕ} (hK : 0 < K) {f : ι → Fin M × Bool} {box : ι → Fin K × Bool}
    (hside : ∀ r, (f r).2 = (box r).2)
    (hzero : ∀ r, (f r).1.1 = 0 ↔ (box r).1.1 = 0 ∧ ∀ r', ¬ colBefore box r' r) :
    (∀ r, ¬ ((f r).1.1 = 0 ∧ (f r).2 = true)) ↔ ∀ r, box r ≠ (⟨0, hK⟩, true) := by
  have := Fintype.ofFinite ι
  refine ⟨fun hf r hr ↦ ?_, fun hbox r ⟨h1, h2⟩ ↦
    hbox r (Prod.ext (Fin.ext ((hzero r).mp h1).1) ((hside r).symm.trans h2))⟩
  obtain ⟨u, huS, hmin⟩ := exists_min_image (univ.filter fun s ↦ box s = (⟨0, hK⟩, true)) id
    ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  have hu : box u = (⟨0, hK⟩, true) := (mem_filter.mp huS).2
  refine hf u ⟨(hzero u).mpr ⟨by simp [hu], fun r' hcb ↦ ?_⟩, by rw [hside, hu]⟩
  rcases (colBefore_def box r' u).mp hcb with hlt | ⟨heq, h⟩
  · simp only [hu, Fin.lt_def] at hlt; omega
  · rcases h with ⟨_, h⟩ | ⟨hrt, _, hlt⟩ | ⟨_, h, _⟩ <;> [simp [hu] at h;
      exact not_le_of_gt hlt (hmin r' (mem_filter.mpr ⟨mem_univ _,
        Prod.ext (by rw [heq, hu]) hrt⟩)); simp [hu] at h]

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
  rcases (colBefore_def box u r').mp hcb with hlt | ⟨heq, h⟩
  · have := (box r').1.2; simp only [hu, Fin.lt_def, Fin.val_last] at hlt; omega
  · rcases h with ⟨_, hrf⟩ | ⟨_, hrt, hlt⟩ | ⟨huf, _⟩ <;> [exact hnoF r' (Prod.ext
      (by rw [← heq, hu]) hrf); exact not_le_of_gt hlt (hmax r' (mem_filter.mpr ⟨mem_univ _,
      Prod.ext (by rw [← heq, hu]) hrt⟩)); simp [hu] at huf]

private lemma natCard_sigma_const {A : Type*} {B : A → Type*} [Finite A] [∀ a, Finite (B a)]
    {c : ℕ} (hc : ∀ a, Nat.card (B a) = c) : Nat.card (Σ a, B a) = Nat.card A * c := by
  have := Fintype.ofFinite A; have : ∀ a, Fintype (B a) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_sigma, sum_congr rfl (fun a _ ↦ hc a), sum_const, card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul]

private lemma natCard_avoid3_coe {W : Type*} [Finite W] (S : Set W)
    {v₁ v₂ v₃ : W} (P₁ P₂ P₃ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃]
    (hv₁ : P₁ → v₁ ∈ S) (hv₂ : P₂ → v₂ ∈ S) (hv₃ : P₃ → v₃ ∈ S)
    (h12 : P₁ → P₂ → v₁ ≠ v₂) (h13 : P₁ → P₃ → v₁ ≠ v₃) (h23 : P₂ → P₃ → v₂ ≠ v₃) :
    Nat.card {u : S // (P₁ → u.1 ≠ v₁) ∧ (P₂ → u.1 ≠ v₂) ∧ (P₃ → u.1 ≠ v₃)} =
      Nat.card S - ((if P₁ then 1 else 0) + (if P₂ then 1 else 0) + if P₃ then 1 else 0) := by
  have := Classical.decEq W; have := Fintype.ofFinite S
  let A (P : Prop) [Decidable P] (v : W) (hv : P → v ∈ S) : Finset S :=
    if h : P then {⟨v, hv h⟩} else ∅
  have hd {P Q : Prop} [Decidable P] [Decidable Q] {a b : W} {ha : P → a ∈ S} {hb : Q → b ∈ S}
      (hab : P → Q → a ≠ b) : Disjoint (A P a ha) (A Q b hb) :=
    disjoint_left.mpr fun _ hx hy ↦ by dsimp [A] at hx hy; split_ifs at hx hy <;> simp_all
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ by
        dsimp [A]; by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;>
          simp [h1, h2, h3, Subtype.ext_iff] : _ ≃
        {u : S // u ∉ A P₁ v₁ hv₁ ∪ A P₂ v₂ hv₂ ∪ A P₃ v₃ hv₃}),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe,
    card_union_of_disjoint (disjoint_union_left.mpr ⟨hd h13, hd h23⟩),
    card_union_of_disjoint (hd h12), Nat.card_eq_fintype_card]; dsimp [A]; split_ifs <;> simp

private lemma natCard_avoid2_univ {U : Type*} [Finite U] {u₁ u₂ : U} (P₁ P₂ : Prop)
    [Decidable P₁] [Decidable P₂] (h12 : P₁ → P₂ → u₁ ≠ u₂) :
    Nat.card {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂)} =
      Nat.card U - ((if P₁ then 1 else 0) + if P₂ then 1 else 0) := by
  rw [Nat.card_congr (⟨fun u ↦ ⟨⟨u.1, trivial⟩, u.2.1, u.2.2, False.elim⟩,
      fun u ↦ ⟨u.1.1, u.2.1, u.2.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃
        {u : (Set.univ : Set U) // (P₁ → u.1 ≠ u₁) ∧ (P₂ → u.1 ≠ u₂) ∧ (False → u.1 ≠ u₂)}),
    natCard_avoid3_coe _ P₁ P₂ False (fun _ ↦ trivial) (fun _ ↦ trivial) False.elim h12
      (fun _ ↦ False.elim) (fun _ ↦ False.elim), Nat.card_congr (Equiv.Set.univ U)]; simp

private lemma sum_split_three_regions {m : ℕ} {i j : Fin m} (hij : i < j) (f : Fin m → ℕ) :
    ∑ k ∈ univ.filter (fun k : Fin m ↦ k ≠ i ∧ k ≠ j), f k =
      (∑ t : Fin i.1, f ⟨t.1, by have := t.2; have := i.2; omega⟩) +
      (∑ t : Fin (j.1 - i.1 - 1), f ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) +
      (∑ t : Fin (m - j.1 - 1), f ⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) := by
  classical
  have hbij (a d : ℕ) (hdm : a + d ≤ m) (P : Fin m → Prop) [DecidablePred P]
      (hiff : ∀ r : Fin m, P r ↔ a ≤ r.1 ∧ r.1 < a + d) :
      ∑ k ∈ univ.filter P, f k = ∑ t : Fin d, f ⟨a + t.1, by have := t.2; omega⟩ :=
    sum_bij (fun k hk ↦ ⟨k.1 - a, by have := (hiff k).mp (mem_filter.mp hk).2; omega⟩)
      (fun _ _ ↦ mem_univ _) (fun _ h₁ _ h₂ e ↦ Fin.ext (by
        have := (hiff _).mp (mem_filter.mp h₁).2; have := (hiff _).mp (mem_filter.mp h₂).2
        have := congrArg Fin.val e; dsimp at *; omega))
      (fun t _ ↦ ⟨⟨a + t.1, by have := t.2; omega⟩, mem_filter.mpr ⟨mem_univ _,
        (hiff _).mpr ⟨Nat.le_add_right _ _, by dsimp; have := t.2; omega⟩⟩, Fin.ext (by simp)⟩)
      (fun k hk ↦ congrArg f (Fin.ext (by
        have := (hiff k).mp (mem_filter.mp hk).2; dsimp; omega)))
  rw [show (univ.filter fun k : Fin m ↦ k ≠ i ∧ k ≠ j) = (univ.filter fun k ↦ k < i) ∪
      (univ.filter fun k ↦ i < k ∧ k < j) ∪ (univ.filter fun k ↦ j < k) by
        ext k; simp only [mem_filter, mem_union, mem_univ, true_and, Fin.lt_def]; omega,
    sum_union (disjoint_union_left.mpr ⟨disjoint_filter.mpr fun _ _ h1 h3 ↦ lt_asymm
      (lt_trans h1 hij) h3, disjoint_filter.mpr fun _ _ h2 h3 ↦ lt_asymm h2.2 h3⟩),
    sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2.1),
    show ∑ k ∈ univ.filter (fun k : Fin m ↦ k < i), f k = _ from by
      simpa using hbij 0 i.1 (by have := i.2; omega) _
        (fun _ ↦ by simp only [Fin.lt_def]; omega),
    hbij (i.1 + 1) (j.1 - i.1 - 1) (by have := hij; have := j.2; omega) _ (fun _ ↦ by
      simp only [Fin.lt_def]; omega),
    hbij (j.1 + 1) (m - j.1 - 1) (by have := j.2; omega) _ (fun _ ↦ by
      simp only [Fin.lt_def]; omega)]

private lemma prod_shiTypeB_cut {n : ℕ} {i j : Fin n} (hij : i < j) (c T : ℕ) (hc : c ≤ n) :
    ∏ s : {s : Fin n // s ≠ i ∧ s ≠ j},
      (T + 1 - (if c ≤ s.1.1 then 1 else 0) - (if s.1 < i ∨ j < s.1 then 1 else 0)) =
    if c ≤ i.1 then
      T ^ c * (T - 1) ^ (i.1 - c) * T ^ (j.1 - i.1 - 1) * (T - 1) ^ (n - 1 - j.1)
    else if c ≤ j.1 then
      T ^ i.1 * (T + 1) ^ (c - i.1 - 1) * T ^ (j.1 - c) * (T - 1) ^ (n - 1 - j.1)
    else T ^ i.1 * (T + 1) ^ (j.1 - i.1 - 1) * T ^ (c - j.1 - 1) * (T - 1) ^ (n - c) := by
  classical
  let β := {s : Fin n // s ≠ i ∧ s ≠ j}
  let F (a b : ℕ) : Finset β := univ.filter fun s : β ↦ a ≤ s.1.1 ∧ s.1.1 < b
  let f (s : β) := T + 1 - (if c ≤ s.1.1 then 1 else 0) - (if s.1 < i ∨ j < s.1 then 1 else 0)
  have pF (a b v : ℕ) (hbn : b ≤ n) (hno : ∀ t, a ≤ t → t < b → t ≠ i.1 ∧ t ≠ j.1)
      (hfv : ∀ s : β, a ≤ s.1.1 → s.1.1 < b → f s = v) : ∏ s ∈ F a b, f s = v ^ (b - a) := by
    rw [prod_congr rfl fun s hs ↦ hfv s (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2,
      prod_const, ← Nat.card_Ico]
    refine congrArg (v ^ ·) (card_bij (fun s _ ↦ s.1.1) (fun _ hs ↦ mem_Ico.mpr
      (mem_filter.mp hs).2) (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h)) fun t ht ↦ by
        rw [mem_Ico] at ht; have h := hno t ht.1 ht.2
        exact ⟨⟨⟨t, by omega⟩, Fin.ne_of_val_ne h.1, Fin.ne_of_val_ne h.2⟩,
          mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩)
  have hd {a b c' d : ℕ} (hbc : b ≤ c') : Disjoint (F a b) (F c' d) :=
    disjoint_filter.mpr fun _ _ _ _ ↦ by omega
  have split4 (b₁ a₂ b₂ a₃ b₃ a₄ v₂ : ℕ)
      (hle : b₁ ≤ a₂ ∧ a₂ ≤ b₂ ∧ b₂ ≤ a₃ ∧ a₃ ≤ b₃ ∧ b₃ ≤ a₄ ∧ a₄ ≤ n)
      (hno : (∀ t, t < b₁ → t ≠ i.1 ∧ t ≠ j.1) ∧ (∀ t, a₂ ≤ t → t < b₂ → t ≠ i.1 ∧ t ≠ j.1) ∧
        (∀ t, a₃ ≤ t → t < b₃ → t ≠ i.1 ∧ t ≠ j.1) ∧ (∀ t, a₄ ≤ t → t < n → t ≠ i.1 ∧ t ≠ j.1))
      (hp : ∀ s : β,
        s.1.1 < b₁ ∨ (a₂ ≤ s.1.1 ∧ s.1.1 < b₂) ∨ (a₃ ≤ s.1.1 ∧ s.1.1 < b₃) ∨ a₄ ≤ s.1.1)
      (hf : ∀ s : β, (s.1.1 < b₁ → f s = T) ∧ (a₂ ≤ s.1.1 → s.1.1 < b₂ → f s = v₂) ∧
        (a₃ ≤ s.1.1 → s.1.1 < b₃ → f s = T) ∧ (a₄ ≤ s.1.1 → f s = T - 1)) :
      ∏ s : β, f s = T ^ b₁ * v₂ ^ (b₂ - a₂) * T ^ (b₃ - a₃) * (T - 1) ^ (n - a₄) := by
    have hdu := @disjoint_union_left β _
    rw [show (univ : Finset β) = F 0 b₁ ∪ F a₂ b₂ ∪ F a₃ b₃ ∪ F a₄ n from by
        ext s; simp only [F, mem_univ, mem_union, mem_filter, true_and, true_iff, Nat.zero_le,
          s.1.2, and_true, or_assoc]; exact hp s,
      prod_union (hdu.mpr ⟨hdu.mpr ⟨hd (by omega), hd (by omega)⟩, hd (by omega)⟩),
      prod_union (hdu.mpr ⟨hd (by omega), hd (by omega)⟩), prod_union (hd hle.1),
      pF 0 b₁ T (by omega) (fun t _ ↦ hno.1 t) (fun s _ ↦ (hf s).1), pF a₂ b₂ v₂ (by omega)
        hno.2.1 (fun s ↦ (hf s).2.1), pF a₃ b₃ T (by omega) hno.2.2.1 (fun s ↦ (hf s).2.2.1),
      pF a₄ n (T - 1) le_rfl hno.2.2.2 (fun s h _ ↦ (hf s).2.2.2 h), Nat.sub_zero]
  have hijv : i.1 < j.1 := hij; have hjv := j.2
  split_ifs with h1 h2 <;> [rw [split4 c c i.1 (i.1 + 1) j.1 (j.1 + 1) (T - 1) (by omega)];
    rw [split4 i.1 (i.1 + 1) c c j.1 (j.1 + 1) (T + 1) (by omega)];
    rw [split4 i.1 (i.1 + 1) j.1 (j.1 + 1) c c (T + 1) (by omega)]] <;> first
    | simp only [Nat.sub_add_eq, Nat.sub_right_comm n j.1 1]
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> constructor <;> omega)
    | (intro s; have := Fin.val_ne_of_ne s.2.1; have := Fin.val_ne_of_ne s.2.2
       have := s.1.2; omega)
    | (intro s; simp only [f, Fin.lt_def]; refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> split_ifs <;>
        omega)

private noncomputable def removeCoord_diffHyp_one_at_halfMod_equiv {m q : ℕ} {i j k : Fin m}
    (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) (hq : 2 * m + 1 ≤ q) (he : Even q) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ∧ x k = halfMod q} ≃
    DiffOneCoreSet (m - 1) q ((finRemoveOrderIso k).symm ⟨i, hki.symm⟩)
      ((finRemoveOrderIso k).symm ⟨j, hkj.symm⟩) True (fun r ↦ k.1 ≤ r.1) :=
  let iso := finRemoveOrderIso k
  let i' := iso.symm ⟨i, hki.symm⟩; let j' := iso.symm ⟨j, hkj.symm⟩
  have hq8 : 8 ≤ q := by have := three_le_of_distinct hij hki hkj; rcases he with ⟨t, rfl⟩; omega
  have hval (s : Fin m) (hs : s ≠ k) : (iso (iso.symm ⟨s, hs⟩)).1 = s :=
    congrArg Subtype.val (iso.apply_symm_apply ⟨s, hs⟩)
  { toFun := fun ⟨x, hxR, hxk⟩ ↦ by
      have hx := (mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff hij x).mp hxR
      let y : Fin (m - 1) → ZMod q := fun r ↦ x (iso r).1
      have hy2 (r : Fin (m - 1)) : 2 * y r ≠ 0 := fun h2 ↦
        ((two_mul_eq_zero_iff_even he (by omega)).mp h2).elim (hx.2.1 _).1 fun hh ↦
          (pair_ne_and_sum_ne hx.2.2 (iso r).2).1.1
            (by dsimp [y] at hh; rw [hh, ← halfMod_def, ← hxk])
      refine ⟨y, by dsimp [y]; rw [hval i hki.symm, hval j hkj.symm]; exact hx.1,
        fun r ↦ ⟨(hx.2.1 _).1, (hx.2.1 _).2, hy2 r⟩, fun a b hab ↦ ?_, fun _ r ↦ ⟨?_, ?_⟩⟩
      · have hp := hx.2.2 (iso a).1 (iso b).1 (iso.lt_iff_lt.mpr hab)
        exact ⟨hp.1, fun h ↦ hp.2.1 (Or.imp (fun e q ↦ e (iso.eq_symm_apply.mpr (Subtype.ext q)))
          (fun e q ↦ e (iso.eq_symm_apply.mpr (Subtype.ext q))) h), hp.2.2.1, hp.2.2.2⟩
      · exact fun e ↦ (pair_ne_and_sum_ne hx.2.2 (iso r).2).2 (by dsimp [y] at e; rwa [hxk])
      · exact fun hkr h ↦ (hx.2.2 k (iso r).1 ((finRemoveOrderIso_gt_iff k r).mpr hkr)).2.1
          (Or.inl hki) (by dsimp [y] at h; rwa [hxk])
    invFun := fun ⟨y, hyij, hy1, hypair, hyh⟩ ↦ by
      let x : Fin m → ZMod q := fun s ↦ if h : s = k then halfMod q else y (iso.symm ⟨s, h⟩)
      have hxs (r : Fin (m - 1)) : x (iso r).1 = y r := by simp [x, (iso r).2]
      have hxk : x k = halfMod q := by simp [x]
      have hk2 : 2 * halfMod q = 0 := by
        rw [halfMod_def]; exact (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl)
      have hnz (r) : y r - halfMod q ≠ 0 := fun h ↦ (hy1 r).2.2 (sub_eq_zero.mp h ▸ hk2)
      have hadd0 (r) : y r + halfMod q ≠ 0 := fun h ↦ (hy1 r).2.2
        (by rw [eq_neg_of_add_eq_zero_left h, neg_halfMod he (by omega)]; exact hk2)
      refine ⟨x, (mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff hij x).mpr
          ⟨by rw [← hval i hki.symm, ← hval j hkj.symm, hxs i', hxs j', hyij],
            fun s ↦ ?_, fun a b hab ↦ ?_⟩, hxk⟩
      · by_cases hsk : s = k
        · subst s; rw [hxk]; exact ⟨halfMod_ne_zero he (by omega), halfMod_ne_one he (by omega)⟩
        · simp only [x, hsk, ↓reduceDIte]; exact ⟨(hy1 _).1, (hy1 _).2.1⟩
      · by_cases hak : a = k
        · subst a; let r := iso.symm ⟨b, hab.ne'⟩; rw [hxk, ← hval b hab.ne', hxs]
          exact ⟨fun h ↦ hnz r (by rw [sub_eq_zero.mp h, sub_self]), fun _ ↦ (hyh trivial r).2
              ((finRemoveOrderIso_gt_iff k r).mp ((hval b hab.ne') ▸ hab)),
            by rw [add_comm]; exact hadd0 r, by rw [add_comm]; exact (hyh trivial r).1⟩
        by_cases hbk : b = k
        · subst b; let r := iso.symm ⟨a, hak⟩; rw [hxk, ← hval a hak, hxs]
          exact ⟨hnz r, fun _ ↦ by rw [sub_eq_add_neg, neg_halfMod he (by omega)]; exact
            (hyh trivial r).1, hadd0 r, (hyh trivial r).1⟩
        have hp := hypair (iso.symm ⟨a, hak⟩) (iso.symm ⟨b, hbk⟩) (iso.symm.lt_iff_lt.mpr hab)
        simp only [x, hak, hbk, ↓reduceDIte]
        exact ⟨hp.1, fun h ↦ hp.2.1 (Or.imp
          (fun e q ↦ e (congrArg Subtype.val (iso.symm.injective q)))
          (fun e q ↦ e (congrArg Subtype.val (iso.symm.injective q))) h), hp.2.2.1, hp.2.2.2⟩
    left_inv := fun ⟨x, _, hxk⟩ ↦ Subtype.ext (funext fun s ↦ by
      dsimp; split_ifs with h <;> [exact h ▸ hxk.symm; exact congrArg x (hval s h)])
    right_inv := fun ⟨_, _, _, _, _⟩ ↦ Subtype.ext (funext fun r ↦ by dsimp; simp [(iso r).2]) }

private lemma card_shiTypeB_diffHyp_one_no_hm {m q : ℕ} {i j : Fin m} (hij : i < j)
    (P : (Fin m → ZMod q) → Prop) (hP : ∀ x,
      x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q → (P x ↔ ∀ s, 2 * x s ≠ 0)) :
    Nat.card {x // x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ∧ P x} =
      Nat.card (DiffOneCoreSet m q i j False (fun _ ↦ False)) :=
  have hiff := mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff hij
  Nat.card_congr ⟨fun ⟨x, hxR, hPx⟩ ↦ have hx := (hiff x).mp hxR
      ⟨x, hx.1, fun s ↦ ⟨(hx.2.1 s).1, (hx.2.1 s).2, (hP x hxR).mp hPx s⟩, hx.2.2, False.elim⟩,
    fun ⟨y, hyij, hy1, hypair, _⟩ ↦
      have hyR := (hiff y).mpr ⟨hyij, fun s ↦ ⟨(hy1 s).1, (hy1 s).2.1⟩, hypair⟩
      ⟨y, hyR, (hP y hyR).mpr fun s ↦ (hy1 s).2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### 2. Restriction and deletion on `{x_i - x_j = 1}` -/

private def adjForbid1 {K : ℕ} (p : Fin K × Bool) : Fin (K + 1) × Bool :=
  if p.2 then (p.1.castSucc, false) else (p.1.succ, true)
private def adjForbidLT {K : ℕ} (p : Fin K × Bool) : Fin (K + 1) × Bool :=
  if p.2 then (p.1.succ, true) else (p.1.castSucc, false)
private def adjForbidGT {K : ℕ} (p : Fin K × Bool) : Fin (K + 1) × Bool :=
  if p.2 then (p.1.castSucc, true) else (p.1.succ, false)

private lemma natCard_adjParam (K : ℕ) (hK1 : 1 ≤ K) (P1 P2 : Prop) [Decidable P1]
    [Decidable P2] (hK2 : P1 ∨ P2 → 2 ≤ K) :
    Nat.card {p : Fin K × Bool // (p.2 = true → 0 < p.1.1 ∧ (P1 → p.1.1 + 1 < K)) ∧
        (p.2 = false → P2 → p.1.1 + 1 < K)} =
      (K - (1 + if P1 then 1 else 0)) + (K - if P2 then 1 else 0) := by
  let k0 : Fin K := ⟨0, hK1⟩; let kL : Fin K := ⟨K - 1, by omega⟩
  have hn0 (x : Fin K) (hx : x ≠ k0) : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext h)
  have hnL (x : Fin K) (hx : x ≠ kL) : x.1 + 1 < K :=
    lt_of_le_of_ne (Nat.succ_le_of_lt x.2) fun h ↦ hx (Fin.ext (Nat.eq_sub_of_add_eq h))
  rw [Nat.card_congr (⟨fun p ↦ if hb : p.1.2 = true then Sum.inl ⟨p.1.1,
        fun _ h ↦ by have := (p.2.1 hb).1; simp [k0, Fin.ext_iff] at h; omega,
        fun hc h ↦ by have := (p.2.1 hb).2 hc; simp [kL, Fin.ext_iff] at h; omega⟩
      else Sum.inr ⟨p.1.1, fun hc h ↦ by
        have := p.2.2 (Bool.eq_false_iff.mpr hb) hc; simp [kL, Fin.ext_iff] at h; omega,
        False.elim⟩,
      Sum.elim (fun x ↦ ⟨(x.1, true), fun _ ↦ ⟨hn0 x.1 (x.2.1 trivial), fun hc ↦
          hnL x.1 (x.2.2 hc)⟩, Bool.noConfusion⟩) (fun x ↦ ⟨(x.1, false), Bool.noConfusion,
        fun _ hc ↦ hnL x.1 (x.2.1 hc)⟩),
      by rintro ⟨⟨_, false | true⟩, _⟩ <;> rfl, by rintro (_ | _) <;> rfl⟩ : _ ≃
        {c : Fin K // (True → c ≠ k0) ∧ (P1 → c ≠ kL)} ⊕
        {c : Fin K // (P2 → c ≠ kL) ∧ (False → c ≠ kL)}), Nat.card_eq_fintype_card,
    Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    natCard_avoid2_univ True P1 fun _ h1 h ↦ by
      have := hK2 (Or.inl h1); simp [k0, kL, Fin.ext_iff] at h; omega,
    natCard_avoid2_univ P2 False (fun _ ↦ False.elim), Nat.card_eq_fintype_card,
    Fintype.card_fin]; simp

private abbrev AdjDiffUset (K : ℕ) (cHalf : Prop) : Set (Fin (K + 1) × Bool) :=
  {u | u ≠ (⟨0, Nat.zero_lt_succ K⟩, true) ∧ (cHalf → u ≠ (Fin.last K, false))}

private abbrev AdjDiffParam (K : ℕ) (cHalf PTi : Prop) : Type :=
  {p : Fin K × Bool //
    (p.2 = true → 0 < p.1.1 ∧ (cHalf ∧ PTi → p.1.1 + 1 < K)) ∧
    (p.2 = false → cHalf → p.1.1 + 1 < K)}

private lemma natCard_adjDiffParam (K : ℕ) (hK1 : 1 ≤ K) (cHalf PTi : Prop)
    [Decidable cHalf] [Decidable PTi] (hK2 : (cHalf ∧ PTi) ∨ cHalf → 2 ≤ K) :
    Nat.card (AdjDiffParam K cHalf PTi) =
      (K - (1 + if cHalf ∧ PTi then 1 else 0)) + (K - if cHalf then 1 else 0) :=
  natCard_adjParam K hK1 (cHalf ∧ PTi) cHalf hK2

private def AdjDiffFiberPred {n K : ℕ} (i j : Fin n) (cHalf : Prop) (P_T : Fin n → Prop)
    (p : AdjDiffParam K cHalf (P_T i)) (s : {s : Fin n // s ≠ i ∧ s ≠ j})
    (u : AdjDiffUset K cHalf) : Prop :=
  (cHalf → P_T s.1 → u.1 ≠ (Fin.last K, true)) ∧
  u.1 ≠ adjForbid1 p.1 ∧
  (s.1 < i → u.1 ≠ adjForbidLT p.1) ∧
  (j < s.1 → u.1 ≠ adjForbidGT p.1)

private def adjDiff_toFun {n K : ℕ} {i j : Fin n} (cHalf : Prop) (P_T : Fin n → Prop)
    (x : {box : {box : Fin n → Fin (K + 1) × Bool // IsAdjDiffBox i j box} //
      (∀ r : Fin n, box.1 r ≠ (⟨0, Nat.zero_lt_succ K⟩, true)) ∧
      (cHalf → ∀ r : Fin n, box.1 r ≠ (Fin.last K, false)) ∧
      (cHalf → ∀ r : Fin n, P_T r → box.1 r ≠ (Fin.last K, true))}) :
    Σ p : AdjDiffParam K cHalf (P_T i),
      (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
        {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u} :=
  let mk (p : AdjDiffParam K cHalf (P_T i))
      (h1 : ∀ s : {s : Fin n // s ≠ i ∧ s ≠ j}, x.1.1 s.1 ≠ adjForbid1 p.1)
      (hL : ∀ s : {s : Fin n // s ≠ i ∧ s ≠ j}, s.1 < i → x.1.1 s.1 ≠ adjForbidLT p.1)
      (hG : ∀ s : {s : Fin n // s ≠ i ∧ s ≠ j}, j < s.1 → x.1.1 s.1 ≠ adjForbidGT p.1) :
      Σ p : AdjDiffParam K cHalf (P_T i),
        (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
          {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u} :=
    ⟨p, fun s ↦ ⟨⟨x.1.1 s.1, x.2.1 s.1, fun hc ↦ x.2.2.1 hc s.1⟩,
      fun hc hPs ↦ x.2.2.2 hc s.1 hPs, h1 s, hL s, hG s⟩⟩
  if hj : (x.1.1 j).2 = true then by
    obtain ⟨hside, hcond⟩ := (isAdjDiffBox_def i j x.1.1).mp x.1.2
    simp only [hj, ↓reduceIte] at hcond; have := (x.1.1 i).1.2
    exact mk ⟨(⟨(x.1.1 j).1.1, by omega⟩, true), ⟨fun _ ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦
        x.2.1 j (Prod.ext (Fin.ext h0) hj), fun ⟨hc, hPi⟩ ↦ lt_of_le_of_ne (by omega)
        fun hk ↦ x.2.2.2 hc i hPi (Prod.ext (Fin.ext (by simp [Fin.val_last, ← hk,
          hcond.1])) (hside.trans hj))⟩, Bool.noConfusion⟩⟩ (fun s ↦ hcond.2.1 s.1)
      (fun s hsi h ↦ not_le_of_gt hsi (hcond.2.2.2 s.1 (h.trans (Prod.ext (Fin.ext
        hcond.1.symm) rfl)))) (fun s hjs h ↦ not_le_of_gt hjs (hcond.2.2.1 s.1 h))
  else by
    obtain ⟨hside, hcond⟩ := (isAdjDiffBox_def i j x.1.1).mp x.1.2
    have hjf := Bool.eq_false_iff.mpr hj
    simp only [hjf, Bool.false_eq_true, ↓reduceIte] at hcond; have := (x.1.1 j).1.2
    exact mk ⟨(⟨(x.1.1 i).1.1, by omega⟩, false), ⟨Bool.noConfusion, fun _ hc ↦
        lt_of_le_of_ne (by omega) fun hk ↦ x.2.2.1 hc j (Prod.ext (Fin.ext (by
          simp [Fin.val_last, ← hk, hcond.1])) hjf)⟩⟩
      (fun s h ↦ hcond.2.1 s.1 (h.trans (Prod.ext (Fin.ext hcond.1.symm) rfl)))
      (fun s hsi h ↦ not_le_of_gt hsi (hcond.2.2.1 s.1 h)) (fun s hjs h ↦
        not_le_of_gt hjs (hcond.2.2.2 s.1 (h.trans (Prod.ext (Fin.ext hcond.1.symm) rfl))))

private def adjDiff_invBox {n K : ℕ} {i j : Fin n} {cHalf : Prop} {P_T : Fin n → Prop}
    (p : AdjDiffParam K cHalf (P_T i))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u})
    (r : Fin n) : Fin (K + 1) × Bool :=
  if hri : r = i then if p.1.2 then (p.1.1.succ, true) else (p.1.1.castSucc, false)
  else if hrj : r = j then if p.1.2 then (p.1.1.castSucc, true) else (p.1.1.succ, false)
  else (g ⟨r, hri, hrj⟩).1.1

private lemma adjDiff_invBox_i {n K : ℕ} {i j : Fin n} {cHalf : Prop} {P_T : Fin n → Prop}
    (p : AdjDiffParam K cHalf (P_T i))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u}) :
    adjDiff_invBox p g i = if p.1.2 then (p.1.1.succ, true) else (p.1.1.castSucc, false) := by
  simp [adjDiff_invBox]

private lemma adjDiff_invBox_j {n K : ℕ} {i j : Fin n} (hij : i < j) {cHalf : Prop}
    {P_T : Fin n → Prop} (p : AdjDiffParam K cHalf (P_T i))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u}) :
    adjDiff_invBox p g j = if p.1.2 then (p.1.1.castSucc, true) else (p.1.1.succ, false) := by
  simp [adjDiff_invBox, hij.ne']

private lemma adjDiff_invBox_ne {n K : ℕ} {i j : Fin n} {cHalf : Prop} {P_T : Fin n → Prop}
    (p : AdjDiffParam K cHalf (P_T i))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u})
    {r : Fin n} (hri : r ≠ i) (hrj : r ≠ j) :
    adjDiff_invBox p g r = (g ⟨r, hri, hrj⟩).1.1 := by
  simp [adjDiff_invBox, hri, hrj]

private lemma adjDiff_invBox_isAdjDiffBox {n K : ℕ} {i j : Fin n} (hij : i < j)
    {cHalf : Prop} {P_T : Fin n → Prop} (p : AdjDiffParam K cHalf (P_T i))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u}) :
    IsAdjDiffBox i j (adjDiff_invBox p g) := by
  have chk1 (r) (hr : adjDiff_invBox p g r = adjForbid1 p.1) : False := by
    rcases eq_or_ne r i with rfl | hri
    · rw [adjDiff_invBox_i] at hr; cases h : p.1.2 <;> simp [adjForbid1, h] at hr
    rcases eq_or_ne r j with rfl | hrj
    · rw [adjDiff_invBox_j hij] at hr; cases h : p.1.2 <;> simp [adjForbid1, h] at hr
    rw [adjDiff_invBox_ne p g hri hrj] at hr; exact (g ⟨r, hri, hrj⟩).2.2.1 hr
  rw [isAdjDiffBox_def]
  cases hp2 : p.1.2 <;> simp only [adjDiff_invBox_i, adjDiff_invBox_j hij, hp2,
      Bool.false_eq_true, ↓reduceIte, Fin.val_succ, Fin.val_castSucc, true_and] <;>
    refine ⟨fun r hr ↦ chk1 r (hr.trans (by simp [adjForbid1, hp2])), ?_, ?_⟩
  all_goals intro r hr; by_contra h; rw [not_le] at h; first
    | (rw [adjDiff_invBox_ne p g h.ne (lt_trans h hij).ne] at hr
       exact (g ⟨r, h.ne, (lt_trans h hij).ne⟩).2.2.2.1 h (hr.trans (by simp [adjForbidLT, hp2])))
    | (rw [adjDiff_invBox_ne p g (lt_trans hij h).ne' h.ne'] at hr
       exact (g ⟨r, (lt_trans hij h).ne', h.ne'⟩).2.2.2.2 h
         (hr.trans (by simp [adjForbidGT, hp2])))

private lemma adjDiff_invBox_avoid_i {n K : ℕ} {i j : Fin n} {cHalf : Prop} {P_T : Fin n → Prop}
    (p : AdjDiffParam K cHalf (P_T i))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u}) :
    adjDiff_invBox p g i ≠ (⟨0, Nat.zero_lt_succ K⟩, true) ∧
      (cHalf → adjDiff_invBox p g i ≠ (Fin.last K, false)) ∧
      (cHalf → P_T i → adjDiff_invBox p g i ≠ (Fin.last K, true)) := by
  rw [adjDiff_invBox_i]
  cases hp2 : p.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨fun h ↦ Bool.noConfusion (congrArg Prod.snd h), fun _ h ↦ ?_,
      fun _ _ h ↦ Bool.noConfusion (congrArg Prod.snd h)⟩
    have hv := congrArg (fun x : Fin (K + 1) × Bool ↦ x.1.1) h
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    have := p.1.1.2; omega
  · refine ⟨fun h ↦ ?_, fun _ h ↦ Bool.noConfusion (congrArg Prod.snd h), fun hc hP h ↦ ?_⟩
    · have hv := congrArg (fun x : Fin (K + 1) × Bool ↦ x.1.1) h
      simp only [Fin.val_succ] at hv; omega
    · have hv := congrArg (fun x : Fin (K + 1) × Bool ↦ x.1.1) h
      simp only [Fin.val_succ, Fin.val_last] at hv
      have := (p.2.1 hp2).2 ⟨hc, hP⟩; omega

private lemma adjDiff_invBox_avoid_j {n K : ℕ} {i j : Fin n} (hij : i < j)
    {cHalf : Prop} {P_T : Fin n → Prop} (p : AdjDiffParam K cHalf (P_T i))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u}) :
    adjDiff_invBox p g j ≠ (⟨0, Nat.zero_lt_succ K⟩, true) ∧
      (cHalf → adjDiff_invBox p g j ≠ (Fin.last K, false)) ∧
      (cHalf → P_T j → adjDiff_invBox p g j ≠ (Fin.last K, true)) := by
  rw [adjDiff_invBox_j hij]
  cases hp2 : p.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨fun h ↦ Bool.noConfusion (congrArg Prod.snd h), fun hc h ↦ ?_,
      fun _ _ h ↦ Bool.noConfusion (congrArg Prod.snd h)⟩
    have hv := congrArg (fun x : Fin (K + 1) × Bool ↦ x.1.1) h
    simp only [Fin.val_succ, Fin.val_last] at hv
    have := p.2.2 hp2 hc; omega
  · refine ⟨fun h ↦ ?_, fun _ h ↦ Bool.noConfusion (congrArg Prod.snd h), fun _ _ h ↦ ?_⟩
    · have hv := congrArg (fun x : Fin (K + 1) × Bool ↦ x.1.1) h
      simp only [Fin.val_castSucc] at hv
      have := (p.2.1 hp2).1; omega
    · have hv := congrArg (fun x : Fin (K + 1) × Bool ↦ x.1.1) h
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      have := p.1.1.2; omega

private lemma adjDiff_invBox_avoid {n K : ℕ} {i j : Fin n} (hij : i < j)
    {cHalf : Prop} {P_T : Fin n → Prop} (p : AdjDiffParam K cHalf (P_T i))
    (g : (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u}) :
    (∀ r : Fin n, adjDiff_invBox p g r ≠ (⟨0, Nat.zero_lt_succ K⟩, true)) ∧
      (cHalf → ∀ r : Fin n, adjDiff_invBox p g r ≠ (Fin.last K, false)) ∧
      (cHalf → ∀ r : Fin n, P_T r → adjDiff_invBox p g r ≠ (Fin.last K, true)) := by
  have hin (r : Fin n) : adjDiff_invBox p g r ≠ (⟨0, Nat.zero_lt_succ K⟩, true) ∧
      (cHalf → adjDiff_invBox p g r ≠ (Fin.last K, false)) ∧
      (cHalf → P_T r → adjDiff_invBox p g r ≠ (Fin.last K, true)) := by
    rcases eq_or_ne r i with rfl | hri
    · exact adjDiff_invBox_avoid_i p g
    rcases eq_or_ne r j with rfl | hrj
    · exact adjDiff_invBox_avoid_j hij p g
    rw [adjDiff_invBox_ne p g hri hrj]
    exact ⟨(g ⟨r, hri, hrj⟩).1.2.1, (g ⟨r, hri, hrj⟩).1.2.2, (g ⟨r, hri, hrj⟩).2.1⟩
  exact ⟨fun r ↦ (hin r).1, fun hc r ↦ (hin r).2.1 hc, fun hc r hP ↦ (hin r).2.2 hc hP⟩

private def adjDiff_invFun {n K : ℕ} {i j : Fin n} (hij : i < j) (cHalf : Prop)
    (P_T : Fin n → Prop)
    (y : Σ p : AdjDiffParam K cHalf (P_T i),
      (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
        {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u}) :
    {box : {box : Fin n → Fin (K + 1) × Bool // IsAdjDiffBox i j box} //
      (∀ r : Fin n, box.1 r ≠ (⟨0, Nat.zero_lt_succ K⟩, true)) ∧
      (cHalf → ∀ r : Fin n, box.1 r ≠ (Fin.last K, false)) ∧
      (cHalf → ∀ r : Fin n, P_T r → box.1 r ≠ (Fin.last K, true))} :=
  ⟨⟨adjDiff_invBox y.1 y.2, adjDiff_invBox_isAdjDiffBox hij y.1 y.2⟩,
    (adjDiff_invBox_avoid hij y.1 y.2).1, (adjDiff_invBox_avoid hij y.1 y.2).2.1,
    (adjDiff_invBox_avoid hij y.1 y.2).2.2⟩

private lemma adjDiff_left_inv {n K : ℕ} {i j : Fin n} (hij : i < j) (cHalf : Prop)
    (P_T : Fin n → Prop)
    (x : {box : {box : Fin n → Fin (K + 1) × Bool // IsAdjDiffBox i j box} //
      (∀ r : Fin n, box.1 r ≠ (⟨0, Nat.zero_lt_succ K⟩, true)) ∧
      (cHalf → ∀ r : Fin n, box.1 r ≠ (Fin.last K, false)) ∧
      (cHalf → ∀ r : Fin n, P_T r → box.1 r ≠ (Fin.last K, true))}) :
    adjDiff_invFun hij cHalf P_T (adjDiff_toFun cHalf P_T x) = x := by
  refine Subtype.ext (Subtype.ext (funext fun r ↦ ?_))
  obtain ⟨hside, hcond⟩ := (isAdjDiffBox_def i j x.1.1).mp x.1.2
  dsimp only [adjDiff_invFun, adjDiff_toFun]
  by_cases hj : (x.1.1 j).2 = true
  · simp only [hj, ↓reduceIte] at hcond
    rw [dite_eq_left hj]; dsimp only
    rcases eq_or_ne r i with rfl | hri
    · rw [adjDiff_invBox_i]; simp [Prod.ext_iff, Fin.ext_iff, hcond.1, hside, hj]
    rcases eq_or_ne r j with rfl | hrj
    · rw [adjDiff_invBox_j hij]; simp [Prod.ext_iff, hj]
    rw [adjDiff_invBox_ne _ _ hri hrj]
  · have hj' := Bool.eq_false_iff.mpr hj
    simp only [hj', Bool.false_eq_true, ↓reduceIte] at hcond
    rw [dite_eq_right hj]; dsimp only
    rcases eq_or_ne r i with rfl | hri
    · rw [adjDiff_invBox_i]; simp [Prod.ext_iff, hside, hj']
    rcases eq_or_ne r j with rfl | hrj
    · rw [adjDiff_invBox_j hij]; simp [Prod.ext_iff, Fin.ext_iff, hcond.1, hj']
    rw [adjDiff_invBox_ne _ _ hri hrj]

private lemma adjDiff_right_inv {n K : ℕ} {i j : Fin n} (hij : i < j) (cHalf : Prop)
    (P_T : Fin n → Prop)
    (y : Σ p : AdjDiffParam K cHalf (P_T i),
      (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
        {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u}) :
    adjDiff_toFun cHalf P_T (adjDiff_invFun hij cHalf P_T y) = y := by
  rcases y with ⟨⟨⟨c, b⟩, hp⟩, g⟩
  dsimp only [adjDiff_toFun, adjDiff_invFun]
  cases b
  · rw [dite_eq_right (by simp [adjDiff_invBox_j hij])]
    refine sigma_pi_subtype_ext (P := AdjDiffFiberPred i j cHalf P_T) ?_ fun s ↦
      Subtype.ext (adjDiff_invBox_ne _ _ s.2.1 s.2.2)
    exact Subtype.ext (Prod.ext (Fin.ext (by simp [adjDiff_invBox_i])) rfl)
  · rw [dite_eq_left (by simp [adjDiff_invBox_j hij])]
    refine sigma_pi_subtype_ext (P := AdjDiffFiberPred i j cHalf P_T) ?_ fun s ↦
      Subtype.ext (adjDiff_invBox_ne _ _ s.2.1 s.2.2)
    exact Subtype.ext (Prod.ext (Fin.ext (by simp [adjDiff_invBox_j hij])) rfl)

private def adjDiffBoxEquivSigma {n K : ℕ} {i j : Fin n} (hij : i < j)
    (cHalf : Prop) (P_T : Fin n → Prop) :
    {box : {box : Fin n → Fin (K + 1) × Bool // IsAdjDiffBox i j box} //
      (∀ r : Fin n, box.1 r ≠ (⟨0, Nat.zero_lt_succ K⟩, true)) ∧
      (cHalf → ∀ r : Fin n, box.1 r ≠ (Fin.last K, false)) ∧
      (cHalf → ∀ r : Fin n, P_T r → box.1 r ≠ (Fin.last K, true))} ≃
      Σ p : AdjDiffParam K cHalf (P_T i),
        (s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
          {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u} where
  toFun := adjDiff_toFun cHalf P_T
  invFun := adjDiff_invFun hij cHalf P_T
  left_inv := adjDiff_left_inv hij cHalf P_T
  right_inv := adjDiff_right_inv hij cHalf P_T

private lemma natCard_adjDiffUset (K : ℕ) (cHalf : Prop) [Decidable cHalf] :
    Nat.card (AdjDiffUset K cHalf) = 2 * (K + 1) - 1 - (if cHalf then 1 else 0) := by
  have hb0F : (⟨0, Nat.zero_lt_succ K⟩, true) ≠ (Fin.last K, false) := by simp
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [AdjDiffUset] :
      AdjDiffUset K cHalf ≃
        {u : Fin (K + 1) × Bool //
          (True → u ≠ (⟨0, Nat.zero_lt_succ K⟩, true)) ∧ (cHalf → u ≠ (Fin.last K, false))}),
    natCard_avoid2_univ True cHalf (fun _ _ ↦ hb0F), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  simp only [ite_true]; omega

private lemma natCard_adjDiffFiberAt {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    {cHalf : Prop} [Decidable cHalf] {P_T : Fin n → Prop} [DecidablePred P_T]
    (hPT_up : ∀ a b : Fin n, P_T a → a ≤ b → P_T b)
    (p : AdjDiffParam K cHalf (P_T i)) (s : {s : Fin n // s ≠ i ∧ s ≠ j}) :
    Nat.card {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u} =
      2 * (K + 1) - 1 - (if cHalf then 1 else 0) -
        ((if cHalf ∧ P_T s.1 then 1 else 0) + 1 + (if s.1 < i ∨ j < s.1 then 1 else 0)) := by
  have hbT0 : (Fin.last K, true) ≠ (⟨0, Nat.zero_lt_succ K⟩, true) := fun h ↦ by
    simp [Fin.ext_iff] at h; omega
  let u3 := if s.1 < i then adjForbidLT p.1 else adjForbidGT p.1
  have hns (hjs : j < s.1) : ¬ s.1 < i := not_lt.mpr (lt_trans hij hjs).le
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ by
      dsimp [AdjDiffFiberPred, u3]
      refine and_congr (by simp) (and_congr (by simp) ?_)
      by_cases hsi : s.1 < i; · simp [hsi, not_lt.mpr (lt_trans hsi hij).le]
      by_cases hjs : j < s.1 <;> simp [hsi, hjs] :
      {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u} ≃
        {u : AdjDiffUset K cHalf //
          (cHalf ∧ P_T s.1 → u.1 ≠ (Fin.last K, true)) ∧ (True → u.1 ≠ adjForbid1 p.1) ∧
          (s.1 < i ∨ j < s.1 → u.1 ≠ u3)}),
    natCard_avoid3_coe (AdjDiffUset K cHalf) _ _ _
      (fun _ ↦ ⟨hbT0, fun _ ↦ by simp⟩)
      (fun _ ↦ by
        cases hp2 : p.1.2 <;> simp [AdjDiffUset, adjForbid1, hp2, Fin.ext_iff]
        have := p.1.1.2; omega) ?_ ?_ ?_ ?_, natCard_adjDiffUset K cHalf, ite_true]
  · rintro (hsi | hjs)
    · cases hp2 : p.1.2 <;> refine ⟨fun h ↦ ?_, fun _ h ↦ ?_⟩ <;>
        simp [u3, hsi, adjForbidLT, hp2, Fin.ext_iff] at h; have := p.1.1.2; omega
    · cases hp2 : p.1.2 <;> refine ⟨fun h ↦ ?_, fun hc h ↦ ?_⟩ <;>
        simp [u3, hns hjs, adjForbidGT, hp2, Fin.ext_iff] at h <;>
        first | (have := p.2.2 hp2 hc; omega) | (have := (p.2.1 hp2).1; omega)
  · rintro ⟨hc, _⟩ _ h; cases hp2 : p.1.2 <;> simp [adjForbid1, hp2, Fin.ext_iff] at h
    have := p.2.2 hp2 hc; omega
  · rintro ⟨hc, hPs⟩ (hsi | hjs) h
    · cases hp2 : p.1.2 <;> simp [u3, hsi, adjForbidLT, hp2, Fin.ext_iff] at h
      have := (p.2.1 hp2).2 ⟨hc, hPT_up s.1 i hPs hsi.le⟩; omega
    · cases hp2 : p.1.2 <;> simp [u3, hns hjs, adjForbidGT, hp2, Fin.ext_iff] at h
      have := p.1.1.2; omega
  · rintro _ _ h; have hv := congrArg Prod.snd h; dsimp [u3] at hv
    cases hp2 : p.1.2 <;> split_ifs at hv <;>
      simp [adjForbid1, adjForbidLT, adjForbidGT, hp2] at hv

private lemma natCard_adjDiffFiber {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    {cHalf : Prop} [Decidable cHalf] {P_T : Fin n → Prop} [DecidablePred P_T]
    (hPT_up : ∀ a b : Fin n, P_T a → a ≤ b → P_T b)
    (p : AdjDiffParam K cHalf (P_T i)) :
    Nat.card ((s : {s : Fin n // s ≠ i ∧ s ≠ j}) →
      {u : AdjDiffUset K cHalf // AdjDiffFiberPred i j cHalf P_T p s u}) =
      ∏ s : {s : Fin n // s ≠ i ∧ s ≠ j},
        (2 * (K + 1) - 1 - (if cHalf then 1 else 0) -
          ((if cHalf ∧ P_T s.1 then 1 else 0) + 1 + (if s.1 < i ∨ j < s.1 then 1 else 0))) := by
  rw [Nat.card_pi]
  exact prod_congr rfl fun s _ ↦ natCard_adjDiffFiberAt hij hK1 hPT_up p s

private lemma natCard_adjDiffBox_avoid {n K : ℕ} {i j : Fin n} (hij : i < j) (hK1 : 1 ≤ K)
    (cHalf : Prop) [Decidable cHalf] (hcK2 : cHalf → 2 ≤ K)
    (P_T : Fin n → Prop) [DecidablePred P_T] (hPT_up : ∀ a b : Fin n, P_T a → a ≤ b → P_T b) :
    Nat.card {box : {box : Fin n → Fin (K + 1) × Bool // IsAdjDiffBox i j box} //
        (∀ r : Fin n, box.1 r ≠ (⟨0, by omega⟩, true)) ∧
        (cHalf → ∀ r : Fin n, box.1 r ≠ (Fin.last K, false)) ∧
        (cHalf → ∀ r : Fin n, P_T r → box.1 r ≠ (Fin.last K, true))} =
      ((K - (1 + if cHalf ∧ P_T i then 1 else 0)) + (K - if cHalf then 1 else 0)) *
        ∏ s : {s : Fin n // s ≠ i ∧ s ≠ j},
          (2 * (K + 1) - 1 - (if cHalf then 1 else 0) -
            ((if cHalf ∧ P_T s.1 then 1 else 0) + 1 + (if s.1 < i ∨ j < s.1 then 1 else 0))) := by
  rw [Nat.card_congr (adjDiffBoxEquivSigma hij cHalf P_T),
    natCard_sigma_const (natCard_adjDiffFiber hij hK1 hPT_up),
    natCard_adjDiffParam K hK1 cHalf (P_T i) fun h ↦ h.elim (fun x ↦ hcK2 x.1) hcK2]

private def DiffOneColCond (n q : ℕ) (i j : Fin n) (cHalf : Prop) (P_T : Fin n → Prop)
    (f : {f : Fin n → Fin ((q - 1) / 2) × Bool // IsAdjDiffColConfig ((q - 1) / 2) i j f}) :
    Prop :=
  (∀ r : Fin n, ¬ ((f.1 r).1.1 = 0 ∧ (f.1 r).2 = true)) ∧
  (cHalf → ∀ r : Fin n, ¬ ((f.1 r).1.1 = (q - 1) / 2 - 1 ∧ (f.1 r).2 = false)) ∧
  (cHalf → ∀ r : Fin n, P_T r → ¬ ((f.1 r).1.1 = (q - 1) / 2 - 1 ∧ (f.1 r).2 = true))

private noncomputable def diffOneCore_toFun {n q : ℕ} {i j : Fin n} (hij : i < j)
    (hq : 2 * n + 1 ≤ q) {cHalf : Prop} (hcHalf : cHalf → Even q ∧ 2 * n + 3 ≤ q)
    {P_T : Fin n → Prop} (y : DiffOneCoreSet n q i j cHalf P_T) :
    {f : {f : Fin n → Fin ((q - 1) / 2) × Bool // IsAdjDiffColConfig ((q - 1) / 2) i j f} //
      DiffOneColCond n q i j cHalf P_T f} :=
  ⟨⟨fun r ↦ (circleEquiv q (by omega)).symm ⟨y.1 r, (y.2.2.1 r).2.2⟩, by
      have hn2 : 2 ≤ n := by have := hij; have := j.2; omega
      have hq0 : 0 < q := by omega
      have hfval (r : Fin n) :
          circleVal q ((circleEquiv q hq0).symm ⟨y.1 r, (y.2.2.1 r).2.2⟩) = y.1 r :=
        circleVal_symm hq0 _
      have hcolne (a b : Fin n) (hab : a ≠ b) :
          ((circleEquiv q hq0).symm ⟨y.1 a, (y.2.2.1 a).2.2⟩).1 ≠
          ((circleEquiv q hq0).symm ⟨y.1 b, (y.2.2.1 b).2.2⟩).1 := by
        rw [← circleVal_ne_and_add_ne_zero_iff hq0, hfval, hfval]
        exact (pair_ne_and_sum_ne y.2.2.2.1 hab).1
      refine (isAdjDiffColConfig_def ((q - 1) / 2) i j _).mpr ⟨hcolne,
        (circleVal_sub_eq_one_iff_of_col_ne (by omega) (hcolne i j hij.ne)).mp
          (by rw [hfval, hfval]; exact y.2.1),
        fun a b ha hb heq ↦ ?_, fun a b hab hne ha hb heq ↦ ?_,
        fun a b hab hne ha hb heq ↦ ?_⟩
      · have hab : a ≠ b := fun h ↦ by subst h; cases ha.symm.trans hb
        have h1 := (circleVal_add_eq_one_iff_of_col_ne (by omega)
          (hcolne a b hab)).mpr (Or.inl ⟨ha, hb, heq⟩)
        rw [hfval, hfval] at h1
        exact (pair_ne_and_sum_ne y.2.2.2.1 hab).2 h1
      all_goals
        have h1 := (circleVal_sub_eq_one_iff_of_col_ne (by omega) (hcolne a b hab.ne)).mpr
          (by first | exact Or.inl ⟨ha, hb, heq⟩ | exact Or.inr ⟨ha, hb, heq⟩)
        rw [hfval, hfval] at h1
        exact (y.2.2.2.1 a b hab).2.1 (not_and_or.mp fun h ↦ hne (Prod.ext h.1 h.2)) h1⟩, by
    have hn2 : 2 ≤ n := by have := hij; have := j.2; omega
    have hq0 : 0 < q := by omega
    have hfval (r : Fin n) :
        circleVal q ((circleEquiv q hq0).symm ⟨y.1 r, (y.2.2.1 r).2.2⟩) = y.1 r :=
      circleVal_symm hq0 _
    have hhm (hc : cHalf) (r : Fin n) :=
      (circleVal_halfMod_conds (hcHalf hc).1 (by omega)
          (p := (circleEquiv q hq0).symm ⟨y.1 r, (y.2.2.1 r).2.2⟩) (P := P_T r)).mp
        ⟨by rw [hfval]; exact (y.2.2.2.2 hc r).1,
         fun h ↦ by rw [hfval]; exact (y.2.2.2.2 hc r).2 h⟩
    exact ⟨fun r h1 ↦ (y.2.2.1 r).2.1 (hfval r ▸ (circleVal_eq_one_iff (by omega)).mpr h1),
      fun hc r ↦ (hhm hc r).1, fun hc r ↦ (hhm hc r).2⟩⟩

private def diffOneCore_invFun {n q : ℕ} {i j : Fin n} (hij : i < j) (hq : 2 * n + 1 ≤ q)
    {cHalf : Prop} (hcHalf : cHalf → Even q ∧ 2 * n + 3 ≤ q) {P_T : Fin n → Prop}
    (f : {f : {f : Fin n → Fin ((q - 1) / 2) × Bool // IsAdjDiffColConfig ((q - 1) / 2) i j f} //
      DiffOneColCond n q i j cHalf P_T f}) :
    DiffOneCoreSet n q i j cHalf P_T :=
  ⟨fun r ↦ circleVal q (f.1.1 r), by
    have hn2 : 2 ≤ n := by have := hij; have := j.2; omega
    have hq0 : 0 < q := by omega
    obtain ⟨h1, hpair, h2, h3, h4⟩ := (isAdjDiffColConfig_def ((q - 1) / 2) i j f.1.1).mp f.1.2
    refine ⟨(circleVal_sub_eq_one_iff_of_col_ne (by omega) (h1 i j hij.ne)).mpr hpair,
      fun r ↦ (circleVal_typeB_conds (by omega) _).mpr (f.2.1 r), fun a b hab ↦ ?_,
      fun hc r ↦ (circleVal_halfMod_conds (hcHalf hc).1 (by omega)).mpr
        ⟨f.2.2.1 hc r, f.2.2.2 hc r⟩⟩
    obtain ⟨hne, hadd0⟩ := (circleVal_ne_and_add_ne_zero_iff hq0).mpr (h1 a b hab.ne)
    refine ⟨sub_ne_zero.mpr hne, fun hneij hsub1 ↦ ?_, hadd0, fun hadd1 ↦ ?_⟩
    · rcases (circleVal_sub_eq_one_iff_of_col_ne (by omega) (h1 a b hab.ne)).mp hsub1 with
        ⟨ha, hb, e⟩ | ⟨ha, hb, e⟩ <;> [exact h3 a b hab (fun h ↦ by cases h; simp at hneij)
          ha hb e; exact h4 a b hab (fun h ↦ by cases h; simp at hneij) ha hb e]
    · rcases (circleVal_add_eq_one_iff_of_col_ne (by omega) (h1 a b hab.ne)).mp hadd1 with
        ⟨ha, hb, e⟩ | ⟨hb, ha, e⟩ <;> [exact h2 a b ha hb e; exact h2 b a hb ha e]⟩

private noncomputable def diffOneCore_equiv {n q : ℕ} {i j : Fin n} (hij : i < j)
    (hq : 2 * n + 1 ≤ q) {cHalf : Prop} (hcHalf : cHalf → Even q ∧ 2 * n + 3 ≤ q)
    (P_T : Fin n → Prop) :
    DiffOneCoreSet n q i j cHalf P_T ≃
      {f : {f : Fin n → Fin ((q - 1) / 2) × Bool // IsAdjDiffColConfig ((q - 1) / 2) i j f} //
        DiffOneColCond n q i j cHalf P_T f} where
  toFun := diffOneCore_toFun hij hq hcHalf
  invFun := diffOneCore_invFun hij hq hcHalf
  left_inv := fun ⟨_, _, hy1, _, _⟩ ↦
    Subtype.ext (funext fun r ↦ circleVal_symm (by omega) (hy1 r).2.2)
  right_inv := fun f ↦ Subtype.ext <| Subtype.ext <| funext fun r ↦
    circleEquiv_symm_val (by omega) (f.1.1 r) _

private lemma natCard_diffHyp_one_core {n q : ℕ} {i j : Fin n} (hij : i < j)
    (hq : 2 * n + 1 ≤ q) (cHalf : Prop) [Decidable cHalf]
    (hcHalf : cHalf → Even q ∧ 2 * n + 3 ≤ q)
    (P_T : Fin n → Prop) [DecidablePred P_T] (hPT_up : ∀ a b : Fin n, P_T a → a ≤ b → P_T b) :
    Nat.card (DiffOneCoreSet n q i j cHalf P_T) =
      if Odd q then (q - 2 * n) ^ (n + i.1 - j.1) * (q - 2 * n + 1) ^ (j.1 - i.1 - 1)
      else (q - 2 * n - 1 - (if cHalf then 1 else 0) - (if cHalf ∧ P_T i then 1 else 0)) *
        ∏ s : {s : Fin n // s ≠ i ∧ s ≠ j}, (q - 2 * n - (if cHalf then 1 else 0) -
          (if cHalf ∧ P_T s.1 then 1 else 0) - (if s.1 < i ∨ j < s.1 then 1 else 0)) := by
  classical
  have hn2 : 2 ≤ n := by have := hij; have := j.2; omega
  let M := (q - 1) / 2; have hnM : n ≤ M := by omega
  let K := M - n + 1; have hK1 : 1 ≤ K := by omega
  have hcK2 : cHalf → 2 ≤ K := fun hc ↦ by obtain ⟨⟨t, rfl⟩, _⟩ := hcHalf hc; dsimp [K, M]; omega
  rw [Nat.card_congr ((diffOneCore_equiv hij hq hcHalf P_T).trans
      ((adjDiffBoxEquiv i j hij hnM).subtypeEquiv fun f ↦ by
        have hs := fun r ↦ (adjDiffBoxEquiv_side i j hij hnM f r).symm
        have hl := adjDiffBoxEquiv_col_eq_last_iff i j hij hnM f
        have hF := no_last_false_iff_of_boundary hs hl
        change DiffOneColCond n q i j cHalf P_T f ↔ _
        dsimp only [DiffOneColCond]
        exact and_congr (no_zero_true_iff_of_boundary (by omega) hs
            (adjDiffBoxEquiv_col_eq_zero_iff i j hij hnM f))
          ⟨fun ⟨a, b⟩ ↦ ⟨fun hc ↦ hF.mp (a hc),
              fun hc ↦ (no_last_upper_iff_of_boundary hs hl (hF.mp (a hc)) P_T hPT_up).mp (b hc)⟩,
            fun ⟨a, b⟩ ↦ ⟨fun hc ↦ hF.mpr (a hc),
              fun hc ↦ (no_last_upper_iff_of_boundary hs hl (a hc) P_T hPT_up).mpr (b hc)⟩⟩ :
      _ ≃ {box : {box : Fin n → Fin (K + 1) × Bool // IsAdjDiffBox i j box} //
        (∀ r, box.1 r ≠ (⟨0, by omega⟩, true)) ∧ (cHalf → ∀ r, box.1 r ≠ (Fin.last K, false)) ∧
        (cHalf → ∀ r, P_T r → box.1 r ≠ (Fin.last K, true))})),
    natCard_adjDiffBox_avoid hij hK1 cHalf hcK2 P_T hPT_up]
  by_cases ho : Odd q
  · have hnc : ¬ cHalf := fun hc ↦ Nat.not_even_iff_odd.mpr ho (hcHalf hc).1
    have hKeq : 2 * K = q - 2 * n + 1 := by rcases ho with ⟨t, rfl⟩; dsimp [K, M]; omega
    simp only [ho, ↓reduceIte, hnc, false_and]
    rw [show (K - (1 + 0)) + (K - 0) = q - 2 * n by simp; omega,
      shiPair_prod_three_regions hij (q - 2 * n) (q - 2 * n + 1) (q - 2 * n) _
        (fun _ hsi ↦ by simp [hsi]; omega)
        (fun _ his hsj ↦ by simp [not_lt.mpr his.le, not_lt.mpr hsj.le]; omega)
        (fun _ hjs ↦ by simp [hjs]; omega),
      ← show 1 + i.1 + (n - (j.1 + 1)) = n + i.1 - j.1 by have := hij; have := j.2; omega,
      pow_add, pow_add, pow_one]; ring
  · have he : Even q := Nat.not_odd_iff_even.mp ho
    have hKeq : 2 * K = q - 2 * n := by rcases he with ⟨t, rfl⟩; dsimp [K, M]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ho,
      show (K - (1 + if cHalf ∧ P_T i then 1 else 0)) + (K - if cHalf then 1 else 0) =
          q - 2 * n - 1 - (if cHalf then 1 else 0) - (if cHalf ∧ P_T i then 1 else 0) by
        rw [← hKeq]; by_cases hc : cHalf <;> [have := hcK2 hc; skip] <;>
          by_cases hPi : P_T i <;> simp [hc, hPi] <;> omega]
    congr 1; refine prod_congr rfl fun s _ ↦ ?_; omega

private def liftCol {M : ℕ} (p : Fin (M - 1) × Bool) : Fin M × Bool :=
  (⟨p.1.1, by have := p.1.2; omega⟩, p.2)

private lemma isValidColConfig_liftCol {α : Type*} [LinearOrder α] {M : ℕ}
    (f : α → Fin (M - 1) × Bool) :
    IsValidColConfig (M - 1) f ↔ IsValidColConfig M (liftCol ∘ f) := by
  simp only [isValidColConfig_def, Function.comp_apply, liftCol]
  constructor <;> rintro ⟨h1, h⟩ <;>
    exact ⟨fun a b hab e ↦ h1 a b hab (by simpa [Fin.ext_iff] using e), h⟩

private lemma circleVal_last_true_eq_halfMod_sub_one {q : ℕ} (he : Even q) (hq : 4 ≤ q) :
    circleVal q (⟨(q - 1) / 2 - 1, by omega⟩, true) = halfMod q - 1 := by
  rcases he with ⟨t, rfl⟩
  exact eq_sub_of_add_eq' (eq_add_of_sub_eq (by
    rw [halfMod_def]
    exact (halfMod_sub_circleVal_eq_one_iff ⟨t, rfl⟩ hq).mpr
      ⟨by dsimp only; exact Nat.sub_add_cancel (Nat.div_pos (by omega) (by omega)), rfl⟩)).symm

private abbrev DiffHypOneHalfModICols (m q : ℕ) (i j : Fin m) :=
  {f : {f : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool //
    IsValidColConfig ((q - 1) / 2 - 1) f} //
    (∀ r : {r : Fin m // r ≠ i ∧ r ≠ j}, ¬ ((f.1 r).1.1 = 0 ∧ (f.1 r).2 = true)) ∧
    (∀ r : {r : Fin m // r ≠ i ∧ r ≠ j},
      ¬ ((f.1 r).1.1 = (q - 1) / 2 - 2 ∧ (f.1 r).2 = false)) ∧
    (∀ r : {r : Fin m // r ≠ i ∧ r ≠ j}, j < r.1 →
      ¬ ((f.1 r).1.1 = (q - 1) / 2 - 2 ∧ (f.1 r).2 = true))}

private noncomputable def diffHypOneHalfModI_toFun {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q)
    (x : {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ∧ x i = halfMod q}) :
    DiffHypOneHalfModICols m q i j :=
  have hm2 : 2 ≤ m := by have := hij; have := j.2; omega
  have hq0 : 0 < q := by omega
  have hq6 : 6 ≤ q := by rcases he with ⟨t, rfl⟩; omega
  let pJ : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, true)
  have hx := (mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff hij x.1).mp x.2.1
  have hxi : x.1 i = halfMod q := x.2.2
  have hxj : x.1 j = circleVal q pJ := by
    rw [circleVal_last_true_eq_halfMod_sub_one he (by omega)]
    exact ((congrArg (· - 1) hxi.symm).trans
      (show x.1 i - 1 = x.1 j by rw [← hx.1]; ring)).symm
  have h2 (r : {r : Fin m // r ≠ i ∧ r ≠ j}) : 2 * x.1 r.1 ≠ 0 := fun h2r ↦
    ((two_mul_eq_zero_iff_even he (by omega)).mp h2r).elim (hx.2.1 r.1).1 fun hh ↦
      (pair_ne_and_sum_ne hx.2.2 r.2.1).1.1
        (hh.trans ((halfMod_def (q := q)).symm.trans hxi.symm))
  let p (r : {r : Fin m // r ≠ i ∧ r ≠ j}) : Fin ((q - 1) / 2) × Bool :=
    (circleEquiv q hq0).symm ⟨x.1 r.1, h2 r⟩
  have hplt (r : {r : Fin m // r ≠ i ∧ r ≠ j}) : (p r).1.1 < (q - 1) / 2 - 1 :=
    lt_of_le_of_ne (Nat.le_sub_one_of_lt (p r).1.2) fun h ↦
      (circleVal_ne_and_add_ne_zero_iff hq0 (p₁ := p r) (p₂ := pJ)).mp
        (by rw [circleVal_symm hq0 _, ← hxj]; exact (pair_ne_and_sum_ne hx.2.2 r.2.2).1)
        (Fin.ext h)
  let f (r : {r : Fin m // r ≠ i ∧ r ≠ j}) : Fin ((q - 1) / 2 - 1) × Bool :=
    (⟨(p r).1.1, hplt r⟩, (p r).2)
  have hfv (r : {r : Fin m // r ≠ i ∧ r ≠ j}) : circleVal q (liftCol (f r)) = x.1 r.1 :=
    circleVal_symm hq0 (h2 r)
  ⟨⟨f, (isValidColConfig_liftCol f).mpr ((isValidColConfig_iff_circleVal (by omega) _).mpr
      ⟨fun a b hab ↦ by
          simp only [Function.comp_apply, hfv]
          exact and_assoc.mp (pair_ne_and_sum_ne hx.2.2 fun h ↦ hab (Subtype.ext h)),
        fun a b hab ↦ by simpa [hfv] using (hx.2.2 a.1 b.1 hab).2.1 (Or.inl a.2.1)⟩)⟩,
    fun r h1 ↦ (hx.2.1 r.1).2 (hfv r ▸ (circleVal_eq_one_iff (by omega)).mpr h1),
    fun r hF ↦ (pair_ne_and_sum_ne hx.2.2 r.2.2).2 (by
      rw [← hfv r, hxj]
      exact (circleVal_last_true_pair (by omega) (liftCol (f r)) (hplt r)).2.2.2.mpr hF),
    fun r hjr hT ↦ (hx.2.2 j r.1 hjr).2.1 (Or.inl hij.ne') (by
      rw [← hfv r, hxj]
      exact (circleVal_last_true_pair (by omega) (liftCol (f r)) (hplt r)).2.2.1.mpr hT)⟩

private noncomputable def diffHypOneHalfModI_invMap {m q : ℕ} (i j : Fin m)
    (f : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool) (r : Fin m) : ZMod q :=
  if hri : r = i then halfMod q
  else if hrj : r = j then halfMod q - 1
  else circleVal q (liftCol (f ⟨r, hri, hrj⟩))

private lemma diffHypOneHalfModI_invMap_i {m q : ℕ} (i j : Fin m)
    (f : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool) :
    diffHypOneHalfModI_invMap i j f i = halfMod q := by
  simp [diffHypOneHalfModI_invMap]

private lemma diffHypOneHalfModI_invMap_j {m q : ℕ} {i j : Fin m} (hij : i < j)
    (f : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool) :
    diffHypOneHalfModI_invMap i j f j = halfMod q - 1 := by
  simp [diffHypOneHalfModI_invMap, hij.ne']

private lemma diffHypOneHalfModI_invMap_ne {m q : ℕ} {i j : Fin m}
    (f : {r : Fin m // r ≠ i ∧ r ≠ j} → Fin ((q - 1) / 2 - 1) × Bool)
    {r : Fin m} (hri : r ≠ i) (hrj : r ≠ j) :
    diffHypOneHalfModI_invMap i j f r = circleVal q (liftCol (f ⟨r, hri, hrj⟩)) := by
  simp [diffHypOneHalfModI_invMap, hri, hrj]

private lemma diffHypOneHalfModI_inv_coord {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q) (f : DiffHypOneHalfModICols m q i j) (s : Fin m) :
    diffHypOneHalfModI_invMap i j f.1.1 s ≠ 0 ∧ diffHypOneHalfModI_invMap i j f.1.1 s ≠ 1 := by
  have hm2 : 2 ≤ m := by have := hij; have := j.2; omega
  have hq0 : 0 < q := by omega
  have hq6 : 6 ≤ q := by rcases he with ⟨t, rfl⟩; omega
  rcases eq_or_ne s i with rfl | hsi
  · rw [diffHypOneHalfModI_invMap_i]
    exact ⟨halfMod_ne_zero he (by omega), halfMod_ne_one he (by omega)⟩
  rcases eq_or_ne s j with rfl | hsj
  · rw [diffHypOneHalfModI_invMap_j hij, ← circleVal_last_true_eq_halfMod_sub_one he (by omega)]
    exact ⟨fun h0 ↦ two_mul_circleVal_ne_zero hq0 _ (by rw [h0, mul_zero]), fun h1 ↦ by
      have h1' := (circleVal_eq_one_iff (by omega)
        (p := (⟨(q - 1) / 2 - 1, by omega⟩, true))).mp h1
      dsimp only at h1'; omega⟩
  rw [diffHypOneHalfModI_invMap_ne _ hsi hsj]
  have hB := (circleVal_typeB_conds (q := q) (by omega)
    (liftCol (f.1.1 ⟨s, hsi, hsj⟩))).mpr (f.2.1 ⟨s, hsi, hsj⟩)
  exact ⟨hB.1, hB.2.1⟩

private lemma diffHypOneHalfModI_inv_pair {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q) (f : DiffHypOneHalfModICols m q i j)
    {a b : Fin m} (hab : a < b) :
    let x := diffHypOneHalfModI_invMap i j f.1.1
    x a - x b ≠ 0 ∧ ((a ≠ i ∨ b ≠ j) → x a - x b ≠ 1) ∧ x a + x b ≠ 0 ∧ x a + x b ≠ 1 := by
  have hm2 : 2 ≤ m := by have := hij; have := j.2; omega
  have hq0 : 0 < q := by omega
  have hq6 : 6 ≤ q := by rcases he with ⟨t, rfl⟩; omega
  let pJ : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, true)
  have hpJ : halfMod q - 1 = circleVal q pJ :=
    (circleVal_last_true_eq_halfMod_sub_one he (by omega)).symm
  have hv := (isValidColConfig_iff_circleVal (by omega) _).mp
    ((isValidColConfig_liftCol f.1.1).mp f.1.2)
  let hm (r : {r : Fin m // r ≠ i ∧ r ≠ j}) :=
    halfMod_circleVal_ne_one_of_lt he (by omega) (liftCol (f.1.1 r)) (f.1.1 r).1.2
  let cp (r : {r : Fin m // r ≠ i ∧ r ≠ j}) :=
    circleVal_last_true_pair (by omega) (liftCol (f.1.1 r)) (f.1.1 r).1.2
  dsimp only
  by_cases hai : a = i
  · subst a
    by_cases hbj : b = j
    · subst b
      rw [diffHypOneHalfModI_invMap_i, diffHypOneHalfModI_invMap_j hij]
      have hsum : halfMod q + (halfMod q - 1) = -1 := by
        rw [← add_sub_assoc, halfMod_add_self he (by omega), zero_sub]
      refine ⟨by rw [sub_sub_cancel]; exact zmod_one_ne_zero_of_two_le (by omega),
        fun h ↦ (h.elim (· rfl) (· rfl)).elim, fun h0 ↦ zmod_one_ne_zero_of_two_le
          (by omega) (neg_eq_zero.mp (hsum ▸ h0)),
        fun h1 ↦ absurd (congrArg ZMod.val (show ((2 : ℕ) : ZMod q) = 0 from by
          rw [show ((2 : ℕ) : ZMod q) = 1 - (-1) by push_cast; ring, ← hsum, h1, sub_self]))
          (by have : NeZero q := ⟨hq0.ne'⟩
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero]; omega)⟩
    · let r : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨b, hab.ne', hbj⟩
      rw [diffHypOneHalfModI_invMap_i, diffHypOneHalfModI_invMap_ne _ hab.ne' hbj]
      exact ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) _), fun _ ↦ (hm r).1,
        halfMod_add_circleVal_ne_zero he (by omega) _, (hm r).2.2⟩
  by_cases hbi : b = i
  · subst b
    let r : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨a, hai, (lt_trans hab hij).ne⟩
    rw [diffHypOneHalfModI_invMap_i, diffHypOneHalfModI_invMap_ne _ hai (lt_trans hab hij).ne]
    exact ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) _).symm, fun _ ↦ (hm r).2.1,
      by rw [add_comm]; exact halfMod_add_circleVal_ne_zero he (by omega) _,
      by rw [add_comm]; exact (hm r).2.2⟩
  by_cases haj : a = j
  · subst a
    let r : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨b, hbi, hab.ne'⟩
    rw [diffHypOneHalfModI_invMap_j hij, hpJ, diffHypOneHalfModI_invMap_ne _ hbi hab.ne']
    exact ⟨sub_ne_zero.mpr (cp r).1.1.symm, fun _ h1 ↦ f.2.2.2 r hab ((cp r).2.2.1.mp h1),
      by rw [add_comm]; exact (cp r).1.2,
      fun h1 ↦ f.2.2.1 r ((cp r).2.2.2.mp (by rwa [add_comm]))⟩
  by_cases hbj : b = j
  · subst b
    let r : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨a, hai, haj⟩
    rw [diffHypOneHalfModI_invMap_j hij, hpJ, diffHypOneHalfModI_invMap_ne _ hai haj]
    exact ⟨sub_ne_zero.mpr (cp r).1.1, fun _ ↦ (cp r).2.1, (cp r).1.2,
      fun h1 ↦ f.2.2.1 r ((cp r).2.2.2.mp h1)⟩
  let r₁ : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨a, hai, haj⟩
  let r₂ : {r : Fin m // r ≠ i ∧ r ≠ j} := ⟨b, hbi, hbj⟩
  rw [diffHypOneHalfModI_invMap_ne _ hai haj, diffHypOneHalfModI_invMap_ne _ hbi hbj]
  have hp := hv.1 r₁ r₂ (fun h ↦ hab.ne (congrArg Subtype.val h))
  exact ⟨sub_ne_zero.mpr hp.1, fun _ ↦ hv.2 r₁ r₂ hab, hp.2.1, hp.2.2⟩

private noncomputable def diffHypOneHalfModI_invFun {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q) (f : DiffHypOneHalfModICols m q i j) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ∧ x i = halfMod q} :=
  ⟨diffHypOneHalfModI_invMap i j f.1.1,
    (mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff hij _).mpr
      ⟨by rw [diffHypOneHalfModI_invMap_i, diffHypOneHalfModI_invMap_j hij]; ring,
        diffHypOneHalfModI_inv_coord hij hq he f,
        fun _ _ hab ↦ diffHypOneHalfModI_inv_pair hij hq he f hab⟩,
    diffHypOneHalfModI_invMap_i i j f.1.1⟩

private lemma diffHypOneHalfModI_left_inv {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q)
    (x : {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ∧ x i = halfMod q}) :
    diffHypOneHalfModI_invFun hij hq he (diffHypOneHalfModI_toFun hij hq he x) = x := by
  have hq0 : 0 < q := by omega
  refine Subtype.ext (funext fun s ↦ ?_)
  dsimp only [diffHypOneHalfModI_invFun, diffHypOneHalfModI_toFun]
  by_cases hsi : s = i
  · subst s; rw [diffHypOneHalfModI_invMap_i, x.2.2]
  by_cases hsj : s = j
  · subst s
    have hxi : x.1 i = halfMod q := x.2.2
    have hxij : x.1 i - x.1 j = 1 :=
      ((mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff hij x.1).mp x.2.1).1
    rw [diffHypOneHalfModI_invMap_j hij]
    exact (congrArg (· - 1) hxi.symm).trans (by rw [← hxij]; ring)
  rw [diffHypOneHalfModI_invMap_ne _ hsi hsj]
  exact circleVal_symm hq0 _

private lemma diffHypOneHalfModI_right_inv {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q) (f : DiffHypOneHalfModICols m q i j) :
    diffHypOneHalfModI_toFun hij hq he (diffHypOneHalfModI_invFun hij hq he f) = f := by
  have hq0 : 0 < q := by omega
  refine Subtype.ext (Subtype.ext (funext fun r ↦ ?_))
  have hp0 : 2 * diffHypOneHalfModI_invMap i j f.1.1 r.1 ≠ 0 := by
    rw [diffHypOneHalfModI_invMap_ne _ r.2.1 r.2.2]; exact two_mul_circleVal_ne_zero hq0 _
  have h_eq : (circleEquiv q hq0).symm
      ⟨diffHypOneHalfModI_invMap i j f.1.1 r.1, hp0⟩ = liftCol (f.1.1 r) :=
    (congrArg (circleEquiv q hq0).symm
      (Subtype.ext (diffHypOneHalfModI_invMap_ne _ r.2.1 r.2.2))).trans
      (circleEquiv_symm_val hq0 (liftCol (f.1.1 r)) (two_mul_circleVal_ne_zero hq0 _))
  dsimp only [diffHypOneHalfModI_toFun, diffHypOneHalfModI_invFun]
  exact Prod.ext (Fin.ext (congrArg (·.1.1) h_eq))
    (congrArg (Prod.snd (α := Fin ((q - 1) / 2))) h_eq)

private noncomputable def diffHypOneHalfModI_equiv {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ∧ x i = halfMod q} ≃
      DiffHypOneHalfModICols m q i j where
  toFun := diffHypOneHalfModI_toFun hij hq he
  invFun := diffHypOneHalfModI_invFun hij hq he
  left_inv := diffHypOneHalfModI_left_inv hij hq he
  right_inv := diffHypOneHalfModI_right_inv hij hq he

private lemma card_shiTypeB_diffHyp_one_at_halfMod_eq_i {m q : ℕ} {i j : Fin m} (hij : i < j)
    (hq : 2 * m + 1 ≤ q) (he : Even q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ∧ x i = halfMod q} =
      (q - 2 * m) ^ (j.1 - 1) * (q - 2 * m - 1) ^ (m - 1 - j.1) := by
  classical
  have hm2 : 2 ≤ m := by have := hij; have := j.2; omega
  have hq6 : 6 ≤ q := by rcases he with ⟨t, rfl⟩; omega
  let M := (q - 1) / 2; have hmM : m ≤ M := by rcases he with ⟨t, rfl⟩; dsimp [M]; omega
  let β := {r : Fin m // r ≠ i ∧ r ≠ j}
  have hcardβ : Fintype.card β = m - 2 := by rw [card_subtype_ne_two hij.ne, Fintype.card_fin]
  have hL : Fintype.card β ≤ M - 1 := by rw [hcardβ]; omega
  let K' := (M - 1) - Fintype.card β + 1
  let b0 : Fin K' × Bool := (⟨0, by omega⟩, true)
  let bF : Fin K' × Bool := (Fin.last ((M - 1) - Fintype.card β), false)
  let bT : Fin K' × Bool := (Fin.last ((M - 1) - Fintype.card β), true)
  have hK' : 2 * K' = q - 2 * m + 2 := by
    dsimp [K']; rw [hcardβ]; rcases he with ⟨t, rfl⟩; dsimp [M]; omega
  rw [Nat.card_congr ((diffHypOneHalfModI_equiv hij hq he).trans
      ((boxEquiv hL).symm.subtypeEquiv fun f ↦ by
        set box := (boxEquiv hL).symm f; rw [← (boxEquiv hL).apply_symm_apply f]
        have hlast := boxEquiv_avoid_last_upper_iff hL (by omega) box (fun r : β ↦ j < r.1)
          (fun _ _ hr hab ↦ lt_of_lt_of_le hr hab)
        change _ ↔ ∀ r : β, box r ≠ b0 ∧ box r ≠ bF ∧ (j < r.1 → box r ≠ bT)
        rw [show M - 1 - 1 = M - 2 by omega] at hlast
        rw [boxEquiv_avoid_zero_true_iff hL box, hlast]; simp only [forall_and]; exact Iff.rfl :
      DiffHypOneHalfModICols m q i j ≃ {box : β → Fin K' × Bool //
        ∀ r : β, box r ≠ b0 ∧ box r ≠ bF ∧ (j < r.1 → box r ≠ bT)})),
    natCard_pi_pred (fun (r : β) b ↦ b ≠ b0 ∧ b ≠ bF ∧ (j < r.1 → b ≠ bT))]
  have h0F : b0 ≠ bF := (by simp [b0, bF]); have hFT : bF ≠ bT := (by simp [bF, bT])
  have h0T : b0 ≠ bT := fun h ↦ by
    have hv := congrArg (·.1.1) h; dsimp [b0, bT] at hv; rw [hcardβ] at hv; omega
  have hlt (r : β) (hr : r.1 < j) :
      (univ.filter fun b ↦ b ≠ b0 ∧ b ≠ bF ∧ (j < r.1 → b ≠ bT)).card = q - 2 * m := by
    simp only [not_lt.mpr hr.le, IsEmpty.forall_iff, and_true, card_compl_two h0F, hK']; omega
  rw [shiPair_prod_three_regions hij (q - 2 * m) (q - 2 * m) (q - 2 * m - 1) _
      (fun r hr ↦ hlt r (lt_trans hr hij)) (fun r _ hr ↦ hlt r hr) (fun r hr ↦ by
        simp only [hr, forall_true_left, card_compl_three h0F h0T hFT, hK']; omega),
    ← pow_add, show i.1 + (j.1 - i.1 - 1) = j.1 - 1 by have := hij; omega,
    show m - (j.1 + 1) = m - 1 - j.1 by omega]

private lemma card_shiTypeB_diffHyp_one_at_halfMod_ne {m q : ℕ} {i j k : Fin m} (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) (hq : 2 * m + 1 ≤ q) (he : Even q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ∧ x k = halfMod q} =
      let T := q - 2 * m
      if k < i then
        T ^ (j.1 - i.1 - 1) * (T - 1) ^ (m - 1 - j.1) * (T ^ k.1 * (T - 1) ^ (i.1 - k.1))
      else if k < j then
        T ^ (i.1 + 1) * (T - 1) ^ (m - 1 - j.1) *
          ((T + 1) ^ (k.1 - i.1 - 1) * T ^ (j.1 - 1 - k.1))
      else
        T ^ (i.1 + 1) * (T + 1) ^ (j.1 - i.1 - 1) *
          (T ^ (k.1 - j.1 - 1) * (T - 1) ^ (m - 1 - k.1)) := by
  classical
  have hm3 := three_le_of_distinct hij hki hkj; have hk2 := k.2; have hj2 := j.2; have hi2 := i.2
  let iso := finRemoveOrderIso k; let i' := iso.symm ⟨i, hki.symm⟩
  let j' := iso.symm ⟨j, hkj.symm⟩; have hij' : i' < j' := iso.symm.lt_iff_lt.mpr hij
  have hv' (r : Fin m) (hr : r ≠ k) :
      (iso.symm ⟨r, hr⟩).1 = if r.1 < k.1 then r.1 else r.1 - 1 := by
    have hv := finRemoveOrderIso_val k (iso.symm ⟨r, hr⟩)
    rw [congrArg Subtype.val (iso.apply_symm_apply _)] at hv; dsimp at hv
    split_ifs at hv ⊢ <;> omega
  set T := q - 2 * m; have hT2 : 2 ≤ T := by rcases he with ⟨t, rfl⟩; dsimp [T]; omega
  rw [Nat.card_congr (removeCoord_diffHyp_one_at_halfMod_equiv hij hki hkj hq he),
    natCard_diffHyp_one_core hij' (by omega) True (fun _ ↦ ⟨he, by omega⟩)
      (fun r : Fin (m - 1) ↦ k.1 ≤ r.1) (fun _ _ ha hab ↦ le_trans ha hab),
    ite_eq_right_iff.mpr fun ho ↦ absurd he (Nat.not_even_iff_odd.mpr ho)]
  simp only [↓reduceIte, true_and, show q - 2 * (m - 1) - 1 = T + 1 by dsimp [T]; omega]
  rw [prod_shiTypeB_cut hij' k.1 T (by omega)]
  have hi' : i'.1 = if i.1 < k.1 then i.1 else i.1 - 1 := hv' i hki.symm
  have hj' : j'.1 = if j.1 < k.1 then j.1 else j.1 - 1 := hv' j hkj.symm
  by_cases hki_lt : k < i
  · rw [ite_eq_right (show ¬ i.1 < k.1 by omega)] at hi'
    rw [ite_eq_right (show ¬ j.1 < k.1 by omega)] at hj'
    simp only [hi', hj', hki_lt, show k.1 ≤ i.1 - 1 by omega, ↓reduceIte, show T + 1 - 1 - 1 =
      T - 1 by omega, show m - 1 - 1 - (j.1 - 1) = m - 1 - j.1 by omega, show j.1 - 1 - (i.1 - 1)
      - 1 = j.1 - i.1 - 1 by omega, ← show i.1 - 1 - k.1 + 1 = i.1 - k.1 by omega, pow_succ]; ring
  rw [ite_eq_left (Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hki_lt) hki.symm))] at hi'
  by_cases hkj_lt : k < j
  · rw [ite_eq_right (show ¬ j.1 < k.1 by omega)] at hj'
    simp only [hi', hj', hki_lt, hkj_lt, show ¬ k.1 ≤ i.1 by omega, show k.1 ≤ j.1 - 1 by omega,
      ↓reduceIte, show T + 1 - 1 - 0 = T by omega,
      show m - 1 - 1 - (j.1 - 1) = m - 1 - j.1 by omega, pow_succ]; ring
  rw [ite_eq_left (Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hkj_lt) hkj.symm))] at hj'
  simp only [hi', hj', hki_lt, hkj_lt, show ¬ k.1 ≤ i.1 by omega, show ¬ k.1 ≤ j.1 by omega,
    ↓reduceIte, show T + 1 - 1 - 0 = T by omega, pow_succ]; ring

private lemma sum_geom_step_sub_one (T n : ℕ) (hT : 1 ≤ T) :
    (∑ k : Fin n, T ^ k.1 * (T - 1) ^ (n - 1 - k.1)) + (T - 1) ^ n = T ^ n := by
  have h := sum_geom_step (T - 1) n; rwa [Nat.sub_add_cancel hT] at h

/-- Characteristic quasi-polynomial of the type `B` Shi arrangement restricted to
`{x_i - x_j = 1}` for `i < j` and `q ≥ 2 m + 1`. -/
theorem resCharQuasiPoly_shiTypeB_diffHyp_one {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeB m) (diffHyp i j 1) q =
      (q - 2 * m) ^ (m + i.1 - j.1) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) := by
  classical
  have hq0 : 0 < q := by omega
  rw [resCharQuasiPoly_def]
  by_cases ho : Odd q
  · rw [Nat.card_congr (⟨fun x ↦ ⟨x.1, x.2, trivial⟩, fun x ↦ ⟨x.1, x.2.1⟩, fun _ ↦ rfl,
        fun _ ↦ rfl⟩ : modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ≃
          {x // x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ∧ True}),
      card_shiTypeB_diffHyp_one_no_hm hij (fun _ ↦ True) fun x hxR ↦ ⟨fun _ s h2 ↦
        (((mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff hij x).mp hxR).2.1 s).1
          ((two_mul_eq_zero_iff_odd ho).mp h2), fun _ ↦ trivial⟩,
      natCard_diffHyp_one_core hij hq False False.elim (fun _ ↦ False) (fun _ _ ↦ False.elim),
      ite_eq_left_iff.mpr fun h ↦ absurd ho h]
  · have he : Even q := Nat.not_odd_iff_even.mp ho
    let U := univ.filter fun k : Fin m ↦ k ≠ j
    rw [natCard_split_halfMod hq0 (modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q) U
      (fun x hxR _ _ _ _ hxr hxs ↦ by_contra fun hne ↦ (pair_ne_and_sum_ne
        ((mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff hij x).mp hxR).2.2 hne).1.1
          (hxr.trans hxs.symm))
      (fun x hxR r hxr ↦ mem_filter.mpr ⟨mem_univ _, fun hrj ↦ by
        have hx := (mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff hij x).mp hxR
        exact (hx.2.2 i j hij).2.2.2 (by rw [eq_add_of_sub_eq hx.1, ← hrj, hxr, add_assoc,
          halfMod_add_self he (by omega), add_zero])⟩),
      card_shiTypeB_diffHyp_one_no_hm hij (fun x ↦ ∀ r, x r ≠ halfMod q) fun x hxR ↦
        ⟨fun hnh r h2 ↦ ((two_mul_eq_zero_iff_even he (by omega)).mp h2).elim
            (((mem_modHypRestrictionSet_shiTypeB_diffHyp_one_iff hij x).mp hxR).2.1 r).1
            (by rw [← halfMod_def]; exact hnh r),
          fun h2 r hh ↦ h2 r (by rw [hh, halfMod_def]; exact
            (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl))⟩,
      natCard_diffHyp_one_core hij hq False False.elim (fun _ ↦ False) (fun _ _ ↦ False.elim),
      ite_eq_right_iff.mpr fun h ↦ absurd h ho]
    simp only [↓reduceIte, false_and, Nat.sub_zero]
    let f : Fin m → ℕ := fun k ↦ Nat.card {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 1) q ∧ x k = halfMod q}
    rw [shiPair_prod_three_regions hij (q - 2 * m - 1) (q - 2 * m) (q - 2 * m - 1) _ (fun _ h ↦ by
        simp [h]) (fun _ h₁ h₂ ↦ by simp [not_lt.mpr h₁.le, not_lt.mpr h₂.le]) (fun _ h ↦ by
        simp [h]), ← add_sum_erase U f (mem_filter.mpr ⟨mem_univ _, hij.ne⟩),
      show U.erase i = univ.filter (fun k : Fin m ↦ k ≠ i ∧ k ≠ j) by ext k; simp [U],
      sum_split_three_regions hij f]
    set T := q - 2 * m; have hT2 : 2 ≤ T := by rcases he with ⟨t, rfl⟩; dsimp [T]; omega
    have mswap (a b c : ℕ) : a * b + a * c = a * (c + b) := by ring
    let base := (T - 1) * ((T - 1) ^ i.1 * T ^ (j.1 - i.1 - 1) * (T - 1) ^ (m - (j.1 + 1)))
    let S₁ := ∑ t : Fin i.1, f ⟨t.1, by have := t.2; have := i.2; omega⟩
    let S₂ := ∑ t : Fin (j.1 - i.1 - 1), f ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩
    let S₃ := ∑ t : Fin (m - j.1 - 1), f ⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩
    have hS1 : S₁ = T ^ (j.1 - i.1 - 1) * (T - 1) ^ (m - j.1) *
        ∑ t : Fin i.1, T ^ t.1 * (T - 1) ^ (i.1 - 1 - t.1) := by
      rw [mul_sum]; refine sum_congr rfl fun t _ ↦ ?_
      have hti : (⟨t.1, by have := t.2; have := i.2; omega⟩ : Fin m) < i := t.2
      rw [show f _ = _ from card_shiTypeB_diffHyp_one_at_halfMod_ne hij hti.ne
        (lt_trans hti hij).ne hq he]; simp only [hti, ↓reduceIte, show i.1 - t.1 =
        1 + (i.1 - 1 - t.1) by have := t.2; omega, show m - j.1 = 1 + (m - 1 - j.1) by
        have := j.2; omega, pow_add, pow_one]; dsimp [T]; ring
    have h12i : base + S₁ + f i = T ^ j.1 * (T - 1) ^ (m - 1 - j.1) := by
      have hmj : m - j.1 = m - 1 - j.1 + 1 := by have := j.2; omega
      rw [show base = T ^ (j.1 - i.1 - 1) * (T - 1) ^ (m - j.1) * (T - 1) ^ i.1 by
          dsimp [base]; rw [hmj, pow_succ, show m - (j.1 + 1) = m - 1 - j.1 by omega]; ring, hS1,
        mswap, sum_geom_step_sub_one T i.1 (by omega), mul_right_comm, ← pow_add,
        show j.1 - i.1 - 1 + i.1 = j.1 - 1 by have := hij; omega,
        show f i = _ from card_shiTypeB_diffHyp_one_at_halfMod_eq_i hij hq he, hmj, pow_succ,
        show T ^ j.1 = T ^ (j.1 - 1) * (T - 1 + 1) by
          rw [Nat.sub_add_cancel (by omega), ← pow_succ, show j.1 - 1 + 1 = j.1 by
            have := hij; omega]]; dsimp [T]; ring
    have hS2 : S₂ = T ^ (i.1 + 1) * (T - 1) ^ (m - 1 - j.1) *
        ∑ t : Fin (j.1 - i.1 - 1), (T + 1) ^ t.1 * T ^ (j.1 - i.1 - 1 - 1 - t.1) := by
      rw [mul_sum]; refine sum_congr rfl fun t _ ↦ ?_
      let k : Fin m := ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩
      have hit : i < k := (Fin.lt_def.mpr (by dsimp [k]; omega))
      have htj : k < j := Fin.lt_def.mpr (by dsimp [k]; have := t.2; omega)
      rw [show f k = _ from card_shiTypeB_diffHyp_one_at_halfMod_ne hij hit.ne' htj.ne hq he]
      simp only [not_lt.mpr hit.le, htj, ↓reduceIte, show k.1 - i.1 - 1 = t.1 by dsimp [k]; omega,
        show j.1 - 1 - k.1 = j.1 - i.1 - 1 - 1 - t.1 by dsimp [k]; omega]; rfl
    have hS3 : S₃ = T ^ (i.1 + 1) * (T + 1) ^ (j.1 - i.1 - 1) *
        ∑ t : Fin (m - j.1 - 1), T ^ t.1 * (T - 1) ^ (m - j.1 - 1 - 1 - t.1) := by
      rw [mul_sum]; refine sum_congr rfl fun t _ ↦ ?_
      have hjt : j < (⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩ : Fin m) :=
        Fin.lt_def.mpr (by dsimp; omega)
      rw [show f _ = _ from card_shiTypeB_diffHyp_one_at_halfMod_ne hij (lt_trans hij hjt).ne'
        hjt.ne' hq he]; simp only [not_lt.mpr (lt_trans hij hjt).le, not_lt.mpr hjt.le,
        ↓reduceIte, show j.1 + 1 + t.1 - j.1 - 1 = t.1 by omega, show m - 1 - (j.1 + 1 + t.1) =
          m - j.1 - 1 - 1 - t.1 by omega]; rfl
    rw [show base + (f i + (S₁ + S₂ + S₃)) = (base + S₁ + f i + S₂) + S₃ by ring,
      show base + S₁ + f i + S₂ = T ^ (i.1 + 1) * (T + 1) ^ (j.1 - i.1 - 1) *
        (T - 1) ^ (m - 1 - j.1) by
          rw [h12i, hS2, show T ^ j.1 = T ^ (i.1 + 1) * T ^ (j.1 - i.1 - 1) by
            rw [← pow_add, show i.1 + 1 + (j.1 - i.1 - 1) = j.1 by have := hij; omega],
            mul_right_comm (T ^ (i.1 + 1)), mswap, sum_geom_step T (j.1 - i.1 - 1)]; ring,
      hS3, Nat.sub_right_comm m 1 j.1, mswap, sum_geom_step_sub_one T (m - j.1 - 1) (by omega),
      mul_right_comm, ← pow_add, show i.1 + 1 + (m - j.1 - 1) = m + i.1 - j.1 by
        have := hij; have := j.2; omega]

/-- Characteristic quasi-polynomial of the deletion `B_m \ {x_i - x_j = 1}` for `i < j` and
`q ≥ 2 m + 1`. -/
theorem charQuasiPoly_shiTypeB_erase_diffHyp_one {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeB m).erase (diffHyp i j 1)) q =
      (q - 2 * m) ^ m + (q - 2 * m) ^ (m + i.1 - j.1) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) := by
  have hmem : diffHyp i j 1 ∈ shiTypeB m :=
    mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inl rfl)⟩))
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hmem hH' hne) (by omega),
    charQuasiPoly_shiTypeB hq, resCharQuasiPoly_shiTypeB_diffHyp_one i j hij hq]

end Papers.arxiv_2509_02043
