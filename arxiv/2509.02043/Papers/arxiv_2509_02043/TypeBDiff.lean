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
# Type B Difference-Zero-Hyperplane Restriction of the Shi Arrangement

Formalizes the characteristic quasi-polynomials of the `{x_i - x_j = 0}` restriction and
deletion of the type `B` Shi arrangement `B_m` for `i < j` (Higashitani–Nakashima 2024,
Theorem 1.3, recalled in Theorem 1.5 of Akihiro Higashitani, Masato Konoike, Norihiro Nakashima,
and Satoshi Ono, *Characteristic quasi-polynomials of deletions of Shi arrangements of type C and
type D*, `arXiv:2509.02043`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeB_diffHyp_zero`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeB_erase_diffHyp_zero`: restriction and deletion
  formulas for `B_m` on `{x_i - x_j = 0}`.

## Source correspondence

- `main.tex` lines 184–207 (`\label{typeB}`, recalling `[HN2024]`
  Theorem 1.3): lines 189–193 for `{x_i - x_j = 0}`.

## Formalization Notes

None in this module.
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
    (by_cases hki : k = i
     · subst hki; simp_all [hij.ne]
     · simp_all)

private lemma diffHyp_eq_diffHyp_iff {m : ℕ} {a b i j : Fin m} (hab : a < b) (hij : i < j)
    {c₁ c₂ : ℤ} : diffHyp a b c₁ = diffHyp i j c₂ ↔ a = i ∧ b = j ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hc⟩ ↦ by subst ha; subst hb; subst hc; rfl⟩
  rw [diffHyp_def, diffHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, hc⟩ | ⟨hα, _⟩ <;>
    have hva := LinearMap.congr_fun hα (Pi.single a (1 : ℤ)) <;>
    have hvb := LinearMap.congr_fun hα (Pi.single b (1 : ℤ)) <;>
    simp only [HyperplaneArrangement.braidForm_apply, LinearMap.neg_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.ne, Pi.single_eq_of_ne hab.ne'] at hva hvb
  · have hai : a = i := by
      by_contra hne; by_cases haj : a = j <;> simp [haj, hij.ne', hne] at hva
    have hbj : b = j := by
      by_contra hne; by_cases hbi : b = i <;> simp [hbi, hij.ne, hne] at hvb
    exact ⟨hai, hbj, hc⟩
  · exfalso
    have haj : a = j := by
      by_contra hne; by_cases hai : a = i <;> simp [hai, hij.ne, hne] at hva
    have hbi : b = i := by
      by_contra hne; by_cases hbj : b = j <;> simp [hbj, hij.ne', hne] at hvb
    subst haj; subst hbi; exact lt_asymm hab hij

private lemma mem_modHypRestrictionSet_shiTypeB_diffHyp_iff {m q : ℕ} {i j : Fin m}
    (hij : i < j) {c : ℤ} (hc : c = 0 ∨ c = 1) (x : Fin m → ZMod q) :
    x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j c) q ↔
      x i - x j = (c : ZMod q) ∧ (∀ s : Fin m, x s ≠ 0 ∧ x s ≠ 1) ∧
      (∀ a b : Fin m, a < b →
        ((a ≠ i ∨ b ≠ j ∨ c ≠ 0) → x a - x b ≠ 0) ∧
        ((a ≠ i ∨ b ≠ j ∨ c ≠ 1) → x a - x b ≠ 1) ∧ x a + x b ≠ 0 ∧ x a + x b ≠ 1) := by
  have hmem : diffHyp i j c ∈ shiTypeB m := mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
    ⟨i, j, hij, hc.elim (fun h ↦ Or.inl (h ▸ rfl)) fun h ↦ Or.inr (Or.inl (h ▸ rfl))⟩))
  rw [mem_modHypRestrictionSet_iff_of_irred
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hmem hH' hne)]
  simp only [mem_modHyperplaneSet_diffHyp]
  refine ⟨fun ⟨hxij, hall⟩ ↦ ⟨hxij, fun s ↦ ⟨?_, ?_⟩, fun a b hab ↦ ⟨fun hne ↦ ?_, fun hne ↦ ?_,
      ?_, ?_⟩⟩, fun ⟨hxij, h1, hpair⟩ ↦ ⟨hxij, fun H' hH' hne ↦ ?_⟩⟩
  · simpa using hall (coordHyp s 0) (mem_shiTypeB_iff.mpr (Or.inl ⟨s, Or.inl rfl⟩))
      (coordHyp_ne_diffHyp s hij 0 c)
  · simpa using hall (coordHyp s 1) (mem_shiTypeB_iff.mpr (Or.inl ⟨s, Or.inr rfl⟩))
      (coordHyp_ne_diffHyp s hij 1 c)
  · simpa using hall (diffHyp a b 0) (mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
      ⟨a, b, hab, Or.inl rfl⟩))) (by rw [ne_eq, diffHyp_eq_diffHyp_iff hab hij]; tauto)
  · simpa using hall (diffHyp a b 1) (mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
      ⟨a, b, hab, Or.inr (Or.inl rfl)⟩))) (by rw [ne_eq, diffHyp_eq_diffHyp_iff hab hij]; tauto)
  · simpa using hall (sumHyp a b 0) (mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
      ⟨a, b, hab, Or.inr (Or.inr (Or.inl rfl))⟩))) (shiPair_diffHyp_ne_sumHyp hij hab c 0).symm
  · simpa using hall (sumHyp a b 1) (mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
      ⟨a, b, hab, Or.inr (Or.inr (Or.inr rfl))⟩))) (shiPair_diffHyp_ne_sumHyp hij hab c 1).symm
  · rcases mem_shiTypeB_iff.mp hH' with ⟨s, rfl | rfl⟩ | hD
    · simpa using (h1 s).1
    · simpa using (h1 s).2
    · obtain ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD
      · simpa using (hpair a b hab).1 (by by_contra h'; push Not at h'; exact hne (by simp [h']))
      · simpa using (hpair a b hab).2.1 (by by_contra h'; push Not at h'; exact hne (by simp [h']))
      · simpa using (hpair a b hab).2.2.1
      · simpa using (hpair a b hab).2.2.2

private abbrev DiffCoreSet (n q : ℕ) (i j : Fin n) (c : ℤ) (cHalf : Prop)
    (P_T : Fin n → Prop) :=
  {y : Fin n → ZMod q //
    y i - y j = (c : ZMod q) ∧ (∀ s : Fin n, y s ≠ 0 ∧ y s ≠ 1 ∧ 2 * y s ≠ 0) ∧
    (∀ a b : Fin n, a < b →
      ((a ≠ i ∨ b ≠ j ∨ c ≠ 0) → y a - y b ≠ 0) ∧
      ((a ≠ i ∨ b ≠ j ∨ c ≠ 1) → y a - y b ≠ 1) ∧ y a + y b ≠ 0 ∧ y a + y b ≠ 1) ∧
    (cHalf → ∀ s : Fin n, y s + halfMod q ≠ 1 ∧ (P_T s → halfMod q - y s ≠ 1))}

private lemma three_le_of_distinct {m : ℕ} {i j k : Fin m} (hij : i < j) (hki : k ≠ i)
    (hkj : k ≠ j) : 3 ≤ m := by
  have := Finset.card_le_univ ({i, j, k} : Finset (Fin m))
  rw [Finset.card_insert_of_notMem (by simp [hij.ne, hki.symm]),
    Finset.card_pair hkj.symm, Fintype.card_fin] at this
  exact this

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

private lemma halfMod_circleVal_ne_one_of_lt {q : ℕ} (he : Even q) (hq : 4 ≤ q)
    {p : Fin ((q - 1) / 2) × Bool} (hp : p.1.1 < (q - 1) / 2 - 1) :
    halfMod q - circleVal q p ≠ 1 ∧ circleVal q p - halfMod q ≠ 1 ∧
      halfMod q + circleVal q p ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ne_eq, halfMod_sub_circleVal_eq_one_iff_last he hq]; omega
  · have := p.1.2; rw [ne_eq, halfMod_def, circleVal_sub_halfMod_eq_one_iff he hq]; omega
  · rw [ne_eq, add_comm, halfMod_add_circleVal_eq_one_iff_last he hq]; omega

private lemma circleVal_last_true_pair {q : ℕ} (hq : 4 ≤ q) {p : Fin ((q - 1) / 2) × Bool}
    (hp : p.1.1 < (q - 1) / 2 - 1) :
    let pJ : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, true)
    (circleVal q p ≠ circleVal q pJ ∧ circleVal q p + circleVal q pJ ≠ 0) ∧
    circleVal q p - circleVal q pJ ≠ 1 ∧
    (circleVal q pJ - circleVal q p = 1 ↔ p.1.1 = (q - 1) / 2 - 2 ∧ p.2 = true) ∧
    (circleVal q p + circleVal q pJ = 1 ↔ p.1.1 = (q - 1) / 2 - 2 ∧ p.2 = false) := by
  intro pJ
  have hne : p.1 ≠ pJ.1 := Fin.ne_of_lt hp
  refine ⟨(circleVal_ne_and_add_ne_zero_iff (by omega)).mpr hne, ?_, ?_, ?_⟩
  · rw [ne_eq, circleVal_sub_eq_one_iff_of_col_ne (by omega) hne]
    rintro (⟨_, _, h1⟩ | ⟨_, h2, _⟩)
    · dsimp only [pJ] at h1; omega
    · exact Bool.noConfusion h2
  · rw [circleVal_sub_eq_one_iff_of_col_ne (by omega) hne.symm]
    simp only [pJ, Bool.true_eq_false, false_and, or_false, true_and]
    exact ⟨fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩⟩
  · rw [circleVal_add_eq_one_iff_of_col_ne (by omega) hne]
    simp only [pJ, Bool.true_eq_false, false_and, or_false, true_and]
    exact ⟨fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩⟩

private lemma no_zero_true_iff_of_boundary {ι : Type*} [Finite ι] [LinearOrder ι]
    {M K : ℕ} (hK : 0 < K) {f : ι → Fin M × Bool} {box : ι → Fin K × Bool}
    (hside : ∀ r, (f r).2 = (box r).2)
    (hzero : ∀ r, (f r).1.1 = 0 ↔ (box r).1.1 = 0 ∧ ∀ r', ¬ colBefore box r' r) :
    (∀ r, ¬ ((f r).1.1 = 0 ∧ (f r).2 = true)) ↔ ∀ r, box r ≠ (⟨0, hK⟩, true) := by
  have := Fintype.ofFinite ι
  refine ⟨fun hf r hr ↦ ?_, fun hbox r ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun s ↦ box s = (⟨0, hK⟩, true)) id
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    have hu : box u = (⟨0, hK⟩, true) := (Finset.mem_filter.mp huS).2
    refine hf u ⟨(hzero u).mpr ⟨by simp [hu], fun r' hcb ↦ ?_⟩, by rw [hside, hu]⟩
    rcases (colBefore_def box r' u).mp hcb with hlt | ⟨heq, hside'⟩
    · simp only [hu, Fin.lt_def] at hlt; omega
    · rcases hside' with ⟨_, huf⟩ | ⟨hrt, _, hlt⟩ | ⟨_, huf, _⟩
      · simp [hu] at huf
      · exact not_le_of_gt hlt (hmin r' (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Prod.ext (by rw [heq, hu]) hrt⟩))
      · simp [hu] at huf
  · exact hbox r (Prod.ext (Fin.ext ((hzero r).mp h1).1) ((hside r).symm.trans h2))

private lemma no_last_upper_iff_of_boundary {ι : Type*} [Finite ι] [LinearOrder ι]
    {M K : ℕ} {f : ι → Fin M × Bool} {box : ι → Fin (K + 1) × Bool}
    (hside : ∀ r, (f r).2 = (box r).2)
    (hlast : ∀ r, (f r).1.1 = M - 1 ↔ (box r).1.1 = K ∧ ∀ r', ¬ colBefore box r r')
    (hnoF : ∀ r, box r ≠ (Fin.last K, false)) (P : ι → Prop) (hup : ∀ a b, P a → a ≤ b → P b) :
    (∀ r, P r → ¬ ((f r).1.1 = M - 1 ∧ (f r).2 = true)) ↔
      ∀ r, P r → box r ≠ (Fin.last K, true) := by
  have := Fintype.ofFinite ι
  refine ⟨fun hf r hPr hr ↦ ?_, fun hbox r hPr ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨u, huS, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun s ↦ box s = (Fin.last K, true)) id
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    have hu : box u = (Fin.last K, true) := (Finset.mem_filter.mp huS).2
    refine hf u (hup r u hPr (hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)))
      ⟨(hlast u).mpr ⟨by simp [hu, Fin.val_last], fun r' hcb ↦ ?_⟩, by rw [hside, hu]⟩
    rcases (colBefore_def box u r').mp hcb with hlt | ⟨heq, hside'⟩
    · have := (box r').1.2; simp only [hu, Fin.lt_def, Fin.val_last] at hlt; omega
    · rcases hside' with ⟨_, hrf⟩ | ⟨_, hrt, hlt⟩ | ⟨huf, _⟩
      · exact hnoF r' (Prod.ext (by rw [← heq, hu]) hrf)
      · exact not_le_of_gt hlt (hmax r' (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Prod.ext (by rw [← heq, hu]) hrt⟩))
      · simp [hu] at huf
  · exact hbox r hPr (Prod.ext (Fin.ext (by simpa [Fin.val_last] using ((hlast r).mp h1).1))
      ((hside r).symm.trans h2))

private lemma sigma_subtype_pi_ext {A B C : Type} {P : A → B → C → Prop}
    {Q : (a : A) → ((b : B) → {c : C // P a b c}) → Prop} {a₁ a₂ : A} (ha : a₁ = a₂)
    {g₁ : {f : (b : B) → {c : C // P a₁ b c} // Q a₁ f}}
    {g₂ : {f : (b : B) → {c : C // P a₂ b c} // Q a₂ f}}
    (hf : ∀ b, (g₁.1 b).1 = (g₂.1 b).1) :
    (⟨a₁, g₁⟩ : Σ a, {f : (b : B) → {c : C // P a b c} // Q a f}) = ⟨a₂, g₂⟩ := by
  subst ha; congr 1; apply Subtype.ext; funext b; exact Subtype.ext (hf b)

private lemma natCard_sigma_const {A : Type*} {B : A → Type*} [Finite A] [∀ a, Finite (B a)]
    {c : ℕ} (hc : ∀ a, Nat.card (B a) = c) : Nat.card (Σ a, B a) = Nat.card A * c := by
  have := Fintype.ofFinite A; have : ∀ a, Fintype (B a) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_sigma, Finset.sum_congr rfl (fun a _ ↦ hc a), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul]

private lemma natCard_sigma_add_compl {A : Type*} {B : A → Type*} [Finite A] [∀ a, Finite (B a)]
    (a₀ : A) {c : ℕ} (hc : ∀ a ≠ a₀, Nat.card (B a) = c) :
    Nat.card (Σ a, B a) = Nat.card (B a₀) + (Nat.card A - 1) * c := by
  have := Classical.decEq A; have := Fintype.ofFinite A
  have : ∀ a, Fintype (B a) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_sigma, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀),
    Finset.sum_congr rfl (fun a ha ↦ hc a (Finset.mem_erase.mp ha).1), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul]

private lemma natCard_avoid3 {U : Type*} [Finite U] {u₁ u₂ u₃ : U}
    (P₁ P₂ P₃ : Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃]
    (h12 : P₁ → P₂ → u₁ ≠ u₂) (h13 : P₁ → P₃ → u₁ ≠ u₃) (h23 : P₂ → P₃ → u₂ ≠ u₃) :
    Nat.card {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂) ∧ (P₃ → u ≠ u₃)} =
      Nat.card U - ((if P₁ then 1 else 0) + (if P₂ then 1 else 0) + if P₃ then 1 else 0) := by
  have := Classical.decEq U; have := Fintype.ofFinite U
  let S (P : Prop) [Decidable P] (u : U) : Finset U := if P then {u} else ∅
  have hS : ∀ (P : Prop) [Decidable P] (u : U), (S P u).card = if P then 1 else 0 := fun P _ u ↦
    by dsimp only [S]; split_ifs <;> simp
  have hd : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {a b : U},
      (P → Q → a ≠ b) → Disjoint (S P a) (S Q b) := fun hab ↦
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      dsimp only [S] at hx hy; split_ifs at hx hy <;> simp_all
  have heq : {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂) ∧ (P₃ → u ≠ u₃)} ≃
      {u : U // u ∉ S P₁ u₁ ∪ S P₂ u₂ ∪ S P₃ u₃} :=
    Equiv.subtypeEquivRight fun u ↦ by
      dsimp only [S]; by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;>
        simp [h1, h2, h3]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_coe, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hd h13, hd h23⟩), Finset.card_union_of_disjoint (hd h12), hS, hS, hS,
    Nat.card_eq_fintype_card]

private lemma natCard_avoid2 {U : Type*} [Finite U] {u₁ u₂ : U}
    (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂] (h12 : P₁ → P₂ → u₁ ≠ u₂) :
    Nat.card {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂)} =
      Nat.card U - ((if P₁ then 1 else 0) + if P₂ then 1 else 0) := by
  have heq : {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂)} ≃
      {u : U // (P₁ → u ≠ u₁) ∧ (P₂ → u ≠ u₂) ∧ (False → u ≠ u₂)} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Nat.card_congr heq, natCard_avoid3 P₁ P₂ False h12 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)]
  simp

private lemma natCard_avoid1 {U : Type*} [Finite U] {u₁ : U} (P₁ : Prop) [Decidable P₁] :
    Nat.card {u : U // P₁ → u ≠ u₁} = Nat.card U - if P₁ then 1 else 0 := by
  have heq : {u : U // P₁ → u ≠ u₁} ≃ {u : U // (P₁ → u ≠ u₁) ∧ (False → u ≠ u₁)} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [Nat.card_congr heq, natCard_avoid2 P₁ False (fun _ h ↦ h.elim)]; simp

private lemma sum_split_three_regions {m : ℕ} {i j : Fin m} (hij : i < j) (f : Fin m → ℕ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k ≠ i ∧ k ≠ j), f k =
      (∑ t : Fin i.1, f ⟨t.1, by have := t.2; have := i.2; omega⟩) +
      (∑ t : Fin (j.1 - i.1 - 1), f ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) +
      (∑ t : Fin (m - j.1 - 1), f ⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) := by
  classical
  set S₁ := Finset.univ.filter fun k : Fin m ↦ k < i
  set S₂ := Finset.univ.filter fun k : Fin m ↦ i < k ∧ k < j
  set S₃ := Finset.univ.filter fun k : Fin m ↦ j < k
  have hU : (Finset.univ.filter fun k : Fin m ↦ k ≠ i ∧ k ≠ j) = S₁ ∪ S₂ ∪ S₃ := by
    ext k; simp only [S₁, S₂, S₃, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_gt_of_ne h1).elim (fun h ↦ Or.inl (Or.inl h)) fun h ↦
        (lt_or_gt_of_ne h2).elim (fun h' ↦ Or.inl (Or.inr ⟨h, h'⟩)) Or.inr,
      fun h ↦ by rcases h with (h | ⟨h1, h2⟩) | h
                 · exact ⟨h.ne, (lt_trans h hij).ne⟩
                 · exact ⟨h1.ne', h2.ne⟩
                 · exact ⟨(lt_trans hij h).ne', h.ne'⟩⟩
  have hbij : ∀ (a d : ℕ) (hdm : a + d ≤ m) (P : Fin m → Prop) [DecidablePred P],
      (∀ r : Fin m, P r ↔ a ≤ r.1 ∧ r.1 < a + d) →
      ∑ k ∈ Finset.univ.filter P, f k = ∑ t : Fin d, f ⟨a + t.1, by have := t.2; omega⟩ :=
    fun a d hdm P _ hiff ↦ Finset.sum_bij (fun k hk ↦ ⟨k.1 - a, by
        have := (hiff k).mp (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ Fin.ext (by
        have := (hiff k₁).mp (Finset.mem_filter.mp hk₁).2
        have := (hiff k₂).mp (Finset.mem_filter.mp hk₂).2
        have := congrArg Fin.val heq; dsimp only at this; omega))
      (fun t _ ↦ ⟨⟨a + t.1, by have := t.2; omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hiff _).mpr ⟨Nat.le_add_right _ _, by dsimp only; have := t.2; omega⟩⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun k hk ↦ congrArg f (Fin.ext (by
        have := (hiff k).mp (Finset.mem_filter.mp hk).2; dsimp only; omega)))
  have h1 : ∑ k ∈ S₁, f k = ∑ t : Fin i.1, f ⟨t.1, by have := t.2; have := i.2; omega⟩ := by
    have := hbij 0 i.1 (by have := i.2; omega) (fun k : Fin m ↦ k < i)
      (fun r ↦ ⟨fun h ↦ ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact Fin.lt_def.mp h⟩,
        fun ⟨_, h⟩ ↦ Fin.lt_def.mpr (by omega)⟩)
    simpa only [Nat.zero_add] using this
  rw [hU, Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ lt_asymm (lt_trans h1 hij) h3,
         Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ lt_asymm h2.2 h3⟩),
    Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2.1), h1,
    hbij (i.1 + 1) (j.1 - i.1 - 1) (by have := hij; have := j.2; omega) _
      (fun r ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩,
        fun ⟨h1, h2⟩ ↦ ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩⟩),
    hbij (j.1 + 1) (m - j.1 - 1) (by have := j.2; omega) (fun k : Fin m ↦ j < k)
      (fun r ↦ ⟨fun h ↦ ⟨h, by have := r.2; omega⟩, fun ⟨h, _⟩ ↦ h⟩)]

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
  have pIco (a b v : ℕ) (hbm : b ≤ n) (Q : Fin n → Prop) [DecidablePred Q]
      (hr : ∀ r : Fin n, a ≤ r.1 → r.1 < b → r ≠ i ∧ r ≠ j)
      (hQ : ∀ r : Fin n, Q r ↔ a ≤ r.1 ∧ r.1 < b) (hf : ∀ s : β, Q s.1 → f s = v) :
      ∏ s ∈ Finset.univ.filter (fun s : β ↦ Q s.1), f s = v ^ (b - a) := by
    have hbij : (Finset.univ.filter fun s : β ↦ Q s.1).card = (Finset.Ico a b).card := by
      refine Finset.card_bij (fun s _ ↦ s.1.1)
        (fun s hs ↦ Finset.mem_Ico.mpr ((hQ s.1).mp (Finset.mem_filter.mp hs).2))
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext h)) fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht; have htm : t < n := lt_of_lt_of_le ht.2 hbm
      have ⟨hi, hj⟩ := hr ⟨t, htm⟩ ht.1 ht.2
      exact ⟨⟨⟨t, htm⟩, hi, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ _).mpr ht⟩, rfl⟩
    rw [Finset.prod_congr rfl fun s hs ↦ hf s (Finset.mem_filter.mp hs).2, Finset.prod_const,
      hbij, Nat.card_Ico]
  have pSplit (a b v1 v2 : ℕ) (hbm : b ≤ n) (R : Fin n → Prop) [DecidablePred R]
      (hr1 : ∀ r : Fin n, a ≤ r.1 → r.1 < min b cut → r ≠ i ∧ r ≠ j)
      (hQ1 : ∀ r : Fin n, R r ∧ r.1 < cut ↔ a ≤ r.1 ∧ r.1 < min b cut)
      (hr2 : ∀ r : Fin n, max a cut ≤ r.1 → r.1 < b → r ≠ i ∧ r ≠ j)
      (hQ2 : ∀ r : Fin n, R r ∧ cut ≤ r.1 ↔ max a cut ≤ r.1 ∧ r.1 < b)
      (hf1 : ∀ s : β, R s.1 ∧ s.1.1 < cut → f s = v1)
      (hf2 : ∀ s : β, R s.1 ∧ cut ≤ s.1.1 → f s = v2) :
      ∏ s ∈ Finset.univ.filter (fun s : β ↦ R s.1), f s =
        v1 ^ (min b cut - a) * v2 ^ (b - max a cut) := by
    rw [← Finset.prod_filter_mul_prod_filter_not _ (fun s : β ↦ s.1.1 < cut)]
    simp only [Finset.filter_filter, not_lt]
    rw [pIco a (min b cut) v1 (le_trans (min_le_left _ _) hbm) _ hr1 hQ1 hf1,
      pIco (max a cut) b v2 hbm _ hr2 hQ2 hf2]
  let S₁ := Finset.univ.filter fun s : β ↦ s.1 < i
  let S₂ := Finset.univ.filter fun s : β ↦ i < s.1 ∧ s.1 < j
  let S₃ := Finset.univ.filter fun s : β ↦ j < s.1
  have huniv : (Finset.univ : Finset β) = S₁ ∪ S₂ ∪ S₃ := by
    ext s; simp only [S₁, S₂, S₃, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    exact (lt_or_gt_of_ne s.2.1).elim (fun h ↦ Or.inl (Or.inl h)) fun h ↦
      (lt_or_gt_of_ne s.2.2).elim (fun h' ↦ Or.inl (Or.inr ⟨h, h'⟩)) Or.inr
  have p1 := pSplit 0 i.1 vLT1 vLT2 i.2.le (fun r ↦ r < i)
    (fun r _ h ↦ ⟨Fin.ne_of_lt (lt_min_iff.mp h).1,
      Fin.ne_of_lt (lt_trans (Fin.lt_def.mpr (lt_min_iff.mp h).1) hij)⟩)
    (fun r ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨Nat.zero_le _, lt_min h1 h2⟩,
      fun ⟨_, h⟩ ↦ ⟨Fin.lt_def.mpr (lt_min_iff.mp h).1, (lt_min_iff.mp h).2⟩⟩)
    (fun r h1 h2 ↦ ⟨Fin.ne_of_lt h2, Fin.ne_of_lt (lt_trans h2 hij)⟩)
    (fun r ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨max_le (Nat.zero_le _) h2, h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h2, (max_le_iff.mp h1).2⟩⟩)
    (fun s hs ↦ h1 s hs.1 hs.2) (fun s hs ↦ h2 s hs.1 hs.2)
  have p2 := pSplit (i.1 + 1) j.1 vM1 vM2 j.2.le (fun r ↦ i < r ∧ r < j)
    (fun r h1 h2 ↦ ⟨Fin.ne_of_gt (Fin.lt_def.mpr h1), Fin.ne_of_lt (lt_min_iff.mp h2).1⟩)
    (fun r ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, lt_min h2 h3⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, (lt_min_iff.mp h2).1⟩, (lt_min_iff.mp h2).2⟩⟩)
    (fun r h1 h2 ↦ ⟨Fin.ne_of_gt (Fin.lt_def.mpr (max_le_iff.mp h1).1), Fin.ne_of_lt h2⟩)
    (fun r ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨max_le h1 h3, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨(max_le_iff.mp h1).1, h2⟩, (max_le_iff.mp h1).2⟩⟩)
    (fun s hs ↦ h3 s hs.1.1 hs.1.2 hs.2) (fun s hs ↦ h4 s hs.1.1 hs.1.2 hs.2)
  have p3 := pSplit (j.1 + 1) n vGT1 vGT2 le_rfl (fun r ↦ j < r)
    (fun r h1 _ ↦
      ⟨Fin.ne_of_gt (lt_trans hij (Fin.lt_def.mpr h1)), Fin.ne_of_gt (Fin.lt_def.mpr h1)⟩)
    (fun r ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_min r.2 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (lt_min_iff.mp h2).2⟩⟩)
    (fun r h1 _ ↦ ⟨Fin.ne_of_gt (lt_trans hij (Fin.lt_def.mpr (max_le_iff.mp h1).1)),
      Fin.ne_of_gt (Fin.lt_def.mpr (max_le_iff.mp h1).1)⟩)
    (fun r ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨max_le h1 h2, r.2⟩, fun ⟨h1, _⟩ ↦ ⟨(max_le_iff.mp h1).1,
      (max_le_iff.mp h1).2⟩⟩)
    (fun s hs ↦ h5 s hs.1 hs.2) (fun s hs ↦ h6 s hs.1 hs.2)
  simp only [Nat.sub_zero, max_eq_right (Nat.zero_le _)] at p1
  conv_lhs => rw [huniv]
  rw [Finset.prod_union (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ lt_asymm (lt_trans h1 hij) h3,
         Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ lt_asymm h2.2 h3⟩),
    Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2.1),
    p1, p2, p3]
  ring

private noncomputable def removeCoord_diffHyp_at_halfMod_equiv {m q : ℕ} {i j k : Fin m}
    (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) (hq : 2 * m + 1 ≤ q) (he : Even q)
    {c : ℤ} (hc : c = 0 ∨ c = 1) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j c) q ∧ x k = halfMod q} ≃
    DiffCoreSet (m - 1) q ((finRemoveOrderIso k).symm ⟨i, hki.symm⟩)
      ((finRemoveOrderIso k).symm ⟨j, hkj.symm⟩) c True (fun r ↦ k.1 ≤ r.1) :=
  let iso := finRemoveOrderIso k
  let i' := iso.symm ⟨i, hki.symm⟩; let j' := iso.symm ⟨j, hkj.symm⟩
  have hq8 : 8 ≤ q := by
    have hm3 := three_le_of_distinct hij hki hkj; rcases he with ⟨t, rfl⟩; omega
  have hisoi : (iso i').1 = i := congrArg Subtype.val (iso.apply_symm_apply ⟨i, hki.symm⟩)
  have hisoj : (iso j').1 = j := congrArg Subtype.val (iso.apply_symm_apply ⟨j, hkj.symm⟩)
  have hi_ne (a : Fin (m - 1)) : (iso a).1 ≠ i ↔ a ≠ i' :=
    ⟨fun h ha ↦ h (by rw [ha, hisoi]),
     fun h ha ↦ h (iso.injective (Subtype.ext (ha.trans hisoi.symm)))⟩
  have hj_ne (b : Fin (m - 1)) : (iso b).1 ≠ j ↔ b ≠ j' :=
    ⟨fun h hb ↦ h (by rw [hb, hisoj]),
     fun h hb ↦ h (iso.injective (Subtype.ext (hb.trans hisoj.symm)))⟩
  { toFun := fun ⟨x, hxR, hxk⟩ ↦ by
      have hx := (mem_modHypRestrictionSet_shiTypeB_diffHyp_iff hij hc x).mp hxR
      let y : Fin (m - 1) → ZMod q := fun r ↦ x (iso r).1
      have hy2 (r : Fin (m - 1)) : 2 * y r ≠ 0 := fun h2 ↦ by
        rcases (two_mul_eq_zero_iff_even he (by omega)).mp h2 with h0 | hh
        · exact (hx.2.1 (iso r).1).1 h0
        · rw [← halfMod_def] at hh; dsimp only [y] at hh
          rcases lt_or_gt_of_ne (iso r).2 with hlt | hlt
          · exact (hx.2.2 (iso r).1 k hlt).1 (Or.inr (Or.inl hkj)) (by rw [hh, hxk, sub_self])
          · exact (hx.2.2 k (iso r).1 hlt).1 (Or.inl hki) (by rw [hh, hxk, sub_self])
      refine ⟨y, by dsimp only [y]; rw [hisoi, hisoj]; exact hx.1,
        fun r ↦ ⟨(hx.2.1 _).1, (hx.2.1 _).2, hy2 r⟩, fun a b hab ↦ ?_, fun _ r ↦ ⟨?_, ?_⟩⟩
      · have hp := hx.2.2 (iso a).1 (iso b).1 (iso.lt_iff_lt.mpr hab)
        have map_ne : a ≠ i' ∨ b ≠ j' ∨ c ≠ 0 → (iso a).1 ≠ i ∨ (iso b).1 ≠ j ∨ c ≠ 0 :=
          Or.imp (hi_ne a).mpr (Or.imp_left (hj_ne b).mpr)
        have map_ne1 : a ≠ i' ∨ b ≠ j' ∨ c ≠ 1 → (iso a).1 ≠ i ∨ (iso b).1 ≠ j ∨ c ≠ 1 :=
          Or.imp (hi_ne a).mpr (Or.imp_left (hj_ne b).mpr)
        exact ⟨fun h ↦ hp.1 (map_ne h), fun h ↦ hp.2.1 (map_ne1 h), hp.2.2.1, hp.2.2.2⟩
      · rcases lt_or_gt_of_ne (iso r).2 with hlt | hlt
        · exact fun h ↦ (hx.2.2 (iso r).1 k hlt).2.2.2 (by dsimp only [y] at h; rwa [hxk])
        · exact fun h ↦ (hx.2.2 k (iso r).1 hlt).2.2.2 (by dsimp only [y] at h; rwa [hxk, add_comm])
      · exact fun hkr h ↦ (hx.2.2 k (iso r).1 ((finRemoveOrderIso_gt_iff k r).mpr hkr)).2.1
          (Or.inl hki) (by dsimp only [y] at h; rwa [hxk])
    invFun := fun ⟨y, hyij, hy1, hypair, hyh⟩ ↦ by
      let x : Fin m → ZMod q := fun s ↦ if h : s = k then halfMod q else y (iso.symm ⟨s, h⟩)
      have hxs (r : Fin (m - 1)) : x (iso r).1 = y r := by
        simp only [x, (iso r).2, ↓reduceDIte, Subtype.coe_eta, iso.symm_apply_apply]
      have hxk : x k = halfMod q := by simp [x]
      have hk2 : 2 * halfMod q = 0 := by
        rw [halfMod_def]; exact (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl)
      have hnz (r) : y r - halfMod q ≠ 0 :=
        fun h ↦ (hy1 r).2.2 (by rw [sub_eq_zero.mp h]; exact hk2)
      have hadd0 (r) : y r + halfMod q ≠ 0 := fun h ↦
        (hy1 r).2.2 (by rw [eq_neg_of_add_eq_zero_left h, neg_halfMod he (by omega)]; exact hk2)
      refine ⟨x, (mem_modHypRestrictionSet_shiTypeB_diffHyp_iff hij hc x).mpr
          ⟨by rw [← hisoi, ← hisoj, hxs i', hxs j', hyij], fun s ↦ ?_, fun a b hab ↦ ?_⟩, hxk⟩
      · by_cases hsk : s = k
        · subst s; rw [hxk]; exact ⟨halfMod_ne_zero he (by omega), halfMod_ne_one he (by omega)⟩
        · simp only [x, hsk, ↓reduceDIte]; exact ⟨(hy1 _).1, (hy1 _).2.1⟩
      · by_cases hak : a = k
        · subst a; let r := iso.symm ⟨b, hab.ne'⟩
          have hrb : (iso r).1 = b := congrArg Subtype.val (iso.apply_symm_apply ⟨b, hab.ne'⟩)
          rw [hxk, ← hrb, hxs]
          exact ⟨fun _ h ↦ hnz r (by rw [sub_eq_zero.mp h, sub_self]),
            fun _ ↦ (hyh trivial r).2 ((finRemoveOrderIso_gt_iff k r).mp (hrb ▸ hab)),
            by rw [add_comm]; exact hadd0 r, by rw [add_comm]; exact (hyh trivial r).1⟩
        · by_cases hbk : b = k
          · subst b; let r := iso.symm ⟨a, hak⟩
            have hra : (iso r).1 = a := congrArg Subtype.val (iso.apply_symm_apply ⟨a, hak⟩)
            rw [hxk, ← hra, hxs]
            exact ⟨fun _ ↦ hnz r,
              fun _ ↦ by rw [sub_eq_add_neg, neg_halfMod he (by omega)]; exact (hyh trivial r).1,
              hadd0 r, (hyh trivial r).1⟩
          · let a' := iso.symm ⟨a, hak⟩; let b' := iso.symm ⟨b, hbk⟩
            have hp := hypair a' b' (iso.symm.lt_iff_lt.mpr hab)
            have ha'v : (iso a').1 = a := congrArg Subtype.val (iso.apply_symm_apply ⟨a, hak⟩)
            have hb'v : (iso b').1 = b := congrArg Subtype.val (iso.apply_symm_apply ⟨b, hbk⟩)
            have map_ne : a ≠ i ∨ b ≠ j ∨ c ≠ 0 → a' ≠ i' ∨ b' ≠ j' ∨ c ≠ 0 :=
              Or.imp (fun h ↦ (hi_ne a').mp (ha'v ▸ h))
                (Or.imp_left fun h ↦ (hj_ne b').mp (hb'v ▸ h))
            have map_ne1 : a ≠ i ∨ b ≠ j ∨ c ≠ 1 → a' ≠ i' ∨ b' ≠ j' ∨ c ≠ 1 :=
              Or.imp (fun h ↦ (hi_ne a').mp (ha'v ▸ h))
                (Or.imp_left fun h ↦ (hj_ne b').mp (hb'v ▸ h))
            simp only [x, hak, hbk, ↓reduceDIte]
            exact ⟨fun h ↦ hp.1 (map_ne h), fun h ↦ hp.2.1 (map_ne1 h), hp.2.2.1, hp.2.2.2⟩
    left_inv := fun ⟨x, _, hxk⟩ ↦ by
      apply Subtype.ext; funext s; dsimp only; split_ifs with h
      · exact h ▸ hxk.symm
      · exact congrArg x (congrArg Subtype.val (iso.apply_symm_apply ⟨s, h⟩))
    right_inv := fun ⟨y, _, _, _, _⟩ ↦ by
      apply Subtype.ext; funext r; dsimp only
      simp only [(iso r).2, ↓reduceDIte, Subtype.coe_eta, iso.symm_apply_apply] }

private noncomputable def card_shiTypeB_diffHyp_no_halfMod_equiv {m q : ℕ} {i j : Fin m}
    (hij : i < j) {c : ℤ} (hc : c = 0 ∨ c = 1) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j c) q ∧ ∀ s, 2 * x s ≠ 0} ≃
    DiffCoreSet m q i j c False (fun _ ↦ False) :=
  have hiff (x : Fin m → ZMod q) := mem_modHypRestrictionSet_shiTypeB_diffHyp_iff hij hc x
  { toFun := fun ⟨x, hxR, h2⟩ ↦
      have hx := (hiff x).mp hxR
      ⟨x, hx.1, fun s ↦ ⟨(hx.2.1 s).1, (hx.2.1 s).2, h2 s⟩, hx.2.2, fun h ↦ h.elim⟩
    invFun := fun ⟨y, hyij, hy1, hypair, _⟩ ↦
      ⟨y, (hiff y).mpr ⟨hyij, fun s ↦ ⟨(hy1 s).1, (hy1 s).2.1⟩, hypair⟩, fun s ↦ (hy1 s).2.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma card_shiTypeB_diffHyp_odd_eq {m q : ℕ} {i j : Fin m} (hij : i < j)
    {c : ℤ} (hc : c = 0 ∨ c = 1) (ho : Odd q) :
    Nat.card (modHypRestrictionSet (shiTypeB m) (diffHyp i j c) q) =
      Nat.card (DiffCoreSet m q i j c False (fun _ ↦ False)) := by
  have hiff (x : Fin m → ZMod q) := mem_modHypRestrictionSet_shiTypeB_diffHyp_iff hij hc x
  have heqv : modHypRestrictionSet (shiTypeB m) (diffHyp i j c) q ≃
      {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j c) q ∧ ∀ s, 2 * x s ≠ 0} :=
    { toFun := fun ⟨x, hxR⟩ ↦ ⟨x, hxR, fun s h2 ↦
        (((hiff x).mp hxR).2.1 s).1 ((two_mul_eq_zero_iff_odd ho).mp h2)⟩
      invFun := fun ⟨x, hxR, _⟩ ↦ ⟨x, hxR⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact Nat.card_congr (heqv.trans (card_shiTypeB_diffHyp_no_halfMod_equiv hij hc))

private lemma card_shiTypeB_diffHyp_even_no_halfMod_eq {m q : ℕ} {i j : Fin m} (hij : i < j)
    {c : ℤ} (hc : c = 0 ∨ c = 1) (he : Even q) (hq2 : 2 ≤ q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j c) q ∧ ∀ r, x r ≠ halfMod q} =
      Nat.card (DiffCoreSet m q i j c False (fun _ ↦ False)) := by
  have hiff (x : Fin m → ZMod q) := mem_modHypRestrictionSet_shiTypeB_diffHyp_iff hij hc x
  have heqv : {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j c) q ∧ ∀ r, x r ≠ halfMod q} ≃
      {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j c) q ∧ ∀ s, 2 * x s ≠ 0} :=
    { toFun := fun ⟨x, hxR, hnh⟩ ↦ ⟨x, hxR, fun r h2 ↦ by
        have h2' := (two_mul_eq_zero_iff_even he hq2).mp h2
        rw [← halfMod_def] at h2'
        exact h2'.elim (((hiff x).mp hxR).2.1 r).1 (hnh r)⟩
      invFun := fun ⟨x, hxR, h2⟩ ↦ ⟨x, hxR, fun r hh ↦
        h2 r (by rw [hh, halfMod_def]; exact (two_mul_eq_zero_iff_even he hq2).mpr (Or.inr rfl))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact Nat.card_congr (heqv.trans (card_shiTypeB_diffHyp_no_halfMod_equiv hij hc))

/-! ### 2. Restriction and deletion on `{x_i - x_j = 0}` -/

private lemma natCard_diffHyp_zero_core {n q : ℕ} {i j : Fin n} (hij : i < j)
    (hq : 2 * n + 1 ≤ q) (cHalf : Prop) [Decidable cHalf]
    (hcHalf : cHalf → Even q ∧ 2 * n + 3 ≤ q)
    (P_T : Fin n → Prop) [DecidablePred P_T] (hPT_up : ∀ a b : Fin n, P_T a → a ≤ b → P_T b) :
    Nat.card (DiffCoreSet n q i j 0 cHalf P_T) =
      if Odd q then
        (q - 2 * n + 1) ^ (j.1 - i.1 - 1) * (q - 2 * n + 2) ^ (n - (j.1 + 1)) *
          ((q - 2 * n + 2) ^ (i.1 + 1) - (q - 2 * n + 1) ^ i.1)
      else
        (q - 2 * n + 1 - (if cHalf then 1 else 0) - (if cHalf ∧ P_T j then 1 else 0)) *
          ∏ s : {s : Fin n // s ≠ i ∧ s ≠ j},
            (q - 2 * n + 1 - (if cHalf then 1 else 0) -
              (if cHalf ∧ P_T s.1 then 1 else 0) - (if i < s.1 ∧ s.1 < j then 1 else 0)) := by
  classical
  have hn2 : 2 ≤ n := by have := hij; have := j.2; omega
  have hq5 : 5 ≤ q := by omega
  have hq0 : 0 < q := by omega
  let α := {s : Fin n // s ≠ j}
  let i₀ : α := ⟨i, hij.ne⟩
  have hcardα : Fintype.card α = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let M := (q - 1) / 2
  have hL : Fintype.card α ≤ M := by rw [hcardα]; omega
  let K := M - Fintype.card α
  let ColCond (f : {f : α → Fin M × Bool // IsValidColConfig M f}) : Prop :=
    (∀ a : α, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
    (Odd q → ¬ ((f.1 i₀).1.1 = M - 1 ∧ (f.1 i₀).2 = false)) ∧
    (cHalf → ∀ a : α, ¬ ((f.1 a).1.1 = M - 1 ∧ (f.1 a).2 = false)) ∧
    (cHalf → ∀ a : α, P_T a.1 → ¬ ((f.1 a).1.1 = M - 1 ∧ (f.1 a).2 = true)) ∧
    (cHalf → P_T j → ¬ ((f.1 i₀).1.1 = M - 1 ∧ (f.1 i₀).2 = true)) ∧
    (∀ s : α, i < s.1 → s.1 < j → circleVal q (f.1 s) - circleVal q (f.1 i₀) ≠ 1)
  have e1 : DiffCoreSet n q i j 0 cHalf P_T ≃
      {f : {f : α → Fin M × Bool // IsValidColConfig M f} // ColCond f} :=
    { toFun := fun ⟨y, hyij, hy1, hypair, hyh⟩ ↦ by
        have hyij' : y i = y j := sub_eq_zero.mp (by simpa using hyij)
        let f : α → Fin M × Bool := fun a ↦ (circleEquiv q hq0).symm ⟨y a.1, (hy1 a.1).2.2⟩
        have hfval (a : α) : circleVal q (f a) = y a.1 := circleVal_symm hq0 _
        have hvalid : IsValidColConfig M f := by
          rw [isValidColConfig_iff_circleVal (by omega)]
          refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ by
            rw [hfval, hfval]; exact (hypair a.1 b.1 hab).2.1 (Or.inr (Or.inr one_ne_zero.symm))⟩
          rw [hfval, hfval]
          rcases lt_or_gt_of_ne (fun h ↦ hab (Subtype.ext h)) with hlt | hlt
          · have hp := hypair a.1 b.1 hlt
            exact ⟨sub_ne_zero.mp (hp.1 (Or.inr (Or.inl b.2))), hp.2.2.1, hp.2.2.2⟩
          · have hp := hypair b.1 a.1 hlt
            exact ⟨(sub_ne_zero.mp (hp.1 (Or.inr (Or.inl a.2)))).symm,
              by rw [add_comm]; exact hp.2.2.1, by rw [add_comm]; exact hp.2.2.2⟩
        refine ⟨⟨f, hvalid⟩, fun a h1 ↦ (hy1 a.1).2.1 ?_, fun ho hlast ↦ ?_,
            fun hc a hlast ↦ ?_, fun hc a hPa hlast ↦ ?_, fun hc hPj hlast ↦ ?_,
            fun s his hsj ↦ by
              rw [hfval, hfval, hyij']
              exact (hypair s.1 j hsj).2.1 (Or.inr (Or.inr one_ne_zero.symm))⟩
        · rw [← hfval a]; exact (circleVal_eq_one_iff (by omega)).mpr h1
        · exact (two_mul_ne_one_iff_last_false (by omega) (f i₀)).mp
            (by simpa [hfval, ← hyij', two_mul] using (hypair i j hij).2.2.2) ho hlast
        · exact ((circleVal_halfMod_conds (hcHalf hc).1 (by omega) (P := False)).mp
            ⟨by rw [hfval]; exact (hyh hc a.1).1, fun h ↦ h.elim⟩).1 hlast
        · exact ((circleVal_halfMod_conds (hcHalf hc).1 (by omega) (P := P_T a.1)).mp
            ⟨by rw [hfval]; exact (hyh hc a.1).1, fun h ↦ by rw [hfval]; exact (hyh hc a.1).2 h⟩).2
            hPa hlast
        · exact ((circleVal_halfMod_conds (hcHalf hc).1 (by omega) (P := P_T j)).mp
            ⟨by rw [hfval, hyij']; exact (hyh hc j).1,
             fun h ↦ by rw [hfval, hyij']; exact (hyh hc j).2 h⟩).2 hPj hlast
      invFun := fun f ↦ by
        let y : Fin n → ZMod q := fun s ↦
          if h : s = j then circleVal q (f.1.1 i₀) else circleVal q (f.1.1 ⟨s, h⟩)
        have hyα (a : α) : y a.1 = circleVal q (f.1.1 a) := by simp [y, a.2]
        have hyj : y j = circleVal q (f.1.1 i₀) := by simp [y]
        have hv := (isValidColConfig_iff_circleVal (by omega) f.1.1).mp f.1.2
        refine ⟨y, by rw [Int.cast_zero, sub_eq_zero, hyj]; exact hyα i₀,
          fun s ↦ ?_, fun a b hab ↦ ?_, fun hc s ↦ ?_⟩
        · by_cases hsj : s = j
          · subst s; rw [hyj]; exact (circleVal_typeB_conds (by omega) _).mpr (f.2.1 i₀)
          · rw [hyα ⟨s, hsj⟩]; exact (circleVal_typeB_conds (by omega) _).mpr (f.2.1 ⟨s, hsj⟩)
        · by_cases haj : a = j
          · subst a; have hbj : b ≠ j := hab.ne'
            have hbi : i₀ < (⟨b, hbj⟩ : α) := show i < b from lt_trans hij hab
            rw [hyj, hyα ⟨b, hbj⟩]; have hp := hv.1 i₀ ⟨b, hbj⟩ hbi.ne
            exact ⟨fun _ ↦ sub_ne_zero.mpr hp.1, fun _ ↦ hv.2 i₀ ⟨b, hbj⟩ hbi, hp.2.1, hp.2.2⟩
          · by_cases hbj : b = j
            · subst b; rw [hyα ⟨a, haj⟩, hyj]
              by_cases hai : a = i
              · subst a
                exact ⟨fun h ↦ (by simp at h : False).elim,
                  fun _ ↦ by rw [sub_self]; exact (zmod_one_ne_zero_of_two_le (by omega)).symm,
                  by rw [← two_mul]; exact two_mul_circleVal_ne_zero hq0 _,
                  by rw [← two_mul]; exact (two_mul_ne_one_iff_last_false (by omega) _).mpr f.2.2.1⟩
              · have hp := hv.1 ⟨a, haj⟩ i₀ (fun h ↦ hai (congrArg Subtype.val h))
                refine ⟨fun _ ↦ sub_ne_zero.mpr hp.1, fun _ ↦ ?_, hp.2.1, hp.2.2⟩
                exact (lt_or_gt_of_ne hai).elim (hv.2 ⟨a, haj⟩ i₀)
                  fun hlt ↦ f.2.2.2.2.2.2 ⟨a, haj⟩ hlt hab
            · rw [hyα ⟨a, haj⟩, hyα ⟨b, hbj⟩]
              have hp := hv.1 ⟨a, haj⟩ ⟨b, hbj⟩ (fun h ↦ hab.ne (congrArg Subtype.val h))
              exact ⟨fun _ ↦ sub_ne_zero.mpr hp.1, fun _ ↦ hv.2 ⟨a, haj⟩ ⟨b, hbj⟩ hab,
                hp.2.1, hp.2.2⟩
        · have he := (hcHalf hc).1
          by_cases hsj : s = j
          · subst s; rw [hyj]
            exact (circleVal_halfMod_conds he (by omega)).mpr ⟨f.2.2.2.1 hc i₀, f.2.2.2.2.2.1 hc⟩
          · rw [hyα ⟨s, hsj⟩]
            exact (circleVal_halfMod_conds he (by omega)).mpr
              ⟨f.2.2.2.1 hc ⟨s, hsj⟩, f.2.2.2.2.1 hc ⟨s, hsj⟩⟩
      left_inv := fun ⟨y, hyij, hy1, _, _⟩ ↦ by
        apply Subtype.ext; funext s; by_cases hsj : s = j
        · subst s; simp only [↓reduceDIte]
          exact (circleVal_symm hq0 (hy1 i).2.2).trans (sub_eq_zero.mp (by simpa using hyij))
        · simp only [hsj, ↓reduceDIte]; exact circleVal_symm hq0 (hy1 s).2.2
      right_inv := fun f ↦ by
        apply Subtype.ext; apply Subtype.ext; funext a; dsimp only
        have ha : a.1 ≠ j := a.2
        simp only [ha, ↓reduceDIte]
        exact circleEquiv_symm_val hq0 (f.1.1 a) _ }
  let b0 : Fin (K + 1) × Bool := (⟨0, by omega⟩, true)
  let bF : Fin (K + 1) × Bool := (Fin.last K, false)
  let bT : Fin (K + 1) × Bool := (Fin.last K, true)
  let BoxCond (box : α → Fin (K + 1) × Bool) : Prop :=
    (∀ a : α, box a ≠ b0) ∧ (Odd q → box i₀ = bF → ∃ s : α, s < i₀ ∧ box s = bF) ∧
    (cHalf → ∀ a : α, box a ≠ bF) ∧ (cHalf → ∀ a : α, P_T a.1 → box a ≠ bT) ∧
    (cHalf → P_T j → box i₀ ≠ bT) ∧ (∀ s : α, i < s.1 → s.1 < j → box s ≠ box i₀)
  have e2 : {f : {f : α → Fin M × Bool // IsValidColConfig M f} // ColCond f} ≃
      {box : α → Fin (K + 1) × Bool // BoxCond box} :=
    (boxEquiv hL).symm.subtypeEquiv fun f ↦ by
      set box := (boxEquiv hL).symm f; rw [← (boxEquiv hL).apply_symm_apply f]
      have h0 := boxEquiv_avoid_zero_true_iff hL box
      have hF := boxEquiv_col_last_false_iff hL (by omega) box i₀
      have hlast := boxEquiv_avoid_last_upper_iff hL (by omega) box (fun a : α ↦ P_T a.1)
        (fun _ _ hPa hab ↦ hPT_up _ _ hPa hab)
      have hmid := boxEquiv_sub_ne_one_iff (by omega) hL box i₀
        (fun s : α ↦ i < s.1 ∧ s.1 < j) (fun _ hs ↦ hs.1)
        (fun _ _ hu hic hcu ↦ ⟨hic, lt_trans hcu hu.2⟩)
      have hF' : (Odd q → ¬ (((boxEquiv hL box).1 i₀).1.1 = M - 1 ∧
          ((boxEquiv hL box).1 i₀).2 = false)) ↔
          (Odd q → box i₀ = bF → ∃ s : α, s < i₀ ∧ box s = bF) := by
        refine imp_congr_right fun _ ↦ ?_; rw [hF, not_and, not_forall]
        exact imp_congr_right fun _ ↦ exists_congr fun s ↦ by rw [not_imp, not_le, and_comm]
      dsimp only [ColCond, BoxCond]; refine and_congr h0 (and_congr hF' ⟨?_, ?_⟩)
      · rintro ⟨hF1, hT1, hTi, hm1⟩
        have hF' : cHalf → ∀ a : α, box a ≠ bF := fun hc ↦ (hlast.mp ⟨hF1 hc, hT1 hc⟩).1
        have hT' : cHalf → ∀ a : α, P_T a.1 → box a ≠ bT := fun hc ↦ (hlast.mp ⟨hF1 hc, hT1 hc⟩).2
        have hm' : ∀ s : α, i < s.1 → s.1 < j → box s ≠ box i₀ :=
          fun s his hsj ↦ hmid.mp (fun u hu ↦ hm1 u hu.1 hu.2) s ⟨his, hsj⟩
        refine ⟨hF', hT', fun hc hPj hi₀ ↦ ?_, hm'⟩
        obtain ⟨aMax, haMaxS, hmax⟩ := Finset.exists_max_image
          (Finset.univ.filter fun r : α ↦ box r = bT) id
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
        have haMax : box aMax = bT := (Finset.mem_filter.mp haMaxS).2
        have hle : i₀ ≤ aMax := hmax i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩)
        by_cases heq : aMax = i₀
        · exact hTi hc hPj ((boxEquiv_col_last_true_iff_of_no_last_false hL (by omega) box
            (hF' hc) i₀).mpr ⟨hi₀, fun r hr ↦ heq ▸ hmax r
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩)
        · exact hm' aMax (lt_of_le_of_ne hle fun h ↦ heq (Subtype.ext h.symm))
            (lt_of_le_of_ne (not_lt.mp fun hja ↦
              hT' hc aMax (hPT_up j aMax.1 hPj hja.le) haMax) aMax.2) (haMax.trans hi₀.symm)
      · rintro ⟨hF', hT', hTi, hm'⟩
        exact ⟨fun hc ↦ (hlast.mpr ⟨hF' hc, hT' hc⟩).1, fun hc ↦ (hlast.mpr ⟨hF' hc, hT' hc⟩).2,
          fun hc hPj hf ↦ hTi hc hPj ((boxEquiv_col_last_true_iff_of_no_last_false hL (by omega) box
            (hF' hc) i₀).mp hf).1,
          fun s his hsj ↦ hmid.mpr (fun u hu ↦ hm' u hu.1 hu.2) s ⟨his, hsj⟩⟩
  let U := {u : Fin (K + 1) × Bool // u ≠ b0 ∧ (cHalf → u ≠ bF)}
  let β := {s : Fin n // s ≠ i ∧ s ≠ j}
  have hb0F : b0 ≠ bF := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  have heqU : Nat.card U = 2 * (K + 1) - 1 - (if cHalf then 1 else 0) := by
    have heq : U ≃ {u : Fin (K + 1) × Bool // (True → u ≠ b0) ∧ (cHalf → u ≠ bF)} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp
    rw [Nat.card_congr heq, natCard_avoid2 True cHalf (fun _ _ ↦ hb0F),
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    simp only [ite_true]; omega
  let U₀ := {u : U // cHalf → P_T j → u.1 ≠ bT}
  let Fib (u₀ : U₀) (s : β) :=
    {u : U // (cHalf → P_T s.1 → u.1 ≠ bT) ∧ (i < s.1 → s.1 < j → u ≠ u₀.1)}
  let FiberPred (u₀ : U₀) (g : (s : β) → Fib u₀ s) : Prop :=
    Odd q → u₀.1.1 = bF → ∃ s : β, s.1 < i ∧ (g s).1.1 = bF
  have e3 : {box : α → Fin (K + 1) × Bool // BoxCond box} ≃
      Σ u₀ : U₀, {g : (s : β) → Fib u₀ s // FiberPred u₀ g} :=
    { toFun := fun ⟨box, h0, hF, hcF, hcT, hcTj, hmid⟩ ↦
        ⟨⟨⟨box i₀, h0 i₀, fun hc ↦ hcF hc i₀⟩, fun hc hPj heq ↦ hcTj hc hPj heq⟩,
          ⟨fun s ↦ ⟨⟨box ⟨s.1, s.2.2⟩, h0 ⟨s.1, s.2.2⟩, fun hc ↦ hcF hc ⟨s.1, s.2.2⟩⟩,
            fun hc hPs heq ↦ hcT hc ⟨s.1, s.2.2⟩ hPs heq,
            fun his hsj heq ↦ hmid ⟨s.1, s.2.2⟩ his hsj (congrArg Subtype.val heq)⟩,
          fun ho hu ↦ by
            obtain ⟨s, hsi, hsF⟩ := hF ho hu
            exact ⟨⟨s.1, (show s.1 < i from hsi).ne, s.2⟩, hsi, hsF⟩⟩⟩
      invFun := fun ⟨u₀, g, hP⟩ ↦
        ⟨fun a ↦ if h : a.1 = i then u₀.1.1 else (g ⟨a.1, h, a.2⟩).1.1,
         fun a ↦ by by_cases h : a.1 = i <;> simp only [h, ↓reduceDIte]
                    · exact u₀.1.2.1
                    · exact (g ⟨a.1, h, a.2⟩).1.2.1,
         fun ho hbi ↦ by
           obtain ⟨s, hsi, hsF⟩ := hP ho (by simpa [i₀] using hbi)
           exact ⟨⟨s.1, s.2.2⟩, hsi, by simp only [s.2.1, ↓reduceDIte]; exact hsF⟩,
         fun hc a ↦ by by_cases h : a.1 = i <;> simp only [h, ↓reduceDIte]
                       · exact u₀.1.2.2 hc
                       · exact (g ⟨a.1, h, a.2⟩).1.2.2 hc,
         fun hc a hPa ↦ by
           by_cases h : a.1 = i <;> simp only [h, ↓reduceDIte]
           · exact u₀.2 hc (hPT_up i j (h ▸ hPa) hij.le)
           · exact (g ⟨a.1, h, a.2⟩).2.1 hc hPa,
         fun hc hPj ↦ by simp only [i₀, ↓reduceDIte]; exact u₀.2 hc hPj,
         fun s his hsj heq ↦ by
           have hne : s.1 ≠ i := his.ne'; simp only [hne, ↓reduceDIte, i₀] at heq
           exact (g ⟨s.1, hne, s.2⟩).2.2 his hsj (Subtype.ext heq)⟩
      left_inv := fun ⟨box, _, _, _, _, _, _⟩ ↦ by
        apply Subtype.ext; funext a; by_cases h : a.1 = i <;> simp only [h, ↓reduceDIte]
        · exact congrArg box (Subtype.ext h.symm)
        · exact congrArg box (Subtype.ext rfl)
      right_inv := fun ⟨u₀, g, _⟩ ↦ sigma_subtype_pi_ext (P := fun (u₀ : U₀) (s : β) (u : U) ↦
          (cHalf → P_T s.1 → u.1 ≠ bT) ∧ (i < s.1 → s.1 < j → u ≠ u₀.1)) (Q := FiberPred)
          (Subtype.ext (Subtype.ext (by simp [i₀]))) fun s ↦ by
          dsimp only; simp only [s.2.1, ↓reduceDIte]; rfl }
  have hbT0 : bT ≠ b0 := fun h ↦ by
    have hv := congrArg (fun p ↦ p.1.1) h; simp only [bT, b0, Fin.val_last] at hv
    have : 1 ≤ K := by rcases Nat.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
      dsimp only [K, M] <;> rw [hcardα] <;> omega
    omega
  have hbTF : bT ≠ bF := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  rw [Nat.card_congr (e1.trans (e2.trans e3))]
  by_cases ho : Odd q
  · have hnc : ¬ cHalf := fun hc ↦ Nat.not_even_iff_odd.mpr ho (hcHalf hc).1
    have hKeq : 2 * (K + 1) = q - 2 * n + 3 := by
      rcases ho with ⟨t, rfl⟩; dsimp only [K, M]; rw [hcardα]; omega
    have hUcard : Nat.card U = q - 2 * n + 2 := by
      rw [heqU, hKeq, ite_eq_right_iff.mpr fun h ↦ absurd h hnc]; omega
    let u₀F : U₀ := ⟨⟨bF, hb0F.symm, fun hc ↦ (hnc hc).elim⟩, fun hc ↦ (hnc hc).elim⟩
    have heU0 : U₀ ≃ U :=
      { toFun := Subtype.val, invFun := fun u ↦ ⟨u, fun hc ↦ (hnc hc).elim⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hGcard (u₀ : U₀) : Nat.card ((s : β) → Fib u₀ s) =
        (q - 2 * n + 2) ^ i.1 * (q - 2 * n + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * n + 2) ^ (n - (j.1 + 1)) := by
      rw [Nat.card_pi]
      refine shiPair_prod_three_regions hij _ _ _ _
        (fun s hsi ↦ by
          have he : Fib u₀ s ≃ U :=
            { toFun := Subtype.val, invFun := fun u ↦ ⟨u, fun hc ↦ (hnc hc).elim,
                fun his _ ↦ (lt_asymm hsi his).elim⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          rw [Nat.card_congr he, hUcard])
        (fun s his hsj ↦ by
          have he : Fib u₀ s ≃ {u : U // True → u ≠ u₀.1} :=
            Equiv.subtypeEquivRight fun _ ↦ by simp [hnc, his, hsj]
          rw [Nat.card_congr he, natCard_avoid1 True, hUcard]; simp)
        (fun s hjs ↦ by
          have he : Fib u₀ s ≃ U :=
            { toFun := Subtype.val, invFun := fun u ↦ ⟨u, fun hc ↦ (hnc hc).elim,
                fun _ hsj ↦ (lt_asymm hjs hsj).elim⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          rw [Nat.card_congr he, hUcard])
    have hcompl : Nat.card {g : (s : β) → Fib u₀F s // ∀ s : β, s.1 < i → (g s).1.1 ≠ bF} =
        (q - 2 * n + 1) ^ i.1 * (q - 2 * n + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * n + 2) ^ (n - (j.1 + 1)) := by
      let uF : U := ⟨bF, hb0F.symm, fun hc ↦ (hnc hc).elim⟩
      have heqv : {g : (s : β) → Fib u₀F s // ∀ s : β, s.1 < i → (g s).1.1 ≠ bF} ≃
          ((s : β) → {u : U // ((i < s.1 ∧ s.1 < j) ∨ s.1 < i) → u ≠ uF}) :=
        { toFun := fun ⟨g, hg⟩ s ↦ ⟨(g s).1, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ (g s).2.2 h1 h2)
            (fun h1 heq ↦ hg s h1 (congrArg Subtype.val heq))⟩
          invFun := fun g ↦ ⟨fun s ↦ ⟨(g s).1, fun hc ↦ (hnc hc).elim,
              fun h1 h2 ↦ (g s).2 (Or.inl ⟨h1, h2⟩)⟩,
            fun s h1 heq ↦ (g s).2 (Or.inr h1) (Subtype.ext heq)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr heqv, Nat.card_pi]
      refine shiPair_prod_three_regions hij _ _ _ _
        (fun s h ↦ by rw [natCard_avoid1, hUcard]; simp [h])
        (fun s h1 h2 ↦ by rw [natCard_avoid1, hUcard]; simp [h1, h2])
        (fun s h ↦ by
          rw [natCard_avoid1, hUcard]
          simp [not_lt.mpr h.le, not_lt.mpr (lt_trans hij h).le])
    have hequF : Nat.card {g // FiberPred u₀F g} =
        ((q - 2 * n + 2) ^ i.1 - (q - 2 * n + 1) ^ i.1) *
          (q - 2 * n + 1) ^ (j.1 - i.1 - 1) * (q - 2 * n + 2) ^ (n - (j.1 + 1)) := by
      have := Fintype.ofFinite ((s : β) → Fib u₀F s)
      have he : {g // FiberPred u₀F g} ≃
          {g : (s : β) → Fib u₀F s // ¬ ∀ s : β, s.1 < i → (g s).1.1 ≠ bF} :=
        Equiv.subtypeEquivRight fun _ ↦ by simp [FiberPred, ho, u₀F]
      rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hGcard, hcompl,
        mul_assoc ((q - 2 * n + 2) ^ i.1), mul_assoc ((q - 2 * n + 1) ^ i.1),
        ← Nat.sub_mul, ← mul_assoc]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ho h, natCard_sigma_add_compl u₀F fun u₀ hne ↦ by
        have he : {g // FiberPred u₀ g} ≃ ((s : β) → Fib u₀ s) :=
          { toFun := Subtype.val
            invFun := fun g ↦ ⟨g, fun _ hu ↦ (hne (Subtype.ext (Subtype.ext hu))).elim⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr he, hGcard]]
    rw [Nat.card_congr heU0, hUcard, hequF, show q - 2 * n + 2 - 1 = q - 2 * n + 1 by omega]
    set T := q - 2 * n
    have hcomb : ((T + 2) ^ i.1 - (T + 1) ^ i.1) + (T + 1) * (T + 2) ^ i.1 =
        (T + 2) ^ (i.1 + 1) - (T + 1) ^ i.1 := by
      rw [← Nat.sub_add_comm (Nat.pow_le_pow_left (by omega) _), pow_succ]; ring_nf
    calc ((T + 2) ^ i.1 - (T + 1) ^ i.1) * (T + 1) ^ (j.1 - i.1 - 1) * (T + 2) ^ (n - (j.1 + 1)) +
          (T + 1) * ((T + 2) ^ i.1 * (T + 1) ^ (j.1 - i.1 - 1) * (T + 2) ^ (n - (j.1 + 1)))
        = (((T + 2) ^ i.1 - (T + 1) ^ i.1) + (T + 1) * (T + 2) ^ i.1) *
            ((T + 1) ^ (j.1 - i.1 - 1) * (T + 2) ^ (n - (j.1 + 1))) := by ring
      _ = (T + 1) ^ (j.1 - i.1 - 1) * (T + 2) ^ (n - (j.1 + 1)) *
            ((T + 2) ^ (i.1 + 1) - (T + 1) ^ i.1) := by rw [hcomb]; ring
  · have he : Even q := Nat.not_odd_iff_even.mp ho
    have hKeq : 2 * (K + 1) = q - 2 * n + 2 := by
      rcases he with ⟨t, rfl⟩; dsimp only [K, M]; rw [hcardα]; omega
    have hUcard : Nat.card U = q - 2 * n + 1 - (if cHalf then 1 else 0) := by
      rw [heqU, hKeq]; omega
    let uT : U := ⟨bT, hbT0, fun _ ↦ hbTF⟩
    have hU₀ : Nat.card U₀ =
        q - 2 * n + 1 - (if cHalf then 1 else 0) - (if cHalf ∧ P_T j then 1 else 0) := by
      have he : U₀ ≃ {u : U // cHalf ∧ P_T j → u ≠ uT} :=
        Equiv.subtypeEquivRight fun u ↦ by
          simpa only [and_imp, ne_eq] using
            (show (cHalf → P_T j → u.1 ≠ bT) ↔ cHalf → P_T j → u ≠ uT by
              refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
              exact ⟨fun h heq ↦ h (congrArg Subtype.val heq), fun h heq ↦ h (Subtype.ext heq)⟩)
      rw [Nat.card_congr he, natCard_avoid1 (cHalf ∧ P_T j), hUcard]
    have hfib (u₀ : U₀) :
        Nat.card {g : (s : β) → Fib u₀ s // FiberPred u₀ g} =
          ∏ s : β, (q - 2 * n + 1 - (if cHalf then 1 else 0) -
            (if cHalf ∧ P_T s.1 then 1 else 0) - (if i < s.1 ∧ s.1 < j then 1 else 0)) := by
      have he1 : {g // FiberPred u₀ g} ≃
          ((s : β) → {u : U // (cHalf ∧ P_T s.1 → u ≠ uT) ∧ (i < s.1 ∧ s.1 < j → u ≠ u₀.1)}) :=
        { toFun := fun ⟨g, _⟩ s ↦ ⟨(g s).1, fun ⟨hc, hP⟩ heq ↦
            (g s).2.1 hc hP (congrArg Subtype.val heq), fun ⟨h1, h2⟩ ↦ (g s).2.2 h1 h2⟩
          invFun := fun g ↦ ⟨fun s ↦ ⟨(g s).1, fun hc hP heq ↦ (g s).2.1 ⟨hc, hP⟩ (Subtype.ext heq),
              fun h1 h2 ↦ (g s).2.2 ⟨h1, h2⟩⟩, fun hodd ↦ (ho hodd).elim⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr he1, Nat.card_pi]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [natCard_avoid2 (u₁ := uT) (u₂ := u₀.1) (cHalf ∧ P_T s.1) (i < s.1 ∧ s.1 < j)
          (fun ⟨hc, hPs⟩ ⟨_, hsj⟩ ↦
            Subtype.ext_iff.not.mpr (u₀.2 hc (hPT_up s.1 j hPs hsj.le)).symm),
        hUcard]
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ho, natCard_sigma_const hfib, hU₀]

private lemma card_shiTypeB_diffHyp_zero_at_halfMod {m q : ℕ} {i j k : Fin m} (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) (hq : 2 * m + 1 ≤ q) (he : Even q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 0) q ∧ x k = halfMod q} =
      if k < i then
        (q - 2 * m) ^ (j.1 - i.1 - 1) * (q - 2 * m + 1) ^ (m - j.1 + i.1 - 1 - k.1) *
          (q - 2 * m + 2) ^ k.1
      else if k < j then
        (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 1) ^ (m - j.1 + k.1 - i.1 - 1) *
          (q - 2 * m) ^ (j.1 - k.1 - 1)
      else
        (q - 2 * m + 1) ^ (j.1 - i.1 - 1) * (q - 2 * m + 2) ^ i.1 *
          ((q - 2 * m + 2) ^ (k.1 - j.1) * (q - 2 * m + 1) ^ (m - (k.1 + 1))) := by
  classical
  have hm3 := three_le_of_distinct hij hki hkj
  let iso := finRemoveOrderIso k
  let i' := iso.symm ⟨i, hki.symm⟩; let j' := iso.symm ⟨j, hkj.symm⟩
  have hij' : i' < j' := iso.symm.lt_iff_lt.mpr hij
  have hisoi : (iso i').1 = i := congrArg Subtype.val (iso.apply_symm_apply ⟨i, hki.symm⟩)
  have hisoj : (iso j').1 = j := congrArg Subtype.val (iso.apply_symm_apply ⟨j, hkj.symm⟩)
  rw [Nat.card_congr (removeCoord_diffHyp_at_halfMod_equiv hij hki hkj hq he (Or.inl rfl)),
    natCard_diffHyp_zero_core hij' (by omega) True (fun _ ↦ ⟨he, by omega⟩)
      (fun r : Fin (m - 1) ↦ k.1 ≤ r.1) (fun _ _ ha hab ↦ le_trans ha hab),
    ite_eq_right_iff.mpr fun ho ↦ absurd he (Nat.not_even_iff_odd.mpr ho)]
  simp only [↓reduceIte, true_and, show q - 2 * (m - 1) + 1 - 1 = q - 2 * m + 2 by omega]
  have hi'v : i'.1 = if i.1 < k.1 then i.1 else i.1 - 1 := by
    have hv := finRemoveOrderIso_val k i'; rw [hisoi] at hv; split_ifs at hv ⊢ <;> omega
  have hj'v : j'.1 = if j.1 < k.1 then j.1 else j.1 - 1 := by
    have hv := finRemoveOrderIso_val k j'; rw [hisoj] at hv; split_ifs at hv ⊢ <;> omega
  have hPj_iff : k.1 ≤ j'.1 ↔ k < j := by
    rw [← finRemoveOrderIso_gt_iff k j']; exact iff_of_eq (congrArg (k < ·) hisoj)
  rw [prod_filter_split_cut hij' k.1 (q - 2 * m + 2) (q - 2 * m + 1) (q - 2 * m + 1) (q - 2 * m)
    (q - 2 * m + 2) (q - 2 * m + 1) _
    (fun s hsi hsk ↦ by simp [not_le.mpr hsk, not_lt.mpr hsi.le])
    (fun s hsi hks ↦ by simp [hks, not_lt.mpr hsi.le])
    (fun _ his hsj hsk ↦ by simp [not_le.mpr hsk, his, hsj])
    (fun _ his hsj hks ↦ by simp [hks, his, hsj])
    (fun s hjs hsk ↦ by simp [not_le.mpr hsk, not_lt.mpr hjs.le])
    (fun s hjs hks ↦ by simp [hks, not_lt.mpr hjs.le])]
  by_cases hki_lt : k < i
  · have hkj_lt : k < j := lt_trans hki_lt hij
    have hi'eq : i'.1 = i.1 - 1 := by rw [hi'v]; split_ifs <;> omega
    have hj'eq : j'.1 = j.1 - 1 := by rw [hj'v]; split_ifs <;> omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hki_lt h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (hPj_iff.mpr hkj_lt) h), hi'eq, hj'eq]
    have hexp : 1 + (i.1 - 1 - k.1) + (m - (j.1 + 1)) = m - j.1 + i.1 - 1 - k.1 := by
      have := hki_lt; have := hij; have := j.2; omega
    rw [show min (i.1 - 1) k.1 = k.1 by have := hki_lt; omega,
      show min (j.1 - 1) k.1 - (i.1 - 1 + 1) = 0 by have := hki_lt; have := hij; omega,
      show j.1 - 1 - max (i.1 - 1 + 1) k.1 = j.1 - i.1 - 1 by have := hki_lt; have := hij; omega,
      show min (m - 1) k.1 - (j.1 - 1 + 1) = 0 by have := hkj_lt; have := j.2; omega,
      show m - 1 - max (j.1 - 1 + 1) k.1 = m - (j.1 + 1) by have := hkj_lt; have := j.2; omega,
      ← hexp]; simp [pow_add]; ring
  · have hik_lt : i < k := lt_of_le_of_ne (not_lt.mp hki_lt) hki.symm
    have hi'eq : i'.1 = i.1 := by rw [hi'v]; split_ifs <;> omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki_lt)]
    by_cases hkj_lt : k < j
    · have hj'eq : j'.1 = j.1 - 1 := by rw [hj'v]; split_ifs <;> omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkj_lt h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hPj_iff.mpr hkj_lt) h), hi'eq, hj'eq]
      have hexp : 1 + (k.1 - i.1 - 1) + (m - (j.1 + 1)) = m - j.1 + k.1 - i.1 - 1 := by
        have := hik_lt; have := hkj_lt; have := j.2; omega
      rw [show min i.1 k.1 = i.1 by have := hik_lt; omega,
        show i.1 - k.1 = 0 by have := hik_lt; omega,
        show min (j.1 - 1) k.1 - (i.1 + 1) = k.1 - i.1 - 1 by have := hik_lt; have := hkj_lt; omega,
        show j.1 - 1 - max (i.1 + 1) k.1 = j.1 - k.1 - 1 by have := hik_lt; have := hkj_lt; omega,
        show min (m - 1) k.1 - (j.1 - 1 + 1) = 0 by have := hkj_lt; have := j.2; omega,
        show m - 1 - max (j.1 - 1 + 1) k.1 = m - (j.1 + 1) by have := hkj_lt; have := j.2; omega,
        ← hexp]; simp [pow_add]; ring
    · have hjk_lt : j < k := lt_of_le_of_ne (not_lt.mp hkj_lt) hkj.symm
      have hj'eq : j'.1 = j.1 := by rw [hj'v]; split_ifs <;> omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj_lt),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hPj_iff.mp h) hkj_lt), hi'eq, hj'eq]
      have hexp : 1 + (k.1 - j.1 - 1) = k.1 - j.1 := by have := hjk_lt; omega
      rw [show min i.1 k.1 = i.1 by have := lt_trans hij hjk_lt; omega,
        show i.1 - k.1 = 0 by have := lt_trans hij hjk_lt; omega,
        show min j.1 k.1 - (i.1 + 1) = j.1 - i.1 - 1 by have := hjk_lt; omega,
        show j.1 - max (i.1 + 1) k.1 = 0 by have := hjk_lt; omega,
        show min (m - 1) k.1 - (j.1 + 1) = k.1 - j.1 - 1 by have := hjk_lt; have := k.2; omega,
        show m - 1 - max (j.1 + 1) k.1 = m - (k.1 + 1) by have := hjk_lt; have := k.2; omega,
        ← hexp]; simp [pow_add]; ring

/-- Characteristic quasi-polynomial of the type `B` Shi arrangement restricted to `{x_i - x_j = 0}`
for `i < j` and `q ≥ 2 m + 1`. -/
theorem resCharQuasiPoly_shiTypeB_diffHyp_zero {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeB m) (diffHyp i j 0) q =
      if Odd q then
        (q - 2 * m + 1) ^ (j.1 - i.1 - 1) * (q - 2 * m + 2) ^ (m - (j.1 + 1)) *
          ((q - 2 * m + 2) ^ (i.1 + 1) - (q - 2 * m + 1) ^ i.1)
      else
        (q - 2 * m + 1) ^ (j.1 - i.1 - 1) * (q - 2 * m + 2) ^ i.1 *
          ((q - 2 * m + 2) ^ (m - j.1) - (q - 2 * m + 1) ^ (m - (j.1 + 1))) := by
  classical
  have hq0 : 0 < q := by omega
  rw [resCharQuasiPoly_def]
  by_cases ho : Odd q
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ho h,
      card_shiTypeB_diffHyp_odd_eq hij (Or.inl rfl) ho,
      natCard_diffHyp_zero_core hij hq False (fun h ↦ h.elim) (fun _ ↦ False) (fun _ _ h ↦ h.elim),
      ite_eq_left_iff.mpr fun h ↦ absurd ho h]
  · have he : Even q := Nat.not_odd_iff_even.mp ho
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ho]
    have hiff (x : Fin m → ZMod q) :=
      mem_modHypRestrictionSet_shiTypeB_diffHyp_iff hij (Or.inl rfl) x
    let U := Finset.univ.filter fun k : Fin m ↦ k ≠ i ∧ k ≠ j
    rw [natCard_split_halfMod hq0 (modHypRestrictionSet (shiTypeB m) (diffHyp i j 0) q) U
      (fun x hxR r hrU s hsU hxr hxs ↦ by
        by_contra hne; have hx := (hiff x).mp hxR
        have hri : r ≠ i := (Finset.mem_filter.mp hrU).2.1
        have hsi : s ≠ i := (Finset.mem_filter.mp hsU).2.1
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact (hx.2.2 r s hlt).1 (Or.inl hri) (by rw [hxr, hxs, sub_self])
        · exact (hx.2.2 s r hlt).1 (Or.inl hsi) (by rw [hxr, hxs, sub_self]))
      (fun x hxR r hxr ↦ by
        have hx := (hiff x).mp hxR
        have hxij : x i = x j := sub_eq_zero.mp (by simpa using hx.1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun hri ↦ (hx.2.2 i j hij).2.2.1
            (by rw [← hxij, ← hri, hxr, halfMod_add_self he (by omega)]),
          fun hrj ↦ (hx.2.2 i j hij).2.2.1
            (by rw [hxij, ← hrj, hxr, halfMod_add_self he (by omega)])⟩),
      card_shiTypeB_diffHyp_even_no_halfMod_eq hij (Or.inl rfl) he (by omega),
      natCard_diffHyp_zero_core hij hq False (fun h ↦ h.elim) (fun _ ↦ False) (fun _ _ h ↦ h.elim),
      ite_eq_right_iff.mpr fun h ↦ absurd h ho]
    simp only [↓reduceIte, false_and, Nat.sub_zero]
    rw [shiPair_prod_three_regions hij (q - 2 * m + 1) (q - 2 * m) (q - 2 * m + 1) _
      (fun s hsi ↦ by simp [not_lt.mpr hsi.le]) (fun s his hsj ↦ by simp [his, hsj])
      (fun s hjs ↦ by simp [not_lt.mpr hjs.le])]
    let f : Fin m → ℕ := fun k ↦ Nat.card {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeB m) (diffHyp i j 0) q ∧ x k = halfMod q}
    rw [show ∑ k ∈ U, f k = _ from sum_split_three_regions hij f]
    set T := q - 2 * m
    have h0_eq :
        (T + 1) * ((T + 1) ^ i.1 * T ^ (j.1 - i.1 - 1) * (T + 1) ^ (m - (j.1 + 1))) =
        (T + 1) ^ (m - j.1) * T ^ (j.1 - i.1 - 1) * (T + 1) ^ i.1 := by
      have hexp : m - j.1 = 1 + (m - (j.1 + 1)) := by have := j.2; omega
      rw [hexp, pow_add, pow_one]; ring
    have hS1 : (∑ t : Fin i.1, f ⟨t.1, by have := t.2; have := i.2; omega⟩) =
        (T + 1) ^ (m - j.1) * T ^ (j.1 - i.1 - 1) *
          ∑ t : Fin i.1, (T + 2) ^ t.1 * (T + 1) ^ (i.1 - 1 - t.1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hti : (⟨t.1, by have := t.2; have := i.2; omega⟩ : Fin m) < i := t.2
      dsimp only [f]
      rw [card_shiTypeB_diffHyp_zero_at_halfMod hij hti.ne (lt_trans hti hij).ne hq he,
        ite_eq_left_iff.mpr (fun h ↦ absurd hti h)]
      have hexp : m - j.1 + i.1 - 1 - t.1 = (m - j.1) + (i.1 - 1 - t.1) := by
        have := t.2; have := hij; have := j.2; omega
      dsimp only; rw [hexp, pow_add]; dsimp only [T]; ring
    have h12 :
        (T + 1) * ((T + 1) ^ i.1 * T ^ (j.1 - i.1 - 1) * (T + 1) ^ (m - (j.1 + 1))) +
        (∑ t : Fin i.1, f ⟨t.1, by have := t.2; have := i.2; omega⟩) =
        (T + 1) ^ (m - j.1) * (T + 2) ^ i.1 * T ^ (j.1 - i.1 - 1) := by
      rw [h0_eq, hS1, show (T + 1) ^ (m - j.1) * T ^ (j.1 - i.1 - 1) * (T + 1) ^ i.1 +
          (T + 1) ^ (m - j.1) * T ^ (j.1 - i.1 - 1) *
            ∑ t : Fin i.1, (T + 2) ^ t.1 * (T + 1) ^ (i.1 - 1 - t.1) =
          (T + 1) ^ (m - j.1) * T ^ (j.1 - i.1 - 1) *
            ((∑ t : Fin i.1, (T + 2) ^ t.1 * (T + 1) ^ (i.1 - 1 - t.1)) + (T + 1) ^ i.1) by
          ring,
        sum_geom_step (T + 1) i.1]; ring
    have hS2 : (∑ t : Fin (j.1 - i.1 - 1),
          f ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) =
        (T + 1) ^ (m - j.1) * (T + 2) ^ i.1 *
          ∑ t : Fin (j.1 - i.1 - 1), (T + 1) ^ t.1 * T ^ (j.1 - i.1 - 1 - 1 - t.1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hit : i < (⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩ : Fin m) :=
        Fin.lt_def.mpr (by dsimp only; omega)
      have htj : (⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩ : Fin m) < j :=
        Fin.lt_def.mpr (by dsimp only; have := t.2; omega)
      dsimp only [f]
      rw [card_shiTypeB_diffHyp_zero_at_halfMod hij hit.ne' htj.ne hq he,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hit.le)),
        ite_eq_left_iff.mpr (fun h ↦ absurd htj h)]
      have hexp1 : m - j.1 + (i.1 + 1 + t.1) - i.1 - 1 = (m - j.1) + t.1 := by have := j.2; omega
      have hexp2 : j.1 - (i.1 + 1 + t.1) - 1 = j.1 - i.1 - 1 - 1 - t.1 := by omega
      dsimp only; rw [hexp1, hexp2, pow_add]; dsimp only [T]; ring
    have h123 :
        (T + 1) * ((T + 1) ^ i.1 * T ^ (j.1 - i.1 - 1) * (T + 1) ^ (m - (j.1 + 1))) +
        (∑ t : Fin i.1, f ⟨t.1, by have := t.2; have := i.2; omega⟩) +
        (∑ t : Fin (j.1 - i.1 - 1), f ⟨i.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) =
        (T + 1) ^ (j.1 - i.1 - 1) * (T + 2) ^ i.1 * (T + 1) ^ (m - j.1) := by
      rw [h12, hS2, show (T + 1) ^ (m - j.1) * (T + 2) ^ i.1 * T ^ (j.1 - i.1 - 1) +
          (T + 1) ^ (m - j.1) * (T + 2) ^ i.1 *
            ∑ t : Fin (j.1 - i.1 - 1), (T + 1) ^ t.1 * T ^ (j.1 - i.1 - 1 - 1 - t.1) =
          (T + 1) ^ (m - j.1) * (T + 2) ^ i.1 *
            ((∑ t : Fin (j.1 - i.1 - 1), (T + 1) ^ t.1 * T ^ (j.1 - i.1 - 1 - 1 - t.1)) +
              T ^ (j.1 - i.1 - 1)) by ring,
        sum_geom_step T (j.1 - i.1 - 1)]; ring
    have hS3 : (∑ t : Fin (m - j.1 - 1),
          f ⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩) =
        (T + 1) ^ (j.1 - i.1 - 1) * (T + 2) ^ i.1 *
          ((T + 2) * ∑ t : Fin (m - j.1 - 1), (T + 2) ^ t.1 * (T + 1) ^ (m - j.1 - 2 - t.1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hjt : j < (⟨j.1 + 1 + t.1, by have := t.2; have := j.2; omega⟩ : Fin m) :=
        Fin.lt_def.mpr (by dsimp only; omega)
      dsimp only [f]
      rw [card_shiTypeB_diffHyp_zero_at_halfMod hij (lt_trans hij hjt).ne' hjt.ne' hq he,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (lt_trans hij hjt).le)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hjt.le))]
      have hexp1 : j.1 + 1 + t.1 - j.1 = t.1 + 1 := by omega
      have hexp2 : m - (j.1 + 1 + t.1 + 1) = m - j.1 - 2 - t.1 := by omega
      dsimp only; rw [hexp1, hexp2, pow_succ]; dsimp only [T]; ring
    rw [← add_assoc, ← add_assoc, h123, hS3, ← mul_add,
      sum_geom_step_tail T (m - j.1) (by have := j.2; omega),
      show m - j.1 - 1 = m - (j.1 + 1) by omega]

/-- Characteristic quasi-polynomial of the deletion `B_m \ {x_i - x_j = 0}` for `i < j` and
`q ≥ 2 m + 1`. -/
theorem charQuasiPoly_shiTypeB_erase_diffHyp_zero {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeB m).erase (diffHyp i j 0)) q =
      (q - 2 * m) ^ m + resCharQuasiPoly (shiTypeB m) (diffHyp i j 0) q := by
  have hmem : diffHyp i j 0 ∈ shiTypeB m :=
    mem_shiTypeB_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inl rfl⟩))
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hmem hH' hne) (by omega),
    charQuasiPoly_shiTypeB hq]

end Papers.arxiv_2509_02043
