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

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Coordinate Restrictions `{x_i = 0}` and `{x_i = 1}` of `shiTypeB`

Formalizes the single-coordinate restrictions and deletions of `shiTypeB m` on `{x_i = 0}` and
`{x_i = 1}` from `arXiv:2509.02043v3` (`main_ver2.tex` lines 199–222) under
standard Lean axioms. Note that `arXiv:2509.02043v3` (`main_ver2.tex:202`) already states the
exact formula `(T + 1)^(m - i) * (T + 2)^(i - 1)` (with 1-based index `i` and `T = q - 2 * m`,
written `(q - 2 * m + 1) ^ (m - (i.1 + 1)) * (q - 2 * m + 2) ^ i.1` in `Fin m`); the concrete
witness evaluations and `not_resCharQuasiPoly_shiTypeB_coordHyp_zero_pow_sub_one` verify
non-degeneracy and distinguish this exact formula from the unrefined `(T + 2)^(m - 1)` formula
of pre-v3 drafts.

## Main declarations

- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeB_coordHyp_zero`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeB_erase_coordHyp_zero`
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeB_coordHyp_zero_m2_q5`,
  `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeB_coordHyp_zero_m2_q5_ne`,
  `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeB_coordHyp_zero_m3_q7`,
  `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeB_coordHyp_zero_m3_q7_ne`,
  `Papers.arxiv_2509_02043.not_resCharQuasiPoly_shiTypeB_coordHyp_zero_pow_sub_one`
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeB_coordHyp_one`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeB_erase_coordHyp_one`
-/

public section

namespace Papers.arxiv_2509_02043

open Finset

/-! ### 1. Counting, telescoping, column-shift, and slice helpers -/

private lemma card_fin_ne {m : ℕ} (i : Fin m) :
    Fintype.card {s : Fin m // s ≠ i} = m - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

private lemma card_fin_ne_two {m : ℕ} {i k : Fin m} (hki : k ≠ i) :
    Fintype.card {s : Fin m // s ≠ i ∧ s ≠ k} = m - 2 := by
  have hs : (Finset.univ.filter fun s : Fin m ↦ s ≠ i ∧ s ≠ k) =
      Finset.univ \ ({i, k} : Finset (Fin m)) := by ext s; simp
  have hc := Finset.card_sdiff_add_card_eq_card (s := ({i, k} : Finset (Fin m)))
    (t := Finset.univ) (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hki.symm] at hc
  rw [Fintype.card_subtype, hs]; omega

private lemma card_subtype_fin_filter {m : ℕ} (P Q : Fin m → Prop) [DecidablePred P]
    [DecidablePred Q] (hQP : ∀ r, Q r → P r) :
    (Finset.univ.filter fun a : {s : Fin m // P s} ↦ Q a.1).card =
      (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun a _ ↦ a.1)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun r hr ↦ ?_
  have hQr := (Finset.mem_filter.mp hr).2
  exact ⟨⟨r, hQP r hQr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQr⟩, rfl⟩

private lemma card_pi_split_one {m : ℕ} (i : Fin m)
    {γ : Type*} [Fintype γ] (P : {s : Fin m // s ≠ i} → γ → Prop)
    [∀ a, DecidablePred (P a)] {c₁ c₂ : ℕ}
    (hc : ∀ a, (Finset.univ.filter fun b ↦ P a b).card = if a.1 < i then c₁ else c₂) :
    Nat.card {box : {s : Fin m // s ≠ i} → γ // ∀ a, P a (box a)} =
      c₁ ^ i.1 * c₂ ^ (m - (i.1 + 1)) := by
  rw [natCard_pi_pred P, Finset.prod_congr rfl fun a _ ↦ hc a,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun a : {s : Fin m // s ≠ i} ↦ a.1 < i).card = i.1 :=
    (card_subtype_fin_filter _ _ fun _ hr ↦ hr.ne).trans (card_fin_lt i)
  have h2 : (Finset.univ.filter fun a : {s : Fin m // s ≠ i} ↦ ¬ a.1 < i).card =
      m - (i.1 + 1) := by
    rw [show (Finset.univ.filter fun a : {s : Fin m // s ≠ i} ↦ ¬ a.1 < i) =
        Finset.univ.filter fun a : {s : Fin m // s ≠ i} ↦ i < a.1 by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) a.2.symm, not_lt_of_gt⟩]
    exact (card_subtype_fin_filter _ _ fun _ hr ↦ hr.ne').trans (card_fin_gt i)
  rw [h1, h2]

private lemma card_pi_split_two {m : ℕ} {i k : Fin m} (hki : k ≠ i)
    {γ : Type*} [Fintype γ] (P : {s : Fin m // s ≠ i ∧ s ≠ k} → γ → Prop)
    [∀ a, DecidablePred (P a)] {c₁ c₂ c₃ d₁ d₂ d₃ : ℕ}
    (hc : k < i → ∀ a, (Finset.univ.filter fun b ↦ P a b).card =
      if a.1 < k then c₁ else if a.1 < i then c₂ else c₃)
    (hd : i < k → ∀ a, (Finset.univ.filter fun b ↦ P a b).card =
      if a.1 < i then d₁ else if a.1 < k then d₂ else d₃) :
    Nat.card {box : {s : Fin m // s ≠ i ∧ s ≠ k} → γ // ∀ a, P a (box a)} =
      if k < i then c₁ ^ k.1 * c₂ ^ (i.1 - k.1 - 1) * c₃ ^ (m - (i.1 + 1))
      else d₁ ^ i.1 * d₂ ^ (k.1 - i.1 - 1) * d₃ ^ (m - (k.1 + 1)) := by
  have hsplit : ∀ {u v : Fin m} (huv : u < v)
      (hset : ∀ s : Fin m, (s ≠ i ∧ s ≠ k) ↔ (s ≠ u ∧ s ≠ v)) (x₁ x₂ x₃ : ℕ),
      (∏ a : {s : Fin m // s ≠ i ∧ s ≠ k}, if a.1 < u then x₁ else if a.1 < v then x₂ else x₃) =
        x₁ ^ u.1 * x₂ ^ (v.1 - u.1 - 1) * x₃ ^ (m - (v.1 + 1)) := by
    intro u v huv hset x₁ x₂ x₃
    rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.prod_const,
      Finset.filter_filter, Finset.filter_filter]
    have h1 : (Finset.univ.filter fun a : {s : Fin m // s ≠ i ∧ s ≠ k} ↦ a.1 < u).card = u.1 :=
      (card_subtype_fin_filter _ _ fun r hr ↦
        (hset r).mpr ⟨hr.ne, (lt_trans hr huv).ne⟩).trans (card_fin_lt u)
    have h2 : (Finset.univ.filter fun a : {s : Fin m // s ≠ i ∧ s ≠ k} ↦
        ¬ a.1 < u ∧ a.1 < v).card = v.1 - u.1 - 1 := by
      rw [show (Finset.univ.filter fun a : {s : Fin m // s ≠ i ∧ s ≠ k} ↦
            ¬ a.1 < u ∧ a.1 < v) =
          Finset.univ.filter fun a : {s : Fin m // s ≠ i ∧ s ≠ k} ↦ u < a.1 ∧ a.1 < v by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne (not_lt.mp h1) ((hset a.1).mp a.2).1.symm, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨not_lt_of_gt h1, h2⟩⟩]
      exact (card_subtype_fin_filter _ _ fun r ⟨h1, h2⟩ ↦
        (hset r).mpr ⟨h1.ne', h2.ne⟩).trans (card_fin_Ioo u v)
    have h3 : (Finset.univ.filter fun a : {s : Fin m // s ≠ i ∧ s ≠ k} ↦
        ¬ a.1 < u ∧ ¬ a.1 < v).card = m - (v.1 + 1) := by
      rw [show (Finset.univ.filter fun a : {s : Fin m // s ≠ i ∧ s ≠ k} ↦
            ¬ a.1 < u ∧ ¬ a.1 < v) =
          Finset.univ.filter fun a : {s : Fin m // s ≠ i ∧ s ≠ k} ↦ v < a.1 by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h2⟩ ↦ lt_of_le_of_ne (not_lt.mp h2) ((hset a.1).mp a.2).2.symm,
          fun h ↦ ⟨not_lt_of_gt (lt_trans huv h), not_lt_of_gt h⟩⟩]
      exact (card_subtype_fin_filter _ _ fun r hr ↦
        (hset r).mpr ⟨(lt_trans huv hr).ne', hr.ne'⟩).trans (card_fin_gt v)
    rw [h1, h2, h3, mul_assoc]
  rw [natCard_pi_pred P]
  split_ifs with hlt
  · rw [Finset.prod_congr rfl fun a _ ↦ hc hlt a]; exact hsplit hlt (fun _ ↦ and_comm) c₁ c₂ c₃
  · have hik := lt_of_le_of_ne (not_lt.mp hlt) hki.symm
    rw [Finset.prod_congr rfl fun a _ ↦ hd hik a]; exact hsplit hik (fun _ ↦ Iff.rfl) d₁ d₂ d₃

private lemma circleVal_circleEquiv_symm {q : ℕ} (hq : 0 < q) (z : {z : ZMod q // 2 * z ≠ 0}) :
    circleVal q ((circleEquiv q hq).symm z) = z.1 := by
  rw [← circleEquiv_apply q hq, Equiv.apply_symm_apply]

private lemma circleEquiv_symm_circleVal {q : ℕ} (hq : 0 < q) (p : Fin ((q - 1) / 2) × Bool)
    (hp : 2 * circleVal q p ≠ 0) :
    (circleEquiv q hq).symm ⟨circleVal q p, hp⟩ = p := by
  apply (circleEquiv q hq).injective; rw [Equiv.apply_symm_apply]
  exact Subtype.ext (circleEquiv_apply q hq p).symm

private lemma isValidColConfig_iff_shiTypeD_circleVal {α : Type*} [LinearOrder α] {q : ℕ}
    (hq : 2 ≤ q) (f : α → Fin ((q - 1) / 2) × Bool) :
    IsValidColConfig ((q - 1) / 2) f ↔
      ∀ a b : α, a < b →
        circleVal q (f a) - circleVal q (f b) ≠ 0 ∧ circleVal q (f a) - circleVal q (f b) ≠ 1 ∧
        circleVal q (f a) + circleVal q (f b) ≠ 0 ∧ circleVal q (f a) + circleVal q (f b) ≠ 1 := by
  rw [isValidColConfig_iff_circleVal hq]
  refine ⟨fun ⟨hpair, hlt⟩ a b hab ↦
      ⟨sub_ne_zero.mpr (hpair a b hab.ne).1, hlt a b hab,
        (hpair a b hab.ne).2.1, (hpair a b hab.ne).2.2⟩,
    fun h ↦ ⟨fun a b hab ↦ ?_, fun a b hab ↦ (h a b hab).2.1⟩⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨sub_ne_zero.mp (h a b hlt).1, (h a b hlt).2.2.1, (h a b hlt).2.2.2⟩
  · exact ⟨(sub_ne_zero.mp (h b a hgt).1).symm,
      by rw [add_comm]; exact (h b a hgt).2.2.1, by rw [add_comm]; exact (h b a hgt).2.2.2⟩

private def colShiftFromEquiv {α : Type*} [LinearOrder α] {N M : ℕ} (hNM : N = M + 1) :
    {f : α → Fin N × Bool // IsValidColConfig N f ∧ ∀ a, (f a).1.1 ≠ 0} ≃
      {f : α → Fin M × Bool // IsValidColConfig M f} := by subst hNM; exact colShiftEquiv

private lemma colShiftFromEquiv_col_val {α : Type*} [LinearOrder α] {N M : ℕ} (hNM : N = M + 1)
    (f : {f : α → Fin N × Bool // IsValidColConfig N f ∧ ∀ a, (f a).1.1 ≠ 0}) (a : α) :
    ((colShiftFromEquiv hNM f).1 a).1.1 = (f.1 a).1.1 - 1 := by
  subst hNM; exact colShiftEquiv_col_val f a

private lemma colShiftFromEquiv_side {α : Type*} [LinearOrder α] {N M : ℕ} (hNM : N = M + 1)
    (f : {f : α → Fin N × Bool // IsValidColConfig N f ∧ ∀ a, (f a).1.1 ≠ 0}) (a : α) :
    ((colShiftFromEquiv hNM f).1 a).2 = (f.1 a).2 := by subst hNM; exact colShiftEquiv_side f a

private def colShiftFromSubtypeEquiv {α : Type*} [LinearOrder α] {N M : ℕ} (hNM : N = M + 1)
    {P : (α → Fin N × Bool) → Prop} {Q : (α → Fin M × Bool) → Prop}
    (hPQ : ∀ (f : α → Fin N × Bool) (hf : IsValidColConfig N f) (h0 : ∀ a, (f a).1.1 ≠ 0),
      P f ↔ Q ((colShiftFromEquiv hNM ⟨f, hf, h0⟩).1)) :
    {f : {f : α → Fin N × Bool // IsValidColConfig N f} // (∀ a, (f.1 a).1.1 ≠ 0) ∧ P f.1} ≃
      {g : {g : α → Fin M × Bool // IsValidColConfig M g} // Q g.1} where
  toFun f := ⟨colShiftFromEquiv hNM ⟨f.1.1, f.1.2, f.2.1⟩, (hPQ f.1.1 f.1.2 f.2.1).mp f.2.2⟩
  invFun g :=
    let u := (colShiftFromEquiv hNM).symm g.1
    ⟨⟨u.1, u.2.1⟩, u.2.2, (hPQ u.1 u.2.1 u.2.2).mpr (by
      have h : colShiftFromEquiv hNM ⟨u.1, u.2.1, u.2.2⟩ = g.1 :=
        (colShiftFromEquiv hNM).apply_symm_apply g.1
      simpa [h] using g.2)⟩
  left_inv f := by
    rcases f with ⟨⟨f, hf⟩, h0, hP⟩
    apply Subtype.ext; apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((colShiftFromEquiv hNM).symm_apply_apply ⟨f, hf, h0⟩)
  right_inv g := by
    apply Subtype.ext; dsimp only; exact (colShiftFromEquiv hNM).apply_symm_apply g.1

private lemma coordHyp_inj {m : ℕ} {i j : Fin m} {c d : ℤ}
    (h : coordHyp i c = coordHyp j d) : i = j ∧ c = d := by
  have hx0 : (fun _ : Fin m ↦ (c : ℚ)) ∈ (coordHyp i c).ratHyperplane := by simp
  rw [h, mem_ratHyperplane_coordHyp] at hx0
  have hcd : c = d := Int.cast_injective hx0
  have hy : (fun s : Fin m ↦ if s = i then (c : ℚ) else (c : ℚ) + 1) ∈
      (coordHyp i c).ratHyperplane := by simp
  rw [h, mem_ratHyperplane_coordHyp] at hy
  refine ⟨by_contra fun hij ↦ by simp [Ne.symm hij, hcd] at hy, hcd⟩

private lemma coordHyp_ne_of_mem_shiTypeD {m : ℕ} {i : Fin m} {c : ℤ}
    {H : IntegralHyperplane m} (hH : H ∈ shiTypeD m) : H ≠ coordHyp i c := by
  intro h; obtain ⟨a, b, hab, hD⟩ := mem_shiTypeD_iff.mp hH
  let r : Fin m := if a = i then b else a
  have hr : r ≠ i := by dsimp only [r]; split_ifs with hai <;> [exact hai ▸ hab.ne'; exact hai]
  have hx0 : (fun _ : Fin m ↦ (c : ℚ)) ∈ H.ratHyperplane := by rw [h]; simp
  have hx1 : (fun s : Fin m ↦ if s = r then (c : ℚ) + 1 else c) ∈ H.ratHyperplane := by
    rw [h]; simp [hr.symm]
  rcases hD with rfl | rfl | rfl | rfl <;>
  · simp only [mem_ratHyperplane_diffHyp, mem_ratHyperplane_sumHyp] at hx0 hx1
    by_cases hai : a = i
    · subst hai; simp only [r, ↓reduceIte, hab.ne] at hx1; linarith
    · simp only [r, hai, ↓reduceIte, hab.ne'] at hx1; linarith

private lemma mem_modHypRestrictionSet_shiTypeB_coordHyp_iff {m q : ℕ} (hq : 2 ≤ q)
    (i : Fin m) {c : ℤ} (hc : c = 0 ∨ c = 1) {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i c) q ↔
      x i = c ∧ (∀ s : Fin m, s ≠ i → x s ≠ 0 ∧ x s ≠ 1) ∧
      (∀ s : Fin m, s < i → x s - c ≠ 1) ∧ (∀ s : Fin m, i < s → (c : ZMod q) - x s ≠ 1) ∧
      (∀ s : Fin m, s ≠ i → x s + c ≠ 0 ∧ x s + c ≠ 1) ∧
      (∀ a b : Fin m, a ≠ i → b ≠ i → a < b →
        x a - x b ≠ 0 ∧ x a - x b ≠ 1 ∧ x a + x b ≠ 0 ∧ x a + x b ≠ 1) := by
  have hi : coordHyp i c ∈ shiTypeB m := by
    rcases hc with rfl | rfl <;> exact mem_shiTypeB_iff.mpr (Or.inl ⟨i, by simp⟩)
  rw [mem_modHypRestrictionSet_iff_of_irred (fun _ hH' hne ↦
    not_ratHyperplane_subset_of_mem_shiTypeB hi hH' hne)]
  simp only [mem_modHyperplaneSet_coordHyp]
  constructor
  · rintro ⟨hxi, hrest⟩
    have hD := mem_modComplementSet_shiTypeD_iff.mp <| mem_modComplementSet_iff.mpr fun H hHD ↦
      hrest H (shiTypeD_subset_shiTypeB m hHD) (coordHyp_ne_of_mem_shiTypeD hHD)
    refine ⟨hxi, fun s hs ↦ ⟨?_, ?_⟩,
      fun s hsi ↦ by simpa [hxi] using (hD s i hsi).2.1,
      fun s his ↦ by simpa [hxi] using (hD i s his).2.1,
      fun s hs ↦ ?_, fun a b _ _ hab ↦ hD a b hab⟩
    · simpa using hrest (coordHyp s 0) (mem_shiTypeB_iff.mpr (Or.inl ⟨s, Or.inl rfl⟩))
        (fun h ↦ hs (coordHyp_inj h).1)
    · simpa using hrest (coordHyp s 1) (mem_shiTypeB_iff.mpr (Or.inl ⟨s, Or.inr rfl⟩))
        (fun h ↦ hs (coordHyp_inj h).1)
    · rcases lt_or_gt_of_ne hs with hlt | hgt
      · simpa [hxi] using (hD s i hlt).2.2
      · simpa [hxi, add_comm] using (hD i s hgt).2.2
  · rintro ⟨hxi, hs, hltc, hgtc, hadd, hD⟩
    refine ⟨hxi, fun H hHB hne ↦ ?_⟩
    have h01 : (0 : ZMod q) ≠ 1 := by have : Fact (1 < q) := ⟨by omega⟩; exact zero_ne_one
    rcases mem_shiTypeB_iff.mp hHB with ⟨s, rfl | rfl⟩ | hHD
    · by_cases hsi : s = i
      · subst hsi; rcases hc with rfl | rfl
        · exact (hne rfl).elim
        · simpa [hxi] using h01.symm
      · simpa using (hs s hsi).1
    · by_cases hsi : s = i
      · subst hsi; rcases hc with rfl | rfl
        · simpa [hxi] using h01
        · exact (hne rfl).elim
      · simpa using (hs s hsi).2
    · refine mem_modComplementSet_iff.mp (mem_modComplementSet_shiTypeD_iff.mpr fun a b hab ↦ ?_)
        H hHD
      by_cases ha : a = i
      · subst ha
        refine ⟨?_, by simpa [hxi] using hgtc b hab,
          by simpa [hxi, add_comm] using (hadd b hab.ne').1,
          by simpa [hxi, add_comm] using (hadd b hab.ne').2⟩
        rcases hc with rfl | rfl
        · simpa [hxi] using (hs b hab.ne').1
        · simpa [hxi, sub_eq_zero] using (hs b hab.ne').2.symm
      · by_cases hb : b = i
        · subst hb
          refine ⟨?_, by simpa [hxi] using hltc a hab,
            by simpa [hxi] using (hadd a ha).1, by simpa [hxi] using (hadd a ha).2⟩
          rcases hc with rfl | rfl
          · simpa [hxi] using (hs a ha).1
          · simpa [hxi, sub_eq_zero] using (hs a ha).2
        · exact hD a b ha hb hab

private lemma mem_modHypRestrictionSet_shiTypeB_coordHyp_zero_iff {m q : ℕ} (hq : 2 ≤ q)
    (i : Fin m) {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i 0) q ↔
      x i = 0 ∧ (∀ s : Fin m, s ≠ i → x s ≠ 0 ∧ x s ≠ 1 ∧ (i < s → x s ≠ -1)) ∧
      (∀ a b : Fin m, a ≠ i → b ≠ i → a < b →
        x a - x b ≠ 0 ∧ x a - x b ≠ 1 ∧ x a + x b ≠ 0 ∧ x a + x b ≠ 1) := by
  rw [mem_modHypRestrictionSet_shiTypeB_coordHyp_iff hq i (Or.inl rfl)]
  simp only [ne_eq, Int.cast_zero, sub_zero, zero_sub, add_zero, neg_eq_iff_eq_neg]
  exact ⟨fun ⟨hxi, hs, _, hgt, _, hD⟩ ↦
      ⟨hxi, fun s hs' ↦ ⟨(hs s hs').1, (hs s hs').2, fun his ↦ hgt s his⟩, hD⟩,
    fun ⟨hxi, hs, hD⟩ ↦
      ⟨hxi, fun s hs' ↦ ⟨(hs s hs').1, (hs s hs').2.1⟩, fun s hsi ↦ (hs s hsi.ne).2.1,
        fun s his ↦ (hs s his.ne').2.2 his,
        fun s hs' ↦ ⟨(hs s hs').1, (hs s hs').2.1⟩, hD⟩⟩

private lemma mem_modHypRestrictionSet_shiTypeB_coordHyp_one_iff {m q : ℕ} (hq : 2 ≤ q)
    (i : Fin m) {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i 1) q ↔
      x i = 1 ∧ (∀ s : Fin m, s ≠ i → x s ≠ 0 ∧ x s ≠ 1 ∧ x s ≠ -1 ∧ (s < i → x s ≠ 2)) ∧
      (∀ a b : Fin m, a ≠ i → b ≠ i → a < b →
        x a - x b ≠ 0 ∧ x a - x b ≠ 1 ∧ x a + x b ≠ 0 ∧ x a + x b ≠ 1) := by
  rw [mem_modHypRestrictionSet_shiTypeB_coordHyp_iff hq i (Or.inr rfl)]
  simp only [ne_eq, Int.cast_one, sub_eq_iff_eq_add, one_add_one_eq_two, add_eq_zero_iff_eq_neg,
    add_eq_right, left_eq_add]
  refine ⟨fun ⟨hxi, hs, hlt, _, hadd, hD⟩ ↦ ⟨hxi, fun s hs' ↦
      ⟨(hs s hs').1, (hs s hs').2, (hadd s hs').1, fun hsi ↦ hlt s hsi⟩, hD⟩,
    fun ⟨hxi, hs, hD⟩ ↦ ⟨hxi, fun s hs' ↦ ⟨(hs s hs').1, (hs s hs').2.1⟩,
      fun s hsi ↦ (hs s hsi.ne).2.2.2 hsi, fun s his ↦ (hs s his.ne').1,
      fun s hs' ↦ ⟨(hs s hs').2.2.1, (hs s hs').1⟩, hD⟩⟩

private noncomputable def coordNoHalfCircleEquiv {m q : ℕ} (hq : 3 ≤ q) (i : Fin m)
    (c₀ : ZMod q) (P : Fin m → ZMod q → Prop) :
    {x : Fin m → ZMod q //
        (x i = c₀ ∧ (∀ s, s ≠ i → P s (x s)) ∧
          ∀ a b, a ≠ i → b ≠ i → a < b →
            x a - x b ≠ 0 ∧ x a - x b ≠ 1 ∧ x a + x b ≠ 0 ∧ x a + x b ≠ 1) ∧
        ∀ s, s ≠ i → 2 * x s ≠ 0} ≃
      {f : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
          IsValidColConfig ((q - 1) / 2) f} //
        ∀ a : {s : Fin m // s ≠ i}, P a.1 (circleVal q (f.1 a))} where
  toFun := fun ⟨x, ⟨_, hP, hD⟩, h2⟩ ↦
    let f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool :=
      fun a ↦ (circleEquiv q (by omega)).symm ⟨x a.1, h2 a.1 a.2⟩
    have hcf : ∀ a, circleVal q (f a) = x a.1 :=
      fun a ↦ circleVal_circleEquiv_symm (by omega) ⟨x a.1, h2 a.1 a.2⟩
    ⟨⟨f, (isValidColConfig_iff_shiTypeD_circleVal (by omega) f).mpr fun a b hab ↦ by
        simpa [hcf] using hD a.1 b.1 a.2 b.2 hab⟩,
      fun a ↦ by rw [hcf a]; exact hP a.1 a.2⟩
  invFun := fun ⟨⟨f, hf⟩, hPf⟩ ↦
    let x : Fin m → ZMod q := fun s ↦ if h : s = i then c₀ else circleVal q (f ⟨s, h⟩)
    ⟨x, ⟨by simp [x],
        fun s hs ↦ by simp only [x, hs, ↓reduceDIte]; exact hPf ⟨s, hs⟩,
        fun a b ha hb hab ↦ by
          simp only [x, ha, hb, ↓reduceDIte]
          exact (isValidColConfig_iff_shiTypeD_circleVal (by omega) f).mp hf ⟨a, ha⟩ ⟨b, hb⟩ hab⟩,
      fun s hs ↦ by simp only [x, hs, ↓reduceDIte]; exact two_mul_circleVal_ne_zero (by omega) _⟩
  left_inv := fun ⟨x, ⟨hxi, _, _⟩, h2⟩ ↦ by
    apply Subtype.ext; funext s; dsimp only
    by_cases hs : s = i
    · subst hs; simp [hxi]
    · simp only [hs, ↓reduceDIte]; exact circleVal_circleEquiv_symm (by omega) ⟨x s, h2 s hs⟩
  right_inv := fun ⟨⟨f, _⟩, _⟩ ↦ by
    apply Subtype.ext; apply Subtype.ext; funext a; dsimp only
    simp only [a.2, ↓reduceDIte]; exact circleEquiv_symm_circleVal (by omega) (f a) _

private noncomputable def coordHalfCircleEquiv {m q : ℕ} (hq : 6 ≤ q) (he : Even q)
    {i k : Fin m} (hki : k ≠ i) (c₀ : ZMod q) (P : Fin m → ZMod q → Prop)
    (hP0 : ∀ s z, P s z → z ≠ 0) (hPk : P k (halfMod q)) :
    {x : Fin m → ZMod q //
        (x i = c₀ ∧ (∀ s, s ≠ i → P s (x s)) ∧
          ∀ a b, a ≠ i → b ≠ i → a < b →
            x a - x b ≠ 0 ∧ x a - x b ≠ 1 ∧ x a + x b ≠ 0 ∧ x a + x b ≠ 1) ∧
        x k = halfMod q} ≃
      {f : {f : {s : Fin m // s ≠ i ∧ s ≠ k} → Fin ((q - 1) / 2) × Bool //
          IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, P a.1 (circleVal q (f.1 a))) ∧
        (∀ a, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false)) ∧
        (∀ a, k < a.1 → ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = true))} :=
  let β := {s : Fin m // s ≠ i ∧ s ≠ k}
  { toFun := fun ⟨x, ⟨_, hP, hD⟩, hxk⟩ ↦
      have h2 : ∀ a : β, 2 * x a.1 ≠ 0 := fun a h2a ↦ by
        rcases (two_mul_eq_zero_iff_even he (by omega)).mp h2a with h0 | hh
        · exact hP0 a.1 (x a.1) (hP a.1 a.2.1) h0
        · rw [← halfMod_def] at hh
          rcases lt_or_gt_of_ne a.2.2 with hlt | hlt
          · exact (hD a.1 k a.2.1 hki hlt).1 (by rw [hh, hxk, sub_self])
          · exact (hD k a.1 hki a.2.1 hlt).1 (by rw [hh, hxk, sub_self])
      let f : β → Fin ((q - 1) / 2) × Bool :=
        fun a ↦ (circleEquiv q (by omega)).symm ⟨x a.1, h2 a⟩
      have hcf : ∀ a, circleVal q (f a) = x a.1 :=
        fun a ↦ circleVal_circleEquiv_symm (by omega) ⟨x a.1, h2 a⟩
      ⟨⟨f, (isValidColConfig_iff_shiTypeD_circleVal (by omega) f).mpr fun a b hab ↦ by
          simpa [hcf] using hD a.1 b.1 a.2.1 b.2.1 hab⟩,
        fun a ↦ by rw [hcf a]; exact hP a.1 a.2.1,
        fun a hlast ↦ by
          have hl := hlast.1; dsimp only at hl
          have h1 : halfMod q + circleVal q (f a) = 1 := by
            rw [halfMod_def]
            exact (halfMod_add_circleVal_eq_one_iff he (by omega)).mpr ⟨by omega, hlast.2⟩
          rw [hcf a, ← hxk] at h1
          rcases lt_or_gt_of_ne a.2.2 with hlt | hlt
          · exact (hD a.1 k a.2.1 hki hlt).2.2.2 (by rwa [add_comm])
          · exact (hD k a.1 hki a.2.1 hlt).2.2.2 h1,
        fun a hka hlast ↦ by
          have hl := hlast.1; dsimp only at hl
          have h1 : halfMod q - circleVal q (f a) = 1 := by
            rw [halfMod_def]
            exact (halfMod_sub_circleVal_eq_one_iff he (by omega)).mpr ⟨by omega, hlast.2⟩
          rw [hcf a, ← hxk] at h1
          exact (hD k a.1 hki a.2.1 hka).2.1 h1⟩
    invFun := fun ⟨⟨f, hf⟩, hPf, hlF, hlT⟩ ↦
      let x : Fin m → ZMod q := fun s ↦
        if hi : s = i then c₀ else if hk : s = k then halfMod q else circleVal q (f ⟨s, hi, hk⟩)
      ⟨x, ⟨by simp [x],
          fun s hs ↦ by
            simp only [x, hs, ↓reduceDIte]; split_ifs with hsk
            · exact hsk ▸ hPk
            · exact hPf ⟨s, hs, hsk⟩,
          fun a b ha hb hab ↦ by
            simp only [x, ha, hb, ↓reduceDIte]; split_ifs with hak hbk hbk
            · exact (hab.ne (hak.trans hbk.symm)).elim
            · refine ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) _), ?_,
                halfMod_add_circleVal_ne_zero he (by omega) _, ?_⟩
              · intro h1; rw [halfMod_def, halfMod_sub_circleVal_eq_one_iff he (by omega)] at h1
                exact hlT ⟨b, hb, hbk⟩ (hak ▸ hab) ⟨by dsimp only; omega, h1.2⟩
              · intro h1; rw [halfMod_def, halfMod_add_circleVal_eq_one_iff he (by omega)] at h1
                exact hlF ⟨b, hb, hbk⟩ ⟨by dsimp only; omega, h1.2⟩
            · refine ⟨sub_ne_zero.mpr (halfMod_ne_circleVal he (by omega) _).symm, ?_,
                by rw [add_comm]; exact halfMod_add_circleVal_ne_zero he (by omega) _, ?_⟩
              · intro h1; rw [halfMod_def, circleVal_sub_halfMod_eq_one_iff he (by omega)] at h1
                exact hlF ⟨a, ha, hak⟩ ⟨by dsimp only; omega, h1.2⟩
              · intro h1
                rw [add_comm, halfMod_def, halfMod_add_circleVal_eq_one_iff he (by omega)] at h1
                exact hlF ⟨a, ha, hak⟩ ⟨by dsimp only; omega, h1.2⟩
            · exact (isValidColConfig_iff_shiTypeD_circleVal (by omega) f).mp hf
                ⟨a, ha, hak⟩ ⟨b, hb, hbk⟩ hab⟩,
        by simp [x, hki]⟩
    left_inv := fun ⟨x, ⟨hxi, _, _⟩, hxk⟩ ↦ by
      apply Subtype.ext; funext s; dsimp only
      split_ifs with hsi hsk
      · exact hsi ▸ hxi.symm
      · exact hsk ▸ hxk.symm
      · exact circleVal_circleEquiv_symm (by omega) _
    right_inv := fun ⟨⟨f, _⟩, _, _, _⟩ ↦ by
      apply Subtype.ext; apply Subtype.ext; funext a; dsimp only
      simp only [a.2.1, a.2.2, ↓reduceDIte]; exact circleEquiv_symm_circleVal (by omega) (f a) _ }

private lemma natCard_split_coord_odd {m q : ℕ} (ho : Odd q) (i : Fin m)
    (S : Set (Fin m → ZMod q)) (hx0 : ∀ x ∈ S, ∀ s : Fin m, s ≠ i → x s ≠ 0) :
    Nat.card S = Nat.card {x : Fin m → ZMod q // x ∈ S ∧ ∀ s, s ≠ i → 2 * x s ≠ 0} :=
  Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨x, hx, fun s hs h2 ↦ hx0 x hx s hs ((two_mul_eq_zero_iff_odd ho).mp h2)⟩
      invFun := fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_coordHyp_collapse {m q : ℕ} (hq : 2 * m + 1 ≤ q) (he : Even q)
    (i : Fin m) (S : Set (Fin m → ZMod q))
    (hxi : ∀ x ∈ S, x i ≠ halfMod q)
    (hx0 : ∀ x ∈ S, ∀ s : Fin m, s ≠ i → x s ≠ 0)
    (hxD : ∀ x ∈ S, ∀ a b : Fin m, a ≠ i → b ≠ i → a < b → x a - x b ≠ 0)
    (a b c d : ℕ) (hb : b = a + 1) (hd : d = c + 1)
    (hno : Nat.card {x : Fin m → ZMod q // x ∈ S ∧ ∀ s, s ≠ i → 2 * x s ≠ 0} =
      a ^ (m - (i.1 + 1)) * c ^ i.1)
    (hkt : ∀ {k : Fin m}, k ≠ i →
      Nat.card {x : Fin m → ZMod q // x ∈ S ∧ x k = halfMod q} =
        if k < i then d ^ k.1 * c ^ (i.1 - k.1 - 1) * a ^ (m - (i.1 + 1))
        else d ^ i.1 * b ^ (k.1 - i.1 - 1) * a ^ (m - (k.1 + 1))) :
    Nat.card S = b ^ (m - (i.1 + 1)) * d ^ i.1 := by
  have hm : 1 ≤ m := i.pos; have hq4 : 4 ≤ q := by rcases he with ⟨t, rfl⟩; omega
  let U : Finset (Fin m) := Finset.univ.filter fun s : Fin m ↦ s ≠ i
  rw [natCard_split_halfMod (by omega) S U
    (fun x hx r hr s hs hxr hxs ↦ by
      by_contra hne
      have hri := (Finset.mem_filter.mp hr).2; have hsi := (Finset.mem_filter.mp hs).2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hxD x hx r s hri hsi hlt (by rw [hxr, hxs, sub_self])
      · exact hxD x hx s r hsi hri hlt (by rw [hxr, hxs, sub_self]))
    (fun x hx r hxr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hri ↦ hxi x hx (hri ▸ hxr)⟩)]
  have hno_eq : {x : Fin m → ZMod q // x ∈ S ∧ ∀ r, x r ≠ halfMod q} ≃
      {x : Fin m → ZMod q // x ∈ S ∧ ∀ s, s ≠ i → 2 * x s ≠ 0} :=
    { toFun := fun ⟨x, hx, hnh⟩ ↦ ⟨x, hx, fun s hs h2 ↦ by
        have h2' := (two_mul_eq_zero_iff_even he (by omega)).mp h2
        rw [← halfMod_def] at h2'; exact h2'.elim (hx0 x hx s hs) (hnh s)⟩
      invFun := fun ⟨x, hx, h2⟩ ↦ ⟨x, hx, fun r hr ↦ by
        by_cases hri : r = i
        · exact hxi x hx (hri ▸ hr)
        · exact h2 r hri (by
            rw [hr, halfMod_def]; exact (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlt_eq : (∑ k ∈ U.filter (· < i), Nat.card {x // x ∈ S ∧ x k = halfMod q}) =
      a ^ (m - (i.1 + 1)) * ∑ r : Fin i.1, d ^ r.1 * c ^ (i.1 - 1 - r.1) := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ ↦ ⟨⟨r.1, lt_trans r.2 i.2⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e ↦ r.2.ne (congrArg Fin.val e)⟩, r.2⟩,
        Fin.ext rfl⟩)
      (fun k hk ↦ by
        have hmem := Finset.mem_filter.mp hk
        rw [hkt (Finset.mem_filter.mp hmem.1).2]; simp only [hmem.2, ↓reduceIte]
        rw [show i.1 - k.1 - 1 = i.1 - 1 - k.1 by omega]; ring)
  have hgt_eq : (∑ k ∈ U.filter (fun k ↦ ¬ k < i), Nat.card {x // x ∈ S ∧ x k = halfMod q}) =
      d ^ i.1 * ∑ r : Fin (m - (i.1 + 1)), b ^ r.1 * a ^ (m - (i.1 + 1) - 1 - r.1) := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun k hk ↦ ⟨k.1 - (i.1 + 1), by
        have hm' := Finset.mem_filter.mp hk
        have hne : k.1 ≠ i.1 := fun e ↦ (Finset.mem_filter.mp hm'.1).2 (Fin.ext e)
        have hnlt : ¬ k.1 < i.1 := hm'.2; have hk2 := k.2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun u hu v hv h ↦ by
        have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
        have hui : u.1 ≠ i.1 := fun e ↦ (Finset.mem_filter.mp hu'.1).2 (Fin.ext e)
        have hvi : v.1 ≠ i.1 := fun e ↦ (Finset.mem_filter.mp hv'.1).2 (Fin.ext e)
        have hval := congrArg Fin.val h; dsimp only at hval
        exact Fin.ext (by have := hu'.2; have := hv'.2; omega))
      (fun r _ ↦ ⟨⟨i.1 + 1 + r.1, by have := r.2; omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega⟩,
          fun hlt ↦ by change i.1 + 1 + r.1 < i.1 at hlt; omega⟩, Fin.ext (by dsimp only; omega)⟩)
      (fun k hk ↦ by
        have hm' := Finset.mem_filter.mp hk
        have hne : k.1 ≠ i.1 := fun e ↦ (Finset.mem_filter.mp hm'.1).2 (Fin.ext e)
        have hnlt : ¬ k.1 < i.1 := hm'.2
        rw [hkt (Finset.mem_filter.mp hm'.1).2]; simp only [hm'.2, ↓reduceIte]
        rw [show k.1 - i.1 - 1 = k.1 - (i.1 + 1) by omega,
          show m - (k.1 + 1) = m - (i.1 + 1) - 1 - (k.1 - (i.1 + 1)) by omega]; ring)
  rw [Nat.card_congr hno_eq, hno, ← Finset.sum_filter_add_sum_filter_not U (· < i),
    hlt_eq, hgt_eq, ← add_assoc]
  subst hb; subst hd
  rw [← mul_add, add_comm (c ^ i.1), sum_geom_step c i.1,
    mul_comm (a ^ (m - (i.1 + 1))) ((c + 1) ^ i.1), ← mul_add,
    add_comm (a ^ (m - (i.1 + 1))), sum_geom_step a (m - (i.1 + 1)), mul_comm]

/-! ### 2. Restriction and deletion for `{x_i = 0}` and counterexamples -/

private lemma circle_zero_equiv_pred {m q : ℕ} (hq : 3 ≤ q) (i : Fin m)
    {γ : Type*} (g : γ → Fin m) (f : γ → Fin ((q - 1) / 2) × Bool) :
    (∀ a, circleVal q (f a) ≠ 0 ∧ circleVal q (f a) ≠ 1 ∧
        (i < g a → circleVal q (f a) ≠ -1)) ↔
      (∀ a, ¬ ((f a).1.1 = 0 ∧ (f a).2 = true)) ∧
      (∀ a, i < g a → ¬ ((f a).1.1 = 0 ∧ (f a).2 = false)) := by
  simp only [← circleVal_eq_one_iff hq, ← circleVal_eq_neg_one_iff hq]
  exact ⟨fun h ↦ ⟨fun a ↦ (h a).2.1, fun a ha ↦ (h a).2.2 ha⟩, fun ⟨h1, h2⟩ a ↦
    ⟨fun h0 ↦ two_mul_circleVal_ne_zero (by omega) (f a) (by rw [h0, mul_zero]), h1 a, h2 a⟩⟩

private lemma card_coordHyp_zero_no_halfMod {m q : ℕ} (i : Fin m) (hq : 2 * m + 1 ≤ q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i 0) q ∧ ∀ s, s ≠ i → 2 * x s ≠ 0} =
      (2 * ((q - 1) / 2 - (m - 1) + 1) - 2) ^ (m - (i.1 + 1)) *
        (2 * ((q - 1) / 2 - (m - 1) + 1) - 1) ^ i.1 := by
  have hm : 1 ≤ m := i.pos; have hq3 : 3 ≤ q := by omega
  let α := {s : Fin m // s ≠ i}
  have hL : Fintype.card α ≤ (q - 1) / 2 := by rw [card_fin_ne]; omega
  let K := (q - 1) / 2 - Fintype.card α + 1
  let b0t : Fin K × Bool := (⟨0, by omega⟩, true); let b0f : Fin K × Bool := (⟨0, by omega⟩, false)
  let e1 : {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i 0) q ∧ ∀ s, s ≠ i → 2 * x s ≠ 0} ≃
      {f : {f : α → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        (∀ a : α, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
        (∀ a : α, i < a.1 → ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = false))} :=
    (Equiv.subtypeEquivRight fun x ↦ by
      rw [mem_modHypRestrictionSet_shiTypeB_coordHyp_zero_iff (by omega) i]).trans <|
      (coordNoHalfCircleEquiv hq3 i 0 (fun s z ↦ z ≠ 0 ∧ z ≠ 1 ∧ (i < s → z ≠ -1))).trans
      (Equiv.subtypeEquivRight fun f ↦ circle_zero_equiv_pred hq3 i Subtype.val f.1)
  let e2 : {box : α → Fin K × Bool // ∀ a : α, box a ≠ b0t ∧ (i < a.1 → box a ≠ b0f)} ≃
      {f : {f : α → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        (∀ a : α, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
        (∀ a : α, i < a.1 → ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = false))} :=
    (boxEquiv hL).subtypeEquiv fun box ↦ by
      rw [boxEquiv_avoid_zero_true_iff hL box]
      refine ⟨fun h ↦ ?_, fun ⟨h0t, h0f⟩ a ↦ ⟨h0t a, (boxEquiv_avoid_zero_false_upper_iff hL box
        h0t (fun a ↦ i < a.1) (fun _ _ ha hab ↦ lt_of_lt_of_le ha hab)).mp h0f a⟩⟩
      have h0t : ∀ a, box a ≠ b0t := fun a ↦ (h a).1
      exact ⟨h0t, (boxEquiv_avoid_zero_false_upper_iff hL box h0t (fun a ↦ i < a.1)
        (fun _ _ ha hab ↦ lt_of_lt_of_le ha hab)).mpr fun a ha ↦ (h a).2 ha⟩
  have h0tf : b0t ≠ b0f := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  rw [Nat.card_congr (e1.trans e2.symm), card_pi_split_one i
    (fun (a : α) (b : Fin K × Bool) ↦ b ≠ b0t ∧ (i < a.1 → b ≠ b0f))
    (c₁ := 2 * K - 1) (c₂ := 2 * K - 2) fun a ↦ by
      split_ifs with ha
      · simp only [not_lt_of_gt ha, IsEmpty.forall_iff, and_true, card_compl_one]
      · simp only [lt_of_le_of_ne (not_lt.mp ha) a.2.symm, forall_true_left, card_compl_two h0tf]]
  rw [mul_comm]; dsimp only [K]; rw [card_fin_ne]

private lemma card_coordHyp_zero_at_halfMod {m q : ℕ} (hq : 2 * m + 1 ≤ q) (he : Even q)
    {i k : Fin m} (hki : k ≠ i) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i 0) q ∧ x k = halfMod q} =
      if k < i then
        (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ (i.1 - k.1 - 1) * (q - 2 * m + 2) ^ k.1
      else
        (q - 2 * m) ^ (m - (k.1 + 1)) * (q - 2 * m + 1) ^ (k.1 - i.1 - 1) *
          (q - 2 * m + 2) ^ i.1 := by
  have hm2 : 2 ≤ m := by
    have := i.2; have := k.2; have : i.1 ≠ k.1 := fun e ↦ hki (Fin.ext e).symm; omega
  have hq6 : 6 ≤ q := by rcases he with ⟨t, rfl⟩; omega
  have hq3 : 3 ≤ q := by omega
  let β := {s : Fin m // s ≠ i ∧ s ≠ k}
  have hcardβ : Fintype.card β = m - 2 := card_fin_ne_two hki
  have hM : 0 < (q - 1) / 2 := by omega
  have hL : Fintype.card β ≤ (q - 1) / 2 := by rw [hcardβ]; rcases he with ⟨t, rfl⟩; omega
  let K := (q - 1) / 2 - Fintype.card β + 1
  have hKge2 : 2 ≤ K := by dsimp only [K]; rw [hcardβ]; rcases he with ⟨t, rfl⟩; omega
  have h2K : 2 * K = q - 2 * m + 4 := by dsimp only [K]; rw [hcardβ]; rcases he with ⟨t, rfl⟩; omega
  let b0t : Fin K × Bool := (⟨0, by omega⟩, true); let b0f : Fin K × Bool := (⟨0, by omega⟩, false)
  let blf : Fin K × Bool := (Fin.last _, false); let blt : Fin K × Bool := (Fin.last _, true)
  let e1 : {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i 0) q ∧ x k = halfMod q} ≃
      {f : {f : β → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
        (∀ a, i < a.1 → ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = false)) ∧
        (∀ a, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false)) ∧
        (∀ a, k < a.1 → ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = true))} :=
    (Equiv.subtypeEquivRight fun x ↦ by
      rw [mem_modHypRestrictionSet_shiTypeB_coordHyp_zero_iff (by omega) i]).trans <|
    (coordHalfCircleEquiv hq6 he hki 0 (fun s z ↦ z ≠ 0 ∧ z ≠ 1 ∧ (i < s → z ≠ -1))
      (fun _ _ h ↦ h.1)
      ⟨halfMod_ne_zero he (by omega), halfMod_ne_one he (by omega),
        fun _ ↦ halfMod_ne_neg_one he (by omega)⟩).trans
    (Equiv.subtypeEquivRight fun f ↦ by
      rw [circle_zero_equiv_pred hq3 i Subtype.val f.1, and_assoc])
  let e2 : {box : β → Fin K × Bool //
        ∀ a : β, box a ≠ b0t ∧ (i < a.1 → box a ≠ b0f) ∧ box a ≠ blf ∧ (k < a.1 → box a ≠ blt)} ≃
      {f : {f : β → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
        (∀ a, i < a.1 → ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = false)) ∧
        (∀ a, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false)) ∧
        (∀ a, k < a.1 → ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = true))} :=
    (boxEquiv hL).subtypeEquiv fun box ↦ by
      rw [boxEquiv_avoid_zero_true_iff hL box, boxEquiv_avoid_last_upper_iff hL hM box
        (fun a : β ↦ k < a.1) (fun _ _ ha hab ↦ lt_of_lt_of_le ha hab)]
      refine ⟨fun h ↦ ?_, fun ⟨h0t, h0f, hlF, hlT⟩ a ↦ ?_⟩
      · have h0t : ∀ a, box a ≠ b0t := fun a ↦ (h a).1
        exact ⟨h0t, (boxEquiv_avoid_zero_false_upper_iff hL box h0t (fun a ↦ i < a.1)
          (fun _ _ ha hab ↦ lt_of_lt_of_le ha hab)).mpr (fun a ha ↦ (h a).2.1 ha),
          fun a ↦ (h a).2.2.1, fun a ha ↦ (h a).2.2.2 ha⟩
      · exact ⟨h0t a, (boxEquiv_avoid_zero_false_upper_iff hL box h0t (fun a ↦ i < a.1)
          (fun _ _ ha hab ↦ lt_of_lt_of_le ha hab)).mp h0f a, hlF a, hlT a⟩
  have h0t0f : b0t ≠ b0f := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  have h0tlf : b0t ≠ blf := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  have h0tlt : b0t ≠ blt := fun h ↦ by
    have hv := congrArg (fun p ↦ p.1.1) h; simp [b0t, blt, Fin.val_last] at hv; omega
  have h0flf : b0f ≠ blf := fun h ↦ by
    have hv := congrArg (fun p ↦ p.1.1) h; simp [b0f, blf, Fin.val_last] at hv; omega
  have h0flt : b0f ≠ blt := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  have hlflt : blf ≠ blt := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  rw [Nat.card_congr (e1.trans e2.symm), card_pi_split_two hki
    (fun (a : β) (b : Fin K × Bool) ↦
      b ≠ b0t ∧ (i < a.1 → b ≠ b0f) ∧ b ≠ blf ∧ (k < a.1 → b ≠ blt))
    (c₁ := q - 2 * m + 2) (c₂ := q - 2 * m + 1) (c₃ := q - 2 * m)
    (d₁ := q - 2 * m + 2) (d₂ := q - 2 * m + 1) (d₃ := q - 2 * m)
    (fun hki_lt a ↦ by
      split_ifs with hak hai
      · simp only [not_lt_of_gt (lt_trans hak hki_lt), not_lt_of_gt hak, IsEmpty.forall_iff,
          true_and, and_true, card_compl_two h0tlf, h2K]; omega
      · simp only [not_lt_of_gt hai, lt_of_le_of_ne (not_lt.mp hak) a.2.2.symm, IsEmpty.forall_iff,
          forall_true_left, true_and, card_compl_three h0tlf h0tlt hlflt, h2K]; omega
      · have hia := lt_of_le_of_ne (not_lt.mp hai) a.2.1.symm
        simp only [hia, lt_trans hki_lt hia, forall_true_left,
          card_compl_four h0t0f h0tlf h0tlt h0flf h0flt hlflt, h2K]; omega)
    (fun hik_lt a ↦ by
      split_ifs with hai hak
      · simp only [not_lt_of_gt hai, not_lt_of_gt (lt_trans hai hik_lt), IsEmpty.forall_iff,
          true_and, and_true, card_compl_two h0tlf, h2K]; omega
      · simp only [lt_of_le_of_ne (not_lt.mp hai) a.2.1.symm, not_lt_of_gt hak, IsEmpty.forall_iff,
          forall_true_left, and_true, card_compl_three h0t0f h0tlf h0flf, h2K]; omega
      · have hka := lt_of_le_of_ne (not_lt.mp hak) a.2.2.symm
        simp only [lt_trans hik_lt hka, hka, forall_true_left,
          card_compl_four h0t0f h0tlf h0tlt h0flf h0flt hlflt, h2K]; omega)]
  split_ifs <;> ring

/-- Characteristic quasi-polynomial of the restriction of the type B Shi arrangement to
`{x_i = 0}`: for every `m`, `i : Fin m`, and `2 * m + 1 ≤ q`,
`|M((B_m^{{x_i = 0}})_q)| = (q - 2 * m + 1) ^ (m - (i.1 + 1)) * (q - 2 * m + 2) ^ i.1`. -/
theorem resCharQuasiPoly_shiTypeB_coordHyp_zero {m q : ℕ} (i : Fin m) (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeB m) (coordHyp i 0) q =
      (q - 2 * m + 1) ^ (m - (i.1 + 1)) * (q - 2 * m + 2) ^ i.1 := by
  have hm : 1 ≤ m := i.pos; rw [resCharQuasiPoly_def]
  rcases Nat.even_or_odd q with he | ho
  · have hq4 : 4 ≤ q := by rcases he with ⟨t, rfl⟩; omega
    refine card_coordHyp_collapse hq he i _
      (fun x hx h ↦ halfMod_ne_zero he (by omega)
        ((((mem_modHypRestrictionSet_shiTypeB_coordHyp_zero_iff (by omega) i).mp hx).1) ▸ h).symm)
      (fun x hx s hs ↦
        (((mem_modHypRestrictionSet_shiTypeB_coordHyp_zero_iff (by omega) i).mp hx).2.1 s hs).1)
      (fun x hx a b ha hb hab ↦ (((mem_modHypRestrictionSet_shiTypeB_coordHyp_zero_iff
        (by omega) i).mp hx).2.2 a b ha hb hab).1)
      (q - 2 * m) (q - 2 * m + 1) (q - 2 * m + 1) (q - 2 * m + 2) rfl rfl ?_ ?_
    · rw [card_coordHyp_zero_no_halfMod i hq]
      rcases he with ⟨t, rfl⟩
      rw [show 2 * ((t + t - 1) / 2 - (m - 1) + 1) - 2 = t + t - 2 * m by omega,
        show 2 * ((t + t - 1) / 2 - (m - 1) + 1) - 1 = t + t - 2 * m + 1 by omega]
    · intro k hki; rw [card_coordHyp_zero_at_halfMod hq he hki]; split_ifs <;> ring
  · rw [natCard_split_coord_odd ho i _ fun x hx s hs ↦
        (((mem_modHypRestrictionSet_shiTypeB_coordHyp_zero_iff (by omega) i).mp hx).2.1 s hs).1,
      card_coordHyp_zero_no_halfMod i hq]
    rcases ho with ⟨t, rfl⟩
    rw [show 2 * ((2 * t + 1 - 1) / 2 - (m - 1) + 1) - 2 = 2 * t + 1 - 2 * m + 1 by omega,
      show 2 * ((2 * t + 1 - 1) / 2 - (m - 1) + 1) - 1 = 2 * t + 1 - 2 * m + 2 by omega]

/-- Characteristic quasi-polynomial of the deletion `B_m \ {x_i = 0}` for `2 * m + 1 ≤ q`. -/
theorem charQuasiPoly_shiTypeB_erase_coordHyp_zero {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i : Fin m) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeB m).erase (coordHyp i 0)) q =
      (q - 2 * m) ^ m + (q - 2 * m + 1) ^ (m - (i.1 + 1)) * (q - 2 * m + 2) ^ i.1 := by
  have hm : 1 ≤ m := i.pos
  have hmem : coordHyp i 0 ∈ shiTypeB m := mem_shiTypeB_iff.mpr (Or.inl ⟨i, Or.inl rfl⟩)
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hmem hH' hne) (by omega),
    charQuasiPoly_shiTypeB hq, resCharQuasiPoly_shiTypeB_coordHyp_zero i hq]

/-- Concrete witness evaluation at `m = 2`, `i = 0`, `q = 5` for `{x_0 = 0}` in `shiTypeB 2`. -/
theorem resCharQuasiPoly_shiTypeB_coordHyp_zero_m2_q5 :
    resCharQuasiPoly (shiTypeB 2) (coordHyp 0 0) 5 = 2 := by
  rw [resCharQuasiPoly_shiTypeB_coordHyp_zero (m := 2) (q := 5) 0 (by omega)]; norm_num

/-- At `m = 2`, `i = 0`, `q = 5`, `resCharQuasiPoly (shiTypeB 2) (coordHyp 0 0) 5` refutes the
simplified `(q - 2 * m + 2) ^ (m - 1)` expression from pre-v3 drafts (corrected in
`arXiv:2509.02043v3`, `main_ver2.tex:202`). -/
theorem resCharQuasiPoly_shiTypeB_coordHyp_zero_m2_q5_ne :
    resCharQuasiPoly (shiTypeB 2) (coordHyp 0 0) 5 ≠ (5 - 2 * 2 + 2) ^ (2 - 1) := by
  rw [resCharQuasiPoly_shiTypeB_coordHyp_zero_m2_q5]; norm_num

/-- Concrete witness evaluation at `m = 3`, `i = 0`, `q = 7` for `{x_0 = 0}` in `shiTypeB 3`. -/
theorem resCharQuasiPoly_shiTypeB_coordHyp_zero_m3_q7 :
    resCharQuasiPoly (shiTypeB 3) (coordHyp 0 0) 7 = 4 := by
  rw [resCharQuasiPoly_shiTypeB_coordHyp_zero (m := 3) (q := 7) 0 (by omega)]; norm_num

/-- At `m = 3`, `i = 0`, `q = 7`, `resCharQuasiPoly (shiTypeB 3) (coordHyp 0 0) 7` refutes the
simplified `(q - 2 * m + 2) ^ (m - 1)` expression from pre-v3 drafts (corrected in
`arXiv:2509.02043v3`, `main_ver2.tex:202`). -/
theorem resCharQuasiPoly_shiTypeB_coordHyp_zero_m3_q7_ne :
    resCharQuasiPoly (shiTypeB 3) (coordHyp 0 0) 7 ≠ (7 - 2 * 3 + 2) ^ (3 - 1) := by
  rw [resCharQuasiPoly_shiTypeB_coordHyp_zero_m3_q7]; norm_num

/-- Refutation of the simplified `(q - 2 * m + 2) ^ (m - 1)` expression for `{x_i = 0}` in
`shiTypeB m` from pre-v3 drafts (corrected in `arXiv:2509.02043v3`, `main_ver2.tex:202`, which
states `(q - 2 * m + 1) ^ (m - (i.1 + 1)) * (q - 2 * m + 2) ^ i.1`). -/
theorem not_resCharQuasiPoly_shiTypeB_coordHyp_zero_pow_sub_one :
    ¬ (∀ (m q : ℕ) (i : Fin m), 2 * m + 1 ≤ q →
      resCharQuasiPoly (shiTypeB m) (coordHyp i 0) q = (q - 2 * m + 2) ^ (m - 1)) :=
  fun h ↦ resCharQuasiPoly_shiTypeB_coordHyp_zero_m2_q5_ne (h 2 5 0 (by omega))

/-! ### 3. Restriction and deletion for `{x_i = 1}` -/

private lemma circle_one_equiv_pred {m q : ℕ} (hq3 : 3 ≤ q) (hq5 : 2 ≤ m → 5 ≤ q) (i : Fin m)
    {γ : Type*} (g : γ → Fin m) (f : γ → Fin ((q - 1) / 2) × Bool) :
    (∀ a, circleVal q (f a) ≠ 0 ∧ circleVal q (f a) ≠ 1 ∧ circleVal q (f a) ≠ -1 ∧
        (g a < i → circleVal q (f a) ≠ 2)) ↔
      (∀ a, (f a).1.1 ≠ 0) ∧
      (∀ a, g a < i → ¬ ((f a).1.1 = 1 ∧ (f a).2 = true)) := by
  have h1 : ∀ p : Fin ((q - 1) / 2) × Bool,
      (circleVal q p ≠ 1 ∧ circleVal q p ≠ -1) ↔ p.1.1 ≠ 0 := fun p ↦ by
    simp only [ne_eq, circleVal_eq_one_iff hq3, circleVal_eq_neg_one_iff hq3]
    cases p.2 <;> simp
  refine ⟨fun h ↦ ⟨fun a ↦ (h1 (f a)).mp ⟨(h a).2.1, (h a).2.2.1⟩, fun a ha h2f ↦ by
        have hm2 : 2 ≤ m := by have := i.2; have := Fin.lt_def.mp ha; omega
        exact (h a).2.2.2 ha ((circleVal_eq_two_iff (hq5 hm2)).mpr h2f)⟩,
    fun ⟨h0, h2⟩ a ↦ ⟨fun hc ↦ two_mul_circleVal_ne_zero (by omega) (f a) (by rw [hc, mul_zero]),
      ((h1 (f a)).mpr (h0 a)).1, ((h1 (f a)).mpr (h0 a)).2, fun ha h2f ↦ by
        have hm2 : 2 ≤ m := by have := i.2; have := Fin.lt_def.mp ha; omega
        exact h2 a ha ((circleVal_eq_two_iff (hq5 hm2)).mp h2f)⟩⟩

private lemma card_coordHyp_one_no_halfMod {m q : ℕ} (i : Fin m) (hq : 2 * m + 1 ≤ q) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i 1) q ∧ ∀ s, s ≠ i → 2 * x s ≠ 0} =
      (2 * ((q - 1) / 2 - 1 - (m - 1) + 1) - 1) ^ i.1 *
        (2 * ((q - 1) / 2 - 1 - (m - 1) + 1)) ^ (m - (i.1 + 1)) := by
  have hm : 1 ≤ m := i.pos; have hq3 : 3 ≤ q := by omega
  let α := {s : Fin m // s ≠ i}; let M' := (q - 1) / 2 - 1
  have hM : (q - 1) / 2 = M' + 1 := by dsimp only [M']; omega
  have hL : Fintype.card α ≤ M' := by rw [card_fin_ne]; dsimp only [M']; omega
  let K' := M' - Fintype.card α + 1; let b0t : Fin K' × Bool := (⟨0, by omega⟩, true)
  let e1 : {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i 1) q ∧ ∀ s, s ≠ i → 2 * x s ≠ 0} ≃
      {f : {f : α → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        (∀ a : α, (f.1 a).1.1 ≠ 0) ∧
        (∀ a : α, a.1 < i → ¬ ((f.1 a).1.1 = 1 ∧ (f.1 a).2 = true))} :=
    (Equiv.subtypeEquivRight fun x ↦ by
      rw [mem_modHypRestrictionSet_shiTypeB_coordHyp_one_iff (by omega) i]).trans <|
      (coordNoHalfCircleEquiv hq3 i 1
        (fun s z ↦ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧ (s < i → z ≠ 2))).trans
      (Equiv.subtypeEquivRight fun f ↦
        circle_one_equiv_pred hq3 (fun hm2 ↦ by omega) i Subtype.val f.1)
  let eShift := colShiftFromSubtypeEquiv (α := α) hM
    (P := fun f ↦ ∀ a : α, a.1 < i → ¬ ((f a).1.1 = 1 ∧ (f a).2 = true))
    (Q := fun g ↦ ∀ a : α, a.1 < i → ¬ ((g a).1.1 = 0 ∧ (g a).2 = true))
    fun f hf h0 ↦ forall₂_congr fun a _ ↦ not_congr <| and_congr
      (by rw [colShiftFromEquiv_col_val]; dsimp only; have := h0 a; omega)
      (by rw [colShiftFromEquiv_side])
  let eBox : {box : α → Fin K' × Bool // ∀ a : α, a.1 < i → box a ≠ b0t} ≃
      {h : {h : α → Fin M' × Bool // IsValidColConfig M' h} //
        ∀ a : α, a.1 < i → ¬ ((h.1 a).1.1 = 0 ∧ (h.1 a).2 = true)} :=
    (boxEquiv hL).subtypeEquiv fun box ↦
      (boxEquiv_avoid_zero_true_lower_iff hL box (fun a ↦ a.1 < i)
        (fun _ _ hb hab ↦ lt_of_le_of_lt hab hb)).symm
  rw [Nat.card_congr (e1.trans (eShift.trans eBox.symm)), card_pi_split_one i
    (fun (a : α) (b : Fin K' × Bool) ↦ a.1 < i → b ≠ b0t)
    (c₁ := 2 * K' - 1) (c₂ := 2 * K') fun a ↦ by
      split_ifs with ha
      · simp only [ha, forall_true_left, card_compl_one]
      · simp only [ha, IsEmpty.forall_iff, Finset.filter_true, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, mul_comm]]
  dsimp only [K', M']; rw [card_fin_ne]

private lemma card_coordHyp_one_at_halfMod {m q : ℕ} (hq : 2 * m + 1 ≤ q) (he : Even q)
    {i k : Fin m} (hki : k ≠ i) :
    Nat.card {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i 1) q ∧ x k = halfMod q} =
      if k < i then
        (q - 2 * m) ^ k.1 * (q - 2 * m - 1) ^ (i.1 - k.1 - 1) * (q - 2 * m) ^ (m - (i.1 + 1))
      else
        (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (k.1 - i.1 - 1) * (q - 2 * m) ^ (m - (k.1 + 1)) := by
  have hm2 : 2 ≤ m := by
    have := i.2; have := k.2; have : i.1 ≠ k.1 := fun e ↦ hki (Fin.ext e).symm; omega
  have hq6 : 6 ≤ q := by rcases he with ⟨t, rfl⟩; omega
  have hq3 : 3 ≤ q := by omega
  let β := {s : Fin m // s ≠ i ∧ s ≠ k}
  have hcardβ : Fintype.card β = m - 2 := card_fin_ne_two hki
  let M' := (q - 1) / 2 - 1
  have hM : (q - 1) / 2 = M' + 1 := by dsimp only [M']; omega
  have hMpos : 0 < M' := by dsimp only [M']; omega
  have hL : Fintype.card β ≤ M' := by rw [hcardβ]; dsimp only [M']; rcases he with ⟨t, rfl⟩; omega
  let K' := M' - Fintype.card β + 1
  have hKge2 : 2 ≤ K' := by
    dsimp only [K', M']; rw [hcardβ]; rcases he with ⟨t, rfl⟩; omega
  have h2K : 2 * K' = q - 2 * m + 2 := by
    dsimp only [K', M']; rw [hcardβ]; rcases he with ⟨t, rfl⟩; omega
  let b0t : Fin K' × Bool := (⟨0, by omega⟩, true)
  let blf : Fin K' × Bool := (Fin.last _, false); let blt : Fin K' × Bool := (Fin.last _, true)
  let e1 : {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeB m) (coordHyp i 1) q ∧ x k = halfMod q} ≃
      {f : {f : β → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, (f.1 a).1.1 ≠ 0) ∧ (∀ a, a.1 < i → ¬ ((f.1 a).1.1 = 1 ∧ (f.1 a).2 = true)) ∧
        (∀ a, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false)) ∧
        (∀ a, k < a.1 → ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = true))} :=
    (Equiv.subtypeEquivRight fun x ↦ by
      rw [mem_modHypRestrictionSet_shiTypeB_coordHyp_one_iff (by omega) i]).trans <|
    (coordHalfCircleEquiv hq6 he hki 1
      (fun s z ↦ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧ (s < i → z ≠ 2)) (fun _ _ h ↦ h.1)
      ⟨halfMod_ne_zero he (by omega), halfMod_ne_one he (by omega),
        halfMod_ne_neg_one he (by omega), fun _ ↦ halfMod_ne_two he hq6⟩).trans
    (Equiv.subtypeEquivRight fun f ↦ by
      rw [circle_one_equiv_pred hq3 (fun _ ↦ by omega) i Subtype.val f.1, and_assoc])
  let eShift := colShiftFromSubtypeEquiv (α := β) hM
    (P := fun f ↦ (∀ a, a.1 < i → ¬ ((f a).1.1 = 1 ∧ (f a).2 = true)) ∧
      (∀ a, ¬ ((f a).1.1 = (q - 1) / 2 - 1 ∧ (f a).2 = false)) ∧
      (∀ a, k < a.1 → ¬ ((f a).1.1 = (q - 1) / 2 - 1 ∧ (f a).2 = true)))
    (Q := fun g ↦ (∀ a, a.1 < i → ¬ ((g a).1.1 = 0 ∧ (g a).2 = true)) ∧
      (∀ a, ¬ ((g a).1.1 = M' - 1 ∧ (g a).2 = false)) ∧
      (∀ a, k < a.1 → ¬ ((g a).1.1 = M' - 1 ∧ (g a).2 = true)))
    fun f hf h0 ↦ by
      refine and_congr (forall₂_congr fun a _ ↦ not_congr <| and_congr ?_ ?_)
        (and_congr (forall_congr' fun a ↦ not_congr <| and_congr ?_ ?_)
          (forall₂_congr fun a _ ↦ not_congr <| and_congr ?_ ?_)) <;>
        [ (rw [colShiftFromEquiv_col_val]; dsimp only; have := h0 a; omega);
          rw [colShiftFromEquiv_side];
          (rw [colShiftFromEquiv_col_val]; dsimp only; have := h0 a; omega);
          rw [colShiftFromEquiv_side];
          (rw [colShiftFromEquiv_col_val]; dsimp only; have := h0 a; omega);
          rw [colShiftFromEquiv_side] ]
  let eBox : {box : β → Fin K' × Bool //
        ∀ a : β, (a.1 < i → box a ≠ b0t) ∧ box a ≠ blf ∧ (k < a.1 → box a ≠ blt)} ≃
      {h : {h : β → Fin M' × Bool // IsValidColConfig M' h} //
        (∀ a, a.1 < i → ¬ ((h.1 a).1.1 = 0 ∧ (h.1 a).2 = true)) ∧
        (∀ a, ¬ ((h.1 a).1.1 = M' - 1 ∧ (h.1 a).2 = false)) ∧
        (∀ a, k < a.1 → ¬ ((h.1 a).1.1 = M' - 1 ∧ (h.1 a).2 = true))} :=
    (boxEquiv hL).subtypeEquiv fun box ↦ by
      rw [boxEquiv_avoid_zero_true_lower_iff hL box (fun a ↦ a.1 < i)
          (fun _ _ hb hab ↦ lt_of_le_of_lt hab hb),
        boxEquiv_avoid_last_upper_iff hL hMpos box (fun a ↦ k < a.1)
          (fun _ _ ha hab ↦ lt_of_lt_of_le ha hab)]
      exact ⟨fun h ↦ ⟨fun a ha ↦ (h a).1 ha, fun a ↦ (h a).2.1, fun a ha ↦ (h a).2.2 ha⟩,
        fun ⟨h1, h2, h3⟩ a ↦ ⟨h1 a, h2 a, h3 a⟩⟩
  have h0tlf : b0t ≠ blf := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  have h0tlt : b0t ≠ blt := fun h ↦ by
    have hv := congrArg (fun p ↦ p.1.1) h; simp [b0t, blt, Fin.val_last] at hv; omega
  have hlflt : blf ≠ blt := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  rw [Nat.card_congr (e1.trans (eShift.trans eBox.symm)), card_pi_split_two hki
    (fun (a : β) (b : Fin K' × Bool) ↦ (a.1 < i → b ≠ b0t) ∧ b ≠ blf ∧ (k < a.1 → b ≠ blt))
    (c₁ := q - 2 * m) (c₂ := q - 2 * m - 1) (c₃ := q - 2 * m)
    (d₁ := q - 2 * m) (d₂ := q - 2 * m + 1) (d₃ := q - 2 * m)
    (fun hki_lt a ↦ by
      split_ifs with hak hai
      · simp only [lt_trans hak hki_lt, not_lt_of_gt hak, forall_true_left, IsEmpty.forall_iff,
          and_true, card_compl_two h0tlf, h2K]; omega
      · simp only [hai, lt_of_le_of_ne (not_lt.mp hak) a.2.2.symm, forall_true_left,
          card_compl_three h0tlf h0tlt hlflt, h2K]; omega
      · have hia := lt_of_le_of_ne (not_lt.mp hai) a.2.1.symm
        simp only [hai, lt_trans hki_lt hia, IsEmpty.forall_iff, forall_true_left, true_and,
          card_compl_two hlflt, h2K]; omega)
    (fun hik_lt a ↦ by
      split_ifs with hai hak
      · simp only [hai, not_lt_of_gt (lt_trans hai hik_lt), forall_true_left, IsEmpty.forall_iff,
          and_true, card_compl_two h0tlf, h2K]; omega
      · simp only [hai, not_lt_of_gt hak, IsEmpty.forall_iff, and_true, true_and,
          card_compl_one, h2K]; omega
      · simp only [hai, lt_of_le_of_ne (not_lt.mp hak) a.2.2.symm, IsEmpty.forall_iff,
          forall_true_left, true_and, card_compl_two hlflt, h2K]; omega)]

/-- Characteristic quasi-polynomial of the restriction of the type B Shi arrangement to
`{x_i = 1}`: for every `m`, `i : Fin m`, and `2 * m + 1 ≤ q`,
`|M((B_m^{{x_i = 1}})_q)| = (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (m - (i.1 + 1))`. -/
theorem resCharQuasiPoly_shiTypeB_coordHyp_one {m q : ℕ} (i : Fin m) (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeB m) (coordHyp i 1) q =
      (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (m - (i.1 + 1)) := by
  have hm : 1 ≤ m := i.pos; rw [resCharQuasiPoly_def]
  rcases Nat.even_or_odd q with he | ho
  · have hq4 : 4 ≤ q := by rcases he with ⟨t, rfl⟩; omega
    refine (card_coordHyp_collapse hq he i _
      (fun x hx h ↦ halfMod_ne_one he (by omega)
        ((((mem_modHypRestrictionSet_shiTypeB_coordHyp_one_iff (by omega) i).mp hx).1) ▸ h).symm)
      (fun x hx s hs ↦
        (((mem_modHypRestrictionSet_shiTypeB_coordHyp_one_iff (by omega) i).mp hx).2.1 s hs).1)
      (fun x hx a b ha hb hab ↦ (((mem_modHypRestrictionSet_shiTypeB_coordHyp_one_iff
        (by omega) i).mp hx).2.2 a b ha hb hab).1)
      (q - 2 * m) (q - 2 * m + 1) (q - 2 * m - 1) (q - 2 * m) rfl
      (by rcases he with ⟨t, rfl⟩; omega) ?_ ?_).trans (mul_comm _ _)
    · rw [card_coordHyp_one_no_halfMod i hq]
      rcases he with ⟨t, rfl⟩
      rw [show 2 * ((t + t - 1) / 2 - 1 - (m - 1) + 1) - 1 = t + t - 2 * m - 1 by omega,
        show 2 * ((t + t - 1) / 2 - 1 - (m - 1) + 1) = t + t - 2 * m by omega, mul_comm]
    · intro k hki; exact card_coordHyp_one_at_halfMod hq he hki
  · rw [natCard_split_coord_odd ho i _ fun x hx s hs ↦
        (((mem_modHypRestrictionSet_shiTypeB_coordHyp_one_iff (by omega) i).mp hx).2.1 s hs).1,
      card_coordHyp_one_no_halfMod i hq]
    rcases ho with ⟨t, rfl⟩
    rw [show 2 * ((2 * t + 1 - 1) / 2 - 1 - (m - 1) + 1) - 1 = 2 * t + 1 - 2 * m by omega,
      show 2 * ((2 * t + 1 - 1) / 2 - 1 - (m - 1) + 1) = 2 * t + 1 - 2 * m + 1 by omega]

/-- Characteristic quasi-polynomial of the deletion `B_m \ {x_i = 1}` for `2 * m + 1 ≤ q`. -/
theorem charQuasiPoly_shiTypeB_erase_coordHyp_one {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i : Fin m) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeB m).erase (coordHyp i 1)) q =
      (q - 2 * m) ^ m + (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (m - (i.1 + 1)) := by
  have hm : 1 ≤ m := i.pos
  have hmem : coordHyp i 1 ∈ shiTypeB m := mem_shiTypeB_iff.mpr (Or.inl ⟨i, Or.inr rfl⟩)
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hmem hH' hne) (by omega),
    charQuasiPoly_shiTypeB hq, resCharQuasiPoly_shiTypeB_coordHyp_one i hq]

end Papers.arxiv_2509_02043
