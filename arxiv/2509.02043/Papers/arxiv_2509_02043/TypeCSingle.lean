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

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Type C Shi Arrangement and Single-Coordinate Restrictions `{2x_i = 0}`, `{2x_i = 1}`

Formalizes the characteristic quasi-polynomial of the Shi arrangement of type C (Theorem 2.1), the
restrictions to `{2 x_i = 0}` (Theorem 2.2) and `{2 x_i = 1}` (Theorem 2.3), and the corresponding
single-hyperplane deletion formulas from Sections 2.1–2.3 of Akihiro Higashitani, Masato Konoike,
Norihiro Nakashima, and Satoshi Ono, *Characteristic quasi-polynomials of deletions of Shi
arrangements of type C and type D* (`arXiv:2509.02043`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeC_odd`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeC_even`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeC`: characteristic quasi-polynomial
  `|M((C_m)_q)| = (q - 2 m)^m` for `2 m + 1 ≤ q` (Theorem 2.1).
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeC_erase_doubleCoordHyp_zero`: restriction and
  deletion formulas for `{2 x_i = 0}` (Theorem 2.2).
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeC_doubleCoordHyp_one`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeC_erase_doubleCoordHyp_one`: restriction and
  deletion formulas for `{2 x_i = 1}` (Theorem 2.3).

## Source correspondence

- `main.tex` lines 322–433: `charQuasiPoly_shiTypeC_odd`,
  `charQuasiPoly_shiTypeC_even`, `charQuasiPoly_shiTypeC`.
- `main.tex` lines 434–548:
  `resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero`,
  `charQuasiPoly_shiTypeC_erase_doubleCoordHyp_zero`.
- `main.tex` lines 549–604:
  `resCharQuasiPoly_shiTypeC_doubleCoordHyp_one`,
  `charQuasiPoly_shiTypeC_erase_doubleCoordHyp_one`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

open Finset

/-! ### 1. Counting and coordinate helpers -/

private lemma natCard_pi_subtype {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a, DecidablePred (P a)] :
    Nat.card {f : α → β // ∀ a, P a (f a)} =
      ∏ a : α, (Finset.univ.filter (P a)).card := by
  classical
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := P)), Nat.card_eq_fintype_card,
    Fintype.card_pi]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Fintype.card_subtype]

private lemma card_filter_lt_ne {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (fun a : {s : Fin m // s ≠ i} ↦ a.1 < i)).card = i.1 := by
  have heq : (Finset.univ.filter (fun a : {s : Fin m // s ≠ i} ↦ a.1 < i)).image
      (fun a ↦ a.1.1) = Finset.range i.1 := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, Subtype.exists]
    refine ⟨fun ⟨s, _, hslt, hk⟩ ↦ hk ▸ hslt, fun hk ↦
      ⟨⟨k, lt_trans hk i.2⟩, fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega,
        hk, rfl⟩⟩
  rw [← Finset.card_image_of_injOn (fun a _ b _ h ↦ Subtype.ext (Fin.ext h)), heq,
    Finset.card_range]

private lemma card_filter_gt_ne {m : ℕ} (i : Fin m) :
    (Finset.univ.filter (fun a : {s : Fin m // s ≠ i} ↦ i < a.1)).card = m - (i.1 + 1) := by
  have heq : (Finset.univ.filter (fun a : {s : Fin m // s ≠ i} ↦ i < a.1)).image
      (fun a ↦ a.1.1) = Finset.Ico (i.1 + 1) m := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico, Subtype.exists]
    refine ⟨fun ⟨s, _, hslt, hk⟩ ↦ ⟨hk ▸ hslt, hk ▸ s.2⟩, fun ⟨h1, h2⟩ ↦
      ⟨⟨k, h2⟩, fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega, h1, rfl⟩⟩
  rw [← Finset.card_image_of_injOn (fun a _ b _ h ↦ Subtype.ext (Fin.ext h)), heq,
    Nat.card_Ico]

private lemma prod_ne_ite {m : ℕ} (i : Fin m) (c₁ c₂ : ℕ) :
    (∏ a : {s : Fin m // s ≠ i}, if a.1 < i then c₁ else c₂) =
      c₁ ^ i.1 * c₂ ^ (m - (i.1 + 1)) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, card_filter_lt_ne]
  have hnot : (Finset.univ.filter fun a : {s : Fin m // s ≠ i} ↦ ¬ a.1 < i) =
      Finset.univ.filter fun a : {s : Fin m // s ≠ i} ↦ i < a.1 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) a.2.symm, fun h ↦ not_lt.mpr (le_of_lt h)⟩
  rw [hnot, card_filter_gt_ne]

private lemma card_filter_ne_one {β : Type*} [Fintype β] [DecidableEq β] (b₁ : β) :
    (Finset.univ.filter fun b : β ↦ b ≠ b₁).card = Fintype.card β - 1 := by
  rw [show (Finset.univ.filter fun b : β ↦ b ≠ b₁) = Finset.univ.erase b₁ by
    ext b; simp [Finset.mem_erase], Finset.card_erase_of_mem (Finset.mem_univ b₁),
    Finset.card_univ]

private lemma card_filter_ne_two {β : Type*} [Fintype β] [DecidableEq β]
    {b₁ b₂ : β} (h12 : b₁ ≠ b₂) :
    (Finset.univ.filter fun b : β ↦ b ≠ b₁ ∧ b ≠ b₂).card = Fintype.card β - 2 := by
  have hs := Finset.card_sdiff_add_card_eq_card (s := ({b₁, b₂} : Finset β))
    (t := Finset.univ) (Finset.subset_univ _)
  rw [Finset.card_univ, Finset.card_pair h12] at hs
  rw [show (Finset.univ.filter fun b : β ↦ b ≠ b₁ ∧ b ≠ b₂) =
    Finset.univ \ ({b₁, b₂} : Finset β) by ext b; simp]
  omega

private lemma card_filter_ne_three {β : Type*} [Fintype β] [DecidableEq β]
    {b₁ b₂ b₃ : β} (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) :
    (Finset.univ.filter fun b : β ↦ b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃).card = Fintype.card β - 3 := by
  have hs := Finset.card_sdiff_add_card_eq_card (s := ({b₁, b₂, b₃} : Finset β))
    (t := Finset.univ) (Finset.subset_univ _)
  rw [Finset.card_univ, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair h23] at hs
  rw [show (Finset.univ.filter fun b : β ↦ b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃) =
    Finset.univ \ ({b₁, b₂, b₃} : Finset β) by ext b; simp]
  omega

private lemma card_fin_ne {m : ℕ} (i : Fin m) :
    Fintype.card {s : Fin m // s ≠ i} = m - 1 := by
  rw [Fintype.card_subtype, card_filter_ne_one, Fintype.card_fin]

private lemma circleVal_circleEquiv_symm {q : ℕ} (hq : 0 < q) (z : {z : ZMod q // 2 * z ≠ 0}) :
    circleVal q ((circleEquiv q hq).symm z) = z.1 := by
  rw [← circleEquiv_apply q hq, Equiv.apply_symm_apply]

private lemma circleEquiv_symm_circleVal {q : ℕ} (hq : 0 < q) (p : Fin ((q - 1) / 2) × Bool)
    (hp : 2 * circleVal q p ≠ 0) :
    (circleEquiv q hq).symm ⟨circleVal q p, hp⟩ = p := by
  apply (circleEquiv q hq).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext (circleEquiv_apply q hq p).symm

private lemma doubleCoordHyp_inj {m : ℕ} {i j : Fin m} {c d : ℤ}
    (h : doubleCoordHyp i c = doubleCoordHyp j d) : i = j ∧ c = d := by
  rw [doubleCoordHyp_def, doubleCoordHyp_def, mkHyperplane_eq_iff] at h
  rcases h with ⟨hα, hcd⟩ | ⟨hα, _⟩
  · have hv := LinearMap.congr_fun hα (Pi.single i (1 : ℤ))
    simp only [LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_eq_same] at hv
    by_cases hij : i = j
    · exact ⟨hij, hcd⟩
    · simp [Pi.single_eq_of_ne (Ne.symm hij)] at hv
  · exfalso
    have hv := LinearMap.congr_fun hα (Pi.single i (1 : ℤ))
    simp only [LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.proj_apply,
      Pi.single_eq_same] at hv
    by_cases hij : i = j
    · subst hij; simp at hv
    · simp [Pi.single_eq_of_ne (Ne.symm hij)] at hv

private lemma doubleCoordHyp_ne_of_mem_shiTypeD {m : ℕ} {i : Fin m} {c : ℤ}
    {H : IntegralHyperplane m} (hH : H ∈ shiTypeD m) : H ≠ doubleCoordHyp i c := by
  intro heq
  obtain ⟨a, b, hab, hD⟩ := mem_shiTypeD_iff.mp hH
  have hr : ∃ r : Fin m, (r = a ∨ r = b) ∧ r ≠ i := by
    by_cases hai : a = i
    · exact ⟨b, Or.inr rfl, hai ▸ hab.ne'⟩
    · exact ⟨a, Or.inl rfl, hai⟩
  obtain ⟨r, hrab, hri⟩ := hr
  let p : ℚ → (Fin m → ℚ) := fun t s ↦ if s = i then (c : ℚ) / 2 else if s = r then t else 0
  have hp : ∀ t : ℚ, p t ∈ H.ratHyperplane := fun t ↦ by
    rw [heq, mem_ratHyperplane_doubleCoordHyp]; simp only [p, ↓reduceIte]; ring
  have hp0 := hp 0
  have hp1 := hp 1
  have hpr : ∀ t, p t r = t := fun t ↦ by simp [p, hri]
  have hpo : ∀ {u}, u ≠ r → p 1 u = p 0 u := fun hu ↦ by simp [p, hu]
  rcases hD with rfl | rfl | rfl | rfl
  · rw [mem_ratHyperplane_diffHyp] at hp0 hp1
    rcases hrab with rfl | rfl
    · have := hpo hab.ne'; rw [hpr 0] at hp0; rw [hpr 1] at hp1; linarith
    · have := hpo hab.ne; rw [hpr 0] at hp0; rw [hpr 1] at hp1; linarith
  · rw [mem_ratHyperplane_diffHyp] at hp0 hp1
    rcases hrab with rfl | rfl
    · have := hpo hab.ne'; rw [hpr 0] at hp0; rw [hpr 1] at hp1; linarith
    · have := hpo hab.ne; rw [hpr 0] at hp0; rw [hpr 1] at hp1; linarith
  · rw [mem_ratHyperplane_sumHyp] at hp0 hp1
    rcases hrab with rfl | rfl
    · have := hpo hab.ne'; rw [hpr 0] at hp0; rw [hpr 1] at hp1; linarith
    · have := hpo hab.ne; rw [hpr 0] at hp0; rw [hpr 1] at hp1; linarith
  · rw [mem_ratHyperplane_sumHyp] at hp0 hp1
    rcases hrab with rfl | rfl
    · have := hpo hab.ne'; rw [hpr 0] at hp0; rw [hpr 1] at hp1; linarith
    · have := hpo hab.ne; rw [hpr 0] at hp0; rw [hpr 1] at hp1; linarith

private lemma zmod_zero_ne_one {q : ℕ} (hq : 2 ≤ q) : (0 : ZMod q) ≠ 1 := by
  have : Fact (1 < q) := ⟨by omega⟩
  exact zero_ne_one

private lemma mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_zero_iff {m q : ℕ} (hq : 2 ≤ q)
    (i : Fin m) {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 0) q ↔
      2 * x i = 0 ∧ (∀ s : Fin m, s ≠ i → 2 * x s ≠ 0 ∧ 2 * x s ≠ 1) ∧
      x ∈ modComplementSet (shiTypeD m) q := by
  have hi : doubleCoordHyp i 0 ∈ shiTypeC m := mem_shiTypeC_iff.mpr (Or.inl ⟨i, Or.inl rfl⟩)
  rw [mem_modHypRestrictionSet_iff_of_irred (fun H' hH' hne ↦
    not_ratHyperplane_subset_of_mem_shiTypeC hi hH' hne)]
  simp only [mem_modHyperplaneSet_doubleCoordHyp, Int.cast_zero, mem_modComplementSet_iff]
  refine ⟨fun ⟨hxi, hrest⟩ ↦ ⟨hxi, fun s hs ↦ ⟨?_, ?_⟩, fun H hHD ↦ ?_⟩,
    fun ⟨hxi, hs, hD⟩ ↦ ⟨hxi, fun H hHC hne ↦ ?_⟩⟩
  · simpa using hrest (doubleCoordHyp s 0)
      (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inl rfl⟩)) (fun h ↦ hs (doubleCoordHyp_inj h).1)
  · simpa using hrest (doubleCoordHyp s 1)
      (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inr rfl⟩)) (fun h ↦ hs (doubleCoordHyp_inj h).1)
  · exact hrest H (shiTypeD_subset_shiTypeC m hHD) (doubleCoordHyp_ne_of_mem_shiTypeD hHD)
  · rcases mem_shiTypeC_iff.mp hHC with ⟨s, rfl | rfl⟩ | hHD
    · have hsi : s ≠ i := fun h ↦ hne (h ▸ rfl)
      simpa using (hs s hsi).1
    · by_cases hsi : s = i
      · subst hsi; simp [hxi, zmod_zero_ne_one hq]
      · simpa using (hs s hsi).2
    · exact hD H hHD

private lemma mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_one_iff {m q : ℕ} (hq : 2 ≤ q)
    (i : Fin m) {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 1) q ↔
      2 * x i = 1 ∧ (∀ s : Fin m, s ≠ i → 2 * x s ≠ 0 ∧ 2 * x s ≠ 1) ∧
      x ∈ modComplementSet (shiTypeD m) q := by
  have hi : doubleCoordHyp i 1 ∈ shiTypeC m := mem_shiTypeC_iff.mpr (Or.inl ⟨i, Or.inr rfl⟩)
  rw [mem_modHypRestrictionSet_iff_of_irred (fun H' hH' hne ↦
    not_ratHyperplane_subset_of_mem_shiTypeC hi hH' hne)]
  simp only [mem_modHyperplaneSet_doubleCoordHyp, Int.cast_one, mem_modComplementSet_iff]
  refine ⟨fun ⟨hxi, hrest⟩ ↦ ⟨hxi, fun s hs ↦ ⟨?_, ?_⟩, fun H hHD ↦ ?_⟩,
    fun ⟨hxi, hs, hD⟩ ↦ ⟨hxi, fun H hHC hne ↦ ?_⟩⟩
  · simpa using hrest (doubleCoordHyp s 0)
      (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inl rfl⟩)) (fun h ↦ hs (doubleCoordHyp_inj h).1)
  · simpa using hrest (doubleCoordHyp s 1)
      (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inr rfl⟩)) (fun h ↦ hs (doubleCoordHyp_inj h).1)
  · exact hrest H (shiTypeD_subset_shiTypeC m hHD) (doubleCoordHyp_ne_of_mem_shiTypeD hHD)
  · rcases mem_shiTypeC_iff.mp hHC with ⟨s, rfl | rfl⟩ | hHD
    · by_cases hsi : s = i
      · subst hsi; simp [hxi, (zmod_zero_ne_one hq).symm]
      · simpa using (hs s hsi).1
    · have hsi : s ≠ i := fun h ↦ hne (h ▸ rfl)
      simpa using (hs s hsi).2
    · exact hD H hHD

private lemma isValidColConfig_iff_shiTypeD_circleVal {α : Type*} [LinearOrder α] {q : ℕ}
    (hq : 2 ≤ q) (f : α → Fin ((q - 1) / 2) × Bool) :
    IsValidColConfig ((q - 1) / 2) f ↔
      ∀ a b : α, a < b →
        circleVal q (f a) - circleVal q (f b) ≠ 0 ∧
        circleVal q (f a) - circleVal q (f b) ≠ 1 ∧
        circleVal q (f a) + circleVal q (f b) ≠ 0 ∧
        circleVal q (f a) + circleVal q (f b) ≠ 1 := by
  rw [isValidColConfig_iff_circleVal hq]
  refine ⟨fun ⟨hpair, hlt⟩ a b hab ↦
      ⟨sub_ne_zero.mpr (hpair a b hab.ne).1, hlt a b hab,
        (hpair a b hab.ne).2.1, (hpair a b hab.ne).2.2⟩,
    fun h ↦ ⟨fun a b hab ↦ ?_, fun a b hab ↦ (h a b hab).2.1⟩⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨sub_ne_zero.mp (h a b hlt).1, (h a b hlt).2.2.1, (h a b hlt).2.2.2⟩
  · refine ⟨(sub_ne_zero.mp (h b a hgt).1).symm, ?_, ?_⟩
    · rw [add_comm]; exact (h b a hgt).2.2.1
    · rw [add_comm]; exact (h b a hgt).2.2.2

/-! ### 2. Characteristic quasi-polynomial of the type C Shi arrangement (Theorem 2.1) -/

private noncomputable def shiTypeCColEquiv {m q : ℕ} (hq : 2 ≤ q) :
    modComplementSet (shiTypeC m) q ≃
      {f : Fin m → Fin ((q - 1) / 2) × Bool //
        IsValidColConfig ((q - 1) / 2) f ∧ ∀ s : Fin m, 2 * circleVal q (f s) ≠ 1} where
  toFun x :=
    ⟨fun s ↦ (circleEquiv q (by omega)).symm
        ⟨x.1 s, ((mem_modComplementSet_shiTypeC_iff.mp x.2).1 s).1⟩,
      by
        have hx := mem_modComplementSet_shiTypeC_iff.mp x.2
        have hval : ∀ s : Fin m, circleVal q
            ((circleEquiv q (by omega)).symm ⟨x.1 s, (hx.1 s).1⟩) = x.1 s :=
          fun s ↦ circleVal_circleEquiv_symm (by omega) ⟨x.1 s, (hx.1 s).1⟩
        refine ⟨(isValidColConfig_iff_shiTypeD_circleVal hq _).mpr fun a b hab ↦ ?_, fun s ↦ ?_⟩
        · simpa [hval] using mem_modComplementSet_shiTypeD_iff.mp hx.2 a b hab
        · rw [hval]; exact (hx.1 s).2⟩
  invFun f :=
    ⟨fun s ↦ circleVal q (f.1 s),
      mem_modComplementSet_shiTypeC_iff.mpr
        ⟨fun s ↦ ⟨two_mul_circleVal_ne_zero (by omega) (f.1 s), f.2.2 s⟩,
          mem_modComplementSet_shiTypeD_iff.mpr
            ((isValidColConfig_iff_shiTypeD_circleVal hq f.1).mp f.2.1)⟩⟩
  left_inv x := by
    apply Subtype.ext; funext s
    have hx := (mem_modComplementSet_shiTypeC_iff.mp x.2).1 s
    exact circleVal_circleEquiv_symm (by omega) ⟨x.1 s, hx.1⟩
  right_inv f := by
    apply Subtype.ext; funext s
    exact circleEquiv_symm_circleVal (by omega) (f.1 s) _

/-- Characteristic quasi-polynomial of the type C Shi arrangement for odd modulus `q ≥ 2 m + 1`
(Theorem 2.1, Section 2.1.1). -/
theorem charQuasiPoly_shiTypeC_odd {m q : ℕ} (ho : Odd q) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly (shiTypeC m) q = (q - 2 * m) ^ m := by
  by_cases hm : m = 0
  · subst hm
    rw [charQuasiPoly_def, pow_zero]
    have hcard : Nat.card (modComplementSet (shiTypeC 0) q) = Nat.card (Fin 0 → ZMod q) :=
      Nat.card_congr
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, mem_modComplementSet_shiTypeC_iff.mpr
            ⟨fun i ↦ Fin.elim0 i, mem_modComplementSet_shiTypeD_iff.mpr fun i ↦ Fin.elim0 i⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard, Nat.card_eq_fintype_card]; simp
  have hq3 : 3 ≤ q := by omega
  have hM : 0 < (q - 1) / 2 := by omega
  have hL : Fintype.card (Fin m) ≤ (q - 1) / 2 := by rw [Fintype.card_fin]; omega
  let e1 := shiTypeCColEquiv (m := m) (q := q) (by omega)
  let e2 : {f : Fin m → Fin ((q - 1) / 2) × Bool //
        IsValidColConfig ((q - 1) / 2) f ∧ ∀ s : Fin m, 2 * circleVal q (f s) ≠ 1} ≃
      {f : {f : Fin m → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        ∀ s : Fin m, 2 * circleVal q (f.1 s) ≠ 1} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
  let bLast : Fin ((q - 1) / 2 - Fintype.card (Fin m) + 1) × Bool :=
    (Fin.last ((q - 1) / 2 - Fintype.card (Fin m)), false)
  let e3 : {box : Fin m → Fin ((q - 1) / 2 - Fintype.card (Fin m) + 1) × Bool //
        ∀ s : Fin m, box s ≠ bLast} ≃
      {f : {f : Fin m → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} //
        ∀ s : Fin m, 2 * circleVal q (f.1 s) ≠ 1} :=
    (boxEquiv hL).subtypeEquiv fun box ↦ by
      have hiff : (∀ s : Fin m, box s ≠ bLast) ↔ ¬ ∃ s : Fin m, box s = bLast := by simp
      rw [hiff, ← exists_boxEquiv_col_last_false_iff hL hM box]
      simp only [not_exists, ne_eq]
      refine forall_congr' fun s ↦ not_congr ?_
      rw [two_mul_circleVal_eq_one_iff (by omega)]
      simp only [ho, true_and]
      have hlt := ((boxEquiv hL box).1 s).1.2
      exact and_congr_left fun _ ↦ by omega
  rw [charQuasiPoly_def, Nat.card_congr (e1.trans (e2.trans e3.symm)),
    natCard_pi_subtype (P := fun _ b ↦ b ≠ bLast)]
  have hcard : Fintype.card (Fin ((q - 1) / 2 - Fintype.card (Fin m) + 1) × Bool) =
      q - 2 * m + 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    rcases ho with ⟨k, rfl⟩; omega
  simp_rw [card_filter_ne_one, hcard]
  simp

/-- Characteristic quasi-polynomial of the type C Shi arrangement for even modulus `q ≥ 2 m + 1`
(Theorem 2.1, Section 2.1.2). -/
theorem charQuasiPoly_shiTypeC_even {m q : ℕ} (he : Even q) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly (shiTypeC m) q = (q - 2 * m) ^ m := by
  have hq2 : 2 ≤ q := by rcases he with ⟨k, rfl⟩; omega
  have hL : Fintype.card (Fin m) ≤ (q - 1) / 2 := by
    rw [Fintype.card_fin]; rcases he with ⟨k, rfl⟩; omega
  let e1 := shiTypeCColEquiv (m := m) (q := q) hq2
  let e2 : {f : Fin m → Fin ((q - 1) / 2) × Bool //
        IsValidColConfig ((q - 1) / 2) f ∧ ∀ s : Fin m, 2 * circleVal q (f s) ≠ 1} ≃
      {f : Fin m → Fin ((q - 1) / 2) × Bool // IsValidColConfig ((q - 1) / 2) f} :=
    Equiv.subtypeEquivRight fun f ↦
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun s ↦ two_mul_ne_one_of_even he _⟩⟩
  rw [charQuasiPoly_def, Nat.card_congr (e1.trans (e2.trans (boxEquiv hL).symm)),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fin]
  congr 1
  rcases he with ⟨k, rfl⟩; omega

/-- Characteristic quasi-polynomial of the type C Shi arrangement:
`|M((C_m)_q)| = (q - 2 m)^m` for every `q ≥ 2 m + 1` (Theorem 2.1). -/
theorem charQuasiPoly_shiTypeC {m q : ℕ} (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly (shiTypeC m) q = (q - 2 * m) ^ m := by
  rcases Nat.even_or_odd q with he | ho
  · exact charQuasiPoly_shiTypeC_even he hq
  · exact charQuasiPoly_shiTypeC_odd ho hq

/-! ### 3. Restriction on `{2 x_i = 0}` (Theorem 2.2) -/

private noncomputable def doubleCoordZeroSliceEquiv {m q : ℕ} (hq : 2 ≤ q) (i : Fin m)
    (z₀ : ZMod q) (hz₀ : 2 * z₀ = 0) :
    {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 0) q ∧ x i = z₀} ≃
    {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
      IsValidColConfig ((q - 1) / 2) f ∧
      (∀ a : {s : Fin m // s ≠ i}, 2 * circleVal q (f a) ≠ 1) ∧
      (∀ a : {s : Fin m // s ≠ i}, a.1 < i →
        circleVal q (f a) - z₀ ≠ 0 ∧ circleVal q (f a) - z₀ ≠ 1 ∧
        circleVal q (f a) + z₀ ≠ 0 ∧ circleVal q (f a) + z₀ ≠ 1) ∧
      (∀ a : {s : Fin m // s ≠ i}, i < a.1 →
        z₀ - circleVal q (f a) ≠ 0 ∧ z₀ - circleVal q (f a) ≠ 1 ∧
        z₀ + circleVal q (f a) ≠ 0 ∧ z₀ + circleVal q (f a) ≠ 1)} where
  toFun x :=
    ⟨fun a ↦ (circleEquiv q (by omega)).symm
        ⟨x.1 a.1, ((mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_zero_iff hq i).mp
          x.2.1).2.1 a.1 a.2 |>.1⟩,
      by
        have hx := (mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_zero_iff hq i).mp x.2.1
        have hD := mem_modComplementSet_shiTypeD_iff.mp hx.2.2
        have hval : ∀ a : {s : Fin m // s ≠ i},
            circleVal q ((circleEquiv q (by omega)).symm ⟨x.1 a.1, (hx.2.1 a.1 a.2).1⟩) =
              x.1 a.1 :=
          fun a ↦ circleVal_circleEquiv_symm (by omega) ⟨x.1 a.1, (hx.2.1 a.1 a.2).1⟩
        refine ⟨(isValidColConfig_iff_shiTypeD_circleVal hq _).mpr fun a b hab ↦ ?_,
          fun a ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
        · simpa [hval] using hD a.1 b.1 hab
        · rw [hval]; exact (hx.2.1 a.1 a.2).2
        · simpa [hval, x.2.2] using hD a.1 i ha
        · simpa [hval, x.2.2] using hD i a.1 ha⟩
  invFun f :=
    ⟨fun s ↦ if h : s = i then z₀ else circleVal q (f.1 ⟨s, h⟩),
      ⟨(mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_zero_iff hq i).mpr
        ⟨by simp [hz₀],
          fun s hs ↦ by
            simp only [hs, ↓reduceDIte]
            exact ⟨two_mul_circleVal_ne_zero (by omega) _, f.2.2.1 ⟨s, hs⟩⟩,
          mem_modComplementSet_shiTypeD_iff.mpr fun a b hab ↦ by
            by_cases ha : a = i
            · subst ha
              have hb : b ≠ a := hab.ne'
              simp only [↓reduceDIte, hb]
              exact f.2.2.2.2 ⟨b, hb⟩ hab
            · by_cases hb : b = i
              · subst hb
                simp only [↓reduceDIte, ha]
                exact f.2.2.2.1 ⟨a, ha⟩ hab
              · simp only [ha, hb, ↓reduceDIte]
                exact (isValidColConfig_iff_shiTypeD_circleVal hq f.1).mp f.2.1
                  ⟨a, ha⟩ ⟨b, hb⟩ hab⟩,
        by simp⟩⟩
  left_inv x := by
    apply Subtype.ext; funext s
    by_cases hs : s = i
    · subst hs; simp [x.2.2]
    · simp only [hs, ↓reduceDIte]
      have hx := ((mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_zero_iff hq i).mp x.2.1).2.1
        s hs
      exact circleVal_circleEquiv_symm (by omega) ⟨x.1 s, hx.1⟩
  right_inv f := by
    apply Subtype.ext; funext a
    dsimp only
    have hval : (if h : a.1 = i then z₀ else circleVal q (f.1 ⟨a.1, h⟩)) =
        circleVal q (f.1 a) := by
      simp only [a.2, ↓reduceDIte]
    apply (circleEquiv q (by omega)).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (by simp only [circleEquiv_apply, hval])

private lemma circleVal_ne_zero_of_pos {q : ℕ} (hq : 0 < q) (p : Fin ((q - 1) / 2) × Bool) :
    circleVal q p ≠ 0 := fun h ↦ two_mul_circleVal_ne_zero hq p (by simp [h])

private lemma not_zero_false_gt_iff {m M : ℕ} (i : Fin m)
    (hL : Fintype.card {s : Fin m // s ≠ i} ≤ M)
    (box : {s : Fin m // s ≠ i} → Fin (M - Fintype.card {s : Fin m // s ≠ i} + 1) × Bool)
    (hno : ∀ a, box a ≠ (⟨0, by omega⟩, true)) :
    (∀ a : {s : Fin m // s ≠ i}, i < a.1 →
        ¬ (((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = false)) ↔
      (∀ a : {s : Fin m // s ≠ i}, i < a.1 → box a ≠ (⟨0, by omega⟩, false)) := by
  simp_rw [boxEquiv_col_zero_false_iff_of_no_zero_true hL box hno]
  refine ⟨fun h a ha hbox ↦ ?_, fun h a ha hpair ↦ h a ha hpair.1⟩
  obtain ⟨aMax, haMaxS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun r : {s : Fin m // s ≠ i} ↦ box r = (⟨0, by omega⟩, false)) id
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox⟩⟩
  have hle : a ≤ aMax := hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox⟩)
  exact h aMax (lt_of_lt_of_le ha hle) ⟨(Finset.mem_filter.mp haMaxS).2,
    fun r hr ↦ hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩

private lemma not_last_true_gt_iff {m M : ℕ} (i : Fin m)
    (hL : Fintype.card {s : Fin m // s ≠ i} ≤ M) (hM : 0 < M)
    (box : {s : Fin m // s ≠ i} → Fin (M - Fintype.card {s : Fin m // s ≠ i} + 1) × Bool)
    (hno : ∀ a, box a ≠ (Fin.last (M - Fintype.card {s : Fin m // s ≠ i}), false)) :
    (∀ a : {s : Fin m // s ≠ i}, i < a.1 →
        ¬ (((boxEquiv hL box).1 a).1.1 = M - 1 ∧ ((boxEquiv hL box).1 a).2 = true)) ↔
      (∀ a : {s : Fin m // s ≠ i}, i < a.1 →
        box a ≠ (Fin.last (M - Fintype.card {s : Fin m // s ≠ i}), true)) := by
  simp_rw [boxEquiv_col_last_true_iff_of_no_last_false hL hM box hno]
  refine ⟨fun h a ha hbox ↦ ?_, fun h a ha hpair ↦ h a ha hpair.1⟩
  obtain ⟨aMax, haMaxS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun r : {s : Fin m // s ≠ i} ↦
      box r = (Fin.last (M - Fintype.card {s : Fin m // s ≠ i}), true)) id
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox⟩⟩
  have hle : a ≤ aMax := hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox⟩)
  exact h aMax (lt_of_lt_of_le ha hle) ⟨(Finset.mem_filter.mp haMaxS).2,
    fun r hr ↦ hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩

private lemma zero_slice_cond_iff {m q : ℕ} (hq3 : 3 ≤ q) (i : Fin m)
    (f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool) :
    ((∀ a : {s : Fin m // s ≠ i}, a.1 < i →
        circleVal q (f a) - 0 ≠ 0 ∧ circleVal q (f a) - 0 ≠ 1 ∧
        circleVal q (f a) + 0 ≠ 0 ∧ circleVal q (f a) + 0 ≠ 1) ∧
      (∀ a : {s : Fin m // s ≠ i}, i < a.1 →
        0 - circleVal q (f a) ≠ 0 ∧ 0 - circleVal q (f a) ≠ 1 ∧
        0 + circleVal q (f a) ≠ 0 ∧ 0 + circleVal q (f a) ≠ 1)) ↔
    ((∀ a : {s : Fin m // s ≠ i}, ¬ ((f a).1.1 = 0 ∧ (f a).2 = true)) ∧
      (∀ a : {s : Fin m // s ≠ i}, i < a.1 → ¬ ((f a).1.1 = 0 ∧ (f a).2 = false))) := by
  refine ⟨fun ⟨hlt, hgt⟩ ↦ ⟨fun a ↦ ?_, fun a ha ↦ ?_⟩,
    fun ⟨h0t, h0f⟩ ↦ ⟨fun a _ ↦ ?_, fun a ha ↦ ?_⟩⟩
  · rw [← circleVal_eq_one_iff hq3]
    rcases lt_or_gt_of_ne a.2 with h | h
    · simpa using (hlt a h).2.1
    · simpa using (hgt a h).2.2.2
  · rw [← circleVal_eq_neg_one_iff hq3]
    intro h; apply (hgt a ha).2.1; simp [h]
  · have hne0 := circleVal_ne_zero_of_pos (by omega) (f a)
    have hne1 : circleVal q (f a) ≠ 1 := by rw [ne_eq, circleVal_eq_one_iff hq3]; exact h0t a
    simp [hne0, hne1]
  · have hne0 := circleVal_ne_zero_of_pos (by omega) (f a)
    have hne1 : circleVal q (f a) ≠ 1 := by rw [ne_eq, circleVal_eq_one_iff hq3]; exact h0t a
    have hnem1 : circleVal q (f a) ≠ -1 := by
      rw [ne_eq, circleVal_eq_neg_one_iff hq3]; exact h0f a ha
    refine ⟨by simp [hne0], fun h ↦ hnem1 ?_, by simp [hne0], by simp [hne1]⟩
    rw [zero_sub, neg_eq_iff_eq_neg] at h; exact h

private lemma resCharQuasiPoly_doubleCoordHyp_zero_odd {m q : ℕ} (i : Fin m)
    (ho : Odd q) (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 0) q =
      (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1 := by
  have hm : 0 < m := i.pos
  have hq3 : 3 ≤ q := by omega
  have hM : 0 < (q - 1) / 2 := by omega
  have hL : Fintype.card {s : Fin m // s ≠ i} ≤ (q - 1) / 2 := by rw [card_fin_ne]; omega
  let e0 : modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 0) q ≃
      {x : Fin m → ZMod q //
        x ∈ modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 0) q ∧ x i = 0} :=
    { toFun := fun x ↦ ⟨x.1, x.2, (two_mul_eq_zero_iff_odd ho).mp
        ((mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_zero_iff (by omega) i).mp x.2).1⟩
      invFun := fun x ↦ ⟨x.1, x.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e1 := e0.trans (doubleCoordZeroSliceEquiv (q := q) (by omega) i 0 (mul_zero 2))
  let e2 : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
        IsValidColConfig ((q - 1) / 2) f ∧
        (∀ a, 2 * circleVal q (f a) ≠ 1) ∧
        (∀ a, a.1 < i →
          circleVal q (f a) - 0 ≠ 0 ∧ circleVal q (f a) - 0 ≠ 1 ∧
          circleVal q (f a) + 0 ≠ 0 ∧ circleVal q (f a) + 0 ≠ 1) ∧
        (∀ a, i < a.1 →
          0 - circleVal q (f a) ≠ 0 ∧ 0 - circleVal q (f a) ≠ 1 ∧
          0 + circleVal q (f a) ≠ 0 ∧ 0 + circleVal q (f a) ≠ 1)} ≃
      {f : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
          IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
        (∀ a, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false)) ∧
        (∀ a, i < a.1 → ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = false))} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <| Equiv.subtypeEquivRight fun f ↦ by
      rw [zero_slice_cond_iff hq3 i f.1]
      have h2_iff : (∀ a, 2 * circleVal q (f.1 a) ≠ 1) ↔
          ∀ a, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false) := by
        refine forall_congr' fun a ↦ ?_
        rw [ne_eq, two_mul_circleVal_eq_one_iff (by omega)]
        simp only [ho, true_and]
        have hlt := (f.1 a).1.2
        exact not_congr (and_congr_left fun _ ↦ by omega)
      rw [h2_iff]; tauto
  let K := (q - 1) / 2 - Fintype.card {s : Fin m // s ≠ i} + 1
  let b0t : Fin K × Bool := (⟨0, by omega⟩, true)
  let blf : Fin K × Bool := (Fin.last ((q - 1) / 2 - Fintype.card {s : Fin m // s ≠ i}), false)
  let b0f : Fin K × Bool := (⟨0, by omega⟩, false)
  let e3 : {box : {s : Fin m // s ≠ i} → Fin K × Bool //
        ∀ a : {s : Fin m // s ≠ i},
          if a.1 < i then box a ≠ b0t ∧ box a ≠ blf
          else box a ≠ b0t ∧ box a ≠ blf ∧ box a ≠ b0f} ≃
      {f : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
          IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
        (∀ a, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false)) ∧
        (∀ a, i < a.1 → ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = false))} :=
    (boxEquiv hL).subtypeEquiv fun box ↦ by
      have h1 : (∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = true)) ↔
          ∀ a, box a ≠ b0t := by
        rw [show (∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = true)) ↔
          ¬ ∃ a, ((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = true by simp,
          exists_boxEquiv_col_zero_true_iff hL box]
        simp [b0t]
      have h2 : (∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = (q - 1) / 2 - 1 ∧
            ((boxEquiv hL box).1 a).2 = false)) ↔ ∀ a, box a ≠ blf := by
        rw [show (∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = (q - 1) / 2 - 1 ∧
            ((boxEquiv hL box).1 a).2 = false)) ↔
          ¬ ∃ a, ((boxEquiv hL box).1 a).1.1 = (q - 1) / 2 - 1 ∧
            ((boxEquiv hL box).1 a).2 = false by simp,
          exists_boxEquiv_col_last_false_iff hL hM box]
        simp [blf]
      rw [h1, h2]
      refine ⟨fun h ↦ ?_, fun ⟨h0t, hlf, h0f⟩ a ↦ ?_⟩
      · have h0t : ∀ a, box a ≠ b0t := fun a ↦ by
          have ha := h a; split_ifs at ha <;> exact ha.1
        have hlf : ∀ a, box a ≠ blf := fun a ↦ by
          have ha := h a; split_ifs at ha
          · exact ha.2
          · exact ha.2.1
        refine ⟨h0t, hlf, (not_zero_false_gt_iff i hL box h0t).mpr fun a ha ↦ ?_⟩
        have ha' := h a
        rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (le_of_lt ha) hlt).elim] at ha'
        exact ha'.2.2
      · split_ifs with ha
        · exact ⟨h0t a, hlf a⟩
        · exact ⟨h0t a, hlf a,
            (not_zero_false_gt_iff i hL box h0t).mp h0f a
              (lt_of_le_of_ne (not_lt.mp ha) a.2.symm)⟩
  rw [resCharQuasiPoly_def, Nat.card_congr (e1.trans (e2.trans e3.symm)),
    natCard_pi_subtype (α := {s : Fin m // s ≠ i}) (β := Fin K × Bool)
      (P := fun (a : {s : Fin m // s ≠ i}) (b : Fin K × Bool) ↦
        if a.1 < i then b ≠ b0t ∧ b ≠ blf else b ≠ b0t ∧ b ≠ blf ∧ b ≠ b0f)]
  have hcard : Fintype.card (Fin K × Bool) = q - 2 * m + 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    dsimp only [K]; rw [card_fin_ne]; rcases ho with ⟨k, rfl⟩; omega
  have h0t_lf : b0t ≠ blf := by simp [b0t, blf]
  have h0t_0f : b0t ≠ b0f := by simp [b0t, b0f]
  have hlf_0f : blf ≠ b0f := by
    intro h
    have hv := congrArg (fun p : Fin K × Bool ↦ p.1.1) h
    simp only [blf, b0f, Fin.val_last, card_fin_ne] at hv
    omega
  have hprod : (∏ a : {s : Fin m // s ≠ i},
      (Finset.univ.filter fun b : Fin K × Bool ↦
        if a.1 < i then b ≠ b0t ∧ b ≠ blf else b ≠ b0t ∧ b ≠ blf ∧ b ≠ b0f).card) =
      ∏ a : {s : Fin m // s ≠ i}, if a.1 < i then q - 2 * m + 1 else q - 2 * m := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    split_ifs
    · rw [card_filter_ne_two h0t_lf, hcard]; omega
    · rw [card_filter_ne_three h0t_lf h0t_0f hlf_0f, hcard]; omega
  rw [hprod, prod_ne_ite, mul_comm]

private lemma card_doubleCoordHyp_zero_even_zero {m q : ℕ} (i : Fin m)
    (he : Even q) (hq : 2 * m + 1 ≤ q) :
    Nat.card {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 0) q ∧ x i = 0} =
      (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1 := by
  have hm : 0 < m := i.pos
  have hq4 : 4 ≤ q := by rcases he with ⟨k, rfl⟩; omega
  have hL : Fintype.card {s : Fin m // s ≠ i} ≤ (q - 1) / 2 := by
    rw [card_fin_ne]; rcases he with ⟨k, rfl⟩; omega
  let e1 := doubleCoordZeroSliceEquiv (q := q) (by omega) i 0 (mul_zero 2)
  let e2 : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
        IsValidColConfig ((q - 1) / 2) f ∧
        (∀ a, 2 * circleVal q (f a) ≠ 1) ∧
        (∀ a, a.1 < i →
          circleVal q (f a) - 0 ≠ 0 ∧ circleVal q (f a) - 0 ≠ 1 ∧
          circleVal q (f a) + 0 ≠ 0 ∧ circleVal q (f a) + 0 ≠ 1) ∧
        (∀ a, i < a.1 →
          0 - circleVal q (f a) ≠ 0 ∧ 0 - circleVal q (f a) ≠ 1 ∧
          0 + circleVal q (f a) ≠ 0 ∧ 0 + circleVal q (f a) ≠ 1)} ≃
      {f : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
          IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
        (∀ a, i < a.1 → ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = false))} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <| Equiv.subtypeEquivRight fun f ↦ by
      rw [zero_slice_cond_iff (by omega) i f.1]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ two_mul_ne_one_of_even he _, h⟩⟩
  let K := (q - 1) / 2 - Fintype.card {s : Fin m // s ≠ i} + 1
  let b0t : Fin K × Bool := (⟨0, by omega⟩, true)
  let b0f : Fin K × Bool := (⟨0, by omega⟩, false)
  let e3 : {box : {s : Fin m // s ≠ i} → Fin K × Bool //
        ∀ a : {s : Fin m // s ≠ i},
          if a.1 < i then box a ≠ b0t else box a ≠ b0t ∧ box a ≠ b0f} ≃
      {f : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
          IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = true)) ∧
        (∀ a, i < a.1 → ¬ ((f.1 a).1.1 = 0 ∧ (f.1 a).2 = false))} :=
    (boxEquiv hL).subtypeEquiv fun box ↦ by
      have h1 : (∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = true)) ↔
          ∀ a, box a ≠ b0t := by
        rw [show (∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = true)) ↔
          ¬ ∃ a, ((boxEquiv hL box).1 a).1.1 = 0 ∧ ((boxEquiv hL box).1 a).2 = true by simp,
          exists_boxEquiv_col_zero_true_iff hL box]
        simp [b0t]
      rw [h1]
      refine ⟨fun h ↦ ?_, fun ⟨h0t, h0f⟩ a ↦ ?_⟩
      · have h0t : ∀ a, box a ≠ b0t := fun a ↦ by
          have ha := h a; split_ifs at ha
          · exact ha
          · exact ha.1
        refine ⟨h0t, (not_zero_false_gt_iff i hL box h0t).mpr fun a ha ↦ ?_⟩
        have ha' := h a
        rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (le_of_lt ha) hlt).elim] at ha'
        exact ha'.2
      · split_ifs with ha
        · exact h0t a
        · exact ⟨h0t a, (not_zero_false_gt_iff i hL box h0t).mp h0f a
            (lt_of_le_of_ne (not_lt.mp ha) a.2.symm)⟩
  rw [Nat.card_congr (e1.trans (e2.trans e3.symm)),
    natCard_pi_subtype (α := {s : Fin m // s ≠ i}) (β := Fin K × Bool)
      (P := fun (a : {s : Fin m // s ≠ i}) (b : Fin K × Bool) ↦
        if a.1 < i then b ≠ b0t else b ≠ b0t ∧ b ≠ b0f)]
  have hcard : Fintype.card (Fin K × Bool) = q - 2 * m + 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    dsimp only [K]; rw [card_fin_ne]; rcases he with ⟨k, rfl⟩; omega
  have h0t_0f : b0t ≠ b0f := by simp [b0t, b0f]
  have hprod : (∏ a : {s : Fin m // s ≠ i},
      (Finset.univ.filter fun b : Fin K × Bool ↦
        if a.1 < i then b ≠ b0t else b ≠ b0t ∧ b ≠ b0f).card) =
      ∏ a : {s : Fin m // s ≠ i}, if a.1 < i then q - 2 * m + 1 else q - 2 * m := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    split_ifs
    · rw [card_filter_ne_one, hcard]; omega
    · rw [card_filter_ne_two h0t_0f, hcard]; omega
  rw [hprod, prod_ne_ite, mul_comm]

private lemma card_doubleCoordHyp_zero_even_half {m q : ℕ} (i : Fin m)
    (he : Even q) (hq : 2 * m + 1 ≤ q) :
    Nat.card {x : Fin m → ZMod q //
      x ∈ modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 0) q ∧ x i = halfMod q} =
      (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1 := by
  have hm : 0 < m := i.pos
  have hq4 : 4 ≤ q := by rcases he with ⟨k, rfl⟩; omega
  have hM : 0 < (q - 1) / 2 := by rcases he with ⟨k, rfl⟩; omega
  have hL : Fintype.card {s : Fin m // s ≠ i} ≤ (q - 1) / 2 := by
    rw [card_fin_ne]; rcases he with ⟨k, rfl⟩; omega
  have h2half : 2 * halfMod q = 0 := by
    rw [halfMod_def]
    exact (two_mul_eq_zero_iff_even he (by omega)).mpr (Or.inr rfl)
  let e1 := doubleCoordZeroSliceEquiv (q := q) (by omega) i (halfMod q) h2half
  let e2 : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
        IsValidColConfig ((q - 1) / 2) f ∧
        (∀ a, 2 * circleVal q (f a) ≠ 1) ∧
        (∀ a, a.1 < i →
          circleVal q (f a) - halfMod q ≠ 0 ∧ circleVal q (f a) - halfMod q ≠ 1 ∧
          circleVal q (f a) + halfMod q ≠ 0 ∧ circleVal q (f a) + halfMod q ≠ 1) ∧
        (∀ a, i < a.1 →
          halfMod q - circleVal q (f a) ≠ 0 ∧ halfMod q - circleVal q (f a) ≠ 1 ∧
          halfMod q + circleVal q (f a) ≠ 0 ∧ halfMod q + circleVal q (f a) ≠ 1)} ≃
      {f : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
          IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false)) ∧
        (∀ a, i < a.1 → ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = true))} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <| Equiv.subtypeEquivRight fun f ↦ by
      have hne_sub : ∀ p, circleVal q p - halfMod q ≠ 0 := fun p h ↦ by
        have h1 : circleVal q p = halfMod q := sub_eq_zero.mp h
        exact two_mul_circleVal_ne_zero (by omega) p (by rw [h1, h2half])
      have hne_add : ∀ p, circleVal q p + halfMod q ≠ 0 := fun p h ↦ by
        have h1 : circleVal q p = -halfMod q := eq_neg_of_add_eq_zero_left h
        exact two_mul_circleVal_ne_zero (by omega) p (by rw [h1, mul_neg, h2half, neg_zero])
      have hne_rsub : ∀ p, halfMod q - circleVal q p ≠ 0 := fun p h ↦
        hne_sub p (by rw [← neg_sub, h, neg_zero])
      have hne_radd : ∀ p, halfMod q + circleVal q p ≠ 0 := fun p h ↦
        hne_add p (by rw [add_comm, h])
      refine ⟨fun ⟨_, hlt, hgt⟩ ↦ ⟨fun a ↦ ?_, fun a ha ↦ ?_⟩,
        fun ⟨hlf, hlt'⟩ ↦ ⟨fun a ↦ two_mul_ne_one_of_even he _, fun a _ ↦ ?_, fun a ha ↦ ?_⟩⟩
      · intro h
        have h1 : (f.1 a).1.1 + 1 = (q - 1) / 2 ∧ (f.1 a).2 = false := ⟨by omega, h.2⟩
        rcases lt_or_gt_of_ne a.2 with hlt_i | hgt_i
        · exact (hlt a hlt_i).2.1
            (by rw [halfMod_def]; exact (circleVal_sub_halfMod_eq_one_iff he hq4).mpr h1)
        · exact (hgt a hgt_i).2.2.2
            (by rw [halfMod_def]; exact (halfMod_add_circleVal_eq_one_iff he hq4).mpr h1)
      · intro h
        have h1 : (f.1 a).1.1 + 1 = (q - 1) / 2 ∧ (f.1 a).2 = true := ⟨by omega, h.2⟩
        exact (hgt a ha).2.1
          (by rw [halfMod_def]; exact (halfMod_sub_circleVal_eq_one_iff he hq4).mpr h1)
      · refine ⟨hne_sub _, fun h ↦ ?_, hne_add _, fun h ↦ ?_⟩
        · rw [halfMod_def, circleVal_sub_halfMod_eq_one_iff he hq4] at h
          exact hlf a ⟨by omega, h.2⟩
        · rw [add_comm, halfMod_def, halfMod_add_circleVal_eq_one_iff he hq4] at h
          exact hlf a ⟨by omega, h.2⟩
      · refine ⟨hne_rsub _, fun h ↦ ?_, hne_radd _, fun h ↦ ?_⟩
        · rw [halfMod_def, halfMod_sub_circleVal_eq_one_iff he hq4] at h
          exact hlt' a ha ⟨by omega, h.2⟩
        · rw [halfMod_def, halfMod_add_circleVal_eq_one_iff he hq4] at h
          exact hlf a ⟨by omega, h.2⟩
  let K := (q - 1) / 2 - Fintype.card {s : Fin m // s ≠ i} + 1
  let blf : Fin K × Bool := (Fin.last ((q - 1) / 2 - Fintype.card {s : Fin m // s ≠ i}), false)
  let blt : Fin K × Bool := (Fin.last ((q - 1) / 2 - Fintype.card {s : Fin m // s ≠ i}), true)
  let e3 : {box : {s : Fin m // s ≠ i} → Fin K × Bool //
        ∀ a : {s : Fin m // s ≠ i},
          if a.1 < i then box a ≠ blf else box a ≠ blf ∧ box a ≠ blt} ≃
      {f : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2) × Bool //
          IsValidColConfig ((q - 1) / 2) f} //
        (∀ a, ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = false)) ∧
        (∀ a, i < a.1 → ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 ∧ (f.1 a).2 = true))} :=
    (boxEquiv hL).subtypeEquiv fun box ↦ by
      have h1 : (∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = (q - 1) / 2 - 1 ∧
            ((boxEquiv hL box).1 a).2 = false)) ↔ ∀ a, box a ≠ blf := by
        rw [show (∀ a, ¬ (((boxEquiv hL box).1 a).1.1 = (q - 1) / 2 - 1 ∧
            ((boxEquiv hL box).1 a).2 = false)) ↔
          ¬ ∃ a, ((boxEquiv hL box).1 a).1.1 = (q - 1) / 2 - 1 ∧
            ((boxEquiv hL box).1 a).2 = false by simp,
          exists_boxEquiv_col_last_false_iff hL hM box]
        simp [blf]
      rw [h1]
      refine ⟨fun h ↦ ?_, fun ⟨hlf, hlt⟩ a ↦ ?_⟩
      · have hlf : ∀ a, box a ≠ blf := fun a ↦ by
          have ha := h a; split_ifs at ha
          · exact ha
          · exact ha.1
        refine ⟨hlf, (not_last_true_gt_iff i hL hM box hlf).mpr fun a ha ↦ ?_⟩
        have ha' := h a
        rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (le_of_lt ha) hlt).elim] at ha'
        exact ha'.2
      · split_ifs with ha
        · exact hlf a
        · exact ⟨hlf a, (not_last_true_gt_iff i hL hM box hlf).mp hlt a
            (lt_of_le_of_ne (not_lt.mp ha) a.2.symm)⟩
  rw [Nat.card_congr (e1.trans (e2.trans e3.symm)),
    natCard_pi_subtype (α := {s : Fin m // s ≠ i}) (β := Fin K × Bool)
      (P := fun (a : {s : Fin m // s ≠ i}) (b : Fin K × Bool) ↦
        if a.1 < i then b ≠ blf else b ≠ blf ∧ b ≠ blt)]
  have hcard : Fintype.card (Fin K × Bool) = q - 2 * m + 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    dsimp only [K]; rw [card_fin_ne]; rcases he with ⟨k, rfl⟩; omega
  have hlf_lt : blf ≠ blt := by simp [blf, blt]
  have hprod : (∏ a : {s : Fin m // s ≠ i},
      (Finset.univ.filter fun b : Fin K × Bool ↦
        if a.1 < i then b ≠ blf else b ≠ blf ∧ b ≠ blt).card) =
      ∏ a : {s : Fin m // s ≠ i}, if a.1 < i then q - 2 * m + 1 else q - 2 * m := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    split_ifs
    · rw [card_filter_ne_one, hcard]; omega
    · rw [card_filter_ne_two hlf_lt, hcard]; omega
  rw [hprod, prod_ne_ite, mul_comm]

private lemma halfMod_ne_zero_of_even {q : ℕ} (he : Even q) (hq : 2 ≤ q) :
    halfMod q ≠ 0 := by
  intro h
  have : NeZero q := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rw [halfMod_def, ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  rcases he with ⟨k, rfl⟩; omega

/-- Characteristic quasi-polynomial of the restriction of the type C Shi arrangement to
`{2 x_i = 0}` for `q ≥ 2 m + 1` (Theorem 2.2). -/
theorem resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero {m q : ℕ} (i : Fin m)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 0) q =
      if Odd q then (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1
      else 2 * (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1 := by
  rcases Nat.even_or_odd q with he | ho
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_odd_iff_even.mpr he h).elim]
    have hm : 0 < m := i.pos
    have hq2 : 2 ≤ q := by omega
    have : NeZero q := ⟨by omega⟩
    let S0 : Set (Fin m → ZMod q) :=
      {x | x ∈ modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 0) q ∧ x i = 0}
    let Sh : Set (Fin m → ZMod q) :=
      {x | x ∈ modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 0) q ∧ x i = halfMod q}
    have hunion : modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 0) q = S0 ∪ Sh := by
      ext x
      simp only [Set.mem_union, S0, Sh, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have h2 := ((mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_zero_iff hq2 i).mp hx).1
      rcases (two_mul_eq_zero_iff_even he hq2).mp h2 with h0 | hh
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, by rw [halfMod_def]; exact hh⟩
    have hdisj : Disjoint S0 Sh := Set.disjoint_left.mpr fun x hx0 hxh ↦
      halfMod_ne_zero_of_even he hq2 (hxh.2.symm.trans hx0.2)
    have hS0 : Nat.card S0 = (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1 :=
      card_doubleCoordHyp_zero_even_zero i he hq
    have hSh : Nat.card Sh = (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1 :=
      card_doubleCoordHyp_zero_even_half i he hq
    rw [resCharQuasiPoly_def, hunion, Nat.card_coe_set_eq, Set.ncard_union_eq hdisj,
      ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hS0, hSh]
    ring
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ho).elim]
    exact resCharQuasiPoly_doubleCoordHyp_zero_odd i ho hq

/-- Characteristic quasi-polynomial of the deletion `C_m \ {2 x_i = 0}` for `q ≥ 2 m + 1`
(Theorem 2.2 via deletion-restriction). -/
theorem charQuasiPoly_shiTypeC_erase_doubleCoordHyp_zero {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i : Fin m) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeC m).erase (doubleCoordHyp i 0)) q =
      (q - 2 * m) ^ m +
        if Odd q then (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1
        else 2 * (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1 := by
  have hmem : doubleCoordHyp i 0 ∈ shiTypeC m := mem_shiTypeC_iff.mpr (Or.inl ⟨i, Or.inl rfl⟩)
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hmem hH' hne) (by omega),
    charQuasiPoly_shiTypeC hq, resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero i hq]

/-! ### 4. Restriction on `{2 x_i = 1}` (Theorem 2.3) -/

private lemma two_mul_eq_one_iff_odd {q : ℕ} (ho : Odd q) (hq : 3 ≤ q) {z : ZMod q} :
    2 * z = 1 ↔ z = circleVal q (⟨(q - 1) / 2 - 1, by omega⟩, false) := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have h2ne0 : 2 * z ≠ 0 := by rw [hz]; exact (zmod_zero_ne_one (by omega)).symm
    set p := (circleEquiv q (by omega)).symm ⟨z, h2ne0⟩
    have hpval : circleVal q p = z := circleVal_circleEquiv_symm (by omega) ⟨z, h2ne0⟩
    rw [← hpval] at hz ⊢
    obtain ⟨_, h1, h2⟩ := (two_mul_circleVal_eq_one_iff (by omega)).mp hz
    exact congrArg (circleVal q) (Prod.ext (Fin.ext (by dsimp only; omega)) h2)
  · rw [hz, two_mul_circleVal_eq_one_iff (by omega)]
    exact ⟨ho, by dsimp only; omega, rfl⟩

private lemma not_last_false_lt_iff {m M : ℕ} (i : Fin m)
    (hL : Fintype.card {s : Fin m // s ≠ i} ≤ M) (hM : 0 < M)
    (box : {s : Fin m // s ≠ i} → Fin (M - Fintype.card {s : Fin m // s ≠ i} + 1) × Bool) :
    (∀ a : {s : Fin m // s ≠ i}, a.1 < i →
        ¬ (((boxEquiv hL box).1 a).1.1 = M - 1 ∧ ((boxEquiv hL box).1 a).2 = false)) ↔
      (∀ a : {s : Fin m // s ≠ i}, a.1 < i →
        box a ≠ (Fin.last (M - Fintype.card {s : Fin m // s ≠ i}), false)) := by
  simp_rw [boxEquiv_col_last_false_iff hL hM box]
  refine ⟨fun h a ha hbox ↦ ?_, fun h a ha hpair ↦ h a ha hpair.1⟩
  obtain ⟨aMin, haMinS, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun r : {s : Fin m // s ≠ i} ↦
      box r = (Fin.last (M - Fintype.card {s : Fin m // s ≠ i}), false)) id
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox⟩⟩
  have hle : aMin ≤ a := hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbox⟩)
  exact h aMin (lt_of_le_of_lt hle ha) ⟨(Finset.mem_filter.mp haMinS).2,
    fun r hr ↦ hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩

private lemma circleVal_castCol_symm {q M' : ℕ} (hq0 : 0 < q) (hM' : M' ≤ (q - 1) / 2)
    (z : ZMod q) (hz : 2 * z ≠ 0)
    (hcol : ((circleEquiv q hq0).symm ⟨z, hz⟩).1.1 < M') :
    circleVal q (Fin.castLE hM' ⟨((circleEquiv q hq0).symm ⟨z, hz⟩).1.1, hcol⟩,
      ((circleEquiv q hq0).symm ⟨z, hz⟩).2) = z := by
  have heq : (Fin.castLE hM' ⟨((circleEquiv q hq0).symm ⟨z, hz⟩).1.1, hcol⟩,
      ((circleEquiv q hq0).symm ⟨z, hz⟩).2) =
      (circleEquiv q hq0).symm ⟨z, hz⟩ :=
    Prod.ext (Fin.ext rfl) rfl
  rw [heq]
  exact circleVal_circleEquiv_symm hq0 ⟨z, hz⟩

private lemma symm_eq_of_val_eq_castCol {q M' : ℕ} (hq0 : 0 < q) (hM' : M' ≤ (q - 1) / 2)
    {z : ZMod q} {hz : 2 * z ≠ 0} {p : Fin M' × Bool}
    (hzp : z = circleVal q (Fin.castLE hM' p.1, p.2))
    (hcol : ((circleEquiv q hq0).symm ⟨z, hz⟩).1.1 < M') :
    (⟨((circleEquiv q hq0).symm ⟨z, hz⟩).1.1, hcol⟩,
      ((circleEquiv q hq0).symm ⟨z, hz⟩).2) = p := by
  have hs : (circleEquiv q hq0).symm ⟨z, hz⟩ = (Fin.castLE hM' p.1, p.2) := by
    apply (circleEquiv q hq0).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (by rw [circleEquiv_apply]; exact hzp)
  have h1 : ((circleEquiv q hq0).symm ⟨z, hz⟩).1.1 = p.1.1 := by
    simpa [Fin.val_castLE] using congrArg (fun u ↦ u.1.1) hs
  have h2 : ((circleEquiv q hq0).symm ⟨z, hz⟩).2 = p.2 := congrArg Prod.snd hs
  exact Prod.ext (Fin.ext h1) h2

private lemma doubleCoordOne_col_lt {m q : ℕ} (i : Fin m) (ho : Odd q) (hq3 : 3 ≤ q)
    {x : Fin m → ZMod q} (hx : x ∈ modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 1) q)
    (a : {s : Fin m // s ≠ i}) :
    ((circleEquiv q (by omega)).symm
      ⟨x a.1, (((mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_one_iff
        (by omega) i).mp hx).2.1 a.1 a.2).1⟩).1.1 < (q - 1) / 2 - 1 := by
  have hx' := (mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_one_iff (by omega) i).mp hx
  let p_i : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, false)
  have hxi : x i = circleVal q p_i := (two_mul_eq_one_iff_odd ho hq3).mp hx'.1
  have hD := mem_modComplementSet_shiTypeD_iff.mp hx'.2.2
  set p := (circleEquiv q (by omega)).symm ⟨x a.1, (hx'.2.1 a.1 a.2).1⟩
  have hpv : circleVal q p = x a.1 :=
    circleVal_circleEquiv_symm (by omega) ⟨x a.1, (hx'.2.1 a.1 a.2).1⟩
  have hne_col : p.1 ≠ p_i.1 := by
    rw [← circleVal_ne_and_add_ne_zero_iff (by omega), hpv, ← hxi]
    rcases lt_or_gt_of_ne a.2 with hlt | hgt
    · have h := hD a.1 i hlt
      exact ⟨sub_ne_zero.mp h.1, h.2.2.1⟩
    · have h := hD i a.1 hgt
      exact ⟨(sub_ne_zero.mp h.1).symm, by rw [add_comm]; exact h.2.2.1⟩
  have hlt_M := p.1.2
  have hne_val : p.1.1 ≠ (q - 1) / 2 - 1 := fun h ↦ hne_col (Fin.ext h)
  omega

private noncomputable def doubleCoordOneToVec {m q : ℕ} (i : Fin m) (ho : Odd q) (hq3 : 3 ≤ q)
    (x : modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 1) q)
    (a : {s : Fin m // s ≠ i}) : Fin ((q - 1) / 2 - 1) × Bool :=
  (⟨((circleEquiv q (by omega)).symm
      ⟨x.1 a.1, (((mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_one_iff
        (by omega) i).mp x.2).2.1 a.1 a.2).1⟩).1.1,
    doubleCoordOne_col_lt i ho hq3 x.2 a⟩,
   ((circleEquiv q (by omega)).symm
      ⟨x.1 a.1, (((mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_one_iff
        (by omega) i).mp x.2).2.1 a.1 a.2).1⟩).2)

private lemma doubleCoordOneToVec_mem {m q : ℕ} (i : Fin m) (ho : Odd q) (hq3 : 3 ≤ q)
    (hM' : 0 < (q - 1) / 2 - 1)
    (x : modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 1) q) :
    IsValidColConfig ((q - 1) / 2 - 1) (doubleCoordOneToVec i ho hq3 x) ∧
      ∀ a : {s : Fin m // s ≠ i}, a.1 < i →
        ¬ ((doubleCoordOneToVec i ho hq3 x a).1.1 = (q - 1) / 2 - 1 - 1 ∧
          (doubleCoordOneToVec i ho hq3 x a).2 = false) := by
  let p_i : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, false)
  let castCol : Fin ((q - 1) / 2 - 1) → Fin ((q - 1) / 2) := Fin.castLE (by omega)
  have hcast_ne_pi : ∀ c : Fin ((q - 1) / 2 - 1), castCol c ≠ p_i.1 := fun c h ↦ by
    have hv := congrArg Fin.val h
    simp only [castCol, Fin.val_castLE, p_i] at hv
    have := c.2; omega
  have hx := (mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_one_iff (by omega) i).mp x.2
  have hxi : x.1 i = circleVal q p_i := (two_mul_eq_one_iff_odd ho hq3).mp hx.1
  have hD := mem_modComplementSet_shiTypeD_iff.mp hx.2.2
  have hcast_eq : ∀ a, circleVal q
      (castCol (doubleCoordOneToVec i ho hq3 x a).1,
        (doubleCoordOneToVec i ho hq3 x a).2) = x.1 a.1 := fun a ↦
    circleVal_castCol_symm (by omega) (by omega) (x.1 a.1) _ _
  have hvalidM : IsValidColConfig ((q - 1) / 2)
      (fun a ↦ (castCol (doubleCoordOneToVec i ho hq3 x a).1,
        (doubleCoordOneToVec i ho hq3 x a).2)) :=
    (isValidColConfig_iff_shiTypeD_circleVal (by omega) _).mpr fun a b hab ↦ by
      simpa [hcast_eq] using hD a.1 b.1 hab
  rw [isValidColConfig_def] at hvalidM ⊢
  refine ⟨⟨fun a b hab heq ↦ hvalidM.1 a b hab
      (Fin.ext (by simpa [castCol] using congrArg Fin.val heq)),
    hvalidM.2.1, hvalidM.2.2.1, hvalidM.2.2.2⟩, fun a ha hbad ↦ ?_⟩
  have hsub := (hD a.1 i ha).2.1
  rw [← hcast_eq a, hxi] at hsub
  apply hsub
  rw [circleVal_sub_eq_one_iff_of_col_ne (by omega)
    (p₁ := (castCol (doubleCoordOneToVec i ho hq3 x a).1,
      (doubleCoordOneToVec i ho hq3 x a).2))
    (p₂ := p_i) (hcast_ne_pi (doubleCoordOneToVec i ho hq3 x a).1)]
  exact Or.inr ⟨hbad.2, rfl, by simp only [castCol, Fin.val_castLE, p_i]; omega⟩

private noncomputable def doubleCoordOneInvVec {m q : ℕ} (i : Fin m) (hq3 : 3 ≤ q)
    (f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2 - 1) × Bool) (s : Fin m) : ZMod q :=
  if h : s = i then circleVal q (⟨(q - 1) / 2 - 1, by omega⟩, false)
  else circleVal q (Fin.castLE (by omega) (f ⟨s, h⟩).1, (f ⟨s, h⟩).2)

private lemma doubleCoordOneInvVec_mem {m q : ℕ} (i : Fin m) (ho : Odd q) (hq3 : 3 ≤ q)
    (hM' : 0 < (q - 1) / 2 - 1)
    (f : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2 - 1) × Bool //
      IsValidColConfig ((q - 1) / 2 - 1) f ∧
      ∀ a : {s : Fin m // s ≠ i}, a.1 < i →
        ¬ ((f a).1.1 = (q - 1) / 2 - 1 - 1 ∧ (f a).2 = false)}) :
    doubleCoordOneInvVec i hq3 f.1 ∈ modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 1) q := by
  let p_i : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, false)
  let castCol : Fin ((q - 1) / 2 - 1) → Fin ((q - 1) / 2) := Fin.castLE (by omega)
  have hcast_ne_pi : ∀ c : Fin ((q - 1) / 2 - 1), castCol c ≠ p_i.1 := fun c h ↦ by
    have hv := congrArg Fin.val h
    simp only [castCol, Fin.val_castLE, p_i] at hv
    have := c.2; omega
  refine (mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_one_iff (by omega) i).mpr
    ⟨by simp only [doubleCoordOneInvVec, ↓reduceDIte]
        exact (two_mul_eq_one_iff_odd ho hq3).mpr rfl,
      fun s hs ↦ by
        simp only [doubleCoordOneInvVec, hs, ↓reduceDIte]
        refine ⟨two_mul_circleVal_ne_zero (by omega) _, ?_⟩
        rw [ne_eq, two_mul_circleVal_eq_one_iff (by omega)]
        rintro ⟨_, h1, _⟩
        have := (f.1 ⟨s, hs⟩).1.2
        simp only [Fin.val_castLE] at h1; omega,
      mem_modComplementSet_shiTypeD_iff.mpr fun a b hab ↦ by
        have hvalidM : IsValidColConfig ((q - 1) / 2)
            (fun r ↦ (castCol (f.1 r).1, (f.1 r).2)) := by
          have hf := f.2.1; rw [isValidColConfig_def] at hf ⊢
          exact ⟨fun u v huv heq ↦ hf.1 u v huv
              (Fin.ext (by simpa [castCol] using congrArg Fin.val heq)),
            hf.2.1, hf.2.2.1, hf.2.2.2⟩
        simp only [doubleCoordOneInvVec]
        by_cases ha : a = i
        · subst ha
          have hb : b ≠ a := hab.ne'
          simp only [↓reduceDIte, hb]
          have hne_col : p_i.1 ≠ (castCol (f.1 ⟨b, hb⟩).1, (f.1 ⟨b, hb⟩).2).1 :=
            (hcast_ne_pi (f.1 ⟨b, hb⟩).1).symm
          obtain ⟨hne, hadd0⟩ := (circleVal_ne_and_add_ne_zero_iff (by omega)).mpr hne_col
          refine ⟨sub_ne_zero.mpr hne, ?_, hadd0, ?_⟩
          · rw [ne_eq, circleVal_sub_eq_one_iff_of_col_ne (by omega) hne_col]
            rintro (⟨h, _⟩ | ⟨_, _, heq⟩)
            · exact Bool.noConfusion h
            · have := (f.1 ⟨b, hb⟩).1.2
              simp only [castCol, Fin.val_castLE, p_i] at heq; omega
          · rw [ne_eq, circleVal_add_eq_one_iff_of_col_ne (by omega) hne_col]
            rintro (⟨_, _, heq⟩ | ⟨_, h, _⟩)
            · have := (f.1 ⟨b, hb⟩).1.2
              simp only [castCol, Fin.val_castLE, p_i] at heq; omega
            · exact Bool.noConfusion h
        · by_cases hb : b = i
          · subst hb
            simp only [↓reduceDIte, ha]
            have hne_col : (castCol (f.1 ⟨a, ha⟩).1, (f.1 ⟨a, ha⟩).2).1 ≠ p_i.1 :=
              hcast_ne_pi (f.1 ⟨a, ha⟩).1
            obtain ⟨hne, hadd0⟩ := (circleVal_ne_and_add_ne_zero_iff (by omega)).mpr hne_col
            refine ⟨sub_ne_zero.mpr hne, ?_, hadd0, ?_⟩
            · rw [ne_eq, circleVal_sub_eq_one_iff_of_col_ne (by omega) hne_col]
              rintro (⟨_, h, _⟩ | ⟨hfa, _, heq⟩)
              · exact Bool.noConfusion h
              · exact f.2.2 ⟨a, ha⟩ hab
                  ⟨by simp only [castCol, Fin.val_castLE, p_i] at heq; omega, hfa⟩
            · rw [ne_eq, circleVal_add_eq_one_iff_of_col_ne (by omega) hne_col]
              rintro (⟨_, h, _⟩ | ⟨_, _, heq⟩)
              · exact Bool.noConfusion h
              · have := (f.1 ⟨a, ha⟩).1.2
                simp only [castCol, Fin.val_castLE, p_i] at heq; omega
          · simp only [ha, hb, ↓reduceDIte]
            exact (isValidColConfig_iff_shiTypeD_circleVal (by omega) _).mp hvalidM
              ⟨a, ha⟩ ⟨b, hb⟩ hab⟩

private noncomputable def doubleCoordOneSliceEquiv {m q : ℕ} (i : Fin m) (ho : Odd q)
    (hq3 : 3 ≤ q) (hM' : 0 < (q - 1) / 2 - 1) :
    modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 1) q ≃
      {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2 - 1) × Bool //
        IsValidColConfig ((q - 1) / 2 - 1) f ∧
        ∀ a : {s : Fin m // s ≠ i}, a.1 < i →
          ¬ ((f a).1.1 = (q - 1) / 2 - 1 - 1 ∧ (f a).2 = false)} where
  toFun x := ⟨doubleCoordOneToVec i ho hq3 x, doubleCoordOneToVec_mem i ho hq3 hM' x⟩
  invFun f := ⟨doubleCoordOneInvVec i hq3 f.1, doubleCoordOneInvVec_mem i ho hq3 hM' f⟩
  left_inv x := by
    apply Subtype.ext; funext s
    have hx := (mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_one_iff (by omega) i).mp x.2
    by_cases hs : s = i
    · subst hs
      simp only [doubleCoordOneInvVec, ↓reduceDIte]
      exact ((two_mul_eq_one_iff_odd ho hq3).mp hx.1).symm
    · simp only [doubleCoordOneInvVec, doubleCoordOneToVec, hs, ↓reduceDIte]
      exact circleVal_castCol_symm (by omega) (by omega) (x.1 s) _ _
  right_inv f := by
    apply Subtype.ext; funext a
    simp only [doubleCoordOneToVec, doubleCoordOneInvVec, a.2, ↓reduceDIte]
    exact symm_eq_of_val_eq_castCol (by omega) (by omega) rfl _

private lemma resCharQuasiPoly_doubleCoordHyp_one_odd {m q : ℕ} (i : Fin m)
    (ho : Odd q) (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 1) q =
      (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (m - (i.1 + 1)) := by
  have hm : 0 < m := i.pos
  have hq3 : 3 ≤ q := by omega
  let p_i : Fin ((q - 1) / 2) × Bool := (⟨(q - 1) / 2 - 1, by omega⟩, false)
  by_cases hm1 : m = 1
  · subst hm1
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi0
    have hset : modHypRestrictionSet (shiTypeC 1) (doubleCoordHyp ⟨0, by omega⟩ 1) q =
        {fun _ ↦ circleVal q p_i} := by
      ext x
      rw [mem_modHypRestrictionSet_shiTypeC_doubleCoordHyp_one_iff (by omega),
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hx0, _, _⟩ ↦ funext fun s ↦ ?_, fun hx ↦ ?_⟩
      · have hs : s = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hs; exact (two_mul_eq_one_iff_odd ho hq3).mp hx0
      · subst hx
        refine ⟨(two_mul_eq_one_iff_odd ho hq3).mpr rfl,
          fun s hs ↦ (hs (Fin.ext (by omega))).elim,
          mem_modComplementSet_shiTypeD_iff.mpr fun a b hab ↦ ?_⟩
        exact absurd hab (not_lt.mpr (le_of_eq (Fin.ext (by omega))))
    rw [resCharQuasiPoly_def, hset, Nat.card_coe_set_eq, Set.ncard_singleton]
    simp
  have hM' : 0 < (q - 1) / 2 - 1 := by omega
  have hL : Fintype.card {s : Fin m // s ≠ i} ≤ (q - 1) / 2 - 1 := by rw [card_fin_ne]; omega
  let e1 := doubleCoordOneSliceEquiv i ho hq3 hM'
  let e2 : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2 - 1) × Bool //
        IsValidColConfig ((q - 1) / 2 - 1) f ∧
        ∀ a : {s : Fin m // s ≠ i}, a.1 < i →
          ¬ ((f a).1.1 = (q - 1) / 2 - 1 - 1 ∧ (f a).2 = false)} ≃
      {f : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2 - 1) × Bool //
          IsValidColConfig ((q - 1) / 2 - 1) f} //
        ∀ a : {s : Fin m // s ≠ i}, a.1 < i →
          ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 - 1 ∧ (f.1 a).2 = false)} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
  let K := (q - 1) / 2 - 1 - Fintype.card {s : Fin m // s ≠ i} + 1
  let blf : Fin K × Bool :=
    (Fin.last ((q - 1) / 2 - 1 - Fintype.card {s : Fin m // s ≠ i}), false)
  let e3 : {box : {s : Fin m // s ≠ i} → Fin K × Bool //
        ∀ a : {s : Fin m // s ≠ i}, if a.1 < i then box a ≠ blf else True} ≃
      {f : {f : {s : Fin m // s ≠ i} → Fin ((q - 1) / 2 - 1) × Bool //
          IsValidColConfig ((q - 1) / 2 - 1) f} //
        ∀ a : {s : Fin m // s ≠ i}, a.1 < i →
          ¬ ((f.1 a).1.1 = (q - 1) / 2 - 1 - 1 ∧ (f.1 a).2 = false)} :=
    (boxEquiv hL).subtypeEquiv fun box ↦ by
      rw [not_last_false_lt_iff i hL hM' box]
      refine ⟨fun h a ha ↦ by simpa [ha] using h a, fun h a ↦ ?_⟩
      split_ifs with ha
      · exact h a ha
  rw [resCharQuasiPoly_def, Nat.card_congr (e1.trans (e2.trans e3.symm)),
    natCard_pi_subtype (α := {s : Fin m // s ≠ i}) (β := Fin K × Bool)
      (P := fun (a : {s : Fin m // s ≠ i}) (b : Fin K × Bool) ↦
        if a.1 < i then b ≠ blf else True)]
  have hcard : Fintype.card (Fin K × Bool) = q - 2 * m + 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    dsimp only [K]; rw [card_fin_ne]; rcases ho with ⟨k, rfl⟩; omega
  have hprod : (∏ a : {s : Fin m // s ≠ i},
      (Finset.univ.filter fun b : Fin K × Bool ↦ if a.1 < i then b ≠ blf else True).card) =
      ∏ a : {s : Fin m // s ≠ i}, if a.1 < i then q - 2 * m else q - 2 * m + 1 := by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    split_ifs
    · rw [card_filter_ne_one, hcard]; omega
    · simp [hcard]
  rw [hprod, prod_ne_ite]

/-- Characteristic quasi-polynomial of the restriction of the type C Shi arrangement to
`{2 x_i = 1}` for `q ≥ 2 m + 1` (Theorem 2.3). -/
theorem resCharQuasiPoly_shiTypeC_doubleCoordHyp_one {m q : ℕ} (i : Fin m)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 1) q =
      if Odd q then (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (m - (i.1 + 1))
      else 0 := by
  rcases Nat.even_or_odd q with he | ho
  · rw [ite_eq_right_iff.mpr fun h ↦ (Nat.not_odd_iff_even.mpr he h).elim, resCharQuasiPoly_def]
    have hemp : modHypRestrictionSet (shiTypeC m) (doubleCoordHyp i 1) q = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have h2 := (mem_modHypRestrictionSet_iff.mp hx).1
      rw [mem_modHyperplaneSet_doubleCoordHyp, Int.cast_one] at h2
      exact two_mul_ne_one_of_even he (x i) h2
    rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ho).elim]
    exact resCharQuasiPoly_doubleCoordHyp_one_odd i ho hq

/-- Characteristic quasi-polynomial of the deletion `C_m \ {2 x_i = 1}` for `q ≥ 2 m + 1`
(Theorem 2.3 via deletion-restriction). -/
theorem charQuasiPoly_shiTypeC_erase_doubleCoordHyp_one {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i : Fin m) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeC m).erase (doubleCoordHyp i 1)) q =
      (q - 2 * m) ^ m +
        if Odd q then (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (m - (i.1 + 1))
        else 0 := by
  have hmem : doubleCoordHyp i 1 ∈ shiTypeC m := mem_shiTypeC_iff.mpr (Or.inl ⟨i, Or.inr rfl⟩)
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hmem hH' hne) (by omega),
    charQuasiPoly_shiTypeC hq, resCharQuasiPoly_shiTypeC_doubleCoordHyp_one i hq]

end Papers.arxiv_2509_02043
