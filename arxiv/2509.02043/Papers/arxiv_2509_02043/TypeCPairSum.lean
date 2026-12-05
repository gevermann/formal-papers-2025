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
public import Papers.arxiv_2509_02043.TypeCSingle
public import Papers.arxiv_2509_02043.TypeCPairDiff

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Type C Sum-Hyperplane Restrictions and Main Type C Theorem

Formalizes the characteristic quasi-polynomials of the sum-hyperplane restrictions of the type
`C` Shi arrangement `C_m` — namely on `{x_i + x_j = 0}` (Theorem 2.6) and `{x_i + x_j = 1}`
(Theorem 2.7) for `i < j` — together with their deletions and the combined summary of all six
restrictions in Theorem 1.6 from Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, and
Satoshi Ono, *Characteristic quasi-polynomials of deletions of Shi arrangements of type C and type
D* (`arXiv:2509.02043`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeC_sumHyp_zero`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeC_erase_sumHyp_zero`: restriction and deletion
  formulas for `{x_i + x_j = 0}` (Theorem 2.6).
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeC_sumHyp_one`,
  `Papers.arxiv_2509_02043.charQuasiPoly_shiTypeC_erase_sumHyp_one`: restriction and deletion
  formulas for `{x_i + x_j = 1}` (Theorem 2.7).
- `Papers.arxiv_2509_02043.resCharQuasiPoly_shiTypeC_main`: combined Theorem 1.6 summary for all
  six hyperplanes in `shiTypeC m`.

## Source correspondence

- `main.tex` lines 743–855:
  `resCharQuasiPoly_shiTypeC_sumHyp_zero`, `charQuasiPoly_shiTypeC_erase_sumHyp_zero`.
- `main.tex` lines 856–1023: `resCharQuasiPoly_shiTypeC_sumHyp_one`,
  `charQuasiPoly_shiTypeC_erase_sumHyp_one`.
- `main.tex` lines 210–237:
  `resCharQuasiPoly_shiTypeC_main`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

private lemma card_subtype_ne_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

open Finset

/-! ### 1. Restriction on `{x_i + x_j = 0}` (Theorem 2.6) -/

private lemma mem_modHypRestrictionSet_shiTypeC_sumHyp_zero_iff {m q : ℕ} {i j : Fin m}
    (hij : i < j) {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet (shiTypeC m) (sumHyp i j 0) q ↔
      x i + x j = 0 ∧
      (∀ s : Fin m, 2 * x s ≠ 0 ∧ 2 * x s ≠ 1) ∧
      (∀ a b : Fin m, a < b →
        x a - x b ≠ 0 ∧ x a - x b ≠ 1 ∧
        ((a ≠ i ∨ b ≠ j) → x a + x b ≠ 0) ∧ x a + x b ≠ 1) := by
  have hmem : sumHyp i j 0 ∈ shiTypeC m :=
    mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
      ⟨i, j, hij, Or.inr (Or.inr (Or.inl rfl))⟩))
  rw [mem_modHypRestrictionSet_iff_of_irred
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hmem hH' hne)]
  simp only [mem_modHyperplaneSet_sumHyp, Int.cast_zero]
  constructor
  · rintro ⟨hxij, hall⟩
    refine ⟨hxij, fun s ↦ ⟨?_, ?_⟩, fun a b hab ↦ ⟨?_, ?_, fun hne ↦ ?_, ?_⟩⟩
    · simpa using hall (doubleCoordHyp s 0) (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inl rfl⟩))
        (shiPair_doubleCoordHyp_ne_sumHyp s hij 0 0)
    · simpa using hall (doubleCoordHyp s 1) (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inr rfl⟩))
        (shiPair_doubleCoordHyp_ne_sumHyp s hij 1 0)
    · simpa using hall (diffHyp a b 0)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, Or.inl rfl⟩)))
        (shiPair_diffHyp_ne_sumHyp hab hij 0 0)
    · simpa using hall (diffHyp a b 1)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, Or.inr (Or.inl rfl)⟩)))
        (shiPair_diffHyp_ne_sumHyp hab hij 1 0)
    · have hne' : sumHyp a b 0 ≠ sumHyp i j 0 := by
        rw [ne_eq, shiPair_sumHyp_eq_sumHyp_iff hab hij]; tauto
      simpa using hall (sumHyp a b 0)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
          ⟨a, b, hab, Or.inr (Or.inr (Or.inl rfl))⟩))) hne'
    · have hne' : sumHyp a b 1 ≠ sumHyp i j 0 := by
        rw [ne_eq, shiPair_sumHyp_eq_sumHyp_iff hab hij]; simp
      simpa using hall (sumHyp a b 1)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
          ⟨a, b, hab, Or.inr (Or.inr (Or.inr rfl))⟩))) hne'
  · rintro ⟨hxij, h2, hpair⟩
    refine ⟨hxij, fun H' hH' hne ↦ ?_⟩
    rcases mem_shiTypeC_iff.mp hH' with ⟨s, rfl | rfl⟩ | hD
    · simpa using (h2 s).1
    · simpa using (h2 s).2
    · obtain ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD
      · simpa using (hpair a b hab).1
      · simpa using (hpair a b hab).2.1
      · have hne' : a ≠ i ∨ b ≠ j := by
          by_contra hc; push Not at hc; exact hne (by rw [hc.1, hc.2])
        simpa using (hpair a b hab).2.2.1 hne'
      · simpa using (hpair a b hab).2.2.2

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
    rcases hcb with hlt | ⟨heq', _⟩
    · exact Nat.le_of_lt hlt
    · exact Nat.le_of_eq (congrArg Fin.val heq')
  refine ⟨fun hcol s hjs heq ↦ ?_, fun hbox s hjs h1 ↦ ?_⟩
  · let T := Finset.univ.filter fun u : {s : Fin m // s ≠ j} ↦
      j < u.1 ∧ box u = ((box i₀).1, !(box i₀).2)
    obtain ⟨u, huT, hmax⟩ := Finset.exists_max_image T id
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs, heq⟩⟩
    obtain ⟨hju, hbu⟩ := (Finset.mem_filter.mp huT).2
    have hne : i₀ ≠ u := fun h ↦ (lt_trans hij hju).ne (congrArg Subtype.val h)
    have hcolne : p₀.1 ≠ ((boxEquiv hL box).1 u).1 := hvalid.1 i₀ u hne
    refine hcol u hju ((circleVal_sub_eq_one_iff_of_col_ne hq2 hcolne).mpr ?_)
    have hbu1 : (box u).1 = (box i₀).1 := by rw [hbu]
    have hbu1v : (box u).1.1 = (box i₀).1.1 := congrArg Fin.val hbu1
    cases hi2 : (box i₀).2
    · refine Or.inl ⟨by simp only [p₀, boxEquiv_side, hi2, Bool.not_false],
        by simp only [boxEquiv_side, hbu, hi2, Bool.not_false], ?_⟩
      refine (boxEquiv_col_succ_iff hL box u i₀).mpr ⟨by rw [hbu1], ?_, fun c ⟨huc, hci⟩ ↦ ?_⟩
      · rw [colBefore_def]
        exact Or.inr ⟨by rw [hbu1], Or.inl ⟨by rw [hbu, hi2]; rfl, hi2⟩⟩
      · have hbc1 : (box c).1 = (box i₀).1 := by
          have h1 := hle_col huc; have h2 := hle_col hci; exact Fin.ext (by omega)
        rw [colBefore_def] at hci huc
        cases hc2 : (box c).2
        · rcases hci with hlt | ⟨_, h2⟩
          · exact lt_irrefl _ (hbc1 ▸ hlt)
          · rcases h2 with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hic⟩
            · exact Bool.noConfusion (hc2.symm.trans h)
            · exact Bool.noConfusion (hc2.symm.trans h)
            · exact hA c hic (Prod.ext hbc1 (hc2.trans hi2.symm))
        · rcases huc with hlt | ⟨_, h2⟩
          · exact lt_irrefl _ (hbu1 ▸ hbc1 ▸ hlt)
          · rcases h2 with ⟨_, h⟩ | ⟨_, _, huc'⟩ | ⟨h, _, _⟩
            · exact Bool.noConfusion (hc2.symm.trans h)
            · exact not_le_of_gt huc' (hmax c (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, lt_trans hju huc', Prod.ext hbc1 (by rw [hc2, hi2]; rfl)⟩))
            · simp [hbu, hi2] at h
    · refine Or.inr ⟨by simp only [p₀, boxEquiv_side, hi2, Bool.not_true],
        by simp only [boxEquiv_side, hbu, hi2, Bool.not_true], ?_⟩
      refine (boxEquiv_col_succ_iff hL box i₀ u).mpr ⟨by rw [hbu1], ?_, fun c ⟨hic, hcu⟩ ↦ ?_⟩
      · rw [colBefore_def]
        exact Or.inr ⟨by rw [hbu1], Or.inl ⟨hi2, by rw [hbu, hi2]; rfl⟩⟩
      · have hbc1 : (box c).1 = (box i₀).1 := by
          have h1 := hle_col hic; have h2 := hle_col hcu; exact Fin.ext (by omega)
        rw [colBefore_def] at hic hcu
        cases hc2 : (box c).2
        · rcases hcu with hlt | ⟨_, h2⟩
          · exact lt_irrefl _ (hbu1 ▸ hbc1 ▸ hlt)
          · rcases h2 with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, huc'⟩
            · exact Bool.noConfusion (hc2.symm.trans h)
            · exact Bool.noConfusion (hc2.symm.trans h)
            · exact not_le_of_gt huc' (hmax c (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, lt_trans hju huc', Prod.ext hbc1 (by rw [hc2, hi2]; rfl)⟩))
        · rcases hic with hlt | ⟨_, h2⟩
          · exact lt_irrefl _ (hbc1 ▸ hlt)
          · rcases h2 with ⟨_, h⟩ | ⟨_, _, hic'⟩ | ⟨h, _, _⟩
            · exact Bool.noConfusion (hc2.symm.trans h)
            · exact hA c hic' (Prod.ext hbc1 (hc2.trans hi2.symm))
            · exact Bool.noConfusion (hi2.symm.trans h)
  · have hne : i₀ ≠ s := fun h ↦ (lt_trans hij hjs).ne (congrArg Subtype.val h)
    have hcolne : p₀.1 ≠ ((boxEquiv hL box).1 s).1 := hvalid.1 i₀ s hne
    change circleVal q p₀ - circleVal q ((boxEquiv hL box).1 s) = 1 at h1
    rw [circleVal_sub_eq_one_iff_of_col_ne hq2 hcolne] at h1
    rcases h1 with ⟨hi, hs, hsucc⟩ | ⟨hi, hs, hsucc⟩
    · have hblk := ((boxEquiv_col_succ_iff hL box s i₀).mp hsucc).1
      dsimp only [p₀] at hi; rw [boxEquiv_side] at hs hi
      exact hbox s hjs (Prod.ext hblk (by cases hb : (box i₀).2 <;> simp_all))
    · have hblk := ((boxEquiv_col_succ_iff hL box i₀ s).mp hsucc).1
      dsimp only [p₀] at hi; rw [boxEquiv_side] at hs hi
      exact hbox s hjs (Prod.ext hblk.symm (by cases hb : (box i₀).2 <;> simp_all))

/-- Characteristic quasi-polynomial of the type `C` Shi arrangement restricted to `{x_i + x_j = 0}`
for `i < j` and `q ≥ 2 m + 1` (Theorem 2.6). -/
theorem resCharQuasiPoly_shiTypeC_sumHyp_zero {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeC m) (sumHyp i j 0) q =
      if Odd q then
        (q - 2 * m) ^ (m - (j.1 + 1)) * (q - 2 * m + 1) ^ (j.1 - i.1) * (q - 2 * m + 2) ^ i.1
      else
        (q - 2 * m) ^ (m - (j.1 + 1)) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * m + 2) ^ (i.1 + 1) := by
  classical
  have hm2 : 2 ≤ m := by have := hij; have := j.2; omega
  have hq5 : 5 ≤ q := by omega
  let α := {s : Fin m // s ≠ j}
  let i₀ : α := ⟨i, hij.ne⟩
  have hcardα : Fintype.card α = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let M := (q - 1) / 2
  have hL : Fintype.card α ≤ M := by rw [hcardα]; omega
  let K := M - m + 1
  have hKeq : M - Fintype.card α = K := by rw [hcardα]; omega
  have hneg : ∀ p : Fin M × Bool, -circleVal q p = circleVal q (p.1, !p.2) := fun p ↦ by
    rcases p with ⟨c, (_ | _)⟩ <;> simp [circleVal_def]
  let ColCond (f : {f : α → Fin M × Bool // IsValidColConfig M f}) : Prop :=
    (∀ a : α, Odd q → ¬ ((f.1 a).1.1 = M - 1 ∧ (f.1 a).2 = false)) ∧
    (Odd q → ¬ ((f.1 i₀).1.1 = M - 1 ∧ (f.1 i₀).2 = true)) ∧
    (∀ s : α, i < s.1 → circleVal q (f.1 s) - circleVal q (f.1 i₀) ≠ 1) ∧
    (∀ s : α, j < s.1 →
      circleVal q ((f.1 i₀).1, !(f.1 i₀).2) - circleVal q (f.1 s) ≠ 1)
  have e1 : modHypRestrictionSet (shiTypeC m) (sumHyp i j 0) q ≃
      {f : {f : α → Fin M × Bool // IsValidColConfig M f} // ColCond f} :=
    { toFun := fun x ↦ by
        have hx := (mem_modHypRestrictionSet_shiTypeC_sumHyp_zero_iff hij).mp x.2
        have hxj : x.1 j = -x.1 i := eq_neg_of_add_eq_zero_right hx.1
        let f : α → Fin M × Bool :=
          fun a ↦ (circleEquiv q (by omega)).symm ⟨x.1 a.1, (hx.2.1 a.1).1⟩
        have hfval : ∀ a : α, circleVal q (f a) = x.1 a.1 := fun a ↦ by
          dsimp only [f]
          rw [← circleEquiv_apply q (by omega)]
          exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply
            ⟨x.1 a.1, (hx.2.1 a.1).1⟩)
        have hfj : circleVal q ((f i₀).1, !(f i₀).2) = x.1 j := by
          rw [← hneg, hfval, hxj]
        have hvalid : IsValidColConfig M f := by
          rw [isValidColConfig_iff_circleVal (by omega)]
          refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
          · rw [hfval, hfval]
            rcases lt_or_gt_of_ne (fun h ↦ hab (Subtype.ext h)) with hlt | hlt
            · have hp := hx.2.2 a.1 b.1 hlt
              exact ⟨sub_ne_zero.mp hp.1, hp.2.2.1 (Or.inr b.2), hp.2.2.2⟩
            · have hp := hx.2.2 b.1 a.1 hlt
              exact ⟨(sub_ne_zero.mp hp.1).symm, by rw [add_comm]; exact hp.2.2.1 (Or.inr a.2),
                by rw [add_comm]; exact hp.2.2.2⟩
          · rw [hfval, hfval]; exact (hx.2.2 a.1 b.1 hab).2.1
        refine ⟨⟨f, hvalid⟩, fun a ↦ ?_, fun ho ⟨h1, h2⟩ ↦ ?_, fun s his ↦ ?_, fun s hjs ↦ ?_⟩
        · exact (two_mul_ne_one_iff_last_false (by omega) (f a)).mp
            (by rw [hfval]; exact (hx.2.1 a.1).2)
        · exact (two_mul_ne_one_iff_last_false (by omega) ((f i₀).1, !(f i₀).2)).mp
            (by rw [hfj]; exact (hx.2.1 j).2) ho ⟨h1, by dsimp only at h2; simp [h2]⟩
        · rw [hfval, hfval, show x.1 s.1 - x.1 i = x.1 s.1 + x.1 j by rw [hxj]; ring]
          rcases lt_or_gt_of_ne s.2 with hsj | hjs
          · exact (hx.2.2 s.1 j hsj).2.2.2
          · rw [add_comm]; exact (hx.2.2 j s.1 hjs).2.2.2
        · rw [hfj, hfval]; exact (hx.2.2 j s.1 hjs).2.1
      invFun := fun f ↦ by
        let x : Fin m → ZMod q := fun s ↦
          if h : s = j then -circleVal q (f.1.1 i₀) else circleVal q (f.1.1 ⟨s, h⟩)
        have hxα : ∀ a : α, x a.1 = circleVal q (f.1.1 a) := fun a ↦ by simp [x, a.2]
        have hxj : x j = -circleVal q (f.1.1 i₀) := by simp [x]
        have hxj' : x j = circleVal q ((f.1.1 i₀).1, !(f.1.1 i₀).2) := by
          rw [hxj, hneg]
        have hxi : x i + x j = 0 := by rw [hxα i₀, hxj, add_neg_cancel]
        have hv := (isValidColConfig_iff_circleVal (by omega) f.1.1).mp f.1.2
        refine ⟨x, (mem_modHypRestrictionSet_shiTypeC_sumHyp_zero_iff hij).mpr
          ⟨hxi, fun s ↦ ?_, fun a b hab ↦ ?_⟩⟩
        · by_cases hsj : s = j
          · subst s; rw [hxj']
            exact ⟨two_mul_circleVal_ne_zero (by omega) _,
              (two_mul_ne_one_iff_last_false (by omega) _).mpr fun ho ⟨h1, h2⟩ ↦
                f.2.2.1 ho ⟨h1, by cases hb : (f.1.1 i₀).2 <;> simp_all⟩⟩
          · rw [hxα ⟨s, hsj⟩]
            exact ⟨two_mul_circleVal_ne_zero (by omega) _,
              (two_mul_ne_one_iff_last_false (by omega) _).mpr (f.2.1 ⟨s, hsj⟩)⟩
        · by_cases haj : a = j
          · subst a; have hbj : b ≠ j := hab.ne'
            have hbi : i₀ < ⟨b, hbj⟩ := Subtype.mk_lt_mk.mpr (lt_trans hij hab)
            have hp := hv.1 i₀ ⟨b, hbj⟩ hbi.ne
            rw [hxj, hxα ⟨b, hbj⟩]
            refine ⟨by rw [sub_eq_add_neg, ← neg_add, neg_ne_zero]; exact hp.2.1,
              by rw [hneg]; exact f.2.2.2.2 ⟨b, hbj⟩ hab,
              fun _ ↦ by rw [ne_eq, neg_add_eq_zero]; exact hp.1,
              by rw [neg_add_eq_sub]; exact f.2.2.2.1 ⟨b, hbj⟩ hbi⟩
          · by_cases hbj : b = j
            · subst b; rw [hxα ⟨a, haj⟩, hxj]
              by_cases hai : a = i
              · subst a
                have h2i := two_mul_circleVal_ne_zero (by omega) (f.1.1 i₀)
                have h2i1 := (two_mul_ne_one_iff_last_false (by omega) (f.1.1 i₀)).mpr (f.2.1 i₀)
                refine ⟨by rw [sub_neg_eq_add, ← two_mul]; exact h2i,
                  by rw [sub_neg_eq_add, ← two_mul]; exact h2i1,
                  fun h ↦ (h.elim (fun h ↦ h rfl) (fun h ↦ h rfl)).elim,
                  by rw [add_neg_cancel]; exact (zmod_one_ne_zero_of_two_le (by omega)).symm⟩
              · have hp := hv.1 ⟨a, haj⟩ i₀ (fun h ↦ hai (congrArg Subtype.val h))
                refine ⟨by rw [sub_neg_eq_add]; exact hp.2.1,
                  by rw [sub_neg_eq_add]; exact hp.2.2,
                  fun _ ↦ by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hp.1, ?_⟩
                rw [← sub_eq_add_neg]
                rcases lt_or_gt_of_ne hai with hlt | hlt
                · exact hv.2 ⟨a, haj⟩ i₀ hlt
                · exact f.2.2.2.1 ⟨a, haj⟩ hlt
            · rw [hxα ⟨a, haj⟩, hxα ⟨b, hbj⟩]
              have hp := hv.1 ⟨a, haj⟩ ⟨b, hbj⟩ (fun h ↦ hab.ne (congrArg Subtype.val h))
              exact ⟨sub_ne_zero.mpr hp.1, hv.2 ⟨a, haj⟩ ⟨b, hbj⟩ hab, fun _ ↦ hp.2.1, hp.2.2⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; funext s
        have hx := (mem_modHypRestrictionSet_shiTypeC_sumHyp_zero_iff hij).mp x.2
        by_cases hsj : s = j
        · subst s; simp only [↓reduceDIte]
          rw [← circleEquiv_apply q (by omega),
            congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply
              ⟨x.1 i, (hx.2.1 i).1⟩)]
          exact (eq_neg_of_add_eq_zero_right hx.1).symm
        · simp only [hsj, ↓reduceDIte]
          rw [← circleEquiv_apply q (by omega)]
          exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply
            ⟨x.1 s, (hx.2.1 s).1⟩)
      right_inv := fun f ↦ by
        apply Subtype.ext; apply Subtype.ext; funext a
        apply (circleEquiv q (by omega)).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (by simp [a.2, circleEquiv_apply]) }
  let BoxCond (box : α → Fin (K + 1) × Bool) : Prop :=
    (∀ a : α, Odd q → box a ≠ (Fin.last K, false)) ∧
    (Odd q → box i₀ ≠ (Fin.last K, true)) ∧
    (∀ s : α, i < s.1 → box s ≠ box i₀) ∧
    (∀ s : α, j < s.1 → box s ≠ ((box i₀).1, !(box i₀).2))
  let eBox : (α → Fin (K + 1) × Bool) ≃ {f : α → Fin M × Bool // IsValidColConfig M f} :=
    (Equiv.arrowCongr (Equiv.refl α)
      (Equiv.prodCongr (finCongr (by omega)).symm (Equiv.refl Bool))).trans (boxEquiv hL)
  have e2 : {f : {f : α → Fin M × Bool // IsValidColConfig M f} // ColCond f} ≃
      {box : α → Fin (K + 1) × Bool // BoxCond box} :=
    eBox.symm.subtypeEquiv fun f ↦ by
      set box := eBox.symm f
      have hfb : eBox box = f := eBox.apply_symm_apply f
      rw [← hfb]
      set box' : α → Fin (M - Fintype.card α + 1) × Bool :=
        fun a ↦ ((finCongr (by omega)).symm (box a).1, (box a).2)
      have hside : ∀ a : α, ((boxEquiv hL box').1 a).2 = (box a).2 :=
        fun a ↦ boxEquiv_side hL box' a
      have hlast : ∀ a : α, ((boxEquiv hL box').1 a).1.1 = M - 1 ↔
          (box a).1.1 = K ∧ ∀ a', ¬ colBefore box a a' := fun a ↦ by
        rw [boxEquiv_col_eq_last_iff hL (by omega) box' a]
        have hcb : ∀ u v, colBefore box' u v ↔ colBefore box u v := fun u v ↦ by
          rw [colBefore_def, colBefore_def]
          simp only [box', Fin.lt_def, Fin.ext_iff]; rfl
        simp only [box', hKeq, hcb]; rfl
      have hbd := no_last_false_iff_of_boundary hside hlast
      have hA_iff := boxEquiv_sub_ne_one_iff (by omega) hL box' i₀ (fun s : α ↦ i < s.1)
        (fun _ hs ↦ hs) (fun _ _ _ hic _ ↦ hic)
      have hbox_eq : ∀ s : α, box' s ≠ box' i₀ ↔ box s ≠ box i₀ := fun s ↦ by
        simp only [box', ne_eq, Prod.ext_iff, Equiv.apply_eq_iff_eq]
      have hbox_opp : ∀ s : α, box' s ≠ ((box' i₀).1, !(box' i₀).2) ↔
          box s ≠ ((box i₀).1, !(box i₀).2) := fun s ↦ by
        simp only [box', ne_eq, Prod.ext_iff, Equiv.apply_eq_iff_eq]
      dsimp only [ColCond, BoxCond, eBox, Equiv.trans_apply, Equiv.arrowCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map]
      have hstep : ∀ (h1 : ∀ a : α, Odd q → box a ≠ (Fin.last K, false))
          (hA : ∀ s : α, i < s.1 → box s ≠ box i₀),
          (Odd q →
            ¬ (((boxEquiv hL box').1 i₀).1.1 = M - 1 ∧ ((boxEquiv hL box').1 i₀).2 = true)) ↔
          (Odd q → box i₀ ≠ (Fin.last K, true)) := fun h1 hA ↦
        forall_congr' fun ho ↦ by
          have hno' : ∀ a : α, box' a ≠ (Fin.last (M - Fintype.card α), false) := fun a heq ↦
            h1 a ho (Prod.ext (Fin.ext (by
              have h1v : (box' a).1.1 = M - Fintype.card α := by
                simpa [Fin.val_last] using congrArg (fun x ↦ x.1.1) heq
              have h2v : (box a).1.1 = (box' a).1.1 := rfl
              rw [Fin.val_last, h2v, h1v, hKeq]))
              (show (box a).2 = false from congrArg Prod.snd heq))
          rw [boxEquiv_col_last_true_iff_of_no_last_false hL (by omega) box' hno' i₀]
          have hti : box' i₀ = (Fin.last (M - Fintype.card α), true) ↔
              box i₀ = (Fin.last K, true) := by
            simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_last]
            exact and_congr
              (by change (box i₀).1.1 = M - Fintype.card α ↔ (box i₀).1.1 = K; omega) Iff.rfl
          rw [not_iff_not, hti]
          refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun a' ha' ↦ ?_⟩⟩
          by_contra hlt; push Not at hlt
          exact hA a' hlt (by
            have ha'' : box a' = (Fin.last K, true) :=
              Prod.ext (Fin.ext (by
                have h1v : (box' a').1.1 = M - Fintype.card α := by
                  simpa [Fin.val_last] using congrArg (fun x ↦ x.1.1) ha'
                have h2v : (box a').1.1 = (box' a').1.1 := rfl
                rw [Fin.val_last, h2v, h1v, hKeq]))
                (show (box a').2 = true from congrArg Prod.snd ha')
            rw [ha'', h])
      constructor
      · rintro ⟨h1c, h2c, hAc, hBc⟩
        have h1b : ∀ a : α, Odd q → box a ≠ (Fin.last K, false) := fun a ho ↦
          (hbd.mp fun r ↦ h1c r ho) a
        have hAb' : ∀ s : α, i < s.1 → box' s ≠ box' i₀ := hA_iff.mp hAc
        have hAb : ∀ s : α, i < s.1 → box s ≠ box i₀ := fun s his ↦ (hbox_eq s).mp (hAb' s his)
        have h2b : Odd q → box i₀ ≠ (Fin.last K, true) := (hstep h1b hAb).mp h2c
        have hBb : ∀ s : α, j < s.1 → box s ≠ ((box i₀).1, !(box i₀).2) := fun s hjs ↦
          (hbox_opp s).mp ((sumHyp_zero_after_j_iff hij (by omega) hL box' hAb').mp hBc s hjs)
        exact ⟨h1b, h2b, hAb, hBb⟩
      · rintro ⟨h1b, h2b, hAb, hBb⟩
        have h1c : ∀ a : α, Odd q → ¬ (((boxEquiv hL box').1 a).1.1 = M - 1 ∧
            ((boxEquiv hL box').1 a).2 = false) := fun a ho ↦ hbd.mpr (fun r ↦ h1b r ho) a
        have hAb' : ∀ s : α, i < s.1 → box' s ≠ box' i₀ := fun s his ↦ (hbox_eq s).mpr (hAb s his)
        have hAc := hA_iff.mpr hAb'
        have h2c := (hstep h1b hAb).mpr h2b
        have hBc := (sumHyp_zero_after_j_iff hij (by omega) hL box' hAb').mpr
          fun s hjs ↦ (hbox_opp s).mpr (hBb s hjs)
        exact ⟨h1c, h2c, hAc, hBc⟩
  let ChoiceI := {u : AllowedPairBox q K // Odd q → u.1 ≠ (Fin.last K, true)}
  let oppBox (u₀ : ChoiceI) : AllowedPairBox q K :=
    ⟨(u₀.1.1.1, !u₀.1.1.2), fun ho heq ↦ by
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      cases hb : u₀.1.1.2
      · simp [hb] at h2
      · exact u₀.2 ho (Prod.ext h1 hb)⟩
  let β := {s : Fin m // s ≠ i ∧ s ≠ j}
  let FiberPred (u₀ : ChoiceI) (s : β) (u : AllowedPairBox q K) : Prop :=
    (i < s.1 → u ≠ u₀.1) ∧ (j < s.1 → u ≠ oppBox u₀)
  have e3 : {box : α → Fin (K + 1) × Bool // BoxCond box} ≃
      Σ u₀ : ChoiceI, (s : β) → {u : AllowedPairBox q K // FiberPred u₀ s u} :=
    { toFun := fun ⟨box, h1, h2, hA, hB⟩ ↦
        ⟨⟨⟨box i₀, h1 i₀⟩, h2⟩, fun s ↦
          ⟨⟨box ⟨s.1, s.2.2⟩, h1 ⟨s.1, s.2.2⟩⟩,
            fun his heq ↦ hA ⟨s.1, s.2.2⟩ his (congrArg Subtype.val heq),
            fun hjs heq ↦ hB ⟨s.1, s.2.2⟩ hjs (congrArg Subtype.val heq)⟩⟩
      invFun := fun ⟨u₀, g⟩ ↦
        ⟨fun a ↦ if h : a.1 = i then u₀.1.1 else (g ⟨a.1, h, a.2⟩).1.1,
         fun a ho ↦ by
           by_cases h : a.1 = i
           · simp only [h, ↓reduceDIte]; exact u₀.1.2 ho
           · simp only [h, ↓reduceDIte]; exact (g ⟨a.1, h, a.2⟩).1.2 ho,
         fun ho ↦ by simp only [i₀, ↓reduceDIte]; exact u₀.2 ho,
         fun s his heq ↦ by
           have hne : s.1 ≠ i := his.ne'
           simp only [hne, ↓reduceDIte, i₀] at heq
           exact (g ⟨s.1, hne, s.2⟩).2.1 his (Subtype.ext heq),
         fun s hjs heq ↦ by
           have hne : s.1 ≠ i := (lt_trans hij hjs).ne'
           simp only [hne, ↓reduceDIte, i₀] at heq
           exact (g ⟨s.1, hne, s.2⟩).2.2 hjs (Subtype.ext heq)⟩
      left_inv := fun ⟨box, _, _, _, _⟩ ↦ by
        apply Subtype.ext; funext a
        by_cases h : a.1 = i
        · simp only [h, ↓reduceDIte]; exact congrArg box (Subtype.ext h.symm)
        · simp only [h, ↓reduceDIte]; exact congrArg box (Subtype.ext rfl)
      right_inv := fun ⟨u₀, g⟩ ↦ by
        refine sigma_pi_subtype_ext (P := FiberPred) (Subtype.ext (Subtype.ext (by simp [i₀])))
          fun s ↦ ?_
        apply Subtype.ext; dsimp only; simp only [s.2.1, ↓reduceDIte]
        exact congrArg (fun t : β ↦ (g t).1.1) (Subtype.ext rfl) }
  rw [resCharQuasiPoly_def, Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hU : Fintype.card (AllowedPairBox q K) = q - 2 * m + 2 := card_allowedPairBox (by omega) hq
  have hfiber : ∀ u₀ : ChoiceI,
      Fintype.card ((s : β) → {u : AllowedPairBox q K // FiberPred u₀ s u}) =
        (q - 2 * m + 2) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * m) ^ (m - (j.1 + 1)) := fun u₀ ↦ by
    have hne : u₀.1 ≠ oppBox u₀ := fun h ↦ by
      have := congrArg (fun x ↦ x.1.2) h
      cases hb : u₀.1.1.2 <;> simp [oppBox, hb] at this
    rw [Fintype.card_pi]
    refine shiPair_prod_three_regions hij _ _ _ _ (fun s hsi ↦ ?_) (fun s his hsj ↦ ?_)
      (fun s hjs ↦ ?_)
    · have : Fintype.card {u : AllowedPairBox q K // FiberPred u₀ s u} =
          Fintype.card (AllowedPairBox q K) :=
        Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun u ↦ ⟨u, fun his ↦ (lt_asymm hsi his).elim,
              fun hjs ↦ (lt_asymm (lt_trans hsi hij) hjs).elim⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [this, hU]
    · have : Fintype.card {u : AllowedPairBox q K // FiberPred u₀ s u} =
          Fintype.card {u : AllowedPairBox q K // u ≠ u₀.1} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
          simp [FiberPred, his, not_lt.mpr hsj.le])
      rw [this, card_subtype_ne_one, hU]; omega
    · have : Fintype.card {u : AllowedPairBox q K // FiberPred u₀ s u} =
          Fintype.card {u : AllowedPairBox q K // u ≠ u₀.1 ∧ u ≠ oppBox u₀} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
          simp [FiberPred, lt_trans hij hjs, hjs])
      rw [this, card_subtype_ne_two hne, hU]; omega
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  by_cases ho : Odd q
  · simp only [ho, ↓reduceIte]
    let topU : AllowedPairBox q K :=
      ⟨(Fin.last K, true), fun _ h ↦ Bool.noConfusion (congrArg Prod.snd h)⟩
    have hC : Fintype.card ChoiceI = q - 2 * m + 1 := by
      have heq : Fintype.card ChoiceI = Fintype.card {u : AllowedPairBox q K // u ≠ topU} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun u ↦ by
          simp [ho, ne_eq, Subtype.ext_iff, topU])
      rw [heq, card_subtype_ne_one, hU]; omega
    rw [hC]
    have hexp : 1 + (j.1 - i.1 - 1) = j.1 - i.1 := by have := hij; omega
    conv_rhs => rw [← hexp, pow_add, pow_one]
    ring
  · simp only [ho, ↓reduceIte]
    have hC : Fintype.card ChoiceI = q - 2 * m + 2 := by
      have heq : Fintype.card ChoiceI = Fintype.card (AllowedPairBox q K) :=
        Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun u ↦ ⟨u, fun h ↦ (ho h).elim⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq, hU]
    rw [hC, pow_succ]; ring

/-- Characteristic quasi-polynomial of the deletion `C_m \ {x_i + x_j = 0}` for `i < j` and
`q ≥ 2 m + 1` (Theorem 2.6 via deletion-restriction). -/
theorem charQuasiPoly_shiTypeC_erase_sumHyp_zero {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeC m).erase (sumHyp i j 0)) q =
      (q - 2 * m) ^ m +
        if Odd q then
          (q - 2 * m) ^ (m - (j.1 + 1)) * (q - 2 * m + 1) ^ (j.1 - i.1) * (q - 2 * m + 2) ^ i.1
        else
          (q - 2 * m) ^ (m - (j.1 + 1)) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
            (q - 2 * m + 2) ^ (i.1 + 1) := by
  have hmem : sumHyp i j 0 ∈ shiTypeC m :=
    mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
      ⟨i, j, hij, Or.inr (Or.inr (Or.inl rfl))⟩))
  have hq0 : 0 < q := by have := j.2; omega
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hmem hH' hne) hq0,
    charQuasiPoly_shiTypeC hq, resCharQuasiPoly_shiTypeC_sumHyp_zero i j hij hq]

/-! ### 2. Restriction on `{x_i + x_j = 1}` (Theorem 2.7) -/

private lemma mem_modHypRestrictionSet_shiTypeC_sumHyp_one_iff {m q : ℕ} {i j : Fin m}
    (hij : i < j) {x : Fin m → ZMod q} :
    x ∈ modHypRestrictionSet (shiTypeC m) (sumHyp i j 1) q ↔
      x i + x j = 1 ∧
      (∀ s : Fin m, 2 * x s ≠ 0 ∧ 2 * x s ≠ 1) ∧
      (∀ a b : Fin m, a < b →
        x a - x b ≠ 0 ∧ x a - x b ≠ 1 ∧ x a + x b ≠ 0 ∧
        ((a ≠ i ∨ b ≠ j) → x a + x b ≠ 1)) := by
  have hmem : sumHyp i j 1 ∈ shiTypeC m :=
    mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
      ⟨i, j, hij, Or.inr (Or.inr (Or.inr rfl))⟩))
  rw [mem_modHypRestrictionSet_iff_of_irred
    (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hmem hH' hne)]
  simp only [mem_modHyperplaneSet_sumHyp, Int.cast_one]
  constructor
  · rintro ⟨hxij, hall⟩
    refine ⟨hxij, fun s ↦ ⟨?_, ?_⟩, fun a b hab ↦ ⟨?_, ?_, ?_, fun hne ↦ ?_⟩⟩
    · simpa using hall (doubleCoordHyp s 0) (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inl rfl⟩))
        (shiPair_doubleCoordHyp_ne_sumHyp s hij 0 1)
    · simpa using hall (doubleCoordHyp s 1) (mem_shiTypeC_iff.mpr (Or.inl ⟨s, Or.inr rfl⟩))
        (shiPair_doubleCoordHyp_ne_sumHyp s hij 1 1)
    · simpa using hall (diffHyp a b 0)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, Or.inl rfl⟩)))
        (shiPair_diffHyp_ne_sumHyp hab hij 0 1)
    · simpa using hall (diffHyp a b 1)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr ⟨a, b, hab, Or.inr (Or.inl rfl)⟩)))
        (shiPair_diffHyp_ne_sumHyp hab hij 1 1)
    · have hne' : sumHyp a b 0 ≠ sumHyp i j 1 := by
        rw [ne_eq, shiPair_sumHyp_eq_sumHyp_iff hab hij]; simp
      simpa using hall (sumHyp a b 0)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
          ⟨a, b, hab, Or.inr (Or.inr (Or.inl rfl))⟩))) hne'
    · have hne' : sumHyp a b 1 ≠ sumHyp i j 1 := by
        rw [ne_eq, shiPair_sumHyp_eq_sumHyp_iff hab hij]; tauto
      simpa using hall (sumHyp a b 1)
        (mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
          ⟨a, b, hab, Or.inr (Or.inr (Or.inr rfl))⟩))) hne'
  · rintro ⟨hxij, h2, hpair⟩
    refine ⟨hxij, fun H' hH' hne ↦ ?_⟩
    rcases mem_shiTypeC_iff.mp hH' with ⟨s, rfl | rfl⟩ | hD
    · simpa using (h2 s).1
    · simpa using (h2 s).2
    · obtain ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD
      · simpa using (hpair a b hab).1
      · simpa using (hpair a b hab).2.1
      · simpa using (hpair a b hab).2.2.1
      · have hne' : a ≠ i ∨ b ≠ j := by
          by_contra hc; push Not at hc; exact hne (by rw [hc.1, hc.2])
        simpa using (hpair a b hab).2.2.2 hne'

/-- Characteristic quasi-polynomial of the type `C` Shi arrangement restricted to `{x_i + x_j = 1}`
for `i < j` and `q ≥ 2 m + 1` (Theorem 2.7). -/
theorem resCharQuasiPoly_shiTypeC_sumHyp_one {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeC m) (sumHyp i j 1) q =
      if Odd q then
        (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1) * (q - 2 * m + 2) ^ (m - (j.1 + 1))
      else
        (q - 2 * m) ^ (i.1 + 1) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * m + 2) ^ (m - (j.1 + 1)) := by
  classical
  have hm2 : 2 ≤ m := by have := hij; have := j.2; omega
  have hq5 : 5 ≤ q := by omega
  let M := (q - 1) / 2
  have hmM : m ≤ M := by omega
  let K := M - m + 1
  have e1 : modHypRestrictionSet (shiTypeC m) (sumHyp i j 1) q ≃
      {f : {f : Fin m → Fin M × Bool // IsShiftAntipodalColConfig M i j f} //
        ∀ r : Fin m, Odd q → ¬ ((f.1 r).1.1 = M - 1 ∧ (f.1 r).2 = false)} :=
    { toFun := fun x ↦ by
        have hx := (mem_modHypRestrictionSet_shiTypeC_sumHyp_one_iff hij).mp x.2
        let f : Fin m → Fin M × Bool :=
          fun r ↦ (circleEquiv q (by omega)).symm ⟨x.1 r, (hx.2.1 r).1⟩
        have hfval : ∀ r : Fin m, circleVal q (f r) = x.1 r := fun r ↦ by
          dsimp only [f]
          rw [← circleEquiv_apply q (by omega)]
          exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply
            ⟨x.1 r, (hx.2.1 r).1⟩)
        have hcolne : ∀ a b : Fin m, a ≠ b → (f a).1 ≠ (f b).1 := fun a b hab ↦ by
          rw [← circleVal_ne_and_add_ne_zero_iff (by omega), hfval, hfval]
          rcases lt_or_gt_of_ne hab with hlt | hlt
          · exact ⟨sub_ne_zero.mp (hx.2.2 a b hlt).1, (hx.2.2 a b hlt).2.2.1⟩
          · exact ⟨(sub_ne_zero.mp (hx.2.2 b a hlt).1).symm,
              by rw [add_comm]; exact (hx.2.2 b a hlt).2.2.1⟩
        have hshift : IsShiftAntipodalColConfig M i j f := by
          rw [isShiftAntipodalColConfig_def]
          refine ⟨hcolne, ?_, fun a b hset ha hb heq ↦ ?_, fun a b hab ha hb heq ↦ ?_,
            fun a b hab ha hb heq ↦ ?_⟩
          · exact (circleVal_add_eq_one_iff_of_col_ne (by omega) (hcolne i j hij.ne)).mp
              (by rw [hfval, hfval]; exact hx.1)
          · have hab : a ≠ b := fun h ↦ by subst h; nomatch ha.symm.trans hb
            have h1 : x.1 a + x.1 b = 1 := by
              rw [← hfval, ← hfval]
              exact (circleVal_add_eq_one_iff_of_col_ne (by omega) (hcolne a b hab)).mpr
                (Or.inl ⟨ha, hb, heq⟩)
            rcases lt_or_gt_of_ne hab with hlt | hlt
            · refine (hx.2.2 a b hlt).2.2.2 ?_ h1
              by_contra hc; push Not at hc; exact hset (by rw [hc.1, hc.2])
            · refine (hx.2.2 b a hlt).2.2.2 ?_ (by rw [add_comm]; exact h1)
              by_contra hc; push Not at hc
              exact hset (by rw [hc.1, hc.2, Finset.pair_comm])
          · exact (hx.2.2 a b hab).2.1 (by
              rw [← hfval, ← hfval]
              exact (circleVal_sub_eq_one_iff_of_col_ne (by omega) (hcolne a b hab.ne)).mpr
                (Or.inl ⟨ha, hb, heq⟩))
          · exact (hx.2.2 a b hab).2.1 (by
              rw [← hfval, ← hfval]
              exact (circleVal_sub_eq_one_iff_of_col_ne (by omega) (hcolne a b hab.ne)).mpr
                (Or.inr ⟨ha, hb, heq⟩))
        exact ⟨⟨f, hshift⟩, fun r ↦ (two_mul_ne_one_iff_last_false (by omega) (f r)).mp
          (by rw [hfval]; exact (hx.2.1 r).2)⟩
      invFun := fun f ↦ by
        let x : Fin m → ZMod q := fun r ↦ circleVal q (f.1.1 r)
        obtain ⟨h1, hpair, h2, h3, h4⟩ := (isShiftAntipodalColConfig_def M i j f.1.1).mp f.1.2
        refine ⟨x, (mem_modHypRestrictionSet_shiTypeC_sumHyp_one_iff hij).mpr
          ⟨(circleVal_add_eq_one_iff_of_col_ne (by omega) (h1 i j hij.ne)).mpr hpair,
           fun r ↦ ⟨two_mul_circleVal_ne_zero (by omega) _,
             (two_mul_ne_one_iff_last_false (by omega) _).mpr (f.2 r)⟩,
           fun a b hab ↦ ?_⟩⟩
        obtain ⟨hne, hadd0⟩ := (circleVal_ne_and_add_ne_zero_iff (by omega)).mpr (h1 a b hab.ne)
        refine ⟨sub_ne_zero.mpr hne, fun hsub1 ↦ ?_, hadd0, fun hneij hadd1 ↦ ?_⟩
        · rcases (circleVal_sub_eq_one_iff_of_col_ne (by omega) (h1 a b hab.ne)).mp hsub1 with
            ⟨ha, hb, e⟩ | ⟨ha, hb, e⟩
          · exact h3 a b hab ha hb e
          · exact h4 a b hab ha hb e
        · have hset : ({a, b} : Finset (Fin m)) ≠ {i, j} := fun hs ↦ by
            have ha' : a = i ∨ a = j := by
              simpa using (hs ▸ Finset.mem_insert_self a {b} : a ∈ ({i, j} : Finset _))
            have hb' : b = i ∨ b = j := by
              simpa using (hs ▸ by simp : b ∈ ({i, j} : Finset _))
            rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
            · exact hab.ne rfl
            · exact hneij.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
            · exact lt_asymm hab hij
            · exact hab.ne rfl
          rcases (circleVal_add_eq_one_iff_of_col_ne (by omega) (h1 a b hab.ne)).mp hadd1 with
            ⟨ha, hb, e⟩ | ⟨hb, ha, e⟩
          · exact h2 a b hset ha hb e
          · exact h2 b a (by rw [Finset.pair_comm]; exact hset) hb ha e
      left_inv := fun x ↦ by
        apply Subtype.ext; funext r
        have hx := (mem_modHypRestrictionSet_shiTypeC_sumHyp_one_iff hij).mp x.2
        dsimp only
        rw [← circleEquiv_apply q (by omega)]
        exact congrArg Subtype.val ((circleEquiv q (by omega)).apply_symm_apply
          ⟨x.1 r, (hx.2.1 r).1⟩)
      right_inv := fun f ↦ by
        apply Subtype.ext; apply Subtype.ext; funext r
        apply (circleEquiv q (by omega)).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (circleEquiv_apply q (by omega) _).symm }
  have e2 : {f : {f : Fin m → Fin M × Bool // IsShiftAntipodalColConfig M i j f} //
        ∀ r : Fin m, Odd q → ¬ ((f.1 r).1.1 = M - 1 ∧ (f.1 r).2 = false)} ≃
      {box : {box : Fin m → Fin (K + 1) × Bool // IsShiftAntipodalBox i j box} //
        ∀ r : Fin m, Odd q → box.1 r ≠ (Fin.last K, false)} :=
    (shiftAntipodalBoxEquiv i j hij hmM).subtypeEquiv fun f ↦ by
      have hbd := no_last_false_iff_of_boundary
        (fun r ↦ (shiftAntipodalBoxEquiv_side i j hij hmM f r).symm)
        (shiftAntipodalBoxEquiv_col_eq_last_iff i j hij hmM f)
      constructor
      · intro h r ho; exact (hbd.mp fun s ↦ h s ho) r
      · intro h r ho; exact hbd.mpr (fun s ↦ h s ho) r
  let boxLow (b : Fin K) : AllowedPairBox q K :=
    ⟨(b.castSucc, false), fun _ heq ↦ by
      have := congrArg (fun x ↦ x.1.1) heq
      simp only [Fin.val_castSucc, Fin.val_last] at this
      have := b.2; omega⟩
  let boxHigh (b : Fin K) : AllowedPairBox q K :=
    ⟨(b.succ, true), fun _ heq ↦ Bool.noConfusion (congrArg Prod.snd heq)⟩
  let β := {s : Fin m // s ≠ i ∧ s ≠ j}
  let FiberPred (p : Fin K × Bool) (s : β) (u : AllowedPairBox q K) : Prop :=
    (if p.2 = false then
      (s.1 < i → u ≠ boxLow p.1) ∧ (s.1 < j → u ≠ boxHigh p.1)
    else
      (s.1 < j → u ≠ boxLow p.1) ∧ (s.1 < i → u ≠ boxHigh p.1))
  have e3 : {box : {box : Fin m → Fin (K + 1) × Bool // IsShiftAntipodalBox i j box} //
        ∀ r : Fin m, Odd q → box.1 r ≠ (Fin.last K, false)} ≃
      Σ p : Fin K × Bool, (s : β) → {u : AllowedPairBox q K // FiberPred p s u} :=
    { toFun := fun ⟨⟨box, hshift⟩, hno⟩ ↦ by
        obtain ⟨hside, hcond⟩ := (isShiftAntipodalBox_def i j box).mp hshift
        have hpF : ∀ hi : (box i).2 = false, (box i).1.1 < K := fun hi ↦ by
          simp only [hi, ↓reduceIte] at hcond; have := (box j).1.2; omega
        have hpT : ∀ hi : ¬ (box i).2 = false, (box j).1.1 < K := fun hi ↦ by
          have hit : (box i).2 = true := Bool.eq_true_of_not_eq_false hi
          simp only [hit, Bool.true_eq_false, ↓reduceIte] at hcond
          have := (box i).1.2; omega
        let p : Fin K × Bool :=
          if hi : (box i).2 = false then (⟨(box i).1.1, hpF hi⟩, false)
          else (⟨(box j).1.1, hpT hi⟩, true)
        refine ⟨p, fun s ↦ ⟨⟨box s.1, hno s.1⟩, ?_⟩⟩
        by_cases hi : (box i).2 = false
        · simp only [hi, ↓reduceIte] at hcond
          obtain ⟨hblk, hgei, hgej⟩ := hcond
          simp only [FiberPred, p, hi, ↓reduceDIte, ↓reduceIte]
          refine ⟨fun hsi heq ↦ ?_, fun hsj heq ↦ ?_⟩
          · have hv := congrArg Subtype.val heq
            have hbi : box s.1 = ((box i).1, false) :=
              Prod.ext (Fin.ext (by simpa [boxLow] using congrArg (fun x ↦ x.1.1) hv))
                (by simpa [boxLow] using congrArg Prod.snd hv)
            exact not_le_of_gt hsi (hgei s.1 hbi)
          · have hv := congrArg Subtype.val heq
            have hbj : box s.1 = ((box j).1, true) := by
              refine Prod.ext (Fin.ext ?_) (by simpa [boxHigh] using congrArg Prod.snd hv)
              have h1 := congrArg (fun x ↦ x.1.1) hv
              simp only [boxHigh, Fin.val_succ] at h1; dsimp only at *; omega
            exact not_le_of_gt hsj (hgej s.1 hbj)
        · have hit : (box i).2 = true := Bool.eq_true_of_not_eq_false hi
          simp only [hit, Bool.true_eq_false, ↓reduceIte] at hcond
          obtain ⟨hblk, hgej, hgei⟩ := hcond
          simp only [FiberPred, p, hi, ↓reduceDIte, Bool.true_eq_false, ↓reduceIte]
          refine ⟨fun hsj heq ↦ ?_, fun hsi heq ↦ ?_⟩
          · have hv := congrArg Subtype.val heq
            have hbj : box s.1 = ((box j).1, false) :=
              Prod.ext (Fin.ext (by simpa [boxLow] using congrArg (fun x ↦ x.1.1) hv))
                (by simpa [boxLow] using congrArg Prod.snd hv)
            exact not_le_of_gt hsj (hgej s.1 hbj)
          · have hv := congrArg Subtype.val heq
            have hbi : box s.1 = ((box i).1, true) := by
              refine Prod.ext (Fin.ext ?_) (by simpa [boxHigh] using congrArg Prod.snd hv)
              have h1 := congrArg (fun x ↦ x.1.1) hv
              simp only [boxHigh, Fin.val_succ] at h1; dsimp only at *; omega
            exact not_le_of_gt hsi (hgei s.1 hbi)
      invFun := fun ⟨p, g⟩ ↦ by
        let box : Fin m → Fin (K + 1) × Bool := fun r ↦
          if hri : r = i then if p.2 = false then (p.1.castSucc, false) else (p.1.succ, true)
          else if hrj : r = j then if p.2 = false then (p.1.succ, true) else (p.1.castSucc, false)
          else (g ⟨r, hri, hrj⟩).1.1
        have hbi : box i = if p.2 = false then (p.1.castSucc, false) else (p.1.succ, true) := by
          simp [box]
        have hbj : box j = if p.2 = false then (p.1.succ, true) else (p.1.castSucc, false) := by
          simp [box, hij.ne']
        have hshift : IsShiftAntipodalBox i j box := by
          rw [isShiftAntipodalBox_def]
          cases hp2 : p.2
          · simp only [hbi, hbj, hp2, ↓reduceIte, ne_eq, Bool.false_eq_true, not_false_eq_true,
              Fin.val_succ, Fin.val_castSucc, true_and]
            refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
            · by_cases hri : r = i
              · subst r; exact le_rfl
              · by_cases hrj : r = j
                · subst r; exact hij.le
                · by_contra hlt; push Not at hlt
                  simp only [box, hri, hrj, ↓reduceDIte] at hr
                  have hfg := (g ⟨r, hri, hrj⟩).2
                  simp only [FiberPred, hp2, ↓reduceIte] at hfg
                  exact hfg.1 hlt (Subtype.ext hr)
            · by_cases hri : r = i
              · subst r; simp [hbi, hp2] at hr
              · by_cases hrj : r = j
                · subst r; exact le_rfl
                · by_contra hlt; push Not at hlt
                  simp only [box, hri, hrj, ↓reduceDIte] at hr
                  have hfg := (g ⟨r, hri, hrj⟩).2
                  simp only [FiberPred, hp2, ↓reduceIte] at hfg
                  exact hfg.2 hlt (Subtype.ext hr)
          · simp only [hbi, hbj, hp2, Bool.true_eq_false, ↓reduceIte, ne_eq, not_false_eq_true,
              Fin.val_succ, Fin.val_castSucc, true_and]
            refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
            · by_cases hri : r = i
              · subst r; simp [hbi, hp2] at hr
              · by_cases hrj : r = j
                · subst r; exact le_rfl
                · by_contra hlt; push Not at hlt
                  simp only [box, hri, hrj, ↓reduceDIte] at hr
                  have hfg := (g ⟨r, hri, hrj⟩).2
                  simp only [FiberPred, hp2, Bool.true_eq_false, ↓reduceIte] at hfg
                  exact hfg.1 hlt (Subtype.ext hr)
            · by_cases hri : r = i
              · subst r; exact le_rfl
              · by_cases hrj : r = j
                · subst r; exact hij.le
                · by_contra hlt; push Not at hlt
                  simp only [box, hri, hrj, ↓reduceDIte] at hr
                  have hfg := (g ⟨r, hri, hrj⟩).2
                  simp only [FiberPred, hp2, Bool.true_eq_false, ↓reduceIte] at hfg
                  exact hfg.2 hlt (Subtype.ext hr)
        have hno : ∀ r : Fin m, Odd q → box r ≠ (Fin.last K, false) := fun r ho ↦ by
          by_cases hri : r = i
          · subst r; rw [hbi]; cases hp2 : p.2
            · exact (boxLow p.1).2 ho
            · simp
          · by_cases hrj : r = j
            · subst r; rw [hbj]; cases hp2 : p.2
              · simp
              · exact (boxLow p.1).2 ho
            · simp only [box, hri, hrj, ↓reduceDIte]; exact (g ⟨r, hri, hrj⟩).1.2 ho
        exact ⟨⟨box, hshift⟩, hno⟩
      left_inv := fun ⟨⟨box, hshift⟩, hno⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; funext r
        obtain ⟨hside, hcond⟩ := (isShiftAntipodalBox_def i j box).mp hshift
        by_cases hi : (box i).2 = false
        · have hjt : (box j).2 = true := by
            cases hj : (box j).2
            · exact (hside (hi.trans hj.symm)).elim
            · rfl
          simp only [hi, ↓reduceIte] at hcond
          by_cases hri : r = i
          · subst r; dsimp only; simp only [dite_eq_left hi, ↓reduceDIte, ↓reduceIte]
            exact Prod.ext (Fin.ext rfl) hi.symm
          · by_cases hrj : r = j
            · subst r; dsimp only
              simp only [dite_eq_left hi, hij.ne', ↓reduceDIte, ↓reduceIte]
              exact Prod.ext (Fin.ext hcond.1.symm) hjt.symm
            · dsimp only; simp only [hri, hrj, ↓reduceDIte]
        · have hit : (box i).2 = true := Bool.eq_true_of_not_eq_false hi
          have hjf : (box j).2 = false := by
            cases hj : (box j).2
            · rfl
            · exact (hside (hit.trans hj.symm)).elim
          simp only [hit, Bool.true_eq_false, ↓reduceIte] at hcond
          by_cases hri : r = i
          · subst r; dsimp only
            simp only [dite_eq_right hi, Bool.true_eq_false, ↓reduceDIte, ↓reduceIte]
            exact Prod.ext (Fin.ext hcond.1.symm) hit.symm
          · by_cases hrj : r = j
            · subst r; dsimp only
              simp only [dite_eq_right hi, hij.ne', Bool.true_eq_false, ↓reduceDIte, ↓reduceIte]
              exact Prod.ext (Fin.ext rfl) hjf.symm
            · dsimp only; simp only [hri, hrj, ↓reduceDIte]
      right_inv := fun ⟨p, g⟩ ↦ by
        rcases p with ⟨p1, false | true⟩
        · refine sigma_pi_subtype_ext (P := FiberPred) ?_ fun s ↦ ?_
          · apply Prod.ext
            · apply Fin.ext; simp
            · simp
          · apply Subtype.ext; dsimp only
            simp only [s.2.1, s.2.2, ↓reduceDIte]
            exact congrArg (fun t : β ↦ (g t).1.1) (Subtype.ext rfl)
        · refine sigma_pi_subtype_ext (P := FiberPred) ?_ fun s ↦ ?_
          · apply Prod.ext
            · apply Fin.ext; simp [hij.ne']
            · simp [hij.ne']
          · apply Subtype.ext; dsimp only
            simp only [s.2.1, s.2.2, ↓reduceDIte]
            exact congrArg (fun t : β ↦ (g t).1.1) (Subtype.ext rfl) }
  rw [resCharQuasiPoly_def, Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hU : Fintype.card (AllowedPairBox q K) = q - 2 * m + 2 := card_allowedPairBox (by omega) hq
  have hfiber : ∀ p : Fin K × Bool,
      Fintype.card ((s : β) → {u : AllowedPairBox q K // FiberPred p s u}) =
        (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
          (q - 2 * m + 2) ^ (m - (j.1 + 1)) := fun p ↦ by
    have hne : boxLow p.1 ≠ boxHigh p.1 := fun h ↦
      Bool.noConfusion (congrArg (fun x ↦ x.1.2) h)
    rw [Fintype.card_pi]
    refine shiPair_prod_three_regions hij _ _ _ _ (fun s hsi ↦ ?_) (fun s his hsj ↦ ?_)
      (fun s hjs ↦ ?_)
    · have hsj : s.1 < j := lt_trans hsi hij
      have : Fintype.card {u : AllowedPairBox q K // FiberPred p s u} =
          Fintype.card {u : AllowedPairBox q K // u ≠ boxLow p.1 ∧ u ≠ boxHigh p.1} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
          cases hp2 : p.2 <;> simp [FiberPred, hp2, hsi, hsj])
      rw [this, card_subtype_ne_two hne, hU]; omega
    · by_cases hp2 : p.2 = false
      · have : Fintype.card {u : AllowedPairBox q K // FiberPred p s u} =
            Fintype.card {u : AllowedPairBox q K // u ≠ boxHigh p.1} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
            simp [FiberPred, hp2, not_lt.mpr his.le, hsj])
        rw [this, card_subtype_ne_one, hU]; omega
      · have : Fintype.card {u : AllowedPairBox q K // FiberPred p s u} =
            Fintype.card {u : AllowedPairBox q K // u ≠ boxLow p.1} :=
          Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
            simp [FiberPred, hp2, not_lt.mpr his.le, hsj])
        rw [this, card_subtype_ne_one, hU]; omega
    · have hni : ¬ s.1 < i := not_lt.mpr (lt_trans hij hjs).le
      have hnj : ¬ s.1 < j := not_lt.mpr hjs.le
      have : Fintype.card {u : AllowedPairBox q K // FiberPred p s u} =
          Fintype.card (AllowedPairBox q K) :=
        Fintype.card_congr
          { toFun := Subtype.val
            invFun := fun u ↦ ⟨u, by cases hp2 : p.2 <;> simp [FiberPred, hp2, hni, hnj]⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [this, hU]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul]
  by_cases ho : Odd q
  · simp only [ho, ↓reduceIte]
    have h2K : K * 2 = q - 2 * m + 1 := by rcases ho with ⟨k, rfl⟩; omega
    rw [h2K]
    have hexp : 1 + (j.1 - i.1 - 1) = j.1 - i.1 := by have := hij; omega
    (conv_rhs => rw [← hexp, pow_add, pow_one]); ring
  · simp only [ho, ↓reduceIte]
    have h2K : K * 2 = q - 2 * m := by rcases Nat.not_odd_iff_even.mp ho with ⟨k, rfl⟩; omega
    rw [h2K, pow_succ]; ring

/-- Characteristic quasi-polynomial of the deletion `C_m \ {x_i + x_j = 1}` for `i < j` and
`q ≥ 2 m + 1` (Theorem 2.7 via deletion-restriction). -/
theorem charQuasiPoly_shiTypeC_erase_sumHyp_one {m q : ℕ}
    [DecidableEq (IntegralHyperplane m)] (i j : Fin m) (hij : i < j) (hq : 2 * m + 1 ≤ q) :
    charQuasiPoly ((shiTypeC m).erase (sumHyp i j 1)) q =
      (q - 2 * m) ^ m +
        if Odd q then
          (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1) * (q - 2 * m + 2) ^ (m - (j.1 + 1))
        else
          (q - 2 * m) ^ (i.1 + 1) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
            (q - 2 * m + 2) ^ (m - (j.1 + 1)) := by
  have hmem : sumHyp i j 1 ∈ shiTypeC m :=
    mem_shiTypeC_iff.mpr (Or.inr (mem_shiTypeD_iff.mpr
      ⟨i, j, hij, Or.inr (Or.inr (Or.inr rfl))⟩))
  have hq0 : 0 < q := by have := j.2; omega
  rw [charQuasiPoly_erase_eq_add_resCharQuasiPoly hmem
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hmem hH' hne) hq0,
    charQuasiPoly_shiTypeC hq, resCharQuasiPoly_shiTypeC_sumHyp_one i j hij hq]

/-! ### 3. Combined main restriction theorem for type C (Theorem 1.6) -/

/-- All six hyperplane-restriction characteristic quasi-polynomials of the type `C` Shi
arrangement `C_m` for `i < j` and `q ≥ 2 m + 1` (Theorem 1.6). -/
theorem resCharQuasiPoly_shiTypeC_main {m q : ℕ} (i j : Fin m) (hij : i < j)
    (hq : 2 * m + 1 ≤ q) :
    resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 0) q =
        (if Odd q then (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1
        else 2 * (q - 2 * m) ^ (m - (i.1 + 1)) * (q - 2 * m + 1) ^ i.1) ∧
    resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 1) q =
        (if Odd q then (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (m - (i.1 + 1)) else 0) ∧
    resCharQuasiPoly (shiTypeC m) (diffHyp i j 0) q =
        (q - 2 * m + 1) ^ (j.1 - i.1 - 1) * (q - 2 * m + 2) ^ (m - j.1 + i.1) ∧
    resCharQuasiPoly (shiTypeC m) (diffHyp i j 1) q =
        (q - 2 * m) ^ (m - j.1 + i.1) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) ∧
    resCharQuasiPoly (shiTypeC m) (sumHyp i j 0) q =
        (if Odd q then
          (q - 2 * m) ^ (m - (j.1 + 1)) * (q - 2 * m + 1) ^ (j.1 - i.1) * (q - 2 * m + 2) ^ i.1
        else
          (q - 2 * m) ^ (m - (j.1 + 1)) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
            (q - 2 * m + 2) ^ (i.1 + 1)) ∧
    resCharQuasiPoly (shiTypeC m) (sumHyp i j 1) q =
        (if Odd q then
          (q - 2 * m) ^ i.1 * (q - 2 * m + 1) ^ (j.1 - i.1) * (q - 2 * m + 2) ^ (m - (j.1 + 1))
        else
          (q - 2 * m) ^ (i.1 + 1) * (q - 2 * m + 1) ^ (j.1 - i.1 - 1) *
            (q - 2 * m + 2) ^ (m - (j.1 + 1))) :=
  ⟨resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero i hq,
   resCharQuasiPoly_shiTypeC_doubleCoordHyp_one i hq,
   resCharQuasiPoly_shiTypeC_diffHyp_zero i j hij hq,
   resCharQuasiPoly_shiTypeC_diffHyp_one i j hij hq,
   resCharQuasiPoly_shiTypeC_sumHyp_zero i j hij hq,
   resCharQuasiPoly_shiTypeC_sumHyp_one i j hij hq⟩

end Papers.arxiv_2509_02043
