module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Krokhin, Danny Vagnozzi,
   "Approximating 1-in-3 SAT by linearly ordered hypergraph 3-colouring is NP-hard",
   arXiv:2508.14606, https://arxiv.org/abs/2508.14606. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14606.Structure
public import Papers.arxiv_2508_14606.BabyPCP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Main NP-Hardness Theorems for `PCSP(LO_2, LO_3)` and `PCSP(LO_3, LO_4)`

Formalizes Section 3.4 (`main.tex:520-648`) of arXiv:2508.14606:

- Lemma `lem:non-unique` (`no_disjoint_nonempty_disagree_of_nonUnique_pureSaturation`).
- Lemma `lem:hitting_set_projections` (`inter_nonempty_of_unique_pureSaturation`).
- Lemma `lem:saturation_commutes_sometimes` (`map_dictating_eq_of_unique_pureSaturation`).
- Theorem `thm:main` (`pcsp_lo2_lo3_npHard`): `PCSP(LO_2, LO_3)` is NP-hard, proved unconditionally
  under standard Lean axioms via `pcsp_npHard_of_minorChain` with parameters `k = 3, l = 4`.
- Example `exmp:1` (`example_nine_ary_non_singleton_I`): the 9-ary polymorphism showing why
  choosing `I(f) = {t}` for all polymorphisms without small `2`-sets fails.
- Corollary (`pcsp_lo3_lo4_npHard`, Theorem 1 of Filakovský–Nakajima–Opršal–Tasaki–Wrochna):
  `PCSP(LO_3, LO_4)` is NP-hard via the gadget reduction `reduceLO23ToLO34`.
- Non-degenerate joint non-vacuity witnesses for `pcspProblem lo23Template` and `MinorChain`.
-/

public section

namespace Papers.arxiv_2508_14606

open Finset Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Lemma `lem:non-unique` (`main.tex:520-532`) -/

/-- **Lemma `lem:non-unique`** (`main.tex:520-532`, generalized: `7 ≤ n`, `NoSmallTwoSets f`, and
`IsBooleanSet f S/T` follow from the existence of distinct pure saturations and disjointness):
if `f` has at least two distinct pure saturations and `t` is the common dictating variable of all
pure saturations of `f`, then `f` cannot have two disjoint non-empty sets `S, T` both disagreeing
with `[t ∈ ·]`. -/
theorem no_disjoint_nonempty_disagree_of_nonUnique_pureSaturation {n : ℕ}
    {f : PolLO23 n}
    (hnonuniq : ∃ g₁ g₂ : PolLO23 n, IsPureSaturation f g₁ ∧ IsPureSaturation f g₂ ∧ g₁ ≠ g₂)
    {t : Fin n} (ht : ∀ g : PolLO23 n, IsPureSaturation f g → IsRecoloredProjection g t)
    {S T : Finset (Fin n)} (hST : Disjoint S T) (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hSneq : f S ≠ iverson t S) (hTneq : f T ≠ iverson t T) : False := by
  classical
  -- Step 1: find a pure saturation `g` and a minimal `2`-set `A` of `g` with `f A ≠ 2`, `f Aᶜ ≠ 2`
  have hex_gA : ∃ (g : PolLO23 n) (A : Finset (Fin n)),
      IsPureSaturation f g ∧ IsMinimalTwoSet g A ∧ IsBooleanSet f A ∧ IsBooleanSet f Aᶜ := by
    obtain ⟨g₁, g₂, hg₁, hg₂, hne⟩ := hnonuniq
    have hdiff : ∃ X : Finset (Fin n), g₁ X ≠ g₂ X := by
      by_contra hall; push Not at hall
      exact hne (PolLO23.ext (funext hall))
    obtain ⟨X, hXdiff⟩ := hdiff
    have hex_one2 : ∃ (g g' : PolLO23 n) (Y : Finset (Fin n)),
        IsPureSaturation f g ∧ IsPureSaturation f g' ∧ g Y = 2 ∧ g' Y ≠ 2 := by
      by_cases h1 : g₁ X = 2
      · exact ⟨g₁, g₂, X, hg₁, hg₂, h1, fun h2 ↦ hXdiff (h1.trans h2.symm)⟩
      · by_cases h2 : g₂ X = 2
        · exact ⟨g₂, g₁, X, hg₂, hg₁, h2, h1⟩
        · exact absurd (((isSaturation_iff.mp hg₁.1).2.2 X h1).trans
            ((isSaturation_iff.mp hg₂.1).2.2 X h2).symm) hXdiff
    obtain ⟨g, g', Y, hg, hg', hgY2, hg'Ybool⟩ := hex_one2
    obtain ⟨A, hAY, hAmin⟩ := exists_minimalTwoSet_subset hgY2
    refine ⟨g, A, hg, hAmin, ?_, ?_⟩
    · intro hfA2
      have hg'A2 : g' A = 2 := (isSaturation_iff.mp hg'.1).2.1 A hfA2
      exact hg'Ybool (hg'.1.1.1 A Y hg'A2 hAY)
    · intro hfAc2
      have hgAc2 : g Aᶜ = 2 := (isSaturation_iff.mp hg.1).2.1 Aᶜ hfAc2
      exact not_disjoint_twoSets g hAmin.1 hgAc2 disjoint_compl_right
  obtain ⟨g, A, hg, hAmin, hfAbool, hfAcbool⟩ := hex_gA
  -- Step 2: reduce to a single non-empty boolean set `S₀` with `g S₀ ≠ 2` and `f S₀ ≠ iverson t S₀`
  have hsingle : ∀ S₀ : Finset (Fin n), S₀.Nonempty → IsBooleanSet g S₀ →
      f S₀ ≠ iverson t S₀ → False := by
    intro S₀ hS₀ne hS₀gbool hS₀neq
    have hgS₀ : g S₀ = f S₀ := (isSaturation_iff.mp hg.1).2.2 S₀ hS₀gbool
    have hdisjT : Disjoint S₀ (minTwoSetUnion g) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hinter : (S₀ ∩ minTwoSetUnion g).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hstat : IsStatic g S₀ :=
        (isStatic_iff_inter_minTwoSetUnion_nonempty hg.1.1 hS₀gbool).mpr hinter
      exact hS₀neq (hgS₀.symm.trans (ht g hg S₀ hstat))
    by_cases hAc3 : Aᶜ.card ≤ 3
    · have hA4 : 4 ≤ A.card := hg.2 A hAmin.1
      obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hAea_bool : IsBooleanSet g (A.erase a) :=
        hAmin.2 (A.erase a) (Finset.erase_ssubset haA)
      have hB2 : g (insert a Aᶜ) = 2 := by
        have heq : (A.erase a)ᶜ = insert a Aᶜ := by
          ext u; simp only [mem_compl, mem_erase, mem_insert, not_and]
          by_cases hua : u = a
          · subst hua; simp
          · simp [hua]
        rw [← heq]
        exact hg.1.1.2 (A.erase a) hAea_bool
      have hBmin : IsMinimalTwoSet g (insert a Aᶜ) := by
        have hB4 : (insert a Aᶜ).card = 4 := by
          have hle : (insert a Aᶜ).card ≤ 4 :=
            (Finset.card_insert_le a Aᶜ).trans (by omega)
          have hge : 4 ≤ (insert a Aᶜ).card := hg.2 _ hB2
          omega
        refine ⟨hB2, fun Z hZ ↦ hg.2.isBooleanSet_of_card_le_three ?_⟩
        have := Finset.card_lt_card hZ
        omega
      obtain ⟨s, hs⟩ := hS₀ne
      have hsT : s ∈ minTwoSetUnion g := by
        by_cases hsA : s ∈ A
        · exact mem_minTwoSetUnion_iff.mpr ⟨A, hAmin, hsA⟩
        · exact mem_minTwoSetUnion_iff.mpr
            ⟨insert a Aᶜ, hBmin, mem_insert_of_mem (mem_compl.mpr hsA)⟩
      exact Finset.disjoint_left.mp hdisjT hs hsT
    · have hAc4 : 4 ≤ Aᶜ.card := by omega
      have hA4 : 4 ≤ A.card := hg.2 A hAmin.1
      have hA_sub_T : A ⊆ minTwoSetUnion g := fun u hu ↦ mem_minTwoSetUnion_iff.mpr ⟨A, hAmin, hu⟩
      have hS₀_disj_A : Disjoint S₀ A := hdisjT.mono_right hA_sub_T
      have hS₀_sub_Ac : S₀ ⊆ Aᶜ := Finset.subset_compl_iff_disjoint_right.mpr hS₀_disj_A
      by_cases hS₀eq : S₀ = Aᶜ
      · -- `g` has a minimal `2`-set `B` distinct from `A` intersecting `Aᶜ`
        obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        have hAea_bool : IsBooleanSet g (A.erase a₁) :=
          hAmin.2 (A.erase a₁) (Finset.erase_ssubset ha₁)
        have hC2 : g (insert a₁ Aᶜ) = 2 := by
          have heq : (A.erase a₁)ᶜ = insert a₁ Aᶜ := by
            ext u; simp only [mem_compl, mem_erase, mem_insert, not_and]
            by_cases hua : u = a₁
            · subst hua; simp
            · simp [hua]
          rw [← heq]
          exact hg.1.1.2 (A.erase a₁) hAea_bool
        obtain ⟨B, hBsub, hBmin⟩ := exists_minimalTwoSet_subset hC2
        have hB4 : 4 ≤ B.card := hg.2 B hBmin.1
        have hBpos : 0 < (B.erase a₁).card := by
          have := Finset.pred_card_le_card_erase (s := B) (a := a₁)
          omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hBpos
        obtain ⟨hba₁, hbB⟩ := mem_erase.mp hb
        have hbAc : b ∈ Aᶜ := by
          rcases mem_insert.mp (hBsub hbB) with rfl | hbAc
          · exact absurd rfl hba₁
          · exact hbAc
        exact Finset.disjoint_left.mp hdisjT (hS₀eq ▸ hbAc)
          (mem_minTwoSetUnion_iff.mpr ⟨B, hBmin, hbB⟩)
      · -- `S₀ ⊂ Aᶜ`: build alternative pure saturation `g'` swapping `A` and `Aᶜ`
        have hS₀_ssub : S₀ ⊂ Aᶜ := Finset.ssubset_iff_subset_ne.mpr ⟨hS₀_sub_Ac, hS₀eq⟩
        have hAneAc : A ≠ Aᶜ := fun h ↦ by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          exact mem_compl.mp (h ▸ ha) ha
        have hsub_compl_bool : ∀ W : Finset (Fin n), W ⊂ Aᶜ → IsBooleanSet g W := by
          intro W hW
          have hAcc : A ⊂ Wᶜ := by
            rw [Finset.ssubset_iff_subset_ne] at hW ⊢
            refine ⟨by simpa using Finset.compl_subset_compl.mpr hW.1, fun heq ↦ hW.2 ?_⟩
            simpa [← heq] using (compl_compl W).symm
          have hgWc2 : g Wᶜ = 2 := hg.1.1.1 A Wᶜ hAmin.1 hAcc.subset
          exact isBooleanSet_of_disjoint_twoSet hgWc2 disjoint_compl_right
        let g'Fn : Finset (Fin n) → Fin 3 := fun X ↦
          if X = A then f A else if X = Aᶜ then 2 else g X
        have hg'Fn_ne2_of_subA : ∀ W : Finset (Fin n), W ⊆ A → g'Fn W ≠ 2 := by
          intro W hWA
          have hWneAc : W ≠ Aᶜ := fun h ↦ by
            obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < Aᶜ.card)
            exact mem_compl.mp hb (hWA (h ▸ hb))
          by_cases hWAeq : W = A
          · simp only [g'Fn, hWAeq, ↓reduceIte]; exact hfAbool
          · simp only [g'Fn, hWAeq, hWneAc, ↓reduceIte]
            exact hAmin.2 W (Finset.ssubset_iff_subset_ne.mpr ⟨hWA, hWAeq⟩)
        have hg'Fn_eqf_of_ssubAc : ∀ W : Finset (Fin n), W ⊂ Aᶜ → g'Fn W = f W := by
          intro W hW
          have hWneAc : W ≠ Aᶜ := hW.ne
          have hWneA : W ≠ A := fun h ↦ by
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
            exact mem_compl.mp (hW.subset (h ▸ ha)) ha
          simp only [g'Fn, hWneA, hWneAc, ↓reduceIte]
          exact (isSaturation_iff.mp hg.1).2.2 W (hsub_compl_bool W hW)
        have hg'Part : ∀ X Y Z : Finset (Fin n), IsPartition3 X Y Z →
            ![g'Fn X, g'Fn Y, g'Fn Z] ∈ loRel 3 := by
          intro X Y Z hP
          have hdisj_case : ∀ U V W : Finset (Fin n), IsPartition3 U V W →
              (U = Aᶜ ∨ U = A) → ![g'Fn U, g'Fn V, g'Fn W] ∈ loRel 3 := by
            intro U V W hPUV hU
            rcases hU with hUAc | hUA
            · rw [hUAc] at hPUV ⊢
              have hVA : V ⊆ A := by
                have := Finset.subset_compl_iff_disjoint_left.mpr hPUV.1
                simpa using this
              have hWA : W ⊆ A := by
                have := Finset.subset_compl_iff_disjoint_left.mpr hPUV.2.1
                simpa using this
              rw [mem_loRel_three_iff]
              left
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.tail_cons, Matrix.head_cons]
              refine ⟨by simp [g'Fn, hAneAc.symm], hg'Fn_ne2_of_subA V hVA,
                hg'Fn_ne2_of_subA W hWA⟩
            · rw [hUA] at hPUV ⊢
              have hVsub : V ⊆ Aᶜ := Finset.subset_compl_iff_disjoint_left.mpr hPUV.1
              have hWsub : W ⊆ Aᶜ := Finset.subset_compl_iff_disjoint_left.mpr hPUV.2.1
              by_cases hVeq : V = Aᶜ
              · rw [hVeq] at hPUV ⊢
                have hWA : W ⊆ A := by
                  have := Finset.subset_compl_iff_disjoint_left.mpr hPUV.2.2.1
                  simpa using this
                rw [mem_loRel_three_iff]
                right; left
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.tail_cons, Matrix.head_cons]
                exact ⟨by simp [g'Fn, hAneAc.symm], hg'Fn_ne2_of_subA A Subset.rfl,
                  hg'Fn_ne2_of_subA W hWA⟩
              · by_cases hWeq : W = Aᶜ
                · rw [hWeq] at hPUV ⊢
                  have hVA : V ⊆ A := by
                    have := Finset.subset_compl_iff_disjoint_right.mpr hPUV.2.2.1
                    simpa using this
                  rw [mem_loRel_three_iff]
                  right; right; left
                  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                    Matrix.tail_cons, Matrix.head_cons]
                  exact ⟨by simp [g'Fn, hAneAc.symm], hg'Fn_ne2_of_subA A Subset.rfl,
                    hg'Fn_ne2_of_subA V hVA⟩
                · have hVss : V ⊂ Aᶜ := Finset.ssubset_iff_subset_ne.mpr ⟨hVsub, hVeq⟩
                  have hWss : W ⊂ Aᶜ := Finset.ssubset_iff_subset_ne.mpr ⟨hWsub, hWeq⟩
                  have h1 : g'Fn A = f A := by simp [g'Fn]
                  have h2 : g'Fn V = f V := hg'Fn_eqf_of_ssubAc V hVss
                  have h3 : g'Fn W = f W := hg'Fn_eqf_of_ssubAc W hWss
                  rw [h1, h2, h3]
                  exact f.map_partition hPUV
          by_cases hX : X = Aᶜ ∨ X = A
          · exact hdisj_case X Y Z hP hX
          · by_cases hY : Y = Aᶜ ∨ Y = A
            · have hP' : IsPartition3 Y Z X :=
                ⟨hP.2.2.1, hP.1.symm, hP.2.1.symm,
                  by rw [← hP.2.2.2]; ext u; simp only [mem_union]; tauto⟩
              have hlo := hdisj_case Y Z X hP' hY
              have hperm := loRel_perm hlo (Equiv.swap 0 2 |>.trans (Equiv.swap 0 1))
              have heq : (![g'Fn Y, g'Fn Z, g'Fn X] ∘
                  (Equiv.swap 0 2 |>.trans (Equiv.swap 0 1))) = ![g'Fn X, g'Fn Y, g'Fn Z] := by
                funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
              rwa [heq] at hperm
            · by_cases hZ : Z = Aᶜ ∨ Z = A
              · have hP' : IsPartition3 Z X Y :=
                  ⟨hP.2.1.symm, hP.2.2.1.symm, hP.1,
                    by rw [← hP.2.2.2]; ext u; simp only [mem_union]; tauto⟩
                have hlo := hdisj_case Z X Y hP' hZ
                have hperm := loRel_perm hlo (Equiv.swap 0 1 |>.trans (Equiv.swap 0 2))
                have heq : (![g'Fn Z, g'Fn X, g'Fn Y] ∘
                    (Equiv.swap 0 1 |>.trans (Equiv.swap 0 2))) = ![g'Fn X, g'Fn Y, g'Fn Z] := by
                  funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
                rwa [heq] at hperm
              · push Not at hX hY hZ
                have h1 : g'Fn X = g X := by simp [g'Fn, hX.1, hX.2]
                have h2 : g'Fn Y = g Y := by simp [g'Fn, hY.1, hY.2]
                have h3 : g'Fn Z = g Z := by simp [g'Fn, hZ.1, hZ.2]
                rw [h1, h2, h3]
                exact g.map_partition hP
        let g' : PolLO23 n := ⟨g'Fn, hg'Part⟩
        have hg'sat : IsSaturated g' := by
          refine ⟨fun X Y hX2 hXY ↦ ?_, fun X hXbool ↦ ?_⟩
          · change g'Fn X = 2 at hX2; change g'Fn Y = 2
            by_cases hXA : X = A
            · simp only [g'Fn, hXA, ↓reduceIte] at hX2; exact absurd hX2 hfAbool
            · by_cases hXAc : X = Aᶜ
              · subst hXAc
                by_cases hYAc : Y = Aᶜ
                · simp [g'Fn, hYAc, hAneAc.symm]
                · have hYneA : Y ≠ A := fun h ↦ by
                    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < Aᶜ.card)
                    exact mem_compl.mp hb (h ▸ hXY hb)
                  have hYcss : Yᶜ ⊂ A := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨by simpa using Finset.compl_subset_compl.mpr hXY, fun h ↦ hYAc ?_⟩
                    simpa [h] using (compl_compl Y).symm
                  have hgYc : IsBooleanSet g Yᶜ := hAmin.2 Yᶜ hYcss
                  have hgY2 : g Y = 2 := by simpa using hg.1.1.2 Yᶜ hgYc
                  simp [g'Fn, hYneA, hYAc, hgY2]
              · simp only [g'Fn, hXA, hXAc, ↓reduceIte] at hX2
                have hgY2 : g Y = 2 := hg.1.1.1 X Y hX2 hXY
                have hYneA : Y ≠ A := fun h ↦
                  hAmin.2 X (Finset.ssubset_iff_subset_ne.mpr ⟨h ▸ hXY, hXA⟩) hX2
                by_cases hYAc : Y = Aᶜ
                · simp [g'Fn, hYAc, hAneAc.symm]
                · simp [g'Fn, hYneA, hYAc, hgY2]
          · change g'Fn X ≠ 2 at hXbool; change g'Fn Xᶜ = 2
            by_cases hXA : X = A
            · subst hXA; simp [g'Fn, hAneAc.symm]
            · by_cases hXAc : X = Aᶜ
              · subst hXAc; simp [g'Fn, hAneAc.symm] at hXbool
              · simp only [g'Fn, hXA, hXAc, ↓reduceIte] at hXbool
                have hgXc2 : g Xᶜ = 2 := hg.1.1.2 X hXbool
                have hXcneA : Xᶜ ≠ A := fun h ↦ hXAc (by simpa [h] using (compl_compl X).symm)
                by_cases hXcAc : Xᶜ = Aᶜ
                · simp [g'Fn, hXcAc, hAneAc.symm]
                · simp [g'Fn, hXcneA, hXcAc, hgXc2]
        have hg'pure : IsPureSaturation f g' := by
          refine ⟨isSaturation_iff.mpr ⟨hg'sat, fun X hX2 ↦ ?_, fun X hXbool ↦ ?_⟩, fun X hX2 ↦ ?_⟩
          · change g'Fn X = 2
            have hXneA : X ≠ A := fun h ↦ hfAbool (h ▸ hX2)
            by_cases hXAc : X = Aᶜ
            · simp [g'Fn, hXAc, hAneAc.symm]
            · simp [g'Fn, hXneA, hXAc, (isSaturation_iff.mp hg.1).2.1 X hX2]
          · change g'Fn X ≠ 2 at hXbool; change g'Fn X = f X
            by_cases hXA : X = A
            · simp [g'Fn, hXA]
            · by_cases hXAc : X = Aᶜ
              · subst hXAc; simp [g'Fn, hAneAc.symm] at hXbool
              · simp only [g'Fn, hXA, hXAc, ↓reduceIte] at hXbool ⊢
                exact (isSaturation_iff.mp hg.1).2.2 X hXbool
          · change g'Fn X = 2 at hX2
            by_cases hXA : X = A
            · simp only [g'Fn, hXA, ↓reduceIte] at hX2; exact absurd hX2 hfAbool
            · by_cases hXAc : X = Aᶜ
              · exact hXAc ▸ hAc4
              · simp only [g'Fn, hXA, hXAc, ↓reduceIte] at hX2
                exact hg.2 X hX2
        have hAc_min' : IsMinimalTwoSet g' Aᶜ := by
          refine ⟨by change g'Fn Aᶜ = 2; simp [g'Fn, hAneAc.symm], fun W hW ↦ ?_⟩
          change g'Fn W ≠ 2
          rw [hg'Fn_eqf_of_ssubAc W hW]
          have hgWbool : IsBooleanSet g W := hsub_compl_bool W hW
          rw [← (isSaturation_iff.mp hg.1).2.2 W hgWbool]
          exact hgWbool
        have hg'S₀ : g' S₀ = f S₀ := hg'Fn_eqf_of_ssubAc S₀ hS₀_ssub
        have hS₀_g'bool : IsBooleanSet g' S₀ := by
          change g' S₀ ≠ 2; rw [hg'S₀]; rw [← hgS₀]; exact hS₀gbool
        have hS₀_stat' : IsStatic g' S₀ := by
          rw [isStatic_iff_inter_minTwoSetUnion_nonempty hg'sat hS₀_g'bool]
          obtain ⟨s, hs⟩ := hS₀ne
          exact ⟨s, mem_inter.mpr ⟨hs, mem_minTwoSetUnion_iff.mpr ⟨Aᶜ, hAc_min', hS₀_sub_Ac hs⟩⟩⟩
        exact hS₀neq (hg'S₀.symm.trans (ht g' hg'pure S₀ hS₀_stat'))
  by_cases hgS2 : g S = 2
  · exact hsingle T hTne (isBooleanSet_of_disjoint_twoSet hgS2 hST.symm) hTneq
  · exact hsingle S hSne hgS2 hSneq

/-! ### Lemma `lem:hitting_set_projections` (`main.tex:534-541`) -/

/-- **Lemma `lem:hitting_set_projections`** (`main.tex:534-541`): if `f` has arity `n ≥ 7`, no
small `2`-sets, and a unique pure saturation `g` with dictating variable `t`, then any `1`-set `X`
containing `t` intersects every `1`-set `Y` meeting `T_g`. -/
theorem inter_nonempty_of_unique_pureSaturation {n : ℕ} (hn : 7 ≤ n)
    {f g : PolLO23 n} (hf : NoSmallTwoSets f) (hg : IsPureSaturation f g)
    (huniq : ∀ g' : PolLO23 n, IsPureSaturation f g' → g' = g)
    {t : Fin n} (ht : IsRecoloredProjection g t)
    {X Y : Finset (Fin n)} (htX : t ∈ X) (hX1 : f X = 1) (hY1 : f Y = 1)
    (hYT : (Y ∩ minTwoSetUnion g).Nonempty) : (X ∩ Y).Nonempty := by
  by_cases hgY2 : g Y = 2
  · have hYbool : IsBooleanSet f Y := by change f Y ≠ 2; rw [hY1]; decide
    have hne : g Y ≠ f Y := by rw [hgY2, hY1]; decide
    have hcase := (unique_pureSaturation_ne_iff hn hg huniq hYbool).mp hne
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hempty
    let W := (X ∪ Y)ᶜ
    have hP : IsPartition3 W X Y :=
      ⟨disjoint_compl_left.mono_right subset_union_left,
       disjoint_compl_left.mono_right subset_union_right,
       hempty, by
         ext u; simp only [W, mem_union, mem_compl, mem_univ, iff_true]; tauto⟩
    have hlo := (mem_loRel_three_iff _).mp (f.map_partition hP)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hX1, hY1] at hlo
    have hW2 : f W = 2 := by
      rcases hlo with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
        ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    rcases hcase with hlarge | ⟨Z, hZY, hZ2⟩
    · have hWsub : W ⊆ Yᶜ := Finset.compl_subset_compl.mpr subset_union_right
      have hWle : W.card ≤ 3 := by
        have h1 : W.card ≤ Yᶜ.card := Finset.card_le_card hWsub
        have h2 : Yᶜ.card = n - Y.card := by rw [Finset.card_compl, Fintype.card_fin]
        omega
      have hWge := hf W hW2
      omega
    · have hWZ : Disjoint W Z := hP.2.1.mono_right hZY.subset
      exact not_disjoint_twoSets f hW2 hZ2 hWZ
  · have hgY1 : g Y = 1 := ((isSaturation_iff.mp hg.1).2.2 Y hgY2).trans hY1
    have hstat : IsStatic g Y :=
      (isStatic_iff_inter_minTwoSetUnion_nonempty hg.1.1 hgY2).mpr hYT
    have hiv := ht Y hstat
    rw [hgY1] at hiv
    have htY : t ∈ Y := by
      by_contra hnt
      simp [hnt] at hiv
    exact ⟨t, mem_inter.mpr ⟨htX, htY⟩⟩

/-! ### Lemma `lem:saturation_commutes_sometimes` (`main.tex:543-552`) -/

/-- **Lemma `lem:saturation_commutes_sometimes`** (`main.tex:543-552`, generalized: uniqueness of
`g` is not needed): if `g` is a pure saturation of `f` with dictating variable `t`, `f' = f.minor π`
has arity `m ≥ 7` and unique pure saturation `g'` with dictating variable `t'`, and `g'` has no
minimal `2`-set of size `≥ m - 3`, then `π t = t'`. -/
theorem map_dictating_eq_of_unique_pureSaturation {n m : ℕ} (hm : 7 ≤ m)
    {f g : PolLO23 n} (hg : IsPureSaturation f g)
    {t : Fin n} (ht : IsRecoloredProjection g t)
    (π : Fin n → Fin m) {g' : PolLO23 m}
    (hg' : IsPureSaturation (f.minor π) g')
    (huniq' : ∀ g₂ : PolLO23 m, IsPureSaturation (f.minor π) g₂ → g₂ = g')
    {t' : Fin m} (ht' : IsRecoloredProjection g' t')
    (hno_big : ∀ Q : Finset (Fin m), IsMinimalTwoSet g' Q → Q.card < m - 3) :
    π t = t' := by
  -- Step 1: `g'` and `g.minor π` agree on all boolean sets of `g'`
  have hcoincide : ∀ X : Finset (Fin m), IsBooleanSet g' X →
      g (finPreimage π X) = g' X := by
    intro X hXbool
    have hg'Xc2 : g' Xᶜ = 2 := hg'.1.1.2 X hXbool
    obtain ⟨Q, hQsub, hQmin⟩ := exists_minimalTwoSet_subset hg'Xc2
    have hQlt : Q.card < m - 3 := hno_big Q hQmin
    have hexZ : ∃ Z : Finset (Fin m), Z ⊆ Xᶜ ∧ f (finPreimage π Z) = 2 := by
      by_cases hf'Q : f.minor π Q = 2
      · exact ⟨Q, hQsub, by simpa using hf'Q⟩
      · have hne : g' Q ≠ f.minor π Q := by rw [hQmin.1]; exact Ne.symm hf'Q
        rcases (unique_pureSaturation_ne_iff hm hg' huniq' hf'Q).mp hne with hlarge | ⟨Z, hZQ, hZ2⟩
        · omega
        · exact ⟨Z, hZQ.subset.trans hQsub, by simpa using hZ2⟩
    obtain ⟨Z, hZsub, hfZ2⟩ := hexZ
    have hgZ2 : g (finPreimage π Z) = 2 := (isSaturation_iff.mp hg.1).2.1 _ hfZ2
    have hdisj : Disjoint (finPreimage π X) (finPreimage π Z) :=
      disjoint_finPreimage π (disjoint_compl_right.mono_right hZsub)
    have hgXbool : IsBooleanSet g (finPreimage π X) := isBooleanSet_of_disjoint_twoSet hgZ2 hdisj
    have h1 : g (finPreimage π X) = f (finPreimage π X) :=
      (isSaturation_iff.mp hg.1).2.2 _ hgXbool
    have h2 : g' X = f (finPreimage π X) := by
      simpa using (isSaturation_iff.mp hg'.1).2.2 X hXbool
    exact h1.trans h2.symm
  -- Step 2: static `1`-sets of `g'` pull back to static `1`-sets of `g`
  have hpull_mem : ∀ A : Finset (Fin m), IsStatic g' A → g' A = 1 → π t ∈ A := by
    intro A hAstat hA1
    obtain ⟨B, C, hBP⟩ := (isStatic_iff_exists_booleanPartition hAstat.1).mp hAstat
    have hBPg : IsBooleanPartition g (finPreimage π A) (finPreimage π B) (finPreimage π C) := by
      refine ⟨isPartition3_finPreimage π hBP.1, ?_, ?_, ?_⟩
      · change g (finPreimage π A) ≠ 2; rw [hcoincide A hBP.2.1]; exact hBP.2.1
      · change g (finPreimage π B) ≠ 2; rw [hcoincide B hBP.2.2.1]; exact hBP.2.2.1
      · change g (finPreimage π C) ≠ 2; rw [hcoincide C hBP.2.2.2]; exact hBP.2.2.2
    have hstat_pre : IsStatic g (finPreimage π A) :=
      (isStatic_iff_exists_booleanPartition hBPg.2.1).mpr ⟨_, _, hBPg⟩
    have hiv := ht (finPreimage π A) hstat_pre
    rw [hcoincide A hBP.2.1, hA1] at hiv
    have ht_pre : t ∈ finPreimage π A := by
      by_contra hnt; simp [hnt] at hiv
    exact mem_finPreimage.mp ht_pre
  -- Step 3: pick distinct `a, b ∈ T_{g'} \ {t'}` and apply Step 2 to `{t', a}` and `{t', b}`
  have hTg7 : 7 ≤ (minTwoSetUnion g').card := seven_le_card_minTwoSetUnion hg'.1.1 hg'.2
  have herase_gt1 : 1 < ((minTwoSetUnion g').erase t').card := by
    have := Finset.pred_card_le_card_erase (s := minTwoSetUnion g') (a := t')
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp herase_gt1
  obtain ⟨hat', haT⟩ := mem_erase.mp ha
  obtain ⟨hbt', hbT⟩ := mem_erase.mp hb
  have hpair_static : ∀ x ∈ minTwoSetUnion g', IsStatic g' {t', x} ∧ g' {t', x} = 1 := by
    intro x hxT
    have hbool : IsBooleanSet g' {t', x} :=
      hg'.2.isBooleanSet_of_card_le_three ((Finset.card_insert_le _ _).trans (by simp))
    have hstat : IsStatic g' {t', x} :=
      (isStatic_iff_inter_minTwoSetUnion_nonempty hg'.1.1 hbool).mpr
        ⟨x, mem_inter.mpr ⟨by simp, hxT⟩⟩
    exact ⟨hstat, by simpa using ht' {t', x} hstat⟩
  have hpa := hpull_mem {t', a} (hpair_static a haT).1 (hpair_static a haT).2
  have hpb := hpull_mem {t', b} (hpair_static b hbT).1 (hpair_static b hbT).2
  simp only [mem_insert, mem_singleton] at hpa hpb
  rcases hpa with h | h
  · exact h
  · rcases hpb with h' | h'
    · exact h'
    · exact absurd (h.symm.trans h') hab

/-! ### Theorem `thm:main`: NP-Hardness of `PCSP(LO_2, LO_3)` (`main.tex:184-186, 556-585`) -/

/-- The unique dictating variable of an `n`-ary polymorphism `f` of `(LO_2, LO_3)` without small
`2`-sets, given by Theorem `thm:structure`. -/
private noncomputable def dictatingVar {n : ℕ} (f : PolLO23 n) (hf : NoSmallTwoSets f) : Fin n :=
  (structure_pol_lo2_lo3 hf).choose

private theorem dictatingVar_spec {n : ℕ} (f : PolLO23 n) (hf : NoSmallTwoSets f) :
    (n ≤ 6 ∧ IsRecoloredProjection f (dictatingVar f hf)) ∨
    (7 ≤ n ∧ ∀ g : PolLO23 n, IsPureSaturation f g →
      IsRecoloredProjection g (dictatingVar f hf)) :=
  (structure_pol_lo2_lo3 hf).choose_spec.1

/-- Helper picking an element of `T_{g₀} \ {t}` for `n ≥ 7` and `NoSmallTwoSets f`. -/
private noncomputable def choiceSecondVar {n : ℕ} (hn7 : 7 ≤ n) (f : PolLO23 n)
    (hf : NoSmallTwoSets f) : Fin n := by
  classical
  set g₀ := (exists_pureSaturation hn7 hf).choose
  have hg₀ : IsPureSaturation f g₀ := (exists_pureSaturation hn7 hf).choose_spec
  have hpos : 0 < ((minTwoSetUnion g₀).erase (dictatingVar f hf)).card := by
    have h7 := seven_le_card_minTwoSetUnion hg₀.1.1 hg₀.2
    have hpred := Finset.pred_card_le_card_erase (s := minTwoSetUnion g₀) (a := dictatingVar f hf)
    omega
  exact (Finset.card_pos.mp hpos).choose

private theorem choiceSecondVar_spec {n : ℕ} (hn7 : 7 ≤ n) (f : PolLO23 n)
    (hf : NoSmallTwoSets f) :
    f {dictatingVar f hf, choiceSecondVar hn7 f hf} = 1 := by
  classical
  set g₀ := (exists_pureSaturation hn7 hf).choose
  have hg₀ : IsPureSaturation f g₀ := (exists_pureSaturation hn7 hf).choose_spec
  have hpos : 0 < ((minTwoSetUnion g₀).erase (dictatingVar f hf)).card := by
    have h7 := seven_le_card_minTwoSetUnion hg₀.1.1 hg₀.2
    have hpred := Finset.pred_card_le_card_erase (s := minTwoSetUnion g₀) (a := dictatingVar f hf)
    omega
  have haT : choiceSecondVar hn7 f hf ∈ minTwoSetUnion g₀ :=
    (mem_erase.mp (Finset.card_pos.mp hpos).choose_spec).2
  have hbool : IsBooleanSet g₀ {dictatingVar f hf, choiceSecondVar hn7 f hf} :=
    hg₀.2.isBooleanSet_of_card_le_three ((Finset.card_insert_le _ _).trans (by simp))
  have hstat : IsStatic g₀ {dictatingVar f hf, choiceSecondVar hn7 f hf} :=
    (isStatic_iff_inter_minTwoSetUnion_nonempty hg₀.1.1 hbool).mpr
      ⟨choiceSecondVar hn7 f hf, mem_inter.mpr ⟨by simp, haT⟩⟩
  rcases dictatingVar_spec f hf with ⟨h6', _⟩ | ⟨_, hall⟩
  · omega
  · have hgval : g₀ {dictatingVar f hf, choiceSecondVar hn7 f hf} = 1 := by
      simpa using hall g₀ hg₀ {dictatingVar f hf, choiceSecondVar hn7 f hf} hstat
    exact ((isSaturation_iff.mp hg₀.1).2.2 _ hbool).symm.trans hgval

/-- Choice set `I(f)` of size `≤ 3` used in the proof of Theorem `thm:main` (`main.tex:560`). -/
private noncomputable def choiceSet {n : ℕ} (f : PolLO23 n) : Finset (Fin n) := by
  classical
  exact if h : ∃ S : Finset (Fin n), IsSmallTwoSet f S then h.choose
    else if h6 : n ≤ 6 then {dictatingVar f ((noSmallTwoSets_iff f).mpr h)}
    else if f {dictatingVar f ((noSmallTwoSets_iff f).mpr h)} = 1 then
      {dictatingVar f ((noSmallTwoSets_iff f).mpr h)}
    else
      {dictatingVar f ((noSmallTwoSets_iff f).mpr h),
       choiceSecondVar (by omega) f ((noSmallTwoSets_iff f).mpr h)}

private theorem choiceSet_card_le_three {n : ℕ} (f : PolLO23 n) :
    (choiceSet f).card ≤ 3 := by
  classical
  unfold choiceSet
  split_ifs with h h6 h1
  · exact h.choose_spec.2
  · simp
  · simp
  · exact (Finset.card_insert_le _ _).trans (by simp)

private theorem choiceSet_twoSet {n : ℕ} (f : PolLO23 n)
    (h : ∃ S : Finset (Fin n), IsSmallTwoSet f S) : f (choiceSet f) = 2 := by
  classical
  simp only [choiceSet, h, ↓reduceDIte]
  exact h.choose_spec.1

private theorem choiceSet_of_noSmallTwoSets {n : ℕ} (f : PolLO23 n) (hf : NoSmallTwoSets f) :
    dictatingVar f hf ∈ choiceSet f ∧ f (choiceSet f) = 1 := by
  classical
  have hnot : ¬ ∃ S : Finset (Fin n), IsSmallTwoSet f S := (noSmallTwoSets_iff f).mp hf
  simp only [choiceSet, hnot, ↓reduceDIte]
  split_ifs with h6 h1
  · refine ⟨by simp, ?_⟩
    have hstat : IsStatic f {dictatingVar f hf} :=
      isStatic_of_card_le_three_of_le_six h6 hf (by simp)
    rcases dictatingVar_spec f hf with ⟨_, ht⟩ | ⟨h7, _⟩
    · simpa using ht {dictatingVar f hf} hstat
    · omega
  · exact ⟨by simp, h1⟩
  · exact ⟨by simp, choiceSecondVar_spec (by omega) f hf⟩

/-- Preimage of the dictating variable under any minor map is non-empty (`main.tex:562-563`). -/
private theorem preimage_dictatingVar_nonempty {n m : ℕ} {f : PolLO23 n} (π : Fin n → Fin m)
    (hf' : NoSmallTwoSets (f.minor π)) :
    (finPreimage π {dictatingVar (f.minor π) hf'}).Nonempty := by
  set h := f.minor π
  set t := dictatingVar h hf'
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hnot_hit : ∀ x : Fin n, π x ≠ t := fun x hx ↦ by
    have : x ∈ finPreimage π {t} := mem_finPreimage.mpr (mem_singleton.mpr hx)
    rw [hempty] at this; exact notMem_empty x this
  have hdummy : ∀ S : Finset (Fin m), h (insert t S) = h S := by
    intro S
    simp only [h, PolLO23.minor_apply]
    congr 1; ext x; simp only [mem_finPreimage, mem_insert, hnot_hit x, false_or]
  have hm_pos : 1 ≤ m := h.arity_pos
  by_cases hm1 : m = 1
  · subst hm1
    have hn_pos : 1 ≤ n := f.arity_pos
    exact hnot_hit ⟨0, hn_pos⟩ (Subsingleton.elim _ _)
  · by_cases hm6 : m ≤ 6
    · have hex_a : ∃ a : Fin m, a ≠ t := by
        have hpos : 0 < ((Finset.univ : Finset (Fin m)).erase t).card := by
          rw [Finset.card_erase_of_mem (mem_univ t), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        exact ⟨a, (mem_erase.mp ha).1⟩
      obtain ⟨a, hat⟩ := hex_a
      have hst1 : IsStatic h {a} := isStatic_of_card_le_three_of_le_six hm6 hf' (by simp)
      have hst2 : IsStatic h (insert t {a}) :=
        isStatic_of_card_le_three_of_le_six hm6 hf' ((Finset.card_insert_le _ _).trans (by simp))
      rcases dictatingVar_spec h hf' with ⟨_, hproj⟩ | ⟨h7, _⟩
      · have h0 : h {a} = 0 := by simpa [t, hat.symm] using hproj {a} hst1
        have h1 : h (insert t {a}) = 1 := by simpa [t] using hproj (insert t {a}) hst2
        exact absurd (h1.symm.trans ((hdummy {a}).trans h0)) (by decide)
      · omega
    · obtain ⟨g, hg⟩ := exists_pureSaturation (by omega) hf'
      have hpos : 0 < ((minTwoSetUnion g).erase t).card := by
        have h7 := seven_le_card_minTwoSetUnion hg.1.1 hg.2
        have := Finset.pred_card_le_card_erase (s := minTwoSetUnion g) (a := t)
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      obtain ⟨hat, haT⟩ := mem_erase.mp ha
      have hb1 : IsBooleanSet g {a} := hg.2.isBooleanSet_of_card_le_three (by simp)
      have hb2 : IsBooleanSet g (insert t {a}) :=
        hg.2.isBooleanSet_of_card_le_three ((Finset.card_insert_le _ _).trans (by simp))
      have hst1 : IsStatic g {a} :=
        (isStatic_iff_inter_minTwoSetUnion_nonempty hg.1.1 hb1).mpr
          ⟨a, mem_inter.mpr ⟨by simp, haT⟩⟩
      have hst2 : IsStatic g (insert t {a}) :=
        (isStatic_iff_inter_minTwoSetUnion_nonempty hg.1.1 hb2).mpr
          ⟨a, mem_inter.mpr ⟨by simp, haT⟩⟩
      rcases dictatingVar_spec h hf' with ⟨h6, _⟩ | ⟨_, hall⟩
      · omega
      · have h0 : h {a} = 0 :=
          ((isSaturation_iff.mp hg.1).2.2 {a} hb1).symm.trans
            (by simpa [t, hat.symm] using hall g hg {a} hst1)
        have h1 : h (insert t {a}) = 1 :=
          ((isSaturation_iff.mp hg.1).2.2 (insert t {a}) hb2).symm.trans
            (by simpa [t] using hall g hg (insert t {a}) hst2)
        exact absurd (h1.symm.trans ((hdummy {a}).trans h0)) (by decide)

/-- Step from `main.tex:573-577`: when `f₁` has no small `2`-sets and either `n₁ ≤ 6` or `f₁` has
non-unique pure saturations, any minor `f₂ = f₁.minor π` without small `2`-sets satisfies
`π (dictatingVar f₁) = dictatingVar f₂`. -/
private theorem map_dictatingVar_of_small_or_nonUnique {n₁ n₂ : ℕ}
    {f₁ : PolLO23 n₁} {f₂ : PolLO23 n₂} {π : Fin n₁ → Fin n₂} (hmin : f₁.minor π = f₂)
    (hf₁ : NoSmallTwoSets f₁) (hf₂ : NoSmallTwoSets f₂)
    (hcase : n₁ ≤ 6 ∨
      ∃ g₁ g₂ : PolLO23 n₁, IsPureSaturation f₁ g₁ ∧ IsPureSaturation f₁ g₂ ∧ g₁ ≠ g₂) :
    π (dictatingVar f₁ hf₁) = dictatingVar f₂ hf₂ := by
  set t₁ := dictatingVar f₁ hf₁
  set t₂ := dictatingVar f₂ hf₂
  by_contra hne
  set s := π t₁
  -- Find disjoint `S', T' ⊆ Fin n₂` with `s ∈ S'`, `f₂ S' = 0`, `t₂ ∈ T'`, `f₂ T' = 1`
  have hexST' : ∃ S' T' : Finset (Fin n₂), Disjoint S' T' ∧
      s ∈ S' ∧ f₂ S' = 0 ∧ t₂ ∈ T' ∧ f₂ T' = 1 := by
    by_cases hn₂6 : n₂ ≤ 6
    · rcases dictatingVar_spec f₂ hf₂ with ⟨_, hproj₂⟩ | ⟨h7, _⟩
      · have hS'stat : IsStatic f₂ {s} := isStatic_of_card_le_three_of_le_six hn₂6 hf₂ (by simp)
        have hT'stat : IsStatic f₂ {t₂} := isStatic_of_card_le_three_of_le_six hn₂6 hf₂ (by simp)
        exact ⟨{s}, {t₂}, Finset.disjoint_singleton.mpr hne, by simp,
          by simpa [t₂, Ne.symm hne] using hproj₂ {s} hS'stat, by simp,
          by simpa [t₂] using hproj₂ {t₂} hT'stat⟩
      · omega
    · obtain ⟨g₂, hg₂⟩ := exists_pureSaturation (by omega) hf₂
      rcases dictatingVar_spec f₂ hf₂ with ⟨h6, _⟩ | ⟨_, hall₂⟩
      · omega
      have hT7 := seven_le_card_minTwoSetUnion hg₂.1.1 hg₂.2
      have hcard_gt1 : 1 < (((minTwoSetUnion g₂).erase s).erase t₂).card := by
        have h1 := Finset.pred_card_le_card_erase (s := minTwoSetUnion g₂) (a := s)
        have h2 := Finset.pred_card_le_card_erase (s := (minTwoSetUnion g₂).erase s) (a := t₂)
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_gt1
      obtain ⟨hat₂, ha1⟩ := mem_erase.mp ha
      obtain ⟨has, haT⟩ := mem_erase.mp ha1
      obtain ⟨hbt₂, hb1⟩ := mem_erase.mp hb
      obtain ⟨hbs, hbT⟩ := mem_erase.mp hb1
      have hdisj : Disjoint ({s, a} : Finset (Fin n₂)) {t₂, b} := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        simp only [mem_insert, mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
        · exact hne h
        · exact hbs h.symm
        · exact hat₂ h
        · exact hab h
      have hS'bool : IsBooleanSet g₂ {s, a} :=
        hg₂.2.isBooleanSet_of_card_le_three ((Finset.card_insert_le _ _).trans (by simp))
      have hT'bool : IsBooleanSet g₂ {t₂, b} :=
        hg₂.2.isBooleanSet_of_card_le_three ((Finset.card_insert_le _ _).trans (by simp))
      have hS'stat : IsStatic g₂ {s, a} :=
        (isStatic_iff_inter_minTwoSetUnion_nonempty hg₂.1.1 hS'bool).mpr
          ⟨a, mem_inter.mpr ⟨by simp, haT⟩⟩
      have hT'stat : IsStatic g₂ {t₂, b} :=
        (isStatic_iff_inter_minTwoSetUnion_nonempty hg₂.1.1 hT'bool).mpr
          ⟨b, mem_inter.mpr ⟨by simp, hbT⟩⟩
      have ht₂not : t₂ ∉ ({s, a} : Finset (Fin n₂)) := by
        simp [Ne.symm hne, Ne.symm hat₂]
      have hfS' : f₂ {s, a} = 0 :=
        ((isSaturation_iff.mp hg₂.1).2.2 _ hS'bool).symm.trans
          (by simpa [t₂, ht₂not] using hall₂ g₂ hg₂ {s, a} hS'stat)
      have hfT' : f₂ {t₂, b} = 1 :=
        ((isSaturation_iff.mp hg₂.1).2.2 _ hT'bool).symm.trans
          (by simpa [t₂] using hall₂ g₂ hg₂ {t₂, b} hT'stat)
      exact ⟨{s, a}, {t₂, b}, hdisj, by simp, hfS', by simp, hfT'⟩
  obtain ⟨S', T', hST', hsS', hf₂S', ht₂T', hf₂T'⟩ := hexST'
  let S := finPreimage π S'
  let T := finPreimage π T'
  have hST : Disjoint S T := disjoint_finPreimage π hST'
  have ht₁S : t₁ ∈ S := mem_finPreimage.mpr hsS'
  have ht₁T : t₁ ∉ T := Finset.disjoint_left.mp hST ht₁S
  have hSne : S.Nonempty := ⟨t₁, ht₁S⟩
  have hTne : T.Nonempty := by
    have hpre_ne : (finPreimage π {t₂}).Nonempty := by
      have hsub := preimage_dictatingVar_nonempty π (hmin.symm ▸ hf₂)
      have heq : dictatingVar (f₁.minor π) (hmin.symm ▸ hf₂) = t₂ := by
        subst hmin; rfl
      rwa [heq] at hsub
    obtain ⟨x, hx⟩ := hpre_ne
    exact ⟨x, mem_finPreimage.mpr ((mem_singleton.mp (mem_finPreimage.mp hx)) ▸ ht₂T')⟩
  have hf₁S : f₁ S = 0 := by
    have := congrArg (fun g : PolLO23 n₂ ↦ g S') hmin
    simpa [PolLO23.minor_apply, S, hf₂S'] using this
  have hf₁T : f₁ T = 1 := by
    have := congrArg (fun g : PolLO23 n₂ ↦ g T') hmin
    simpa [PolLO23.minor_apply, T, hf₂T'] using this
  have hSneq : f₁ S ≠ iverson t₁ S := by rw [hf₁S, iverson_of_mem ht₁S]; decide
  have hTneq : f₁ T ≠ iverson t₁ T := by rw [hf₁T, iverson_of_notMem ht₁T]; decide
  rcases hcase with hn₁6 | hnonuniq
  · rcases dictatingVar_spec f₁ hf₁ with ⟨_, hproj₁⟩ | ⟨h7, _⟩
    · -- On `n₁ ≤ 6`, either `S` or `T` has size `≤ 3`, hence is static in `f₁`
      have hsum : S.card + T.card ≤ n₁ := by
        rw [← Finset.card_union_of_disjoint hST]
        exact (Finset.card_le_univ _).trans (by simp)
      by_cases hS3 : S.card ≤ 3
      · exact hSneq (hproj₁ S (isStatic_of_card_le_three_of_le_six hn₁6 hf₁ hS3))
      · have hT3 : T.card ≤ 3 := by omega
        exact hTneq (hproj₁ T (isStatic_of_card_le_three_of_le_six hn₁6 hf₁ hT3))
    · omega
  · by_cases hn₁6 : n₁ ≤ 6
    · rcases dictatingVar_spec f₁ hf₁ with ⟨_, hproj₁⟩ | ⟨h7, _⟩
      · have hsum : S.card + T.card ≤ n₁ := by
          rw [← Finset.card_union_of_disjoint hST]
          exact (Finset.card_le_univ _).trans (by simp)
        by_cases hS3 : S.card ≤ 3
        · exact hSneq (hproj₁ S (isStatic_of_card_le_three_of_le_six hn₁6 hf₁ hS3))
        · exact hTneq (hproj₁ T (isStatic_of_card_le_three_of_le_six hn₁6 hf₁ (by omega)))
      · omega
    · rcases dictatingVar_spec f₁ hf₁ with ⟨h6, _⟩ | ⟨_, hall₁⟩
      · omega
      · exact no_disjoint_nonempty_disagree_of_nonUnique_pureSaturation hnonuniq hall₁
          hST hSne hTne hSneq hTneq

/-- **Theorem `thm:main`** (`main.tex:184-186, 556-585`): `PCSP(LO_2, LO_3)` is NP-hard, proved
unconditionally under standard Lean axioms. -/
theorem pcsp_lo2_lo3_npHard :
    PromiseProblem.NPHard (encCSP encUnit encNat) (pcspProblem lo23Template) := by
  classical
  refine pcsp_npHard_of_minorChain encUnit lo23Template 3 4
    (fun {n} f ↦ choiceSet (polLO23Equiv n f))
    (fun {n} f ↦ choiceSet_card_le_three (polLO23Equiv n f)) ?_
  intro c
  let fc (i : Fin 4) : PolLO23 (c.ar i) := polLO23Equiv (c.ar i) (c.pol i)
  have hminor : ∀ (i j : Fin 4) (hij : i ≤ j), (fc i).minor (c.compMap hij) = fc j :=
    fun i j hij ↦ by
    simp only [fc, ← polLO23Equiv_minor, c.pol_minor_compMap hij]
  -- Case 1: at least two elements of the chain have small `2`-sets
  by_cases htwo : ∃ (i j : Fin 4), i < j ∧
      (∃ S, IsSmallTwoSet (fc i) S) ∧ (∃ S, IsSmallTwoSet (fc j) S)
  · obtain ⟨i, j, hij, hi, hj⟩ := htwo
    have hI2 : fc i (choiceSet (fc i)) = 2 := choiceSet_twoSet (fc i) hi
    have hJ2 : fc i (finPreimage (c.compMap (le_of_lt hij)) (choiceSet (fc j))) = 2 := by
      rw [← PolLO23.minor_apply, hminor i j (le_of_lt hij)]
      exact choiceSet_twoSet (fc j) hj
    obtain ⟨a, ha⟩ := inter_nonempty_of_twoSets (fc i) hI2 hJ2
    rw [mem_inter, mem_finPreimage] at ha
    exact ⟨i, j, hij, a, ha.1, ha.2⟩
  · -- Case 2: at most one element has a small `2`-set, so some `i < j < k` have none
    push Not at htwo
    have hex3 : ∃ (i j k : Fin 4), i < j ∧ j < k ∧
        NoSmallTwoSets (fc i) ∧ NoSmallTwoSets (fc j) ∧ NoSmallTwoSets (fc k) := by
      have hp : ∀ r : Fin 4, (∃ S, IsSmallTwoSet (fc r) S) ∨ NoSmallTwoSets (fc r) := fun r ↦
        (em _).imp_right (noSmallTwoSets_iff (fc r)).mpr
      rcases hp 0 with h0 | h0
      · exact ⟨1, 2, 3, by decide, by decide,
          (noSmallTwoSets_iff _).mpr fun ⟨S, hS⟩ ↦ htwo 0 1 (by decide) h0 S hS,
          (noSmallTwoSets_iff _).mpr fun ⟨S, hS⟩ ↦ htwo 0 2 (by decide) h0 S hS,
          (noSmallTwoSets_iff _).mpr fun ⟨S, hS⟩ ↦ htwo 0 3 (by decide) h0 S hS⟩
      · rcases hp 1 with h1 | h1
        · exact ⟨0, 2, 3, by decide, by decide, h0,
            (noSmallTwoSets_iff _).mpr fun ⟨S, hS⟩ ↦ htwo 1 2 (by decide) h1 S hS,
            (noSmallTwoSets_iff _).mpr fun ⟨S, hS⟩ ↦ htwo 1 3 (by decide) h1 S hS⟩
        · rcases hp 2 with h2 | h2
          · exact ⟨0, 1, 3, by decide, by decide, h0, h1,
              (noSmallTwoSets_iff _).mpr fun ⟨S, hS⟩ ↦ htwo 2 3 (by decide) h2 S hS⟩
          · exact ⟨0, 1, 2, by decide, by decide, h0, h1, h2⟩
    obtain ⟨i, j, k, hij, hjk, hfi, hfj, hfk⟩ := hex3
    let πij := c.compMap (le_of_lt hij)
    let πjk := c.compMap (le_of_lt hjk)
    by_cases hci : c.ar i ≤ 6 ∨
        ∃ g₁ g₂ : PolLO23 (c.ar i), IsPureSaturation (fc i) g₁ ∧ IsPureSaturation (fc i) g₂ ∧
          g₁ ≠ g₂
    · have hmap := map_dictatingVar_of_small_or_nonUnique (hminor i j (le_of_lt hij)) hfi hfj hci
      exact ⟨i, j, hij, dictatingVar (fc i) hfi, (choiceSet_of_noSmallTwoSets (fc i) hfi).1,
        hmap ▸ (choiceSet_of_noSmallTwoSets (fc j) hfj).1⟩
    · by_cases hcj : c.ar j ≤ 6 ∨
          ∃ g₁ g₂ : PolLO23 (c.ar j), IsPureSaturation (fc j) g₁ ∧ IsPureSaturation (fc j) g₂ ∧
            g₁ ≠ g₂
      · have hmap := map_dictatingVar_of_small_or_nonUnique (hminor j k (le_of_lt hjk)) hfj hfk hcj
        exact ⟨j, k, hjk, dictatingVar (fc j) hfj, (choiceSet_of_noSmallTwoSets (fc j) hfj).1,
          hmap ▸ (choiceSet_of_noSmallTwoSets (fc k) hfk).1⟩
      · push Not at hci hcj
        have hni7 : 7 ≤ c.ar i := by omega
        have hnj7 : 7 ≤ c.ar j := by omega
        obtain ⟨gi, hgi⟩ := exists_pureSaturation hni7 hfi
        obtain ⟨gj, hgj⟩ := exists_pureSaturation hnj7 hfj
        have huniqj : ∀ g₂, IsPureSaturation (fc j) g₂ → g₂ = gj :=
          fun g₂ hg₂ ↦ hcj.2 g₂ gj hg₂ hgj
        have hti : IsRecoloredProjection gi (dictatingVar (fc i) hfi) := by
          rcases dictatingVar_spec (fc i) hfi with ⟨h6, _⟩ | ⟨_, hall⟩
          · omega
          · exact hall gi hgi
        have htj : IsRecoloredProjection gj (dictatingVar (fc j) hfj) := by
          rcases dictatingVar_spec (fc j) hfj with ⟨h6, _⟩ | ⟨_, hall⟩
          · omega
          · exact hall gj hgj
        by_cases hnobig : ∀ Q : Finset (Fin (c.ar j)), IsMinimalTwoSet gj Q → Q.card < c.ar j - 3
        · have heq : (fc i).minor πij = fc j := hminor i j (le_of_lt hij)
          have hmap := map_dictating_eq_of_unique_pureSaturation hnj7 hgi hti πij
            (heq ▸ hgj) (fun g₂ hg₂ ↦ huniqj g₂ (heq ▸ hg₂)) htj hnobig
          refine ⟨i, j, hij, dictatingVar (fc i) hfi,
            (choiceSet_of_noSmallTwoSets (fc i) hfi).1, ?_⟩
          change πij (dictatingVar (fc i) hfi) ∈ choiceSet (fc j)
          rw [hmap]
          exact (choiceSet_of_noSmallTwoSets (fc j) hfj).1
        · push Not at hnobig
          obtain ⟨Q, hQmin, hQbig⟩ := hnobig
          -- `Qᶜ.card ≤ 3` implies `minTwoSetUnion gj = univ`
          have hTgj_univ : minTwoSetUnion gj = Finset.univ := by
            have hQ4 : 4 ≤ Q.card := hgj.2 Q hQmin.1
            have hQc3 : Qᶜ.card ≤ 3 := by
              rw [Finset.card_compl, Fintype.card_fin]; omega
            obtain ⟨q, hqQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
            have hQeq_bool : IsBooleanSet gj (Q.erase q) :=
              hQmin.2 (Q.erase q) (Finset.erase_ssubset hqQ)
            have hR2 : gj (insert q Qᶜ) = 2 := by
              have heq : (Q.erase q)ᶜ = insert q Qᶜ := by
                ext u; simp only [mem_compl, mem_erase, mem_insert, not_and]
                by_cases huq : u = q
                · subst huq; simp
                · simp [huq]
              rw [← heq]
              exact hgj.1.1.2 (Q.erase q) hQeq_bool
            have hRmin : IsMinimalTwoSet gj (insert q Qᶜ) := by
              have hR4 : (insert q Qᶜ).card = 4 := by
                have hle : (insert q Qᶜ).card ≤ 4 := (Finset.card_insert_le _ _).trans (by omega)
                have hge : 4 ≤ (insert q Qᶜ).card := hgj.2 _ hR2
                omega
              refine ⟨hR2, fun Z hZ ↦ hgj.2.isBooleanSet_of_card_le_three ?_⟩
              have := Finset.card_lt_card hZ; omega
            ext u; simp only [mem_univ, iff_true]
            by_cases huQ : u ∈ Q
            · exact mem_minTwoSetUnion_iff.mpr ⟨Q, hQmin, huQ⟩
            · exact mem_minTwoSetUnion_iff.mpr
                ⟨insert q Qᶜ, hRmin, mem_insert_of_mem (mem_compl.mpr huQ)⟩
          let Y := finPreimage πjk (choiceSet (fc k))
          have hYne : Y.Nonempty := by
            have hpre := preimage_dictatingVar_nonempty πjk
              ((hminor j k (le_of_lt hjk)).symm ▸ hfk)
            have hdict_eq : ∀ {g₁ g₂ : PolLO23 (c.ar k)} (_ : g₁ = g₂)
                (h1 : NoSmallTwoSets g₁) (h2 : NoSmallTwoSets g₂),
                dictatingVar g₁ h1 = dictatingVar g₂ h2 := by
              rintro _ _ rfl _ _; rfl
            have heq := hdict_eq (hminor j k (le_of_lt hjk))
              ((hminor j k (le_of_lt hjk)).symm ▸ hfk) hfk
            rw [heq] at hpre
            obtain ⟨a, ha⟩ := hpre
            exact ⟨a, mem_finPreimage.mpr
              ((mem_singleton.mp (mem_finPreimage.mp ha)) ▸
                (choiceSet_of_noSmallTwoSets (fc k) hfk).1)⟩
          have hY1 : fc j Y = 1 := by
            rw [← PolLO23.minor_apply (fc j) πjk, hminor j k (le_of_lt hjk)]
            exact (choiceSet_of_noSmallTwoSets (fc k) hfk).2
          have hYT : (Y ∩ minTwoSetUnion gj).Nonempty := by
            rw [hTgj_univ, Finset.inter_univ]; exact hYne
          obtain ⟨a, ha⟩ := inter_nonempty_of_unique_pureSaturation hnj7 hfj hgj huniqj htj
            (choiceSet_of_noSmallTwoSets (fc j) hfj).1 (choiceSet_of_noSmallTwoSets (fc j) hfj).2
            hY1 hYT
          rw [mem_inter, mem_finPreimage] at ha
          exact ⟨j, k, hjk, a, ha.1, ha.2⟩

/-! ### Example `exmp:1` (`main.tex:619-634`) -/

/-- The 7-element subset `{2, ..., 8} ⊆ Fin 9` (0-indexed version of `{3, ..., 9}`). -/
private def exmp9Tail : Finset (Fin 9) :=
  Finset.univ.filter fun i : Fin 9 ↦ 2 ≤ i.1

private def exmp9gFn (S : Finset (Fin 9)) : Fin 3 :=
  let c := (S ∩ exmp9Tail).card
  if 4 ≤ c then 2 else if 1 ≤ c ∧ (0 : Fin 9) ∈ S then 1 else 0

private def exmp9fFn (S : Finset (Fin 9)) : Fin 3 :=
  if S = exmp9Tail ∨ S = Finset.univ then 1 else exmp9gFn S

private theorem exmp9Tail_card : exmp9Tail.card = 7 := by decide

private theorem exmp9_part_tail_sum {X Y Z : Finset (Fin 9)} (hP : IsPartition3 X Y Z) :
    (X ∩ exmp9Tail).card + (Y ∩ exmp9Tail).card + (Z ∩ exmp9Tail).card = 7 := by
  have h1 : Disjoint (X ∩ exmp9Tail) (Y ∩ exmp9Tail) :=
    hP.1.mono inter_subset_left inter_subset_left
  have h2 : Disjoint ((X ∩ exmp9Tail) ∪ (Y ∩ exmp9Tail)) (Z ∩ exmp9Tail) :=
    Finset.disjoint_union_left.mpr
      ⟨hP.2.1.mono inter_subset_left inter_subset_left,
       hP.2.2.1.mono inter_subset_left inter_subset_left⟩
  rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2]
  have hun : (X ∩ exmp9Tail) ∪ (Y ∩ exmp9Tail) ∪ (Z ∩ exmp9Tail) = exmp9Tail := by
    rw [← Finset.union_inter_distrib_right, ← Finset.union_inter_distrib_right,
      hP.2.2.2, Finset.univ_inter]
  rw [hun, exmp9Tail_card]

private theorem exmp9g_part {X Y Z : Finset (Fin 9)} (hP : IsPartition3 X Y Z) :
    ![exmp9gFn X, exmp9gFn Y, exmp9gFn Z] ∈ loRel 3 := by
  have hsum := exmp9_part_tail_sum hP
  set a := (X ∩ exmp9Tail).card
  set b := (Y ∩ exmp9Tail).card
  set c := (Z ∩ exmp9Tail).card
  rw [mem_loRel_three_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  by_cases ha : 4 ≤ a
  · left
    have hb : ¬ 4 ≤ b := by omega
    have hc : ¬ 4 ≤ c := by omega
    refine ⟨by simp [exmp9gFn, a, ha], ?_, ?_⟩
    · simp only [exmp9gFn, b, hb, ↓reduceIte]; split_ifs <;> decide
    · simp only [exmp9gFn, c, hc, ↓reduceIte]; split_ifs <;> decide
  · by_cases hb : 4 ≤ b
    · right; left
      have hc : ¬ 4 ≤ c := by omega
      refine ⟨by simp [exmp9gFn, b, hb], ?_, ?_⟩
      · simp only [exmp9gFn, a, ha, ↓reduceIte]; split_ifs <;> decide
      · simp only [exmp9gFn, c, hc, ↓reduceIte]; split_ifs <;> decide
    · by_cases hc : 4 ≤ c
      · right; right; left
        refine ⟨by simp [exmp9gFn, c, hc], ?_, ?_⟩
        · simp only [exmp9gFn, a, ha, ↓reduceIte]; split_ifs <;> decide
        · simp only [exmp9gFn, b, hb, ↓reduceIte]; split_ifs <;> decide
      · have ha1 : 1 ≤ a := by omega
        have hb1 : 1 ≤ b := by omega
        have hc1 : 1 ≤ c := by omega
        have h0 : (0 : Fin 9) ∈ X ∨ (0 : Fin 9) ∈ Y ∨ (0 : Fin 9) ∈ Z := by
          have : (0 : Fin 9) ∈ X ∪ Y ∪ Z := by rw [hP.2.2.2]; exact mem_univ 0
          simp only [mem_union] at this; tauto
        rcases h0 with h0X | h0Y | h0Z
        · have h0Y : (0 : Fin 9) ∉ Y := Finset.disjoint_left.mp hP.1 h0X
          have h0Z : (0 : Fin 9) ∉ Z := Finset.disjoint_left.mp hP.2.1 h0X
          right; right; right; left
          simp [exmp9gFn, a, b, c, ha, hb, hc, ha1, h0X, h0Y, h0Z]
        · have h0X : (0 : Fin 9) ∉ X := Finset.disjoint_right.mp hP.1 h0Y
          have h0Z : (0 : Fin 9) ∉ Z := Finset.disjoint_left.mp hP.2.2.1 h0Y
          right; right; right; right; left
          simp [exmp9gFn, a, b, c, ha, hb, hc, hb1, h0X, h0Y, h0Z]
        · have h0X : (0 : Fin 9) ∉ X := Finset.disjoint_right.mp hP.2.1 h0Z
          have h0Y : (0 : Fin 9) ∉ Y := Finset.disjoint_right.mp hP.2.2.1 h0Z
          right; right; right; right; right
          simp [exmp9gFn, a, b, c, ha, hb, hc, hc1, h0X, h0Y, h0Z]

/-- The 9-ary saturated polymorphism `g` from Example `exmp:1` (`main.tex:620-628`). -/
def exmp9g : PolLO23 9 := ⟨exmp9gFn, fun _ _ _ hP ↦ exmp9g_part hP⟩

private theorem exmp9f_part {X Y Z : Finset (Fin 9)} (hP : IsPartition3 X Y Z) :
    ![exmp9fFn X, exmp9fFn Y, exmp9fFn Z] ∈ loRel 3 := by
  have hbase : ∀ U V W : Finset (Fin 9), IsPartition3 U V W →
      (U = exmp9Tail ∨ U = Finset.univ) → ![exmp9fFn U, exmp9fFn V, exmp9fFn W] ∈ loRel 3 := by
    intro U V W hPUV hU
    have hV0 : (V ∩ exmp9Tail).card = 0 := by
      have hdisj : Disjoint V exmp9Tail := by
        rcases hU with rfl | rfl
        · exact hPUV.1.symm
        · exact hPUV.1.symm.mono_right (subset_univ _)
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
    have hW0 : (W ∩ exmp9Tail).card = 0 := by
      have hdisj : Disjoint W exmp9Tail := by
        rcases hU with rfl | rfl
        · exact hPUV.2.1.symm
        · exact hPUV.2.1.symm.mono_right (subset_univ _)
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
    have hVne : ¬ (V = exmp9Tail ∨ V = Finset.univ) := by
      rintro (rfl | rfl) <;> simp [exmp9Tail_card] at hV0
    have hWne : ¬ (W = exmp9Tail ∨ W = Finset.univ) := by
      rintro (rfl | rfl) <;> simp [exmp9Tail_card] at hW0
    rw [mem_loRel_three_iff]
    right; right; right; left
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    refine ⟨by simp [exmp9fFn, hU], ?_, ?_⟩
    · simp [exmp9fFn, exmp9gFn, hVne, hV0]
    · simp [exmp9fFn, exmp9gFn, hWne, hW0]
  by_cases hX : X = exmp9Tail ∨ X = Finset.univ
  · exact hbase X Y Z hP hX
  · by_cases hY : Y = exmp9Tail ∨ Y = Finset.univ
    · have hP' : IsPartition3 Y Z X :=
        ⟨hP.2.2.1, hP.1.symm, hP.2.1.symm,
          by rw [← hP.2.2.2]; ext u; simp only [mem_union]; tauto⟩
      have hperm := loRel_perm (hbase Y Z X hP' hY) (Equiv.swap 0 2 |>.trans (Equiv.swap 0 1))
      have heq : (![exmp9fFn Y, exmp9fFn Z, exmp9fFn X] ∘
          (Equiv.swap 0 2 |>.trans (Equiv.swap 0 1))) = ![exmp9fFn X, exmp9fFn Y, exmp9fFn Z] := by
        funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
      rwa [heq] at hperm
    · by_cases hZ : Z = exmp9Tail ∨ Z = Finset.univ
      · have hP' : IsPartition3 Z X Y :=
          ⟨hP.2.1.symm, hP.2.2.1.symm, hP.1,
            by rw [← hP.2.2.2]; ext u; simp only [mem_union]; tauto⟩
        have hperm := loRel_perm (hbase Z X Y hP' hZ) (Equiv.swap 0 1 |>.trans (Equiv.swap 0 2))
        have heq : (![exmp9fFn Z, exmp9fFn X, exmp9fFn Y] ∘
            (Equiv.swap 0 1 |>.trans (Equiv.swap 0 2))) =
              ![exmp9fFn X, exmp9fFn Y, exmp9fFn Z] := by
          funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
        rwa [heq] at hperm
      · have h1 : exmp9fFn X = exmp9gFn X := by simp [exmp9fFn, hX]
        have h2 : exmp9fFn Y = exmp9gFn Y := by simp [exmp9fFn, hY]
        have h3 : exmp9fFn Z = exmp9gFn Z := by simp [exmp9fFn, hZ]
        rw [h1, h2, h3]
        exact exmp9g_part hP

/-- The 9-ary polymorphism `f` from Example `exmp:1` (`main.tex:629-634`). -/
def exmp9f : PolLO23 9 := ⟨exmp9fFn, fun _ _ _ hP ↦ exmp9f_part hP⟩

/-- **Example `exmp:1`** (`main.tex:619-634`): `exmp9g` is the unique pure saturation of `exmp9f`,
coordinate `0` (1-indexed `1`) is dictating for `exmp9g`, the minor `exmp9f.minor π` along
`π(0)=π(1)=0, π(2..8)=1` equals the projection on coordinate `1` (so `π(0) ≠ 1`), and `π` factors
as `π₂ ∘ π₁` through an intermediate minor `exmp9f.minor π₁` possessing a small `2`-set. -/
theorem example_nine_ary_non_singleton_I :
    NoSmallTwoSets exmp9f ∧
    IsPureSaturation exmp9f exmp9g ∧
    (∀ g' : PolLO23 9, IsPureSaturation exmp9f g' → g' = exmp9g) ∧
    IsRecoloredProjection exmp9g 0 ∧
    (let π : Fin 9 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
     exmp9f.minor π = PolLO23.proj 1 ∧ π 0 ≠ 1 ∧
     ∃ (m : ℕ) (π₁ : Fin 9 → Fin m) (π₂ : Fin m → Fin 2),
       π₂ ∘ π₁ = π ∧ ∃ S : Finset (Fin m), IsSmallTwoSet (exmp9f.minor π₁) S) := by
  have hg_two : ∀ S : Finset (Fin 9), exmp9g S = 2 ↔ 4 ≤ (S ∩ exmp9Tail).card := by
    intro S; change exmp9gFn S = 2 ↔ _; unfold exmp9gFn; dsimp only
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
  have hg_pure : NoSmallTwoSets exmp9g := fun S hS ↦ by
    have h4 := (hg_two S).mp hS
    exact h4.trans (Finset.card_le_card inter_subset_left)
  have hf_pure : NoSmallTwoSets exmp9f := fun S hS ↦ by
    change exmp9fFn S = 2 at hS; unfold exmp9fFn at hS
    split_ifs at hS with h
    · exact absurd hS (by decide)
    · exact hg_pure S hS
  have hg_sat : IsSaturated exmp9g := by
    refine ⟨fun X Y hX hXY ↦ ?_, fun X hX ↦ ?_⟩
    · exact (hg_two Y).mpr (((hg_two X).mp hX).trans
        (Finset.card_le_card (Finset.inter_subset_inter_right hXY)))
    · have hlt : (X ∩ exmp9Tail).card ≤ 3 := by
        have := mt (hg_two X).mpr hX; omega
      have hsum : (X ∩ exmp9Tail).card + (Xᶜ ∩ exmp9Tail).card = 7 := by
        rw [← Finset.card_union_of_disjoint
          (disjoint_compl_right.mono inter_subset_left inter_subset_left),
          ← Finset.union_inter_distrib_right, union_compl, Finset.univ_inter, exmp9Tail_card]
      exact (hg_two Xᶜ).mpr (by omega)
  have hsat_fg : IsPureSaturation exmp9f exmp9g := by
    refine ⟨isSaturation_iff.mpr ⟨hg_sat, fun X hX ↦ ?_, fun X hX ↦ ?_⟩, hg_pure⟩
    · change exmp9fFn X = 2 at hX; unfold exmp9fFn at hX
      split_ifs at hX with h
      · exact absurd hX (by decide)
      · exact hX
    · have hlt : (X ∩ exmp9Tail).card ≤ 3 := by
        have := mt (hg_two X).mpr hX; omega
      have hne : ¬ (X = exmp9Tail ∨ X = Finset.univ) := by
        rintro (rfl | rfl)
        · rw [Finset.inter_self, exmp9Tail_card] at hlt; omega
        · rw [Finset.univ_inter, exmp9Tail_card] at hlt; omega
      change exmp9gFn X = exmp9fFn X; simp [exmp9fFn, hne]
  have huniq : ∀ g' : PolLO23 9, IsPureSaturation exmp9f g' → g' = exmp9g := by
    intro g' hg'
    apply PolLO23.ext; funext S
    by_cases h4 : 4 ≤ (S ∩ exmp9Tail).card
    · have hgS2 : exmp9g S = 2 := (hg_two S).mpr h4
      have hg'S2 : g' S = 2 := by
        by_cases hS : S = exmp9Tail ∨ S = Finset.univ
        · exact twoSet_of_sub_three_le_card hg'.1.1 hg'.2 (by
            rcases hS with rfl | rfl
            · rw [exmp9Tail_card]; decide
            · simp)
        · have hfS2 : exmp9f S = 2 := by
            change exmp9fFn S = 2; simp only [exmp9fFn, hS, ↓reduceIte]; exact hgS2
          exact (isSaturation_iff.mp hg'.1).2.1 S hfS2
      exact hg'S2.trans hgS2.symm
    · have hSc4 : 4 ≤ (Sᶜ ∩ exmp9Tail).card := by
        have hsum : (S ∩ exmp9Tail).card + (Sᶜ ∩ exmp9Tail).card = 7 := by
          rw [← Finset.card_union_of_disjoint
            (disjoint_compl_right.mono inter_subset_left inter_subset_left),
            ← Finset.union_inter_distrib_right, union_compl, Finset.univ_inter, exmp9Tail_card]
        omega
      have hg'Sc2 : g' Sᶜ = 2 := by
        by_cases hSc : Sᶜ = exmp9Tail ∨ Sᶜ = Finset.univ
        · exact twoSet_of_sub_three_le_card hg'.1.1 hg'.2 (by
            rcases hSc with h | h <;> rw [h]
            · rw [exmp9Tail_card]; decide
            · simp)
        · have hfSc2 : exmp9f Sᶜ = 2 := by
            change exmp9fFn Sᶜ = 2; simp only [exmp9fFn, hSc, ↓reduceIte]
            exact (hg_two Sᶜ).mpr hSc4
          exact (isSaturation_iff.mp hg'.1).2.1 Sᶜ hfSc2
      have hg'Sbool : IsBooleanSet g' S :=
        isBooleanSet_of_disjoint_twoSet hg'Sc2 disjoint_compl_right
      have hgSbool : IsBooleanSet exmp9g S := fun h ↦ h4 ((hg_two S).mp h)
      exact ((isSaturation_iff.mp hg'.1).2.2 S hg'Sbool).trans
        ((isSaturation_iff.mp hsat_fg.1).2.2 S hgSbool).symm
  have hproj0 : IsRecoloredProjection exmp9g 0 := by
    intro S hSstat
    have hlt : ¬ 4 ≤ (S ∩ exmp9Tail).card := fun h ↦ hSstat.1 ((hg_two S).mpr h)
    have hpos : 1 ≤ (S ∩ exmp9Tail).card := by
      by_contra h0
      have hcard0 : (S ∩ exmp9Tail).card = 0 := by omega
      obtain ⟨U, V, hBP⟩ := (isStatic_iff_exists_booleanPartition hSstat.1).mp hSstat
      have hsum := exmp9_part_tail_sum hBP.1
      have hU3 : (U ∩ exmp9Tail).card ≤ 3 := by
        have := mt (hg_two U).mpr hBP.2.2.1; omega
      have hV3 : (V ∩ exmp9Tail).card ≤ 3 := by
        have := mt (hg_two V).mpr hBP.2.2.2; omega
      omega
    change exmp9gFn S = iverson 0 S
    rw [iverson_eq_ite]
    simp [exmp9gFn, hlt, hpos]
  refine ⟨hf_pure, hsat_fg, huniq, hproj0, ?_⟩
  let π : Fin 9 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  have hminor_eq : exmp9f.minor π = PolLO23.proj 1 := by
    apply PolLO23.ext; funext S
    change (exmp9f.minor π) S = PolLO23.proj 1 S
    rw [PolLO23.minor_apply, PolLO23.proj_apply]
    change exmp9fFn (finPreimage π S) = if (1 : Fin 2) ∈ S then 1 else 0
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hpre : finPreimage π S = Finset.univ := by
        ext i; simp only [mem_finPreimage, mem_univ, iff_true, π]
        split_ifs <;> assumption
      simp [exmp9fFn, hpre, h1]
    · have hpre_inter : (finPreimage π S ∩ exmp9Tail).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [mem_inter, mem_finPreimage] at hi
        have hi2 : 2 ≤ i.1 := (mem_filter.mp hi.2).2
        have : π i = 1 := by simp [π]; omega
        exact h1 (this ▸ hi.1)
      have hne : ¬ (finPreimage π S = exmp9Tail ∨ finPreimage π S = Finset.univ) := by
        rintro (h | h) <;> rw [h] at hpre_inter <;> simp [exmp9Tail_card] at hpre_inter
      simp [exmp9fFn, exmp9gFn, hne, hpre_inter, h1]
    · have hpre : finPreimage π S = exmp9Tail := by
        ext i; simp only [mem_finPreimage, exmp9Tail, mem_filter, mem_univ, true_and, π]
        split_ifs with h
        · exact ⟨fun h' ↦ absurd h' h0, fun h' ↦ by omega⟩
        · exact ⟨fun _ ↦ by omega, fun _ ↦ h1⟩
      simp [exmp9fFn, hpre, h1]
    · have hpre : finPreimage π S = ∅ := by
        ext i; simp only [mem_finPreimage, notMem_empty, iff_false, π]
        split_ifs <;> assumption
      have hne : ¬ (∅ = exmp9Tail ∨ (∅ : Finset (Fin 9)) = Finset.univ) := by decide
      simp [exmp9fFn, exmp9gFn, hpre, hne, h1]
  refine ⟨hminor_eq, by decide, 4,
    fun i ↦ if i.1 < 2 then 0 else if i.1 < 4 then 1 else if i.1 < 6 then 2 else 3,
    fun j ↦ if j = 0 then 0 else 1, ?_, {1, 2}, ?_⟩
  · funext i; fin_cases i <;> decide
  · refine ⟨?_, by decide⟩
    rw [PolLO23.minor_apply]
    change exmp9fFn (finPreimage
      (fun i : Fin 9 ↦ if i.1 < 2 then (0 : Fin 4) else if i.1 < 4 then 1
        else if i.1 < 6 then 2 else 3) {1, 2}) = 2
    decide

/-! ### Corollary: NP-Hardness of `PCSP(LO_3, LO_4)` (`main.tex:639-647`) -/

/-- Local gadget replacing one ternary constraint `(x, y, z)` by four constraints over variables
`2*x, 2*x+1, ...` (`main.tex:645`). -/
def reduceLO23Constraint (c : Constraint Unit ℕ) : List (Constraint Unit ℕ) :=
  let x := c.scope.getD 0 0
  let y := c.scope.getD 1 0
  let z := c.scope.getD 2 0
  [⟨(), [x + x, y + y, z + z]⟩,
   ⟨(), [x + x, x + x, x + x + 1]⟩,
   ⟨(), [y + y, y + y, y + y + 1]⟩,
   ⟨(), [z + z, z + z, z + z + 1]⟩]

/-- Gadget reduction from `PCSP(LO_2, LO_3)` to `PCSP(LO_3, LO_4)` (`main.tex:645`). -/
def reduceLO23ToLO34 (F : CSP Unit ℕ) : CSP Unit ℕ :=
  F.flatMap reduceLO23Constraint

private theorem isPolyTime_reduceLO23ToLO34 :
    ComputableInPolyTime reduceLO23ToLO34
      (encCSP encUnit encNat) (encCSP encUnit encNat) := by
  let encC := encConstraint encUnit encNat
  have hscope : ComputableInPolyTime (fun c : Constraint Unit ℕ ↦ c.scope)
      encC (encList encNat) :=
    encConstraint_scope_polyTime (ComputableInPolyTime.id' (encIn := encC))
  have hc0u : ComputableInPolyTime (fun _ : Constraint Unit ℕ ↦ (0 : ℕ)) encC encUnary :=
    ComputableInPolyTime.const 0
  have hc1u : ComputableInPolyTime (fun _ : Constraint Unit ℕ ↦ (1 : ℕ)) encC encUnary :=
    ComputableInPolyTime.const 1
  have hc2u : ComputableInPolyTime (fun _ : Constraint Unit ℕ ↦ (2 : ℕ)) encC encUnary :=
    ComputableInPolyTime.const 2
  have hx : ComputableInPolyTime (fun c : Constraint Unit ℕ ↦ c.scope.getD 0 0) encC encNat :=
    ComputableInPolyTime.listGetDWithInput hscope hc0u 0
  have hy : ComputableInPolyTime (fun c : Constraint Unit ℕ ↦ c.scope.getD 1 0) encC encNat :=
    ComputableInPolyTime.listGetDWithInput hscope hc1u 0
  have hz : ComputableInPolyTime (fun c : Constraint Unit ℕ ↦ c.scope.getD 2 0) encC encNat :=
    ComputableInPolyTime.listGetDWithInput hscope hc2u 0
  have h2x : ComputableInPolyTime (fun c : Constraint Unit ℕ ↦
      c.scope.getD 0 0 + c.scope.getD 0 0) encC encNat := hx.binary_add' hx
  have h2y : ComputableInPolyTime (fun c : Constraint Unit ℕ ↦
      c.scope.getD 1 0 + c.scope.getD 1 0) encC encNat := hy.binary_add' hy
  have h2z : ComputableInPolyTime (fun c : Constraint Unit ℕ ↦
      c.scope.getD 2 0 + c.scope.getD 2 0) encC encNat := hz.binary_add' hz
  have h1n : ComputableInPolyTime (fun _ : Constraint Unit ℕ ↦ (1 : ℕ)) encC encNat :=
    ComputableInPolyTime.const 1
  have h2x1 : ComputableInPolyTime (fun c : Constraint Unit ℕ ↦
      c.scope.getD 0 0 + c.scope.getD 0 0 + 1) encC encNat := h2x.binary_add' h1n
  have h2y1 : ComputableInPolyTime (fun c : Constraint Unit ℕ ↦
      c.scope.getD 1 0 + c.scope.getD 1 0 + 1) encC encNat := h2y.binary_add' h1n
  have h2z1 : ComputableInPolyTime (fun c : Constraint Unit ℕ ↦
      c.scope.getD 2 0 + c.scope.getD 2 0 + 1) encC encNat := h2z.binary_add' h1n
  have hnilN : ComputableInPolyTime (fun _ : Constraint Unit ℕ ↦ ([] : List ℕ))
      encC (encList encNat) :=
    ComputableInPolyTime.const []
  have hunit : ComputableInPolyTime (fun _ : Constraint Unit ℕ ↦ ()) encC encUnit :=
    ComputableInPolyTime.const ()
  have mk3 : ∀ {a b d : Constraint Unit ℕ → ℕ},
      ComputableInPolyTime a encC encNat → ComputableInPolyTime b encC encNat →
      ComputableInPolyTime d encC encNat →
      ComputableInPolyTime (fun c ↦ (⟨(), [a c, b c, d c]⟩ : Constraint Unit ℕ)) encC encC := by
    intro a b d ha hb hd
    have hl1 : ComputableInPolyTime (fun c ↦ [d c]) encC (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp (hd.prod hnilN)
    have hl2 : ComputableInPolyTime (fun c ↦ [b c, d c]) encC (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp (hb.prod hl1)
    have hl3 : ComputableInPolyTime (fun c ↦ [a c, b c, d c]) encC (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp (ha.prod hl2)
    exact encConstraint_mk_polyTime hunit hl3
  have hc0 := mk3 h2x h2y h2z
  have hc1 := mk3 h2x h2x h2x1
  have hc2 := mk3 h2y h2y h2y1
  have hc3 := mk3 h2z h2z h2z1
  have hrc : ComputableInPolyTime reduceLO23Constraint encC (encList encC) := by
    let step : Constraint Unit ℕ → Fin 4 → Constraint Unit ℕ := fun c i ↦
      match i with
      | 0 => ⟨(), [c.scope.getD 0 0 + c.scope.getD 0 0, c.scope.getD 1 0 + c.scope.getD 1 0,
          c.scope.getD 2 0 + c.scope.getD 2 0]⟩
      | 1 => ⟨(), [c.scope.getD 0 0 + c.scope.getD 0 0, c.scope.getD 0 0 + c.scope.getD 0 0,
          c.scope.getD 0 0 + c.scope.getD 0 0 + 1]⟩
      | 2 => ⟨(), [c.scope.getD 1 0 + c.scope.getD 1 0, c.scope.getD 1 0 + c.scope.getD 1 0,
          c.scope.getD 1 0 + c.scope.getD 1 0 + 1]⟩
      | 3 => ⟨(), [c.scope.getD 2 0 + c.scope.getD 2 0, c.scope.getD 2 0 + c.scope.getD 2 0,
          c.scope.getD 2 0 + c.scope.getD 2 0 + 1]⟩
    have hmap : ComputableInPolyTime (fun c ↦ ([0, 1, 2, 3] : List (Fin 4)).map (step c))
        encC (encList encC) := by
      refine ComputableInPolyTime.mapConst ([0, 1, 2, 3] : List (Fin 4)) fun i _ ↦ ?_
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
      · exact hc3
    exact hmap.of_enc_eq fun c ↦ rfl
  have hflat : ComputableInPolyTime
      (fun F : List (Constraint Unit ℕ) ↦ F.flatMap reduceLO23Constraint)
      (encList encC) (encList encC) :=
    ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.id' (encIn := encList encC))
      (hrc.comp (ComputableInPolyTime.snd (encList encC) encC))
  exact hflat

/-- **Corollary** (`main.tex:641-647`, Theorem 1 in [fnotw2024]): `PCSP(LO_3, LO_4)` is NP-hard,
proved unconditionally under standard Lean axioms. -/
theorem pcsp_lo3_lo4_npHard :
    PromiseProblem.NPHard (encCSP encUnit encNat)
      (pcspProblem (loTemplate (by decide : 3 ≤ 4))) := by
  have hred : PromiseProblem.PolyTimeReducible (encCSP encUnit encNat) (encCSP encUnit encNat)
      (pcspProblem lo23Template) (pcspProblem (loTemplate (by decide : 3 ≤ 4))) := by
    have hwf_red : ∀ F : CSP Unit ℕ, CSP.WellFormed ternaryArity (reduceLO23ToLO34 F) :=
        fun F c hc ↦ by
      obtain ⟨c₀, _, hc'⟩ := List.mem_flatMap.mp hc
      simp only [reduceLO23Constraint, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl <;> rfl
    refine ⟨reduceLO23ToLO34, isPolyTime_reduceLO23ToLO34, fun F ⟨hwf, hhom⟩ ↦ ?_,
      fun F ⟨hwf, hno⟩ ↦ ?_⟩
    · refine ⟨hwf_red F, ?_⟩
      obtain ⟨h, hh⟩ := (hasHom_cspToRelStruct_iff hwf).mp hhom
      apply (hasHom_cspToRelStruct_iff (hwf_red F)).mpr
      let h' : ℕ → Fin 3 := fun u ↦
        if u % 2 = 0 then ⟨(h (u / 2)).1, by omega⟩
        else ⟨(h (u / 2)).1 + 1, by omega⟩
      have h'even : ∀ a : ℕ, h' (a + a) = ⟨(h a).1, by omega⟩ := fun a ↦ by
        have hm : (a + a) % 2 = 0 := by omega
        have hd : (a + a) / 2 = a := by omega
        simp [h', hm, hd]
      have h'odd : ∀ a : ℕ, h' (a + a + 1) = ⟨(h a).1 + 1, by omega⟩ := fun a ↦ by
        have hm : (a + a + 1) % 2 ≠ 0 := by omega
        have hd : (a + a + 1) / 2 = a := by omega
        simp [h', hm, hd]
      have hpair_lo : ∀ a : ℕ,
          (fun i : Fin 3 ↦ h' ([a + a, a + a, a + a + 1][i.1]'(by simp))) ∈ loRel 3 := by
        intro a
        refine ⟨2, fun j hj ↦ ?_⟩
        fin_cases j
        · simp [h'even, h'odd, Fin.lt_def]
        · simp [h'even, h'odd, Fin.lt_def]
        · exact absurd rfl hj
      refine ⟨h', fun c hc ↦ ?_⟩
      obtain ⟨c₀, hc₀F, hc'⟩ := List.mem_flatMap.mp hc
      have hlen : c₀.scope.length = 3 := hwf c₀ hc₀F
      simp only [reduceLO23Constraint, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl
      · obtain ⟨imax, himax⟩ := hh c₀ hc₀F
        refine ⟨imax, fun j hj ↦ ?_⟩
        have hlt := himax j hj
        have hget : ∀ k : Fin 3,
            h' ([c₀.scope.getD 0 0 + c₀.scope.getD 0 0,
                 c₀.scope.getD 1 0 + c₀.scope.getD 1 0,
                 c₀.scope.getD 2 0 + c₀.scope.getD 2 0][k.1]'(by simp)) =
            ⟨(h (c₀.scope[k.1]'(by omega))).1, by omega⟩ := fun k ↦ by
          fin_cases k
          · simp only [List.getElem_cons_zero, h'even,
              List.getD_eq_getElem _ _ (by omega : 0 < c₀.scope.length)]
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero,
              h'even, List.getD_eq_getElem _ _ (by omega : 1 < c₀.scope.length)]
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero, h'even,
              List.getD_eq_getElem _ _ (by omega : 2 < c₀.scope.length)]
        dsimp only
        rw [hget j, hget imax]
        exact hlt
      · exact hpair_lo _
      · exact hpair_lo _
      · exact hpair_lo _
    · refine ⟨hwf_red F, fun hhom4 ↦ hno ?_⟩
      obtain ⟨h4, hh4⟩ := (hasHom_cspToRelStruct_iff (hwf_red F)).mp hhom4
      apply (hasHom_cspToRelStruct_iff hwf).mpr
      let h3 : ℕ → Fin 3 := fun u ↦
        if hlt : (h4 (u + u)).1 < 3 then ⟨(h4 (u + u)).1, hlt⟩ else 0
      have hlt3_of_gadget : ∀ a : ℕ,
          (⟨(), [a + a, a + a, a + a + 1]⟩ : Constraint Unit ℕ) ∈ reduceLO23ToLO34 F →
          (h4 (a + a)).1 < 3 := by
        intro a hmem
        obtain ⟨imax, himax⟩ := hh4 _ hmem
        fin_cases imax
        · exact absurd (himax 1 (by decide)) (lt_irrefl _)
        · exact absurd (himax 0 (by decide)) (lt_irrefl _)
        · have hlt : (h4 (a + a)).1 < (h4 (a + a + 1)).1 := himax 0 (by decide)
          have h4lt := (h4 (a + a + 1)).2
          omega
      refine ⟨h3, fun c₀ hc₀F ↦ ?_⟩
      have hlen : c₀.scope.length = 3 := hwf c₀ hc₀F
      have hmain_mem : (⟨(), [c₀.scope.getD 0 0 + c₀.scope.getD 0 0,
          c₀.scope.getD 1 0 + c₀.scope.getD 1 0,
          c₀.scope.getD 2 0 + c₀.scope.getD 2 0]⟩ : Constraint Unit ℕ) ∈ reduceLO23ToLO34 F :=
        List.mem_flatMap.mpr ⟨c₀, hc₀F, by simp [reduceLO23Constraint]⟩
      have hx3 : (h4 (c₀.scope[0]'(by omega) + c₀.scope[0]'(by omega))).1 < 3 := by
        rw [← List.getD_eq_getElem _ 0 (by omega : 0 < c₀.scope.length)]
        exact hlt3_of_gadget _ (List.mem_flatMap.mpr ⟨c₀, hc₀F, by simp [reduceLO23Constraint]⟩)
      have hy3 : (h4 (c₀.scope[1]'(by omega) + c₀.scope[1]'(by omega))).1 < 3 := by
        rw [← List.getD_eq_getElem _ 0 (by omega : 1 < c₀.scope.length)]
        exact hlt3_of_gadget _ (List.mem_flatMap.mpr ⟨c₀, hc₀F, by simp [reduceLO23Constraint]⟩)
      have hz3 : (h4 (c₀.scope[2]'(by omega) + c₀.scope[2]'(by omega))).1 < 3 := by
        rw [← List.getD_eq_getElem _ 0 (by omega : 2 < c₀.scope.length)]
        exact hlt3_of_gadget _ (List.mem_flatMap.mpr ⟨c₀, hc₀F, by simp [reduceLO23Constraint]⟩)
      obtain ⟨imax, himax⟩ := hh4 _ hmain_mem
      refine ⟨imax, fun j hj ↦ ?_⟩
      have hlt := himax j hj
      have hval : ∀ k : Fin 3, (h3 (c₀.scope[k.1]'(by omega))).1 =
          (h4 ([c₀.scope.getD 0 0 + c₀.scope.getD 0 0,
                c₀.scope.getD 1 0 + c₀.scope.getD 1 0,
                c₀.scope.getD 2 0 + c₀.scope.getD 2 0][k.1]'(by simp))).1 := fun k ↦ by
        fin_cases k
        · simp only [List.getElem_cons_zero, h3, hx3, ↓reduceDIte,
            List.getD_eq_getElem _ _ (by omega : 0 < c₀.scope.length)]
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero,
            h3, hy3, ↓reduceDIte, List.getD_eq_getElem _ _ (by omega : 1 < c₀.scope.length)]
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero,
            h3, hz3, ↓reduceDIte, List.getD_eq_getElem _ _ (by omega : 2 < c₀.scope.length)]
      change (h3 (c₀.scope[j.1]'(by omega))).1 < (h3 (c₀.scope[imax.1]'(by omega))).1
      rw [hval j, hval imax]
      exact hlt
  exact pcsp_lo2_lo3_npHard.trans hred

/-! ### Non-Degenerate Non-Vacuity Witnesses -/

/-- Non-degenerate yes-instance of `pcspProblem lo23Template`: a single 3-hyperedge `[0, 1, 2]`
with three distinct vertices admits a homomorphism to `LO_2`. -/
theorem pcsp_lo23_yes_witness :
    ([⟨(), [0, 1, 2]⟩] : CSP Unit ℕ) ∈ (pcspProblem lo23Template).yes := by
  have hwf : CSP.WellFormed ternaryArity ([⟨(), [0, 1, 2]⟩] : CSP Unit ℕ) := by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc; rfl
  refine ⟨hwf, ?_⟩
  apply (hasHom_cspToRelStruct_iff hwf).mpr
  refine ⟨fun u ↦ if u = 0 then 1 else 0, fun c hc ↦ ?_⟩
  simp only [List.mem_singleton] at hc; subst hc
  refine ⟨0, fun j hj ↦ ?_⟩
  fin_cases j
  · exact absurd rfl hj
  · change (0 : Fin 2) < 1; decide
  · change (0 : Fin 2) < 1; decide

/-- Non-degenerate no-instance of `pcspProblem lo23Template`: a self-loop hyperedge `[0, 0, 0]`
admits no homomorphism to `LO_3`. -/
theorem pcsp_lo23_no_witness :
    ([⟨(), [0, 0, 0]⟩] : CSP Unit ℕ) ∈ (pcspProblem lo23Template).no := by
  have hwf : CSP.WellFormed ternaryArity ([⟨(), [0, 0, 0]⟩] : CSP Unit ℕ) := by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc; rfl
  refine ⟨hwf, fun hhom ↦ ?_⟩
  obtain ⟨h, hh⟩ := (hasHom_cspToRelStruct_iff hwf).mp hhom
  obtain ⟨i, hi⟩ := hh ⟨(), [0, 0, 0]⟩ (List.mem_singleton_self _)
  fin_cases i
  · exact absurd (hi 1 (by decide)) (lt_irrefl _)
  · exact absurd (hi 0 (by decide)) (lt_irrefl _)
  · exact absurd (hi 0 (by decide)) (lt_irrefl _)

end Papers.arxiv_2508_14606
