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

public import Papers.arxiv_2508_14606.MinCounterexample1
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card

/-!
# Minimal Counterexample Analysis: Proposition `prop:minimal_counterexamples`(2)

Formalizes Proposition `prop:minimal_counterexamples`(2) (`exists_singleton_static_oneSet`,
`main.tex:673-679`, `755-811`) of arXiv:2508.14606 via **Lemma `lem:upwards-monotone`**,
**Lemma `lem:2-element`**, **Lemma `lem:ABC`**, and **Lemma `lem:existence`**.
-/

public section

namespace Papers.arxiv_2508_14606

open Finset

/-! ### Proposition `prop:minimal_counterexamples`(2): Lemmas `lem:2-element`,
  `lem:upwards-monotone`, `lem:ABC`, `lem:existence` -/

/-- Minimal-arity counterexample to Proposition `prop:minimal_counterexamples`(2) (saturated). -/
@[expose]
def IsMinCounterexample2 {n : ℕ} (f : PolLO23 n) : Prop :=
  IsSaturated f ∧ CoveredByFourTwoSets f ∧ NoSmallTwoSets f ∧
  (∀ x : Fin n, ¬ (f {x} = 1 ∧ IsStatic f {x})) ∧
  (∀ m < n, ∀ g : PolLO23 m, IsSaturated g → CoveredByFourTwoSets g → NoSmallTwoSets g →
    ∃ x : Fin m, g {x} = 1 ∧ IsStatic g {x})

/-- Every non-empty boolean set of a saturated polymorphism covered by `4`-element `2`-sets is
static. -/
private theorem isStatic_of_nonempty_of_covered {n : ℕ} {f : PolLO23 n}
    (hsat : IsSaturated f) (hcov : CoveredByFourTwoSets f) (hpure : NoSmallTwoSets f)
    {S : Finset (Fin n)} (hbool : IsBooleanSet f S) (hne : S.Nonempty) :
    IsStatic f S := by
  rw [isStatic_iff_inter_minTwoSetUnion_nonempty hsat hbool,
    minTwoSetUnion_eq_univ_of_covered hcov hpure, Finset.inter_univ]
  exact hne

/-- **Lemma `lem:upwards-monotone`** (`main.tex:766-772`): for a polymorphism covered by
`4`-element `2`-sets with no small `2`-sets (saturated), if `X ⊆ X'` are static boolean sets then
`f X ≤ f X'`. -/
theorem monotone_of_static_subset {n : ℕ} {f : PolLO23 n}
    (hsat : IsSaturated f) (hcov : CoveredByFourTwoSets f) (hpure : NoSmallTwoSets f)
    {X X' : Finset (Fin n)} (hXstat : IsStatic f X) (hX'stat : IsStatic f X') (hsub : X ⊆ X') :
    f X ≤ f X' := by
  rcases hXstat.1.eq_zero_or_one with hX0 | hX1
  · rw [hX0]; exact Fin.zero_le _
  · rcases hX'stat.1.eq_zero_or_one with hX'0 | hX'1
    · exfalso
      obtain ⟨Y, Z, hBP⟩ := (isStatic_iff_exists_booleanPartition hX'stat.1).mp hX'stat
      rcases hBP.values with ⟨h1, _, _⟩ | ⟨_, hY1, _⟩ | ⟨_, _, hZ1⟩
      · exact absurd (hX'0.symm.trans h1) (by decide)
      · have hYstat : IsStatic f Y :=
          (isStatic_iff_exists_booleanPartition hBP.2.2.1).mpr ⟨Z, X', hBP.rot⟩
        exact no_disjoint_static_oneSets_of_saturated hsat hcov hpure
          (hBP.1.1.mono_left hsub) hX1 hXstat hY1 hYstat
      · have hZstat : IsStatic f Z :=
          (isStatic_iff_exists_booleanPartition hBP.2.2.2).mpr ⟨X', Y, hBP.rot.rot⟩
        exact no_disjoint_static_oneSets_of_saturated hsat hcov hpure
          (hBP.1.2.1.mono_left hsub) hX1 hXstat hZ1 hZstat
    · rw [hX1, hX'1]

/-- **Lemma `lem:2-element`** (`main.tex:758-764`): in a minimal counterexample `f` to Proposition
`prop:minimal_counterexamples`(2), if `{a, b}` is not contained in any `4`-element `2`-set then
`{a, b}` is a `1`-set. -/
theorem pair_eq_one_of_not_in_fourTwoSet {n : ℕ} {f : PolLO23 n}
    (hmin : IsMinCounterexample2 f) {a b : Fin n}
    (hno4 : ∀ T : Finset (Fin n), f T = 2 → T.card = 4 → ¬ (a ∈ T ∧ b ∈ T)) :
    f {a, b} = 1 := by
  have hab : a ≠ b := by
    intro h; subst h
    obtain ⟨T, hT2, hT4, haT⟩ := hmin.2.1 a
    exact hno4 T hT2 hT4 ⟨haT, haT⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by have := f.arity_pos; omega)
  let π := mergeMap a b hab
  obtain ⟨hpure', hcov'⟩ := mergeMap_preserves_pure_covered hmin.1 hmin.2.1 hmin.2.2.1 hab hno4
  have hsat' : IsSaturated (f.minor π) := f.minor_isSaturated hmin.1 π
  obtain ⟨c, hc1, _⟩ := hmin.2.2.2.2 m (Nat.lt_succ_self m) (f.minor π) hsat' hcov' hpure'
  by_cases hct : c = mergeTarget a b hab
  · subst hct
    have hpre : finPreimage π {mergeTarget a b hab} = {a, b} := by
      dsimp only [π]
      rw [finPreimage_mergeMap_of_mem hab (mem_singleton_self _), Finset.map_singleton,
        Fin.succAboveEmb_apply, succAbove_mergeTarget]
    simpa [PolLO23.minor_apply, hpre] using hc1
  · exfalso
    have hpre : finPreimage π {c} = {a.succAbove c} := by
      dsimp only [π]
      rw [finPreimage_mergeMap_of_notMem hab (by simp [Ne.symm hct]), Finset.map_singleton,
        Fin.succAboveEmb_apply]
    have hfc1 : f {a.succAbove c} = 1 := by simpa [PolLO23.minor_apply, hpre] using hc1
    exact hmin.2.2.2.1 (a.succAbove c) ⟨hfc1, isStatic_of_nonempty_of_covered hmin.1 hmin.2.1
      hmin.2.2.1 (by change f {a.succAbove c} ≠ 2; rw [hfc1]; decide) (Finset.singleton_nonempty _)⟩

/-- **Lemma `lem:ABC`** (`main.tex:774-790`): in a minimal counterexample `f` to Proposition
`prop:minimal_counterexamples`(2), there exist three pairwise disjoint subsets `A, B, C` of size
at most `2` each such that no set `X` with `X ∩ (A ∪ B ∪ C) ∈ {A, B, C}` is a `1`-set. -/
theorem exists_triple_avoiding_oneSets {n : ℕ} {f : PolLO23 n}
    (hmin : IsMinCounterexample2 f) :
    ∃ A B C : Finset (Fin n),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A.card ≤ 2 ∧ B.card ≤ 2 ∧ C.card ≤ 2 ∧
      ∀ X : Finset (Fin n),
        X ∩ (A ∪ B ∪ C) = A ∨ X ∩ (A ∪ B ∪ C) = B ∨ X ∩ (A ∪ B ∪ C) = C → f X ≠ 1 := by
  have hsing0 : ∀ x : Fin n, f {x} = 0 := fun x ↦ by
    have hbool := hmin.2.2.1.isBooleanSet_of_card_le_three (by simp : ({x} : Finset (Fin n)).card ≤
      3)
    rcases hbool.eq_zero_or_one with h0 | h1
    · exact h0
    · exact absurd ⟨h1, isStatic_of_nonempty_of_covered hmin.1 hmin.2.1 hmin.2.2.1 hbool
        (Finset.singleton_nonempty x)⟩ (hmin.2.2.2.1 x)
  have hno_disj1 : ∀ U V : Finset (Fin n), U.Nonempty → V.Nonempty →
      f U = 1 → f V = 1 → ¬ Disjoint U V := fun U V hUne hVne hU1 hV1 hUV ↦
    no_disjoint_static_oneSets_of_saturated hmin.1 hmin.2.1 hmin.2.2.1 hUV hU1
      (isStatic_of_nonempty_of_covered hmin.1 hmin.2.1 hmin.2.2.1
        (by change f U ≠ 2; rw [hU1]; decide) hUne)
      hV1 (isStatic_of_nonempty_of_covered hmin.1 hmin.2.1 hmin.2.2.1
        (by change f V ≠ 2; rw [hV1]; decide) hVne)
  have hex_small1 : ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ 3 ∧ f S = 1 := by
    have hempty_notstat : ¬ IsStatic f ∅ := by
      rw [isStatic_iff_inter_minTwoSetUnion_nonempty hmin.1 (empty_ne_two f)]
      simp
    obtain ⟨f0, hf0_eq, hf0_zero⟩ : ∃ f0 : PolLO23 n,
        (∀ S ≠ ∅, f0 S = f S) ∧ f0 ∅ = 0 := by
      rcases IsBooleanSet.eq_zero_or_one (empty_ne_two f) with h0 | h1
      · exact ⟨f, fun _ _ ↦ rfl, h0⟩
      · have hrec : IsRecolorableTo f ∅ (flipBoolColor (f ∅)) := by
          by_contra hnr
          exact hempty_notstat ⟨empty_ne_two f, hnr⟩
        obtain ⟨-, f0, hf0⟩ := hrec
        refine ⟨f0, fun S hS ↦ ?_, ?_⟩
        · change f0.toFun S = f S; rw [hf0]; simp [hS]
        · change f0.toFun ∅ = 0; rw [hf0]; simp [h1]
    obtain ⟨S, hS3, hS0⟩ := exists_small_nonzero_set f0
    have hSne : S ≠ ∅ := fun h ↦ hS0 (h ▸ hf0_zero)
    have hfS_ne0 : f S ≠ 0 := hf0_eq S hSne ▸ hS0
    have hfS_bool : IsBooleanSet f S := hmin.2.2.1.isBooleanSet_of_card_le_three hS3
    have hfS1 : f S = 1 := (hfS_bool.eq_zero_or_one).resolve_left hfS_ne0
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    have hSne1 : S.card ≠ 1 := by
      intro h1
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      exact absurd (hsing0 x |>.symm.trans hfS1) (by decide)
    exact ⟨S, by omega, hS3, hfS1⟩
  have hsub4 : ∃ W T : Finset (Fin n), 2 ≤ W.card ∧ W.card ≤ 3 ∧ f W = 1 ∧
      f T = 2 ∧ T.card = 4 ∧ W ⊆ T := by
    by_contra hno_sub4
    push Not at hno_sub4
    have hex_pair1 : ∃ c d : Fin n, c ≠ d ∧ f {c, d} = 1 := by
      obtain ⟨S, hS2, hS3, hS1⟩ := hex_small1
      by_cases h2 : S.card = 2
      · obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp h2
        exact ⟨c, d, hcd, hS1⟩
      · have h3 : S.card = 3 := by omega
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
        by_cases hab1 : f {a, b} = 1
        · exact ⟨a, b, hab, hab1⟩
        · have hexT : ∃ T : Finset (Fin n), f T = 2 ∧ T.card = 4 ∧ a ∈ T ∧ b ∈ T := by
            by_contra hnoT
            push Not at hnoT
            exact hab1 (pair_eq_one_of_not_in_fourTwoSet hmin fun T hT2 hT4 ⟨ha, hb⟩ ↦
              hnoT T hT2 hT4 ha hb)
          obtain ⟨T, hT2, hT4, haT, hbT⟩ := hexT
          have hcT : c ∉ T := by
            intro hcT
            have hsub : ({a, b, c} : Finset (Fin n)) ⊆ T := by
              intro u hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;> assumption
            exact hno_sub4 {a, b, c} T (by omega) (by omega) hS1 hT2 hT4 hsub
          have hTde : (T \ {a, b}).card = 2 := by
            have hsub : ({a, b} : Finset (Fin n)) ⊆ T := by
              intro u hu; simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption
            rw [Finset.card_sdiff_of_subset hsub, hT4, Finset.card_pair hab]
          obtain ⟨d, e, hde, hTde_eq⟩ := Finset.card_eq_two.mp hTde
          have hdT : d ∈ T := (mem_sdiff.mp (hTde_eq ▸ mem_insert_self d {e})).1
          have heT : e ∈ T := (mem_sdiff.mp (hTde_eq ▸ mem_insert_of_mem (mem_singleton_self e))).1
          have hda : d ≠ a :=
            fun h ↦ (mem_sdiff.mp (hTde_eq ▸ mem_insert_self d {e})).2 (by simp [h])
          have hdb : d ≠ b :=
            fun h ↦ (mem_sdiff.mp (hTde_eq ▸ mem_insert_self d {e})).2 (by simp [h])
          have hea : e ≠ a := fun h ↦
            (mem_sdiff.mp (hTde_eq ▸ mem_insert_of_mem (mem_singleton_self e))).2 (by simp [h])
          have heb : e ≠ b := fun h ↦
            (mem_sdiff.mp (hTde_eq ▸ mem_insert_of_mem (mem_singleton_self e))).2 (by simp [h])
          have hcd : c ≠ d := fun h ↦ hcT (h ▸ hdT)
          have hce : c ≠ e := fun h ↦ hcT (h ▸ heT)
          let Tc := insert c T
          have hTc2 : f Tc = 2 := hmin.1.1 T Tc hT2 (Finset.subset_insert c T)
          have hdisj1 : Disjoint ({a, b, c} : Finset (Fin n)) {d, e} := by
            rw [Finset.disjoint_left]; intro u hu1 hu2
            simp only [mem_insert, mem_singleton] at hu1 hu2; grind
          have hcov1 : ({a, b, c} : Finset (Fin n)) ∪ {d, e} = Tc := by
            ext u; simp only [Tc, mem_union, mem_insert, mem_singleton]
            constructor
            · rintro ((rfl | rfl | rfl) | (rfl | rfl))
              · exact Or.inr haT
              · exact Or.inr hbT
              · exact Or.inl rfl
              · exact Or.inr hdT
              · exact Or.inr heT
            · rintro (rfl | huT)
              · exact Or.inl (Or.inr (Or.inr rfl))
              · by_cases huab : u ∈ ({a, b} : Finset (Fin n))
                · simp only [mem_insert, mem_singleton] at huab
                  rcases huab with rfl | rfl <;> tauto
                · have : u ∈ T \ {a, b} := mem_sdiff.mpr ⟨huT, huab⟩
                  rw [hTde_eq, mem_insert, mem_singleton] at this
                  tauto
          have hTc_c0 : f Tcᶜ = 0 := by
            have h := (twoSet_type_dichotomy hTc2).1 {a, b, c} {d, e} hdisj1 hcov1
              (by change f {a, b, c} ≠ 2; rw [hS1]; decide)
              (hmin.2.2.1.isBooleanSet_of_card_le_three (by rw [Finset.card_pair hde]; decide))
            rcases h with ⟨h0, _⟩ | ⟨_, h, _⟩
            · exact h0
            · exact absurd (hS1.symm.trans h) (by decide)
          have habe_sub : ({a, b, e} : Finset (Fin n)) ⊆ T := by
            intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          have habe_card : ({a, b, e} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair heb.symm]
            simp [hab, hea.symm]
          have habe0 : f {a, b, e} = 0 := by
            have hbool : IsBooleanSet f {a, b, e} :=
              hmin.2.2.1.isBooleanSet_of_card_le_three (by omega)
            rcases hbool.eq_zero_or_one with h0 | h1
            · exact h0
            · exact absurd habe_sub (hno_sub4 {a, b, e} T (by omega) (by omega) h1 hT2 hT4)
          have hdisj2 : Disjoint ({a, b, e} : Finset (Fin n)) {c, d} := by
            rw [Finset.disjoint_left]; intro u hu1 hu2
            simp only [mem_insert, mem_singleton] at hu1 hu2; grind
          have hcov2 : ({a, b, e} : Finset (Fin n)) ∪ {c, d} = Tc := by
            rw [← hcov1]; ext u; simp only [mem_union, mem_insert, mem_singleton]; tauto
          have h2 := (twoSet_type_dichotomy hTc2).1 {a, b, e} {c, d} hdisj2 hcov2
            (by change f {a, b, e} ≠ 2; rw [habe0]; decide)
            (hmin.2.2.1.isBooleanSet_of_card_le_three (by rw [Finset.card_pair hcd]; decide))
          rcases h2 with ⟨_, ⟨h, _⟩ | ⟨_, hcd1⟩⟩ | ⟨h, _, _⟩
          · exact absurd (habe0.symm.trans h) (by decide)
          · exact ⟨c, d, hcd, hcd1⟩
          · exact absurd (hTc_c0.symm.trans h) (by decide)
    obtain ⟨c, d, hcd, hcd1⟩ := hex_pair1
    obtain ⟨Tc, hTc2, hTc4, hcTc⟩ := hmin.2.1 c
    obtain ⟨Td, hTd2, hTd4, hdTd⟩ := hmin.2.1 d
    have hdTc : d ∉ Tc := fun hd ↦ hno_sub4 {c, d} Tc (by rw [Finset.card_pair hcd])
      (by rw [Finset.card_pair hcd]; decide) hcd1 hTc2 hTc4 (by
        intro u hu; simp only [mem_insert,
          mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
    have hcTd : c ∉ Td := fun hc ↦ hno_sub4 {c, d} Td (by rw [Finset.card_pair hcd])
      (by rw [Finset.card_pair hcd]; decide) hcd1 hTd2 hTd4 (by
        intro u hu; simp only [mem_insert,
          mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)
    have hpair_of_T : ∀ {x y : Fin n} {Tx : Finset (Fin n)},
        x ≠ y → f {x, y} = 1 → f Tx = 2 → Tx.card = 4 → x ∈ Tx → y ∉ Tx →
        ∀ u ∈ Tx.erase x, f {y, u} = 1 := by
      intro x y Tx hxy hxy1 hTx2 hTx4 hxTx hyTx u hu
      obtain ⟨hux, huTx⟩ := mem_erase.mp hu
      have huy : u ≠ y := fun h ↦ hyTx (h ▸ huTx)
      let Txy := insert y Tx
      have hTxy2 : f Txy = 2 := hmin.1.1 Tx Txy hTx2 (Finset.subset_insert y Tx)
      have hdisjA : Disjoint ({x, y} : Finset (Fin n)) (Tx.erase x) := by
        rw [Finset.disjoint_left]; intro v hv hv'
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact (mem_erase.mp hv').1 rfl
        · exact hyTx (Finset.erase_subset x Tx hv')
      have hcovA : ({x, y} : Finset (Fin n)) ∪ Tx.erase x = Txy := by
        ext v; simp only [Txy, mem_union, mem_insert, mem_singleton, mem_erase]
        constructor
        · rintro ((rfl | rfl) | ⟨_, hv⟩)
          · exact Or.inr hxTx
          · exact Or.inl rfl
          · exact Or.inr hv
        · rintro (rfl | hv)
          · exact Or.inl (Or.inr rfl)
          · by_cases hvx : v = x
            · exact Or.inl (Or.inl hvx)
            · exact Or.inr ⟨hvx, hv⟩
      have hTxy_c0 : f Txyᶜ = 0 := by
        have h := (twoSet_type_dichotomy hTxy2).1 {x, y} (Tx.erase x) hdisjA hcovA
          (by change f {x, y} ≠ 2; rw [hxy1]; decide)
          (hmin.2.2.1.isBooleanSet_of_card_le_three (by rw [Finset.card_erase_of_mem hxTx, hTx4]))
        rcases h with ⟨h0, _⟩ | ⟨_, h, _⟩
        · exact h0
        · exact absurd (hxy1.symm.trans h) (by decide)
      have hTxu3 : (Tx.erase u).card = 3 := by rw [Finset.card_erase_of_mem huTx, hTx4]
      have hTxu0 : f (Tx.erase u) = 0 := by
        have hbool : IsBooleanSet f (Tx.erase u) :=
          hmin.2.2.1.isBooleanSet_of_card_le_three (by omega)
        rcases hbool.eq_zero_or_one with h0 | h1
        · exact h0
        · exact absurd (Finset.erase_subset u Tx) (hno_sub4 _ Tx (by omega) (by omega) h1 hTx2 hTx4)
      have hdisjB : Disjoint (Tx.erase u) {y, u} := by
        rw [Finset.disjoint_right]; intro v hv hv'
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hyTx (Finset.erase_subset u Tx hv')
        · exact (mem_erase.mp hv').1 rfl
      have hcovB : (Tx.erase u) ∪ {y, u} = Txy := by
        ext v; simp only [Txy, mem_union, mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro (⟨_, hv⟩ | (rfl | rfl))
          · exact Or.inr hv
          · exact Or.inl rfl
          · exact Or.inr huTx
        · rintro (rfl | hv)
          · exact Or.inr (Or.inl rfl)
          · by_cases hvu : v = u
            · exact Or.inr (Or.inr hvu)
            · exact Or.inl ⟨hvu, hv⟩
      have h2 := (twoSet_type_dichotomy hTxy2).1 (Tx.erase u) {y, u} hdisjB hcovB
        (by change f (Tx.erase u) ≠ 2; rw [hTxu0]; decide)
        (hmin.2.2.1.isBooleanSet_of_card_le_three (by rw [Finset.card_pair huy.symm]; decide))
      rcases h2 with ⟨_, ⟨h, _⟩ | ⟨_, h1⟩⟩ | ⟨h, _, _⟩
      · exact absurd (hTxu0.symm.trans h) (by decide)
      · exact h1
      · exact absurd (hTxy_c0.symm.trans h) (by decide)
    have hTdc : (Td.erase d).card = 3 := by rw [Finset.card_erase_of_mem hdTd, hTd4]
    obtain ⟨d₁, hd₁⟩ := Finset.card_pos.mp (by omega : 0 < (Td.erase d).card)
    have hd₁d : d₁ ≠ d := (mem_erase.mp hd₁).1
    have hd₁Td : d₁ ∈ Td := (mem_erase.mp hd₁).2
    have hcd₁ : f {c, d₁} = 1 :=
      hpair_of_T hcd.symm (by rwa [Finset.pair_comm]) hTd2 hTd4 hdTd hcTd d₁ hd₁
    have hTcc : (Tc.erase c).card = 3 := by rw [Finset.card_erase_of_mem hcTc, hTc4]
    obtain ⟨c₁, c₂, c₃, hc12, _, _, hTc_eq⟩ := Finset.card_eq_three.mp hTcc
    have hc₁_mem : c₁ ∈ Tc.erase c := by rw [hTc_eq]; simp
    have hc₂_mem : c₂ ∈ Tc.erase c := by rw [hTc_eq]; simp
    have hdc₁ : f {d, c₁} = 1 := hpair_of_T hcd hcd1 hTc2 hTc4 hcTc hdTc c₁ hc₁_mem
    have hdc₂ : f {d, c₂} = 1 := hpair_of_T hcd hcd1 hTc2 hTc4 hcTc hdTc c₂ hc₂_mem
    have hnd1 := hno_disj1 {c, d₁} {d, c₁} ⟨c, by simp⟩ ⟨d, by simp⟩ hcd₁ hdc₁
    have hnd2 := hno_disj1 {c, d₁} {d, c₂} ⟨c, by simp⟩ ⟨d, by simp⟩ hcd₁ hdc₂
    have hc1c : c₁ ≠ c := (mem_erase.mp hc₁_mem).1
    have hc2c : c₂ ≠ c := (mem_erase.mp hc₂_mem).1
    have hd1c1 : d₁ = c₁ := by
      rw [Finset.not_disjoint_iff] at hnd1
      obtain ⟨v, hv1, hv2⟩ := hnd1
      simp only [mem_insert, mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · exact absurd h hcd
      · exact absurd h hc1c.symm
      · exact absurd h hd₁d
      · exact h
    have hd1c2 : d₁ = c₂ := by
      rw [Finset.not_disjoint_iff] at hnd2
      obtain ⟨v, hv1, hv2⟩ := hnd2
      simp only [mem_insert, mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · exact absurd h hcd
      · exact absurd h hc2c.symm
      · exact absurd h hd₁d
      · exact h
    exact hc12 (hd1c1.symm.trans hd1c2)
  obtain ⟨W, T, hW2, hW3, hW1, hT2, hT4, hWT⟩ := hsub4
  have hTW_card : (T \ W).card ≤ 2 := by rw [Finset.card_sdiff_of_subset hWT]; omega
  have hTc0 : f Tᶜ = 0 := by
    have h := (twoSet_type_dichotomy hT2).1 W (T \ W) disjoint_sdiff
      (Finset.union_sdiff_of_subset hWT)
      (by change f W ≠ 2; rw [hW1]; decide) (hmin.2.2.1.isBooleanSet_of_card_le_three (by omega))
    rcases h with ⟨h0, _⟩ | ⟨_, h, _⟩
    · exact h0
    · exact absurd (hW1.symm.trans h) (by decide)
  obtain ⟨P, hPT, hPc⟩ : ∃ P ⊆ T, P.card = 2 := Finset.exists_subset_card_eq (by omega)
  let Q := T \ P
  have hQc : Q.card = 2 := by simp only [Q, Finset.card_sdiff_of_subset hPT, hT4, hPc]
  have hPQ_type := (twoSet_type_dichotomy hT2).1 P Q disjoint_sdiff
    (Finset.union_sdiff_of_subset hPT)
    (hmin.2.2.1.isBooleanSet_of_card_le_three (by omega))
    (hmin.2.2.1.isBooleanSet_of_card_le_three (by omega))
  obtain ⟨U, hUT, hUc, hU1⟩ : ∃ U ⊆ T, U.card = 2 ∧ f U = 1 := by
    rcases hPQ_type with ⟨_, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨h1, _, _⟩
    · exact ⟨P, hPT, hPc, h1⟩
    · exact ⟨Q, sdiff_subset, hQc, h1⟩
    · exact absurd (hTc0.symm.trans h1) (by decide)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hUc
  let C : Finset (Fin n) := T \ {a, b}
  have hCc : C.card = 2 := by
    simp only [C, Finset.card_sdiff_of_subset hUT, hT4, Finset.card_pair hab]
  have haT : a ∈ T := hUT (mem_insert_self a {b})
  have hbT : b ∈ T := hUT (mem_insert_of_mem (mem_singleton_self b))
  have haC : a ∉ C := fun h ↦ (mem_sdiff.mp h).2 (mem_insert_self a {b})
  have hbC : b ∉ C := fun h ↦ (mem_sdiff.mp h).2 (mem_insert_of_mem (mem_singleton_self b))
  have hT_a : f (T.erase a) = 1 := by
    have h := (twoSet_type_dichotomy hT2).1 {a} (T.erase a)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a T))
      (by rw [Finset.singleton_union, Finset.insert_erase haT])
      (by change f {a} ≠ 2; rw [hsing0 a]; decide)
      (hmin.2.2.1.isBooleanSet_of_card_le_three (by rw [Finset.card_erase_of_mem haT, hT4]))
    rcases h with ⟨_, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨h1, _, _⟩
    · exact absurd ((hsing0 a).symm.trans h1) (by decide)
    · exact h1
    · exact absurd (hTc0.symm.trans h1) (by decide)
  have hT_b : f (T.erase b) = 1 := by
    have h := (twoSet_type_dichotomy hT2).1 {b} (T.erase b)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase b T))
      (by rw [Finset.singleton_union, Finset.insert_erase hbT])
      (by change f {b} ≠ 2; rw [hsing0 b]; decide)
      (hmin.2.2.1.isBooleanSet_of_card_le_three (by rw [Finset.card_erase_of_mem hbT, hT4]))
    rcases h with ⟨_, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨h1, _, _⟩
    · exact absurd ((hsing0 b).symm.trans h1) (by decide)
    · exact h1
    · exact absurd (hTc0.symm.trans h1) (by decide)
  have hunionT : ({a} : Finset (Fin n)) ∪ {b} ∪ C = T := by
    have : ({a} : Finset (Fin n)) ∪ {b} = {a, b} := by ext u; simp
    rw [this]; exact Finset.union_sdiff_of_subset hUT
  refine ⟨{a}, {b}, C, Finset.disjoint_singleton.mpr hab,
    Finset.disjoint_singleton_left.mpr haC, Finset.disjoint_singleton_left.mpr hbC,
    by simp, by simp, by omega, fun X hX hX1 ↦ ?_⟩
  rw [hunionT] at hX
  rcases hX with hXa | hXb | hXC
  · have hXne : X.Nonempty := ⟨a, (mem_inter.mp (hXa.symm ▸ mem_singleton_self a)).1⟩
    have hdisj : Disjoint X (T.erase a) := by
      rw [Finset.disjoint_left]; intro u huX huT
      have huI : u ∈ X ∩ T := mem_inter.mpr ⟨huX, Finset.erase_subset a T huT⟩
      rw [hXa, mem_singleton] at huI
      exact (mem_erase.mp huT).1 huI
    exact hno_disj1 X (T.erase a) hXne ⟨b, mem_erase.mpr ⟨hab.symm, hbT⟩⟩ hX1 hT_a hdisj
  · have hXne : X.Nonempty := ⟨b, (mem_inter.mp (hXb.symm ▸ mem_singleton_self b)).1⟩
    have hdisj : Disjoint X (T.erase b) := by
      rw [Finset.disjoint_left]; intro u huX huT
      have huI : u ∈ X ∩ T := mem_inter.mpr ⟨huX, Finset.erase_subset b T huT⟩
      rw [hXb, mem_singleton] at huI
      exact (mem_erase.mp huT).1 huI
    exact hno_disj1 X (T.erase b) hXne ⟨a, mem_erase.mpr ⟨hab, haT⟩⟩ hX1 hT_b hdisj
  · have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c0, hc0⟩ := hCne
    have hXne : X.Nonempty := ⟨c0, (mem_inter.mp (hXC.symm ▸ hc0)).1⟩
    have hdisj : Disjoint X {a, b} := by
      rw [Finset.disjoint_left]; intro u huX huab
      have huI : u ∈ X ∩ T := mem_inter.mpr ⟨huX, hUT huab⟩
      rw [hXC] at huI
      exact (mem_sdiff.mp huI).2 huab
    exact hno_disj1 X {a, b} hXne ⟨a, by simp⟩ hX1 hU1 hdisj

/-- **Lemma `lem:existence`** (`main.tex:792-807`): no minimal counterexample to Proposition
`prop:minimal_counterexamples`(2) exists. -/
theorem no_minCounterexample_part2 {n : ℕ} {f : PolLO23 n}
    (hmin : IsMinCounterexample2 f) : False := by
  obtain ⟨A, B, C, hAB, hAC, hBC, hA2, hB2, hC2, havoid⟩ := exists_triple_avoiding_oneSets hmin
  let U := A ∪ B ∪ C
  have hval02 : ∀ {X : Finset (Fin n)}, Disjoint X U →
      f (X ∪ A) ≠ 1 ∧ f (X ∪ B) ≠ 1 ∧ f (X ∪ C) ≠ 1 := by
    intro X hXU
    have hXA : (X ∪ A) ∩ U = A := by
      ext u; simp only [U, mem_inter, mem_union]
      constructor
      · rintro ⟨huX | huA, huU⟩
        · have h := Finset.disjoint_left.mp hXU huX; simp only [U, mem_union] at h; tauto
        · exact huA
      · intro huA; exact ⟨Or.inr huA, Or.inl (Or.inl huA)⟩
    have hXB : (X ∪ B) ∩ U = B := by
      ext u; simp only [U, mem_inter, mem_union]
      constructor
      · rintro ⟨huX | huB, huU⟩
        · have h := Finset.disjoint_left.mp hXU huX; simp only [U, mem_union] at h; tauto
        · exact huB
      · intro huB; exact ⟨Or.inr huB, Or.inl (Or.inr huB)⟩
    have hXC : (X ∪ C) ∩ U = C := by
      ext u; simp only [U, mem_inter, mem_union]
      constructor
      · rintro ⟨huX | huC, huU⟩
        · have h := Finset.disjoint_left.mp hXU huX; simp only [U, mem_union] at h; tauto
        · exact huC
      · intro huC; exact ⟨Or.inr huC, Or.inr huC⟩
    exact ⟨havoid _ (Or.inl hXA), havoid _ (Or.inr (Or.inl hXB)), havoid _ (Or.inr (Or.inr hXC))⟩
  have h02_cases : ∀ c : Fin 3, c ≠ 1 → c = 0 ∨ c = 2 := fun c hc ↦ by
    have hlt := c.2
    have hne : c.1 ≠ 1 := fun h1 ↦ hc (Fin.ext h1)
    rcases (by omega : c.1 = 0 ∨ c.1 = 2) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hpart_ABC : ∀ {X Y Z : Finset (Fin n)},
      Disjoint X Y → Disjoint X Z → Disjoint Y Z → X ∪ Y ∪ Z = Uᶜ →
      ∀ P Q R : Finset (Fin n),
        Disjoint P Q → Disjoint P R → Disjoint Q R → P ∪ Q ∪ R = U →
        IsPartition3 (X ∪ P) (Y ∪ Q) (Z ∪ R) := by
    intro X Y Z hXY hXZ hYZ hXYZ P Q R hPQ hPR hQR hPQR
    have hXU : Disjoint X U :=
      disjoint_compl_left.mono_left (hXYZ ▸ subset_union_left.trans subset_union_left)
    have hYU : Disjoint Y U :=
      disjoint_compl_left.mono_left (hXYZ ▸ subset_union_right.trans subset_union_left)
    have hZU : Disjoint Z U := disjoint_compl_left.mono_left (hXYZ ▸ subset_union_right)
    have hPU : P ⊆ U := hPQR ▸ subset_union_left.trans subset_union_left
    have hQU : Q ⊆ U := hPQR ▸ subset_union_right.trans subset_union_left
    have hRU : R ⊆ U := hPQR ▸ subset_union_right
    refine ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hXY,
      hXU.mono_right hQU⟩,
        Finset.disjoint_union_right.mpr ⟨(hYU.mono_right hPU).symm, hPQ⟩⟩,
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hXZ, hXU.mono_right hRU⟩,
        Finset.disjoint_union_right.mpr ⟨(hZU.mono_right hPU).symm, hPR⟩⟩,
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hYZ, hYU.mono_right hRU⟩,
        Finset.disjoint_union_right.mpr ⟨(hZU.mono_right hQU).symm, hQR⟩⟩, ?_⟩
    ext u
    have hu : u ∈ Uᶜ ∨ u ∈ U := by rw [mem_compl]; exact em' (u ∈ U)
    rw [← hXYZ, ← hPQR] at hu
    simp only [mem_union, mem_univ, iff_true] at hu ⊢
    tauto
  have htriple_eq_of_20 : ∀ {P Q R : Finset (Fin n)},
      Disjoint P Q → Disjoint P R → Disjoint Q R → P ∪ Q ∪ R = U →
      (∀ X : Finset (Fin n), Disjoint X U → f (X ∪ P) ≠ 1 ∧ f (X ∪ Q) ≠ 1 ∧ f (X ∪ R) ≠ 1) →
      ∀ X : Finset (Fin n), Disjoint X U → f (X ∪ P) = 2 → f (X ∪ Q) = 0 →
        f P = 2 := by
    intro P Q R hPQ hPR hQR hPQR hne1 X hXU hXP2 hXQ0
    let Y := Uᶜ \ X
    have hXY : Disjoint X Y := disjoint_sdiff
    have hXYZ : X ∪ Y ∪ ∅ = Uᶜ := by
      rw [Finset.union_empty]
      exact Finset.union_sdiff_of_subset (Finset.subset_compl_iff_disjoint_right.mpr hXU)
    have hYU : Disjoint Y U := disjoint_compl_left.mono_left sdiff_subset
    have hEU : Disjoint (∅ : Finset (Fin n)) U := Finset.disjoint_empty_left U
    have hPU : P ⊆ U := hPQR ▸ subset_union_left.trans subset_union_left
    have hQU : Q ⊆ U := hPQR ▸ subset_union_right.trans subset_union_left
    have hRU : R ⊆ U := hPQR ▸ subset_union_right
    have hYR0 : f (Y ∪ R) = 0 := by
      have hdisj : Disjoint (X ∪ P) (Y ∪ R) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hXY, hXU.mono_right hRU⟩,
          Finset.disjoint_union_right.mpr ⟨(hYU.mono_right hPU).symm, hPR⟩⟩
      exact (h02_cases _ (hne1 Y hYU).2.2).resolve_right fun h2 ↦
        not_disjoint_twoSets f hXP2 h2 hdisj
    have hER0 : f (∅ ∪ R) = 0 := by
      have hdisj : Disjoint (X ∪ P) (∅ ∪ R) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨by simp,
          hXU.mono_right hRU⟩,
          Finset.disjoint_union_right.mpr ⟨by simp, hPR⟩⟩
      exact (h02_cases _ (hne1 ∅ hEU).2.2).resolve_right fun h2 ↦
        not_disjoint_twoSets f hXP2 h2 hdisj
    have hP1 := hpart_ABC hXY (Finset.disjoint_empty_right X) (Finset.disjoint_empty_right Y)
      hXYZ Q R P hQR hPQ.symm hPR.symm
      (by rw [← hPQR]; ext u; simp only [mem_union]; tauto)
    have hlo := (mem_loRel_three_iff _).mp (f.map_partition hP1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hXQ0, hYR0] at hlo
    rcases hlo with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨hEP2, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨hEP1, _, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · simpa using hEP2
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd hEP1 (hne1 ∅ hEU).1
  have hconst : ∀ X : Finset (Fin n), Disjoint X U →
      f (X ∪ A) = f (X ∪ B) ∧ f (X ∪ B) = f (X ∪ C) := by
    intro X hXU
    have hA02 := h02_cases _ (hval02 hXU).1
    have hB02 := h02_cases _ (hval02 hXU).2.1
    have hC02 := h02_cases _ (hval02 hXU).2.2
    have hfA2 : f A ≠ 2 := hmin.2.2.1.isBooleanSet_of_card_le_three (by omega)
    have hfB2 : f B ≠ 2 := hmin.2.2.1.isBooleanSet_of_card_le_three (by omega)
    have hfC2 : f C ≠ 2 := hmin.2.2.1.isBooleanSet_of_card_le_three (by omega)
    rcases hA02 with hA0 | hA2' <;> rcases hB02 with hB0 | hB2' <;> rcases hC02 with hC0 | hC2'
    · exact ⟨hA0.trans hB0.symm, hB0.trans hC0.symm⟩
    · exfalso; exact hfC2 (htriple_eq_of_20 hAC.symm hBC.symm hAB
        (by ext u; simp only [U, mem_union]; tauto)
        (fun W hW ↦ ⟨(hval02 hW).2.2, (hval02 hW).1, (hval02 hW).2.1⟩) X hXU hC2' hA0)
    · exfalso; exact hfB2 (htriple_eq_of_20 hAB.symm hBC hAC
        (by ext u; simp only [U, mem_union]; tauto)
        (fun W hW ↦ ⟨(hval02 hW).2.1, (hval02 hW).1, (hval02 hW).2.2⟩) X hXU hB2' hA0)
    · exfalso; exact hfB2 (htriple_eq_of_20 hAB.symm hBC hAC
        (by ext u; simp only [U, mem_union]; tauto)
        (fun W hW ↦ ⟨(hval02 hW).2.1, (hval02 hW).1, (hval02 hW).2.2⟩) X hXU hB2' hA0)
    · exfalso; exact hfA2 (htriple_eq_of_20 hAB hAC hBC rfl (fun W hW ↦ hval02 hW) X hXU hA2' hB0)
    · exfalso; exact hfA2 (htriple_eq_of_20 hAB hAC hBC rfl (fun W hW ↦ hval02 hW) X hXU hA2' hB0)
    · exfalso; exact hfA2 (htriple_eq_of_20 hAC hAB hBC.symm
        (by ext u; simp only [U, mem_union]; tauto)
        (fun W hW ↦ ⟨(hval02 hW).1, (hval02 hW).2.2, (hval02 hW).2.1⟩) X hXU hA2' hC0)
    · exact ⟨hA2'.trans hB2'.symm, hB2'.trans hC2'.symm⟩
  -- Build polymorphism `f''` of `LO_2` on `Uᶜ ≃ Fin k`
  let k := Uᶜ.card
  have hk_eq : Fintype.card {x : Fin n // x ∈ Uᶜ} = k := Fintype.card_coe Uᶜ
  let emb : Fin k ↪ Fin n :=
    ⟨fun i ↦ (Fintype.equivFinOfCardEq hk_eq).symm i |>.1,
      fun i j h ↦ (Fintype.equivFinOfCardEq hk_eq).symm.injective (Subtype.ext h)⟩
  have hemb_mem : ∀ i : Fin k, emb i ∈ Uᶜ := fun i ↦ ((Fintype.equivFinOfCardEq hk_eq).symm i).2
  have hemb_surj : ∀ x ∈ Uᶜ, ∃ i : Fin k, emb i = x := fun x hx ↦
    ⟨Fintype.equivFinOfCardEq hk_eq ⟨x, hx⟩, by
      change ((Fintype.equivFinOfCardEq hk_eq).symm
        (Fintype.equivFinOfCardEq hk_eq ⟨x, hx⟩)).1 = x
      simp⟩
  let liftSet (S : Finset (Fin k)) : Finset (Fin n) := S.map emb
  have hlift_disjU : ∀ S : Finset (Fin k), Disjoint (liftSet S) U := fun S ↦ by
    rw [Finset.disjoint_left]; intro x hx
    obtain ⟨i, -, rfl⟩ := mem_map.mp hx
    exact mem_compl.mp (hemb_mem i)
  let g : Polymorphism (loTemplate (le_refl 2)) k :=
    { toFun := fun a ↦ if f (liftSet (tupleToSubset a) ∪ A) = 2 then 1 else 0
      map_rel' := fun _ M hM ↦ by
        let Xk := tupleToSubset (M 0)
        let Yk := tupleToSubset (M 1)
        let Zk := tupleToSubset (M 2)
        have hPk : IsPartition3 Xk Yk Zk := by
          refine ⟨Finset.disjoint_left.2 ?_, Finset.disjoint_left.2 ?_,
            Finset.disjoint_left.2 ?_, Finset.eq_univ_iff_forall.2 ?_⟩
          · intro j hjX hjY
            simp only [Xk, Yk, mem_tupleToSubset] at hjX hjY
            rcases (mem_loRel_two_iff _).mp (hM j) with ⟨_, h1, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
            · exact absurd (hjY.symm.trans h1) (by decide)
            · exact absurd (hjX.symm.trans h0) (by decide)
            · exact absurd (hjX.symm.trans h0) (by decide)
          · intro j hjX hjZ
            simp only [Xk, Zk, mem_tupleToSubset] at hjX hjZ
            rcases (mem_loRel_two_iff _).mp (hM j) with ⟨_, _, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
            · exact absurd (hjZ.symm.trans h2) (by decide)
            · exact absurd (hjX.symm.trans h0) (by decide)
            · exact absurd (hjX.symm.trans h0) (by decide)
          · intro j hjY hjZ
            simp only [Yk, Zk, mem_tupleToSubset] at hjY hjZ
            rcases (mem_loRel_two_iff _).mp (hM j) with ⟨_, h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, h1, _⟩
            · exact absurd (hjY.symm.trans h1) (by decide)
            · exact absurd (hjZ.symm.trans h2) (by decide)
            · exact absurd (hjY.symm.trans h1) (by decide)
          · intro j
            simp only [Xk, Yk, Zk, mem_union, mem_tupleToSubset]
            rcases (mem_loRel_two_iff _).mp (hM j) with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
            · exact Or.inl (Or.inl h0)
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
        have hlift_disj : ∀ {S T : Finset (Fin k)}, Disjoint S T →
            Disjoint (liftSet S) (liftSet T) := fun hST ↦ by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          obtain ⟨i, hi, rfl⟩ := mem_map.mp hx1
          obtain ⟨j, hj, hij⟩ := mem_map.mp hx2
          exact Finset.disjoint_left.mp hST hi (emb.injective hij ▸ hj)
        have hPXYZ : IsPartition3 (liftSet Xk ∪ A) (liftSet Yk ∪ B) (liftSet Zk ∪ C) := by
          refine hpart_ABC (hlift_disj hPk.1) (hlift_disj hPk.2.1)
            (hlift_disj hPk.2.2.1) ?_ A B C hAB hAC hBC rfl
          ext u
          simp only [liftSet, ← Finset.map_union, hPk.2.2.2, mem_map, mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hemb_mem i, hemb_surj u⟩
        have hlo := (mem_loRel_three_iff _).mp (f.map_partition hPXYZ)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] at hlo
        have hYB : f (liftSet Yk ∪ B) = f (liftSet Yk ∪ A) := (hconst _ (hlift_disjU Yk)).1.symm
        have hZC : f (liftSet Zk ∪ C) = f (liftSet Zk ∪ A) :=
          ((hconst _ (hlift_disjU Zk)).1.trans (hconst _ (hlift_disjU Zk)).2).symm
        rw [hYB, hZC] at hlo
        change (fun i : Fin 3 ↦ if f (liftSet (tupleToSubset (M i)) ∪ A) = 2 then (1 : Fin 2)
          else 0) ∈ loRel 2
        rw [mem_loRel_two_iff]
        rcases hlo with ⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩ |
          ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · left; simp [h0, h1, h2, Xk, Yk, Zk]
        · right; left; simp [h0, h1, h2, Xk, Yk, Zk]
        · right; right; simp [h0, h1, h2, Xk, Yk, Zk]
        · exact absurd h (hval02 (hlift_disjU Xk)).1
        · exact absurd h (hval02 (hlift_disjU Yk)).1
        · exact absurd h (hval02 (hlift_disjU Zk)).1 }
  obtain ⟨t, ht⟩ := pol_lo2_eq_projection g
  have hgt : g (subsetToTuple {t}) = 1 := by
    rw [ht]; simp
  have hf2 : f (liftSet {t} ∪ A) = 2 := by
    change (if f (liftSet (tupleToSubset (subsetToTuple {t})) ∪ A) = 2 then (1 : Fin 2) else 0) = 1
      at hgt
    rw [tupleToSubset_subsetToTuple] at hgt
    split_ifs at hgt with h
    · exact h
    · exact absurd hgt (by decide)
  have hcard_le3 : (liftSet {t} ∪ A).card ≤ 3 := by
    calc (liftSet {t} ∪ A).card ≤ (liftSet {t}).card + A.card := Finset.card_union_le _ _
      _ = 1 + A.card := by simp [liftSet]
      _ ≤ 3 := by omega
  have hge4 := hmin.2.2.1 _ hf2
  omega

/-- **Proposition `prop:minimal_counterexamples`(2)** (`main.tex:673-679`): any polymorphism of
`(LO_2, LO_3)` covered by `4`-element `2`-sets with no small `2`-sets has a singleton static
`1`-set. -/
theorem exists_singleton_static_oneSet {n : ℕ} {f : PolLO23 n}
    (hcov : CoveredByFourTwoSets f) (hpure : NoSmallTwoSets f) :
    ∃ x : Fin n, f {x} = 1 ∧ IsStatic f {x} := by
  by_cases hn6 : n ≤ 6
  · obtain ⟨t, ht, -⟩ := small_arity_recoloredProjection hn6 hpure
    have hst : IsStatic f {t} := isStatic_of_card_le_three_of_le_six hn6 hpure (by simp)
    exact ⟨t, by simpa using ht {t} hst, hst⟩
  · have hsat_case : ∀ (m : ℕ) (g : PolLO23 m),
        IsSaturated g → CoveredByFourTwoSets g → NoSmallTwoSets g →
        ∃ x : Fin m, g {x} = 1 ∧ IsStatic g {x} := by
      intro m g hgsat hgcov hgpure
      by_contra hno
      classical
      let HasCE (k : ℕ) : Prop :=
        ∃ h : PolLO23 k, IsSaturated h ∧ CoveredByFourTwoSets h ∧ NoSmallTwoSets h ∧
          ∀ x : Fin k, ¬ (h {x} = 1 ∧ IsStatic h {x})
      have hex : ∃ k, HasCE k := ⟨m, g, hgsat, hgcov, hgpure, fun x hx ↦ hno ⟨x, hx⟩⟩
      let k := Nat.find hex
      obtain ⟨h, hsat, hcov', hpure', hnos⟩ := Nat.find_spec hex
      have hmin : IsMinCounterexample2 h :=
        ⟨hsat, hcov', hpure', hnos, fun j hj g' h1 h2 h3 ↦ by
          by_contra hnone
          exact Nat.find_min hex hj ⟨g', h1, h2, h3, fun x hx ↦ hnone ⟨x, hx⟩⟩⟩
      exact no_minCounterexample_part2 hmin
    obtain ⟨g, hgpure⟩ := exists_pureSaturation (by omega) hpure
    have hgcov : CoveredByFourTwoSets g := fun x ↦ by
      obtain ⟨T, hT2, hT4, hxT⟩ := hcov x
      exact ⟨T, (isSaturation_iff.mp hgpure.1).2.1 T hT2, hT4, hxT⟩
    obtain ⟨x, hgx1, hgxstat⟩ := hsat_case n g hgpure.1.1 hgcov hgpure.2
    obtain ⟨Y, Z, hBP⟩ := (isStatic_iff_exists_booleanPartition hgxstat.1).mp hgxstat
    have hpath := (isSaturation_iff.mp hgpure.1).2.2
    have hBPf : IsBooleanPartition f {x} Y Z :=
      ⟨hBP.1, by change f {x} ≠ 2; rw [← hpath _ hBP.2.1]; exact hBP.2.1,
        by change f Y ≠ 2; rw [← hpath _ hBP.2.2.1]; exact hBP.2.2.1,
        by change f Z ≠ 2; rw [← hpath _ hBP.2.2.2]; exact hBP.2.2.2⟩
    exact ⟨x, (hpath {x} hBP.2.1).symm.trans hgx1,
      (isStatic_iff_exists_booleanPartition hBPf.2.1).mpr ⟨Y, Z, hBPf⟩⟩

end Papers.arxiv_2508_14606
