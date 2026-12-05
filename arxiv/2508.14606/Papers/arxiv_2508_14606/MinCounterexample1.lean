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

public import Papers.arxiv_2508_14606.SmallArity
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card

/-!
# Minimal Counterexample Analysis: Proposition `prop:minimal_counterexamples`(1)

Formalizes Proposition `prop:minimal_counterexamples`(1) (`main.tex:673-676`, `684-753`) of
arXiv:2508.14606 via **Lemma `lem:saturated_WLOG`**, **Lemma `lem:Y_good_intersection`**,
**Lemma `lem:monotonicity`**, **Lemma `claim:no-disjoint`**, **Corollary** (`main.tex:726-728`),
**Lemma `lem:type`**, and **Lemma `lem:split`**.
-/

public section

namespace Papers.arxiv_2508_14606

open Finset

/-! ### Lemmas `lem:saturated_WLOG`, `lem:monotonicity`, `claim:no-disjoint`, `lem:type`,
  `lem:split` -/

/-- **Lemma `lem:saturated_WLOG`** (`main.tex:686-692`): if `f` has arity `n ≥ 7`, is covered by
`4`-element `2`-sets, has no small `2`-sets, and has disjoint non-empty static `1`-sets `X, Y`,
then there is a pure saturation `g` of `f` for which `X, Y` remain disjoint static `1`-sets. -/
theorem exists_saturated_disjoint_static_oneSets {n : ℕ} (hn : 7 ≤ n) {f : PolLO23 n}
    (hcov : CoveredByFourTwoSets f) (hpure : NoSmallTwoSets f)
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hX1 : f X = 1) (hY1 : f Y = 1) :
    ∃ g : PolLO23 n, IsPureSaturation f g ∧ CoveredByFourTwoSets g ∧
      g X = 1 ∧ IsStatic g X ∧ g Y = 1 ∧ IsStatic g Y := by
  have hXYc2 : f (X ∪ Y)ᶜ = 2 := by
    have hP : IsPartition3 X Y (X ∪ Y)ᶜ :=
      ⟨hXY, disjoint_compl_right.mono_left subset_union_left,
        disjoint_compl_right.mono_left subset_union_right, sup_compl_eq_top⟩
    have hlo := (mem_loRel_three_iff _).mp (f.map_partition hP)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hX1, hY1] at hlo
    rcases hlo with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  obtain ⟨g, hgpure⟩ := exists_pureSaturation hn hpure
  have hgXYc : g (X ∪ Y)ᶜ = 2 := (isSaturation_iff.mp hgpure.1).2.1 _ hXYc2
  have hgXbool : IsBooleanSet g X :=
    isBooleanSet_of_disjoint_twoSet hgXYc (disjoint_compl_right.mono_left subset_union_left)
  have hgYbool : IsBooleanSet g Y :=
    isBooleanSet_of_disjoint_twoSet hgXYc (disjoint_compl_right.mono_left subset_union_right)
  have hgX1 : g X = 1 := ((isSaturation_iff.mp hgpure.1).2.2 X hgXbool).trans hX1
  have hgY1 : g Y = 1 := ((isSaturation_iff.mp hgpure.1).2.2 Y hgYbool).trans hY1
  have hgcov : CoveredByFourTwoSets g := fun x ↦ by
    obtain ⟨T, hT2, hT4, hxT⟩ := hcov x
    exact ⟨T, (isSaturation_iff.mp hgpure.1).2.1 T hT2, hT4, hxT⟩
  have hTg : minTwoSetUnion g = Finset.univ := minTwoSetUnion_eq_univ_of_covered hgcov hgpure.2
  have hgXstat : IsStatic g X :=
    (isStatic_iff_inter_minTwoSetUnion_nonempty hgpure.1.1 hgXbool).mpr
      (by simpa [hTg] using hXne)
  have hgYstat : IsStatic g Y :=
    (isStatic_iff_inter_minTwoSetUnion_nonempty hgpure.1.1 hgYbool).mpr
      (by simpa [hTg] using hYne)
  exact ⟨g, hgpure, hgcov, hgX1, hgXstat, hgY1, hgYstat⟩

/-- **Lemma `lem:monotonicity`** (`main.tex:703-709`): if `T` is a `2`-set and `A` is a `1`-set
such that `S = T \ A` is boolean, then for any `a ∉ T ∪ A` with `insert a S` boolean, we have
`f (insert a A) ≠ 0` (i.e. `1 ≤ (f (insert a A)).1`). -/
theorem ge_one_of_insert_oneSet {n : ℕ} {f : PolLO23 n} {T A : Finset (Fin n)} {a : Fin n}
    (hT : f T = 2) (hA : f A = 1) (hSbool : IsBooleanSet f (T \ A)) (ha : a ∉ T ∪ A)
    (hSabool : IsBooleanSet f (insert a (T \ A))) :
    1 ≤ (f (insert a A)).1 := by
  let S := T \ A
  let R := (T ∪ A)ᶜ
  have haT : a ∉ T := fun h ↦ ha (mem_union_left A h)
  have haA : a ∉ A := fun h ↦ ha (mem_union_right T h)
  have haR : a ∈ R := mem_compl.mpr ha
  have hRbool : IsBooleanSet f R :=
    isBooleanSet_of_disjoint_twoSet hT (disjoint_compl_left.mono_right subset_union_left)
  have hRabool : IsBooleanSet f (R.erase a) :=
    isBooleanSet_of_disjoint_twoSet hT
      ((disjoint_compl_left.mono_right subset_union_left).mono_left (Finset.erase_subset a R))
  have hP1 : IsBooleanPartition f S A R := by
    refine ⟨⟨sdiff_disjoint,
      disjoint_compl_right.mono_left (sdiff_subset.trans subset_union_left),
      disjoint_compl_right.mono_left subset_union_right, ?_⟩, hSbool,
      by change f A ≠ 2; rw [hA]; decide, hRbool⟩
    ext x; simp only [S, R, mem_union, mem_sdiff, mem_compl, mem_univ, iff_true]; tauto
  have hS0 : f S = 0 := by
    rcases hP1.values with ⟨_, h, _⟩ | ⟨h0, _, _⟩ | ⟨_, h, _⟩
    · exact absurd (hA.symm.trans h) (by decide)
    · exact h0
    · exact absurd (hA.symm.trans h) (by decide)
  have hP2 : IsBooleanPartition f (insert a S) A (R.erase a) := by
    refine ⟨⟨Finset.disjoint_insert_left.mpr ⟨haA, sdiff_disjoint⟩,
      Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase a R,
        (disjoint_compl_right.mono_left (sdiff_subset.trans subset_union_left)).mono_right
          (Finset.erase_subset a R)⟩,
      (disjoint_compl_right.mono_left subset_union_right).mono_right (Finset.erase_subset a R),
      ?_⟩, hSabool, by change f A ≠ 2; rw [hA]; decide, hRabool⟩
    ext x; simp only [S, R, mem_union, mem_insert, mem_sdiff, mem_erase, mem_compl, mem_univ,
      iff_true]
    by_cases hxa : x = a <;> tauto
  have hRa0 : f (R.erase a) = 0 := by
    rcases hP2.values with ⟨_, h, _⟩ | ⟨_, _, h0⟩ | ⟨_, h, _⟩
    · exact absurd (hA.symm.trans h) (by decide)
    · exact h0
    · exact absurd (hA.symm.trans h) (by decide)
  have hP3 : IsPartition3 S (insert a A) (R.erase a) := by
    refine ⟨Finset.disjoint_insert_right.mpr ⟨fun h ↦ haT (sdiff_subset h), sdiff_disjoint⟩,
      (disjoint_compl_right.mono_left (sdiff_subset.trans subset_union_left)).mono_right
        (Finset.erase_subset a R),
      Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase a R,
        (disjoint_compl_right.mono_left subset_union_right).mono_right (Finset.erase_subset a R)⟩,
      ?_⟩
    ext x; simp only [S, R, mem_union, mem_insert, mem_sdiff, mem_erase, mem_compl, mem_univ,
      iff_true]
    by_cases hxa : x = a <;> tauto
  have hlo := (mem_loRel_three_iff _).mp (f.map_partition hP3)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, hS0, hRa0] at hlo
  rcases hlo with ⟨h, _, _⟩ | ⟨h2, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h1, _, _⟩ | ⟨h, _, _⟩
  · exact absurd h (by decide)
  · rw [h2]; decide
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rw [h1]; decide
  · exact absurd h (by decide)

/-- **Lemma `claim:no-disjoint`** (`main.tex:711-722`): if `f` has no small `2`-sets, and `A, B`
are `1`-sets with `2 ≤ (A ∩ T_A).card` and `2 ≤ (B ∩ T_B).card` for `4`-element `2`-sets
`T_A, T_B`, then `A` and `B` cannot be disjoint. -/
theorem not_disjoint_oneSets_of_inter_fourTwoSet {n : ℕ} {f : PolLO23 n}
    (hf : NoSmallTwoSets f) {A B T_A T_B : Finset (Fin n)}
    (hA1 : f A = 1) (hB1 : f B = 1)
    (hTA2 : f T_A = 2) (hTA4 : T_A.card = 4) (hAint : 2 ≤ (A ∩ T_A).card)
    (hTB2 : f T_B = 2) (hTB4 : T_B.card = 4) (hBint : 2 ≤ (B ∩ T_B).card) :
    ¬ Disjoint A B := by
  intro hdisj
  let Good (p : Finset (Fin n) × Finset (Fin n)) : Prop :=
    Disjoint p.1 p.2 ∧ f p.1 = 1 ∧ f p.2 = 1 ∧
      2 ≤ (p.1 ∩ T_A).card ∧ 2 ≤ (p.2 ∩ T_B).card
  have hex : ∃ k : ℕ, ∃ p : Finset (Fin n) × Finset (Fin n), Good p ∧ (p.1 ∪ p.2).card = k :=
    ⟨(A ∪ B).card, (A, B), ⟨hdisj, hA1, hB1, hAint, hBint⟩, rfl⟩
  classical
  let s : Finset ℕ := (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦ Good p).image
    fun p ↦ (p.1 ∪ p.2).card
  have hsne : s.Nonempty := by
    obtain ⟨k, p, hp, rfl⟩ := hex
    exact ⟨(p.1 ∪ p.2).card, Finset.mem_image.mpr ⟨p, by simp [hp], rfl⟩⟩
  obtain ⟨⟨A', B'⟩, hmem, hmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem s hsne)
  simp only [Good, mem_filter, mem_univ, true_and] at hmem
  obtain ⟨hAB', hA'1, hB'1, hA'int, hB'int⟩ := hmem
  have hmax : ∀ U V : Finset (Fin n), Good (U, V) → (U ∪ V).card ≤ (A' ∪ B').card := by
    intro U V hUV
    rw [hmax_eq]
    exact Finset.le_max' s _ (Finset.mem_image.mpr ⟨(U, V), by simp [hUV], rfl⟩)
  set SA := T_A \ A'
  set SB := T_B \ B'
  have hSA2 : SA.card ≤ 2 := by
    have h1 : SA.card + (A' ∩ T_A).card = T_A.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter T_A A'
    omega
  have hSB2 : SB.card ≤ 2 := by
    have h1 : SB.card + (B' ∩ T_B).card = T_B.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter T_B B'
    omega
  have hcompl2 : f (A' ∪ B')ᶜ = 2 := by
    have hP : IsPartition3 A' B' (A' ∪ B')ᶜ :=
      ⟨hAB', disjoint_compl_right.mono_left subset_union_left,
        disjoint_compl_right.mono_left subset_union_right, sup_compl_eq_top⟩
    have hlo := (mem_loRel_three_iff _).mp (f.map_partition hP)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hA'1, hB'1] at hlo
    rcases hlo with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hcompl4 : 4 ≤ (A' ∪ B')ᶜ.card := hf _ hcompl2
  set CA := (A' ∪ B')ᶜ \ SA
  set CB := (A' ∪ B')ᶜ \ SB
  have hCA2 : 2 ≤ CA.card := by
    have h1 : CA.card + ((A' ∪ B')ᶜ ∩ SA).card = (A' ∪ B')ᶜ.card :=
      Finset.card_sdiff_add_card_inter (A' ∪ B')ᶜ SA
    have h2 : ((A' ∪ B')ᶜ ∩ SA).card ≤ SA.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hCB2 : 2 ≤ CB.card := by
    have h1 : CB.card + ((A' ∪ B')ᶜ ∩ SB).card = (A' ∪ B')ᶜ.card :=
      Finset.card_sdiff_add_card_inter (A' ∪ B')ᶜ SB
    have h2 : ((A' ∪ B')ᶜ ∩ SB).card ≤ SB.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨a, haCA⟩ := Finset.card_pos.mp (by omega : 0 < CA.card)
  obtain ⟨b, hbCB⟩ := Finset.card_pos.mp (by
    have : (CB.erase a).card ≥ CB.card - 1 := Finset.pred_card_le_card_erase
    omega : 0 < (CB.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hbCB).1
  have hbCB' : b ∈ CB := (Finset.mem_erase.mp hbCB).2
  have ha_compl : a ∈ (A' ∪ B')ᶜ := (mem_sdiff.mp haCA).1
  have ha_SA : a ∉ SA := (mem_sdiff.mp haCA).2
  have ha_notAB : a ∉ A' ∪ B' := mem_compl.mp ha_compl
  have ha_notTA : a ∉ T_A ∪ A' := by
    intro h
    rcases mem_union.mp h with hTA | hA'
    · exact ha_SA (mem_sdiff.mpr ⟨hTA, fun h' ↦ ha_notAB (mem_union_left B' h')⟩)
    · exact ha_notAB (mem_union_left B' hA')
  have hb_compl : b ∈ (A' ∪ B')ᶜ := (mem_sdiff.mp hbCB').1
  have hb_SB : b ∉ SB := (mem_sdiff.mp hbCB').2
  have hb_notAB : b ∉ A' ∪ B' := mem_compl.mp hb_compl
  have hb_notTB : b ∉ T_B ∪ B' := by
    intro h
    rcases mem_union.mp h with hTB | hB'
    · exact hb_SB (mem_sdiff.mpr ⟨hTB, fun h' ↦ hb_notAB (mem_union_right A' h')⟩)
    · exact hb_notAB (mem_union_right A' hB')
  have hfa : f (insert a A') = 2 := by
    have hSA3 : SA.card ≤ 3 := by omega
    have hSab3 : (insert a SA).card ≤ 3 := (Finset.card_insert_le a SA).trans (by omega)
    have hge1 := ge_one_of_insert_oneSet hTA2 hA'1 (hf.isBooleanSet_of_card_le_three hSA3)
      ha_notTA (hf.isBooleanSet_of_card_le_three hSab3)
    by_contra hne2
    have hf1 : f (insert a A') = 1 := by
      have hlt := (f (insert a A')).2
      have hne2' : (f (insert a A')).1 ≠ 2 := fun h2 ↦ hne2 (Fin.ext h2)
      exact Fin.ext (by omega)
    have hgood : Good (insert a A', B') :=
      ⟨Finset.disjoint_insert_left.mpr ⟨fun h ↦ ha_notAB (mem_union_right A' h), hAB'⟩,
        hf1, hB'1,
        hA'int.trans
          (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert a A'))),
        hB'int⟩
    have hle := hmax _ _ hgood
    rw [Finset.insert_union, Finset.card_insert_of_notMem ha_notAB] at hle
    omega
  have hfb : f (insert b B') = 2 := by
    have hSB3 : SB.card ≤ 3 := by omega
    have hSbb3 : (insert b SB).card ≤ 3 := (Finset.card_insert_le b SB).trans (by omega)
    have hge1 := ge_one_of_insert_oneSet hTB2 hB'1 (hf.isBooleanSet_of_card_le_three hSB3)
      hb_notTB (hf.isBooleanSet_of_card_le_three hSbb3)
    by_contra hne2
    have hf1 : f (insert b B') = 1 := by
      have hlt := (f (insert b B')).2
      have hne2' : (f (insert b B')).1 ≠ 2 := fun h2 ↦ hne2 (Fin.ext h2)
      exact Fin.ext (by omega)
    have hgood : Good (A', insert b B') :=
      ⟨Finset.disjoint_insert_right.mpr ⟨fun h ↦ hb_notAB (mem_union_left B' h), hAB'⟩,
        hA'1, hf1, hA'int,
        hB'int.trans
          (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert b B')))⟩
    have hle := hmax _ _ hgood
    rw [Finset.union_insert, Finset.card_insert_of_notMem hb_notAB] at hle
    omega
  have hdisj_ab : Disjoint (insert a A') (insert b B') := by
    refine Finset.disjoint_insert_left.mpr ⟨?_, Finset.disjoint_insert_right.mpr ⟨?_, hAB'⟩⟩
    · simp only [mem_insert, not_or]
      exact ⟨hba.symm, fun h ↦ ha_notAB (mem_union_right A' h)⟩
    · exact fun h ↦ hb_notAB (mem_union_left B' h)
  exact not_disjoint_twoSets f hfa hfb hdisj_ab

/-- A `2`-set `T` is of Type `01` if it can be written as a disjoint union of a `1`-set and a
`0`-set (`main.tex:735`). -/
@[expose]
def IsType01 {n : ℕ} (f : PolLO23 n) (T : Finset (Fin n)) : Prop :=
  ∃ A B : Finset (Fin n), Disjoint A B ∧ A ∪ B = T ∧ f A = 1 ∧ f B = 0

/-- A `2`-set `T` is of Type `00` if it can be written as a disjoint union of two `0`-sets
(`main.tex:736`). -/
@[expose]
def IsType00 {n : ℕ} (f : PolLO23 n) (T : Finset (Fin n)) : Prop :=
  ∃ A B : Finset (Fin n), Disjoint A B ∧ A ∪ B = T ∧ f A = 0 ∧ f B = 0

/-- **Lemma `lem:type`** (`main.tex:732-742`): if a `2`-set `T` is a disjoint union of two boolean
sets, then `T` is either of Type `01` (iff `f Tᶜ = 0`) or of Type `00` (iff `f Tᶜ = 1`), and the
two types are mutually exclusive. -/
theorem twoSet_type_dichotomy {n : ℕ} {f : PolLO23 n} {T : Finset (Fin n)} (hT : f T = 2) :
    (∀ A B : Finset (Fin n), Disjoint A B → A ∪ B = T →
      IsBooleanSet f A → IsBooleanSet f B →
      ((f Tᶜ = 0 ∧ ((f A = 1 ∧ f B = 0) ∨ (f A = 0 ∧ f B = 1))) ∨
       (f Tᶜ = 1 ∧ f A = 0 ∧ f B = 0))) ∧
    ¬ (IsType01 f T ∧ IsType00 f T) := by
  have hTc : IsBooleanSet f Tᶜ := isBooleanSet_of_disjoint_twoSet hT disjoint_compl_left
  have hpart : ∀ A B : Finset (Fin n), Disjoint A B → A ∪ B = T →
      IsBooleanSet f A → IsBooleanSet f B → IsBooleanPartition f A B Tᶜ := by
    intro A B hAB hcov hAb hBb
    refine ⟨⟨hAB, disjoint_compl_right.mono_left (hcov ▸ subset_union_left),
      disjoint_compl_right.mono_left (hcov ▸ subset_union_right),
      by rw [hcov]; exact sup_compl_eq_top⟩, hAb, hBb, hTc⟩
  refine ⟨fun A B hAB hcov hAb hBb ↦ ?_, ?_⟩
  · rcases (hpart A B hAB hcov hAb hBb).values with ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩ | ⟨hA, hB, hC⟩
    · exact Or.inl ⟨hC, Or.inl ⟨hA, hB⟩⟩
    · exact Or.inl ⟨hC, Or.inr ⟨hA, hB⟩⟩
    · exact Or.inr ⟨hC, hA, hB⟩
  · rintro ⟨⟨A₁, B₁, hAB₁, hcov₁, hA₁, hB₁⟩, ⟨A₂, B₂, hAB₂, hcov₂, hA₂, hB₂⟩⟩
    have hBP₁ := hpart A₁ B₁ hAB₁ hcov₁
      (by change f A₁ ≠ 2; rw [hA₁]; decide) (by change f B₁ ≠ 2; rw [hB₁]; decide)
    have hBP₂ := hpart A₂ B₂ hAB₂ hcov₂
      (by change f A₂ ≠ 2; rw [hA₂]; decide) (by change f B₂ ≠ 2; rw [hB₂]; decide)
    have hTc0 : f Tᶜ = 0 := by
      rcases hBP₁.values with ⟨_, _, h0⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact h0
      · exact absurd (hA₁.symm.trans h) (by decide)
      · exact absurd (hA₁.symm.trans h) (by decide)
    have hTc1 : f Tᶜ = 1 := by
      rcases hBP₂.values with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h1⟩
      · exact absurd (hA₂.symm.trans h) (by decide)
      · exact absurd (hB₂.symm.trans h) (by decide)
      · exact h1
    exact absurd (hTc0.symm.trans hTc1) (by decide)

/-- **Lemma `lem:split`** (`main.tex:744-750`): for an upwards closed polymorphism `f` with no
small `2`-sets, if `{x}` is a `1`-set and `S` is a `4`-element `2`-set containing `x`, then for
any `z ∉ S`, `{z, x}` is a `1`-set. -/
theorem pair_eq_one_of_singleton_and_fourTwoSet {n : ℕ} {f : PolLO23 n}
    (hup : IsUpwardsClosed f) (hf : NoSmallTwoSets f) {x z : Fin n} {S : Finset (Fin n)}
    (hx1 : f {x} = 1) (hS2 : f S = 2) (hS4 : S.card = 4) (hxS : x ∈ S) (hzS : z ∉ S) :
    f {z, x} = 1 := by
  have hzx : z ≠ x := fun h ↦ hzS (h ▸ hxS)
  have hSx3 : (S.erase x).card = 3 := by rw [Finset.card_erase_of_mem hxS, hS4]
  have hS_type := (twoSet_type_dichotomy hS2).1 {x} (S.erase x)
    (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x S))
    (by rw [Finset.singleton_union, Finset.insert_erase hxS])
    (by change f {x} ≠ 2; rw [hx1]; decide) (hf.isBooleanSet_of_card_le_three (by omega))
  have hSx0 : f (S.erase x) = 0 := by
    rcases hS_type with ⟨_, ⟨_, h0⟩ | ⟨h, _⟩⟩ | ⟨_, h, _⟩
    · exact h0
    · exact absurd (hx1.symm.trans h) (by decide)
    · exact absurd (hx1.symm.trans h) (by decide)
  have hSc0 : f Sᶜ = 0 := by
    rcases hS_type with ⟨h0, _⟩ | ⟨_, h, _⟩
    · exact h0
    · exact absurd (hx1.symm.trans h) (by decide)
  obtain ⟨U₁, hU₁S, hU₁c⟩ : ∃ U₁ ⊆ S, U₁.card = 2 :=
    Finset.exists_subset_card_eq (by omega)
  let U₂ := S \ U₁
  have hU₂c : U₂.card = 2 := by simp only [U₂, Finset.card_sdiff_of_subset hU₁S, hS4, hU₁c]
  have hU_type := (twoSet_type_dichotomy hS2).1 U₁ U₂ disjoint_sdiff
    (Finset.union_sdiff_of_subset hU₁S)
    (hf.isBooleanSet_of_card_le_three (by omega))
    (hf.isBooleanSet_of_card_le_three (by omega))
  obtain ⟨U, hUS, hUc, hU1⟩ : ∃ U ⊆ S, U.card = 2 ∧ f U = 1 := by
    rcases hU_type with ⟨_, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨h1, _, _⟩
    · exact ⟨U₁, hU₁S, hU₁c, h1⟩
    · exact ⟨U₂, sdiff_subset, hU₂c, h1⟩
    · exact absurd (hSc0.symm.trans h1) (by decide)
  let Sz := insert z S
  have hSz2 : f Sz = 2 := hup S Sz hS2 (Finset.subset_insert z S)
  have hUSz : U ⊆ Sz := hUS.trans (Finset.subset_insert z S)
  have hSzU3 : (Sz \ U).card = 3 := by
    rw [Finset.card_sdiff_of_subset hUSz, Finset.card_insert_of_notMem hzS, hS4, hUc]
  have hSz_type1 := (twoSet_type_dichotomy hSz2).1 U (Sz \ U) disjoint_sdiff
    (Finset.union_sdiff_of_subset hUSz)
    (by change f U ≠ 2; rw [hU1]; decide) (hf.isBooleanSet_of_card_le_three (by omega))
  have hSzc0 : f Szᶜ = 0 := by
    rcases hSz_type1 with ⟨h0, _⟩ | ⟨_, h, _⟩
    · exact h0
    · exact absurd (hU1.symm.trans h) (by decide)
  have hdisjZ : Disjoint ({z, x} : Finset (Fin n)) (S.erase x) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hzS (Finset.erase_subset x S ha')
    · exact (Finset.mem_erase.mp ha').1 rfl
  have hcovZ : ({z, x} : Finset (Fin n)) ∪ S.erase x = Sz := by
    ext a
    simp only [Sz, mem_union, mem_insert, mem_singleton, mem_erase]
    constructor
    · rintro ((rfl | rfl) | ⟨_, haS⟩)
      · exact Or.inl rfl
      · exact Or.inr hxS
      · exact Or.inr haS
    · rintro (rfl | haS)
      · exact Or.inl (Or.inl rfl)
      · by_cases hax : a = x
        · exact Or.inl (Or.inr hax)
        · exact Or.inr ⟨hax, haS⟩
  have hSz_type2 := (twoSet_type_dichotomy hSz2).1 {z, x} (S.erase x) hdisjZ hcovZ
    (hf.isBooleanSet_of_card_le_three (by rw [Finset.card_pair hzx]; decide))
    (hf.isBooleanSet_of_card_le_three (by omega))
  rcases hSz_type2 with ⟨_, ⟨h1, _⟩ | ⟨_, h1⟩⟩ | ⟨h1, _, _⟩
  · exact h1
  · exact absurd (hSx0.symm.trans h1) (by decide)
  · exact absurd (hSzc0.symm.trans h1) (by decide)

/-! ### Proposition `prop:minimal_counterexamples`(1) via Minimal Counterexample -/

/-- Minimal-arity counterexample to Proposition `prop:minimal_counterexamples`(1) (saturated). -/
@[expose]
def IsMinCounterexample1 {n : ℕ} (f : PolLO23 n) (X Y : Finset (Fin n)) : Prop :=
  IsSaturated f ∧ CoveredByFourTwoSets f ∧ NoSmallTwoSets f ∧
  Disjoint X Y ∧ f X = 1 ∧ IsStatic f X ∧ f Y = 1 ∧ IsStatic f Y ∧
  (∀ m < n, ∀ g : PolLO23 m, IsSaturated g → CoveredByFourTwoSets g → NoSmallTwoSets g →
    ∀ A B : Finset (Fin m), Disjoint A B → g A = 1 → IsStatic g A → g B = 1 → IsStatic g B →
      False) ∧
  (∀ g : PolLO23 n, IsSaturated g → CoveredByFourTwoSets g → NoSmallTwoSets g →
    ∀ A B : Finset (Fin n), Disjoint A B → g A = 1 → IsStatic g A → g B = 1 → IsStatic g B →
      (A ∪ B).card ≤ (X ∪ Y).card)

/-- Helper: merging two coordinates `a ≠ b` that do not share any `4`-element `2`-set preserves
`NoSmallTwoSets` and `CoveredByFourTwoSets` (used in `lem:Y_good_intersection` and
`lem:2-element`). -/
theorem mergeMap_preserves_pure_covered {m : ℕ} {f : PolLO23 (m + 1)}
    (hsat : IsSaturated f) (hcov : CoveredByFourTwoSets f) (hpure : NoSmallTwoSets f)
    {a b : Fin (m + 1)} (hab : a ≠ b)
    (hno4 : ∀ T : Finset (Fin (m + 1)), f T = 2 → T.card = 4 → ¬ (a ∈ T ∧ b ∈ T)) :
    NoSmallTwoSets (f.minor (mergeMap a b hab)) ∧
      CoveredByFourTwoSets (f.minor (mergeMap a b hab)) := by
  let π := mergeMap a b hab
  have hpure' : NoSmallTwoSets (f.minor π) := by
    intro W hW2
    rw [PolLO23.minor_apply] at hW2
    have hpre4 : 4 ≤ (finPreimage π W).card := hpure _ hW2
    rw [card_finPreimage_mergeMap hab W] at hpre4
    by_cases hmem : mergeTarget a b hab ∈ W
    · simp only [hmem, ↓reduceIte] at hpre4
      by_contra hlt
      have hW3 : W.card = 3 := by omega
      have hpre4' : (finPreimage π W).card = 4 := by
        simp only [π, card_finPreimage_mergeMap hab W, hmem, ↓reduceIte, hW3]
      have ha_mem : a ∈ finPreimage π W := by
        simp only [π, mem_finPreimage, mergeMap_left]; exact hmem
      have hb_mem : b ∈ finPreimage π W := by
        simp only [π, mem_finPreimage, mergeMap_right]; exact hmem
      exact hno4 _ hW2 hpre4' ⟨ha_mem, hb_mem⟩
    · simp only [hmem, ↓reduceIte, add_zero] at hpre4
      exact hpre4
  have hcov' : CoveredByFourTwoSets (f.minor π) := by
    intro j
    let x := a.succAbove j
    have hxa : x ≠ a := Fin.succAbove_ne a j
    obtain ⟨S, hS2, hS4, hxS⟩ := hcov x
    by_cases haS : a ∈ S
    · have hbS : b ∉ S := fun hb ↦ hno4 S hS2 hS4 ⟨haS, hb⟩
      let S' : Finset (Fin m) := insert (mergeTarget a b hab) ((S.erase a).image π)
      have hpre_sub : S ⊆ finPreimage π S' := by
        intro u hu
        rw [mem_finPreimage]
        by_cases hua : u = a
        · subst hua; simp only [π, mergeMap_left]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hua, hu⟩, rfl⟩)
      have hS'2 : (f.minor π) S' = 2 := by rw [PolLO23.minor_apply]; exact hsat.1 S _ hS2 hpre_sub
      have hinj : Set.InjOn π (S.erase a : Set (Fin (m + 1))) := by
        intro u hu v hv huv
        have hua : u ≠ a := (Finset.mem_erase.mp hu).1
        have hva : v ≠ a := (Finset.mem_erase.mp hv).1
        obtain ⟨iu, rfl⟩ := Fin.exists_succAbove_eq hua
        obtain ⟨iv, rfl⟩ := Fin.exists_succAbove_eq hva
        simp only [π, mergeMap_succAbove] at huv
        rw [huv]
      have hnotmem : mergeTarget a b hab ∉ (S.erase a).image π := by
        intro hmem
        obtain ⟨u, hu, huπ⟩ := Finset.mem_image.mp hmem
        have hua : u ≠ a := (Finset.mem_erase.mp hu).1
        obtain ⟨iu, rfl⟩ := Fin.exists_succAbove_eq hua
        simp only [π, mergeMap_succAbove] at huπ
        have hub : a.succAbove iu = b := by rw [huπ, succAbove_mergeTarget]
        exact hbS (hub ▸ (Finset.mem_erase.mp hu).2)
      have hS'4 : S'.card = 4 := by
        simp only [S', Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj,
          Finset.card_erase_of_mem haS, hS4]
      have hjS' : j ∈ S' := by
        apply mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, hxS⟩,
          mergeMap_succAbove a b hab j⟩
      exact ⟨S', hS'2, hS'4, hjS'⟩
    · let S' : Finset (Fin m) := S.image π
      have hpre_sub : S ⊆ finPreimage π S' := fun u hu ↦
        mem_finPreimage.mpr (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      have hS'2 : (f.minor π) S' = 2 := by rw [PolLO23.minor_apply]; exact hsat.1 S _ hS2 hpre_sub
      have hinj : Set.InjOn π (S : Set (Fin (m + 1))) := by
        intro u hu v hv huv
        have hua : u ≠ a := fun h ↦ haS (h ▸ hu)
        have hva : v ≠ a := fun h ↦ haS (h ▸ hv)
        obtain ⟨iu, rfl⟩ := Fin.exists_succAbove_eq hua
        obtain ⟨iv, rfl⟩ := Fin.exists_succAbove_eq hva
        simp only [π, mergeMap_succAbove] at huv
        rw [huv]
      have hS'4 : S'.card = 4 := by
        rw [Finset.card_image_of_injOn hinj, hS4]
      have hjS' : j ∈ S' := Finset.mem_image.mpr ⟨x, hxS, mergeMap_succAbove a b hab j⟩
      exact ⟨S', hS'2, hS'4, hjS'⟩
  exact ⟨hpure', hcov'⟩

/-- **Lemma `lem:Y_good_intersection`** (`main.tex:694-701`): in a minimal counterexample to
Proposition `prop:minimal_counterexamples`(1), any two distinct elements of `Y` (or of `X`) lie
together in some `4`-element minimal `2`-set. -/
theorem exists_fourTwoSet_mem_pair_of_minCounterexample {n : ℕ} {f : PolLO23 n}
    {X Y : Finset (Fin n)} (hmin : IsMinCounterexample1 f X Y)
    {a b : Fin n} (hab : a ≠ b) (haY : a ∈ Y) (hbY : b ∈ Y) :
    ∃ T : Finset (Fin n), IsMinimalTwoSet f T ∧ T.card = 4 ∧ a ∈ T ∧ b ∈ T := by
  by_contra hno
  push Not at hno
  have hno4 : ∀ T : Finset (Fin n), f T = 2 → T.card = 4 → ¬ (a ∈ T ∧ b ∈ T) := by
    intro T hT2 hT4 ⟨haT, hbT⟩
    refine hno T ⟨hT2, fun U hUT hU2 ↦ ?_⟩ hT4 haT hbT
    have := hmin.2.2.1 U hU2
    have := Finset.card_lt_card hUT
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by have := f.arity_pos; omega)
  let π := mergeMap a b hab
  obtain ⟨hpure', hcov'⟩ := mergeMap_preserves_pure_covered hmin.1 hmin.2.1 hmin.2.2.1 hab hno4
  have hsat' : IsSaturated (f.minor π) := f.minor_isSaturated hmin.1 π
  let X' : Finset (Fin m) := X.image π
  let Y' : Finset (Fin m) := (Y.erase a).image π
  have haX : a ∉ X := Finset.disjoint_right.mp hmin.2.2.2.1 haY
  have hbX : b ∉ X := Finset.disjoint_right.mp hmin.2.2.2.1 hbY
  have hpreX : finPreimage π X' = X := by
    ext u
    simp only [X', mem_finPreimage, mem_image]
    constructor
    · rintro ⟨v, hvX, hvπ⟩
      have hva : v ≠ a := fun h ↦ haX (h ▸ hvX)
      by_cases hua : u = a
      · rw [hua] at hvπ
        simp only [π, mergeMap_left] at hvπ
        obtain ⟨jv, rfl⟩ := Fin.exists_succAbove_eq hva
        simp only [mergeMap_succAbove] at hvπ
        have : a.succAbove jv = b := by rw [hvπ, succAbove_mergeTarget]
        exact absurd (this ▸ hvX) hbX
      · obtain ⟨ju, rfl⟩ := Fin.exists_succAbove_eq hua
        obtain ⟨jv, rfl⟩ := Fin.exists_succAbove_eq hva
        simp only [π, mergeMap_succAbove] at hvπ
        exact hvπ ▸ hvX
    · intro hu; exact ⟨u, hu, rfl⟩
  have hpreY : finPreimage π Y' = Y := by
    ext u
    simp only [Y', mem_finPreimage, mem_image, mem_erase]
    constructor
    · rintro ⟨v, ⟨hva, hvY⟩, hvπ⟩
      by_cases hua : u = a
      · exact hua ▸ haY
      · obtain ⟨ju, rfl⟩ := Fin.exists_succAbove_eq hua
        obtain ⟨jv, rfl⟩ := Fin.exists_succAbove_eq hva
        simp only [π, mergeMap_succAbove] at hvπ
        exact hvπ ▸ hvY
    · intro hu
      by_cases hua : u = a
      · subst hua
        refine ⟨b, ⟨hab.symm, hbY⟩, ?_⟩
        simp only [π, mergeMap_right, mergeMap_left]
      · exact ⟨u, ⟨hua, hu⟩, rfl⟩
  have hdisj' : Disjoint X' Y' := by
    rw [Finset.disjoint_left]
    intro j hjX hjY
    obtain ⟨u, huX, rfl⟩ := mem_image.mp hjX
    have huY : u ∈ finPreimage π Y' := mem_finPreimage.mpr hjY
    rw [hpreY] at huY
    exact Finset.disjoint_left.mp hmin.2.2.2.1 huX huY
  have hX'1 : (f.minor π) X' = 1 := by rw [PolLO23.minor_apply, hpreX]; exact hmin.2.2.2.2.1
  have hY'1 : (f.minor π) Y' = 1 := by rw [PolLO23.minor_apply, hpreY]; exact hmin.2.2.2.2.2.2.1
  have hXne : X.Nonempty := by
    have ⟨u, hu⟩ := (isStatic_iff_inter_minTwoSetUnion_nonempty hmin.1 hmin.2.2.2.2.2.1.1).mp
      hmin.2.2.2.2.2.1
    exact ⟨u, (mem_inter.mp hu).1⟩
  have hX'ne : X'.Nonempty := hXne.image π
  have hY'ne : Y'.Nonempty :=
    ⟨π b, mem_image.mpr ⟨b, mem_erase.mpr ⟨hab.symm, hbY⟩, rfl⟩⟩
  have hT' : minTwoSetUnion (f.minor π) = Finset.univ :=
    minTwoSetUnion_eq_univ_of_covered hcov' hpure'
  have hX'stat : IsStatic (f.minor π) X' :=
    (isStatic_iff_inter_minTwoSetUnion_nonempty hsat'
      (by change (f.minor π) X' ≠ 2; rw [hX'1]; decide)).mpr (by simpa [hT'] using hX'ne)
  have hY'stat : IsStatic (f.minor π) Y' :=
    (isStatic_iff_inter_minTwoSetUnion_nonempty hsat'
      (by change (f.minor π) Y' ≠ 2; rw [hY'1]; decide)).mpr (by simpa [hT'] using hY'ne)
  exact hmin.2.2.2.2.2.2.2.2.1 m (Nat.lt_succ_self m) (f.minor π) hsat' hcov' hpure'
    X' Y' hdisj' hX'1 hX'stat hY'1 hY'stat

/-- **Corollary** (`main.tex:726-728`): in a minimal counterexample to Proposition
`prop:minimal_counterexamples`(1), at least one of `X, Y` must be a singleton. -/
theorem singleton_of_minCounterexample {n : ℕ} {f : PolLO23 n} {X Y : Finset (Fin n)}
    (hmin : IsMinCounterexample1 f X Y) :
    X.card = 1 ∨ Y.card = 1 := by
  have hXne : X.Nonempty := by
    have ⟨u, hu⟩ := (isStatic_iff_inter_minTwoSetUnion_nonempty hmin.1 hmin.2.2.2.2.2.1.1).mp
      hmin.2.2.2.2.2.1
    exact ⟨u, (mem_inter.mp hu).1⟩
  have hYne : Y.Nonempty := by
    have ⟨u, hu⟩ := (isStatic_iff_inter_minTwoSetUnion_nonempty hmin.1 hmin.2.2.2.2.2.2.2.1.1).mp
      hmin.2.2.2.2.2.2.2.1
    exact ⟨u, (mem_inter.mp hu).1⟩
  have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
  have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr hYne
  by_contra hno
  push Not at hno
  have hX2 : 2 ≤ X.card := by omega
  have hY2 : 2 ≤ Y.card := by omega
  obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
  have hmin_symm : IsMinCounterexample1 f Y X :=
    ⟨hmin.1, hmin.2.1, hmin.2.2.1, hmin.2.2.2.1.symm,
      hmin.2.2.2.2.2.2.1, hmin.2.2.2.2.2.2.2.1, hmin.2.2.2.2.1, hmin.2.2.2.2.2.1,
      hmin.2.2.2.2.2.2.2.2.1, fun g hg1 hg2 hg3 A B hAB hA1 hAs hB1 hBs ↦ by
        rw [Finset.union_comm Y X]
        exact hmin.2.2.2.2.2.2.2.2.2 g hg1 hg2 hg3 A B hAB hA1 hAs hB1 hBs⟩
  obtain ⟨TX, hTXm, hTX4, ha₁T, ha₂T⟩ :=
    exists_fourTwoSet_mem_pair_of_minCounterexample hmin_symm ha12 ha₁ ha₂
  obtain ⟨TY, hTYm, hTY4, hb₁T, hb₂T⟩ :=
    exists_fourTwoSet_mem_pair_of_minCounterexample hmin hb12 hb₁ hb₂
  have hXint : 2 ≤ (X ∩ TX).card := by
    have hsub : ({a₁, a₂} : Finset (Fin n)) ⊆ X ∩ TX := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
    exact (Finset.card_pair ha12).symm.le.trans (Finset.card_le_card hsub)
  have hYint : 2 ≤ (Y ∩ TY).card := by
    have hsub : ({b₁, b₂} : Finset (Fin n)) ⊆ Y ∩ TY := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
    exact (Finset.card_pair hb12).symm.le.trans (Finset.card_le_card hsub)
  exact not_disjoint_oneSets_of_inter_fourTwoSet hmin.2.2.1 hmin.2.2.2.2.1 hmin.2.2.2.2.2.2.1
    hTXm.1 hTX4 hXint hTYm.1 hTY4 hYint hmin.2.2.2.1

/-- **Proposition `prop:minimal_counterexamples`(1) for saturated polymorphisms**
(`main.tex:673-676`, `752-753`): a saturated polymorphism covered by `4`-element `2`-sets with no
small `2`-sets has no disjoint static `1`-sets. -/
theorem no_disjoint_static_oneSets_of_saturated {n : ℕ} {f : PolLO23 n}
    (hsat : IsSaturated f) (hcov : CoveredByFourTwoSets f) (hpure : NoSmallTwoSets f)
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y) (hX1 : f X = 1) (hXstat : IsStatic f X)
    (hY1 : f Y = 1) (hYstat : IsStatic f Y) : False := by
  classical
  let HasCE (m : ℕ) : Prop :=
    ∃ (g : PolLO23 m) (A B : Finset (Fin m)),
      IsSaturated g ∧ CoveredByFourTwoSets g ∧ NoSmallTwoSets g ∧
      Disjoint A B ∧ g A = 1 ∧ IsStatic g A ∧ g B = 1 ∧ IsStatic g B
  have hex : ∃ m, HasCE m := ⟨n, f, X, Y, hsat, hcov, hpure, hXY, hX1, hXstat, hY1, hYstat⟩
  let m := Nat.find hex
  have hm : HasCE m := Nat.find_spec hex
  have hm_min : ∀ k < m, ¬ HasCE k := fun k hk ↦ Nat.find_min hex hk
  let Sizes : Finset ℕ := (Finset.univ.filter fun k : Fin (m + 1) ↦
    ∃ (g : PolLO23 m) (A B : Finset (Fin m)),
      IsSaturated g ∧ CoveredByFourTwoSets g ∧ NoSmallTwoSets g ∧
      Disjoint A B ∧ g A = 1 ∧ IsStatic g A ∧ g B = 1 ∧ IsStatic g B ∧ (A ∪ B).card = k.1).image
    Fin.val
  have hSne : Sizes.Nonempty := by
    obtain ⟨g, A, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
    have hlt : (A ∪ B).card < m + 1 := Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))
    refine ⟨(A ∪ B).card, Finset.mem_image.mpr
      ⟨⟨(A ∪ B).card, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
    exact ⟨g, A, B, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
  obtain ⟨kmax, hkmem, hkeq⟩ := Finset.mem_image.mp (Finset.max'_mem Sizes hSne)
  simp only [mem_filter, mem_univ, true_and] at hkmem
  obtain ⟨g, A, B, hgsat, hgcov, hgpure, hAB, hA1, hAstat, hB1, hBstat, hABcard⟩ := hkmem
  have hmin : IsMinCounterexample1 g A B := by
    refine ⟨hgsat, hgcov, hgpure, hAB, hA1, hAstat, hB1, hBstat,
      fun k hk g' h1 h2 h3 A' B' h4 h5 h6 h7 h8 ↦
        hm_min k hk ⟨g', A', B', h1, h2, h3, h4, h5, h6, h7, h8⟩,
      fun g' h1 h2 h3 A' B' h4 h5 h6 h7 h8 ↦ ?_⟩
    rw [hABcard, hkeq]
    have hlt : (A' ∪ B').card < m + 1 :=
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))
    refine Finset.le_max' Sizes _ (Finset.mem_image.mpr
      ⟨⟨(A' ∪ B').card, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
    exact ⟨g', A', B', h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
  have hfinish : ∀ {U V : Finset (Fin m)}, IsMinCounterexample1 g U V → U.card = 1 → False := by
    intro U V hmin' hU1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hU1
    obtain ⟨S, hS2, hS4, hxS⟩ := hmin'.2.1 x
    have hcompl2 : g ({x} ∪ V)ᶜ = 2 := by
      have hP : IsPartition3 {x} V ({x} ∪ V)ᶜ :=
        ⟨hmin'.2.2.2.1, disjoint_compl_right.mono_left subset_union_left,
          disjoint_compl_right.mono_left subset_union_right, sup_compl_eq_top⟩
      have hlo := (mem_loRel_three_iff _).mp (g.map_partition hP)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, hmin'.2.2.2.2.1, hmin'.2.2.2.2.2.2.1] at hlo
      rcases hlo with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    have hcompl4 : 4 ≤ ({x} ∪ V)ᶜ.card := hmin'.2.2.1 _ hcompl2
    have hSin_le : (({x} ∪ V)ᶜ ∩ S).card ≤ 3 := by
      have hsub : ({x} ∪ V)ᶜ ∩ S ⊆ S.erase x := by
        intro u hu
        obtain ⟨hu1, hu2⟩ := mem_inter.mp hu
        refine Finset.mem_erase.mpr ⟨fun hux ↦ ?_, hu2⟩
        exact (mem_compl.mp hu1) (mem_union_left V (hux ▸ mem_singleton_self x))
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hxS, hS4])
    have hsdiff_pos : 0 < (({x} ∪ V)ᶜ \ S).card := by
      have := Finset.card_sdiff_add_card_inter ({x} ∪ V)ᶜ S
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
    obtain ⟨hz_compl, hzS⟩ := mem_sdiff.mp hz
    have hz_notUV : z ∉ ({x} : Finset (Fin m)) ∪ V := mem_compl.mp hz_compl
    have hzx1 : g {z, x} = 1 :=
      pair_eq_one_of_singleton_and_fourTwoSet hmin'.1.1 hmin'.2.2.1 hmin'.2.2.2.2.1
        hS2 hS4 hxS hzS
    have hTg : minTwoSetUnion g = Finset.univ :=
      minTwoSetUnion_eq_univ_of_covered hmin'.2.1 hmin'.2.2.1
    have hzxstat : IsStatic g {z, x} :=
      (isStatic_iff_inter_minTwoSetUnion_nonempty hmin'.1
        (by change g {z, x} ≠ 2; rw [hzx1]; decide)).mpr
        (by rw [hTg, Finset.inter_univ]; exact ⟨x, by simp⟩)
    have hzxV : Disjoint ({z, x} : Finset (Fin m)) V := by
      refine Finset.disjoint_insert_left.mpr ⟨fun h ↦ hz_notUV (mem_union_right _ h),
        hmin'.2.2.2.1⟩
    have hle := hmin'.2.2.2.2.2.2.2.2.2 g hmin'.1 hmin'.2.1 hmin'.2.2.1 {z, x} V hzxV
      hzx1 hzxstat hmin'.2.2.2.2.2.2.1 hmin'.2.2.2.2.2.2.2.1
    have hcard_eq : ({z, x} ∪ V).card = ({x} ∪ V).card + 1 := by
      have : ({z, x} : Finset (Fin m)) ∪ V = insert z ({x} ∪ V) := by ext u; simp
      rw [this, Finset.card_insert_of_notMem hz_notUV]
    omega
  rcases singleton_of_minCounterexample hmin with hAcard | hBcard
  · exact hfinish hmin hAcard
  · have hmin_symm : IsMinCounterexample1 g B A :=
      ⟨hmin.1, hmin.2.1, hmin.2.2.1, hmin.2.2.2.1.symm,
        hmin.2.2.2.2.2.2.1, hmin.2.2.2.2.2.2.2.1, hmin.2.2.2.2.1, hmin.2.2.2.2.2.1,
        hmin.2.2.2.2.2.2.2.2.1, fun g' hg1 hg2 hg3 A' B' h4 h5 h6 h7 h8 ↦ by
          rw [Finset.union_comm B A]
          exact hmin.2.2.2.2.2.2.2.2.2 g' hg1 hg2 hg3 A' B' h4 h5 h6 h7 h8⟩
    exact hfinish hmin_symm hBcard

/-- **Proposition `prop:minimal_counterexamples`(1) (sharp repair for general `f`)**
(`main.tex:673-676`): any polymorphism covered by `4`-element `2`-sets with no small `2`-sets has
no disjoint non-empty static `1`-sets. -/
theorem no_disjoint_nonempty_static_oneSets {n : ℕ} {f : PolLO23 n}
    (hcov : CoveredByFourTwoSets f) (hpure : NoSmallTwoSets f)
    {X Y : Finset (Fin n)} (hXY : Disjoint X Y) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hX1 : f X = 1) (hXstat : IsStatic f X) (hY1 : f Y = 1) (hYstat : IsStatic f Y) : False := by
  by_cases hn6 : n ≤ 6
  · obtain ⟨t, ht, -⟩ := small_arity_recoloredProjection hn6 hpure
    have htX : t ∈ X := by
      have h := ht X hXstat; rw [hX1] at h
      by_contra hnt; simp [hnt] at h
    have htY : t ∈ Y := by
      have h := ht Y hYstat; rw [hY1] at h
      by_contra hnt; simp [hnt] at h
    exact Finset.disjoint_left.mp hXY htX htY
  · obtain ⟨g, hgpure, hgcov, hgX1, hgXstat, hgY1, hgYstat⟩ :=
      exists_saturated_disjoint_static_oneSets (by omega) hcov hpure hXY hXne hYne hX1 hY1
    exact no_disjoint_static_oneSets_of_saturated hgpure.1.1 hgcov hgpure.2 hXY hgX1 hgXstat
      hgY1 hgYstat


end Papers.arxiv_2508_14606
