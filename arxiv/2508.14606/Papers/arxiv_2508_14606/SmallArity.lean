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

public import Papers.arxiv_2508_14606.Recoloring
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Small-Arity Polymorphisms and Coordinate Merging (`Section 3.5`, Part 1)

Formalizes the coordinate-merging helper, **Lemma `lem:small_arity`**
(`small_arity_recoloredProjection`, `main.tex:657-668`), covering by `4`-element `2`-sets
(`CoveredByFourTwoSets`), and the explicit 8-ary counterexample to the literal statement of
Proposition `prop:minimal_counterexamples`(1) (`main.tex:673-676`) without non-emptiness or
saturation (`prop_minimal_counterexamples_part1_literal_counterexample`).
-/

public section

namespace Papers.arxiv_2508_14606

open Finset

/-! ### Helper: Merging Two Coordinates and Saturation under Minors -/

/-- For a saturated polymorphism `f`, any minor `f.minor π` is also saturated. -/
theorem PolLO23.minor_isSaturated {n m : ℕ} {f : PolLO23 n} (hsat : IsSaturated f)
    (π : Fin n → Fin m) : IsSaturated (f.minor π) := by
  refine ⟨fun X Y hX hXY ↦ ?_, fun X hX ↦ ?_⟩
  · rw [PolLO23.minor_apply] at hX ⊢
    exact hsat.1 _ _ hX (finPreimage_mono π hXY)
  · have hX' : IsBooleanSet f (finPreimage π X) := isBooleanSet_minor_iff.mp hX
    rw [PolLO23.minor_apply, finPreimage_compl]
    exact hsat.2 _ hX'

/-- Map `Fin (m + 1) → Fin m` merging `a` into `b` (`a ≠ b`) while acting as the inverse of
`Fin.succAbove a` on `{x | x ≠ a}`. -/
noncomputable def mergeMap {m : ℕ} (a b : Fin (m + 1)) (hab : a ≠ b) : Fin (m + 1) → Fin m :=
  fun x ↦ if hx : x = a then (Fin.exists_succAbove_eq hab.symm).choose
    else (Fin.exists_succAbove_eq hx).choose

/-- `mergeMap a b hab` maps `a.succAbove j` to `j`. -/
@[simp]
theorem mergeMap_succAbove {m : ℕ} (a b : Fin (m + 1)) (hab : a ≠ b) (j : Fin m) :
    mergeMap a b hab (a.succAbove j) = j := by
  have hne : a.succAbove j ≠ a := Fin.succAbove_ne a j
  simp only [mergeMap, hne, ↓reduceDIte]
  exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec

/-- The image of `b` under `mergeMap a b hab`. -/
noncomputable def mergeTarget {m : ℕ} (a b : Fin (m + 1)) (hab : a ≠ b) : Fin m :=
  (Fin.exists_succAbove_eq hab.symm).choose

/-- `a.succAbove (mergeTarget a b hab) = b`. -/
@[simp]
theorem succAbove_mergeTarget {m : ℕ} (a b : Fin (m + 1)) (hab : a ≠ b) :
    a.succAbove (mergeTarget a b hab) = b :=
  (Fin.exists_succAbove_eq hab.symm).choose_spec

/-- `mergeMap a b hab a = mergeTarget a b hab`. -/
@[simp]
theorem mergeMap_left {m : ℕ} (a b : Fin (m + 1)) (hab : a ≠ b) :
    mergeMap a b hab a = mergeTarget a b hab := by
  simp [mergeMap, mergeTarget]

/-- `mergeMap a b hab b = mergeTarget a b hab`. -/
@[simp]
theorem mergeMap_right {m : ℕ} (a b : Fin (m + 1)) (hab : a ≠ b) :
    mergeMap a b hab b = mergeTarget a b hab := by
  have hb := succAbove_mergeTarget a b hab
  rw [← mergeMap_succAbove a b hab (mergeTarget a b hab), hb]

/-- Preimage of a subset `W : Finset (Fin m)` under `mergeMap a b hab` when `mergeTarget ∉ W`. -/
theorem finPreimage_mergeMap_of_notMem {m : ℕ} {a b : Fin (m + 1)} (hab : a ≠ b)
    {W : Finset (Fin m)} (hW : mergeTarget a b hab ∉ W) :
    finPreimage (mergeMap a b hab) W = W.map (Fin.succAboveEmb a) := by
  ext x
  simp only [mem_finPreimage, mem_map, Fin.succAboveEmb_apply]
  constructor
  · intro hx
    by_cases hxa : x = a
    · subst hxa; rw [mergeMap_left] at hx; exact absurd hx hW
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxa
      rw [mergeMap_succAbove] at hx
      exact ⟨j, hx, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    rw [mergeMap_succAbove]; exact hj

/-- Preimage of a subset `W : Finset (Fin m)` under `mergeMap a b hab` when `mergeTarget ∈ W`. -/
theorem finPreimage_mergeMap_of_mem {m : ℕ} {a b : Fin (m + 1)} (hab : a ≠ b)
    {W : Finset (Fin m)} (hW : mergeTarget a b hab ∈ W) :
    finPreimage (mergeMap a b hab) W = insert a (W.map (Fin.succAboveEmb a)) := by
  ext x
  simp only [mem_finPreimage, mem_insert, mem_map, Fin.succAboveEmb_apply]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxa
      rw [mergeMap_succAbove] at hx
      exact Or.inr ⟨j, hx, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · rw [mergeMap_left]; exact hW
    · rw [mergeMap_succAbove]; exact hj

/-- Cardinality of `finPreimage (mergeMap a b hab) W`. -/
theorem card_finPreimage_mergeMap {m : ℕ} {a b : Fin (m + 1)} (hab : a ≠ b)
    (W : Finset (Fin m)) :
    (finPreimage (mergeMap a b hab) W).card =
      W.card + if mergeTarget a b hab ∈ W then 1 else 0 := by
  by_cases hW : mergeTarget a b hab ∈ W
  · simp only [finPreimage_mergeMap_of_mem hab hW, hW, ↓reduceIte]
    rw [Finset.card_insert_of_notMem, Finset.card_map]
    simp only [mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
    exact fun j _ ↦ Fin.succAbove_ne a j
  · simp only [finPreimage_mergeMap_of_notMem hab hW, hW, ↓reduceIte, Finset.card_map, add_zero]

/-! ### Lemma `lem:small_arity` (`main.tex:657-668`) -/

/-- When `n ≤ 6` and `f` has no small `2`-sets, every subset of size at most `3` is static. -/
theorem isStatic_of_card_le_three_of_le_six {n : ℕ} (hn : n ≤ 6) {f : PolLO23 n}
    (hf : NoSmallTwoSets f) {S : Finset (Fin n)} (hS : S.card ≤ 3) :
    IsStatic f S := by
  have hSbool : IsBooleanSet f S := hf.isBooleanSet_of_card_le_three hS
  rw [isStatic_iff_exists_booleanPartition hSbool]
  obtain ⟨A, hASc, hAcard⟩ : ∃ A ⊆ Sᶜ, A.card = min 3 Sᶜ.card :=
    Finset.exists_subset_card_eq (Nat.min_le_right 3 Sᶜ.card)
  let B := Sᶜ \ A
  have hSc : Sᶜ.card ≤ 6 := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hA3 : A.card ≤ 3 := by omega
  have hB3 : B.card ≤ 3 := by
    simp only [B, Finset.card_sdiff_of_subset hASc]; omega
  refine ⟨A, B, ⟨disjoint_compl_right.mono_right hASc,
    disjoint_compl_right.mono_right sdiff_subset, disjoint_sdiff, ?_⟩,
    hSbool, hf.isBooleanSet_of_card_le_three hA3, hf.isBooleanSet_of_card_le_three hB3⟩
  ext x
  simp only [B, mem_union, mem_sdiff, mem_compl, mem_univ, iff_true]
  by_cases hxS : x ∈ S
  · exact Or.inl (Or.inl hxS)
  · by_cases hxA : x ∈ A
    · exact Or.inl (Or.inr hxA)
    · exact Or.inr ⟨hxS, hxA⟩

/-- **Lemma `lem:small_arity`** (`main.tex:657-668`): every polymorphism of `(LO_2, LO_3)` of arity
`n ≤ 6` without small `2`-sets is a recoloured projection with a unique dictating variable. -/
theorem small_arity_recoloredProjection {n : ℕ} (hn : n ≤ 6) {f : PolLO23 n}
    (hf : NoSmallTwoSets f) :
    ∃! t : Fin n, IsRecoloredProjection f t := by
  have huniq : ∀ t₁ t₂ : Fin n, IsRecoloredProjection f t₁ → IsRecoloredProjection f t₂ →
      t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂
    have hst : IsStatic f {t₁} := isStatic_of_card_le_three_of_le_six hn hf (by simp)
    have heq : iverson t₁ {t₁} = iverson t₂ {t₁} := (h₁ {t₁} hst).symm.trans (h₂ {t₁} hst)
    by_contra hne
    have hmem : t₂ ∉ ({t₁} : Finset (Fin n)) := by simp [Ne.symm hne]
    simp [hmem] at heq
  suffices hex : ∃ t : Fin n, IsRecoloredProjection f t by
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, fun t' ht' ↦ huniq t' t ht' ht⟩
  by_cases hn3 : n ≤ 3
  · have hno2 : ∀ S : Finset (Fin n), f S ≠ 2 := fun S ↦
      hf.isBooleanSet_of_card_le_three ((Finset.card_le_univ S).trans (by simpa using hn3))
    let g : Polymorphism (loTemplate (le_refl 2)) n :=
      { toFun := fun a ↦ ⟨(f (tupleToSubset a)).1, by
          have hlt := (f (tupleToSubset a)).2
          have hne : (f (tupleToSubset a)).1 ≠ 2 := fun h2 ↦ hno2 _ (Fin.ext h2)
          omega⟩
        map_rel' := fun _ M hM ↦ by
          have hP : IsPartition3 (tupleToSubset (M 0)) (tupleToSubset (M 1))
              (tupleToSubset (M 2)) := by
            refine ⟨Finset.disjoint_left.2 ?_, Finset.disjoint_left.2 ?_,
              Finset.disjoint_left.2 ?_, Finset.eq_univ_iff_forall.2 ?_⟩
            · intro j hj0 hj1
              simp only [mem_tupleToSubset] at hj0 hj1
              rcases (mem_loRel_two_iff _).mp (hM j) with ⟨_, h1, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
                simp_all
            · intro j hj0 hj2
              simp only [mem_tupleToSubset] at hj0 hj2
              rcases (mem_loRel_two_iff _).mp (hM j) with ⟨_, _, h2⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;>
                simp_all
            · intro j hj1 hj2
              simp only [mem_tupleToSubset] at hj1 hj2
              rcases (mem_loRel_two_iff _).mp (hM j) with ⟨_, h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, h1, _⟩ <;>
                simp_all
            · intro j
              simp only [mem_union, mem_tupleToSubset]
              rcases (mem_loRel_two_iff _).mp (hM j) with ⟨h0, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2⟩
              · exact Or.inl (Or.inl h0)
              · exact Or.inl (Or.inr h1)
              · exact Or.inr h2
          have hlo := (mem_loRel_three_iff _).mp (f.map_partition hP)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, Fin.isValue] at hlo
          change (fun i : Fin 3 ↦ (⟨(f (tupleToSubset (M i))).1, _⟩ : Fin 2)) ∈ loRel 2
          rw [mem_loRel_two_iff]
          rcases hlo with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h2, _, _⟩ |
            ⟨h0, h1, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h2, h0, h1⟩
          · exact absurd h0 (hno2 _)
          · exact absurd h1 (hno2 _)
          · exact absurd h2 (hno2 _)
          · left
            exact ⟨Fin.ext (by simp [h0]), Fin.ext (by simp [h1]), Fin.ext (by simp [h2])⟩
          · right; left
            exact ⟨Fin.ext (by simp [h0]), Fin.ext (by simp [h1]), Fin.ext (by simp [h2])⟩
          · right; right
            exact ⟨Fin.ext (by simp [h0]), Fin.ext (by simp [h1]), Fin.ext (by simp [h2])⟩ }
    obtain ⟨t, ht⟩ := pol_lo2_eq_projection g
    refine ⟨t, fun S _ ↦ ?_⟩
    have hgt := ht (subsetToTuple S)
    have hval : (f S).1 = (subsetToTuple S t).1 := by
      have h := congrArg Fin.val hgt
      change (f (tupleToSubset (subsetToTuple S))).1 = (subsetToTuple S t).1 at h
      rwa [tupleToSubset_subsetToTuple] at h
    apply Fin.ext
    by_cases htS : t ∈ S <;> simp [htS] at hval ⊢ <;> omega
  · have hn4 : 4 ≤ n := by omega
    have hdisj_card : ∀ U V : Finset (Fin n), Disjoint U V → f U = 1 → f V = 1 →
        U.card + V.card ≤ n - 4 := by
      intro U V hUV hU hV
      have hP : IsPartition3 U V (U ∪ V)ᶜ :=
        ⟨hUV, disjoint_compl_right.mono_left subset_union_left,
          disjoint_compl_right.mono_left subset_union_right, sup_compl_eq_top⟩
      have hlo := (mem_loRel_three_iff _).mp (f.map_partition hP)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hU, hV] at hlo
      have hcompl2 : f (U ∪ V)ᶜ = 2 := by
        rcases hlo with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      have h4 := hf _ hcompl2
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hUV] at h4
      omega
    have hex_sing : ∃ i : Fin n, f {i} = 1 := by
      by_contra hno
      push Not at hno
      have hsing0 : ∀ i : Fin n, f {i} = 0 := fun i ↦ by
        rcases (hf.isBooleanSet_of_card_le_three (by simp : ({i} : Finset (Fin n)).card ≤
          3)).eq_zero_or_one
          with h0 | h1
        · exact h0
        · exact absurd h1 (hno i)
      have hex2 : ∃ a b : Fin n, a ≠ b ∧ f {a, b} = 1 := by
        obtain ⟨A, -, hAcard⟩ : ∃ A ⊆ (Finset.univ : Finset (Fin n)), A.card = 2 :=
          Finset.exists_subset_card_eq (by simp; omega)
        have hAc2 : 2 ≤ Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hAcard]; omega
        obtain ⟨B, hBAc, hBcard⟩ : ∃ B ⊆ Aᶜ, B.card = if n = 4 then 1 else 2 :=
          Finset.exists_subset_card_eq (by split_ifs <;> omega)
        let C : Finset (Fin n) := (A ∪ B)ᶜ
        have hAB : Disjoint A B := disjoint_compl_right.mono_right hBAc
        have hCcard : C.card = if n = 4 then 1 else n - 4 := by
          simp only [C, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hAB,
            hAcard, hBcard]
          split_ifs <;> omega
        have hBP : IsBooleanPartition f A B C :=
          ⟨⟨hAB, disjoint_compl_right.mono_left subset_union_left,
            disjoint_compl_right.mono_left subset_union_right, sup_compl_eq_top⟩,
            hf.isBooleanSet_of_card_le_three (by omega),
            hf.isBooleanSet_of_card_le_three (by split_ifs at hBcard <;> omega),
            hf.isBooleanSet_of_card_le_three (by split_ifs at hCcard <;> omega)⟩
        rcases hBP.values with ⟨hA1, _, _⟩ | ⟨_, hB1, _⟩ | ⟨_, _, hC1⟩
        · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hAcard
          exact ⟨a, b, hab, hA1⟩
        · by_cases hn4' : n = 4
          · simp only [hn4', ↓reduceIte] at hBcard
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hBcard
            exact absurd hB1 (hno x)
          · simp only [hn4', ↓reduceIte] at hBcard
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hBcard
            exact ⟨a, b, hab, hB1⟩
        · by_cases hC2 : C.card = 2
          · obtain ⟨a, b, hab, hCeq⟩ := Finset.card_eq_two.mp hC2
            exact ⟨a, b, hab, hCeq ▸ hC1⟩
          · have hC1' : C.card = 1 := by split_ifs at hCcard <;> omega
            obtain ⟨x, hCeq⟩ := Finset.card_eq_one.mp hC1'
            exact absurd (hCeq ▸ hC1) (hno x)
      obtain ⟨a, b, hab, hab1⟩ := hex2
      have hdisj_zero : ∀ {X : Finset (Fin n)} {U : Finset (Fin n)},
          U.card = 2 → f U = 1 → X.Nonempty → X.card ≤ 3 → Disjoint U X → f X = 0 := by
        intro X U hUc hU1 hXne hX3 hUX
        rcases (hf.isBooleanSet_of_card_le_three hX3).eq_zero_or_one with h0 | h1
        · exact h0
        · have hle := hdisj_card U X hUX hU1 h1
          have hpos := Finset.card_pos.mpr hXne
          omega
      have hc_ex : (({a, b} : Finset (Fin n))ᶜ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin,
          Finset.card_pair hab]; omega
      obtain ⟨c, hc⟩ := hc_ex
      simp only [mem_compl, mem_insert, mem_singleton, not_or] at hc
      obtain ⟨hca, hcb⟩ := hc
      let R : Finset (Fin n) := ({a, b, c} : Finset (Fin n))ᶜ
      have hRcard : R.card = n - 3 := by
        simp only [R, Finset.card_compl, Fintype.card_fin]
        have h3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hcb)]
          simp [hab, Ne.symm hca]
        rw [h3]
      have hR0 : f R = 0 := hdisj_zero (Finset.card_pair hab) hab1
        (Finset.card_pos.mp (by omega)) (by omega)
        (disjoint_compl_right.mono_left (by
          intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto))
      have hBP1 : IsBooleanPartition f {a, c} {b} R := by
        refine ⟨⟨?_, ?_, ?_, ?_⟩,
          hf.isBooleanSet_of_card_le_three (by rw [Finset.card_pair (Ne.symm hca)]; decide),
          hf.isBooleanSet_of_card_le_three (by simp),
          hf.isBooleanSet_of_card_le_three (by omega)⟩
        · simp [Ne.symm hab, Ne.symm hcb]
        · exact disjoint_compl_right.mono_left (by
            intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
        · exact disjoint_compl_right.mono_left (by
            intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
        · ext x; simp only [R, mem_union, mem_insert, mem_singleton, mem_compl, mem_univ, iff_true]
          tauto
      have hac1 : f {a, c} = 1 := by
        rcases hBP1.values with ⟨h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1⟩
        · exact h1
        · exact absurd h1 (hno b)
        · exact absurd (hR0.symm.trans h1) (by decide)
      obtain ⟨A, B, hAsub, hBsub, hABd, hAb, hBc, hA3, hB3, hcov⟩ :
          ∃ A B : Finset (Fin n), Disjoint {a} A ∧ Disjoint {a} B ∧ Disjoint A B ∧
            b ∈ A ∧ c ∈ B ∧ A.card ≤ 3 ∧ B.card ≤ 3 ∧ {a} ∪ A ∪ B = Finset.univ ∧
            Disjoint {a, c} A ∧ Disjoint {a, b} B := by
        by_cases hn6 : n = 6
        · obtain ⟨d, hd⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
          have hda : d ≠ a := fun h ↦ by simp [R, h] at hd
          have hdb : d ≠ b := fun h ↦ by simp [R, h] at hd
          have hdc : d ≠ c := fun h ↦ by simp [R, h] at hd
          refine ⟨{b, d}, ({a, b, d} : Finset (Fin n))ᶜ, ?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_,
            ?_⟩
          · simp [hab, Ne.symm hda]
          · exact disjoint_compl_right.mono_left (by
              intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
          · exact disjoint_compl_right.mono_left (by
              intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
          · simp [hca, hcb, Ne.symm hdc]
          · rw [Finset.card_pair (Ne.symm hdb)]; decide
          · rw [Finset.card_compl, Fintype.card_fin]
            have : ({a, b, d} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hdb)]
              simp [hab, Ne.symm hda]
            omega
          · ext x; simp only [mem_union, mem_insert, mem_singleton, mem_compl, mem_univ, iff_true]
            tauto
          · rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            simp only [mem_insert, mem_singleton] at hx₁ hx₂
            grind
          · exact disjoint_compl_right.mono_left (by
              intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
        · refine ⟨{b}, ({a, b} : Finset (Fin n))ᶜ, by simp [hab],
            disjoint_compl_right.mono_left (by intro x hx; simp_all),
            disjoint_compl_right.mono_left (by intro x hx; simp_all),
            by simp, by simp [hca, hcb], by simp,
            by rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hab]; omega, ?_,
            by simp [Ne.symm hab, Ne.symm hcb],
            disjoint_compl_right⟩
          ext x; simp only [mem_union, mem_insert, mem_singleton, mem_compl, mem_univ, iff_true]
          tauto
      have hA0 : f A = 0 := hdisj_zero (Finset.card_pair (Ne.symm hca)) hac1 ⟨b, hAb⟩ hA3 hcov.2.1
      have hB0 : f B = 0 := hdisj_zero (Finset.card_pair hab) hab1 ⟨c, hBc⟩ hB3 hcov.2.2
      have hBP2 : IsBooleanPartition f {a} A B :=
        ⟨⟨hAsub, hBsub, hABd, hcov.1⟩,
          hf.isBooleanSet_of_card_le_three (by simp),
          hf.isBooleanSet_of_card_le_three hA3,
          hf.isBooleanSet_of_card_le_three hB3⟩
      rcases hBP2.values with ⟨h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1⟩
      · exact hno a h1
      · exact absurd (hA0.symm.trans h1) (by decide)
      · exact absurd (hB0.symm.trans h1) (by decide)
    obtain ⟨i, hi1⟩ := hex_sing
    have hge2_zero : ∀ {S : Finset (Fin n)}, IsBooleanSet f S → i ∉ S → 2 ≤ S.card → f S = 0 := by
      intro S hSbool hiS hS2
      rcases hSbool.eq_zero_or_one with h0 | h1
      · exact h0
      · have hle := hdisj_card {i} S (Finset.disjoint_singleton_left.mpr hiS) hi1 h1
        simp only [Finset.card_singleton] at hle
        omega
    have hsing_zero : ∀ j : Fin n, j ≠ i → f {j} = 0 := by
      intro j hji
      rcases (hf.isBooleanSet_of_card_le_three (by simp : ({j} : Finset (Fin n)).card ≤
        3)).eq_zero_or_one
        with h0 | hj1
      · exact h0
      · by_cases hn5 : n ≤ 5
        · have hle := hdisj_card {i} {j} (Finset.disjoint_singleton.mpr hji.symm) hi1 hj1
          simp only [Finset.card_singleton] at hle
          omega
        · have hn6 : n = 6 := by omega
          have hge2_j : ∀ {S : Finset (Fin n)}, IsBooleanSet f S → j ∉ S → 2 ≤ S.card →
              f S = 0 := by
            intro S hSbool hjS hS2
            rcases hSbool.eq_zero_or_one with h0 | h1
            · exact h0
            · have hle := hdisj_card {j} S (Finset.disjoint_singleton_left.mpr hjS) hj1 h1
              simp only [Finset.card_singleton] at hle
              omega
          let R : Finset (Fin n) := ({i, j} : Finset (Fin n))ᶜ
          have hRcard : R.card = 4 := by
            simp only [R, Finset.card_compl, Fintype.card_fin, Finset.card_pair hji.symm]; omega
          obtain ⟨a, ha⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨b, hb⟩ : (R.erase a).Nonempty := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem ha]; omega)
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hbR : b ∈ R := (Finset.mem_erase.mp hb).2
          have hai : a ≠ i := fun h ↦ by simp [R, h] at ha
          have haj : a ≠ j := fun h ↦ by simp [R, h] at ha
          have hbi : b ≠ i := fun h ↦ by simp [R, h] at hbR
          have hbj : b ≠ j := fun h ↦ by simp [R, h] at hbR
          let P₁ : Finset (Fin n) := {i, a}
          let P₂ : Finset (Fin n) := {j, b}
          let P₃ : Finset (Fin n) := (P₁ ∪ P₂)ᶜ
          have hP₁c : P₁.card = 2 := Finset.card_pair hai.symm
          have hP₂c : P₂.card = 2 := Finset.card_pair hbj.symm
          have hP₁₂ : Disjoint P₁ P₂ := by
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            simp only [P₁, P₂, mem_insert, mem_singleton] at hx₁ hx₂
            grind
          have hP₃c : P₃.card = 2 := by
            simp only [P₃, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hP₁₂,
              hP₁c, hP₂c]; omega
          have hBP : IsBooleanPartition f P₁ P₂ P₃ :=
            ⟨⟨hP₁₂, disjoint_compl_right.mono_left subset_union_left,
              disjoint_compl_right.mono_left subset_union_right, sup_compl_eq_top⟩,
              hf.isBooleanSet_of_card_le_three (by omega),
              hf.isBooleanSet_of_card_le_three (by omega),
              hf.isBooleanSet_of_card_le_three (by omega)⟩
          have hP₁0 : f P₁ = 0 := hge2_j hBP.2.1 (by simp [P₁, hji, haj.symm]) (by omega)
          have hP₂0 : f P₂ = 0 := hge2_zero hBP.2.2.1 (by simp [P₂, hji.symm, hbi.symm]) (by omega)
          have hP₃0 : f P₃ = 0 := hge2_zero hBP.2.2.2 (by simp [P₃, P₁]) (by omega)
          rcases hBP.values with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
          · exact absurd (hP₁0.symm.trans h) (by decide)
          · exact absurd (hP₂0.symm.trans h) (by decide)
          · exact absurd (hP₃0.symm.trans h) (by decide)
    have hempty0 : f ∅ = 0 := by
      rcases (hf.isBooleanSet_of_card_le_three (by simp : (∅ : Finset (Fin n)).card ≤
        3)).eq_zero_or_one
        with h0 | h1
      · exact h0
      · by_cases hn4' : n = 4
        · have hle := hdisj_card ∅ {i} (Finset.disjoint_empty_left _) h1 hi1
          simp only [Finset.card_empty, Finset.card_singleton] at hle
          omega
        · obtain ⟨j, hj⟩ : ({i}ᶜ : Finset (Fin n)).Nonempty := by
            rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
            omega
          have hji : j ≠ i := by simpa using hj
          have hcompl_zero : ∀ U : Finset (Fin n), U.card ≤ 3 → Uᶜ.card ≤ 3 → f U = 0 := by
            intro U hU hUc
            have hBP : IsBooleanPartition f ∅ U Uᶜ :=
              ⟨⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _, disjoint_compl_right,
                by rw [Finset.empty_union]; exact sup_compl_eq_top⟩,
                hf.isBooleanSet_of_card_le_three (by simp),
                hf.isBooleanSet_of_card_le_three hU,
                hf.isBooleanSet_of_card_le_three hUc⟩
            rcases hBP.values with ⟨_, h0, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
            · exact h0
            · exact absurd (h1.symm.trans h0) (by decide)
            · exact absurd (h1.symm.trans h0) (by decide)
          obtain ⟨U, hUsub, hUc⟩ : ∃ U ⊆ ({i, j} : Finset (Fin n))ᶜ, U.card = 2 :=
            Finset.exists_subset_card_eq (by
              rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hji.symm]; omega)
          let V : Finset (Fin n) := (insert j U)ᶜ
          have hjU : j ∉ U := fun h ↦ by
            have := hUsub h; simp at this
          have hiU : i ∉ U := fun h ↦ by
            have := hUsub h; simp at this
          have hVcard : V.card = n - 3 := by
            simp only [V, Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hjU,
              hUc]
          have hBP : IsBooleanPartition f {j} U V :=
            ⟨⟨Finset.disjoint_singleton_left.mpr hjU,
              disjoint_compl_right.mono_left (by simp),
              disjoint_compl_right.mono_left (Finset.subset_insert j U),
              by rw [Finset.singleton_union]; exact sup_compl_eq_top⟩,
              hf.isBooleanSet_of_card_le_three (by simp),
              hf.isBooleanSet_of_card_le_three (by omega),
              hf.isBooleanSet_of_card_le_three (by omega)⟩
          have hj0 : f {j} = 0 := hsing_zero j hji
          have hU0 : f U = 0 := hge2_zero hBP.2.2.1 hiU (by omega)
          have hV0 : f V = 0 := hcompl_zero V (by omega) (by
            rw [compl_compl, Finset.card_insert_of_notMem hjU, hUc])
          rcases hBP.values with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
          · exact absurd (hj0.symm.trans h) (by decide)
          · exact absurd (hU0.symm.trans h) (by decide)
          · exact absurd (hV0.symm.trans h) (by decide)
    have hnotmem0 : ∀ {S : Finset (Fin n)}, IsBooleanSet f S → i ∉ S → f S = 0 := by
      intro S hSbool hiS
      by_cases h0 : S.card = 0
      · rw [Finset.card_eq_zero.mp h0]; exact hempty0
      · by_cases h1 : S.card = 1
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
          exact hsing_zero j (fun h ↦ hiS (h ▸ mem_singleton_self i))
        · exact hge2_zero hSbool hiS (by omega)
    refine ⟨i, fun S hSstat ↦ ?_⟩
    by_cases hiS : i ∈ S
    · rw [iverson_of_mem hiS]
      obtain ⟨Y, Z, hBP⟩ := (isStatic_iff_exists_booleanPartition hSstat.1).mp hSstat
      have hiY : i ∉ Y := Finset.disjoint_left.mp hBP.1.1 hiS
      have hiZ : i ∉ Z := Finset.disjoint_left.mp hBP.1.2.1 hiS
      have hY0 : f Y = 0 := hnotmem0 hBP.2.2.1 hiY
      have hZ0 : f Z = 0 := hnotmem0 hBP.2.2.2 hiZ
      rcases hBP.values with ⟨hS1, _, _⟩ | ⟨_, hY1, _⟩ | ⟨_, _, hZ1⟩
      · exact hS1
      · exact absurd (hY0.symm.trans hY1) (by decide)
      · exact absurd (hZ0.symm.trans hZ1) (by decide)
    · rw [iverson_of_notMem hiS]
      exact hnotmem0 hSstat.1 hiS

/-! ### Covering by `4`-Element `2`-Sets and Counterexample to `prop:minimal_counterexamples`(1) -/

/-- `[n]` is the union of `4`-element `2`-sets of `f` (`main.tex:674`). -/
@[expose]
def CoveredByFourTwoSets {n : ℕ} (f : PolLO23 n) : Prop :=
  ∀ x : Fin n, ∃ T : Finset (Fin n), f T = 2 ∧ T.card = 4 ∧ x ∈ T

/-- Negation of `CoveredByFourTwoSets`: some variable lies in no `4`-element `2`-set. -/
theorem not_coveredByFourTwoSets_iff {n : ℕ} {f : PolLO23 n} :
    ¬ CoveredByFourTwoSets f ↔
      ∃ x : Fin n, ∀ T : Finset (Fin n), f T = 2 → T.card = 4 → x ∉ T := by
  simp [CoveredByFourTwoSets]

/-- When `f` is covered by `4`-element `2`-sets and has no small `2`-sets, `T_f = Finset.univ`. -/
theorem minTwoSetUnion_eq_univ_of_covered {n : ℕ} {f : PolLO23 n}
    (hcov : CoveredByFourTwoSets f) (hf : NoSmallTwoSets f) :
    minTwoSetUnion f = Finset.univ := by
  ext x
  simp only [mem_minTwoSetUnion_iff, mem_univ, iff_true]
  obtain ⟨T, hT2, hT4, hxT⟩ := hcov x
  refine ⟨T, ⟨hT2, fun Y hYT hY2 ↦ ?_⟩, hxT⟩
  have := hf Y hY2
  have := Finset.card_lt_card hYT
  omega

/-- Underlying 8-ary function for `prop_minimal_counterexamples_part1_literal_counterexample`. -/
private def counterex8Fn (S : Finset (Fin 8)) : Fin 3 :=
  if S = ∅ then 1
  else if S = ({(1 : Fin 8)} : Finset (Fin 8))ᶜ then 0
  else if 5 ≤ S.card ∨ (S.card = 4 ∧ (0 : Fin 8) ∈ S) then 2
  else if (0 : Fin 8) ∈ S then 1
  else 0

/-- Concrete 8-ary polymorphism witnessing that the literal statement of Proposition
`prop:minimal_counterexamples`(1) (`main.tex:673-676`) fails for `X = ∅` when `f` is not assumed
saturated (or `X, Y` are not assumed non-empty): `[8]` is the union of `4`-element `2`-sets of `f`,
`f` has no small `2`-sets, yet `∅` and `{0}` are disjoint static `1`-sets of `f`. -/
theorem prop_minimal_counterexamples_part1_literal_counterexample :
    ∃ (f : PolLO23 8) (X Y : Finset (Fin 8)),
      CoveredByFourTwoSets f ∧ NoSmallTwoSets f ∧
      Disjoint X Y ∧ f X = 1 ∧ IsStatic f X ∧ f Y = 1 ∧ IsStatic f Y := by
  let V : Finset (Fin 8) := ({(1 : Fin 8)} : Finset (Fin 8))ᶜ
  have hfn_part : ∀ A B C : Finset (Fin 8), IsPartition3 A B C →
      ![counterex8Fn A, counterex8Fn B, counterex8Fn C] ∈ loRel 3 := by
    intro A B C hP
    have hsum : A.card + B.card + C.card = 8 := by
      have hAB := Finset.card_union_of_disjoint hP.1
      have hABC := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hP.2.1, hP.2.2.1⟩)
      rw [hP.2.2.2, Finset.card_univ, Fintype.card_fin] at hABC
      omega
    have hV_case : ∀ X Y Z : Finset (Fin 8), IsPartition3 X Y Z → X = V →
        ![counterex8Fn X, counterex8Fn Y, counterex8Fn Z] ∈ loRel 3 := by
      intro X Y Z hP' hXV
      subst hXV
      have hYZ : Y ∪ Z = {(1 : Fin 8)} := by
        ext a
        have hmem : a ∈ V ∪ Y ∪ Z := by rw [hP'.2.2.2]; exact mem_univ a
        simp only [V, mem_union, mem_compl, mem_singleton] at hmem ⊢
        constructor
        · rintro (haY | haZ)
          · by_contra ha1
            exact Finset.disjoint_left.mp hP'.1 (by simp [V, ha1]) haY
          · by_contra ha1
            exact Finset.disjoint_left.mp hP'.2.1 (by simp [V, ha1]) haZ
        · intro ha1; subst ha1
          rcases hmem with (h | h) | h
          · exact absurd rfl h
          · exact Or.inl h
          · exact Or.inr h
      have h1mem : (1 : Fin 8) ∈ Y ∨ (1 : Fin 8) ∈ Z := by
        have : (1 : Fin 8) ∈ Y ∪ Z := by rw [hYZ]; exact mem_singleton_self 1
        exact mem_union.mp this
      have hfnV : counterex8Fn V = 0 := by decide
      have hfn1 : counterex8Fn {(1 : Fin 8)} = 0 := by decide
      have hfnE : counterex8Fn (∅ : Finset (Fin 8)) = 1 := by decide
      rcases h1mem with h1Y | h1Z
      · have hYeq : Y = {1} := by
          ext a; constructor
          · intro ha; have : a ∈ Y ∪ Z := mem_union_left Z ha; rwa [hYZ] at this
          · intro ha; rw [mem_singleton.mp ha]; exact h1Y
        have hZeq : Z = ∅ := by
          ext a; simp only [notMem_empty, iff_false]
          intro haZ
          have ha1 : a = 1 := by
            have : a ∈ Y ∪ Z := mem_union_right Y haZ; rw [hYZ, mem_singleton] at this; exact this
          exact Finset.disjoint_left.mp hP'.2.2.1 h1Y (ha1 ▸ haZ)
        rw [mem_loRel_three_iff]; right; right; right; right; right
        simp [hYeq, hZeq, hfnV, hfn1, hfnE]
      · have hZeq : Z = {1} := by
          ext a; constructor
          · intro ha; have : a ∈ Y ∪ Z := mem_union_right Y ha; rwa [hYZ] at this
          · intro ha; rw [mem_singleton.mp ha]; exact h1Z
        have hYeq : Y = ∅ := by
          ext a; simp only [notMem_empty, iff_false]
          intro haY
          have ha1 : a = 1 := by
            have : a ∈ Y ∪ Z := mem_union_left Z haY; rw [hYZ, mem_singleton] at this; exact this
          exact Finset.disjoint_right.mp hP'.2.2.1 h1Z (ha1 ▸ haY)
        rw [mem_loRel_three_iff]; right; right; right; right; left
        simp [hYeq, hZeq, hfnV, hfn1, hfnE]
    have hcycle : ∀ {x y z : Fin 3}, ![x, y, z] ∈ loRel 3 → ![z, x, y] ∈ loRel 3 := by
      intro x y z h
      rw [mem_loRel_three_iff] at h ⊢
      revert h; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
    by_cases hAV : A = V
    · exact hV_case A B C hP hAV
    · by_cases hBV : B = V
      · have hP' : IsPartition3 B C A :=
          ⟨hP.2.2.1, hP.1.symm, hP.2.1.symm, by
            rw [← hP.2.2.2]; ext a; simp [or_comm, or_left_comm]⟩
        exact hcycle (hV_case B C A hP' hBV)
      · by_cases hCV : C = V
        · have hP' : IsPartition3 C A B :=
            ⟨hP.2.1.symm, hP.2.2.1.symm, hP.1, by
              rw [← hP.2.2.2]; ext a; simp [or_comm, or_assoc]⟩
          exact hcycle (hcycle (hV_case C A B hP' hCV))
        · have hfn_two : ∀ X : Finset (Fin 8), X ≠ V →
              (counterex8Fn X = 2 ↔ 5 ≤ X.card ∨ (X.card = 4 ∧ (0 : Fin 8) ∈ X)) := by
            intro X hXV
            unfold counterex8Fn
            by_cases hX0 : X = ∅
            · subst hX0; simp
            · simp only [V] at hXV
              simp only [hX0, hXV, ↓reduceIte]
              split_ifs with h2 h1
              · simp [h2]
              · simp [h2]
              · simp [h2]
          have hfn_bool : ∀ X : Finset (Fin 8), X ≠ ∅ → X ≠ V →
              ¬ (5 ≤ X.card ∨ (X.card = 4 ∧ (0 : Fin 8) ∈ X)) →
              counterex8Fn X = if (0 : Fin 8) ∈ X then 1 else 0 := by
            intro X h0 hV h2
            simp only [V] at hV
            simp only [counterex8Fn, h0, hV, h2, ↓reduceIte]
          have hzero : (0 : Fin 8) ∈ A ∨ (0 : Fin 8) ∈ B ∨ (0 : Fin 8) ∈ C := by
            have : (0 : Fin 8) ∈ A ∪ B ∪ C := by rw [hP.2.2.2]; exact mem_univ 0
            simp only [mem_union] at this; tauto
          by_cases hA2 : 5 ≤ A.card ∨ (A.card = 4 ∧ (0 : Fin 8) ∈ A)
          · have hB2 : ¬ (5 ≤ B.card ∨ (B.card = 4 ∧ (0 : Fin 8) ∈ B)) := by
              rintro (hB5 | ⟨hB4, h0B⟩)
              · rcases hA2 with hA5 | ⟨hA4, _⟩ <;> omega
              · rcases hA2 with hA5 | ⟨hA4, h0A⟩
                · omega
                · exact Finset.disjoint_left.mp hP.1 h0A h0B
            have hC2 : ¬ (5 ≤ C.card ∨ (C.card = 4 ∧ (0 : Fin 8) ∈ C)) := by
              rintro (hC5 | ⟨hC4, h0C⟩)
              · rcases hA2 with hA5 | ⟨hA4, _⟩ <;> omega
              · rcases hA2 with hA5 | ⟨hA4, h0A⟩
                · omega
                · exact Finset.disjoint_left.mp hP.2.1 h0A h0C
            rw [mem_loRel_three_iff]; left
            exact ⟨(hfn_two A hAV).mpr hA2, mt (hfn_two B hBV).mp hB2, mt (hfn_two C hCV).mp hC2⟩
          · by_cases hB2 : 5 ≤ B.card ∨ (B.card = 4 ∧ (0 : Fin 8) ∈ B)
            · have hC2 : ¬ (5 ≤ C.card ∨ (C.card = 4 ∧ (0 : Fin 8) ∈ C)) := by
                rintro (hC5 | ⟨hC4, h0C⟩)
                · rcases hB2 with hB5 | ⟨hB4, _⟩ <;> omega
                · rcases hB2 with hB5 | ⟨hB4, h0B⟩
                  · omega
                  · exact Finset.disjoint_left.mp hP.2.2.1 h0B h0C
              rw [mem_loRel_three_iff]; right; left
              exact ⟨(hfn_two B hBV).mpr hB2, mt (hfn_two A hAV).mp hA2, mt (hfn_two C hCV).mp hC2⟩
            · by_cases hC2 : 5 ≤ C.card ∨ (C.card = 4 ∧ (0 : Fin 8) ∈ C)
              · rw [mem_loRel_three_iff]; right; right; left
                exact ⟨(hfn_two C hCV).mpr hC2, mt (hfn_two A hAV).mp hA2,
                  mt (hfn_two B hBV).mp hB2⟩
              · have hA4 : A.card ≤ 4 := by omega
                have hB4 : B.card ≤ 4 := by omega
                have hC4 : C.card ≤ 4 := by omega
                have hAne : A ≠ ∅ := by
                  intro h; subst h; simp only [card_empty, zero_add] at hsum
                  rcases hzero with h0A | h0B | h0C
                  · simp at h0A
                  · exact hB2 (Or.inr ⟨by omega, h0B⟩)
                  · exact hC2 (Or.inr ⟨by omega, h0C⟩)
                have hBne : B ≠ ∅ := by
                  intro h; subst h; simp only [card_empty, add_zero] at hsum
                  rcases hzero with h0A | h0B | h0C
                  · exact hA2 (Or.inr ⟨by omega, h0A⟩)
                  · simp at h0B
                  · exact hC2 (Or.inr ⟨by omega, h0C⟩)
                have hCne : C ≠ ∅ := by
                  intro h; subst h; simp only [card_empty, add_zero] at hsum
                  rcases hzero with h0A | h0B | h0C
                  · exact hA2 (Or.inr ⟨by omega, h0A⟩)
                  · exact hB2 (Or.inr ⟨by omega, h0B⟩)
                  · simp at h0C
                have hfA := hfn_bool A hAne hAV hA2
                have hfB := hfn_bool B hBne hBV hB2
                have hfC := hfn_bool C hCne hCV hC2
                rcases hzero with h0A | h0B | h0C
                · have h0B : (0 : Fin 8) ∉ B := Finset.disjoint_left.mp hP.1 h0A
                  have h0C : (0 : Fin 8) ∉ C := Finset.disjoint_left.mp hP.2.1 h0A
                  rw [mem_loRel_three_iff]; right; right; right; left
                  simp [hfA, hfB, hfC, h0A, h0B, h0C]
                · have h0A : (0 : Fin 8) ∉ A := Finset.disjoint_right.mp hP.1 h0B
                  have h0C : (0 : Fin 8) ∉ C := Finset.disjoint_left.mp hP.2.2.1 h0B
                  rw [mem_loRel_three_iff]; right; right; right; right; left
                  simp [hfA, hfB, hfC, h0A, h0B, h0C]
                · have h0A : (0 : Fin 8) ∉ A := Finset.disjoint_right.mp hP.2.1 h0C
                  have h0B : (0 : Fin 8) ∉ B := Finset.disjoint_right.mp hP.2.2.1 h0C
                  rw [mem_loRel_three_iff]; right; right; right; right; right
                  simp [hfA, hfB, hfC, h0A, h0B, h0C]
  let f : PolLO23 8 := ⟨counterex8Fn, hfn_part⟩
  have hf_eq : ∀ S : Finset (Fin 8), f S = counterex8Fn S := fun _ ↦ rfl
  refine ⟨f, ∅, {0}, ?_, ?_, Finset.disjoint_empty_left _, ?_, ?_, ?_, ?_⟩
  · intro x
    fin_cases x
    · exact ⟨{0, 1, 2, 3}, by rw [hf_eq]; decide, by decide, by decide⟩
    · exact ⟨{0, 1, 2, 3}, by rw [hf_eq]; decide, by decide, by decide⟩
    · exact ⟨{0, 1, 2, 3}, by rw [hf_eq]; decide, by decide, by decide⟩
    · exact ⟨{0, 1, 2, 3}, by rw [hf_eq]; decide, by decide, by decide⟩
    · exact ⟨{0, 4, 5, 6}, by rw [hf_eq]; decide, by decide, by decide⟩
    · exact ⟨{0, 4, 5, 6}, by rw [hf_eq]; decide, by decide, by decide⟩
    · exact ⟨{0, 4, 5, 6}, by rw [hf_eq]; decide, by decide, by decide⟩
    · exact ⟨{0, 1, 2, 7}, by rw [hf_eq]; decide, by decide, by decide⟩
  · intro S hS2
    rw [hf_eq] at hS2
    unfold counterex8Fn at hS2
    split_ifs at hS2 with h0 hV hbig hmem
    · exact absurd hS2 (by decide)
    · exact absurd hS2 (by decide)
    · rcases hbig with h5 | ⟨h4, _⟩ <;> omega
    · exact absurd hS2 (by decide)
    · exact absurd hS2 (by decide)
  · rw [hf_eq]; decide
  · have hbE : IsBooleanSet f ∅ := by change f ∅ ≠ 2; rw [hf_eq]; decide
    rw [isStatic_iff_exists_booleanPartition hbE]
    exact ⟨{1}, V, ⟨by decide, by decide, by decide, by decide⟩, hbE,
      by change f {1} ≠ 2; rw [hf_eq]; decide,
      by change f V ≠ 2; rw [hf_eq]; decide⟩
  · rw [hf_eq]; decide
  · have hb0 : IsBooleanSet f {0} := by change f {0} ≠ 2; rw [hf_eq]; decide
    rw [isStatic_iff_exists_booleanPartition hb0]
    exact ⟨{1, 2, 3}, {4, 5, 6, 7}, ⟨by decide, by decide, by decide, by decide⟩, hb0,
      by change f {1, 2, 3} ≠ 2; rw [hf_eq]; decide,
      by change f {4, 5, 6, 7} ≠ 2; rw [hf_eq]; decide⟩


end Papers.arxiv_2508_14606
