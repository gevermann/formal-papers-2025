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

public import Papers.arxiv_2508_14606.MinCounterexample2
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Card

/-!
# Structural Theorem for `Pol(LO_2, LO_3)` (`Theorem thm:structure`)

Formalizes the remainder of Section 3.5 (`main.tex:832-872`) and Theorem `thm:structure`
(`main.tex:476-478`) of arXiv:2508.14606:

- **Uniqueness of dictating variable** (`unique_dictating_of_saturated_pure`) for any saturated
  polymorphism without small `2`-sets.
- **Lemma `lem:structure_4_element`** (`structure_of_saturated_covered`,
  `structure_of_coveredByFourTwoSets`, `main.tex:832-837`): Theorem `thm:structure` holds when
  `[n]` is the union of `4`-element `2`-sets.
- **Lemma `lem:induction_step`** (`structure_of_saturated`, `main.tex:841-864`): every saturated
  polymorphism of `(LO_2, LO_3)` without small `2`-sets is a recoloured projection with a unique
  dictating variable.
- **Theorem `thm:structure`** (`structure_pol_lo2_lo3`, `main.tex:476-478`, `870-872`): for any
  `n`-ary polymorphism `f` of `(LO_2, LO_3)` with no small `2`-sets, there is a unique `t : Fin n`
  such that either `n ≤ 6` and `f` is a recoloured projection with dictating variable `t`, or
  `7 ≤ n` and every pure saturation of `f` is a recoloured projection with dictating variable `t`.
-/

public section

namespace Papers.arxiv_2508_14606

open Finset

/-! ### Uniqueness of the Dictating Variable for Saturated Polymorphisms -/

/-- For a saturated polymorphism `f` with no small `2`-sets, at most one variable can be dictating
for `f`. -/
theorem unique_dictating_of_saturated_pure {n : ℕ} {f : PolLO23 n}
    (hsat : IsSaturated f) (hpure : NoSmallTwoSets f) {t₁ t₂ : Fin n}
    (h₁ : IsRecoloredProjection f t₁) (h₂ : IsRecoloredProjection f t₂) :
    t₁ = t₂ := by
  by_contra hne
  have hT7 : 7 ≤ (minTwoSetUnion f).card := seven_le_card_minTwoSetUnion hsat hpure
  have hpos : 0 < (minTwoSetUnion f \ {t₁, t₂}).card := by
    have := Finset.card_sdiff_add_card_inter (minTwoSetUnion f) {t₁, t₂}
    have : (minTwoSetUnion f ∩ {t₁, t₂}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_pair hne])
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨haT, hanot⟩ := mem_sdiff.mp ha
  have hat₂ : a ≠ t₂ := fun h ↦ hanot (by simp [h])
  have hS3 : ({t₁, a} : Finset (Fin n)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hSstat : IsStatic f {t₁, a} :=
    (isStatic_iff_inter_minTwoSetUnion_nonempty hsat (hpure.isBooleanSet_of_card_le_three hS3)).mpr
      ⟨a, mem_inter.mpr ⟨by simp, haT⟩⟩
  have heq : iverson t₁ {t₁, a} = iverson t₂ {t₁, a} :=
    (h₁ {t₁, a} hSstat).symm.trans (h₂ {t₁, a} hSstat)
  have ht₂not : t₂ ∉ ({t₁, a} : Finset (Fin n)) := by simp [Ne.symm hne, hat₂.symm]
  simp [ht₂not] at heq

/-! ### Lemma `lem:structure_4_element` (`main.tex:832-837`) -/

/-- **Lemma `lem:structure_4_element` (saturated form)** (`main.tex:832-837`): a saturated
polymorphism covered by `4`-element `2`-sets with no small `2`-sets is a recoloured projection
with a unique dictating variable. -/
theorem structure_of_saturated_covered {n : ℕ} {f : PolLO23 n}
    (hsat : IsSaturated f) (hcov : CoveredByFourTwoSets f) (hpure : NoSmallTwoSets f) :
    ∃! t : Fin n, IsRecoloredProjection f t := by
  obtain ⟨x, hx1, hxstat⟩ := exists_singleton_static_oneSet hcov hpure
  have hproj : IsRecoloredProjection f x := by
    intro S hSstat
    by_cases hxS : x ∈ S
    · rw [iverson_of_mem hxS]
      rcases hSstat.1.eq_zero_or_one with hS0 | hS1
      · exfalso
        obtain ⟨Y, Z, hBP⟩ := (isStatic_iff_exists_booleanPartition hSstat.1).mp hSstat
        rcases hBP.values with ⟨h1, _, _⟩ | ⟨_, hY1, _⟩ | ⟨_, _, hZ1⟩
        · exact absurd (hS0.symm.trans h1) (by decide)
        · have hYstat : IsStatic f Y :=
            (isStatic_iff_exists_booleanPartition hBP.2.2.1).mpr ⟨Z, S, hBP.rot⟩
          exact no_disjoint_static_oneSets_of_saturated hsat hcov hpure
            (Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hBP.1.1 hxS))
            hx1 hxstat hY1 hYstat
        · have hZstat : IsStatic f Z :=
            (isStatic_iff_exists_booleanPartition hBP.2.2.2).mpr ⟨S, Y, hBP.rot.rot⟩
          exact no_disjoint_static_oneSets_of_saturated hsat hcov hpure
            (Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hBP.1.2.1 hxS))
            hx1 hxstat hZ1 hZstat
      · exact hS1
    · rw [iverson_of_notMem hxS]
      rcases hSstat.1.eq_zero_or_one with hS0 | hS1
      · exact hS0
      · exfalso
        exact no_disjoint_static_oneSets_of_saturated hsat hcov hpure
          (Finset.disjoint_singleton_left.mpr hxS) hx1 hxstat hS1 hSstat
  exact ⟨x, hproj, fun t ht ↦ unique_dictating_of_saturated_pure hsat hpure ht hproj⟩

/-! ### Lemma `lem:induction_step` (`main.tex:841-864`) -/

/-- Number of variables of `f` not contained in any `4`-element `2`-set. -/
noncomputable def uncoveredCount {n : ℕ} (f : PolLO23 n) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : Fin n ↦
    ¬ ∃ T : Finset (Fin n), f T = 2 ∧ T.card = 4 ∧ x ∈ T).card

/-- **Lemma `lem:induction_step`** (`main.tex:841-864`): every saturated polymorphism of
`(LO_2, LO_3)` with no small `2`-sets is a recoloured projection with a unique dictating
variable. -/
theorem structure_of_saturated {n : ℕ} {f : PolLO23 n}
    (hsat : IsSaturated f) (hpure : NoSmallTwoSets f) :
    ∃! t : Fin n, IsRecoloredProjection f t := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ {n : ℕ} {f : PolLO23 n},
      IsSaturated f → NoSmallTwoSets f → uncoveredCount f ≤ m →
      ∃! t : Fin n, IsRecoloredProjection f t from
    hmain (uncoveredCount f) hsat hpure le_rfl
  intro m
  induction m with
  | zero =>
    intro n f hsat hpure h0
    have hcov : CoveredByFourTwoSets f := by
      intro x
      by_contra hno
      have hmem : x ∈ Finset.univ.filter fun y : Fin n ↦
          ¬ ∃ T : Finset (Fin n), f T = 2 ∧ T.card = 4 ∧ y ∈ T :=
        mem_filter.mpr ⟨mem_univ x, hno⟩
      have hpos : 0 < (Finset.univ.filter fun y : Fin n ↦
          ¬ ∃ T : Finset (Fin n), f T = 2 ∧ T.card = 4 ∧ y ∈ T).card :=
            Finset.card_pos.mpr ⟨x, hmem⟩
      change (Finset.univ.filter fun y : Fin n ↦
        ¬ ∃ T : Finset (Fin n), f T = 2 ∧ T.card = 4 ∧ y ∈ T).card ≤ 0 at h0
      omega
    exact structure_of_saturated_covered hsat hcov hpure
  | succ m ih =>
    intro n f hsat hpure hle
    by_cases hn6 : n ≤ 6
    · exact small_arity_recoloredProjection hn6 hpure
    · have hn7 : 7 ≤ n := by omega
      by_cases hcov : CoveredByFourTwoSets f
      · exact structure_of_saturated_covered hsat hcov hpure
      · obtain ⟨v, hv_no4⟩ := not_coveredByFourTwoSets_iff.mp hcov
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        have hk6 : 6 ≤ k := by omega
        -- For each `i : Fin k`, let `g i := f.minor (mergeMap v (v.succAbove i) ...)`
        let π (i : Fin k) : Fin (k + 1) → Fin k :=
          mergeMap v (v.succAbove i) (Fin.succAbove_ne v i).symm
        let g (i : Fin k) : PolLO23 k := f.minor (π i)
        have hmt : ∀ i : Fin k, mergeTarget v (v.succAbove i) (Fin.succAbove_ne v i).symm = i := by
          intro i
          apply Fin.succAbove_right_injective (p := v)
          exact succAbove_mergeTarget v (v.succAbove i) (Fin.succAbove_ne v i).symm
        have hgi_sat : ∀ i : Fin k, IsSaturated (g i) := fun i ↦ f.minor_isSaturated hsat (π i)
        have hgi_pure : ∀ i : Fin k, NoSmallTwoSets (g i) := by
          intro i W hW2
          simp only [g, PolLO23.minor_apply] at hW2
          have hpre4 : 4 ≤ (finPreimage (π i) W).card := hpure _ hW2
          simp only [π, card_finPreimage_mergeMap (Fin.succAbove_ne v i).symm W, hmt i] at hpre4
          by_cases hiW : i ∈ W
          · simp only [hiW, ↓reduceIte] at hpre4
            by_contra hlt
            have hW3 : W.card = 3 := by omega
            have hpre4' : (finPreimage (π i) W).card = 4 := by
              simp only [π, card_finPreimage_mergeMap _ W, hmt i, hiW, ↓reduceIte, hW3]
            have hv_mem : v ∈ finPreimage (π i) W := by
              simp only [π, mem_finPreimage, mergeMap_left, hmt i]; exact hiW
            exact hv_no4 _ hW2 hpre4' hv_mem
          · simp only [hiW, ↓reduceIte, add_zero] at hpre4
            exact hpre4
        have hgi_uncov : ∀ i : Fin k, uncoveredCount (g i) ≤ m := by
          intro i
          let Uf := Finset.univ.filter fun x : Fin (k + 1) ↦
            ¬ ∃ T : Finset (Fin (k + 1)), f T = 2 ∧ T.card = 4 ∧ x ∈ T
          let Ug := Finset.univ.filter fun j : Fin k ↦
            ¬ ∃ T : Finset (Fin k), g i T = 2 ∧ T.card = 4 ∧ j ∈ T
          have hvUf : v ∈ Uf :=
            mem_filter.mpr ⟨mem_univ v, fun ⟨T, hT2, hT4, hvT⟩ ↦ hv_no4 T hT2 hT4 hvT⟩
          have hmap_sub : Ug.map (Fin.succAboveEmb v) ⊆ Uf.erase v := by
            intro x hx
            obtain ⟨j, hjUg, rfl⟩ := mem_map.mp hx
            simp only [Fin.succAboveEmb_apply]
            refine mem_erase.mpr ⟨Fin.succAbove_ne v j, ?_⟩
            simp only [Uf, mem_filter, mem_univ, true_and]
            rintro ⟨T, hT2, hT4, hjT⟩
            have hvT : v ∉ T := fun hv ↦ hv_no4 T hT2 hT4 hv
            let T' : Finset (Fin k) := T.image (π i)
            have hpre_sub : T ⊆ finPreimage (π i) T' := fun u hu ↦
              mem_finPreimage.mpr (mem_image.mpr ⟨u, hu, rfl⟩)
            have hT'2 : g i T' = 2 := by
              simp only [g, PolLO23.minor_apply]; exact hsat.1 T _ hT2 hpre_sub
            have hinj : Set.InjOn (π i) (T : Set (Fin (k + 1))) := by
              intro u hu w hw huw
              have huv : u ≠ v := fun h ↦ hvT (h ▸ hu)
              have hwv : w ≠ v := fun h ↦ hvT (h ▸ hw)
              obtain ⟨ju, rfl⟩ := Fin.exists_succAbove_eq huv
              obtain ⟨jw, rfl⟩ := Fin.exists_succAbove_eq hwv
              simp only [π, mergeMap_succAbove] at huw
              rw [huw]
            have hT'4 : T'.card = 4 := by rw [Finset.card_image_of_injOn hinj, hT4]
            have hjT' : j ∈ T' :=
              mem_image.mpr ⟨v.succAbove j, hjT, mergeMap_succAbove v _ _ j⟩
            exact (mem_filter.mp hjUg).2 ⟨T', hT'2, hT'4, hjT'⟩
          have hcard_le : Ug.card ≤ Uf.card - 1 := by
            have h1 := Finset.card_le_card hmap_sub
            rw [Finset.card_map, Finset.card_erase_of_mem hvUf] at h1
            exact h1
          have hUf_le : Uf.card ≤ m + 1 := by simpa [uncoveredCount, Uf] using hle
          change Ug.card ≤ m
          omega
        have hih : ∀ i : Fin k, ∃! t : Fin k, IsRecoloredProjection (g i) t :=
          fun i ↦ ih (hgi_sat i) (hgi_pure i) (hgi_uncov i)
        let tOf (i : Fin k) : Fin k := (hih i).choose
        have htOf : ∀ i : Fin k, IsRecoloredProjection (g i) (tOf i) :=
          fun i ↦ (hih i).choose_spec.1
        -- Key compatibility: if `tOf i ≠ i`, then `tOf r = tOf i` for all `r ≠ tOf i`.
        have hagree : ∀ i r : Fin k, tOf i ≠ i → r ≠ tOf i → tOf r = tOf i := by
          intro i r hti hrt
          by_cases hir : i = r
          · subst hir; rfl
          · by_contra hne
            have hsmall_eq : ∀ S : Finset (Fin k), i ∉ S → r ∉ S → g i S = g r S := by
              intro S hiS hrS
              have hpre_i : finPreimage (π i) S = S.map (Fin.succAboveEmb v) :=
                finPreimage_mergeMap_of_notMem _ (by rwa [hmt i])
              have hpre_r : finPreimage (π r) S = S.map (Fin.succAboveEmb v) :=
                finPreimage_mergeMap_of_notMem _ (by rwa [hmt r])
              simp only [g, PolLO23.minor_apply, hpre_i, hpre_r]
            by_cases hk6' : k ≤ 6
            · have hSstat_i : IsStatic (g i) {tOf i} :=
                isStatic_of_card_le_three_of_le_six hk6' (hgi_pure i) (by simp)
              have hSstat_r : IsStatic (g r) {tOf i} :=
                isStatic_of_card_le_three_of_le_six hk6' (hgi_pure r) (by simp)
              have heq := hsmall_eq {tOf i} (by simp [hti.symm]) (by simp [hrt])
              rw [htOf i {tOf i} hSstat_i, htOf r {tOf i} hSstat_r] at heq
              have hnt : tOf r ∉ ({tOf i} : Finset (Fin k)) := by simp [hne]
              simp [hnt] at heq
            · have hTi7 : 7 ≤ (minTwoSetUnion (g i)).card :=
                seven_le_card_minTwoSetUnion (hgi_sat i) (hgi_pure i)
              have hTr7 : 7 ≤ (minTwoSetUnion (g r)).card :=
                seven_le_card_minTwoSetUnion (hgi_sat r) (hgi_pure r)
              have hforb3 : ({i, r, tOf r} : Finset (Fin k)).card ≤ 3 :=
                (Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
              have ha_pos : 0 < (minTwoSetUnion (g i) \ {i, r, tOf r}).card := by
                have := Finset.card_sdiff_add_card_inter (minTwoSetUnion (g i)) {i, r, tOf r}
                have : (minTwoSetUnion (g i) ∩ {i, r, tOf r}).card ≤ 3 :=
                  (Finset.card_le_card Finset.inter_subset_right).trans hforb3
                omega
              have hb_pos : 0 < (minTwoSetUnion (g r) \ {i, r, tOf r}).card := by
                have := Finset.card_sdiff_add_card_inter (minTwoSetUnion (g r)) {i, r, tOf r}
                have : (minTwoSetUnion (g r) ∩ {i, r, tOf r}).card ≤ 3 :=
                  (Finset.card_le_card Finset.inter_subset_right).trans hforb3
                omega
              obtain ⟨a, ha⟩ := Finset.card_pos.mp ha_pos
              obtain ⟨b, hb⟩ := Finset.card_pos.mp hb_pos
              obtain ⟨haTi, ha_not⟩ := mem_sdiff.mp ha
              obtain ⟨hbTr, hb_not⟩ := mem_sdiff.mp hb
              let S : Finset (Fin k) := {tOf i, a, b}
              have hS3 : S.card ≤ 3 :=
                (Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
              have hiS : i ∉ S := by
                simp only [S, mem_insert, mem_singleton, not_or]
                exact ⟨hti.symm, fun h ↦ ha_not (by simp [h]), fun h ↦ hb_not (by simp [h])⟩
              have hrS : r ∉ S := by
                simp only [S, mem_insert, mem_singleton, not_or]
                exact ⟨hrt, fun h ↦ ha_not (by simp [h]), fun h ↦ hb_not (by simp [h])⟩
              have htrS : tOf r ∉ S := by
                simp only [S, mem_insert, mem_singleton, not_or]
                exact ⟨hne, fun h ↦ ha_not (by simp [h]), fun h ↦ hb_not (by simp [h])⟩
              have hSstat_i : IsStatic (g i) S :=
                (isStatic_iff_inter_minTwoSetUnion_nonempty (hgi_sat i)
                  ((hgi_pure i).isBooleanSet_of_card_le_three hS3)).mpr
                  ⟨a, mem_inter.mpr ⟨by simp [S], haTi⟩⟩
              have hSstat_r : IsStatic (g r) S :=
                (isStatic_iff_inter_minTwoSetUnion_nonempty (hgi_sat r)
                  ((hgi_pure r).isBooleanSet_of_card_le_three hS3)).mpr
                  ⟨b, mem_inter.mpr ⟨by simp [S], hbTr⟩⟩
              have heq := hsmall_eq S hiS hrS
              rw [htOf i S hSstat_i, htOf r S hSstat_r] at heq
              have htiS : tOf i ∈ S := by simp [S]
              simp [htiS, htrS] at heq
        -- Either `∀ i, tOf i = i`, or `∃ t₀, ∀ i, tOf i = t₀`.
        have hdich : (∀ i : Fin k, tOf i = i) ∨ (∃ t₀ : Fin k, ∀ i : Fin k, tOf i = t₀) := by
          by_cases hall : ∀ i : Fin k, tOf i = i
          · exact Or.inl hall
          · push Not at hall
            obtain ⟨i, hti⟩ := hall
            refine Or.inr ⟨tOf i, fun r ↦ ?_⟩
            by_cases hrt : r = tOf i
            · subst hrt
              by_contra hne
              have hs_pos : 0 < (({tOf i, tOf (tOf i)} : Finset (Fin k))ᶜ).card := by
                rw [Finset.card_compl, Fintype.card_fin]
                have := Finset.card_insert_le (tOf i) {tOf (tOf i)}
                simp only [Finset.card_singleton] at this
                omega
              obtain ⟨s, hs⟩ := Finset.card_pos.mp hs_pos
              simp only [mem_compl, mem_insert, mem_singleton, not_or] at hs
              have hsi := hagree i s hti hs.1
              have hst := hagree (tOf i) s hne hs.2
              exact hne (hst.symm.trans hsi)
            · exact hagree i r hti hrt
        -- Define candidate dictating variable `t : Fin (k + 1)`
        let t : Fin (k + 1) :=
          if h : ∀ i : Fin k, tOf i = i then v
          else v.succAbove (hdich.resolve_left h).choose
        have ht_spec : ∀ (i : Fin k) (S : Finset (Fin (k + 1))),
            (v.succAbove i ∈ S ↔ v ∈ S) →
            (tOf i ∈ S.image (π i) ↔ t ∈ S) := by
          intro i S hiff
          have hpre : finPreimage (π i) (S.image (π i)) = S := by
            ext u
            simp only [mem_finPreimage, mem_image]
            constructor
            · rintro ⟨w, hwS, hwπ⟩
              rcases eq_or_ne v u with rfl | hvu
              · rcases eq_or_ne v w with rfl | hvw
                · exact hwS
                · obtain ⟨jw, rfl⟩ := Fin.exists_succAbove_eq hvw.symm
                  simp only [π, mergeMap_left, mergeMap_succAbove, hmt i] at hwπ
                  exact hiff.mp (hwπ ▸ hwS)
              · obtain ⟨ju, rfl⟩ := Fin.exists_succAbove_eq hvu.symm
                rcases eq_or_ne v w with rfl | hvw
                · simp only [π, mergeMap_left, mergeMap_succAbove, hmt i] at hwπ
                  rw [← hwπ]
                  exact hiff.mpr hwS
                · obtain ⟨jw, rfl⟩ := Fin.exists_succAbove_eq hvw.symm
                  simp only [π, mergeMap_succAbove] at hwπ
                  exact hwπ ▸ hwS
            · intro huS; exact ⟨u, huS, rfl⟩
          by_cases hall : ∀ j : Fin k, tOf j = j
          · have ht_eq : t = v := by simp only [t]; split_ifs; rfl
            rw [hall i, ht_eq]
            have : v ∈ finPreimage (π i) (S.image (π i)) ↔ v ∈ S := by rw [hpre]
            rw [← this, mem_finPreimage]
            simp [π, hmt i]
          · have ht_eq : t = v.succAbove (hdich.resolve_left hall).choose := by
              simp only [t]; split_ifs; rfl
            rw [ht_eq]
            set t₀ := (hdich.resolve_left hall).choose
            have ht₀ : tOf i = t₀ := (hdich.resolve_left hall).choose_spec i
            rw [ht₀]
            have : v.succAbove t₀ ∈ finPreimage (π i) (S.image (π i)) ↔ v.succAbove t₀ ∈ S := by
              rw [hpre]
            rw [← this, mem_finPreimage]
            simp [π]
        -- Case 1: `f S₀ = iverson t S₀` for any boolean partition `(S₀, S₁, S₂)` with no part `{v}`
        have hcase1 : ∀ S₀ S₁ S₂ : Finset (Fin (k + 1)),
            IsBooleanPartition f S₀ S₁ S₂ → S₀ ≠ {v} → S₁ ≠ {v} → S₂ ≠ {v} →
            f S₀ = iverson t S₀ ∧ f S₁ = iverson t S₁ ∧ f S₂ = iverson t S₂ := by
          intro S₀ S₁ S₂ hBP h0v h1v h2v
          have hv_mem : v ∈ S₀ ∨ v ∈ S₁ ∨ v ∈ S₂ := by
            have : v ∈ S₀ ∪ S₁ ∪ S₂ := by rw [hBP.1.2.2.2]; exact mem_univ v
            simp only [mem_union] at this; tauto
          have hex_i : ∃ i : Fin k,
              (v.succAbove i ∈ S₀ ↔ v ∈ S₀) ∧
              (v.succAbove i ∈ S₁ ↔ v ∈ S₁) ∧
              (v.succAbove i ∈ S₂ ↔ v ∈ S₂) := by
            rcases hv_mem with hv0 | hv1 | hv2
            · have hv1 : v ∉ S₁ := Finset.disjoint_left.mp hBP.1.1 hv0
              have hv2 : v ∉ S₂ := Finset.disjoint_left.mp hBP.1.2.1 hv0
              have hne : (S₀.erase v).Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty] at hempty
                apply h0v; ext u
                simp only [mem_singleton]
                constructor
                · intro hu
                  by_contra huv
                  have : u ∈ S₀.erase v := mem_erase.mpr ⟨huv, hu⟩
                  rw [hempty] at this; exact notMem_empty u this
                · rintro rfl; exact hv0
              obtain ⟨w, hw⟩ := hne
              obtain ⟨hwv, hw0⟩ := mem_erase.mp hw
              obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hwv
              refine ⟨i, ⟨fun _ ↦ hv0, fun _ ↦ hw0⟩,
                ⟨fun h ↦ absurd h (Finset.disjoint_left.mp hBP.1.1 hw0), fun h ↦ absurd h hv1⟩,
                ⟨fun h ↦ absurd h (Finset.disjoint_left.mp hBP.1.2.1 hw0), fun h ↦ absurd h hv2⟩⟩
            · have hv0 : v ∉ S₀ := Finset.disjoint_right.mp hBP.1.1 hv1
              have hv2 : v ∉ S₂ := Finset.disjoint_left.mp hBP.1.2.2.1 hv1
              have hne : (S₁.erase v).Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty] at hempty
                apply h1v; ext u
                simp only [mem_singleton]
                constructor
                · intro hu
                  by_contra huv
                  have : u ∈ S₁.erase v := mem_erase.mpr ⟨huv, hu⟩
                  rw [hempty] at this; exact notMem_empty u this
                · rintro rfl; exact hv1
              obtain ⟨w, hw⟩ := hne
              obtain ⟨hwv, hw1⟩ := mem_erase.mp hw
              obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hwv
              refine ⟨i,
                ⟨fun h ↦ absurd h (Finset.disjoint_right.mp hBP.1.1 hw1), fun h ↦ absurd h hv0⟩,
                ⟨fun _ ↦ hv1, fun _ ↦ hw1⟩,
                ⟨fun h ↦ absurd h (Finset.disjoint_left.mp hBP.1.2.2.1 hw1), fun h ↦ absurd h hv2⟩⟩
            · have hv0 : v ∉ S₀ := Finset.disjoint_right.mp hBP.1.2.1 hv2
              have hv1 : v ∉ S₁ := Finset.disjoint_right.mp hBP.1.2.2.1 hv2
              have hne : (S₂.erase v).Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty] at hempty
                apply h2v; ext u
                simp only [mem_singleton]
                constructor
                · intro hu
                  by_contra huv
                  have : u ∈ S₂.erase v := mem_erase.mpr ⟨huv, hu⟩
                  rw [hempty] at this; exact notMem_empty u this
                · rintro rfl; exact hv2
              obtain ⟨w, hw⟩ := hne
              obtain ⟨hwv, hw2⟩ := mem_erase.mp hw
              obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hwv
              refine ⟨i,
                ⟨fun h ↦ absurd h (Finset.disjoint_right.mp hBP.1.2.1 hw2), fun h ↦ absurd h hv0⟩,
                ⟨fun h ↦ absurd h (Finset.disjoint_right.mp hBP.1.2.2.1 hw2), fun h ↦ absurd h hv1⟩,
                ⟨fun _ ↦ hv2, fun _ ↦ hw2⟩⟩
          obtain ⟨i, hi0, hi1, hi2⟩ := hex_i
          have hpre_eq : ∀ S : Finset (Fin (k + 1)),
              (v.succAbove i ∈ S ↔ v ∈ S) → finPreimage (π i) (S.image (π i)) = S := by
            intro S hiff
            ext u; simp only [mem_finPreimage, mem_image]
            constructor
            · rintro ⟨w, hwS, hwπ⟩
              rcases eq_or_ne v u with rfl | hvu
              · rcases eq_or_ne v w with rfl | hvw
                · exact hwS
                · obtain ⟨jw, rfl⟩ := Fin.exists_succAbove_eq hvw.symm
                  simp only [π, mergeMap_left, mergeMap_succAbove, hmt i] at hwπ
                  exact hiff.mp (hwπ ▸ hwS)
              · obtain ⟨ju, rfl⟩ := Fin.exists_succAbove_eq hvu.symm
                rcases eq_or_ne v w with rfl | hvw
                · simp only [π, mergeMap_left, mergeMap_succAbove, hmt i] at hwπ
                  rw [← hwπ]
                  exact hiff.mpr hwS
                · obtain ⟨jw, rfl⟩ := Fin.exists_succAbove_eq hvw.symm
                  simp only [π, mergeMap_succAbove] at hwπ
                  exact hwπ ▸ hwS
            · intro huS; exact ⟨u, huS, rfl⟩
          have hdisj_img : ∀ {A B : Finset (Fin (k + 1))},
              Disjoint A B → (v.succAbove i ∈ A ↔ v ∈ A) → (v.succAbove i ∈ B ↔ v ∈ B) →
              Disjoint (A.image (π i)) (B.image (π i)) := by
            intro A B hAB hA hB
            rw [Finset.disjoint_left]
            intro j hjA hjB
            obtain ⟨u, huA, rfl⟩ := mem_image.mp hjA
            have huB : u ∈ finPreimage (π i) (B.image (π i)) := mem_finPreimage.mpr hjB
            rw [hpre_eq B hB] at huB
            exact Finset.disjoint_left.mp hAB huA huB
          have hBPg : IsBooleanPartition (g i) (S₀.image (π i)) (S₁.image (π i)) (S₂.image (π i))
            := by
            refine ⟨⟨hdisj_img hBP.1.1 hi0 hi1, hdisj_img hBP.1.2.1 hi0 hi2,
              hdisj_img hBP.1.2.2.1 hi1 hi2, ?_⟩, ?_, ?_, ?_⟩
            · rw [← Finset.image_union, ← Finset.image_union, hBP.1.2.2.2]
              ext j; simp only [mem_image, mem_univ, true_and, iff_true]
              exact ⟨v.succAbove j, mergeMap_succAbove v _ _ j⟩
            · change IsBooleanSet (f.minor (π i)) _; rw [isBooleanSet_minor_iff, hpre_eq S₀ hi0]
              exact hBP.2.1
            · change IsBooleanSet (f.minor (π i)) _; rw [isBooleanSet_minor_iff, hpre_eq S₁ hi1]
              exact hBP.2.2.1
            · change IsBooleanSet (f.minor (π i)) _; rw [isBooleanSet_minor_iff, hpre_eq S₂ hi2]
              exact hBP.2.2.2
          have hst0 : IsStatic (g i) (S₀.image (π i)) :=
            (isStatic_iff_exists_booleanPartition hBPg.2.1).mpr ⟨_, _, hBPg⟩
          have hst1 : IsStatic (g i) (S₁.image (π i)) :=
            (isStatic_iff_exists_booleanPartition hBPg.2.2.1).mpr ⟨_, _, hBPg.rot⟩
          have hst2 : IsStatic (g i) (S₂.image (π i)) :=
            (isStatic_iff_exists_booleanPartition hBPg.2.2.2).mpr ⟨_, _, hBPg.rot.rot⟩
          refine ⟨?_, ?_, ?_⟩
          · have h := htOf i _ hst0
            simp only [g, PolLO23.minor_apply, hpre_eq S₀ hi0] at h
            simpa [iverson_eq_ite, ht_spec i S₀ hi0] using h
          · have h := htOf i _ hst1
            simp only [g, PolLO23.minor_apply, hpre_eq S₁ hi1] at h
            simpa [iverson_eq_ite, ht_spec i S₁ hi1] using h
          · have h := htOf i _ hst2
            simp only [g, PolLO23.minor_apply, hpre_eq S₂ hi2] at h
            simpa [iverson_eq_ite, ht_spec i S₂ hi2] using h
        -- Case 2: `S₀ ≠ {v}` (allowing `S₁ = {v}` or `S₂ = {v}`)
        have hcase2 : ∀ S₀ S₁ S₂ : Finset (Fin (k + 1)),
            IsBooleanPartition f S₀ S₁ S₂ → S₀ ≠ {v} → f S₀ = iverson t S₀ := by
          intro S₀ S₁ S₂ hBP h0v
          by_cases h1v : S₁ = {v}
          · subst h1v
            have h2ne : S₂.Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              have hS0eq : S₀ = ({v} : Finset (Fin (k + 1)))ᶜ := by
                ext u
                have hcov := hBP.1.2.2.2
                rw [hempty, Finset.union_empty] at hcov
                simp only [mem_compl, mem_singleton]
                constructor
                · intro hu h'; exact Finset.disjoint_left.mp hBP.1.1 hu (h' ▸ mem_singleton_self v)
                · intro huv
                  have : u ∈ S₀ ∪ {v} := by rw [hcov]; exact mem_univ u
                  exact (mem_union.mp this).resolve_right (by simpa using huv)
              exact hBP.2.1 (hS0eq ▸ hsat.2 {v} hBP.2.2.1)
            obtain ⟨a, ha2⟩ := h2ne
            have hav : a ≠ v :=
              fun h ↦ Finset.disjoint_left.mp hBP.1.2.2.1 (mem_singleton_self v) (h ▸ ha2)
            have ha0 : a ∉ S₀ := Finset.disjoint_right.mp hBP.1.2.1 ha2
            have hBP' : IsBooleanPartition f S₀ {a, v} (S₂.erase a) := by
              refine ⟨⟨Finset.disjoint_insert_right.mpr ⟨ha0, hBP.1.1⟩,
                hBP.1.2.1.mono_right (Finset.erase_subset a S₂),
                Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase a S₂,
                  hBP.1.2.2.1.mono_right (Finset.erase_subset a S₂)⟩, ?_⟩,
                hBP.2.1, hpure.isBooleanSet_of_card_le_three (by rw [Finset.card_pair hav]; decide),
                fun h2 ↦ hBP.2.2.2 (hsat.1 _ _ h2 (Finset.erase_subset a S₂))⟩
              ext u
              have hcov : u ∈ S₀ ∪ {v} ∪ S₂ := by rw [hBP.1.2.2.2]; exact mem_univ u
              simp only [mem_union, mem_insert, mem_singleton, mem_erase, mem_univ,
                iff_true] at hcov ⊢
              by_cases hua : u = a <;> tauto
            have hne_av : ({a, v} : Finset (Fin (k + 1))) ≠ {v} := fun h ↦ by
              have : a ∈ ({v} : Finset (Fin (k + 1))) := h ▸ mem_insert_self a {v}
              exact hav (mem_singleton.mp this)
            have hne_s2 : S₂.erase a ≠ {v} := fun h ↦ by
              have : v ∈ S₂ := Finset.erase_subset a S₂ (h ▸ mem_singleton_self v)
              exact Finset.disjoint_left.mp hBP.1.2.2.1 (mem_singleton_self v) this
            exact (hcase1 S₀ {a, v} (S₂.erase a) hBP' h0v hne_av hne_s2).1
          · by_cases h2v : S₂ = {v}
            · have hBP_swap : IsBooleanPartition f S₀ S₂ S₁ :=
                ⟨⟨hBP.1.2.1, hBP.1.1, hBP.1.2.2.1.symm, by
                    rw [← hBP.1.2.2.2]; ext u; simp only [mem_union]; tauto⟩,
                  hBP.2.1, hBP.2.2.2, hBP.2.2.1⟩
              subst h2v
              have h1ne : S₁.Nonempty := by
                by_contra hempty
                rw [Finset.not_nonempty_iff_eq_empty] at hempty
                have hS0eq : S₀ = ({v} : Finset (Fin (k + 1)))ᶜ := by
                  ext u
                  have hcov := hBP_swap.1.2.2.2
                  rw [hempty, Finset.union_empty] at hcov
                  simp only [mem_compl, mem_singleton]
                  constructor
                  · intro hu h'
                    exact Finset.disjoint_left.mp hBP_swap.1.1 hu (h' ▸ mem_singleton_self v)
                  · intro huv
                    have : u ∈ S₀ ∪ {v} := by rw [hcov]; exact mem_univ u
                    exact (mem_union.mp this).resolve_right (by simpa using huv)
                exact hBP_swap.2.1 (hS0eq ▸ hsat.2 {v} hBP_swap.2.2.1)
              obtain ⟨a, ha1⟩ := h1ne
              have hav : a ≠ v := fun h ↦
                Finset.disjoint_left.mp hBP_swap.1.2.2.1 (mem_singleton_self v) (h ▸ ha1)
              have ha0 : a ∉ S₀ := Finset.disjoint_right.mp hBP_swap.1.2.1 ha1
              have hBP' : IsBooleanPartition f S₀ {a, v} (S₁.erase a) := by
                refine ⟨⟨Finset.disjoint_insert_right.mpr ⟨ha0, hBP_swap.1.1⟩,
                  hBP_swap.1.2.1.mono_right (Finset.erase_subset a S₁),
                  Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase a S₁,
                    hBP_swap.1.2.2.1.mono_right (Finset.erase_subset a S₁)⟩, ?_⟩,
                  hBP_swap.2.1,
                  hpure.isBooleanSet_of_card_le_three (by rw [Finset.card_pair hav]; decide),
                  fun h2 ↦ hBP_swap.2.2.2 (hsat.1 _ _ h2 (Finset.erase_subset a S₁))⟩
                ext u
                have hcov : u ∈ S₀ ∪ {v} ∪ S₁ := by rw [hBP_swap.1.2.2.2]; exact mem_univ u
                simp only [mem_union, mem_insert, mem_singleton, mem_erase, mem_univ,
                  iff_true] at hcov ⊢
                by_cases hua : u = a <;> tauto
              have hne_av : ({a, v} : Finset (Fin (k + 1))) ≠ {v} := fun h ↦ by
                have : a ∈ ({v} : Finset (Fin (k + 1))) := h ▸ mem_insert_self a {v}
                exact hav (mem_singleton.mp this)
              have hne_s1 : S₁.erase a ≠ {v} := fun h ↦ by
                have : v ∈ S₁ := Finset.erase_subset a S₁ (h ▸ mem_singleton_self v)
                exact Finset.disjoint_left.mp hBP_swap.1.2.2.1 (mem_singleton_self v) this
              exact (hcase1 S₀ {a, v} (S₁.erase a) hBP' h0v hne_av hne_s1).1
            · exact (hcase1 S₀ S₁ S₂ hBP h0v h1v h2v).1
        -- Put all cases together for `IsRecoloredProjection f t`
        have hproj : IsRecoloredProjection f t := by
          intro S₀ hS₀stat
          obtain ⟨S₁, S₂, hBP⟩ := (isStatic_iff_exists_booleanPartition hS₀stat.1).mp hS₀stat
          by_cases h0v : S₀ = {v}
          · have h1v : S₁ ≠ {v} := fun h ↦
              Finset.disjoint_left.mp hBP.1.1 (h0v ▸ mem_singleton_self v)
                (h ▸ mem_singleton_self v)
            have h2v : S₂ ≠ {v} := fun h ↦
              Finset.disjoint_left.mp hBP.1.2.1 (h0v ▸ mem_singleton_self v)
                (h ▸ mem_singleton_self v)
            have hf1 : f S₁ = iverson t S₁ := hcase2 S₁ S₂ S₀ hBP.rot h1v
            have hf2 : f S₂ = iverson t S₂ := hcase2 S₂ S₀ S₁ hBP.rot.rot h2v
            have ht_in : t ∈ S₀ ∨ t ∈ S₁ ∨ t ∈ S₂ := by
              have : t ∈ S₀ ∪ S₁ ∪ S₂ := by rw [hBP.1.2.2.2]; exact mem_univ t
              simp only [mem_union] at this; tauto
            rcases ht_in with ht0 | ht1 | ht2
            · have ht1 : t ∉ S₁ := Finset.disjoint_left.mp hBP.1.1 ht0
              have ht2 : t ∉ S₂ := Finset.disjoint_left.mp hBP.1.2.1 ht0
              rw [iverson_of_notMem ht1] at hf1
              rw [iverson_of_notMem ht2] at hf2
              rw [iverson_of_mem ht0]
              rcases hBP.values with ⟨h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1⟩
              · exact h1
              · exact absurd (hf1.symm.trans h1) (by decide)
              · exact absurd (hf2.symm.trans h1) (by decide)
            · have ht0 : t ∉ S₀ := Finset.disjoint_right.mp hBP.1.1 ht1
              rw [iverson_of_mem ht1] at hf1
              rw [iverson_of_notMem ht0]
              rcases hBP.values with ⟨_, h0, _⟩ | ⟨h0, _, _⟩ | ⟨_, h0, _⟩
              · exact absurd (hf1.symm.trans h0) (by decide)
              · exact h0
              · exact absurd (hf1.symm.trans h0) (by decide)
            · have ht0 : t ∉ S₀ := Finset.disjoint_right.mp hBP.1.2.1 ht2
              rw [iverson_of_mem ht2] at hf2
              rw [iverson_of_notMem ht0]
              rcases hBP.values with ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨h0, _, _⟩
              · exact absurd (hf2.symm.trans h0) (by decide)
              · exact absurd (hf2.symm.trans h0) (by decide)
              · exact h0
          · exact hcase2 S₀ S₁ S₂ hBP h0v
        exact ⟨t, hproj, fun t' ht' ↦ unique_dictating_of_saturated_pure hsat hpure ht' hproj⟩

/-! ### Theorem `thm:structure` (`main.tex:476-478`, `870-872`) -/

/-- **Theorem `thm:structure`** (`main.tex:476-478`, proof `main.tex:870-872`):
for any `n`-ary polymorphism `f` of `(LO_2, LO_3)` with no small `2`-sets, there exists a unique
`t : Fin n` such that:
- if `n ≤ 6`, then `f` is a recoloured projection with dictating variable `t`;
- if `7 ≤ n`, then every pure saturation of `f` is a recoloured projection with dictating
  variable `t`. -/
theorem structure_pol_lo2_lo3 {n : ℕ} {f : PolLO23 n} (hf : NoSmallTwoSets f) :
    ∃! t : Fin n,
      (n ≤ 6 ∧ IsRecoloredProjection f t) ∨
      (7 ≤ n ∧ ∀ g : PolLO23 n, IsPureSaturation f g → IsRecoloredProjection g t) := by
  by_cases hn6 : n ≤ 6
  · obtain ⟨t, ht, huniq⟩ := small_arity_recoloredProjection hn6 hf
    refine ⟨t, Or.inl ⟨hn6, ht⟩, fun t' ht' ↦ ?_⟩
    rcases ht' with ⟨_, h⟩ | ⟨h7, _⟩
    · exact huniq t' h
    · omega
  · have hn7 : 7 ≤ n := by omega
    obtain ⟨g₀, hg₀⟩ := exists_pureSaturation hn7 hf
    obtain ⟨t, ht, _⟩ := structure_of_saturated hg₀.1.1 hg₀.2
    have hall : ∀ g : PolLO23 n, IsPureSaturation f g → IsRecoloredProjection g t := by
      intro g hg
      obtain ⟨t', ht', _⟩ := structure_of_saturated hg.1.1 hg.2
      suffices heq : t' = t by exact heq ▸ ht'
      by_contra hne
      have hT0 : 7 ≤ (minTwoSetUnion g₀).card := seven_le_card_minTwoSetUnion hg₀.1.1 hg₀.2
      have hTg : 7 ≤ (minTwoSetUnion g).card := seven_le_card_minTwoSetUnion hg.1.1 hg.2
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by
        have := Finset.pred_card_le_card_erase (s := minTwoSetUnion g₀) (a := t')
        omega : 0 < ((minTwoSetUnion g₀).erase t').card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
        have := Finset.pred_card_le_card_erase (s := minTwoSetUnion g) (a := t')
        omega : 0 < ((minTwoSetUnion g).erase t').card)
      obtain ⟨hat', haT0⟩ := mem_erase.mp ha
      obtain ⟨hbt', hbTg⟩ := mem_erase.mp hb
      let S : Finset (Fin n) := {t, a, b}
      have hS3 : S.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      have hSbool0 : IsBooleanSet g₀ S := hg₀.2.isBooleanSet_of_card_le_three hS3
      have hSboolg : IsBooleanSet g S := hg.2.isBooleanSet_of_card_le_three hS3
      have hSstat0 : IsStatic g₀ S :=
        (isStatic_iff_inter_minTwoSetUnion_nonempty hg₀.1.1 hSbool0).mpr
          ⟨a, mem_inter.mpr ⟨by simp [S], haT0⟩⟩
      have hSstatg : IsStatic g S :=
        (isStatic_iff_inter_minTwoSetUnion_nonempty hg.1.1 hSboolg).mpr
          ⟨b, mem_inter.mpr ⟨by simp [S], hbTg⟩⟩
      have heq0 : g₀ S = f S := (isSaturation_iff.mp hg₀.1).2.2 S hSbool0
      have heqg : g S = f S := (isSaturation_iff.mp hg.1).2.2 S hSboolg
      have hval : iverson t S = iverson t' S := by
        rw [← ht S hSstat0, ← ht' S hSstatg, heq0, heqg]
      have htS : t ∈ S := by simp [S]
      have ht'S : t' ∉ S := by
        simp only [S, mem_insert, mem_singleton, not_or]
        exact ⟨hne, hat'.symm, hbt'.symm⟩
      simp [htS, ht'S] at hval
    refine ⟨t, Or.inr ⟨hn7, hall⟩, fun t' ht' ↦ ?_⟩
    rcases ht' with ⟨h6, _⟩ | ⟨_, hall'⟩
    · omega
    · exact unique_dictating_of_saturated_pure hg₀.1.1 hg₀.2 (hall' g₀ hg₀) ht

/-- **Lemma `lem:structure_4_element`** (`main.tex:832-837`): Theorem `thm:structure` holds when
`[n]` is the union of `4`-element `2`-sets. -/
theorem structure_of_coveredByFourTwoSets {n : ℕ} {f : PolLO23 n}
    (hcov : CoveredByFourTwoSets f) (hf : NoSmallTwoSets f) :
    ∃! t : Fin n,
      (n ≤ 6 ∧ IsRecoloredProjection f t) ∨
      (7 ≤ n ∧ ∀ g : PolLO23 n, IsPureSaturation f g → IsRecoloredProjection g t) := by
  by_cases hn6 : n ≤ 6
  · obtain ⟨t, ht, huniq⟩ := small_arity_recoloredProjection hn6 hf
    refine ⟨t, Or.inl ⟨hn6, ht⟩, fun t' ht' ↦ ?_⟩
    rcases ht' with ⟨_, h⟩ | ⟨h7, _⟩
    · exact huniq t' h
    · omega
  · have hn7 : 7 ≤ n := by omega
    obtain ⟨g₀, hg₀⟩ := exists_pureSaturation hn7 hf
    have hg₀cov : CoveredByFourTwoSets g₀ := fun x ↦ by
      obtain ⟨T, hT2, hT4, hxT⟩ := hcov x
      exact ⟨T, (isSaturation_iff.mp hg₀.1).2.1 T hT2, hT4, hxT⟩
    obtain ⟨t, ht, _⟩ := structure_of_saturated_covered hg₀.1.1 hg₀cov hg₀.2
    have hall : ∀ g : PolLO23 n, IsPureSaturation f g → IsRecoloredProjection g t := by
      intro g hg
      have hgcov : CoveredByFourTwoSets g := fun x ↦ by
        obtain ⟨T, hT2, hT4, hxT⟩ := hcov x
        exact ⟨T, (isSaturation_iff.mp hg.1).2.1 T hT2, hT4, hxT⟩
      obtain ⟨t', ht', _⟩ := structure_of_saturated_covered hg.1.1 hgcov hg.2
      suffices heq : t' = t from heq ▸ ht'
      by_contra hne
      have hSbool0 : IsBooleanSet g₀ {t} := hg₀.2.isBooleanSet_of_card_le_three (by simp)
      have hSboolg : IsBooleanSet g {t} := hg.2.isBooleanSet_of_card_le_three (by simp)
      have hSstat0 : IsStatic g₀ {t} := by
        rw [isStatic_iff_inter_minTwoSetUnion_nonempty hg₀.1.1 hSbool0,
          minTwoSetUnion_eq_univ_of_covered hg₀cov hg₀.2, Finset.inter_univ]
        exact Finset.singleton_nonempty t
      have hSstatg : IsStatic g {t} := by
        rw [isStatic_iff_inter_minTwoSetUnion_nonempty hg.1.1 hSboolg,
          minTwoSetUnion_eq_univ_of_covered hgcov hg.2, Finset.inter_univ]
        exact Finset.singleton_nonempty t
      have hval : iverson t {t} = iverson t' {t} := by
        rw [← ht {t} hSstat0, ← ht' {t} hSstatg,
          (isSaturation_iff.mp hg₀.1).2.2 {t} hSbool0,
          (isSaturation_iff.mp hg.1).2.2 {t} hSboolg]
      have ht'not : t' ∉ ({t} : Finset (Fin n)) := by simp [hne]
      simp [ht'not] at hval
    refine ⟨t, Or.inr ⟨hn7, hall⟩, fun t' ht' ↦ ?_⟩
    rcases ht' with ⟨h6, _⟩ | ⟨_, hall'⟩
    · omega
    · exact unique_dictating_of_saturated_pure hg₀.1.1 hg₀.2 (hall' g₀ hg₀) ht

end Papers.arxiv_2508_14606
