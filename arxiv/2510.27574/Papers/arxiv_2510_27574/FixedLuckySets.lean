module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camilo Barreto, Melissa Beerbower, Jennifer
   Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley,
   Julio C. Vásquez, "Lucky Cars in Fubini Rankings and Unit Fubini Rankings",
   arXiv:2510.27574, https://arxiv.org/abs/2510.27574. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27574.Defs
public import Papers.arxiv_2510_27574.FubiniPartitions
public import Papers.arxiv_2510_27574.UnitIntervalBijection
public import Papers.arxiv_2510_27574.UnitFubiniInc

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Fubini Rankings, Unit Interval PFs, and Unit Fubini Rankings with a Fixed Lucky Set

Formalization of Sections 2.1–2.2, UPF transfers, and Sections 3.2–3.3 of `arXiv:2510.27574`
(`main.tex` lines 218, 564–640, 661–668, 1125–1182) under standard Lean axioms:

* `isLuckySet_fubiniRankings_iff`, `card_withLuckySet_fubiniRankings`.
* `isLuckySet_weaklyIncFubiniRankings_iff`, `existsUnique_weaklyIncFubiniRankings_withLuckySet`,
  `card_withLuckySet_weaklyIncFubiniRankings`.
* `isLuckySet_unitIntervalParkingFunctions_iff`,
  `card_withLuckySet_unitIntervalParkingFunctions_eq`,
  `isLuckySet_weaklyIncUnitIntervalPFs_iff`, `card_withLuckySet_weaklyIncUnitIntervalPFs`.
* `isLuckySet_unitFubiniRankings_iff`, `card_withLuckySet_unitFubiniRankings`,
  `card_withLuckySet_unitFubiniRankings_cast`.
* `isLuckySet_weaklyIncUnitFubiniRankings_iff`,
  `existsUnique_weaklyIncUnitFubiniRankings_withLuckySet`,
  `card_withLuckySet_weaklyIncUnitFubiniRankings` (`\label{thm:lucky-characterization}`; Erratum
  #3 right-endpoint bound `(n - 1) - i_{k-1} ≤ 1` witnessed by
  `not_isLuckySet_weaklyIncUnitFubiniRankings_fin4_witness`).
-/

public section

namespace Papers.arxiv_2510_27574

open Finset

/-! ### 1. Shared interval and canonical-ranking helpers -/

section Helpers

private lemma orderEmbOfFin_symm_eq {n : ℕ} (S : Finset (Fin n)) {x : Fin n} (hx : x ∈ S) :
    S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩) = x := by
  rw [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

private lemma exists_orderEmbOfFin {n : ℕ} {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) :
    ∃ m : Fin S.card, S.orderEmbOfFin rfl m = x :=
  Set.mem_range.mp (by rw [range_orderEmbOfFin S rfl]; exact hx)

private lemma le_val_orderEmbOfFin {n : ℕ} (S : Finset (Fin n)) (ℓ : Fin S.card) :
    ℓ.1 ≤ (S.orderEmbOfFin rfl ℓ).1 := by
  rw [← Fin.card_Iio ℓ, ← Fin.card_Iio (S.orderEmbOfFin rfl ℓ),
    ← card_image_of_injective (Finset.Iio ℓ) (S.orderEmbOfFin rfl).injective]
  exact card_le_card (image_subset_iff.mpr fun m hm ↦
    mem_Iio.mpr ((S.orderEmbOfFin rfl).strictMono (mem_Iio.mp hm)))

private lemma card_filter_val_lt (k m : ℕ) (hm : m ≤ k) :
    (Finset.univ.filter fun y : Fin k ↦ y.1 < m).card = m := by
  trans (Finset.range m).card
  · exact card_bij (fun y _ ↦ y.1) (fun y hy ↦ mem_range.mpr (mem_filter.mp hy).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun d hd ↦
        ⟨⟨d, (mem_range.mp hd).trans_le hm⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hd⟩, rfl⟩
  · exact card_range m

private def nextLucky {n : ℕ} (I : Finset (Fin n)) (ℓ : Fin I.card) : ℕ :=
  if h : ℓ.1 + 1 < I.card then (I.orderEmbOfFin rfl ⟨ℓ.1 + 1, h⟩).1 else n

private lemma nextLucky_lt {n : ℕ} {I : Finset (Fin n)} {ℓ : Fin I.card}
    (h : ℓ.1 + 1 < I.card) : nextLucky I ℓ = (I.orderEmbOfFin rfl ⟨ℓ.1 + 1, h⟩).1 := by
  dsimp only [nextLucky]; split_ifs; rfl

private lemma nextLucky_ge {n : ℕ} {I : Finset (Fin n)} {ℓ : Fin I.card}
    (h : ¬ ℓ.1 + 1 < I.card) : nextLucky I ℓ = n := by dsimp only [nextLucky]; split_ifs; rfl

private lemma orderEmbOfFin_lt_nextLucky {n : ℕ} (I : Finset (Fin n)) (ℓ : Fin I.card) :
    (I.orderEmbOfFin rfl ℓ).1 < nextLucky I ℓ := by
  by_cases h : ℓ.1 + 1 < I.card
  · rw [nextLucky_lt h]
    exact Fin.lt_def.mp ((I.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  · rw [nextLucky_ge h]; exact (I.orderEmbOfFin rfl ℓ).2

private lemma nextLucky_le {n : ℕ} (I : Finset (Fin n)) (ℓ : Fin I.card) : nextLucky I ℓ ≤ n := by
  by_cases h : ℓ.1 + 1 < I.card
  · rw [nextLucky_lt h]; exact (I.orderEmbOfFin rfl ⟨ℓ.1 + 1, h⟩).2.le
  · rw [nextLucky_ge h]

private lemma mem_I_lt_nextLucky_le {n : ℕ} (I : Finset (Fin n)) (ℓ : Fin I.card)
    {m : Fin I.card} (hm : (I.orderEmbOfFin rfl ℓ).1 < (I.orderEmbOfFin rfl m).1) :
    nextLucky I ℓ ≤ (I.orderEmbOfFin rfl m).1 := by
  have hle : ℓ.1 + 1 ≤ m.1 :=
    Fin.lt_def.mp ((I.orderEmbOfFin rfl).lt_iff_lt.mp (Fin.lt_def.mpr hm))
  rw [nextLucky_lt (lt_of_le_of_lt hle m.2)]
  exact Fin.le_def.mp ((I.orderEmbOfFin rfl).monotone
    (show (⟨ℓ.1 + 1, lt_of_le_of_lt hle m.2⟩ : Fin I.card) ≤ m from hle))

private def canonWeakInc {n : ℕ} (I : Finset (Fin n))
    (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) (j : Fin n) : Fin n :=
  (I.filter (· ≤ j)).max' ⟨⟨0, Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2⟩,
    mem_filter.mpr ⟨h0 _, Fin.le_def.mpr (Nat.zero_le j.1)⟩⟩

private lemma canonWeakInc_mem {n : ℕ} (I : Finset (Fin n))
    (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) (j : Fin n) : canonWeakInc I h0 j ∈ I :=
  (mem_filter.mp (max'_mem (I.filter (· ≤ j)) _)).1

private lemma canonWeakInc_le {n : ℕ} (I : Finset (Fin n))
    (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) (j : Fin n) : canonWeakInc I h0 j ≤ j :=
  (mem_filter.mp (max'_mem (I.filter (· ≤ j)) _)).2

private lemma le_canonWeakInc {n : ℕ} (I : Finset (Fin n))
    (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) {i j : Fin n} (hi : i ∈ I) (hij : i ≤ j) :
    i ≤ canonWeakInc I h0 j := le_max' (I.filter (· ≤ j)) i (mem_filter.mpr ⟨hi, hij⟩)

private lemma monotone_canonWeakInc {n : ℕ} (I : Finset (Fin n))
    (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) : Monotone (canonWeakInc I h0) := fun _ _ hab ↦
  le_canonWeakInc I h0 (canonWeakInc_mem I h0 _) ((canonWeakInc_le I h0 _).trans hab)

private lemma isFubiniRanking_canonWeakInc {n : ℕ} (I : Finset (Fin n))
    (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) : IsFubiniRanking (canonWeakInc I h0) := by
  rw [isFubiniRanking_iff]; intro j
  rw [show (Finset.univ.filter fun u : Fin n ↦ canonWeakInc I h0 u < canonWeakInc I h0 j) =
      Finset.Iio (canonWeakInc I h0 j) from by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_Iio]
    exact ⟨fun hu ↦ by_contra fun hge ↦ not_le_of_gt hu
        (le_canonWeakInc I h0 (canonWeakInc_mem I h0 j) (not_lt.mp hge)),
      fun hu ↦ (canonWeakInc_le I h0 u).trans_lt hu⟩, Fin.card_Iio]

private lemma luckyCars_canonWeakInc {n : ℕ} (I : Finset (Fin n))
    (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) : luckyCars (canonWeakInc I h0) = I := by
  rw [luckyCars_of_isFubiniRanking (isFubiniRanking_canonWeakInc I h0)]
  ext i; simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun h ↦ by_contra fun hi ↦ ?_, fun hi j hji heq ↦ ?_⟩
  · exact h (canonWeakInc I h0 i)
      (lt_of_le_of_ne (canonWeakInc_le I h0 i) fun heq ↦ hi (heq ▸ canonWeakInc_mem I h0 i))
      (le_antisymm (canonWeakInc_le I h0 _) (le_canonWeakInc I h0 (canonWeakInc_mem I h0 i) le_rfl))
  · rw [le_antisymm (canonWeakInc_le I h0 i) (le_canonWeakInc I h0 hi le_rfl)] at heq
    exact ne_of_lt ((canonWeakInc_le I h0 j).trans_lt hji) heq

private lemma occupationCount_canonWeakInc_orderEmb {n : ℕ} (I : Finset (Fin n))
    (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) (ℓ : Fin I.card) :
    Combinatorics.occupationCount (canonWeakInc I h0) (I.orderEmbOfFin rfl ℓ) =
      nextLucky I ℓ - (I.orderEmbOfFin rfl ℓ).1 := by
  have heq (j : Fin n) : canonWeakInc I h0 j = I.orderEmbOfFin rfl ℓ ↔
      (I.orderEmbOfFin rfl ℓ).1 ≤ j.1 ∧ j.1 < nextLucky I ℓ := by
    refine ⟨fun h ↦ ⟨h ▸ Fin.le_def.mpr (canonWeakInc_le I h0 j), ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · by_cases hc : ℓ.1 + 1 < I.card
      · rw [nextLucky_lt hc]; by_contra hge
        exact not_lt_of_ge ((I.orderEmbOfFin rfl).le_iff_le.mp <| h ▸ le_canonWeakInc I h0
          (orderEmbOfFin_mem I rfl ⟨ℓ.1 + 1, hc⟩) (Fin.le_def.mpr (not_lt.mp hge)))
          (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      · rw [nextLucky_ge hc]; exact j.2
    · refine le_antisymm (Finset.max'_le _ _ _ fun s hs ↦ ?_)
        (le_canonWeakInc I h0 (orderEmbOfFin_mem I rfl ℓ) (Fin.le_def.mpr h1))
      obtain ⟨m, rfl⟩ := exists_orderEmbOfFin (mem_filter.mp hs).1; by_contra hlt
      have := mem_I_lt_nextLucky_le I ℓ (Fin.lt_def.mp (not_le.mp hlt))
      have := Fin.le_def.mp (mem_filter.mp hs).2; omega
  rw [Combinatorics.occupationCount_apply, ← card_image_of_injective _ Fin.val_injective,
    show (Finset.univ.filter fun j : Fin n ↦
        canonWeakInc I h0 j = I.orderEmbOfFin rfl ℓ).image Fin.val =
      Finset.Ico (I.orderEmbOfFin rfl ℓ).1 (nextLucky I ℓ) from by
    ext m; simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
    exact ⟨fun ⟨j, hj, hjm⟩ ↦ hjm ▸ (heq j).mp hj,
      fun hm ↦ ⟨⟨m, hm.2.trans_le (nextLucky_le I ℓ)⟩, (heq _).mpr hm, rfl⟩⟩, Nat.card_Ico]

private lemma eq_canonWeakInc_of_mem_weaklyIncFubiniRankings {n : ℕ} {I : Finset (Fin n)}
    (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) {x : Fin n → Fin n}
    (hx : x ∈ weaklyIncFubiniRankings n) (hlucky : luckyCars x = I) :
    x = canonWeakInc I h0 := by
  obtain ⟨hxF, hxM⟩ := mem_weaklyIncFubiniRankings.mp hx
  have hlucky_eq : ∀ i ∈ I, x i = i := fun i hi ↦ by
    have hmem := hlucky ▸ hi; rw [luckyCars_of_isFubiniRanking hxF, mem_filter] at hmem
    have hcard := (isFubiniRanking_iff.mp hxF) i
    rw [show (Finset.univ.filter fun u : Fin n ↦ x u < x i) = Finset.Iio i from by
      ext u; simp only [mem_filter, mem_univ, true_and, mem_Iio]
      exact ⟨fun hu ↦ by_contra fun hge ↦ not_le_of_gt hu (hxM (not_lt.mp hge)),
        fun hu ↦ lt_of_le_of_ne (hxM hu.le) (hmem.2 u hu)⟩, Fin.card_Iio] at hcard
    exact Fin.ext hcard.symm
  funext j
  let S := Finset.univ.filter fun u : Fin n ↦ x u = x j
  have hSne : S.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ j, rfl⟩⟩
  let i₀ := S.min' hSne
  have hi₀_eq : x i₀ = x j := (mem_filter.mp (min'_mem S hSne)).2
  have hi₀_I : i₀ ∈ I := by
    rw [← hlucky, luckyCars_of_isFubiniRanking hxF, mem_filter]
    exact ⟨mem_univ i₀, fun u hui heq ↦
      not_lt_of_ge (min'_le S u (mem_filter.mpr ⟨mem_univ u, heq.trans hi₀_eq⟩)) hui⟩
  rw [← hi₀_eq, hlucky_eq i₀ hi₀_I]
  refine le_antisymm
    (le_canonWeakInc I h0 hi₀_I (min'_le S j (mem_filter.mpr ⟨mem_univ j, rfl⟩)))
    (Finset.max'_le _ _ _ fun s hs ↦ ?_)
  have hle : x s ≤ x j := hxM (mem_filter.mp hs).2
  rwa [hlucky_eq s (mem_filter.mp hs).1, ← hi₀_eq, hlucky_eq i₀ hi₀_I] at hle

end Helpers

/-! ### 2. Surjection and choice-tuple bijections for a fixed lucky set -/

section ChoiceBijection

private noncomputable def fubiniEquivSurj (n k : ℕ) :
    {x : Fin n → Fin n // x ∈ fubiniRankings n ∧ luckyCount x = k} ≃
      {f : Fin n → Fin k // Function.Surjective f} :=
  (fubiniEquivOrderedSetPartitions n k).trans (orderedSetPartitionsEquivSurjections n k)

private lemma fubiniEquivSurj_eq_iff {n k : ℕ}
    (x : {x : Fin n → Fin n // x ∈ fubiniRankings n ∧ luckyCount x = k})
    (i j : Fin n) : (fubiniEquivSurj n k x).1 i = (fubiniEquivSurj n k x).1 j ↔ x.1 i = x.1 j := by
  set B := fubiniEquivOrderedSetPartitions n k x
  have hi := orderedSetPartitionsEquivSurjections_apply n k B i
  have hj := orderedSetPartitionsEquivSurjections_apply n k B j
  rw [fubiniEquivOrderedSetPartitions_apply, mem_fubiniToOrderedSetPartition] at hi hj
  exact ⟨fun h ↦ (h ▸ hi).trans hj.symm,
    fun h ↦ ((Finset.univ.image x.1).orderEmbOfFin _).injective (hi.symm.trans (h.trans hj))⟩

private noncomputable def withLuckySetEquivSurj {n : ℕ} (I : Finset (Fin n)) :
    {x : Fin n → Fin n // x ∈ withLuckySet (fubiniRankings n) I} ≃
      {f : Fin n → Fin I.card // Function.Surjective f ∧
        (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j < i → f j ≠ f i) = I} where
  toFun x :=
    let hx := mem_withLuckySet.mp x.2
    let x' : {y // y ∈ fubiniRankings n ∧ luckyCount y = I.card} :=
      ⟨x.1, hx.1, by rw [luckyCount_def, hx.2]⟩
    ⟨(fubiniEquivSurj n I.card x').1, (fubiniEquivSurj n I.card x').2, by
      ext i; simp only [mem_filter, mem_univ, true_and]
      rw [show i ∈ I ↔ i ∈ luckyCars x.1 from by rw [hx.2],
        luckyCars_of_isFubiniRanking (mem_fubiniRankings.mp hx.1), mem_filter]
      simpa only [mem_univ, true_and] using
        forall₂_congr fun j _ ↦ not_congr (fubiniEquivSurj_eq_iff x' j i)⟩
  invFun f :=
    let x' := (fubiniEquivSurj n I.card).symm ⟨f.1, f.2.1⟩
    ⟨x'.1, mem_withLuckySet.mpr ⟨x'.2.1, by
      have he : (fubiniEquivSurj n I.card x').1 = f.1 :=
        congrArg Subtype.val ((fubiniEquivSurj n I.card).apply_symm_apply ⟨f.1, f.2.1⟩)
      have hi : ∀ i, i ∈ I ↔ ∀ j : Fin n, j < i → f.1 j ≠ f.1 i := fun i ↦ by
        simpa only [mem_filter, mem_univ, true_and] using
          (iff_of_eq (congrArg (i ∈ ·) f.2.2)).symm
      ext i; rw [hi i, luckyCars_of_isFubiniRanking (mem_fubiniRankings.mp x'.2.1), mem_filter]
      simpa only [mem_univ, true_and] using forall₂_congr fun j _ ↦ not_congr <| by
        have hiff := (fubiniEquivSurj_eq_iff x' j i).symm; rwa [he] at hiff⟩⟩
  left_inv x := Subtype.ext <| by
    let hx := mem_withLuckySet.mp x.2
    let x' : {y // y ∈ fubiniRankings n ∧ luckyCount y = I.card} :=
      ⟨x.1, hx.1, by rw [luckyCount_def, hx.2]⟩
    change ((fubiniEquivSurj n I.card).symm
      ⟨(fubiniEquivSurj n I.card x').1, (fubiniEquivSurj n I.card x').2⟩).1 = x.1
    rw [Subtype.coe_eta, (fubiniEquivSurj n I.card).symm_apply_apply]
  right_inv f := Subtype.ext <| by
    let x' := (fubiniEquivSurj n I.card).symm ⟨f.1, f.2.1⟩
    have hsub : (⟨x'.1, x'.2.1, x'.2.2⟩ :
        {y // y ∈ fubiniRankings n ∧ luckyCount y = I.card}) = x' := Subtype.ext rfl
    change (fubiniEquivSurj n I.card ⟨x'.1, _⟩).1 = f.1
    rw [hsub]; exact congrArg Subtype.val ((fubiniEquivSurj n I.card).apply_symm_apply ⟨f.1, f.2.1⟩)

private lemma withLuckySetEquivSurj_fiber_card {n : ℕ} (I : Finset (Fin n))
    (x : {x : Fin n → Fin n // x ∈ withLuckySet (fubiniRankings n) I}) :
    (∀ r : Fin n, Combinatorics.occupationCount x.1 r ≤ 2) ↔ ∀ c : Fin I.card,
      (Finset.univ.filter fun j : Fin n ↦ (withLuckySetEquivSurj I x).1 j = c).card ≤ 2 := by
  let hx := mem_withLuckySet.mp x.2
  have heq : ∀ i j, (withLuckySetEquivSurj I x).1 i = (withLuckySetEquivSurj I x).1 j ↔
      x.1 i = x.1 j :=
    fubiniEquivSurj_eq_iff ⟨x.1, hx.1, by rw [luckyCount_def, hx.2]⟩
  refine ⟨fun h c ↦ ?_, fun h r ↦ ?_⟩
  · obtain ⟨j₀, hj₀⟩ := (withLuckySetEquivSurj I x).2.1 c
    rw [show (Finset.univ.filter fun j ↦ (withLuckySetEquivSurj I x).1 j = c) =
        Finset.univ.filter fun j ↦ x.1 j = x.1 j₀ from by ext j; simp [← hj₀, heq j j₀]]
    simpa [Combinatorics.occupationCount_apply] using h (x.1 j₀)
  · by_cases hr : ∃ j₀, x.1 j₀ = r
    · obtain ⟨j₀, rfl⟩ := hr
      rw [Combinatorics.occupationCount_apply,
        show (Finset.univ.filter fun j ↦ x.1 j = x.1 j₀) = Finset.univ.filter fun j ↦
          (withLuckySetEquivSurj I x).1 j = (withLuckySetEquivSurj I x).1 j₀ from
            by ext j; simp [heq j j₀]]
      exact h _
    · have hemp : (Finset.univ.filter fun j ↦ x.1 j = r) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun j hj ↦ hr ⟨j, (mem_filter.mp hj).2⟩
      rw [Combinatorics.occupationCount_apply, hemp, card_empty]; exact Nat.zero_le 2

private noncomputable def surjToPerm {n : ℕ} (I : Finset (Fin n)) (f : Fin n → Fin I.card)
    (hf : (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j < i → f j ≠ f i) = I) :
    Equiv.Perm (Fin I.card) :=
  Equiv.ofBijective (fun ℓ : Fin I.card ↦ f (I.orderEmbOfFin rfl ℓ))
    (Finite.injective_iff_bijective.mp fun a b hab ↦ by
      rcases lt_trichotomy a b with h | rfl | h
      · have hm : I.orderEmbOfFin rfl b ∈
            Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j < i → f j ≠ f i :=
          hf.symm ▸ orderEmbOfFin_mem I rfl b
        exact absurd hab ((mem_filter.mp hm).2 _ ((I.orderEmbOfFin rfl).strictMono h))
      · rfl
      · have hm : I.orderEmbOfFin rfl a ∈
            Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j < i → f j ≠ f i :=
          hf.symm ▸ orderEmbOfFin_mem I rfl a
        exact absurd hab.symm ((mem_filter.mp hm).2 _ ((I.orderEmbOfFin rfl).strictMono h)))

private abbrev ChoicePair {n : ℕ} (I : Finset (Fin n)) : Type :=
  Equiv.Perm (Fin I.card) × (∀ ℓ : Fin (Finset.univ \ I).card,
    {j : Fin I.card // I.orderEmbOfFin rfl j < (Finset.univ \ I).orderEmbOfFin rfl ℓ})

private def choiceToFun {n : ℕ} (I : Finset (Fin n)) (p : ChoicePair I) (j : Fin n) :
    Fin I.card :=
  if hj : j ∈ I then p.1 ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩)
  else p.1 (p.2 (((Finset.univ \ I).orderIsoOfFin rfl).symm
    ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩)).1

private lemma choiceToFun_mem {n : ℕ} (I : Finset (Fin n)) (p : ChoicePair I) {j : Fin n}
    (hj : j ∈ I) : choiceToFun I p j = p.1 ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩) := by
  dsimp only [choiceToFun]; split_ifs; rfl

private lemma choiceToFun_notMem {n : ℕ} (I : Finset (Fin n)) (p : ChoicePair I) {j : Fin n}
    (hj : j ∉ I) : choiceToFun I p j = p.1 (p.2 (((Finset.univ \ I).orderIsoOfFin rfl).symm
      ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩)).1 := by dsimp only [choiceToFun]; split_ifs; rfl

private lemma choiceToFun_orderEmb {n : ℕ} (I : Finset (Fin n)) (p : ChoicePair I)
    (ℓ : Fin I.card) : choiceToFun I p (I.orderEmbOfFin rfl ℓ) = p.1 ℓ := by
  rw [choiceToFun_mem I p (orderEmbOfFin_mem I rfl ℓ),
    (I.orderEmbOfFin rfl).injective (orderEmbOfFin_symm_eq I _)]

private lemma choiceToFun_unlucky {n : ℕ} (I : Finset (Fin n)) (p : ChoicePair I)
    (ℓ : Fin (Finset.univ \ I).card) :
    choiceToFun I p ((Finset.univ \ I).orderEmbOfFin rfl ℓ) = p.1 (p.2 ℓ).1 := by
  rw [choiceToFun_notMem I p (mem_sdiff.mp (orderEmbOfFin_mem _ rfl ℓ)).2,
    ((Finset.univ \ I).orderEmbOfFin rfl).injective (orderEmbOfFin_symm_eq (Finset.univ \ I) _)]

private noncomputable def surjEquivChoice {n : ℕ} (I : Finset (Fin n)) :
    {f : Fin n → Fin I.card // Function.Surjective f ∧
      (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j < i → f j ≠ f i) = I} ≃
      ChoicePair I where
  toFun f :=
    let π := surjToPerm I f.1 f.2.2
    ⟨π, fun ℓ ↦ by
      let u := (Finset.univ \ I).orderEmbOfFin rfl ℓ
      let S := Finset.univ.filter fun v : Fin n ↦ f.1 v = f.1 u
      have hSne : S.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ u, rfl⟩⟩
      let v₀ := S.min' hSne
      have hv₀_eq : f.1 v₀ = f.1 u := (mem_filter.mp (min'_mem S hSne)).2
      have hv₀_I : v₀ ∈ I := by
        rw [← f.2.2, mem_filter]
        exact ⟨mem_univ v₀, fun w hwu heq ↦
          not_lt_of_ge (min'_le S w (mem_filter.mpr ⟨mem_univ w, heq.trans hv₀_eq⟩)) hwu⟩
      let j : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨v₀, hv₀_I⟩
      have hπ : π j = f.1 u := (congrArg f.1 (orderEmbOfFin_symm_eq I hv₀_I)).trans hv₀_eq
      exact ⟨π.symm (f.1 u), by
        rw [show π.symm (f.1 u) = j from π.symm_apply_eq.mpr hπ.symm, orderEmbOfFin_symm_eq]
        exact lt_of_le_of_ne (min'_le S u (mem_filter.mpr ⟨mem_univ u, rfl⟩)) fun h ↦
          (mem_sdiff.mp (orderEmbOfFin_mem (Finset.univ \ I) rfl ℓ)).2
            (by rw [← h]; exact hv₀_I)⟩⟩
  invFun p :=
    ⟨choiceToFun I p, fun c ↦ ⟨I.orderEmbOfFin rfl (p.1.symm c), by
      rw [choiceToFun_orderEmb, p.1.apply_symm_apply]⟩, by
      ext i; simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h ↦ by_contra fun hi ↦ ?_, fun hi j hji heq ↦ ?_⟩
      · let ℓ := ((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩
        have hℓ : (Finset.univ \ I).orderEmbOfFin rfl ℓ = i := orderEmbOfFin_symm_eq _ _
        exact h (I.orderEmbOfFin rfl (p.2 ℓ).1) (hℓ ▸ (p.2 ℓ).2)
          (by rw [← hℓ, choiceToFun_orderEmb, choiceToFun_unlucky])
      · rw [choiceToFun_mem I p hi] at heq
        by_cases hj : j ∈ I
        · rw [choiceToFun_mem I p hj] at heq
          have hrm := congrArg (I.orderEmbOfFin rfl) (p.1.injective heq)
          rw [orderEmbOfFin_symm_eq I hj, orderEmbOfFin_symm_eq I hi] at hrm
          exact ne_of_lt hji hrm
        · rw [choiceToFun_notMem I p hj] at heq
          let ℓ := ((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩
          have hu : (Finset.univ \ I).orderEmbOfFin rfl ℓ = j := orderEmbOfFin_symm_eq _ _
          have hrm := congrArg (I.orderEmbOfFin rfl) (p.1.injective heq)
          rw [orderEmbOfFin_symm_eq I hi] at hrm; exact lt_asymm hji (hu ▸ hrm ▸ (p.2 ℓ).2)⟩
  left_inv f := Subtype.ext <| funext fun j ↦ by
    dsimp only
    by_cases hj : j ∈ I
    · rw [choiceToFun_mem I _ hj]; exact congrArg f.1 (orderEmbOfFin_symm_eq I hj)
    · rw [choiceToFun_notMem I _ hj]
      change (surjToPerm I f.1 f.2.2) ((surjToPerm I f.1 f.2.2).symm
        (f.1 ((Finset.univ \ I).orderEmbOfFin rfl _))) = f.1 j
      rw [Equiv.apply_symm_apply, orderEmbOfFin_symm_eq (Finset.univ \ I) _]
  right_inv p := Prod.ext (Equiv.ext fun x ↦ choiceToFun_orderEmb I p x) <| funext fun x ↦
    Subtype.ext <| by
      dsimp only
      have hπ : ∀ hf, surjToPerm I (choiceToFun I p) hf = p.1 := fun _ ↦
        Equiv.ext fun ℓ ↦ choiceToFun_orderEmb I p ℓ
      rw [hπ _, choiceToFun_unlucky I p x, p.1.symm_apply_apply]

private lemma surjEquivChoice_inj_iff {n : ℕ} (I : Finset (Fin n))
    (f : {f : Fin n → Fin I.card // Function.Surjective f ∧
      (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin n, j < i → f j ≠ f i) = I}) :
    (∀ ℓ : Fin I.card, (Finset.univ.filter fun j : Fin n ↦ f.1 j = ℓ).card ≤ 2) ↔
      Function.Injective (fun ℓ : Fin (Finset.univ \ I).card ↦
        ((surjEquivChoice I f).2 ℓ).1) := by
  let p := surjEquivChoice I f
  have hf_eq : ∀ j : Fin n, f.1 j = choiceToFun I p j := fun j ↦
    (congrFun (congrArg Subtype.val ((surjEquivChoice I).left_inv f)) j).symm
  constructor
  · intro h ℓ₁ ℓ₂ heq; by_contra hne
    let k := (p.2 ℓ₁).1; have hk_eq : (p.2 ℓ₂).1 = k := heq.symm
    let S : Finset (Fin n) := {I.orderEmbOfFin rfl k,
      (Finset.univ \ I).orderEmbOfFin rfl ℓ₁, (Finset.univ \ I).orderEmbOfFin rfl ℓ₂}
    have hS_sub : S ⊆ Finset.univ.filter fun j : Fin n ↦ f.1 j = p.1 k := fun j hj ↦ by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hf_eq j]; simp only [S, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact choiceToFun_orderEmb I p k
      · exact choiceToFun_unlucky I p ℓ₁
      · rw [choiceToFun_unlucky I p ℓ₂, hk_eq]
    have hcard : S.card = 3 := by
      rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h' ↦ (mem_sdiff.mp (orderEmbOfFin_mem _ rfl ℓ₁)).2
              (h' ▸ orderEmbOfFin_mem I rfl k),
            fun h' ↦ (mem_sdiff.mp (orderEmbOfFin_mem _ rfl ℓ₂)).2
              (h' ▸ orderEmbOfFin_mem I rfl k)⟩),
        card_insert_of_notMem (by
          simpa [mem_singleton] using
            fun h' ↦ hne (((Finset.univ \ I).orderEmbOfFin rfl).injective h')), card_singleton]
    have hle := (card_le_card hS_sub).trans (h (p.1 k)); omega
  · intro hinj c
    let k := p.1.symm c
    let s₁ := (Finset.univ.filter fun ℓ : Fin (Finset.univ \ I).card ↦ (p.2 ℓ).1 = k).image
      ((Finset.univ \ I).orderEmbOfFin rfl)
    have hsub : Finset.univ.filter (fun j : Fin n ↦ f.1 j = c) ⊆
        insert (I.orderEmbOfFin rfl k) s₁ := fun j hj ↦ by
      rw [mem_filter] at hj; rw [← p.1.apply_symm_apply c, hf_eq j] at hj; rw [mem_insert]
      by_cases hmem : j ∈ I
      · left; rw [choiceToFun_mem I p hmem] at hj
        exact (orderEmbOfFin_symm_eq I hmem).symm.trans
          (congrArg (I.orderEmbOfFin rfl) (p.1.injective hj.2))
      · right; rw [mem_image]
        let ℓ := ((Finset.univ \ I).orderIsoOfFin rfl).symm ⟨j, mem_sdiff.mpr ⟨mem_univ _, hmem⟩⟩
        have hℓ : (Finset.univ \ I).orderEmbOfFin rfl ℓ = j := orderEmbOfFin_symm_eq _ _
        refine ⟨ℓ, mem_filter.mpr ⟨mem_univ _, p.1.injective ?_⟩, hℓ⟩
        rw [← choiceToFun_unlucky I p ℓ, hℓ]; exact hj.2
    have hle1 : s₁.card ≤ 1 := card_image_le.trans (Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
      hinj ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm))
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))

end ChoiceBijection

/-! ### 3. Fubini rankings and weakly increasing Fubini rankings with a fixed lucky set -/

section FubiniFixedLuckySet

/-- A subset `I ⊆ Fin n` is a lucky set of `FR_n` iff car `0` belongs to `I` when `0 < n`. -/
theorem isLuckySet_fubiniRankings_iff {n : ℕ} {I : Finset (Fin n)} :
    IsLuckySet (fubiniRankings n) I ↔ ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I := by
  rw [isLuckySet_iff]
  refine ⟨fun ⟨x, _, hxI⟩ hn ↦ hxI ▸ zero_mem_luckyCars x hn, fun h0 ↦
    ⟨canonWeakInc I h0, mem_fubiniRankings.mpr (isFubiniRanking_canonWeakInc I h0),
      luckyCars_canonWeakInc I h0⟩⟩

private def gapSet {n : ℕ} (I : Finset (Fin n)) (m : Fin I.card) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ (I.orderEmbOfFin rfl m).1 < u.1 ∧ u.1 < nextLucky I m

private lemma gapSet_card {n : ℕ} (I : Finset (Fin n)) (m : Fin I.card) :
    (gapSet I m).card = nextLucky I m - (I.orderEmbOfFin rfl m).1 - 1 := by
  rw [← Nat.card_Ioo (I.orderEmbOfFin rfl m).1 (nextLucky I m)]
  refine card_bij (fun u _ ↦ u.1) (fun u hu ↦ mem_Ioo.mpr (mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ?_
  rw [mem_Ioo] at hk
  exact ⟨⟨k, hk.2.trans_le (nextLucky_le I m)⟩, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩

private lemma gapSet_biUnion {n : ℕ} (I : Finset (Fin n)) (h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) :
    (Finset.univ : Finset (Fin I.card)).biUnion (gapSet I) = Finset.univ \ I := by
  ext u; simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, gapSet, mem_filter]
  refine ⟨fun ⟨m, h1, _⟩ huI ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := exists_orderEmbOfFin huI
    have := mem_I_lt_nextLucky_le I m h1; omega
  · have ⟨m₀, hm₀⟩ := exists_orderEmbOfFin (h0 (Nat.lt_of_le_of_lt (Nat.zero_le u.1) u.2))
    let S := Finset.univ.filter fun m : Fin I.card ↦ I.orderEmbOfFin rfl m < u
    have hS : S.Nonempty := ⟨m₀, mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_ne (hm₀.symm ▸ Fin.le_def.mpr (Nat.zero_le _)) fun h ↦ hu (h ▸ hm₀ ▸ h0 _)⟩⟩
    let m := S.max' hS
    refine ⟨m, Fin.lt_def.mp (mem_filter.mp (max'_mem S hS)).2, ?_⟩
    by_cases h : m.1 + 1 < I.card
    · rw [nextLucky_lt h]; by_contra hge
      have hlt : I.orderEmbOfFin rfl ⟨m.1 + 1, h⟩ < u := lt_of_le_of_ne
        (Fin.le_def.mpr (not_lt.mp hge)) fun h' ↦ hu (h' ▸ orderEmbOfFin_mem I rfl _)
      exact Nat.not_succ_le_self m.1
        (Fin.le_def.mp (le_max' S _ (mem_filter.mpr ⟨mem_univ _, hlt⟩)))
    · rw [nextLucky_ge h]; exact u.2

private lemma gapSet_disjoint {n : ℕ} (I : Finset (Fin n)) :
    Pairwise (Function.onFun Disjoint (gapSet I)) := fun a b hab ↦ by
  rw [Function.onFun, disjoint_left]; intro u ha hb
  have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have := mem_I_lt_nextLucky_le I a (Fin.lt_def.mp ((I.orderEmbOfFin rfl).strictMono hlt))
    omega
  · have := mem_I_lt_nextLucky_le I b (Fin.lt_def.mp ((I.orderEmbOfFin rfl).strictMono hlt))
    omega

/-- Closed product formula for `|Lucky_{FR_n}(I)|` (`\label{closed formula FR}`,
`main.tex:580-585`). -/
theorem card_withLuckySet_fubiniRankings {n : ℕ} {I : Finset (Fin n)}
    (hI : IsLuckySet (fubiniRankings n) I) :
    (withLuckySet (fubiniRankings n) I).card =
      ∏ ℓ : Fin I.card,
        (ℓ.1 + 1) ^
          (if h : ℓ.1 + 1 < I.card then
            (I.orderEmbOfFin rfl ⟨ℓ.1 + 1, h⟩).1 - (I.orderEmbOfFin rfl ℓ).1
          else n - (I.orderEmbOfFin rfl ℓ).1) := by
  classical
  have h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I := isLuckySet_fubiniRankings_iff.mp hI
  rw [← Fintype.card_coe (withLuckySet (fubiniRankings n) I),
    Fintype.card_congr ((withLuckySetEquivSurj I).trans (surjEquivChoice I)),
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
  have hpi :
      (∏ ℓ : Fin (Finset.univ \ I).card,
          Fintype.card {j : Fin I.card //
            I.orderEmbOfFin rfl j < (Finset.univ \ I).orderEmbOfFin rfl ℓ}) =
        ∏ m : Fin I.card, (m.1 + 1) ^ (nextLucky I m - (I.orderEmbOfFin rfl m).1 - 1) := by
    rw [show (∏ ℓ : Fin (Finset.univ \ I).card, Fintype.card {j : Fin I.card //
          I.orderEmbOfFin rfl j < (Finset.univ \ I).orderEmbOfFin rfl ℓ}) =
        ∏ u ∈ Finset.univ \ I, Fintype.card {j : Fin I.card // I.orderEmbOfFin rfl j < u} from by
      rw [← Finset.prod_coe_sort (Finset.univ \ I)
        (fun u ↦ Fintype.card {j : Fin I.card // I.orderEmbOfFin rfl j < u})]
      exact Fintype.prod_equiv ((Finset.univ \ I).orderIsoOfFin rfl).toEquiv _ _ fun ℓ ↦ by
        simp only [RelIso.coe_fn_toEquiv, coe_orderIsoOfFin_apply]; rfl,
      ← gapSet_biUnion I h0, Finset.prod_biUnion (fun _ _ _ _ h ↦ gapSet_disjoint I h)]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_congr rfl fun u hu ↦ show
        Fintype.card {j : Fin I.card // I.orderEmbOfFin rfl j < u} = m.1 + 1 from by
      have hu' := (mem_filter.mp hu).2
      rw [Fintype.card_subtype, show (Finset.univ.filter fun j : Fin I.card ↦
          I.orderEmbOfFin rfl j < u) = Finset.Iic m from by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_Iic]
        refine ⟨fun hj ↦ by_contra fun hnot ↦ ?_,
          fun hj ↦ lt_of_le_of_lt ((I.orderEmbOfFin rfl).monotone hj) (Fin.lt_def.mpr hu'.1)⟩
        have := mem_I_lt_nextLucky_le I m
          (Fin.lt_def.mp ((I.orderEmbOfFin rfl).strictMono (not_le.mp hnot)))
        have hju := Fin.lt_def.mp hj; omega, Fin.card_Iic], Finset.prod_const, gapSet_card]
  have hfac : ∀ m : ℕ, m.factorial = ∏ ℓ : Fin m, (ℓ.1 + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih, Nat.factorial_succ, mul_comm]
  rw [hpi, hfac I.card, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have hpos : 1 ≤ nextLucky I ℓ - (I.orderEmbOfFin rfl ℓ).1 := by
    have := orderEmbOfFin_lt_nextLucky I ℓ; omega
  rw [← pow_succ', Nat.sub_add_cancel hpos]
  by_cases h : ℓ.1 + 1 < I.card <;> simp [nextLucky_lt, nextLucky_ge, h]

/-- Characterization of lucky sets of `FR_n^↑`. -/
theorem isLuckySet_weaklyIncFubiniRankings_iff {n : ℕ} {I : Finset (Fin n)} :
    IsLuckySet (weaklyIncFubiniRankings n) I ↔ ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I := by
  rw [isLuckySet_iff]
  refine ⟨fun ⟨x, _, hxI⟩ hn ↦ hxI ▸ zero_mem_luckyCars x hn, fun h0 ↦
    ⟨canonWeakInc I h0, mem_weaklyIncFubiniRankings.mpr
      ⟨isFubiniRanking_canonWeakInc I h0, monotone_canonWeakInc I h0⟩,
      luckyCars_canonWeakInc I h0⟩⟩

/-- Unique realization of a lucky set in `FR_n^↑` (`\label{closed formula FRW}`,
`main.tex:629-631`). -/
theorem existsUnique_weaklyIncFubiniRankings_withLuckySet {n : ℕ} {I : Finset (Fin n)}
    (hI : IsLuckySet (weaklyIncFubiniRankings n) I) :
    ∃! x : Fin n → Fin n, x ∈ weaklyIncFubiniRankings n ∧ luckyCars x = I := by
  have h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I := isLuckySet_weaklyIncFubiniRankings_iff.mp hI
  exact ⟨canonWeakInc I h0, ⟨mem_weaklyIncFubiniRankings.mpr
      ⟨isFubiniRanking_canonWeakInc I h0, monotone_canonWeakInc I h0⟩,
      luckyCars_canonWeakInc I h0⟩,
    fun x ⟨hx, hlucky⟩ ↦ eq_canonWeakInc_of_mem_weaklyIncFubiniRankings h0 hx hlucky⟩

/-- Every lucky set of `FR_n^↑` has a unique realization. -/
theorem card_withLuckySet_weaklyIncFubiniRankings {n : ℕ} {I : Finset (Fin n)}
    (hI : IsLuckySet (weaklyIncFubiniRankings n) I) :
    (withLuckySet (weaklyIncFubiniRankings n) I).card = 1 := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_weaklyIncFubiniRankings_withLuckySet hI
  rw [Finset.card_eq_one]
  exact ⟨x, ext fun y ↦ by simp only [mem_withLuckySet, mem_singleton]; exact ⟨huniq y, (· ▸ hx)⟩⟩

end FubiniFixedLuckySet

/-! ### 4. Transfer corollaries to `unitIntervalPFs` and `weaklyIncUnitIntervalPFs` -/

section UnitIntervalPFTransfer

private lemma isLuckySet_iff_of_equiv {n : ℕ} {X Y : Finset (Fin n → Fin n)}
    (e : {x : Fin n → Fin n // x ∈ X} ≃ {y : Fin n → Fin n // y ∈ Y})
    (hlucky : ∀ x, luckyCars (e x).1 = luckyCars x.1)
    (hlucky_symm : ∀ y, luckyCars (e.symm y).1 = luckyCars y.1)
    (I : Finset (Fin n)) : IsLuckySet Y I ↔ IsLuckySet X I := by
  rw [isLuckySet_iff, isLuckySet_iff]
  exact ⟨fun ⟨y, hy, hyI⟩ ↦ ⟨_, (e.symm ⟨y, hy⟩).2, (hlucky_symm ⟨y, hy⟩).trans hyI⟩,
    fun ⟨x, hx, hxI⟩ ↦ ⟨_, (e ⟨x, hx⟩).2, (hlucky ⟨x, hx⟩).trans hxI⟩⟩

private lemma card_withLuckySet_eq_of_equiv {n : ℕ} {X Y : Finset (Fin n → Fin n)}
    (e : {x : Fin n → Fin n // x ∈ X} ≃ {y : Fin n → Fin n // y ∈ Y})
    (hlucky : ∀ x, luckyCars (e x).1 = luckyCars x.1)
    (I : Finset (Fin n)) : (withLuckySet Y I).card = (withLuckySet X I).card := by
  classical
  rw [← Fintype.card_coe (withLuckySet Y I), ← Fintype.card_coe (withLuckySet X I)]
  refine Fintype.card_congr
    { toFun := fun y ↦ let hy := mem_withLuckySet.mp y.2
        ⟨(e.symm ⟨y.1, hy.1⟩).1, mem_withLuckySet.mpr ⟨(e.symm ⟨y.1, hy.1⟩).2, by
          rw [← hlucky (e.symm ⟨y.1, hy.1⟩), e.apply_symm_apply]; exact hy.2⟩⟩
      invFun := fun x ↦ let hx := mem_withLuckySet.mp x.2
        ⟨(e ⟨x.1, hx.1⟩).1, mem_withLuckySet.mpr
          ⟨(e ⟨x.1, hx.1⟩).2, (hlucky ⟨x.1, hx.1⟩).trans hx.2⟩⟩
      left_inv := fun y ↦ Subtype.ext <| by
        dsimp only; rw [Subtype.coe_eta]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, (mem_withLuckySet.mp y.2).1⟩)
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only; rw [Subtype.coe_eta]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x.1, (mem_withLuckySet.mp x.2).1⟩) }

/-- Lucky sets of `UPF_n` coincide with those of `FR_n` (`main.tex:218, 661-668`). -/
theorem isLuckySet_unitIntervalParkingFunctions_iff {n : ℕ} {I : Finset (Fin n)} :
    IsLuckySet (Combinatorics.unitIntervalParkingFunctions n) I ↔ ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I := by
  rw [isLuckySet_iff_of_equiv (fubiniEquivUnitIntervalPFs n)
    (luckyCars_fubiniEquivUnitIntervalPFs n) (luckyCars_fubiniEquivUnitIntervalPFs_symm n) I,
    isLuckySet_fubiniRankings_iff]

/-- Exact cardinality transfer `|Lucky_{UPF_n}(I)| = |Lucky_{FR_n}(I)|`. -/
theorem card_withLuckySet_unitIntervalParkingFunctions_eq_card_fubiniRankings
    {n : ℕ} (I : Finset (Fin n)) :
    (withLuckySet (Combinatorics.unitIntervalParkingFunctions n) I).card =
      (withLuckySet (fubiniRankings n) I).card :=
  card_withLuckySet_eq_of_equiv (fubiniEquivUnitIntervalPFs n)
    (luckyCars_fubiniEquivUnitIntervalPFs n) I

/-- Closed product formula for `|Lucky_{UPF_n}(I)|` (`main.tex:218, 661-668`). -/
theorem card_withLuckySet_unitIntervalParkingFunctions_eq {n : ℕ} {I : Finset (Fin n)}
    (hI : IsLuckySet (Combinatorics.unitIntervalParkingFunctions n) I) :
    (withLuckySet (Combinatorics.unitIntervalParkingFunctions n) I).card =
      ∏ ℓ : Fin I.card,
        (ℓ.1 + 1) ^
          (if h : ℓ.1 + 1 < I.card then
            (I.orderEmbOfFin rfl ⟨ℓ.1 + 1, h⟩).1 - (I.orderEmbOfFin rfl ℓ).1
          else n - (I.orderEmbOfFin rfl ℓ).1) := by
  rw [card_withLuckySet_unitIntervalParkingFunctions_eq_card_fubiniRankings,
    card_withLuckySet_fubiniRankings
      (isLuckySet_fubiniRankings_iff.mpr (isLuckySet_unitIntervalParkingFunctions_iff.mp hI))]

/-- Lucky sets of `UPF_n^↑` coincide with those of `FR_n^↑` (`main.tex:218, 667-668`). -/
theorem isLuckySet_weaklyIncUnitIntervalPFs_iff {n : ℕ} {I : Finset (Fin n)} :
    IsLuckySet (weaklyIncUnitIntervalPFs n) I ↔ ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I := by
  rw [isLuckySet_iff_of_equiv (weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n)
      (luckyCars_weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n)
      (luckyCars_weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs_symm n) I,
    isLuckySet_weaklyIncFubiniRankings_iff]

/-- Exact cardinality transfer `|Lucky_{UPF_n^↑}(I)| = |Lucky_{FR_n^↑}(I)|`. -/
theorem card_withLuckySet_weaklyIncUnitIntervalPFs_eq_card_weaklyIncFubiniRankings {n : ℕ}
    (I : Finset (Fin n)) :
    (withLuckySet (weaklyIncUnitIntervalPFs n) I).card =
      (withLuckySet (weaklyIncFubiniRankings n) I).card :=
  card_withLuckySet_eq_of_equiv (weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n)
    (luckyCars_weaklyIncFubiniEquivWeaklyIncUnitIntervalPFs n) I

/-- Every lucky set of `UPF_n^↑` has a unique realization (`main.tex:218, 667-668`). -/
theorem card_withLuckySet_weaklyIncUnitIntervalPFs {n : ℕ} {I : Finset (Fin n)}
    (hI : IsLuckySet (weaklyIncUnitIntervalPFs n) I) :
    (withLuckySet (weaklyIncUnitIntervalPFs n) I).card = 1 := by
  rw [card_withLuckySet_weaklyIncUnitIntervalPFs_eq_card_weaklyIncFubiniRankings,
    card_withLuckySet_weaklyIncFubiniRankings (isLuckySet_weaklyIncFubiniRankings_iff.mpr
      (isLuckySet_weaklyIncUnitIntervalPFs_iff.mp hI))]

end UnitIntervalPFTransfer

/-! ### 5. Unit Fubini rankings with a fixed lucky set (`luckySec3a`) -/

section UnitFubiniFixedLuckySet

private def injBounded (k : ℕ) {m : ℕ} (c : Fin m → ℕ) (t : ℕ) (ht : t ≤ m) :
    Finset (Fin t → Fin k) :=
  Finset.univ.filter fun g ↦
    Function.Injective g ∧ ∀ i : Fin t, (g i).1 < c ⟨i.1, i.2.trans_le ht⟩

private lemma card_injBounded {k m : ℕ} (c : Fin m → ℕ) (hc_mono : Monotone c)
    (hc_le : ∀ ℓ : Fin m, c ℓ ≤ k) :
    ∀ (t : ℕ) (ht : t ≤ m),
      (injBounded k c t ht).card = ∏ i : Fin t, (c ⟨i.1, i.2.trans_le ht⟩ - i.1)
  | 0, _ => by
    rw [show injBounded k c 0 (Nat.zero_le m) = Finset.univ from by
      ext g; simp [injBounded, Function.Injective], card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | t + 1, ht1 => by
    classical
    have ht : t ≤ m := Nat.le_of_succ_le ht1
    let T := (injBounded k c t ht).sigma fun g₀ ↦
      (Finset.univ.filter fun y : Fin k ↦ y.1 < c ⟨t, ht1⟩) \ Finset.univ.image g₀
    have hbij : (injBounded k c (t + 1) ht1).card = T.card := by
      refine card_bij (fun g _ ↦ ⟨g ∘ Fin.castSucc, g (Fin.last t)⟩) ?_ ?_ ?_
      · intro g hg; obtain ⟨hinj, hlt⟩ := (mem_filter.mp hg).2
        refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,
            hinj.comp (Fin.castSucc_injective t), fun i ↦ hlt i.castSucc⟩,
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hlt (Fin.last t)⟩, ?_⟩⟩
        rw [mem_image]; rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i (hinj hi)
      · exact fun g₁ _ g₂ _ heq ↦ funext fun i ↦ Fin.lastCases (congrArg Sigma.snd heq)
          (fun j ↦ congrFun (congrArg Sigma.fst heq) j) i
      · rintro ⟨g₀, y⟩ hT; obtain ⟨hg₀, hy⟩ := mem_sigma.mp hT
        obtain ⟨hinj₀, hlt₀⟩ := (mem_filter.mp hg₀).2; obtain ⟨hy_lt, hy_nmem⟩ := mem_sdiff.mp hy
        have hy_range : ∀ i : Fin t, g₀ i ≠ y := fun i hi ↦
          hy_nmem (mem_image.mpr ⟨i, mem_univ i, hi⟩)
        refine ⟨Fin.snoc g₀ y, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩,
          by ext1 <;> simp [Fin.snoc_last]⟩
        · intro a b hab; cases a using Fin.lastCases with
          | last => cases b using Fin.lastCases with
            | last => rfl
            | cast j =>
              rw [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (hy_range j)
          | cast i => cases b using Fin.lastCases with
            | last =>
              rw [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact absurd hab (hy_range i)
            | cast j =>
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
              exact congrArg Fin.castSucc (hinj₀ hab)
        · intro i; cases i using Fin.lastCases with
          | last => simpa [Fin.snoc_last] using (mem_filter.mp hy_lt).2
          | cast j => simpa [Fin.snoc_castSucc] using hlt₀ j
    have hfib : ∀ g₀ ∈ injBounded k c t ht,
        ((Finset.univ.filter fun y : Fin k ↦ y.1 < c ⟨t, ht1⟩) \ Finset.univ.image g₀).card =
          c ⟨t, ht1⟩ - t := fun g₀ hg₀ ↦ by
      obtain ⟨hinj₀, hlt₀⟩ := (mem_filter.mp hg₀).2
      have hsub : Finset.univ.image g₀ ⊆
          Finset.univ.filter fun y : Fin k ↦ y.1 < c ⟨t, ht1⟩ := fun y hy ↦ by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (hlt₀ i) (hc_mono (Fin.le_def.mpr i.2.le))⟩
      rw [card_sdiff_of_subset hsub, card_filter_val_lt k _ (hc_le ⟨t, ht1⟩),
        card_image_of_injective _ hinj₀, card_univ, Fintype.card_fin]
    rw [hbij, card_sigma, sum_congr rfl hfib, sum_const, smul_eq_mul,
      card_injBounded c hc_mono hc_le t ht, Fin.prod_univ_castSucc]; rfl

private lemma prefixLuckyCount_eq {n : ℕ} (I : Finset (Fin n)) (ℓ : Fin (Finset.univ \ I).card) :
    (I.filter (· < (Finset.univ \ I).orderEmbOfFin rfl ℓ)).card =
      ((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 - ℓ.1 := by
  let u := (Finset.univ \ I).orderEmbOfFin rfl ℓ
  have hpart : (Finset.Iio u).filter (· ∈ I) ∪ (Finset.Iio u).filter (· ∈ Finset.univ \ I) =
      Finset.Iio u := by
    ext j; simp only [mem_union, mem_filter, mem_Iio, mem_sdiff, mem_univ, true_and]; tauto
  have hU_eq : (Finset.Iio u).filter (· ∈ Finset.univ \ I) =
      (Finset.Iio ℓ).image ((Finset.univ \ I).orderEmbOfFin rfl) := by
    ext j; simp only [mem_filter, mem_Iio, mem_image]
    refine ⟨fun ⟨hj, hjU⟩ ↦ ?_, fun ⟨m, hm, hm_eq⟩ ↦ ⟨hm_eq ▸
      ((Finset.univ \ I).orderEmbOfFin rfl).strictMono hm, hm_eq ▸ orderEmbOfFin_mem _ rfl m⟩⟩
    obtain ⟨m, rfl⟩ := exists_orderEmbOfFin hjU
    exact ⟨m, ((Finset.univ \ I).orderEmbOfFin rfl).lt_iff_lt.mp hj, rfl⟩
  have hsum := congrArg Finset.card hpart
  rw [card_union_of_disjoint (disjoint_filter.mpr fun _ _ hjI hjU ↦ (mem_sdiff.mp hjU).2 hjI),
    show (Finset.Iio u).filter (· ∈ I) = I.filter (· < u) from by
      ext j; simp only [mem_filter, mem_Iio]; exact and_comm,
    hU_eq, card_image_of_injective _ ((Finset.univ \ I).orderEmbOfFin rfl).injective,
    Fin.card_Iio, Fin.card_Iio] at hsum
  dsimp only [u] at hsum; omega

private lemma prefixLuckyCount_mono {n : ℕ} (I : Finset (Fin n)) :
    Monotone (fun ℓ : Fin (Finset.univ \ I).card ↦
      ((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 - ℓ.1) := fun _ _ hab ↦ by
  simp only [← prefixLuckyCount_eq I]
  exact card_le_card fun _ hj ↦ mem_filter.mpr ⟨(mem_filter.mp hj).1,
    lt_of_lt_of_le (mem_filter.mp hj).2 (((Finset.univ \ I).orderEmbOfFin rfl).monotone hab)⟩

private lemma orderEmbOfFin_lt_unlucky_iff {n : ℕ} (I : Finset (Fin n))
    (j : Fin I.card) (ℓ : Fin (Finset.univ \ I).card) :
    I.orderEmbOfFin rfl j < (Finset.univ \ I).orderEmbOfFin rfl ℓ ↔
      j.1 < ((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 - ℓ.1 := by
  let S := Finset.univ.filter fun m : Fin I.card ↦
    I.orderEmbOfFin rfl m < (Finset.univ \ I).orderEmbOfFin rfl ℓ
  have hS_card : S.card = ((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 - ℓ.1 := by
    rw [← prefixLuckyCount_eq I ℓ, show I.filter (· < (Finset.univ \ I).orderEmbOfFin rfl ℓ) =
        S.image (I.orderEmbOfFin rfl) from by
      ext i; simp only [mem_filter, mem_image, mem_univ, true_and, S]
      refine ⟨fun ⟨hi, hlt⟩ ↦ ?_,
        fun ⟨m, hm, hm_eq⟩ ↦ ⟨hm_eq ▸ orderEmbOfFin_mem I rfl m, hm_eq ▸ hm⟩⟩
      obtain ⟨m, rfl⟩ := exists_orderEmbOfFin hi; exact ⟨m, hlt, rfl⟩,
      card_image_of_injective _ (I.orderEmbOfFin rfl).injective]
  rw [← hS_card]
  refine ⟨fun hj ↦ ?_, fun hj ↦ by_contra fun hnot ↦ ?_⟩
  · have hle := card_le_card (show Finset.Iic j ⊆ S from fun m hm ↦ mem_filter.mpr
      ⟨mem_univ _, lt_of_le_of_lt ((I.orderEmbOfFin rfl).monotone (mem_Iic.mp hm)) hj⟩)
    rw [Fin.card_Iic] at hle; exact hle
  · have hle := card_le_card (show S ⊆ Finset.Iio j from fun m hm ↦ by
      rw [mem_Iio, ← (I.orderEmbOfFin rfl).lt_iff_lt]
      exact lt_of_lt_of_le (mem_filter.mp hm).2 (not_lt.mp hnot))
    rw [Fin.card_Iio] at hle; omega

private noncomputable def ufrEquivChoice {n : ℕ} (I : Finset (Fin n)) :
    {x : Fin n → Fin n // x ∈ withLuckySet (unitFubiniRankings n) I} ≃
      Equiv.Perm (Fin I.card) ×
        {g : Fin (Finset.univ \ I).card → Fin I.card //
          g ∈ injBounded I.card
            (fun ℓ : Fin (Finset.univ \ I).card ↦
              ((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 - ℓ.1)
            (Finset.univ \ I).card le_rfl} where
  toFun x :=
    let hx := mem_withLuckySet.mp x.2
    let hxU := isUnitFubiniRanking_iff.mp (mem_unitFubiniRankings.mp hx.1)
    let x' : {y // y ∈ withLuckySet (fubiniRankings n) I} :=
      ⟨x.1, mem_withLuckySet.mpr ⟨mem_fubiniRankings.mpr hxU.1, hx.2⟩⟩
    let p := surjEquivChoice I (withLuckySetEquivSurj I x')
    have hinj_p : Function.Injective (fun ℓ ↦ (p.2 ℓ).1) :=
      (surjEquivChoice_inj_iff I _).mp ((withLuckySetEquivSurj_fiber_card I x').mp hxU.2)
    ⟨p.1, ⟨fun ℓ ↦ (p.2 ℓ).1, mem_filter.mpr ⟨mem_univ _, hinj_p,
      fun ℓ ↦ (orderEmbOfFin_lt_unlucky_iff I (p.2 ℓ).1 ℓ).mp (p.2 ℓ).2⟩⟩⟩
  invFun q :=
    let f := (surjEquivChoice I).symm ⟨q.1, fun ℓ ↦ ⟨q.2.1 ℓ,
      (orderEmbOfFin_lt_unlucky_iff I (q.2.1 ℓ) ℓ).mpr
        (by simpa only [Fin.eta] using (mem_filter.mp q.2.2).2.2 ℓ)⟩⟩
    let x' := (withLuckySetEquivSurj I).symm f
    have hx' := mem_withLuckySet.mp x'.2
    have hle2 : ∀ r : Fin n, Combinatorics.occupationCount x'.1 r ≤ 2 :=
      (withLuckySetEquivSurj_fiber_card I x').mpr (by
        rw [Equiv.apply_symm_apply]
        exact (surjEquivChoice_inj_iff I f).mpr (by
          simpa only [f, Equiv.apply_symm_apply] using (mem_filter.mp q.2.2).2.1))
    ⟨x'.1, mem_withLuckySet.mpr ⟨mem_unitFubiniRankings.mpr
      (isUnitFubiniRanking_iff.mpr ⟨mem_fubiniRankings.mp hx'.1, hle2⟩), hx'.2⟩⟩
  left_inv x := Subtype.ext <| by
    let hx := mem_withLuckySet.mp x.2
    let hxU := isUnitFubiniRanking_iff.mp (mem_unitFubiniRankings.mp hx.1)
    let x' : {y // y ∈ withLuckySet (fubiniRankings n) I} :=
      ⟨x.1, mem_withLuckySet.mpr ⟨mem_fubiniRankings.mpr hxU.1, hx.2⟩⟩
    change ((withLuckySetEquivSurj I).symm ((surjEquivChoice I).symm
      ((surjEquivChoice I) ((withLuckySetEquivSurj I) x')))).1 = x.1
    rw [(surjEquivChoice I).symm_apply_apply, (withLuckySetEquivSurj I).symm_apply_apply]
  right_inv q := by
    refine Prod.ext (Equiv.ext fun x ↦ ?_) (Subtype.ext (funext fun ℓ ↦ ?_)) <;>
    · dsimp only
      rw [Subtype.coe_eta, (withLuckySetEquivSurj I).apply_symm_apply,
        (surjEquivChoice I).apply_symm_apply]

/-- Characterization of lucky sets of `UFR_n` (`\label{luckySec3a}`, `main.tex:1129-1136`). -/
theorem isLuckySet_unitFubiniRankings_iff {n : ℕ} {I : Finset (Fin n)} :
    IsLuckySet (unitFubiniRankings n) I ↔
      (∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) ∧
        ∀ ℓ : Fin (Finset.univ \ I).card,
          2 * ℓ.1 < ((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 := by
  let c : Fin (Finset.univ \ I).card → ℕ :=
    fun ℓ ↦ ((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 - ℓ.1
  have hc_le : ∀ ℓ, c ℓ ≤ I.card := fun ℓ ↦ by
    dsimp only [c]; rw [← prefixLuckyCount_eq I ℓ]; exact card_filter_le I _
  rw [isLuckySet_iff_withLuckySet_nonempty, ← Finset.card_pos, ← Fintype.card_coe,
    Fintype.card_congr (ufrEquivChoice I), Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨x, ⟨g, hg⟩⟩⟩
    obtain ⟨hinj, hlt⟩ := (mem_filter.mp hg).2
    refine ⟨fun hn ↦ ?_, fun ℓ ↦ ?_⟩
    · have hx' := (ufrEquivChoice I).symm ⟨x, ⟨g, hg⟩⟩
      have hx_mem := mem_withLuckySet.mp hx'.2
      exact isLuckySet_fubiniRankings_iff.mp (isLuckySet_iff.mpr ⟨hx'.1, mem_fubiniRankings.mpr
        (isUnitFubiniRanking_iff.mp (mem_unitFubiniRankings.mp hx_mem.1)).1, hx_mem.2⟩) hn
    · have himg : (Finset.Iic ℓ).image g ⊆ Finset.univ.filter fun j : Fin I.card ↦ j.1 < c ℓ :=
        fun j hj ↦ by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
          exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (by simpa [Fin.eta] using hlt i)
            (prefixLuckyCount_mono I (mem_Iic.mp hi))⟩
      have hle_iic : ℓ.1 + 1 ≤ c ℓ := by
        rw [← Fin.card_Iic ℓ, ← card_image_of_injective (Finset.Iic ℓ) hinj]
        exact (card_le_card himg).trans (by rw [card_filter_val_lt I.card (c ℓ) (hc_le ℓ)])
      have hle_u := le_val_orderEmbOfFin (Finset.univ \ I) ℓ
      dsimp only [c] at hle_iic; omega
  · rintro ⟨_, h2⟩
    let g : Fin (Finset.univ \ I).card → Fin I.card := fun ℓ ↦
      ⟨ℓ.1, lt_of_lt_of_le (by have := h2 ℓ; dsimp only [c]; omega : ℓ.1 < c ℓ) (hc_le ℓ)⟩
    exact ⟨⟨Equiv.refl _, ⟨g, mem_filter.mpr ⟨mem_univ _,
      fun _ _ hab ↦ Fin.ext (by simpa [g] using congrArg Fin.val hab),
      fun ℓ ↦ by simpa only [Fin.eta] using (by have := h2 ℓ; dsimp only [g, c]; omega :
        (g ℓ).1 < c ℓ)⟩⟩⟩⟩

/-- Closed product formula for `|Lucky_{UFR_n}(I)|` (`\label{luckySec3a}`, `main.tex:1129-1136`),
holding for all `I : Finset (Fin n)` (vanishing when `I` is not a lucky set of `UFR_n`). -/
theorem card_withLuckySet_unitFubiniRankings {n : ℕ} (I : Finset (Fin n)) :
    (withLuckySet (unitFubiniRankings n) I).card =
      I.card.factorial *
        ∏ ℓ : Fin (Finset.univ \ I).card,
          (((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 - 2 * ℓ.1) := by
  classical
  let c : Fin (Finset.univ \ I).card → ℕ :=
    fun ℓ ↦ ((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 - ℓ.1
  have hc_le : ∀ ℓ, c ℓ ≤ I.card := fun ℓ ↦ by
    dsimp only [c]; rw [← prefixLuckyCount_eq I ℓ]; exact card_filter_le I _
  rw [← Fintype.card_coe (withLuckySet (unitFubiniRankings n) I),
    Fintype.card_congr (ufrEquivChoice I), Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_coe, card_injBounded c (prefixLuckyCount_mono I) hc_le _ le_rfl]
  congr 1; refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  dsimp only [c]; simp only [Fin.eta]; omega

/-- Non-truncated integer-cast formula and factor positivity for `|Lucky_{UFR_n}(I)|` when `I` is
a lucky set of `UFR_n` (`\label{luckySec3a}`, `main.tex:1129-1136`). -/
theorem card_withLuckySet_unitFubiniRankings_cast {n : ℕ} {I : Finset (Fin n)}
    (hI : IsLuckySet (unitFubiniRankings n) I) :
    ((withLuckySet (unitFubiniRankings n) I).card : ℤ) =
      (I.card.factorial : ℤ) *
        ∏ ℓ : Fin (Finset.univ \ I).card,
          ((((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 : ℤ) - 2 * (ℓ.1 : ℤ)) ∧
      ∀ ℓ : Fin (Finset.univ \ I).card,
        0 < (((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 : ℤ) - 2 * (ℓ.1 : ℤ) := by
  have hpos : ∀ ℓ : Fin (Finset.univ \ I).card,
      2 * ℓ.1 < ((Finset.univ \ I).orderEmbOfFin rfl ℓ).1 :=
    (isLuckySet_unitFubiniRankings_iff.mp hI).2
  refine ⟨?_, fun ℓ ↦ by have := hpos ℓ; omega⟩
  rw [card_withLuckySet_unitFubiniRankings I]
  push_cast
  congr 1; refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have hlt := hpos ℓ
  omega

end UnitFubiniFixedLuckySet

/-! ### 6. Weakly increasing unit Fubini rankings with a fixed lucky set -/

section WeaklyIncUnitFubiniFixedLuckySet

/-- Characterization of lucky sets of `UFR_n^↑` (`\label{thm:lucky-characterization}`,
`main.tex:1165-1167`, including the Erratum #3 right-endpoint bound): `I` is a lucky set of
`UFR_n^↑` if and only if car `0` belongs to `I` (when `0 < n`), `⌈n/2⌉ ≤ |I|`, consecutive
elements of `I` differ by at most `2`, and `(n - 1) - i_{k-1} ≤ 1` (when `0 < |I|`). -/
theorem isLuckySet_weaklyIncUnitFubiniRankings_iff {n : ℕ} {I : Finset (Fin n)} :
    IsLuckySet (weaklyIncUnitFubiniRankings n) I ↔
      (∀ hn : 0 < n, ⟨0, hn⟩ ∈ I) ∧
        (n + 1) / 2 ≤ I.card ∧
        (∀ (ℓ : Fin I.card) (h : ℓ.1 + 1 < I.card),
          (I.orderEmbOfFin rfl ⟨ℓ.1 + 1, h⟩).1 - (I.orderEmbOfFin rfl ℓ).1 ≤ 2) ∧
        ∀ (hpos : 0 < I.card),
          (n - 1) - (I.orderEmbOfFin rfl ⟨I.card - 1, Nat.sub_lt hpos Nat.one_pos⟩).1 ≤ 1 := by
  rw [isLuckySet_iff]
  constructor
  · rintro ⟨x, hx, hxI⟩
    obtain ⟨hxU, hxM⟩ := mem_weaklyIncUnitFubiniRankings.mp hx
    obtain ⟨hxF, hxocc⟩ := isUnitFubiniRanking_iff.mp hxU
    have h0 : ∀ hn : 0 < n, ⟨0, hn⟩ ∈ I := fun hn ↦ hxI ▸ zero_mem_luckyCars x hn
    have hx_eq : x = canonWeakInc I h0 := eq_canonWeakInc_of_mem_weaklyIncFubiniRankings h0
      (mem_weaklyIncFubiniRankings.mpr ⟨hxF, hxM⟩) hxI
    have hcard_le : n ≤ 2 * I.card := by
      have hle : ∑ r ∈ Finset.univ.image x, Combinatorics.occupationCount x r ≤
          ∑ _r ∈ Finset.univ.image x, 2 := Finset.sum_le_sum fun r _ ↦ hxocc r
      have hsum : ∑ r ∈ Finset.univ.image x, Combinatorics.occupationCount x r = n := by
        rw [Finset.sum_subset (subset_univ _) fun r _ hr ↦ by
          simp [Combinatorics.occupationCount_apply, eq_empty_iff_forall_notMem.mpr fun j hj ↦
            hr (mem_image.mpr ⟨j, mem_univ _, (mem_filter.mp hj).2⟩)],
          Combinatorics.sum_occupationCount x]
      rw [hsum, sum_const, smul_eq_mul,
        ← luckyCount_of_isFubiniRanking hxF, luckyCount_def, hxI] at hle
      omega
    have hblock_le : ∀ ℓ : Fin I.card, nextLucky I ℓ - (I.orderEmbOfFin rfl ℓ).1 ≤ 2 := fun ℓ ↦ by
      rw [← occupationCount_canonWeakInc_orderEmb I h0 ℓ, ← hx_eq]; exact hxocc _
    refine ⟨h0, by omega, fun ℓ h ↦ by simpa only [nextLucky_lt h] using hblock_le ℓ,
      fun hpos ↦ ?_⟩
    let ℓ : Fin I.card := ⟨I.card - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hbl := hblock_le ℓ
    rw [nextLucky_ge (by dsimp only [ℓ]; omega)] at hbl
    have hlt := (I.orderEmbOfFin rfl ℓ).2
    change n - (I.orderEmbOfFin rfl ℓ).1 ≤ 2 at hbl
    change n - 1 - (I.orderEmbOfFin rfl ℓ).1 ≤ 1; omega
  · rintro ⟨h0, _, hgap, hlast⟩
    let x := canonWeakInc I h0
    have hocc : ∀ r : Fin n, Combinatorics.occupationCount x r ≤ 2 := fun r ↦ by
      by_cases hr : r ∈ I
      · obtain ⟨ℓ, rfl⟩ := exists_orderEmbOfFin hr
        dsimp only [x]; rw [occupationCount_canonWeakInc_orderEmb I h0 ℓ]
        by_cases h : ℓ.1 + 1 < I.card
        · rw [nextLucky_lt h]; exact hgap ℓ h
        · rw [nextLucky_ge h]
          have hpos : 0 < I.card := Nat.lt_of_le_of_lt (Nat.zero_le ℓ.1) ℓ.2
          have hℓ_eq : ℓ = ⟨I.card - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
            Fin.ext (show ℓ.1 = I.card - 1 by have := ℓ.2; omega)
          have hl := hlast hpos
          rw [← congrArg (fun m ↦ (I.orderEmbOfFin rfl m).1) hℓ_eq] at hl
          have hlt := (I.orderEmbOfFin rfl ℓ).2; omega
      · have hemp : (Finset.univ.filter fun j : Fin n ↦ x j = r) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun j hj ↦
            hr ((mem_filter.mp hj).2 ▸ canonWeakInc_mem I h0 j)
        rw [Combinatorics.occupationCount_apply, hemp, card_empty]; exact Nat.zero_le 2
    exact ⟨x, mem_weaklyIncUnitFubiniRankings.mpr
      ⟨isUnitFubiniRanking_iff.mpr ⟨isFubiniRanking_canonWeakInc I h0, hocc⟩,
       monotone_canonWeakInc I h0⟩, luckyCars_canonWeakInc I h0⟩

/-- Unique realization of a lucky set in `UFR_n^↑` (`\label{corosec3cardlu}`,
`main.tex:1176-1181`). -/
theorem existsUnique_weaklyIncUnitFubiniRankings_withLuckySet {n : ℕ} {I : Finset (Fin n)}
    (hI : IsLuckySet (weaklyIncUnitFubiniRankings n) I) :
    ∃! x : Fin n → Fin n,
      x ∈ weaklyIncUnitFubiniRankings n ∧ luckyCars x = I := by
  obtain ⟨x₀, hx₀, hx₀I⟩ := isLuckySet_iff.mp hI
  have toWFR : ∀ {y}, y ∈ weaklyIncUnitFubiniRankings n → y ∈ weaklyIncFubiniRankings n :=
    fun hy ↦ mem_weaklyIncFubiniRankings.mpr
      ⟨(isUnitFubiniRanking_iff.mp (mem_weaklyIncUnitFubiniRankings.mp hy).1).1,
       (mem_weaklyIncUnitFubiniRankings.mp hy).2⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_weaklyIncFubiniRankings_withLuckySet
    (isLuckySet_iff.mpr ⟨x₀, toWFR hx₀, hx₀I⟩)
  exact ⟨x₀, ⟨hx₀, hx₀I⟩, fun y ⟨hy, hyI⟩ ↦
    (huniq y ⟨toWFR hy, hyI⟩).trans (huniq x₀ ⟨toWFR hx₀, hx₀I⟩).symm⟩

/-- Every lucky set of `UFR_n^↑` has a unique realization. -/
theorem card_withLuckySet_weaklyIncUnitFubiniRankings {n : ℕ} {I : Finset (Fin n)}
    (hI : IsLuckySet (weaklyIncUnitFubiniRankings n) I) :
    (withLuckySet (weaklyIncUnitFubiniRankings n) I).card = 1 := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_weaklyIncUnitFubiniRankings_withLuckySet hI
  rw [Finset.card_eq_one]
  exact ⟨x, ext fun y ↦ by simp only [mem_withLuckySet, mem_singleton]; exact ⟨huniq y, (· ▸ hx)⟩⟩

/-- Concrete Erratum #3 counterexample witness on `Fin 4`: `{0, 1}` is not a lucky set of
`UFR_4^↑` because `(4 - 1) - 1 = 2 > 1`. -/
theorem not_isLuckySet_weaklyIncUnitFubiniRankings_fin4_witness :
    ¬ IsLuckySet (weaklyIncUnitFubiniRankings 4) ({0, 1} : Finset (Fin 4)) := by
  rw [isLuckySet_weaklyIncUnitFubiniRankings_iff]
  rintro ⟨_, _, _, hlast⟩
  let I : Finset (Fin 4) := {0, 1}
  have hpos : 0 < I.card := by decide
  have hl := hlast hpos
  have hmem : ∀ x ∈ I, x.1 ≤ 1 := by decide
  have hm1 := hmem _ (orderEmbOfFin_mem I rfl ⟨I.card - 1, Nat.sub_lt hpos Nat.one_pos⟩)
  change 4 - 1 - (I.orderEmbOfFin rfl ⟨I.card - 1, Nat.sub_lt hpos Nat.one_pos⟩).1 ≤ 1 at hl
  omega

end WeaklyIncUnitFubiniFixedLuckySet

end Papers.arxiv_2510_27574
