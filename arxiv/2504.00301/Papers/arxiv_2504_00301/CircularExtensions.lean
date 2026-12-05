module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301v2,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import PaperLib.Order.Circular.Defs
public import Papers.arxiv_2504_00301.CircularOrders
public import Papers.arxiv_2504_00301.EdgeAntichain
public import Papers.arxiv_2504_00301.FrontSpeed
public import Papers.arxiv_2504_00301.PartialCyclicOrders

import PaperLib.Order.Circular.BasepointCut
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Circular Extensions of Connected DC Graphs and Exact Fiber Counts for $K_N$ and $L_N$

This module completes the formalization of Subsection 1.3 (`main.tex` lines 293–327) of
`arXiv:2504.00301v2` under standard Lean axioms, publicly re-exporting
`Papers.arxiv_2504_00301.CircularOrders` (parameter space $Q^{2N}$, tie-broken jump cyclic order,
$F_N$, Proposition 1.7, surjectivity) and `Papers.arxiv_2504_00301.PartialCyclicOrders`
(literal $Z'_G$, $N = 5$ refutation, sharp repair $Z''_G$, repaired Conjecture 1.8), and proving
the exact fiber cardinalities at `main.tex` line 324:

1. `card_fiber_complete_eq_one`: $|F_N^{-1}(K_N)| = 1$ for every $0 < N$.
2. `circularDCGraph_eq_line_iff`: $F_{m+1}(Z) = L_{m+1}$ iff $Z(i+1, i, i+2)$ holds for all
   $i + 2 < m + 1$.
3. `card_fiber_line_eq_eulerZigzag`: $|F_N^{-1}(L_N)| = \mathrm{eulerZigzag}(N - 1)$ for every
   $1 \le N$, via an explicit open-slot insertion bijection with up-down permutations, verified at
   small values $1 \le N \le 5$.

## Main declarations

- `Papers.arxiv_2504_00301.card_fiber_complete_eq_one`
- `Papers.arxiv_2504_00301.circularDCGraph_eq_line_iff`
- `Papers.arxiv_2504_00301.card_fiber_line_eq_eulerZigzag`
- `Papers.arxiv_2504_00301.card_fiber_line_one`, `card_fiber_line_two`,
  `card_fiber_line_three`, `card_fiber_line_four`, `card_fiber_line_five`

## Source correspondence

- `main.tex` (`arXiv:2504.00301v2`, Subsection 1.3, line 324):
  fiber cardinalities for $K_N$ (`1`) and $L_N$ (`Nat.eulerZigzag (N - 1)`).
-/

public section

namespace Papers.arxiv_2504_00301

open Filter Function Set

section FiberEnumeration

/-- For $0 < N$, the fiber $F_N^{-1}(K_N)$ above the complete graph `DCGraph.complete N` has
cardinality $1$, with unique element `Order.Circular.linearToCyclicRel`. -/
theorem card_fiber_complete_eq_one {N : ℕ} (hN : 0 < N) :
    Nat.card { Z : Fin N → Fin N → Fin N → Prop //
      ∃ hZ : Order.Circular.IsTotalCyclicOrder Z,
        circularDCGraph Z hZ = DCGraph.complete N } = 1 := by
  let S := { Z : Fin N → Fin N → Fin N → Prop //
    ∃ hZ : Order.Circular.IsTotalCyclicOrder Z, circularDCGraph Z hZ = DCGraph.complete N }
  let Z₀ : Fin N → Fin N → Fin N → Prop := Order.Circular.linearToCyclicRel (A := Fin N)
  have hZ₀ : Order.Circular.IsTotalCyclicOrder Z₀ :=
    Order.Circular.linearToCyclicRel_isTotalCyclicOrder (Fin N)
  have hcomp₀ : circularDCGraph Z₀ hZ₀ = DCGraph.complete N := by
    rw [← (DCGraph.complete N).ofRightEnd_rightEnd, circularDCGraph_def]
    congr 1
    funext i
    rw [DCGraph.rightEnd_complete]
    refine betaZ_eq_of_wrap hZ₀ (Fin.le_def.mpr (by dsimp; omega)) ?_
      (Or.inl (by dsimp; omega))
    rw [isZChain_intervalList_iff Z₀ (Fin.le_def.mpr (by dsimp; omega))]
    intro k hk0 hk1
    dsimp only [Z₀]
    rw [Order.Circular.linearToCyclicRel_iff]
    exact Or.inl ⟨Fin.le_def.mpr hk0.le, Fin.le_def.mpr (Nat.le_succ k)⟩
  have huniq : ∀ x : S, x = ⟨Z₀, hZ₀, hcomp₀⟩ := by
    rintro ⟨Z, hZ, hfg⟩
    refine Subtype.ext ?_
    have hZ₀_imp : ∀ x y z : Fin N, Z₀ x y z → Z x y z := by
      have h0 : betaZ Z ⟨0, hN⟩ = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
        rw [← rightEnd_circularDCGraph Z hZ, hfg, DCGraph.rightEnd_complete]
      have hchain0 : IsZChain Z (intervalList N ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) := by
        simpa only [h0] using isZChain_intervalList_betaZ Z ⟨0, hN⟩
      have hstrict : ∀ x y z : Fin N, x < y → y < z → Z x y z := fun x y z hxy hyz ↦ by
        have hx : x.val < y.val := hxy
        have hy : y.val < z.val := hyz
        have hz : z.val < N := z.isLt
        have hrel := isZChain_rel_of_lt hZ.isPartialCyclicOrder
          (nodup_intervalList N ⟨0, hN⟩ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) hchain0
          (r := x.val) (s := y.val) (t := z.val) hx hy
          (by rw [length_intervalList (Fin.le_def.mpr (Nat.zero_le _))]; dsimp; omega)
        simp only [getElem_intervalList, Nat.zero_add] at hrel
        exact hrel
      intro x y z hxyz
      dsimp only [Z₀] at hxyz
      rw [Order.Circular.linearToCyclicRel_iff] at hxyz
      rcases eq_or_ne x y with rfl | hxy
      · exact hZ.refl_left _ _
      rcases eq_or_ne y z with rfl | hyz
      · exact hZ.refl_right _ _
      rcases eq_or_ne z x with rfl | hzx
      · exact hZ.refl_left_right _ _
      rcases hxyz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hstrict x y z (lt_of_le_of_ne h1 hxy) (lt_of_le_of_ne h2 hyz)
      · exact hZ.isPartialCyclicOrder.cyclic_right
          (hstrict y z x (lt_of_le_of_ne h1 hyz) (lt_of_le_of_ne h2 hzx))
      · exact hZ.isPartialCyclicOrder.cyclic_left
          (hstrict z x y (lt_of_le_of_ne h1 hzx) (lt_of_le_of_ne h2 hxy))
    exact (hZ₀.eq_of_imp hZ hZ₀_imp).symm
  have : Unique S := ⟨⟨⟨Z₀, hZ₀, hcomp₀⟩⟩, huniq⟩
  exact Nat.card_unique

/-- For every `m : ℕ`, a total cyclic order `Z` on `Fin (m + 1)` belongs to the fiber
$F_{m+1}^{-1}(L_{m+1})$ if and only if $Z(i + 1, i, i + 2)$ holds for all $i + 2 < m + 1$. -/
theorem circularDCGraph_eq_line_iff {m : ℕ}
    (Z : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Prop)
    (hZ : Order.Circular.IsTotalCyclicOrder Z) :
    circularDCGraph Z hZ = DCGraph.line (m + 1) ↔
      ∀ i : ℕ, (hi : i + 2 < m + 1) →
        Z ⟨i + 1, by omega⟩ ⟨i, by omega⟩ ⟨i + 2, hi⟩ := by
  constructor
  · intro hfg i hi
    have hb : betaZ Z ⟨i, by omega⟩ = ⟨i + 1, by omega⟩ := by
      rw [← rightEnd_circularDCGraph Z hZ, hfg, DCGraph.rightEnd_line]
      simp only [show (⟨i, by omega⟩ : Fin (m + 1)).val + 1 < m + 1 from by dsimp; omega,
        ↓reduceDIte]
    have hwrap := (betaZ_wrap hZ ⟨i, by omega⟩ (by rw [hb]; exact hi)).2
    have h1 : (⟨(betaZ Z ⟨i, by omega⟩).val + 1, by rw [hb]; exact hi⟩ : Fin (m + 1)) =
        ⟨i + 2, hi⟩ := Fin.ext (by dsimp; rw [hb])
    rw [h1] at hwrap
    rwa [hb] at hwrap
  · intro hcond
    rw [← (DCGraph.line (m + 1)).ofRightEnd_rightEnd, circularDCGraph_def]
    congr 1
    funext i
    rw [DCGraph.rightEnd_line]
    split_ifs with hi
    · refine betaZ_eq_of_wrap hZ (Fin.le_def.mpr (Nat.le_succ _))
        (isZChain_intervalList_succ Z i hi) ?_
      by_cases hi2 : i.val + 2 < m + 1
      · exact Or.inr ⟨hi2, Fin.lt_def.mpr (Nat.lt_succ_self _), hcond i.val hi2⟩
      · exact Or.inl (by dsimp; omega)
    · refine betaZ_eq_of_wrap hZ le_rfl (isZChain_intervalList_self Z i) (Or.inl (by omega))

private noncomputable def cutRank {m : ℕ} (Z : Fin m → Fin m → Fin m → Prop)
    (hZ : Order.Circular.IsTotalCyclicOrder Z) (t x : Fin m) : ℕ := by
  classical
  let _ := hZ.toCircularOrder
  exact (Finset.univ.filter fun y : Fin m ↦ Order.Circular.cutLT t y x).card

private lemma cutRank_lt_card {m : ℕ} {Z : Fin m → Fin m → Fin m → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) (t x : Fin m) :
    cutRank Z hZ t x < m := by
  classical
  let _ := hZ.toCircularOrder
  dsimp only [cutRank]
  have hss : (Finset.univ.filter fun y : Fin m ↦ Order.Circular.cutLT t y x) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    have hx : x ∈ Finset.univ.filter fun y : Fin m ↦ Order.Circular.cutLT t y x := by
      rw [heq]; exact Finset.mem_univ x
    exact Order.Circular.cutLT_irrefl t x (Finset.mem_filter.mp hx).2
  simpa using Finset.card_lt_card hss

private lemma cutRank_lt_iff {m : ℕ} {Z : Fin m → Fin m → Fin m → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) {t a b : Fin m} :
    cutRank Z hZ t a < cutRank Z hZ t b ↔
      @Order.Circular.cutLT _ hZ.toCircularOrder t a b := by
  classical
  let _ := hZ.toCircularOrder
  dsimp only [cutRank]
  constructor
  · intro hlt
    rcases Order.Circular.cutLT_trichotomous t a b with hab | rfl | hba
    · exact hab
    · exact absurd hlt (lt_irrefl _)
    · exfalso
      have hsub : (Finset.univ.filter fun y : Fin m ↦ Order.Circular.cutLT t y b) ⊆
          (Finset.univ.filter fun y : Fin m ↦ Order.Circular.cutLT t y a) := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨Finset.mem_univ y, Order.Circular.cutLT_trans hy.2 hba⟩
      exact not_lt_of_ge (Finset.card_le_card hsub) hlt
  · intro hab
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩)
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ y, Order.Circular.cutLT_trans hy.2 hab⟩
    · have ha : a ∈ Finset.univ.filter fun y : Fin m ↦ Order.Circular.cutLT t y a := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
      exact Order.Circular.cutLT_irrefl t a (Finset.mem_filter.mp ha).2

private lemma cutRank_injective {m : ℕ} {Z : Fin m → Fin m → Fin m → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) (t : Fin m) :
    Function.Injective (fun x : Fin m ↦ (⟨cutRank Z hZ t x, cutRank_lt_card hZ t x⟩ : Fin m)) := by
  intro a b hab
  have heq : cutRank Z hZ t a = cutRank Z hZ t b := congrArg Fin.val hab
  let _ := hZ.toCircularOrder
  rcases Order.Circular.cutLT_trichotomous t a b with h1 | rfl | h2
  · exact absurd ((cutRank_lt_iff hZ).mpr h1) (by omega)
  · rfl
  · exact absurd ((cutRank_lt_iff hZ).mpr h2) (by omega)

private lemma cutRank_base {m : ℕ} {Z : Fin m → Fin m → Fin m → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) (t : Fin m) :
    cutRank Z hZ t t = 0 := by
  classical
  let _ := hZ.toCircularOrder
  dsimp only [cutRank]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _
  exact Order.Circular.not_cutLT_basepoint t y

private lemma comap_cutRank_eq {m : ℕ} {Z : Fin m → Fin m → Fin m → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) (t : Fin m) :
    Order.Circular.comapRel (cutRank Z hZ t) Order.Circular.linearToCyclicRel = Z := by
  let _ := hZ.toCircularOrder
  have hinj : Function.Injective (cutRank Z hZ t) := fun a b h ↦
    cutRank_injective hZ t (Fin.ext h)
  have htot := (Order.Circular.linearToCyclicRel_isTotalCyclicOrder ℕ).comap hinj
  refine htot.eq_of_imp hZ fun a b c h ↦ ?_
  rw [Order.Circular.comapRel_iff, Order.Circular.linearToCyclicRel_iff] at h
  rw [← Order.Circular.IsTotalCyclicOrder.toCircularOrder_btw_iff hZ,
    Order.Circular.btw_iff_cutLE t]
  have hle : ∀ u v : Fin m, cutRank Z hZ t u ≤ cutRank Z hZ t v ↔
      Order.Circular.cutLE t u v := fun u v ↦ by
    rw [← not_lt, cutRank_lt_iff hZ, Order.Circular.not_cutLT_iff_cutLE]
  simpa only [hle] using h

private lemma cutLT_comapRel_of_map_base {m : ℕ} {f : Fin (m + 1) → Fin (m + 1)}
    (hf : Function.Injective f) {t : Fin (m + 1)} (ht : f t = 0) (a b : Fin (m + 1)) :
    @Order.Circular.cutLT _
      ((Order.Circular.linearToCyclicRel_isTotalCyclicOrder (Fin (m + 1))).comap hf).toCircularOrder
      t a b ↔ f a < f b := by
  let Z := Order.Circular.comapRel f (Order.Circular.linearToCyclicRel (A := Fin (m + 1)))
  let hZ := (Order.Circular.linearToCyclicRel_isTotalCyclicOrder (Fin (m + 1))).comap hf
  let _ := hZ.toCircularOrder
  rw [Order.Circular.cutLT_iff, Order.Circular.sbtw_iff_btw_and_ne,
    Order.Circular.IsTotalCyclicOrder.toCircularOrder_btw_iff hZ]
  change (a = t ∧ b ≠ t) ∨ (Z t a b ∧ t ≠ a ∧ a ≠ b ∧ b ≠ t) ↔ f a < f b
  simp only [Z, Order.Circular.comapRel_iff, ht, Order.Circular.linearToCyclicRel_iff]
  constructor
  · rintro (⟨rfl, hb⟩ | ⟨hbtw, _, hab, hbt⟩)
    · rw [ht]; exact Fin.pos_of_ne_zero (fun h ↦ hb (hf (h.trans ht.symm)))
    · rcases hbtw with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact lt_of_le_of_ne h2 (fun h ↦ hab (hf h))
      · exact absurd (le_antisymm h2 (Fin.zero_le _)) (fun h ↦ hbt (hf (h.trans ht.symm)))
      · exact absurd (le_antisymm h1 (Fin.zero_le _)) (fun h ↦ hbt (hf (h.trans ht.symm)))
  · intro hlt
    rcases eq_or_ne a t with rfl | hat
    · exact Or.inl ⟨rfl, fun h ↦ by rw [h] at hlt; exact absurd hlt (lt_irrefl _)⟩
    · refine Or.inr ⟨Or.inl ⟨Fin.zero_le _, hlt.le⟩, hat.symm, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · rw [h, ht] at hlt; exact absurd hlt (Fin.not_lt_zero _)

private lemma cutRank_comapRel_of_map_base {m : ℕ} {f : Fin (m + 1) → Fin (m + 1)}
    (hf : Function.Injective f) {t : Fin (m + 1)} (ht : f t = 0) (x : Fin (m + 1)) :
    cutRank (Order.Circular.comapRel f Order.Circular.linearToCyclicRel)
      ((Order.Circular.linearToCyclicRel_isTotalCyclicOrder (Fin (m + 1))).comap hf) t x =
      (f x).val := by
  classical
  dsimp only [cutRank]
  have heq : (Finset.univ.filter fun y : Fin (m + 1) ↦
      @Order.Circular.cutLT _
        ((Order.Circular.linearToCyclicRel_isTotalCyclicOrder (Fin (m + 1))).comap
          hf).toCircularOrder
        t y x) = Finset.univ.filter fun y : Fin (m + 1) ↦ f y < f x := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact cutLT_comapRel_of_map_base hf ht y x
  rw [heq]
  have hbij : (Finset.univ.filter fun y : Fin (m + 1) ↦ f y < f x).card =
      (Finset.Iio (f x)).card := by
    refine Finset.card_bij (fun y _ ↦ f y)
      (fun _ hy ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ h ↦ hf h) fun z hz ↦ ?_
    obtain ⟨y, rfl⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩).2 z
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, Finset.mem_Iio.mp hz⟩, rfl⟩
  rw [hbij, Fin.card_Iio]

private lemma cutRank_add_cutRank_symm {m : ℕ} {Z : Fin m → Fin m → Fin m → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) {a b : Fin m} (hab : a ≠ b) :
    cutRank Z hZ a b + cutRank Z hZ b a = m := by
  classical
  let _ := hZ.toCircularOrder
  let A : Finset (Fin m) := Finset.univ.filter fun y ↦ Order.Circular.cutLT a y b
  let B : Finset (Fin m) := Finset.univ.filter fun y ↦ Order.Circular.cutLT b y a
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun y hyA hyB ↦ by
    rw [Finset.mem_filter] at hyA hyB
    rcases eq_or_ne y a with rfl | hya
    · exact Order.Circular.cutLT_irrefl b y hyB.2
    · rcases eq_or_ne y b with rfl | hyb
      · exact Order.Circular.cutLT_irrefl a y hyA.2
      · rw [Order.Circular.cutLT_iff] at hyA hyB
        rcases hyA.2 with ⟨rfl, _⟩ | hsA
        · exact absurd rfl hya
        · rcases hyB.2 with ⟨rfl, _⟩ | hsB
          · exact absurd rfl hyb
          · rw [Order.Circular.sbtw_iff_btw_and_ne,
              Order.Circular.IsTotalCyclicOrder.toCircularOrder_btw_iff hZ] at hsA hsB
            rcases hZ.isPartialCyclicOrder.antisymm hsA.1
                (hZ.isPartialCyclicOrder.cyclic_left hsB.1) with h | h | h
            · exact hya h.symm
            · exact hyb h
            · exact hab h.symm
  have hunion : A ∪ B = Finset.univ := by
    ext y
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases eq_or_ne y a with rfl | hya
    · exact Or.inl (Order.Circular.cutLT_basepoint_iff.mpr hab.symm)
    · rcases eq_or_ne y b with rfl | hyb
      · exact Or.inr (Order.Circular.cutLT_basepoint_iff.mpr hab)
      · rw [Order.Circular.cutLT_iff, Order.Circular.cutLT_iff,
          Order.Circular.sbtw_iff_btw_and_ne, Order.Circular.sbtw_iff_btw_and_ne,
          Order.Circular.IsTotalCyclicOrder.toCircularOrder_btw_iff hZ,
          Order.Circular.IsTotalCyclicOrder.toCircularOrder_btw_iff hZ]
        rcases hZ.total a y b with h | h
        · exact Or.inl (Or.inr ⟨h, Ne.symm hya, hyb, hab.symm⟩)
        · exact Or.inr (Or.inr ⟨hZ.isPartialCyclicOrder.cyclic_right h, Ne.symm hyb, hya, hab⟩)
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_fin] at hcard
  exact hcard

private noncomputable def lineOpenSlots (n : ℕ)
    (Z : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Prop) : ℕ := by
  classical
  exact 1 + (Finset.univ.filter fun x : Fin (n + 2) ↦
    x ≠ ⟨n, by omega⟩ ∧ x ≠ Fin.last (n + 1) ∧ Z ⟨n, by omega⟩ x (Fin.last (n + 1))).card

private lemma lineOpenSlots_eq_cutRank {n : ℕ}
    {Z : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) :
    lineOpenSlots n Z = cutRank Z hZ ⟨n, by omega⟩ (Fin.last (n + 1)) := by
  classical
  let _ := hZ.toCircularOrder
  let t : Fin (n + 2) := Fin.last (n + 1)
  let o : Fin (n + 2) := ⟨n, by omega⟩
  have hto : t ≠ o := Fin.ne_of_val_ne (by dsimp [t, o]; omega)
  dsimp only [lineOpenSlots, cutRank]
  let B : Finset (Fin (n + 2)) := Finset.univ.filter fun x ↦ x ≠ o ∧ x ≠ t ∧ Z o x t
  have hset : (Finset.univ.filter fun y : Fin (n + 2) ↦ Order.Circular.cutLT o y t) =
      insert o B := by
    ext y
    simp only [B, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Order.Circular.cutLT_iff, Order.Circular.sbtw_iff_btw_and_ne,
      Order.Circular.IsTotalCyclicOrder.toCircularOrder_btw_iff hZ]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨hz, hoy, hyt, _⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hoy.symm, hyt, hz⟩
    · rintro (rfl | ⟨hyo, hyt, hz⟩)
      · exact Or.inl ⟨rfl, hto⟩
      · exact Or.inr ⟨hz, hyo.symm, hyt, hto⟩
  rw [hset, Finset.card_insert_of_notMem (fun hm ↦ (Finset.mem_filter.mp hm).2.1 rfl)]
  ring

private lemma lineOpenSlots_eq_sub_cutRank {n : ℕ}
    {Z : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) :
    lineOpenSlots n Z = (n + 2) - cutRank Z hZ (Fin.last (n + 1)) ⟨n, by omega⟩ := by
  rw [lineOpenSlots_eq_cutRank hZ]
  have hot : (Fin.last (n + 1) : Fin (n + 2)) ≠ ⟨n, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have := cutRank_add_cutRank_symm hZ hot
  omega

private lemma cutRank_last_castSucc_pos {n : ℕ}
    {Z : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) :
    0 < cutRank Z hZ (Fin.last (n + 1)) ⟨n, by omega⟩ := by
  let _ := hZ.toCircularOrder
  rw [← cutRank_base hZ (Fin.last (n + 1)), cutRank_lt_iff hZ]
  exact Order.Circular.cutLT_basepoint_iff.mpr (Fin.ne_of_val_ne (by dsimp; omega))

private lemma one_le_lineOpenSlots {n : ℕ}
    (Z : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Prop) : 1 ≤ lineOpenSlots n Z := by
  dsimp only [lineOpenSlots]; omega

private lemma lineOpenSlots_le {n : ℕ}
    {Z : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Prop}
    (hZ : Order.Circular.IsTotalCyclicOrder Z) : lineOpenSlots n Z ≤ n + 1 := by
  rw [lineOpenSlots_eq_sub_cutRank hZ]
  have := cutRank_last_castSucc_pos hZ; omega

private def permOpenSlots (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : ℕ :=
  if Even (n + 1) then (σ (Fin.last n)).val + 1 else (n + 1) - (σ (Fin.last n)).val

private lemma one_le_permOpenSlots (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    1 ≤ permOpenSlots n σ := by
  dsimp only [permOpenSlots]; split_ifs
  · omega
  · have := (σ (Fin.last n)).isLt; omega

private lemma permOpenSlots_le (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    permOpenSlots n σ ≤ n + 1 := by
  dsimp only [permOpenSlots]; split_ifs
  · have := (σ (Fin.last n)).isLt; omega
  · omega

private abbrev LineExt (k : ℕ) : Type :=
  { Z : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → Prop //
    ∃ hZ : Order.Circular.IsTotalCyclicOrder Z, circularDCGraph Z hZ = DCGraph.line (k + 1) }

private abbrev UpDown (k : ℕ) : Type :=
  { σ : Equiv.Perm (Fin k) // σ.IsUpDown }

private noncomputable def lineExtInsertFun (n : ℕ) (Z : LineExt (n + 1))
    (j : Fin (lineOpenSlots n Z.1)) : Fin (n + 3) → Fin (n + 3) :=
  let hZ := Z.2.choose
  let t : Fin (n + 2) := Fin.last (n + 1)
  let o : Fin (n + 2) := ⟨n, by omega⟩
  let c : ℕ := cutRank Z.1 hZ t o
  have hc_lt : c < n + 2 := cutRank_lt_card hZ t o
  have hs : lineOpenSlots n Z.1 = (n + 2) - c := lineOpenSlots_eq_sub_cutRank hZ
  let r : Fin (n + 3) := ⟨c + 1 + j.val, by have := j.isLt; omega⟩
  Fin.lastCases r fun i ↦ r.succAbove ⟨cutRank Z.1 hZ t i, cutRank_lt_card hZ t i⟩

private lemma lineExtInsertFun_injective (n : ℕ) (Z : LineExt (n + 1))
    (j : Fin (lineOpenSlots n Z.1)) : Function.Injective (lineExtInsertFun n Z j) := by
  dsimp only [lineExtInsertFun]
  refine Fin.lastCases ?_ ?_
  · refine Fin.lastCases (fun _ ↦ rfl) (fun i h ↦ ?_)
    dsimp only at h
    rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
    exact absurd h.symm (Fin.succAbove_ne _ _)
  · intro i
    refine Fin.lastCases (fun h ↦ ?_) (fun j' h ↦ ?_)
    · dsimp only at h
      rw [Fin.lastCases_castSucc, Fin.lastCases_last] at h
      exact absurd h (Fin.succAbove_ne _ _)
    · dsimp only at h
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc
        (cutRank_injective Z.2.choose (Fin.last (n + 1)) (Fin.succAbove_right_injective h))

private lemma lineExtInsertFun_base (n : ℕ) (Z : LineExt (n + 1))
    (j : Fin (lineOpenSlots n Z.1)) :
    lineExtInsertFun n Z j (Fin.last (n + 1)).castSucc = 0 := by
  dsimp only [lineExtInsertFun]
  rw [Fin.lastCases_castSucc]
  have hz : (⟨cutRank Z.1 Z.2.choose (Fin.last (n + 1)) (Fin.last (n + 1)),
      cutRank_lt_card Z.2.choose _ _⟩ : Fin (n + 2)) = 0 :=
    Fin.ext (cutRank_base Z.2.choose _)
  rw [hz]
  exact Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))

private lemma comapRel_lineExtInsertFun_eq (n : ℕ) (Z : LineExt (n + 1))
    (j : Fin (lineOpenSlots n Z.1)) :
    Order.Circular.comapRel Fin.castSucc
      (Order.Circular.comapRel (lineExtInsertFun n Z j)
        (Order.Circular.linearToCyclicRel (A := Fin (n + 3)))) = Z.1 := by
  ext a b d
  let hZ := Z.2.choose
  let t : Fin (n + 2) := Fin.last (n + 1)
  let o : Fin (n + 2) := ⟨n, by omega⟩
  rw [Order.Circular.comapRel_iff, Order.Circular.comapRel_iff]
  dsimp only [lineExtInsertFun]
  simp only [Fin.lastCases_castSucc]
  rw [Order.Circular.linearToCyclicRel_iff]
  simp only [Fin.succAbove_le_succAbove_iff]
  simp only [Fin.le_def]
  have heqv := congrArg (fun rel ↦ rel a b d) (comap_cutRank_eq hZ t)
  rw [Order.Circular.comapRel_iff, Order.Circular.linearToCyclicRel_iff] at heqv
  exact iff_of_eq heqv

private noncomputable def lineExtInsert (n : ℕ) (Z : LineExt (n + 1))
    (j : Fin (lineOpenSlots n Z.1)) : LineExt (n + 2) := by
  let f := lineExtInsertFun n Z j
  have hf_inj := lineExtInsertFun_injective n Z j
  let Z' : Fin (n + 3) → Fin (n + 3) → Fin (n + 3) → Prop :=
    Order.Circular.comapRel f (Order.Circular.linearToCyclicRel (A := Fin (n + 3)))
  have hZ' : Order.Circular.IsTotalCyclicOrder Z' :=
    (Order.Circular.linearToCyclicRel_isTotalCyclicOrder (Fin (n + 3))).comap hf_inj
  let hZ := Z.2.choose
  let hline := Z.2.choose_spec
  let t : Fin (n + 2) := Fin.last (n + 1)
  let o : Fin (n + 2) := ⟨n, by omega⟩
  have hZ'_res : Order.Circular.comapRel Fin.castSucc Z' = Z.1 :=
    comapRel_lineExtInsertFun_eq n Z j
  have hline' : circularDCGraph Z' hZ' = DCGraph.line (n + 3) := by
    rw [circularDCGraph_eq_line_iff]
    intro i hi
    by_cases hi1 : i + 2 < n + 2
    · have hrel := (circularDCGraph_eq_line_iff Z.1 hZ).mp hline i hi1
      rw [← hZ'_res] at hrel
      exact hrel
    · have hi_eq : i = n := by omega
      subst i
      dsimp only [Z']
      rw [Order.Circular.comapRel_iff]
      change Order.Circular.linearToCyclicRel (f t.castSucc) (f o.castSucc) (f (Fin.last (n + 2)))
      dsimp only [f, t]
      rw [lineExtInsertFun_base]
      dsimp only [lineExtInsertFun]
      rw [Fin.lastCases_castSucc, Fin.lastCases_last, Order.Circular.linearToCyclicRel_iff]
      refine Or.inl ⟨Fin.zero_le _, ?_⟩
      have hj_lt : cutRank Z.1 hZ (Fin.last (n + 1)) o + 1 + j.val < n + 3 := by
        have := j.isLt; have := lineOpenSlots_eq_sub_cutRank hZ
        have := cutRank_lt_card hZ (Fin.last (n + 1)) o; dsimp only [o] at *; omega
      have hco_lt : (⟨cutRank Z.1 hZ (Fin.last (n + 1)) o, cutRank_lt_card hZ _ o⟩ :
          Fin (n + 2)).castSucc < ⟨cutRank Z.1 hZ (Fin.last (n + 1)) o + 1 + j.val, hj_lt⟩ := by
        rw [Fin.lt_def]; dsimp; omega
      exact (Fin.succAbove_lt_iff_castSucc_lt _ _).mpr hco_lt |>.le
  exact ⟨Z', hZ', hline'⟩

private lemma lineOpenSlots_lineExtInsert (n : ℕ) (Z : LineExt (n + 1))
    (j : Fin (lineOpenSlots n Z.1)) :
    lineOpenSlots (n + 1) (lineExtInsert n Z j).1 =
      (n + 3 - lineOpenSlots n Z.1) + j.val := by
  let Z' := (lineExtInsert n Z j).1
  let hZ' := (lineExtInsert n Z j).2.choose
  let hZ'' : Order.Circular.IsTotalCyclicOrder Z' :=
    (Order.Circular.linearToCyclicRel_isTotalCyclicOrder (Fin (n + 3))).comap
      (lineExtInsertFun_injective n Z j)
  have hZ_eq : hZ' = hZ'' := Subsingleton.elim _ _
  have hrank : cutRank Z' hZ'' (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) =
      (lineExtInsertFun n Z j (Fin.last (n + 2))).val :=
    cutRank_comapRel_of_map_base (lineExtInsertFun_injective n Z j) (lineExtInsertFun_base n Z j) _
  rw [lineOpenSlots_eq_cutRank hZ', show (⟨n + 1, by omega⟩ : Fin (n + 3)) =
    (Fin.last (n + 1)).castSucc from rfl, hZ_eq, hrank]
  have hr2 : (lineExtInsertFun n Z j (Fin.last (n + 2))).val =
      cutRank Z.1 Z.2.choose (Fin.last (n + 1)) ⟨n, by omega⟩ + 1 + j.val := by
    dsimp only [lineExtInsertFun]; rw [Fin.lastCases_last]
  have hs := lineOpenSlots_eq_sub_cutRank Z.2.choose
  have hclt := cutRank_lt_card Z.2.choose (Fin.last (n + 1)) ⟨n, by omega⟩
  omega

private lemma cutRank_congr {m : ℕ} {Z₁ Z₂ : Fin m → Fin m → Fin m → Prop}
    (h : Z₁ = Z₂) (hZ₁ : Order.Circular.IsTotalCyclicOrder Z₁)
    (hZ₂ : Order.Circular.IsTotalCyclicOrder Z₂) (t x : Fin m) :
    cutRank Z₁ hZ₁ t x = cutRank Z₂ hZ₂ t x := by
  subst h
  have heq : hZ₁ = hZ₂ := Subsingleton.elim _ _
  rw [heq]

private lemma cutLT_comap_castSucc_iff {m : ℕ}
    {Z' : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Prop}
    (hZ' : Order.Circular.IsTotalCyclicOrder Z') (t a b : Fin m) :
    @Order.Circular.cutLT _ (hZ'.comap (Fin.castSucc_injective m)).toCircularOrder t a b ↔
      @Order.Circular.cutLT _ hZ'.toCircularOrder t.castSucc a.castSucc b.castSucc := by
  let hZ₀ := hZ'.comap (Fin.castSucc_injective m)
  rw [@Order.Circular.cutLT_iff _ hZ₀.toCircularOrder,
    @Order.Circular.sbtw_iff_btw_and_ne _ hZ₀.toCircularOrder,
    Order.Circular.IsTotalCyclicOrder.toCircularOrder_btw_iff hZ₀,
    @Order.Circular.cutLT_iff _ hZ'.toCircularOrder,
    @Order.Circular.sbtw_iff_btw_and_ne _ hZ'.toCircularOrder,
    Order.Circular.IsTotalCyclicOrder.toCircularOrder_btw_iff hZ',
    Order.Circular.comapRel_iff]
  simp only [ne_eq, (Fin.castSucc_injective m).eq_iff]

private lemma cutRank_comap_castSucc_lt_of_cutLT {m : ℕ}
    {Z' : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Prop}
    (hZ' : Order.Circular.IsTotalCyclicOrder Z') (t a : Fin m)
    (hlt : @Order.Circular.cutLT _ hZ'.toCircularOrder t.castSucc a.castSucc (Fin.last m)) :
    cutRank (Order.Circular.comapRel Fin.castSucc Z')
      (hZ'.comap (Fin.castSucc_injective m)) t a <
      cutRank Z' hZ' t.castSucc (Fin.last m) := by
  classical
  let hZ₀ := hZ'.comap (Fin.castSucc_injective m)
  dsimp only [cutRank]
  have hmap : (Finset.univ.filter fun y : Fin m ↦
      @Order.Circular.cutLT _ hZ₀.toCircularOrder t y a).card =
      ((Finset.univ.filter fun y : Fin m ↦
        @Order.Circular.cutLT _ hZ₀.toCircularOrder t y a).map Fin.castSuccEmb).card :=
    (Finset.card_map _).symm
  rw [hmap]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, @Order.Circular.cutLT_trans _ hZ'.toCircularOrder
      t.castSucc y.castSucc a.castSucc (Fin.last m)
      ((cutLT_comap_castSucc_iff hZ' t y a).mp hy.2) hlt⟩
  · have ha_in : a.castSucc ∈ Finset.univ.filter fun u : Fin (m + 1) ↦
        @Order.Circular.cutLT _ hZ'.toCircularOrder t.castSucc u (Fin.last m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    rw [← heq, Finset.mem_map] at ha_in
    obtain ⟨y, hy, hya⟩ := ha_in
    rw [Fin.castSuccEmb_apply] at hya
    have hye := Fin.castSucc_injective m hya
    rw [hye] at hy
    exact @Order.Circular.cutLT_irrefl _ hZ₀.toCircularOrder t a (Finset.mem_filter.mp hy).2

private lemma le_cutRank_comap_castSucc_of_cutLT {m : ℕ}
    {Z' : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Prop}
    (hZ' : Order.Circular.IsTotalCyclicOrder Z') (t a : Fin m)
    (hlt : @Order.Circular.cutLT _ hZ'.toCircularOrder t.castSucc (Fin.last m) a.castSucc) :
    cutRank Z' hZ' t.castSucc (Fin.last m) ≤
      cutRank (Order.Circular.comapRel Fin.castSucc Z')
        (hZ'.comap (Fin.castSucc_injective m)) t a := by
  classical
  let hZ₀ := hZ'.comap (Fin.castSucc_injective m)
  dsimp only [cutRank]
  have hmap : (Finset.univ.filter fun y : Fin m ↦
      @Order.Circular.cutLT _ hZ₀.toCircularOrder t y a).card =
      ((Finset.univ.filter fun y : Fin m ↦
        @Order.Circular.cutLT _ hZ₀.toCircularOrder t y a).map Fin.castSuccEmb).card :=
    (Finset.card_map _).symm
  rw [hmap]
  refine Finset.card_le_card fun u hu ↦ ?_
  rw [Finset.mem_filter] at hu
  have hne : u ≠ Fin.last m := fun he ↦ by
    subst he; exact @Order.Circular.cutLT_irrefl _ hZ'.toCircularOrder _ _ hu.2
  have hult : u.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt)
    (fun h ↦ hne (Fin.ext h))
  refine Finset.mem_map.mpr ⟨⟨u.val, hult⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    Fin.ext rfl⟩
  rw [cutLT_comap_castSucc_iff hZ']
  have hueq : (⟨u.val, hult⟩ : Fin m).castSucc = u := Fin.ext rfl
  rw [hueq]
  exact @Order.Circular.cutLT_trans _ hZ'.toCircularOrder
    t.castSucc u (Fin.last m) a.castSucc hu.2 hlt

private lemma cutRank_castSucc_eq_of_not_cutLT {m : ℕ}
    {Z' : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Prop}
    (hZ' : Order.Circular.IsTotalCyclicOrder Z') (t i : Fin m)
    (hnot : ¬ @Order.Circular.cutLT _ hZ'.toCircularOrder t.castSucc (Fin.last m) i.castSucc) :
    cutRank Z' hZ' t.castSucc i.castSucc =
      cutRank (Order.Circular.comapRel Fin.castSucc Z')
        (hZ'.comap (Fin.castSucc_injective m)) t i := by
  classical
  let hZ₀ := hZ'.comap (Fin.castSucc_injective m)
  let F : Finset (Fin (m + 1)) := Finset.univ.filter fun u : Fin (m + 1) ↦
    @Order.Circular.cutLT _ hZ'.toCircularOrder t.castSucc u i.castSucc
  let G : Finset (Fin m) := Finset.univ.filter fun y : Fin m ↦
    @Order.Circular.cutLT _ hZ₀.toCircularOrder t y i
  have hset : F = G.map Fin.castSuccEmb := by
    ext u
    simp only [F, G, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply]
    refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyu⟩ ↦ hyu ▸ (cutLT_comap_castSucc_iff hZ' t y i).mp hy⟩
    have hne : u ≠ Fin.last m := fun he ↦ hnot (he ▸ h)
    have hult : u.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt)
      (fun he ↦ hne (Fin.ext he))
    refine ⟨⟨u.val, hult⟩, ?_, Fin.ext rfl⟩
    rw [cutLT_comap_castSucc_iff hZ']
    have hueq : (⟨u.val, hult⟩ : Fin m).castSucc = u := Fin.ext rfl
    rwa [hueq]
  dsimp only [cutRank]
  change F.card = G.card
  rw [hset, Finset.card_map]

private lemma cutRank_castSucc_eq_of_cutLT {m : ℕ}
    {Z' : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Prop}
    (hZ' : Order.Circular.IsTotalCyclicOrder Z') (t i : Fin m)
    (hlast : @Order.Circular.cutLT _ hZ'.toCircularOrder t.castSucc (Fin.last m) i.castSucc) :
    cutRank Z' hZ' t.castSucc i.castSucc =
      cutRank (Order.Circular.comapRel Fin.castSucc Z')
        (hZ'.comap (Fin.castSucc_injective m)) t i + 1 := by
  classical
  let hZ₀ := hZ'.comap (Fin.castSucc_injective m)
  let F : Finset (Fin (m + 1)) := Finset.univ.filter fun u : Fin (m + 1) ↦
    @Order.Circular.cutLT _ hZ'.toCircularOrder t.castSucc u i.castSucc
  let G : Finset (Fin m) := Finset.univ.filter fun y : Fin m ↦
    @Order.Circular.cutLT _ hZ₀.toCircularOrder t y i
  have hnot : Fin.last m ∉ G.map Fin.castSuccEmb := fun hm ↦ by
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hm
    have := congrArg Fin.val hy; dsimp at this; omega
  have hunion : F = insert (Fin.last m) (G.map Fin.castSuccEmb) := by
    ext u
    rw [Finset.mem_insert]
    simp only [F, G, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply]
    by_cases hul : u = Fin.last m
    · subst hul
      refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hlast⟩
    · have hult : u.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt)
        (fun he ↦ hul (Fin.ext he))
      refine ⟨fun h ↦ Or.inr ⟨⟨u.val, hult⟩, ?_, Fin.ext rfl⟩, ?_⟩
      · rw [cutLT_comap_castSucc_iff hZ']
        have hueq : (⟨u.val, hult⟩ : Fin m).castSucc = u := Fin.ext rfl
        rwa [hueq]
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact absurd rfl hul
        · exact (cutLT_comap_castSucc_iff hZ' t y i).mp hy
  dsimp only [cutRank]
  change F.card = G.card + 1
  rw [hunion, Finset.card_insert_of_notMem hnot, Finset.card_map, add_comm]

private noncomputable def lineExtExtract (n : ℕ) (Z' : LineExt (n + 2)) :
    (Z : LineExt (n + 1)) × Fin (lineOpenSlots n Z.1) := by
  classical
  let hZ' := Z'.2.choose
  let hline' := Z'.2.choose_spec
  let t : Fin (n + 2) := Fin.last (n + 1)
  let o : Fin (n + 2) := ⟨n, by omega⟩
  let Z₀ : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Prop :=
    Order.Circular.comapRel Fin.castSucc Z'.1
  have hZ₀ : Order.Circular.IsTotalCyclicOrder Z₀ := hZ'.comap (Fin.castSucc_injective (n + 2))
  have hline₀ : circularDCGraph Z₀ hZ₀ = DCGraph.line (n + 2) := by
    rw [circularDCGraph_eq_line_iff]
    intro i hi
    exact (circularDCGraph_eq_line_iff Z'.1 hZ').mp hline' i (by omega)
  let r₀ := cutRank Z'.1 hZ' t.castSucc (Fin.last (n + 2))
  have h_to : @Order.Circular.cutLT _ hZ'.toCircularOrder t.castSucc o.castSucc
      (Fin.last (n + 2)) := by
    let _ := hZ'.toCircularOrder
    rw [Order.Circular.cutLT_iff, Order.Circular.sbtw_iff_btw_and_ne,
      Order.Circular.IsTotalCyclicOrder.toCircularOrder_btw_iff hZ']
    exact Or.inr ⟨(circularDCGraph_eq_line_iff Z'.1 hZ').mp hline' n (by omega),
      Fin.ne_of_val_ne (by dsimp [t, o]; omega),
      Fin.ne_of_val_ne (by dsimp [t, o]; omega),
      Fin.ne_of_val_ne (by dsimp [t, o]; omega)⟩
  have hcard_lt : cutRank Z₀ hZ₀ t o < r₀ := cutRank_comap_castSucc_lt_of_cutLT hZ' t o h_to
  have hr₀_lt : r₀ < n + 3 := cutRank_lt_card hZ' t.castSucc (Fin.last (n + 2))
  have hs : lineOpenSlots n Z₀ = (n + 2) - cutRank Z₀ hZ₀ t o := lineOpenSlots_eq_sub_cutRank hZ₀
  have hlt_slot : r₀ - (cutRank Z₀ hZ₀ t o + 1) < lineOpenSlots n Z₀ := by rw [hs]; omega
  exact ⟨⟨Z₀, hZ₀, hline₀⟩, ⟨r₀ - (cutRank Z₀ hZ₀ t o + 1), hlt_slot⟩⟩

private lemma lineExtExtract_insert (n : ℕ)
    (p : (Z : LineExt (n + 1)) × Fin (lineOpenSlots n Z.1)) :
    lineExtExtract n (lineExtInsert n p.1 p.2) = p := by
  rcases p with ⟨Z, j⟩
  classical
  let Z' := lineExtInsert n Z j
  have hZ'_res : Order.Circular.comapRel Fin.castSucc Z'.1 = Z.1 :=
    comapRel_lineExtInsertFun_eq n Z j
  dsimp only [lineExtExtract]
  have hZ_eq : (⟨Order.Circular.comapRel Fin.castSucc Z'.1,
      Z'.2.choose.comap (Fin.castSucc_injective (n + 2)),
      by rw [circularDCGraph_eq_line_iff]; intro i hi
         exact (circularDCGraph_eq_line_iff Z'.1 Z'.2.choose).mp Z'.2.choose_spec i
           (by omega)⟩ : LineExt (n + 1)) = Z :=
    Subtype.ext hZ'_res
  refine Sigma.ext hZ_eq ?_
  rw [Fin.heq_ext_iff (congrArg (fun x : LineExt (n + 1) ↦ lineOpenSlots n x.1) hZ_eq)]
  dsimp only
  have hrank_last : cutRank Z'.1 Z'.2.choose (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) =
      cutRank Z.1 Z.2.choose (Fin.last (n + 1)) ⟨n, by omega⟩ + 1 + j.val := by
    let hZ'' : Order.Circular.IsTotalCyclicOrder Z'.1 :=
      (Order.Circular.linearToCyclicRel_isTotalCyclicOrder (Fin (n + 3))).comap
        (lineExtInsertFun_injective n Z j)
    have h1 : cutRank Z'.1 Z'.2.choose (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) =
        cutRank (Order.Circular.comapRel (lineExtInsertFun n Z j)
          (Order.Circular.linearToCyclicRel (A := Fin (n + 3)))) hZ''
          (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) :=
      cutRank_congr rfl _ _ _ _
    rw [h1, cutRank_comapRel_of_map_base (lineExtInsertFun_injective n Z j)
      (lineExtInsertFun_base n Z j)]
    dsimp only [lineExtInsertFun]; rw [Fin.lastCases_last]
  have hcut_eq : cutRank (Order.Circular.comapRel Fin.castSucc Z'.1)
      (Z'.2.choose.comap (Fin.castSucc_injective (n + 2)))
      (Fin.last (n + 1)) ⟨n, by omega⟩ =
      cutRank Z.1 Z.2.choose (Fin.last (n + 1)) ⟨n, by omega⟩ :=
    cutRank_congr hZ'_res _ _ _ _
  rw [hrank_last, hcut_eq]; omega

private lemma lineExtInsert_extract (n : ℕ) (Z' : LineExt (n + 2)) :
    lineExtInsert n (lineExtExtract n Z').1 (lineExtExtract n Z').2 = Z' := by
  classical
  let hZ' := Z'.2.choose
  let t : Fin (n + 2) := Fin.last (n + 1)
  let o : Fin (n + 2) := ⟨n, by omega⟩
  let Z₀ : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Prop :=
    Order.Circular.comapRel Fin.castSucc Z'.1
  have hZ₀ : Order.Circular.IsTotalCyclicOrder Z₀ := hZ'.comap (Fin.castSucc_injective (n + 2))
  let r₀ := cutRank Z'.1 hZ' t.castSucc (Fin.last (n + 2))
  have h_to : @Order.Circular.cutLT _ hZ'.toCircularOrder t.castSucc o.castSucc
      (Fin.last (n + 2)) := by
    let _ := hZ'.toCircularOrder
    rw [Order.Circular.cutLT_iff, Order.Circular.sbtw_iff_btw_and_ne,
      Order.Circular.IsTotalCyclicOrder.toCircularOrder_btw_iff hZ']
    exact Or.inr ⟨(circularDCGraph_eq_line_iff Z'.1 hZ').mp Z'.2.choose_spec n (by omega),
      Fin.ne_of_val_ne (by dsimp [t, o]; omega),
      Fin.ne_of_val_ne (by dsimp [t, o]; omega),
      Fin.ne_of_val_ne (by dsimp [t, o]; omega)⟩
  have hcard_lt : cutRank Z₀ hZ₀ t o < r₀ := cutRank_comap_castSucc_lt_of_cutLT hZ' t o h_to
  have hf_eq : ∀ x : Fin (n + 3),
      lineExtInsertFun n (lineExtExtract n Z').1 (lineExtExtract n Z').2 x =
        ⟨cutRank Z'.1 hZ' t.castSucc x, cutRank_lt_card hZ' t.castSucc x⟩ := by
    intro x
    have hcut_ex : ∀ u : Fin (n + 2),
        cutRank (lineExtExtract n Z').1.1 (lineExtExtract n Z').1.2.choose t u =
          cutRank Z₀ hZ₀ t u := fun u ↦ cutRank_congr rfl _ _ _ _
    have hslot_ex : (lineExtExtract n Z').2.val = r₀ - (cutRank Z₀ hZ₀ t o + 1) := rfl
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · dsimp only [lineExtInsertFun]; rw [Fin.lastCases_last]; ext; dsimp
      rw [hcut_ex o, hslot_ex]
      change cutRank Z₀ hZ₀ t o + 1 + (r₀ - (cutRank Z₀ hZ₀ t o + 1)) = r₀
      omega
    · dsimp only [lineExtInsertFun]; rw [Fin.lastCases_castSucc]
      let _ := hZ'.toCircularOrder
      by_cases hilt : Order.Circular.cutLT t.castSucc i.castSucc (Fin.last (n + 2))
      · have hnot : ¬ Order.Circular.cutLT t.castSucc (Fin.last (n + 2)) i.castSucc :=
          Order.Circular.cutLT_asymm hilt
        have hlt_r : cutRank Z₀ hZ₀ t i < r₀ := by
          rw [cutRank_congr rfl hZ₀ (hZ'.comap (Fin.castSucc_injective (n + 2))) t i]
          exact cutRank_comap_castSucc_lt_of_cutLT hZ' t i hilt
        rw [Fin.succAbove_of_castSucc_lt _ _ (by
          rw [Fin.lt_def]; dsimp; rw [hcut_ex i, hcut_ex o, hslot_ex]; omega)]
        ext; dsimp
        rw [hcut_ex i, cutRank_castSucc_eq_of_not_cutLT hZ' t i hnot,
          cutRank_congr rfl (hZ'.comap (Fin.castSucc_injective (n + 2))) hZ₀ t i]
      · have hlast : Order.Circular.cutLT t.castSucc (Fin.last (n + 2)) i.castSucc := by
          rcases Order.Circular.cutLT_trichotomous t.castSucc i.castSucc (Fin.last (n + 2)) with
            h1 | h1 | h1
          · exact absurd h1 hilt
          · exact absurd (congrArg Fin.val h1) (by dsimp; omega)
          · exact h1
        have hle_r : r₀ ≤ cutRank Z₀ hZ₀ t i := by
          rw [cutRank_congr rfl hZ₀ (hZ'.comap (Fin.castSucc_injective (n + 2))) t i]
          exact le_cutRank_comap_castSucc_of_cutLT hZ' t i hlast
        rw [Fin.succAbove_of_le_castSucc _ _ (by
          rw [Fin.le_def]; dsimp; rw [hcut_ex i, hcut_ex o, hslot_ex]; omega)]
        ext; dsimp
        rw [hcut_ex i, cutRank_castSucc_eq_of_cutLT hZ' t i hlast,
          cutRank_congr rfl (hZ'.comap (Fin.castSucc_injective (n + 2))) hZ₀ t i]
  refine Subtype.ext ?_
  dsimp only [lineExtInsert]
  have heq_f : Order.Circular.comapRel
      (lineExtInsertFun n (lineExtExtract n Z').1 (lineExtExtract n Z').2)
      Order.Circular.linearToCyclicRel =
      Order.Circular.comapRel (cutRank Z'.1 hZ' t.castSucc)
        Order.Circular.linearToCyclicRel := by
    ext a b c
    simp only [Order.Circular.comapRel_iff, Order.Circular.linearToCyclicRel_iff,
      Fin.le_def, hf_eq]
  rw [heq_f, comap_cutRank_eq hZ' t.castSucc]

private noncomputable def lineExtStepEquiv (n : ℕ) :
    ((Z : LineExt (n + 1)) × Fin (lineOpenSlots n Z.1)) ≃ LineExt (n + 2) where
  toFun p := lineExtInsert n p.1 p.2
  invFun := lineExtExtract n
  left_inv := lineExtExtract_insert n
  right_inv := lineExtInsert_extract n

private lemma permOpenSlots_even {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (h : Even (n + 1)) :
    permOpenSlots n σ = (σ (Fin.last n)).val + 1 := by
  dsimp only [permOpenSlots]; simp only [h, ↓reduceIte]

private lemma permOpenSlots_odd {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (h : ¬ Even (n + 1)) :
    permOpenSlots n σ = (n + 1) - (σ (Fin.last n)).val := by
  dsimp only [permOpenSlots]; simp only [h, ↓reduceIte]

private def upDownInsertPerm (n : ℕ) (σ : UpDown (n + 1)) (j : Fin (permOpenSlots n σ.1)) :
    Fin (n + 2) :=
  let r := permOpenSlots n σ.1
  if Even (n + 1) then ⟨(r - 1) - j.val, by
    have := j.isLt; have := one_le_permOpenSlots n σ.1; have := permOpenSlots_le n σ.1; omega⟩
  else ⟨(n + 1 - r + 1) + j.val, by have := j.isLt; have := permOpenSlots_le n σ.1; omega⟩

private lemma upDownInsertPerm_val_even (n : ℕ) (σ : UpDown (n + 1))
    (j : Fin (permOpenSlots n σ.1)) (h : Even (n + 1)) :
    (upDownInsertPerm n σ j).val = (σ.1 (Fin.last n)).val - j.val := by
  dsimp only [upDownInsertPerm]; simp only [h, ↓reduceIte]
  have hr := permOpenSlots_even σ.1 h; omega

private lemma upDownInsertPerm_val_odd (n : ℕ) (σ : UpDown (n + 1))
    (j : Fin (permOpenSlots n σ.1)) (h : ¬ Even (n + 1)) :
    (upDownInsertPerm n σ j).val = (σ.1 (Fin.last n)).val + 1 + j.val := by
  dsimp only [upDownInsertPerm]; simp only [h, ↓reduceIte]
  have hr := permOpenSlots_odd σ.1 h; have := (σ.1 (Fin.last n)).isLt; omega

private noncomputable def upDownInsert (n : ℕ) (σ : UpDown (n + 1))
    (j : Fin (permOpenSlots n σ.1)) : UpDown (n + 2) := by
  let v := upDownInsertPerm n σ j
  let f : Fin (n + 2) → Fin (n + 2) := Fin.lastCases v (fun i ↦ v.succAbove (σ.1 i))
  have hf_inj : Function.Injective f := by
    dsimp only [f]
    refine Fin.lastCases ?_ ?_
    · refine Fin.lastCases (fun _ ↦ rfl) (fun i h ↦ ?_)
      dsimp only at h
      rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h.symm (Fin.succAbove_ne v _)
    · intro i
      refine Fin.lastCases (fun h ↦ ?_) (fun k h ↦ ?_)
      · dsimp only at h
        rw [Fin.lastCases_castSucc, Fin.lastCases_last] at h
        exact absurd h (Fin.succAbove_ne v _)
      · dsimp only at h
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (σ.1.injective (Fin.succAbove_right_injective h))
  let τ : Equiv.Perm (Fin (n + 2)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hτ : τ.IsUpDown := by
    rw [Equiv.Perm.isUpDown_iff]
    intro k hk
    by_cases hk1 : k + 1 < n + 1
    · have ha : (⟨k, by omega⟩ : Fin (n + 2)) = (⟨k, by omega⟩ : Fin (n + 1)).castSucc := rfl
      have hb : (⟨k + 1, hk⟩ : Fin (n + 2)) = (⟨k + 1, hk1⟩ : Fin (n + 1)).castSucc := rfl
      rw [ha, hb]
      dsimp only [τ, f]
      rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply,
        Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      have hσ := (Equiv.Perm.isUpDown_iff σ.1).mp σ.2 k hk1
      split_ifs with hev <;> simp only [hev, ↓reduceIte] at hσ <;>
        exact Fin.strictMono_succAbove v hσ
    · have hkn : k = n := by omega
      subst k
      have ha : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := by ext; rfl
      have hb : (⟨n + 1, hk⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
      rw [ha, hb]
      dsimp only [τ, f]
      rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply,
        Fin.lastCases_castSucc, Fin.lastCases_last]
      by_cases hev : Even n <;> by_cases hev1 : Even (n + 1)
      · exfalso; exact (Nat.even_add_one.mp hev1) hev
      · simp only [hev, ↓reduceIte]
        have hlt : (σ.1 (Fin.last n)).castSucc < v := by
          rw [Fin.lt_def]; dsimp [v]
          rw [upDownInsertPerm_val_odd _ _ _ hev1]
          have := (σ.1 (Fin.last n)).isLt; omega
        exact (Fin.succAbove_lt_iff_castSucc_lt _ _).mpr hlt
      · simp only [hev, ↓reduceIte]
        have hle : v ≤ (σ.1 (Fin.last n)).castSucc := by
          rw [Fin.le_def]; dsimp [v]
          rw [upDownInsertPerm_val_even _ _ _ hev1]
          omega
        exact (Fin.lt_succAbove_iff_le_castSucc _ _).mpr hle
      · exfalso; exact hev1 (Nat.even_add_one.mpr hev)
  exact ⟨τ, hτ⟩

private lemma upDownInsert_last (n : ℕ) (σ : UpDown (n + 1)) (j : Fin (permOpenSlots n σ.1)) :
    (upDownInsert n σ j).1 (Fin.last (n + 1)) = upDownInsertPerm n σ j := by
  dsimp only [upDownInsert]; rw [Equiv.ofBijective_apply, Fin.lastCases_last]

private lemma permOpenSlots_upDownInsert (n : ℕ) (σ : UpDown (n + 1))
    (j : Fin (permOpenSlots n σ.1)) :
    permOpenSlots (n + 1) (upDownInsert n σ j).1 =
      (n + 3 - permOpenSlots n σ.1) + j.val := by
  by_cases hev2 : Even (n + 2) <;> by_cases hev1 : Even (n + 1)
  · exfalso; exact (Nat.even_add_one.mp hev2) hev1
  · have hr := permOpenSlots_odd σ.1 hev1
    rw [permOpenSlots_even _ hev2, upDownInsert_last, upDownInsertPerm_val_odd _ _ _ hev1]
    have := (σ.1 (Fin.last n)).isLt; omega
  · have hr := permOpenSlots_even σ.1 hev1
    have hj := j.isLt
    rw [permOpenSlots_odd _ hev2, upDownInsert_last, upDownInsertPerm_val_even _ _ _ hev1]
    omega
  · exfalso; exact hev2 (Nat.even_add_one.mpr hev1)

private noncomputable def upDownExtract (n : ℕ) (τ : UpDown (n + 2)) :
    (σ : UpDown (n + 1)) × Fin (permOpenSlots n σ.1) :=
  let v := τ.1 (Fin.last (n + 1))
  let f : Fin (n + 1) → Fin (n + 1) := fun i ↦
    Classical.choose (Fin.exists_succAbove_eq (τ.1.injective.ne (Fin.castSucc_lt_last i).ne))
  have hf_spec : ∀ i : Fin (n + 1), v.succAbove (f i) = τ.1 i.castSucc := fun i ↦
    Classical.choose_spec (Fin.exists_succAbove_eq
      (τ.1.injective.ne (Fin.castSucc_lt_last i).ne))
  have hf_inj : Function.Injective f := fun a b h ↦ by
    have := congrArg v.succAbove h
    rw [hf_spec a, hf_spec b] at this
    exact (Fin.castSucc_injective (n + 1)) (τ.1.injective this)
  let σ : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hσ : σ.IsUpDown := by
    rw [Equiv.Perm.isUpDown_iff]
    intro k hk
    have hτ := (Equiv.Perm.isUpDown_iff τ.1).mp τ.2 k (by omega)
    have ha : v.succAbove (σ ⟨k, by omega⟩) = τ.1 ⟨k, by omega⟩ := by
      dsimp only [σ]; rw [Equiv.ofBijective_apply]; exact hf_spec ⟨k, by omega⟩
    have hb : v.succAbove (σ ⟨k + 1, hk⟩) = τ.1 ⟨k + 1, by omega⟩ := by
      dsimp only [σ]; rw [Equiv.ofBijective_apply]; exact hf_spec ⟨k + 1, hk⟩
    split_ifs with hev <;> simp only [hev, ↓reduceIte] at hτ <;>
      rwa [← ha, ← hb, Fin.succAbove_lt_succAbove_iff] at hτ
  have hlast : τ.1 ⟨n, by omega⟩ = v.succAbove (σ (Fin.last n)) := by
    dsimp only [σ]; rw [Equiv.ofBijective_apply]; exact (hf_spec (Fin.last n)).symm
  have hτn := (Equiv.Perm.isUpDown_iff τ.1).mp τ.2 n (by omega)
  let j : Fin (permOpenSlots n σ) :=
    if hev : Even (n + 1) then
      ⟨(σ (Fin.last n)).val - v.val, by
        have hnev : ¬ Even n := Nat.even_add_one.mp hev
        simp only [hnev, ↓reduceIte] at hτn
        have hlt : v < v.succAbove (σ (Fin.last n)) := by rw [← hlast]; exact hτn
        have hle := (Fin.lt_succAbove_iff_le_castSucc _ _).mp hlt
        have hlev : v.val ≤ (σ (Fin.last n)).val := hle
        dsimp [permOpenSlots]; simp only [hev, ↓reduceIte]; omega⟩
    else
      ⟨v.val - ((σ (Fin.last n)).val + 1), by
        have hevn : Even n := not_not.mp (mt Nat.even_add_one.mpr hev)
        simp only [hevn, ↓reduceIte] at hτn
        have hlt : v.succAbove (σ (Fin.last n)) < v := by rw [← hlast]; exact hτn
        have hltc := (Fin.succAbove_lt_iff_castSucc_lt _ _).mp hlt
        have hltv : (σ (Fin.last n)).val < v.val := hltc
        dsimp [permOpenSlots]; simp only [hev, ↓reduceIte]; have := v.isLt; omega⟩
  ⟨⟨σ, hσ⟩, j⟩

private lemma upDownExtract_fst_apply (n : ℕ) (τ : UpDown (n + 2)) (i : Fin (n + 1)) :
    (τ.1 (Fin.last (n + 1))).succAbove ((upDownExtract n τ).1.1 i) = τ.1 i.castSucc := by
  dsimp only [upDownExtract]
  rw [Equiv.ofBijective_apply]
  exact Classical.choose_spec
    (Fin.exists_succAbove_eq (τ.1.injective.ne (Fin.castSucc_lt_last i).ne))

private lemma upDownExtract_snd_val_even (n : ℕ) (τ : UpDown (n + 2)) (hev : Even (n + 1)) :
    (upDownExtract n τ).2.val =
      ((upDownExtract n τ).1.1 (Fin.last n)).val - (τ.1 (Fin.last (n + 1))).val := by
  dsimp only [upDownExtract]; simp only [hev, ↓reduceDIte]

private lemma upDownExtract_snd_val_odd (n : ℕ) (τ : UpDown (n + 2)) (hev : ¬ Even (n + 1)) :
    (upDownExtract n τ).2.val =
      (τ.1 (Fin.last (n + 1))).val - (((upDownExtract n τ).1.1 (Fin.last n)).val + 1) := by
  dsimp only [upDownExtract]; simp only [hev, ↓reduceDIte]

private lemma upDownInsertPerm_upDownExtract (n : ℕ) (τ : UpDown (n + 2)) :
    upDownInsertPerm n (upDownExtract n τ).1 (upDownExtract n τ).2 = τ.1 (Fin.last (n + 1)) := by
  ext
  let v := τ.1 (Fin.last (n + 1))
  let s := (upDownExtract n τ).1.1 (Fin.last n)
  have hlast : τ.1 ⟨n, by omega⟩ = v.succAbove s :=
    (upDownExtract_fst_apply n τ (Fin.last n)).symm
  have hτn := (Equiv.Perm.isUpDown_iff τ.1).mp τ.2 n (by omega)
  by_cases hev : Even (n + 1)
  · have hnev : ¬ Even n := Nat.even_add_one.mp hev
    simp only [hnev, ↓reduceIte] at hτn
    have hlt : v < v.succAbove s := by rw [← hlast]; exact hτn
    have hle : v.val ≤ s.val := (Fin.lt_succAbove_iff_le_castSucc _ _).mp hlt
    rw [upDownInsertPerm_val_even _ _ _ hev, upDownExtract_snd_val_even _ _ hev]
    change s.val - (s.val - v.val) = v.val
    omega
  · have hevn : Even n := not_not.mp (mt Nat.even_add_one.mpr hev)
    simp only [hevn, ↓reduceIte] at hτn
    have hlt : v.succAbove s < v := by rw [← hlast]; exact hτn
    have hltc : s.val < v.val := (Fin.succAbove_lt_iff_castSucc_lt _ _).mp hlt
    rw [upDownInsertPerm_val_odd _ _ _ hev, upDownExtract_snd_val_odd _ _ hev]
    change s.val + 1 + (v.val - (s.val + 1)) = v.val
    omega

private lemma upDownExtract_insert (n : ℕ)
    (p : (σ : UpDown (n + 1)) × Fin (permOpenSlots n σ.1)) :
    upDownExtract n (upDownInsert n p.1 p.2) = p := by
  rcases p with ⟨σ, j⟩
  have hv := upDownInsert_last n σ j
  have hσ_eq : ∀ i : Fin (n + 1), (upDownExtract n (upDownInsert n σ j)).1.1 i = σ.1 i := by
    intro i
    apply Fin.succAbove_right_injective (p := (upDownInsert n σ j).1 (Fin.last (n + 1)))
    rw [upDownExtract_fst_apply, hv]
    dsimp only [upDownInsert]
    rw [Equiv.ofBijective_apply, Fin.lastCases_castSucc]
  have hσ' : (upDownExtract n (upDownInsert n σ j)).1 = σ := Subtype.ext (Equiv.ext hσ_eq)
  refine Sigma.ext hσ' ?_
  rw [Fin.heq_ext_iff (congrArg (fun τ : UpDown (n + 1) ↦ permOpenSlots n τ.1) hσ')]
  dsimp only
  by_cases hev : Even (n + 1)
  · have hr := permOpenSlots_even σ.1 hev
    have hj := j.isLt
    rw [upDownExtract_snd_val_even _ _ hev, hσ_eq (Fin.last n), hv,
      upDownInsertPerm_val_even _ _ _ hev]
    omega
  · have hr := permOpenSlots_odd σ.1 hev
    have hj := j.isLt
    rw [upDownExtract_snd_val_odd _ _ hev, hσ_eq (Fin.last n), hv,
      upDownInsertPerm_val_odd _ _ _ hev]
    omega

private lemma upDownInsert_extract (n : ℕ) (τ : UpDown (n + 2)) :
    upDownInsert n (upDownExtract n τ).1 (upDownExtract n τ).2 = τ := by
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  dsimp only [upDownInsert]
  rw [Equiv.ofBijective_apply]
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [Fin.lastCases_last, upDownInsertPerm_upDownExtract]
  · rw [Fin.lastCases_castSucc, upDownInsertPerm_upDownExtract, upDownExtract_fst_apply]

private noncomputable def upDownStepEquiv (n : ℕ) :
    ((σ : UpDown (n + 1)) × Fin (permOpenSlots n σ.1)) ≃ UpDown (n + 2) where
  toFun p := upDownInsert n p.1 p.2
  invFun := upDownExtract n
  left_inv := upDownExtract_insert n
  right_inv := upDownInsert_extract n

private noncomputable def lineExtSuccEquivUpDown :
    (n : ℕ) → Σ' (e : LineExt (n + 1) ≃ UpDown (n + 1)),
      ∀ Z : LineExt (n + 1), lineOpenSlots n Z.1 = permOpenSlots n (e Z).1
  | 0 =>
    let e : LineExt 1 ≃ UpDown 1 :=
      { toFun := fun _ ↦ ⟨1, by rw [Equiv.Perm.isUpDown_iff]; intro j hj; omega⟩
        invFun := fun _ ↦ ⟨Order.Circular.linearToCyclicRel (A := Fin 2),
          Order.Circular.linearToCyclicRel_isTotalCyclicOrder _,
          by rw [circularDCGraph_eq_line_iff]; intro i hi; omega⟩
        left_inv := fun ⟨Z, hZ, _⟩ ↦ Subtype.ext (by
          dsimp only
          rw [hZ.eq_true_of_natCard_le_two (by simp),
            (Order.Circular.linearToCyclicRel_isTotalCyclicOrder
              (Fin 2)).eq_true_of_natCard_le_two (by simp)])
        right_inv := fun σ ↦ Subtype.ext (Subsingleton.elim _ _) }
    ⟨e, fun Z ↦ by
      have hl : lineOpenSlots 0 Z.1 = 1 := by
        have := one_le_lineOpenSlots Z.1; have := lineOpenSlots_le Z.2.choose; omega
      have hp : permOpenSlots 0 (e Z).1 = 1 := by
        have := one_le_permOpenSlots 0 (e Z).1; have := permOpenSlots_le 0 (e Z).1; omega
      exact hl.trans hp.symm⟩
  | n + 1 =>
    let ih := lineExtSuccEquivUpDown n
    let e_mid : ((Z : LineExt (n + 1)) × Fin (lineOpenSlots n Z.1)) ≃
        ((σ : UpDown (n + 1)) × Fin (permOpenSlots n σ.1)) :=
      Equiv.sigmaCongr ih.1 fun Z ↦
        ⟨Fin.cast (ih.2 Z), Fin.cast (ih.2 Z).symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e : LineExt (n + 2) ≃ UpDown (n + 2) :=
      (lineExtStepEquiv n).symm.trans (e_mid.trans (upDownStepEquiv n))
    ⟨e, fun Z' ↦ by
      let p := (lineExtStepEquiv n).symm Z'
      have hZ' : Z' = lineExtInsert n p.1 p.2 := by
        have h := ((lineExtStepEquiv n).apply_symm_apply Z').symm
        change Z' = lineExtInsert n p.1 p.2 at h
        exact h
      have hslot : lineOpenSlots n p.1.1 = permOpenSlots n (ih.1 p.1).1 := ih.2 p.1
      have heZ' : e Z' = upDownInsert n (ih.1 p.1) (Fin.cast hslot p.2) := rfl
      rw [heZ', hZ', lineOpenSlots_lineExtInsert, permOpenSlots_upDownInsert, Fin.val_cast]
      omega⟩

private noncomputable def lineExtEquivUpDown : (k : ℕ) → LineExt k ≃ UpDown k
  | 0 =>
    { toFun := fun _ ↦ ⟨1, by rw [Equiv.Perm.isUpDown_iff]; intro j hj; omega⟩
      invFun := fun _ ↦ ⟨Order.Circular.linearToCyclicRel (A := Fin 1),
        Order.Circular.linearToCyclicRel_isTotalCyclicOrder _,
        by rw [circularDCGraph_eq_line_iff]; intro i hi; omega⟩
      left_inv := fun ⟨Z, hZ, _⟩ ↦ Subtype.ext (by
        dsimp only
        have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
        rw [hZ.eq_true_of_subsingleton,
          (Order.Circular.linearToCyclicRel_isTotalCyclicOrder (Fin 1)).eq_true_of_subsingleton])
      right_inv := fun σ ↦ Subtype.ext (Subsingleton.elim _ _) }
  | k + 1 => (lineExtSuccEquivUpDown k).1

/-- Exact fiber cardinality for the path graph $L_N$: for $1 \le N$, the fiber
$F_N^{-1}(L_N)$ has cardinality equal to the Euler zigzag number `Nat.eulerZigzag (N - 1)`. -/
theorem card_fiber_line_eq_eulerZigzag {N : ℕ} (hN : 1 ≤ N) :
    Nat.card { Z : Fin N → Fin N → Fin N → Prop //
      ∃ hZ : Order.Circular.IsTotalCyclicOrder Z,
        circularDCGraph Z hZ = DCGraph.line N } = Nat.eulerZigzag (N - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  let e := lineExtEquivUpDown k
  let eMem : UpDown k ≃ (Equiv.Perm.upDownPerms k : Finset _) :=
    ⟨fun ⟨σ, h⟩ ↦ ⟨σ, Equiv.Perm.mem_upDownPerms_iff.mpr h⟩,
      fun ⟨σ, h⟩ ↦ ⟨σ, Equiv.Perm.mem_upDownPerms_iff.mp h⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.eulerZigzag_def, ← Fintype.card_coe (Equiv.Perm.upDownPerms k),
    ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (e.trans eMem)

/-- Sanity check at $N = 1$: the fiber $F_1^{-1}(L_1)$ has cardinality $1$. -/
theorem card_fiber_line_one :
    Nat.card { Z : Fin 1 → Fin 1 → Fin 1 → Prop //
      ∃ hZ : Order.Circular.IsTotalCyclicOrder Z,
        circularDCGraph Z hZ = DCGraph.line 1 } = 1 := by
  rw [card_fiber_line_eq_eulerZigzag (by omega)]; exact Nat.eulerZigzag_zero

/-- Sanity check at $N = 2$: the fiber $F_2^{-1}(L_2)$ has cardinality $1$. -/
theorem card_fiber_line_two :
    Nat.card { Z : Fin 2 → Fin 2 → Fin 2 → Prop //
      ∃ hZ : Order.Circular.IsTotalCyclicOrder Z,
        circularDCGraph Z hZ = DCGraph.line 2 } = 1 := by
  rw [card_fiber_line_eq_eulerZigzag (by omega)]; exact Nat.eulerZigzag_one

/-- Sanity check at $N = 3$: the fiber $F_3^{-1}(L_3)$ has cardinality $1$. -/
theorem card_fiber_line_three :
    Nat.card { Z : Fin 3 → Fin 3 → Fin 3 → Prop //
      ∃ hZ : Order.Circular.IsTotalCyclicOrder Z,
        circularDCGraph Z hZ = DCGraph.line 3 } = 1 := by
  rw [card_fiber_line_eq_eulerZigzag (by omega)]; exact Nat.eulerZigzag_two

/-- Sanity check at $N = 4$: the fiber $F_4^{-1}(L_4)$ has cardinality $2$. -/
theorem card_fiber_line_four :
    Nat.card { Z : Fin 4 → Fin 4 → Fin 4 → Prop //
      ∃ hZ : Order.Circular.IsTotalCyclicOrder Z,
        circularDCGraph Z hZ = DCGraph.line 4 } = 2 := by
  rw [card_fiber_line_eq_eulerZigzag (by omega)]; exact Nat.eulerZigzag_three

/-- Sanity check at $N = 5$: the fiber $F_5^{-1}(L_5)$ has cardinality $5$. -/
theorem card_fiber_line_five :
    Nat.card { Z : Fin 5 → Fin 5 → Fin 5 → Prop //
      ∃ hZ : Order.Circular.IsTotalCyclicOrder Z,
        circularDCGraph Z hZ = DCGraph.line 5 } = 5 := by
  rw [card_fiber_line_eq_eulerZigzag (by omega)]; exact Nat.eulerZigzag_four

end FiberEnumeration

end Papers.arxiv_2504_00301

end
