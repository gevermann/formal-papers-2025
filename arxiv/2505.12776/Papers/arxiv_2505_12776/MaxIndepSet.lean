module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, "Independent Set Enumeration in
   King Graphs by Tensor Network Contractions", arXiv:2505.12776 (arXiv:2505.12776v2),
   https://arxiv.org/abs/2505.12776v2. Original paper copyright (c) 2025 Kai Liang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12776.KingTiling
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independence Number, Modulo-85 Recovery, and Maximum Independent Set Enumeration

Formalization of Section 3.1 of Kai Liang,
*Independent Set Enumeration in King Graphs by Tensor Network Contractions* (`arXiv:2505.12776v2`).

## Main declarations

- `Papers.arxiv_2505_12776.maxKingIndepNum`,
  `Papers.arxiv_2505_12776.card_le_maxKingIndepNum`,
  `Papers.arxiv_2505_12776.indepNum_kingGraph_eq`,
  `Papers.arxiv_2505_12776.kingNIndepCount_ne_zero_iff`:
  independence number `\lfloor (m + 1) / 2 \rfloor \lfloor (n + 1) / 2 \rfloor` of `K_{m \times n}`
  and support characterization of `N_{m \times n, c}`.
- `Papers.arxiv_2505_12776.kingNIndepCountMod`,
  `Papers.arxiv_2505_12776.kingNIndepCountMod_eq_add`,
  `Papers.arxiv_2505_12776.kingNIndepCount_eq_mod_sub`,
  `Papers.arxiv_2505_12776.kingNIndepCount_eq_mod85_sub`:
  modulo-`K` vertex-constrained enumeration and exact subtraction recovery for `c > 85` when
  `\lfloor (m + 1) / 2 \rfloor \lfloor (n + 1) / 2 \rfloor \le 169`.
- `Papers.arxiv_2505_12776.kingNIndepCount_max_of_odd_odd`,
  `Papers.arxiv_2505_12776.kingNIndepCount_max_of_odd_even`,
  `Papers.arxiv_2505_12776.kingNIndepCount_max_of_even_odd`,
  `Papers.arxiv_2505_12776.kingNIndepCount_one_left`:
  exact closed-form counts of maximum independent sets in the three parity cases with at least one
  odd side, concrete `(25, 25)`, `(25, 26)`, `(26, 26)` validations, and the `1 \times n` binomial
  formula.

## Source correspondence

- Section 3.1 (`O4_til.tex`): upper bound `\lfloor (m + 1) / 2 \rfloor \lfloor (n + 1) / 2 \rfloor`
  on `c`, recovery of `c > 85` counts from `\le 85` truncated enumeration and modulo-`85`
  enumeration when `\lfloor (m + 1) / 2 \rfloor \lfloor (n + 1) / 2 \rfloor \le 169`, closed-form
  maximum independent set counts for odd-odd, odd-even, and even-odd boards, and `(25, 25)`,
  `(25, 26)`, `(26, 26)` checks.

## Formalization Notes

None in the mathematical formulas formalized here (`O4_til.tex:520` and `O4_til.tex:625` contain
purely typographical table-header and fourth-branch condition typos noted in `README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2505_12776

open Finset

/-! ### Odd-Coordinate Subgrid Helpers -/

section Helpers

private lemma isIndepSet_kingGraph_iff {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} :
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _) ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        u.1.1 + 1 < v.1.1 ∨ v.1.1 + 1 < u.1.1 ∨ u.1.2 + 1 < v.1.2 ∨ v.1.2 + 1 < u.1.2 := by
  rw [SimpleGraph.isIndepSet_iff]
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · have hadj := h hu hv huv; dsimp only at hadj
    rw [Combinatorics.Chessboard.kingGraph_adj, Combinatorics.Chessboard.kingAdj_def] at hadj
    have hne : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
    by_contra hnot; push Not at hnot
    exact hadj ⟨hne, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · dsimp only; rw [Combinatorics.Chessboard.kingGraph_adj, Combinatorics.Chessboard.kingAdj_def]
    rintro ⟨_, h1, h2⟩
    rcases abs_le.mp h1 with ⟨_, _⟩; rcases abs_le.mp h2 with ⟨_, _⟩
    rcases h u hu v hv huv with hlt | hlt | hlt | hlt <;> linarith

private def oddGridEmbed (m n : ℕ) :
    Fin ((m + 1) / 2) × Fin ((n + 1) / 2) ↪ Combinatorics.Chessboard.rectBoard m n where
  toFun p := ⟨(2 * (p.1 : ℤ) + 1, 2 * (p.2 : ℤ) + 1), by
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]; omega⟩
  inj' p q h := by
    have h1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.1) h
    have h2 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.2) h
    dsimp at h1 h2; ext <;> omega

private lemma oddGridEmbed_apply (m n : ℕ) (p : Fin ((m + 1) / 2) × Fin ((n + 1) / 2)) :
    (oddGridEmbed m n p).1 = (2 * (p.1 : ℤ) + 1, 2 * (p.2 : ℤ) + 1) := rfl

private def oddGridSet (m n : ℕ) : Finset (Combinatorics.Chessboard.rectBoard m n) :=
  Finset.univ.map (oddGridEmbed m n)

private lemma card_oddGridSet (m n : ℕ) :
    (oddGridSet m n).card = ((m + 1) / 2) * ((n + 1) / 2) := by
  rw [oddGridSet, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

private lemma oddGridSet_isIndepSet (m n : ℕ) : oddGridSet m n ∈ kingIndepSets m n := by
  rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff]
  intro u hu v hv huv
  rw [oddGridSet, Finset.mem_map] at hu hv
  obtain ⟨p, _, rfl⟩ := hu; obtain ⟨q, _, rfl⟩ := hv
  have hpq : p ≠ q := fun hEq ↦ huv (congrArg (oddGridEmbed m n) hEq)
  rw [oddGridEmbed_apply, oddGridEmbed_apply]
  by_cases h1 : p.1 = q.1
  · have h2 : (p.2 : ℕ) ≠ (q.2 : ℕ) := fun hEq ↦ hpq (Prod.ext h1 (Fin.ext hEq))
    omega
  · have h1' : (p.1 : ℕ) ≠ (q.1 : ℕ) := fun hEq ↦ h1 (Fin.ext hEq)
    omega

private lemma subset_mem_kingIndepSets {m n : ℕ}
    {S T : Finset (Combinatorics.Chessboard.rectBoard m n)}
    (hT : T ∈ kingIndepSets m n) (hST : S ⊆ T) : S ∈ kingIndepSets m n := by
  rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff] at hT ⊢
  exact fun u hu v hv huv ↦ hT u (hST hu) v (hST hv) huv

end Helpers

/-! ### Independence Number and Modulo-85 Constrained Enumeration Recovery -/

section MaximumIndependentSets

/-- Maximum independent set size `\lfloor (m + 1) / 2 \rfloor \lfloor (n + 1) / 2 \rfloor`
of the `m \times n` king graph. -/
def maxKingIndepNum (m n : ℕ) : ℕ := ((m + 1) / 2) * ((n + 1) / 2)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.maxKingIndepNum`. -/
theorem maxKingIndepNum_def (m n : ℕ) :
    maxKingIndepNum m n = ((m + 1) / 2) * ((n + 1) / 2) := rfl

/-- Symmetry of `maxKingIndepNum`: `maxKingIndepNum m n = maxKingIndepNum n m`. -/
theorem maxKingIndepNum_comm (m n : ℕ) : maxKingIndepNum m n = maxKingIndepNum n m :=
  Nat.mul_comm _ _

private def blockMap (m n : ℕ) (u : Combinatorics.Chessboard.rectBoard m n) :
    Fin ((m + 1) / 2) × Fin ((n + 1) / 2) :=
  ( ⟨(u.1.1 - 1).toNat / 2, by have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2; omega⟩,
    ⟨(u.1.2 - 1).toNat / 2, by
      have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2; omega⟩ )

private lemma blockMap_fst_eq {m n : ℕ} {u : Combinatorics.Chessboard.rectBoard m n}
    {i : Fin ((m + 1) / 2)} (h : (blockMap m n u).1 = i) :
    u.1.1 = 2 * (i : ℤ) + 1 ∨ u.1.1 = 2 * (i : ℤ) + 2 := by
  have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
  have hv : (u.1.1 - 1).toNat / 2 = (i : ℕ) := congrArg Fin.val h
  omega

private lemma blockMap_snd_eq {m n : ℕ} {u : Combinatorics.Chessboard.rectBoard m n}
    {j : Fin ((n + 1) / 2)} (h : (blockMap m n u).2 = j) :
    u.1.2 = 2 * (j : ℤ) + 1 ∨ u.1.2 = 2 * (j : ℤ) + 2 := by
  have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
  have hv : (u.1.2 - 1).toNat / 2 = (j : ℕ) := congrArg Fin.val h
  omega

private lemma blockMap_injOn_of_isIndep {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} (hS : S ∈ kingIndepSets m n) :
    Set.InjOn (blockMap m n) (S : Set (Combinatorics.Chessboard.rectBoard m n)) := by
  intro u hu v hv hEq; by_contra huv
  have hux := blockMap_fst_eq (congrArg Prod.fst hEq)
  have huy := blockMap_snd_eq (congrArg Prod.snd hEq)
  have hvx := blockMap_fst_eq (rfl : (blockMap m n v).1 = (blockMap m n v).1)
  have hvy := blockMap_snd_eq (rfl : (blockMap m n v).2 = (blockMap m n v).2)
  have hsep := (isIndepSet_kingGraph_iff.mp (mem_kingIndepSets_iff.mp hS)) u hu v hv huv
  omega

/-- Every independent set of `K_{m \times n}` has at most `maxKingIndepNum m n` vertices. -/
theorem card_le_maxKingIndepNum {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} (hS : S ∈ kingIndepSets m n) :
    S.card ≤ maxKingIndepNum m n := by
  calc
    S.card = (S.image (blockMap m n)).card :=
      (Finset.card_image_of_injOn (blockMap_injOn_of_isIndep hS)).symm
    _ ≤ Fintype.card (Fin ((m + 1) / 2) × Fin ((n + 1) / 2)) := Finset.card_le_univ _
    _ = maxKingIndepNum m n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, maxKingIndepNum_def]

/-- No `c`-vertex independent set exists in `K_{m \times n}` when `maxKingIndepNum m n < c`. -/
theorem kingNIndepCount_eq_zero_of_gt {m n c : ℕ} (hc : maxKingIndepNum m n < c) :
    kingNIndepCount m n c = 0 := by
  rw [kingNIndepCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS; rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS
  have hle := card_le_maxKingIndepNum (mem_kingIndepSets_iff.mpr hS.1); omega

/-- The independence number of the `m \times n` king graph equals `maxKingIndepNum m n`. -/
theorem indepNum_kingGraph_eq (m n : ℕ) :
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m n)).indepNum = maxKingIndepNum m n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ :=
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    exact card_le_maxKingIndepNum (mem_kingIndepSets_iff.mpr hS.isIndepSet)
  · rw [maxKingIndepNum_def, ← card_oddGridSet m n]
    exact (mem_kingIndepSets_iff.mp (oddGridSet_isIndepSet m n)).card_le_indepNum

/-- For every `c \le maxKingIndepNum m n`, there exists at least one `c`-vertex independent set
in `K_{m \times n}`. -/
theorem kingNIndepCount_pos_of_le {m n c : ℕ} (hc : c ≤ maxKingIndepNum m n) :
    1 ≤ kingNIndepCount m n c := by
  have hc' : c ≤ (oddGridSet m n).card := by
    rw [card_oddGridSet, ← maxKingIndepNum_def]; exact hc
  obtain ⟨S, hSub, hcard⟩ := Finset.exists_subset_card_eq hc'
  rw [kingNIndepCount_def, Finset.one_le_card]
  exact ⟨S, mem_kingNIndepSets_iff.mpr
    ⟨mem_kingIndepSets_iff.mp (subset_mem_kingIndepSets (oddGridSet_isIndepSet m n) hSub), hcard⟩⟩

/-- Exact support characterization of `N_{m \times n, c}`: `N_{m \times n, c} \ne 0` iff
`c \le maxKingIndepNum m n`. -/
theorem kingNIndepCount_ne_zero_iff {m n c : ℕ} :
    kingNIndepCount m n c ≠ 0 ↔ c ≤ maxKingIndepNum m n :=
  ⟨fun hne ↦ by by_contra hlt; push Not at hlt; exact hne (kingNIndepCount_eq_zero_of_gt hlt),
   fun hle ↦ Nat.ne_of_gt (kingNIndepCount_pos_of_le hle)⟩

/-- Number of independent sets of `K_{m \times n}` whose vertex count is congruent to `r`
modulo `K`. -/
def kingNIndepCountMod (m n K r : ℕ) : ℕ :=
  ((kingIndepSets m n).filter fun S ↦ S.card % K = r).card

/-- Definitional unfolding of `Papers.arxiv_2505_12776.kingNIndepCountMod`. -/
theorem kingNIndepCountMod_def (m n K r : ℕ) :
    kingNIndepCountMod m n K r =
      ((kingIndepSets m n).filter fun S ↦ S.card % K = r).card := rfl

private lemma kingNIndepCountMod_eq_sum_lt {m n K r B : ℕ} (hB : maxKingIndepNum m n < B) :
    kingNIndepCountMod m n K r =
      ∑ k ∈ (Finset.range B).filter (fun k ↦ k % K = r), kingNIndepCount m n k := by
  have hunion :
      ((Finset.range B).filter (fun k ↦ k % K = r)).biUnion (kingNIndepSets m n) =
        (kingIndepSets m n).filter (fun S ↦ S.card % K = r) := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, mem_kingNIndepSets_iff,
      SimpleGraph.isNIndepSet_iff, mem_kingIndepSets_iff]
    refine ⟨fun ⟨_, ⟨_, hmod⟩, hS, hcard⟩ ↦ ⟨hS, hcard.symm ▸ hmod⟩, fun ⟨hS, hmod⟩ ↦ ?_⟩
    have hle := card_le_maxKingIndepNum (mem_kingIndepSets_iff.mpr hS)
    exact ⟨S.card, ⟨lt_of_le_of_lt hle hB, hmod⟩, hS, rfl⟩
  have hdisj :
      Set.PairwiseDisjoint (((Finset.range B).filter fun k ↦ k % K = r) : Set ℕ)
        (kingNIndepSets m n) := by
    intro c₁ _ c₂ _ hne
    change Disjoint (kingNIndepSets m n c₁) (kingNIndepSets m n c₂)
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS₁ hS₂
    exact hne (hS₁.2.symm.trans hS₂.2)
  rw [kingNIndepCountMod_def, ← hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun k _ ↦ (kingNIndepCount_def m n k).symm

/-- Decomposition of the modulo-`K` count into a sum of residue-class counts `N_{m \times n, k}`
whenever `maxKingIndepNum m n < 2 * K` and `K \le c < 2 * K`. -/
theorem kingNIndepCountMod_eq_add {m n K c : ℕ} (hK : 1 ≤ K)
    (hmax : maxKingIndepNum m n < 2 * K) (hc_lo : K ≤ c) (hc_hi : c < 2 * K) :
    kingNIndepCountMod m n K (c % K) =
      kingNIndepCount m n (c - K) + kingNIndepCount m n c := by
  rw [kingNIndepCountMod_eq_sum_lt hmax]
  have hfilter :
      (Finset.range (2 * K)).filter (fun k ↦ k % K = c % K) = {c - K, c} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    have hc_mod : c % K = c - K := by
      calc
        c % K = (c - K + K) % K := congrArg (· % K) (by omega)
        _ = (c - K) % K := Nat.add_mod_right (c - K) K
        _ = c - K := Nat.mod_eq_of_lt (by omega)
    constructor
    · rintro ⟨hk_lt, hk_mod⟩
      have hdiv := Nat.div_add_mod k K
      have hq_lt : k / K < 2 := by
        by_contra hge
        have hge2 : 2 ≤ k / K := by generalize k / K = q at hge; omega
        have hmul : K * 2 ≤ K * (k / K) := Nat.mul_le_mul_left K hge2
        omega
      have hq_cases : k / K = 0 ∨ k / K = 1 := by
        generalize k / K = q at hq_lt; omega
      rcases hq_cases with hq0 | hq1
      · left; rw [hq0, hk_mod, hc_mod] at hdiv; omega
      · right; rw [hq1, hk_mod, hc_mod] at hdiv; omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, (Nat.mod_eq_of_lt (by omega)).trans hc_mod.symm⟩
      · exact ⟨hc_hi, rfl⟩
  rw [hfilter, Finset.sum_pair (by omega)]

/-- Modulo-`K` subtraction recovery: when `maxKingIndepNum m n < 2 * K`, any count
`N_{m \times n, c}` with `K \le c < 2 * K` equals the modulo-`K` residue count minus
`N_{m \times n, c - K}`. -/
theorem kingNIndepCount_eq_mod_sub {m n K c : ℕ} (hK : 1 ≤ K)
    (hmax : maxKingIndepNum m n < 2 * K) (hc_lo : K ≤ c) (hc_hi : c < 2 * K) :
    kingNIndepCount m n c =
      kingNIndepCountMod m n K (c % K) - kingNIndepCount m n (c - K) := by
  rw [kingNIndepCountMod_eq_add hK hmax hc_lo hc_hi, Nat.add_sub_cancel_left]

/-- Modulo-`85` subtraction recovery for boards with `maxKingIndepNum m n \le 169`: every count
`N_{m \times n, c}` in the upper range `85 < c \le 169` is recovered from the modulo-`85` bucket
count minus the `\le 85`-truncated count `N_{m \times n, c - 85}` (`c - 85 \le 85`). -/
theorem kingNIndepCount_eq_mod85_sub {m n c : ℕ}
    (hmax : maxKingIndepNum m n ≤ 169) (hc_lo : 85 < c) (hc_hi : c ≤ 169) :
    c - 85 ≤ 85 ∧
      kingNIndepCount m n c =
        kingNIndepCountMod m n 85 (c % 85) - kingNIndepCount m n (c - 85) :=
  ⟨by omega, kingNIndepCount_eq_mod_sub (by omega) (by omega) (by omega) (by omega)⟩

/-! ### Closed-Form Counts of Maximum Independent Sets by Board Parity -/

private lemma blockMap_image_eq_univ_of_max {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)}
    (hS : S ∈ kingNIndepSets m n (maxKingIndepNum m n)) :
    S.image (blockMap m n) = Finset.univ := by
  rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (blockMap_injOn_of_isIndep (mem_kingIndepSets_iff.mpr hS.1)), hS.2,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, maxKingIndepNum_def]

private lemma mem_odd_col_of_max_aux {a n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard (2 * a + 1) n)}
    (hS : S ∈ kingNIndepSets (2 * a + 1) n (maxKingIndepNum (2 * a + 1) n))
    (j : Fin ((n + 1) / 2)) :
    ∀ d : ℕ, ∀ i : Fin (((2 * a + 1) + 1) / 2), (i : ℕ) + d = a →
      ∀ u ∈ S, blockMap (2 * a + 1) n u = (i, j) → u.1.1 = 2 * (i : ℤ) + 1 := by
  intro d
  induction d with
  | zero =>
    intro i hi u _ hbu
    have huB := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
    have hbi : (blockMap (2 * a + 1) n u).1 = i := congrArg Prod.fst hbu
    have hux := blockMap_fst_eq hbi; omega
  | succ d ih =>
    intro i hi u huS hbu
    have hbi : (blockMap (2 * a + 1) n u).1 = i := congrArg Prod.fst hbu
    have hbj : (blockMap (2 * a + 1) n u).2 = j := congrArg Prod.snd hbu
    have hux := blockMap_fst_eq hbi
    have huy := blockMap_snd_eq hbj
    let i' : Fin (((2 * a + 1) + 1) / 2) := ⟨i + 1, by omega⟩
    have hmem' : (i', j) ∈ S.image (blockMap (2 * a + 1) n) :=
      blockMap_image_eq_univ_of_max hS ▸ Finset.mem_univ _
    rw [Finset.mem_image] at hmem'; obtain ⟨w, hwS, hbw⟩ := hmem'
    have hw_col := ih i' (by dsimp [i']; omega) w hwS hbw
    have hwbj : (blockMap (2 * a + 1) n w).2 = j := congrArg Prod.snd hbw
    have hwy := blockMap_snd_eq hwbj
    have hi'_val : (i' : ℤ) = (i : ℤ) + 1 := by simp [i']
    rw [hi'_val] at hw_col
    have hne : u ≠ w := by
      intro hEq; subst hEq
      have : (i : ℕ) = (i' : ℕ) := congrArg Fin.val (hbi.symm.trans (congrArg Prod.fst hbw))
      dsimp [i'] at this; omega
    rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS
    have hsep := (isIndepSet_kingGraph_iff.mp hS.1) u huS w hwS hne
    omega

private lemma mem_odd_col_of_max {m n : ℕ} (hm : Odd m)
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)}
    (hS : S ∈ kingNIndepSets m n (maxKingIndepNum m n))
    {u : Combinatorics.Chessboard.rectBoard m n} (hu : u ∈ S) :
    u.1.1 = 2 * ((blockMap m n u).1 : ℤ) + 1 := by
  obtain ⟨a, rfl⟩ := hm
  exact mem_odd_col_of_max_aux hS (blockMap (2 * a + 1) n u).2
    (a - (blockMap (2 * a + 1) n u).1) (blockMap (2 * a + 1) n u).1 (by omega) u hu rfl

private def swapRectBoard (m n : ℕ) :
    Combinatorics.Chessboard.rectBoard m n ≃ Combinatorics.Chessboard.rectBoard n m where
  toFun u := ⟨Prod.swap u.1, by
    have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]; exact ⟨hu.2.2.1, hu.2.2.2, hu.1, hu.2.1⟩⟩
  invFun v := ⟨Prod.swap v.1, by
    have hv := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]; exact ⟨hv.2.2.1, hv.2.2.2, hv.1, hv.2.1⟩⟩
  left_inv u := Subtype.ext (Prod.swap_swap u.1)
  right_inv v := Subtype.ext (Prod.swap_swap v.1)

private lemma swapRectBoard_apply (m n : ℕ) (u : Combinatorics.Chessboard.rectBoard m n) :
    (swapRectBoard m n u).1 = Prod.swap u.1 := rfl

private lemma blockMap_swap_fst (m n : ℕ) (u : Combinatorics.Chessboard.rectBoard m n) :
    ((blockMap n m (swapRectBoard m n u)).1 : ℕ) = ((blockMap m n u).2 : ℕ) := rfl

/-- When both `m` and `n` are odd, `K_{m \times n}` has a unique maximum independent set:
`N_{m \times n, \max} = 1`. -/
theorem kingNIndepCount_max_of_odd_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    kingNIndepCount m n (maxKingIndepNum m n) = 1 := by
  rw [kingNIndepCount_def, Finset.card_eq_one]
  refine ⟨oddGridSet m n, Finset.ext fun S ↦ ?_⟩
  rw [Finset.mem_singleton]; constructor
  · intro hS; have hSorig := hS; rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS
    have hSswap : S.map (swapRectBoard m n).toEmbedding ∈
        kingNIndepSets n m (maxKingIndepNum n m) := by
      rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff]
      refine ⟨?_, by rw [Finset.card_map, hS.2, maxKingIndepNum_comm]⟩
      rw [isIndepSet_kingGraph_iff]; intro a ha b hb hab; rw [Finset.mem_map] at ha hb
      obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
      have hsep := (isIndepSet_kingGraph_iff.mp hS.1) u hu v hv
        (fun hEq ↦ hab (congrArg (swapRectBoard m n).toEmbedding hEq))
      change (swapRectBoard m n u).1.1 + 1 < (swapRectBoard m n v).1.1 ∨
        (swapRectBoard m n v).1.1 + 1 < (swapRectBoard m n u).1.1 ∨
        (swapRectBoard m n u).1.2 + 1 < (swapRectBoard m n v).1.2 ∨
        (swapRectBoard m n v).1.2 + 1 < (swapRectBoard m n u).1.2
      rw [swapRectBoard_apply, swapRectBoard_apply]
      rcases hsep with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      have hx := mem_odd_col_of_max hm hSorig hu
      have hy := mem_odd_col_of_max hn hSswap (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
      have hy' : u.1.2 = 2 * ((blockMap m n u).2 : ℤ) + 1 := by
        rw [← blockMap_swap_fst m n u]; exact hy
      have huEq : u = oddGridEmbed m n (blockMap m n u) :=
        Subtype.ext (by rw [oddGridEmbed_apply]; exact Prod.ext hx hy')
      rw [huEq, oddGridSet, Finset.mem_map]; exact ⟨blockMap m n u, Finset.mem_univ _, rfl⟩
    · rw [card_oddGridSet, ← maxKingIndepNum_def, hS.2]
  · rintro rfl; rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff]
    exact ⟨mem_kingIndepSets_iff.mp (oddGridSet_isIndepSet m n),
      by rw [card_oddGridSet, maxKingIndepNum_def]⟩

private def oddEvenEmbed (m n : ℕ) (hn : Even n)
    (g : Fin ((m + 1) / 2) → Fin ((n + 1) / 2 + 1)) :
    Fin ((m + 1) / 2) × Fin ((n + 1) / 2) ↪ Combinatorics.Chessboard.rectBoard m n where
  toFun p := ⟨(2 * (p.1 : ℤ) + 1,
      2 * (p.2 : ℤ) + 1 + if (p.2 : ℕ) < (g p.1 : ℕ) then 0 else 1), by
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]; obtain ⟨k, rfl⟩ := hn; split_ifs <;> omega⟩
  inj' p q h := by
    have h1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.1) h
    have h2 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.2) h
    dsimp at h1 h2; split_ifs at h2 <;> ext <;> omega

private lemma oddEvenEmbed_apply (m n : ℕ) (hn : Even n)
    (g : Fin ((m + 1) / 2) → Fin ((n + 1) / 2 + 1))
    (p : Fin ((m + 1) / 2) × Fin ((n + 1) / 2)) :
    (oddEvenEmbed m n hn g p).1 = (2 * (p.1 : ℤ) + 1,
      2 * (p.2 : ℤ) + 1 + if (p.2 : ℕ) < (g p.1 : ℕ) then 0 else 1) := rfl

private def oddEvenSet (m n : ℕ) (hn : Even n)
    (g : Fin ((m + 1) / 2) → Fin ((n + 1) / 2 + 1)) :
    Finset (Combinatorics.Chessboard.rectBoard m n) :=
  Finset.univ.map (oddEvenEmbed m n hn g)

private lemma oddEvenSet_mem {m n : ℕ} (hn : Even n)
    (g : Fin ((m + 1) / 2) → Fin ((n + 1) / 2 + 1)) :
    oddEvenSet m n hn g ∈ kingNIndepSets m n (maxKingIndepNum m n) := by
  rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, by
    rw [oddEvenSet, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, maxKingIndepNum_def]⟩
  rw [isIndepSet_kingGraph_iff]; intro u hu v hv huv
  rw [oddEvenSet, Finset.mem_map] at hu hv
  obtain ⟨p, _, rfl⟩ := hu; obtain ⟨q, _, rfl⟩ := hv
  have hpq : p ≠ q := fun hEq ↦ huv (congrArg (oddEvenEmbed m n hn g) hEq)
  rw [oddEvenEmbed_apply, oddEvenEmbed_apply]
  by_cases h1 : p.1 = q.1
  · have h2 : (p.2 : ℕ) ≠ (q.2 : ℕ) := fun hEq ↦ hpq (Prod.ext h1 (Fin.ext hEq))
    rw [h1]; split_ifs <;> omega
  · have h1' : (p.1 : ℕ) ≠ (q.1 : ℕ) := fun hEq ↦ h1 (Fin.ext hEq)
    omega

private lemma oddEvenSet_inj {m n : ℕ} (hn : Even n) :
    Function.Injective (oddEvenSet m n hn) := by
  intro g₁ g₂ hEq; funext i; ext; by_contra hne
  have witness : ∀ {f₁ f₂ : Fin ((m + 1) / 2) → Fin ((n + 1) / 2 + 1)},
      oddEvenSet m n hn f₁ = oddEvenSet m n hn f₂ → (f₁ i : ℕ) < (f₂ i : ℕ) → False := by
    intro f₁ f₂ hfEq hflt; let j : Fin ((n + 1) / 2) := ⟨f₁ i, by omega⟩
    have hmem : oddEvenEmbed m n hn f₂ (i, j) ∈ oddEvenSet m n hn f₁ := by
      rw [hfEq, oddEvenSet, Finset.mem_map]; exact ⟨(i, j), Finset.mem_univ _, rfl⟩
    rw [oddEvenSet, Finset.mem_map] at hmem; obtain ⟨q, _, hqEq⟩ := hmem
    have h1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.1) hqEq
    have h2 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.2) hqEq
    rw [oddEvenEmbed_apply, oddEvenEmbed_apply] at h1 h2; dsimp only at h1 h2
    have hqi : q.1 = i := Fin.ext (by omega)
    rw [hqi] at h2; split_ifs at h2 <;> dsimp [j] at * <;> omega
  rcases Nat.lt_or_gt.mp hne with h12 | h21
  · exact witness hEq h12
  · exact witness hEq.symm h21

private lemma card_fin_lt (k t : ℕ) (ht : t ≤ k) :
    (Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < t).card = t := by
  conv_rhs => rw [← Finset.card_range t]
  refine Finset.card_bij (fun x _ ↦ (x : ℕ)) ?_ ?_ ?_
  · intro x hx; rw [Finset.mem_filter] at hx; exact Finset.mem_range.mpr hx.2
  · intro x₁ _ x₂ _ hEq; exact Fin.ext hEq
  · intro m hm; rw [Finset.mem_range] at hm
    exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩

private lemma antitone_fin_iff_lt_card {k : ℕ} {P : Fin k → Prop} [DecidablePred P]
    (hstep : ∀ j : ℕ, ∀ hj : j + 1 < k, P ⟨j + 1, hj⟩ → P ⟨j, by omega⟩) (j : Fin k) :
    P j ↔ (j : ℕ) < (Finset.univ.filter P).card := by
  have hanti : ∀ j₁ j₂ : Fin k, (j₁ : ℕ) ≤ (j₂ : ℕ) → P j₂ → P j₁ := by
    suffices h : ∀ d : ℕ, ∀ j₁ j₂ : Fin k, (j₁ : ℕ) + d = (j₂ : ℕ) → P j₂ → P j₁ from
      fun j₁ j₂ hj12 ↦ h ((j₂ : ℕ) - (j₁ : ℕ)) j₁ j₂ (by omega)
    intro d; induction d with
    | zero => intro j₁ j₂ hEq hP; rwa [show j₁ = j₂ from Fin.ext (by omega)]
    | succ d ih =>
      intro j₁ j₂ hEq hP; have hj' : (j₁ : ℕ) + 1 < k := by omega
      exact hstep j₁ hj' (ih ⟨j₁ + 1, hj'⟩ j₂ (by dsimp; omega) hP)
  constructor
  · intro hj
    have hcard := Finset.card_le_card
      (s := Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < (j : ℕ) + 1)
      (t := Finset.univ.filter P) fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, hanti x j (by omega) hj⟩
    rw [card_fin_lt k ((j : ℕ) + 1) j.isLt] at hcard; omega
  · intro hj; by_contra hnot
    have hcard := Finset.card_le_card (s := Finset.univ.filter P)
      (t := Finset.univ.filter fun x : Fin k ↦ (x : ℕ) < j) fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge; exact hnot (hanti j x hge hx.2)
    rw [card_fin_lt k j j.isLt.le] at hcard; omega

private lemma oddEvenSet_surj {m n : ℕ} (hm : Odd m) (hn : Even n)
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)}
    (hS : S ∈ kingNIndepSets m n (maxKingIndepNum m n)) :
    ∃ g : Fin ((m + 1) / 2) → Fin ((n + 1) / 2 + 1), oddEvenSet m n hn g = S := by
  classical
  have hSorig := hS; have huniv := blockMap_image_eq_univ_of_max hS
  rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS
  let P (i : Fin ((m + 1) / 2)) (j : Fin ((n + 1) / 2)) : Prop :=
    ∃ u ∈ S, blockMap m n u = (i, j) ∧ u.1.2 = 2 * (j : ℤ) + 1
  let g : Fin ((m + 1) / 2) → Fin ((n + 1) / 2 + 1) := fun i ↦
    ⟨(Finset.univ.filter (P i)).card, Nat.lt_succ_of_le (by
      simpa using (Finset.card_le_univ (Finset.univ.filter (P i))))⟩
  refine ⟨g, ?_⟩
  have hPstep : ∀ i : Fin ((m + 1) / 2), ∀ j : ℕ, ∀ hj : j + 1 < (n + 1) / 2,
      P i ⟨j + 1, hj⟩ → P i ⟨j, by omega⟩ := by
    intro i j hj ⟨u₂, hu₂S, hbu₂, hy₂⟩
    have hmem₁ : (i, ⟨j, by omega⟩) ∈ S.image (blockMap m n) := huniv ▸ Finset.mem_univ _
    rw [Finset.mem_image] at hmem₁; obtain ⟨u₁, hu₁S, hbu₁⟩ := hmem₁
    refine ⟨u₁, hu₁S, hbu₁, ?_⟩
    have hx₁ := mem_odd_col_of_max hm hSorig hu₁S; have hx₂ := mem_odd_col_of_max hm hSorig hu₂S
    have hfx₁ : (blockMap m n u₁).1 = i := congrArg Prod.fst hbu₁
    have hfx₂ : (blockMap m n u₂).1 = i := congrArg Prod.fst hbu₂
    have hfy₁ : (blockMap m n u₁).2 = ⟨j, by omega⟩ := congrArg Prod.snd hbu₁
    have huy₁ := blockMap_snd_eq hfy₁
    have hu_ne : u₁ ≠ u₂ := fun hEq ↦ by
      subst hEq; have : j = j + 1 := congrArg Fin.val (hfy₁.symm.trans (congrArg Prod.snd hbu₂))
      omega
    have hsep := (isIndepSet_kingGraph_iff.mp hS.1) u₁ hu₁S u₂ hu₂S hu_ne
    change u₁.1.2 = 2 * (j : ℤ) + 1 ∨ u₁.1.2 = 2 * (j : ℤ) + 2 at huy₁
    change u₂.1.2 = 2 * ((j + 1 : ℕ) : ℤ) + 1 at hy₂; push_cast at hy₂
    rw [hx₁, hx₂, hfx₁, hfx₂] at hsep
    change u₁.1.2 = 2 * (j : ℤ) + 1; omega
  apply Finset.eq_of_subset_of_card_le
  · intro v hv; rw [oddEvenSet, Finset.mem_map] at hv; obtain ⟨⟨i, j⟩, _, rfl⟩ := hv
    have hmem : (i, j) ∈ S.image (blockMap m n) := huniv ▸ Finset.mem_univ _
    rw [Finset.mem_image] at hmem; obtain ⟨u, huS, hbu⟩ := hmem
    have hx := mem_odd_col_of_max hm hSorig huS
    have hfx : (blockMap m n u).1 = i := congrArg Prod.fst hbu
    have hfy : (blockMap m n u).2 = j := congrArg Prod.snd hbu
    have hxEq : u.1.1 = 2 * (i : ℤ) + 1 := by rw [hx, hfx]
    have hyEq : u.1.2 = 2 * (j : ℤ) + 1 + if (j : ℕ) < (g i : ℕ) then 0 else 1 := by
      have hiff := antitone_fin_iff_lt_card (hPstep i) j
      change P i j ↔ (j : ℕ) < (g i : ℕ) at hiff
      split_ifs with hjlt
      · obtain ⟨u', hu'S, hbu', hy'⟩ := hiff.mpr hjlt
        rwa [blockMap_injOn_of_isIndep (mem_kingIndepSets_iff.mpr hS.1)
          huS hu'S (hbu.trans hbu'.symm)]
      · have hnotP : ¬ P i j := fun hP ↦ hjlt (hiff.mp hP)
        have huy := blockMap_snd_eq hfy
        have hne : u.1.2 ≠ 2 * (j : ℤ) + 1 := fun hy ↦ hnotP ⟨u, huS, hbu, hy⟩
        omega
    have hvEq : oddEvenEmbed m n hn g (i, j) = u :=
      Subtype.ext (by rw [oddEvenEmbed_apply]; exact Prod.ext hxEq.symm hyEq.symm)
    rwa [hvEq]
  · rw [oddEvenSet, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, ← maxKingIndepNum_def, hS.2]

/-- When `m` is odd and `n` is even, the number of maximum independent sets in `K_{m \times n}`
is `(n / 2 + 1) ^ ((m + 1) / 2)`. -/
theorem kingNIndepCount_max_of_odd_even {m n : ℕ} (hm : Odd m) (hn : Even n) :
    kingNIndepCount m n (maxKingIndepNum m n) = (n / 2 + 1) ^ ((m + 1) / 2) := by
  rw [kingNIndepCount_def]
  have hcard : (kingNIndepSets m n (maxKingIndepNum m n)).card =
      Fintype.card (Fin ((m + 1) / 2) → Fin ((n + 1) / 2 + 1)) := by
    rw [← Finset.card_univ]
    refine (Finset.card_bij (fun g _ ↦ oddEvenSet m n hn g) ?_ ?_ ?_).symm
    · intro g _; exact oddEvenSet_mem hn g
    · intro g₁ _ g₂ _ hEq; exact oddEvenSet_inj hn hEq
    · intro S hS; obtain ⟨g, hg⟩ := oddEvenSet_surj hm hn hS; exact ⟨g, Finset.mem_univ g, hg⟩
  have hn_div : (n + 1) / 2 = n / 2 := by obtain ⟨k, rfl⟩ := hn; omega
  rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hn_div]

/-- When `m` is even and `n` is odd, the number of maximum independent sets in `K_{m \times n}`
is `(m / 2 + 1) ^ ((n + 1) / 2)`. -/
theorem kingNIndepCount_max_of_even_odd {m n : ℕ} (hm : Even m) (hn : Odd n) :
    kingNIndepCount m n (maxKingIndepNum m n) = (m / 2 + 1) ^ ((n + 1) / 2) := by
  rw [kingNIndepCount_comm, maxKingIndepNum_comm, kingNIndepCount_max_of_odd_even hn hm]

/-- Concrete independence number evaluation `maxKingIndepNum 25 25 = 169`. -/
theorem maxKingIndepNum_25_25 : maxKingIndepNum 25 25 = 169 := by rw [maxKingIndepNum_def]

/-- Concrete independence number evaluation `maxKingIndepNum 25 26 = 169`. -/
theorem maxKingIndepNum_25_26 : maxKingIndepNum 25 26 = 169 := by rw [maxKingIndepNum_def]

/-- Concrete independence number evaluation `maxKingIndepNum 26 26 = 169`. -/
theorem maxKingIndepNum_26_26 : maxKingIndepNum 26 26 = 169 := by rw [maxKingIndepNum_def]

/-- Concrete maximum independent set count `N_{25 \times 25, 169} = 1`. -/
theorem kingNIndepCount_25_25_169 : kingNIndepCount 25 25 169 = 1 := by
  have hm : Odd 25 := ⟨12, rfl⟩
  simpa [maxKingIndepNum_25_25] using kingNIndepCount_max_of_odd_odd hm hm

/-- Concrete maximum independent set count `N_{25 \times 26, 169} = 14 ^ 13`. -/
theorem kingNIndepCount_25_26_169 : kingNIndepCount 25 26 169 = 14 ^ 13 := by
  have hm : Odd 25 := ⟨12, rfl⟩; have hn : Even 26 := ⟨13, rfl⟩
  simpa [maxKingIndepNum_25_26] using kingNIndepCount_max_of_odd_even hm hn

/-! ### Exact `1 × n` Vertex-Restricted Binomial Formula -/

private def liftRowLe {m m' : ℕ} (hm : m ≤ m') :
    Combinatorics.Chessboard.rectBoard m 1 ↪ Combinatorics.Chessboard.rectBoard m' 1 where
  toFun u := ⟨u.1, by
    have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]; exact ⟨hu.1, by omega, hu.2.2.1, hu.2.2.2⟩⟩
  inj' _ _ h :=
    Subtype.ext (congrArg (fun z : Combinatorics.Chessboard.rectBoard m' 1 ↦ z.1) h)

private lemma liftRowLe_apply {m m' : ℕ} (hm : m ≤ m')
    (u : Combinatorics.Chessboard.rectBoard m 1) : (liftRowLe hm u).1 = u.1 := rfl

private def restrictRowLe {m m' : ℕ} (hm : m ≤ m')
    (S : Finset (Combinatorics.Chessboard.rectBoard m' 1)) :
    Finset (Combinatorics.Chessboard.rectBoard m 1) :=
  Finset.univ.filter fun u ↦ liftRowLe hm u ∈ S

private lemma mem_restrictRowLe_iff {m m' : ℕ} (hm : m ≤ m')
    {S : Finset (Combinatorics.Chessboard.rectBoard m' 1)}
    {u : Combinatorics.Chessboard.rectBoard m 1} :
    u ∈ restrictRowLe hm S ↔ liftRowLe hm u ∈ S := by
  simp only [restrictRowLe, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma isIndepSet_restrictRowLe {m m' : ℕ} (hm : m ≤ m')
    {S : Finset (Combinatorics.Chessboard.rectBoard m' 1)} (hS : S ∈ kingIndepSets m' 1) :
    restrictRowLe hm S ∈ kingIndepSets m 1 := by
  rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff] at hS ⊢
  intro u hu v hv huv; rw [mem_restrictRowLe_iff] at hu hv
  have hsep := hS _ hu _ hv ((liftRowLe hm).injective.ne huv)
  rwa [liftRowLe_apply, liftRowLe_apply] at hsep

private lemma restrictRowLe_map {m m' : ℕ} (hm : m ≤ m')
    (T : Finset (Combinatorics.Chessboard.rectBoard m 1)) :
    restrictRowLe hm (T.map (liftRowLe hm)) = T := by
  ext u; rw [mem_restrictRowLe_iff, Finset.mem_map]
  exact ⟨fun ⟨v, hv, hEq⟩ ↦ (liftRowLe hm).injective hEq ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩

private def lastColOneVert (k : ℕ) : Combinatorics.Chessboard.rectBoard (k + 2) 1 :=
  ⟨(k + 2, 1), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩

private lemma lastColOneVert_apply (k : ℕ) :
    (lastColOneVert k).1 = (((k + 2 : ℕ) : ℤ), (1 : ℤ)) := rfl

private lemma liftRowLe_ne_last {m k : ℕ} (hm : m ≤ k + 1)
    (u : Combinatorics.Chessboard.rectBoard m 1) :
    liftRowLe (Nat.le_trans hm (Nat.le_succ _)) u ≠ lastColOneVert k := by
  intro hEq; have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
  have h1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard (k + 2) 1 ↦ z.1.1) hEq
  rw [liftRowLe_apply, lastColOneVert_apply] at h1; omega

private lemma card_kingNIndepSets_one_right_not_last (k c : ℕ) :
    ((kingNIndepSets (k + 2) 1 (c + 1)).filter fun S ↦ lastColOneVert k ∉ S).card =
      kingNIndepCount (k + 1) 1 (c + 1) := by
  rw [kingNIndepCount_def]; have hmle : k + 1 ≤ k + 2 := Nat.le_succ (k + 1)
  refine Finset.card_bij (fun S _ ↦ restrictRowLe hmle S) ?_ ?_ ?_
  · intro S hS; rw [Finset.mem_filter, mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS
    rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨mem_kingIndepSets_iff.mp (isIndepSet_restrictRowLe hmle
      (mem_kingIndepSets_iff.mpr hS.1.1)), ?_⟩
    have hsub : (restrictRowLe hmle S).map (liftRowLe hmle) = S := by
      ext x; rw [Finset.mem_map]
      refine ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ (mem_restrictRowLe_iff hmle).mp hu, fun hx ↦ ?_⟩
      have hxB := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
      have hx1 : x.1.1 ≤ k + 1 := by
        by_contra hgt
        exact hS.2 ((Subtype.ext (by rw [lastColOneVert_apply]; ext <;> omega) :
          x = lastColOneVert k) ▸ hx)
      let u : Combinatorics.Chessboard.rectBoard (k + 1) 1 :=
        ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hxB.1, hx1, hxB.2.2.1, hxB.2.2.2⟩⟩
      have huEq : liftRowLe hmle u = x := Subtype.ext (liftRowLe_apply hmle u)
      exact ⟨u, (mem_restrictRowLe_iff hmle).mpr (huEq ▸ hx), huEq⟩
    rw [← Finset.card_map (liftRowLe hmle), hsub, hS.1.2]
  · intro S₁ hS₁ S₂ hS₂ hEq; rw [Finset.mem_filter] at hS₁ hS₂; ext x
    have hxB := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
    by_cases hxLast : x.1.1 = ((k + 2 : ℕ) : ℤ)
    · have hxeq : x = lastColOneVert k :=
        Subtype.ext (by rw [lastColOneVert_apply]; ext <;> omega)
      rw [hxeq]; exact iff_of_false hS₁.2 hS₂.2
    · let u : Combinatorics.Chessboard.rectBoard (k + 1) 1 := ⟨x.1,
        Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hxB.1, by omega, hxB.2.2.1, hxB.2.2.2⟩⟩
      have hu1 : liftRowLe hmle u = x := Subtype.ext (liftRowLe_apply hmle u)
      simpa only [mem_restrictRowLe_iff, hu1] using Finset.ext_iff.mp hEq u
  · intro T hT; rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hT
    refine ⟨T.map (liftRowLe hmle), Finset.mem_filter.mpr ⟨?_, ?_⟩, restrictRowLe_map hmle T⟩
    · rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff]
      refine ⟨?_, by rw [Finset.card_map, hT.2]⟩
      rw [isIndepSet_kingGraph_iff]; intro a ha b hb hab; rw [Finset.mem_map] at ha hb
      obtain ⟨u, hu, rfl⟩ := ha; obtain ⟨v, hv, rfl⟩ := hb
      rw [liftRowLe_apply, liftRowLe_apply]
      exact (isIndepSet_kingGraph_iff.mp hT.1) u hu v hv fun hEq ↦ hab (by subst hEq; rfl)
    · rw [Finset.mem_map]; rintro ⟨u, _, huEq⟩; exact liftRowLe_ne_last le_rfl u huEq

private lemma card_kingNIndepSets_one_right_mem_last (k c : ℕ) :
    ((kingNIndepSets (k + 2) 1 (c + 1)).filter fun S ↦ lastColOneVert k ∈ S).card =
      kingNIndepCount k 1 c := by
  rw [kingNIndepCount_def]; have hmle : k ≤ k + 2 := Nat.le_add_right k 2
  refine Finset.card_bij (fun S _ ↦ restrictRowLe hmle S) ?_ ?_ ?_
  · intro S hS; rw [Finset.mem_filter, mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS
    rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨mem_kingIndepSets_iff.mp (isIndepSet_restrictRowLe hmle
      (mem_kingIndepSets_iff.mpr hS.1.1)), ?_⟩
    have hnot_adj : ∀ x ∈ S, x ≠ lastColOneVert k → x.1.1 ≤ k := by
      intro x hx hne; have hxB := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
      have hsep := (isIndepSet_kingGraph_iff.mp hS.1.1) x hx (lastColOneVert k) hS.2 hne
      rw [lastColOneVert_apply] at hsep; omega
    have hsub : (restrictRowLe hmle S).map (liftRowLe hmle) = S.erase (lastColOneVert k) := by
      ext x; rw [Finset.mem_map, Finset.mem_erase]
      refine ⟨fun ⟨u, hu, hEq⟩ ↦ ⟨hEq ▸ liftRowLe_ne_last (Nat.le_succ k) u,
          hEq ▸ (mem_restrictRowLe_iff hmle).mp hu⟩, ?_⟩
      rintro ⟨hne, hx⟩; have hxB := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
      let u : Combinatorics.Chessboard.rectBoard k 1 :=
        ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr
          ⟨hxB.1, hnot_adj x hx hne, hxB.2.2.1, hxB.2.2.2⟩⟩
      have huEq : liftRowLe hmle u = x := Subtype.ext (liftRowLe_apply hmle u)
      exact ⟨u, (mem_restrictRowLe_iff hmle).mpr (huEq ▸ hx), huEq⟩
    rw [← Finset.card_map (liftRowLe hmle), hsub, Finset.card_erase_of_mem hS.2, hS.1.2,
      Nat.add_sub_cancel]
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_filter, mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS₁ hS₂
    ext x; have hxB := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
    by_cases hxLast : x = lastColOneVert k
    · rw [hxLast]; exact iff_of_true hS₁.2 hS₂.2
    · by_cases hx1 : x.1.1 = ((k + 1 : ℕ) : ℤ)
      · exact iff_of_false
          (fun hxS ↦ by
            have hsep := (isIndepSet_kingGraph_iff.mp hS₁.1.1) x hxS _ hS₁.2 hxLast
            rw [lastColOneVert_apply] at hsep; omega)
          (fun hxS ↦ by
            have hsep := (isIndepSet_kingGraph_iff.mp hS₂.1.1) x hxS _ hS₂.2 hxLast
            rw [lastColOneVert_apply] at hsep; omega)
      · have hx_le_k : x.1.1 ≤ k := by
          by_contra hgt; apply hxLast; apply Subtype.ext; rw [lastColOneVert_apply]; ext <;> omega
        let u : Combinatorics.Chessboard.rectBoard k 1 := ⟨x.1,
          Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hxB.1, hx_le_k, hxB.2.2.1, hxB.2.2.2⟩⟩
        have hu1 : liftRowLe hmle u = x := Subtype.ext (liftRowLe_apply hmle u)
        simpa only [mem_restrictRowLe_iff, hu1] using Finset.ext_iff.mp hEq u
  · intro T hT; rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hT
    have hpNot : lastColOneVert k ∉ T.map (liftRowLe hmle) := by
      rw [Finset.mem_map]; rintro ⟨u, _, huEq⟩; exact liftRowLe_ne_last (Nat.le_succ k) u huEq
    refine ⟨(T.map (liftRowLe hmle)).cons (lastColOneVert k) hpNot,
      Finset.mem_filter.mpr ⟨?_, Finset.mem_cons_self _ _⟩, ?_⟩
    · rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff]
      refine ⟨?_, by rw [Finset.card_cons, Finset.card_map, hT.2]⟩
      rw [isIndepSet_kingGraph_iff]; intro a ha b hb hab
      simp only [Finset.mem_cons, Finset.mem_map] at ha hb
      rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨v, hv, rfl⟩
      · exact (hab rfl).elim
      · have hvB := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2
        rw [liftRowLe_apply, lastColOneVert_apply]; omega
      · have huB := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
        rw [liftRowLe_apply, lastColOneVert_apply]; omega
      · rw [liftRowLe_apply, liftRowLe_apply]
        exact (isIndepSet_kingGraph_iff.mp hT.1) u hu v hv fun hEq ↦ hab (by subst hEq; rfl)
    · ext u; rw [mem_restrictRowLe_iff, Finset.mem_cons, Finset.mem_map]
      refine ⟨?_, fun hu ↦ Or.inr ⟨u, hu, rfl⟩⟩
      rintro (hEq | ⟨v, hv, hvEq⟩)
      · exact (liftRowLe_ne_last (Nat.le_succ k) u hEq).elim
      · exact (liftRowLe hmle).injective hvEq ▸ hv

private lemma kingNIndepCount_zero_vertices (m n : ℕ) : kingNIndepCount m n 0 = 1 := by
  rw [kingNIndepCount_def, Finset.card_eq_one]
  refine ⟨∅, Finset.ext fun S ↦ ?_⟩
  rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff, Finset.mem_singleton]
  exact ⟨fun hS ↦ Finset.card_eq_zero.mp hS.2,
    fun h ↦ h ▸ ⟨by simp [SimpleGraph.isIndepSet_iff], rfl⟩⟩

private lemma kingNIndepCount_one_right_aux (m c : ℕ) :
    kingNIndepCount m 1 c = Nat.choose (m + 1 - c) c := by
  induction m using Nat.twoStepInduction generalizing c with
  | zero => cases c with
    | zero => rw [kingNIndepCount_zero_vertices]; decide
    | succ c =>
      rw [kingNIndepCount_eq_zero_of_gt (by rw [maxKingIndepNum_def]; omega),
        show 0 + 1 - (c + 1) = 0 by omega, Nat.choose_zero_succ]
  | one => cases c with
    | zero => rw [kingNIndepCount_zero_vertices]; decide
    | succ c => cases c with
      | zero =>
        rw [show kingNIndepCount 1 1 1 = 1 by
          simpa [maxKingIndepNum_def] using kingNIndepCount_max_of_odd_odd ⟨0, rfl⟩ ⟨0, rfl⟩]
        decide
      | succ c =>
        rw [kingNIndepCount_eq_zero_of_gt (by rw [maxKingIndepNum_def]; omega),
          show 1 + 1 - (c + 2) = 0 by omega, Nat.choose_zero_succ]
  | more k ih0 ih1 => cases c with
    | zero => rw [kingNIndepCount_zero_vertices, Nat.choose_zero_right]
    | succ c =>
      have hsplit :
          ((kingNIndepSets (k + 2) 1 (c + 1)).filter fun S ↦ lastColOneVert k ∈ S).card +
            ((kingNIndepSets (k + 2) 1 (c + 1)).filter fun S ↦ lastColOneVert k ∉ S).card =
          kingNIndepCount (k + 2) 1 (c + 1) := by
        rw [kingNIndepCount_def]; exact Finset.card_filter_add_card_filter_not _
      rw [← hsplit, card_kingNIndepSets_one_right_mem_last, card_kingNIndepSets_one_right_not_last,
        ih0 c, ih1 (c + 1)]
      by_cases hc : c ≤ k + 1
      · rw [show k + 1 + 1 - (c + 1) = k + 1 - c by omega,
          show k + 2 + 1 - (c + 1) = (k + 1 - c) + 1 by omega, Nat.choose_succ_succ, Nat.add_comm]
      · rw [show k + 1 + 1 - (c + 1) = 0 by omega, show k + 1 - c = 0 by omega,
          show k + 2 + 1 - (c + 1) = 0 by omega]
        cases c with | zero => omega | succ c' => simp

/-- Exact binomial formula for the `1 \times n` king graph:
`N_{1 \times n, c} = \binom{n + 1 - c}{c}`. -/
theorem kingNIndepCount_one_left (n c : ℕ) :
    kingNIndepCount 1 n c = Nat.choose (n + 1 - c) c := by
  rw [kingNIndepCount_comm, kingNIndepCount_one_right_aux]

end MaximumIndependentSets

end Papers.arxiv_2505_12776
