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

public import Papers.arxiv_2505_12776.FreeEnergy
public import Papers.arxiv_2505_12776.MaxIndepSet
public import Papers.arxiv_2505_12776.WeightedWangBijection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Weighted Narrow-Strip Recurrences and Asymptotic Free Energy

Formalization of Sections 4.2--4.3 of Kai Liang,
*Independent Set Enumeration in King Graphs by Tensor Network Contractions* (`arXiv:2505.12776v2`).

## Main declarations

- `Papers.arxiv_2505_12776.kingWeightedCount_one_right_rec`,
  `Papers.arxiv_2505_12776.kingWeightedCount_36_1`,
  `Papers.arxiv_2505_12776.kingWeightedCount_two_right_rec`,
  `Papers.arxiv_2505_12776.kingWeightedCount_36_2`:
  exact narrow-strip recurrences for `n = 1` and `n = 2` and table validations at `m = 36`.
- `Papers.arxiv_2505_12776.lambdaRect`,
  `Papers.arxiv_2505_12776.one_le_kingWeightedCount`,
  `Papers.arxiv_2505_12776.kingWeightedCount_le_maxKingIndepNum_mul`,
  `Papers.arxiv_2505_12776.four_mul_kingWeightedCount_le`,
  `Papers.arxiv_2505_12776.lambdaRect_le_kappaRect_add`,
  `Papers.arxiv_2505_12776.kingIndepCount_le_kingWeightedCount_of_three_le`,
  `Papers.arxiv_2505_12776.kappaRect_le_lambdaRect_of_three_le`,
  `Papers.arxiv_2505_12776.lambdaRect_one_one_ne_kappa`,
  `Papers.arxiv_2505_12776.tendsto_lambdaRect`:
  weighted average free energy `\lambda_{m \times n} = \ln W(m, n) / (m n)`, finite-rectangle
  upper and lower bounds against `\kappa_{m \times n}`, `(1, 1)` non-junk counterexample to the
  printed `m, n \to 0` limit, and two-dimensional convergence to `\kappa` as `m, n \to \infty`.

## Source correspondence

- Section 4.2 (`O4_til.tex`): `m = 36` strip table entries (`n = 1, 2`) and `\lambda_{m \times n}`.
- Section 4.3 (`O4_til.tex`): Proposition 4.1
  (`\lim_{m, n \to \infty} \lambda_{m \times n} = \kappa`) together with the bounding inequalities
  on `W(m, n)` and `\lambda_{m \times n}`.

## Formalization Notes

- `O4_til.tex:985` (Section 4.3, Proposition 4.1): the displayed formula prints
  `\lim_{m, n \to 0} \lambda_{m \times n} = \kappa` in place of `m, n \to \infty` (on the minimal
  nonempty board `(m, n) = (1, 1)`, `W(1, 1) = 1` and `\lambda_{1 \times 1} = 0 \ne \kappa`,
  verified in `lambdaRect_one_one_ne_kappa`; the proof on `O4_til.tex:998` takes `m, n \to \infty`,
  formalized in `tendsto_lambdaRect`).
-/

@[expose] public section

namespace Papers.arxiv_2505_12776

open Finset

/-! ### Narrow-Strip Recurrences and `m = 36` Table Validations -/

section WeightedNarrowStrips

private lemma isIndepSet_kingGraph_iff {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} :
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _) ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 < |u.1.1 - v.1.1| ∨ 1 < |u.1.2 - v.1.2| := by
  rw [SimpleGraph.isIndepSet_iff]
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · have hadj := h hu hv huv
    dsimp only at hadj
    rw [Combinatorics.Chessboard.kingGraph_adj, Combinatorics.Chessboard.kingAdj_def] at hadj
    have hne : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
    by_contra hnot
    push Not at hnot
    exact hadj ⟨hne, hnot.1, hnot.2⟩
  · dsimp only
    rw [Combinatorics.Chessboard.kingGraph_adj, Combinatorics.Chessboard.kingAdj_def]
    rintro ⟨_, h1, h2⟩
    rcases h u hu v hv huv with hlt | hlt <;> omega

private def liftBoardLe {m m' : ℕ} (hm : m ≤ m') (n : ℕ) :
    Combinatorics.Chessboard.rectBoard m n ↪ Combinatorics.Chessboard.rectBoard m' n where
  toFun u := ⟨u.1, by
    have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]
    exact ⟨hu.1, by omega, hu.2.2.1, hu.2.2.2⟩⟩
  inj' _ _ h := Subtype.ext (congrArg (fun z : Combinatorics.Chessboard.rectBoard m' n ↦ z.1) h)

private lemma liftBoardLe_apply {m m' : ℕ} (hm : m ≤ m') (n : ℕ)
    (u : Combinatorics.Chessboard.rectBoard m n) : (liftBoardLe hm n u).1 = u.1 := rfl

private def colSubsetLe {m m' : ℕ} (hm : m ≤ m') (n : ℕ)
    (S : Finset (Combinatorics.Chessboard.rectBoard m' n)) :
    Finset (Combinatorics.Chessboard.rectBoard m n) :=
  Finset.univ.filter fun u ↦ liftBoardLe hm n u ∈ S

private lemma mem_colSubsetLe_iff {m m' : ℕ} (hm : m ≤ m') {n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m' n)}
    {u : Combinatorics.Chessboard.rectBoard m n} :
    u ∈ colSubsetLe hm n S ↔ liftBoardLe hm n u ∈ S := by
  simp only [colSubsetLe, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma isIndepSet_liftBoardLe_iff {m m' : ℕ} (hm : m ≤ m') {n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} :
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m' n)).IsIndepSet
        ((S.map (liftBoardLe hm n) :
          Finset (Combinatorics.Chessboard.rectBoard m' n)) : Set _) ↔
      (Combinatorics.Chessboard.kingGraph
        (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _) := by
  rw [isIndepSet_kingGraph_iff, isIndepSet_kingGraph_iff]
  simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h u hu v hv huv ↦ h u hu v hv ((liftBoardLe hm n).injective.ne huv),
    fun h u hu v hv huv ↦ h u hu v hv fun hEq ↦ huv (congrArg (liftBoardLe hm n) hEq)⟩

private lemma isIndepSet_colSubsetLe {m m' : ℕ} (hm : m ≤ m') {n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m' n)} (hS : S ∈ kingIndepSets m' n) :
    colSubsetLe hm n S ∈ kingIndepSets m n := by
  rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff] at hS ⊢
  intro u hu v hv huv
  rw [mem_colSubsetLe_iff] at hu hv
  exact hS _ hu _ hv ((liftBoardLe hm n).injective.ne huv)

private lemma colSubsetLe_map_lift {m m' : ℕ} (hm : m ≤ m') {n : ℕ}
    (T : Finset (Combinatorics.Chessboard.rectBoard m n)) :
    colSubsetLe hm n (T.map (liftBoardLe hm n)) = T := by
  ext u
  rw [mem_colSubsetLe_iff, Finset.mem_map]
  exact ⟨fun ⟨v, hv, hEq⟩ ↦ (liftBoardLe hm n).injective hEq ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩

private def colVert (m n y : ℕ) (hm : 1 ≤ m) (hy1 : 1 ≤ y) (hyn : y ≤ n) :
    Combinatorics.Chessboard.rectBoard m n :=
  ⟨(m, y), by rw [Combinatorics.Chessboard.mem_rectBoard_iff]; omega⟩

private lemma colVert_ne_lift {m m' : ℕ} (hm : m ≤ m') {n : ℕ}
    {x : Combinatorics.Chessboard.rectBoard m' n} (hx : (m : ℤ) < x.1.1)
    (u : Combinatorics.Chessboard.rectBoard m n) : liftBoardLe hm n u ≠ x := by
  intro hEq
  have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
  have hx1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m' n ↦ z.1.1) hEq
  rw [liftBoardLe_apply] at hx1
  omega

private lemma kingWeighted_one_right_empty_last (m : ℕ) :
    ∑ S ∈ (kingIndepSets (m + 1) 1).filter fun S ↦
        colVert (m + 1) 1 1 (by omega) le_rfl le_rfl ∉ S, S.card =
      kingWeightedCount m 1 := by
  rw [kingWeightedCount_def]
  let pLast := colVert (m + 1) 1 1 (by omega) le_rfl le_rfl
  refine Finset.sum_bij (fun S _ ↦ colSubsetLe (Nat.le_succ m) 1 S) ?_ ?_ ?_ ?_
  · intro S hS
    exact isIndepSet_colSubsetLe (Nat.le_succ m) (Finset.mem_filter.mp hS).1
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_filter] at hS₁ hS₂
    ext x
    have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
    by_cases hxLast : x.1.1 = ((m + 1 : ℕ) : ℤ)
    · have hxeq : x = pLast := by ext <;> dsimp [pLast, colVert] <;> omega
      rw [hxeq]
      exact iff_of_false hS₁.2 hS₂.2
    · let u : Combinatorics.Chessboard.rectBoard m 1 :=
        ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hx.1, by omega, hx.2.2.1, hx.2.2.2⟩⟩
      have hu₁ : u ∈ colSubsetLe (Nat.le_succ m) 1 S₁ ↔ x ∈ S₁ := by
        rw [mem_colSubsetLe_iff]; rfl
      have hu₂ : u ∈ colSubsetLe (Nat.le_succ m) 1 S₂ ↔ x ∈ S₂ := by
        rw [mem_colSubsetLe_iff]; rfl
      rw [← hu₁, ← hu₂, hEq]
  · intro T hT
    rw [mem_kingIndepSets_iff] at hT
    refine ⟨T.map (liftBoardLe (Nat.le_succ m) 1), Finset.mem_filter.mpr ⟨?_, ?_⟩,
      colSubsetLe_map_lift (Nat.le_succ m) T⟩
    · rw [mem_kingIndepSets_iff]
      exact (isIndepSet_liftBoardLe_iff (Nat.le_succ m)).mpr hT
    · rw [Finset.mem_map]
      rintro ⟨u, _, huEq⟩
      exact colVert_ne_lift (Nat.le_succ m) (by dsimp [pLast, colVert]; omega) u huEq
  · intro S hS
    rw [Finset.mem_filter] at hS
    have hmap : (colSubsetLe (Nat.le_succ m) 1 S).map (liftBoardLe (Nat.le_succ m) 1) = S := by
      ext x
      rw [Finset.mem_map]
      refine ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ (mem_colSubsetLe_iff (Nat.le_succ m)).mp hu, fun hxS ↦ ?_⟩
      have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
      have hx_le : x.1.1 ≤ (m : ℤ) := by
        by_contra hgt
        have hxeq : x = colVert (m + 1) 1 1 (by omega) le_rfl le_rfl := by
          ext <;> dsimp [colVert] <;> omega
        exact hS.2 (hxeq ▸ hxS)
      let u : Combinatorics.Chessboard.rectBoard m 1 :=
        ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hx.1, hx_le, hx.2.2.1, hx.2.2.2⟩⟩
      have huEq : liftBoardLe (Nat.le_succ m) 1 u = x := Subtype.ext rfl
      exact ⟨u, (mem_colSubsetLe_iff (Nat.le_succ m)).mpr (huEq.symm ▸ hxS), huEq⟩
    calc
      S.card = ((colSubsetLe (Nat.le_succ m) 1 S).map (liftBoardLe (Nat.le_succ m) 1)).card :=
        congrArg Finset.card hmap.symm
      _ = (colSubsetLe (Nat.le_succ m) 1 S).card := Finset.card_map _

private lemma not_mem_of_adjacent_colVert {m n : ℕ}
    {pr : Combinatorics.Chessboard.rectBoard (m + 2) n} (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ))
    {S : Finset (Combinatorics.Chessboard.rectBoard (m + 2) n)}
    (hS : (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard (m + 2) n)).IsIndepSet (S : Set _))
    (hlast : pr ∈ S) {x : Combinatorics.Chessboard.rectBoard (m + 2) n}
    (hx1 : ((m + 1 : ℕ) : ℤ) ≤ x.1.1) (hxy1 : -1 ≤ x.1.2 - pr.1.2) (hxy2 : x.1.2 - pr.1.2 ≤ 1)
    (hne : x ≠ pr) : x ∉ S := by
  intro hxS
  have hxB := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
  rw [isIndepSet_kingGraph_iff] at hS
  have hsep := hS x hxS pr hlast hne
  rcases hsep with h1 | h2
  · have hm : ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rcases lt_abs.mp h1 with h | h <;> linarith only [h, hx1, hxB.2.1, hpr1, hm]
  · rcases lt_abs.mp h2 with h | h <;> linarith only [h, hxy1, hxy2]

private lemma lastCol_two_right_ext {m n : ℕ} (hn : n ≤ 2)
    {pr : Combinatorics.Chessboard.rectBoard (m + 2) n} (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ))
    {S₁ S₂ : Finset (Combinatorics.Chessboard.rectBoard (m + 2) n)}
    (hS₁ : (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard (m + 2) n)).IsIndepSet (S₁ : Set _))
    (hS₂ : (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard (m + 2) n)).IsIndepSet (S₂ : Set _))
    (hl₁ : pr ∈ S₁) (hl₂ : pr ∈ S₂)
    (hEq : colSubsetLe (Nat.le_add_right m 2) n S₁ = colSubsetLe (Nat.le_add_right m 2) n S₂) :
    S₁ = S₂ := by
  have hprB := Combinatorics.Chessboard.mem_rectBoard_iff.mp pr.2
  have hnZ : (n : ℤ) ≤ 2 := by exact_mod_cast hn
  ext x
  have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
  by_cases hx2 : x.1.1 = ((m + 2 : ℕ) : ℤ)
  · by_cases hxr : x.1.2 = pr.1.2
    · have hxeq : x = pr := Subtype.ext (Prod.ext (hx2.trans hpr1.symm) hxr)
      rw [hxeq]
      exact iff_of_true hl₁ hl₂
    · have hne : x ≠ pr := fun h ↦ hxr (congrArg (fun z ↦ z.1.2) h)
      have hxy1 : -1 ≤ x.1.2 - pr.1.2 := by linarith only [hx.2.2.1, hprB.2.2.2, hnZ]
      have hxy2 : x.1.2 - pr.1.2 ≤ 1 := by linarith only [hx.2.2.2, hprB.2.2.1, hnZ]
      have hm1 : ((m + 1 : ℕ) : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by push_cast; linarith only
      have hxm1 : ((m + 1 : ℕ) : ℤ) ≤ x.1.1 := by linarith only [hx2, hm1]
      exact iff_of_false
        (not_mem_of_adjacent_colVert hpr1 hS₁ hl₁ hxm1 hxy1 hxy2 hne)
        (not_mem_of_adjacent_colVert hpr1 hS₂ hl₂ hxm1 hxy1 hxy2 hne)
  · by_cases hx1 : x.1.1 = ((m + 1 : ℕ) : ℤ)
    · have hne : x ≠ pr := fun h ↦ hx2 ((congrArg (fun z ↦ z.1.1) h).trans hpr1)
      have hxy1 : -1 ≤ x.1.2 - pr.1.2 := by linarith only [hx.2.2.1, hprB.2.2.2, hnZ]
      have hxy2 : x.1.2 - pr.1.2 ≤ 1 := by linarith only [hx.2.2.2, hprB.2.2.1, hnZ]
      have hxm1 : ((m + 1 : ℕ) : ℤ) ≤ x.1.1 := le_of_eq hx1.symm
      exact iff_of_false
        (not_mem_of_adjacent_colVert hpr1 hS₁ hl₁ hxm1 hxy1 hxy2 hne)
        (not_mem_of_adjacent_colVert hpr1 hS₂ hl₂ hxm1 hxy1 hxy2 hne)
    · have hxm : x.1.1 ≤ (m : ℤ) := by
        have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        have hm2 : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
        omega
      let u : Combinatorics.Chessboard.rectBoard m n :=
        ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hx.1, hxm, hx.2.2.1, hx.2.2.2⟩⟩
      have hlift : liftBoardLe (Nat.le_add_right m 2) n u = x := Subtype.ext rfl
      have hu₁ : u ∈ colSubsetLe (Nat.le_add_right m 2) n S₁ ↔ x ∈ S₁ := by
        rw [mem_colSubsetLe_iff, hlift]
      have hu₂ : u ∈ colSubsetLe (Nat.le_add_right m 2) n S₂ ↔ x ∈ S₂ := by
        rw [mem_colSubsetLe_iff, hlift]
      rw [← hu₁, ← hu₂, hEq]

private lemma kingWeighted_two_right_at_row (m n : ℕ) (hn : n ≤ 2)
    (pr : Combinatorics.Chessboard.rectBoard (m + 2) n) (hpr1 : pr.1.1 = ((m + 2 : ℕ) : ℤ)) :
    ∑ S ∈ (kingIndepSets (m + 2) n).filter fun S ↦ pr ∈ S, S.card =
      kingWeightedCount m n + kingIndepCount m n := by
  have hmle : m ≤ m + 2 := Nat.le_add_right m 2
  have hprB := Combinatorics.Chessboard.mem_rectBoard_iff.mp pr.2
  have hnZ : (n : ℤ) ≤ 2 := by exact_mod_cast hn
  have hsum :
      ∑ S ∈ (kingIndepSets (m + 2) n).filter fun S ↦ pr ∈ S, S.card =
        ∑ T ∈ kingIndepSets m n, (T.card + 1) := by
    refine Finset.sum_bij (fun S _ ↦ colSubsetLe hmle n S) ?_ ?_ ?_ ?_
    · intro S hS
      exact isIndepSet_colSubsetLe hmle (Finset.mem_filter.mp hS).1
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_filter, mem_kingIndepSets_iff] at hS₁ hS₂
      exact lastCol_two_right_ext hn hpr1 hS₁.1 hS₂.1 hS₁.2 hS₂.2 hEq
    · intro T hT
      rw [mem_kingIndepSets_iff] at hT
      have hpNot : pr ∉ T.map (liftBoardLe hmle n) := by
        rw [Finset.mem_map]
        rintro ⟨u, _, huEq⟩
        exact colVert_ne_lift hmle (by rw [hpr1]; omega) u huEq
      refine ⟨(T.map (liftBoardLe hmle n)).cons pr hpNot,
        Finset.mem_filter.mpr ⟨?_, Finset.mem_cons_self _ _⟩, ?_⟩
      · rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff]
        intro a ha b hb hab
        simp only [Finset.mem_cons, Finset.mem_map] at ha hb
        rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨v, hv, rfl⟩
        · exact (hab rfl).elim
        · have hvB := Combinatorics.Chessboard.mem_rectBoard_iff.mp v.2
          rw [liftBoardLe_apply, hpr1]
          left
          rw [abs_of_pos (by omega)]
          omega
        · have huB := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
          rw [liftBoardLe_apply, hpr1]
          left
          rw [abs_sub_comm, abs_of_pos (by omega)]
          omega
        · exact isIndepSet_kingGraph_iff.mp hT u hu v hv fun hEq ↦ hab (by subst hEq; rfl)
      · ext u
        rw [mem_colSubsetLe_iff]
        simp only [Finset.mem_cons, Finset.mem_map]
        constructor
        · rintro (hEq | ⟨v, hv, haEq⟩)
          · have huB := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
            have h1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard (m + 2) n ↦ z.1.1) hEq
            rw [liftBoardLe_apply, hpr1] at h1
            omega
          · exact (liftBoardLe hmle n).injective haEq ▸ hv
        · intro hu
          exact Or.inr ⟨u, hu, rfl⟩
    · intro S hS
      rw [Finset.mem_filter, mem_kingIndepSets_iff] at hS
      have hpNot : pr ∉ (colSubsetLe hmle n S).map (liftBoardLe hmle n) := by
        rw [Finset.mem_map]
        rintro ⟨u, _, huEq⟩
        exact colVert_ne_lift hmle (by rw [hpr1]; omega) u huEq
      have hsub : ((colSubsetLe hmle n S).map (liftBoardLe hmle n)).cons pr hpNot = S := by
        ext x
        rw [Finset.mem_cons, Finset.mem_map]
        constructor
        · rintro (rfl | ⟨u, hu, rfl⟩)
          · exact hS.2
          · exact (mem_colSubsetLe_iff hmle).mp hu
        · intro hxS
          by_cases hxpr : x = pr
          · exact Or.inl hxpr
          · right
            have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
            have hxy1 : -1 ≤ x.1.2 - pr.1.2 := by linarith only [hx.2.2.1, hprB.2.2.2, hnZ]
            have hxy2 : x.1.2 - pr.1.2 ≤ 1 := by linarith only [hx.2.2.2, hprB.2.2.1, hnZ]
            have hxm : x.1.1 ≤ (m : ℤ) := by
              by_contra hgt
              exact not_mem_of_adjacent_colVert hpr1 hS.1 hS.2 (by omega) hxy1 hxy2 hxpr hxS
            let u : Combinatorics.Chessboard.rectBoard m n :=
              ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr
                ⟨hx.1, hxm, hx.2.2.1, hx.2.2.2⟩⟩
            have hlift : liftBoardLe hmle n u = x := Subtype.ext rfl
            exact ⟨u, (mem_colSubsetLe_iff hmle).mpr (hlift.symm ▸ hxS), hlift⟩
      calc
        S.card = (((colSubsetLe hmle n S).map (liftBoardLe hmle n)).cons pr hpNot).card :=
          congrArg Finset.card hsub.symm
        _ = (colSubsetLe hmle n S).card + 1 := by rw [Finset.card_cons, Finset.card_map]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← kingWeightedCount_def, ← kingIndepCount_def]

/-- Second-order linear recurrence for vertex-weighted enumeration on `m \times 1` king graphs:
`W(m + 2, 1) = W(m + 1, 1) + W(m, 1) + N_{m \times 1}`. -/
theorem kingWeightedCount_one_right_rec (m : ℕ) :
    kingWeightedCount (m + 2) 1 =
      kingWeightedCount (m + 1) 1 + kingWeightedCount m 1 + kingIndepCount m 1 := by
  let pLast := colVert (m + 2) 1 1 (by omega) le_rfl le_rfl
  have hsplit := Finset.sum_filter_add_sum_filter_not (kingIndepSets (m + 2) 1)
    (fun S ↦ pLast ∈ S) (fun S ↦ S.card)
  have h1 := kingWeighted_two_right_at_row m 1 (by omega) pLast rfl
  have h2 :
      ∑ S ∈ (kingIndepSets (m + 2) 1).filter fun S ↦ pLast ∉ S, S.card =
        kingWeightedCount (m + 1) 1 := by
    simpa only [pLast, show m + 1 + 1 = m + 2 from rfl] using
      kingWeighted_one_right_empty_last (m + 1)
  rw [← kingWeightedCount_def, h1, h2] at hsplit
  omega

private lemma lastCol_two_right_cases (m : ℕ)
    {p1 p2 : Combinatorics.Chessboard.rectBoard (m + 2) 2}
    (hp1 : p1.1 = (((m + 2 : ℕ) : ℤ), (1 : ℤ))) (hp2 : p2.1 = (((m + 2 : ℕ) : ℤ), (2 : ℤ)))
    {S : Finset (Combinatorics.Chessboard.rectBoard (m + 2) 2)}
    (hS : S ∈ kingIndepSets (m + 2) 2) : ¬ (p1 ∈ S ∧ p2 ∈ S) := by
  rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff] at hS
  rintro ⟨h1, h2⟩
  have hne : p1 ≠ p2 := fun hEq ↦ by
    have h := congrArg (fun z : Combinatorics.Chessboard.rectBoard (m + 2) 2 ↦ z.1.2) hEq
    rw [hp1, hp2] at h
    omega
  have hsep := hS p1 h1 p2 h2 hne
  rw [hp1, hp2] at hsep
  rcases hsep with h | h <;> rcases lt_abs.mp h with hlt | hlt <;> omega

private lemma colSubsetLe_map_two_right (m : ℕ)
    (p1 p2 : Combinatorics.Chessboard.rectBoard (m + 2) 2)
    (hp1 : p1.1 = (((m + 2 : ℕ) : ℤ), (1 : ℤ))) (hp2 : p2.1 = (((m + 2 : ℕ) : ℤ), (2 : ℤ)))
    {S : Finset (Combinatorics.Chessboard.rectBoard (m + 2) 2)}
    (hp1S : p1 ∉ S) (hp2S : p2 ∉ S) :
    (colSubsetLe (Nat.le_succ (m + 1)) 2 S).map (liftBoardLe (Nat.le_succ (m + 1)) 2) = S := by
  ext x
  rw [Finset.mem_map]
  refine ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ (mem_colSubsetLe_iff (Nat.le_succ (m + 1))).mp hu,
    fun hxS ↦ ?_⟩
  have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
  have hx_le : x.1.1 ≤ ((m + 1 : ℕ) : ℤ) := by
    by_contra hgt
    have hxLast : x.1.1 = ((m + 2 : ℕ) : ℤ) := by omega
    have hy : x.1.2 = 1 ∨ x.1.2 = 2 := by omega
    rcases hy with hy1 | hy2
    · have hxeq : x = p1 := Subtype.ext ((Prod.ext hxLast hy1).trans hp1.symm)
      exact hp1S (hxeq ▸ hxS)
    · have hxeq : x = p2 := Subtype.ext ((Prod.ext hxLast hy2).trans hp2.symm)
      exact hp2S (hxeq ▸ hxS)
  let u : Combinatorics.Chessboard.rectBoard (m + 1) 2 :=
    ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hx.1, hx_le, hx.2.2.1, hx.2.2.2⟩⟩
  have huEq : liftBoardLe (Nat.le_succ (m + 1)) 2 u = x := Subtype.ext rfl
  exact ⟨u, (mem_colSubsetLe_iff (Nat.le_succ (m + 1))).mpr (huEq.symm ▸ hxS), huEq⟩

private lemma kingWeighted_two_right_empty_last (m : ℕ)
    (p1 p2 : Combinatorics.Chessboard.rectBoard (m + 2) 2)
    (hp1 : p1.1 = (((m + 2 : ℕ) : ℤ), (1 : ℤ))) (hp2 : p2.1 = (((m + 2 : ℕ) : ℤ), (2 : ℤ))) :
    ∑ S ∈ (kingIndepSets (m + 2) 2).filter fun S ↦ p1 ∉ S ∧ p2 ∉ S, S.card =
      kingWeightedCount (m + 1) 2 := by
  rw [kingWeightedCount_def]
  refine Finset.sum_bij (fun S _ ↦ colSubsetLe (Nat.le_succ (m + 1)) 2 S) ?_ ?_ ?_ ?_
  · intro S hS
    exact isIndepSet_colSubsetLe (Nat.le_succ (m + 1)) (Finset.mem_filter.mp hS).1
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_filter] at hS₁ hS₂
    ext x
    have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
    by_cases hxLast : x.1.1 = ((m + 2 : ℕ) : ℤ)
    · have hy : x.1.2 = 1 ∨ x.1.2 = 2 := by omega
      rcases hy with hy1 | hy2
      · have hxeq : x = p1 := Subtype.ext ((Prod.ext hxLast hy1).trans hp1.symm)
        rw [hxeq]
        exact iff_of_false hS₁.2.1 hS₂.2.1
      · have hxeq : x = p2 := Subtype.ext ((Prod.ext hxLast hy2).trans hp2.symm)
        rw [hxeq]
        exact iff_of_false hS₁.2.2 hS₂.2.2
    · let u : Combinatorics.Chessboard.rectBoard (m + 1) 2 :=
        ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hx.1, by omega, hx.2.2.1, hx.2.2.2⟩⟩
      have hu₁ : u ∈ colSubsetLe (Nat.le_succ (m + 1)) 2 S₁ ↔ x ∈ S₁ := by
        rw [mem_colSubsetLe_iff]; rfl
      have hu₂ : u ∈ colSubsetLe (Nat.le_succ (m + 1)) 2 S₂ ↔ x ∈ S₂ := by
        rw [mem_colSubsetLe_iff]; rfl
      rw [← hu₁, ← hu₂, hEq]
  · intro T hT
    rw [mem_kingIndepSets_iff] at hT
    refine ⟨T.map (liftBoardLe (Nat.le_succ (m + 1)) 2), Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩,
      colSubsetLe_map_lift (Nat.le_succ (m + 1)) T⟩
    · rw [mem_kingIndepSets_iff]
      exact (isIndepSet_liftBoardLe_iff (Nat.le_succ (m + 1))).mpr hT
    · rw [Finset.mem_map]
      rintro ⟨u, _, huEq⟩
      exact colVert_ne_lift (Nat.le_succ (m + 1)) (by rw [hp1]; omega) u huEq
    · rw [Finset.mem_map]
      rintro ⟨u, _, huEq⟩
      exact colVert_ne_lift (Nat.le_succ (m + 1)) (by rw [hp2]; omega) u huEq
  · intro S hS
    rw [Finset.mem_filter] at hS
    have hmap := colSubsetLe_map_two_right m p1 p2 hp1 hp2 hS.2.1 hS.2.2
    calc
      S.card = ((colSubsetLe (Nat.le_succ (m + 1)) 2 S).map
          (liftBoardLe (Nat.le_succ (m + 1)) 2)).card :=
        congrArg Finset.card hmap.symm
      _ = (colSubsetLe (Nat.le_succ (m + 1)) 2 S).card := Finset.card_map _

private lemma filter_three_sum {β : Type*} [DecidableEq β]
    (U : Finset (Finset β)) (p1 p2 : β) (hnot : ∀ S ∈ U, ¬ (p1 ∈ S ∧ p2 ∈ S)) :
    ∑ S ∈ U, S.card =
      (∑ S ∈ U.filter fun S ↦ p1 ∉ S ∧ p2 ∉ S, S.card) +
        ((∑ S ∈ U.filter fun S ↦ p1 ∈ S, S.card) +
          (∑ S ∈ U.filter fun S ↦ p2 ∈ S, S.card)) := by
  have hdisj01 : Disjoint (U.filter fun S ↦ p1 ∉ S ∧ p2 ∉ S) (U.filter fun S ↦ p1 ∈ S) :=
    Finset.disjoint_left.mpr fun S h0 h1 ↦ (Finset.mem_filter.mp h0).2.1 (Finset.mem_filter.mp h1).2
  have hdisj02 : Disjoint (U.filter fun S ↦ p1 ∉ S ∧ p2 ∉ S) (U.filter fun S ↦ p2 ∈ S) :=
    Finset.disjoint_left.mpr fun S h0 h2 ↦ (Finset.mem_filter.mp h0).2.2 (Finset.mem_filter.mp h2).2
  have hdisj12 : Disjoint (U.filter fun S ↦ p1 ∈ S) (U.filter fun S ↦ p2 ∈ S) :=
    Finset.disjoint_left.mpr fun S h1 h2 ↦
      hnot S (Finset.mem_filter.mp h1).1
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have hunion : (U.filter fun S ↦ p1 ∉ S ∧ p2 ∉ S) ∪
      ((U.filter fun S ↦ p1 ∈ S) ∪ (U.filter fun S ↦ p2 ∈ S)) = U := by
    ext S
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h | h) <;> exact h.1
    · intro hS
      by_cases h1 : p1 ∈ S
      · exact Or.inr (Or.inl ⟨hS, h1⟩)
      · by_cases h2 : p2 ∈ S
        · exact Or.inr (Or.inr ⟨hS, h2⟩)
        · exact Or.inl ⟨hS, h1, h2⟩
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
    Finset.sum_union hdisj12]

/-- Second-order linear recurrence for vertex-weighted enumeration on `m \times 2` king graphs:
`W(m + 2, 2) = W(m + 1, 2) + 2 * (W(m, 2) + N_{m \times 2})`. -/
theorem kingWeightedCount_two_right_rec (m : ℕ) :
    kingWeightedCount (m + 2) 2 =
      kingWeightedCount (m + 1) 2 + 2 * (kingWeightedCount m 2 + kingIndepCount m 2) := by
  let p1 := colVert (m + 2) 2 1 (by omega) (by omega) (by omega)
  let p2 := colVert (m + 2) 2 2 (by omega) (by omega) (by omega)
  have hsum := filter_three_sum (kingIndepSets (m + 2) 2) p1 p2
    fun S hS ↦ lastCol_two_right_cases m rfl rfl hS
  rw [← kingWeightedCount_def,
    kingWeighted_two_right_empty_last m p1 p2 rfl rfl,
    kingWeighted_two_right_at_row m 2 (by omega) p1 rfl,
    kingWeighted_two_right_at_row m 2 (by omega) p2 rfl] at hsum
  rw [hsum]
  ring

private def stepOne : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 2, 0, 1)
  | m + 1 =>
    let x := stepOne m
    (x.2.1, x.2.1 + x.1, x.2.2.2, x.2.2.2 + x.2.2.1 + x.1)

private lemma stepOne_spec (m : ℕ) :
    stepOne m = (kingIndepCount m 1, kingIndepCount (m + 1) 1,
      kingWeightedCount m 1, kingWeightedCount (m + 1) 1) := by
  induction m with
  | zero =>
    have hk0 : kingIndepCount 0 1 = 1 := kingIndepCount_zero_left 1
    have hk1 : kingIndepCount 1 1 = 2 := by rw [kingIndepCount_one_right]; decide
    have hw0 : kingWeightedCount 0 1 = 0 := kingWeightedCount_zero_left 1
    have hw1 : kingWeightedCount 1 1 = 1 := by
      rw [kingWeightedCount_eq_sum_mul]
      simp only [kingNIndepCount_one_left]
      decide
    rw [stepOne, hk0, hk1, hw0, hw1]
  | succ m ih =>
    rw [stepOne, ih]
    dsimp only
    have hfib : kingIndepCount (m + 2) 1 = kingIndepCount (m + 1) 1 + kingIndepCount m 1 := by
      rw [kingIndepCount_one_right, kingIndepCount_one_right, kingIndepCount_one_right,
        show m + 2 + 2 = (m + 2) + 2 from rfl, Nat.fib_add_two, add_comm]
    rw [← hfib, ← kingWeightedCount_one_right_rec m]

/-- Exact vertex-weighted enumeration value for `m = 36`, `n = 1`:
`W(36, 1) = 394905492`. -/
theorem kingWeightedCount_36_1 : kingWeightedCount 36 1 = 394905492 := by
  have h := congrArg (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.2.2.1) (stepOne_spec 36)
  exact h.symm.trans rfl

private def stepTwo : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 3, 0, 2)
  | m + 1 =>
    let x := stepTwo m
    (x.2.1, x.2.1 + 2 * x.1, x.2.2.2, x.2.2.2 + 2 * (x.2.2.1 + x.1))

private lemma stepTwo_spec (m : ℕ) :
    stepTwo m = (kingIndepCount m 2, kingIndepCount (m + 1) 2,
      kingWeightedCount m 2, kingWeightedCount (m + 1) 2) := by
  induction m with
  | zero =>
    have hk0 : kingIndepCount 0 2 = 1 := kingIndepCount_zero_left 2
    have hk1 : kingIndepCount 1 2 = 3 := by rw [kingIndepCount_one_left]; decide
    have hw0 : kingWeightedCount 0 2 = 0 := kingWeightedCount_zero_left 2
    have hw1 : kingWeightedCount 1 2 = 2 := by
      rw [kingWeightedCount_eq_sum_mul]
      simp only [kingNIndepCount_one_left]
      decide
    rw [stepTwo, hk0, hk1, hw0, hw1]
  | succ m ih =>
    rw [stepTwo, ih]
    dsimp only
    rw [← kingIndepCount_two_right_rec m, ← kingWeightedCount_two_right_rec m]

/-- Exact vertex-weighted enumeration value for `m = 36`, `n = 2`:
`W(36, 2) = 1119872954208`. -/
theorem kingWeightedCount_36_2 : kingWeightedCount 36 2 = 1119872954208 := by
  have h := congrArg (fun x : ℕ × ℕ × ℕ × ℕ ↦ x.2.2.1) (stepTwo_spec 36)
  exact h.symm.trans rfl

end WeightedNarrowStrips

/-! ### Weighted Average Free Energy and Asymptotic Convergence -/

section WeightedAsymptotics

/-- Weighted finite-board average free energy `\lambda_{m \times n} = \ln W(m, n) / (m n)`. -/
noncomputable def lambdaRect (m n : ℕ) : ℝ :=
  Real.log (kingWeightedCount m n) / ((m : ℝ) * n)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.lambdaRect`. -/
theorem lambdaRect_def (m n : ℕ) :
    lambdaRect m n = Real.log (kingWeightedCount m n) / ((m : ℝ) * n) := rfl

/-- On any nonempty board `1 \le m, 1 \le n`, the vertex-weighted count `W(m, n)` is at least
`1` (witnessed by the singleton independent set `{(1, 1)}`). -/
theorem one_le_kingWeightedCount {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    1 ≤ kingWeightedCount m n := by
  let v : Combinatorics.Chessboard.rectBoard m n :=
    ⟨(1, 1), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩
  have hv : ({v} : Finset (Combinatorics.Chessboard.rectBoard m n)) ∈ kingIndepSets m n := by
    rw [mem_kingIndepSets_iff]
    simp [SimpleGraph.isIndepSet_iff]
  rw [kingWeightedCount_def]
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv).trans_eq' (Finset.card_singleton v).symm

/-- Upper bound `W(m, n) \le \lfloor (m + 1) / 2 \rfloor \lfloor (n + 1) / 2 \rfloor N_{m \times n}`
from bounding each independent set's cardinality by `maxKingIndepNum m n`. -/
theorem kingWeightedCount_le_maxKingIndepNum_mul (m n : ℕ) :
    kingWeightedCount m n ≤ maxKingIndepNum m n * kingIndepCount m n := by
  rw [kingWeightedCount_def, kingIndepCount_def]
  exact (Finset.sum_le_sum fun S hS ↦ card_le_maxKingIndepNum hS).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

/-- Elementary upper bound `4 W(m, n) \le (m + 1)(n + 1) N_{m \times n}`. -/
theorem four_mul_kingWeightedCount_le (m n : ℕ) :
    4 * kingWeightedCount m n ≤ (m + 1) * (n + 1) * kingIndepCount m n := by
  have hbound : 4 * maxKingIndepNum m n ≤ (m + 1) * (n + 1) := by
    rw [maxKingIndepNum_def]
    calc
      4 * (((m + 1) / 2) * ((n + 1) / 2))
          = (2 * ((m + 1) / 2)) * (2 * ((n + 1) / 2)) := by ring
      _ ≤ (m + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  exact (Nat.mul_le_mul_left 4 (kingWeightedCount_le_maxKingIndepNum_mul m n)).trans
    ((Nat.mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ hbound))

/-- Finite-board upper bound relating `\lambda_{m \times n}` and `\kappa_{m \times n}`:
`\lambda_{m \times n} \le \kappa_{m \times n} + (\ln(m + 1) + \ln(n + 1) - 2 \ln 2) / (m n)`. -/
theorem lambdaRect_le_kappaRect_add {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    lambdaRect m n ≤ kappaRect m n +
      (Real.log ((m : ℝ) + 1) + Real.log ((n : ℝ) + 1) - 2 * Real.log 2) / ((m : ℝ) * n) := by
  have hw_pos : (0 : ℝ) < kingWeightedCount m n := by
    exact_mod_cast one_le_kingWeightedCount hm hn
  have hN_pos : (0 : ℝ) < kingIndepCount m n := by
    exact_mod_cast kingIndepCount_pos m n
  have hcntR : (4 : ℝ) * kingWeightedCount m n ≤
      ((m : ℝ) + 1) * ((n : ℝ) + 1) * kingIndepCount m n := by
    exact_mod_cast four_mul_kingWeightedCount_le m n
  have hlog : Real.log 4 + Real.log (kingWeightedCount m n) ≤
      Real.log ((m : ℝ) + 1) + Real.log ((n : ℝ) + 1) + Real.log (kingIndepCount m n) := by
    have hle := Real.log_le_log (by positivity) hcntR
    rw [Real.log_mul (by norm_num) hw_pos.ne',
      Real.log_mul (mul_ne_zero (by positivity) (by positivity)) hN_pos.ne',
      Real.log_mul (by positivity) (by positivity)] at hle
    exact hle
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4] at hlog
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lambdaRect_def, kappaRect_def, ← add_div, div_le_div_iff_of_pos_right (mul_pos hm_pos hn_pos)]
  linarith

private lemma exists_card_two_kingIndepSet {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (h3 : 3 ≤ m ∨ 3 ≤ n) :
    ∃ S₂ ∈ kingIndepSets m n, S₂.card = 2 := by
  rcases h3 with hm3 | hn3
  · let u₁ : Combinatorics.Chessboard.rectBoard m n :=
      ⟨(1, 1), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩
    let u₂ : Combinatorics.Chessboard.rectBoard m n :=
      ⟨(3, 1), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩
    have hne : u₁ ≠ u₂ := fun h ↦ by
      have := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.1) h
      dsimp [u₁, u₂] at this
      omega
    refine ⟨{u₁, u₂}, mem_kingIndepSets_iff.mpr ?_, Finset.card_pair hne⟩
    rw [isIndepSet_kingGraph_iff]
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · left; dsimp [u₁, u₂]; norm_num
    · left; dsimp [u₁, u₂]; norm_num
    · exact (hab rfl).elim
  · let u₁ : Combinatorics.Chessboard.rectBoard m n :=
      ⟨(1, 1), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩
    let u₂ : Combinatorics.Chessboard.rectBoard m n :=
      ⟨(1, 3), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩
    have hne : u₁ ≠ u₂ := fun h ↦ by
      have := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.2) h
      dsimp [u₁, u₂] at this
      omega
    refine ⟨{u₁, u₂}, mem_kingIndepSets_iff.mpr ?_, Finset.card_pair hne⟩
    rw [isIndepSet_kingGraph_iff]
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · right; dsimp [u₁, u₂]; norm_num
    · right; dsimp [u₁, u₂]; norm_num
    · exact (hab rfl).elim

/-- Whenever `1 \le m`, `1 \le n`, and `3 \le m \lor 3 \le n`, the board admits a `2`-vertex
independent set, compensating for `∅` and yielding `N_{m \times n} \le W(m, n)`. -/
theorem kingIndepCount_le_kingWeightedCount_of_three_le {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (h3 : 3 ≤ m ∨ 3 ≤ n) :
    kingIndepCount m n ≤ kingWeightedCount m n := by
  classical
  obtain ⟨S₂, hS₂, hS₂_card⟩ := exists_card_two_kingIndepSet hm hn h3
  have hEmpty : (∅ : Finset (Combinatorics.Chessboard.rectBoard m n)) ∈ kingIndepSets m n := by
    rw [mem_kingIndepSets_iff]
    simp [SimpleGraph.isIndepSet_iff]
  have hS₂_ne : S₂ ≠ ∅ := fun h ↦ by rw [h] at hS₂_card; simp at hS₂_card
  let f : Finset (Combinatorics.Chessboard.rectBoard m n) → ℕ :=
    fun S ↦ if S = ∅ then 0 else if S = S₂ then 2 else 1
  have hf_le : ∀ S ∈ kingIndepSets m n, f S ≤ S.card := by
    intro S _
    dsimp only [f]
    split_ifs with h0 h2
    · exact Nat.zero_le _
    · rw [h2, hS₂_card]
    · exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
  have hid :
      (∑ S ∈ kingIndepSets m n, f S) +
          (∑ S ∈ kingIndepSets m n, if S = ∅ then (1 : ℕ) else 0) =
        (∑ S ∈ kingIndepSets m n, (1 : ℕ)) +
          (∑ S ∈ kingIndepSets m n, if S = S₂ then (1 : ℕ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp only [f]
    by_cases h0 : S = ∅
    · subst h0
      simp [hS₂_ne.symm]
    · by_cases h2 : S = S₂
      · subst h2
        simp [h0]
      · simp [h0, h2]
  have h1 : (∑ S ∈ kingIndepSets m n, if S = ∅ then (1 : ℕ) else 0) = 1 := by
    simp [Finset.sum_ite_eq', hEmpty]
  have h2 : (∑ S ∈ kingIndepSets m n, if S = S₂ then (1 : ℕ) else 0) = 1 := by
    simp [Finset.sum_ite_eq', hS₂]
  rw [h1, h2, Finset.sum_const, smul_eq_mul, mul_one] at hid
  rw [kingIndepCount_def, kingWeightedCount_def]
  exact (Nat.add_right_cancel hid).symm.le.trans (Finset.sum_le_sum hf_le)

/-- Finite-board lower bound `\kappa_{m \times n} \le \lambda_{m \times n}` whenever
`1 \le m`, `1 \le n`, and `3 \le m \lor 3 \le n`. -/
theorem kappaRect_le_lambdaRect_of_three_le {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (h3 : 3 ≤ m ∨ 3 ≤ n) :
    kappaRect m n ≤ lambdaRect m n := by
  have hN_pos : (0 : ℝ) < kingIndepCount m n := by exact_mod_cast kingIndepCount_pos m n
  have hle : (kingIndepCount m n : ℝ) ≤ kingWeightedCount m n := by
    exact_mod_cast kingIndepCount_le_kingWeightedCount_of_three_le hm hn h3
  rw [kappaRect_def, lambdaRect_def]
  exact div_le_div_of_nonneg_right (Real.log_le_log hN_pos hle) (by positivity)

/-- Non-junk evaluation on the minimal nonempty `1 \times 1` king graph: `W(1, 1) = 1` and
`\lambda_{1 \times 1} = 0 \ne \kappa`, showing that `\lambda_{m \times n}` does not approach
`\kappa` at small positive board dimensions. -/
theorem lambdaRect_one_one_ne_kappa :
    kingWeightedCount 1 1 = 1 ∧ lambdaRect 1 1 = 0 ∧ lambdaRect 1 1 ≠ kappa := by
  have hw1 : kingWeightedCount 1 1 = 1 := by
    rw [kingWeightedCount_eq_sum_mul]
    simp only [kingNIndepCount_one_left]
    decide
  have hl1 : lambdaRect 1 1 = 0 := by
    rw [lambdaRect_def, hw1]
    simp
  exact ⟨hw1, hl1, by rw [hl1]; exact kappa_pos.ne⟩

private lemma tendsto_log_add_one_div :
    Filter.Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 1) / (m : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  refine (h1.comp h2).congr' ?_
  filter_upwards with m
  simp only [Function.comp_apply, pow_one, one_mul]
  ring_nf

/-- Two-dimensional convergence of the weighted average free energy as `m, n \to \infty`:
`\lim_{m, n \to \infty} \lambda_{m \times n} = \kappa`. -/
theorem tendsto_lambdaRect :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ lambdaRect p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds kappa) := by
  let g : ℕ × ℕ → ℝ := fun p ↦
    kappaRect p.1 p.2 + (Real.log ((p.1 : ℝ) + 1) / (p.1 : ℝ)) * (1 / (p.2 : ℝ)) +
      (1 / (p.1 : ℝ)) * (Real.log ((p.2 : ℝ) + 1) / (p.2 : ℝ)) -
      (2 * Real.log 2) * ((1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ)))
  have hg : Filter.Tendsto g (Filter.atTop ×ˢ Filter.atTop) (nhds kappa) := by
    have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hf1 : Filter.Tendsto (fun p : ℕ × ℕ ↦ Real.log ((p.1 : ℝ) + 1) / (p.1 : ℝ))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
      tendsto_log_add_one_div.comp Filter.tendsto_fst
    have hf2 : Filter.Tendsto (fun p : ℕ × ℕ ↦ Real.log ((p.2 : ℝ) + 1) / (p.2 : ℝ))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
      tendsto_log_add_one_div.comp Filter.tendsto_snd
    have hi1 : Filter.Tendsto (fun p : ℕ × ℕ ↦ (1 : ℝ) / (p.1 : ℝ))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
      hinv.comp Filter.tendsto_fst
    have hi2 : Filter.Tendsto (fun p : ℕ × ℕ ↦ (1 : ℝ) / (p.2 : ℝ))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
      hinv.comp Filter.tendsto_snd
    simpa [g] using
      (((tendsto_kappaRect.add (hf1.mul hi2)).add (hi1.mul hf2)).sub
        (tendsto_const_nhds.mul (hi1.mul hi2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_kappaRect hg ?_ ?_
  · filter_upwards [(Filter.eventually_ge_atTop 3).prod_mk (Filter.eventually_ge_atTop 3)] with p hp
    exact kappaRect_le_lambdaRect_of_three_le (by omega) (by omega) (Or.inl hp.1)
  · filter_upwards [(Filter.eventually_ge_atTop 1).prod_mk (Filter.eventually_ge_atTop 1)] with p hp
    have hm_pos : (0 : ℝ) < p.1 := by exact_mod_cast hp.1
    have hn_pos : (0 : ℝ) < p.2 := by exact_mod_cast hp.2
    have hbd := lambdaRect_le_kappaRect_add hp.1 hp.2
    have hg_eq : kappaRect p.1 p.2 +
        (Real.log ((p.1 : ℝ) + 1) + Real.log ((p.2 : ℝ) + 1) - 2 * Real.log 2) /
          ((p.1 : ℝ) * p.2) = g p := by
      dsimp [g]
      field_simp [hm_pos.ne', hn_pos.ne']
      ring
    exact hbd.trans_eq hg_eq

end WeightedAsymptotics

end Papers.arxiv_2505_12776
