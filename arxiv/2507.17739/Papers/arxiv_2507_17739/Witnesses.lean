module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenchong Chen, Mingyuan Rong, Zixiang Xu,
   "Optimal stability results on color-biased Hamilton cycles", arXiv:2507.17739 (v2),
   https://arxiv.org/abs/2507.17739. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17739.Defs
public import Papers.arxiv_2507_17739.ExtremalConstructions
public import Papers.arxiv_2507_17739.LocalStructure

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses for Stability Theorems

This module constructs explicit pruned `2`- and `3`-edge-colored graph families on `Fin n` in Lean
with standard axioms that simultaneously satisfy all hypotheses (including exact Dirac-excess
minimum-degree equality) of the main stability theorems for arbitrarily large `n`:

1. **`r ≠ 3` witness (`prunedGeneralGraph`, `prunedGeneralColoring`)**: on `n = 400 * q * m`
   vertices (`q ≥ 1`, `m ≥ 1`), achieves exact minimum degree `n / 2 + 24 m`, Hamiltonicity, zero
   cycle color-bias, and no bad bowties (`exists_witness_main_thm`).
2. **Symmetric tripartite `r = 3` witness (`prunedTripartiteThreeGraph`,
   `prunedTripartiteThreeColoring`)**: on `n = 64800 * q * m` vertices, achieves `6 ∣ n`,
   `m < 2⁻⁶ · 3² · n`, exact minimum degree `n / 2 + 54 m`, Hamiltonicity, zero cycle color-bias,
   `HasSymmetricTripartiteStability`, and `¬ HasDominantColorStability`
   (`exists_tripartite_witness_thm_three_colorable`).
3. **Dominant-color `r = 3` witness (`prunedDominantThreeGraph`,
   `prunedDominantThreeColoring`)**: on `n = 64800 * q * m` vertices, achieves `6 ∣ n`,
   `m < 2⁻⁶ · 3² · n`, exact minimum degree `n / 2 + 54 m`, Hamiltonicity, zero cycle color-bias,
   `HasDominantColorStability`, and `¬ HasSymmetricTripartiteStability`
   (`exists_dominant_witness_thm_three_colorable`).

## Main declarations

- `Papers.arxiv_2507_17739.prunedGeneralGraph`,
  `Papers.arxiv_2507_17739.prunedGeneralColoring`,
  `Papers.arxiv_2507_17739.minDegree_prunedGeneralGraph`,
  `Papers.arxiv_2507_17739.isHamiltonian_prunedGeneralGraph`,
  `Papers.arxiv_2507_17739.colorBias_prunedGeneralColoring`,
  `Papers.arxiv_2507_17739.not_isBad_prunedGeneralColoring`,
  `Papers.arxiv_2507_17739.exists_witness_main_thm`.
- `Papers.arxiv_2507_17739.prunedDominantThreeGraph`,
  `Papers.arxiv_2507_17739.prunedDominantThreeColoring`,
  `Papers.arxiv_2507_17739.props_prunedDominantThree`,
  `Papers.arxiv_2507_17739.exists_dominant_witness_thm_three_colorable`.
- `Papers.arxiv_2507_17739.prunedTripartiteThreeGraph`,
  `Papers.arxiv_2507_17739.prunedTripartiteThreeColoring`,
  `Papers.arxiv_2507_17739.exists_tripartite_witness_thm_three_colorable`.

## Source correspondence

Intended-domain joint non-vacuity witnesses for `arxiv_V2.tex`,
Section 1 (Theorem 1.2 `\label{main-thm}`, lines 233–244; and both branches of Theorem 1.3
`\label{thm:3-colorable}`, lines 246–266).

## Formalization Notes

None in this module; see `Papers/arxiv_2507_17739/Counterexamples.lean` and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2507_17739

open Finset Function

/-! ### 0. Local Finite-Set and Partition Helpers -/

private def finIco (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ a ≤ x.val ∧ x.val < b

private lemma mem_finIco {n a b : ℕ} {x : Fin n} :
    x ∈ finIco n a b ↔ a ≤ x.val ∧ x.val < b := by simp [finIco]

private lemma card_finIco {n a b : ℕ} (hb : b ≤ n) : #(finIco n a b) = b - a := by
  rw [← Finset.card_range (b - a)]; symm
  refine Finset.card_bij (fun (k : ℕ) (hk : k ∈ Finset.range (b - a)) ↦
      (⟨a + k, by rw [Finset.mem_range] at hk; omega⟩ : Fin n))
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk; exact mem_finIco.mpr ⟨by dsimp; omega, by dsimp; omega⟩)
    (fun k₁ _ k₂ _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega) (fun x hx ↦ ?_)
  rw [mem_finIco] at hx
  exact ⟨x.val - a, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩

private lemma ncard_set_Ico_fin {n a b : ℕ} (hb : b ≤ n) :
    {x : Fin n | a ≤ x.val ∧ x.val < b}.ncard = b - a := by
  rw [show {x : Fin n | a ≤ x.val ∧ x.val < b} = (finIco n a b : Set (Fin n)) by
      ext x; simp [finIco], Set.ncard_coe_finset, card_finIco hb]

private lemma minDegree_eq_of_forall_le_of_exists_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hle : ∀ v : V, d ≤ G.degree v) (hex : ∃ v₀ : V, G.degree v₀ = d) : G.minDegree = d := by
  rcases hex with ⟨v₀, hv₀⟩; have : Nonempty V := ⟨v₀⟩
  exact le_antisymm ((G.minDegree_le_degree v₀).trans_eq hv₀)
    (G.le_minDegree_of_forall_le_degree d hle)

private lemma isHamiltonian_of_minDegree_fin {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hn : 3 ≤ n) (hdirac : n ≤ 2 * G.minDegree) : G.IsHamiltonian := by
  refine G.isHamiltonian_of_dirac (by simpa using hn) fun v ↦ ?_
  have := G.minDegree_le_degree v; rw [Fintype.card_fin]; omega

private lemma nat_eq_of_abs_sub_lt_one {a b : ℕ} (h : |(a : ℝ) - (b : ℝ)| < 1) : a = b := by
  rw [abs_lt] at h
  have : (b : ℤ) - 1 < (a : ℤ) := by exact_mod_cast (show (b : ℝ) - 1 < (a : ℝ) by linarith)
  have : (a : ℤ) < (b : ℤ) + 1 := by exact_mod_cast (show (a : ℝ) < (b : ℝ) + 1 by linarith)
  omega

private lemma ncard_eq_add_three_of_partition {V : Type*} [Finite V] {R : Fin 3 → Set V}
    (hR : IsIndexedPartition R) (S : Set V) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    S.ncard = (S ∩ R a).ncard + (S ∩ R b).ncard + (S ∩ R c).ncard := by
  rw [isIndexedPartition_iff] at hR
  have hunion : S = (S ∩ R a) ∪ (S ∩ R b) ∪ (S ∩ R c) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff]
    refine ⟨fun hxS ↦ ?_, fun h ↦ by rcases h with (⟨hx, -⟩ | ⟨hx, -⟩) | ⟨hx, -⟩ <;> exact hx⟩
    rcases Set.mem_iUnion.mp (hR.2.symm ▸ Set.mem_univ x) with ⟨i, hxi⟩
    rcases eq_or_ne i a with rfl | h1; · exact Or.inl (Or.inl ⟨hxS, hxi⟩)
    rcases eq_or_ne i b with rfl | h2; · exact Or.inl (Or.inr ⟨hxS, hxi⟩)
    have : i = c := Fin.ext (by
      have := i.isLt; have := a.isLt; have := b.isLt; have := c.isLt
      have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hac; have := Fin.val_ne_of_ne hbc
      have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2; omega)
    exact Or.inr ⟨hxS, this ▸ hxi⟩
  have hd1 := (hR.1 hab).mono (Set.inter_subset_right (s := S)) (Set.inter_subset_right (s := S))
  have hd2 := Disjoint.union_left
    ((hR.1 hac).mono (Set.inter_subset_right (s := S)) (Set.inter_subset_right (s := S)))
    ((hR.1 hbc).mono (Set.inter_subset_right (s := S)) (Set.inter_subset_right (s := S)))
  conv_lhs => rw [hunion]
  rw [Set.ncard_union_eq hd2, Set.ncard_union_eq hd1]

private lemma ncard_sdiff_singleton_ge {V : Type*} [Finite V] (S : Set V) (z : V) :
    S.ncard - 1 ≤ (S \ {z}).ncard := by
  have hle := Set.ncard_le_ncard (s := S) (t := (S \ {z}) ∪ {z})
    (fun u hu ↦ by by_cases h : u = z <;> simp [h, hu])
  have hun := Set.ncard_union_le (S \ {z}) {z}; rw [Set.ncard_singleton] at hun; omega

/-! ### 1. Pruned `2`-Colored Witness Family (`r ≠ 3`) -/

/-- Pruned `2`-colored witness graph on `Fin (400 * q * m)`. -/
def prunedGeneralGraph (q m : ℕ) : SimpleGraph (Fin (400 * q * m)) where
  Adj x y := x ≠ y ∧ ((100 * q * m + 20 * m + 1 ≤ x.val ∧ 100 * q * m + 20 * m + 1 ≤ y.val) ∨
    (x.val < 100 * q * m + 20 * m + 1 ∧
      100 * q * m + 20 * m + 1 ≤ y.val ∧ y.val < (300 * q + 44) * m + 1) ∨
    (y.val < 100 * q * m + 20 * m + 1 ∧
      100 * q * m + 20 * m + 1 ≤ x.val ∧ x.val < (300 * q + 44) * m + 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `prunedGeneralGraph`. -/
theorem prunedGeneralGraph_def (q m : ℕ) (x y : Fin (400 * q * m)) :
    (prunedGeneralGraph q m).Adj x y ↔ x ≠ y ∧
      ((100 * q * m + 20 * m + 1 ≤ x.val ∧ 100 * q * m + 20 * m + 1 ≤ y.val) ∨
        (x.val < 100 * q * m + 20 * m + 1 ∧
          100 * q * m + 20 * m + 1 ≤ y.val ∧ y.val < (300 * q + 44) * m + 1) ∨
        (y.val < 100 * q * m + 20 * m + 1 ∧
          100 * q * m + 20 * m + 1 ≤ x.val ∧ x.val < (300 * q + 44) * m + 1)) := Iff.rfl

@[simp, grind =]
theorem prunedGeneralGraph_adj {q m : ℕ} {x y : Fin (400 * q * m)} :
    (prunedGeneralGraph q m).Adj x y ↔ x ≠ y ∧
      ((100 * q * m + 20 * m + 1 ≤ x.val ∧ 100 * q * m + 20 * m + 1 ≤ y.val) ∨
        (x.val < 100 * q * m + 20 * m + 1 ∧
          100 * q * m + 20 * m + 1 ≤ y.val ∧ y.val < (300 * q + 44) * m + 1) ∨
        (y.val < 100 * q * m + 20 * m + 1 ∧
          100 * q * m + 20 * m + 1 ≤ x.val ∧ x.val < (300 * q + 44) * m + 1)) := Iff.rfl

/-- Decidable adjacency instance for `prunedGeneralGraph`. -/
instance instDecidableRelPrunedGeneralGraph (q m : ℕ) :
    DecidableRel (prunedGeneralGraph q m).Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `2`-coloring of `prunedGeneralGraph q m`: edges meeting `[0, 100qm)` get `0`, others `1`. -/
def prunedGeneralColoring (q m : ℕ) : (prunedGeneralGraph q m).EdgeLabeling (Fin 2) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ if x.val < 100 * q * m ∨ y.val < 100 * q * m then 0 else 1)
    (fun _ _ _ ↦ by simp only [or_comm])

/-- Unfolding characterization of `prunedGeneralColoring`. -/
theorem prunedGeneralColoring_get {q m : ℕ} {x y : Fin (400 * q * m)}
    (h : (prunedGeneralGraph q m).Adj x y) :
    (prunedGeneralColoring q m).get x y h =
      if x.val < 100 * q * m ∨ y.val < 100 * q * m then 0 else 1 := rfl

/-- For `1 ≤ q` and `1 ≤ m`, `prunedGeneralGraph q m` has minimum degree `200 * q * m + 24 * m`. -/
theorem minDegree_prunedGeneralGraph {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (prunedGeneralGraph q m).minDegree = 200 * q * m + 24 * m := by
  let N := 400 * q * m; let b := 100 * q * m + 20 * m + 1; let c := (300 * q + 44) * m + 1
  have hc_le : c ≤ N := by dsimp [c, N]; nlinarith
  have hcb : c - b = 200 * q * m + 24 * m := by
    have : c = b + (200 * q * m + 24 * m) := by dsimp [c, b]; ring
    omega
  have hdeg_lt : ∀ x : Fin N, x.val < b →
      (prunedGeneralGraph q m).degree x = 200 * q * m + 24 * m := fun x hx ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      show (prunedGeneralGraph q m).neighborFinset x = finIco N b c by
        ext y; rw [SimpleGraph.mem_neighborFinset, prunedGeneralGraph_adj, mem_finIco]
        exact ⟨fun ⟨_, _⟩ ↦ by dsimp [b, c] at hx ⊢; omega,
          fun ⟨hy1, hy2⟩ ↦ ⟨fun heq ↦ by subst heq; omega, Or.inr (Or.inl ⟨hx, hy1, hy2⟩)⟩⟩,
      card_finIco hc_le, hcb]
  have h0 : 0 < N := by dsimp [N]; nlinarith
  refine minDegree_eq_of_forall_le_of_exists_eq (fun x ↦ ?_)
    ⟨⟨0, h0⟩, hdeg_lt ⟨0, h0⟩ (by change 0 < b; dsimp [b]; omega)⟩
  by_cases hxb : x.val < b; · exact (hdeg_lt x hxb).ge
  have hle := Finset.card_le_card (s := (finIco N b N).erase x)
    (t := (prunedGeneralGraph q m).neighborFinset x) fun y hy ↦ by
      rw [Finset.mem_erase, mem_finIco] at hy; rw [SimpleGraph.mem_neighborFinset]
      exact ⟨hy.1.symm, Or.inl ⟨Nat.le_of_not_lt hxb, hy.2.1⟩⟩
  rw [Finset.card_erase_of_mem (mem_finIco.mpr ⟨Nat.le_of_not_lt hxb, x.isLt⟩), card_finIco le_rfl,
    SimpleGraph.card_neighborFinset_eq_degree] at hle
  have : 44 * m + 2 ≤ 100 * q * m := by nlinarith
  have hN : N = 4 * (100 * q * m) := by dsimp [N]; ring
  have hle' : 4 * (100 * q * m) - b - 1 ≤ (prunedGeneralGraph q m).degree x := by
    simpa only [← hN] using hle
  have : 200 * q * m = 2 * (100 * q * m) := by ring
  dsimp [b] at hle'; omega

/-- For `1 ≤ q` and `1 ≤ m`, `prunedGeneralGraph q m` is Hamiltonian. -/
theorem isHamiltonian_prunedGeneralGraph {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (prunedGeneralGraph q m).IsHamiltonian := by
  refine isHamiltonian_of_minDegree_fin (by nlinarith) ?_
  rw [minDegree_prunedGeneralGraph hq hm]; nlinarith

/-- Every Hamilton cycle in `(prunedGeneralGraph q m, prunedGeneralColoring q m)` has
`colorBias = 0`. -/
theorem colorBias_prunedGeneralColoring {q m : ℕ}
    (H : (prunedGeneralGraph q m).Subgraph) (hH : IsHamiltonCycle (prunedGeneralGraph q m) H) :
    colorBias (prunedGeneralColoring q m) H = 0 := by
  let V₁ : Set (Fin (400 * q * m)) := {x | 0 ≤ x.val ∧ x.val < 100 * q * m}
  have hind : (prunedGeneralGraph q m).IsIndepSet V₁ := fun _ hx _ hy _ hadj ↦ by
    have := hx.2; have := hy.2; have := hadj.2; omega
  have hc0 : colorEdgeCount (prunedGeneralColoring q m) H 0 = 200 * q * m := by
    rw [colorEdgeCount_eq_two_mul_of_indep hH hind (k := (0 : Fin 2)) fun u w _ ↦ by
      rw [prunedGeneralColoring_get]; simp only [V₁, Set.mem_ofPred_eq, Nat.zero_le, true_and]
      split_ifs with hor <;> simp [hor],
      ncard_set_Ico_fin (Nat.mul_le_mul_right m (Nat.mul_le_mul_right q (by omega))),
      Nat.sub_zero]; ring
  have hsum := sum_colorEdgeCount_eq_ncard_edgeSet (prunedGeneralColoring q m) H
  rw [Fin.sum_univ_two, hH.ncard_edgeSet, Fintype.card_fin] at hsum
  refine colorBias_eq_zero_of_forall_colorEdgeCount
    (by rw [Fintype.card_fin]; exact ⟨200 * q * m, by ring⟩) fun i ↦ ?_
  rw [Fintype.card_fin, show 400 * q * m / 2 = 200 * q * m by
    rw [show 400 * q * m = 2 * (200 * q * m) by ring, Nat.mul_div_right _ (by omega : 0 < 2)]]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> [exact hc0; linarith]

private lemma wingVec_prunedGeneralColoring {q m : ℕ} {v u w : Fin (400 * q * m)}
    (hvu : (prunedGeneralGraph q m).Adj v u) (hvw : (prunedGeneralGraph q m).Adj v w)
    (huw : (prunedGeneralGraph q m).Adj u w) (c : Fin 2) :
    wingVec (prunedGeneralColoring q m) v u w hvu hvw huw c =
      if v.val < 100 * q * m then (if c = 0 then 2 else 0) - (if c = 1 then 1 else 0)
      else if c = 1 then 1 else 0 := by
  rw [wingVec_def, colorInd_def, colorInd_def, colorInd_def, prunedGeneralColoring_get,
    prunedGeneralColoring_get, prunedGeneralColoring_get]
  have := hvu.2; have := hvw.2; have := huw.2
  by_cases hv : v.val < 100 * q * m
  · simp only [hv, show ¬ u.val < 100 * q * m by omega, show ¬ w.val < 100 * q * m by omega,
      or_false]; rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl <;> simp
  · simp only [hv, false_or]
    by_cases hu : u.val < 100 * q * m
    · simp only [hu, show ¬ w.val < 100 * q * m by omega, or_false, ↓reduceIte]
      rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl <;> simp
    · by_cases hw : w.val < 100 * q * m <;>
        simp only [hu, hw, or_true, or_self, ↓reduceIte] <;>
        (rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl <;> simp)

/-- Every bowtie in `(prunedGeneralGraph q m, prunedGeneralColoring q m)` is good. -/
theorem not_isBad_prunedGeneralColoring (q m : ℕ) (B : Bowtie (prunedGeneralGraph q m)) :
    ¬ B.IsBad (prunedGeneralColoring q m) := by
  rw [B.not_isBad_iff_wingVec_eq]; ext c
  rw [wingVec_prunedGeneralColoring B.adj₁₂ B.adj₁₃ B.adj₂₃ c,
    wingVec_prunedGeneralColoring B.adj₁₄ B.adj₁₅ B.adj₄₅ c]

/-- **Joint non-vacuity witness for the general `r ≠ 3` stability theorem (`r = 2`).** -/
theorem exists_witness_main_thm (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    let n := 400 * q * m; let G := prunedGeneralGraph q m; let χ := prunedGeneralColoring q m
    4 ∣ n ∧ (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (2 : ℝ) ^ 2 * (n : ℝ) ∧
      (G.minDegree : ℝ) = (n : ℝ) / 2 + 6 * (2 : ℝ) ^ 2 * (m : ℝ) ∧
      G.IsHamiltonian ∧ ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ) := by
  dsimp only
  refine ⟨⟨100 * q * m, by ring⟩, ?_, by rw [minDegree_prunedGeneralGraph hq hm]; push_cast; ring,
    isHamiltonian_prunedGeneralGraph hq hm,
    fun H hH ↦ by rw [colorBias_prunedGeneralColoring H hH]; exact_mod_cast hm⟩
  have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast; norm_num; nlinarith

/-! ### 2. Pruned `3`-Color Dominant and Tripartite Witnesses -/

/-- Pruned `3`-color dominant-branch graph on `Fin n` (`n = 6a`, `b ≤ a`, `minDegree = 3a + b`). -/
def prunedDominantThreeGraph (n a b : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((2 * a ≤ x.val ∧ 2 * a ≤ y.val) ∨
    (a ≤ x.val ∧ x.val < 2 * a ∧ 2 * a ≤ y.val) ∨ (a ≤ y.val ∧ y.val < 2 * a ∧ 2 * a ≤ x.val) ∨
    (x.val < a ∧ 2 * a ≤ y.val ∧ y.val < 5 * a + b) ∨
    (y.val < a ∧ 2 * a ≤ x.val ∧ x.val < 5 * a + b))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `prunedDominantThreeGraph`. -/
theorem prunedDominantThreeGraph_def (n a b : ℕ) (x y : Fin n) :
    (prunedDominantThreeGraph n a b).Adj x y ↔ x ≠ y ∧ ((2 * a ≤ x.val ∧ 2 * a ≤ y.val) ∨
      (a ≤ x.val ∧ x.val < 2 * a ∧ 2 * a ≤ y.val) ∨ (a ≤ y.val ∧ y.val < 2 * a ∧ 2 * a ≤ x.val) ∨
      (x.val < a ∧ 2 * a ≤ y.val ∧ y.val < 5 * a + b) ∨
      (y.val < a ∧ 2 * a ≤ x.val ∧ x.val < 5 * a + b)) := Iff.rfl

@[simp, grind =]
theorem prunedDominantThreeGraph_adj {n a b : ℕ} {x y : Fin n} :
    (prunedDominantThreeGraph n a b).Adj x y ↔ x ≠ y ∧ ((2 * a ≤ x.val ∧ 2 * a ≤ y.val) ∨
      (a ≤ x.val ∧ x.val < 2 * a ∧ 2 * a ≤ y.val) ∨ (a ≤ y.val ∧ y.val < 2 * a ∧ 2 * a ≤ x.val) ∨
      (x.val < a ∧ 2 * a ≤ y.val ∧ y.val < 5 * a + b) ∨
      (y.val < a ∧ 2 * a ≤ x.val ∧ x.val < 5 * a + b)) := Iff.rfl

/-- Decidable adjacency instance for `prunedDominantThreeGraph`. -/
instance instDecidableRelPrunedDominantThreeGraph (n a b : ℕ) :
    DecidableRel (prunedDominantThreeGraph n a b).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- `3`-coloring of `prunedDominantThreeGraph n a b`. -/
def prunedDominantThreeColoring (n a b : ℕ) :
    (prunedDominantThreeGraph n a b).EdgeLabeling (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ if x.val < a ∨ y.val < a then 0
      else if x.val < 2 * a ∨ y.val < 2 * a then 1 else 2) (fun _ _ _ ↦ by simp only [or_comm])

/-- Unfolding characterization of `prunedDominantThreeColoring`. -/
theorem prunedDominantThreeColoring_get {n a b : ℕ} {x y : Fin n}
    (h : (prunedDominantThreeGraph n a b).Adj x y) :
    (prunedDominantThreeColoring n a b).get x y h = if x.val < a ∨ y.val < a then 0
      else if x.val < 2 * a ∨ y.val < 2 * a then 1 else 2 := rfl

/-- Core properties of `(prunedDominantThreeGraph n a b, prunedDominantThreeColoring n a b)`:
minimum degree `3 * a + b`, Hamiltonicity, zero cycle color-bias, and dominant-color stability. -/
theorem props_prunedDominantThree {n a b s : ℕ} (hn : n = 6 * a) (ha : 2 ≤ a) (hb : b ≤ a)
    (hs : 1 ≤ s) :
    (prunedDominantThreeGraph n a b).minDegree = 3 * a + b ∧
      (prunedDominantThreeGraph n a b).IsHamiltonian ∧
      (∀ H, IsHamiltonCycle (prunedDominantThreeGraph n a b) H →
        colorBias (prunedDominantThreeColoring n a b) H = 0) ∧
      HasDominantColorStability (prunedDominantThreeGraph n a b)
        (prunedDominantThreeColoring n a b) s := by
  have hdeg0 : ∀ x : Fin n, x.val < a → (prunedDominantThreeGraph n a b).degree x = 3 * a + b :=
    fun x hx ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        show (prunedDominantThreeGraph n a b).neighborFinset x = finIco n (2 * a) (5 * a + b) by
          ext y; rw [SimpleGraph.mem_neighborFinset, prunedDominantThreeGraph_adj, mem_finIco]
          exact ⟨fun ⟨_, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨fun heq ↦ by subst heq; omega, by omega⟩⟩,
        card_finIco (by omega)]; omega
  have hmin : (prunedDominantThreeGraph n a b).minDegree = 3 * a + b := by
    refine minDegree_eq_of_forall_le_of_exists_eq (fun x ↦ ?_)
      ⟨⟨0, by omega⟩, hdeg0 ⟨0, by omega⟩ (by change 0 < a; omega)⟩
    by_cases hx0 : x.val < a; · exact (hdeg0 x hx0).ge
    by_cases hx1 : x.val < 2 * a
    · have hle := Finset.card_le_card (s := finIco n (2 * a) n)
        (t := (prunedDominantThreeGraph n a b).neighborFinset x) fun y hy ↦ by
          rw [mem_finIco] at hy; rw [SimpleGraph.mem_neighborFinset, prunedDominantThreeGraph_adj]
          exact ⟨fun heq ↦ by subst heq; omega, by omega⟩
      rw [card_finIco le_rfl, SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
    · have hle := Finset.card_le_card (s := (finIco n a n).erase x)
        (t := (prunedDominantThreeGraph n a b).neighborFinset x) fun y hy ↦ by
          rw [Finset.mem_erase, mem_finIco] at hy
          rw [SimpleGraph.mem_neighborFinset, prunedDominantThreeGraph_adj]
          exact ⟨hy.1.symm, by omega⟩
      rw [Finset.card_erase_of_mem (mem_finIco.mpr ⟨by omega, x.isLt⟩), card_finIco le_rfl,
        SimpleGraph.card_neighborFinset_eq_degree] at hle; omega
  refine ⟨hmin, isHamiltonian_of_minDegree_fin (by omega) (by rw [hmin]; omega),
    fun H hH ↦ ?_, ?_⟩
  · have hc0 : colorEdgeCount (prunedDominantThreeColoring n a b) H 0 = 2 * a := by
      rw [colorEdgeCount_eq_two_mul_of_indep hH (S := {x | 0 ≤ x.val ∧ x.val < a})
        (fun _ hx _ hy _ hadj ↦ by have := hx.2; have := hy.2; have := hadj.2; omega) fun u w _ ↦ by
          rw [prunedDominantThreeColoring_get]; simp only [Set.mem_ofPred_eq, Nat.zero_le, true_and]
          split_ifs with h0 <;> simp [h0], ncard_set_Ico_fin (by omega), Nat.sub_zero]
    have hc1 : colorEdgeCount (prunedDominantThreeColoring n a b) H 1 = 2 * a := by
      rw [colorEdgeCount_eq_two_mul_of_indep hH (S := {x | a ≤ x.val ∧ x.val < 2 * a})
        (fun _ hx _ hy _ hadj ↦ by
          have := hx.1; have := hx.2; have := hy.1; have := hy.2; have := hadj.2; omega)
        fun u w hadj ↦ by
          rw [prunedDominantThreeColoring_get]; simp only [Set.mem_ofPred_eq]; have := hadj.2
          exact ⟨fun hcol ↦ by split_ifs at hcol with h0 h1 <;> [simp at hcol; omega; simp at hcol],
            fun _ ↦ by simp [show ¬ (u.val < a ∨ w.val < a) by omega,
              show u.val < 2 * a ∨ w.val < 2 * a by omega]⟩, ncard_set_Ico_fin (by omega)]; omega
    have hsum := sum_colorEdgeCount_eq_ncard_edgeSet (prunedDominantThreeColoring n a b) H
    rw [Fin.sum_univ_three, hH.ncard_edgeSet, Fintype.card_fin] at hsum
    have hc2 : colorEdgeCount (prunedDominantThreeColoring n a b) H 2 = 2 * a := by omega
    refine colorBias_eq_zero_of_forall_colorEdgeCount
      (by rw [Fintype.card_fin, hn]; exact ⟨2 * a, by ring⟩) fun i ↦ ?_
    rw [Fintype.card_fin, show n / 3 = 2 * a by omega]
    match i with | ⟨0, _⟩ => exact hc0 | ⟨1, _⟩ => exact hc1 | ⟨2, _⟩ => exact hc2
  · have hn6 : n / (2 * 3) = a := by omega
    have hp0 : ∀ x, x ∈ extremalGeneralPart 3 n ⟨0, by omega⟩ → x.val < a := fun x hx ↦ by
      rw [extremalGeneralPart_def, hn6] at hx; dsimp at hx; omega
    have hp1 : ∀ x, x ∈ extremalGeneralPart 3 n ⟨1, by omega⟩ → a ≤ x.val ∧ x.val < 2 * a :=
      fun x hx ↦ by rw [extremalGeneralPart_def, hn6] at hx; dsimp at hx; exact ⟨by omega, by omega⟩
    have hp2 : ∀ x, x ∈ extremalGeneralPart 3 n ⟨3 - 1, by omega⟩ → 2 * a ≤ x.val := fun x hx ↦ by
      rw [extremalGeneralPart_def, hn6] at hx; dsimp at hx; exact hx
    rw [hasDominantColorStability_iff]
    refine ⟨⟨3 - 1, by omega⟩, extremalGeneralPart 3 n, isIndexedPartition_extremalGeneralPart
      (by omega) ⟨a, by omega⟩ (by omega), ?_, ?_, ?_, ?_, ?_⟩
    · rw [ncard_extremalGeneralPart_dom (by omega) ⟨a, by omega⟩, Fintype.card_fin, hn,
        show (3 + 1) * (6 * a) / (2 * 3) = 4 * a by omega]
      have hcast : ((4 * a : ℕ) : ℝ) -
          (((3 : ℕ) : ℝ) + 1) * ((6 * a : ℕ) : ℝ) / (2 * ((3 : ℕ) : ℝ)) = 0 := by push_cast; ring
      rw [hcast, abs_zero]; exact zero_lt_one
    · intro i hik
      have hi_lt : i.val + 1 < 3 := by
        have h := Fin.val_ne_of_ne hik; dsimp at h; have := i.isLt; omega
      rw [ncard_extremalGeneralPart_lt ⟨a, by omega⟩ hi_lt, Fintype.card_fin, hn,
        show 6 * a / (2 * 3) = a by omega]
      have hcast : (a : ℝ) - ((6 * a : ℕ) : ℝ) / (2 * ((3 : ℕ) : ℝ)) = 0 := by push_cast; ring
      rw [hcast, abs_zero]; exact zero_lt_one
    · refine isNearlyMonochromatic_of_monochromatic hs fun u v hF ↦ ?_
      rcases inducedSubgraph_adj.mp hF with ⟨hu, hv, _⟩
      have := hp2 u hu; have := hp2 v hv; rw [prunedDominantThreeColoring_get]
      simp [show ¬ (u.val < a ∨ v.val < a) by omega,
        show ¬ (u.val < 2 * a ∨ v.val < 2 * a) by omega]
    · intro i hik
      match i with
      | ⟨0, _⟩ =>
        refine isNearlyMonochromatic_of_monochromatic hs fun u v hF ↦ ?_
        rcases bipartiteSubgraph_adj.mp hF with ⟨_, ⟨hu, _⟩ | ⟨_, hv⟩⟩ <;>
          [have := hp0 u hu; have := hp0 v hv] <;>
          (rw [prunedDominantThreeColoring_get]; simp [this])
      | ⟨1, _⟩ =>
        refine isNearlyMonochromatic_of_monochromatic hs fun u v hF ↦ ?_
        rcases bipartiteSubgraph_adj.mp hF with ⟨_, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ <;>
          [ (have := hp1 u hu; have := hp2 v hv); (have := hp1 v hu; have := hp2 u hv)] <;>
          (rw [prunedDominantThreeColoring_get];
           simp [show ¬ (u.val < a ∨ v.val < a) by omega,
             show u.val < 2 * a ∨ v.val < 2 * a by omega])
      | ⟨2, _⟩ => exact (hik rfl).elim
    · refine isNearlyEmpty_of_isIndepSet (fun x hx y hy _ hadj ↦ ?_) hs
      rcases Set.mem_iUnion₂.mp hx with ⟨i, hik, hxi⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨j, hjk, hyj⟩
      have hi : i.val + 1 < 3 := by
        have h := Fin.val_ne_of_ne hik; dsimp at h; have := i.isLt; omega
      have hj : j.val + 1 < 3 := by
        have h := Fin.val_ne_of_ne hjk; dsimp at h; have := j.isLt; omega
      rw [extremalGeneralPart_def, hn6] at hxi hyj
      simp only [hi, hj, ↓reduceIte, Set.mem_ofPred_eq] at hxi hyj
      have := lt_of_lt_of_le hxi.2 (Nat.mul_le_mul_right a (by omega : i.val + 1 ≤ 2))
      have := lt_of_lt_of_le hyj.2 (Nat.mul_le_mul_right a (by omega : j.val + 1 ≤ 2))
      have := hadj.2; omega

/-- Pruned `3`-color tripartite-branch witness graph on `Fin n` (`n = 6k`, `c + 1 ≤ 2k`). -/
def prunedTripartiteThreeGraph (n c : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x.val % 3 ≠ y.val % 3 ∧ ¬ (x.val = 0 ∧ y.val % 3 = 2 ∧ 3 * c ≤ y.val) ∧
    ¬ (y.val = 0 ∧ x.val % 3 = 2 ∧ 3 * c ≤ x.val)
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `prunedTripartiteThreeGraph`. -/
theorem prunedTripartiteThreeGraph_def (n c : ℕ) (x y : Fin n) :
    (prunedTripartiteThreeGraph n c).Adj x y ↔ x.val % 3 ≠ y.val % 3 ∧
      ¬ (x.val = 0 ∧ y.val % 3 = 2 ∧ 3 * c ≤ y.val) ∧
      ¬ (y.val = 0 ∧ x.val % 3 = 2 ∧ 3 * c ≤ x.val) := Iff.rfl

@[simp, grind =]
theorem prunedTripartiteThreeGraph_adj {n c : ℕ} {x y : Fin n} :
    (prunedTripartiteThreeGraph n c).Adj x y ↔ x.val % 3 ≠ y.val % 3 ∧
      ¬ (x.val = 0 ∧ y.val % 3 = 2 ∧ 3 * c ≤ y.val) ∧
      ¬ (y.val = 0 ∧ x.val % 3 = 2 ∧ 3 * c ≤ x.val) := Iff.rfl

/-- Decidable adjacency instance for `prunedTripartiteThreeGraph`. -/
instance instDecidableRelPrunedTripartiteThreeGraph (n c : ℕ) :
    DecidableRel (prunedTripartiteThreeGraph n c).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- `3`-coloring of `prunedTripartiteThreeGraph n c` restricting `extremalThreeColoring n`. -/
def prunedTripartiteThreeColoring (n c : ℕ) :
    (prunedTripartiteThreeGraph n c).EdgeLabeling (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦ ⟨(6 - x.val % 3 - y.val % 3) % 3, Nat.mod_lt _ (by omega)⟩)
    (fun x y _ ↦ by
      ext; dsimp only
      have := Nat.mod_lt x.val (by omega : 0 < 3); have := Nat.mod_lt y.val (by omega : 0 < 3)
      omega)

/-- Unfolding characterization of `prunedTripartiteThreeColoring`. -/
theorem prunedTripartiteThreeColoring_get {n c : ℕ} {x y : Fin n}
    (h : (prunedTripartiteThreeGraph n c).Adj x y) :
    (prunedTripartiteThreeColoring n c).get x y h =
      ⟨(6 - x.val % 3 - y.val % 3) % 3, Nat.mod_lt _ (by omega)⟩ := rfl

private lemma props_prunedTripartiteThree {n k c s : ℕ} (hn : n = 6 * k) (hk : 1 ≤ k)
    (hc_lo : k + 1 ≤ c) (hc_hi : c + 1 ≤ 2 * k) (hs : 1 ≤ s) :
    (prunedTripartiteThreeGraph n c).minDegree = 2 * k + c ∧
      (prunedTripartiteThreeGraph n c).IsHamiltonian ∧
      (∀ H, IsHamiltonCycle (prunedTripartiteThreeGraph n c) H →
        colorBias (prunedTripartiteThreeColoring n c) H = 0) ∧
      HasSymmetricTripartiteStability (prunedTripartiteThreeGraph n c)
        (prunedTripartiteThreeColoring n c) s := by
  have hdvd3 : 3 ∣ n := ⟨2 * k, by omega⟩; let z0 : Fin n := ⟨0, by omega⟩
  have hdeg0 : (prunedTripartiteThreeGraph n c).degree z0 = 2 * k + c := by
    let F1 := Finset.univ.filter fun y : Fin n ↦ y.val % 3 = 1
    let F2 := Finset.univ.filter fun y : Fin n ↦ y.val % 3 = 2 ∧ y.val < 3 * c
    have hdisj : Disjoint F1 F2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F1, F2] at h1 h2; omega
    have hF1 : #F1 = 2 * k := by
      have heq : (F1 : Set (Fin n)) = extremalThreePart n 1 := by
        ext y; simp [F1, extremalThreePart_def]
      rw [← Set.ncard_coe_finset, heq, ncard_extremalThreePart hdvd3 1]; omega
    have hF2 : #F2 = c := by
      rw [← Finset.card_range c]; symm
      refine Finset.card_bij (fun (j : ℕ) (hj : j ∈ Finset.range c) ↦
          (⟨3 * j + 2, by rw [Finset.mem_range] at hj; omega⟩ : Fin n))
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Finset.mem_range] at hj; dsimp; omega⟩)
        (fun j₁ _ j₂ _ heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega) (fun y hy ↦ ?_)
      rcases (Finset.mem_filter.mp hy).2 with ⟨_, _⟩; have := Nat.div_add_mod y.val 3
      exact ⟨y.val / 3, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      show (prunedTripartiteThreeGraph n c).neighborFinset z0 = F1 ∪ F2 by
        ext y; simp only [SimpleGraph.mem_neighborFinset, prunedTripartiteThreeGraph_adj,
          Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, z0, F1, F2]
        have := Nat.mod_lt y.val (by omega : 0 < 3); omega,
      Finset.card_union_of_disjoint hdisj, hF1, hF2]
  have hmin : (prunedTripartiteThreeGraph n c).minDegree = 2 * k + c := by
    refine minDegree_eq_of_forall_le_of_exists_eq (fun x ↦ ?_) ⟨z0, hdeg0⟩
    by_cases hx0 : x = z0; · rw [hx0, hdeg0]
    have hle := Finset.card_le_card (s := ((extremalThreeGraph n).neighborFinset x).erase z0)
      (t := (prunedTripartiteThreeGraph n c).neighborFinset x) fun y hy ↦ by
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, extremalThreeGraph_adj] at hy
        rw [SimpleGraph.mem_neighborFinset, prunedTripartiteThreeGraph_adj]
        exact ⟨hy.2, fun ⟨h, _⟩ ↦ hx0 (Fin.ext h), fun ⟨h, _⟩ ↦ hy.1 (Fin.ext h)⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    have hdeg_ext := degree_extremalThreeGraph hdvd3 x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, show 2 * n / 3 = 4 * k by omega] at hdeg_ext
    have := Finset.pred_card_le_card_erase (s := (extremalThreeGraph n).neighborFinset x) (a := z0)
    omega
  have hcol_iff : ∀ (i : Fin 3) ⦃u w : Fin n⦄ (h : (prunedTripartiteThreeGraph n c).Adj u w),
      (prunedTripartiteThreeColoring n c).get u w h = i ↔
        u ∉ extremalThreePart n i ∧ w ∉ extremalThreePart n i :=
    fun i _ _ h ↦ extremalThreeColoring_eq_iff i h.1
  have hind : ∀ i : Fin 3, (prunedTripartiteThreeGraph n c).IsIndepSet (extremalThreePart n i) :=
    fun _ _ hx _ hy _ hadj ↦ hadj.1 (hx.trans hy.symm)
  refine ⟨hmin, isHamiltonian_of_minDegree_fin (by omega) (by rw [hmin]; omega),
    fun H hH ↦ colorBias_eq_zero_of_tripartite (by simpa using hdvd3)
      (fun i ↦ by rw [Fintype.card_fin]; exact ncard_extremalThreePart hdvd3 i)
      hind hcol_iff hH, ?_⟩
  rw [hasSymmetricTripartiteStability_iff]
  refine ⟨extremalThreePart n, isIndexedPartition_extremalThreePart n, fun i ↦ ?_,
    fun i ↦ isNearlyEmpty_of_isIndepSet (hind i) hs,
    fun _ _ d' _ hik hjk ↦ isNearlyMonochromatic_of_monochromatic hs fun u v hF ↦ ?_⟩
  · rw [ncard_extremalThreePart hdvd3 i, Fintype.card_fin, hn, show 6 * k / 3 = 2 * k by omega]
    have hcast : ((2 * k : ℕ) : ℝ) - ((6 * k : ℕ) : ℝ) / 3 = 0 := by push_cast; ring
    rw [hcast, abs_zero]; exact zero_lt_one
  · rcases bipartiteSubgraph_adj.mp hF with ⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> [skip; symm at hadj]
    · exact (hcol_iff d' hadj).mpr
        ⟨fun h ↦ hik (Fin.ext (hu.symm.trans h)), fun h ↦ hjk (Fin.ext (hv.symm.trans h))⟩
    · exact ((prunedTripartiteThreeColoring n c).get_comm _ _ _).trans ((hcol_iff d' hadj).mpr
        ⟨fun h ↦ hik (Fin.ext (hv.symm.trans h)), fun h ↦ hjk (Fin.ext (hu.symm.trans h))⟩)

private lemma not_hasDominantColorStability_prunedTripartiteThree {n k c s : ℕ}
    (hn : n = 6 * k) (hk : 1 ≤ k) (hs_le : 12 * s ≤ k) :
    ¬ HasDominantColorStability (prunedTripartiteThreeGraph n c)
      (prunedTripartiteThreeColoring n c) s := by
  have hdvd3 : 3 ∣ n := ⟨2 * k, by omega⟩
  have hP_part := isIndexedPartition_extremalThreePart n
  have hP_card : ∀ i : Fin 3, (extremalThreePart n i).ncard = 2 * k := fun i ↦ by
    rw [ncard_extremalThreePart hdvd3 i]; omega
  have hcol_iff : ∀ (i : Fin 3) ⦃u w : Fin n⦄ (h : (prunedTripartiteThreeGraph n c).Adj u w),
      (prunedTripartiteThreeColoring n c).get u w h = i ↔
        u ∉ extremalThreePart n i ∧ w ∉ extremalThreePart n i :=
    fun i _ _ h ↦ extremalThreeColoring_eq_iff i h.1
  rw [hasDominantColorStability_iff]
  rintro ⟨d, Q, hQ_part, hQd_card, _, hQd_mono, hQbip_mono, -⟩
  have hnR : (Fintype.card (Fin n) : ℝ) = 6 * (k : ℝ) := by
    rw [Fintype.card_fin, hn]; push_cast; ring
  have hQd_eq : (Q d).ncard = 4 * k := nat_eq_of_abs_sub_lt_one <| by
    rw [hnR] at hQd_card; convert hQd_card using 2; push_cast; ring
  let i₁ : Fin 3 := ⟨(d.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  let i₂ : Fin 3 := ⟨(d.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
  have hdi₁ : d ≠ i₁ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [i₁] at this; have := d.isLt; omega
  have hdi₂ : d ≠ i₂ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [i₂] at this; have := d.isLt; omega
  have hi₁i₂ : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
  have hsum_Qd := ncard_eq_add_three_of_partition hP_part (Q d) hdi₁ hdi₂ hi₁i₂
  have hsum_Pd := ncard_eq_add_three_of_partition hQ_part (extremalThreePart n d) hdi₁ hdi₂ hi₁i₂
  let z0 : Fin n := ⟨0, by omega⟩
  rw [isIndexedPartition_iff] at hP_part
  by_cases hcase : 3 * s ≤ (Q d ∩ extremalThreePart n d).ncard
  · have hle_Pd := (Set.ncard_le_ncard (s := Q d ∩ extremalThreePart n d)
      Set.inter_subset_right).trans_eq (hP_card d)
    obtain ⟨j, hjd, hj_card⟩ : ∃ j : Fin 3, j ≠ d ∧ k ≤ (Q d ∩ extremalThreePart n j).ncard := by
      by_cases h1 : k ≤ (Q d ∩ extremalThreePart n i₁).ncard
      · exact ⟨i₁, hdi₁.symm, h1⟩
      · exact ⟨i₂, hdi₂.symm, by omega⟩
    refine not_isNearlyEmpty_of_bipartite
      (X := (Q d ∩ extremalThreePart n d) \ {z0}) (Y := (Q d ∩ extremalThreePart n j) \ {z0})
      (s := s) (((hP_part.1 hjd.symm).mono Set.inter_subset_right Set.inter_subset_right).mono
        Set.sdiff_subset Set.sdiff_subset)
      (by have := ncard_sdiff_singleton_ge (Q d ∩ extremalThreePart n d) z0; omega)
      (by have := ncard_sdiff_singleton_ge (Q d ∩ extremalThreePart n j) z0; omega)
      (fun x ⟨⟨hxQ, hxP⟩, hx0⟩ y ⟨⟨hyQ, hyP⟩, hy0⟩ ↦ ?_) hQd_mono
    rw [avoidingColorSubgraph_adj, inducedSubgraph_adj]
    exact ⟨⟨hxQ, hyQ, by rw [hxP, hyP]; exact Fin.val_ne_of_ne hjd.symm,
      fun ⟨h, _⟩ ↦ hx0 (Fin.ext h), fun ⟨h, _⟩ ↦ hy0 (Fin.ext h)⟩,
      fun h hget ↦ ((hcol_iff d h).mp hget).1 hxP⟩
  · rw [Set.inter_comm (extremalThreePart n d) (Q d), hP_card d] at hsum_Pd
    obtain ⟨i, j, hid, _, hi_card, hsum_Qd'⟩ :
        ∃ i j : Fin 3, i ≠ d ∧ j ≠ d ∧ 2 * s ≤ (extremalThreePart n d ∩ Q i).ncard ∧
          (Q d).ncard = (Q d ∩ extremalThreePart n d).ncard +
            (Q d ∩ extremalThreePart n i).ncard + (Q d ∩ extremalThreePart n j).ncard := by
      by_cases h1 : 2 * s ≤ (extremalThreePart n d ∩ Q i₁).ncard
      · exact ⟨i₁, i₂, hdi₁.symm, hdi₂.symm, h1, hsum_Qd⟩
      · exact ⟨i₂, i₁, hdi₂.symm, hdi₁.symm, by omega, by omega⟩
    have hle_Pj := (Set.ncard_le_ncard (s := Q d ∩ extremalThreePart n j)
      Set.inter_subset_right).trans_eq (hP_card j)
    refine not_isNearlyEmpty_of_bipartite
      (X := (extremalThreePart n d ∩ Q i) \ {z0}) (Y := (Q d ∩ extremalThreePart n i) \ {z0})
      (s := s) (((hP_part.1 hid.symm).mono Set.inter_subset_left Set.inter_subset_right).mono
        Set.sdiff_subset Set.sdiff_subset)
      (by have := ncard_sdiff_singleton_ge (extremalThreePart n d ∩ Q i) z0; omega)
      (by have := ncard_sdiff_singleton_ge (Q d ∩ extremalThreePart n i) z0; omega)
      (fun x ⟨⟨hxP, hxQ⟩, hx0⟩ y ⟨⟨hyQ, hyP⟩, hy0⟩ ↦ ?_) (hQbip_mono i hid)
    rw [avoidingColorSubgraph_adj, bipartiteSubgraph_adj]
    exact ⟨⟨⟨by rw [hxP, hyP]; exact Fin.val_ne_of_ne hid.symm,
      fun ⟨h, _⟩ ↦ hx0 (Fin.ext h), fun ⟨h, _⟩ ↦ hy0 (Fin.ext h)⟩, Or.inl ⟨hxQ, hyQ⟩⟩,
      fun h hget ↦ ((hcol_iff i h).mp hget).2 hyP⟩

/-- **Joint non-vacuity witness for the symmetric tripartite branch of `thm_three_colorable_or`
and `thm_three_colorable_xor`.** -/
theorem exists_tripartite_witness_thm_three_colorable (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    let n := 64800 * q * m; let G := prunedTripartiteThreeGraph n (10800 * q * m + 54 * m)
    let χ := prunedTripartiteThreeColoring n (10800 * q * m + 54 * m)
    6 ∣ n ∧ (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 * (n : ℝ) ∧
      (G.minDegree : ℝ) = (n : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ∧
      G.IsHamiltonian ∧ (∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) ∧
      HasSymmetricTripartiteStability G χ (900 * m) ∧
      ¬ HasDominantColorStability G χ (900 * m) := by
  dsimp only
  obtain ⟨hmin, hham, hbias, htri⟩ :=
    props_prunedTripartiteThree (n := 64800 * q * m) (k := 10800 * q * m)
      (c := 10800 * q * m + 54 * m) (s := 900 * m)
      (by ring) (by nlinarith) (by omega) (by nlinarith) (by omega)
  refine ⟨⟨10800 * q * m, by ring⟩, ?_, by rw [hmin]; push_cast; ring, hham,
    fun H hH ↦ by rw [hbias H hH]; exact_mod_cast hm, htri,
    not_hasDominantColorStability_prunedTripartiteThree (k := 10800 * q * m)
      (by ring) (by nlinarith) (by nlinarith)⟩
  have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast; norm_num; nlinarith

private lemma not_hasSymmetricTripartiteStability_prunedDominantThree {n a b s : ℕ}
    (hn : n = 6 * a) (hs_le : 3 * s ≤ 2 * a) :
    ¬ HasSymmetricTripartiteStability (prunedDominantThreeGraph n a b)
      (prunedDominantThreeColoring n a b) s := by
  classical
  rw [hasSymmetricTripartiteStability_iff]; rintro ⟨P, hP_part, _, hP_empty, -⟩
  let C : Set (Fin n) := {x | 2 * a ≤ x.val ∧ x.val < n}
  have hC_card : C.ncard = 4 * a := by rw [ncard_set_Ico_fin le_rfl]; omega
  have hsum := ncard_eq_add_three_of_partition hP_part C
    (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)
    (show (1 : Fin 3) ≠ 2 by decide)
  obtain ⟨i, hi_card⟩ : ∃ i : Fin 3, 2 * s ≤ (C ∩ P i).ncard := by
    by_cases h0 : 2 * s ≤ (C ∩ P 0).ncard; · exact ⟨0, h0⟩
    by_cases h1 : 2 * s ≤ (C ∩ P 1).ncard; · exact ⟨1, h1⟩
    exact ⟨2, by omega⟩
  obtain ⟨AB, hAB_sub, hAB_card⟩ := Finset.exists_subset_card_eq
    (s := (C ∩ P i).toFinset) (n := 2 * s) (by rw [← Set.ncard_eq_toFinset_card']; exact hi_card)
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (s := AB) (n := s) (by omega)
  refine not_isNearlyEmpty_of_bipartite (X := (A : Set _)) (Y := ((AB \ A : Finset _) : Set _))
    (s := s) (Finset.disjoint_coe.mpr disjoint_sdiff_self_right)
    (by rw [Set.ncard_coe_finset, hA_card])
    (by rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset hA_sub, hAB_card, hA_card]; omega)
    (fun x hxA y hyB ↦ ?_) (hP_empty i)
  have hxCP : x ∈ C ∩ P i := Set.mem_toFinset.mp (hAB_sub (hA_sub hxA))
  have hyCP : y ∈ C ∩ P i := Set.mem_toFinset.mp (hAB_sub (Finset.sdiff_subset hyB))
  exact inducedSubgraph_adj.mpr ⟨hxCP.2, hyCP.2,
    fun heq ↦ (Finset.mem_sdiff.mp hyB).2 (heq ▸ hxA), Or.inl ⟨hxCP.1.1, hyCP.1.1⟩⟩

/-- **Joint non-vacuity witness for the dominant-color branch of `thm_three_colorable_or` and
`thm_three_colorable_xor`.** -/
theorem exists_dominant_witness_thm_three_colorable (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) :
    let n := 64800 * q * m; let G := prunedDominantThreeGraph n (10800 * q * m) (54 * m)
    let χ := prunedDominantThreeColoring n (10800 * q * m) (54 * m)
    6 ∣ n ∧ (m : ℝ) < (2 : ℝ) ^ (-6 : ℤ) * (3 : ℝ) ^ 2 * (n : ℝ) ∧
      (G.minDegree : ℝ) = (n : ℝ) / 2 + 6 * (3 : ℝ) ^ 2 * (m : ℝ) ∧
      G.IsHamiltonian ∧ (∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) ∧
      HasDominantColorStability G χ (900 * m) ∧
      ¬ HasSymmetricTripartiteStability G χ (900 * m) := by
  dsimp only
  obtain ⟨hmin, hham, hbias, hdom⟩ :=
    props_prunedDominantThree (n := 64800 * q * m) (a := 10800 * q * m) (b := 54 * m)
      (s := 900 * m) (by ring) (by nlinarith) (by nlinarith) (by omega)
  refine ⟨⟨10800 * q * m, by ring⟩, ?_, by rw [hmin]; push_cast; ring, hham,
    fun H hH ↦ by rw [hbias H hH]; exact_mod_cast hm, hdom,
    not_hasSymmetricTripartiteStability_prunedDominantThree (by ring) (by nlinarith)⟩
  have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast; norm_num; nlinarith

end Papers.arxiv_2507_17739
