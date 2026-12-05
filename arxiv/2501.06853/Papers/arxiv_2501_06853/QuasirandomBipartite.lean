module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Marcelo
   Sales, Mathias Schacht, "Relative Tur\'an densities of ordered graphs", arXiv:2501.06853,
   https://arxiv.org/abs/2501.06853v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
import PaperLib.Analysis.BanachUniversality.Hoeffding
import Mathlib.Data.Fintype.Powerset

/-!
# Quasirandom Bipartite Building Blocks for Recursive Host Graphs

This module formalizes the half-interval partition of `Fin n` into `leftHalf n` (`[0, n/2)`) and
`rightHalf n` (`[n/2, n)`), the cross-edge count `e_G(X, Y)` between vertex subsets, and the
Arman--Rödl--Sales quasirandom bipartite graphs `B_ε(n, d)` from Section 3 of `arXiv:2501.06853v1`
with exact edge count `n² / 2^(d+1)` and uniform rectangle discrepancy at most
`ε n² / (k 2^(d+2))`, including the complete-bipartite characterization at depth `d = 1` and the
probabilistic Hoeffding existence proof for all sufficiently large multiples of `2^d`. All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_06853.leftHalf`, `Papers.arxiv_2501_06853.rightHalf`,
  `Papers.arxiv_2501_06853.leftEmb`, `Papers.arxiv_2501_06853.rightEmb`: the two halves
  `[0, n/2)` and `[n/2, n)` of `Fin n` and their canonical order-preserving embeddings from
  `Fin (n / 2)`.
* `Papers.arxiv_2501_06853.crossEdgeCount` and
  `Papers.arxiv_2501_06853.ncard_edgeSet_eq_crossEdgeCount_halves`: the cross-edge count
  `e_G(X, Y)` and its agreement with `B.edgeSet.ncard` for half-bipartite graphs.
* `Papers.arxiv_2501_06853.IsARSBipartite`,
  `Papers.arxiv_2501_06853.exists_isARSBipartite_one`,
  `Papers.arxiv_2501_06853.IsARSBipartite.adj_one_iff`, and
  `Papers.arxiv_2501_06853.exists_isARSBipartite`: quasirandom bipartite building blocks
  `B_ε(n, d)`, uniqueness at `d = 1`, and existence via sub-Gaussian Hoeffding concentration and
  exact edge adjustment.

## Source correspondence

* Section 3, quasirandom bipartite building blocks `B_ε(n, d)` (`main.tex` lines 549--557):
  `leftHalf`, `rightHalf`, `crossEdgeCount`, `IsARSBipartite`, `exists_isARSBipartite`.
* Section 3, base-depth characterization `B_ε(n, 1)` as the complete bipartite graph between
  `[n/2]` and `(n/2, n]` (`main.tex` lines 567--568): `exists_isARSBipartite_one`,
  `IsARSBipartite.adj_one_iff`.
-/

public section

namespace Papers.arxiv_2501_06853

open Finset

/-! ### Halves of `Fin n`, embeddings, and cross-edge counts -/

/-- The left half `{x : Fin n | x < n / 2}` of `Fin n`. -/
def leftHalf (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.val < n / 2

/-- Definitional expansion of `leftHalf`. -/
theorem leftHalf_def (n : ℕ) :
    leftHalf n = Finset.univ.filter fun x : Fin n ↦ x.val < n / 2 := by rfl

@[simp]
theorem mem_leftHalf {n : ℕ} {x : Fin n} : x ∈ leftHalf n ↔ x.val < n / 2 := by
  simp [leftHalf]

/-- The right half `{x : Fin n | n / 2 ≤ x}` of `Fin n`. -/
def rightHalf (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ n / 2 ≤ x.val

/-- Definitional expansion of `rightHalf`. -/
theorem rightHalf_def (n : ℕ) :
    rightHalf n = Finset.univ.filter fun x : Fin n ↦ n / 2 ≤ x.val := by rfl

@[simp]
theorem mem_rightHalf {n : ℕ} {x : Fin n} : x ∈ rightHalf n ↔ n / 2 ≤ x.val := by
  simp [rightHalf]

/-- The halves `leftHalf n` and `rightHalf n` are disjoint. -/
theorem disjoint_leftHalf_rightHalf (n : ℕ) : Disjoint (leftHalf n) (rightHalf n) := by
  rw [Finset.disjoint_left]
  intro x hxL hxR
  have := mem_leftHalf.mp hxL
  have := mem_rightHalf.mp hxR
  omega

/-- The halves `leftHalf n` and `rightHalf n` partition `Fin n`. -/
theorem leftHalf_union_rightHalf (n : ℕ) : leftHalf n ∪ rightHalf n = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_leftHalf, mem_rightHalf, Finset.mem_univ, iff_true]
  omega

/-- Canonical embedding `i ↦ i` of `Fin (n / 2)` onto `leftHalf n`. -/
def leftEmb (n : ℕ) : Fin (n / 2) ↪ Fin n where
  toFun i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self n 2)⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)

/-- Definitional expansion of `leftEmb`. -/
theorem leftEmb_def (n : ℕ) :
    leftEmb n =
      { toFun := fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self n 2)⟩
        inj' := fun _ _ h ↦ Fin.ext (Fin.mk.inj h) } := by rfl

@[simp]
theorem val_leftEmb {n : ℕ} (i : Fin (n / 2)) : (leftEmb n i).val = i.val := by rfl

/-- Canonical shift embedding `i ↦ n / 2 + i` of `Fin (n / 2)` into `rightHalf n`. -/
def rightEmb (n : ℕ) : Fin (n / 2) ↪ Fin n where
  toFun i := ⟨n / 2 + i.val, by have := i.isLt; omega⟩
  inj' _ _ h := Fin.ext (by have := Fin.mk.inj h; omega)

/-- Definitional expansion of `rightEmb`. -/
theorem rightEmb_def (n : ℕ) :
    rightEmb n =
      { toFun := fun i ↦ ⟨n / 2 + i.val, by have := i.isLt; omega⟩
        inj' := fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega) } := by rfl

@[simp]
theorem val_rightEmb {n : ℕ} (i : Fin (n / 2)) : (rightEmb n i).val = n / 2 + i.val := by rfl

/-- Every vertex in the image of `leftEmb n` lies in `leftHalf n`. -/
theorem leftEmb_mem_leftHalf {n : ℕ} (i : Fin (n / 2)) : leftEmb n i ∈ leftHalf n :=
  mem_leftHalf.mpr i.isLt

/-- Every vertex in the image of `rightEmb n` lies in `rightHalf n`. -/
theorem rightEmb_mem_rightHalf {n : ℕ} (i : Fin (n / 2)) : rightEmb n i ∈ rightHalf n :=
  mem_rightHalf.mpr (Nat.le_add_right _ _)

/-- `leftEmb n` strictly preserves and reflects the standard order. -/
theorem leftEmb_lt_iff {n : ℕ} {i j : Fin (n / 2)} :
    leftEmb n i < leftEmb n j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, val_leftEmb, val_leftEmb]

/-- `rightEmb n` strictly preserves and reflects the standard order. -/
theorem rightEmb_lt_iff {n : ℕ} {i j : Fin (n / 2)} :
    rightEmb n i < rightEmb n j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, val_rightEmb, val_rightEmb]
  omega

/-- Every element of `leftHalf n` lies in the range of `leftEmb n`. -/
theorem exists_leftEmb_of_mem_leftHalf {n : ℕ} {x : Fin n} (hx : x ∈ leftHalf n) :
    ∃ i : Fin (n / 2), leftEmb n i = x :=
  ⟨⟨x.val, mem_leftHalf.mp hx⟩, Fin.ext rfl⟩

/-- When `n` is even, every element of `rightHalf n` lies in the range of `rightEmb n`. -/
theorem exists_rightEmb_of_mem_rightHalf {n : ℕ} (heven : 2 ∣ n) {x : Fin n}
    (hx : x ∈ rightHalf n) : ∃ i : Fin (n / 2), rightEmb n i = x := by
  obtain ⟨m, rfl⟩ := heven
  have hx' : 2 * m / 2 ≤ x.val := mem_rightHalf.mp hx
  exact ⟨⟨x.val - 2 * m / 2, by omega⟩, Fin.ext (by simp; omega)⟩

/-- Pulling back a subset `S ⊆ leftHalf n` along `leftEmb n` and mapping forward recovers `S`. -/
theorem map_leftEmb_filter_eq {n : ℕ} (S : Finset (Fin n)) (hS : S ⊆ leftHalf n) :
    (Finset.univ.filter fun i : Fin (n / 2) ↦ leftEmb n i ∈ S).map (leftEmb n) = S := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_leftEmb_of_mem_leftHalf (hS hx)
  exact ⟨i, hx, rfl⟩

/-- When `2 ∣ n`, pulling back a subset `S ⊆ rightHalf n` along `rightEmb n` and mapping forward
recovers `S`. -/
theorem map_rightEmb_filter_eq {n : ℕ} (heven : 2 ∣ n) (S : Finset (Fin n))
    (hS : S ⊆ rightHalf n) :
    (Finset.univ.filter fun i : Fin (n / 2) ↦ rightEmb n i ∈ S).map (rightEmb n) = S := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_rightEmb_of_mem_rightHalf heven (hS hx)
  exact ⟨i, hx, rfl⟩

@[simp]
theorem card_leftHalf (n : ℕ) : #(leftHalf n) = n / 2 := by
  have hmap := map_leftEmb_filter_eq (leftHalf n) Subset.rfl
  have huniv : (Finset.univ.filter fun i : Fin (n / 2) ↦ leftEmb n i ∈ leftHalf n) =
      Finset.univ := by
    ext i
    simp
  rw [huniv] at hmap
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For even `n`, `rightHalf n` has cardinality `n / 2`. -/
theorem card_rightHalf_of_even {n : ℕ} (heven : 2 ∣ n) : #(rightHalf n) = n / 2 := by
  have hunion : #(leftHalf n ∪ rightHalf n) = n := by
    rw [leftHalf_union_rightHalf]
    simp
  rw [Finset.card_union_of_disjoint (disjoint_leftHalf_rightHalf n), card_leftHalf] at hunion
  omega

/-- Number of edges `e_G(X, Y)` of `G` with first endpoint in `X` and second endpoint in `Y`. -/
noncomputable def crossEdgeCount {n : ℕ} (G : SimpleGraph (Fin n))
    (X Y : Finset (Fin n)) : ℕ := by
  classical exact #((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2)

/-- Filter characterization of `crossEdgeCount` for any decidable adjacency relation. -/
theorem crossEdgeCount_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X Y : Finset (Fin n)) :
    crossEdgeCount G X Y = #((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2) := by
  rw [crossEdgeCount]
  congr 1
  ext p
  simp

private lemma card_edgeFinset_eq_ncard_edgeSet {n : ℕ} (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] : #G.edgeFinset = G.edgeSet.ncard := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_edgeSet_eq_card_ordered {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard = by
      classical
      exact #(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ G.Adj p.1 p.2) := by
  classical
  rw [← card_edgeFinset_eq_ncard_edgeSet G]
  symm
  refine Finset.card_bij (fun (p : Fin n × Fin n) _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact G.mem_edgeFinset.mpr hp.2.2
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_filter] at hp₁ hp₂
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have hlt₁ := hp₁.2.1
      have hlt₂ := hp₂.2.1
      rw [h1, h2] at hlt₁
      exact lt_asymm hlt₁ hlt₂
  · intro e he
    rw [G.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [G.mem_edgeSet] at he
      rcases lt_or_gt_of_ne (G.ne_of_adj he) with huv | hvu
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, he⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, G.adj_symm he⟩,
          Sym2.eq_swap⟩

/-- If every edge of `B` crosses between `leftHalf n` and `rightHalf n`, then `B.edgeSet.ncard`
equals `crossEdgeCount B (leftHalf n) (rightHalf n)`. -/
theorem ncard_edgeSet_eq_crossEdgeCount_halves {n : ℕ} (B : SimpleGraph (Fin n))
    (hbip : ∀ ⦃u v : Fin n⦄, B.Adj u v →
      (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n)) :
    B.edgeSet.ncard = crossEdgeCount B (leftHalf n) (rightHalf n) := by
  classical
  rw [ncard_edgeSet_eq_card_ordered B, crossEdgeCount_eq_card_filter]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
    mem_leftHalf, mem_rightHalf]
  constructor
  · rintro ⟨hxy, hadj⟩
    rcases hbip hadj with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
    · exact ⟨⟨mem_leftHalf.mp hxL, mem_rightHalf.mp hyR⟩, hadj⟩
    · exfalso
      have hxR' := mem_rightHalf.mp hxR
      have hyL' := mem_leftHalf.mp hyL
      have hxy' : x.val < y.val := hxy
      omega
  · rintro ⟨⟨hxL, hyR⟩, hadj⟩
    exact ⟨Fin.lt_def.mpr (lt_of_lt_of_le hxL hyR), hadj⟩

/-! ### Quasirandom bipartite building blocks `B_ε(n, d)` -/

/-- A bipartite graph `B` between `leftHalf n` and `rightHalf n` with exact edge count
`e(B) = n² / 2^(d+1)` and discrepancy at most `ε n² / (k 2^(d+2))` on all half-subsets. -/
def IsARSBipartite (k : ℕ) (ε : ℝ) (n d : ℕ) (B : SimpleGraph (Fin n)) : Prop :=
  1 ≤ d ∧ 2 ^ d ∣ n ∧ 1 ≤ n ∧
    (∀ ⦃u v : Fin n⦄, B.Adj u v →
      (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n)) ∧
    (B.edgeSet.ncard : ℝ) = (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 1) ∧
    ∀ X ⊆ leftHalf n, ∀ Y ⊆ rightHalf n,
      |(crossEdgeCount B X Y : ℝ) - (#X : ℝ) * (#Y : ℝ) / (2 : ℝ) ^ (d - 1)| ≤
        ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 2))

/-- Definitional expansion of `IsARSBipartite`. -/
theorem isARSBipartite_def (k : ℕ) (ε : ℝ) (n d : ℕ) (B : SimpleGraph (Fin n)) :
    IsARSBipartite k ε n d B =
      (1 ≤ d ∧ 2 ^ d ∣ n ∧ 1 ≤ n ∧
        (∀ ⦃u v : Fin n⦄, B.Adj u v →
          (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n)) ∧
        (B.edgeSet.ncard : ℝ) = (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 1) ∧
        ∀ X ⊆ leftHalf n, ∀ Y ⊆ rightHalf n,
          |(crossEdgeCount B X Y : ℝ) - (#X : ℝ) * (#Y : ℝ) / (2 : ℝ) ^ (d - 1)| ≤
            ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 2))) := by
  rfl

@[simp]
theorem isARSBipartite_iff {k : ℕ} {ε : ℝ} {n d : ℕ} {B : SimpleGraph (Fin n)} :
    IsARSBipartite k ε n d B ↔
      1 ≤ d ∧ 2 ^ d ∣ n ∧ 1 ≤ n ∧
        (∀ ⦃u v : Fin n⦄, B.Adj u v →
          (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n)) ∧
        (B.edgeSet.ncard : ℝ) = (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 1) ∧
        ∀ X ⊆ leftHalf n, ∀ Y ⊆ rightHalf n,
          |(crossEdgeCount B X Y : ℝ) - (#X : ℝ) * (#Y : ℝ) / (2 : ℝ) ^ (d - 1)| ≤
            ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 2)) := by
  rfl

/-- Every edge of an `IsARSBipartite` graph crosses between `leftHalf n` and `rightHalf n`. -/
theorem IsARSBipartite.bipartite {k n d : ℕ} {ε : ℝ} {B : SimpleGraph (Fin n)}
    (hB : IsARSBipartite k ε n d B) ⦃u v : Fin n⦄ (huv : B.Adj u v) :
    (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n) :=
  hB.2.2.2.1 huv

/-- Exact edge count `(B.edgeSet.ncard : ℝ) = n² / 2^(d+1)` of an `IsARSBipartite` graph. -/
theorem IsARSBipartite.ncard_edgeSet {k n d : ℕ} {ε : ℝ} {B : SimpleGraph (Fin n)}
    (hB : IsARSBipartite k ε n d B) :
    (B.edgeSet.ncard : ℝ) = (n : ℝ) ^ 2 / (2 : ℝ) ^ (d + 1) :=
  hB.2.2.2.2.1

/-- Uniform half-rectangle discrepancy bound for an `IsARSBipartite` graph. -/
theorem IsARSBipartite.crossEdgeCount_sub_le {k n d : ℕ} {ε : ℝ} {B : SimpleGraph (Fin n)}
    (hB : IsARSBipartite k ε n d B) {X Y : Finset (Fin n)} (hX : X ⊆ leftHalf n)
    (hY : Y ⊆ rightHalf n) :
    |(crossEdgeCount B X Y : ℝ) - (#X : ℝ) * (#Y : ℝ) / (2 : ℝ) ^ (d - 1)| ≤
      ε * (n : ℝ) ^ 2 / ((k : ℝ) * (2 : ℝ) ^ (d + 2)) :=
  hB.2.2.2.2.2 X hX Y hY

private def completeHalfBipartite (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n)
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inr h1.symm) (fun h1 ↦ Or.inl h1.symm)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨huL, huR⟩ | ⟨huR, huL⟩ <;>
      exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n) huL huR⟩

@[simp]
private lemma completeHalfBipartite_adj {n : ℕ} {u v : Fin n} :
    (completeHalfBipartite n).Adj u v ↔
      (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n) :=
  Iff.rfl

/-- At depth `d = 1`, for every `k ≥ 1`, `ε > 0`, and even `n ≥ 2`, there exists a graph
satisfying `IsARSBipartite k ε n 1` (namely the complete half-bipartite graph). -/
theorem exists_isARSBipartite_one {k n : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (hn : 2 ≤ n)
    (heven : 2 ∣ n) :
    ∃ B : SimpleGraph (Fin n), IsARSBipartite k ε n 1 B := by
  refine ⟨completeHalfBipartite n, le_rfl, by simpa using heven, by omega, fun _ _ h ↦ h, ?_, ?_⟩
  · rw [ncard_edgeSet_eq_crossEdgeCount_halves _ (fun _ _ h ↦ h)]
    classical
    rw [crossEdgeCount_eq_card_filter]
    have hfilt : ((leftHalf n ×ˢ rightHalf n).filter
        fun p ↦ (completeHalfBipartite n).Adj p.1 p.2) = leftHalf n ×ˢ rightHalf n := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, completeHalfBipartite_adj,
        and_iff_left_iff_imp]
      exact Or.inl
    rw [hfilt, Finset.card_product, card_leftHalf, card_rightHalf_of_even heven]
    obtain ⟨q, rfl⟩ := heven
    have hdiv : 2 * q / 2 = q := by omega
    rw [hdiv]
    push_cast
    ring
  · intro X hX Y hY
    classical
    rw [crossEdgeCount_eq_card_filter]
    have hfilt :
        ((X ×ˢ Y).filter fun p ↦ (completeHalfBipartite n).Adj p.1 p.2) = X ×ˢ Y := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, completeHalfBipartite_adj,
        and_iff_left_iff_imp]
      rintro ⟨hu, hv⟩
      exact Or.inl ⟨hX hu, hY hv⟩
    rw [hfilt, Finset.card_product]
    simp only [Nat.sub_self, pow_zero, div_one, Nat.cast_mul, sub_self, abs_zero]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_pos (mul_pos hε (sq_pos_of_pos hn_pos)) (by positivity)).le

/-- Any graph `B` satisfying `IsARSBipartite k ε n 1 B` coincides with the complete bipartite
graph between `leftHalf n` and `rightHalf n`. -/
theorem IsARSBipartite.adj_one_iff {k n : ℕ} {ε : ℝ} {B : SimpleGraph (Fin n)}
    (hB : IsARSBipartite k ε n 1 B) (u v : Fin n) :
    B.Adj u v ↔ (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n) := by
  obtain ⟨_, hdvd, _, hbip, hedge, _⟩ := hB
  have heven : 2 ∣ n := by simpa using hdvd
  have hfull : ∀ x ∈ leftHalf n, ∀ y ∈ rightHalf n, B.Adj x y := by
    classical
    have hncard := ncard_edgeSet_eq_crossEdgeCount_halves B hbip
    rw [hncard, crossEdgeCount_eq_card_filter] at hedge
    obtain ⟨q, hnq⟩ := heven
    have hcard_prod : #(leftHalf n ×ˢ rightHalf n) = q * q := by
      rw [Finset.card_product, card_leftHalf, card_rightHalf_of_even ⟨q, hnq⟩, hnq]
      have hdiv : 2 * q / 2 = q := by omega
      rw [hdiv]
    have hcard_filt : #((leftHalf n ×ˢ rightHalf n).filter fun p ↦ B.Adj p.1 p.2) = q * q := by
      have hreal : (#((leftHalf n ×ˢ rightHalf n).filter fun p ↦ B.Adj p.1 p.2) : ℝ) =
          ((q * q : ℕ) : ℝ) := by
        rw [hedge, hnq]
        push_cast
        ring
      exact Nat.cast_injective hreal
    have heq_set : ((leftHalf n ×ˢ rightHalf n).filter fun p ↦ B.Adj p.1 p.2) =
        leftHalf n ×ˢ rightHalf n :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    intro x hx y hy
    have hmem : (x, y) ∈ (leftHalf n ×ˢ rightHalf n).filter fun p ↦ B.Adj p.1 p.2 := by
      rw [heq_set]
      exact Finset.mem_product.mpr ⟨hx, hy⟩
    exact (Finset.mem_filter.mp hmem).2
  constructor
  · exact fun h ↦ hbip h
  · rintro (⟨huL, hvR⟩ | ⟨huR, hvL⟩)
    · exact hfull u huL v hvR
    · exact B.adj_symm (hfull v hvL u huR)

/-! ### Probabilistic Hoeffding existence of `B_ε(n, d)` -/

private lemma exists_hoeffding_bipartite_rel (d m : ℕ) :
    ∃ E₀ : Finset (Fin m × Fin m), ∀ X Y : Finset (Fin m),
      |(#(E₀ ∩ (X ×ˢ Y)) : ℝ) - (#X : ℝ) * (#Y : ℝ) / (2 : ℝ) ^ (d - 1)| ≤
        Real.sqrt (2 * (m : ℝ) ^ 2 * Real.log (2 * (4 : ℝ) ^ m + 1)) := by
  classical
  let L : ℕ := 2 ^ (d - 1)
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (by positivity)
  have hcard_L : 0 < Fintype.card (Fin L) := by simpa using hL_pos
  let R : ℕ := Fintype.card (Finset (Fin m) × Finset (Fin m))
  let eRect : Finset (Fin m) × Finset (Fin m) ≃ Fin R := Fintype.equivFin _
  let h : Fin R → Fin (m * m) → Fin L → ℝ := fun r e i ↦
    let XY := eRect.symm r
    let p := finProdFinEquiv.symm e
    if p.1 ∈ XY.1 ∧ p.2 ∈ XY.2 then
      (if i.val = 0 then (1 : ℝ) else 0) - 1 / (L : ℝ)
    else 0
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hL_real_ne : (L : ℝ) ≠ 0 := hL_real_pos.ne'
  have hzero : ∀ r e, ∑ i : Fin L, h r e i = 0 := by
    intro r e
    simp only [h]
    split_ifs with hp
    · rw [Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin L, if i.val = 0 then (1 : ℝ) else 0) = 1 := by
        have hsing : (Finset.univ.filter fun i : Fin L ↦ i.val = 0) = {⟨0, hL_pos⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h0 ↦ Fin.ext h0, fun h0 ↦ congrArg Fin.val h0⟩
        rw [← Finset.sum_filter, hsing, Finset.sum_singleton]
      rw [h1]
      simp [hL_real_ne]
    · simp
  have hbound : ∀ r e i, |h r e i| ≤ 1 := by
    intro r e i
    simp only [h]
    have hinv_le : 1 / (L : ℝ) ≤ 1 := by
      rw [div_le_one hL_real_pos]
      exact_mod_cast hL_pos
    have hinv_nn : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
    split_ifs
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
    · simp
  obtain ⟨ω, hω⟩ := NormedSpace.JohnsonSzankowski.hoeffding_exists hcard_L (m * m) R h
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) hzero hbound
  let E₀ : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p ↦ (ω (finProdFinEquiv p)).val = 0
  refine ⟨E₀, fun X Y ↦ ?_⟩
  have hspec := hω (eRect (X, Y))
  have hsum_eq :
      ∑ e : Fin (m * m), h (eRect (X, Y)) e (ω e) =
        (#(E₀ ∩ (X ×ˢ Y)) : ℝ) - (#X : ℝ) * (#Y : ℝ) / (2 : ℝ) ^ (d - 1) := by
    rw [← finProdFinEquiv.sum_comp (fun e ↦ h (eRect (X, Y)) e (ω e))]
    have hpt : ∀ p : Fin m × Fin m,
        h (eRect (X, Y)) (finProdFinEquiv p) (ω (finProdFinEquiv p)) =
          if p ∈ X ×ˢ Y then ((if p ∈ E₀ then (1 : ℝ) else 0) - 1 / (L : ℝ)) else 0 := by
      intro p
      simp only [h, Equiv.symm_apply_apply, Finset.mem_product, E₀, Finset.mem_filter,
        Finset.mem_univ, true_and]
    simp_rw [hpt]
    rw [← Finset.sum_filter]
    have hprod_filt : (Finset.univ.filter fun p : Fin m × Fin m ↦ p ∈ X ×ˢ Y) = X ×ˢ Y := by
      ext p
      simp
    rw [hprod_filt, Finset.sum_sub_distrib]
    have hcard_inter :
        (∑ p ∈ X ×ˢ Y, if p ∈ E₀ then (1 : ℝ) else 0) = (#(E₀ ∩ (X ×ˢ Y)) : ℝ) := by
      rw [← Finset.sum_filter, Finset.inter_comm]
      have hf : ((X ×ˢ Y).filter fun p ↦ p ∈ E₀) = (X ×ˢ Y) ∩ E₀ := by
        ext p
        simp
      rw [hf]
      simp
    have hcard_rect :
        (∑ _p ∈ X ×ˢ Y, (1 : ℝ) / (L : ℝ)) = (#X : ℝ) * (#Y : ℝ) / (2 : ℝ) ^ (d - 1) := by
      simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, L, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hcard_inter, hcard_rect]
  have hR_eq : (R : ℝ) = (4 : ℝ) ^ m := by
    simp only [R, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  have hC_sum : (∑ _e : Fin (m * m), (1 : ℝ) ^ 2) = (m : ℝ) ^ 2 := by
    simp [sq]
  rw [hsum_eq, hC_sum, hR_eq] at hspec
  exact hspec

private lemma exists_adjusted_bipartite_rel (m M : ℕ) (hM : M ≤ m * m)
    (E₀ : Finset (Fin m × Fin m)) {L δ : ℝ}
    (hdisc : ∀ X Y : Finset (Fin m),
      |(#(E₀ ∩ (X ×ˢ Y)) : ℝ) - (#X : ℝ) * (#Y : ℝ) / L| ≤ δ)
    (hM_eq : (m : ℝ) * (m : ℝ) / L = (M : ℝ)) :
    ∃ E : Finset (Fin m × Fin m), #E = M ∧ ∀ X Y : Finset (Fin m),
      |(#(E ∩ (X ×ˢ Y)) : ℝ) - (#X : ℝ) * (#Y : ℝ) / L| ≤ 2 * δ := by
  classical
  have htot : |(#E₀ : ℝ) - (M : ℝ)| ≤ δ := by
    have hu := hdisc Finset.univ Finset.univ
    have huniv_prod : (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) =
        Finset.univ := by
      ext p
      simp
    rw [huniv_prod, Finset.inter_univ] at hu
    simp only [Finset.card_univ, Fintype.card_fin] at hu
    rwa [hM_eq] at hu
  by_cases hle : M ≤ #E₀
  · obtain ⟨E, hsub, hcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨E, hcard, fun X Y ↦ ?_⟩
    set S := X ×ˢ Y
    have hsub_S : E ∩ S ⊆ E₀ ∩ S := Finset.inter_subset_inter_right hsub
    have hsdiff_sub : (E₀ ∩ S) \ (E ∩ S) ⊆ E₀ \ E := by
      intro p hp
      rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter] at hp
      exact Finset.mem_sdiff.mpr ⟨hp.1.1, fun hE ↦ hp.2 ⟨hE, hp.1.2⟩⟩
    have hcard_le : #(E ∩ S) ≤ #(E₀ ∩ S) := Finset.card_le_card hsub_S
    have hdiff_le : #(E₀ ∩ S) - #(E ∩ S) ≤ #E₀ - M := by
      calc
        #(E₀ ∩ S) - #(E ∩ S) = #((E₀ ∩ S) \ (E ∩ S)) :=
          (Finset.card_sdiff_of_subset hsub_S).symm
        _ ≤ #(E₀ \ E) := Finset.card_le_card hsdiff_sub
        _ = #E₀ - M := by rw [Finset.card_sdiff_of_subset hsub, hcard]
    have hshift : |(#(E ∩ S) : ℝ) - (#(E₀ ∩ S) : ℝ)| ≤ δ := by
      have h1 : (#(E₀ ∩ S) : ℝ) - (#(E ∩ S) : ℝ) ≤ (#E₀ : ℝ) - (M : ℝ) := by
        have hcast : ((#(E₀ ∩ S) - #(E ∩ S) : ℕ) : ℝ) ≤ ((#E₀ - M : ℕ) : ℝ) :=
          Nat.cast_le.mpr hdiff_le
        rwa [Nat.cast_sub hcard_le, Nat.cast_sub hle] at hcast
      have h2 : (0 : ℝ) ≤ (#(E₀ ∩ S) : ℝ) - (#(E ∩ S) : ℝ) :=
        sub_nonneg.mpr (Nat.cast_le.mpr hcard_le)
      have h3 : (#E₀ : ℝ) - (M : ℝ) ≤ δ := (le_abs_self _).trans htot
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hbase := hdisc X Y
    rw [abs_le] at hshift hbase ⊢
    exact ⟨by linarith, by linarith⟩
  · have hlt : #E₀ ≤ M := le_of_lt (lt_of_not_ge hle)
    have hcompl : M - #E₀ ≤ #(Finset.univ \ E₀) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ E₀), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
      exact Nat.sub_le_sub_right hM #E₀
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hcompl
    have hdisj : Disjoint E₀ A := by
      rw [Finset.disjoint_left]
      intro p hpE hpA
      exact (Finset.mem_sdiff.mp (hA_sub hpA)).2 hpE
    let E := E₀ ∪ A
    have hE_card : #E = M := by
      rw [Finset.card_union_of_disjoint hdisj, hA_card, Nat.add_sub_of_le hlt]
    refine ⟨E, hE_card, fun X Y ↦ ?_⟩
    set S := X ×ˢ Y
    have hES : E ∩ S = (E₀ ∩ S) ∪ (A ∩ S) := Finset.union_inter_distrib_right E₀ A S
    have hdisj_S : Disjoint (E₀ ∩ S) (A ∩ S) :=
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hcard_ES : #(E ∩ S) = #(E₀ ∩ S) + #(A ∩ S) := by
      rw [hES, Finset.card_union_of_disjoint hdisj_S]
    have hAS_le : #(A ∩ S) ≤ M - #E₀ := by
      calc
        #(A ∩ S) ≤ #A := Finset.card_le_card Finset.inter_subset_left
        _ = M - #E₀ := hA_card
    have hshift : |(#(E ∩ S) : ℝ) - (#(E₀ ∩ S) : ℝ)| ≤ δ := by
      have hdiff_eq : (#(E ∩ S) : ℝ) - (#(E₀ ∩ S) : ℝ) = (#(A ∩ S) : ℝ) := by
        rw [hcard_ES, Nat.cast_add]
        ring
      have h1 : (#(A ∩ S) : ℝ) ≤ (M : ℝ) - (#E₀ : ℝ) := by
        have hcast : (#(A ∩ S) : ℝ) ≤ ((M - #E₀ : ℕ) : ℝ) := Nat.cast_le.mpr hAS_le
        rwa [Nat.cast_sub hlt] at hcast
      have h2 : (0 : ℝ) ≤ (#(A ∩ S) : ℝ) := Nat.cast_nonneg _
      have h3 : (M : ℝ) - (#E₀ : ℝ) ≤ δ := by
        have habs := (neg_le_abs _).trans htot
        linarith
      rw [hdiff_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hbase := hdisc X Y
    rw [abs_le] at hshift hbase ⊢
    exact ⟨by linarith, by linarith⟩

private lemma sqrt_hoeffding_le_half_disc {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q ≥ q₀,
      Real.sqrt (2 * ((2 ^ (d - 1) * q : ℕ) : ℝ) ^ 2 *
          Real.log (2 * (4 : ℝ) ^ (2 ^ (d - 1) * q) + 1)) ≤
        ε * ((2 ^ d * q : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) * (2 : ℝ) ^ (d + 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  let c : ℝ := ε / ((k : ℝ) * (2 : ℝ) ^ (d + 1))
  have hc_pos : 0 < c := by positivity
  have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  let q₀ : ℕ := max 1 (Nat.ceil (12 / c ^ 2))
  refine ⟨q₀, le_max_left 1 _, fun q hq ↦ ?_⟩
  set m : ℕ := 2 ^ (d - 1) * q
  have hq1 : 1 ≤ q := le_trans (le_max_left 1 _) hq
  have hpow_ge : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
  have hm_ge_q : q ≤ m := by
    simpa [m] using Nat.mul_le_mul_right q hpow_ge
  have hm1 : 1 ≤ m := le_trans hq1 hm_ge_q
  have hm_ge_bound : 12 / c ^ 2 ≤ (m : ℝ) := by
    calc
      12 / c ^ 2 ≤ (Nat.ceil (12 / c ^ 2) : ℝ) := Nat.le_ceil _
      _ ≤ (q₀ : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
      _ ≤ (q : ℝ) := Nat.cast_le.mpr hq
      _ ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge_q
  have hlog_le : Real.log (2 * (4 : ℝ) ^ m + 1) ≤ 6 * (m : ℝ) := by
    have h4_ge_one : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have harg_pos : (0 : ℝ) < 2 * (4 : ℝ) ^ m + 1 := by positivity
    have harg_le_pow : 2 * (4 : ℝ) ^ m + 1 ≤ (4 : ℝ) ^ (m + 1) := by
      rw [pow_succ]
      linarith
    have h4_le_exp : (4 : ℝ) ≤ Real.exp 3 := by
      linarith [Real.add_one_le_exp (3 : ℝ)]
    have hpow_le_exp : (4 : ℝ) ^ (m + 1) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * 3) := by
      calc
        (4 : ℝ) ^ (m + 1) ≤ (Real.exp 3) ^ (m + 1) :=
          pow_le_pow_left₀ (by positivity) h4_le_exp (m + 1)
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * 3) := (Real.exp_nat_mul 3 (m + 1)).symm
    have hlog1 : Real.log (2 * (4 : ℝ) ^ m + 1) ≤ ((m + 1 : ℕ) : ℝ) * 3 := by
      calc
        Real.log (2 * (4 : ℝ) ^ m + 1)
          ≤ Real.log (Real.exp (((m + 1 : ℕ) : ℝ) * 3)) :=
            Real.log_le_log harg_pos (harg_le_pow.trans hpow_le_exp)
        _ = ((m + 1 : ℕ) : ℝ) * 3 := Real.log_exp _
    have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    push_cast at hlog1
    linarith
  have hn_eq : 2 ^ d * q = 2 * m := by
    have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    change 2 ^ d * q = 2 * (2 ^ (d - 1) * q)
    conv_lhs => rw [hd_eq, pow_succ']
    ring
  have hrhs_eq :
      ε * ((2 ^ d * q : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) * (2 : ℝ) ^ (d + 2)) =
        c * (m : ℝ) ^ 2 := by
    rw [hn_eq]
    simp only [c, Nat.cast_mul, Nat.cast_ofNat]
    have hpow2 : (2 : ℝ) ^ (d + 2) = 2 * (2 : ℝ) ^ (d + 1) := by ring
    rw [hpow2]
    field_simp [hk_pos.ne']
  rw [hrhs_eq]
  have hrhs_nn : 0 ≤ c * (m : ℝ) ^ 2 := by positivity
  have hrad_le :
      2 * (m : ℝ) ^ 2 * Real.log (2 * (4 : ℝ) ^ m + 1) ≤ (c * (m : ℝ) ^ 2) ^ 2 := by
    have h12 : 12 ≤ c ^ 2 * (m : ℝ) := by
      have hm_mul := (div_le_iff₀ hc_sq_pos).mp hm_ge_bound
      linarith
    calc
      2 * (m : ℝ) ^ 2 * Real.log (2 * (4 : ℝ) ^ m + 1)
        ≤ 2 * (m : ℝ) ^ 2 * (6 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 12 * ((m : ℝ) ^ 2 * (m : ℝ)) := by ring
      _ ≤ (c ^ 2 * (m : ℝ)) * ((m : ℝ) ^ 2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = (c * (m : ℝ) ^ 2) ^ 2 := by ring
  calc
    Real.sqrt (2 * (m : ℝ) ^ 2 * Real.log (2 * (4 : ℝ) ^ m + 1))
      ≤ Real.sqrt ((c * (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hrad_le
    _ = c * (m : ℝ) ^ 2 := Real.sqrt_sq hrhs_nn

private def bipartiteOfRel {n : ℕ} (E : Finset (Fin (n / 2) × Fin (n / 2))) :
    SimpleGraph (Fin n) where
  Adj u v :=
    (∃ i j : Fin (n / 2), u = leftEmb n i ∧ v = rightEmb n j ∧ (i, j) ∈ E) ∨
    (∃ i j : Fin (n / 2), u = rightEmb n j ∧ v = leftEmb n i ∧ (i, j) ∈ E)
  symm := ⟨fun _ _ h ↦ h.elim
    (fun ⟨i, j, hu, hv, he⟩ ↦ Or.inr ⟨i, j, hv, hu, he⟩)
    (fun ⟨i, j, hu, hv, he⟩ ↦ Or.inl ⟨i, j, hv, hu, he⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨i, j, rfl, heq, _⟩ | ⟨i, j, rfl, heq, _⟩
    · exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
        (leftEmb_mem_leftHalf i) (heq ▸ rightEmb_mem_rightHalf j)
    · exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
        (heq.symm ▸ leftEmb_mem_leftHalf i) (rightEmb_mem_rightHalf j)⟩

@[simp]
private lemma bipartiteOfRel_adj {n : ℕ} {E : Finset (Fin (n / 2) × Fin (n / 2))}
    {u v : Fin n} :
    (bipartiteOfRel E).Adj u v ↔
      (∃ i j : Fin (n / 2), u = leftEmb n i ∧ v = rightEmb n j ∧ (i, j) ∈ E) ∨
      (∃ i j : Fin (n / 2), u = rightEmb n j ∧ v = leftEmb n i ∧ (i, j) ∈ E) :=
  Iff.rfl

private lemma crossEdgeCount_bipartiteOfRel {n : ℕ} (heven : 2 ∣ n)
    (E : Finset (Fin (n / 2) × Fin (n / 2)))
    {X Y : Finset (Fin n)} (hX : X ⊆ leftHalf n) (hY : Y ⊆ rightHalf n) :
    let X' := Finset.univ.filter fun i : Fin (n / 2) ↦ leftEmb n i ∈ X
    let Y' := Finset.univ.filter fun j : Fin (n / 2) ↦ rightEmb n j ∈ Y
    crossEdgeCount (bipartiteOfRel E) X Y = #(E ∩ (X' ×ˢ Y')) ∧ #X' = #X ∧ #Y' = #Y := by
  classical
  intro X' Y'
  have hX_map : X'.map (leftEmb n) = X := map_leftEmb_filter_eq X hX
  have hY_map : Y'.map (rightEmb n) = Y := map_rightEmb_filter_eq heven Y hY
  have hcardX : #X' = #X := by rw [← hX_map, Finset.card_map]
  have hcardY : #Y' = #Y := by rw [← hY_map, Finset.card_map]
  refine ⟨?_, hcardX, hcardY⟩
  rw [crossEdgeCount_eq_card_filter]
  let embPair : (Fin (n / 2) × Fin (n / 2)) ↪ (Fin n × Fin n) :=
    Function.Embedding.prodMap (leftEmb n) (rightEmb n)
  have hmap_eq : (E ∩ (X' ×ˢ Y')).map embPair =
      (X ×ˢ Y).filter fun p ↦ (bipartiteOfRel E).Adj p.1 p.2 := by
    ext ⟨u, v⟩
    simp only [Finset.mem_map, Finset.mem_inter, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, X', Y', embPair, Function.Embedding.coe_prodMap,
      bipartiteOfRel_adj]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hijE, hiX, hjY⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨hiX, hjY⟩, Or.inl ⟨i, j, rfl, rfl, hijE⟩⟩
    · rintro ⟨⟨huX, hvY⟩, hadj⟩
      rcases hadj with ⟨i, j, rfl, rfl, hijE⟩ | ⟨i, j, hu_bad, _, _⟩
      · exact ⟨(i, j), ⟨hijE, huX, hvY⟩, rfl⟩
      · exfalso
        exact Finset.disjoint_left.mp (disjoint_leftHalf_rightHalf n)
          (hX huX) (hu_bad ▸ rightEmb_mem_rightHalf j)
  rw [← hmap_eq, Finset.card_map]

/-- For every `k ≥ 1`, `d ≥ 1`, and `ε > 0`, there exists `q₀ ≥ 1` such that for all `q ≥ q₀`, a
quasirandom bipartite graph `B_ε(2^d q, d)` exists. -/
theorem exists_isARSBipartite {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, 1 ≤ q₀ ∧ ∀ q ≥ q₀, ∃ B : SimpleGraph (Fin (2 ^ d * q)),
      IsARSBipartite k ε (2 ^ d * q) d B := by
  obtain ⟨q₀, hq₀, hsqrt⟩ := sqrt_hoeffding_le_half_disc hk hd hε
  refine ⟨q₀, hq₀, fun q hq ↦ ?_⟩
  set L : ℕ := 2 ^ (d - 1)
  set n : ℕ := 2 ^ d * q
  have hq1 : 1 ≤ q := le_trans hq₀ hq
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ (by decide)
  have h2L : 2 ^ d = 2 * L := by
    have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [hd_eq, pow_succ']
  have hn_two_L : n = 2 * (L * q) := by
    change 2 ^ d * q = 2 * (L * q)
    rw [h2L, mul_assoc]
  have heven : 2 ∣ n := ⟨L * q, hn_two_L⟩
  have hm_eq : n / 2 = L * q := by omega
  set m : ℕ := n / 2
  have hn1 : 1 ≤ n := by
    have : 1 ≤ L * q := Nat.mul_le_mul hL1 hq1
    omega
  set M : ℕ := L * q ^ 2
  have hm_sq : m * m = L * M := by
    rw [hm_eq]
    dsimp [M]
    ring
  have hM_le : M ≤ m * m := by
    rw [hm_sq]
    exact Nat.le_mul_of_pos_left M hL1
  have hL_real_ne : (L : ℝ) ≠ 0 := by positivity
  have hM_eq : (m : ℝ) * (m : ℝ) / (L : ℝ) = (M : ℝ) := by
    have hcast : (m : ℝ) * (m : ℝ) = (L : ℝ) * (M : ℝ) := by exact_mod_cast hm_sq
    rw [hcast, mul_div_cancel_left₀ _ hL_real_ne]
  set δ : ℝ := ε * (n : ℝ) ^ 2 / (2 * (k : ℝ) * (2 : ℝ) ^ (d + 2))
  obtain ⟨E₀, hE₀⟩ := exists_hoeffding_bipartite_rel d m
  have hdisc₀ : ∀ X Y : Finset (Fin m),
      |(#(E₀ ∩ (X ×ˢ Y)) : ℝ) - (#X : ℝ) * (#Y : ℝ) / (L : ℝ)| ≤ δ := by
    intro X Y
    have hL_cast : (L : ℝ) = (2 : ℝ) ^ (d - 1) := by simp [L]
    rw [hL_cast]
    have hsq_q := hsqrt q hq
    rw [← hm_eq] at hsq_q
    exact (hE₀ X Y).trans hsq_q
  obtain ⟨E, hE_card, hE_disc⟩ :=
    exists_adjusted_bipartite_rel m M hM_le E₀ hdisc₀ hM_eq
  let B : SimpleGraph (Fin n) := bipartiteOfRel E
  have hbip : ∀ ⦃u v : Fin n⦄, B.Adj u v →
      (u ∈ leftHalf n ∧ v ∈ rightHalf n) ∨ (u ∈ rightHalf n ∧ v ∈ leftHalf n) := by
    intro u v hadj
    rw [bipartiteOfRel_adj] at hadj
    rcases hadj with ⟨i, j, rfl, rfl, _⟩ | ⟨i, j, rfl, rfl, _⟩
    · exact Or.inl ⟨leftEmb_mem_leftHalf i, rightEmb_mem_rightHalf j⟩
    · exact Or.inr ⟨rightEmb_mem_rightHalf j, leftEmb_mem_leftHalf i⟩
  refine ⟨B, hd, ⟨q, rfl⟩, hn1, hbip, ?_, ?_⟩
  · rw [ncard_edgeSet_eq_crossEdgeCount_halves B hbip]
    obtain ⟨hc, _, _⟩ :=
      crossEdgeCount_bipartiteOfRel heven E (Subset.refl (leftHalf n)) (Subset.refl (rightHalf n))
    have hunivL :
        (Finset.univ.filter fun i : Fin m ↦ leftEmb n i ∈ leftHalf n) = Finset.univ := by
      ext i
      simp
    have hunivR :
        (Finset.univ.filter fun j : Fin m ↦ rightEmb n j ∈ rightHalf n) = Finset.univ := by
      ext j
      simp
    have huniv_prod : (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) =
        Finset.univ := by
      ext p
      simp
    rw [hc, hunivL, hunivR, huniv_prod, Finset.inter_univ, hE_card]
    have hn_real : (n : ℝ) = 2 * ((L : ℝ) * (q : ℝ)) := by exact_mod_cast hn_two_L
    have hM_real : (M : ℝ) = (L : ℝ) * (q : ℝ) ^ 2 := by simp [M]
    have hpow_real : (2 : ℝ) ^ (d + 1) = 4 * (L : ℝ) := by
      have h2L_real : (2 : ℝ) ^ d = 2 * (L : ℝ) := by exact_mod_cast h2L
      rw [pow_succ, h2L_real]
      ring
    rw [hM_real, hn_real, hpow_real]
    field_simp [hL_real_ne]
    ring
  · intro X hX Y hY
    obtain ⟨hc, hcX, hcY⟩ := crossEdgeCount_bipartiteOfRel heven E hX hY
    rw [hc, ← hcX, ← hcY]
    have hL_cast : (L : ℝ) = (2 : ℝ) ^ (d - 1) := by simp [L]
    rw [← hL_cast]
    refine (hE_disc _ _).trans_eq ?_
    dsimp [δ]
    ring

end Papers.arxiv_2501_06853
