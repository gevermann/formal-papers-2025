module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, Armin Straub, "Partitions
   with Durfee triangles of fixed size", arXiv:2507.19047v1, https://arxiv.org/abs/2507.19047v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19047.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Durfee-Triangle Decomposition and Combinatorial Interpretations

Bijective Durfee-triangle decomposition of integer partitions, the convolution identity for
$\mathcal{F}_k(q)$, combinatorial interpretations of $a_d(n)$, $a_3(5) = 9$, and the bivariate
series identity $\mathbf{F}(q, z) = \mathbf{A}(q, q z) \mathbf{A}(q, z)$. All proofs use standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `durfeeTriangleDecompEquiv`, `durfeeTriangleCount_eq_sum`, `durfeeTriangleSeries_eq_sum`
- `stepCount_eq_card_partition_durfeeTriangle`, `stepCount_eq_card_partition_shifted`,
  `stepCount_eq_card_partition_smallest_part`, `stepCount_three_five`
- `bivariateDurfeeSeries_eq_mul`

## Source correspondence

Compiled source `partitions-rook-decomposition.tex`
(`arXiv:2507.19047`): Section 2 (`\label{lem:F:gf}`), Section 3 (lines 394–398, Example 3.1,
Remark 3.2), and Section 6 (line 1259).
-/

public section

namespace Papers.arxiv_2507_19047

open Finset

/-! ### Bijective Durfee-triangle decomposition -/

private def decompCells (k d : ℕ) (u : Fin d → ℕ) (v : Fin (k - d) → ℕ) : Finset (ℕ × ℕ) :=
  ((range k ×ˢ range k).filter fun p ↦ p.1 + p.2 < k) ∪
    (((univ : Finset (Fin d)).biUnion fun r ↦
        (range (u r + 1)).image fun t ↦ (r.1, (k - r.1) + t)) ∪
      ((univ : Finset (Fin (k - d))).biUnion fun c ↦
        (range (v c)).image fun s ↦ ((k - c.1) + s, c.1)))

private theorem mem_decompCells_iff {k d : ℕ} (u : Fin d → ℕ) (v : Fin (k - d) → ℕ)
    (p : ℕ × ℕ) :
    p ∈ decompCells k d u v ↔
      p.1 + p.2 < k ∨
        (∃ hr : p.1 < d, k - p.1 ≤ p.2 ∧ p.2 < k - p.1 + (u ⟨p.1, hr⟩ + 1)) ∨
        (∃ hc : p.2 < k - d, k - p.2 ≤ p.1 ∧ p.1 < k - p.2 + v ⟨p.2, hc⟩) := by
  simp only [decompCells, mem_union, mem_filter, mem_product, mem_range, mem_biUnion, mem_univ,
    true_and, mem_image]
  constructor
  · rintro (⟨⟨_, _⟩, hsum⟩ | ⟨⟨⟨r, hr⟩, t, ht, rfl⟩ | ⟨⟨c, hc⟩, s, hs, rfl⟩⟩)
    · exact Or.inl hsum
    · exact Or.inr (Or.inl ⟨hr, by dsimp only; omega, by dsimp only; omega⟩)
    · exact Or.inr (Or.inr ⟨hc, by dsimp only; omega, by dsimp only; omega⟩)
  · rintro (hsum | ⟨hr, hlo, hhi⟩ | ⟨hc, hlo, hhi⟩)
    · exact Or.inl ⟨⟨by omega, by omega⟩, hsum⟩
    · exact Or.inr (Or.inl ⟨⟨p.1, hr⟩, p.2 - (k - p.1), by omega,
        Prod.ext rfl (by dsimp only; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨p.2, hc⟩, p.1 - (k - p.2), by omega,
        Prod.ext (by dsimp only; omega) rfl⟩)

private def ofDurfeeTriangleDecomp {k d : ℕ} (hd : d ≤ k) {u : Fin d → ℕ}
    {v : Fin (k - d) → ℕ} (hu : IsStepTuple u) (hv : IsStepTuple v) : YoungDiagram where
  cells := decompCells k d u v
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem
    obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hle
    rw [Finset.mem_coe, mem_decompCells_iff] at hmem ⊢
    dsimp only at hmem ⊢
    by_cases hsum : i₁ + j₁ < k
    · exact Or.inl hsum
    · rcases hmem with h2 | ⟨hr₂, _, hhi₂⟩ | ⟨hc₂, _, hhi₂⟩
      · omega
      · refine Or.inr (Or.inl ⟨lt_of_le_of_lt hi hr₂, by omega, ?_⟩)
        have hstep := hu.le_add_sub hi hr₂; omega
      · refine Or.inr (Or.inr ⟨lt_of_le_of_lt hj hc₂, by omega, ?_⟩)
        have hstep := hv.le_add_sub hj hc₂; omega

private theorem mem_ofDurfeeTriangleDecomp_iff {k d : ℕ} (hd : d ≤ k) {u : Fin d → ℕ}
    {v : Fin (k - d) → ℕ} (hu : IsStepTuple u) (hv : IsStepTuple v) (p : ℕ × ℕ) :
    p ∈ ofDurfeeTriangleDecomp hd hu hv ↔
      p.1 + p.2 < k ∨
        (∃ hr : p.1 < d, k - p.1 ≤ p.2 ∧ p.2 < k - p.1 + (u ⟨p.1, hr⟩ + 1)) ∨
        (∃ hc : p.2 < k - d, k - p.2 ≤ p.1 ∧ p.1 < k - p.2 + v ⟨p.2, hc⟩) :=
  mem_decompCells_iff u v p

private theorem card_triCells (k : ℕ) :
    ((range k ×ˢ range k).filter fun p ↦ p.1 + p.2 < k).card = triangularNumber k := by
  have hfib : ((range k ×ˢ range k).filter fun p ↦ p.1 + p.2 < k).card =
      ∑ j ∈ range k, (((range k ×ˢ range k).filter fun p ↦ p.1 + p.2 < k).filter
        fun p ↦ p.1 = j).card :=
    card_eq_sum_card_fiberwise fun p hp ↦ (mem_filter.mp hp |> fun h ↦
      (mem_product.mp h.1).1)
  rw [triangularNumber_eq_sum_sub, hfib]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := mem_range.mp hj
  have heq : (((range k ×ˢ range k).filter fun p ↦ p.1 + p.2 < k).filter fun p ↦ p.1 = j) =
      {j} ×ˢ range (k - j) := by
    ext p; simp only [mem_filter, mem_product, mem_range, mem_singleton]
    exact ⟨fun ⟨⟨_, h⟩, rfl⟩ ↦ ⟨rfl, by omega⟩, fun ⟨rfl, h⟩ ↦ ⟨⟨⟨hjlt, by omega⟩, by omega⟩, rfl⟩⟩
  rw [heq, card_product, card_singleton, one_mul, card_range]

private theorem card_ofDurfeeTriangleDecomp {k d : ℕ} (hd : d ≤ k) {u : Fin d → ℕ}
    {v : Fin (k - d) → ℕ} (hu : IsStepTuple u) (hv : IsStepTuple v) :
    (ofDurfeeTriangleDecomp hd hu hv).card =
      triangularNumber k + d + (∑ r : Fin d, u r) + (∑ c : Fin (k - d), v c) := by
  change (decompCells k d u v).card = _; rw [decompCells]
  have hdisj23 :
      Disjoint ((univ : Finset (Fin d)).biUnion fun r ↦
          (range (u r + 1)).image fun t ↦ (r.1, (k - r.1) + t))
        ((univ : Finset (Fin (k - d))).biUnion fun c ↦
          (range (v c)).image fun s ↦ ((k - c.1) + s, c.1)) := by
    rw [disjoint_left]; intro p hp2 hp3
    simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_range] at hp2 hp3
    obtain ⟨r, t, _, rfl⟩ := hp2; obtain ⟨c, s, _, heq⟩ := hp3
    have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2; omega
  have hdisj1 :
      Disjoint ((range k ×ˢ range k).filter fun p ↦ p.1 + p.2 < k)
        (((univ : Finset (Fin d)).biUnion fun r ↦
            (range (u r + 1)).image fun t ↦ (r.1, (k - r.1) + t)) ∪
          ((univ : Finset (Fin (k - d))).biUnion fun c ↦
            (range (v c)).image fun s ↦ ((k - c.1) + s, c.1))) := by
    rw [disjoint_left]; intro p hp1 hp23
    simp only [mem_filter, mem_product, mem_range, mem_union, mem_biUnion, mem_univ,
      true_and, mem_image] at hp1 hp23
    rcases hp23 with ⟨r, t, _, rfl⟩ | ⟨c, s, _, rfl⟩ <;> dsimp only at hp1 <;> omega
  rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj23, card_triCells]
  have hrow : ((univ : Finset (Fin d)).biUnion fun r ↦
      (range (u r + 1)).image fun t ↦ (r.1, (k - r.1) + t)).card = d + ∑ r : Fin d, u r := by
    rw [card_biUnion]
    · have hc (r : Fin d) : ((range (u r + 1)).image fun t ↦ (r.1, (k - r.1) + t)).card =
          u r + 1 := by
        rw [card_image_of_injective _ (fun a b h ↦ by have := (Prod.mk.inj h).2; omega),
          card_range]
      simp_rw [hc, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        add_comm]
    · intro r₁ _ r₂ _ hne; rw [Function.onFun, disjoint_left]; intro p hp1 hp2
      simp only [mem_image, mem_range] at hp1 hp2
      obtain ⟨t₁, _, rfl⟩ := hp1; obtain ⟨t₂, _, heq⟩ := hp2
      exact hne (Fin.ext (Prod.mk.inj heq).1.symm)
  have hcol : ((univ : Finset (Fin (k - d))).biUnion fun c ↦
      (range (v c)).image fun s ↦ ((k - c.1) + s, c.1)).card = ∑ c : Fin (k - d), v c := by
    rw [card_biUnion]
    · have hc (c : Fin (k - d)) : ((range (v c)).image fun s ↦ ((k - c.1) + s, c.1)).card =
          v c := by
        rw [card_image_of_injective _ (fun a b h ↦ by have := (Prod.mk.inj h).1; omega),
          card_range]
      simp_rw [hc]
    · intro c₁ _ c₂ _ hne; rw [Function.onFun, disjoint_left]; intro p hp1 hp2
      simp only [mem_image, mem_range] at hp1 hp2
      obtain ⟨s₁, _, rfl⟩ := hp1; obtain ⟨s₂, _, heq⟩ := hp2
      exact hne (Fin.ext (Prod.mk.inj heq).2.symm)
  rw [hrow, hcol]; omega

private theorem durfeeTriangleYD_ofDurfeeTriangleDecomp {k d : ℕ} (hd : d ≤ k)
    {u : Fin d → ℕ} {v : Fin (k - d) → ℕ} (hu : IsStepTuple u) (hv : IsStepTuple v) :
    durfeeTriangleYD (ofDurfeeTriangleDecomp hd hu hv) = k := by
  apply le_antisymm
  · rw [← not_lt, Nat.lt_iff_add_one_le, le_durfeeTriangleYD_iff_cells]
    intro hall
    by_cases hdk : d < k
    · have hmem := hall d (k - d) (by omega)
      rw [mem_ofDurfeeTriangleDecomp_iff hd] at hmem
      rcases hmem with h | ⟨hr, _⟩ | ⟨hc, _⟩ <;> dsimp only at * <;> omega
    · have hdk' : d = k := by omega
      have hmem := hall k 0 (by omega)
      rw [mem_ofDurfeeTriangleDecomp_iff hd] at hmem
      rcases hmem with h | ⟨hr, _⟩ | ⟨hc, _⟩ <;> dsimp only at * <;> omega
  · rw [le_durfeeTriangleYD_iff_cells]
    exact fun i j hij ↦ (mem_ofDurfeeTriangleDecomp_iff hd hu hv (i, j)).mpr (Or.inl hij)

private theorem rowLen_ofDurfeeTriangleDecomp_lt {k d : ℕ} (hd : d ≤ k) {u : Fin d → ℕ}
    {v : Fin (k - d) → ℕ} (hu : IsStepTuple u) (hv : IsStepTuple v) (r : Fin d) :
    (ofDurfeeTriangleDecomp hd hu hv).rowLen r.1 = k + 1 - r.1 + u r := by
  rcases r with ⟨r, hr⟩
  have hmem : (r, k - r + u ⟨r, hr⟩) ∈ ofDurfeeTriangleDecomp hd hu hv :=
    (mem_ofDurfeeTriangleDecomp_iff hd hu hv _).mpr
      (Or.inr (Or.inl ⟨hr, by dsimp only; omega, by dsimp only; omega⟩))
  have hnmem : (r, k + 1 - r + u ⟨r, hr⟩) ∉ ofDurfeeTriangleDecomp hd hu hv := by
    rw [mem_ofDurfeeTriangleDecomp_iff hd]; push Not
    exact ⟨by dsimp only; omega, fun _ ↦ by dsimp only; omega, fun _ _ ↦ by dsimp only; omega⟩
  rw [YoungDiagram.mem_iff_lt_rowLen] at hmem hnmem; dsimp only; omega

private theorem rowLen_ofDurfeeTriangleDecomp_at {k d : ℕ} (hd : d ≤ k) {u : Fin d → ℕ}
    {v : Fin (k - d) → ℕ} (hu : IsStepTuple u) (hv : IsStepTuple v) :
    (ofDurfeeTriangleDecomp hd hu hv).rowLen d < k + 1 - d := by
  have hnmem : (d, k - d) ∉ ofDurfeeTriangleDecomp hd hu hv := by
    rw [mem_ofDurfeeTriangleDecomp_iff hd]; push Not
    exact ⟨by dsimp only; omega, fun hr ↦ by dsimp only at hr; omega,
      fun hc ↦ by dsimp only at hc; omega⟩
  rw [YoungDiagram.mem_iff_lt_rowLen] at hnmem; omega

private theorem colLen_ofDurfeeTriangleDecomp_lt {k d : ℕ} (hd : d ≤ k) {u : Fin d → ℕ}
    {v : Fin (k - d) → ℕ} (hu : IsStepTuple u) (hv : IsStepTuple v) (c : Fin (k - d)) :
    (ofDurfeeTriangleDecomp hd hu hv).colLen c.1 = k - c.1 + v c := by
  rcases c with ⟨c, hc⟩
  have hmem : (k - c + v ⟨c, hc⟩ - 1, c) ∈ ofDurfeeTriangleDecomp hd hu hv := by
    rw [mem_ofDurfeeTriangleDecomp_iff hd]
    by_cases hv0 : v ⟨c, hc⟩ = 0
    · exact Or.inl (by dsimp only; omega)
    · exact Or.inr (Or.inr ⟨hc, by dsimp only; omega, by dsimp only; omega⟩)
  have hnmem : (k - c + v ⟨c, hc⟩, c) ∉ ofDurfeeTriangleDecomp hd hu hv := by
    rw [mem_ofDurfeeTriangleDecomp_iff hd]; push Not
    exact ⟨by dsimp only; omega, fun _ _ ↦ by dsimp only; omega, fun _ ↦ by dsimp only; omega⟩
  rw [YoungDiagram.mem_iff_lt_colLen] at hmem hnmem; dsimp only; omega

private def excessRowCount (μ : YoungDiagram) (k : ℕ) : ℕ :=
  ((range (k + 1)).filter fun d ↦ ∀ r < d, k + 1 - r ≤ μ.rowLen r).max' ⟨0, by simp⟩

private theorem excessRowCount_le (μ : YoungDiagram) (k : ℕ) : excessRowCount μ k ≤ k := by
  have hmem : excessRowCount μ k ∈
      (range (k + 1)).filter fun d ↦ ∀ r < d, k + 1 - r ≤ μ.rowLen r := max'_mem _ _
  rw [mem_filter, mem_range] at hmem; omega

private theorem rowLen_ge_of_lt_excessRowCount {μ : YoungDiagram} {k r : ℕ}
    (hr : r < excessRowCount μ k) : k + 1 - r ≤ μ.rowLen r := by
  have hmem : excessRowCount μ k ∈
      (range (k + 1)).filter fun d ↦ ∀ r < d, k + 1 - r ≤ μ.rowLen r := max'_mem _ _
  exact (mem_filter.mp hmem).2 r hr

private theorem not_rowLen_ge_excessRowCount {μ : YoungDiagram} {k : ℕ}
    (hdk : excessRowCount μ k < k) :
    ¬ (k + 1 - excessRowCount μ k ≤ μ.rowLen (excessRowCount μ k)) := by
  intro hge
  set d := excessRowCount μ k
  have hmem : d + 1 ∈ (range (k + 1)).filter fun m ↦ ∀ r < m, k + 1 - r ≤ μ.rowLen r := by
    rw [mem_filter, mem_range]
    refine ⟨by omega, fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrd
    · exact hge
    · exact rowLen_ge_of_lt_excessRowCount hrd
  have hle : d + 1 ≤ d := le_max' _ (d + 1) hmem; omega

private theorem excessRowCount_ofDurfeeTriangleDecomp {k d : ℕ} (hd : d ≤ k) {u : Fin d → ℕ}
    {v : Fin (k - d) → ℕ} (hu : IsStepTuple u) (hv : IsStepTuple v) :
    excessRowCount (ofDurfeeTriangleDecomp hd hu hv) k = d := by
  apply le_antisymm
  · rw [← not_lt]; intro hgt
    have h1 := rowLen_ge_of_lt_excessRowCount hgt
    have h2 := rowLen_ofDurfeeTriangleDecomp_at hd hu hv; omega
  · refine le_max' _ d ?_; rw [mem_filter, mem_range]
    refine ⟨by omega, fun r hr ↦ ?_⟩
    rw [rowLen_ofDurfeeTriangleDecomp_lt hd hu hv ⟨r, hr⟩]; dsimp only; omega

private theorem isStepTuple_excessRow {μ : YoungDiagram} {k : ℕ} :
    IsStepTuple (fun r : Fin (excessRowCount μ k) ↦ μ.rowLen r.1 - (k + 1 - r.1)) := by
  rw [isStepTuple_def]; intro i
  have h1 := rowLen_ge_of_lt_excessRowCount (by omega : i.1 < excessRowCount μ k)
  have h2 := rowLen_ge_of_lt_excessRowCount (by omega : i.1 + 1 < excessRowCount μ k)
  have hanti := YoungDiagram.rowLen_anti μ i.1 (i.1 + 1) (by omega); dsimp only; omega

private theorem isStepTuple_excessCol {μ : YoungDiagram} {k : ℕ} (hp : durfeeTriangleYD μ = k) :
    IsStepTuple (fun c : Fin (k - excessRowCount μ k) ↦ μ.colLen c.1 - (k - c.1)) := by
  rw [isStepTuple_def]; intro i
  have hcol : ∀ c < k, k - c ≤ μ.colLen c := fun c hc ↦ by
    have htr : durfeeTriangleYD μ.transpose = k := by simpa using hp
    simpa using (le_durfeeTriangleYD_iff.mp htr.ge) c hc
  have h1 := hcol i.1 (by omega); have h2 := hcol (i.1 + 1) (by omega)
  have hanti := YoungDiagram.colLen_anti μ i.1 (i.1 + 1) (by omega); dsimp only; omega

private theorem ofDurfeeTriangleDecomp_excess {k : ℕ} {μ : YoungDiagram}
    (hp : durfeeTriangleYD μ = k)
    (hu : IsStepTuple (fun r : Fin (excessRowCount μ k) ↦ μ.rowLen r.1 - (k + 1 - r.1)))
    (hv : IsStepTuple (fun c : Fin (k - excessRowCount μ k) ↦ μ.colLen c.1 - (k - c.1))) :
    ofDurfeeTriangleDecomp (excessRowCount_le μ k) hu hv = μ := by
  set d := excessRowCount μ k
  have hd : d ≤ k := excessRowCount_le μ k
  ext ⟨i, j⟩
  change (i, j) ∈ ofDurfeeTriangleDecomp hd hu hv ↔ (i, j) ∈ μ
  rw [mem_ofDurfeeTriangleDecomp_iff hd]; dsimp only
  constructor
  · rintro (hsum | ⟨hr, _, hhi⟩ | ⟨hc, _, hhi⟩)
    · exact (le_durfeeTriangleYD_iff_cells.mp hp.ge) i j hsum
    · rw [YoungDiagram.mem_iff_lt_rowLen]
      have hrow := rowLen_ge_of_lt_excessRowCount hr; omega
    · rw [YoungDiagram.mem_iff_lt_colLen]
      have htr : durfeeTriangleYD μ.transpose = k := by simpa using hp
      have hcol : k - j ≤ μ.colLen j := by
        simpa using (le_durfeeTriangleYD_iff.mp htr.ge) j (by omega)
      omega
  · intro hmem
    by_cases hsum : i + j < k
    · exact Or.inl hsum
    · by_cases hid : i < d
      · refine Or.inr (Or.inl ⟨hid, by omega, ?_⟩)
        rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
        have hrow := rowLen_ge_of_lt_excessRowCount hid; omega
      · by_cases hjkd : j < k - d
        · refine Or.inr (Or.inr ⟨hjkd, by omega, ?_⟩)
          rw [YoungDiagram.mem_iff_lt_colLen] at hmem
          have htr : durfeeTriangleYD μ.transpose = k := by simpa using hp
          have hcol : k - j ≤ μ.colLen j := by
            simpa using (le_durfeeTriangleYD_iff.mp htr.ge) j (by omega)
          omega
        · exfalso; by_cases hdk : d < k
          · have hd_nmem := not_rowLen_ge_excessRowCount hdk
            change ¬ (k + 1 - d ≤ μ.rowLen d) at hd_nmem
            have hdnmem : (d, k - d) ∉ μ := by rw [YoungDiagram.mem_iff_lt_rowLen]; omega
            exact hdnmem (μ.up_left_mem (by omega) (by omega) hmem)
          · have hknmem : (k, 0) ∉ μ := by
              intro hk0
              have hall : ∀ r < k + 1, k + 1 - r ≤ μ.rowLen r := fun r hr ↦ by
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrk
                · rw [YoungDiagram.mem_iff_lt_rowLen] at hk0; omega
                · exact rowLen_ge_of_lt_excessRowCount (by omega : r < excessRowCount μ k)
              exact (durfeeTriangleYD_eq_iff.mp hp).2 hall
            exact hknmem (μ.up_left_mem (by omega) (by omega) hmem)

private abbrev DecompSigma (k n : ℕ) :=
  Σ d : Fin (k + 1),
    {uv : {u : Fin d.1 → ℕ // IsStepTuple u} × {v : Fin (k - d.1) → ℕ // IsStepTuple v} //
      triangularNumber k + d.1 + (∑ r : Fin d.1, uv.1.1 r) +
        (∑ c : Fin (k - d.1), uv.2.1 c) = n}

private noncomputable def durfeeDecompToFun {k n : ℕ}
    (p : {p : n.Partition // durfeeTriangle p = k}) : DecompSigma k n :=
  let μ := YoungDiagram.ofPartition p.1
  let d := excessRowCount μ k
  have hd : d ≤ k := excessRowCount_le μ k
  have hp : durfeeTriangleYD μ = k := (durfeeTriangle_def p.1).symm.trans p.2
  let u : Fin d → ℕ := fun r ↦ μ.rowLen r.1 - (k + 1 - r.1)
  have hu : IsStepTuple u := isStepTuple_excessRow
  let v : Fin (k - d) → ℕ := fun c ↦ μ.colLen c.1 - (k - c.1)
  have hv : IsStepTuple v := isStepTuple_excessCol hp
  have hμeq : ofDurfeeTriangleDecomp hd hu hv = μ := ofDurfeeTriangleDecomp_excess hp hu hv
  have hcard : triangularNumber k + d + (∑ r : Fin d, u r) + (∑ c : Fin (k - d), v c) = n := by
    rw [← card_ofDurfeeTriangleDecomp hd hu hv, hμeq, YoungDiagram.card_ofPartition]
  ⟨⟨d, Nat.lt_succ_of_le hd⟩, ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hcard⟩⟩

private noncomputable def durfeeDecompInvFun {k n : ℕ}
    (x : DecompSigma k n) : {p : n.Partition // durfeeTriangle p = k} :=
  have hd : x.1.1 ≤ k := Nat.lt_succ_iff.mp x.1.2
  let μ := ofDurfeeTriangleDecomp hd x.2.1.1.2 x.2.1.2.2
  have hcard : μ.card = n := by rw [card_ofDurfeeTriangleDecomp hd]; exact x.2.2
  ⟨μ.toPartition hcard, by
    rw [durfeeTriangle_def, YoungDiagram.ofPartition_toPartition]
    exact durfeeTriangleYD_ofDurfeeTriangleDecomp hd x.2.1.1.2 x.2.1.2.2⟩

private theorem durfeeDecomp_left_inv {k n : ℕ}
    (p : {p : n.Partition // durfeeTriangle p = k}) :
    durfeeDecompInvFun (durfeeDecompToFun p) = p := by
  apply Subtype.ext; apply YoungDiagram.ofPartition_injective
  dsimp only [durfeeDecompInvFun, durfeeDecompToFun]
  rw [YoungDiagram.ofPartition_toPartition]
  exact ofDurfeeTriangleDecomp_excess ((durfeeTriangle_def p.1).symm.trans p.2) _ _

private theorem decomp_sigma_ext {k n : ℕ} {d₁ d₂ : Fin (k + 1)}
    {u₁ : {u : Fin d₁.1 → ℕ // IsStepTuple u}}
    {v₁ : {v : Fin (k - d₁.1) → ℕ // IsStepTuple v}}
    {u₂ : {u : Fin d₂.1 → ℕ // IsStepTuple u}}
    {v₂ : {v : Fin (k - d₂.1) → ℕ // IsStepTuple v}}
    {h₁ : triangularNumber k + d₁.1 + (∑ r, u₁.1 r) + (∑ c, v₁.1 c) = n}
    {h₂ : triangularNumber k + d₂.1 + (∑ r, u₂.1 r) + (∑ c, v₂.1 c) = n}
    (hd : d₁.1 = d₂.1)
    (hu : ∀ (i : ℕ) (h₁ : i < d₁.1) (h₂ : i < d₂.1), u₁.1 ⟨i, h₁⟩ = u₂.1 ⟨i, h₂⟩)
    (hv : ∀ (j : ℕ) (h₁ : j < k - d₁.1) (h₂ : j < k - d₂.1), v₁.1 ⟨j, h₁⟩ = v₂.1 ⟨j, h₂⟩) :
    (⟨d₁, ⟨⟨u₁, v₁⟩, h₁⟩⟩ : DecompSigma k n) = ⟨d₂, ⟨⟨u₂, v₂⟩, h₂⟩⟩ := by
  obtain ⟨d₁, hd₁⟩ := d₁; obtain ⟨d₂, hd₂⟩ := d₂
  dsimp only at hd; subst hd
  congr 1; apply Subtype.ext; ext1
  · exact Subtype.ext (funext fun i ↦ hu i.1 i.2 i.2)
  · exact Subtype.ext (funext fun j ↦ hv j.1 j.2 j.2)

private theorem durfeeDecomp_right_inv {k n : ℕ} (x : DecompSigma k n) :
    durfeeDecompToFun (durfeeDecompInvFun x) = x := by
  rcases x with ⟨⟨d, hdlt⟩, ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hsum⟩⟩
  have hd : d ≤ k := Nat.lt_succ_iff.mp hdlt
  let μ := ofDurfeeTriangleDecomp hd hu hv
  have hcard : μ.card = n := by rw [card_ofDurfeeTriangleDecomp hd]; exact hsum
  have hμeq : YoungDiagram.ofPartition (μ.toPartition hcard) = μ :=
    YoungDiagram.ofPartition_toPartition hcard
  have hd_eq :
      (durfeeDecompToFun (durfeeDecompInvFun ⟨⟨d, hdlt⟩, ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hsum⟩⟩)).1.1 =
        d := by
    change excessRowCount (YoungDiagram.ofPartition (μ.toPartition hcard)) k = d
    rw [hμeq]; exact excessRowCount_ofDurfeeTriangleDecomp hd hu hv
  refine decomp_sigma_ext hd_eq ?_ ?_
  · intro i hi₁ hi₂
    have hr := rowLen_ofDurfeeTriangleDecomp_lt hd hu hv ⟨i, hi₂⟩
    change (YoungDiagram.ofPartition (μ.toPartition hcard)).rowLen i - (k + 1 - i) = u ⟨i, hi₂⟩
    rw [hμeq, hr]; dsimp only; omega
  · intro j hj₁ hj₂
    have hc := colLen_ofDurfeeTriangleDecomp_lt hd hu hv ⟨j, hj₂⟩
    change (YoungDiagram.ofPartition (μ.toPartition hcard)).colLen j - (k - j) = v ⟨j, hj₂⟩
    rw [hμeq, hc]; dsimp only; omega

/-- Explicit bijection decomposing partitions of `n` with Durfee triangle of size `k` into a
row-excess count `d : Fin (k + 1)` and a pair of step-bounded tuples of lengths `d` and `k - d`. -/
noncomputable def durfeeTriangleDecompEquiv {k n : ℕ} :
    {p : n.Partition // durfeeTriangle p = k} ≃
      Σ d : Fin (k + 1),
        {uv : {u : Fin d.1 → ℕ // IsStepTuple u} ×
            {v : Fin (k - d.1) → ℕ // IsStepTuple v} //
          triangularNumber k + d.1 + (∑ r : Fin d.1, uv.1.1 r) +
            (∑ c : Fin (k - d.1), uv.2.1 c) = n} where
  toFun := durfeeDecompToFun
  invFun := durfeeDecompInvFun
  left_inv := durfeeDecomp_left_inv
  right_inv := durfeeDecomp_right_inv

/-- Convolution count identity: for all $k, n \in \mathbb{N}$,
$$R_k(n) = \sum_{d=0}^k \sum_{i + j + T_k + d = n} a_d(i) a_{k-d}(j).$$ -/
theorem durfeeTriangleCount_eq_sum (k n : ℕ) :
    durfeeTriangleCount k n =
      ∑ d ∈ range (k + 1),
        ∑ ij ∈ antidiagonal (n - (triangularNumber k + d)),
          if triangularNumber k + d ≤ n then stepCount d ij.1 * stepCount (k - d) ij.2 else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_add, range_one, sum_singleton, triangularNumber_zero, tsub_zero,
      durfeeTriangleCount_zero_left, Nat.zero_le, ↓reduceIte]
    split_ifs with hn
    · subst hn; simp
    · refine (Finset.sum_eq_zero fun ij hij ↦ ?_).symm
      rw [mem_antidiagonal] at hij
      rcases eq_or_ne ij.1 0 with h1 | h1
      · simp [show ij.2 ≠ 0 by omega]
      · simp [h1]
  · let rhs (d : ℕ) : Finset (ℕ × ℕ) :=
      if triangularNumber k + d ≤ n then antidiagonal (n - (triangularNumber k + d)) else ∅
    let fiberEquiv (d : Fin (k + 1)) :
        {uv : {u : Fin d.1 → ℕ // IsStepTuple u} ×
            {v : Fin (k - d.1) → ℕ // IsStepTuple v} //
          triangularNumber k + d.1 + (∑ r : Fin d.1, uv.1.1 r) +
            (∑ c : Fin (k - d.1), uv.2.1 c) = n} ≃
          Σ ij : rhs d.1, ↥(stepTuples d.1 ij.1.1) × ↥(stepTuples (k - d.1) ij.1.2) :=
      { toFun := fun ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hsum⟩ ↦
          let i := ∑ r : Fin d.1, u r; let j := ∑ c : Fin (k - d.1), v c
          have hle : triangularNumber k + d.1 ≤ n := by dsimp only at hsum; omega
          have hij : (i, j) ∈ rhs d.1 := by
            simp only [rhs, hle, ↓reduceIte, mem_antidiagonal]; dsimp only at hsum; omega
          ⟨⟨(i, j), hij⟩, ⟨u, mem_stepTuples.mpr ⟨hu, rfl⟩⟩,
            ⟨v, mem_stepTuples.mpr ⟨hv, rfl⟩⟩⟩
        invFun := fun ⟨⟨⟨a, b⟩, hij⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ ↦
          have hle : triangularNumber k + d.1 ≤ n := by
            by_contra h; simp [rhs, h] at hij
          have hij' : a + b = n - (triangularNumber k + d.1) := by
            simpa [rhs, hle, mem_antidiagonal] using hij
          have hu' := mem_stepTuples.mp hu; have hv' := mem_stepTuples.mp hv
          ⟨⟨⟨u, hu'.1⟩, ⟨v, hv'.1⟩⟩, by dsimp only at hu' hv' ⊢; omega⟩
        left_inv := fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
        right_inv := fun ⟨⟨⟨a, b⟩, hab⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ by
          obtain ⟨_, rfl⟩ := mem_stepTuples.mp hu; obtain ⟨_, rfl⟩ := mem_stepTuples.mp hv; rfl }
    have htotal :
        {p : n.Partition // durfeeTriangle p = k} ≃
          Σ d : Fin (k + 1), Σ ij : rhs d.1,
            ↥(stepTuples d.1 ij.1.1) × ↥(stepTuples (k - d.1) ij.1.2) :=
      (durfeeTriangleDecompEquiv).trans (Equiv.sigmaCongrRight fiberEquiv)
    rw [durfeeTriangleCount_def, ← Fintype.card_subtype, Fintype.card_congr htotal,
      Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_coe, ← stepCount_def]
    change ∑ ij ∈ (Finset.univ : Finset (rhs d.1)), _ = _
    rw [Finset.univ_eq_attach, Finset.sum_attach (rhs d.1) fun ij ↦
      stepCount d.1 ij.1 * stepCount (k - d.1) ij.2]
    by_cases hle : triangularNumber k + d.1 ≤ n <;> simp [rhs, hle]

/-- Generating-series convolution identity:
$$\mathcal{F}_k(q) = q^{T_k} \sum_{d=0}^k q^d A_d(q) A_{k-d}(q).$$ -/
theorem durfeeTriangleSeries_eq_sum (R : Type*) [Semiring R] (k : ℕ) :
    durfeeTriangleSeries R k =
      PowerSeries.X ^ triangularNumber k *
        ∑ d ∈ range (k + 1), PowerSeries.X ^ d * stepSeries R d * stepSeries R (k - d) := by
  ext n
  rw [coeff_durfeeTriangleSeries, durfeeTriangleCount_eq_sum, Nat.cast_sum,
    PowerSeries.coeff_X_pow_mul']
  by_cases hTk : triangularNumber k ≤ n
  · simp only [hTk, ↓reduceIte, map_sum]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
    by_cases hd : d ≤ n - triangularNumber k
    · have hle : triangularNumber k + d ≤ n := by omega
      simp only [hd, ↓reduceIte, PowerSeries.coeff_mul, coeff_stepSeries, Nat.cast_sum,
        Nat.cast_mul, hle, show n - triangularNumber k - d = n - (triangularNumber k + d) by omega]
    · have hnle : ¬ (triangularNumber k + d ≤ n) := by omega
      simp [hd, hnle]
  · have hnle : ∀ d, ¬ (triangularNumber k + d ≤ n) := fun d ↦ by omega
    simp [hTk, hnle]

/-! ### Combinatorial interpretations of $a_d(n)$ -/

private def staircaseExcessYD {d : ℕ} {u : Fin d → ℕ} (hu : IsStepTuple u) : YoungDiagram where
  cells := (univ : Finset (Fin d)).biUnion fun r ↦
    (range (d - r.1 + u r)).image fun c ↦ (r.1, c)
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem
    obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hle
    rw [Finset.mem_coe, mem_biUnion] at hmem ⊢
    obtain ⟨r₂, _, hr₂⟩ := hmem
    simp only [mem_image, mem_range] at hr₂
    obtain ⟨c₂, hc₂, heq⟩ := hr₂; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hstep : u r₂ ≤ u ⟨i₁, lt_of_le_of_lt hi r₂.2⟩ + (r₂.1 - i₁) := by
      simpa using hu.le_add_sub hi r₂.2
    exact ⟨⟨i₁, lt_of_le_of_lt hi r₂.2⟩, mem_univ _,
      mem_image.mpr ⟨j₁, mem_range.mpr (by dsimp only; omega), rfl⟩⟩

private theorem mem_staircaseExcessYD_iff {d : ℕ} {u : Fin d → ℕ} (hu : IsStepTuple u)
    (p : ℕ × ℕ) :
    p ∈ staircaseExcessYD hu ↔ ∃ hr : p.1 < d, p.2 < d - p.1 + u ⟨p.1, hr⟩ := by
  change p ∈ (univ : Finset (Fin d)).biUnion _ ↔ _
  simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_range]
  constructor
  · rintro ⟨r, c, hc, rfl⟩; exact ⟨r.2, hc⟩
  · rintro ⟨hr, hc⟩; exact ⟨⟨p.1, hr⟩, p.2, hc, rfl⟩

private theorem rowLen_staircaseExcessYD_lt {d : ℕ} {u : Fin d → ℕ} (hu : IsStepTuple u)
    (r : Fin d) :
    (staircaseExcessYD hu).rowLen r.1 = d - r.1 + u r := by
  rcases r with ⟨r, hr⟩
  have hmem : (r, d - r + u ⟨r, hr⟩ - 1) ∈ staircaseExcessYD hu :=
    (mem_staircaseExcessYD_iff hu _).mpr ⟨hr, by dsimp only; omega⟩
  have hnmem : (r, d - r + u ⟨r, hr⟩) ∉ staircaseExcessYD hu := by
    rw [mem_staircaseExcessYD_iff]; push Not; intro _; dsimp only; omega
  rw [YoungDiagram.mem_iff_lt_rowLen] at hmem hnmem; dsimp only; omega

private theorem card_staircaseExcessYD {d : ℕ} {u : Fin d → ℕ} (hu : IsStepTuple u) :
    (staircaseExcessYD hu).card = triangularNumber d + ∑ r : Fin d, u r := by
  change ((univ : Finset (Fin d)).biUnion _).card = _
  rw [card_biUnion]
  · have hc (r : Fin d) : ((range (d - r.1 + u r)).image fun c ↦ (r.1, c)).card =
        d - r.1 + u r := by
      rw [card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2), card_range]
    simp_rw [hc, sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range, triangularNumber_eq_sum_sub]
  · intro r₁ _ r₂ _ hne; rw [Function.onFun, disjoint_left]; intro p hp1 hp2
    simp only [mem_image, mem_range] at hp1 hp2
    obtain ⟨c₁, _, rfl⟩ := hp1; obtain ⟨c₂, _, heq⟩ := hp2
    exact hne (Fin.ext (Prod.mk.inj heq).1.symm)

private theorem colLen_zero_staircaseExcessYD {d : ℕ} (hd : 1 ≤ d) {u : Fin d → ℕ}
    (hu : IsStepTuple u) :
    (staircaseExcessYD hu).colLen 0 = d := by
  have hmem : (d - 1, 0) ∈ staircaseExcessYD hu :=
    (mem_staircaseExcessYD_iff hu _).mpr ⟨by omega, by dsimp only; omega⟩
  have hnmem : (d, 0) ∉ staircaseExcessYD hu := by
    rw [mem_staircaseExcessYD_iff]; push Not; intro hlt; omega
  rw [YoungDiagram.mem_iff_lt_colLen] at hmem hnmem; omega

private theorem durfeeTriangleYD_staircaseExcessYD {d : ℕ} {u : Fin d → ℕ}
    (hu : IsStepTuple u) :
    durfeeTriangleYD (staircaseExcessYD hu) = d := by
  apply le_antisymm
  · rw [← not_lt, Nat.lt_iff_add_one_le, le_durfeeTriangleYD_iff]; intro hall
    have hd_bound := hall d (Nat.lt_succ_self d)
    have hnmem : (d, 0) ∉ staircaseExcessYD hu := by
      rw [mem_staircaseExcessYD_iff]; push Not; intro hlt; omega
    rw [YoungDiagram.mem_iff_lt_rowLen] at hnmem; omega
  · rw [le_durfeeTriangleYD_iff]; intro r hr
    rw [rowLen_staircaseExcessYD_lt hu ⟨r, hr⟩]; dsimp only; omega

/-- For $d \ge 1$, $a_d(n)$ equals the number of partitions of $n + T_d$ into exactly $d$ parts
with Durfee triangle of size $d$. -/
theorem stepCount_eq_card_partition_durfeeTriangle {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    stepCount d n =
      #{p : (n + triangularNumber d).Partition | p.parts.card = d ∧ durfeeTriangle p = d} := by
  rw [← Fintype.card_subtype (fun p : (n + triangularNumber d).Partition ↦
    p.parts.card = d ∧ durfeeTriangle p = d)]
  have hbij :
      {p : (n + triangularNumber d).Partition // p.parts.card = d ∧ durfeeTriangle p = d} ≃
        ↥(stepTuples d n) :=
    { toFun := fun p ↦
        let μ := YoungDiagram.ofPartition p.1
        have hp : durfeeTriangleYD μ = d := (durfeeTriangle_def p.1).symm.trans p.2.2
        ⟨fun r ↦ μ.rowLen r.1 - (d - r.1), mem_stepTuples.mpr ⟨(isStepTuple_def _).mpr fun i ↦ by
          have h1 := (le_durfeeTriangleYD_iff.mp hp.ge) i.1 (by omega)
          have h2 := (le_durfeeTriangleYD_iff.mp hp.ge) (i.1 + 1) (by omega)
          have hanti := YoungDiagram.rowLen_anti μ i.1 (i.1 + 1) (by omega)
          dsimp only; omega, by
          have hsum_rows : ∑ r : Fin d, μ.rowLen r.1 = n + triangularNumber d := by
            have hlen : (p.1.parts.sort (· ≥ ·)).length = d := by simpa using p.2.1
            calc ∑ r : Fin d, μ.rowLen r.1
                = ∑ r : Fin d, (p.1.parts.sort (· ≥ ·)).getD r.1 0 :=
                  sum_congr rfl fun r _ ↦ YoungDiagram.rowLen_ofPartition _ _
              _ = (List.ofFn fun r : Fin d ↦ (p.1.parts.sort (· ≥ ·)).getD r.1 0).sum :=
                  List.sum_ofFn.symm
              _ = (p.1.parts.sort (· ≥ ·)).sum := by
                  congr 1; refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
                  simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ hi2]
              _ = n + triangularNumber d := Nat.Partition.sum_sort_parts p.1
          have htri : ∑ r : Fin d, (d - r.1) = triangularNumber d := by
            rw [Fin.sum_univ_eq_sum_range, triangularNumber_eq_sum_sub]
          have hsub : (∑ r : Fin d, (μ.rowLen r.1 - (d - r.1))) + ∑ r : Fin d, (d - r.1) =
              ∑ r : Fin d, μ.rowLen r.1 := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun r _ ↦ ?_
            have hle := (le_durfeeTriangleYD_iff.mp hp.ge) r.1 r.2; omega
          omega⟩⟩
      invFun := fun u ↦
        let hu := (mem_stepTuples.mp u.2).1
        let μ := staircaseExcessYD hu
        have hcard : μ.card = n + triangularNumber d := by
          rw [card_staircaseExcessYD, (mem_stepTuples.mp u.2).2, add_comm]
        ⟨μ.toPartition hcard,
          by rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition]
             exact colLen_zero_staircaseExcessYD hd hu,
          by rw [durfeeTriangle_def, YoungDiagram.ofPartition_toPartition]
             exact durfeeTriangleYD_staircaseExcessYD hu⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; apply YoungDiagram.ofPartition_injective
        dsimp only; rw [YoungDiagram.ofPartition_toPartition]
        set μ := YoungDiagram.ofPartition p.1
        have hcol0 : μ.colLen 0 = d := by rw [YoungDiagram.colLen_zero_ofPartition, p.2.1]
        have hp : durfeeTriangleYD μ = d := (durfeeTriangle_def p.1).symm.trans p.2.2
        ext ⟨i, j⟩; change (i, j) ∈ staircaseExcessYD _ ↔ (i, j) ∈ μ
        rw [mem_staircaseExcessYD_iff]
        constructor
        · rintro ⟨hi, hj⟩; rw [YoungDiagram.mem_iff_lt_rowLen]
          have hle := (le_durfeeTriangleYD_iff.mp hp.ge) i hi
          dsimp only [μ] at hle hj ⊢; omega
        · intro hmem
          have hi : i < d := by
            have h0 := μ.up_left_mem (le_refl i) (Nat.zero_le j) hmem
            rw [YoungDiagram.mem_iff_lt_colLen, hcol0] at h0; exact h0
          rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
          have hle := (le_durfeeTriangleYD_iff.mp hp.ge) i hi
          dsimp only [μ] at hle hmem
          exact ⟨hi, by dsimp only; omega⟩
      right_inv := fun u ↦ by
        apply Subtype.ext; ext r; dsimp only
        rw [YoungDiagram.ofPartition_toPartition, rowLen_staircaseExcessYD_lt]; omega }
  rw [Fintype.card_congr hbij, Fintype.card_coe, ← stepCount_def]

private theorem sort_map_ge (s : Multiset ℕ) {f : ℕ → ℕ} (hf : Monotone f) :
    (s.map f).sort (· ≥ ·) = (s.sort (· ≥ ·)).map f := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ Nat.le_antisymm hba hab)
    (Multiset.pairwise_sort _ _) ((Multiset.pairwise_sort s (· ≥ ·)).map _ fun _ _ h ↦ hf h) ?_
  exact Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, ← Multiset.map_coe, Multiset.sort_eq])

private theorem sort_asc_eq_reverse_desc (s : Multiset ℕ) :
    s.sort (· ≤ ·) = (s.sort (· ≥ ·)).reverse := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ Nat.le_antisymm hab hba)
    (Multiset.pairwise_sort _ _) (List.pairwise_reverse.mpr (Multiset.pairwise_sort s (· ≥ ·))) ?_
  exact Multiset.coe_eq_coe.mp
    ((Multiset.sort_eq s (· ≤ ·)).trans ((Multiset.sort_eq s (· ≥ ·)).symm.trans
      (Multiset.coe_eq_coe.mpr (List.reverse_perm _).symm)))

private theorem filter_map_succ_ne_zero (s : Multiset ℕ) :
    (s.map (· + 1)).filter (· ≠ 0) = s.map (· + 1) :=
  Multiset.filter_eq_self.mpr fun _ hy ↦ by
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy; exact Nat.succ_ne_zero x

private theorem parts_ofSums_map_succ (s : Multiset ℕ) (m : ℕ) (hm : (s.map (· + 1)).sum = m) :
    (Nat.Partition.ofSums m (s.map (· + 1)) hm).parts = s.map (· + 1) := by
  simp [Nat.Partition.ofSums, filter_map_succ_ne_zero]

/-- For $d \ge 1$, $a_d(n)$ equals the number of partitions of $n + T_d + d$ into $d$ parts whose
decreasingly sorted parts $\mu_0 \ge \cdots \ge \mu_{d-1}$ satisfy $\mu_r \ge d + 1 - r$ for every
$r < d$. -/
theorem stepCount_eq_card_partition_shifted {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    stepCount d n =
      #{q : (n + triangularNumber d + d).Partition |
        q.parts.card = d ∧ ∀ r < d, d + 1 - r ≤ (YoungDiagram.ofPartition q).rowLen r} := by
  rw [stepCount_eq_card_partition_durfeeTriangle hd n]
  let S₁ : Finset (n + triangularNumber d).Partition :=
    Finset.univ.filter fun p ↦ p.parts.card = d ∧ durfeeTriangle p = d
  let S₂ : Finset (n + triangularNumber d + d).Partition :=
    Finset.univ.filter fun q ↦ q.parts.card = d ∧
      ∀ r < d, d + 1 - r ≤ (YoungDiagram.ofPartition q).rowLen r
  change S₁.card = S₂.card
  refine Finset.card_bij (fun p (hp : p ∈ S₁) ↦
    Nat.Partition.ofSums (n + triangularNumber d + d) (p.parts.map (· + 1)) (by
      have hpcard : p.parts.card = d := (Finset.mem_filter.mp hp).2.1
      rw [Multiset.sum_map_add, Multiset.map_id', p.parts_sum, Multiset.map_const',
        Multiset.sum_replicate, smul_eq_mul, mul_one, hpcard])) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpcard, hpdurf⟩ := (Finset.mem_filter.mp hp).2
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum_succ : (p.parts.map (· + 1)).sum = n + triangularNumber d + d := by
      rw [Multiset.sum_map_add, Multiset.map_id', p.parts_sum, Multiset.map_const',
        Multiset.sum_replicate, smul_eq_mul, mul_one, hpcard]
    have hparts_eq := parts_ofSums_map_succ p.parts (n + triangularNumber d + d) hsum_succ
    refine ⟨by rw [hparts_eq, Multiset.card_map, hpcard], fun r hr ↦ ?_⟩
    rw [YoungDiagram.rowLen_ofPartition, hparts_eq, sort_map_ge _ (fun _ _ h ↦ Nat.succ_le_succ h)]
    have hlen : r < (p.parts.sort (· ≥ ·)).length := by simpa [hpcard] using hr
    rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map]
    have hrow := (le_durfeeTriangle_iff.mp hpdurf.ge) r hr
    rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hlen] at hrow; omega
  · intro p₁ _ p₂ _ heq
    have hparts := congrArg Nat.Partition.parts heq
    simp only [Nat.Partition.ofSums, filter_map_succ_ne_zero] at hparts
    exact Nat.Partition.ext (Multiset.map_injective Nat.succ_injective hparts)
  · intro q hq
    obtain ⟨hqcard, hqrow⟩ := (Finset.mem_filter.mp hq).2
    have hge2 : ∀ x ∈ q.parts, 2 ≤ x := fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hx)
      have hrd : r < d := by simpa [hqcard] using hr
      have hr_bound := hqrow r hrd
      rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hr] at hr_bound; omega
    let p : (n + triangularNumber d).Partition :=
      Nat.Partition.ofSums (n + triangularNumber d) (q.parts.map (· - 1)) (by
        have hmap : (q.parts.map (· - 1)).map (· + 1) = q.parts := by
          rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id q.parts]
          exact Multiset.map_congr rfl fun x hx ↦ by
            have := hge2 x hx; dsimp only [Function.comp_apply, id_eq]; omega
        have hsum : ((q.parts.map (· - 1)).map (· + 1)).sum =
            (q.parts.map (· - 1)).sum + (q.parts.map (· - 1)).card := by
          rw [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const',
            Multiset.sum_replicate, smul_eq_mul, mul_one]
        rw [hmap, q.parts_sum, Multiset.card_map, hqcard] at hsum; omega)
    have hpfilt : (q.parts.map (· - 1)).filter (· ≠ 0) = q.parts.map (· - 1) :=
      Multiset.filter_eq_self.mpr fun _ hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy; have := hge2 x hx; omega
    have hpparts : p.parts = q.parts.map (· - 1) := by simp [p, Nat.Partition.ofSums, hpfilt]
    refine ⟨p, ?_, ?_⟩
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [hpparts, Multiset.card_map, hqcard], le_antisymm ?_ ?_⟩
      · rw [← not_lt, Nat.lt_iff_add_one_le, le_durfeeTriangle_iff]; intro hall
        have hd_bound := hall d (Nat.lt_succ_self d)
        rw [YoungDiagram.rowLen_ofPartition, hpparts] at hd_bound
        have hlen_eq : ((q.parts.map (· - 1)).sort (· ≥ ·)).length = d := by simp [hqcard]
        rw [List.getD_eq_default _ _ hlen_eq.le] at hd_bound; omega
      · rw [le_durfeeTriangle_iff]; intro r hr
        rw [YoungDiagram.rowLen_ofPartition, hpparts,
          sort_map_ge _ (fun _ _ h ↦ Nat.sub_le_sub_right h 1)]
        have hlen : r < (q.parts.sort (· ≥ ·)).length := by simpa [hqcard] using hr
        rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map]
        have hr_bound := hqrow r hr
        rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hlen] at hr_bound; omega
    · apply Nat.Partition.ext
      rw [parts_ofSums_map_succ, hpparts, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id q.parts]
      exact Multiset.map_congr rfl fun x hx ↦ by
        have := hge2 x hx; dsimp only [Function.comp_apply, id_eq]; omega

/-- For $d \ge 1$, $a_d(n)$ equals the number of partitions of $n + T_d + d$ into $d$ parts such
that for every $r < d$, the $(r + 1)^{\mathrm{th}}$ smallest part (counted with multiplicity)
differs from $r + 1$. -/
theorem stepCount_eq_card_partition_smallest_part {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    stepCount d n =
      #{q : (n + triangularNumber d + d).Partition |
        q.parts.card = d ∧ ∀ r : Fin q.parts.card, (q.parts.sort (· ≤ ·))[r.1] ≠ r.1 + 1} := by
  rw [stepCount_eq_card_partition_shifted hd n]
  congr 1; ext q; simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hqcard, hrow⟩
    refine ⟨hqcard, fun r ↦ ?_⟩
    have hsort := sort_asc_eq_reverse_desc q.parts
    have hlen_desc : (q.parts.sort (· ≥ ·)).length = d := by simp [hqcard]
    have hbound := hrow (d - 1 - r.1) (by omega)
    rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ (by omega)] at hbound
    have hget : (q.parts.sort (· ≤ ·))[r.1] = (q.parts.sort (· ≥ ·))[d - 1 - r.1] := by
      simp only [hsort, List.getElem_reverse, hlen_desc]
    rw [hget]; omega
  · rintro ⟨hqcard, hne⟩
    refine ⟨hqcard, ?_⟩
    have hpair : (q.parts.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have hlen_asc : (q.parts.sort (· ≤ ·)).length = d := by simp [hqcard]
    have hlen_desc : (q.parts.sort (· ≥ ·)).length = d := by simp [hqcard]
    have hge : ∀ i (hi : i < d), i + 2 ≤ (q.parts.sort (· ≤ ·))[i] := fun i ↦ by
      induction i with
      | zero =>
        intro hi
        have hpos : 1 ≤ (q.parts.sort (· ≤ ·))[0] :=
          q.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega)))
        have hne0 := hne ⟨0, by omega⟩; dsimp only at hne0; omega
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hle : (q.parts.sort (· ≤ ·))[i] ≤ (q.parts.sort (· ≤ ·))[i + 1] :=
          (List.pairwise_iff_getElem.mp hpair) i (i + 1) (by omega) (by omega) (by omega)
        have hne1 := hne ⟨i + 1, by omega⟩; dsimp only at hne1; omega
    have hsort := sort_asc_eq_reverse_desc q.parts
    intro r hr
    rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ (by omega)]
    have hget : (q.parts.sort (· ≤ ·))[d - 1 - r] = (q.parts.sort (· ≥ ·))[r] := by
      simp only [hsort, List.getElem_reverse, hlen_desc, show d - 1 - (d - 1 - r) = r by omega]
    rw [← hget]
    have hg := hge (d - 1 - r) (by omega); omega

private def t3 (a b c : ℕ) : Fin 3 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c

/-- Explicit evaluation $a_3(5) = 9$ via the nine step-bounded weak compositions of $5$ into $3$
parts. -/
theorem stepCount_three_five : stepCount 3 5 = 9 := by
  rw [stepCount_def]
  let triples : Finset (ℕ × ℕ × ℕ) :=
    {(5, 0, 0), (4, 1, 0), (4, 0, 1), (3, 2, 0), (3, 1, 1),
      (2, 3, 0), (2, 2, 1), (2, 1, 2), (1, 2, 2)}
  have heq : stepTuples 3 5 = triples.image fun p ↦ t3 p.1 p.2.1 p.2.2 := by
    ext u; simp only [mem_stepTuples, isStepTuple_def, mem_image, Prod.exists]
    constructor
    · rintro ⟨hstep, hsum⟩
      have h01 : u 1 ≤ u 0 + 1 := by simpa using hstep ⟨0, by omega⟩
      have h12 : u 2 ≤ u 1 + 1 := by simpa using hstep ⟨1, by omega⟩
      have hsum' : u 0 + u 1 + u 2 = 5 := by simpa [Fin.sum_univ_three, add_assoc] using hsum
      have ha : u 0 = 5 ∨ u 0 = 4 ∨ u 0 = 3 ∨ u 0 = 2 ∨ u 0 = 1 := by omega
      have hmk (a b c : ℕ) (h0 : u 0 = a) (h1 : u 1 = b) (h2 : u 2 = c) : u = t3 a b c := by
        funext i; fin_cases i <;> simp [t3, h0, h1, h2]
      rcases ha with ha | ha | ha | ha | ha
      · exact ⟨5, 0, 0, by simp [triples], (hmk 5 0 0 ha (by omega) (by omega)).symm⟩
      · rcases (show u 1 = 0 ∨ u 1 = 1 by omega) with hb | hb
        · exact ⟨4, 0, 1, by simp [triples], (hmk 4 0 1 ha hb (by omega)).symm⟩
        · exact ⟨4, 1, 0, by simp [triples], (hmk 4 1 0 ha hb (by omega)).symm⟩
      · rcases (show u 1 = 1 ∨ u 1 = 2 by omega) with hb | hb
        · exact ⟨3, 1, 1, by simp [triples], (hmk 3 1 1 ha hb (by omega)).symm⟩
        · exact ⟨3, 2, 0, by simp [triples], (hmk 3 2 0 ha hb (by omega)).symm⟩
      · rcases (show u 1 = 1 ∨ u 1 = 2 ∨ u 1 = 3 by omega) with hb | hb | hb
        · exact ⟨2, 1, 2, by simp [triples], (hmk 2 1 2 ha hb (by omega)).symm⟩
        · exact ⟨2, 2, 1, by simp [triples], (hmk 2 2 1 ha hb (by omega)).symm⟩
        · exact ⟨2, 3, 0, by simp [triples], (hmk 2 3 0 ha hb (by omega)).symm⟩
      · exact ⟨1, 2, 2, by simp [triples], (hmk 1 2 2 ha (by omega) (by omega)).symm⟩
    · rintro ⟨a, b, c, hmem, rfl⟩
      simp only [triples, mem_insert, mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact ⟨fun i ↦ by fin_cases i <;> simp [t3], by simp [Fin.sum_univ_three, t3]⟩
  have hinj : Function.Injective fun p : ℕ × ℕ × ℕ ↦ t3 p.1 p.2.1 p.2.2 := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp only [t3] at h0 h1 h2; simp [h0, h1, h2]
  rw [heq, card_image_of_injective _ hinj]
  simp only [triples]; repeat rw [card_insert_of_notMem (by simp)]
  simp

/-! ### Bivariate generating series identity -/

/-- Bivariate generating series identity
$\mathbf{F}(q, z) = \mathbf{A}(q, q z) \mathbf{A}(q, z)$. -/
theorem bivariateDurfeeSeries_eq_mul (R : Type*) [Semiring R] :
    bivariateDurfeeSeries R = bivariateStepSeriesShift R * bivariateStepSeries R := by
  ext e; set n := e 0; set k := e 1
  have hF_coeff :
      MvPowerSeries.coeff e (bivariateDurfeeSeries R) =
        ∑ d ∈ range (k + 1),
          ∑ ij ∈ antidiagonal (n - d),
            if d ≤ n then (stepCount d ij.1 : R) * (stepCount (k - d) ij.2 : R) else 0 := by
    rw [coeff_bivariateDurfeeSeries]
    change (normDurfeeTriangleCount k n : R) = _
    rw [normDurfeeTriangleCount_def, durfeeTriangleCount_eq_sum, Nat.cast_sum]
    refine sum_congr rfl fun d _ ↦ ?_
    by_cases hdn : d ≤ n
    · have hTkd : triangularNumber k + d ≤ n + triangularNumber k := by omega
      have hsub : n + triangularNumber k - (triangularNumber k + d) = n - d := by omega
      simp only [hdn, hTkd, hsub, ↓reduceIte, Nat.cast_sum, Nat.cast_mul]
    · have hTkd : ¬ (triangularNumber k + d ≤ n + triangularNumber k) := by omega
      simp [hdn, hTkd]
  rw [hF_coeff, MvPowerSeries.coeff_mul]; symm
  let mk2 (a d : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 d
  have hmk2_0 (a d : ℕ) : mk2 a d 0 = a := by simp [mk2]
  have hmk2_1 (a d : ℕ) : mk2 a d 1 = d := by simp [mk2]
  let supp : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) :=
    (range (k + 1) ×ˢ range (n + 1)).image fun da ↦ (mk2 da.2 da.1, mk2 (n - da.2) (k - da.1))
  have hsub_anti : supp ⊆ antidiagonal e := by
    intro x hx; simp only [supp, mem_image, mem_product, mem_range] at hx
    obtain ⟨⟨d, a⟩, ⟨hdk, han⟩, rfl⟩ := hx
    rw [mem_antidiagonal]; ext i; fin_cases i <;> simp [hmk2_0, hmk2_1, n, k] <;> omega
  rw [← sum_subset hsub_anti (fun x hx hnsupp ↦ by
    rw [mem_antidiagonal] at hx; exfalso; apply hnsupp
    simp only [supp, mem_image, mem_product, mem_range]
    have hx0 : x.1 0 + x.2 0 = n := by simpa [n] using DFunLike.congr_fun hx 0
    have hx1 : x.1 1 + x.2 1 = k := by simpa [k] using DFunLike.congr_fun hx 1
    refine ⟨(x.1 1, x.1 0), ⟨by omega, by omega⟩, Prod.ext ?_ ?_⟩
    · ext i; fin_cases i <;> simp [hmk2_0, hmk2_1]
    · ext i; fin_cases i <;> simp [hmk2_0, hmk2_1] <;> omega)]
  rw [sum_image (fun da₁ _ da₂ _ heq ↦ by
    have h1 := congrArg (fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ x.1 1) heq
    have h2 := congrArg (fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ x.1 0) heq
    simp only [hmk2_0, hmk2_1] at h1 h2; exact Prod.ext h1 h2), sum_product]
  refine sum_congr rfl fun d _ ↦ ?_
  by_cases hdn : d ≤ n
  · simp only [hdn, ↓reduceIte]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (stepCount d i : R) * (stepCount (k - d) j : R))]
    rw [show n + 1 = d + (n - d + 1) by omega, Finset.sum_range_add]
    have hzero : (∑ a ∈ range d,
        MvPowerSeries.coeff (mk2 a d) (bivariateStepSeriesShift R) *
          MvPowerSeries.coeff (mk2 (n - a) (k - d)) (bivariateStepSeries R)) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have hda : ¬ (d ≤ a) := by rw [mem_range] at ha; omega
        simp [coeff_bivariateStepSeriesShift, hmk2_0, hmk2_1, hda]
    rw [hzero, zero_add]
    refine sum_congr rfl fun i _ ↦ ?_
    have hle : d ≤ d + i := Nat.le_add_right d i
    simp only [coeff_bivariateStepSeriesShift, coeff_bivariateStepSeries,
      hmk2_0, hmk2_1, hle, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [show n - (d + i) = n - d - i by omega]
  · simp only [hdn, ↓reduceIte, Finset.sum_const_zero]
    exact Finset.sum_eq_zero fun a ha ↦ by
      have han := mem_range.mp ha; have hda : ¬ (d ≤ a) := by omega
      simp [coeff_bivariateStepSeriesShift, hmk2_0, hmk2_1, hda]

end Papers.arxiv_2507_19047
