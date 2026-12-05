module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lies Beers, Raffaella Mulas, "Coloring
   outside the lines: Spectral bounds for generalized hypergraph colorings", arXiv:2506.17659,
   https://arxiv.org/abs/2506.17659, DOI: https://doi.org/10.1016/j.laa.2026.02.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.OrientedColoring
public import PaperLib.Combinatorics.SpectralGraph.ImproperBound
public import Papers.arxiv_2506_17659.Defs

import PaperLib.Combinatorics.Hypergraph.OrientedMatrix

/-!
# Improper Graph Colorings and Spectral Lower Bounds (Section 5, Part 1)

Formalization of Remark 5.1, Theorem 5.2, and Theorem 5.3 of Lies Beers
and Raffaella Mulas, *"Coloring outside the lines: Spectral bounds for generalized hypergraph
colorings"* (`arXiv:2506.17659`, `hypergraphs.tex`, lines 1067–1140),
built on `PaperLib.Combinatorics.SpectralGraph.ImproperBound`,
`PaperLib.Combinatorics.Hypergraph`, and `Papers.arxiv_2506_17659.Defs`. The equality
regularity theorem is formalized in
`Papers.arxiv_2506_17659.ImproperEquality`.

## Main declarations

- **Coloring reductions (Remark 5.1, L1080–1082)**:
  `Papers.arxiv_2506_17659.improperColoring_zero_iff_nonempty_coloring`,
  `Papers.arxiv_2506_17659.improperChromaticNumber_zero_eq`,
  `Papers.arxiv_2506_17659.isRegularOfDegree_isQTailoredColoring_iff_isImproperColoring`,
  `Papers.arxiv_2506_17659.isRegularOfDegree_qTailoredChromNum_eq`.
- **Bilu (2006) adjacency spectral bound (Theorem 5.2, L1084–1089)**:
  `Papers.arxiv_2506_17659.bilu_improperChromaticNumber_ge`.
- **Normalized Laplacian `d`-improper spectral bound and `K_{2d+2}` sharpness (Theorem 5.3,
  L1091–1139)**:
  `Papers.arxiv_2506_17659.improperColoring_offdiag_gap_eq`,
  `Papers.arxiv_2506_17659.beersMulas_improperChromaticNumber_ge_mul`,
  `Papers.arxiv_2506_17659.beersMulas_improperChromaticNumber_ge`,
  `Papers.arxiv_2506_17659.improperChromaticNumber_top_two_mul_add_two`,
  `Papers.arxiv_2506_17659.beersMulas_improperChromaticNumber_sharp`.

## Source correspondence

Corresponds to `hypergraphs.tex`, Section 5 (lines 1067–1140):
- Remark 5.1 (L1080–1082): `improperColoring_zero_iff_nonempty_coloring`,
  `improperChromaticNumber_zero_eq`,
  `isRegularOfDegree_isQTailoredColoring_iff_isImproperColoring`,
  `isRegularOfDegree_qTailoredChromNum_eq`.
- Theorem 5.2 (Bilu 2006, `\eqref{eq:d-improperA}`, L1084–1089):
  `bilu_improperChromaticNumber_ge`.
- Theorem 5.3 (`\label{thm:d-improper}`, `\eqref{eq:d-improperNL}`, L1091–1139):
  `improperColoring_offdiag_gap_eq`, `beersMulas_improperChromaticNumber_ge_mul`,
  `beersMulas_improperChromaticNumber_ge`, `improperChromaticNumber_top_two_mul_add_two`,
  `beersMulas_improperChromaticNumber_sharp`.

## Formalization Notes

None. (Standing non-emptiness of the edge set `G ≠ ⊥` is made explicit where `0 < G.avgDegree` and
`1 < λ_N` are used, and `G ≠ ⊥ ∨ 0 < d` guards `0 < d - μ_min` in Bilu's ratio form.)
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2506_17659

open SimpleGraph

section ColoringReductions

/-- A graph admits a `0`-improper `α`-coloring if and only if it admits a proper coloring
`G.Coloring α`. -/
theorem improperColoring_zero_iff_nonempty_coloring {V α : Type*} (G : SimpleGraph V) :
    (∃ c : V → α, G.IsImproperColoring 0 c) ↔ Nonempty (G.Coloring α) :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨G.improperColoringZeroEquivColoring α ⟨c, hc⟩⟩,
    fun ⟨col⟩ ↦ ⟨_, ((G.improperColoringZeroEquivColoring α).symm col).2⟩⟩

/-- The `0`-improper chromatic number equals the usual chromatic number. -/
theorem improperChromaticNumber_zero_eq {V : Type*} (G : SimpleGraph V) :
    G.improperChromaticNumber 0 = G.chromaticNumber :=
  G.improperChromaticNumber_zero_eq_chromaticNumber

private lemma toAllInputOrientedHypergraph_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.toAllInputOrientedHypergraph.degree v = G.degree v := by
  classical
  rw [← G.toAllInputOrientedHypergraph.card_incEdgeFinset v, ← G.card_neighborFinset_eq_degree]
  refine Eq.symm (Finset.card_bij (fun w _ ↦ ({v, w} : Finset V)) (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ _ hEq ↦ ?_) (fun s hs ↦ ?_))
  · rw [OrientedHypergraph.mem_incEdgeFinset, Finset.coe_pair]
    exact ⟨pair_mem_toAllInputOrientedHypergraph_edges_iff.mpr ((G.mem_neighborFinset v w).mp hw),
      by simp⟩
  · have h1 : w₁ ≠ v := ((G.mem_neighborFinset v w₁).mp hw₁).ne.symm
    rcases Finset.mem_insert.mp (hEq ▸ (by simp : w₁ ∈ ({v, w₁} : Finset V))) with rfl | hw12
    · exact absurd rfl h1
    · exact Finset.mem_singleton.mp hw12
  · rw [OrientedHypergraph.mem_incEdgeFinset, toAllInputOrientedHypergraph_def,
      OrientedHypergraph.allInputOfEdgeSet_edges] at hs
    obtain ⟨⟨a, b, hab, hEq⟩, hvs⟩ := hs
    rcases (hEq ▸ Finset.mem_coe.mpr hvs : v ∈ ({a, b} : Set V)) with rfl | rfl
    · exact ⟨b, (G.mem_neighborFinset v b).mpr hab, Finset.coe_injective (by simpa using hEq.symm)⟩
    · exact ⟨a, (G.mem_neighborFinset v a).mpr hab.symm,
        Finset.coe_injective (by simpa [Set.pair_comm] using hEq.symm)⟩

private lemma abs_pairAdjCoeff_toAllInput {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v w : V) :
    (|G.toAllInputOrientedHypergraph.pairAdjCoeff v w| : ℝ) =
      by classical exact if G.Adj v w then 1 else 0 := by
  classical
  by_cases hvw : v = w
  · subst hvw
    simp [OrientedHypergraph.pairAdjCoeff_self]
  · rw [← OrientedHypergraph.adjMatrix_apply,
      G.toAllInputOrientedHypergraph_adjMatrix_apply_of_ne hvw]
    split_ifs <;> norm_num

private lemma sum_abs_pairAdjCoeff_toAllInput_eq_ncard {V α : Type*} [Fintype V]
    [DecidableEq α] (G : SimpleGraph V) (c : V → α) (v : V) :
    (∑ w : V, if c w = c v then (|G.toAllInputOrientedHypergraph.pairAdjCoeff v w| : ℝ) else 0) =
      ((G.monoNeighborSet c v).ncard : ℝ) := by
  classical
  have hset : G.monoNeighborSet c v =
      ((Finset.univ.filter fun w : V ↦ G.Adj v w ∧ c w = c v : Finset V) : Set V) := by
    ext w
    simp
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [abs_pairAdjCoeff_toAllInput]
  by_cases hcw : c w = c v <;> by_cases hadj : G.Adj v w <;> simp [hcw, hadj]

/-- For a `k`-regular finite graph `G` and defect `d : ℕ`, a coloring `c : V → α` is
`(d / k)`-tailored on `G.toAllInputOrientedHypergraph` if and only if `c` is `d`-improper
on `G`. -/
theorem isRegularOfDegree_isQTailoredColoring_iff_isImproperColoring {V α : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (d : ℕ) (c : V → α) :
    IsQTailoredColoring G.toAllInputOrientedHypergraph ((d : ℝ) / (k : ℝ)) c ↔
      G.IsImproperColoring d c := by
  classical
  rw [isQTailoredColoring_iff, isImproperColoring_iff_ncard_le]
  refine forall_congr' fun v ↦ ?_
  rw [sum_abs_pairAdjCoeff_toAllInput_eq_ncard, toAllInputOrientedHypergraph_degree_eq,
    hreg.degree_eq v]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hmono0 : (G.monoNeighborSet c v).ncard = 0 := by
      have hsub := G.monoNeighborSet_subset_neighborSet c v
      have hle := Set.ncard_le_ncard hsub (G.neighborSet v).toFinite
      rw [← G.coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree,
        hreg.degree_eq v] at hle
      omega
    simp [hmono0]
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [div_mul_cancel₀ _ hk_ne, Nat.cast_le]

/-- For a `k`-regular finite graph `G` and defect `d : ℕ`, the `(d / k)`-tailored chromatic number
of `G.toAllInputOrientedHypergraph` equals `G.improperChromaticNumber d`. -/
theorem isRegularOfDegree_qTailoredChromNum_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) (d : ℕ) :
    qTailoredChromNum G.toAllInputOrientedHypergraph ((d : ℝ) / (k : ℝ)) =
      G.improperChromaticNumber d := by
  have hle : ∀ n : ℕ,
      qTailoredChromNum G.toAllInputOrientedHypergraph ((d : ℝ) / (k : ℝ)) ≤ n ↔
        G.improperChromaticNumber d ≤ n := fun n ↦ by
    rw [qTailoredChromNum_le_iff_qTailoredColorable,
      improperChromaticNumber_le_iff_improperColorable, qTailoredColorable_iff,
      improperColorable_iff]
    exact exists_congr fun c ↦ isRegularOfDegree_isQTailoredColoring_iff_isImproperColoring hreg d c
  have hfin₁ : qTailoredChromNum G.toAllInputOrientedHypergraph ((d : ℝ) / (k : ℝ)) ≠ ⊤ :=
    qTailoredChromNum_ne_top_of_fintype G.toAllInputOrientedHypergraph (by positivity)
  have hfin₂ : G.improperChromaticNumber d ≠ ⊤ := G.improperChromaticNumber_ne_top_of_fintype d
  refine le_antisymm ?_ ?_
  · calc qTailoredChromNum G.toAllInputOrientedHypergraph ((d : ℝ) / (k : ℝ))
        ≤ ((G.improperChromaticNumber d).toNat : ℕ∞) :=
          (hle _).mpr (ENat.natCast_toNat hfin₂).ge
      _ = G.improperChromaticNumber d := ENat.natCast_toNat hfin₂
  · calc G.improperChromaticNumber d
        ≤ ((qTailoredChromNum G.toAllInputOrientedHypergraph ((d : ℝ) / (k : ℝ))).toNat : ℕ∞) :=
          (hle _).mp (ENat.natCast_toNat hfin₁).ge
      _ = qTailoredChromNum G.toAllInputOrientedHypergraph ((d : ℝ) / (k : ℝ)) :=
          ENat.natCast_toNat hfin₁

end ColoringReductions

section SpectralBounds

/-- **Bilu's adjacency spectral bound (2006, Theorem 5.2)**: on any nonempty finite simple graph
`G`, `μ_max - μ_min ≤ (G.improperChromaticNumber d).toNat * (d - μ_min)` unconditionally, and
`(μ_max - μ_min) / (d - μ_min) ≤ (G.improperChromaticNumber d).toNat` whenever `G ≠ ⊥ ∨ 0 < d`. -/
theorem bilu_improperChromaticNumber_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    let μ_max := G.adjEigenvalues ⟨0, Fintype.card_pos⟩
    let μ_min := G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    (μ_max - μ_min ≤ ((G.improperChromaticNumber d).toNat : ℝ) * ((d : ℝ) - μ_min)) ∧
      ((G ≠ ⊥ ∨ 0 < d) →
        (μ_max - μ_min) / ((d : ℝ) - μ_min) ≤ ((G.improperChromaticNumber d).toNat : ℝ)) :=
  ⟨G.improperChromaticNumber_ge_adj_mul d, fun hGd ↦ G.improperChromaticNumber_ge_adj d hGd⟩

private lemma avgDegree_pos_of_ne_bot {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) : 0 < G.avgDegree := by
  obtain ⟨u, v, hadj⟩ := ne_bot_iff_exists_adj.mp hG
  have he : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩
  rw [G.avgDegree_eq_two_mul_card_edgeFinset_div]; positivity

private lemma sum_degree_pos_of_ne_bot {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) : 0 < ∑ v : V, (G.degree v : ℝ) := by
  rw [← G.card_mul_avgDegree]
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (avgDegree_pos_of_ne_bot hG)

private lemma degree_le_of_improperColoring_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d k : ℕ} (hk : k = 1) {c : V → Fin k}
    (hc : G.IsImproperColoring d c) (v : V) : (G.degree v : ℝ) ≤ (d : ℝ) := by
  have hmono : G.monoNeighborSet c v = G.neighborSet v := by
    ext w; simp only [mem_monoNeighborSet_iff, mem_neighborSet, and_iff_left_iff_imp]
    intro _
    have : Subsingleton (Fin k) := hk ▸ inferInstance
    exact Subsingleton.elim (c w) (c v)
  have hcard := (isImproperColoring_iff_ncard_le.mp hc) v
  rw [hmono, ← G.coe_neighborFinset, Set.ncard_coe_finset,
    G.card_neighborFinset_eq_degree] at hcard
  exact Nat.cast_le.mpr hcard

private lemma sqrtDeg_mulVec_coloring_dot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (c : V → Fin k) {i j : Fin k}
    (hij : i ≠ j) :
    let g : V → ℝ := fun v ↦ if c v = i then 1 else if c v = j then -1 else 0
    (G.sqrtDegMatrix *ᵥ g) ⬝ᵥ (G.sqrtDegMatrix *ᵥ g) =
      (∑ v : V, if c v = i then (G.degree v : ℝ) else 0) +
        ∑ v : V, if c v = j then (G.degree v : ℝ) else 0 := by
  intro g
  simp only [dotProduct, sqrtDegMatrix_mulVec_apply]
  have hterm : ∀ v : V,
      Real.sqrt (G.degree v) * g v * (Real.sqrt (G.degree v) * g v) =
        (if c v = i then (G.degree v : ℝ) else 0) +
          if c v = j then (G.degree v : ℝ) else 0 := fun v ↦ by
    have hsq : Real.sqrt (G.degree v) * Real.sqrt (G.degree v) = (G.degree v : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    by_cases h1 : c v = i <;> by_cases h2 : c v = j
    · exact absurd (h1.symm.trans h2) hij
    · simp only [g, h1, ↓reduceIte, hij, add_zero, mul_one]; exact hsq
    · simp only [g, h2, hij.symm, ↓reduceIte, zero_add, mul_neg_one, neg_mul_neg]; exact hsq
    · simp [g, h1, h2]
  simp only [hterm, Finset.sum_add_distrib]

private lemma coloring_indicator_lap_quad {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (c : V → Fin k) {i j : Fin k}
    (hij : i ≠ j) :
    let g : V → ℝ := fun v ↦ if c v = i then 1 else if c v = j then -1 else 0
    let D_cls : Fin k → ℝ := fun a ↦ ∑ v : V, if c v = a then (G.degree v : ℝ) else 0
    let e_same : Fin k → ℝ := fun a ↦
      ∑ u : V, ∑ v : V, if c u = a ∧ c v = a ∧ G.Adj u v then 1 else 0
    let e_cross : Fin k → Fin k → ℝ := fun a b ↦
      ∑ u : V, ∑ v : V, if c u = a ∧ c v = b ∧ G.Adj u v then 1 else 0
    g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) =
      D_cls i + D_cls j + 2 * e_cross i j - e_same i - e_same j := by
  intro g D_cls e_same e_cross
  rw [G.dotProduct_lapMatrix_mulVec_eq_half_sum]
  have hD_split : ∀ a b : Fin k, a ≠ b →
      D_cls a = e_same a + e_cross a b +
        ∑ u : V, ∑ v : V, if c u = a ∧ c v ≠ a ∧ c v ≠ b ∧ G.Adj u v then 1 else 0 :=
    fun a b hab ↦ by
      simp only [D_cls, e_same, e_cross]; simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hua : c u = a
      · simp only [hua, ↓reduceIte, G.degree_eq_sum_if_adj]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hva : c v = a <;> by_cases hvb : c v = b <;> by_cases hadj : G.Adj u v <;>
          simp_all [hab.symm]
      · simp [hua]
  have hcross_symm : e_cross j i = e_cross i j := by
    simp only [e_cross]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      if_congr ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3.symm⟩⟩ rfl rfl
  have hout_symm : ∀ a b : Fin k,
      (∑ u : V, ∑ v : V, if c u = a ∧ c v ≠ a ∧ c v ≠ b ∧ G.Adj u v then (1 : ℝ) else 0) =
      ∑ u : V, ∑ v : V, if c u ≠ a ∧ c u ≠ b ∧ c v = a ∧ G.Adj u v then (1 : ℝ) else 0 :=
    fun a b ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
        if_congr ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h3, h1, h4.symm⟩,
          fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h1, h2, h4.symm⟩⟩ rfl rfl
  have hpoint : ∀ u v : V,
      (if G.Adj u v then (g u - g v) ^ 2 else 0) =
        4 * (if c u = i ∧ c v = j ∧ G.Adj u v then (1 : ℝ) else 0) +
        4 * (if c u = j ∧ c v = i ∧ G.Adj u v then (1 : ℝ) else 0) +
        (if c u = i ∧ c v ≠ i ∧ c v ≠ j ∧ G.Adj u v then 1 else 0) +
        (if c u ≠ i ∧ c u ≠ j ∧ c v = i ∧ G.Adj u v then 1 else 0) +
        (if c u = j ∧ c v ≠ j ∧ c v ≠ i ∧ G.Adj u v then 1 else 0) +
        (if c u ≠ j ∧ c u ≠ i ∧ c v = j ∧ G.Adj u v then 1 else 0) := fun u v ↦ by
    by_cases hui : c u = i <;> by_cases huj : c u = j <;>
      by_cases hvi : c v = i <;> by_cases hvj : c v = j <;>
      by_cases hadj : G.Adj u v <;> simp_all [g, hij.symm] <;> norm_num
  have hsum_pts :
      (∑ u : V, ∑ v : V, if G.Adj u v then (g u - g v) ^ 2 else 0) =
        8 * e_cross i j +
        2 * (∑ u : V, ∑ v : V,
          if c u = i ∧ c v ≠ i ∧ c v ≠ j ∧ G.Adj u v then (1 : ℝ) else 0) +
        2 * ∑ u : V, ∑ v : V,
          if c u = j ∧ c v ≠ j ∧ c v ≠ i ∧ G.Adj u v then (1 : ℝ) else 0 := by
    simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hout_symm i j
    have h2 := hout_symm j i
    have hci : (∑ u : V, ∑ v : V, if c u = j ∧ c v = i ∧ G.Adj u v then (1 : ℝ) else 0) =
        e_cross i j := hcross_symm
    change 4 * e_cross i j + 4 * _ + _ + _ + _ + _ = _
    rw [hci, h1, h2]; ring
  rw [hD_split i j hij, hD_split j i hij.symm, hcross_symm] at *
  linarith

/-- Off-diagonal Rayleigh-gap summation identity (`hypergraphs.tex:1113–1128`) for a `k`-coloring
`c : V → Fin k` (`1 ≤ k`) on a nonempty finite simple graph `G`: each pair `i ≠ j` satisfies
`g_{ij} ⬝ᵥ (L g_{ij}) ≤ λ_N * (D_i + D_j)`, and the sum of these nonnegative gaps equals
`2 * ((k - 1) * (λ_N - 1) * M - (M - k * ∑_v |monoNeighborSet c v|))`. -/
theorem improperColoring_offdiag_gap_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (c : V → Fin k) :
    let lamMax := G.normLapEigenvaluesInc
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let M : ℝ := ∑ v : V, (G.degree v : ℝ)
    let S_same : ℝ := ∑ v : V, ((G.monoNeighborSet c v).ncard : ℝ)
    let D_cls : Fin k → ℝ := fun a ↦ ∑ v : V, if c v = a then (G.degree v : ℝ) else 0
    let g : Fin k → Fin k → V → ℝ :=
      fun i j v ↦ if c v = i then 1 else if c v = j then -1 else 0
    (∀ i j : Fin k, i ≠ j →
      g i j ⬝ᵥ (G.lapMatrix ℝ *ᵥ g i j) ≤ lamMax * (D_cls i + D_cls j)) ∧
    (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        (lamMax * (D_cls i + D_cls j) - g i j ⬝ᵥ (G.lapMatrix ℝ *ᵥ g i j)) =
      2 * (((k : ℝ) - 1) * (lamMax - 1) * M - (M - (k : ℝ) * S_same))) := by
  intro lamMax M S_same D_cls g
  let e_same : Fin k → ℝ := fun a ↦
    ∑ u : V, ∑ v : V, if c u = a ∧ c v = a ∧ G.Adj u v then 1 else 0
  let e_cross : Fin k → Fin k → ℝ := fun a b ↦
    ∑ u : V, ∑ v : V, if c u = a ∧ c v = b ∧ G.Adj u v then 1 else 0
  have hpair : ∀ i j : Fin k, i ≠ j →
      g i j ⬝ᵥ (G.lapMatrix ℝ *ᵥ g i j) ≤ lamMax * (D_cls i + D_cls j) := fun i j hij ↦ by
    let y : V → ℝ := G.sqrtDegMatrix *ᵥ g i j
    have hy_quad : y ⬝ᵥ (G.normLapMatrix *ᵥ y) = g i j ⬝ᵥ (G.lapMatrix ℝ *ᵥ g i j) :=
      G.dotProduct_normLapMatrix_mulVec_sqrtDeg (g i j)
    have hy_norm : y ⬝ᵥ y = D_cls i + D_cls j := sqrtDeg_mulVec_coloring_dot G c hij
    rw [← hy_quad, ← hy_norm]
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [← Matrix.rayleighQuotient_le_iff hy0]
      simpa [lamMax, normLapEigenvaluesInc_def] using
        G.isHermitian_normLapMatrix.rayleighQuotient_le_eigenvaluesInc_last hy0
  refine ⟨hpair, ?_⟩
  have hsum_D : ∑ i : Fin k, D_cls i = M := by
    simp only [D_cls, M]; rw [Finset.sum_comm]; simp
  have hsum_same : ∑ i : Fin k, e_same i = S_same := by
    simp only [e_same, S_same]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner :
        (∑ v : V, ∑ i : Fin k, if c u = i ∧ c v = i ∧ G.Adj u v then (1 : ℝ) else 0) =
          ∑ v : V, if G.Adj u v ∧ c v = c u then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v <;> by_cases hcv : c v = c u
      · simp only [hadj, hcv, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (c u)]
        · simp
        · intro b _ hbu; simp [hbu.symm]
        · intro hu; exact absurd (Finset.mem_univ (c u)) hu
      · simp only [hadj, hcv, and_false, ↓reduceIte]
        exact Finset.sum_eq_zero fun b _ ↦ by
          by_cases hbu : c u = b
          · simp [hbu, (hbu ▸ hcv : c v ≠ b)]
          · simp [hbu]
      all_goals
        simp only [hadj, false_and, ↓reduceIte, and_false]
        exact Finset.sum_eq_zero fun b _ ↦ by simp
    rw [hinner]
    have hset : G.monoNeighborSet c u =
        ((Finset.univ.filter fun v : V ↦ G.Adj u v ∧ c v = c u : Finset V) : Set V) := by
      ext v; simp
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  have hsum_cross : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, e_cross i j) = M - S_same := by
    rw [← hsum_same]
    have hall : (∑ i : Fin k, ∑ j : Fin k, e_cross i j) = M := by
      simp only [e_cross, M]
      calc (∑ i : Fin k, ∑ j : Fin k,
              ∑ u : V, ∑ v : V, if c u = i ∧ c v = j ∧ G.Adj u v then (1 : ℝ) else 0)
          = ∑ i : Fin k, ∑ u : V, ∑ j : Fin k,
              ∑ v : V, if c u = i ∧ c v = j ∧ G.Adj u v then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ u : V, ∑ i : Fin k, ∑ j : Fin k,
              ∑ v : V, if c u = i ∧ c v = j ∧ G.Adj u v then (1 : ℝ) else 0 := Finset.sum_comm
        _ = ∑ u : V, ∑ v : V, ∑ i : Fin k,
              ∑ j : Fin k, if c u = i ∧ c v = j ∧ G.Adj u v then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            calc (∑ i : Fin k, ∑ j : Fin k, ∑ v : V,
                    if c _ = i ∧ c v = j ∧ G.Adj _ v then (1 : ℝ) else 0)
                = ∑ i : Fin k, ∑ v : V, ∑ j : Fin k,
                    if c _ = i ∧ c v = j ∧ G.Adj _ v then (1 : ℝ) else 0 :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = _ := Finset.sum_comm
        _ = ∑ u : V, (G.degree u : ℝ) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [G.degree_eq_sum_if_adj]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hite : ∀ i j : Fin k,
                (if c u = i ∧ c v = j ∧ G.Adj u v then (1 : ℝ) else 0) =
                  if G.Adj u v then if c u = i then if c v = j then 1 else 0 else 0 else 0 :=
              fun i j ↦ by by_cases hadj : G.Adj u v <;> by_cases h1 : c u = i <;>
                by_cases h2 : c v = j <;> simp [hadj, h1, h2]
            simp_rw [hite]; split_ifs <;> simp
    have hsplit_er : ∀ i : Fin k,
        (∑ j ∈ Finset.univ.erase i, e_cross i j) = (∑ j : Fin k, e_cross i j) - e_same i :=
      fun i ↦ Finset.sum_erase_eq_sub (Finset.mem_univ i)
    simp_rw [hsplit_er, Finset.sum_sub_distrib, hall]
  have hcard_er : ∀ i : Fin k, ((Finset.univ.erase i).card : ℝ) = (k : ℝ) - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hk, Nat.cast_one]
  have hsub2 : ∀ f₁ f₂ : Fin k → Fin k → ℝ,
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (f₁ i j - f₂ i j)) =
        (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f₁ i j) -
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f₂ i j :=
    fun _ _ ↦ by simp only [Finset.sum_sub_distrib]
  have hpt :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (lamMax * (D_cls i + D_cls j) - g i j ⬝ᵥ (G.lapMatrix ℝ *ᵥ g i j))) =
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          ((lamMax - 1) * (D_cls i + D_cls j) - (2 * e_cross i j - e_same i - e_same j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have h2 := coloring_indicator_lap_quad G c (Finset.mem_erase.mp hj).1.symm
    dsimp only at h2; rw [h2]; ring
  have hlhs_eq :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (2 * e_cross i j - e_same i - e_same j)) =
        2 * M - 2 * (k : ℝ) * S_same := by
    have h1 : ∀ i : Fin k,
        (∑ j ∈ Finset.univ.erase i, (2 * e_cross i j - e_same i - e_same j)) =
          2 * (∑ j ∈ Finset.univ.erase i, e_cross i j) - ((k : ℝ) - 1) * e_same i -
            (S_same - e_same i) := fun i ↦ by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        hcard_er i, ← hsum_same, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_cross, hsum_same]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hrhs_eq :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (lamMax - 1) * (D_cls i + D_cls j)) =
        2 * ((k : ℝ) - 1) * (lamMax - 1) * M := by
    have h1 : ∀ i : Fin k,
        (∑ j ∈ Finset.univ.erase i, (lamMax - 1) * (D_cls i + D_cls j)) =
          (lamMax - 1) * (((k : ℝ) - 1) * D_cls i + (M - D_cls i)) := fun i ↦ by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_er i,
        ← hsum_D, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_D]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hpt, hsub2, hrhs_eq, hlhs_eq]; ring

/-- **Beers–Mulas normalized Laplacian bound (multiplication form)**:
on any nonempty finite simple graph `G` with `G ≠ ⊥` and any defect `d : ℕ`,
`λ_N ≤ (G.improperChromaticNumber d).toNat * (λ_N - 1 + d / G.avgDegree)`. -/
theorem beersMulas_improperChromaticNumber_ge_mul {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥) (d : ℕ) :
    let lamMax :=
      G.normLapEigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    lamMax ≤ ((G.improperChromaticNumber d).toNat : ℝ) * (lamMax - 1 + (d : ℝ) / G.avgDegree) := by
  intro lamMax
  let k := (G.improperChromaticNumber d).toNat
  obtain ⟨c, hc, _⟩ := G.exists_isImproperColoring_fin_improperChromaticNumber d
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    exact Fin.elim0 (hk_eq ▸ c (Classical.arbitrary V))
  have havg_pos : 0 < G.avgDegree := avgDegree_pos_of_ne_bot hG
  have hM_pos : 0 < ∑ v : V, (G.degree v : ℝ) := sum_degree_pos_of_ne_bot hG
  have hM_eq : ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * G.avgDegree :=
    G.card_mul_avgDegree.symm
  rcases eq_or_lt_of_le hk_pos with hk1 | _
  · have havg_le : G.avgDegree ≤ (d : ℝ) := by
      have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      rw [G.avgDegree_def, div_le_iff₀ hcard_pos]
      calc ∑ v : V, (G.degree v : ℝ) ≤ ∑ _v : V, (d : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ degree_le_of_improperColoring_one hk1.symm hc v
        _ = (d : ℝ) * (Fintype.card V : ℝ) := by simp [mul_comm]
    have hdiv : (1 : ℝ) ≤ (d : ℝ) / G.avgDegree := (one_le_div havg_pos).mpr havg_le
    change lamMax ≤ (k : ℝ) * _
    rw [← hk1, Nat.cast_one, one_mul]
    linarith
  · obtain ⟨hpair, hgap⟩ := improperColoring_offdiag_gap_eq G hk_pos c
    dsimp only at hpair hgap
    have hgap_nn : 0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        (lamMax * ((∑ v : V, if c v = i then (G.degree v : ℝ) else 0) +
          (∑ v : V, if c v = j then (G.degree v : ℝ) else 0)) -
          (fun v ↦ if c v = i then (1 : ℝ) else if c v = j then -1 else 0) ⬝ᵥ
            (G.lapMatrix ℝ *ᵥ fun v ↦ if c v = i then 1 else if c v = j then -1 else 0)) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
        sub_nonneg.mpr (hpair i j (Finset.mem_erase.mp hj).1.symm)
    rw [hgap] at hgap_nn
    have hS_le :
        (∑ v : V, ((G.monoNeighborSet c v).ncard : ℝ)) ≤ (Fintype.card V : ℝ) * (d : ℝ) :=
      calc ∑ v : V, ((G.monoNeighborSet c v).ncard : ℝ)
          ≤ ∑ _v : V, (d : ℝ) := Finset.sum_le_sum fun v _ ↦
            Nat.cast_le.mpr ((isImproperColoring_iff_ncard_le.mp hc) v)
        _ = (Fintype.card V : ℝ) * (d : ℝ) := by simp
    have hM_mul : lamMax * (∑ v : V, (G.degree v : ℝ)) ≤ (k : ℝ) *
        ((lamMax - 1) * (∑ v : V, (G.degree v : ℝ)) + (Fintype.card V : ℝ) * (d : ℝ)) := by
      have h1 : (k : ℝ) * ∑ v : V, ((G.monoNeighborSet c v).ncard : ℝ) ≤
          (k : ℝ) * ((Fintype.card V : ℝ) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg k)
      linarith
    have hM_ne : (∑ v : V, (G.degree v : ℝ)) ≠ 0 := hM_pos.ne'
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card V).ne'
    have hdiv_eq : ((Fintype.card V : ℝ) * (d : ℝ)) / (∑ v : V, (G.degree v : ℝ)) =
        (d : ℝ) / G.avgDegree := by
      rw [hM_eq]
      field_simp [havg_pos.ne', hcard_ne]
    have hfinal := (div_le_div_iff_of_pos_right hM_pos).mpr hM_mul
    rw [mul_div_cancel_right₀ _ hM_ne, mul_div_assoc, add_div,
      mul_div_cancel_right₀ _ hM_ne, hdiv_eq] at hfinal
    exact hfinal

/-- **Beers–Mulas normalized Laplacian bound (`\label{thm:d-improper}`, Theorem 5.3)**: on any
nonempty finite simple graph `G` with `G ≠ ⊥` and any defect `d : ℕ`,
`λ_N / (λ_N - 1 + d / G.avgDegree) ≤ (G.improperChromaticNumber d).toNat`. -/
theorem beersMulas_improperChromaticNumber_ge {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊥) (d : ℕ) :
    let lamMax :=
      G.normLapEigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    lamMax / (lamMax - 1 + (d : ℝ) / G.avgDegree) ≤ ((G.improperChromaticNumber d).toNat : ℝ) := by
  intro lamMax
  have h1 : 1 < lamMax := G.one_lt_normLapEigenvaluesInc_last hG
  have havg : 0 < G.avgDegree := avgDegree_pos_of_ne_bot hG
  have hden : 0 < lamMax - 1 + (d : ℝ) / G.avgDegree := by
    have : 0 ≤ (d : ℝ) / G.avgDegree := div_nonneg (Nat.cast_nonneg d) havg.le
    linarith
  exact (div_le_iff₀ hden).mpr (beersMulas_improperChromaticNumber_ge_mul G hG d)

/-- For every `d : ℕ`, the `d`-improper chromatic number of `K_{2d+2}` equals `2`. -/
theorem improperChromaticNumber_top_two_mul_add_two (d : ℕ) :
    (⊤ : SimpleGraph (Fin (2 * d + 2))).improperChromaticNumber d = 2 := by
  let G : SimpleGraph (Fin (2 * d + 2)) := ⊤
  have hle : G.improperChromaticNumber d ≤ 2 := by
    have h2 : (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) := rfl
    rw [h2, improperChromaticNumber_le_iff_improperColorable]
    let c : Fin (2 * d + 2) → Fin 2 := fun i ↦ if i.val < d + 1 then 0 else 1
    refine ⟨c, top_isImproperColoring_iff_card_fiber_le.mpr fun a ↦ ?_⟩
    fin_cases a
    · let f : {v : Fin (2 * d + 2) // c v = 0} → Fin (d + 1) := fun v ↦
        ⟨v.1.val, by have := v.2; dsimp [c] at this; split_ifs at this with h <;> simp_all⟩
      have hf : Function.Injective f := fun a b hab ↦
        Subtype.ext (Fin.ext (by simpa [f] using congrArg Fin.val hab))
      calc #(Finset.univ.filter fun v : Fin (2 * d + 2) ↦ c v = 0)
          = Fintype.card {v : Fin (2 * d + 2) // c v = 0} := (Fintype.card_subtype _).symm
        _ ≤ Fintype.card (Fin (d + 1)) := Fintype.card_le_of_injective f hf
        _ = d + 1 := Fintype.card_fin (d + 1)
    · let f : {v : Fin (2 * d + 2) // c v = 1} → Fin (d + 1) := fun v ↦
        ⟨v.1.val - (d + 1), by
          have hv2 := v.2
          have hvlt := v.1.isLt
          dsimp [c] at hv2
          split_ifs at hv2 with h <;> [simp at hv2; omega]⟩
      have hf : Function.Injective f := fun a b hab ↦ by
        have h1 := a.2
        have h2 := b.2
        dsimp [c] at h1 h2
        split_ifs at h1 <;> [simp at h1; skip]
        split_ifs at h2 <;> [simp at h2; skip]
        have hval := congrArg Fin.val hab
        dsimp [f] at hval
        exact Subtype.ext (Fin.ext (by omega))
      calc #(Finset.univ.filter fun v : Fin (2 * d + 2) ↦ c v = 1)
          = Fintype.card {v : Fin (2 * d + 2) // c v = 1} := (Fintype.card_subtype _).symm
        _ ≤ Fintype.card (Fin (d + 1)) := Fintype.card_le_of_injective f hf
        _ = d + 1 := Fintype.card_fin (d + 1)
  have hge : 2 ≤ G.improperChromaticNumber d := by
    rw [show (2 : ℕ∞) = (1 : ℕ) + 1 by norm_cast,
      ENat.add_one_le_iff (ENat.natCast_ne_top 1), ← not_le,
      improperChromaticNumber_le_iff_improperColorable]
    rintro ⟨c, hc⟩
    have hfib := (top_isImproperColoring_iff_card_fiber_le.mp hc) 0
    have hall : (Finset.univ.filter fun v : Fin (2 * d + 2) ↦ c v = 0) = Finset.univ := by
      ext v; simp [Subsingleton.elim (c v) 0]
    rw [hall, Finset.card_univ, Fintype.card_fin] at hfib; omega
  exact le_antisymm hle hge

/-- Sharpness of the Beers–Mulas normalized Laplacian bound (`\label{thm:d-improper}`, Theorem 5.3)
for every `d : ℕ`, attained on the complete graph `K_{2d+2}` with `χ^d(K_{2d+2}) = 2`. -/
theorem beersMulas_improperChromaticNumber_sharp (d : ℕ) :
    let G := (⊤ : SimpleGraph (Fin (2 * d + 2)))
    let lamMax := G.normLapEigenvaluesInc
      ⟨Fintype.card (Fin (2 * d + 2)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    G ≠ ⊥ ∧ ((G.improperChromaticNumber d).toNat : ℝ) =
      lamMax / (lamMax - 1 + (d : ℝ) / G.avgDegree) ∧
      ((G.improperChromaticNumber d).toNat : ℝ) = 2 := by
  intro G lamMax
  have hne : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      (top_adj _ _).mpr (fun h ↦ by have hval : (0 : ℕ) = 1 := congrArg Fin.val h; omega)
    rw [hbot] at hadj
    exact hadj
  have hchi : ((G.improperChromaticNumber d).toNat : ℝ) = 2 := by
    change (((⊤ : SimpleGraph (Fin (2 * d + 2))).improperChromaticNumber d).toNat : ℝ) = 2
    rw [improperChromaticNumber_top_two_mul_add_two d]; norm_num
  have hlam : lamMax = (2 * (d : ℝ) + 2) / (2 * (d : ℝ) + 1) := by
    have h := normLapEigenvaluesInc_top_of_pos (n := 2 * d + 2) (by omega)
      (i := ⟨Fintype.card (Fin (2 * d + 2)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
      (by simp)
    change lamMax = _ at h
    rw [h]; push_cast; ring
  have havg : G.avgDegree = 2 * (d : ℝ) + 1 := by
    rw [avgDegree_top, Fintype.card_fin]; push_cast; ring
  have hpos1 : 2 * (d : ℝ) + 1 ≠ 0 := by positivity
  have hpos2 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hden_eq : lamMax - 1 + (d : ℝ) / G.avgDegree = ((d : ℝ) + 1) / (2 * (d : ℝ) + 1) := by
    rw [hlam, havg]; field_simp [hpos1]; ring
  refine ⟨hne, ?_, hchi⟩
  rw [hchi, hden_eq, hlam, div_div_div_cancel_right₀ hpos1]
  field_simp [hpos2]

end SpectralBounds

end Papers.arxiv_2506_17659
