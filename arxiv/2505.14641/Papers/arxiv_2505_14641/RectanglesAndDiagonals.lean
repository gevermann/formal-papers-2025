module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Housholder, Layna
   Mangiapanello, Steven Senger, "VC-dimension of subsets of Hamming graphs", arXiv:2505.14641,
   https://arxiv.org/abs/2505.14641v1, DOI: https://doi.org/10.1007/s00373-026-03046-4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_14641.VCDimTwo
public import Papers.arxiv_2505_14641.VCDimThree

/-!
# Rectangles, Punctured Subcubes, and Three-Diagonal Constructions in Hamming Graphs

This module formalizes the higher-dimensional VC-dimension `3` obstructions and `3 * q ^ (d - 1)`
constructions in Section 4.3 (and Section 1) of *VC-dimension of subsets of Hamming graphs*
(`arXiv:2505.14641v1`) by Christopher Housholder, Layna Mangiapanello, and Steven Senger:

1. **Collinear quadruple or rectangle obstruction (`vcDim ≥ 3` in $H(d, q)$)**: any finite subset
   `U : Finset (Fin d → Fin q)` with `3 ≤ vcDim` in `SimpleGraph.uniformHammingGraph d q` either
   meets some rectilinear line in at least `4` vertices or contains a `4`-vertex Hamming rectangle
   (`exists_line_four_or_rectangle_of_three_le_vcDim`,
   `exists_line_four_or_rectangle_of_vcDim_eq_three`).
2. **Punctured `3`-cube ($Q_3^-$) obstruction under `≤ 3` vertices per line**: if every rectilinear
   line meets `U` in at most `3` vertices and `3 ≤ vcDim`, then `U` contains seven corners `p`,
   `update p iᵣ aᵣ`, and `update (update p iᵣ aᵣ) iₛ aₛ` (`r < s`) along pairwise distinct
   directions (`exists_puncturedSubcube_of_line_card_le_three_of_three_le_vcDim`).
3. **Three-coset diagonal set $U_d''(q)$ (`threeCosetDiagonalSet`)**: defined over `ZMod q` by
   $x_{d-1} - \sum_{j < d-1} x_j \in \{-1, 0, 2\}$, meeting every line in `3` points with size
   `3 * q ^ (d - 1)` for `1 ≤ d` and `4 ≤ q` (`card_threeCosetDiagonalSet`), avoiding
   rectangles and achieving `vcDim = 2` for `2 ≤ d` and `7 ≤ q`
   (`not_isHammingRectangle_of_subset_threeCosetDiagonalSet`,
   `vcDim_induce_threeCosetDiagonalSet`), while containing rectangles and having
   `vcDim = 3` at `d = 3, q = 6`
   (`exists_rectangle_subset_threeCosetDiagonalSet_three_six`,
   `vcDim_induce_threeCosetDiagonalSet_three_six`).
4. **Quadratic $(\mathbb{Z}_2 \times \mathbb{Z}_3)^d$ construction (`sixAryQuadraticSet`) and sharp
   `3 * q ^ (d - 1)` existence**: `sixAryQuadraticSet d` couples coordinate parities via
   `sixAryPsi`, achieving size `3 * 6 ^ (d - 1)` and `vcDim = 2` for `3 ≤ d`
   (`vcDim_induce_sixAryQuadraticSet`), establishing verbatim `\label{3diagonals}` for
   `3 ≤ d, 6 ≤ q` (`exists_subset_card_three_mul_pow_vcDim_eq_two`) and the positive
   regime `(d = 2 ∧ 3 ≤ q) ∨ (3 ≤ d ∧ 6 ≤ q)` of `\label{3sharp4+}`
   (`exists_subset_card_three_mul_pow_vcDim_eq_two_iff_regime_pos`,
   `exists_subset_card_three_mul_pow_vcDim_le_two`).

## Main declarations

* `Papers.arxiv_2505_14641.exists_line_four_or_rectangle_of_three_le_vcDim`,
  `Papers.arxiv_2505_14641.exists_line_four_or_rectangle_of_vcDim_eq_three`,
  `Papers.arxiv_2505_14641.exists_puncturedSubcube_of_line_card_le_three_of_three_le_vcDim`.
* `Papers.arxiv_2505_14641.threeCosetDiagonalSet`,
  `Papers.arxiv_2505_14641.card_threeCosetDiagonalSet_inter_hammingLine`,
  `Papers.arxiv_2505_14641.card_threeCosetDiagonalSet`,
  `Papers.arxiv_2505_14641.not_isHammingRectangle_of_subset_threeCosetDiagonalSet`,
  `Papers.arxiv_2505_14641.vcDim_induce_threeCosetDiagonalSet`,
  `Papers.arxiv_2505_14641.exists_rectangle_subset_threeCosetDiagonalSet_three_six`,
  `Papers.arxiv_2505_14641.vcDim_induce_threeCosetDiagonalSet_three_six`.
* `Papers.arxiv_2505_14641.sixAryPsi`, `Papers.arxiv_2505_14641.sixAryQuadraticSet`,
  `Papers.arxiv_2505_14641.card_sixAryQuadraticSet_inter_hammingLine`,
  `Papers.arxiv_2505_14641.card_sixAryQuadraticSet`,
  `Papers.arxiv_2505_14641.vcDim_induce_sixAryQuadraticSet`,
  `Papers.arxiv_2505_14641.exists_rectangle_subset_sixAryQuadraticSet_three`.
* `Papers.arxiv_2505_14641.exists_subset_card_three_mul_pow_vcDim_eq_two`,
  `Papers.arxiv_2505_14641.exists_subset_card_three_mul_pow_vcDim_eq_two_iff_regime_pos`,
  `Papers.arxiv_2505_14641.exists_subset_card_three_mul_pow_vcDim_le_two`.

## Source correspondence

Corresponds to `hammingVC.tex` (`arXiv:2505.14641v1`):
* Section 1: `exists_subset_card_three_mul_pow_vcDim_le_two`,
  `exists_subset_card_three_mul_pow_vcDim_eq_two_iff_regime_pos`.
* Section 4.3.1:
  `exists_line_four_or_rectangle_of_three_le_vcDim`,
  `exists_line_four_or_rectangle_of_vcDim_eq_three`.
* Section 4.3.2: `threeCosetDiagonalSet`,
  `not_isHammingRectangle_of_subset_threeCosetDiagonalSet`,
  `vcDim_induce_threeCosetDiagonalSet`, `sixAryQuadraticSet`,
  `vcDim_induce_sixAryQuadraticSet`, `exists_subset_card_three_mul_pow_vcDim_eq_two`.

## Formalization Notes

* `\label{3diagonals}` (`arXiv:2505.14641v1`, Section 4.3.2): the existence statement holds for all
  `d ≥ 3` and `q ≥ 6` (`exists_subset_card_three_mul_pow_vcDim_eq_two`), whereas the three-coset
  construction $U_d''(q)$ in its proof avoids rectangles and achieves VC-dimension `2` for
  `q ≥ 7` (`vcDim_induce_threeCosetDiagonalSet`) rather than `q = 6`: in $\mathbb{Z}_6$,
  `2 + 2 ≡ (-1) + (-1) (mod 6)`, so `U_3''(6)` contains rectangles and has induced VC-dimension
  `3` (`exists_rectangle_subset_threeCosetDiagonalSet_three_six`,
  `vcDim_induce_threeCosetDiagonalSet_three_six`). For `q = 6`, `sixAryQuadraticSet` supplies the
  required subset of VC-dimension `2`.
* `\label{3sharp4+}` (`arXiv:2505.14641v1`, Section 1): the printed statement mixes $H(3, q)$ with
  size $3 q^{d-1}$ for $d, q \ge 2$, while Section 4.3 proves the bound on $H(d, q)$ for $d \ge 3$
  and $q \ge 6$ (alongside `\label{3tight}` at $d = 2, q \ge 3$). We prove the positive regime
  `(d = 2 ∧ 3 ≤ q) ∨ (3 ≤ d ∧ 6 ≤ q)` on $H(d, q)$ in
  `exists_subset_card_three_mul_pow_vcDim_le_two`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_14641

open SimpleGraph

/-! ### 1. Rectangle and Punctured Subcube Obstructions for `vcDim ≥ 3` -/

section Obstructions
private lemma uniformHammingGraph_adj_iff_exists_update {d q : ℕ} {x y : Fin d → Fin q} :
    (uniformHammingGraph d q).Adj x y ↔
      ∃ (i : Fin d) (a : Fin q), a ≠ x i ∧ y = Function.update x i a := by
  rw [uniformHammingGraph_eq_hammingGraph, hammingGraph_eq_piHammingGraph,
    piHammingGraph_adj_iff_exists_update]
private lemma exists_shattered_triple_of_three_le_vcDim {d q : ℕ} {U : Finset (Fin d → Fin q)}
    (hvc : 3 ≤ ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim) :
    ∃ x y z : Fin d → Fin q, x ∈ U ∧ y ∈ U ∧ z ∈ U ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (induceNeighborFamily (uniformHammingGraph d q) U).Shatters {x, y, z} := by
  rw [vcDim_induce_eq_induceNeighborFamily_vcDim] at hvc
  have hne : (induceNeighborFamily (uniformHammingGraph d q) U).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.vcDim_empty] at hvc; omega
  obtain ⟨S, hScard, hS⟩ := Finset.exists_shatters_card_eq_vcDim hne
  obtain ⟨W, hWS, hW3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #S)
  have hW := hS.mono_right hWS
  have hWU := subset_of_shatters_induceNeighborFamily hW
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hW3
  exact ⟨x, y, z, hWU (by simp), hWU (by simp), hWU (by simp), hxy, hxz, hyz, hW⟩
private lemma exists_pair_witness_of_shatters_triple {d q : ℕ} {U : Finset (Fin d → Fin q)}
    {x y z : Fin d → Fin q} (hxU : x ∈ U) (hyU : y ∈ U) (hzU : z ∈ U) (hxz : x ≠ z) (hyz : y ≠ z)
    (hshat : (induceNeighborFamily (uniformHammingGraph d q) U).Shatters {x, y, z}) :
    ∃ u ∈ U, (uniformHammingGraph d q).Adj u x ∧ (uniformHammingGraph d q).Adj u y ∧
      ¬ (uniformHammingGraph d q).Adj u z := by
  have hWU :=
    Finset.insert_subset hxU (Finset.insert_subset hyU (Finset.singleton_subset_iff.mpr hzU))
  have hsub : ({x, y} : Finset (Fin d → Fin q)) ⊆ {x, y, z} := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  obtain ⟨u, huU, hfilt⟩ := (shatters_induceNeighborFamily_iff hWU).mp hshat {x, y} hsub
  have hmem := Finset.ext_iff.mp hfilt
  refine ⟨u, huU, (Finset.mem_filter.mp ((hmem x).mpr (by simp))).2,
    (Finset.mem_filter.mp ((hmem y).mpr (by simp))).2, fun hadj ↦ ?_⟩
  have hz_in := (hmem z).mp (Finset.mem_filter.mpr ⟨by simp, hadj⟩)
  simp [hxz.symm, hyz.symm] at hz_in
private lemma card_four_le_hammingLine_of_collinear_pair {d q : ℕ} {U : Finset (Fin d → Fin q)}
    {p x y u : Fin d → Fin q} {i : Fin d} {a b : Fin q}
    (hpU : p ∈ U) (hxU : x ∈ U) (hyU : y ∈ U) (huU : u ∈ U) (hxy : x ≠ y) (hup : u ≠ p)
    (ha : a ≠ p i) (hb : b ≠ p i) (hx_eq : x = Function.update p i a)
    (hy_eq : y = Function.update p i b) (hux : (uniformHammingGraph d q).Adj u x)
    (huy : (uniformHammingGraph d q).Adj u y) : 4 ≤ #(U ∩ hammingLine i p) := by
  have hxL : x ∈ hammingLine i p :=
    hx_eq ▸ mem_hammingLine.mpr fun j hj ↦ Function.update_of_ne hj a p
  have hyL : y ∈ hammingLine i p :=
    hy_eq ▸ mem_hammingLine.mpr fun j hj ↦ Function.update_of_ne hj b p
  have hpL : p ∈ hammingLine i p := mem_hammingLine.mpr fun _ _ ↦ rfl
  have huL : u ∈ hammingLine i p := mem_hammingLine_of_adj_pair hxL hyL hxy hux huy
  have hxp : x ≠ p := fun h ↦ ha (by simpa [hx_eq] using congrFun h i)
  have hyp : y ≠ p := fun h ↦ hb (by simpa [hy_eq] using congrFun h i)
  have hsub : ({x, y, p, u} : Finset (Fin d → Fin q)) ⊆ U ∩ hammingLine i p := by
    rintro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [Finset.mem_inter.mpr ⟨hxU, hxL⟩, Finset.mem_inter.mpr ⟨hyU, hyL⟩,
      Finset.mem_inter.mpr ⟨hpU, hpL⟩, Finset.mem_inter.mpr ⟨huU, huL⟩]
  have hcard : #({x, y, p, u} : Finset (Fin d → Fin q)) = 4 := by
    rw [Finset.card_insert_of_notMem
        (by simp [hxy, hxp, (uniformHammingGraph d q).ne_of_adj hux.symm]),
      Finset.card_insert_of_notMem (by simp [hyp, (uniformHammingGraph d q).ne_of_adj huy.symm]),
      Finset.card_pair hup.symm]
  exact hcard.symm.trans_le (Finset.card_le_card hsub)
private lemma eq_or_eq_update_of_common_neighbor_diff_coords {d q : ℕ}
    {p v : Fin d → Fin q} {i j : Fin d} {a b : Fin q} (hij : i ≠ j) (ha : a ≠ p i) (hb : b ≠ p j)
    (hv1 : (uniformHammingGraph d q).Adj v (Function.update p i a))
    (hv2 : (uniformHammingGraph d q).Adj v (Function.update p j b)) :
    v = p ∨ v = Function.update (Function.update p i a) j b := by
  obtain ⟨m₁, -, hm₁⟩ := uniformHammingGraph_adj.mp hv1
  obtain ⟨m₂, -, hm₂⟩ := uniformHammingGraph_adj.mp hv2
  have hoff : ∀ k : Fin d, k ≠ i → k ≠ j → v k = p k := fun k hki hkj ↦ by
    by_contra hvk
    have hkm1 : k = m₁ := by_contra fun hne ↦ absurd (hm₁ k hne) (by simpa [hki] using hvk)
    have hkm2 : k = m₂ := by_contra fun hne ↦ absurd (hm₂ k hne) (by simpa [hkj] using hvk)
    have hvi_a : v i = a := by simpa using hm₁ i (hkm1 ▸ hki.symm)
    have hvi_p : v i = p i := by simpa [hij] using hm₂ i (hkm2 ▸ hki.symm)
    exact ha (hvi_a.symm.trans hvi_p)
  by_cases hvi : v i = p i
  · left
    have him1 : i = m₁ := by_contra fun hne ↦ absurd (hm₁ i hne) (by simpa [hvi] using ha.symm)
    have hvj : v j = p j := by simpa [hij.symm] using hm₁ j (him1 ▸ hij.symm)
    exact funext fun k ↦
      if hki : k = i then hki ▸ hvi else if hkj : k = j then hkj ▸ hvj else hoff k hki hkj
  · right
    have him2 : i = m₂ := by_contra fun hne ↦ absurd (hm₂ i hne) (by simpa [hij] using hvi)
    have hvj : v j = b := by simpa using hm₂ j (him2 ▸ hij.symm)
    have hjm1 : j = m₁ := by_contra fun hne ↦ absurd (hm₁ j hne) (by simpa [hij.symm, hvj] using hb)
    have hvi_a : v i = a := by simpa using hm₁ i (hjm1 ▸ hij)
    exact funext fun k ↦
      if hkj : k = j then by subst hkj; simp [hvj]
      else if hki : k = i then by subst hki; simp [hkj, hvi_a]
      else by simp [hkj, hki, hoff k hki hkj]

/-- If the induced subgraph of $H(d, q)$ on `U : Finset (Fin d → Fin q)` has VC-dimension at least
`3`, then either some rectilinear line meets `U` in at least `4` vertices or `U` contains a
`4`-vertex Hamming rectangle (`IsHammingRectangle`). -/
theorem exists_line_four_or_rectangle_of_three_le_vcDim {d q : ℕ} {U : Finset (Fin d → Fin q)}
    (hvc : 3 ≤ ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim) :
    (∃ (i : Fin d) (base : Fin d → Fin q), 4 ≤ #(U ∩ hammingLine i base)) ∨
      ∃ R ⊆ U, IsHammingRectangle R := by
  obtain ⟨x, y, z, hxU, hyU, hzU, hxy, hxz, hyz, hW⟩ :=
    exists_shattered_triple_of_three_le_vcDim hvc
  have hWU :=
    Finset.insert_subset hxU (Finset.insert_subset hyU (Finset.singleton_subset_iff.mpr hzU))
  obtain ⟨u₃, hu₃U, hfilt₃⟩ :=
    (shatters_induceNeighborFamily_iff hWU).mp hW {x, y, z} Finset.Subset.rfl
  have hadj₃ : ∀ w ∈ ({x, y, z} : Finset (Fin d → Fin q)),
      (uniformHammingGraph d q).Adj u₃ w := fun w hw ↦ (Finset.mem_filter.mp (hfilt₃.symm ▸ hw)).2
  obtain ⟨u₁₂, hu₁₂U, hu₁₂x, hu₁₂y, hnu₁₂z⟩ :=
    exists_pair_witness_of_shatters_triple hxU hyU hzU hxz hyz hW
  have hu₁₂_ne : u₁₂ ≠ u₃ := fun h ↦ hnu₁₂z (h ▸ hadj₃ z (by simp))
  obtain ⟨i, a, ha, hx_eq⟩ := uniformHammingGraph_adj_iff_exists_update.mp (hadj₃ x (by simp))
  obtain ⟨j, b, hb, hy_eq⟩ := uniformHammingGraph_adj_iff_exists_update.mp (hadj₃ y (by simp))
  by_cases hij : i = j
  · subst hij
    exact Or.inl ⟨i, u₃, card_four_le_hammingLine_of_collinear_pair
      hu₃U hxU hyU hu₁₂U hxy hu₁₂_ne ha hb hx_eq hy_eq hu₁₂x hu₁₂y⟩
  · have hu₁₂_eq := (eq_or_eq_update_of_common_neighbor_diff_coords hij ha hb
      (hx_eq ▸ hu₁₂x) (hy_eq ▸ hu₁₂y)).resolve_left hu₁₂_ne
    refine Or.inr ⟨{u₃, y, x, u₁₂}, fun w hw ↦ ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    · rw [isHammingRectangle_iff]
      refine ⟨i, j, u₃, u₃ i, a, u₃ j, b, hij, ha.symm, hb.symm, ?_⟩
      have hc3 : Function.update (Function.update u₃ i a) j (u₃ j) = x := by
        rw [hx_eq]; ext k
        by_cases hkj : k = j
        · rw [hkj, Function.update_self, Function.update_of_ne (Ne.symm hij)]
        · rw [Function.update_of_ne hkj]
      simp only [Function.update_eq_self, hy_eq.symm, hc3, hu₁₂_eq]

/-- If the induced subgraph of $H(d, q)$ on `U : Finset (Fin d → Fin q)` has VC-dimension `3`, then
either some rectilinear line meets `U` in at least `4` vertices or `U` contains a `4`-vertex
Hamming rectangle. -/
theorem exists_line_four_or_rectangle_of_vcDim_eq_three {d q : ℕ} {U : Finset (Fin d → Fin q)}
    (hvc : ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim = 3) :
    (∃ (i : Fin d) (base : Fin d → Fin q), 4 ≤ #(U ∩ hammingLine i base)) ∨
      ∃ R ⊆ U, IsHammingRectangle R :=
  exists_line_four_or_rectangle_of_three_le_vcDim hvc.symm.le

/-- **Punctured `3`-cube ($Q_3^-$) obstruction**: if every rectilinear line meets
`U : Finset (Fin d → Fin q)` in at most `3` vertices and `3 ≤ vcDim`, then there exist pairwise
distinct coordinates `i₁, i₂, i₃ : Fin d`, `p ∈ U`, and `a₁ ≠ p i₁`, `a₂ ≠ p i₂`, `a₃ ≠ p i₃` such
that `p`, `update p iᵣ aᵣ`, and `update (update p iᵣ aᵣ) iₛ aₛ` (`r < s`) all belong to `U`. -/
theorem exists_puncturedSubcube_of_line_card_le_three_of_three_le_vcDim {d q : ℕ}
    {U : Finset (Fin d → Fin q)}
    (hline : ∀ (i : Fin d) (base : Fin d → Fin q), #(U ∩ hammingLine i base) ≤ 3)
    (hvc : 3 ≤ ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim) :
    ∃ (i₁ i₂ i₃ : Fin d) (p : Fin d → Fin q) (a₁ a₂ a₃ : Fin q),
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧ a₁ ≠ p i₁ ∧ a₂ ≠ p i₂ ∧ a₃ ≠ p i₃ ∧ p ∈ U ∧
      Function.update p i₁ a₁ ∈ U ∧ Function.update p i₂ a₂ ∈ U ∧ Function.update p i₃ a₃ ∈ U ∧
      Function.update (Function.update p i₁ a₁) i₂ a₂ ∈ U ∧
      Function.update (Function.update p i₁ a₁) i₃ a₃ ∈ U ∧
      Function.update (Function.update p i₂ a₂) i₃ a₃ ∈ U := by
  obtain ⟨w₁, w₂, w₃, hw₁U, hw₂U, hw₃U, hw12, hw13, hw23, hW⟩ :=
    exists_shattered_triple_of_three_le_vcDim hvc
  have hWU :=
    Finset.insert_subset hw₁U (Finset.insert_subset hw₂U (Finset.singleton_subset_iff.mpr hw₃U))
  obtain ⟨p, hpU, hfilt₃⟩ :=
    (shatters_induceNeighborFamily_iff hWU).mp hW {w₁, w₂, w₃} Finset.Subset.rfl
  have hadj_p : ∀ w ∈ ({w₁, w₂, w₃} : Finset (Fin d → Fin q)),
      (uniformHammingGraph d q).Adj p w := fun w hw ↦ (Finset.mem_filter.mp (hfilt₃.symm ▸ hw)).2
  have hset13 : ({w₁, w₃, w₂} : Finset (Fin d → Fin q)) = {w₁, w₂, w₃} := by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hset23 : ({w₂, w₃, w₁} : Finset (Fin d → Fin q)) = {w₁, w₂, w₃} := by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨u₁₂, hu₁₂U, hu₁₂_1, hu₁₂_2, hnu₁₂_3⟩ :=
    exists_pair_witness_of_shatters_triple hw₁U hw₂U hw₃U hw13 hw23 hW
  obtain ⟨u₁₃, hu₁₃U, hu₁₃_1, hu₁₃_3, hnu₁₃_2⟩ :=
    exists_pair_witness_of_shatters_triple hw₁U hw₃U hw₂U hw12 hw23.symm (hset13 ▸ hW)
  obtain ⟨u₂₃, hu₂₃U, hu₂₃_2, hu₂₃_3, hnu₂₃_1⟩ :=
    exists_pair_witness_of_shatters_triple hw₂U hw₃U hw₁U hw12.symm hw13.symm (hset23 ▸ hW)
  have hu₁₂_ne : u₁₂ ≠ p := fun h ↦ hnu₁₂_3 (h ▸ hadj_p w₃ (by simp))
  have hu₁₃_ne : u₁₃ ≠ p := fun h ↦ hnu₁₃_2 (h ▸ hadj_p w₂ (by simp))
  have hu₂₃_ne : u₂₃ ≠ p := fun h ↦ hnu₂₃_1 (h ▸ hadj_p w₁ (by simp))
  obtain ⟨i₁, a₁, ha₁, hw₁_eq⟩ := uniformHammingGraph_adj_iff_exists_update.mp (hadj_p w₁ (by simp))
  obtain ⟨i₂, a₂, ha₂, hw₂_eq⟩ := uniformHammingGraph_adj_iff_exists_update.mp (hadj_p w₂ (by simp))
  obtain ⟨i₃, a₃, ha₃, hw₃_eq⟩ := uniformHammingGraph_adj_iff_exists_update.mp (hadj_p w₃ (by simp))
  have hi12 : i₁ ≠ i₂ := fun h ↦ absurd ((card_four_le_hammingLine_of_collinear_pair
    hpU hw₁U hw₂U hu₁₂U hw12 hu₁₂_ne ha₁ (h ▸ ha₂) hw₁_eq (h ▸ hw₂_eq) hu₁₂_1 hu₁₂_2).trans
      (hline i₁ p)) (by decide)
  have hi13 : i₁ ≠ i₃ := fun h ↦ absurd ((card_four_le_hammingLine_of_collinear_pair
    hpU hw₁U hw₃U hu₁₃U hw13 hu₁₃_ne ha₁ (h ▸ ha₃) hw₁_eq (h ▸ hw₃_eq) hu₁₃_1 hu₁₃_3).trans
      (hline i₁ p)) (by decide)
  have hi23 : i₂ ≠ i₃ := fun h ↦ absurd ((card_four_le_hammingLine_of_collinear_pair
    hpU hw₂U hw₃U hu₂₃U hw23 hu₂₃_ne ha₂ (h ▸ ha₃) hw₂_eq (h ▸ hw₃_eq) hu₂₃_2 hu₂₃_3).trans
      (hline i₂ p)) (by decide)
  have hu₁₂_eq := (eq_or_eq_update_of_common_neighbor_diff_coords hi12 ha₁ ha₂
    (hw₁_eq ▸ hu₁₂_1) (hw₂_eq ▸ hu₁₂_2)).resolve_left hu₁₂_ne
  have hu₁₃_eq := (eq_or_eq_update_of_common_neighbor_diff_coords hi13 ha₁ ha₃
    (hw₁_eq ▸ hu₁₃_1) (hw₃_eq ▸ hu₁₃_3)).resolve_left hu₁₃_ne
  have hu₂₃_eq := (eq_or_eq_update_of_common_neighbor_diff_coords hi23 ha₂ ha₃
    (hw₂_eq ▸ hu₂₃_2) (hw₃_eq ▸ hu₂₃_3)).resolve_left hu₂₃_ne
  exact ⟨i₁, i₂, i₃, p, a₁, a₂, a₃, hi12, hi13, hi23, ha₁, ha₂, ha₃, hpU,
    hw₁_eq ▸ hw₁U, hw₂_eq ▸ hw₂U, hw₃_eq ▸ hw₃U,
    hu₁₂_eq ▸ hu₁₂U, hu₁₃_eq ▸ hu₁₃U, hu₂₃_eq ▸ hu₂₃U⟩

private lemma card_eq_mul_pow_of_card_inter_hammingLine_last {d q c : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (U : Finset (Fin d → Fin q))
    (hline : ∀ base : Fin d → Fin q, #(U ∩ hammingLine ⟨d - 1, by omega⟩ base) = c) :
    #U = c * q ^ (d - 1) := by
  let proj : (Fin d → Fin q) → (Fin (d - 1) → Fin q) := fun x j ↦ x ⟨j.val, by omega⟩
  have hfiber : ∀ y : Fin (d - 1) → Fin q, #(U.filter fun x ↦ proj x = y) = c := fun y ↦ by
    let base : Fin d → Fin q := fun k ↦ if hk : k.val < d - 1 then y ⟨k.val, hk⟩ else ⟨0, hq⟩
    have hEq : (U.filter fun x ↦ proj x = y) = U ∩ hammingLine ⟨d - 1, by omega⟩ base := by
      ext x; simp only [Finset.mem_filter, Finset.mem_inter, mem_hammingLine]
      refine and_congr_right fun _ ↦ ⟨fun h k hk ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
      · have hklt : k.val < d - 1 := by
          have := k.isLt; have : k.val ≠ d - 1 := fun hv ↦ hk (Fin.ext hv); omega
        simpa only [base, hklt, ↓reduceDIte] using congrFun h ⟨k.val, hklt⟩
      · have hj_ne : (⟨j.val, by omega⟩ : Fin d) ≠ ⟨d - 1, by omega⟩ := fun hv ↦ by
          have hv' : j.val = d - 1 := congrArg Fin.val hv; have := j.isLt; omega
        simpa only [proj, base, j.isLt, ↓reduceDIte] using h ⟨j.val, by omega⟩ hj_ne
    rw [hEq, hline base]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := U) (t := Finset.univ)
    fun x _ ↦ Finset.mem_univ (proj x)
  rw [hsum, Finset.sum_congr rfl fun y _ ↦ hfiber y, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul, mul_comm]

private lemma isHammingRectangle_fin_three {q : ℕ} {a₁ a₂ b₁ b₂ c : Fin q}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    IsHammingRectangle
      ({![a₁, b₁, c], ![a₁, b₂, c], ![a₂, b₁, c], ![a₂, b₂, c]} : Finset (Fin 3 → Fin q)) := by
  rw [isHammingRectangle_iff]
  refine ⟨0, 1, ![a₁, b₁, c], a₁, a₂, b₁, b₂, by decide, ha, hb, ?_⟩
  have h (a b : Fin q) :
      Function.update (Function.update (![a₁, b₁, c] : Fin 3 → Fin q) 0 a) 1 b = ![a, b, c] := by
    ext k; fin_cases k <;> rfl
  rw [h, h, h, h]

end Obstructions

/-! ### 2. Three-Coset Diagonal Set $U_d''(q)$: `q ≥ 7` Proof and `q = 6` Disproof -/

section ThreeCosetDiagonal

/-- The three-coset diagonal subset $U_d''(q) \subseteq \mathbb{Z}_q^d$, consisting for `1 ≤ d` of
all words `x : Fin d → Fin q` whose modular residue
`(x (d - 1) : ZMod q) - ∑ j : Fin (d - 1), (x j : ZMod q)` lies in `{-1, 0, 2}`, and empty when
`d = 0`. -/
def threeCosetDiagonalSet (d q : ℕ) : Finset (Fin d → Fin q) :=
  if hd : 1 ≤ d then
    Finset.univ.filter fun x ↦
      ((x ⟨d - 1, by omega⟩).val : ZMod q) -
          ∑ j : Fin (d - 1), ((x ⟨j.val, by omega⟩).val : ZMod q) ∈
        ({(-1 : ZMod q), 0, 2} : Finset (ZMod q))
  else ∅
/-- Definitional expansion of `threeCosetDiagonalSet`. -/
theorem threeCosetDiagonalSet_def (d q : ℕ) :
    threeCosetDiagonalSet d q =
      if hd : 1 ≤ d then
        Finset.univ.filter fun x ↦
          ((x ⟨d - 1, by omega⟩).val : ZMod q) -
              ∑ j : Fin (d - 1), ((x ⟨j.val, by omega⟩).val : ZMod q) ∈
            ({(-1 : ZMod q), 0, 2} : Finset (ZMod q))
      else ∅ := rfl
@[simp, grind =]
theorem mem_threeCosetDiagonalSet {d q : ℕ} {x : Fin d → Fin q} :
    x ∈ threeCosetDiagonalSet d q ↔
      ∃ hd : 1 ≤ d,
        ((x ⟨d - 1, by omega⟩).val : ZMod q) -
            ∑ j : Fin (d - 1), ((x ⟨j.val, by omega⟩).val : ZMod q) ∈
          ({(-1 : ZMod q), 0, 2} : Finset (ZMod q)) := by
  rw [threeCosetDiagonalSet_def]; split_ifs with hd <;> simp [hd]
@[simp]
theorem threeCosetDiagonalSet_zero_left (q : ℕ) : threeCosetDiagonalSet 0 q = ∅ := rfl

private def finZModEquiv {q : ℕ} (hq : 1 ≤ q) : Fin q ≃ ZMod q where
  toFun a := (a.val : ZMod q)
  invFun z := have : NeZero q := ⟨by omega⟩; ⟨z.val, ZMod.val_lt z⟩
  left_inv a := Fin.ext (ZMod.val_natCast_of_lt a.isLt)
  right_inv z := by have : NeZero q := ⟨by omega⟩; exact ZMod.natCast_zmod_val z
private def diagonalResidue {d q : ℕ} (hd : 1 ≤ d) (x : Fin d → Fin q) : ZMod q :=
  ((x ⟨d - 1, by omega⟩).val : ZMod q) - ∑ j : Fin (d - 1), ((x ⟨j.val, by omega⟩).val : ZMod q)
private def coordSign {d : ℕ} (i : Fin d) (q : ℕ) : ZMod q := if i.val = d - 1 then 1 else -1
private lemma coordSign_mul_self {d : ℕ} (i : Fin d) (q : ℕ) :
    coordSign i q * coordSign i q = 1 := by dsimp only [coordSign]; split_ifs <;> simp
private lemma coordSign_mul_sub_ne {d q : ℕ} (hq : 1 ≤ q) (i : Fin d) {a₁ a₂ c : Fin q}
    (ha : a₁ ≠ a₂) :
    coordSign i q * ((a₁.val : ZMod q) - (c.val : ZMod q)) ≠
      coordSign i q * ((a₂.val : ZMod q) - (c.val : ZMod q)) := fun hEq ↦ by
  have hsub_eq : (a₁.val : ZMod q) - (c.val : ZMod q) = (a₂.val : ZMod q) - (c.val : ZMod q) := calc
    (a₁.val : ZMod q) - (c.val : ZMod q)
      = (coordSign i q * coordSign i q) * ((a₁.val : ZMod q) - (c.val : ZMod q)) := by
          rw [coordSign_mul_self, one_mul]
    _ = coordSign i q * (coordSign i q * ((a₂.val : ZMod q) - (c.val : ZMod q))) := by
          rw [mul_assoc, hEq]
    _ = (a₂.val : ZMod q) - (c.val : ZMod q) := by rw [← mul_assoc, coordSign_mul_self, one_mul]
  exact ha ((finZModEquiv hq).injective (sub_left_inj.mp hsub_eq))
private lemma diagonalResidue_update {d q : ℕ} (hd : 1 ≤ d) (base : Fin d → Fin q)
    (i : Fin d) (a : Fin q) :
    diagonalResidue hd (Function.update base i a) =
      diagonalResidue hd base + coordSign i q * ((a.val : ZMod q) - ((base i).val : ZMod q)) := by
  dsimp only [diagonalResidue, coordSign]
  by_cases hi : i.val = d - 1
  · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext hi
    have hsum : (∑ j : Fin (d - 1), ((Function.update base i a ⟨j.val, by omega⟩).val : ZMod q)) =
        ∑ j : Fin (d - 1), ((base ⟨j.val, by omega⟩).val : ZMod q) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hj_ne : (⟨j.val, by omega⟩ : Fin d) ≠ i := fun h ↦ by
          have hv : j.val = i.val := congrArg Fin.val h; have := j.isLt; omega
        rw [Function.update_of_ne hj_ne]
    simp only [hi, ↓reduceIte, one_mul, hsum]
    rw [← hi_eq, Function.update_self, add_comm, sub_add_sub_cancel]
  · have hi_lt : i.val < d - 1 := by have := i.isLt; omega
    let j₀ : Fin (d - 1) := ⟨i.val, hi_lt⟩
    have hlast_ne : (⟨d - 1, by omega⟩ : Fin d) ≠ i := fun h ↦ hi (congrArg Fin.val h).symm
    have hsum_upd :
        (∑ j : Fin (d - 1), ((Function.update base i a ⟨j.val, by omega⟩).val : ZMod q)) =
          (a.val : ZMod q) +
            ∑ j ∈ Finset.univ.erase j₀, ((base ⟨j.val, by omega⟩).val : ZMod q) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj ↦ ?_)
      · have hj₀_eq : (⟨j₀.val, by omega⟩ : Fin d) = i := Fin.ext rfl
        rw [hj₀_eq, Function.update_self]
      · rw [Function.update_of_ne fun h ↦
          (Finset.mem_erase.mp hj).1 (Fin.ext (show j.val = i.val from congrArg Fin.val h))]
    have hsum_base := (Finset.add_sum_erase Finset.univ
      (fun j : Fin (d - 1) ↦ ((base ⟨j.val, by omega⟩).val : ZMod q)) (Finset.mem_univ j₀)).symm
    simp only [hi, ↓reduceIte, Function.update_of_ne hlast_ne, hsum_upd, hsum_base]
    rw [neg_one_mul, neg_sub, add_comm ((base i).val : ZMod q),
      sub_add_eq_sub_sub ((base ⟨d - 1, by omega⟩).val : ZMod q) _ ((base i).val : ZMod q),
      sub_add_sub_cancel, sub_add_eq_sub_sub, sub_right_comm]
private lemma intCast_ne_zmod_of_lt {a b : ℤ} {q : ℕ} (hab : a < b) (hlt : b - a < q) :
    (a : ZMod q) ≠ (b : ZMod q) := fun h ↦ by
  have := Int.le_of_dvd (by omega) ((ZMod.intCast_eq_intCast_iff_dvd_sub a b q).mp h); omega
private lemma card_cosetTriple_zmod {q : ℕ} (hq : 4 ≤ q) :
    #({(-1 : ZMod q), 0, 2} : Finset (ZMod q)) = 3 := by
  have h10 : (-1 : ZMod q) ≠ 0 := by
    simpa using intCast_ne_zmod_of_lt (q := q) (a := -1) (b := 0) (by decide) (by omega)
  have h12 : (-1 : ZMod q) ≠ 2 := by
    simpa using intCast_ne_zmod_of_lt (q := q) (a := -1) (b := 2) (by decide) (by omega)
  have h02 : (0 : ZMod q) ≠ 2 := by
    simpa using intCast_ne_zmod_of_lt (q := q) (a := 0) (b := 2) (by decide) (by omega)
  rw [Finset.card_insert_of_notMem (by simp [h10, h12]), Finset.card_pair h02]

/-- For `4 ≤ q`, every rectilinear line in $H(d, q)$ intersects `threeCosetDiagonalSet d q` in
`3` vertices. -/
theorem card_threeCosetDiagonalSet_inter_hammingLine {d q : ℕ} (hq : 4 ≤ q) (i : Fin d)
    (base : Fin d → Fin q) : #(threeCosetDiagonalSet d q ∩ hammingLine i base) = 3 := by
  have hd : 1 ≤ d := Nat.succ_le_of_lt i.pos
  have hq1 : 1 ≤ q := by omega
  let s := coordSign i q
  let r₀ := diagonalResidue hd base
  let b₀ : ZMod q := ((base i).val : ZMod q)
  let solve : ZMod q → Fin d → Fin q := fun ε ↦
    Function.update base i ((finZModEquiv hq1).symm (b₀ + s * (ε - r₀)))
  have hres_solve : ∀ ε : ZMod q, diagonalResidue hd (solve ε) = ε := fun ε ↦ by
    let a := (finZModEquiv hq1).symm (b₀ + s * (ε - r₀))
    have ha_val : (a.val : ZMod q) = b₀ + s * (ε - r₀) := (finZModEquiv hq1).apply_symm_apply _
    calc
      diagonalResidue hd (solve ε)
        = r₀ + s * ((a.val : ZMod q) - b₀) := diagonalResidue_update hd base i a
      _ = r₀ + s * (s * (ε - r₀)) := by rw [ha_val, add_sub_cancel_left]
      _ = r₀ + (s * s) * (ε - r₀) := by rw [mul_assoc]
      _ = ε := by rw [coordSign_mul_self, one_mul, add_sub_cancel]
  have hinj : Function.Injective solve := fun ε₁ ε₂ hEq ↦ by
    rw [← hres_solve ε₁, ← hres_solve ε₂, hEq]
  have hEq : threeCosetDiagonalSet d q ∩ hammingLine i base =
      ({(-1 : ZMod q), 0, 2} : Finset (ZMod q)).image solve := by
    ext y
    simp only [Finset.mem_inter, mem_threeCosetDiagonalSet, mem_hammingLine, Finset.mem_image]
    refine ⟨fun ⟨⟨_, hy_mem⟩, hyL⟩ ↦ ?_, ?_⟩
    · have hy_upd : y = Function.update base i (y i) := funext fun k ↦
        if hki : k = i then by subst hki; simp else by simp [hki, hyL k hki]
      refine ⟨diagonalResidue hd y, hy_mem, ?_⟩
      have hval : b₀ + s * (diagonalResidue hd y - r₀) = ((y i).val : ZMod q) := by
        have hupd := diagonalResidue_update hd base i (y i)
        rw [← hy_upd] at hupd
        calc
          b₀ + s * (diagonalResidue hd y - r₀)
            = b₀ + s * (s * (((y i).val : ZMod q) - b₀)) := by
                rw [hupd]; dsimp only [r₀, s, b₀]; rw [add_sub_cancel_left]
          _ = b₀ + (s * s) * (((y i).val : ZMod q) - b₀) := by rw [mul_assoc]
          _ = ((y i).val : ZMod q) := by rw [coordSign_mul_self, one_mul, add_sub_cancel]
      have hsymm : (finZModEquiv hq1).symm (b₀ + s * (diagonalResidue hd y - r₀)) = y i := by
        rw [hval]; exact (finZModEquiv hq1).symm_apply_apply (y i)
      dsimp only [solve]; rw [hsymm]; exact hy_upd.symm
    · rintro ⟨ε, hε, rfl⟩
      refine ⟨⟨hd, ?_⟩, fun k hk ↦ Function.update_of_ne hk _ base⟩
      change diagonalResidue hd (solve ε) ∈ _
      rwa [hres_solve ε]
  rw [hEq, Finset.card_image_of_injective _ hinj, card_cosetTriple_zmod hq]

/-- For `1 ≤ d` and `4 ≤ q`, `threeCosetDiagonalSet d q` has cardinality `3 * q ^ (d - 1)`. -/
theorem card_threeCosetDiagonalSet {d q : ℕ} (hd : 1 ≤ d) (hq : 4 ≤ q) :
    #(threeCosetDiagonalSet d q) = 3 * q ^ (d - 1) :=
  card_eq_mul_pow_of_card_inter_hammingLine_last hd (by omega) (threeCosetDiagonalSet d q)
    (card_threeCosetDiagonalSet_inter_hammingLine hq ⟨d - 1, by omega⟩)

private lemma int_coset_sum_diff_bounds :
    ∀ z₁₁ ∈ ({(-1 : ℤ), 0, 2} : Finset ℤ), ∀ z₁₂ ∈ ({(-1 : ℤ), 0, 2} : Finset ℤ),
    ∀ z₂₁ ∈ ({(-1 : ℤ), 0, 2} : Finset ℤ), ∀ z₂₂ ∈ ({(-1 : ℤ), 0, 2} : Finset ℤ),
      z₁₁ ≠ z₁₂ → z₁₁ ≠ z₂₁ → z₂₂ ≠ z₁₂ → z₂₂ ≠ z₂₁ →
        (z₁₁ + z₂₂) - (z₁₂ + z₂₁) ≠ 0 ∧
        -6 ≤ (z₁₁ + z₂₂) - (z₁₂ + z₂₁) ∧ (z₁₁ + z₂₂) - (z₁₂ + z₂₁) ≤ 6 := by decide

private lemma exists_int_coset_lift {q : ℕ} {e : ZMod q}
    (he : e ∈ ({(-1 : ZMod q), 0, 2} : Finset (ZMod q))) :
    ∃ z ∈ ({(-1 : ℤ), 0, 2} : Finset ℤ), (z : ZMod q) = e := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  exacts [⟨-1, by simp, by simp⟩, ⟨0, by simp, by simp⟩, ⟨2, by simp, by simp⟩]

/-- For `2 ≤ d` and `7 ≤ q`, no subset of `threeCosetDiagonalSet d q` forms a Hamming
rectangle. -/
theorem not_isHammingRectangle_of_subset_threeCosetDiagonalSet {d q : ℕ} (hd : 2 ≤ d) (hq : 7 ≤ q)
    {R : Finset (Fin d → Fin q)} (hsub : R ⊆ threeCosetDiagonalSet d q) :
    ¬ IsHammingRectangle R := by
  rw [isHammingRectangle_iff]
  rintro ⟨i, j, base, a₁, a₂, b₁, b₂, hij, ha, hb, rfl⟩
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  have hq1 : 1 ≤ q := by omega
  let u₁ := Function.update base i a₁; let u₂ := Function.update base i a₂
  let p₁₁ := Function.update u₁ j b₁; let p₁₂ := Function.update u₁ j b₂
  let p₂₁ := Function.update u₂ j b₁; let p₂₂ := Function.update u₂ j b₂
  have hmem : ∀ p ∈ ({p₁₁, p₁₂, p₂₁, p₂₂} : Finset (Fin d → Fin q)),
      diagonalResidue hd1 p ∈ ({(-1 : ZMod q), 0, 2} : Finset (ZMod q)) := fun p hp ↦
    (mem_threeCosetDiagonalSet.mp (hsub hp)).2
  have he (u : Fin d → Fin q) (hu : u j = base j) (b : Fin q) :
      diagonalResidue hd1 (Function.update u j b) =
        diagonalResidue hd1 u + coordSign j q * ((b.val : ZMod q) - ((base j).val : ZMod q)) := by
    simpa only [hu] using diagonalResidue_update hd1 u j b
  have hr_u₁ := diagonalResidue_update hd1 base i a₁
  have hr_u₂ := diagonalResidue_update hd1 base i a₂
  have he₁₁ := he u₁ (Function.update_of_ne hij.symm a₁ base) b₁
  have he₁₂ := he u₁ (Function.update_of_ne hij.symm a₁ base) b₂
  have he₂₁ := he u₂ (Function.update_of_ne hij.symm a₂ base) b₁
  have he₂₂ := he u₂ (Function.update_of_ne hij.symm a₂ base) b₂
  have hne_a := coordSign_mul_sub_ne hq1 i (c := base i) ha
  have hne_b := coordSign_mul_sub_ne hq1 j (c := base j) hb
  have h11_12 : diagonalResidue hd1 p₁₁ ≠ diagonalResidue hd1 p₁₂ := fun h ↦
    hne_b (add_left_cancel (he₁₁.symm.trans (h.trans he₁₂)))
  have h11_21 : diagonalResidue hd1 p₁₁ ≠ diagonalResidue hd1 p₂₁ := fun h ↦
    hne_a (add_left_cancel
      (hr_u₁.symm.trans ((add_right_cancel (he₁₁.symm.trans (h.trans he₂₁))).trans hr_u₂)))
  have h22_12 : diagonalResidue hd1 p₂₂ ≠ diagonalResidue hd1 p₁₂ := fun h ↦
    hne_a.symm (add_left_cancel
      (hr_u₂.symm.trans ((add_right_cancel (he₂₂.symm.trans (h.trans he₁₂))).trans hr_u₁)))
  have h22_21 : diagonalResidue hd1 p₂₂ ≠ diagonalResidue hd1 p₂₁ := fun h ↦
    hne_b.symm (add_left_cancel (he₂₂.symm.trans (h.trans he₂₁)))
  have hsum_eq : diagonalResidue hd1 p₁₁ + diagonalResidue hd1 p₂₂ =
      diagonalResidue hd1 p₁₂ + diagonalResidue hd1 p₂₁ := by
    change diagonalResidue hd1 (Function.update u₁ j b₁) +
        diagonalResidue hd1 (Function.update u₂ j b₂) =
      diagonalResidue hd1 (Function.update u₁ j b₂) +
        diagonalResidue hd1 (Function.update u₂ j b₁)
    rw [he₁₁, he₂₂, he₁₂, he₂₁]; simp only [add_assoc, add_left_comm, add_comm]
  obtain ⟨z₁₁, hz₁₁_mem, hz₁₁_eq⟩ := exists_int_coset_lift (hmem p₁₁ (by simp))
  obtain ⟨z₁₂, hz₁₂_mem, hz₁₂_eq⟩ := exists_int_coset_lift (hmem p₁₂ (by simp))
  obtain ⟨z₂₁, hz₂₁_mem, hz₂₁_eq⟩ := exists_int_coset_lift (hmem p₂₁ (by simp))
  obtain ⟨z₂₂, hz₂₂_mem, hz₂₂_eq⟩ := exists_int_coset_lift (hmem p₂₂ (by simp))
  obtain ⟨hne_int, hge_neg6, hle_6⟩ := int_coset_sum_diff_bounds
    z₁₁ hz₁₁_mem z₁₂ hz₁₂_mem z₂₁ hz₂₁_mem z₂₂ hz₂₂_mem
    (fun h ↦ h11_12 (by rw [← hz₁₁_eq, ← hz₁₂_eq, h]))
    (fun h ↦ h11_21 (by rw [← hz₁₁_eq, ← hz₂₁_eq, h]))
    (fun h ↦ h22_12 (by rw [← hz₂₂_eq, ← hz₁₂_eq, h]))
    (fun h ↦ h22_21 (by rw [← hz₂₂_eq, ← hz₂₁_eq, h]))
  have hcast_sum : (((z₁₂ + z₂₁ : ℤ) : ZMod q)) = (((z₁₁ + z₂₂ : ℤ) : ZMod q)) := by
    push_cast; rw [hz₁₂_eq, hz₂₁_eq, hz₁₁_eq, hz₂₂_eq, hsum_eq]
  have hdvd : (q : ℤ) ∣ (z₁₁ + z₂₂) - (z₁₂ + z₂₁) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (z₁₂ + z₂₁) (z₁₁ + z₂₂) q).mp hcast_sum
  rcases lt_trichotomy ((z₁₁ + z₂₂) - (z₁₂ + z₂₁)) 0 with hneg | hzero | hpos
  · have := Int.le_of_dvd (by omega) hdvd.neg_right; omega
  · exact hne_int hzero
  · have := Int.le_of_dvd hpos hdvd; omega

/-- For `2 ≤ d` and `7 ≤ q`, the induced subgraph of $H(d, q)$ on `threeCosetDiagonalSet d q`
has exact VC-dimension `2`. -/
theorem vcDim_induce_threeCosetDiagonalSet {d q : ℕ} (hd : 2 ≤ d) (hq : 7 ≤ q) :
    ((uniformHammingGraph d q).induce
      (threeCosetDiagonalSet d q : Set (Fin d → Fin q))).vcDim = 2 := by
  have hlt : ((uniformHammingGraph d q).induce
      (threeCosetDiagonalSet d q : Set (Fin d → Fin q))).vcDim < 3 := by
    by_contra hge; push Not at hge
    rcases exists_line_four_or_rectangle_of_three_le_vcDim hge with ⟨i, base, h4⟩ | ⟨R, hRsub, hR⟩
    · rw [card_threeCosetDiagonalSet_inter_hammingLine (by omega) i base] at h4; omega
    · exact not_isHammingRectangle_of_subset_threeCosetDiagonalSet hd hq hRsub hR
  let i₀ : Fin d := ⟨0, by omega⟩; let base₀ : Fin d → Fin q := fun _ ↦ ⟨0, by omega⟩
  have hcol : 3 ≤ #(threeCosetDiagonalSet d q ∩ hammingLine i₀ base₀) := by
    rw [card_threeCosetDiagonalSet_inter_hammingLine (by omega) i₀ base₀]
  have hoff : ∃ u₀ ∈ threeCosetDiagonalSet d q, u₀ ∉ hammingLine i₀ base₀ := by
    by_contra hall; push Not at hall
    have hle := (Finset.card_le_card hall).trans_eq (card_hammingLine i₀ base₀)
    rw [card_threeCosetDiagonalSet (by omega) (by omega)] at hle
    have hpow : q ≤ q ^ (d - 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_sub_one_of_lt hd)
    omega
  have hge := two_le_vcDim_induce_of_three_collinear_and_off_line hcol hoff
  omega

private lemma mem36 {x : Fin 3 → Fin 6}
    (h : ((x 2).val : ZMod 6) - (((x 0).val : ZMod 6) + ((x 1).val : ZMod 6)) ∈
      ({(-1 : ZMod 6), 0, 2} : Finset (ZMod 6))) : x ∈ threeCosetDiagonalSet 3 6 := by
  rw [mem_threeCosetDiagonalSet]; exact ⟨by decide, by simpa [Fin.sum_univ_two] using h⟩
private lemma adj36 {u v : Fin 3 → Fin 6} (h : hammingDist u v = 1) :
    (uniformHammingGraph 3 6).Adj u v := uniformHammingGraph_adj_iff_hammingDist_eq_one.mpr h
private lemma nadj36 {u v : Fin 3 → Fin 6} (h : hammingDist u v ≠ 1) :
    ¬ (uniformHammingGraph 3 6).Adj u v := mt uniformHammingGraph_adj_iff_hammingDist_eq_one.mp h

/-- At `d = 3, q = 6`, the `4`-element set `{(0, 1, 0), (0, 4, 0), (3, 1, 0), (3, 4, 0)}` is
contained in `threeCosetDiagonalSet 3 6` and forms a Hamming rectangle. -/
theorem exists_rectangle_subset_threeCosetDiagonalSet_three_six :
    ({![0, 1, 0], ![0, 4, 0], ![3, 1, 0], ![3, 4, 0]} : Finset (Fin 3 → Fin 6)) ⊆
        threeCosetDiagonalSet 3 6 ∧
      IsHammingRectangle
        ({![0, 1, 0], ![0, 4, 0], ![3, 1, 0], ![3, 4, 0]} : Finset (Fin 3 → Fin 6)) := by
  refine ⟨fun x hx ↦ ?_, isHammingRectangle_fin_three (by decide) (by decide)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact mem36 (by decide)

/-- At `d = 3, q = 6`, the induced subgraph of $H(3, 6)$ on `threeCosetDiagonalSet 3 6` has
VC-dimension `3` rather than `2`. -/
theorem vcDim_induce_threeCosetDiagonalSet_three_six :
    ((uniformHammingGraph 3 6).induce
      (threeCosetDiagonalSet 3 6 : Set (Fin 3 → Fin 6))).vcDim = 3 := by
  apply le_antisymm (vcDim_induce_uniformHammingGraph_le_three 3 6 _)
  exact three_le_vcDim_induce_of_witnesses
    (x := ![2, 4, 2]) (y := ![5, 1, 2]) (z := ![5, 4, 5])
    (u₀ := ![0, 3, 3]) (ux := ![2, 4, 0]) (uy := ![1, 1, 2]) (uz := ![1, 4, 5])
    (uxy := ![2, 1, 2]) (uxz := ![2, 4, 5]) (uyz := ![5, 1, 5]) (u₃ := ![5, 4, 2])
    (mem36 (by decide)) (mem36 (by decide)) (mem36 (by decide))
    (fun h ↦ by have := congrFun h 0; revert this; decide)
    (fun h ↦ by have := congrFun h 0; revert this; decide)
    (fun h ↦ by have := congrFun h 1; revert this; decide)
    (mem36 (by decide)) (mem36 (by decide)) (mem36 (by decide)) (mem36 (by decide))
    (mem36 (by decide)) (mem36 (by decide)) (mem36 (by decide)) (mem36 (by decide))
    (nadj36 (by decide)) (nadj36 (by decide)) (nadj36 (by decide)) (adj36 (by decide))
    (nadj36 (by decide)) (nadj36 (by decide)) (nadj36 (by decide)) (adj36 (by decide))
    (nadj36 (by decide)) (nadj36 (by decide)) (nadj36 (by decide)) (adj36 (by decide))
    (adj36 (by decide)) (adj36 (by decide)) (nadj36 (by decide)) (adj36 (by decide))
    (nadj36 (by decide)) (adj36 (by decide)) (nadj36 (by decide)) (adj36 (by decide))
    (adj36 (by decide)) (adj36 (by decide)) (adj36 (by decide)) (adj36 (by decide))

end ThreeCosetDiagonal

/-! ### 3. Quadratic $(\mathbb{Z}_2 \times \mathbb{Z}_3)^d$ Set (`sixAryQuadraticSet`) at `q = 6` -/

section SixAryQuadratic

/-- The asymmetric ternary interaction kernel `ψ : Fin 3 → Fin 3 → ZMod 2` with truth table
`[[1, 1, 0], [0, 1, 0], [0, 0, 0]]`. -/
def sixAryPsi (a b : Fin 3) : ZMod 2 :=
  if (a = 0 ∧ b ≠ 2) ∨ (a = 1 ∧ b = 1) then 1 else 0
/-- Definitional expansion of `sixAryPsi`. -/
theorem sixAryPsi_def (a b : Fin 3) :
    sixAryPsi a b = if (a = 0 ∧ b ≠ 2) ∨ (a = 1 ∧ b = 1) then 1 else 0 := rfl

/-- The `6`-ary quadratic subset of `Fin d → Fin 6`, consisting of all words `x` whose parity sum
`∑ k, ((x k % 2 : ℕ) : ZMod 2)` equals the sum over ordered coordinate pairs `p.1 < p.2` of
`sixAryPsi (x p.1 / 2) (x p.2 / 2)`. -/
def sixAryQuadraticSet (d : ℕ) : Finset (Fin d → Fin 6) :=
  Finset.univ.filter fun x ↦
    (∑ k : Fin d, (((x k).val % 2 : ℕ) : ZMod 2)) =
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
        sixAryPsi ⟨(x p.1).val / 2, by omega⟩ ⟨(x p.2).val / 2, by omega⟩
/-- Definitional expansion of `sixAryQuadraticSet`. -/
theorem sixAryQuadraticSet_def (d : ℕ) :
    sixAryQuadraticSet d =
      Finset.univ.filter fun x ↦
        (∑ k : Fin d, (((x k).val % 2 : ℕ) : ZMod 2)) =
          ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            sixAryPsi ⟨(x p.1).val / 2, by omega⟩ ⟨(x p.2).val / 2, by omega⟩ := rfl
@[simp, grind =]
theorem mem_sixAryQuadraticSet {d : ℕ} {x : Fin d → Fin 6} :
    x ∈ sixAryQuadraticSet d ↔
      (∑ k : Fin d, (((x k).val % 2 : ℕ) : ZMod 2)) =
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
          sixAryPsi ⟨(x p.1).val / 2, by omega⟩ ⟨(x p.2).val / 2, by omega⟩ := by
  simp [sixAryQuadraticSet_def]

private def mkSix (t : Fin 3) (b : ZMod 2) : Fin 6 :=
  ⟨2 * t.val + b.val, by have := t.isLt; have := ZMod.val_lt b; omega⟩
private lemma mkSix_div_two (t : Fin 3) (b : ZMod 2) : (mkSix t b).val / 2 = t.val := by
  have := ZMod.val_lt b; dsimp only [mkSix]; omega
private lemma mkSix_mod_two (t : Fin 3) (b : ZMod 2) :
    (((mkSix t b).val % 2 : ℕ) : ZMod 2) = b := by
  have hmod : (mkSix t b).val % 2 = b.val := by have := ZMod.val_lt b; dsimp only [mkSix]; omega
  rw [hmod, ZMod.natCast_zmod_val]
private lemma mkSix_eta (a : Fin 6) :
    mkSix ⟨a.val / 2, by omega⟩ (((a.val % 2 : ℕ) : ZMod 2)) = a := by
  apply Fin.ext; dsimp only [mkSix]; rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))]; omega

/-- Every rectilinear line in $H(d, 6)$ intersects `sixAryQuadraticSet d` in `3` vertices. -/
theorem card_sixAryQuadraticSet_inter_hammingLine {d : ℕ} (i : Fin d) (base : Fin d → Fin 6) :
    #(sixAryQuadraticSet d ∩ hammingLine i base) = 3 := by
  let pairs := (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 < p.2
  let rhsAt : Fin 3 → ZMod 2 := fun t ↦ ∑ p ∈ pairs, sixAryPsi
    ⟨(Function.update base i (mkSix t 0) p.1).val / 2, by omega⟩
    ⟨(Function.update base i (mkSix t 0) p.2).val / 2, by omega⟩
  let restLhs : ZMod 2 := ∑ k ∈ Finset.univ.erase i, (((base k).val % 2 : ℕ) : ZMod 2)
  let solve : Fin 3 → Fin d → Fin 6 := fun t ↦
    Function.update base i (mkSix t (rhsAt t - restLhs))
  have hrhs_indep : ∀ (t : Fin 3) (b : ZMod 2),
      (∑ p ∈ pairs, sixAryPsi ⟨(Function.update base i (mkSix t b) p.1).val / 2, by omega⟩
        ⟨(Function.update base i (mkSix t b) p.2).val / 2, by omega⟩) = rhsAt t := fun t b ↦ by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hdiv (k : Fin d) : (Function.update base i (mkSix t b) k).val / 2 =
        (Function.update base i (mkSix t 0) k).val / 2 :=
      if hki : k = i then by subst hki; simp [mkSix_div_two] else by simp [hki]
    exact congrArg₂ sixAryPsi (Fin.ext (hdiv p.1)) (Fin.ext (hdiv p.2))
  have hlhs_upd : ∀ (t : Fin 3) (b : ZMod 2),
      (∑ k : Fin d, (((Function.update base i (mkSix t b) k).val % 2 : ℕ) : ZMod 2)) =
        b + restLhs := fun t b ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact congrArg₂ (· + ·) (by rw [Function.update_self, mkSix_mod_two])
      (Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  have hinj : Function.Injective solve := fun t₁ t₂ hEq ↦ by
    have hdiv := congrArg (fun a : Fin 6 ↦ a.val / 2)
      (by simpa only [solve, Function.update_self] using congrFun hEq i)
    rw [mkSix_div_two, mkSix_div_two] at hdiv; exact Fin.ext hdiv
  have hEq : sixAryQuadraticSet d ∩ hammingLine i base =
      (Finset.univ : Finset (Fin 3)).image solve := by
    ext y
    simp only [Finset.mem_inter, mem_sixAryQuadraticSet, mem_hammingLine, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨hyQ, hyL⟩ ↦ ?_, ?_⟩
    · have hy_upd : y = Function.update base i (y i) := funext fun k ↦
        if hki : k = i then by subst hki; simp else by simp [hki, hyL k hki]
      let t : Fin 3 := ⟨(y i).val / 2, by omega⟩
      let b : ZMod 2 := (((y i).val % 2 : ℕ) : ZMod 2)
      have hy_mk : y = Function.update base i (mkSix t b) := by rw [mkSix_eta (y i)]; exact hy_upd
      have hyQ' : Function.update base i (mkSix t b) ∈ sixAryQuadraticSet d :=
        hy_mk ▸ mem_sixAryQuadraticSet.mpr hyQ
      have h_eq : b + restLhs = rhsAt t := by
        rw [← hlhs_upd t b, ← hrhs_indep t b]; exact mem_sixAryQuadraticSet.mp hyQ'
      exact ⟨t, by dsimp only [solve]; rw [← eq_sub_iff_add_eq.mpr h_eq]; exact hy_mk.symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨?_, fun k hk ↦ Function.update_of_ne hk _ base⟩
      rw [hlhs_upd t (rhsAt t - restLhs), hrhs_indep t (rhsAt t - restLhs), sub_add_cancel]
  rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ d`, `sixAryQuadraticSet d` has cardinality `3 * 6 ^ (d - 1)`. -/
theorem card_sixAryQuadraticSet {d : ℕ} (hd : 1 ≤ d) :
    #(sixAryQuadraticSet d) = 3 * 6 ^ (d - 1) :=
  card_eq_mul_pow_of_card_inter_hammingLine_last hd (by decide) (sixAryQuadraticSet d)
    (card_sixAryQuadraticSet_inter_hammingLine ⟨d - 1, by omega⟩)

private lemma zmod_two_add_self (z : ZMod 2) : z + z = 0 := by fin_cases z <;> decide

private lemma zmod_two_quad_cancel {a b c e : ZMod 2}
    (h : (a = b ∧ c = e) ∨ (a = c ∧ b = e)) : a + b + c + e = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [zmod_two_add_self, zero_add, zmod_two_add_self]
  · rw [add_assoc (a + b) a b, zmod_two_add_self]
private lemma div_two_ne_of_mem_sixAryQuadraticSet_update {d : ℕ} {p : Fin d → Fin 6}
    {i : Fin d} {a : Fin 6} (ha : a ≠ p i)
    (hp : p ∈ sixAryQuadraticSet d) (hupd : Function.update p i a ∈ sixAryQuadraticSet d) :
    (⟨(p i).val / 2, by omega⟩ : Fin 3) ≠ ⟨a.val / 2, by omega⟩ := by
  intro hEq
  have hdiv_i : (p i).val / 2 = a.val / 2 := congrArg Fin.val hEq
  have hdiv_all (k : Fin d) : (Function.update p i a k).val / 2 = (p k).val / 2 :=
    if hki : k = i then by subst hki; simp [hdiv_i] else by simp [hki]
  have hrhs : (∑ q ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun q ↦ q.1 < q.2),
        sixAryPsi ⟨(Function.update p i a q.1).val / 2, by omega⟩
          ⟨(Function.update p i a q.2).val / 2, by omega⟩) =
      ∑ q ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun q ↦ q.1 < q.2),
        sixAryPsi ⟨(p q.1).val / 2, by omega⟩ ⟨(p q.2).val / 2, by omega⟩ :=
    Finset.sum_congr rfl fun q _ ↦
      congrArg₂ sixAryPsi (Fin.ext (hdiv_all q.1)) (Fin.ext (hdiv_all q.2))
  have hlhs_eq :=
    (mem_sixAryQuadraticSet.mp hupd).trans (hrhs.trans (mem_sixAryQuadraticSet.mp hp).symm)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ (((p k).val % 2 : ℕ) : ZMod 2))
      (Finset.mem_univ i)] at hlhs_eq
  have hrest : (∑ k ∈ Finset.univ.erase i, (((Function.update p i a k).val % 2 : ℕ) : ZMod 2)) =
      ∑ k ∈ Finset.univ.erase i, (((p k).val % 2 : ℕ) : ZMod 2) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Function.update_self] at hlhs_eq
  have hv := congrArg ZMod.val (add_right_cancel hlhs_eq)
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide)),
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))] at hv
  exact ha (Fin.ext (by omega))
private def psiRect (u₀ u₁ v₀ v₁ : Fin 3) : ZMod 2 :=
  sixAryPsi u₀ v₀ + sixAryPsi u₁ v₀ + sixAryPsi u₀ v₁ + sixAryPsi u₁ v₁
private lemma not_all_psiRect_zero :
    ∀ u₀ u₁ v₀ v₁ w₀ w₁ : Fin 3, u₀ ≠ u₁ → v₀ ≠ v₁ → w₀ ≠ w₁ →
      ¬ (psiRect u₀ u₁ v₀ v₁ = 0 ∧ psiRect u₀ u₁ w₀ w₁ = 0 ∧ psiRect v₀ v₁ w₀ w₁ = 0) := by
  intro u₀ u₁; fin_cases u₀ <;> fin_cases u₁ <;> decide
private lemma sixAryPsi_quad_sum_eq_zero {d : ℕ} {p : Fin d → Fin 6} {i j : Fin d}
    (hij : i < j) {a b : Fin 6}
    (hp₀₀ : p ∈ sixAryQuadraticSet d) (hp₁₀ : Function.update p i a ∈ sixAryQuadraticSet d)
    (hp₀₁ : Function.update p j b ∈ sixAryQuadraticSet d)
    (hp₁₁ : Function.update (Function.update p i a) j b ∈ sixAryQuadraticSet d) :
    psiRect ⟨(p i).val / 2, by omega⟩ ⟨a.val / 2, by omega⟩
      ⟨(p j).val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ = 0 := by
  have hne : i ≠ j := ne_of_lt hij
  let p₀₀ := p; let p₁₀ := Function.update p i a
  let p₀₁ := Function.update p j b; let p₁₁ := Function.update (Function.update p i a) j b
  let pairs := (Finset.univ : Finset (Fin d × Fin d)).filter fun q ↦ q.1 < q.2
  have hlhs_zero : (∑ k : Fin d, (((p₀₀ k).val % 2 : ℕ) : ZMod 2)) +
      (∑ k : Fin d, (((p₁₀ k).val % 2 : ℕ) : ZMod 2)) +
      (∑ k : Fin d, (((p₀₁ k).val % 2 : ℕ) : ZMod 2)) +
      (∑ k : Fin d, (((p₁₁ k).val % 2 : ℕ) : ZMod 2)) = 0 := by
    simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun k _ ↦ zmod_two_quad_cancel ?_
    by_cases hki : k = i
    · subst hki; right; simp [p₀₀, p₁₀, p₀₁, p₁₁, hne]
    · left
      by_cases hkj : k = j
      · subst hkj; simp [p₀₀, p₁₀, p₀₁, p₁₁, hki]
      · simp [p₀₀, p₁₀, p₀₁, p₁₁, hki, hkj]
  let term : Fin d × Fin d → (Fin d → Fin 6) → ZMod 2 := fun q x ↦
    sixAryPsi ⟨(x q.1).val / 2, by omega⟩ ⟨(x q.2).val / 2, by omega⟩
  have hmem_ij : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hrhs_eq : (∑ q ∈ pairs, term q p₀₀) + (∑ q ∈ pairs, term q p₁₀) +
      (∑ q ∈ pairs, term q p₀₁) + (∑ q ∈ pairs, term q p₁₁) =
      psiRect ⟨(p i).val / 2, by omega⟩ ⟨a.val / 2, by omega⟩
        ⟨(p j).val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ := by
    simp_rw [← Finset.sum_add_distrib]; rw [← Finset.add_sum_erase _ _ hmem_ij]
    have hrest : ∑ q ∈ pairs.erase (i, j),
        (term q p₀₀ + term q p₁₀ + term q p₀₁ + term q p₁₁) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp hq
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq_mem).2
        refine zmod_two_quad_cancel ?_
        by_cases hi_in : q.1 = i ∨ q.2 = i
        · have hj_out : q.1 ≠ j ∧ q.2 ≠ j := ⟨fun h1 ↦ by
            rcases hi_in with h1i | h2i
            · exact hne (h1i.symm.trans h1)
            · exact lt_asymm hij (h1 ▸ h2i ▸ hq_lt), fun h2 ↦ by
            rcases hi_in with h1i | h2i
            · exact hq_ne (Prod.ext h1i h2)
            · exact hne (h2i.symm.trans h2)⟩
          exact Or.inr ⟨by simp [term, p₀₀, p₀₁, hj_out.1, hj_out.2],
            by simp [term, p₁₀, p₁₁, hj_out.1, hj_out.2]⟩
        · push Not at hi_in
          have h1 : p₀₁ q.1 = p₁₁ q.1 := by by_cases h1j : q.1 = j <;> simp [p₀₁, p₁₁, h1j, hi_in.1]
          have h2 : p₀₁ q.2 = p₁₁ q.2 := by by_cases h2j : q.2 = j <;> simp [p₀₁, p₁₁, h2j, hi_in.2]
          exact Or.inl ⟨by simp [term, p₀₀, p₁₀, hi_in.1, hi_in.2], by simp [term, h1, h2]⟩
    rw [hrest, add_zero]
    simp [term, psiRect, p₀₀, p₁₀, p₀₁, p₁₁, hne, hne.symm]
  rw [← hrhs_eq, ← mem_sixAryQuadraticSet.mp hp₀₀, ← mem_sixAryQuadraticSet.mp hp₁₀,
    ← mem_sixAryQuadraticSet.mp hp₀₁, ← mem_sixAryQuadraticSet.mp hp₁₁]
  exact hlhs_zero

private def HasPuncturedSubcube {d q : ℕ} (U : Finset (Fin d → Fin q))
    (i₁ i₂ i₃ : Fin d) (p : Fin d → Fin q) (a₁ a₂ a₃ : Fin q) : Prop :=
  a₁ ≠ p i₁ ∧ a₂ ≠ p i₂ ∧ a₃ ≠ p i₃ ∧ p ∈ U ∧
  Function.update p i₁ a₁ ∈ U ∧ Function.update p i₂ a₂ ∈ U ∧ Function.update p i₃ a₃ ∈ U ∧
  Function.update (Function.update p i₁ a₁) i₂ a₂ ∈ U ∧
  Function.update (Function.update p i₁ a₁) i₃ a₃ ∈ U ∧
  Function.update (Function.update p i₂ a₂) i₃ a₃ ∈ U
private lemma hasPuncturedSubcube_swap12 {d q : ℕ} {U : Finset (Fin d → Fin q)}
    {i₁ i₂ i₃ : Fin d} {p : Fin d → Fin q} {a₁ a₂ a₃ : Fin q} (h12 : i₁ ≠ i₂)
    (h : HasPuncturedSubcube U i₁ i₂ i₃ p a₁ a₂ a₃) :
    HasPuncturedSubcube U i₂ i₁ i₃ p a₂ a₁ a₃ := by
  obtain ⟨ha₁, ha₂, ha₃, hp, h1, h2, h3, h12u, h13u, h23u⟩ := h
  exact ⟨ha₂, ha₁, ha₃, hp, h2, h1, h3, Function.update_comm h12 a₁ a₂ p ▸ h12u, h23u, h13u⟩
private lemma hasPuncturedSubcube_swap23 {d q : ℕ} {U : Finset (Fin d → Fin q)}
    {i₁ i₂ i₃ : Fin d} {p : Fin d → Fin q} {a₁ a₂ a₃ : Fin q} (h23 : i₂ ≠ i₃)
    (h : HasPuncturedSubcube U i₁ i₂ i₃ p a₁ a₂ a₃) :
    HasPuncturedSubcube U i₁ i₃ i₂ p a₁ a₃ a₂ := by
  obtain ⟨ha₁, ha₂, ha₃, hp, h1, h2, h3, h12u, h13u, h23u⟩ := h
  exact ⟨ha₁, ha₃, ha₂, hp, h1, h3, h2, h13u, h12u, Function.update_comm h23 a₂ a₃ p ▸ h23u⟩
private lemma exists_ordered_hasPuncturedSubcube {d q : ℕ} {U : Finset (Fin d → Fin q)}
    {i₁ i₂ i₃ : Fin d} {p : Fin d → Fin q} {a₁ a₂ a₃ : Fin q}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (h : HasPuncturedSubcube U i₁ i₂ i₃ p a₁ a₂ a₃) :
    ∃ (j₁ j₂ j₃ : Fin d) (v₁ v₂ v₃ : Fin q),
      j₁ < j₂ ∧ j₂ < j₃ ∧ HasPuncturedSubcube U j₁ j₂ j₃ p v₁ v₂ v₃ := by
  suffices hstep : ∀ (x y z : Fin d) (vx vy vz : Fin q),
      x < y → x ≠ z → y ≠ z → HasPuncturedSubcube U x y z p vx vy vz →
        ∃ (j₁ j₂ j₃ : Fin d) (v₁ v₂ v₃ : Fin q),
          j₁ < j₂ ∧ j₂ < j₃ ∧ HasPuncturedSubcube U j₁ j₂ j₃ p v₁ v₂ v₃ by
    rcases lt_or_gt_of_ne h12 with hlt | hgt
    · exact hstep i₁ i₂ i₃ a₁ a₂ a₃ hlt h13 h23 h
    · exact hstep i₂ i₁ i₃ a₂ a₁ a₃ hgt h23 h13 (hasPuncturedSubcube_swap12 h12 h)
  intro x y z vx vy vz hxy hxz hyz hxyz
  rcases lt_or_gt_of_ne hyz with hyz_lt | hzy_lt
  · exact ⟨x, y, z, vx, vy, vz, hxy, hyz_lt, hxyz⟩
  · rcases lt_or_gt_of_ne hxz with hxz_lt | hzx_lt
    · exact ⟨x, z, y, vx, vz, vy, hxz_lt, hzy_lt, hasPuncturedSubcube_swap23 hyz hxyz⟩
    · exact ⟨z, x, y, vz, vx, vy, hzx_lt, hxy,
        hasPuncturedSubcube_swap12 hxz (hasPuncturedSubcube_swap23 hyz hxyz)⟩

/-- For every `3 ≤ d`, the induced subgraph of $H(d, 6)$ on `sixAryQuadraticSet d` has exact
VC-dimension `2`. -/
theorem vcDim_induce_sixAryQuadraticSet {d : ℕ} (hd : 3 ≤ d) :
    ((uniformHammingGraph d 6).induce
      (sixAryQuadraticSet d : Set (Fin d → Fin 6))).vcDim = 2 := by
  have hlt : ((uniformHammingGraph d 6).induce
      (sixAryQuadraticSet d : Set (Fin d → Fin 6))).vcDim < 3 := by
    by_contra hge; push Not at hge
    obtain ⟨i₁, i₂, i₃, p, a₁, a₂, a₃, h12, h13, h23, ha₁, ha₂, ha₃, hp, h1, h2, h3,
      h12u, h13u, h23u⟩ :=
      exists_puncturedSubcube_of_line_card_le_three_of_three_le_vcDim
        (fun i base ↦ (card_sixAryQuadraticSet_inter_hammingLine i base).le) hge
    obtain ⟨j₁, j₂, j₃, v₁, v₂, v₃, hj12, hj23,
      hv₁, hv₂, hv₃, hp', hv1_mem, hv2_mem, hv3_mem, hv12_mem, hv13_mem, hv23_mem⟩ :=
      exists_ordered_hasPuncturedSubcube h12 h13 h23
        ⟨ha₁, ha₂, ha₃, hp, h1, h2, h3, h12u, h13u, h23u⟩
    exact not_all_psiRect_zero _ _ _ _ _ _
      (div_two_ne_of_mem_sixAryQuadraticSet_update hv₁ hp' hv1_mem)
      (div_two_ne_of_mem_sixAryQuadraticSet_update hv₂ hp' hv2_mem)
      (div_two_ne_of_mem_sixAryQuadraticSet_update hv₃ hp' hv3_mem)
      ⟨sixAryPsi_quad_sum_eq_zero hj12 hp' hv1_mem hv2_mem hv12_mem,
       sixAryPsi_quad_sum_eq_zero (hj12.trans hj23) hp' hv1_mem hv3_mem hv13_mem,
       sixAryPsi_quad_sum_eq_zero hj23 hp' hv2_mem hv3_mem hv23_mem⟩
  let i₀ : Fin d := ⟨0, Nat.zero_lt_of_lt hd⟩; let base₀ : Fin d → Fin 6 := fun _ ↦ 0
  have hcol : 3 ≤ #(sixAryQuadraticSet d ∩ hammingLine i₀ base₀) := by
    rw [card_sixAryQuadraticSet_inter_hammingLine i₀ base₀]
  have hoff : ∃ u₀ ∈ sixAryQuadraticSet d, u₀ ∉ hammingLine i₀ base₀ := by
    by_contra hall; push Not at hall
    have hle := (Finset.card_le_card hall).trans_eq (card_hammingLine i₀ base₀)
    rw [card_sixAryQuadraticSet (by omega)] at hle
    have hpow : 36 ≤ 6 ^ (d - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 6) (by omega : 2 ≤ d - 1)
    omega
  have hge := two_le_vcDim_induce_of_three_collinear_and_off_line hcol hoff
  omega

private lemma filter_lt_fin_three_pairs :
    ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp

private lemma mem_sixAryQuadraticSet_three_of_eq {x : Fin 3 → Fin 6}
    (h : (((x 0).val % 2 : ℕ) : ZMod 2) + (((x 1).val % 2 : ℕ) : ZMod 2) +
          (((x 2).val % 2 : ℕ) : ZMod 2) =
        sixAryPsi ⟨(x 0).val / 2, by omega⟩ ⟨(x 1).val / 2, by omega⟩ +
          sixAryPsi ⟨(x 0).val / 2, by omega⟩ ⟨(x 2).val / 2, by omega⟩ +
          sixAryPsi ⟨(x 1).val / 2, by omega⟩ ⟨(x 2).val / 2, by omega⟩) :
    x ∈ sixAryQuadraticSet 3 := by
  rw [mem_sixAryQuadraticSet, Fin.sum_univ_three, filter_lt_fin_three_pairs,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc]
  exact h

/-- Although `sixAryQuadraticSet 3` has induced VC-dimension `2`, it contains the `4`-vertex
Hamming rectangle `{(0, 2, 0), (0, 5, 0), (3, 2, 0), (3, 5, 0)}`, showing that the rectangle
obstruction for `vcDim = 3` is not reversible. -/
theorem exists_rectangle_subset_sixAryQuadraticSet_three :
    ({![0, 2, 0], ![0, 5, 0], ![3, 2, 0], ![3, 5, 0]} : Finset (Fin 3 → Fin 6)) ⊆
        sixAryQuadraticSet 3 ∧
      IsHammingRectangle
        ({![0, 2, 0], ![0, 5, 0], ![3, 2, 0], ![3, 5, 0]} : Finset (Fin 3 → Fin 6)) := by
  refine ⟨fun x hx ↦ ?_, isHammingRectangle_fin_three (by decide) (by decide)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact mem_sixAryQuadraticSet_three_of_eq (by decide)

end SixAryQuadratic

/-! ### 4. Sharp `3 * q ^ (d - 1)` Existence Theorems and Intended-Domain Benchmarks -/

section MainExistenceAndBenchmarks

/-- Given natural numbers `3 ≤ d` and `6 ≤ q`, there exists a vertex subset `U` of $H(d, q)$ of
cardinality `3 * q ^ (d - 1)` whose induced subgraph has exact VC-dimension `2`. -/
theorem exists_subset_card_three_mul_pow_vcDim_eq_two {d q : ℕ} (hd : 3 ≤ d) (hq : 6 ≤ q) :
    ∃ U : Finset (Fin d → Fin q),
      #U = 3 * q ^ (d - 1) ∧
        ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim = 2 := by
  by_cases hq6 : q = 6
  · subst hq6
    exact ⟨sixAryQuadraticSet d, card_sixAryQuadraticSet (by omega),
      vcDim_induce_sixAryQuadraticSet hd⟩
  · exact ⟨threeCosetDiagonalSet d q, card_threeCosetDiagonalSet (by omega) (by omega),
      vcDim_induce_threeCosetDiagonalSet (by omega) (by omega)⟩

/-- Whenever `(d = 2 ∧ 3 ≤ q)` or `(3 ≤ d ∧ 6 ≤ q)`, there exists a vertex subset `U` of $H(d, q)$
of cardinality `3 * q ^ (d - 1)` whose induced subgraph has exact VC-dimension `2`. -/
theorem exists_subset_card_three_mul_pow_vcDim_eq_two_iff_regime_pos {d q : ℕ}
    (h : (d = 2 ∧ 3 ≤ q) ∨ (3 ≤ d ∧ 6 ≤ q)) :
    ∃ U : Finset (Fin d → Fin q),
      #U = 3 * q ^ (d - 1) ∧
        ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim = 2 := by
  rcases h with ⟨rfl, hq⟩ | ⟨hd, hq⟩
  · exact ⟨threeBandSet q, by simpa using card_threeBandSet hq, vcDim_induce_threeBandSet_eq_two hq⟩
  · exact exists_subset_card_three_mul_pow_vcDim_eq_two hd hq

/-- Whenever `(d = 2 ∧ 3 ≤ q)` or `(3 ≤ d ∧ 6 ≤ q)`, there exists a vertex subset `U` of $H(d, q)$
of cardinality `3 * q ^ (d - 1)` whose induced subgraph has VC-dimension at most `2`. -/
theorem exists_subset_card_three_mul_pow_vcDim_le_two {d q : ℕ}
    (h : (d = 2 ∧ 3 ≤ q) ∨ (3 ≤ d ∧ 6 ≤ q)) :
    ∃ U : Finset (Fin d → Fin q),
      #U = 3 * q ^ (d - 1) ∧
        ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim ≤ 2 := by
  obtain ⟨U, hcard, hvc⟩ := exists_subset_card_three_mul_pow_vcDim_eq_two_iff_regime_pos h
  exact ⟨U, hcard, hvc.le⟩

/-- Intended-domain benchmark at `d = 3, q = 6`: `sixAryQuadraticSet 3` has cardinality
`108 = 3 * 6 ^ 2` and exact induced VC-dimension `2`. -/
theorem card_sixAryQuadraticSet_three_and_vcDim :
    #(sixAryQuadraticSet 3) = 108 ∧
      ((uniformHammingGraph 3 6).induce
        (sixAryQuadraticSet 3 : Set (Fin 3 → Fin 6))).vcDim = 2 :=
  ⟨by rw [card_sixAryQuadraticSet (by decide)]; decide,
    vcDim_induce_sixAryQuadraticSet (by decide)⟩

/-- Intended-domain benchmark at `d = 3, q = 7`: `threeCosetDiagonalSet 3 7` has cardinality
`147 = 3 * 7 ^ 2` and exact induced VC-dimension `2`. -/
theorem card_threeCosetDiagonalSet_three_seven_and_vcDim :
    #(threeCosetDiagonalSet 3 7) = 147 ∧
      ((uniformHammingGraph 3 7).induce
        (threeCosetDiagonalSet 3 7 : Set (Fin 3 → Fin 7))).vcDim = 2 :=
  ⟨by rw [card_threeCosetDiagonalSet (by decide) (by decide)]; decide,
    vcDim_induce_threeCosetDiagonalSet (by decide) (by decide)⟩

end MainExistenceAndBenchmarks
end Papers.arxiv_2505_14641
