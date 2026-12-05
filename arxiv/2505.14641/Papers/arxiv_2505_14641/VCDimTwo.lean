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

public import Papers.arxiv_2505_14641.Configurations

/-!
# Induced Subgraphs of VC-Dimension at Least Two in Hamming Graphs

This module formalizes the induced-subgraph VC-dimension `2` lower bounds, `2 × 2` box-packing
tightness constructions, and odd-alphabet improvements in *VC-dimension of subsets of Hamming
graphs* (`arXiv:2505.14641v1`) by Christopher Housholder, Layna Mangiapanello, and Steven Senger:

1. **Three collinear vertices and an off-line vertex**: any subset `U : Finset (Fin d → Fin q)`
   containing at least three vertices on a rectilinear line `hammingLine i base` together with
   at least one vertex outside that line induces a subgraph of
   `SimpleGraph.uniformHammingGraph d q` of VC-dimension at least `2`
   (`two_le_vcDim_induce_of_three_collinear_and_off_line`, specialized to `d = 2` in
   `two_le_vcDim_induce_two_of_three_collinear_and_off_line`).
2. **General-dimension pigeonhole bound and `d = 1` boundary witnesses**: for `2 ≤ d` and `3 ≤ q`,
   every subset `U` of $H(d, q)$ of size `2 * q ^ (d - 1) + 1 ≤ #U` has induced VC-dimension at
   least `2` (`two_le_vcDim_induce_of_two_mul_pow_lt_card`, specialized to `d = 2` in
   `two_le_vcDim_induce_two_of_two_mul_lt_card`). When `d = 1`, every subset `U` with `2 ≤ #U`
   induces a complete graph of VC-dimension `1` (`vcDim_induce_one_eq_one_of_card_ge_two`), and a
   single row of $H(2, 3)$ has cardinality `2 * 3 ^ (1 - 1) + 1 = 3` and induced VC-dimension `1`
   (`vcDim_induce_hammingRow_zero_two_three`).
3. **Diagonal `2 × 2` box-packing tightness (`U₁(q)`)**: `boxPackingSet q` packs `⌊q / 2⌋`
   coordinate-disjoint `2 × 2` blocks `{2k, 2k + 1} × {2k, 2k + 1}` together with the final
   corner `(q - 1, q - 1)` when `q` is odd, achieving exact cardinality `2 * q - q % 2`
   (`card_boxPackingSet`), induced VC-dimension at most `1` for all `q`
   (`vcDim_induce_boxPackingSet_le_one`), and exact induced VC-dimension `1` whenever `2 ≤ q`
   (`vcDim_induce_boxPackingSet`, `exists_subset_two_card_two_mul_sub_mod_two_vcDim_eq_one`).
4. **Improved odd-alphabet threshold `2 * q ≤ #U` in $H(2, q)$**: for odd `q ≥ 3`, every subset
   `U` of $H(2, q)$ with `2 * q ≤ #U` has induced VC-dimension at least `2`
   (`two_le_vcDim_induce_two_of_odd`). In the critical `2`-per-line case `#U = 2 * q`, parity
   modulo `4` prevents `U` from partitioning into `2 × 2` rectangles and forces an incomplete
   rectangle corner shattering an antipodal pair of `U` (`vcDim_two_odd_and_tight`, alongside even
   tightness `vcDim_two_even_and_tight` and concrete $H(2, 3)$ and $H(2, 4)$ benchmarks).

## Main declarations

* `Papers.arxiv_2505_14641.two_le_vcDim_induce_of_three_collinear_and_off_line`,
  `Papers.arxiv_2505_14641.two_le_vcDim_induce_two_of_three_collinear_and_off_line`.
* `Papers.arxiv_2505_14641.two_le_vcDim_induce_of_two_mul_pow_lt_card`,
  `Papers.arxiv_2505_14641.two_le_vcDim_induce_two_of_two_mul_lt_card`,
  `Papers.arxiv_2505_14641.vcDim_induce_one_eq_one_of_card_ge_two`,
  `Papers.arxiv_2505_14641.vcDim_induce_univ_one_three`,
  `Papers.arxiv_2505_14641.vcDim_induce_hammingLine_eq_one`,
  `Papers.arxiv_2505_14641.vcDim_induce_hammingRow_zero_two_three`.
* `Papers.arxiv_2505_14641.boxPackingSet`, `Papers.arxiv_2505_14641.mem_boxPackingSet`,
  `Papers.arxiv_2505_14641.mem_boxPackingSet_iff_div_two_eq`,
  `Papers.arxiv_2505_14641.card_boxPackingSet`,
  `Papers.arxiv_2505_14641.vcDim_induce_boxPackingSet_le_one`,
  `Papers.arxiv_2505_14641.vcDim_induce_boxPackingSet`,
  `Papers.arxiv_2505_14641.exists_subset_two_card_two_mul_sub_mod_two_vcDim_eq_one`,
  `Papers.arxiv_2505_14641.vcDim_induce_two_eq_zero_of_le_one`.
* `Papers.arxiv_2505_14641.two_le_vcDim_induce_two_of_odd`,
  `Papers.arxiv_2505_14641.exists_subset_two_card_two_mul_sub_one_vcDim_eq_one_of_odd`,
  `Papers.arxiv_2505_14641.exists_subset_two_card_two_mul_vcDim_eq_one_of_even`,
  `Papers.arxiv_2505_14641.vcDim_two_odd_and_tight`,
  `Papers.arxiv_2505_14641.vcDim_two_even_and_tight`.
* `Papers.arxiv_2505_14641.card_boxPackingSet_three_and_vcDim`,
  `Papers.arxiv_2505_14641.card_boxPackingSet_four_and_vcDim`,
  `Papers.arxiv_2505_14641.exists_superset_boxPackingSet_three_card_six_two_le_vcDim`,
  `Papers.arxiv_2505_14641.exists_superset_boxPackingSet_four_card_nine_two_le_vcDim`.

## Source correspondence

Corresponds to `hammingVC.tex` (`arXiv:2505.14641v1`):
* Section 1: `two_le_vcDim_induce_of_two_mul_pow_lt_card`,
  `two_le_vcDim_induce_two_of_two_mul_lt_card`, `vcDim_two_odd_and_tight`,
  `vcDim_two_even_and_tight`.
* Section 2.1 (`\label{lemma22}` and proof of `\label{prop22}`):
  `two_le_vcDim_induce_of_three_collinear_and_off_line`,
  `two_le_vcDim_induce_two_of_three_collinear_and_off_line`,
  `two_le_vcDim_induce_of_two_mul_pow_lt_card`.
* Section 2.2.1: `boxPackingSet`, `card_boxPackingSet`,
  `vcDim_induce_boxPackingSet_le_one`, `vcDim_induce_boxPackingSet`,
  `exists_subset_two_card_two_mul_sub_mod_two_vcDim_eq_one`.
* Section 2.2.2: `two_le_vcDim_induce_two_of_odd`.

## Formalization Notes

* `\label{prop22}` (`arXiv:2505.14641v1`, Section 1): the printed statement specifies a subset `U`
  of $H(2, q)$ alongside the bound `|U| ≥ 2q^{d-1} + 1` with unquantified `d`, whereas Section 2
  proves the bound on $H(d, q)$ under `d ≥ 2`. We formalize both the general `d ≥ 2` bound on
  $H(d, q)$ (`two_le_vcDim_induce_of_two_mul_pow_lt_card`) and its `d = 2` specialization
  (`two_le_vcDim_induce_two_of_two_mul_lt_card`), together with `d = 1` sharpness witnesses
  (`vcDim_induce_one_eq_one_of_card_ge_two`, `vcDim_induce_univ_one_three`,
  `vcDim_induce_hammingRow_zero_two_three`).
* `\label{vc2tight}` (`arXiv:2505.14641v1`, Section 2.2.1): achieving exact induced VC-dimension
  `1` requires `2 ≤ q`, made explicit in `vcDim_induce_boxPackingSet` and
  `exists_subset_two_card_two_mul_sub_mod_two_vcDim_eq_one`; for `q ≤ 1`, $H(2, q)$ is edgeless
  so every induced subgraph has VC-dimension `0` (`vcDim_induce_two_eq_zero_of_le_one`), while
  `#(boxPackingSet q) = 2 * q - q % 2` and `vcDim ≤ 1` hold unconditionally for all `q : ℕ`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_14641

open SimpleGraph

/-! ### 1. Three Collinear Vertices Plus an Off-Line Vertex and General `d ≥ 2` Bound -/

section CollinearAndPigeonhole

private lemma two_le_vcDim_of_collinear_triple_and_nonadj {d q : ℕ}
    {U : Finset (Fin d → Fin q)} {i : Fin d} {base p r s u₀ : Fin d → Fin q}
    (hpU : p ∈ U) (hrU : r ∈ U) (hsU : s ∈ U) (hu₀U : u₀ ∈ U)
    (hpL : p ∈ hammingLine i base) (hrL : r ∈ hammingLine i base) (hsL : s ∈ hammingLine i base)
    (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (hu₀p : ¬ (uniformHammingGraph d q).Adj u₀ p)
    (hu₀r : ¬ (uniformHammingGraph d q).Adj u₀ r) :
    2 ≤ ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim :=
  two_le_vcDim_induce_of_witnesses hpU hrU hpr hu₀U hrU hpU hsU hu₀p hu₀r
    (adj_of_mem_hammingLine hrL hpL hpr.symm) ((uniformHammingGraph d q).loopless.irrefl r)
    ((uniformHammingGraph d q).loopless.irrefl p) (adj_of_mem_hammingLine hpL hrL hpr)
    (adj_of_mem_hammingLine hsL hpL hps.symm) (adj_of_mem_hammingLine hsL hrL hrs.symm)

/-- If `U : Finset (Fin d → Fin q)` contains at least three vertices on a rectilinear line
`hammingLine i base` together with at least one vertex outside `hammingLine i base`, then the
induced subgraph of `uniformHammingGraph d q` on `U` has VC-dimension at least `2`. -/
theorem two_le_vcDim_induce_of_three_collinear_and_off_line {d q : ℕ}
    {U : Finset (Fin d → Fin q)} {i : Fin d} {base : Fin d → Fin q}
    (hcol : 3 ≤ #(U ∩ hammingLine i base))
    (hoff : ∃ u₀ ∈ U, u₀ ∉ hammingLine i base) :
    2 ≤ ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim := by
  obtain ⟨u₀, hu₀U, hu₀_not⟩ := hoff
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcol
  obtain ⟨x, T₁, hx_not, rfl, hT₁⟩ := Finset.card_eq_succ.mp hTcard
  obtain ⟨y, T₂, hy_not, rfl, hT₂⟩ := Finset.card_eq_succ.mp hT₁
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hT₂
  have hxy : x ≠ y := fun h ↦ hx_not (by simp [h])
  have hxz : x ≠ z := fun h ↦ hx_not (by simp [h])
  have hyz : y ≠ z := fun h ↦ hy_not (by simp [h])
  have hx_mem : x ∈ U ∩ hammingLine i base := hTsub (by simp)
  have hy_mem : y ∈ U ∩ hammingLine i base := hTsub (by simp)
  have hz_mem : z ∈ U ∩ hammingLine i base := hTsub (by simp)
  obtain ⟨hxU, hxL⟩ := Finset.mem_inter.mp hx_mem
  obtain ⟨hyU, hyL⟩ := Finset.mem_inter.mp hy_mem
  obtain ⟨hzU, hzL⟩ := Finset.mem_inter.mp hz_mem
  by_cases hu₀x : (uniformHammingGraph d q).Adj u₀ x
  · have hu₀y : ¬ (uniformHammingGraph d q).Adj u₀ y := fun hadj ↦
      hu₀_not (mem_hammingLine_of_adj_pair hxL hyL hxy hu₀x hadj)
    have hu₀z : ¬ (uniformHammingGraph d q).Adj u₀ z := fun hadj ↦
      hu₀_not (mem_hammingLine_of_adj_pair hxL hzL hxz hu₀x hadj)
    exact two_le_vcDim_of_collinear_triple_and_nonadj hyU hzU hxU hu₀U hyL hzL hxL
      hyz hxy.symm hxz.symm hu₀y hu₀z
  · by_cases hu₀y : (uniformHammingGraph d q).Adj u₀ y
    · have hu₀z : ¬ (uniformHammingGraph d q).Adj u₀ z := fun hadj ↦
        hu₀_not (mem_hammingLine_of_adj_pair hyL hzL hyz hu₀y hadj)
      exact two_le_vcDim_of_collinear_triple_and_nonadj hxU hzU hyU hu₀U hxL hzL hyL
        hxz hxy hyz.symm hu₀x hu₀z
    · exact two_le_vcDim_of_collinear_triple_and_nonadj hxU hyU hzU hu₀U hxL hyL hzL
        hxy hxz hyz hu₀x hu₀y

/-- Having at least three vertices of `U` on `hammingLine i base` forces `3 ≤ q`. -/
theorem three_le_of_three_le_card_inter_hammingLine {d q : ℕ}
    {U : Finset (Fin d → Fin q)} {i : Fin d} {base : Fin d → Fin q}
    (hcol : 3 ≤ #(U ∩ hammingLine i base)) : 3 ≤ q :=
  (hcol.trans (Finset.card_le_card Finset.inter_subset_right)).trans_eq (card_hammingLine i base)

/-- Two-dimensional specialization: if `U : Finset (Fin 2 → Fin q)` contains at least three
vertices on a rectilinear line `hammingLine i base` and at least one vertex off that line (which
automatically implies `3 ≤ q`), then the induced subgraph of `uniformHammingGraph 2 q` on `U` has
VC-dimension at least `2`. -/
theorem two_le_vcDim_induce_two_of_three_collinear_and_off_line {q : ℕ}
    {U : Finset (Fin 2 → Fin q)} {i : Fin 2} {base : Fin 2 → Fin q}
    (hcol : 3 ≤ #(U ∩ hammingLine i base))
    (hoff : ∃ u₀ ∈ U, u₀ ∉ hammingLine i base) :
    2 ≤ ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim :=
  two_le_vcDim_induce_of_three_collinear_and_off_line hcol hoff

/-- For `2 ≤ d` and `3 ≤ q`, every vertex subset `U : Finset (Fin d → Fin q)` of size
`2 * q ^ (d - 1) + 1 ≤ #U` induces a subgraph of `uniformHammingGraph d q` of VC-dimension at
least `2`. -/
theorem two_le_vcDim_induce_of_two_mul_pow_lt_card {d q : ℕ} (hd : 2 ≤ d) (hq : 3 ≤ q)
    (U : Finset (Fin d → Fin q)) (hU : 2 * q ^ (d - 1) + 1 ≤ #U) :
    2 ≤ ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim := by
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨base, hcol⟩ := exists_hammingLine_card_inter_ge hU i
  have hpow : q ≤ q ^ (d - 1) := by
    simpa using Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (Nat.le_sub_one_of_lt hd)
  have hoff : ∃ u₀ ∈ U, u₀ ∉ hammingLine i base := by
    by_contra hall
    push Not at hall
    have hle : #U ≤ q := (Finset.card_le_card hall).trans_eq (card_hammingLine i base)
    omega
  exact two_le_vcDim_induce_of_three_collinear_and_off_line hcol hoff

/-- In $H(2, q)$ with `3 ≤ q`, every subset `U : Finset (Fin 2 → Fin q)` of size
`2 * q + 1 ≤ #U` induces a subgraph of VC-dimension at least `2`. -/
theorem two_le_vcDim_induce_two_of_two_mul_lt_card {q : ℕ} (hq : 3 ≤ q)
    (U : Finset (Fin 2 → Fin q)) (hU : 2 * q + 1 ≤ #U) :
    2 ≤ ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim :=
  two_le_vcDim_induce_of_two_mul_pow_lt_card le_rfl hq U (by simpa using hU)

end CollinearAndPigeonhole

/-! ### 2. Boundary Sharpness at `d = 1` and Collinear Subsets -/

section DimensionOneBoundary

/-- In dimension `d = 1`, every subset `U : Finset (Fin 1 → Fin q)` of size `2 ≤ #U` induces a
complete graph of VC-dimension `1`, showing that `2 ≤ d` is necessary for the `2 * q ^ (d - 1) + 1`
threshold to force VC-dimension at least `2`. -/
theorem vcDim_induce_one_eq_one_of_card_ge_two {q : ℕ} {U : Finset (Fin 1 → Fin q)}
    (hU : 2 ≤ #U) :
    ((uniformHammingGraph 1 q).induce (U : Set (Fin 1 → Fin q))).vcDim = 1 := by
  apply le_antisymm
  · calc
      ((uniformHammingGraph 1 q).induce (U : Set (Fin 1 → Fin q))).vcDim
        ≤ (uniformHammingGraph 1 q).vcDim := vcDim_induce_le_vcDim _ U
      _ = (hammingGraph (Fin 1) (Fin q)).vcDim := by rw [uniformHammingGraph_eq_hammingGraph]
      _ = (⊤ : SimpleGraph (Fin q)).vcDim :=
          vcDim_eq_of_iso (hammingGraphUniqueIsoTop (Fin 1) (Fin q))
      _ ≤ 1 := vcDim_top_le_one
  · obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hU
    have hu0 : u 0 ≠ v 0 := fun h0 ↦ huv (funext fun i ↦ Subsingleton.elim i 0 ▸ h0)
    have hadj : (uniformHammingGraph 1 q).Adj u v :=
      uniformHammingGraph_adj.mpr ⟨0, hu0, fun j hj ↦ (hj (Subsingleton.elim j 0)).elim⟩
    exact one_le_vcDim_induce_of_adj hu hv hadj

/-- Concrete `d = 1, q = 3` counterexample: the full vertex set of $H(1, 3)$ has cardinality
`2 * 3 ^ (1 - 1) + 1 = 3`, yet its induced VC-dimension is `1`. -/
theorem vcDim_induce_univ_one_three :
    #(Finset.univ : Finset (Fin 1 → Fin 3)) = 2 * 3 ^ (1 - 1) + 1 ∧
      ((uniformHammingGraph 1 3).induce
        ((Finset.univ : Finset (Fin 1 → Fin 3)) : Set (Fin 1 → Fin 3))).vcDim = 1 :=
  ⟨by simp, vcDim_induce_one_eq_one_of_card_ge_two (by simp)⟩

/-- For `2 ≤ q`, every rectilinear line `hammingLine i base` in `uniformHammingGraph d q` induces a
complete `q`-clique of VC-dimension `1`. -/
theorem vcDim_induce_hammingLine_eq_one {d q : ℕ} (hq : 2 ≤ q) (i : Fin d)
    (base : Fin d → Fin q) :
    ((uniformHammingGraph d q).induce
      (hammingLine i base : Set (Fin d → Fin q))).vcDim = 1 := by
  let emb : (⊤ : SimpleGraph (Fin q)) ↪g uniformHammingGraph d q :=
    { toEmbedding := ⟨fun a ↦ Function.update base i a, Function.update_injective base i⟩
      map_rel_iff' := fun {a b} ↦ by
        simp only [Function.Embedding.coeFn_mk, top_adj]
        refine ⟨fun hadj hEq ↦ (uniformHammingGraph d q).loopless.irrefl _ (hEq ▸ hadj),
          fun hne ↦ adj_of_mem_hammingLine (i := i) (base := base) ?_ ?_
            ((Function.update_injective base i).ne hne)⟩
        · exact mem_hammingLine.mpr fun j hj ↦ Function.update_of_ne hj a base
        · exact mem_hammingLine.mpr fun j hj ↦ Function.update_of_ne hj b base }
  have hmap : (Finset.univ : Finset (Fin q)).map emb.toEmbedding = hammingLine i base := by
    rw [hammingLine_def, Finset.map_eq_image]
    rfl
  apply le_antisymm
  · rw [← hmap, ← vcDim_induce_map_of_embedding emb Finset.univ]
    exact (vcDim_induce_le_vcDim _ _).trans vcDim_top_le_one
  · let x : Fin d → Fin q := Function.update base i ⟨0, by omega⟩
    let y : Fin d → Fin q := Function.update base i ⟨1, by omega⟩
    have hxL : x ∈ hammingLine i base :=
      mem_hammingLine.mpr fun j hj ↦ Function.update_of_ne hj _ base
    have hyL : y ∈ hammingLine i base :=
      mem_hammingLine.mpr fun j hj ↦ Function.update_of_ne hj _ base
    have hxy : x ≠ y := (Function.update_injective base i).ne (Fin.ne_of_val_ne (by simp))
    exact one_le_vcDim_induce_of_adj hxL hyL (adj_of_mem_hammingLine hxL hyL hxy)

/-- Concrete witness in $H(2, 3)$: row `0` has cardinality `3 = 2 * 3 ^ (1 - 1) + 1`, while its
induced subgraph in `uniformHammingGraph 2 3` has VC-dimension `1`. -/
theorem vcDim_induce_hammingRow_zero_two_three :
    #(hammingRow (0 : Fin 3)) = 2 * 3 ^ (1 - 1) + 1 ∧
      ((uniformHammingGraph 2 3).induce
        (hammingRow (0 : Fin 3) : Set (Fin 2 → Fin 3))).vcDim = 1 := by
  refine ⟨by rw [card_hammingRow]; norm_num, ?_⟩
  rw [← hammingLine_one_eq_hammingRow (fun _ ↦ (0 : Fin 3))]
  exact vcDim_induce_hammingLine_eq_one (by decide) 1 (fun _ ↦ 0)

end DimensionOneBoundary

/-! ### 3. Tightness via `2 × 2` Diagonal Box Packing `U₁(q)` -/

section BoxPacking

/-- The diagonal `2 × 2` box-packing subset `U₁(q)` of `Fin 2 → Fin q`, consisting of `⌊q / 2⌋`
coordinate-disjoint `2 × 2` blocks `{2k, 2k + 1} × {2k, 2k + 1}` together with the final corner
`(q - 1, q - 1)` when `q` is odd. -/
def boxPackingSet (q : ℕ) : Finset (Fin 2 → Fin q) :=
  (Finset.univ : Finset (Fin 2 → Fin q)).filter fun x ↦
    ((x 0).val / 2 = (x 1).val / 2 ∧ (x 0).val / 2 < q / 2) ∨
      (q % 2 = 1 ∧ (x 0).val = q - 1 ∧ (x 1).val = q - 1)

/-- Definitional expansion of `Papers.arxiv_2505_14641.boxPackingSet`. -/
theorem boxPackingSet_def (q : ℕ) :
    boxPackingSet q =
      (Finset.univ : Finset (Fin 2 → Fin q)).filter fun x ↦
        ((x 0).val / 2 = (x 1).val / 2 ∧ (x 0).val / 2 < q / 2) ∨
          (q % 2 = 1 ∧ (x 0).val = q - 1 ∧ (x 1).val = q - 1) := rfl

@[simp, grind =]
theorem mem_boxPackingSet {q : ℕ} {x : Fin 2 → Fin q} :
    x ∈ boxPackingSet q ↔
      ((x 0).val / 2 = (x 1).val / 2 ∧ (x 0).val / 2 < q / 2) ∨
        (q % 2 = 1 ∧ (x 0).val = q - 1 ∧ (x 1).val = q - 1) := by
  simp [boxPackingSet_def]

/-- A vertex `x : Fin 2 → Fin q` lies in `boxPackingSet q` if and only if its two coordinates fall
in the same dyadic interval `(x 0).val / 2 = (x 1).val / 2`. -/
theorem mem_boxPackingSet_iff_div_two_eq {q : ℕ} {x : Fin 2 → Fin q} :
    x ∈ boxPackingSet q ↔ (x 0).val / 2 = (x 1).val / 2 := by
  rw [mem_boxPackingSet]
  have h0 := (x 0).isLt
  have h1 := (x 1).isLt
  omega

private lemma fin_two_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma eq_vec_two {α : Type*} {z : Fin 2 → α} {a b : α} (h0 : z 0 = a) (h1 : z 1 = b) :
    z = ![a, b] :=
  fin_two_ext h0 h1

private lemma uniformHammingGraph_two_adj_iff {q : ℕ} {u v : Fin 2 → Fin q} :
    (uniformHammingGraph 2 q).Adj u v ↔
      (u 0 ≠ v 0 ∧ u 1 = v 1) ∨ (u 0 = v 0 ∧ u 1 ≠ v 1) := by
  rw [uniformHammingGraph_adj]
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · exact Or.inl ⟨hne, heq 1 (by decide)⟩
    · exact Or.inr ⟨heq 0 (by decide), hne⟩
  · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨0, h0, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨1, h1, fun j hj ↦ by fin_cases j <;> simp_all⟩

private lemma card_boxPackingSet_inter_hammingRow_of_lt {q : ℕ} {r : Fin q}
    (hlt : 2 * (r.val / 2) + 1 < q) :
    #(boxPackingSet q ∩ hammingRow r) = 2 := by
  let c₀ : Fin q := ⟨2 * (r.val / 2), by omega⟩
  let c₁ : Fin q := ⟨2 * (r.val / 2) + 1, hlt⟩
  have hEq : boxPackingSet q ∩ hammingRow r = {![r, c₀], ![r, c₁]} := by
    ext x
    simp only [Finset.mem_inter, mem_boxPackingSet_iff_div_two_eq, mem_hammingRow,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hdiv, hx0⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hval : (x 1).val = 2 * (r.val / 2) ∨ (x 1).val = 2 * (r.val / 2) + 1 := by
        have hr0 : (x 0).val = r.val := congrArg Fin.val hx0
        omega
      rcases hval with hv0 | hv1
      · left; exact eq_vec_two hx0 (Fin.ext hv0)
      · right; exact eq_vec_two hx0 (Fin.ext hv1)
    · rcases h with rfl | rfl
      · refine ⟨?_, rfl⟩; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, c₀]; omega
      · refine ⟨?_, rfl⟩; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, c₁]; omega
  have hne : (![r, c₀] : Fin 2 → Fin q) ≠ ![r, c₁] := fun h ↦ by
    have hc : c₀.val = c₁.val := congrArg (fun f : Fin 2 → Fin q ↦ (f 1).val) h
    dsimp only [c₀, c₁] at hc
    omega
  rw [hEq, Finset.card_pair hne]

private lemma card_boxPackingSet_inter_hammingRow_of_not_lt {q : ℕ} {r : Fin q}
    (hnlt : ¬ (2 * (r.val / 2) + 1 < q)) :
    #(boxPackingSet q ∩ hammingRow r) = 1 := by
  have hEq : boxPackingSet q ∩ hammingRow r = {![r, r]} := by
    ext x
    simp only [Finset.mem_inter, mem_boxPackingSet_iff_div_two_eq, mem_hammingRow,
      Finset.mem_singleton]
    refine ⟨fun ⟨hdiv, hx0⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
    have hr_lt := r.isLt
    have hx1_lt := (x 1).isLt
    have hr0 : (x 0).val = r.val := congrArg Fin.val hx0
    have hx1_eq : (x 1).val = r.val := by omega
    exact fin_two_ext hx0 (Fin.ext hx1_eq)
  rw [hEq, Finset.card_singleton]

/-- The diagonal `2 × 2` box packing `boxPackingSet q` has exact cardinality `2 * q - q % 2`
(`2 * q` when `q` is even and `2 * q - 1` when `q` is odd). -/
theorem card_boxPackingSet (q : ℕ) : #(boxPackingSet q) = 2 * q - q % 2 := by
  rw [← sum_card_inter_hammingRow (boxPackingSet q)]
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · simp
  · by_cases hmod : q % 2 = 0
    · have hall : ∀ r : Fin q, #(boxPackingSet q ∩ hammingRow r) = 2 := fun r ↦
        card_boxPackingSet_inter_hammingRow_of_lt (by have := r.isLt; omega)
      simp [hall, mul_comm, hmod]
    · have hmod1 : q % 2 = 1 := by omega
      let r_last : Fin q := ⟨q - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r_last)]
      have hlast : #(boxPackingSet q ∩ hammingRow r_last) = 1 :=
        card_boxPackingSet_inter_hammingRow_of_not_lt (by simp [r_last]; omega)
      have hrest : ∀ r ∈ (Finset.univ : Finset (Fin q)).erase r_last,
          #(boxPackingSet q ∩ hammingRow r) = 2 := fun r hr ↦ by
        have hne : r.val ≠ q - 1 := fun h ↦
          (Finset.mem_erase.mp hr).1 (Fin.ext (h.trans (rfl : r_last.val = q - 1).symm))
        exact card_boxPackingSet_inter_hammingRow_of_lt (by have := r.isLt; omega)
      rw [hlast, Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r_last), Finset.card_univ, Fintype.card_fin]
      simp only [smul_eq_mul, hmod1]
      omega

private lemma div_two_eq_of_adj_boxPackingSet {q : ℕ} {u v : Fin 2 → Fin q}
    (hu : u ∈ boxPackingSet q) (hv : v ∈ boxPackingSet q)
    (hadj : (uniformHammingGraph 2 q).Adj u v) :
    (u 0).val / 2 = (v 0).val / 2 := by
  have hu_div := mem_boxPackingSet_iff_div_two_eq.mp hu
  have hv_div := mem_boxPackingSet_iff_div_two_eq.mp hv
  rcases uniformHammingGraph_two_adj_iff.mp hadj with ⟨-, h1⟩ | ⟨h0, -⟩
  · have h1v : (u 1).val = (v 1).val := congrArg Fin.val h1
    omega
  · exact congrArg (fun a : Fin q ↦ a.val / 2) h0

/-- For every `q : ℕ`, the induced subgraph of `uniformHammingGraph 2 q` on `boxPackingSet q` has
VC-dimension at most `1`. -/
theorem vcDim_induce_boxPackingSet_le_one (q : ℕ) :
    ((uniformHammingGraph 2 q).induce
      (boxPackingSet q : Set (Fin 2 → Fin q))).vcDim ≤ 1 := by
  rw [vcDim_induce_eq_induceNeighborFamily_vcDim]
  set 𝒜 := induceNeighborFamily (uniformHammingGraph 2 q) (boxPackingSet q)
  by_contra hgt
  push Not at hgt
  have hne : 𝒜.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.vcDim_empty] at hgt
    omega
  obtain ⟨S, hScard, hS⟩ := Finset.exists_shatters_card_eq_vcDim hne
  obtain ⟨W, hWS, hW2⟩ := Finset.exists_subset_card_eq (hScard ▸ Nat.succ_le_of_lt hgt : 2 ≤ #S)
  have hW : 𝒜.Shatters W := hS.mono_right hWS
  have hWU : W ⊆ boxPackingSet q := subset_of_shatters_induceNeighborFamily hW
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hW2
  have hxB : x ∈ boxPackingSet q := hWU (by simp)
  have hyB : y ∈ boxPackingSet q := hWU (by simp)
  have hshat := (shatters_induceNeighborFamily_iff hWU).mp hW
  obtain ⟨uxy, huxyB, huxy_eq⟩ := hshat {x, y} subset_rfl
  have huxy_x : (uniformHammingGraph 2 q).Adj uxy x :=
    (Finset.mem_filter.mp (huxy_eq.symm ▸ Finset.mem_insert_self x {y})).2
  have huxy_y : (uniformHammingGraph 2 q).Adj uxy y :=
    (Finset.mem_filter.mp
      (huxy_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
  have hk_uxy : (uxy 0).val / 2 = (x 0).val / 2 :=
    div_two_eq_of_adj_boxPackingSet huxyB hxB huxy_x
  have hk_xy : (x 0).val / 2 = (y 0).val / 2 :=
    hk_uxy.symm.trans (div_two_eq_of_adj_boxPackingSet huxyB hyB huxy_y)
  have hx_div := mem_boxPackingSet_iff_div_two_eq.mp hxB
  have hy_div := mem_boxPackingSet_iff_div_two_eq.mp hyB
  have huxy_div := mem_boxPackingSet_iff_div_two_eq.mp huxyB
  by_cases hadj_xy : (uniformHammingGraph 2 q).Adj x y
  · rcases uniformHammingGraph_two_adj_iff.mp hadj_xy with ⟨h0_ne, h1_eq⟩ | ⟨h0_eq, h1_ne⟩
    · have huxy_col : uxy ∈ hammingLine 0 x :=
        mem_hammingLine_of_adj_pair (mem_hammingLine.mpr fun _ _ ↦ rfl)
          (mem_hammingLine.mpr fun j hj ↦ by fin_cases j <;> simp_all [eq_comm])
          hxy huxy_x huxy_y
      have huxy1 : uxy 1 = x 1 := mem_hammingLine.mp huxy_col 1 (by decide)
      have hne_ux : (uxy 0).val ≠ (x 0).val := fun h ↦
        (uniformHammingGraph 2 q).loopless.irrefl x
          (fin_two_ext (Fin.ext h) huxy1 ▸ huxy_x)
      have hne_uy : (uxy 0).val ≠ (y 0).val := fun h ↦
        (uniformHammingGraph 2 q).loopless.irrefl y
          (fin_two_ext (Fin.ext h) (huxy1.trans h1_eq) ▸ huxy_y)
      have hne_0 : (x 0).val ≠ (y 0).val := Fin.val_ne_of_ne h0_ne
      omega
    · have huxy_row : uxy ∈ hammingLine 1 x :=
        mem_hammingLine_of_adj_pair (mem_hammingLine.mpr fun _ _ ↦ rfl)
          (mem_hammingLine.mpr fun j hj ↦ by fin_cases j <;> simp_all [eq_comm])
          hxy huxy_x huxy_y
      have huxy0 : uxy 0 = x 0 := mem_hammingLine.mp huxy_row 0 (by decide)
      have hne_ux : (uxy 1).val ≠ (x 1).val := fun h ↦
        (uniformHammingGraph 2 q).loopless.irrefl x
          (fin_two_ext huxy0 (Fin.ext h) ▸ huxy_x)
      have hne_uy : (uxy 1).val ≠ (y 1).val := fun h ↦
        (uniformHammingGraph 2 q).loopless.irrefl y
          (fin_two_ext (huxy0.trans h0_eq) (Fin.ext h) ▸ huxy_y)
      have hne_1 : (x 1).val ≠ (y 1).val := Fin.val_ne_of_ne h1_ne
      omega
  · have h0_ne : x 0 ≠ y 0 := fun h0 ↦
      hadj_xy (uniformHammingGraph_two_adj_iff.mpr
        (Or.inr ⟨h0, fun h1 ↦ hxy (fin_two_ext h0 h1)⟩))
    have h1_ne : x 1 ≠ y 1 := fun h1 ↦
      hadj_xy (uniformHammingGraph_two_adj_iff.mpr
        (Or.inl ⟨h0_ne, h1⟩))
    obtain ⟨ux, huxB, hux_eq⟩ := hshat {x} (Finset.singleton_subset_iff.mpr (by simp))
    have hux_x : (uniformHammingGraph 2 q).Adj ux x :=
      (Finset.mem_filter.mp (hux_eq.symm ▸ Finset.mem_singleton_self x)).2
    have hnux_y : ¬ (uniformHammingGraph 2 q).Adj ux y := fun hadj ↦ by
      have hy_mem : y ∈ ({x} : Finset (Fin 2 → Fin q)) :=
        hux_eq ▸ Finset.mem_filter.mpr ⟨by simp, hadj⟩
      exact hxy (Finset.mem_singleton.mp hy_mem).symm
    have hk_ux : (ux 0).val / 2 = (x 0).val / 2 :=
      div_two_eq_of_adj_boxPackingSet huxB hxB hux_x
    have hux_div := mem_boxPackingSet_iff_div_two_eq.mp huxB
    have h0_val_ne : (x 0).val ≠ (y 0).val := Fin.val_ne_of_ne h0_ne
    have h1_val_ne : (x 1).val ≠ (y 1).val := Fin.val_ne_of_ne h1_ne
    rcases uniformHammingGraph_two_adj_iff.mp hux_x with ⟨hux0_ne, hux1_eq⟩ | ⟨hux0_eq, hux1_ne⟩
    · have hux0_val_ne : (ux 0).val ≠ (x 0).val := Fin.val_ne_of_ne hux0_ne
      have hux0_eq_y0 : ux 0 = y 0 := Fin.ext (by omega)
      exact hnux_y (uniformHammingGraph_two_adj_iff.mpr
        (Or.inr ⟨hux0_eq_y0, hux1_eq.symm ▸ h1_ne⟩))
    · have hux1_val_ne : (ux 1).val ≠ (x 1).val := Fin.val_ne_of_ne hux1_ne
      have hux1_eq_y1 : ux 1 = y 1 := Fin.ext (by omega)
      exact hnux_y (uniformHammingGraph_two_adj_iff.mpr
        (Or.inl ⟨hux0_eq.symm ▸ h0_ne, hux1_eq_y1⟩))

/-- For `2 ≤ q`, the induced subgraph of `uniformHammingGraph 2 q` on `boxPackingSet q` has exact
VC-dimension `1`. -/
theorem vcDim_induce_boxPackingSet {q : ℕ} (hq : 2 ≤ q) :
    ((uniformHammingGraph 2 q).induce
      (boxPackingSet q : Set (Fin 2 → Fin q))).vcDim = 1 := by
  apply le_antisymm (vcDim_induce_boxPackingSet_le_one q)
  let u : Fin 2 → Fin q := ![⟨0, by omega⟩, ⟨0, by omega⟩]
  let v : Fin 2 → Fin q := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  have hu : u ∈ boxPackingSet q := mem_boxPackingSet_iff_div_two_eq.mpr (by simp [u])
  have hv : v ∈ boxPackingSet q := mem_boxPackingSet_iff_div_two_eq.mpr (by simp [v])
  have hadj : (uniformHammingGraph 2 q).Adj u v :=
    uniformHammingGraph_two_adj_iff.mpr (Or.inr ⟨rfl, Fin.ne_of_val_ne (by simp [u, v])⟩)
  exact one_le_vcDim_induce_of_adj hu hv hadj

/-- For every `2 ≤ q`, there exists a vertex subset `U` of $H(2, q)$ of size `2 * q - q % 2` whose
induced subgraph has VC-dimension `1`. -/
theorem exists_subset_two_card_two_mul_sub_mod_two_vcDim_eq_one {q : ℕ} (hq : 2 ≤ q) :
    ∃ U : Finset (Fin 2 → Fin q),
      #U = 2 * q - q % 2 ∧
        ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 1 :=
  ⟨boxPackingSet q, card_boxPackingSet q, vcDim_induce_boxPackingSet hq⟩

/-- When `q ≤ 1`, `uniformHammingGraph 2 q` is edgeless, so every vertex subset `U` has induced
VC-dimension `0` (showing `2 ≤ q` is sharp for achieving VC-dimension `1`). -/
theorem vcDim_induce_two_eq_zero_of_le_one {q : ℕ} (hq : q ≤ 1)
    (U : Finset (Fin 2 → Fin q)) :
    ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 0 := by
  rw [vcDim_induce_eq_zero_iff]
  have hbot : uniformHammingGraph 2 q = ⊥ := uniformHammingGraph_eq_bot_iff.mpr (Or.inr hq)
  intro u _ v _
  simp [hbot]

end BoxPacking

/-! ### 4. Improved Threshold `2 * q ≤ #U` for Odd `q` and Tightness Summary -/

section OddAlphabetBound

private def colRows {q : ℕ} (U : Finset (Fin 2 → Fin q)) (x : Fin 2 → Fin q) : Finset (Fin q) :=
  (U ∩ hammingCol (x 1)).image fun z ↦ z 0

private def rowCols {q : ℕ} (U : Finset (Fin 2 → Fin q)) (x : Fin 2 → Fin q) : Finset (Fin q) :=
  (U ∩ hammingRow (x 0)).image fun z ↦ z 1

private def completedRect {q : ℕ} (U : Finset (Fin 2 → Fin q)) (x : Fin 2 → Fin q) :
    Finset (Fin 2 → Fin q) :=
  (colRows U x ×ˢ rowCols U x).image fun p ↦ ![p.1, p.2]

private lemma mem_colRows_iff {q : ℕ} {U : Finset (Fin 2 → Fin q)} {x : Fin 2 → Fin q}
    {r : Fin q} : r ∈ colRows U x ↔ ![r, x 1] ∈ U := by
  simp only [colRows, Finset.mem_image, Finset.mem_inter, mem_hammingCol]
  refine ⟨fun ⟨z, ⟨hzU, hz1⟩, hz0⟩ ↦ eq_vec_two hz0 hz1 ▸ hzU,
    fun h ↦ ⟨![r, x 1], ⟨h, rfl⟩, rfl⟩⟩

private lemma mem_rowCols_iff {q : ℕ} {U : Finset (Fin 2 → Fin q)} {x : Fin 2 → Fin q}
    {c : Fin q} : c ∈ rowCols U x ↔ ![x 0, c] ∈ U := by
  simp only [rowCols, Finset.mem_image, Finset.mem_inter, mem_hammingRow]
  refine ⟨fun ⟨z, ⟨hzU, hz0⟩, hz1⟩ ↦ eq_vec_two hz0 hz1 ▸ hzU,
    fun h ↦ ⟨![x 0, c], ⟨h, rfl⟩, rfl⟩⟩

private lemma mem_completedRect_iff {q : ℕ} {U : Finset (Fin 2 → Fin q)} {x y : Fin 2 → Fin q} :
    y ∈ completedRect U x ↔ ![y 0, x 1] ∈ U ∧ ![x 0, y 1] ∈ U := by
  simp only [completedRect, Finset.mem_image, Finset.mem_product, mem_colRows_iff, mem_rowCols_iff]
  refine ⟨fun ⟨⟨r, c⟩, ⟨hr, hc⟩, hy⟩ ↦ ?_,
    fun ⟨h0, h1⟩ ↦ ⟨(y 0, y 1), ⟨h0, h1⟩, fin_two_ext rfl rfl⟩⟩
  have hy0 : y 0 = r := by rw [← hy]; rfl
  have hy1 : y 1 = c := by rw [← hy]; rfl
  exact ⟨hy0 ▸ hr, hy1 ▸ hc⟩

private lemma card_colRows_eq_two {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    (hcol2 : ∀ c : Fin q, #(U ∩ hammingCol c) = 2) (x : Fin 2 → Fin q) :
    #(colRows U x) = 2 := by
  rw [colRows, Finset.card_image_of_injOn, hcol2]
  intro u hu v hv huv
  have hu1 := mem_hammingCol.mp (Finset.mem_inter.mp hu).2
  have hv1 := mem_hammingCol.mp (Finset.mem_inter.mp hv).2
  exact fin_two_ext huv (hu1.trans hv1.symm)

private lemma card_rowCols_eq_two {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    (hrow2 : ∀ r : Fin q, #(U ∩ hammingRow r) = 2) (x : Fin 2 → Fin q) :
    #(rowCols U x) = 2 := by
  rw [rowCols, Finset.card_image_of_injOn, hrow2]
  intro u hu v hv huv
  have hu0 := mem_hammingRow.mp (Finset.mem_inter.mp hu).2
  have hv0 := mem_hammingRow.mp (Finset.mem_inter.mp hv).2
  exact fin_two_ext (hu0.trans hv0.symm) huv

private lemma card_completedRect_eq_four {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    (hrow2 : ∀ r : Fin q, #(U ∩ hammingRow r) = 2)
    (hcol2 : ∀ c : Fin q, #(U ∩ hammingCol c) = 2) (x : Fin 2 → Fin q) :
    #(completedRect U x) = 4 := by
  have hinj : Function.Injective (fun p : Fin q × Fin q ↦ (![p.1, p.2] : Fin 2 → Fin q)) :=
    fun p₁ p₂ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)
  rw [completedRect, Finset.card_image_of_injective _ hinj, Finset.card_product,
    card_colRows_eq_two hcol2, card_rowCols_eq_two hrow2]

private lemma exists_incomplete_corner_of_two_per_line {q : ℕ} (hodd : Odd q)
    {U : Finset (Fin 2 → Fin q)} (hUcard : #U = 2 * q)
    (hrow2 : ∀ r : Fin q, #(U ∩ hammingRow r) = 2)
    (hcol2 : ∀ c : Fin q, #(U ∩ hammingCol c) = 2) :
    ∃ a b c d : Fin q,
      a ≠ b ∧ c ≠ d ∧ ![a, d] ∈ U ∧ ![b, c] ∈ U ∧ ![b, d] ∈ U ∧ ![a, c] ∉ U := by
  by_contra hno
  push Not at hno
  have hclosed : ∀ a b c d : Fin q, ![a, d] ∈ U → ![b, c] ∈ U → ![b, d] ∈ U → ![a, c] ∈ U := by
    intro a b c d had hbc hbd
    by_cases hab : a = b
    · exact hab ▸ hbc
    · by_cases hcd : c = d
      · exact hcd ▸ had
      · exact hno a b c d hab hcd had hbc hbd
  have hsubU : ∀ x ∈ U, completedRect U x ⊆ U := fun x hx y hy ↦ by
    obtain ⟨hy0, hy1⟩ := mem_completedRect_iff.mp hy
    have hx_eta : ![x 0, x 1] = x := (eq_vec_two rfl rfl).symm
    have hy_eta : ![y 0, y 1] = y := (eq_vec_two rfl rfl).symm
    exact hy_eta ▸ hclosed (y 0) (x 0) (y 1) (x 1) hy0 hy1 (hx_eta.symm ▸ hx)
  have hself : ∀ x ∈ U, x ∈ completedRect U x := fun x hx ↦ by
    have hx_eta : ![x 0, x 1] = x := (eq_vec_two rfl rfl).symm
    exact mem_completedRect_iff.mpr ⟨hx_eta.symm ▸ hx, hx_eta.symm ▸ hx⟩
  have heq_of_mem : ∀ x ∈ U, ∀ y ∈ completedRect U x, completedRect U x = completedRect U y := by
    intro x hx y hy
    obtain ⟨hy0, hy1⟩ := mem_completedRect_iff.mp hy
    have hrows_sub : colRows U x ⊆ colRows U y := fun r hr ↦ by
      rw [mem_colRows_iff] at hr ⊢
      exact hsubU x hx (mem_completedRect_iff.mpr ⟨hr, hy1⟩)
    have hcols_sub : rowCols U x ⊆ rowCols U y := fun c hc ↦ by
      rw [mem_rowCols_iff] at hc ⊢
      exact hsubU x hx (mem_completedRect_iff.mpr ⟨hy0, hc⟩)
    have hrows_eq : colRows U x = colRows U y := Finset.eq_of_subset_of_card_le hrows_sub
      (by rw [card_colRows_eq_two hcol2, card_colRows_eq_two hcol2])
    have hcols_eq : rowCols U x = rowCols U y := Finset.eq_of_subset_of_card_le hcols_sub
      (by rw [card_rowCols_eq_two hrow2, card_rowCols_eq_two hrow2])
    simp only [completedRect, hrows_eq, hcols_eq]
  let ℬ : Finset (Finset (Fin 2 → Fin q)) := U.image (completedRect U)
  have hbiUnion : ℬ.biUnion id = U := by
    ext z
    simp only [ℬ, Finset.mem_biUnion, Finset.mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦ hsubU x hx hz,
      fun hz ↦ ⟨completedRect U z, ⟨z, hz, rfl⟩, hself z hz⟩⟩
  have hdisj : (ℬ : Set (Finset (Fin 2 → Fin q))).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe] at hB₁ hB₂
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hB₂
    by_contra hnd
    obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp hnd
    exact hne ((heq_of_mem x₁ hx₁ z hz₁).trans (heq_of_mem x₂ hx₂ z hz₂).symm)
  have hcard4 : ∀ B ∈ ℬ, #(id B) = 4 := by
    intro B hB
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hB
    exact card_completedRect_eq_four hrow2 hcol2 x
  have hdiv4 : #U = #ℬ * 4 := by
    rw [← hbiUnion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard4, Finset.sum_const,
      smul_eq_mul]
  obtain ⟨p, rfl⟩ := hodd
  omega

private lemma two_le_vcDim_of_incomplete_corner {q : ℕ} (hq : 3 ≤ q)
    {U : Finset (Fin 2 → Fin q)} (hUcard : #U = 2 * q)
    (hrow2 : ∀ r : Fin q, #(U ∩ hammingRow r) = 2)
    (hcol2 : ∀ c : Fin q, #(U ∩ hammingCol c) = 2)
    {a b c d : Fin q} (hab : a ≠ b) (hcd : c ≠ d)
    (had : ![a, d] ∈ U) (hbc : ![b, c] ∈ U) (hbd : ![b, d] ∈ U) (hac_not : ![a, c] ∉ U) :
    2 ≤ ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim := by
  have hx_mem_row : ![a, d] ∈ U ∩ hammingRow a :=
    Finset.mem_inter.mpr ⟨had, mem_hammingRow.mpr rfl⟩
  have hy_mem_col : ![b, c] ∈ U ∩ hammingCol c :=
    Finset.mem_inter.mpr ⟨hbc, mem_hammingCol.mpr rfl⟩
  have hux_pos : 0 < #((U ∩ hammingRow a).erase ![a, d]) := by
    rw [Finset.card_erase_of_mem hx_mem_row, hrow2 a]; omega
  have huy_pos : 0 < #((U ∩ hammingCol c).erase ![b, c]) := by
    rw [Finset.card_erase_of_mem hy_mem_col, hcol2 c]; omega
  obtain ⟨ux, hux_er⟩ := Finset.card_pos.mp hux_pos
  obtain ⟨uy, huy_er⟩ := Finset.card_pos.mp huy_pos
  obtain ⟨hux_ne, hux_inter⟩ := Finset.mem_erase.mp hux_er
  obtain ⟨huy_ne, huy_inter⟩ := Finset.mem_erase.mp huy_er
  obtain ⟨huxU, hux0_row⟩ := Finset.mem_inter.mp hux_inter
  obtain ⟨huyU, huy1_col⟩ := Finset.mem_inter.mp huy_inter
  have hux0 : ux 0 = a := mem_hammingRow.mp hux0_row
  have huy1 : uy 1 = c := mem_hammingCol.mp huy1_col
  have hux1_ne_d : ux 1 ≠ d := fun h1 ↦ hux_ne (eq_vec_two hux0 h1)
  have hux1_ne_c : ux 1 ≠ c := fun h1 ↦ hac_not (eq_vec_two hux0 h1 ▸ huxU)
  have huy0_ne_b : uy 0 ≠ b := fun h0 ↦ huy_ne (eq_vec_two h0 huy1)
  have huy0_ne_a : uy 0 ≠ a := fun h0 ↦ hac_not (eq_vec_two h0 huy1 ▸ huyU)
  let A : Finset (Fin 2 → Fin q) := (U ∩ hammingRow a) ∪ (U ∩ hammingCol d)
  let B : Finset (Fin 2 → Fin q) := (U ∩ hammingRow b) ∪ (U ∩ hammingCol c)
  have hA_le : #A ≤ 3 := by
    have hsum := Finset.card_union_add_card_inter (U ∩ hammingRow a) (U ∩ hammingCol d)
    have hint : 1 ≤ #((U ∩ hammingRow a) ∩ (U ∩ hammingCol d)) :=
      Finset.one_le_card.mpr ⟨![a, d], Finset.mem_inter.mpr
        ⟨hx_mem_row, Finset.mem_inter.mpr ⟨had, mem_hammingCol.mpr rfl⟩⟩⟩
    rw [hrow2 a, hcol2 d] at hsum
    dsimp only [A]; omega
  have hB_le : #B ≤ 3 := by
    have hsum := Finset.card_union_add_card_inter (U ∩ hammingRow b) (U ∩ hammingCol c)
    have hint : 1 ≤ #((U ∩ hammingRow b) ∩ (U ∩ hammingCol c)) :=
      Finset.one_le_card.mpr ⟨![b, c], Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨hbc, mem_hammingRow.mpr rfl⟩, hy_mem_col⟩⟩
    rw [hrow2 b, hcol2 c] at hsum
    dsimp only [B]; omega
  have hAB_le : #(A ∪ B) ≤ 5 := by
    have hsum := Finset.card_union_add_card_inter A B
    have hbd_A : ![b, d] ∈ A := Finset.mem_union_right _
      (Finset.mem_inter.mpr ⟨hbd, mem_hammingCol.mpr rfl⟩)
    have hbd_B : ![b, d] ∈ B := Finset.mem_union_left _
      (Finset.mem_inter.mpr ⟨hbd, mem_hammingRow.mpr rfl⟩)
    have hint : 1 ≤ #(A ∩ B) :=
      Finset.one_le_card.mpr ⟨![b, d], Finset.mem_inter.mpr ⟨hbd_A, hbd_B⟩⟩
    omega
  have hu₀_ex : ∃ u₀ ∈ U, u₀ ∉ A ∪ B := by
    by_contra hall
    push Not at hall
    have hle := (Finset.card_le_card hall).trans hAB_le
    omega
  obtain ⟨u₀, hu₀U, hu₀_not⟩ := hu₀_ex
  have hu₀_x : ¬ (uniformHammingGraph 2 q).Adj u₀ ![a, d] := fun hadj ↦ by
    rcases uniformHammingGraph_two_adj_iff.mp hadj with ⟨-, h1⟩ | ⟨h0, -⟩
    · exact hu₀_not (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hu₀U, mem_hammingCol.mpr h1⟩)))
    · exact hu₀_not (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hu₀U, mem_hammingRow.mpr h0⟩)))
  have hu₀_y : ¬ (uniformHammingGraph 2 q).Adj u₀ ![b, c] := fun hadj ↦ by
    rcases uniformHammingGraph_two_adj_iff.mp hadj with ⟨-, h1⟩ | ⟨h0, -⟩
    · exact hu₀_not (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hu₀U, mem_hammingCol.mpr h1⟩)))
    · exact hu₀_not (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_inter.mpr ⟨hu₀U, mem_hammingRow.mpr h0⟩)))
  have hxy_ne : (![a, d] : Fin 2 → Fin q) ≠ ![b, c] := fun h ↦ hab (congrFun h 0)
  exact two_le_vcDim_induce_of_witnesses had hbc hxy_ne hu₀U huxU huyU hbd hu₀_x hu₀_y
    (uniformHammingGraph_two_adj_iff.mpr (Or.inr ⟨hux0, hux1_ne_d⟩))
    (fun hadj ↦ by
      rcases uniformHammingGraph_two_adj_iff.mp hadj with ⟨-, h1⟩ | ⟨h0, -⟩
      · exact hux1_ne_c h1
      · exact hab (hux0.symm.trans h0))
    (fun hadj ↦ by
      rcases uniformHammingGraph_two_adj_iff.mp hadj with ⟨-, h1⟩ | ⟨h0, -⟩
      · exact hcd (huy1.symm.trans h1)
      · exact huy0_ne_a h0)
    (uniformHammingGraph_two_adj_iff.mpr (Or.inl ⟨huy0_ne_b, huy1⟩))
    (uniformHammingGraph_two_adj_iff.mpr (Or.inl ⟨hab.symm, rfl⟩))
    (uniformHammingGraph_two_adj_iff.mpr (Or.inr ⟨rfl, hcd.symm⟩))

/-- For odd `q ≥ 3`, every vertex subset `U : Finset (Fin 2 → Fin q)` of $H(2, q)$ with
`2 * q ≤ #U` induces a subgraph of VC-dimension at least `2`. -/
theorem two_le_vcDim_induce_two_of_odd {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (U : Finset (Fin 2 → Fin q)) (hU : 2 * q ≤ #U) :
    2 ≤ ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim := by
  obtain ⟨U', hU'sub, hU'card⟩ := Finset.exists_subset_card_eq hU
  refine le_trans ?_ (vcDim_induce_mono (uniformHammingGraph 2 q) hU'sub)
  by_cases hrow3 : ∃ r : Fin q, 3 ≤ #(U' ∩ hammingRow r)
  · obtain ⟨r, hr⟩ := hrow3
    have hline : hammingRow r = hammingLine 1 (fun _ ↦ r) :=
      (hammingLine_one_eq_hammingRow (fun _ ↦ r)).symm
    have hoff : ∃ u₀ ∈ U', u₀ ∉ hammingLine 1 (fun _ ↦ r) := by
      by_contra hall; push Not at hall
      have hle := (Finset.card_le_card hall).trans_eq (card_hammingLine 1 (fun _ ↦ r))
      omega
    exact two_le_vcDim_induce_of_three_collinear_and_off_line (hline ▸ hr) hoff
  · by_cases hcol3 : ∃ c : Fin q, 3 ≤ #(U' ∩ hammingCol c)
    · obtain ⟨c, hc⟩ := hcol3
      have hline : hammingCol c = hammingLine 0 (fun _ ↦ c) :=
        (hammingLine_zero_eq_hammingCol (fun _ ↦ c)).symm
      have hoff : ∃ u₀ ∈ U', u₀ ∉ hammingLine 0 (fun _ ↦ c) := by
        by_contra hall; push Not at hall
        have hle := (Finset.card_le_card hall).trans_eq (card_hammingLine 0 (fun _ ↦ c))
        omega
      exact two_le_vcDim_induce_of_three_collinear_and_off_line (hline ▸ hc) hoff
    · push Not at hrow3 hcol3
      have hrow2 : ∀ r : Fin q, #(U' ∩ hammingRow r) = 2 := fun r ↦ by
        have hiff := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin q)))
          (f := fun r ↦ #(U' ∩ hammingRow r)) (g := fun _ ↦ 2)
          (fun r _ ↦ Nat.lt_succ_iff.mp (hrow3 r))
        refine hiff.mp ?_ r (Finset.mem_univ r)
        rw [sum_card_inter_hammingRow, hU'card]
        simp [mul_comm]
      have hcol2 : ∀ c : Fin q, #(U' ∩ hammingCol c) = 2 := fun c ↦ by
        have hiff := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin q)))
          (f := fun c ↦ #(U' ∩ hammingCol c)) (g := fun _ ↦ 2)
          (fun c _ ↦ Nat.lt_succ_iff.mp (hcol3 c))
        refine hiff.mp ?_ c (Finset.mem_univ c)
        rw [sum_card_inter_hammingCol, hU'card]
        simp [mul_comm]
      obtain ⟨a, b, c, d, hab, hcd, had, hbc, hbd, hac_not⟩ :=
        exists_incomplete_corner_of_two_per_line hodd hU'card hrow2 hcol2
      exact two_le_vcDim_of_incomplete_corner hq hU'card hrow2 hcol2 hab hcd had hbc hbd hac_not

/-- For odd `q ≥ 3`, there exists a vertex subset `U` of $H(2, q)$ of size `2 * q - 1` whose
induced subgraph has VC-dimension `1`. -/
theorem exists_subset_two_card_two_mul_sub_one_vcDim_eq_one_of_odd {q : ℕ} (hq : 3 ≤ q)
    (hodd : Odd q) :
    ∃ U : Finset (Fin 2 → Fin q),
      #U = 2 * q - 1 ∧
        ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 1 := by
  refine ⟨boxPackingSet q, ?_, vcDim_induce_boxPackingSet (by omega)⟩
  rw [card_boxPackingSet, Nat.odd_iff.mp hodd]

/-- For even `q ≥ 2`, there exists a vertex subset `U` of $H(2, q)$ of size `2 * q` whose induced
subgraph has VC-dimension `1`. -/
theorem exists_subset_two_card_two_mul_vcDim_eq_one_of_even {q : ℕ} (hq : 2 ≤ q)
    (heven : Even q) :
    ∃ U : Finset (Fin 2 → Fin q),
      #U = 2 * q ∧
        ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 1 := by
  refine ⟨boxPackingSet q, ?_, vcDim_induce_boxPackingSet hq⟩
  rw [card_boxPackingSet, Nat.even_iff.mp heven, Nat.sub_zero]

/-- **Sharp VC-dimension `2` threshold in $H(2, q)$ for odd `q ≥ 3`**: every subset `U` with
`2 * q ≤ #U` has induced VC-dimension at least `2`, while there exists a subset of size `2 * q - 1`
with induced VC-dimension `1`. -/
theorem vcDim_two_odd_and_tight {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    (∀ U : Finset (Fin 2 → Fin q), 2 * q ≤ #U →
      2 ≤ ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim) ∧
    (∃ U : Finset (Fin 2 → Fin q), #U = 2 * q - 1 ∧
      ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 1) :=
  ⟨two_le_vcDim_induce_two_of_odd hq hodd,
    exists_subset_two_card_two_mul_sub_one_vcDim_eq_one_of_odd hq hodd⟩

/-- **Sharp VC-dimension `2` threshold in $H(2, q)$ for even `q ≥ 3`**: every subset `U` with
`2 * q + 1 ≤ #U` has induced VC-dimension at least `2`, while there exists a subset of size `2 * q`
with induced VC-dimension `1`. -/
theorem vcDim_two_even_and_tight {q : ℕ} (hq : 3 ≤ q) (heven : Even q) :
    (∀ U : Finset (Fin 2 → Fin q), 2 * q + 1 ≤ #U →
      2 ≤ ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim) ∧
    (∃ U : Finset (Fin 2 → Fin q), #U = 2 * q ∧
      ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 1) :=
  ⟨two_le_vcDim_induce_two_of_two_mul_lt_card hq,
    exists_subset_two_card_two_mul_vcDim_eq_one_of_even (by omega) heven⟩

end OddAlphabetBound

/-! ### 5. Concrete Intended-Domain Benchmarks on $H(2, 3)$ and $H(2, 4)$ -/

section ConcreteBenchmarks

/-- In $H(2, 3)$, `boxPackingSet 3` has exact size `5 = 2 * 3 - 1` and induced VC-dimension `1`. -/
theorem card_boxPackingSet_three_and_vcDim :
    #(boxPackingSet 3) = 5 ∧
      ((uniformHammingGraph 2 3).induce
        (boxPackingSet 3 : Set (Fin 2 → Fin 3))).vcDim = 1 :=
  ⟨card_boxPackingSet 3, vcDim_induce_boxPackingSet (by decide)⟩

/-- In $H(2, 4)$, `boxPackingSet 4` has exact size `8 = 2 * 4` and induced VC-dimension `1`. -/
theorem card_boxPackingSet_four_and_vcDim :
    #(boxPackingSet 4) = 8 ∧
      ((uniformHammingGraph 2 4).induce
        (boxPackingSet 4 : Set (Fin 2 → Fin 4))).vcDim = 1 :=
  ⟨card_boxPackingSet 4, vcDim_induce_boxPackingSet (by decide)⟩

/-- Concrete `6`-vertex benchmark in $H(2, 3)$ strictly extending `boxPackingSet 3` and attaining
induced VC-dimension at least `2`. -/
theorem exists_superset_boxPackingSet_three_card_six_two_le_vcDim :
    ∃ U : Finset (Fin 2 → Fin 3),
      boxPackingSet 3 ⊂ U ∧ #U = 6 ∧
        2 ≤ ((uniformHammingGraph 2 3).induce (U : Set (Fin 2 → Fin 3))).vcDim := by
  let U : Finset (Fin 2 → Fin 3) := insert ![0, 2] (boxPackingSet 3)
  have hnot : (![0, 2] : Fin 2 → Fin 3) ∉ boxPackingSet 3 := by
    rw [mem_boxPackingSet_iff_div_two_eq]; decide
  have hcard : #U = 6 := by
    rw [Finset.card_insert_of_notMem hnot, card_boxPackingSet]
  exact ⟨U, Finset.ssubset_insert hnot, hcard,
    two_le_vcDim_induce_two_of_odd (by decide) ⟨1, rfl⟩ U (by omega)⟩

/-- Concrete `9`-vertex benchmark in $H(2, 4)$ strictly extending `boxPackingSet 4` and attaining
induced VC-dimension at least `2`. -/
theorem exists_superset_boxPackingSet_four_card_nine_two_le_vcDim :
    ∃ U : Finset (Fin 2 → Fin 4),
      boxPackingSet 4 ⊂ U ∧ #U = 9 ∧
        2 ≤ ((uniformHammingGraph 2 4).induce (U : Set (Fin 2 → Fin 4))).vcDim := by
  let U : Finset (Fin 2 → Fin 4) := insert ![0, 2] (boxPackingSet 4)
  have hnot : (![0, 2] : Fin 2 → Fin 4) ∉ boxPackingSet 4 := by
    rw [mem_boxPackingSet_iff_div_two_eq]; decide
  have hcard : #U = 9 := by
    rw [Finset.card_insert_of_notMem hnot, card_boxPackingSet]
  exact ⟨U, Finset.ssubset_insert hnot, hcard,
    two_le_vcDim_induce_two_of_two_mul_lt_card (by decide) U (by omega)⟩

end ConcreteBenchmarks

end Papers.arxiv_2505_14641
