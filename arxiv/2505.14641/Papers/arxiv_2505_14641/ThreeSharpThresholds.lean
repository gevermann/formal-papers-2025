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

public import Papers.arxiv_2505_14641.VCDimThree

/-!
# Small-Alphabet Obstructions and Quaternary Thresholds for Induced VC-Dimension Three

This module establishes the carrier-cardinality and small-alphabet obstructions on $H(3, q)$ and
$H(d, q)$ ($q \in \{2, 3, 4\}$) accompanying Section 1 and Section 4.3 of *VC-dimension of subsets
of Hamming graphs* (`arXiv:2505.14641v1`) by Christopher Housholder, Layna Mangiapanello, and
Steven Senger:

1. **Ambient carrier and binary alphabet cardinality obstructions**:
   * On the literal three-dimensional Hamming graph $H(3, q)$, `#U ≤ q ^ 3 < 3 * q ^ (d - 1)`
     whenever `4 ≤ d` and `2 ≤ q`, so no vertex subset `U : Finset (Fin 3 → Fin q)` has size
     `3 * q ^ (d - 1)` (`not_exists_subset_three_card_three_mul_pow`, yielding the
     negated-universal refutation `not_forall_subset_three_card_three_mul_pow_vcDim_le_two`).
   * On the binary Hamming graph $H(d, 2)$ (`1 ≤ d`),
     `#U ≤ 2 ^ d = 2 * 2 ^ (d - 1) < 3 * 2 ^ (d - 1)`, so no vertex subset
     `U : Finset (Fin d → Fin 2)` has size `3 * 2 ^ (d - 1)`
     (`not_exists_subset_card_three_mul_two_pow`).
2. **Ternary alphabet `q = 3` obstruction (`3 ≤ d`)**:
   * Every ternary Hamming graph $H(d, 3)$ with `3 ≤ d` has exact VC-dimension `3`, proved by
     shattering `{![0, 0, 1], ![0, 1, 0], ![1, 0, 0]}` in $H(3, 3)$ and embedding $H(3, 3)$ into
     $H(d, 3)$ (`vcDim_uniformHammingGraph_three_eq_three`).
   * Since `3 * 3 ^ (d - 1) = 3 ^ d`, the unique subset `U : Finset (Fin d → Fin 3)` of size
     `3 * 3 ^ (d - 1)` is `Finset.univ`, whose induced subgraph has VC-dimension `3` rather than
     at most `2` (`vcDim_induce_eq_three_of_card_eq_three_mul_three_pow`,
     `not_exists_subset_card_three_mul_three_pow_vcDim_le_two`).
3. **Quaternary alphabet `q = 4` double-counting threshold on $H(3, 4)$ and $H(d, 4)$ (`3 ≤ d`)**:
   * Every subset `U : Finset (Fin 3 → Fin 4)` with `48 ≤ #U` induces a subgraph of $H(3, 4)$ of
     VC-dimension `3` (`vcDim_induce_three_four_eq_three_of_card_ge_forty_eight`),
     proved by `2`-plane slice bounds forcing `3` points of `U` (and `1` complement point) on every
     rectilinear line, `7`-point `2 × 2 × 2` subcube shattering, and incidence double counting
     across the `216` subcubes in `Fin 3 → Fin 4`.
   * Partitioning $H(d, 4)$ into `4 ^ (d - 3)` isometric `3`-cube slices lifts the `48`-point
     threshold to `3 * 4 ^ (d - 1) ≤ #U` for all `3 ≤ d`
     (`vcDim_induce_four_eq_three_of_three_mul_pow_le_card`), refuting the existence of
     a subset of size `3 * 4 ^ (d - 1)` with induced VC-dimension at most `2` for `q = 4` and all
     `3 ≤ d` (`not_exists_subset_card_three_mul_four_pow_vcDim_le_two`, yielding the
     negated-universal refutation `not_forall_subset_card_three_mul_pow_vcDim_le_two` and
     specialized to `d = 4, q = 4` in
     `not_exists_subset_four_four_card_one_ninety_two_vcDim_le_two`).

## Main declarations

* `Papers.arxiv_2505_14641.not_exists_subset_three_card_three_mul_pow`,
  `Papers.arxiv_2505_14641.not_forall_subset_three_card_three_mul_pow_vcDim_le_two`,
  `Papers.arxiv_2505_14641.not_exists_subset_card_three_mul_two_pow`.
* `Papers.arxiv_2505_14641.vcDim_uniformHammingGraph_three_eq_three`,
  `Papers.arxiv_2505_14641.vcDim_induce_eq_three_of_card_eq_three_mul_three_pow`,
  `Papers.arxiv_2505_14641.not_exists_subset_card_three_mul_three_pow_vcDim_le_two`.
* `Papers.arxiv_2505_14641.vcDim_induce_three_four_eq_three_of_card_ge_forty_eight`,
  `Papers.arxiv_2505_14641.vcDim_induce_four_eq_three_of_three_mul_pow_le_card`,
  `Papers.arxiv_2505_14641.not_exists_subset_card_three_mul_four_pow_vcDim_le_two`,
  `Papers.arxiv_2505_14641.not_forall_subset_card_three_mul_pow_vcDim_le_two`.
* `Papers.arxiv_2505_14641.not_exists_subset_four_four_card_one_ninety_two_vcDim_le_two`,
  `Papers.arxiv_2505_14641.vcDim_induce_three_four_hyperplane_complement_eq_three`,
  `Papers.arxiv_2505_14641.vcDim_induce_four_four_hyperplane_complement_eq_three`.

## Source correspondence

Corresponds to `hammingVC.tex` (`arXiv:2505.14641v1`):
* Section 1 (`\label{3sharp4+}`, lines 88–93) and Section 4.3 (`\label{3diagonals}`, lines
  261–285): small-alphabet and carrier-cardinality counterexamples complementing the `q ≥ 6`
  three-diagonal construction.

## Formalization Notes

In `hammingVC.tex` (`arXiv:2505.14641v1`), Proposition 1.7
(`\label{3sharp4+}`, line 91) states that for all natural numbers `d, q ≥ 2`, there exists a subset
`U` of the vertices of $H(3, q)$ of size `|U| = 3 q ^ (d - 1)` whose induced subgraph has
VC-dimension at most `2` (asserted in lines 88–89 to show that Corollary 1.4 `\label{phpCor}` is
sharp for `d, q ≥ 4`). Section 4.3 (Lemma 4.2 `\label{3diagonals}`, lines 281–284) works instead in
$H(d, q)$ and notes that its three-diagonal construction requires `d ≥ 3` and `q ≥ 6`. Proposition
1.7 as printed admits four families of counterexamples, summarized in the direct negated-universal
refutations on $H(3, q)$ (`not_forall_subset_three_card_three_mul_pow_vcDim_le_two`) and on
$H(d, q)$ (`not_forall_subset_card_three_mul_pow_vcDim_le_two`):
1. On the printed carrier $H(3, q)$, `|V(H(3, q))| = q ^ 3 < 3 q ^ (d - 1)` for all `d ≥ 4` and
   `q ≥ 2` (`not_exists_subset_three_card_three_mul_pow`,
   `not_forall_subset_three_card_three_mul_pow_vcDim_le_two`).
2. On $H(d, 2)$ (`d ≥ 1`), `|V(H(d, 2))| = 2 ^ d < 3 · 2 ^ (d - 1)`
   (`not_exists_subset_card_three_mul_two_pow`).
3. On $H(d, 3)$ (`d ≥ 3`), `3 · 3 ^ (d - 1) = 3 ^ d = |V(H(d, 3))|`, forcing `U = Finset.univ`,
   which has induced VC-dimension `3`
   (`not_exists_subset_card_three_mul_three_pow_vcDim_le_two`).
4. On $H(d, 4)$ (`d ≥ 3`, including `d ≥ 4, q = 4` within Corollary 1.4's parameter regime), every
   subset `U` of size `|U| ≥ 3 · 4 ^ (d - 1)` already has induced VC-dimension `3`, so the sharp
   threshold at `q = 4` is strictly smaller than `3 · 4 ^ (d - 1) + 1`
   (`vcDim_induce_three_four_eq_three_of_card_ge_forty_eight`,
   `vcDim_induce_four_eq_three_of_three_mul_pow_le_card`,
   `not_exists_subset_card_three_mul_four_pow_vcDim_le_two`,
   `not_forall_subset_card_three_mul_pow_vcDim_le_two`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_14641

open SimpleGraph

/-! ### 1. Carrier-Cardinality and Binary Alphabet Obstructions -/

section CardinalityObstructions

/-- For `4 ≤ d` and `2 ≤ q`, `Fin 3 → Fin q` has cardinality `q ^ 3 < 3 * q ^ (d - 1)`, so no
vertex subset `U` of $H(3, q)$ has cardinality `3 * q ^ (d - 1)`. -/
theorem not_exists_subset_three_card_three_mul_pow {d q : ℕ} (hd : 4 ≤ d) (hq : 2 ≤ q) :
    ¬ ∃ U : Finset (Fin 3 → Fin q), #U = 3 * q ^ (d - 1) := by
  rintro ⟨U, hU⟩
  have hle : #U ≤ q ^ 3 := by
    simpa using U.card_le_univ
  have hq3 : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
  have hpow : q ^ 3 ≤ q ^ (d - 1) :=
    Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 3 ≤ d - 1)
  omega

/-- Direct negated-universal refutation on $H(3, q)$: not for all `2 ≤ d` and `2 ≤ q` does
there exist `U : Finset (Fin 3 → Fin q)` with `#U = 3 * q ^ (d - 1)` and induced VC-dimension
at most `2` (witnessed at `d = 4, q = 2`). -/
theorem not_forall_subset_three_card_three_mul_pow_vcDim_le_two :
    ¬ ∀ d q : ℕ, 2 ≤ d → 2 ≤ q → ∃ U : Finset (Fin 3 → Fin q),
      #U = 3 * q ^ (d - 1) ∧
        ((uniformHammingGraph 3 q).induce (U : Set (Fin 3 → Fin q))).vcDim ≤ 2 := by
  intro h
  obtain ⟨U, hU, _⟩ := h 4 2 (by decide) (by decide)
  exact not_exists_subset_three_card_three_mul_pow (by decide) (by decide) ⟨U, hU⟩

/-- For `1 ≤ d`, `Fin d → Fin 2` has cardinality `2 ^ d = 2 * 2 ^ (d - 1) < 3 * 2 ^ (d - 1)`, so
no vertex subset `U` of $H(d, 2)$ has cardinality `3 * 2 ^ (d - 1)`. -/
theorem not_exists_subset_card_three_mul_two_pow {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∃ U : Finset (Fin d → Fin 2), #U = 3 * 2 ^ (d - 1) := by
  rintro ⟨U, hU⟩
  have hle : #U ≤ 2 ^ d := by
    simpa using U.card_le_univ
  have hd_eq : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd]
    rw [pow_succ']
  have hpos : 0 < 2 ^ (d - 1) := Nat.two_pow_pos (d - 1)
  omega

end CardinalityObstructions

/-! ### 2. 3D Coordinate Helpers, 3-Cube Embeddings & Ternary Alphabet Obstruction (`q = 3`) -/

section TernaryObstruction

private lemma vec2_eta3 {α : Type*} (x : Fin 2 → α) : ![x 0, x 1] = x := by
  ext i; fin_cases i <;> rfl

private lemma vec3_eta {α : Type*} (x : Fin 3 → α) : ![x 0, x 1, x 2] = x := by
  ext i; fin_cases i <;> rfl

private lemma vec3_eq_iff {α : Type*} {a₀ a₁ a₂ b₀ b₁ b₂ : α} :
    (![a₀, a₁, a₂] : Fin 3 → α) = ![b₀, b₁, b₂] ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
    fun ⟨h0, h1, h2⟩ ↦ by subst h0 h1 h2; rfl⟩

private lemma uniformHammingGraph_three_adj_iff {q : ℕ} {a₀ a₁ a₂ b₀ b₁ b₂ : Fin q} :
    (uniformHammingGraph 3 q).Adj ![a₀, a₁, a₂] ![b₀, b₁, b₂] ↔
      (a₀ ≠ b₀ ∧ a₁ = b₁ ∧ a₂ = b₂) ∨
      (a₀ = b₀ ∧ a₁ ≠ b₁ ∧ a₂ = b₂) ∨
      (a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ ≠ b₂) := by
  rw [uniformHammingGraph_adj]
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · exact Or.inl ⟨by simpa using hne,
        by simpa using heq 1 (by decide), by simpa using heq 2 (by decide)⟩
    · exact Or.inr (Or.inl ⟨by simpa using heq 0 (by decide),
        by simpa using hne, by simpa using heq 2 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨by simpa using heq 0 (by decide),
        by simpa using heq 1 (by decide), by simpa using hne⟩)
  · rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨0, by simpa using h0, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨1, by simpa using h1, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨2, by simpa using h2, fun j hj ↦ by fin_cases j <;> simp_all⟩

private lemma vcDim_induce_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.induce ((Finset.univ : Finset V) : Set V)).vcDim = G.vcDim :=
  vcDim_eq_of_iso
    { toEquiv :=
        { toFun := fun x ↦ x.1
          invFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }

private def hammingCubeEmb {d q : ℕ} (hd : 3 ≤ d) (tail : Fin (d - 3) → Fin q) :
    uniformHammingGraph 3 q ↪g uniformHammingGraph d q where
  toEmbedding :=
    ⟨fun x i ↦ if hi : i.val < 3 then x ⟨i.val, hi⟩ else tail ⟨i.val - 3, by omega⟩,
      fun x y hxy ↦ funext fun k ↦ by
        simpa only [k.isLt, ↓reduceDIte] using congrFun hxy ⟨k.val, by omega⟩⟩
  map_rel_iff' {x y} := by
    let f : (Fin 3 → Fin q) → (Fin d → Fin q) := fun w i ↦
      if hi : i.val < 3 then w ⟨i.val, hi⟩ else tail ⟨i.val - 3, by omega⟩
    let embIdx : Fin 3 ↪ Fin d := ⟨fun k ↦ ⟨k.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hfilter : (Finset.univ.filter fun i : Fin d ↦ f x i ≠ f y i) =
        (Finset.univ.filter fun k : Fin 3 ↦ x k ≠ y k).map embIdx := by
      ext i
      simp only [embIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      by_cases hi : i.val < 3
      · exact ⟨fun h ↦ ⟨⟨i.val, hi⟩, by simpa only [f, hi, ↓reduceDIte] using h, rfl⟩,
          by rintro ⟨k, hk, rfl⟩
             change f x ⟨k.val, _⟩ ≠ f y ⟨k.val, _⟩
             simpa only [f, k.isLt, ↓reduceDIte] using hk⟩
      · exact ⟨fun h ↦ by simp only [f, hi, ↓reduceDIte, ne_eq, not_true_eq_false] at h,
          by rintro ⟨k, -, rfl⟩; exact (hi k.isLt).elim⟩
    change (uniformHammingGraph d q).Adj (f x) (f y) ↔ (uniformHammingGraph 3 q).Adj x y
    rw [uniformHammingGraph_adj_iff_hammingDist_eq_one,
      uniformHammingGraph_adj_iff_hammingDist_eq_one, hammingDist, hfilter, Finset.card_map,
      hammingDist]

private lemma hammingCubeEmb_apply {d q : ℕ} (hd : 3 ≤ d) (tail : Fin (d - 3) → Fin q)
    (x : Fin 3 → Fin q) (i : Fin d) :
    hammingCubeEmb hd tail x i =
      if hi : i.val < 3 then x ⟨i.val, hi⟩ else tail ⟨i.val - 3, by omega⟩ := rfl

private lemma three_le_vcDim_uniformHammingGraph_three_three :
    3 ≤ (uniformHammingGraph 3 3).vcDim := by
  rw [← vcDim_induce_univ (uniformHammingGraph 3 3)]
  refine three_le_vcDim_induce_of_witnesses
    (G := uniformHammingGraph 3 3) (U := Finset.univ)
    (x := ![0, 0, 1]) (y := ![0, 1, 0]) (z := ![1, 0, 0])
    (u₀ := ![2, 2, 2])
    (ux := ![0, 0, 2]) (uy := ![0, 2, 0]) (uz := ![2, 0, 0])
    (uxy := ![0, 1, 1]) (uxz := ![1, 0, 1]) (uyz := ![1, 1, 0])
    (u₃ := ![0, 0, 0])
    (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
    (by simp) (by simp) (by simp)
    (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
    (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    rw [uniformHammingGraph_three_adj_iff]
    decide

/-- For every `3 ≤ d`, the ternary Hamming graph $H(d, 3)$ has VC-dimension `3`. -/
theorem vcDim_uniformHammingGraph_three_eq_three {d : ℕ} (hd : 3 ≤ d) :
    (uniformHammingGraph d 3).vcDim = 3 := by
  apply le_antisymm (vcDim_uniformHammingGraph_le_three d 3)
  exact three_le_vcDim_uniformHammingGraph_three_three.trans
    (vcDim_le_of_embedding (hammingCubeEmb hd (fun _ ↦ 0)))

/-- For `3 ≤ d`, any vertex subset `U : Finset (Fin d → Fin 3)` of $H(d, 3)$ of cardinality
`3 * 3 ^ (d - 1)` equals `Finset.univ` and therefore induces a subgraph of VC-dimension `3`. -/
theorem vcDim_induce_eq_three_of_card_eq_three_mul_three_pow {d : ℕ} (hd : 3 ≤ d)
    {U : Finset (Fin d → Fin 3)} (hU : #U = 3 * 3 ^ (d - 1)) :
    ((uniformHammingGraph d 3).induce (U : Set (Fin d → Fin 3))).vcDim = 3 := by
  have hd_pow : 3 * 3 ^ (d - 1) = 3 ^ d := by
    conv_rhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ']
  have huniv : U = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa [hd_pow] using hU
  rw [huniv, vcDim_induce_univ, vcDim_uniformHammingGraph_three_eq_three hd]

/-- For `3 ≤ d`, there is no vertex subset `U` of $H(d, 3)$ of cardinality `3 * 3 ^ (d - 1)` whose
induced subgraph has VC-dimension at most `2`. -/
theorem not_exists_subset_card_three_mul_three_pow_vcDim_le_two {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ U : Finset (Fin d → Fin 3),
      #U = 3 * 3 ^ (d - 1) ∧
        ((uniformHammingGraph d 3).induce (U : Set (Fin d → Fin 3))).vcDim ≤ 2 := by
  rintro ⟨U, hU, hle⟩
  have h3 := vcDim_induce_eq_three_of_card_eq_three_mul_three_pow hd hU
  omega

end TernaryObstruction

/-! ### 3. Quaternary Alphabet `q = 4`: `48`-Point Threshold on $H(3, 4)$ -/

section QuaternaryCube

private def insertCoord3 {α : Type*} (k : Fin 3) (v : α) (x : Fin 2 → α) : Fin 3 → α :=
  match k with
  | 0 => ![v, x 0, x 1]
  | 1 => ![x 0, v, x 1]
  | 2 => ![x 0, x 1, v]

private lemma insertCoord3_injective {α : Type*} (k : Fin 3) (v : α) :
    Function.Injective (insertCoord3 k v) := by
  intro x y hxy
  rw [← vec2_eta3 x, ← vec2_eta3 y]
  fin_cases k
  · obtain ⟨-, h0, h1⟩ := vec3_eq_iff.mp hxy; rw [h0, h1]
  · obtain ⟨h0, -, h1⟩ := vec3_eq_iff.mp hxy; rw [h0, h1]
  · obtain ⟨h0, h1, -⟩ := vec3_eq_iff.mp hxy; rw [h0, h1]

private def planeSlice3Emb {q : ℕ} (k : Fin 3) (v : Fin q) :
    uniformHammingGraph 2 q ↪g uniformHammingGraph 3 q where
  toEmbedding := ⟨insertCoord3 k v, insertCoord3_injective k v⟩
  map_rel_iff' {x y} := by
    have h2 : (uniformHammingGraph 2 q).Adj x y ↔
        (x 0 ≠ y 0 ∧ x 1 = y 1) ∨ (x 0 = y 0 ∧ x 1 ≠ y 1) := by
      rw [uniformHammingGraph_adj]
      refine ⟨fun ⟨i, hne, heq⟩ ↦ ?_, fun h ↦ ?_⟩
      · fin_cases i
        · exact Or.inl ⟨hne, heq 1 (by decide)⟩
        · exact Or.inr ⟨heq 0 (by decide), hne⟩
      · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact ⟨0, h0, fun j hj ↦ by fin_cases j <;> simp_all⟩
        · exact ⟨1, h1, fun j hj ↦ by fin_cases j <;> simp_all⟩
    change (uniformHammingGraph 3 q).Adj (insertCoord3 k v x) (insertCoord3 k v y) ↔
      (uniformHammingGraph 2 q).Adj x y
    rw [h2]
    fin_cases k <;>
      (dsimp only [insertCoord3]; rw [uniformHammingGraph_three_adj_iff]; simp)

private def planeSlice3Set {q : ℕ} (U : Finset (Fin 3 → Fin q)) (k : Fin 3) (v : Fin q) :
    Finset (Fin 2 → Fin q) :=
  Finset.univ.filter fun x ↦ insertCoord3 k v x ∈ U

private lemma map_planeSlice3Set {q : ℕ} (U : Finset (Fin 3 → Fin q)) (k : Fin 3) (v : Fin q) :
    (planeSlice3Set U k v).map (planeSlice3Emb k v).toEmbedding =
      U.filter fun z ↦ z k = v := by
  ext z
  simp only [planeSlice3Set, planeSlice3Emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun ⟨hzU, hzk⟩ ↦ ?_⟩
  · rintro ⟨x, hxU, rfl⟩
    refine ⟨hxU, ?_⟩
    fin_cases k <;> rfl
  · subst hzk
    fin_cases k
    · exact ⟨![z 1, z 2], by simpa [insertCoord3, vec3_eta] using hzU,
        by simp [insertCoord3, vec3_eta]⟩
    · exact ⟨![z 0, z 2], by simpa [insertCoord3, vec3_eta] using hzU,
        by simp [insertCoord3, vec3_eta]⟩
    · exact ⟨![z 0, z 1], by simpa [insertCoord3, vec3_eta] using hzU,
        by simp [insertCoord3, vec3_eta]⟩

private lemma vcDim_planeSlice3Set_le {q : ℕ} (U : Finset (Fin 3 → Fin q)) (k : Fin 3)
    (v : Fin q) :
    ((uniformHammingGraph 2 q).induce (planeSlice3Set U k v : Set (Fin 2 → Fin q))).vcDim ≤
      ((uniformHammingGraph 3 q).induce (U : Set (Fin 3 → Fin q))).vcDim := by
  rw [vcDim_induce_map_of_embedding (planeSlice3Emb k v) (planeSlice3Set U k v),
    map_planeSlice3Set]
  exact vcDim_induce_mono _ (Finset.filter_subset _ U)

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i; decide

private lemma fin_four_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

private lemma card_inter_hammingLine_eq_three_of_card_forty_eight {U : Finset (Fin 3 → Fin 4)}
    (hU : #U = 48)
    (hvc : ((uniformHammingGraph 3 4).induce (U : Set (Fin 3 → Fin 4))).vcDim < 3) :
    ∀ (i : Fin 3) (base : Fin 3 → Fin 4), #(U ∩ hammingLine i base) = 3 := by
  have hslice_le : ∀ (k : Fin 3) (v : Fin 4), #(planeSlice3Set U k v) ≤ 12 := fun k v ↦ by
    by_contra hgt; push Not at hgt
    have h3 := vcDim_induce_two_eq_three_of_three_mul_lt_card (by decide : 4 ≤ 4)
      (planeSlice3Set U k v) (by omega)
    have hle := vcDim_planeSlice3Set_le U k v
    omega
  have hslice_eq : ∀ (k : Fin 3) (v : Fin 4), #(planeSlice3Set U k v) = 12 := fun k v ↦ by
    have hsum : ∑ w : Fin 4, #(planeSlice3Set U k w) = 48 := by
      have hfib : #U = ∑ w : Fin 4, #(U.filter fun z ↦ z k = w) :=
        Finset.card_eq_sum_card_fiberwise fun z _ ↦ Finset.mem_univ (z k)
      have hcard_eq : ∀ w : Fin 4, #(planeSlice3Set U k w) = #(U.filter fun z ↦ z k = w) :=
        fun w ↦ by rw [← Finset.card_map (planeSlice3Emb k w).toEmbedding, map_planeSlice3Set]
      simp_rw [hcard_eq]
      exact hfib.symm.trans hU
    rw [Fin.sum_univ_four] at hsum
    have h0 := hslice_le k 0; have h1 := hslice_le k 1
    have h2 := hslice_le k 2; have h3 := hslice_le k 3
    rcases fin_four_cases v with rfl | rfl | rfl | rfl <;> omega
  have hno_line4 : ∀ (k : Fin 3) (v r c : Fin 4),
      #(planeSlice3Set U k v ∩ hammingRow r) ≤ 3 ∧
      #(planeSlice3Set U k v ∩ hammingCol c) ≤ 3 := fun k v r c ↦ by
    have hlt : ((uniformHammingGraph 2 4).induce
        (planeSlice3Set U k v : Set (Fin 2 → Fin 4))).vcDim < 3 :=
      (vcDim_planeSlice3Set_le U k v).trans_lt hvc
    refine ⟨?_, ?_⟩
    · by_contra hr4; push Not at hr4
      have h3 := vcDim_induce_two_four_eq_three_of_card_ge_twelve_of_line_four
        (hslice_eq k v).symm.le (Or.inl ⟨r, hr4⟩)
      omega
    · by_contra hc4; push Not at hc4
      have h3 := vcDim_induce_two_four_eq_three_of_card_ge_twelve_of_line_four
        (hslice_eq k v).symm.le (Or.inr ⟨c, hc4⟩)
      omega
  have hrow_eq : ∀ (k : Fin 3) (v r : Fin 4), #(planeSlice3Set U k v ∩ hammingRow r) = 3 :=
    fun k v r ↦ by
      have hsum := (sum_card_inter_hammingRow (planeSlice3Set U k v)).trans (hslice_eq k v)
      rw [Fin.sum_univ_four] at hsum
      have h0 := (hno_line4 k v 0 0).1; have h1 := (hno_line4 k v 1 0).1
      have h2 := (hno_line4 k v 2 0).1; have h3 := (hno_line4 k v 3 0).1
      rcases fin_four_cases r with rfl | rfl | rfl | rfl <;> omega
  have hcol_eq : ∀ (k : Fin 3) (v c : Fin 4), #(planeSlice3Set U k v ∩ hammingCol c) = 3 :=
    fun k v c ↦ by
      have hsum := (sum_card_inter_hammingCol (planeSlice3Set U k v)).trans (hslice_eq k v)
      rw [Fin.sum_univ_four] at hsum
      have h0 := (hno_line4 k v 0 0).2; have h1 := (hno_line4 k v 0 1).2
      have h2 := (hno_line4 k v 0 2).2; have h3 := (hno_line4 k v 0 3).2
      rcases fin_four_cases c with rfl | rfl | rfl | rfl <;> omega
  intro i base
  rcases fin_three_cases i with rfl | rfl | rfl
  · have hmap : (planeSlice3Set U 2 (base 2) ∩ hammingCol (base 1)).map
        (planeSlice3Emb 2 (base 2)).toEmbedding = U ∩ hammingLine 0 base := by
      ext z
      simp only [planeSlice3Set, planeSlice3Emb, Finset.mem_map, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and, mem_hammingCol,
        Function.Embedding.coeFn_mk, mem_hammingLine]
      refine ⟨?_, fun ⟨hzU, hzL⟩ ↦ ?_⟩
      · rintro ⟨x, ⟨hxU, hx1⟩, rfl⟩
        exact ⟨hxU, fun j hj ↦ by fin_cases j <;> simp_all [insertCoord3]⟩
      · have hz1 : z 1 = base 1 := hzL 1 (by decide)
        have hz2 : z 2 = base 2 := hzL 2 (by decide)
        have hz_eq : insertCoord3 2 (base 2) ![z 0, z 1] = z := by
          simp [insertCoord3, ← hz2, vec3_eta]
        exact ⟨![z 0, z 1], ⟨hz_eq.symm ▸ hzU, hz1⟩, hz_eq⟩
    rw [← hmap, Finset.card_map, hcol_eq 2 (base 2) (base 1)]
  · have hmap : (planeSlice3Set U 2 (base 2) ∩ hammingRow (base 0)).map
        (planeSlice3Emb 2 (base 2)).toEmbedding = U ∩ hammingLine 1 base := by
      ext z
      simp only [planeSlice3Set, planeSlice3Emb, Finset.mem_map, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and, mem_hammingRow,
        Function.Embedding.coeFn_mk, mem_hammingLine]
      refine ⟨?_, fun ⟨hzU, hzL⟩ ↦ ?_⟩
      · rintro ⟨x, ⟨hxU, hx0⟩, rfl⟩
        exact ⟨hxU, fun j hj ↦ by fin_cases j <;> simp_all [insertCoord3]⟩
      · have hz0 : z 0 = base 0 := hzL 0 (by decide)
        have hz2 : z 2 = base 2 := hzL 2 (by decide)
        have hz_eq : insertCoord3 2 (base 2) ![z 0, z 1] = z := by
          simp [insertCoord3, ← hz2, vec3_eta]
        exact ⟨![z 0, z 1], ⟨hz_eq.symm ▸ hzU, hz0⟩, hz_eq⟩
    rw [← hmap, Finset.card_map, hrow_eq 2 (base 2) (base 0)]
  · have hmap : (planeSlice3Set U 0 (base 0) ∩ hammingRow (base 1)).map
        (planeSlice3Emb 0 (base 0)).toEmbedding = U ∩ hammingLine 2 base := by
      ext z
      simp only [planeSlice3Set, planeSlice3Emb, Finset.mem_map, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and, mem_hammingRow,
        Function.Embedding.coeFn_mk, mem_hammingLine]
      refine ⟨?_, fun ⟨hzU, hzL⟩ ↦ ?_⟩
      · rintro ⟨x, ⟨hxU, hx0⟩, rfl⟩
        exact ⟨hxU, fun j hj ↦ by fin_cases j <;> simp_all [insertCoord3]⟩
      · have hz0 : z 0 = base 0 := hzL 0 (by decide)
        have hz1 : z 1 = base 1 := hzL 1 (by decide)
        have hz_eq : insertCoord3 0 (base 0) ![z 1, z 2] = z := by
          simp [insertCoord3, ← hz0, vec3_eta]
        exact ⟨![z 1, z 2], ⟨hz_eq.symm ▸ hzU, hz1⟩, hz_eq⟩
    rw [← hmap, Finset.card_map, hrow_eq 0 (base 0) (base 1)]

private def subcube3 (A B D : Finset (Fin 4)) : Finset (Fin 3 → Fin 4) :=
  Finset.univ.filter fun x ↦ x 0 ∈ A ∧ x 1 ∈ B ∧ x 2 ∈ D

@[simp]
private lemma mem_subcube3 {A B D : Finset (Fin 4)} {x : Fin 3 → Fin 4} :
    x ∈ subcube3 A B D ↔ x 0 ∈ A ∧ x 1 ∈ B ∧ x 2 ∈ D := by
  simp [subcube3]

private lemma exists_third_mem_hammingLine {q : ℕ} {U : Finset (Fin 3 → Fin q)}
    (i : Fin 3) {p w : Fin 3 → Fin q} (hpw : p ≠ w)
    (hline : #(U ∩ hammingLine i p) = 3) :
    ∃ u ∈ U, u ∈ hammingLine i p ∧ u ≠ p ∧ u ≠ w := by
  have hcard_pair : #({p, w} : Finset (Fin 3 → Fin q)) = 2 := Finset.card_pair hpw
  have hinter_le : #((U ∩ hammingLine i p) ∩ {p, w}) ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq hcard_pair
  have hsdiff_pos : 0 < #((U ∩ hammingLine i p) \ {p, w}) := by
    have hadd := Finset.card_sdiff_add_card_inter (U ∩ hammingLine i p) {p, w}
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hsdiff_pos
  obtain ⟨hu_in, hu_not⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨huU, huL⟩ := Finset.mem_inter.mp hu_in
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
  exact ⟨u, huU, huL, hu_not.1, hu_not.2⟩

private lemma adj_three_0 {q : ℕ} {x₀ y₀ x₁ x₂ : Fin q} (h0 : x₀ ≠ y₀) :
    (uniformHammingGraph 3 q).Adj ![x₀, x₁, x₂] ![y₀, x₁, x₂] :=
  uniformHammingGraph_three_adj_iff.mpr (Or.inl ⟨h0, rfl, rfl⟩)

private lemma adj_three_1 {q : ℕ} {x₀ x₁ y₁ x₂ : Fin q} (h1 : x₁ ≠ y₁) :
    (uniformHammingGraph 3 q).Adj ![x₀, x₁, x₂] ![x₀, y₁, x₂] :=
  uniformHammingGraph_three_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, h1, rfl⟩))

private lemma adj_three_2 {q : ℕ} {x₀ x₁ x₂ y₂ : Fin q} (h2 : x₂ ≠ y₂) :
    (uniformHammingGraph 3 q).Adj ![x₀, x₁, x₂] ![x₀, x₁, y₂] :=
  uniformHammingGraph_three_adj_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl, h2⟩))

private lemma not_adj_three_01 {q : ℕ} {x₀ x₁ x₂ y₀ y₁ y₂ : Fin q}
    (h0 : x₀ ≠ y₀) (h1 : x₁ ≠ y₁) :
    ¬ (uniformHammingGraph 3 q).Adj ![x₀, x₁, x₂] ![y₀, y₁, y₂] := by
  rw [uniformHammingGraph_three_adj_iff]
  rintro (⟨-, e1, -⟩ | ⟨e0, -, -⟩ | ⟨e0, -, -⟩)
  exacts [h1 e1, h0 e0, h0 e0]

private lemma not_adj_three_02 {q : ℕ} {x₀ x₁ x₂ y₀ y₁ y₂ : Fin q}
    (h0 : x₀ ≠ y₀) (h2 : x₂ ≠ y₂) :
    ¬ (uniformHammingGraph 3 q).Adj ![x₀, x₁, x₂] ![y₀, y₁, y₂] := by
  rw [uniformHammingGraph_three_adj_iff]
  rintro (⟨-, -, e2⟩ | ⟨e0, -, -⟩ | ⟨e0, -, -⟩)
  exacts [h2 e2, h0 e0, h0 e0]

private lemma not_adj_three_12 {q : ℕ} {x₀ x₁ x₂ y₀ y₁ y₂ : Fin q}
    (h1 : x₁ ≠ y₁) (h2 : x₂ ≠ y₂) :
    ¬ (uniformHammingGraph 3 q).Adj ![x₀, x₁, x₂] ![y₀, y₁, y₂] := by
  rw [uniformHammingGraph_three_adj_iff]
  rintro (⟨-, e1, -⟩ | ⟨-, -, e2⟩ | ⟨-, e1, -⟩)
  exacts [h1 e1, h2 e2, h1 e1]

private lemma three_le_vcDim_of_subcube3_compl_le_one {U : Finset (Fin 3 → Fin 4)}
    (hU : #U = 48)
    (hlineU : ∀ (i : Fin 3) (base : Fin 3 → Fin 4), #(U ∩ hammingLine i base) = 3)
    {A B D : Finset (Fin 4)} (hA : #A = 2) (hB : #B = 2) (hD : #D = 2)
    (hMC : #((Finset.univ \ U) ∩ subcube3 A B D) ≤ 1) :
    3 ≤ ((uniformHammingGraph 3 4).induce (U : Set (Fin 3 → Fin 4))).vcDim := by
  let M : Finset (Fin 3 → Fin 4) := Finset.univ \ U
  have hex_mstar : ∃ m_star ∈ subcube3 A B D, ∀ x ∈ subcube3 A B D, x ≠ m_star → x ∈ U := by
    rcases (M ∩ subcube3 A B D).eq_empty_or_nonempty with hemp | ⟨m, hm⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #A)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < #B)
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < #D)
      refine ⟨![a, b, d], mem_subcube3.mpr ⟨ha, hb, hd⟩, fun x hx _ ↦ by_contra fun hxU ↦ ?_⟩
      have hxM : x ∈ M ∩ subcube3 A B D :=
        Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, hx⟩
      exact Finset.notMem_empty x (hemp ▸ hxM)
    · refine ⟨m, (Finset.mem_inter.mp hm).2, fun x hx hxm ↦ by_contra fun hxU ↦ ?_⟩
      have hxM : x ∈ M ∩ subcube3 A B D :=
        Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxU⟩, hx⟩
      exact hxm (Finset.card_le_one.mp hMC x hxM m hm)
  obtain ⟨m_star, hm_cube, hm_sub⟩ := hex_mstar
  let a₁ := m_star 0; let b₁ := m_star 1; let d₁ := m_star 2
  obtain ⟨ha₁, hb₁, hd₁⟩ := mem_subcube3.mp hm_cube
  have hm_eq : m_star = ![a₁, b₁, d₁] := (vec3_eta m_star).symm
  obtain ⟨a₀, ha₀, ha01⟩ := Finset.exists_mem_ne (by omega : 1 < #A) a₁
  obtain ⟨b₀, hb₀, hb01⟩ := Finset.exists_mem_ne (by omega : 1 < #B) b₁
  obtain ⟨d₀, hd₀, hd01⟩ := Finset.exists_mem_ne (by omega : 1 < #D) d₁
  let p : Fin 3 → Fin 4 := ![a₀, b₀, d₀]
  let w₁ : Fin 3 → Fin 4 := ![a₁, b₀, d₀]
  let w₂ : Fin 3 → Fin 4 := ![a₀, b₁, d₀]
  let w₃ : Fin 3 → Fin 4 := ![a₀, b₀, d₁]
  let u₁₂ : Fin 3 → Fin 4 := ![a₁, b₁, d₀]
  let u₁₃ : Fin 3 → Fin 4 := ![a₁, b₀, d₁]
  let u₂₃ : Fin 3 → Fin 4 := ![a₀, b₁, d₁]
  have hpU : p ∈ U := hm_sub p (mem_subcube3.mpr ⟨ha₀, hb₀, hd₀⟩)
    (fun h ↦ ha01 (vec3_eq_iff.mp (h.trans hm_eq)).1)
  have hw₁U : w₁ ∈ U := hm_sub w₁ (mem_subcube3.mpr ⟨ha₁, hb₀, hd₀⟩)
    (fun h ↦ hb01 (vec3_eq_iff.mp (h.trans hm_eq)).2.1)
  have hw₂U : w₂ ∈ U := hm_sub w₂ (mem_subcube3.mpr ⟨ha₀, hb₁, hd₀⟩)
    (fun h ↦ ha01 (vec3_eq_iff.mp (h.trans hm_eq)).1)
  have hw₃U : w₃ ∈ U := hm_sub w₃ (mem_subcube3.mpr ⟨ha₀, hb₀, hd₁⟩)
    (fun h ↦ ha01 (vec3_eq_iff.mp (h.trans hm_eq)).1)
  have hu₁₂U : u₁₂ ∈ U := hm_sub u₁₂ (mem_subcube3.mpr ⟨ha₁, hb₁, hd₀⟩)
    (fun h ↦ hd01 (vec3_eq_iff.mp (h.trans hm_eq)).2.2)
  have hu₁₃U : u₁₃ ∈ U := hm_sub u₁₃ (mem_subcube3.mpr ⟨ha₁, hb₀, hd₁⟩)
    (fun h ↦ hb01 (vec3_eq_iff.mp (h.trans hm_eq)).2.1)
  have hu₂₃U : u₂₃ ∈ U := hm_sub u₂₃ (mem_subcube3.mpr ⟨ha₀, hb₁, hd₁⟩)
    (fun h ↦ ha01 (vec3_eq_iff.mp (h.trans hm_eq)).1)
  obtain ⟨u₁, hu₁U, hu₁L, hu₁p, hu₁w₁⟩ :=
    exists_third_mem_hammingLine 0 (fun h ↦ ha01 (vec3_eq_iff.mp h).1) (hlineU 0 p)
  obtain ⟨u₂, hu₂U, hu₂L, hu₂p, hu₂w₂⟩ :=
    exists_third_mem_hammingLine 1 (fun h ↦ hb01 (vec3_eq_iff.mp h).2.1) (hlineU 1 p)
  obtain ⟨uz, huzU, huzL, huzp, huzw₃⟩ :=
    exists_third_mem_hammingLine 2 (fun h ↦ hd01 (vec3_eq_iff.mp h).2.2) (hlineU 2 p)
  have hu₁_eq : u₁ = ![u₁ 0, b₀, d₀] := by
    rw [← vec3_eta u₁, mem_hammingLine.mp hu₁L 1 (by decide),
      mem_hammingLine.mp hu₁L 2 (by decide)]
    rfl
  have hu₂_eq : u₂ = ![a₀, u₂ 1, d₀] := by
    rw [← vec3_eta u₂, mem_hammingLine.mp hu₂L 0 (by decide),
      mem_hammingLine.mp hu₂L 2 (by decide)]
    rfl
  have huz_eq : uz = ![a₀, b₀, uz 2] := by
    rw [← vec3_eta uz, mem_hammingLine.mp huzL 0 (by decide),
      mem_hammingLine.mp huzL 1 (by decide)]
    rfl
  have ha₂0 : u₁ 0 ≠ a₀ := fun h ↦ hu₁p (by rw [hu₁_eq, h])
  have ha₂1 : u₁ 0 ≠ a₁ := fun h ↦ hu₁w₁ (by rw [hu₁_eq, h])
  have hb₂0 : u₂ 1 ≠ b₀ := fun h ↦ hu₂p (by rw [hu₂_eq, h])
  have hb₂1 : u₂ 1 ≠ b₁ := fun h ↦ hu₂w₂ (by rw [hu₂_eq, h])
  have hd₂0 : uz 2 ≠ d₀ := fun h ↦ huzp (by rw [huz_eq, h])
  have hd₂1 : uz 2 ≠ d₁ := fun h ↦ huzw₃ (by rw [huz_eq, h])
  let N : Finset (Fin 3 → Fin 4) :=
    (uniformHammingGraph 3 4).neighborFinset w₁ ∪
      (uniformHammingGraph 3 4).neighborFinset w₂ ∪
      (uniformHammingGraph 3 4).neighborFinset w₃
  have hN_card : #N ≤ 27 := by
    have hdeg : ∀ w : Fin 3 → Fin 4, #((uniformHammingGraph 3 4).neighborFinset w) = 9 :=
      fun w ↦ by rw [card_neighborFinset_eq_degree, degree_uniformHammingGraph]
    calc
      #N ≤ #((uniformHammingGraph 3 4).neighborFinset w₁ ∪
            (uniformHammingGraph 3 4).neighborFinset w₂) +
          #((uniformHammingGraph 3 4).neighborFinset w₃) := Finset.card_union_le _ _
      _ ≤ #((uniformHammingGraph 3 4).neighborFinset w₁) +
          #((uniformHammingGraph 3 4).neighborFinset w₂) +
          #((uniformHammingGraph 3 4).neighborFinset w₃) :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = 27 := by rw [hdeg w₁, hdeg w₂, hdeg w₃]
  have hu₀_pos : 0 < #(U \ N) := by
    have hadd := Finset.card_sdiff_add_card_inter U N
    have hinter : #(U ∩ N) ≤ 27 := (Finset.card_le_card Finset.inter_subset_right).trans hN_card
    omega
  obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp hu₀_pos
  obtain ⟨hu₀U, hu₀N⟩ := Finset.mem_sdiff.mp hu₀_mem
  simp only [N, Finset.mem_union, mem_neighborFinset, not_or] at hu₀N
  exact three_le_vcDim_induce_of_witnesses
    hw₁U hw₂U hw₃U
    (fun h ↦ ha01.symm (vec3_eq_iff.mp h).1)
    (fun h ↦ ha01.symm (vec3_eq_iff.mp h).1)
    (fun h ↦ hb01.symm (vec3_eq_iff.mp h).2.1)
    hu₀U hu₁U hu₂U huzU hu₁₂U hu₁₃U hu₂₃U hpU
    (fun h ↦ hu₀N.1.1 h.symm) (fun h ↦ hu₀N.1.2 h.symm) (fun h ↦ hu₀N.2 h.symm)
    (by rw [hu₁_eq]; exact adj_three_0 ha₂1)
    (by rw [hu₁_eq]; exact not_adj_three_01 ha₂0 hb01)
    (by rw [hu₁_eq]; exact not_adj_three_02 ha₂0 hd01)
    (by rw [hu₂_eq]; exact not_adj_three_01 ha01 hb₂0)
    (by rw [hu₂_eq]; exact adj_three_1 hb₂1)
    (by rw [hu₂_eq]; exact not_adj_three_12 hb₂0 hd01)
    (by rw [huz_eq]; exact not_adj_three_02 ha01 hd₂0)
    (by rw [huz_eq]; exact not_adj_three_12 hb01 hd₂0)
    (by rw [huz_eq]; exact adj_three_2 hd₂1)
    (adj_three_1 hb01.symm)
    (adj_three_0 ha01.symm)
    (not_adj_three_01 ha01.symm hb01.symm)
    (adj_three_2 hd01.symm)
    (not_adj_three_01 ha01.symm hb01)
    (adj_three_0 ha01.symm)
    (not_adj_three_01 ha01 hb01.symm)
    (adj_three_2 hd01.symm)
    (adj_three_1 hb01.symm)
    (adj_three_0 ha01)
    (adj_three_1 hb01)
    (adj_three_2 hd01)

private lemma card_powersetCard_two_fin_four :
    #((Finset.univ : Finset (Fin 4)).powersetCard 2) = 6 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private lemma card_powersetCard_two_filter_mem (a : Fin 4) :
    #(((Finset.univ : Finset (Fin 4)).powersetCard 2).filter fun A ↦ a ∈ A) = 3 := by
  have himg : (Finset.univ.erase a).image (fun b ↦ ({a, b} : Finset (Fin 4))) =
      ((Finset.univ : Finset (Fin 4)).powersetCard 2).filter fun A ↦ a ∈ A := by
    ext A
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨?_, fun ⟨⟨_, hcard⟩, haA⟩ ↦ ?_⟩
    · rintro ⟨b, hba, rfl⟩
      exact ⟨⟨Finset.subset_univ _, Finset.card_pair hba.symm⟩, by simp⟩
    · obtain ⟨b, hbA, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #A) a
      refine ⟨b, hba, Finset.eq_of_subset_of_card_le
        (Finset.insert_subset haA (Finset.singleton_subset_iff.mpr hbA))
        (by rw [Finset.card_pair hba.symm, hcard])⟩
  have hinj : Set.InjOn (fun b : Fin 4 ↦ ({a, b} : Finset (Fin 4))) (Finset.univ.erase a) := by
    intro b₁ hb₁ b₂ _ hEq
    change ({a, b₁} : Finset (Fin 4)) = {a, b₂} at hEq
    have hb₁_ne : b₁ ≠ a := (Finset.mem_erase.mp hb₁).1
    have hmem : b₁ ∈ ({a, b₂} : Finset (Fin 4)) := by rw [← hEq]; simp
    rcases Finset.mem_insert.mp hmem with rfl | hb12
    · exact (hb₁_ne rfl).elim
    · exact Finset.mem_singleton.mp hb12
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]

private lemma exists_unique_mem_inter_hammingLine {M : Finset (Fin 3 → Fin 4)}
    (hlineM : ∀ (i : Fin 3) (base : Fin 3 → Fin 4), #(M ∩ hammingLine i base) = 1)
    (i : Fin 3) (base : Fin 3 → Fin 4) :
    ∃ m, m ∈ M ∧ m ∈ hammingLine i base ∧
      ∀ x, x ∈ M → x ∈ hammingLine i base → x = m := by
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp (hlineM i base)
  have hm_mem : m ∈ M ∩ hammingLine i base := hm_eq ▸ Finset.mem_singleton_self m
  obtain ⟨hmM, hmL⟩ := Finset.mem_inter.mp hm_mem
  exact ⟨m, hmM, hmL, fun x hxM hxL ↦
    Finset.mem_singleton.mp (hm_eq ▸ Finset.mem_inter.mpr ⟨hxM, hxL⟩)⟩

private lemma exists_subcube3_card_inter_ge_three {M : Finset (Fin 3 → Fin 4)}
    (hlineM : ∀ (i : Fin 3) (base : Fin 3 → Fin 4), #(M ∩ hammingLine i base) = 1) :
    ∃ T ∈ ((Finset.univ : Finset (Fin 4)).powersetCard 2) ×ˢ
        ((Finset.univ : Finset (Fin 4)).powersetCard 2) ×ˢ
        ((Finset.univ : Finset (Fin 4)).powersetCard 2),
      3 ≤ #(M ∩ subcube3 T.1 T.2.1 T.2.2) := by
  obtain ⟨m₁, hm₁M, hm₁L, huniq₁⟩ :=
    exists_unique_mem_inter_hammingLine hlineM 1 ![0, 0, 0]
  obtain ⟨m₂, hm₂M, hm₂L, -⟩ :=
    exists_unique_mem_inter_hammingLine hlineM 1 ![1, 0, 0]
  let y₁ := m₁ 1; let y₂ := m₂ 1
  have hm₁_eq : m₁ = ![0, y₁, 0] := by
    rw [← vec3_eta m₁, mem_hammingLine.mp hm₁L 0 (by decide),
      mem_hammingLine.mp hm₁L 2 (by decide)]
    rfl
  have hm₂_eq : m₂ = ![1, y₂, 0] := by
    rw [← vec3_eta m₂, mem_hammingLine.mp hm₂L 0 (by decide),
      mem_hammingLine.mp hm₂L 2 (by decide)]
    rfl
  have hy12 : y₁ ≠ y₂ := fun hEq ↦ by
    obtain ⟨m₀, -, -, huniq₀⟩ :=
      exists_unique_mem_inter_hammingLine hlineM 0 ![0, y₁, 0]
    have h1 : m₁ = m₀ := huniq₀ m₁ hm₁M
      (by rw [hm₁_eq, hammingLine_def]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩)
    have h2 : m₂ = m₀ := huniq₀ m₂ hm₂M
      (mem_hammingLine.mpr fun j hj ↦ by
        rw [hm₂_eq, ← hEq]; fin_cases j <;> first | exact (hj rfl).elim | rfl)
    have h01 : (0 : Fin 4) = 1 := by
      have h12 := congrFun (h1.trans h2.symm) 0
      rw [hm₁_eq, hm₂_eq] at h12
      exact h12
    exact (by decide : (0 : Fin 4) ≠ 1) h01
  obtain ⟨m₃, hm₃M, hm₃L, -⟩ :=
    exists_unique_mem_inter_hammingLine hlineM 2 ![0, y₂, 0]
  let z₂ := m₃ 2
  have hm₃_eq : m₃ = ![0, y₂, z₂] := by
    rw [← vec3_eta m₃, mem_hammingLine.mp hm₃L 0 (by decide),
      mem_hammingLine.mp hm₃L 1 (by decide)]
    rfl
  have hz0 : (0 : Fin 4) ≠ z₂ := fun hEq ↦ by
    have hm₃_line1 : m₃ ∈ hammingLine 1 ![0, 0, 0] :=
      mem_hammingLine.mpr fun j hj ↦ by
        rw [hm₃_eq, ← hEq]; fin_cases j <;> first | exact (hj rfl).elim | rfl
    have h31 := congrFun (huniq₁ m₃ hm₃M hm₃_line1) 1
    rw [hm₁_eq, hm₃_eq] at h31
    exact hy12 h31.symm
  let A : Finset (Fin 4) := {0, 1}
  let B : Finset (Fin 4) := {y₁, y₂}
  let D : Finset (Fin 4) := {0, z₂}
  have hA : A ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (by decide)⟩
  have hB : B ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hy12⟩
  have hD : D ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hz0⟩
  refine ⟨(A, B, D), Finset.mem_product.mpr ⟨hA, Finset.mem_product.mpr ⟨hB, hD⟩⟩, ?_⟩
  have hsub : ({m₁, m₂, m₃} : Finset (Fin 3 → Fin 4)) ⊆ M ∩ subcube3 A B D := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hm₁M, by rw [hm₁_eq]; simp [A, B, D]⟩
    · exact Finset.mem_inter.mpr ⟨hm₂M, by rw [hm₂_eq]; simp [A, B, D]⟩
    · exact Finset.mem_inter.mpr ⟨hm₃M, by rw [hm₃_eq]; simp [A, B, D]⟩
  have hm12 : m₁ ≠ m₂ := fun h ↦ by
    have h0 := congrFun h 0; rw [hm₁_eq, hm₂_eq] at h0; exact (by decide : (0 : Fin 4) ≠ 1) h0
  have hm13 : m₁ ≠ m₃ := fun h ↦ by
    have h1 := congrFun h 1; rw [hm₁_eq, hm₃_eq] at h1; exact hy12 h1
  have hm23 : m₂ ≠ m₃ := fun h ↦ by
    have h0 := congrFun h 0; rw [hm₂_eq, hm₃_eq] at h0; exact (by decide : (1 : Fin 4) ≠ 0) h0
  have hcard3 : #({m₁, m₂, m₃} : Finset (Fin 3 → Fin 4)) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hm12, hm13]), Finset.card_pair hm23]
  exact hcard3.symm.trans_le (Finset.card_le_card hsub)

/-- Every vertex subset `U : Finset (Fin 3 → Fin 4)` of $H(3, 4)$ of cardinality `48 ≤ #U`
induces a subgraph of VC-dimension `3`. -/
theorem vcDim_induce_three_four_eq_three_of_card_ge_forty_eight
    {U : Finset (Fin 3 → Fin 4)} (hU : 48 ≤ #U) :
    ((uniformHammingGraph 3 4).induce (U : Set (Fin 3 → Fin 4))).vcDim = 3 := by
  obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hU
  suffices h₀ : ((uniformHammingGraph 3 4).induce (U₀ : Set (Fin 3 → Fin 4))).vcDim = 3 by
    exact le_antisymm (vcDim_induce_uniformHammingGraph_le_three 3 4 U)
      (h₀.symm.trans_le (vcDim_induce_mono _ hU₀_sub))
  have hle3 := vcDim_induce_uniformHammingGraph_le_three 3 4 U₀
  by_contra hne3
  have hlt3 : ((uniformHammingGraph 3 4).induce (U₀ : Set (Fin 3 → Fin 4))).vcDim < 3 := by omega
  have hlineU := card_inter_hammingLine_eq_three_of_card_forty_eight hU₀_card hlt3
  let M : Finset (Fin 3 → Fin 4) := Finset.univ \ U₀
  have hM_card : #M = 16 := by
    have huniv : #(Finset.univ : Finset (Fin 3 → Fin 4)) = 64 := by
      rw [Finset.card_univ, Fintype.card_pi]; simp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U₀), huniv, hU₀_card]
  have hlineM : ∀ (i : Fin 3) (base : Fin 3 → Fin 4), #(M ∩ hammingLine i base) = 1 :=
    fun i base ↦ by
      have hEq : M ∩ hammingLine i base = hammingLine i base \ U₀ := by
        ext x; simp [M, and_comm]
      have hadd := Finset.card_sdiff_add_card_inter (hammingLine i base) U₀
      rw [Finset.inter_comm, hlineU i base, card_hammingLine] at hadd
      rw [hEq]; omega
  let P₂ := (Finset.univ : Finset (Fin 4)).powersetCard 2
  let 𝒞 := P₂ ×ˢ P₂ ×ˢ P₂
  have h𝒞_card : #𝒞 = 216 := by
    rw [Finset.card_product, Finset.card_product, card_powersetCard_two_fin_four]
  have hinc_per_m : ∀ m : Fin 3 → Fin 4,
      #(𝒞.filter fun T ↦ m ∈ subcube3 T.1 T.2.1 T.2.2) = 27 := fun m ↦ by
    have hprod : (𝒞.filter fun T ↦ m ∈ subcube3 T.1 T.2.1 T.2.2) =
        (P₂.filter fun A ↦ m 0 ∈ A) ×ˢ
        (P₂.filter fun B ↦ m 1 ∈ B) ×ˢ
        (P₂.filter fun D ↦ m 2 ∈ D) := by
      ext ⟨A, B, D⟩
      simp only [𝒞, Finset.mem_filter, Finset.mem_product, mem_subcube3]
      exact ⟨fun ⟨⟨hA, hB, hD⟩, h0, h1, h2⟩ ↦ ⟨⟨hA, h0⟩, ⟨hB, h1⟩, ⟨hD, h2⟩⟩,
        fun ⟨⟨hA, h0⟩, ⟨hB, h1⟩, ⟨hD, h2⟩⟩ ↦ ⟨⟨hA, hB, hD⟩, h0, h1, h2⟩⟩
    rw [hprod, Finset.card_product, Finset.card_product,
      card_powersetCard_two_filter_mem (m 0),
      card_powersetCard_two_filter_mem (m 1),
      card_powersetCard_two_filter_mem (m 2)]
  have hsum_total : ∑ T ∈ 𝒞, #(M ∩ subcube3 T.1 T.2.1 T.2.2) = 432 := by
    have hswap : ∑ T ∈ 𝒞, #(M ∩ subcube3 T.1 T.2.1 T.2.2) =
        ∑ m ∈ M, #(𝒞.filter fun T ↦ m ∈ subcube3 T.1 T.2.1 T.2.2) := by
      have h1 : ∀ T : Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4),
          #(M ∩ subcube3 T.1 T.2.1 T.2.2) =
            ∑ m ∈ M, if m ∈ subcube3 T.1 T.2.1 T.2.2 then 1 else 0 := fun T ↦ by
        rw [show M ∩ subcube3 T.1 T.2.1 T.2.2 =
              M.filter (fun m ↦ m ∈ subcube3 T.1 T.2.1 T.2.2) by ext; simp,
          Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [hswap]
    simp_rw [hinc_per_m]
    simp [hM_card]
  obtain ⟨T₀, hT₀, hT₀_ge3⟩ := exists_subcube3_card_inter_ge_three hlineM
  have hex_le1 : ∃ T ∈ 𝒞, #(M ∩ subcube3 T.1 T.2.1 T.2.2) ≤ 1 := by
    by_contra hall; push Not at hall
    have herase := Finset.add_sum_erase 𝒞 (fun T ↦ #(M ∩ subcube3 T.1 T.2.1 T.2.2)) hT₀
    have hrem_ge : 430 ≤ ∑ T ∈ 𝒞.erase T₀, #(M ∩ subcube3 T.1 T.2.1 T.2.2) := by
      have hle := Finset.sum_le_sum fun T (hT : T ∈ 𝒞.erase T₀) ↦
        Nat.succ_le_of_lt (hall T (Finset.mem_of_mem_erase hT))
      have hcard_erase : #(𝒞.erase T₀) = 215 := by
        rw [Finset.card_erase_of_mem hT₀, h𝒞_card]
      exact (by simp [hcard_erase] : 430 ≤ ∑ _T ∈ 𝒞.erase T₀, 2).trans hle
    omega
  obtain ⟨⟨A, B, D⟩, hABD, hle1⟩ := hex_le1
  simp only [𝒞, P₂, Finset.mem_product, Finset.mem_powersetCard] at hABD
  have hge3 := three_le_vcDim_of_subcube3_compl_le_one hU₀_card hlineU
    hABD.1.2 hABD.2.1.2 hABD.2.2.2 hle1
  omega

end QuaternaryCube

/-! ### 4. Lifting to $H(d, 4)$ (`3 ≤ d`) and Intended-Domain Counterexample Benchmarks -/

section QuaternaryHigherDim

private lemma exists_hammingCubeSlice_card_ge {d q m : ℕ} (hd : 3 ≤ d) (hq : 1 ≤ q)
    {U : Finset (Fin d → Fin q)} (hU : m * q ^ (d - 3) ≤ #U) :
    ∃ U₃ : Finset (Fin 3 → Fin q), m ≤ #U₃ ∧
      ((uniformHammingGraph 3 q).induce (U₃ : Set (Fin 3 → Fin q))).vcDim ≤
        ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨∅, Nat.zero_le _, Nat.zero_le _⟩
  · let dropTail : (Fin d → Fin q) → (Fin (d - 3) → Fin q) := fun z j ↦ z ⟨j.val + 3, by omega⟩
    have hcard_tail : Fintype.card (Fin (d - 3) → Fin q) = q ^ (d - 3) := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hpow_pos : 1 ≤ q ^ (d - 3) := Nat.one_le_pow (d - 3) q hq
    have hex : ∃ tail : Fin (d - 3) → Fin q, m ≤ #(U.filter fun z ↦ dropTail z = tail) := by
      by_contra hall; push Not at hall
      have hsum : #U = ∑ tail ∈ (Finset.univ : Finset (Fin (d - 3) → Fin q)),
          #(U.filter fun z ↦ dropTail z = tail) :=
        Finset.card_eq_sum_card_fiberwise fun z _ ↦ Finset.mem_univ (dropTail z)
      have hle : #U ≤ (m - 1) * q ^ (d - 3) := calc
        #U = ∑ tail ∈ Finset.univ, #(U.filter fun z ↦ dropTail z = tail) := hsum
        _ ≤ ∑ _tail ∈ (Finset.univ : Finset (Fin (d - 3) → Fin q)), (m - 1) :=
          Finset.sum_le_sum fun tail _ ↦ Nat.le_sub_one_of_lt (hall tail)
        _ = (m - 1) * q ^ (d - 3) := by simp [hcard_tail, mul_comm]
      have hmul : m * q ^ (d - 3) = (m - 1) * q ^ (d - 3) + q ^ (d - 3) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos]
        rw [Nat.add_mul, Nat.one_mul]
      omega
    obtain ⟨tail, htail⟩ := hex
    let emb := hammingCubeEmb hd tail
    let U₃ : Finset (Fin 3 → Fin q) := Finset.univ.filter fun x ↦ emb x ∈ U
    have hmap : U₃.map emb.toEmbedding = U.filter fun z ↦ dropTail z = tail := by
      ext z
      simp only [U₃, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨hxU, funext fun j ↦ by simp [emb, hammingCubeEmb_apply, dropTail]⟩
      · rintro ⟨hzU, rfl⟩
        have hz_eq : emb (fun k ↦ z ⟨k.val, by omega⟩) = z := funext fun i ↦ by
          by_cases hi : i.val < 3
          · simp only [emb, hammingCubeEmb_apply, hi, ↓reduceDIte]
          · simp only [emb, hammingCubeEmb_apply, hi, ↓reduceDIte, dropTail]
            exact congrArg z (Fin.ext (show i.val - 3 + 3 = i.val by omega))
        exact ⟨fun k ↦ z ⟨k.val, by omega⟩, hz_eq.symm ▸ hzU, hz_eq⟩
    refine ⟨U₃, by rw [← Finset.card_map emb.toEmbedding, hmap]; exact htail, ?_⟩
    rw [vcDim_induce_map_of_embedding emb U₃, hmap]
    exact vcDim_induce_mono _ (Finset.filter_subset _ U)

/-- For every `3 ≤ d`, every vertex subset `U : Finset (Fin d → Fin 4)` of $H(d, 4)$ satisfying
`3 * 4 ^ (d - 1) ≤ #U` induces a subgraph of VC-dimension `3`. -/
theorem vcDim_induce_four_eq_three_of_three_mul_pow_le_card {d : ℕ} (hd : 3 ≤ d)
    {U : Finset (Fin d → Fin 4)} (hU : 3 * 4 ^ (d - 1) ≤ #U) :
    ((uniformHammingGraph d 4).induce (U : Set (Fin d → Fin 4))).vcDim = 3 := by
  have hpow : 48 * 4 ^ (d - 3) ≤ #U := by
    have hd1 : d - 1 = (d - 3) + 2 := by omega
    have hEq : 48 * 4 ^ (d - 3) = 3 * 4 ^ (d - 1) := by rw [hd1, pow_add]; ring
    omega
  obtain ⟨U₃, hcard, hle⟩ :=
    exists_hammingCubeSlice_card_ge hd (by decide : 1 ≤ 4) hpow
  have hvc3 := vcDim_induce_three_four_eq_three_of_card_ge_forty_eight hcard
  exact le_antisymm (vcDim_induce_uniformHammingGraph_le_three d 4 U) (hvc3.symm.trans_le hle)

/-- For `3 ≤ d`, there is no vertex subset `U` of $H(d, 4)$ of cardinality `3 * 4 ^ (d - 1)` whose
induced subgraph has VC-dimension at most `2`. -/
theorem not_exists_subset_card_three_mul_four_pow_vcDim_le_two {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ U : Finset (Fin d → Fin 4),
      #U = 3 * 4 ^ (d - 1) ∧
        ((uniformHammingGraph d 4).induce (U : Set (Fin d → Fin 4))).vcDim ≤ 2 := by
  rintro ⟨U, hU, hle⟩
  have h3 := vcDim_induce_four_eq_three_of_three_mul_pow_le_card hd hU.symm.le
  omega

/-- Direct negated-universal refutation on $H(d, q)$: not for all `2 ≤ d` and `2 ≤ q` does
there exist `U : Finset (Fin d → Fin q)` with `#U = 3 * q ^ (d - 1)` and induced VC-dimension
at most `2` (witnessed at `d = 3, q = 4`). -/
theorem not_forall_subset_card_three_mul_pow_vcDim_le_two :
    ¬ ∀ d q : ℕ, 2 ≤ d → 2 ≤ q → ∃ U : Finset (Fin d → Fin q),
      #U = 3 * q ^ (d - 1) ∧
        ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim ≤ 2 := by
  intro h
  exact not_exists_subset_card_three_mul_four_pow_vcDim_le_two (d := 3) (by decide)
    (h 3 4 (by decide) (by decide))

/-- Concrete `d = 4, q = 4` obstruction: in $H(4, 4)$, no vertex subset of cardinality
`192 = 3 * 4 ^ (4 - 1)` has induced VC-dimension at most `2`. -/
theorem not_exists_subset_four_four_card_one_ninety_two_vcDim_le_two :
    ¬ ∃ U : Finset (Fin 4 → Fin 4),
      #U = 192 ∧ ((uniformHammingGraph 4 4).induce (U : Set (Fin 4 → Fin 4))).vcDim ≤ 2 := by
  simpa using not_exists_subset_card_three_mul_four_pow_vcDim_le_two (d := 4) (by decide)

private lemma card_filter_coord_zero_ne {n q : ℕ} (a : Fin q) :
    #(Finset.univ.filter fun x : Fin (n + 1) → Fin q ↦ x 0 ≠ a) = (q - 1) * q ^ n := by
  let Ha : Finset (Fin (n + 1) → Fin q) := Finset.univ.filter fun x ↦ x 0 = a
  have hHa_eq : Ha = (Finset.univ : Finset (Fin n → Fin q)).image (Fin.cons a) := by
    ext x
    simp only [Ha, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hx0 ↦ ⟨Fin.tail x, hx0 ▸ Fin.cons_self_tail x⟩, by rintro ⟨y, rfl⟩; rfl⟩
  have hHa_card : #Ha = q ^ n := by
    rw [hHa_eq, Finset.card_image_of_injective _ fun y₁ y₂ h ↦ by simpa using congrArg Fin.tail h,
      Finset.card_univ, Fintype.card_pi]
    simp
  have hsdiff : (Finset.univ.filter fun x : Fin (n + 1) → Fin q ↦ x 0 ≠ a) =
      Finset.univ \ Ha := by
    ext x; simp [Ha]
  have huniv_card : #(Finset.univ : Finset (Fin (n + 1) → Fin q)) = q * q ^ n := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp [pow_succ']
  have hq : 1 ≤ q := Nat.succ_le_of_lt a.pos
  rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ Ha), huniv_card, hHa_card,
    Nat.sub_one_mul]

/-- Intended-domain witness on $H(3, 4)$: the `48`-vertex union of the three coordinate planes
`x 0 ≠ 3` has cardinality `48 = 3 * 4 ^ (3 - 1)` and induced VC-dimension `3`. -/
theorem vcDim_induce_three_four_hyperplane_complement_eq_three :
    let U : Finset (Fin 3 → Fin 4) := Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ x 0 ≠ 3;
    #U = 48 ∧ ((uniformHammingGraph 3 4).induce (U : Set (Fin 3 → Fin 4))).vcDim = 3 := by
  dsimp only
  have hcard : #(Finset.univ.filter fun x : Fin 3 → Fin 4 ↦ x 0 ≠ 3) = 48 :=
    card_filter_coord_zero_ne (n := 2) (3 : Fin 4)
  exact ⟨hcard, vcDim_induce_three_four_eq_three_of_card_ge_forty_eight hcard.symm.le⟩

/-- Intended-domain witness on $H(4, 4)$: the `192`-vertex union of the three hyperplanes
`x 0 ≠ 3` has cardinality `192 = 3 * 4 ^ (4 - 1)` and already induces VC-dimension `3`. -/
theorem vcDim_induce_four_four_hyperplane_complement_eq_three :
    let U : Finset (Fin 4 → Fin 4) := Finset.univ.filter fun x : Fin 4 → Fin 4 ↦ x 0 ≠ 3;
    #U = 192 ∧ ((uniformHammingGraph 4 4).induce (U : Set (Fin 4 → Fin 4))).vcDim = 3 := by
  dsimp only
  have hcard : #(Finset.univ.filter fun x : Fin 4 → Fin 4 ↦ x 0 ≠ 3) = 192 :=
    card_filter_coord_zero_ne (n := 3) (3 : Fin 4)
  exact ⟨hcard, vcDim_induce_four_eq_three_of_three_mul_pow_le_card (by decide)
    (by rw [hcard]; decide)⟩

end QuaternaryHigherDim

end Papers.arxiv_2505_14641
