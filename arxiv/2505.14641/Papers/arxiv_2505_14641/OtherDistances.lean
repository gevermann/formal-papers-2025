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
# Distance-`t` Hamming Graphs, Pluck Configurations, and Tight `H(2, q, 2)` Thresholds

This module formalizes the distance-`t` (`t ≠ 1`) results of *VC-dimension of subsets of Hamming
graphs* (`arXiv:2505.14641v1`) by Christopher Housholder, Layna Mangiapanello, and Steven Senger:

1. **Degenerate and loop-distance regimes**: exact VC-dimension evaluations when `d = q = 1`
   (`vcDim_hammingDistNeighborFamily_one_one`, `vcDim_induce_uniformHammingDistGraph_one_one`),
   when `d < t` (`vcDim_hammingDistNeighborFamily_of_gt`,
   `vcDim_induce_uniformHammingDistGraph_of_gt`), and at self-distance `t = 0`
   (`vcDim_hammingDistNeighborFamily_zero_of_two_le_card`, `vcDim_hammingDistNeighborFamily_zero`).
2. **Row-pluck and column-pluck configurations in `H(2, q, 2)`**: `HasRowPluckWithUnrelated` and
   `HasColPluckWithUnrelated`, coordinate transpose symmetry (`hammingCoordSwap`,
   `hammingCoordSwapIso`), and the shattering criterion `two_le_vcDim_induce_dist_two_of_pluck`.
3. **Tight threshold `|U| ≥ 2q` for `VC ≥ 2` in `H(2, q, 2)`**: inductive existence of a row-pluck
   or column-pluck configuration with an unrelated vertex (`exists_pluck_of_two_mul_le_card`),
   yielding `two_le_vcDim_induce_dist_two_of_two_mul_le_card`, matched by the `(2q - 1)`-element
   coordinate-axis extremal family `zeroAxisSet` of induced VC-dimension `1`
   (`vcDim_induce_zeroAxisSet_lt_two`, `vcDim_induce_zeroAxisSet_eq_one`,
   `exists_subset_dist_two_card_two_mul_sub_one_vcDim_lt_two`, `vcDim_dist_two_ge_two_and_tight`).
4. **Universal upper bound `VC(H(2, q, 2)) ≤ 3`, `H(2, 4, 2)` benchmark, and 2-plane slice lower
   bound in `H(d, q, 2)`**: every subset of `H(2, q, 2)` has induced VC-dimension at most `3`
   (`vcDim_uniformHammingDistGraph_two_two_le_three`), the full vertex set of `H(2, 4, 2)` has
   cardinality `16 ≥ 2 · 4 ^ (2 - 1)` and exact induced VC-dimension `3`
   (`vcDim_induce_univ_uniformHammingDistGraph_two_four`, refuting literal Corollary 5.2 via
   `not_forall_vcDim_dist_two_eq_two`), and 2-plane slice pigeonholing yields `2 ≤ VC` whenever
   `|U| ≥ 2 q ^ (d - 1)` for `2 ≤ d` and `3 ≤ q`
   (`two_le_vcDim_induce_dist_two_of_two_mul_pow_le_card`).

## Main declarations

* `Papers.arxiv_2505_14641.uniformHammingDistGraph_two_two_adj_iff`,
  `Papers.arxiv_2505_14641.vcDim_hammingDistNeighborFamily_one_one`,
  `Papers.arxiv_2505_14641.vcDim_induce_uniformHammingDistGraph_one_one`,
  `Papers.arxiv_2505_14641.vcDim_hammingDistNeighborFamily_of_gt`,
  `Papers.arxiv_2505_14641.vcDim_induce_uniformHammingDistGraph_of_gt`,
  `Papers.arxiv_2505_14641.vcDim_hammingDistNeighborFamily_zero_of_two_le_card`,
  `Papers.arxiv_2505_14641.vcDim_hammingDistNeighborFamily_zero`.
* `Papers.arxiv_2505_14641.hammingCoordSwap`,
  `Papers.arxiv_2505_14641.hammingCoordSwapIso`,
  `Papers.arxiv_2505_14641.HasRowPluckWithUnrelated`,
  `Papers.arxiv_2505_14641.HasColPluckWithUnrelated`,
  `Papers.arxiv_2505_14641.two_le_vcDim_induce_dist_two_of_rowPluck`,
  `Papers.arxiv_2505_14641.two_le_vcDim_induce_dist_two_of_pluck`.
* `Papers.arxiv_2505_14641.exists_pluck_of_two_mul_le_card`,
  `Papers.arxiv_2505_14641.two_le_vcDim_induce_dist_two_of_two_mul_le_card`.
* `Papers.arxiv_2505_14641.zeroAxisSet`,
  `Papers.arxiv_2505_14641.card_zeroAxisSet`,
  `Papers.arxiv_2505_14641.vcDim_induce_zeroAxisSet_lt_two`,
  `Papers.arxiv_2505_14641.vcDim_induce_zeroAxisSet_eq_one`,
  `Papers.arxiv_2505_14641.exists_subset_dist_two_card_two_mul_sub_one_vcDim_lt_two`,
  `Papers.arxiv_2505_14641.vcDim_dist_two_ge_two_and_tight`.
* `Papers.arxiv_2505_14641.vcDim_uniformHammingDistGraph_two_two_le_three`,
  `Papers.arxiv_2505_14641.vcDim_induce_uniformHammingDistGraph_two_two_le_three`,
  `Papers.arxiv_2505_14641.vcDim_induce_univ_uniformHammingDistGraph_two_four`,
  `Papers.arxiv_2505_14641.vcDim_induce_univ_uniformHammingDistGraph_two_four_ne_two`,
  `Papers.arxiv_2505_14641.not_forall_vcDim_dist_two_eq_two`,
  `Papers.arxiv_2505_14641.two_le_vcDim_induce_dist_two_of_two_mul_pow_le_card`,
  `Papers.arxiv_2505_14641.two_le_vcDim_induce_dist_two_of_four_le_of_two_mul_pow_le_card`.

## Source correspondence

Corresponds to `hammingVC.tex` (`arXiv:2505.14641v1`):
* Section 1: `vcDim_dist_two_ge_two_and_tight`.
* Section 5.1 (Trivial cases for `d = q = 1`, `t > d`, and `t = 0`):
  `vcDim_hammingDistNeighborFamily_one_one`, `vcDim_induce_uniformHammingDistGraph_one_one`,
  `vcDim_hammingDistNeighborFamily_of_gt`, `vcDim_induce_uniformHammingDistGraph_of_gt`,
  `vcDim_hammingDistNeighborFamily_zero`.
* Section 5.2:
  `HasRowPluckWithUnrelated`, `HasColPluckWithUnrelated`, `two_le_vcDim_induce_dist_two_of_pluck`,
  `two_le_vcDim_induce_dist_two_of_two_mul_le_card`, `zeroAxisSet`,
  `exists_subset_dist_two_card_two_mul_sub_one_vcDim_lt_two`,
  `vcDim_induce_univ_uniformHammingDistGraph_two_four`, `not_forall_vcDim_dist_two_eq_two`,
  `two_le_vcDim_induce_dist_two_of_two_mul_pow_le_card`.

## Formalization Notes

In `hammingVC.tex` (`arXiv:2505.14641v1`), Corollary 5.2
(`\label{phpCor2}`, line 373) states that for `d ≥ 2`, `q ≥ 4`, and `|U| ≥ 2 q ^ (d - 1)` in
`H(d, q, 2)`, the VC-dimension of `(U, n(U))` equals `2`. Because Proposition 5.1 provides the
lower bound `VC ≥ 2` on a 2-plane slice without an upper bound of
`2`, larger subsets can attain VC-dimension `3`: at `d = 2, q = 4`, the full vertex set
`U = Finset.univ` in `H(2, 4, 2)` satisfies `|U| = 16 ≥ 8 = 2 · 4 ^ (2 - 1)` and has exact
VC-dimension `3 ≠ 2` (`vcDim_induce_univ_uniformHammingDistGraph_two_four`,
`vcDim_induce_univ_uniformHammingDistGraph_two_four_ne_two`), yielding the direct
negated-universal refutation `not_forall_vcDim_dist_two_eq_two`. Replacing equality by the lower
bound `2 ≤ VC` holds sharply for all `d ≥ 2` and `q ≥ 3`
(`two_le_vcDim_induce_dist_two_of_two_mul_pow_le_card`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_14641

open SimpleGraph

/-! ### 1. Distance-2 Adjacency in `Fin 2 → Fin q` and Degenerate Distance Regimes -/

section TrivialCases

private lemma eta_fin_two {α : Type*} (x : Fin 2 → α) : ![x 0, x 1] = x :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma ext_fin_two {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := funext fun i ↦ by fin_cases i <;> assumption

private lemma pair_eq_pair_iff {α : Type*} {a₁ b₁ a₂ b₂ : α} :
    (![a₁, b₁] : Fin 2 → α) = ![a₂, b₂] ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

/-- Two vertices in `Fin 2 → Fin q` are adjacent in `uniformHammingDistGraph 2 q 2` if and only if
they differ in both coordinate `0` and coordinate `1`. -/
theorem uniformHammingDistGraph_two_two_adj_iff {q : ℕ} {x y : Fin 2 → Fin q} :
    (uniformHammingDistGraph 2 q 2).Adj x y ↔ x 0 ≠ y 0 ∧ x 1 ≠ y 1 := by
  rw [uniformHammingDistGraph_adj_of_ne_zero (by decide), hammingDist]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have huniv : (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ y i) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [h])
    have hm0 : (0 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦ x i ≠ y i := by
      rw [huniv]; exact Finset.mem_univ 0
    have hm1 : (1 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦ x i ≠ y i := by
      rw [huniv]; exact Finset.mem_univ 1
    exact ⟨(Finset.mem_filter.mp hm0).2, (Finset.mem_filter.mp hm1).2⟩
  · have huniv : (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ y i) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases i <;> assumption
    simp [huniv]

/-- When `d = q = 1`, the distance-`t` neighborhood family on any `U : Finset (Fin 1 → Fin 1)` has
VC-dimension `0` for every `t : ℕ`. -/
theorem vcDim_hammingDistNeighborFamily_one_one (t : ℕ) (U : Finset (Fin 1 → Fin 1)) :
    (hammingDistNeighborFamily 1 1 t U).vcDim = 0 := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · rw [hammingDistNeighborFamily_def, Finset.image_empty, Finset.vcDim_empty]
  · have hU : U = {u₀} := Finset.ext fun v ↦
      ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim v u₀),
        fun hv ↦ Finset.mem_singleton.mp hv ▸ hu₀⟩
    rw [hU, hammingDistNeighborFamily_def, Finset.image_singleton, Finset.vcDim_singleton]

/-- When `d = q = 1`, the induced subgraph of `uniformHammingDistGraph 1 1 t` on any `U` has
VC-dimension `0` for every `t : ℕ`. -/
theorem vcDim_induce_uniformHammingDistGraph_one_one (t : ℕ) (U : Finset (Fin 1 → Fin 1)) :
    ((uniformHammingDistGraph 1 1 t).induce (U : Set (Fin 1 → Fin 1))).vcDim = 0 :=
  (vcDim_induce_eq_zero_iff _ _).mpr fun u _ v _ hadj ↦
    (uniformHammingDistGraph_adj.mp hadj).1 (Subsingleton.elim u v)

/-- When `d < t`, the induced subgraph of `uniformHammingDistGraph d q t` on any `U` is edgeless
and therefore has VC-dimension `0`. -/
theorem vcDim_induce_uniformHammingDistGraph_of_gt {d q t : ℕ} (hgt : d < t)
    (U : Finset (Fin d → Fin q)) :
    ((uniformHammingDistGraph d q t).induce (U : Set (Fin d → Fin q))).vcDim = 0 :=
  (vcDim_induce_eq_zero_iff _ _).mpr fun _ _ _ _ hadj ↦ by
    rw [uniformHammingDistGraph_eq_bot_of_gt hgt] at hadj; exact hadj

/-- When `d < t`, the distance-`t` neighborhood family on any `U : Finset (Fin d → Fin q)` has
VC-dimension `0`. -/
theorem vcDim_hammingDistNeighborFamily_of_gt {d q t : ℕ} (hgt : d < t)
    (U : Finset (Fin d → Fin q)) :
    (hammingDistNeighborFamily d q t U).vcDim = 0 := by
  rw [vcDim_hammingDistNeighborFamily_eq_induce_of_ne_zero (by omega),
    vcDim_induce_uniformHammingDistGraph_of_gt hgt]

private lemma filter_hammingDist_eq_zero_of_mem {d q : ℕ} {U : Finset (Fin d → Fin q)}
    {u : Fin d → Fin q} (hu : u ∈ U) :
    (U.filter fun v ↦ hammingDist u v = 0) = {u} := by
  ext v; simp only [Finset.mem_filter, hammingDist_eq_zero, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ hu, h.symm⟩⟩

/-- At distance `t = 0`, the self-neighborhood family `hammingDistNeighborFamily d q 0 U` equals
`{{u} | u ∈ U}` and has VC-dimension `1` whenever `2 ≤ #U`. -/
theorem vcDim_hammingDistNeighborFamily_zero_of_two_le_card {d q : ℕ}
    {U : Finset (Fin d → Fin q)} (hU : 2 ≤ #U) :
    (hammingDistNeighborFamily d q 0 U).vcDim = 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hU
  have hne : (hammingDistNeighborFamily d q 0 U).Nonempty := by
    rw [hammingDistNeighborFamily_def, Finset.image_nonempty]; exact ⟨x, hx⟩
  apply le_antisymm
  · obtain ⟨S, hScard, hS⟩ := Finset.exists_shatters_card_eq_vcDim hne
    obtain ⟨A, hA, hSA⟩ := hS.exists_superset
    obtain ⟨u, hu, rfl⟩ := mem_hammingDistNeighborFamily.mp hA
    rw [filter_hammingDist_eq_zero_of_mem hu] at hSA
    exact hScard ▸ (Finset.card_le_card hSA).trans (by simp)
  · have hshat : (hammingDistNeighborFamily d q 0 U).Shatters {x} := fun T hT ↦ by
      rcases Finset.subset_singleton_iff.mp hT with rfl | rfl
      · exact ⟨{y}, mem_hammingDistNeighborFamily.mpr ⟨y, hy,
          filter_hammingDist_eq_zero_of_mem hy⟩, by simp [hxy]⟩
      · exact ⟨{x}, mem_hammingDistNeighborFamily.mpr ⟨x, hx,
          filter_hammingDist_eq_zero_of_mem hx⟩, by simp⟩
    simpa using hshat.card_le_vcDim

/-- For `1 ≤ d` and `2 ≤ q`, the distance-`0` neighborhood family on the full vertex set of
`Fin d → Fin q` has VC-dimension `1`. -/
theorem vcDim_hammingDistNeighborFamily_zero {d q : ℕ} (hd : 1 ≤ d) (hq : 2 ≤ q) :
    (hammingDistNeighborFamily d q 0 Finset.univ).vcDim = 1 := by
  apply vcDim_hammingDistNeighborFamily_zero_of_two_le_card
  rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]
  exact (Nat.pow_le_pow_right (by omega) hd).trans (Nat.pow_le_pow_left hq d)

end TrivialCases

/-! ### 2. Coordinate Transpose and Row/Column-Pluck Configurations in `H(2, q, 2)` -/

section PluckConfigurations

/-- Coordinate-swapping involution `(x 0, x 1) ↦ (x 1, x 0)` on `Fin 2 → Fin q`. -/
def hammingCoordSwap (q : ℕ) : (Fin 2 → Fin q) ≃ (Fin 2 → Fin q) where
  toFun x := ![x 1, x 0]
  invFun x := ![x 1, x 0]
  left_inv x := by simp [eta_fin_two]
  right_inv x := by simp [eta_fin_two]

/-- Definitional evaluation of `hammingCoordSwap`. -/
theorem hammingCoordSwap_def (q : ℕ) (x : Fin 2 → Fin q) :
    hammingCoordSwap q x = ![x 1, x 0] := rfl

@[simp] theorem hammingCoordSwap_apply_zero {q : ℕ} (x : Fin 2 → Fin q) :
    hammingCoordSwap q x 0 = x 1 := rfl

@[simp] theorem hammingCoordSwap_apply_one {q : ℕ} (x : Fin 2 → Fin q) :
    hammingCoordSwap q x 1 = x 0 := rfl

@[simp] theorem hammingCoordSwap_pair {q : ℕ} (r c : Fin q) :
    hammingCoordSwap q ![r, c] = ![c, r] := rfl

@[simp] theorem hammingCoordSwap_symm (q : ℕ) : (hammingCoordSwap q).symm = hammingCoordSwap q :=
  rfl

@[simp] theorem hammingCoordSwap_apply_hammingCoordSwap {q : ℕ} (x : Fin 2 → Fin q) :
    hammingCoordSwap q (hammingCoordSwap q x) = x := (hammingCoordSwap q).left_inv x

/-- Coordinate transpose graph automorphism of `uniformHammingDistGraph 2 q 2`. -/
def hammingCoordSwapIso (q : ℕ) :
    uniformHammingDistGraph 2 q 2 ≃g uniformHammingDistGraph 2 q 2 where
  toEquiv := hammingCoordSwap q
  map_rel_iff' {x y} := by
    rw [uniformHammingDistGraph_two_two_adj_iff, uniformHammingDistGraph_two_two_adj_iff]
    simp [and_comm]

@[simp] theorem hammingCoordSwapIso_apply {q : ℕ} (x : Fin 2 → Fin q) :
    hammingCoordSwapIso q x = hammingCoordSwap q x := rfl

@[simp] theorem hammingCoordSwapIso_symm_apply {q : ℕ} (x : Fin 2 → Fin q) :
    (hammingCoordSwapIso q).symm x = hammingCoordSwap q x := rfl

/-- A subset `U : Finset (Fin 2 → Fin q)` contains a *row-pluck configuration with an unrelated
point* if there exist a principal row `r`, two distinct pivot columns `c₁ ≠ c₂` with
`![r, c₁], ![r, c₂] ∈ U`, additional column witnesses `![r₁, c₁], ![r₂, c₂] ∈ U` with `r₁ ≠ r` and
`r₂ ≠ r`, and an unrelated vertex `u ∈ U` outside row `r` and columns `c₁, c₂`. -/
def HasRowPluckWithUnrelated {q : ℕ} (U : Finset (Fin 2 → Fin q)) : Prop :=
  ∃ (r r₁ r₂ c₁ c₂ : Fin q) (u : Fin 2 → Fin q), c₁ ≠ c₂ ∧ r₁ ≠ r ∧ r₂ ≠ r ∧
    ![r, c₁] ∈ U ∧ ![r, c₂] ∈ U ∧ ![r₁, c₁] ∈ U ∧ ![r₂, c₂] ∈ U ∧
    u ∈ U ∧ u 0 ≠ r ∧ u 1 ≠ c₁ ∧ u 1 ≠ c₂

/-- Definitional expansion of `HasRowPluckWithUnrelated`. -/
theorem hasRowPluckWithUnrelated_def {q : ℕ} (U : Finset (Fin 2 → Fin q)) :
    HasRowPluckWithUnrelated U = ∃ (r r₁ r₂ c₁ c₂ : Fin q) (u : Fin 2 → Fin q),
      c₁ ≠ c₂ ∧ r₁ ≠ r ∧ r₂ ≠ r ∧ ![r, c₁] ∈ U ∧ ![r, c₂] ∈ U ∧ ![r₁, c₁] ∈ U ∧ ![r₂, c₂] ∈ U ∧
      u ∈ U ∧ u 0 ≠ r ∧ u 1 ≠ c₁ ∧ u 1 ≠ c₂ := rfl

@[simp, grind =] theorem hasRowPluckWithUnrelated_iff {q : ℕ} {U : Finset (Fin 2 → Fin q)} :
    HasRowPluckWithUnrelated U ↔ ∃ (r r₁ r₂ c₁ c₂ : Fin q) (u : Fin 2 → Fin q),
      c₁ ≠ c₂ ∧ r₁ ≠ r ∧ r₂ ≠ r ∧ ![r, c₁] ∈ U ∧ ![r, c₂] ∈ U ∧ ![r₁, c₁] ∈ U ∧ ![r₂, c₂] ∈ U ∧
      u ∈ U ∧ u 0 ≠ r ∧ u 1 ≠ c₁ ∧ u 1 ≠ c₂ := Iff.rfl

/-- Monotonicity of `HasRowPluckWithUnrelated` under vertex subset inclusion. -/
theorem HasRowPluckWithUnrelated.mono {q : ℕ} {U₁ U₂ : Finset (Fin 2 → Fin q)} (hsub : U₁ ⊆ U₂)
    (h : HasRowPluckWithUnrelated U₁) : HasRowPluckWithUnrelated U₂ := by
  obtain ⟨r, r₁, r₂, c₁, c₂, u, hc, hr₁, hr₂, hp₁, hp₂, hq₁, hq₂, hu, hu0, hu1, hu2⟩ := h
  exact ⟨r, r₁, r₂, c₁, c₂, u, hc, hr₁, hr₂, hsub hp₁, hsub hp₂, hsub hq₁, hsub hq₂, hsub hu,
    hu0, hu1, hu2⟩

/-- A subset `U : Finset (Fin 2 → Fin q)` contains a *column-pluck configuration with an unrelated
point* if there exist a principal column `c`, two distinct pivot rows `r₁ ≠ r₂` with
`![r₁, c], ![r₂, c] ∈ U`, additional row witnesses `![r₁, c₁], ![r₂, c₂] ∈ U` with `c₁ ≠ c` and
`c₂ ≠ c`, and an unrelated vertex `u ∈ U` outside column `c` and rows `r₁, r₂`. -/
def HasColPluckWithUnrelated {q : ℕ} (U : Finset (Fin 2 → Fin q)) : Prop :=
  ∃ (c c₁ c₂ r₁ r₂ : Fin q) (u : Fin 2 → Fin q), r₁ ≠ r₂ ∧ c₁ ≠ c ∧ c₂ ≠ c ∧
    ![r₁, c] ∈ U ∧ ![r₂, c] ∈ U ∧ ![r₁, c₁] ∈ U ∧ ![r₂, c₂] ∈ U ∧
    u ∈ U ∧ u 1 ≠ c ∧ u 0 ≠ r₁ ∧ u 0 ≠ r₂

/-- Definitional expansion of `HasColPluckWithUnrelated`. -/
theorem hasColPluckWithUnrelated_def {q : ℕ} (U : Finset (Fin 2 → Fin q)) :
    HasColPluckWithUnrelated U = ∃ (c c₁ c₂ r₁ r₂ : Fin q) (u : Fin 2 → Fin q),
      r₁ ≠ r₂ ∧ c₁ ≠ c ∧ c₂ ≠ c ∧ ![r₁, c] ∈ U ∧ ![r₂, c] ∈ U ∧ ![r₁, c₁] ∈ U ∧ ![r₂, c₂] ∈ U ∧
      u ∈ U ∧ u 1 ≠ c ∧ u 0 ≠ r₁ ∧ u 0 ≠ r₂ := rfl

@[simp, grind =] theorem hasColPluckWithUnrelated_iff {q : ℕ} {U : Finset (Fin 2 → Fin q)} :
    HasColPluckWithUnrelated U ↔ ∃ (c c₁ c₂ r₁ r₂ : Fin q) (u : Fin 2 → Fin q),
      r₁ ≠ r₂ ∧ c₁ ≠ c ∧ c₂ ≠ c ∧ ![r₁, c] ∈ U ∧ ![r₂, c] ∈ U ∧ ![r₁, c₁] ∈ U ∧ ![r₂, c₂] ∈ U ∧
      u ∈ U ∧ u 1 ≠ c ∧ u 0 ≠ r₁ ∧ u 0 ≠ r₂ := Iff.rfl

/-- Monotonicity of `HasColPluckWithUnrelated` under vertex subset inclusion. -/
theorem HasColPluckWithUnrelated.mono {q : ℕ} {U₁ U₂ : Finset (Fin 2 → Fin q)} (hsub : U₁ ⊆ U₂)
    (h : HasColPluckWithUnrelated U₁) : HasColPluckWithUnrelated U₂ := by
  obtain ⟨c, c₁, c₂, r₁, r₂, u, hr, hc₁, hc₂, hp₁, hp₂, hq₁, hq₂, hu, hu1, hu0₁, hu0₂⟩ := h
  exact ⟨c, c₁, c₂, r₁, r₂, u, hr, hc₁, hc₂, hsub hp₁, hsub hp₂, hsub hq₁, hsub hq₂, hsub hu,
    hu1, hu0₁, hu0₂⟩

private lemma pair_mem_map_hammingCoordSwap {q : ℕ} {U : Finset (Fin 2 → Fin q)} {a b : Fin q} :
    ![a, b] ∈ U.map (hammingCoordSwap q).toEmbedding ↔ ![b, a] ∈ U := by
  rw [Finset.mem_map]
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun h ↦ ⟨![b, a], h, rfl⟩⟩
  have hbx : x = ![b, a] := by simpa using congrArg (hammingCoordSwap q) hEq
  exact hbx ▸ hx

private lemma map_map_hammingCoordSwap {q : ℕ} (U : Finset (Fin 2 → Fin q)) :
    (U.map (hammingCoordSwap q).toEmbedding).map (hammingCoordSwap q).toEmbedding = U := by
  ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
    fun hx ↦ ⟨hammingCoordSwap q x, ⟨x, hx, rfl⟩, hammingCoordSwap_apply_hammingCoordSwap x⟩⟩

/-- Coordinate transpose exchanges `HasRowPluckWithUnrelated` and
`HasColPluckWithUnrelated`. -/
theorem hasRowPluckWithUnrelated_map_hammingCoordSwap_iff {q : ℕ}
    {U : Finset (Fin 2 → Fin q)} :
    HasRowPluckWithUnrelated (U.map (hammingCoordSwap q).toEmbedding) ↔
      HasColPluckWithUnrelated U := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, r₁, r₂, c₁, c₂, u, hc, hr₁, hr₂, hp₁, hp₂, hq₁, hq₂, hu, hu0, hu1, hu2⟩
    rw [pair_mem_map_hammingCoordSwap] at hp₁ hp₂ hq₁ hq₂
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
    exact ⟨r, r₁, r₂, c₁, c₂, v, hc, hr₁, hr₂, hp₁, hp₂, hq₁, hq₂, hv, hu0, hu1, hu2⟩
  · rintro ⟨c, c₁, c₂, r₁, r₂, v, hr, hc₁, hc₂, hp₁, hp₂, hq₁, hq₂, hv, hv1, hv0₁, hv0₂⟩
    refine ⟨c, c₁, c₂, r₁, r₂, hammingCoordSwap q v, hr, hc₁, hc₂, ?_, ?_, ?_, ?_,
      Finset.mem_map.mpr ⟨v, hv, rfl⟩, hv1, hv0₁, hv0₂⟩ <;>
      rwa [pair_mem_map_hammingCoordSwap]

/-- Coordinate transpose exchanges `HasColPluckWithUnrelated` and
`HasRowPluckWithUnrelated`. -/
theorem hasColPluckWithUnrelated_map_hammingCoordSwap_iff {q : ℕ}
    {U : Finset (Fin 2 → Fin q)} :
    HasColPluckWithUnrelated (U.map (hammingCoordSwap q).toEmbedding) ↔
      HasRowPluckWithUnrelated U := by
  rw [← hasRowPluckWithUnrelated_map_hammingCoordSwap_iff, map_map_hammingCoordSwap]

/-- If `U` contains a row-pluck configuration together with an unrelated vertex, then the induced
subgraph of `uniformHammingDistGraph 2 q 2` on `U` has VC-dimension at least `2`. -/
theorem two_le_vcDim_induce_dist_two_of_rowPluck {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    (h : HasRowPluckWithUnrelated U) :
    2 ≤ ((uniformHammingDistGraph 2 q 2).induce (U : Set (Fin 2 → Fin q))).vcDim := by
  obtain ⟨r, r₁, r₂, c₁, c₂, u, hc, hr₁, hr₂, hx, hy, huy, hux, hu, hu0, hu1c1, hu1c2⟩ := h
  have hxy : (![r, c₁] : Fin 2 → Fin q) ≠ ![r, c₂] := fun hEq ↦ hc (pair_eq_pair_iff.mp hEq).2
  refine two_le_vcDim_induce_of_witnesses hx hy hxy hx hux huy hu ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    rw [uniformHammingDistGraph_two_two_adj_iff] <;> simp [hc, hc.symm, hr₁, hr₂, hu0, hu1c1, hu1c2]

/-- If `U : Finset (Fin 2 → Fin q)` contains either a row-pluck or a column-pluck configuration
together with an unrelated vertex, then the induced subgraph of `uniformHammingDistGraph 2 q 2` on
`U` has VC-dimension at least `2`. -/
theorem two_le_vcDim_induce_dist_two_of_pluck {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    (h : HasRowPluckWithUnrelated U ∨ HasColPluckWithUnrelated U) :
    2 ≤ ((uniformHammingDistGraph 2 q 2).induce (U : Set (Fin 2 → Fin q))).vcDim := by
  rcases h with hrow | hcol
  · exact two_le_vcDim_induce_dist_two_of_rowPluck hrow
  · rw [vcDim_induce_map_of_embedding (hammingCoordSwapIso q).toEmbedding U]
    exact two_le_vcDim_induce_dist_two_of_rowPluck
      (hasRowPluckWithUnrelated_map_hammingCoordSwap_iff.mpr hcol)

end PluckConfigurations

/-! ### 3. Threshold `|U| ≥ 2q` for `VC ≥ 2` in `H(2, q, 2)` -/

section ThresholdTwoQ

private def rowCols {q : ℕ} (U : Finset (Fin 2 → Fin q)) (r : Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun c ↦ ![r, c] ∈ U

private def colRows {q : ℕ} (U : Finset (Fin 2 → Fin q)) (c : Fin q) : Finset (Fin q) :=
  Finset.univ.filter fun r ↦ ![r, c] ∈ U

private lemma mem_rowCols {q : ℕ} {U : Finset (Fin 2 → Fin q)} {r c : Fin q} :
    c ∈ rowCols U r ↔ ![r, c] ∈ U := by simp [rowCols]

private lemma mem_colRows {q : ℕ} {U : Finset (Fin 2 → Fin q)} {c r : Fin q} :
    r ∈ colRows U c ↔ ![r, c] ∈ U := by simp [colRows]

private lemma card_rowCols {q : ℕ} (U : Finset (Fin 2 → Fin q)) (r : Fin q) :
    #(rowCols U r) = #(U ∩ hammingRow r) := by
  have hinj : Function.Injective (fun c : Fin q ↦ (![r, c] : Fin 2 → Fin q)) :=
    fun _ _ h ↦ (pair_eq_pair_iff.mp h).2
  have hmap : (rowCols U r).map ⟨fun c ↦ ![r, c], hinj⟩ = U ∩ hammingRow r := Finset.ext fun x ↦ by
    simp only [Finset.mem_map, mem_rowCols, Finset.mem_inter, mem_hammingRow]
    refine ⟨by rintro ⟨c, hc, rfl⟩; exact ⟨hc, rfl⟩, fun ⟨hx, hx0⟩ ↦ ?_⟩
    have hxeq : ![r, x 1] = x := by rw [← hx0, eta_fin_two]
    exact ⟨x 1, hxeq.symm ▸ hx, hxeq⟩
  rw [← Finset.card_map ⟨fun c ↦ ![r, c], hinj⟩, hmap]

private lemma card_colRows {q : ℕ} (U : Finset (Fin 2 → Fin q)) (c : Fin q) :
    #(colRows U c) = #(U ∩ hammingCol c) := by
  have hinj : Function.Injective (fun r : Fin q ↦ (![r, c] : Fin 2 → Fin q)) :=
    fun _ _ h ↦ (pair_eq_pair_iff.mp h).1
  have hmap : (colRows U c).map ⟨fun r ↦ ![r, c], hinj⟩ = U ∩ hammingCol c := Finset.ext fun x ↦ by
    simp only [Finset.mem_map, mem_colRows, Finset.mem_inter, mem_hammingCol]
    refine ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨hr, rfl⟩, fun ⟨hx, hx1⟩ ↦ ?_⟩
    have hxeq : ![x 0, c] = x := by rw [← hx1, eta_fin_two]
    exact ⟨x 0, hxeq.symm ▸ hx, hxeq⟩
  rw [← Finset.card_map ⟨fun r ↦ ![r, c], hinj⟩, hmap]

private lemma exists_ne_of_mem_colRows_of_two_le {q : ℕ} {U : Finset (Fin 2 → Fin q)} {r c : Fin q}
    (hmem : ![r, c] ∈ U) (hcard : 2 ≤ #(U ∩ hammingCol c)) :
    ∃ r' : Fin q, r' ≠ r ∧ ![r', c] ∈ U := by
  have hr : r ∈ colRows U c := mem_colRows.mpr hmem
  obtain ⟨r', hr'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hr, card_colRows]; omega)
  exact ⟨r', (Finset.mem_erase.mp hr').1, mem_colRows.mp (Finset.mem_erase.mp hr').2⟩

private lemma exists_third_fin_three {a b : Fin 3} (hab : a ≠ b) :
    ∃ d : Fin 3, d ≠ a ∧ d ≠ b ∧ (Finset.univ : Finset (Fin 3)) = {a, b, d} := by
  have hcard : #((Finset.univ : Finset (Fin 3)) \ {a, b}) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab]; simp
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard
  have hd_mem : d ∈ (Finset.univ : Finset (Fin 3)) \ {a, b} :=
    hd_eq ▸ Finset.mem_singleton_self d
  have hda : d ≠ a := fun h ↦ by simp [h] at hd_mem
  have hdb : d ≠ b := fun h ↦ by simp [h] at hd_mem
  refine ⟨d, hda, hdb, Finset.ext fun x ↦ ⟨fun hx ↦ ?_, fun _ ↦ Finset.mem_univ x⟩⟩
  by_cases hxa : x = a
  · simp [hxa]
  · by_cases hxb : x = b
    · simp [hxb]
    · have hxd : x ∈ ({d} : Finset (Fin 3)) :=
        hd_eq ▸ Finset.mem_sdiff.mpr ⟨hx, by simp [hxa, hxb]⟩
      simp [Finset.mem_singleton.mp hxd]

private lemma exists_pluck_of_card_eq_six (U : Finset (Fin 2 → Fin 3)) (hU : #U = 6) :
    HasRowPluckWithUnrelated U ∨ HasColPluckWithUnrelated U := by
  obtain ⟨r, -, hr_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun s ↦ #(U ∩ hammingRow s))
      Finset.univ_nonempty
  obtain ⟨r', hr'_erase, hr'_max⟩ :=
    Finset.exists_max_image ((Finset.univ : Finset (Fin 3)).erase r)
      (fun s ↦ #(U ∩ hammingRow s)) (by fin_cases r <;> decide)
  have hrr' : r ≠ r' := (Finset.mem_erase.mp hr'_erase).1.symm
  obtain ⟨r'', hr''_r, hr''_r', huniv3⟩ := exists_third_fin_three hrr'
  have hsum3 : #(U ∩ hammingRow r) + #(U ∩ hammingRow r') + #(U ∩ hammingRow r'') = 6 := by
    have hsum := sum_card_inter_hammingRow U
    rw [hU] at hsum
    change ∑ s ∈ Finset.univ, #(U ∩ hammingRow s) = 6 at hsum
    rw [huniv3, Finset.sum_insert (by simp [hrr', hr''_r.symm]),
      Finset.sum_pair hr''_r'.symm, ← add_assoc] at hsum
    exact hsum
  have hr_le : #(U ∩ hammingRow r) ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_hammingRow r)
  have hr'_le_r : #(U ∩ hammingRow r') ≤ #(U ∩ hammingRow r) := hr_max r' (Finset.mem_univ r')
  have hr''_le_r' : #(U ∩ hammingRow r'') ≤ #(U ∩ hammingRow r') :=
    hr'_max r'' (Finset.mem_erase.mpr ⟨hr''_r, Finset.mem_univ r''⟩)
  have hr_ge : 2 ≤ #(U ∩ hammingRow r) := by omega
  have hr'_ge : 2 ≤ #(U ∩ hammingRow r') := by omega
  have hinter_pos : 0 < #(rowCols U r ∩ rowCols U r') := by
    have hu_le : #(rowCols U r ∪ rowCols U r') ≤ 3 :=
      (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
    have hadd := Finset.card_union_add_card_inter (rowCols U r) (rowCols U r')
    rw [card_rowCols, card_rowCols] at hadd; omega
  obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp hinter_pos
  have hrc : ![r, c] ∈ U := mem_rowCols.mp (Finset.mem_inter.mp hc_mem).1
  have hr'c : ![r', c] ∈ U := mem_rowCols.mp (Finset.mem_inter.mp hc_mem).2
  obtain ⟨c₁, hc₁_mem⟩ := Finset.card_pos.mp (show 0 < #((rowCols U r).erase c) by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hc_mem).1, card_rowCols]; omega)
  have hc₁_ne : c₁ ≠ c := (Finset.mem_erase.mp hc₁_mem).1
  have hrc₁ : ![r, c₁] ∈ U := mem_rowCols.mp (Finset.mem_erase.mp hc₁_mem).2
  obtain ⟨c₂, hc₂_mem⟩ := Finset.card_pos.mp (show 0 < #((rowCols U r').erase c) by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hc_mem).2, card_rowCols]; omega)
  have hc₂_ne : c₂ ≠ c := (Finset.mem_erase.mp hc₂_mem).1
  have hr'c₂ : ![r', c₂] ∈ U := mem_rowCols.mp (Finset.mem_erase.mp hc₂_mem).2
  by_cases hunrel : ∃ u ∈ U, u 1 ≠ c ∧ u 0 ≠ r ∧ u 0 ≠ r'
  · obtain ⟨u, hu, hu1, hu0r, hu0r'⟩ := hunrel
    exact Or.inr ⟨c, c₁, c₂, r, r', u, hrr', hc₁_ne, hc₂_ne, hrc, hr'c, hrc₁, hr'c₂,
      hu, hu1, hu0r, hu0r'⟩
  · have hr''_sub : U ∩ hammingRow r'' ⊆ {![r'', c]} := fun u hu ↦ by
      obtain ⟨huU, hu0⟩ := Finset.mem_inter.mp hu
      rw [mem_hammingRow] at hu0
      have huc : u 1 = c := by_contra fun hne ↦
        hunrel ⟨u, huU, hne, hu0 ▸ hr''_r, hu0 ▸ hr''_r'⟩
      exact Finset.mem_singleton.mpr ((eta_fin_two u).symm.trans (by rw [hu0, huc]))
    have hr''_le : #(U ∩ hammingRow r'') ≤ 1 := (Finset.card_le_card hr''_sub).trans (by simp)
    have hr_eq_three : #(U ∩ hammingRow r) = 3 := by omega
    have hfull : hammingRow r ⊆ U :=
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [card_hammingRow, hr_eq_three])) ▸ Finset.inter_subset_left
    obtain ⟨c₃, hc₃_c, hc₃_c₂, -⟩ := exists_third_fin_three hc₂_ne.symm
    exact Or.inl ⟨r', r, r, c, c₂, ![r, c₃], hc₂_ne.symm, hrr', hrr', hr'c, hr'c₂, hrc,
      hfull (by simp), hfull (by simp), hrr', hc₃_c, hc₃_c₂⟩

private def deleteRowColEmb {p : ℕ} (r c : Fin (p + 1)) :
    (Fin 2 → Fin p) ↪ (Fin 2 → Fin (p + 1)) where
  toFun x := ![r.succAbove (x 0), c.succAbove (x 1)]
  inj' x y h := by
    obtain ⟨h0, h1⟩ := pair_eq_pair_iff.mp h
    exact ext_fin_two (Fin.succAbove_right_injective h0) (Fin.succAbove_right_injective h1)

@[simp]
private lemma deleteRowColEmb_apply {p : ℕ} (r c : Fin (p + 1)) (x : Fin 2 → Fin p) :
    deleteRowColEmb r c x = ![r.succAbove (x 0), c.succAbove (x 1)] := rfl

private lemma pluck_of_deleteRowCol {p : ℕ} {r c : Fin (p + 1)} {U : Finset (Fin 2 → Fin (p + 1))}
    {U' : Finset (Fin 2 → Fin p)} (hmap : U'.map (deleteRowColEmb r c) ⊆ U)
    (h : HasRowPluckWithUnrelated U' ∨ HasColPluckWithUnrelated U') :
    HasRowPluckWithUnrelated U ∨ HasColPluckWithUnrelated U := by
  have hmem : ∀ a b : Fin p, ![a, b] ∈ U' → ![r.succAbove a, c.succAbove b] ∈ U :=
    fun a b hab ↦ hmap (Finset.mem_map.mpr ⟨![a, b], hab, rfl⟩)
  rcases h with ⟨r₀, r₁, r₂, c₁, c₂, u, hc, hr₁, hr₂, hp₁, hp₂, hq₁, hq₂, hu, hu0, hu1, hu2⟩ |
      ⟨c₀, c₁, c₂, r₁, r₂, u, hr, hc₁, hc₂, hp₁, hp₂, hq₁, hq₂, hu, hu1, hu0₁, hu0₂⟩
  · exact Or.inl ⟨r.succAbove r₀, r.succAbove r₁, r.succAbove r₂, c.succAbove c₁, c.succAbove c₂,
      deleteRowColEmb r c u, Fin.succAbove_right_injective.ne hc,
      Fin.succAbove_right_injective.ne hr₁, Fin.succAbove_right_injective.ne hr₂,
      hmem r₀ c₁ hp₁, hmem r₀ c₂ hp₂, hmem r₁ c₁ hq₁, hmem r₂ c₂ hq₂,
      hmap (Finset.mem_map.mpr ⟨u, hu, rfl⟩), Fin.succAbove_right_injective.ne hu0,
      Fin.succAbove_right_injective.ne hu1, Fin.succAbove_right_injective.ne hu2⟩
  · exact Or.inr ⟨c.succAbove c₀, c.succAbove c₁, c.succAbove c₂, r.succAbove r₁, r.succAbove r₂,
      deleteRowColEmb r c u, Fin.succAbove_right_injective.ne hr,
      Fin.succAbove_right_injective.ne hc₁, Fin.succAbove_right_injective.ne hc₂,
      hmem r₁ c₀ hp₁, hmem r₂ c₀ hp₂, hmem r₁ c₁ hq₁, hmem r₂ c₂ hq₂,
      hmap (Finset.mem_map.mpr ⟨u, hu, rfl⟩), Fin.succAbove_right_injective.ne hu1,
      Fin.succAbove_right_injective.ne hu0₁, Fin.succAbove_right_injective.ne hu0₂⟩

private lemma eq_two_of_le_two_of_sum_eq {q : ℕ} {f : Fin q → ℕ} (hle : ∀ i, f i ≤ 2)
    (hsum : ∑ i, f i = 2 * q) (i : Fin q) : f i = 2 := by
  by_contra hne
  have hlt := Finset.sum_lt_sum (fun s _ ↦ hle s) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt; omega

private lemma exists_pluck_of_all_lines_le_two {q : ℕ} (hq : 4 ≤ q) {U : Finset (Fin 2 → Fin q)}
    (hU : #U = 2 * q) (hrow_le : ∀ r : Fin q, #(U ∩ hammingRow r) ≤ 2)
    (hcol_le : ∀ c : Fin q, #(U ∩ hammingCol c) ≤ 2) : HasRowPluckWithUnrelated U := by
  have hrow_eq := eq_two_of_le_two_of_sum_eq hrow_le ((sum_card_inter_hammingRow U).trans hU)
  have hcol_eq := eq_two_of_le_two_of_sum_eq hcol_le ((sum_card_inter_hammingCol U).trans hU)
  let r₀ : Fin q := ⟨0, by omega⟩
  obtain ⟨c₁, c₂, hc₁₂, hc_eq⟩ := Finset.card_eq_two.mp (by rw [card_rowCols, hrow_eq r₀])
  have hp₁ : ![r₀, c₁] ∈ U := mem_rowCols.mp (hc_eq ▸ Finset.mem_insert_self c₁ {c₂})
  have hp₂ : ![r₀, c₂] ∈ U := mem_rowCols.mp (hc_eq ▸ by simp)
  obtain ⟨r₁, hr₁, hq₁⟩ := exists_ne_of_mem_colRows_of_two_le hp₁ (by rw [hcol_eq c₁])
  obtain ⟨r₂, hr₂, hq₂⟩ := exists_ne_of_mem_colRows_of_two_le hp₂ (by rw [hcol_eq c₂])
  let cover : Finset (Fin 2 → Fin q) := hammingRow r₀ ∪ hammingCol c₁ ∪ hammingCol c₂
  have hcov_le : #(U ∩ cover) ≤ 6 := by
    have heq : U ∩ cover = (U ∩ hammingRow r₀) ∪ (U ∩ hammingCol c₁) ∪ (U ∩ hammingCol c₂) := by
      simp [cover, Finset.inter_union_distrib_left]
    rw [heq]
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans_eq
        (by rw [hrow_eq r₀, hcol_eq c₁, hcol_eq c₂]))
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp (show 0 < #(U \ cover) by
    have hadd := Finset.card_sdiff_add_card_inter U cover; omega)
  obtain ⟨huU, hu_not⟩ := Finset.mem_sdiff.mp hu_mem
  simp only [cover, Finset.mem_union, mem_hammingRow, mem_hammingCol, not_or] at hu_not
  exact ⟨r₀, r₁, r₂, c₁, c₂, u, hc₁₂, hr₁, hr₂, hp₁, hp₂, hq₁, hq₂,
    huU, hu_not.1.1, hu_not.1.2, hu_not.2⟩

private lemma colPluck_of_rectangle_and_two_in_col {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    {r r' c_small c_big : Fin q} (hrr' : r ≠ r') (hcsb : c_big ≠ c_small)
    (h1 : ![r, c_small] ∈ U) (h2 : ![r', c_small] ∈ U)
    (h3 : ![r, c_big] ∈ U) (h4 : ![r', c_big] ∈ U)
    (hcard : 2 ≤ #((U \ hammingRow r) ∩ hammingCol c_big)) :
    HasColPluckWithUnrelated U := by
  have h4_mem : ![r', c_big] ∈ (U \ hammingRow r) ∩ hammingCol c_big := by simp [h4, hrr'.symm]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp
    (show 0 < #(((U \ hammingRow r) ∩ hammingCol c_big).erase ![r', c_big]) by
      rw [Finset.card_erase_of_mem h4_mem]; omega)
  obtain ⟨hu_ne, hu_S⟩ := Finset.mem_erase.mp hu
  obtain ⟨hu_diff, hu_col⟩ := Finset.mem_inter.mp hu_S
  obtain ⟨huU, hu_not_r⟩ := Finset.mem_sdiff.mp hu_diff
  rw [mem_hammingRow] at hu_not_r
  rw [mem_hammingCol] at hu_col
  exact ⟨c_small, c_big, c_big, r, r', u, hrr', hcsb, hcsb, h1, h2, h3, h4,
    huU, hu_col ▸ hcsb, hu_not_r, fun h0 ↦ hu_ne (ext_fin_two h0 hu_col)⟩

private lemma exists_pluck_of_three_le_row {q : ℕ} (hq : 4 ≤ q) {U : Finset (Fin 2 → Fin q)}
    (hU : #U = 2 * q) (hunion : ∀ r c : Fin q, 3 ≤ #(U ∩ (hammingRow r ∪ hammingCol c)))
    {r : Fin q} (hr : 3 ≤ #(U ∩ hammingRow r)) :
    HasRowPluckWithUnrelated U ∨ HasColPluckWithUnrelated U := by
  let P : Finset (Fin q) := (rowCols U r).filter fun c ↦ 2 ≤ #(U ∩ hammingCol c)
  have hP_ge : 2 ≤ #P := by
    by_contra hlt; push Not at hlt
    have hcP : #(rowCols U r \ P) = #(rowCols U r) - #P :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (show 0 < #(rowCols U r \ P) by
      rw [hcP, card_rowCols]; omega)
    obtain ⟨hc₀_mem, hc₀_notP⟩ := Finset.mem_sdiff.mp hc₀
    have hc₀_lt : #(U ∩ hammingCol c₀) < 2 := by simpa [P, hc₀_mem] using hc₀_notP
    have hall_ge_two : ∀ s ∈ Finset.univ.erase r, 2 ≤ #(U ∩ hammingRow s) := fun s _ ↦ by
      have hu3 := hunion s c₀
      have hle : #(U ∩ (hammingRow s ∪ hammingCol c₀)) ≤
          #(U ∩ hammingRow s) + #(U ∩ hammingCol c₀) := by
        rw [Finset.inter_union_distrib_left]; exact Finset.card_union_le _ _
      omega
    have hsum_all := sum_card_inter_hammingRow U
    have hadd := Finset.add_sum_erase Finset.univ (fun s ↦ #(U ∩ hammingRow s)) (Finset.mem_univ r)
    have herase_ge : 2 * (q - 1) ≤ ∑ s ∈ Finset.univ.erase r, #(U ∩ hammingRow s) :=
      calc
        2 * (q - 1) = ∑ _s ∈ (Finset.univ : Finset (Fin q)).erase r, 2 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ r), mul_comm]
        _ ≤ ∑ s ∈ Finset.univ.erase r, #(U ∩ hammingRow s) := Finset.sum_le_sum hall_ge_two
    omega
  obtain ⟨c₁, hc₁P, c₂, hc₂P, hc₁₂⟩ := Finset.one_lt_card.mp hP_ge
  have hp₁ : ![r, c₁] ∈ U := mem_rowCols.mp (Finset.mem_filter.mp hc₁P).1
  have hp₂ : ![r, c₂] ∈ U := mem_rowCols.mp (Finset.mem_filter.mp hc₂P).1
  obtain ⟨r₁, hr₁, hq₁⟩ := exists_ne_of_mem_colRows_of_two_le hp₁ (Finset.mem_filter.mp hc₁P).2
  obtain ⟨r₂, hr₂, hq₂⟩ := exists_ne_of_mem_colRows_of_two_le hp₂ (Finset.mem_filter.mp hc₂P).2
  by_cases hsub : U ⊆ hammingRow r ∪ hammingCol c₁ ∪ hammingCol c₂
  · let V : Finset (Fin 2 → Fin q) := U \ hammingRow r
    have hr_le_q : #(U ∩ hammingRow r) ≤ q :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_hammingRow r)
    have hV_ge : q ≤ #V := by
      have hadd : #V + #(U ∩ hammingRow r) = #U := Finset.card_sdiff_add_card_inter U (hammingRow r)
      omega
    have hV_cols : ∀ x ∈ V, x 1 = c₁ ∨ x 1 = c₂ := fun x hx ↦ by
      obtain ⟨hxU, hx_not_r⟩ := Finset.mem_sdiff.mp hx
      have hx_cov := hsub hxU
      simp only [Finset.mem_union, mem_hammingRow, mem_hammingCol] at hx_cov hx_not_r
      exact hx_cov.elim (fun h ↦ h.elim (fun h0 ↦ (hx_not_r h0).elim) Or.inl) Or.inr
    have hex_r' : ∃ r' ∈ Finset.univ.erase r, 2 ≤ #(V ∩ hammingRow r') := by
      by_contra hall; push Not at hall
      have h0 : V ∩ hammingRow r = ∅ := by ext x; simp [V]
      have hadd :=
        Finset.add_sum_erase Finset.univ (fun s ↦ #(V ∩ hammingRow s)) (Finset.mem_univ r)
      rw [h0, Finset.card_empty, zero_add, sum_card_inter_hammingRow] at hadd
      have hle : ∑ s ∈ Finset.univ.erase r, #(V ∩ hammingRow s) ≤
          ∑ _s ∈ (Finset.univ : Finset (Fin q)).erase r, 1 :=
        Finset.sum_le_sum fun s hs ↦ Nat.lt_succ_iff.mp (hall s hs)
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hle
      omega
    obtain ⟨r', hr'_mem, hr'_ge⟩ := hex_r'
    have hrr' : r ≠ r' := (Finset.mem_erase.mp hr'_mem).1.symm
    have hr'_sub : V ∩ hammingRow r' ⊆ {![r', c₁], ![r', c₂]} := fun x hx ↦ by
      obtain ⟨hxV, hx0⟩ := Finset.mem_inter.mp hx
      rw [mem_hammingRow] at hx0
      rcases hV_cols x hxV with h1 | h2 <;> (rw [← eta_fin_two x, hx0]; simp [*])
    have hr'_eq : V ∩ hammingRow r' = {![r', c₁], ![r', c₂]} :=
      Finset.eq_of_subset_of_card_le hr'_sub
        ((Finset.card_pair (fun h ↦ hc₁₂ (pair_eq_pair_iff.mp h).2)).trans_le hr'_ge)
    have hm1 : ![r', c₁] ∈ V ∩ hammingRow r' := by rw [hr'_eq]; simp
    have hm2 : ![r', c₂] ∈ V ∩ hammingRow r' := by rw [hr'_eq]; simp
    have hr'c₁ : ![r', c₁] ∈ U := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm1).1).1
    have hr'c₂ : ![r', c₂] ∈ U := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm2).1).1
    have hV_union : V = (V ∩ hammingCol c₁) ∪ (V ∩ hammingCol c₂) := Finset.ext fun x ↦ by
      simp only [Finset.mem_union, Finset.mem_inter, mem_hammingCol]
      exact ⟨fun hx ↦ (hV_cols x hx).elim (fun h1 ↦ Or.inl ⟨hx, h1⟩) (fun h2 ↦ Or.inr ⟨hx, h2⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hV_le_add : #V ≤ #(V ∩ hammingCol c₁) + #(V ∩ hammingCol c₂) := by
      conv_lhs => rw [hV_union]
      exact Finset.card_union_le _ _
    rcases (by omega : 2 ≤ #(V ∩ hammingCol c₁) ∨ 2 ≤ #(V ∩ hammingCol c₂)) with hbig₁ | hbig₂
    · exact Or.inr (colPluck_of_rectangle_and_two_in_col hrr' hc₁₂ hp₂ hr'c₂ hp₁ hr'c₁ hbig₁)
    · exact Or.inr (colPluck_of_rectangle_and_two_in_col hrr' hc₁₂.symm hp₁ hr'c₁ hp₂ hr'c₂ hbig₂)
  · obtain ⟨u, huU, hu_not⟩ := Finset.not_subset.mp hsub
    simp only [Finset.mem_union, mem_hammingRow, mem_hammingCol, not_or] at hu_not
    exact Or.inl ⟨r, r₁, r₂, c₁, c₂, u, hc₁₂, hr₁, hr₂, hp₁, hp₂, hq₁, hq₂,
      huU, hu_not.1.1, hu_not.1.2, hu_not.2⟩

/-- Every subset `U : Finset (Fin 2 → Fin q)` of cardinality at least `2 * q` (with `3 ≤ q`)
contains either a row-pluck or a column-pluck configuration together with an unrelated vertex. -/
theorem exists_pluck_of_two_mul_le_card {q : ℕ} (hq : 3 ≤ q) (U : Finset (Fin 2 → Fin q))
    (hU : 2 * q ≤ #U) :
    HasRowPluckWithUnrelated U ∨ HasColPluckWithUnrelated U := by
  revert U
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro U hU
    obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hU
    suffices h₀ : HasRowPluckWithUnrelated U₀ ∨ HasColPluckWithUnrelated U₀ from
      h₀.imp (HasRowPluckWithUnrelated.mono hU₀_sub) (HasColPluckWithUnrelated.mono hU₀_sub)
    rcases eq_or_lt_of_le hq with rfl | hq_gt
    · exact exists_pluck_of_card_eq_six U₀ hU₀_card
    · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
      by_cases hdel : ∃ r c : Fin (p + 1), #(U₀ ∩ (hammingRow r ∪ hammingCol c)) ≤ 2
      · obtain ⟨r, c, hrc_le⟩ := hdel
        let emb := deleteRowColEmb r c
        let U' : Finset (Fin 2 → Fin p) := Finset.univ.filter fun x ↦ emb x ∈ U₀
        have hmap_eq : U'.map emb = U₀ \ (hammingRow r ∪ hammingCol c) := Finset.ext fun y ↦ by
          simp only [U', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff, Finset.mem_union, mem_hammingRow, mem_hammingCol, not_or]
          refine ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ ⟨hx, by simp [emb, r.succAbove_ne (x 0),
            c.succAbove_ne (x 1)]⟩, fun ⟨hyU, hy0, hy1⟩ ↦ ?_⟩
          obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hy0
          obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq hy1
          have hxy : emb ![i₀, i₁] = y := by simp [emb, hi₀, hi₁, eta_fin_two]
          exact ⟨![i₀, i₁], hxy.symm ▸ hyU, hxy⟩
        have hU'_card : 2 * p ≤ #U' := by
          have hcm : #U' = #(U₀ \ (hammingRow r ∪ hammingCol c)) := by
            rw [← Finset.card_map emb, hmap_eq]
          have hadd := Finset.card_sdiff_add_card_inter U₀ (hammingRow r ∪ hammingCol c); omega
        exact pluck_of_deleteRowCol (hmap_eq ▸ Finset.sdiff_subset)
          (ih p (by omega) (by omega) U' hU'_card)
      · push Not at hdel
        by_cases hall_le : (∀ r : Fin (p + 1), #(U₀ ∩ hammingRow r) ≤ 2) ∧
            ∀ c : Fin (p + 1), #(U₀ ∩ hammingCol c) ≤ 2
        · exact Or.inl (exists_pluck_of_all_lines_le_two (by omega) hU₀_card hall_le.1 hall_le.2)
        · rw [not_and_or] at hall_le
          rcases hall_le with hnot_row | hnot_col
          · push Not at hnot_row; obtain ⟨r, hr⟩ := hnot_row
            exact exists_pluck_of_three_le_row (by omega) hU₀_card hdel hr
          · push Not at hnot_col; obtain ⟨c, hc⟩ := hnot_col
            let U₀_swap := U₀.map (hammingCoordSwap (p + 1)).toEmbedding
            have hunion_swap : ∀ r' c' : Fin (p + 1),
                3 ≤ #(U₀_swap ∩ (hammingRow r' ∪ hammingCol c')) := fun r' c' ↦ by
              have hEq : (U₀ ∩ (hammingRow c' ∪ hammingCol r')).map
                  (hammingCoordSwap (p + 1)).toEmbedding =
                    U₀_swap ∩ (hammingRow r' ∪ hammingCol c') := Finset.ext fun x ↦ by
                simp only [U₀_swap, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_inter,
                  Finset.mem_union, mem_hammingRow, mem_hammingCol]
                exact ⟨by rintro ⟨z, ⟨hzU, hrc⟩, rfl⟩; exact ⟨⟨z, hzU, rfl⟩, hrc.symm⟩,
                  by rintro ⟨⟨z, hzU, rfl⟩, hrc⟩; exact ⟨z, ⟨hzU, hrc.symm⟩, rfl⟩⟩
              rw [← hEq, Finset.card_map]; exact hdel c' r'
            have hr_swap : 3 ≤ #(U₀_swap ∩ hammingRow c) := by
              have hEq : (U₀ ∩ hammingCol c).map (hammingCoordSwap (p + 1)).toEmbedding =
                  U₀_swap ∩ hammingRow c := Finset.ext fun x ↦ by
                simp only [U₀_swap, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_inter,
                  mem_hammingCol, mem_hammingRow]
                exact ⟨by rintro ⟨z, ⟨hzU, hzc⟩, rfl⟩; exact ⟨⟨z, hzU, rfl⟩, hzc⟩,
                  by rintro ⟨⟨z, hzU, rfl⟩, hzc⟩; exact ⟨z, ⟨hzU, hzc⟩, rfl⟩⟩
              rw [← hEq, Finset.card_map]; exact hc
            rcases exists_pluck_of_three_le_row (by omega) (by simp [U₀_swap, hU₀_card])
                hunion_swap hr_swap with h1 | h2
            · exact Or.inr (hasRowPluckWithUnrelated_map_hammingCoordSwap_iff.mp h1)
            · exact Or.inl (hasColPluckWithUnrelated_map_hammingCoordSwap_iff.mp h2)

/-- For `3 ≤ q`, every subset `U : Finset (Fin 2 → Fin q)` of cardinality `2 * q ≤ #U` has induced
VC-dimension at least `2` in `uniformHammingDistGraph 2 q 2`. -/
theorem two_le_vcDim_induce_dist_two_of_two_mul_le_card {q : ℕ} (hq : 3 ≤ q)
    (U : Finset (Fin 2 → Fin q)) (hU : 2 * q ≤ #U) :
    2 ≤ ((uniformHammingDistGraph 2 q 2).induce (U : Set (Fin 2 → Fin q))).vcDim :=
  two_le_vcDim_induce_dist_two_of_pluck (exists_pluck_of_two_mul_le_card hq U hU)

end ThresholdTwoQ

/-! ### 4. Coordinate-Axis Extremal Family `zeroAxisSet` and Tightness -/

section Tightness

/-- The coordinate-axis subset `{(x₀, x₁) ∈ Fin 2 → Fin q | x₀ = 0 ∨ x₁ = 0}` of cardinality
`2 * q - 1` (for `1 ≤ q`), witnessing sharpness of the `2 * q` threshold in `H(2, q, 2)`. -/
def zeroAxisSet (q : ℕ) : Finset (Fin 2 → Fin q) :=
  (Finset.univ : Finset (Fin 2 → Fin q)).filter fun x ↦ (x 0).val = 0 ∨ (x 1).val = 0

/-- Definitional expansion of `zeroAxisSet`. -/
theorem zeroAxisSet_def (q : ℕ) :
    zeroAxisSet q =
      (Finset.univ : Finset (Fin 2 → Fin q)).filter fun x ↦ (x 0).val = 0 ∨ (x 1).val = 0 := rfl

@[simp, grind =]
theorem mem_zeroAxisSet {q : ℕ} {x : Fin 2 → Fin q} :
    x ∈ zeroAxisSet q ↔ (x 0).val = 0 ∨ (x 1).val = 0 := by simp [zeroAxisSet_def]

/-- For `1 ≤ q`, `zeroAxisSet q` is the union of row `0` and column `0`. -/
theorem zeroAxisSet_eq_hammingRow_union_hammingCol {q : ℕ} (hq : 1 ≤ q) :
    zeroAxisSet q = hammingRow ⟨0, hq⟩ ∪ hammingCol ⟨0, hq⟩ := by
  ext x; simp [Fin.ext_iff]

/-- For `1 ≤ q`, `zeroAxisSet q` has cardinality `2 * q - 1`. -/
theorem card_zeroAxisSet {q : ℕ} (hq : 1 ≤ q) : #(zeroAxisSet q) = 2 * q - 1 := by
  rw [zeroAxisSet_eq_hammingRow_union_hammingCol hq]
  have hadd := Finset.card_union_add_card_inter (hammingRow ⟨0, hq⟩) (hammingCol ⟨0, hq⟩)
  rw [hammingRow_inter_hammingCol, Finset.card_singleton, card_hammingRow, card_hammingCol] at hadd
  omega

/-- For every `q : ℕ`, the induced subgraph of `uniformHammingDistGraph 2 q 2` on `zeroAxisSet q`
has VC-dimension strictly less than `2`. -/
theorem vcDim_induce_zeroAxisSet_lt_two (q : ℕ) :
    ((uniformHammingDistGraph 2 q 2).induce (zeroAxisSet q : Set (Fin 2 → Fin q))).vcDim < 2 := by
  by_contra hge; push Not at hge
  rw [vcDim_induce_eq_induceNeighborFamily_vcDim] at hge
  have hne : (induceNeighborFamily (uniformHammingDistGraph 2 q 2) (zeroAxisSet q)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.vcDim_empty] at hge; omega
  obtain ⟨S, hScard, hS⟩ := Finset.exists_shatters_card_eq_vcDim hne
  obtain ⟨W, hWS, hW2⟩ := Finset.exists_subset_card_eq (hge.trans_eq hScard.symm)
  have hW := hS.mono_right hWS
  have hWU : W ⊆ zeroAxisSet q := subset_of_shatters_induceNeighborFamily hW
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hW2
  have hxZ : x ∈ zeroAxisSet q := hWU (by simp)
  have hyZ : y ∈ zeroAxisSet q := hWU (by simp)
  have hshat := (shatters_induceNeighborFamily_iff hWU).mp hW
  obtain ⟨uxy, huxyZ, huxy_eq⟩ := hshat {x, y} Finset.Subset.rfl
  obtain ⟨ux, huxZ, hux_eq⟩ := hshat {x} (by simp)
  have huxy_x : (uniformHammingDistGraph 2 q 2).Adj uxy x :=
    (Finset.mem_filter.mp (by rw [huxy_eq]; simp)).2
  have huxy_y : (uniformHammingDistGraph 2 q 2).Adj uxy y :=
    (Finset.mem_filter.mp (by rw [huxy_eq]; simp)).2
  have hux_x : (uniformHammingDistGraph 2 q 2).Adj ux x :=
    (Finset.mem_filter.mp (by rw [hux_eq]; simp)).2
  have hux_ny : ¬ (uniformHammingDistGraph 2 q 2).Adj ux y := fun hadj ↦ by
    have hm : y ∈ ({x, y} : Finset (Fin 2 → Fin q)).filter
        ((uniformHammingDistGraph 2 q 2).Adj ux) := Finset.mem_filter.mpr ⟨by simp, hadj⟩
    rw [hux_eq, Finset.mem_singleton] at hm; exact hxy hm.symm
  rw [uniformHammingDistGraph_two_two_adj_iff] at huxy_x huxy_y hux_x hux_ny
  rcases mem_zeroAxisSet.mp huxyZ with huxy0 | huxy1
  · have hx0 : (x 0).val ≠ 0 := fun h0 ↦ huxy_x.1 (Fin.ext (huxy0.trans h0.symm))
    have hy0 : (y 0).val ≠ 0 := fun h0 ↦ huxy_y.1 (Fin.ext (huxy0.trans h0.symm))
    have hx1 : (x 1).val = 0 := (mem_zeroAxisSet.mp hxZ).resolve_left hx0
    have hy1 : (y 1).val = 0 := (mem_zeroAxisSet.mp hyZ).resolve_left hy0
    have hux1 : (ux 1).val ≠ 0 := fun h1 ↦ hux_x.2 (Fin.ext (h1.trans hx1.symm))
    have hux0 : (ux 0).val = 0 := (mem_zeroAxisSet.mp huxZ).resolve_right hux1
    exact hux_ny ⟨fun h ↦ hy0 (congrArg Fin.val h.symm ▸ hux0),
      fun h ↦ hux1 (congrArg Fin.val h ▸ hy1)⟩
  · have hx1 : (x 1).val ≠ 0 := fun h1 ↦ huxy_x.2 (Fin.ext (huxy1.trans h1.symm))
    have hy1 : (y 1).val ≠ 0 := fun h1 ↦ huxy_y.2 (Fin.ext (huxy1.trans h1.symm))
    have hx0 : (x 0).val = 0 := (mem_zeroAxisSet.mp hxZ).resolve_right hx1
    have hy0 : (y 0).val = 0 := (mem_zeroAxisSet.mp hyZ).resolve_right hy1
    have hux0 : (ux 0).val ≠ 0 := fun h0 ↦ hux_x.1 (Fin.ext (h0.trans hx0.symm))
    have hux1 : (ux 1).val = 0 := (mem_zeroAxisSet.mp huxZ).resolve_left hux0
    exact hux_ny ⟨fun h ↦ hux0 (congrArg Fin.val h ▸ hy0),
      fun h ↦ hy1 (congrArg Fin.val h.symm ▸ hux1)⟩

/-- For `2 ≤ q`, the induced subgraph of `uniformHammingDistGraph 2 q 2` on `zeroAxisSet q` has
exact VC-dimension `1`. -/
theorem vcDim_induce_zeroAxisSet_eq_one {q : ℕ} (hq : 2 ≤ q) :
    ((uniformHammingDistGraph 2 q 2).induce (zeroAxisSet q : Set (Fin 2 → Fin q))).vcDim = 1 := by
  have hlt := vcDim_induce_zeroAxisSet_lt_two q
  let z₀ : Fin q := ⟨0, by omega⟩
  let z₁ : Fin q := ⟨1, by omega⟩
  have hz01 : z₀ ≠ z₁ := fun h ↦ by simpa [z₀, z₁] using congrArg Fin.val h
  have hadj : (uniformHammingDistGraph 2 q 2).Adj ![z₀, z₁] ![z₁, z₀] :=
    uniformHammingDistGraph_two_two_adj_iff.mpr ⟨hz01, hz01.symm⟩
  have hge := one_le_vcDim_induce_of_adj (U := zeroAxisSet q) (by simp [z₀]) (by simp [z₀]) hadj
  omega

/-- For `3 ≤ q`, there exists a subset `U : Finset (Fin 2 → Fin q)` of cardinality `2 * q - 1`
whose induced subgraph in `uniformHammingDistGraph 2 q 2` has VC-dimension strictly less than
`2`. -/
theorem exists_subset_dist_two_card_two_mul_sub_one_vcDim_lt_two {q : ℕ} (hq : 3 ≤ q) :
    ∃ U : Finset (Fin 2 → Fin q), #U = 2 * q - 1 ∧
      ((uniformHammingDistGraph 2 q 2).induce (U : Set (Fin 2 → Fin q))).vcDim < 2 :=
  ⟨zeroAxisSet q, card_zeroAxisSet (by omega), vcDim_induce_zeroAxisSet_lt_two q⟩

/-- Tight `2 * q` threshold for VC-dimension at least `2` in `H(2, q, 2)`: for every `3 ≤ q`, every
subset `U` of cardinality at least `2 * q` has induced VC-dimension at least `2`, and there exists a
subset of cardinality `2 * q - 1` with induced VC-dimension strictly less than `2`. -/
theorem vcDim_dist_two_ge_two_and_tight {q : ℕ} (hq : 3 ≤ q) :
    (∀ U : Finset (Fin 2 → Fin q), 2 * q ≤ #U →
      2 ≤ ((uniformHammingDistGraph 2 q 2).induce (U : Set (Fin 2 → Fin q))).vcDim) ∧
    ∃ U : Finset (Fin 2 → Fin q), #U = 2 * q - 1 ∧
      ((uniformHammingDistGraph 2 q 2).induce (U : Set (Fin 2 → Fin q))).vcDim < 2 :=
  ⟨two_le_vcDim_induce_dist_two_of_two_mul_le_card hq,
    exists_subset_dist_two_card_two_mul_sub_one_vcDim_lt_two hq⟩

end Tightness

/-! ### 5. Upper Bound `VC(H(2, q, 2)) ≤ 3`, `H(2, 4, 2)` Counterexample, and `H(d, q, 2)` Slices -/

section HigherDimensionsAndBenchmark

private lemma card_filter_coord_le_two_of_shatters_dist_two {q : ℕ}
    {W : Finset (Fin 2 → Fin q)}
    (hW : (uniformHammingDistGraph 2 q 2).neighborFamily.Shatters W) (i : Fin 2) (a : Fin q) :
    #(W.filter fun x ↦ x i = a) ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨T, hT, hT3⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hT3
  have hxi : x i = a := (Finset.mem_filter.mp (hT (by simp))).2
  have hyi : y i = a := (Finset.mem_filter.mp (hT (by simp))).2
  have hzi : z i = a := (Finset.mem_filter.mp (hT (by simp))).2
  have hshat3 := hW.mono_right (hT.trans (Finset.filter_subset _ W))
  obtain ⟨A, hA, hTA⟩ := hshat3 (show ({x} : Finset (Fin 2 → Fin q)) ⊆ {x, y, z} by simp)
  obtain ⟨u, rfl⟩ := mem_neighborFamily.mp hA
  have hiff := Finset.ext_iff.mp hTA
  have hux : (uniformHammingDistGraph 2 q 2).Adj u x :=
    (mem_neighborFinset _ u x).mp (Finset.mem_inter.mp ((hiff x).mpr (by simp))).2
  have huny : ¬ (uniformHammingDistGraph 2 q 2).Adj u y := fun hadj ↦
    hxy (Finset.mem_singleton.mp
      ((hiff y).mp (Finset.mem_inter.mpr ⟨by simp, (mem_neighborFinset _ u y).mpr hadj⟩))).symm
  have hunz : ¬ (uniformHammingDistGraph 2 q 2).Adj u z := fun hadj ↦
    hxz (Finset.mem_singleton.mp
      ((hiff z).mp (Finset.mem_inter.mpr ⟨by simp, (mem_neighborFinset _ u z).mpr hadj⟩))).symm
  rw [uniformHammingDistGraph_two_two_adj_iff] at hux huny hunz
  fin_cases i
  · have hu0 : u 0 ≠ a := hxi ▸ hux.1
    have huy1 : u 1 = y 1 := by_contra fun hne ↦ huny ⟨hyi ▸ hu0, hne⟩
    have huz1 : u 1 = z 1 := by_contra fun hne ↦ hunz ⟨hzi ▸ hu0, hne⟩
    exact hyz (ext_fin_two (hyi.trans hzi.symm) (huy1.symm.trans huz1))
  · have hu1 : u 1 ≠ a := hxi ▸ hux.2
    have huy0 : u 0 = y 0 := by_contra fun hne ↦ huny ⟨hne, hyi ▸ hu1⟩
    have huz0 : u 0 = z 0 := by_contra fun hne ↦ hunz ⟨hne, hzi ▸ hu1⟩
    exact hyz (ext_fin_two (huy0.symm.trans huz0) (hyi.trans hzi.symm))

/-- Every distance-`2` Hamming graph `uniformHammingDistGraph 2 q 2` in dimension `2` has
VC-dimension at most `3`. -/
theorem vcDim_uniformHammingDistGraph_two_two_le_three (q : ℕ) :
    (uniformHammingDistGraph 2 q 2).vcDim ≤ 3 := by
  rw [vcDim_le_iff]
  intro S hS; by_contra hgt; push Not at hgt
  obtain ⟨W, hWS, hW4⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  have hW := hS.mono_right hWS
  obtain ⟨A₀, hA₀, hWA₀⟩ := hW (Finset.empty_subset W)
  obtain ⟨u₀, rfl⟩ := mem_neighborFamily.mp hA₀
  let r₀ := u₀ 0
  let c₀ := u₀ 1
  have hW_sub : W ⊆ hammingRow r₀ ∪ hammingCol c₀ := fun w hw ↦ by
    have hnot : ¬ (uniformHammingDistGraph 2 q 2).Adj u₀ w := fun hadj ↦
      Finset.notMem_empty w (hWA₀ ▸ Finset.mem_inter.mpr ⟨hw, (mem_neighborFinset _ u₀ w).mpr hadj⟩)
    rw [uniformHammingDistGraph_two_two_adj_iff, not_and_or, not_ne_iff, not_ne_iff] at hnot
    exact hnot.elim (fun h0 ↦ Finset.mem_union_left _ (mem_hammingRow.mpr h0.symm))
      (fun h1 ↦ Finset.mem_union_right _ (mem_hammingCol.mpr h1.symm))
  let A := W ∩ hammingRow r₀
  let B := W ∩ hammingCol c₀
  have hW_eq : W = A ∪ B := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hW_sub]
  have hA_le : #A ≤ 2 := by
    have hEq : A = W.filter fun x ↦ x 0 = r₀ := by ext; simp [A]
    exact hEq ▸ card_filter_coord_le_two_of_shatters_dist_two hW 0 r₀
  have hB_le : #B ≤ 2 := by
    have hEq : B = W.filter fun x ↦ x 1 = c₀ := by ext; simp [B]
    exact hEq ▸ card_filter_coord_le_two_of_shatters_dist_two hW 1 c₀
  have hadd := Finset.card_union_add_card_inter A B
  rw [← hW_eq, hW4] at hadd
  have hAB_empty : A ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨x₁, x₂, hx₁₂, hA_pair⟩ := Finset.card_eq_two.mp (show #A = 2 by omega)
  obtain ⟨y₁, y₂, hy₁₂, hB_pair⟩ := Finset.card_eq_two.mp (show #B = 2 by omega)
  have hx₁A : x₁ ∈ A := hA_pair ▸ by simp
  have hx₂A : x₂ ∈ A := hA_pair ▸ by simp
  have hy₁B : y₁ ∈ B := hB_pair ▸ by simp
  have hy₂B : y₂ ∈ B := hB_pair ▸ by simp
  have hx₂_notB : x₂ ∉ B := fun h ↦
    Finset.notMem_empty x₂ (hAB_empty ▸ Finset.mem_inter.mpr ⟨hx₂A, h⟩)
  have hx₁_notB : x₁ ∉ B := fun h ↦
    Finset.notMem_empty x₁ (hAB_empty ▸ Finset.mem_inter.mpr ⟨hx₁A, h⟩)
  obtain ⟨C, hC, hWC⟩ := hW (Finset.singleton_subset_iff.mpr (Finset.inter_subset_left hx₁A))
  obtain ⟨u, rfl⟩ := mem_neighborFamily.mp hC
  have hiff := Finset.ext_iff.mp hWC
  have hux₁ := uniformHammingDistGraph_two_two_adj_iff.mp
    ((mem_neighborFinset _ u x₁).mp (Finset.mem_inter.mp ((hiff x₁).mpr (by simp))).2)
  have hun : ∀ w ∈ W, w ≠ x₁ → ¬ (u 0 ≠ w 0 ∧ u 1 ≠ w 1) := fun w hw hne hadj ↦
    hne (Finset.mem_singleton.mp ((hiff w).mp (Finset.mem_inter.mpr ⟨hw,
      (mem_neighborFinset _ u w).mpr (uniformHammingDistGraph_two_two_adj_iff.mpr hadj)⟩)))
  have hu0 : u 0 ≠ r₀ := (mem_hammingRow.mp (Finset.mem_inter.mp hx₁A).2) ▸ hux₁.1
  have hu1_eq : u 1 = x₂ 1 := by_contra fun hne ↦ hun x₂ (Finset.inter_subset_left hx₂A) hx₁₂.symm
    ⟨(mem_hammingRow.mp (Finset.mem_inter.mp hx₂A).2) ▸ hu0, hne⟩
  have hu1_ne : u 1 ≠ c₀ := hu1_eq ▸ fun h ↦
    hx₂_notB (Finset.mem_inter.mpr ⟨Finset.inter_subset_left hx₂A, mem_hammingCol.mpr h⟩)
  have hy₁1 : y₁ 1 = c₀ := mem_hammingCol.mp (Finset.mem_inter.mp hy₁B).2
  have hy₂1 : y₂ 1 = c₀ := mem_hammingCol.mp (Finset.mem_inter.mp hy₂B).2
  have huy₁0 : u 0 = y₁ 0 := by_contra fun hne ↦
    hun y₁ (Finset.inter_subset_left hy₁B) (fun h ↦ hx₁_notB (h ▸ hy₁B)) ⟨hne, hy₁1 ▸ hu1_ne⟩
  have huy₂0 : u 0 = y₂ 0 := by_contra fun hne ↦
    hun y₂ (Finset.inter_subset_left hy₂B) (fun h ↦ hx₁_notB (h ▸ hy₂B)) ⟨hne, hy₂1 ▸ hu1_ne⟩
  exact hy₁₂ (ext_fin_two (huy₁0.symm.trans huy₂0) (hy₁1.trans hy₂1.symm))

/-- Every induced subgraph of `uniformHammingDistGraph 2 q 2` has VC-dimension at most `3`. -/
theorem vcDim_induce_uniformHammingDistGraph_two_two_le_three (q : ℕ)
    (U : Finset (Fin 2 → Fin q)) :
    ((uniformHammingDistGraph 2 q 2).induce (U : Set (Fin 2 → Fin q))).vcDim ≤ 3 :=
  (vcDim_induce_le_vcDim (uniformHammingDistGraph 2 q 2) U).trans
    (vcDim_uniformHammingDistGraph_two_two_le_three q)

/-- Counterexample in `H(2, 4, 2)` (`d = 2 ≥ 2`, `q = 4 ≥ 4`): the full vertex set
`Finset.univ : Finset (Fin 2 → Fin 4)` has cardinality `16 ≥ 2 * 4 ^ (2 - 1)` and exact induced
VC-dimension `3` (shattering `{![0, 1], ![1, 2], ![2, 1]}`). -/
theorem vcDim_induce_univ_uniformHammingDistGraph_two_four :
    #(Finset.univ : Finset (Fin 2 → Fin 4)) ≥ 2 * 4 ^ (2 - 1) ∧
      ((uniformHammingDistGraph 2 4 2).induce
        ((Finset.univ : Finset (Fin 2 → Fin 4)) : Set (Fin 2 → Fin 4))).vcDim = 3 := by
  refine ⟨by decide, le_antisymm
    (vcDim_induce_uniformHammingDistGraph_two_two_le_three 4 Finset.univ) ?_⟩
  refine three_le_vcDim_induce_of_witnesses (x := ![0, 1]) (y := ![1, 2]) (z := ![2, 1])
    (u₀ := ![1, 1]) (ux := ![2, 2]) (uy := ![0, 1]) (uz := ![0, 2])
    (uxy := ![2, 0]) (uxz := ![1, 2]) (uyz := ![0, 0]) (u₃ := ![3, 0])
    (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (by decide) (by decide) (by decide)
    (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
    (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (rw [uniformHammingDistGraph_two_two_adj_iff]; decide)

/-- Direct refutation of exact equality `vcDim = 2` on `H(2, 4, 2)` at `U = Finset.univ`. -/
theorem vcDim_induce_univ_uniformHammingDistGraph_two_four_ne_two :
    #(Finset.univ : Finset (Fin 2 → Fin 4)) ≥ 2 * 4 ^ (2 - 1) ∧
      ((uniformHammingDistGraph 2 4 2).induce
        ((Finset.univ : Finset (Fin 2 → Fin 4)) : Set (Fin 2 → Fin 4))).vcDim ≠ 2 := by
  obtain ⟨hcard, hvc⟩ := vcDim_induce_univ_uniformHammingDistGraph_two_four
  exact ⟨hcard, by omega⟩

/-- Direct negated-universal refutation of exact `vcDim = 2` above `2 * q ^ (d - 1)`: not for
all `2 ≤ d`, `4 ≤ q`, and `U` with `2 * q ^ (d - 1) ≤ #U` does `uniformHammingDistGraph d q 2`
induced on `U` have VC-dimension equal to `2` (witnessed on `Finset.univ` in $H(2, 4, 2)$). -/
theorem not_forall_vcDim_dist_two_eq_two :
    ¬ ∀ (d q : ℕ), 2 ≤ d → 4 ≤ q → ∀ U : Finset (Fin d → Fin q), 2 * q ^ (d - 1) ≤ #U →
      ((uniformHammingDistGraph d q 2).induce (U : Set (Fin d → Fin q))).vcDim = 2 := by
  intro h
  obtain ⟨hcard, hne⟩ := vcDim_induce_univ_uniformHammingDistGraph_two_four_ne_two
  exact hne (h 2 4 (by decide) (by decide) Finset.univ hcard)

/-- Sharp lower bound in `H(d, q, 2)` via 2-plane slice pigeonholing: for `2 ≤ d` and `3 ≤ q`,
every subset `U : Finset (Fin d → Fin q)` with `2 * q ^ (d - 1) ≤ #U` has induced VC-dimension at
least `2` in `uniformHammingDistGraph d q 2`. -/
theorem two_le_vcDim_induce_dist_two_of_two_mul_pow_le_card {d q : ℕ} (hd : 2 ≤ d) (hq : 3 ≤ q)
    (U : Finset (Fin d → Fin q)) (hU : 2 * q ^ (d - 1) ≤ #U) :
    2 ≤ ((uniformHammingDistGraph d q 2).induce (U : Set (Fin d → Fin q))).vcDim := by
  have hmul : (2 * q) * q ^ (d - 2) = 2 * q ^ (d - 1) := by
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
  obtain ⟨U₂, hcard, hvc⟩ :=
    exists_hammingPlaneSlice_card_ge (t := 2) (m := 2 * q) hd (by omega) (by omega) (hmul ▸ hU)
  exact (two_le_vcDim_induce_dist_two_of_two_mul_le_card hq U₂ hcard).trans hvc

/-- Specialization of `two_le_vcDim_induce_dist_two_of_two_mul_pow_le_card` to `4 ≤ q`. -/
theorem two_le_vcDim_induce_dist_two_of_four_le_of_two_mul_pow_le_card {d q : ℕ} (hd : 2 ≤ d)
    (hq : 4 ≤ q) (U : Finset (Fin d → Fin q)) (hU : 2 * q ^ (d - 1) ≤ #U) :
    2 ≤ ((uniformHammingDistGraph d q 2).induce (U : Set (Fin d → Fin q))).vcDim :=
  two_le_vcDim_induce_dist_two_of_two_mul_pow_le_card hd (by omega) U hU

end HigherDimensionsAndBenchmark

end Papers.arxiv_2505_14641
