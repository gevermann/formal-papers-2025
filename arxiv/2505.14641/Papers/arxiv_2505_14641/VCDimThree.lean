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
# Tight Thresholds for Induced VC-Dimension Three in Hamming Graphs

This module formalizes the VC-dimension `3` characterization, tightness construction, inductive
fist-configuration lower bound, and higher-dimensional slice corollary from *VC-dimension of subsets
of Hamming graphs* (`arXiv:2505.14641v1`) by Christopher Housholder, Layna Mangiapanello, and
Steven Senger:

1. **Collinear quadruple obstruction (`vcDim ≥ 3` in $H(2, q)$)**: any `U : Finset (Fin 2 → Fin q)`
   inducing VC-dimension at least `3` in `SimpleGraph.uniformHammingGraph 2 q` meets some row or
   column in at least `4` vertices (`exists_row_or_col_card_ge_four_of_three_le_vcDim`,
   `exists_row_or_col_card_ge_four_of_vcDim_eq_three`), forcing `4 ≤ q`
   (`four_le_of_three_le_vcDim_induce_two`).
2. **Tightness construction $U_2(q)$ of cardinality $3q$**: for `3 ≤ q`, `threeBandSet` meets every
   row and column in `3` points, has size `3 * q` (`card_threeBandSet`), and induces VC-dimension
   `2 < 3` (`vcDim_induce_threeBandSet_lt_three`, `vcDim_induce_threeBandSet_eq_two`,
   `exists_subset_two_card_three_mul_vcDim_lt_three`).
3. **Fist configurations and the `3 * q + 1` threshold on $H(2, q)$**: transpose symmetry
   `uniformHammingGraphTransposeIso`, `HasVerticalFistWithUnrelated` and
   `HasHorizontalFistWithUnrelated` forcing `vcDim = 3`, the `q = 4`, `12 ≤ #U` helper
   `vcDim_induce_two_four_eq_three_of_card_ge_twelve_of_line_four`, and the inductive proof of
   `vcDim_induce_two_eq_three_of_three_mul_lt_card` for `4 ≤ q`.
4. **Combined $H(2, q)$ threshold, higher-dimensional corollary, and benchmarks**:
   `vcDim_two_eq_three_and_tight`, `vcDim_induce_eq_three_of_three_mul_pow_lt_card` for `2 ≤ d`
   and `4 ≤ q`, and intended-domain checks on $H(2, 4)$ and $H(4, 4)$.

## Main declarations

* `Papers.arxiv_2505_14641.exists_row_or_col_card_ge_four_of_three_le_vcDim`,
  `Papers.arxiv_2505_14641.exists_row_or_col_card_ge_four_of_vcDim_eq_three`,
  `Papers.arxiv_2505_14641.four_le_of_three_le_vcDim_induce_two`.
* `Papers.arxiv_2505_14641.threeBandSet`,
  `Papers.arxiv_2505_14641.card_threeBandSet_inter_hammingRow`,
  `Papers.arxiv_2505_14641.card_threeBandSet_inter_hammingCol`,
  `Papers.arxiv_2505_14641.card_threeBandSet`,
  `Papers.arxiv_2505_14641.vcDim_induce_threeBandSet_lt_three`,
  `Papers.arxiv_2505_14641.vcDim_induce_threeBandSet_eq_two`,
  `Papers.arxiv_2505_14641.exists_subset_two_card_three_mul_vcDim_lt_three`.
* `Papers.arxiv_2505_14641.uniformHammingGraphTransposeIso`,
  `Papers.arxiv_2505_14641.HasVerticalFistWithUnrelated`,
  `Papers.arxiv_2505_14641.HasHorizontalFistWithUnrelated`,
  `Papers.arxiv_2505_14641.vcDim_induce_eq_three_of_hasVerticalFistWithUnrelated`,
  `Papers.arxiv_2505_14641.vcDim_induce_eq_three_of_hasHorizontalFistWithUnrelated`,
  `Papers.arxiv_2505_14641.vcDim_induce_two_four_eq_three_of_card_ge_twelve_of_line_four`,
  `Papers.arxiv_2505_14641.vcDim_induce_two_eq_three_of_three_mul_lt_card`.
* `Papers.arxiv_2505_14641.vcDim_two_eq_three_and_tight`,
  `Papers.arxiv_2505_14641.vcDim_induce_eq_three_of_three_mul_pow_lt_card`,
  `Papers.arxiv_2505_14641.hasVerticalFistWithUnrelated_example`,
  `Papers.arxiv_2505_14641.not_hasVerticalFistWithUnrelated_threeBandSet`,
  `Papers.arxiv_2505_14641.not_hasHorizontalFistWithUnrelated_threeBandSet`,
  `Papers.arxiv_2505_14641.vcDim_induce_insert_threeBandSet_four`,
  `Papers.arxiv_2505_14641.vcDim_induce_four_four_hyperplane_plus_one`.

## Source correspondence

Corresponds to `hammingVC.tex` (`arXiv:2505.14641v1`):
* Section 1: `vcDim_two_eq_three_and_tight`,
  `vcDim_induce_eq_three_of_three_mul_pow_lt_card`.
* Section 3.1:
  `exists_row_or_col_card_ge_four_of_three_le_vcDim`,
  `exists_row_or_col_card_ge_four_of_vcDim_eq_three`, `threeBandSet`, `card_threeBandSet`,
  `vcDim_induce_threeBandSet_lt_three`, `vcDim_induce_threeBandSet_eq_two`,
  `exists_subset_two_card_three_mul_vcDim_lt_three`.
* Section 3.2: `HasVerticalFistWithUnrelated`, `HasHorizontalFistWithUnrelated`,
  `vcDim_induce_eq_three_of_hasVerticalFistWithUnrelated`,
  `vcDim_induce_eq_three_of_hasHorizontalFistWithUnrelated`,
  `vcDim_induce_two_four_eq_three_of_card_ge_twelve_of_line_four`,
  `vcDim_induce_two_eq_three_of_three_mul_lt_card`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_14641

open SimpleGraph

/-! ### 1. 2D Coordinate Helpers & Collinear Quadruple Obstruction -/

section CollinearObstruction

private lemma vec2_eta {α : Type*} (x : Fin 2 → α) : ![x 0, x 1] = x := by
  ext i; fin_cases i <;> rfl

private lemma vec2_eq_iff {α : Type*} {a b c d : α} :
    (![a, b] : Fin 2 → α) = ![c, d] ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ by subst h0 h1; rfl⟩

private lemma uniformHammingGraph_two_adj_pair {q : ℕ} {a b c d : Fin q} :
    (uniformHammingGraph 2 q).Adj ![a, b] ![c, d] ↔ (a ≠ c ∧ b = d) ∨ (a = c ∧ b ≠ d) := by
  rw [uniformHammingGraph_adj]
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · exact Or.inl ⟨by simpa using hne, by simpa using heq 1 (by decide)⟩
    · exact Or.inr ⟨by simpa using heq 0 (by decide), by simpa using hne⟩
  · rcases h with ⟨hac, hbd⟩ | ⟨hac, hbd⟩
    · exact ⟨0, by simpa using hac, fun j hj ↦ by fin_cases j <;> simp_all⟩
    · exact ⟨1, by simpa using hbd, fun j hj ↦ by fin_cases j <;> simp_all⟩

private lemma exists_four_of_four_le_card {α : Type*} {S : Finset α} (h : 4 ≤ #S) :
    ∃ a b c d : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S := by
  classical
  obtain ⟨T, hTS, hT4⟩ := Finset.exists_subset_card_eq h
  obtain ⟨a, T₁, ha, rfl, hT1⟩ := Finset.card_eq_succ.mp hT4
  obtain ⟨b, T₂, hb, rfl, hT2⟩ := Finset.card_eq_succ.mp hT1
  obtain ⟨c, T₃, hc, rfl, hT3⟩ := Finset.card_eq_succ.mp hT2
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hT3
  exact ⟨a, b, c, d, fun e ↦ ha (by simp [e]), fun e ↦ ha (by simp [e]),
    fun e ↦ ha (by simp [e]), fun e ↦ hb (by simp [e]), fun e ↦ hb (by simp [e]),
    fun e ↦ hc (by simp [e]), hTS (by simp), hTS (by simp), hTS (by simp), hTS (by simp)⟩

private lemma card_four_le_line_of_shatters_collinear_pair {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    {x y z u₃ : Fin 2 → Fin q} {i : Fin 2}
    (hxU : x ∈ U) (hyU : y ∈ U) (hzU : z ∈ U) (hu₃U : u₃ ∈ U)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hshat : (induceNeighborFamily (uniformHammingGraph 2 q) U).Shatters {x, y, z})
    (hu₃x : (uniformHammingGraph 2 q).Adj u₃ x) (hu₃y : (uniformHammingGraph 2 q).Adj u₃ y)
    (hu₃z : (uniformHammingGraph 2 q).Adj u₃ z)
    (hxl : x ∈ hammingLine i u₃) (hyl : y ∈ hammingLine i u₃) :
    4 ≤ #(U ∩ hammingLine i u₃) := by
  have hWU : ({x, y, z} : Finset (Fin 2 → Fin q)) ⊆ U :=
    Finset.insert_subset hxU (Finset.insert_subset hyU (Finset.singleton_subset_iff.mpr hzU))
  have hsub : ({x, y} : Finset (Fin 2 → Fin q)) ⊆ {x, y, z} := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  obtain ⟨u₁₂, hu₁₂U, hfilt⟩ := (shatters_induceNeighborFamily_iff hWU).mp hshat {x, y} hsub
  have hmem_filt := Finset.ext_iff.mp hfilt
  have hu₁₂x : (uniformHammingGraph 2 q).Adj u₁₂ x :=
    (Finset.mem_filter.mp ((hmem_filt x).mpr (by simp))).2
  have hu₁₂y : (uniformHammingGraph 2 q).Adj u₁₂ y :=
    (Finset.mem_filter.mp ((hmem_filt y).mpr (by simp))).2
  have hnu₁₂z : ¬ (uniformHammingGraph 2 q).Adj u₁₂ z := fun hadj ↦ by
    have hz_in := (hmem_filt z).mp (Finset.mem_filter.mpr ⟨by simp, hadj⟩)
    simp [hxz.symm, hyz.symm] at hz_in
  have hu₁₂_line := mem_hammingLine_of_adj_pair hxl hyl hxy hu₁₂x hu₁₂y
  have hu₃_line : u₃ ∈ hammingLine i u₃ := mem_hammingLine.mpr fun _ _ ↦ rfl
  have hquad_sub : ({x, y, u₃, u₁₂} : Finset (Fin 2 → Fin q)) ⊆ U ∩ hammingLine i u₃ := by
    rintro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [Finset.mem_inter.mpr ⟨hxU, hxl⟩, Finset.mem_inter.mpr ⟨hyU, hyl⟩,
      Finset.mem_inter.mpr ⟨hu₃U, hu₃_line⟩, Finset.mem_inter.mpr ⟨hu₁₂U, hu₁₂_line⟩]
  have hquad_card : #({x, y, u₃, u₁₂} : Finset (Fin 2 → Fin q)) = 4 := by
    rw [Finset.card_insert_of_notMem
        (by simp [hxy, (uniformHammingGraph 2 q).ne_of_adj hu₃x.symm,
          (uniformHammingGraph 2 q).ne_of_adj hu₁₂x.symm]),
      Finset.card_insert_of_notMem
        (by simp [(uniformHammingGraph 2 q).ne_of_adj hu₃y.symm,
          (uniformHammingGraph 2 q).ne_of_adj hu₁₂y.symm]),
      Finset.card_pair (fun (hEq : u₃ = u₁₂) ↦ hnu₁₂z (hEq ▸ hu₃z))]
  exact hquad_card.symm.trans_le (Finset.card_le_card hquad_sub)

/-- If the induced subgraph of $H(2, q)$ on `U` has VC-dimension at least `3`, then `U` contains at
least `4` vertices in a single row or in a single column. -/
theorem exists_row_or_col_card_ge_four_of_three_le_vcDim {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    (hvc : 3 ≤ ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim) :
    (∃ r : Fin q, 4 ≤ #(U ∩ hammingRow r)) ∨ (∃ c : Fin q, 4 ≤ #(U ∩ hammingCol c)) := by
  rw [vcDim_induce_eq_induceNeighborFamily_vcDim] at hvc
  have hne : (induceNeighborFamily (uniformHammingGraph 2 q) U).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.vcDim_empty] at hvc; omega
  obtain ⟨S, hScard, hS⟩ := Finset.exists_shatters_card_eq_vcDim hne
  obtain ⟨W, hWS, hW3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #S)
  have hW : (induceNeighborFamily (uniformHammingGraph 2 q) U).Shatters W := hS.mono_right hWS
  have hWU : W ⊆ U := subset_of_shatters_induceNeighborFamily hW
  obtain ⟨w₀, w₁, w₂, hw01, hw02, hw12, rfl⟩ := Finset.card_eq_three.mp hW3
  obtain ⟨u₃, hu₃U, hfilt₃⟩ :=
    (shatters_induceNeighborFamily_iff hWU).mp hW {w₀, w₁, w₂} Finset.Subset.rfl
  have hadj₃ : ∀ w ∈ ({w₀, w₁, w₂} : Finset (Fin 2 → Fin q)),
      (uniformHammingGraph 2 q).Adj u₃ w := fun w hw ↦
    (Finset.mem_filter.mp (hfilt₃.symm ▸ hw)).2
  have hw0 := hadj₃ w₀ (by simp); have hw1 := hadj₃ w₁ (by simp); have hw2 := hadj₃ w₂ (by simp)
  have hline_of_adj : ∀ w, (uniformHammingGraph 2 q).Adj u₃ w →
      ∃ i : Fin 2, w ∈ hammingLine i u₃ := fun w hadj ↦ by
    obtain ⟨i, -, heq⟩ := uniformHammingGraph_adj.mp hadj
    exact ⟨i, mem_hammingLine.mpr fun j hj ↦ (heq j hj).symm⟩
  obtain ⟨i₀, hi₀⟩ := hline_of_adj w₀ hw0
  obtain ⟨i₁, hi₁⟩ := hline_of_adj w₁ hw1
  obtain ⟨i₂, hi₂⟩ := hline_of_adj w₂ hw2
  have hline : ∃ i : Fin 2, 4 ≤ #(U ∩ hammingLine i u₃) := by
    by_cases h01 : i₀ = i₁
    · exact ⟨i₀, card_four_le_line_of_shatters_collinear_pair
        (hWU (by simp)) (hWU (by simp)) (hWU (by simp)) hu₃U hw01 hw02 hw12 hW hw0 hw1 hw2
        hi₀ (h01 ▸ hi₁)⟩
    · by_cases h02 : i₀ = i₂
      · have hset : ({w₀, w₂, w₁} : Finset (Fin 2 → Fin q)) = {w₀, w₁, w₂} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact ⟨i₀, card_four_le_line_of_shatters_collinear_pair
          (hWU (by simp)) (hWU (by simp)) (hWU (by simp)) hu₃U hw02 hw01 hw12.symm
          (hset ▸ hW) hw0 hw2 hw1 hi₀ (h02 ▸ hi₂)⟩
      · have h12 : i₁ = i₂ := by fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all
        have hset : ({w₁, w₂, w₀} : Finset (Fin 2 → Fin q)) = {w₀, w₁, w₂} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        exact ⟨i₁, card_four_le_line_of_shatters_collinear_pair
          (hWU (by simp)) (hWU (by simp)) (hWU (by simp)) hu₃U hw12 hw01.symm hw02.symm
          (hset ▸ hW) hw1 hw2 hw0 hi₁ (h12 ▸ hi₂)⟩
  obtain ⟨i, hi⟩ := hline
  fin_cases i
  · change 4 ≤ #(U ∩ hammingLine 0 u₃) at hi
    rw [hammingLine_zero_eq_hammingCol] at hi
    exact Or.inr ⟨u₃ 1, hi⟩
  · change 4 ≤ #(U ∩ hammingLine 1 u₃) at hi
    rw [hammingLine_one_eq_hammingRow] at hi
    exact Or.inl ⟨u₃ 0, hi⟩

/-- If the induced subgraph of $H(2, q)$ on `U` has VC-dimension `3`, then `U` contains at least
`4` vertices in a single row or in a single column. -/
theorem exists_row_or_col_card_ge_four_of_vcDim_eq_three {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    (hvc : ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 3) :
    (∃ r : Fin q, 4 ≤ #(U ∩ hammingRow r)) ∨ (∃ c : Fin q, 4 ≤ #(U ∩ hammingCol c)) :=
  exists_row_or_col_card_ge_four_of_three_le_vcDim hvc.symm.le

/-- Any subset `U` of $H(2, q)$ inducing VC-dimension at least `3` forces `4 ≤ q`. -/
theorem four_le_of_three_le_vcDim_induce_two {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    (hvc : 3 ≤ ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim) : 4 ≤ q := by
  rcases exists_row_or_col_card_ge_four_of_three_le_vcDim hvc with ⟨r, hr⟩ | ⟨c, hc⟩
  · exact hr.trans ((Finset.card_le_card Finset.inter_subset_right).trans_eq (card_hammingRow r))
  · exact hc.trans ((Finset.card_le_card Finset.inter_subset_right).trans_eq (card_hammingCol c))

end CollinearObstruction

/-! ### 2. Tightness Construction `threeBandSet` ($U_2(q)$) of Size $3q$ -/

section ThreeBandSet

/-- The tightness construction $U_2(q) \subseteq \mathbb{Z}_q^2$ consisting of all pairs `(r, c)`
with `c ≡ r, r + 1, r + 2 (mod q)`. -/
def threeBandSet (q : ℕ) : Finset (Fin 2 → Fin q) :=
  (Finset.univ : Finset (Fin 2 → Fin q)).filter fun x ↦
    (x 1).val = (x 0).val ∨ (x 1).val = ((x 0).val + 1) % q ∨ (x 1).val = ((x 0).val + 2) % q

/-- Definitional expansion of `threeBandSet`. -/
theorem threeBandSet_def (q : ℕ) :
    threeBandSet q =
      (Finset.univ : Finset (Fin 2 → Fin q)).filter fun x ↦
        (x 1).val = (x 0).val ∨ (x 1).val = ((x 0).val + 1) % q ∨
          (x 1).val = ((x 0).val + 2) % q := rfl

@[simp, grind =]
theorem mem_threeBandSet {q : ℕ} {x : Fin 2 → Fin q} :
    x ∈ threeBandSet q ↔
      (x 1).val = (x 0).val ∨ (x 1).val = ((x 0).val + 1) % q ∨
        (x 1).val = ((x 0).val + 2) % q := by
  simp [threeBandSet_def]

private lemma mod_shifts_distinct {q a : ℕ} (hq : 3 ≤ q) (ha : a < q) :
    a ≠ (a + 1) % q ∧ a ≠ (a + 2) % q ∧ (a + 1) % q ≠ (a + 2) % q := by
  by_cases h2 : a + 2 < q
  · rw [Nat.mod_eq_of_lt (by omega : a + 1 < q), Nat.mod_eq_of_lt h2]; omega
  · by_cases h1 : a + 1 < q
    · have ha_eq : a + 2 = q := by omega
      rw [Nat.mod_eq_of_lt h1, ha_eq, Nat.mod_self]; omega
    · have ha1 : a + 1 = q := by omega
      have ha2 : a + 2 = 1 + q := by omega
      rw [ha1, Nat.mod_self, ha2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- For `3 ≤ q`, every row `r : Fin q` intersects `threeBandSet q` in `3` vertices. -/
theorem card_threeBandSet_inter_hammingRow {q : ℕ} (hq : 3 ≤ q) (r : Fin q) :
    #(threeBandSet q ∩ hammingRow r) = 3 := by
  let c₁ : Fin q := ⟨(r.val + 1) % q, Nat.mod_lt _ (by omega)⟩
  let c₂ : Fin q := ⟨(r.val + 2) % q, Nat.mod_lt _ (by omega)⟩
  obtain ⟨hd01, hd02, hd12⟩ := mod_shifts_distinct hq r.isLt
  have hc01 : (![r, r] : Fin 2 → Fin q) ≠ ![r, c₁] :=
    fun h ↦ hd01 (congrArg Fin.val (vec2_eq_iff.mp h).2)
  have hc02 : (![r, r] : Fin 2 → Fin q) ≠ ![r, c₂] :=
    fun h ↦ hd02 (congrArg Fin.val (vec2_eq_iff.mp h).2)
  have hc12 : (![r, c₁] : Fin 2 → Fin q) ≠ ![r, c₂] :=
    fun h ↦ hd12 (congrArg Fin.val (vec2_eq_iff.mp h).2)
  have hEq : threeBandSet q ∩ hammingRow r = {![r, r], ![r, c₁], ![r, c₂]} := by
    ext x; simp only [Finset.mem_inter, mem_threeBandSet, mem_hammingRow, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hband, hx0⟩ ↦ ?_, fun hx ↦ by rcases hx with rfl | rfl | rfl <;> simp [c₁, c₂]⟩
    rw [← vec2_eta x, hx0]
    rcases hband with h0 | h1 | h2
    · exact Or.inl (vec2_eq_iff.mpr ⟨rfl, Fin.ext (h0.trans (congrArg Fin.val hx0))⟩)
    · exact Or.inr (Or.inl (vec2_eq_iff.mpr ⟨rfl, Fin.ext (by simpa [hx0] using h1)⟩))
    · exact Or.inr (Or.inr (vec2_eq_iff.mpr ⟨rfl, Fin.ext (by simpa [hx0] using h2)⟩))
  rw [hEq, Finset.card_insert_of_notMem (by simp [hc01, hc02]), Finset.card_pair hc12]

/-- For `3 ≤ q`, every column `c : Fin q` intersects `threeBandSet q` in `3` vertices. -/
theorem card_threeBandSet_inter_hammingCol {q : ℕ} (hq : 3 ≤ q) (c : Fin q) :
    #(threeBandSet q ∩ hammingCol c) = 3 := by
  let r₁ : Fin q := ⟨(c.val + (q - 1)) % q, Nat.mod_lt _ (by omega)⟩
  let r₂ : Fin q := ⟨(c.val + (q - 2)) % q, Nat.mod_lt _ (by omega)⟩
  have hr1 : (r₁.val + 1) % q = c.val := by
    change ((c.val + (q - 1)) % q + 1) % q = c.val
    rw [Nat.mod_add_mod, show c.val + (q - 1) + 1 = c.val + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt c.isLt]
  have hr2 : (r₂.val + 2) % q = c.val := by
    change ((c.val + (q - 2)) % q + 2) % q = c.val
    rw [Nat.mod_add_mod, show c.val + (q - 2) + 2 = c.val + q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt c.isLt]
  have hr01 : (![c, c] : Fin 2 → Fin q) ≠ ![r₁, c] := fun h ↦
    (mod_shifts_distinct hq r₁.isLt).1 ((congrArg Fin.val (vec2_eq_iff.mp h).1).symm.trans hr1.symm)
  have hr02 : (![c, c] : Fin 2 → Fin q) ≠ ![r₂, c] := fun h ↦
    (mod_shifts_distinct hq r₂.isLt).2.1
      ((congrArg Fin.val (vec2_eq_iff.mp h).1).symm.trans hr2.symm)
  have hr12 : (![r₁, c] : Fin 2 → Fin q) ≠ ![r₂, c] := fun h ↦
    (mod_shifts_distinct hq r₂.isLt).2.2 (((vec2_eq_iff.mp h).1 ▸ hr1).trans hr2.symm)
  have hEq : threeBandSet q ∩ hammingCol c = {![c, c], ![r₁, c], ![r₂, c]} := by
    ext x; simp only [Finset.mem_inter, mem_threeBandSet, mem_hammingCol, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hband, hx1⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [← vec2_eta x, hx1]
      rcases hband with h0 | h1 | h2
      · exact Or.inl (vec2_eq_iff.mpr ⟨Fin.ext (by simpa [hx1] using h0.symm), rfl⟩)
      · refine Or.inr (Or.inl (vec2_eq_iff.mpr ⟨Fin.ext ?_, rfl⟩))
        change (x 0).val = (c.val + (q - 1)) % q
        rw [hx1] at h1; rw [h1, Nat.mod_add_mod,
          show (x 0).val + 1 + (q - 1) = (x 0).val + q by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (x 0).isLt]
      · refine Or.inr (Or.inr (vec2_eq_iff.mpr ⟨Fin.ext ?_, rfl⟩))
        change (x 0).val = (c.val + (q - 2)) % q
        rw [hx1] at h2; rw [h2, Nat.mod_add_mod,
          show (x 0).val + 2 + (q - 2) = (x 0).val + q by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (x 0).isLt]
    · rcases hx with rfl | rfl | rfl
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr (Or.inl hr1.symm), rfl⟩
      · exact ⟨Or.inr (Or.inr hr2.symm), rfl⟩
  rw [hEq, Finset.card_insert_of_notMem (by simp [hr01, hr02]), Finset.card_pair hr12]

/-- For `3 ≤ q`, the tightness set `threeBandSet q` has exact cardinality `3 * q`. -/
theorem card_threeBandSet {q : ℕ} (hq : 3 ≤ q) : #(threeBandSet q) = 3 * q := by
  rw [← sum_card_inter_hammingRow]
  simp [card_threeBandSet_inter_hammingRow hq, mul_comm]

/-- For `3 ≤ q`, the induced subgraph of $H(2, q)$ on `threeBandSet q` has VC-dimension strictly
less than `3`. -/
theorem vcDim_induce_threeBandSet_lt_three {q : ℕ} (hq : 3 ≤ q) :
    ((uniformHammingGraph 2 q).induce (threeBandSet q : Set (Fin 2 → Fin q))).vcDim < 3 := by
  by_contra hge; push Not at hge
  rcases exists_row_or_col_card_ge_four_of_three_le_vcDim hge with ⟨r, hr⟩ | ⟨c, hc⟩
  · rw [card_threeBandSet_inter_hammingRow hq r] at hr; omega
  · rw [card_threeBandSet_inter_hammingCol hq c] at hc; omega

/-- For `3 ≤ q`, the induced subgraph of $H(2, q)$ on `threeBandSet q` has exact VC-dimension
`2`. -/
theorem vcDim_induce_threeBandSet_eq_two {q : ℕ} (hq : 3 ≤ q) :
    ((uniformHammingGraph 2 q).induce (threeBandSet q : Set (Fin 2 → Fin q))).vcDim = 2 := by
  have hlt := vcDim_induce_threeBandSet_lt_three hq
  let z₀ : Fin q := ⟨0, by omega⟩; let z₁ : Fin q := ⟨1, by omega⟩; let z₂ : Fin q := ⟨2, by omega⟩
  have hz01 : z₀ ≠ z₁ := fun h ↦ by simpa [z₀, z₁] using congrArg Fin.val h
  have hz02 : z₀ ≠ z₂ := fun h ↦ by simpa [z₀, z₂] using congrArg Fin.val h
  have hz12 : z₁ ≠ z₂ := fun h ↦ by simpa [z₁, z₂] using congrArg Fin.val h
  have hm1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
  have hx : (![z₀, z₀] : Fin 2 → Fin q) ∈ threeBandSet q := by simp [z₀]
  have hy : (![z₀, z₁] : Fin 2 → Fin q) ∈ threeBandSet q := by simp [z₀, z₁, hm1]
  have hge := two_le_vcDim_induce_of_witnesses (G := uniformHammingGraph 2 q)
    hx hy (fun h ↦ hz01 (vec2_eq_iff.mp h).2)
    (by simp [z₁, z₂, hm2] : (![z₁, z₂] : Fin 2 → Fin q) ∈ threeBandSet q) hy hx
    (by simp [z₀, z₂, hm2] : (![z₀, z₂] : Fin 2 → Fin q) ∈ threeBandSet q)
    (by simp [hz01.symm, hz02.symm]) (by simp [hz01.symm, hz12.symm])
    (by simp [hz01.symm]) (by simp) (by simp) (by simp [hz01])
    (by simp [hz02.symm]) (by simp [hz12.symm])
  omega

/-- For every `3 ≤ q`, there exists a subset `U` of the vertices of $H(2, q)$ of size `3 * q` whose
induced subgraph has VC-dimension strictly less than `3`. -/
theorem exists_subset_two_card_three_mul_vcDim_lt_three {q : ℕ} (hq : 3 ≤ q) :
    ∃ U : Finset (Fin 2 → Fin q), #U = 3 * q ∧
      ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim < 3 :=
  ⟨threeBandSet q, card_threeBandSet hq, vcDim_induce_threeBandSet_lt_three hq⟩

end ThreeBandSet

/-! ### 3. Transpose Symmetry, Fist Configurations & the `3 * q + 1` Lower Bound -/

section FistAndLowerBound

/-- Coordinate-transpose graph automorphism of $H(2, q)$, swapping coordinates `0` and `1`
(`![a, b] ↦ ![b, a]`) and interchanging rows with columns. -/
def uniformHammingGraphTransposeIso (q : ℕ) :
    uniformHammingGraph 2 q ≃g uniformHammingGraph 2 q where
  toEquiv := ⟨fun x ↦ ![x 1, x 0], fun x ↦ ![x 1, x 0],
    fun x ↦ by simp [vec2_eta], fun x ↦ by simp [vec2_eta]⟩
  map_rel_iff' {x y} := by
    conv_rhs => rw [← vec2_eta x, ← vec2_eta y]
    simp only [Equiv.coe_fn_mk, uniformHammingGraph_two_adj_pair]; tauto

/-- Definitional expansion of `uniformHammingGraphTransposeIso` on vertices. -/
theorem uniformHammingGraphTransposeIso_def (q : ℕ) (x : Fin 2 → Fin q) :
    uniformHammingGraphTransposeIso q x = ![x 1, x 0] := rfl

@[simp, grind =]
theorem uniformHammingGraphTransposeIso_apply (q : ℕ) (x : Fin 2 → Fin q) :
    uniformHammingGraphTransposeIso q x = ![x 1, x 0] := rfl

@[simp]
theorem uniformHammingGraphTransposeIso_symm (q : ℕ) :
    (uniformHammingGraphTransposeIso q).symm = uniformHammingGraphTransposeIso q := rfl

@[simp]
theorem map_transpose_hammingRow {q : ℕ} (r : Fin q) :
    (hammingRow r).map (uniformHammingGraphTransposeIso q).toEquiv.toEmbedding = hammingCol r := by
  ext y; simp only [Finset.mem_map, mem_hammingRow, RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply,
    uniformHammingGraphTransposeIso_apply, mem_hammingCol]
  exact ⟨by rintro ⟨x, rfl, rfl⟩; rfl, fun hy ↦ ⟨![y 1, y 0], hy, vec2_eta y⟩⟩

@[simp]
theorem map_transpose_hammingCol {q : ℕ} (c : Fin q) :
    (hammingCol c).map (uniformHammingGraphTransposeIso q).toEquiv.toEmbedding = hammingRow c := by
  ext y; simp only [Finset.mem_map, mem_hammingCol, RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply,
    uniformHammingGraphTransposeIso_apply, mem_hammingRow]
  exact ⟨by rintro ⟨x, rfl, rfl⟩; rfl, fun hy ↦ ⟨![y 1, y 0], hy, vec2_eta y⟩⟩

/-- A subset `U : Finset (Fin 2 → Fin q)` contains a *vertical fist with an unrelated vertex* if
some column `c` contains four pairwise distinct vertices `![rx, c], ![ry, c], ![rz, c], ![r₃, c]`
of `U`, the first three rows contain further vertices `![rx, cx], ![ry, cy], ![rz, cz] ∈ U` outside
column `c`, and `U` contains a vertex `u₀` outside column `c` and rows `rx, ry, rz`. -/
def HasVerticalFistWithUnrelated {q : ℕ} (U : Finset (Fin 2 → Fin q)) : Prop :=
  ∃ (c rx ry rz r₃ cx cy cz : Fin q) (u₀ : Fin 2 → Fin q),
    rx ≠ ry ∧ rx ≠ rz ∧ ry ≠ rz ∧ rx ≠ r₃ ∧ ry ≠ r₃ ∧ rz ≠ r₃ ∧ cx ≠ c ∧ cy ≠ c ∧ cz ≠ c ∧
    ![rx, c] ∈ U ∧ ![ry, c] ∈ U ∧ ![rz, c] ∈ U ∧ ![r₃, c] ∈ U ∧
    ![rx, cx] ∈ U ∧ ![ry, cy] ∈ U ∧ ![rz, cz] ∈ U ∧ u₀ ∈ U ∧
    u₀ 1 ≠ c ∧ u₀ 0 ≠ rx ∧ u₀ 0 ≠ ry ∧ u₀ 0 ≠ rz

/-- Definitional expansion of `HasVerticalFistWithUnrelated`. -/
theorem hasVerticalFistWithUnrelated_def {q : ℕ} (U : Finset (Fin 2 → Fin q)) :
    HasVerticalFistWithUnrelated U =
      ∃ (c rx ry rz r₃ cx cy cz : Fin q) (u₀ : Fin 2 → Fin q),
        rx ≠ ry ∧ rx ≠ rz ∧ ry ≠ rz ∧ rx ≠ r₃ ∧ ry ≠ r₃ ∧ rz ≠ r₃ ∧ cx ≠ c ∧ cy ≠ c ∧ cz ≠ c ∧
        ![rx, c] ∈ U ∧ ![ry, c] ∈ U ∧ ![rz, c] ∈ U ∧ ![r₃, c] ∈ U ∧
        ![rx, cx] ∈ U ∧ ![ry, cy] ∈ U ∧ ![rz, cz] ∈ U ∧ u₀ ∈ U ∧
        u₀ 1 ≠ c ∧ u₀ 0 ≠ rx ∧ u₀ 0 ≠ ry ∧ u₀ 0 ≠ rz := rfl

@[simp, grind =]
theorem hasVerticalFistWithUnrelated_iff {q : ℕ} {U : Finset (Fin 2 → Fin q)} :
    HasVerticalFistWithUnrelated U ↔
      ∃ (c rx ry rz r₃ cx cy cz : Fin q) (u₀ : Fin 2 → Fin q),
        rx ≠ ry ∧ rx ≠ rz ∧ ry ≠ rz ∧ rx ≠ r₃ ∧ ry ≠ r₃ ∧ rz ≠ r₃ ∧ cx ≠ c ∧ cy ≠ c ∧ cz ≠ c ∧
        ![rx, c] ∈ U ∧ ![ry, c] ∈ U ∧ ![rz, c] ∈ U ∧ ![r₃, c] ∈ U ∧
        ![rx, cx] ∈ U ∧ ![ry, cy] ∈ U ∧ ![rz, cz] ∈ U ∧ u₀ ∈ U ∧
        u₀ 1 ≠ c ∧ u₀ 0 ≠ rx ∧ u₀ 0 ≠ ry ∧ u₀ 0 ≠ rz := Iff.rfl

/-- A subset `U : Finset (Fin 2 → Fin q)` contains a *horizontal fist with an unrelated vertex* if
some row `r` contains four pairwise distinct vertices `![r, cx], ![r, cy], ![r, cz], ![r, c₃]` of
`U`, the first three columns contain further vertices `![rx, cx], ![ry, cy], ![rz, cz] ∈ U` outside
row `r`, and `U` contains a vertex `u₀` outside row `r` and columns `cx, cy, cz`. -/
def HasHorizontalFistWithUnrelated {q : ℕ} (U : Finset (Fin 2 → Fin q)) : Prop :=
  ∃ (r cx cy cz c₃ rx ry rz : Fin q) (u₀ : Fin 2 → Fin q),
    cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz ∧ cx ≠ c₃ ∧ cy ≠ c₃ ∧ cz ≠ c₃ ∧ rx ≠ r ∧ ry ≠ r ∧ rz ≠ r ∧
    ![r, cx] ∈ U ∧ ![r, cy] ∈ U ∧ ![r, cz] ∈ U ∧ ![r, c₃] ∈ U ∧
    ![rx, cx] ∈ U ∧ ![ry, cy] ∈ U ∧ ![rz, cz] ∈ U ∧ u₀ ∈ U ∧
    u₀ 0 ≠ r ∧ u₀ 1 ≠ cx ∧ u₀ 1 ≠ cy ∧ u₀ 1 ≠ cz

/-- Definitional expansion of `HasHorizontalFistWithUnrelated`. -/
theorem hasHorizontalFistWithUnrelated_def {q : ℕ} (U : Finset (Fin 2 → Fin q)) :
    HasHorizontalFistWithUnrelated U =
      ∃ (r cx cy cz c₃ rx ry rz : Fin q) (u₀ : Fin 2 → Fin q),
        cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz ∧ cx ≠ c₃ ∧ cy ≠ c₃ ∧ cz ≠ c₃ ∧ rx ≠ r ∧ ry ≠ r ∧ rz ≠ r ∧
        ![r, cx] ∈ U ∧ ![r, cy] ∈ U ∧ ![r, cz] ∈ U ∧ ![r, c₃] ∈ U ∧
        ![rx, cx] ∈ U ∧ ![ry, cy] ∈ U ∧ ![rz, cz] ∈ U ∧ u₀ ∈ U ∧
        u₀ 0 ≠ r ∧ u₀ 1 ≠ cx ∧ u₀ 1 ≠ cy ∧ u₀ 1 ≠ cz := rfl

@[simp, grind =]
theorem hasHorizontalFistWithUnrelated_iff {q : ℕ} {U : Finset (Fin 2 → Fin q)} :
    HasHorizontalFistWithUnrelated U ↔
      ∃ (r cx cy cz c₃ rx ry rz : Fin q) (u₀ : Fin 2 → Fin q),
        cx ≠ cy ∧ cx ≠ cz ∧ cy ≠ cz ∧ cx ≠ c₃ ∧ cy ≠ c₃ ∧ cz ≠ c₃ ∧ rx ≠ r ∧ ry ≠ r ∧ rz ≠ r ∧
        ![r, cx] ∈ U ∧ ![r, cy] ∈ U ∧ ![r, cz] ∈ U ∧ ![r, c₃] ∈ U ∧
        ![rx, cx] ∈ U ∧ ![ry, cy] ∈ U ∧ ![rz, cz] ∈ U ∧ u₀ ∈ U ∧
        u₀ 0 ≠ r ∧ u₀ 1 ≠ cx ∧ u₀ 1 ≠ cy ∧ u₀ 1 ≠ cz := Iff.rfl

/-- Coordinate transposition converts horizontal fists in `U` into vertical fists in the transposed
point set, and vice versa. -/
theorem hasHorizontalFistWithUnrelated_iff_map_transpose {q : ℕ} (U : Finset (Fin 2 → Fin q)) :
    HasHorizontalFistWithUnrelated U ↔
      HasVerticalFistWithUnrelated
        (U.map (uniformHammingGraphTransposeIso q).toEquiv.toEmbedding) := by
  let φ := (uniformHammingGraphTransposeIso q).toEquiv.toEmbedding
  have hmem : ∀ a b : Fin q, ![b, a] ∈ U.map φ ↔ ![a, b] ∈ U := fun a b ↦ by
    simp only [φ, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv,
      uniformHammingGraphTransposeIso_apply]
    refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun h ↦ ⟨![a, b], h, rfl⟩⟩
    obtain ⟨h1, h0⟩ := vec2_eq_iff.mp hEq; rwa [← h0, ← h1, vec2_eta]
  rw [hasHorizontalFistWithUnrelated_iff, hasVerticalFistWithUnrelated_iff]
  exact ⟨fun ⟨r, cx, cy, cz, c₃, rx, ry, rz, u₀, hxy, hxz, hyz, hx3, hy3, hz3, hrx, hry, hrz,
      hm1, hm2, hm3, hm4, hmx, hmy, hmz, hu₀U, hu0, hux, huy, huz⟩ ↦
    ⟨r, cx, cy, cz, c₃, rx, ry, rz, ![u₀ 1, u₀ 0], hxy, hxz, hyz, hx3, hy3, hz3, hrx, hry, hrz,
      (hmem r cx).mpr hm1, (hmem r cy).mpr hm2, (hmem r cz).mpr hm3, (hmem r c₃).mpr hm4,
      (hmem rx cx).mpr hmx, (hmem ry cy).mpr hmy, (hmem rz cz).mpr hmz,
      (hmem (u₀ 0) (u₀ 1)).mpr (by rwa [vec2_eta]), hu0, hux, huy, huz⟩,
    fun ⟨r, cx, cy, cz, c₃, rx, ry, rz, v₀, hxy, hxz, hyz, hx3, hy3, hz3, hrx, hry, hrz,
      hm1, hm2, hm3, hm4, hmx, hmy, hmz, hv₀, hv1, hvx, hvy, hvz⟩ ↦
    ⟨r, cx, cy, cz, c₃, rx, ry, rz, ![v₀ 1, v₀ 0], hxy, hxz, hyz, hx3, hy3, hz3, hrx, hry, hrz,
      (hmem r cx).mp hm1, (hmem r cy).mp hm2, (hmem r cz).mp hm3, (hmem r c₃).mp hm4,
      (hmem rx cx).mp hmx, (hmem ry cy).mp hmy, (hmem rz cz).mp hmz,
      (hmem (v₀ 1) (v₀ 0)).mp (by rwa [vec2_eta]), hv1, hvx, hvy, hvz⟩⟩

/-- Any subset `U` of $H(2, q)$ containing a vertical fist and an unrelated vertex induces a
subgraph of VC-dimension `3`. -/
theorem vcDim_induce_eq_three_of_hasVerticalFistWithUnrelated {q : ℕ} {U : Finset (Fin 2 → Fin q)}
    (h : HasVerticalFistWithUnrelated U) :
    ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 3 := by
  obtain ⟨c, rx, ry, rz, r₃, cx, cy, cz, u₀, hxy, hxz, hyz, hx3, hy3, hz3, hcx, hcy, hcz,
    hmx, hmy, hmz, hm3, hmux, hmuy, hmuz, hu₀U, hu₀c, hu₀x, hu₀y, hu₀z⟩ := h
  apply le_antisymm (vcDim_induce_uniformHammingGraph_le_three 2 q U)
  have hu₀_eq : u₀ = ![u₀ 0, u₀ 1] := (vec2_eta u₀).symm
  exact three_le_vcDim_induce_of_witnesses hmx hmy hmz
    (fun e ↦ hxy (vec2_eq_iff.mp e).1) (fun e ↦ hxz (vec2_eq_iff.mp e).1)
    (fun e ↦ hyz (vec2_eq_iff.mp e).1) hu₀U hmux hmuy hmuz hmz hmy hmx hm3
    (by rw [hu₀_eq]; simp [hu₀x, hu₀c]) (by rw [hu₀_eq]; simp [hu₀y, hu₀c])
    (by rw [hu₀_eq]; simp [hu₀z, hu₀c])
    (by simp [hcx]) (by simp [hxy, hcx]) (by simp [hxz, hcx])
    (by simp [hxy.symm, hcy]) (by simp [hcy]) (by simp [hyz, hcy])
    (by simp [hxz.symm, hcz]) (by simp [hyz.symm, hcz]) (by simp [hcz])
    (by simp [hxz.symm]) (by simp [hyz.symm]) (by simp)
    (by simp [hxy.symm]) (by simp) (by simp [hyz])
    (by simp) (by simp [hxy]) (by simp [hxz])
    (by simp [hx3.symm]) (by simp [hy3.symm]) (by simp [hz3.symm])

/-- Any subset `U` of $H(2, q)$ containing a horizontal fist and an unrelated vertex induces a
subgraph of VC-dimension `3`. -/
theorem vcDim_induce_eq_three_of_hasHorizontalFistWithUnrelated {q : ℕ}
    {U : Finset (Fin 2 → Fin q)} (h : HasHorizontalFistWithUnrelated U) :
    ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 3 := by
  rw [vcDim_induce_map_of_embedding (uniformHammingGraphTransposeIso q).toEmbedding U]
  exact vcDim_induce_eq_three_of_hasVerticalFistWithUnrelated
    ((hasHorizontalFistWithUnrelated_iff_map_transpose U).mp h)

private lemma hasVerticalFistWithUnrelated_of_four_rows_card_ge_two {q : ℕ}
    {U : Finset (Fin 2 → Fin q)} {c r₀ r₁ r₂ r₃ : Fin q}
    (hr01 : r₀ ≠ r₁) (hr02 : r₀ ≠ r₂) (hr03 : r₀ ≠ r₃)
    (hr12 : r₁ ≠ r₂) (hr13 : r₁ ≠ r₃) (hr23 : r₂ ≠ r₃)
    (hm0 : ![r₀, c] ∈ U) (hm1 : ![r₁, c] ∈ U) (hm2 : ![r₂, c] ∈ U) (hm3 : ![r₃, c] ∈ U)
    (hcard0 : 2 ≤ #(U ∩ hammingRow r₀)) (hcard1 : 2 ≤ #(U ∩ hammingRow r₁))
    (hcard2 : 2 ≤ #(U ∩ hammingRow r₂)) (hcard3 : 2 ≤ #(U ∩ hammingRow r₃)) :
    HasVerticalFistWithUnrelated U := by
  have hex : ∀ r : Fin q, 2 ≤ #(U ∩ hammingRow r) →
      ∃ col : Fin q, col ≠ c ∧ ![r, col] ∈ U := fun r hr ↦ by
    obtain ⟨p, hp, hpne⟩ := Finset.exists_mem_ne hr ![r, c]
    have hpU : p ∈ U := (Finset.mem_inter.mp hp).1
    have hp0 : p 0 = r := mem_hammingRow.mp (Finset.mem_inter.mp hp).2
    have hp_eq : ![r, p 1] = p := by rw [← hp0, vec2_eta]
    exact ⟨p 1, fun hc ↦ hpne (by rw [← hp_eq, hc]), hp_eq ▸ hpU⟩
  obtain ⟨c₀, hc₀, hp₀⟩ := hex r₀ hcard0; obtain ⟨c₁, hc₁, hp₁⟩ := hex r₁ hcard1
  obtain ⟨c₂, hc₂, hp₂⟩ := hex r₂ hcard2; obtain ⟨c₃, hc₃, hp₃⟩ := hex r₃ hcard3
  exact ⟨c, r₁, r₂, r₃, r₀, c₁, c₂, c₃, ![r₀, c₀], hr12, hr13, hr23, hr01.symm, hr02.symm,
    hr03.symm, hc₁, hc₂, hc₃, hm1, hm2, hm3, hm0, hp₁, hp₂, hp₃, hp₀, hc₀, hr01, hr02, hr03⟩

private lemma hasHorizontalFistWithUnrelated_of_four_cols_card_ge_two {q : ℕ}
    {U : Finset (Fin 2 → Fin q)} {r c₀ c₁ c₂ c₃ : Fin q}
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc03 : c₀ ≠ c₃)
    (hc12 : c₁ ≠ c₂) (hc13 : c₁ ≠ c₃) (hc23 : c₂ ≠ c₃)
    (hm0 : ![r, c₀] ∈ U) (hm1 : ![r, c₁] ∈ U) (hm2 : ![r, c₂] ∈ U) (hm3 : ![r, c₃] ∈ U)
    (hcard0 : 2 ≤ #(U ∩ hammingCol c₀)) (hcard1 : 2 ≤ #(U ∩ hammingCol c₁))
    (hcard2 : 2 ≤ #(U ∩ hammingCol c₂)) (hcard3 : 2 ≤ #(U ∩ hammingCol c₃)) :
    HasHorizontalFistWithUnrelated U := by
  rw [hasHorizontalFistWithUnrelated_iff_map_transpose]
  let φ := (uniformHammingGraphTransposeIso q).toEquiv.toEmbedding
  have hmem : ∀ col : Fin q, ![r, col] ∈ U → ![col, r] ∈ U.map φ := fun col h ↦
    Finset.mem_map.mpr ⟨![r, col], h, rfl⟩
  have hrow : ∀ col : Fin q, #(U.map φ ∩ hammingRow col) = #(U ∩ hammingCol col) := fun col ↦ by
    rw [← map_transpose_hammingCol col, ← Finset.map_inter, Finset.card_map]
  exact hasVerticalFistWithUnrelated_of_four_rows_card_ge_two hc01 hc02 hc03 hc12 hc13 hc23
    (hmem c₀ hm0) (hmem c₁ hm1) (hmem c₂ hm2) (hmem c₃ hm3)
    (by rwa [hrow]) (by rwa [hrow]) (by rwa [hrow]) (by rwa [hrow])

private lemma vcDim_two_four_eq_three_of_card_ge_twelve_of_col_four {U : Finset (Fin 2 → Fin 4)}
    (hU : 12 ≤ #U) {c : Fin 4} (hc : 4 ≤ #(U ∩ hammingCol c)) :
    ((uniformHammingGraph 2 4).induce (U : Set (Fin 2 → Fin 4))).vcDim = 3 := by
  have hcol_eq : U ∩ hammingCol c = hammingCol c :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by simpa using hc)
  have hcol_mem : ∀ r : Fin 4, ![r, c] ∈ U :=
    fun r ↦ (hcol_eq ▸ Finset.inter_subset_left) (mem_hammingCol.mpr rfl)
  let U' := U \ hammingCol c
  have hsdiff_card : 8 ≤ #U' := by
    have hadd := Finset.card_sdiff_add_card_inter U (hammingCol c)
    change #U' + #(U ∩ hammingCol c) = #U at hadd; rw [hcol_eq, card_hammingCol] at hadd; omega
  by_cases hall : ∀ r : Fin 4, (U' ∩ hammingRow r).Nonempty
  · have hrow2 : ∀ r : Fin 4, 2 ≤ #(U ∩ hammingRow r) := fun r ↦ by
      obtain ⟨p, hp⟩ := hall r
      obtain ⟨hpU', hp_row⟩ := Finset.mem_inter.mp hp
      obtain ⟨hpU, hp_not_col⟩ := Finset.mem_sdiff.mp hpU'
      have hp_ne : ![r, c] ≠ p := fun h ↦ hp_not_col (by simp [← h])
      exact (Finset.card_pair hp_ne).symm.trans_le (Finset.card_le_card
        (Finset.insert_subset (Finset.mem_inter.mpr ⟨hcol_mem r, mem_hammingRow.mpr rfl⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hpU, hp_row⟩))))
    exact vcDim_induce_eq_three_of_hasVerticalFistWithUnrelated
      (hasVerticalFistWithUnrelated_of_four_rows_card_ge_two (r₀ := 0) (r₁ := 1) (r₂ := 2) (r₃ := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (hcol_mem 0) (hcol_mem 1) (hcol_mem 2) (hcol_mem 3)
        (hrow2 0) (hrow2 1) (hrow2 2) (hrow2 3))
  · push Not at hall; obtain ⟨r₀, hr₀_empty⟩ := hall
    let Box : Finset (Fin 2 → Fin 4) := Finset.univ.filter fun x ↦ x 0 ≠ r₀ ∧ x 1 ≠ c
    have hBox_card : #Box = 9 :=
      (show ∀ a b : Fin 4, #(Finset.univ.filter fun x : Fin 2 → Fin 4 ↦ x 0 ≠ a ∧ x 1 ≠ b) = 9
        by decide) r₀ c
    have hU'_sub : U' ⊆ Box := fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, fun h0 ↦ Finset.notMem_empty x
        (hr₀_empty ▸ Finset.mem_inter.mpr ⟨hx, mem_hammingRow.mpr h0⟩),
        by simpa using (Finset.mem_sdiff.mp hx).2⟩
    have hmiss_le : #(Box \ U') ≤ 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hU'_sub; omega
    have hr_shifts : r₀ + 1 ≠ r₀ ∧ r₀ + 2 ≠ r₀ ∧ r₀ + 1 ≠ r₀ + 2 :=
      (show ∀ a : Fin 4, a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 1 ≠ a + 2 by decide) r₀
    have hex_full : ∃ r : Fin 4, ∀ col : Fin 4, ![r, col] ∈ U := by
      by_contra hno; push Not at hno
      obtain ⟨c₁, hc₁⟩ := hno (r₀ + 1); obtain ⟨c₂, hc₂⟩ := hno (r₀ + 2)
      have hc1_ne : c₁ ≠ c := fun h ↦ hc₁ (h ▸ hcol_mem (r₀ + 1))
      have hc2_ne : c₂ ≠ c := fun h ↦ hc₂ (h ▸ hcol_mem (r₀ + 2))
      have hy1 : (![r₀ + 1, c₁] : Fin 2 → Fin 4) ∈ Box \ U' := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_shifts.1, hc1_ne⟩,
          fun h ↦ hc₁ (Finset.sdiff_subset h)⟩
      have hy2 : (![r₀ + 2, c₂] : Fin 2 → Fin 4) ∈ Box \ U' := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_shifts.2.1, hc2_ne⟩,
          fun h ↦ hc₂ (Finset.sdiff_subset h)⟩
      have hne12 : (![r₀ + 1, c₁] : Fin 2 → Fin 4) ≠ ![r₀ + 2, c₂] :=
        fun h ↦ hr_shifts.2.2 (vec2_eq_iff.mp h).1
      have h2le : 2 ≤ #(Box \ U') := (Finset.card_pair hne12).symm.trans_le
        (Finset.card_le_card (Finset.insert_subset hy1 (Finset.singleton_subset_iff.mpr hy2)))
      omega
    obtain ⟨r_star, hr_full⟩ := hex_full
    have hcol2 : ∀ col : Fin 4, 2 ≤ #(U ∩ hammingCol col) := fun col ↦ by
      by_cases hcol : col = c
      · subst hcol; omega
      · let Cbox : Finset (Fin 2 → Fin 4) := Finset.univ.filter fun x ↦ x 0 ≠ r₀ ∧ x 1 = col
        have hCbox_card : #Cbox = 3 := by
          have : ∀ a b : Fin 4,
              #(Finset.univ.filter fun x : Fin 2 → Fin 4 ↦ x 0 ≠ a ∧ x 1 = b) = 3 := by decide
          exact this r₀ col
        have hCbox_sub : Cbox \ U' ⊆ Box \ U' := fun x hx ↦ by
          obtain ⟨hxC, hx_notU'⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨_, hx0, hx1⟩ := Finset.mem_filter.mp hxC
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, hx1 ▸ hcol⟩, hx_notU'⟩
        have hCmiss : #(Cbox \ U') ≤ 1 := (Finset.card_le_card hCbox_sub).trans hmiss_le
        have hCadd := Finset.card_sdiff_add_card_inter Cbox U'
        have hCinter : Cbox ∩ U' ⊆ U ∩ hammingCol col := fun x hx ↦ by
          obtain ⟨hxC, hxU'⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_inter.mpr
            ⟨Finset.sdiff_subset hxU', mem_hammingCol.mpr (Finset.mem_filter.mp hxC).2.2⟩
        have hle := Finset.card_le_card hCinter; omega
    exact vcDim_induce_eq_three_of_hasHorizontalFistWithUnrelated
      (hasHorizontalFistWithUnrelated_of_four_cols_card_ge_two
        (c₀ := 0) (c₁ := 1) (c₂ := 2) (c₃ := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (hr_full 0) (hr_full 1) (hr_full 2) (hr_full 3)
        (hcol2 0) (hcol2 1) (hcol2 2) (hcol2 3))

/-- In $H(2, 4)$, any subset `U` of cardinality `12 ≤ #U` that contains all `4` vertices of some row
or column induces a subgraph of VC-dimension `3`. -/
theorem vcDim_induce_two_four_eq_three_of_card_ge_twelve_of_line_four
    {U : Finset (Fin 2 → Fin 4)} (hU : 12 ≤ #U)
    (hline : (∃ r : Fin 4, 4 ≤ #(U ∩ hammingRow r)) ∨ (∃ c : Fin 4, 4 ≤ #(U ∩ hammingCol c))) :
    ((uniformHammingGraph 2 4).induce (U : Set (Fin 2 → Fin 4))).vcDim = 3 := by
  rcases hline with ⟨r, hr⟩ | ⟨c, hc⟩
  · let φ := (uniformHammingGraphTransposeIso 4).toEquiv.toEmbedding
    rw [vcDim_induce_map_of_embedding (uniformHammingGraphTransposeIso 4).toEmbedding U]
    have hcard : 12 ≤ #(U.map φ) := by simpa using hU
    have hcol : 4 ≤ #(U.map φ ∩ hammingCol r) := by
      rwa [← map_transpose_hammingRow r, ← Finset.map_inter, Finset.card_map]
    exact vcDim_two_four_eq_three_of_card_ge_twelve_of_col_four hcard hcol
  · exact vcDim_two_four_eq_three_of_card_ge_twelve_of_col_four hU hc

private def deleteRowColEmb {q : ℕ} (r c : Fin (q + 1)) :
    uniformHammingGraph 2 q ↪g uniformHammingGraph 2 (q + 1) where
  toEmbedding :=
    ⟨fun x ↦ ![r.succAbove (x 0), c.succAbove (x 1)], fun x y hxy ↦ by
      obtain ⟨h0, h1⟩ := vec2_eq_iff.mp hxy
      rw [← vec2_eta x, ← vec2_eta y, Fin.succAbove_right_injective h0,
        Fin.succAbove_right_injective h1]⟩
  map_rel_iff' {x y} := by
    change (uniformHammingGraph 2 (q + 1)).Adj ![r.succAbove (x 0), c.succAbove (x 1)]
      ![r.succAbove (y 0), c.succAbove (y 1)] ↔ (uniformHammingGraph 2 q).Adj x y
    conv_rhs => rw [← vec2_eta x, ← vec2_eta y]
    rw [uniformHammingGraph_two_adj_pair, uniformHammingGraph_two_adj_pair]
    simp only [ne_eq, (Fin.succAbove_right_injective).eq_iff]

@[simp]
private lemma deleteRowColEmb_apply {q : ℕ} (r c : Fin (q + 1)) (x : Fin 2 → Fin q) :
    deleteRowColEmb r c x = ![r.succAbove (x 0), c.succAbove (x 1)] := rfl

private lemma vcDim_induce_succ_of_union_le_three {q : ℕ}
    (ih : ∀ U' : Finset (Fin 2 → Fin q), 3 * q + 1 ≤ #U' →
      ((uniformHammingGraph 2 q).induce (U' : Set (Fin 2 → Fin q))).vcDim = 3)
    {U : Finset (Fin 2 → Fin (q + 1))} (hU : #U = 3 * (q + 1) + 1)
    {r c : Fin (q + 1)} (hrc : #(U ∩ (hammingRow r ∪ hammingCol c)) ≤ 3) :
    ((uniformHammingGraph 2 (q + 1)).induce (U : Set (Fin 2 → Fin (q + 1)))).vcDim = 3 := by
  let emb := deleteRowColEmb r c
  let U' : Finset (Fin 2 → Fin q) := Finset.univ.filter fun x ↦ emb x ∈ U
  have hmap : U'.map emb.toEmbedding = U \ (hammingRow r ∪ hammingCol c) := by
    ext y
    simp only [U', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Finset.mem_sdiff, Finset.mem_union, mem_hammingRow,
      mem_hammingCol, not_or]
    refine ⟨?_, fun ⟨hyU, hy0, hy1⟩ ↦ ?_⟩
    · rintro ⟨x, hxU, rfl⟩
      exact ⟨hxU, Fin.succAbove_ne r (x 0), Fin.succAbove_ne c (x 1)⟩
    · obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hy0
      obtain ⟨k₁, hk₁⟩ := Fin.exists_succAbove_eq hy1
      have hy_eq : emb ![k₀, k₁] = y := by simp [emb, hk₀, hk₁, vec2_eta]
      exact ⟨![k₀, k₁], hy_eq.symm ▸ hyU, hy_eq⟩
  have hcardU' : 3 * q + 1 ≤ #U' := by
    have hadd := Finset.card_sdiff_add_card_inter U (hammingRow r ∪ hammingCol c)
    rw [← Finset.card_map emb.toEmbedding, hmap]; omega
  apply le_antisymm (vcDim_induce_uniformHammingGraph_le_three 2 (q + 1) U)
  have hvcU' := ih U' hcardU'
  rw [vcDim_induce_map_of_embedding emb U', hmap] at hvcU'
  exact hvcU' ▸ vcDim_induce_mono _ Finset.sdiff_subset

private lemma vcDim_induce_eq_three_of_two_singleton_rows {m : ℕ} (hm : 5 ≤ m)
    {U : Finset (Fin 2 → Fin m)} (hU : #U = 3 * m + 1) {c₀ r₁ r₂ : Fin m}
    (hk4 : 4 ≤ #(U ∩ hammingCol c₀)) (hr12 : r₁ ≠ r₂)
    (hr₁_eq : U ∩ hammingRow r₁ = {![r₁, c₀]}) (hr₂_eq : U ∩ hammingRow r₂ = {![r₂, c₀]})
    (hcol3 : ∀ {c : Fin m}, c ≠ c₀ → 3 ≤ #(U ∩ hammingCol c)) :
    ((uniformHammingGraph 2 m).induce (U : Set (Fin 2 → Fin m))).vcDim = 3 := by
  have hk_eq_four : #(U ∩ hammingCol c₀) = 4 := by
    have hsum_col := sum_card_inter_hammingCol U
    have herase := Finset.add_sum_erase Finset.univ (fun c ↦ #(U ∩ hammingCol c))
      (Finset.mem_univ c₀)
    have hge : 3 * (m - 1) ≤ ∑ c ∈ Finset.univ.erase c₀, #(U ∩ hammingCol c) := by
      have hle := Finset.sum_le_sum fun c (hc : c ∈ Finset.univ.erase c₀) ↦
        hcol3 (Finset.ne_of_mem_erase hc)
      simpa [mul_comm] using hle
    omega
  let U' := U \ hammingCol c₀
  have hU'_card : #U' = 3 * m - 3 := by
    have hadd := Finset.card_sdiff_add_card_inter U (hammingCol c₀)
    change #U' + #(U ∩ hammingCol c₀) = #U at hadd; omega
  have hU'_zero : ∀ {r : Fin m}, U ∩ hammingRow r = {![r, c₀]} → #(U' ∩ hammingRow r) = 0 :=
    fun {r} hreq ↦ Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨hxU', hx_row⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxU, hx_nc⟩ := Finset.mem_sdiff.mp hxU'
      have hx_eq := Finset.mem_singleton.mp (hreq ▸ Finset.mem_inter.mpr ⟨hxU, hx_row⟩)
      exact hx_nc (by simp [hx_eq]))
  let Rrem : Finset (Fin m) := (Finset.univ.erase r₁).erase r₂
  have hRrem_card : #Rrem = m - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_univ, Fintype.card_fin]; omega
  have hsum_rem : ∑ r ∈ Rrem, #(U' ∩ hammingRow r) = 3 * m - 3 := by
    have htot := sum_card_inter_hammingRow U'
    have he1 := Finset.add_sum_erase Finset.univ (fun r ↦ #(U' ∩ hammingRow r)) (Finset.mem_univ r₁)
    have he2 := Finset.add_sum_erase (Finset.univ.erase r₁) (fun r ↦ #(U' ∩ hammingRow r))
      (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_univ r₂⟩)
    rw [hU'_zero hr₁_eq] at he1; rw [hU'_zero hr₂_eq] at he2
    change 0 + ∑ r ∈ Rrem, #(U' ∩ hammingRow r) =
      ∑ r ∈ Finset.univ.erase r₁, #(U' ∩ hammingRow r) at he2; omega
  have hex_row4 : ∃ r ∈ Rrem, 4 ≤ #(U' ∩ hammingRow r) := by
    by_contra hall; push Not at hall
    have hle : ∑ r ∈ Rrem, #(U' ∩ hammingRow r) ≤ (m - 2) * 3 :=
      (Finset.sum_le_sum fun r hr ↦ Nat.lt_succ_iff.mp (hall r hr)).trans_eq (by simp [hRrem_card])
    omega
  obtain ⟨r_star, -, hr_star4⟩ := hex_row4
  obtain ⟨p₀, p₁, p₂, p₃, hp01, hp02, hp03, hp12, hp13, hp23, hp0, hp1, hp2, hp3⟩ :=
    exists_four_of_four_le_card hr_star4
  have hp_prop : ∀ {p : Fin 2 → Fin m}, p ∈ U' ∩ hammingRow r_star →
      ![r_star, p 1] = p ∧ ![r_star, p 1] ∈ U ∧ p 1 ≠ c₀ := fun {p} hp ↦ by
    obtain ⟨hpU', hp_row⟩ := Finset.mem_inter.mp hp
    obtain ⟨hpU, hp_nc⟩ := Finset.mem_sdiff.mp hpU'
    have hp_eq : ![r_star, p 1] = p := by rw [← mem_hammingRow.mp hp_row, vec2_eta]
    exact ⟨hp_eq, hp_eq ▸ hpU, fun hc ↦ hp_nc (mem_hammingCol.mpr hc)⟩
  have hcol_ne : ∀ {x y : Fin 2 → Fin m},
      ![r_star, x 1] = x → ![r_star, y 1] = y → x ≠ y → x 1 ≠ y 1 :=
    fun hx hy hne h1 ↦ hne (by rw [← hx, ← hy, h1])
  obtain ⟨heq0, hm0, hnc0⟩ := hp_prop hp0; obtain ⟨heq1, hm1, hnc1⟩ := hp_prop hp1
  obtain ⟨heq2, hm2, hnc2⟩ := hp_prop hp2; obtain ⟨heq3, hm3, hnc3⟩ := hp_prop hp3
  exact vcDim_induce_eq_three_of_hasHorizontalFistWithUnrelated
    (hasHorizontalFistWithUnrelated_of_four_cols_card_ge_two
      (hcol_ne heq0 heq1 hp01) (hcol_ne heq0 heq2 hp02) (hcol_ne heq0 heq3 hp03)
      (hcol_ne heq1 heq2 hp12) (hcol_ne heq1 heq3 hp13) (hcol_ne heq2 heq3 hp23) hm0 hm1 hm2 hm3
      ((by omega : 2 ≤ 3).trans (hcol3 hnc0)) ((by omega : 2 ≤ 3).trans (hcol3 hnc1))
      ((by omega : 2 ≤ 3).trans (hcol3 hnc2)) ((by omega : 2 ≤ 3).trans (hcol3 hnc3)))

private lemma vcDim_induce_eq_three_of_forall_union_ge_four {m : ℕ} (hm : 5 ≤ m)
    {U : Finset (Fin 2 → Fin m)} (hU : #U = 3 * m + 1)
    (hrc : ∀ r c : Fin m, 4 ≤ #(U ∩ (hammingRow r ∪ hammingCol c))) :
    ((uniformHammingGraph 2 m).induce (U : Set (Fin 2 → Fin m))).vcDim = 3 := by
  obtain ⟨base, hbase⟩ := exists_hammingLine_card_inter_ge (k := 3)
    (U := U) (by simpa using hU.symm.le) 0
  let c₀ : Fin m := base 1
  have hk4 : 4 ≤ #(U ∩ hammingCol c₀) := by rwa [hammingLine_zero_eq_hammingCol] at hbase
  let P : Finset (Fin m) := Finset.univ.filter fun r ↦ ![r, c₀] ∈ U ∧ 2 ≤ #(U ∩ hammingRow r)
  let Q : Finset (Fin m) := Finset.univ.filter fun r ↦ ![r, c₀] ∈ U ∧ #(U ∩ hammingRow r) < 2
  have hPQ_disj : Disjoint P Q := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hPQ_card : #P + #Q = #(U ∩ hammingCol c₀) := by
    rw [← Finset.card_union_of_disjoint hPQ_disj]
    have hunion : P ∪ Q = Finset.univ.filter (fun r : Fin m ↦ ![r, c₀] ∈ U) := by
      ext r; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
        if h2 : 2 ≤ #(U ∩ hammingRow r) then Or.inl ⟨h, h2⟩ else Or.inr ⟨h, by omega⟩⟩
    have himg : (Finset.univ.filter (fun r : Fin m ↦ ![r, c₀] ∈ U)).image (fun r ↦ ![r, c₀]) =
        U ∩ hammingCol c₀ := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, mem_hammingCol]
      exact ⟨by rintro ⟨r, hrU, rfl⟩; exact ⟨hrU, rfl⟩,
        fun ⟨hxU, hx1⟩ ↦ ⟨x 0, by rwa [← hx1, vec2_eta], by rw [← hx1, vec2_eta]⟩⟩
    rw [hunion, ← Finset.card_image_of_injective _ fun a b h ↦ (vec2_eq_iff.mp h).1, himg]
  have hQ_row_eq : ∀ {r : Fin m}, r ∈ Q → U ∩ hammingRow r = {![r, c₀]} := fun {r} hrQ ↦ by
    obtain ⟨_, hrU, hrlt⟩ := Finset.mem_filter.mp hrQ
    have hmem : ![r, c₀] ∈ U ∩ hammingRow r := Finset.mem_inter.mpr ⟨hrU, by simp⟩
    exact Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hmem, fun x hx ↦ Finset.card_le_one.mp (by omega) x hx ![r, c₀] hmem⟩
  have hcol_ge_three : ∀ {r : Fin m}, r ∈ Q → ∀ {c : Fin m}, c ≠ c₀ →
      3 ≤ #(U ∩ hammingCol c) := fun {r} hrQ {c} hne ↦ by
    have hrunion : U ∩ (hammingRow r ∪ hammingCol c) = insert ![r, c₀] (U ∩ hammingCol c) := by
      rw [Finset.inter_union_distrib_left, hQ_row_eq hrQ, Finset.singleton_union]
    have hnotmem : ![r, c₀] ∉ U ∩ hammingCol c :=
      fun h ↦ hne (mem_hammingCol.mp (Finset.mem_inter.mp h).2).symm
    have hcard := hrc r c; rw [hrunion, Finset.card_insert_of_notMem hnotmem] at hcard; omega
  by_cases hP4 : 4 ≤ #P
  · obtain ⟨r₀, r₁, r₂, r₃, hr01, hr02, hr03, hr12, hr13, hr23, h0, h1, h2, h3⟩ :=
      exists_four_of_four_le_card hP4
    exact vcDim_induce_eq_three_of_hasVerticalFistWithUnrelated
      (hasVerticalFistWithUnrelated_of_four_rows_card_ge_two hr01 hr02 hr03 hr12 hr13 hr23
        (Finset.mem_filter.mp h0).2.1 (Finset.mem_filter.mp h1).2.1
        (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h3).2.1
        (Finset.mem_filter.mp h0).2.2 (Finset.mem_filter.mp h1).2.2
        (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h3).2.2)
  · by_cases hP3 : #P = 3
    · obtain ⟨rx, ry, rz, hxy, hxz, hyz, hP_eq⟩ := Finset.card_eq_three.mp hP3
      obtain ⟨r₃, hr₃Q⟩ := Finset.card_pos.mp (by omega : 0 < #Q)
      have hr₃_notP : r₃ ∉ P := Finset.disjoint_right.mp hPQ_disj hr₃Q
      have hrxP : rx ∈ P := hP_eq ▸ by simp
      have hryP : ry ∈ P := hP_eq ▸ by simp
      have hrzP : rz ∈ P := hP_eq ▸ by simp
      by_cases hex_u₀ : ∃ u₀ ∈ U, u₀ 1 ≠ c₀ ∧ u₀ 0 ∉ P
      · obtain ⟨u₀, hu₀U, hu₀c, hu₀P⟩ := hex_u₀
        have hex_col : ∀ r ∈ P, ∃ col : Fin m, col ≠ c₀ ∧ ![r, col] ∈ U := fun r hrP ↦ by
          obtain ⟨p, hp, hpne⟩ := Finset.exists_mem_ne (Finset.mem_filter.mp hrP).2.2 ![r, c₀]
          have hp_eq : ![r, p 1] = p := by
            rw [← mem_hammingRow.mp (Finset.mem_inter.mp hp).2, vec2_eta]
          exact ⟨p 1, fun hc ↦ hpne (by rw [← hp_eq, hc]), hp_eq ▸ (Finset.mem_inter.mp hp).1⟩
        obtain ⟨cx, hcx, hmx⟩ := hex_col rx hrxP
        obtain ⟨cy, hcy, hmy⟩ := hex_col ry hryP
        obtain ⟨cz, hcz, hmz⟩ := hex_col rz hrzP
        rw [hP_eq] at hr₃_notP hu₀P
        exact vcDim_induce_eq_three_of_hasVerticalFistWithUnrelated
          ⟨c₀, rx, ry, rz, r₃, cx, cy, cz, u₀, hxy, hxz, hyz,
            fun h ↦ hr₃_notP (by simp [h]), fun h ↦ hr₃_notP (by simp [h]),
            fun h ↦ hr₃_notP (by simp [h]), hcx, hcy, hcz,
            (Finset.mem_filter.mp hrxP).2.1, (Finset.mem_filter.mp hryP).2.1,
            (Finset.mem_filter.mp hrzP).2.1, (Finset.mem_filter.mp hr₃Q).2.1,
            hmx, hmy, hmz, hu₀U, hu₀c,
            fun h ↦ hu₀P (by simp [h]), fun h ↦ hu₀P (by simp [h]),
            fun h ↦ hu₀P (by simp [h])⟩
      · push Not at hex_u₀
        have hfull_rx : ∀ c : Fin m, ![rx, c] ∈ U := fun c ↦ by
          by_cases hc : c = c₀
          · subst hc; exact (Finset.mem_filter.mp hrxP).2.1
          · have hsub : U ∩ hammingCol c ⊆ P.image (fun r ↦ ![r, c]) := fun u hu ↦ by
              obtain ⟨huU, huc⟩ := Finset.mem_inter.mp hu
              have hu1 : u 1 = c := mem_hammingCol.mp huc
              exact Finset.mem_image.mpr ⟨u 0, hex_u₀ u huU (hu1 ▸ hc), by rw [← hu1, vec2_eta]⟩
            have himg_card : #(P.image (fun r ↦ ![r, c])) = 3 := by
              rw [Finset.card_image_of_injective _ fun a b h ↦ (vec2_eq_iff.mp h).1, hP3]
            have hEq := Finset.eq_of_subset_of_card_le hsub
              (himg_card.le.trans (hcol_ge_three hr₃Q hc))
            exact (Finset.mem_inter.mp (hEq ▸ Finset.mem_image.mpr ⟨rx, hrxP, rfl⟩)).1
        have hcol2 : ∀ c : Fin m, 2 ≤ #(U ∩ hammingCol c) := fun c ↦ by
          by_cases hc : c = c₀
          · subst hc; omega
          · exact (by omega : 2 ≤ 3).trans (hcol_ge_three hr₃Q hc)
        obtain ⟨cA, cB, cC, cD, hAB, hAC, hAD, hBC, hBD, hCD, -, -, -, -⟩ :=
          exists_four_of_four_le_card (S := (Finset.univ : Finset (Fin m))) (by simp; omega)
        exact vcDim_induce_eq_three_of_hasHorizontalFistWithUnrelated
          (hasHorizontalFistWithUnrelated_of_four_cols_card_ge_two hAB hAC hAD hBC hBD hCD
            (hfull_rx cA) (hfull_rx cB) (hfull_rx cC) (hfull_rx cD)
            (hcol2 cA) (hcol2 cB) (hcol2 cC) (hcol2 cD))
    · obtain ⟨r₁, hr₁Q, r₂, hr₂Q, hr12⟩ := Finset.one_lt_card.mp (by omega : 1 < #Q)
      exact vcDim_induce_eq_three_of_two_singleton_rows hm hU hk4 hr12
        (hQ_row_eq hr₁Q) (hQ_row_eq hr₂Q) (hcol_ge_three hr₁Q)

/-- For every `4 ≤ q` and every subset `U` of the vertices of $H(2, q)$ with `3 * q + 1 ≤ #U`,
the induced subgraph on `U` has VC-dimension `3`. -/
theorem vcDim_induce_two_eq_three_of_three_mul_lt_card {q : ℕ} (hq : 4 ≤ q)
    (U : Finset (Fin 2 → Fin q)) (hU : 3 * q + 1 ≤ #U) :
    ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 3 := by
  induction q, hq using Nat.le_induction with
  | base =>
    obtain ⟨base, hbase⟩ := exists_hammingLine_card_inter_ge (k := 3) (U := U) (by simpa using hU) 0
    rw [hammingLine_zero_eq_hammingCol] at hbase
    exact vcDim_induce_two_four_eq_three_of_card_ge_twelve_of_line_four (by omega)
      (Or.inr ⟨base 1, hbase⟩)
  | succ q' hq' ih =>
    obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hU
    suffices h₀ :
        ((uniformHammingGraph 2 (q' + 1)).induce (U₀ : Set (Fin 2 → Fin (q' + 1)))).vcDim = 3 by
      exact le_antisymm (vcDim_induce_uniformHammingGraph_le_three 2 (q' + 1) U)
        (h₀ ▸ vcDim_induce_mono _ hU₀_sub)
    by_cases hex_small : ∃ r c : Fin (q' + 1), #(U₀ ∩ (hammingRow r ∪ hammingCol c)) ≤ 3
    · obtain ⟨r, c, hrc⟩ := hex_small
      exact vcDim_induce_succ_of_union_le_three ih hU₀_card hrc
    · push Not at hex_small
      exact vcDim_induce_eq_three_of_forall_union_ge_four (by omega) hU₀_card hex_small

end FistAndLowerBound

/-! ### 4. Tight 2D Threshold, Higher-Dimensional Corollary & Intended-Domain Benchmarks -/

section MainTheoremsAndBenchmarks

/-- Complete tight threshold for VC-dimension `3` in $H(2, q)$ (`4 ≤ q`): every subset `U` of size
at least `3 * q + 1` induces VC-dimension `3`, whereas there exists a subset of size `3 * q`
inducing VC-dimension strictly less than `3`. -/
theorem vcDim_two_eq_three_and_tight {q : ℕ} (hq : 4 ≤ q) :
    (∀ U : Finset (Fin 2 → Fin q), 3 * q + 1 ≤ #U →
      ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim = 3) ∧
    (∃ U : Finset (Fin 2 → Fin q), #U = 3 * q ∧
      ((uniformHammingGraph 2 q).induce (U : Set (Fin 2 → Fin q))).vcDim < 3) :=
  ⟨fun U hU ↦ vcDim_induce_two_eq_three_of_three_mul_lt_card hq U hU,
    exists_subset_two_card_three_mul_vcDim_lt_three (by omega)⟩

/-- For every `2 ≤ d` (in particular all `4 ≤ d`) and `4 ≤ q`, every subset `U` of the vertices of
$H(d, q)$ of size `3 * q ^ (d - 1) + 1 ≤ #U` induces a subgraph of VC-dimension `3`. -/
theorem vcDim_induce_eq_three_of_three_mul_pow_lt_card {d q : ℕ} (hd : 2 ≤ d) (hq : 4 ≤ q)
    (U : Finset (Fin d → Fin q)) (hU : 3 * q ^ (d - 1) + 1 ≤ #U) :
    ((uniformHammingGraph d q).induce (U : Set (Fin d → Fin q))).vcDim = 3 := by
  have hpow : (3 * q) * q ^ (d - 2) + 1 = 3 * q ^ (d - 1) + 1 := by
    have hd1 : d - 1 = d - 2 + 1 := by omega
    rw [hd1, pow_succ', mul_assoc]
  obtain ⟨U₂, hcard, hle⟩ :=
    exists_hammingPlaneSlice_card_gt (t := 1) (m := 3 * q) hd (U := U) (hpow.symm ▸ hU)
  rw [uniformHammingDistGraph_one, uniformHammingDistGraph_one] at hle
  have hvc2 := vcDim_induce_two_eq_three_of_three_mul_lt_card hq U₂ hcard
  exact le_antisymm (vcDim_induce_uniformHammingGraph_le_three d q U) (hvc2 ▸ hle)

/-- Positive benchmark check on $H(2, 4)$: an explicit `8`-vertex configuration containing a
vertical fist along column `0` together with the unrelated vertex `(3, 2)`. -/
theorem hasVerticalFistWithUnrelated_example :
    HasVerticalFistWithUnrelated
      ({![0, 0], ![1, 0], ![2, 0], ![3, 0], ![0, 1], ![1, 1], ![2, 1], ![3, 2]} :
        Finset (Fin 2 → Fin 4)) :=
  ⟨0, 0, 1, 2, 3, 1, 1, 1, ![3, 2], by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by decide, by decide, by decide, by decide⟩

/-- Negative benchmark check: for every `3 ≤ q`, the tightness set `threeBandSet q`
contains no vertical fist with an unrelated vertex. -/
theorem not_hasVerticalFistWithUnrelated_threeBandSet {q : ℕ} (hq : 3 ≤ q) :
    ¬ HasVerticalFistWithUnrelated (threeBandSet q) := fun h ↦ by
  have h3 := vcDim_induce_eq_three_of_hasVerticalFistWithUnrelated h
  have hlt := vcDim_induce_threeBandSet_lt_three hq; omega

/-- Negative benchmark check: for every `3 ≤ q`, the tightness set `threeBandSet q`
contains no horizontal fist with an unrelated vertex. -/
theorem not_hasHorizontalFistWithUnrelated_threeBandSet {q : ℕ} (hq : 3 ≤ q) :
    ¬ HasHorizontalFistWithUnrelated (threeBandSet q) := fun h ↦ by
  have h3 := vcDim_induce_eq_three_of_hasHorizontalFistWithUnrelated h
  have hlt := vcDim_induce_threeBandSet_lt_three hq; omega

/-- Intended-domain sharpness transition on $H(2, 4)$: adjoining `(0, 3)` to the `12`-vertex set
`threeBandSet 4` (which has VC-dimension `2`) yields a `13`-vertex subset with VC-dimension `3`. -/
theorem vcDim_induce_insert_threeBandSet_four :
    #(insert (![0, 3] : Fin 2 → Fin 4) (threeBandSet 4)) = 13 ∧
      ((uniformHammingGraph 2 4).induce
        ((insert (![0, 3] : Fin 2 → Fin 4) (threeBandSet 4) :
          Finset (Fin 2 → Fin 4)) : Set (Fin 2 → Fin 4))).vcDim = 3 := by
  have hnotmem : (![0, 3] : Fin 2 → Fin 4) ∉ threeBandSet 4 := by simp [mem_threeBandSet]
  have hcard : #(insert (![0, 3] : Fin 2 → Fin 4) (threeBandSet 4)) = 13 := by
    rw [Finset.card_insert_of_notMem hnotmem, card_threeBandSet (by decide)]
  exact ⟨hcard, vcDim_induce_two_eq_three_of_three_mul_lt_card (by decide) _ (by omega)⟩

/-- Intended-domain non-vacuity check on $H(4, 4)$: adjoining `(3, 0, 0, 0)` to the `192`-vertex
union of the three hyperplanes `x 0 ≠ 3` yields an explicit `193`-vertex subset achieving induced
VC-dimension `3`. -/
theorem vcDim_induce_four_four_hyperplane_plus_one :
    let U : Finset (Fin 4 → Fin 4) :=
      insert ![3, 0, 0, 0] (Finset.univ.filter fun x : Fin 4 → Fin 4 ↦ x 0 ≠ 3);
    #U = 193 ∧ ((uniformHammingGraph 4 4).induce (U : Set (Fin 4 → Fin 4))).vcDim = 3 := by
  dsimp only
  let H₃ : Finset (Fin 4 → Fin 4) := Finset.univ.filter fun x : Fin 4 → Fin 4 ↦ x 0 = 3
  have hH₃_eq : H₃ = (Finset.univ : Finset (Fin 3 → Fin 4)).image (Fin.cons (3 : Fin 4)) := by
    ext x; simp only [H₃, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hx0 ↦ ⟨Fin.tail x, hx0 ▸ Fin.cons_self_tail x⟩, by rintro ⟨y, rfl⟩; rfl⟩
  have hH₃_card : #H₃ = 64 := by
    rw [hH₃_eq, Finset.card_image_of_injective _ fun y₁ y₂ h ↦ by simpa using congrArg Fin.tail h,
      Finset.card_univ, Fintype.card_pi]; simp
  have hsdiff : (Finset.univ.filter fun x : Fin 4 → Fin 4 ↦ x 0 ≠ 3) = Finset.univ \ H₃ := by
    ext x; simp [H₃]
  have huniv_card : #(Finset.univ : Finset (Fin 4 → Fin 4)) = 256 := by
    rw [Finset.card_univ, Fintype.card_pi]; simp
  have hbase_card : #(Finset.univ.filter fun x : Fin 4 → Fin 4 ↦ x 0 ≠ 3) = 192 := by
    rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ H₃), huniv_card, hH₃_card]
  have hnotmem : (![3, 0, 0, 0] : Fin 4 → Fin 4) ∉
      (Finset.univ.filter fun x : Fin 4 → Fin 4 ↦ x 0 ≠ 3) := by simp
  have hcard : #(insert (![3, 0, 0, 0] : Fin 4 → Fin 4)
      (Finset.univ.filter fun x : Fin 4 → Fin 4 ↦ x 0 ≠ 3)) = 193 := by
    rw [Finset.card_insert_of_notMem hnotmem, hbase_card]
  exact ⟨hcard, vcDim_induce_eq_three_of_three_mul_pow_lt_card (by decide) (by decide) _
    (by rw [hcard]; decide)⟩

end MainTheoremsAndBenchmarks

end Papers.arxiv_2505_14641
