module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06564.Levels
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General-Graph Approximation via Min-Ratio Vertex Cut (Section 4 & Appendix D)

This module formalizes Section 4 (`main.tex:590-686`) and Appendix D (`main.tex:1029-1048`) of
Michał Szyfelbein's *Approximating the Average-Case Graph Search Problem with Non-Uniform Costs*
(`arXiv:2511.06564`):

## Main definitions

* `lambdaConst`: `λ = 6 + 2√5`, the unique positive solution to `1/4 - 1/(2√λ) = 1/λ`.
* `VertexCutOn.orient`: orients a vertex cut `(A, S, B)` so that `w(A) ≥ w(B)`.
* `graphSearchOn`, `graphSearch`: Algorithm 2 (`main.tex:615-634`), given any oracle `cutAlg`
  returning a vertex cut on every connected positive-weight induced subgraph.
* `graphSearchFamily`, `graphSearchOracleCallsOn`, `graphSearchOracleCalls`: the laminar family of
  visited subgraphs and the exact oracle-call count.

## Main results

* `lambdaConst_eq`, `lambdaConst_unique_pos`: uniqueness of `λ = 6 + 2√5`.
* `lambda_lemma`: **Lemma `lambda_lemma`** (`main.tex:638-641, 1029-1044`), partitioning
  `ℋ = U \ S_U^*` into `𝒜, ℬ` with `w(A ∪ S_U^*) · w(B ∪ S_U^*) ≥ w(U)^2 / λ`.
* `optMinRatioVertexCutOn_le_lambda`: `α_{c,w}(U) ≤ λ · c(S_U^*) / w(U)^2` (`main.tex:651`).
* `graphSearch_up_graphs`: **Lemma `up_graphs`** (`main.tex:670-675, 1045-1048`).
* `graphSearch_approx_theorem`: **Section 4 Main Theorem** (`main.tex:607-609`), showing that any
  `f`-approximation for Min-Ratio Vertex Cut yields a `(12 + 4√5) · f`-approximation for the Graph
  Search Problem using at most `|V|` oracle calls.
* `graphSearch_sqrt_log_corollary`: `O(√(log n))`-approximation specialization (`main.tex:605-606`).
* `graphSearch_nonvacuity_witness`: joint non-vacuity witness on the 4-cycle `C_4` with exact MRVC
  oracle (`f = 1`) and positive non-uniform costs and weights.
-/

public section

namespace Papers.arxiv_2511_06564

section LambdaLemma

variable {V : Type*}

/-- Constant `λ = 6 + 2√5` (`main.tex:639`), the unique positive root of
`1/4 - 1/(2√λ) = 1/λ`. -/
noncomputable def lambdaConst : ℝ :=
  6 + 2 * Real.sqrt 5

/-- `λ = 6 + 2√5` is strictly positive. -/
theorem lambdaConst_pos : 0 < lambdaConst := by
  unfold lambdaConst
  positivity

/-- Exact square root `√λ = √5 + 1`. -/
theorem sqrt_lambdaConst : Real.sqrt lambdaConst = Real.sqrt 5 + 1 := by
  unfold lambdaConst
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 + 1 := by positivity
  rw [← Real.sqrt_sq hnn]
  congr 1
  nlinarith

/-- `λ = 6 + 2√5` satisfies `1/4 - 1/(2√λ) = 1/λ` (`main.tex:639`). -/
theorem lambdaConst_eq :
    1 / 4 - 1 / (2 * Real.sqrt lambdaConst) = 1 / lambdaConst := by
  rw [sqrt_lambdaConst]
  unfold lambdaConst
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (2 * (Real.sqrt 5 + 1) : ℝ) ≠ 0 := by positivity
  have h2 : (6 + 2 * Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  nlinarith

/-- Uniqueness of `λ = 6 + 2√5` as the unique positive solution of
`1/4 - 1/(2√x) = 1/x` (`main.tex:639`). -/
theorem lambdaConst_unique_pos {x : ℝ} (hx : 0 < x)
    (heq : 1 / 4 - 1 / (2 * Real.sqrt x) = 1 / x) :
    x = lambdaConst := by
  let s := Real.sqrt x
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx.le
  have h1 : (2 * s : ℝ) ≠ 0 := by positivity
  have h2 : (x : ℝ) ≠ 0 := hx.ne'
  have hpoly : s ^ 2 - 2 * s - 4 = 0 := by
    have hmul : (1 / 4 - 1 / (2 * s)) * (4 * s ^ 2) = (1 / x) * (4 * s ^ 2) := by
      rw [heq]
    have hL : (1 / 4 - 1 / (2 * s)) * (4 * s ^ 2) = s ^ 2 - 2 * s := by
      field_simp [h1]
      ring
    have hR : (1 / x) * (4 * s ^ 2) = 4 := by
      rw [← hs_sq]
      field_simp [hs_pos.ne']
    linarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfact : (s - (Real.sqrt 5 + 1)) * (s - (1 - Real.sqrt 5)) = 0 := by
    nlinarith
  have hs5_gt1 : 1 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  rcases mul_eq_zero.mp hfact with hpos_root | hneg_root
  · have hs_eq : s = Real.sqrt 5 + 1 := by linarith
    unfold lambdaConst
    nlinarith
  · linarith

/-- `2 · λ = 12 + 4√5` (`main.tex:682`). -/
theorem two_mul_lambdaConst : 2 * lambdaConst = 12 + 4 * Real.sqrt 5 := by
  unfold lambdaConst
  ring

/-- Greedy subset selection on a finset of bounded-weight pieces: if every piece has weight at most
`b - a` and the total weight is at least `a`, there exists a subset with weight in `[a, b]`. -/
private theorem exists_subset_sum_between (w : V → ℕ)
    (ℋ : Finset (Finset V)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (heach : ∀ H ∈ ℋ, (setWeight w H : ℝ) ≤ b - a)
    (htot : a ≤ ∑ H ∈ ℋ, (setWeight w H : ℝ)) :
    ∃ 𝒜 ⊆ ℋ, a ≤ ∑ H ∈ 𝒜, (setWeight w H : ℝ) ∧ ∑ H ∈ 𝒜, (setWeight w H : ℝ) ≤ b := by
  classical
  induction ℋ using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at htot
    exact ⟨∅, Finset.Subset.refl ∅, by simpa using htot, by
      simp only [Finset.sum_empty]
      linarith⟩
  | @insert H ℋ' hHnot ih =>
    rw [Finset.sum_insert hHnot] at htot
    by_cases hprev : a ≤ ∑ X ∈ ℋ', (setWeight w X : ℝ)
    · obtain ⟨𝒜, h𝒜sub, h𝒜lo, h𝒜hi⟩ :=
        ih (fun X hX => heach X (Finset.mem_insert_of_mem hX)) hprev
      exact ⟨𝒜, h𝒜sub.trans (Finset.subset_insert H ℋ'), h𝒜lo, h𝒜hi⟩
    · refine ⟨insert H ℋ', Finset.Subset.refl _, ?_, ?_⟩
      · rwa [Finset.sum_insert hHnot]
      · rw [Finset.sum_insert hHnot]
        have hHle := heach H (Finset.mem_insert_self H ℋ')
        linarith

/-- **Lemma `lambda_lemma` (`main.tex:638-641, 1029-1044`)**:
Let `S ⊆ U` be any subset such that every connected component `H ∈ componentsAfterDelete G U S`
has weight `w(H) ≤ w(U) / 2` (for instance `S = S_{⌊w(U)/2⌋}^* ∩ U`). Then `ℋ = G[U \ S]` can be
partitioned into two disjoint families `𝒜, ℬ` such that `A = ⋃_{H ∈ 𝒜} H` and `B = ⋃_{H ∈ ℬ} H`
satisfy `w(A ∪ S) · w(B ∪ S) ≥ w(U)^2 / λ`, where `λ = 6 + 2√5`. -/
theorem lambda_lemma [DecidableEq V] {G : SimpleGraph V} {U S : Finset V} (w : V → ℕ)
    (hSU : S ⊆ U)
    (hHalf : ∀ H ∈ componentsAfterDelete G U S, (setWeight w H : ℝ) ≤ (setWeight w U : ℝ) / 2) :
    ∃ 𝒜 ℬ : Finset (Finset V),
      Disjoint 𝒜 ℬ ∧ 𝒜 ∪ ℬ = componentsAfterDelete G U S ∧
      (setWeight w U : ℝ) ^ 2 / lambdaConst ≤
        (setWeight w (𝒜.biUnion id ∪ S) : ℝ) * (setWeight w (ℬ.biUnion id ∪ S) : ℝ) := by
  let ℋ := componentsAfterDelete G U S
  let W : ℝ := (setWeight w U : ℝ)
  let s : ℝ := (setWeight w S : ℝ)
  let r : ℝ := 1 / Real.sqrt lambdaConst
  have hLamPos : 0 < lambdaConst := lambdaConst_pos
  have hSqLamPos : 0 < Real.sqrt lambdaConst := Real.sqrt_pos.mpr hLamPos
  have hr_pos : 0 < r := by positivity
  have hr_sq : r ^ 2 = 1 / lambdaConst := by
    dsimp only [r]
    rw [div_pow, one_pow, Real.sq_sqrt hLamPos.le]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 5]
  have hr_gt_quarter : (1 : ℝ) / 4 < r := by
    dsimp only [r]
    rw [sqrt_lambdaConst, one_div_lt_one_div (by norm_num) (by positivity)]
    linarith
  have hr_lt_half : r < 1 / 2 := by
    dsimp only [r]
    rw [sqrt_lambdaConst, one_div_lt_one_div (by positivity) (by norm_num)]
    linarith
  have hquad_const : (1 / 2 - r) * (1 / 2) = 1 / lambdaConst := by
    have heq := lambdaConst_eq
    dsimp only [r]
    calc (1 / 2 - 1 / Real.sqrt lambdaConst) * (1 / 2)
        = 1 / 4 - 1 / (2 * Real.sqrt lambdaConst) := by ring
      _ = 1 / lambdaConst := heq
  have hSumTot : (∑ H ∈ ℋ, (setWeight w H : ℝ)) + s = W := by
    have hnat := sum_setWeight_componentsAfterDelete_add G hSU w
    have hcast : ((∑ H ∈ ℋ, setWeight w H : ℕ) : ℝ) + (setWeight w S : ℝ) =
        (setWeight w U : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_sum] using hcast
  -- Helper: weight of `𝒜.biUnion id ∪ S` equals `(∑ H ∈ 𝒜, w(H)) + w(S)` for any `𝒜 ⊆ ℋ`
  have hWtPart : ∀ 𝒜 : Finset (Finset V), 𝒜 ⊆ ℋ →
      (setWeight w (𝒜.biUnion id ∪ S) : ℝ) = (∑ H ∈ 𝒜, (setWeight w H : ℝ)) + s := by
    intro 𝒜 h𝒜
    have hDisjAS : Disjoint (𝒜.biUnion id) S := by
      rw [Finset.disjoint_biUnion_left]
      intro H hH
      exact disjoint_of_mem_componentsAfterDelete (h𝒜 hH)
    have hDisj𝒜 : (𝒜 : Set (Finset V)).PairwiseDisjoint id :=
      (pairwiseDisjoint_componentsAfterDelete G U S).subset h𝒜
    rw [setWeight_union_of_disjoint w hDisjAS, setWeight_biUnion w hDisj𝒜]
    simp only [Nat.cast_add, Nat.cast_sum, id_eq, s]
  by_cases hsLarge : W * r ≤ s
  · -- Case 1: `w(S) ≥ w(U) / √λ`; take arbitrary partition `(ℋ, ∅)`
    refine ⟨ℋ, ∅, Finset.disjoint_empty_right ℋ, Finset.union_empty ℋ, ?_⟩
    rw [hWtPart ℋ (Finset.Subset.refl ℋ), hWtPart ∅ (Finset.empty_subset ℋ)]
    simp only [Finset.sum_empty, zero_add]
    have hsum_nn : 0 ≤ ∑ H ∈ ℋ, (setWeight w H : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hs_nn : 0 ≤ s := Nat.cast_nonneg _
    have hW_nn : 0 ≤ W := Nat.cast_nonneg _
    calc W ^ 2 / lambdaConst
        = (W * r) ^ 2 := by rw [mul_pow, hr_sq]; ring
      _ ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hsLarge 2
      _ = s * s := by ring
      _ ≤ ((∑ H ∈ ℋ, (setWeight w H : ℝ)) + s) * s := by nlinarith
  · -- Case 2: `w(S) < w(U) / √λ`; find `𝒜 ⊆ ℋ` with weight in `[(1/2 - r) W, W / 2]`
    push Not at hsLarge
    have hRge : (1 - r) * W ≤ ∑ H ∈ ℋ, (setWeight w H : ℝ) := by linarith
    have hW_nn : 0 ≤ W := Nat.cast_nonneg _
    have hExA : ∃ 𝒜 ⊆ ℋ, (1 / 2 - r) * W ≤ ∑ H ∈ 𝒜, (setWeight w H : ℝ) ∧
        ∑ H ∈ 𝒜, (setWeight w H : ℝ) ≤ W / 2 := by
      by_cases hBig : ∃ H ∈ ℋ, (1 / 2 - r) * W ≤ (setWeight w H : ℝ)
      · obtain ⟨H, hH, hHge⟩ := hBig
        refine ⟨{H}, Finset.singleton_subset_iff.mpr hH, ?_, ?_⟩
        · simpa using hHge
        · simpa using hHalf H hH
      · push Not at hBig
        apply exists_subset_sum_between w ℋ (a := (1 / 2 - r) * W) (b := W / 2)
          (by nlinarith) (by nlinarith)
        · intro H hH
          have hlt := hBig H hH
          have h1 : (1 / 2 - r) * W ≤ W / 2 - (1 / 2 - r) * W := by nlinarith
          linarith
        · nlinarith
    obtain ⟨𝒜, h𝒜sub, h𝒜lo, h𝒜hi⟩ := hExA
    let ℬ := ℋ \ 𝒜
    have hDisj : Disjoint 𝒜 ℬ := Finset.disjoint_sdiff
    have hUnion : 𝒜 ∪ ℬ = ℋ := Finset.union_sdiff_of_subset h𝒜sub
    refine ⟨𝒜, ℬ, hDisj, hUnion, ?_⟩
    rw [hWtPart 𝒜 h𝒜sub, hWtPart ℬ Finset.sdiff_subset]
    have hSplitSum : (∑ H ∈ 𝒜, (setWeight w H : ℝ)) + (∑ H ∈ ℬ, (setWeight w H : ℝ)) =
        ∑ H ∈ ℋ, (setWeight w H : ℝ) := by
      rw [← Finset.sum_union hDisj, hUnion]
    let x := ∑ H ∈ 𝒜, (setWeight w H : ℝ)
    let y := ∑ H ∈ ℬ, (setWeight w H : ℝ)
    have hs_nn : 0 ≤ s := Nat.cast_nonneg _
    have hx_nn : 0 ≤ x := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hy_nn : 0 ≤ y := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hy_ge : (1 - r) * W - x ≤ y := by linarith
    have hQuad : (1 / 2 - r) * W * (W / 2) ≤ x * ((1 - r) * W - x) := by
      have hprod_nn : 0 ≤ (x - (1 / 2 - r) * W) * (W / 2 - x) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hTarget : W ^ 2 / lambdaConst = (1 / 2 - r) * W * (W / 2) := by
      calc W ^ 2 / lambdaConst = ((1 / lambdaConst) : ℝ) * W ^ 2 := by ring
        _ = ((1 / 2 - r) * (1 / 2)) * W ^ 2 := by rw [hquad_const]
        _ = (1 / 2 - r) * W * (W / 2) := by ring
    calc W ^ 2 / lambdaConst
        = (1 / 2 - r) * W * (W / 2) := hTarget
      _ ≤ x * ((1 - r) * W - x) := hQuad
      _ ≤ x * y := mul_le_mul_of_nonneg_left hy_ge hx_nn
      _ ≤ (x + s) * (y + s) := by nlinarith

/-- Upper bound on the optimal Min-Ratio Vertex Cut value `α_{c,w}(U)` via the level separator
`S_U^* = S_{⌊w(U)/2⌋}^* ∩ U` (`main.tex:651`):
`α_{c,w}(U) ≤ λ · c(S_U^*) / w(U)^2`. -/
theorem optMinRatioVertexCutOn_le_lambda [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : DecisionTree G) (c w : V → ℕ) {U : Finset V} (hw : 0 < setWeight w U) :
    optMinRatioVertexCutOn G U c w ≤
      lambdaConst * (setCost c (levelSeparator D w (setWeight w U / 2) ∩ U) : ℝ) /
        (setWeight w U : ℝ) ^ 2 := by
  let S := levelSeparator D w (setWeight w U / 2) ∩ U
  have hSU : S ⊆ U := Finset.inter_subset_right
  have hHalf : ∀ H ∈ componentsAfterDelete G U S,
      (setWeight w H : ℝ) ≤ (setWeight w U : ℝ) / 2 := by
    intro H hH
    have hnat := levelSeparator_inter_component_weight_le D w (setWeight w U / 2) U hH
    have hdiv : ((setWeight w U / 2 : ℕ) : ℝ) ≤ (setWeight w U : ℝ) / 2 := by
      have hmul : 2 * (setWeight w U / 2) ≤ setWeight w U := Nat.mul_div_le _ 2
      have hcast : (2 : ℝ) * ((setWeight w U / 2 : ℕ) : ℝ) ≤ (setWeight w U : ℝ) := by
        exact_mod_cast hmul
      linarith
    exact (Nat.cast_le.mpr hnat).trans hdiv
  obtain ⟨𝒜, ℬ, hDisjAB_fam, hUnion_fam, hProd⟩ := lambda_lemma w hSU hHalf
  let A := 𝒜.biUnion id
  let B := ℬ.biUnion id
  have h𝒜sub : 𝒜 ⊆ componentsAfterDelete G U S := hUnion_fam ▸ Finset.subset_union_left
  have hℬsub : ℬ ⊆ componentsAfterDelete G U S := hUnion_fam ▸ Finset.subset_union_right
  have hWpos : (0 : ℝ) < (setWeight w U : ℝ) := Nat.cast_pos.mpr hw
  have hLamPos : 0 < lambdaConst := lambdaConst_pos
  have hProdPos : 0 < (setWeight w (A ∪ S) : ℝ) * (setWeight w (B ∪ S) : ℝ) :=
    lt_of_lt_of_le (by positivity) hProd
  have hposA : 0 < setWeight w (A ∪ S) := by
    by_contra h0
    have hEq0 : setWeight w (A ∪ S) = 0 := Nat.eq_zero_of_not_pos h0
    simp [hEq0] at hProdPos
  have hposB : 0 < setWeight w (B ∪ S) := by
    by_contra h0
    have hEq0 : setWeight w (B ∪ S) = 0 := Nat.eq_zero_of_not_pos h0
    simp [hEq0] at hProdPos
  have hDisjAB : Disjoint A B := by
    rw [Finset.disjoint_biUnion_left]
    intro H₁ hH₁
    rw [Finset.disjoint_biUnion_right]
    intro H₂ hH₂
    have hne : H₁ ≠ H₂ := fun hEq => Finset.disjoint_left.mp hDisjAB_fam hH₁ (hEq ▸ hH₂)
    exact pairwiseDisjoint_componentsAfterDelete G U S (h𝒜sub hH₁) (hℬsub hH₂) hne
  have hDisjAS : Disjoint A S := by
    rw [Finset.disjoint_biUnion_left]
    intro H hH
    exact disjoint_of_mem_componentsAfterDelete (h𝒜sub hH)
  have hDisjBS : Disjoint B S := by
    rw [Finset.disjoint_biUnion_left]
    intro H hH
    exact disjoint_of_mem_componentsAfterDelete (hℬsub hH)
  have hUnionEq : A ∪ S ∪ B = U := by
    have hAB : A ∪ B = U \ S := by
      dsimp only [A, B]
      rw [← Finset.union_biUnion, hUnion_fam, biUnion_componentsAfterDelete G U S]
    calc A ∪ S ∪ B = (A ∪ B) ∪ S := by ext x; simp [or_comm]
      _ = (U \ S) ∪ S := by rw [hAB]
      _ = U := Finset.sdiff_union_of_subset hSU
  have hNoEdges : ∀ u ∈ A, ∀ v ∈ B, ¬G.Adj u v := by
    intro u hu v hv
    obtain ⟨H₁, hH₁, huH₁⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨H₂, hH₂, hvH₂⟩ := Finset.mem_biUnion.mp hv
    have hne : H₁ ≠ H₂ := fun hEq => Finset.disjoint_left.mp hDisjAB_fam hH₁ (hEq ▸ hH₂)
    exact not_adj_of_mem_componentsAfterDelete_ne (h𝒜sub hH₁) (hℬsub hH₂) hne huH₁ hvH₂
  let cut : VertexCutOn G U w :=
    ⟨A, S, B, hDisjAB, hDisjAS, hDisjBS, hUnionEq, hNoEdges, hposA, hposB⟩
  have hOptLe : optMinRatioVertexCutOn G U c w ≤ vertexCutRatio c cut :=
    optMinRatioVertexCutOn_le c cut
  have hRatioLe : vertexCutRatio c cut ≤
      lambdaConst * (setCost c S : ℝ) / (setWeight w U : ℝ) ^ 2 := by
    rw [vertexCutRatio_eq]
    dsimp only [cut]
    have hRHS_pos : 0 < (setWeight w U : ℝ) ^ 2 / lambdaConst := by positivity
    calc (setCost c S : ℝ) / ((setWeight w (A ∪ S) : ℝ) * (setWeight w (B ∪ S) : ℝ))
        ≤ (setCost c S : ℝ) / ((setWeight w U : ℝ) ^ 2 / lambdaConst) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hRHS_pos hProd
      _ = lambdaConst * (setCost c S : ℝ) / (setWeight w U : ℝ) ^ 2 := by
          field_simp [hLamPos.ne', hWpos.ne']
  exact hOptLe.trans hRatioLe

end LambdaLemma

section GeneralGraphAlgorithm

variable {V : Type*}

/-- Orient a valid vertex cut `(A, S, B)` so that `w(A) ≥ w(B)` (`main.tex:654`). -/
def VertexCutOn.orient [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (cut : VertexCutOn G U w) : VertexCutOn G U w :=
  if setWeight w cut.sideB ≤ setWeight w cut.sideA then cut else cut.swap

/-- `cut.orient` satisfies `w(B) ≤ w(A)`. -/
theorem VertexCutOn.sideB_le_sideA_orient [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {w : V → ℕ} (cut : VertexCutOn G U w) :
    setWeight w cut.orient.sideB ≤ setWeight w cut.orient.sideA := by
  unfold VertexCutOn.orient
  split_ifs with h
  · exact h
  · rw [VertexCutOn.sideB_swap, VertexCutOn.sideA_swap]
    omega

/-- `cut.orient` preserves the separator `S`. -/
theorem VertexCutOn.sep_orient [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (cut : VertexCutOn G U w) : cut.orient.sep = cut.sep := by
  unfold VertexCutOn.orient
  split_ifs
  · rfl
  · exact VertexCutOn.sep_swap cut

/-- `cut.orient` preserves the Min-Ratio Vertex Cut objective value. -/
theorem vertexCutRatio_orient [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {w : V → ℕ}
    (c : V → ℕ) (cut : VertexCutOn G U w) :
    vertexCutRatio c cut.orient = vertexCutRatio c cut := by
  unfold VertexCutOn.orient
  split_ifs
  · rfl
  · exact vertexCutRatio_swap c cut

/-- Helper lookup returning the separator chosen by `cutAlg` on `U` (or `∅` if `U` is not a
connected positive-weight subgraph). -/
noncomputable def graphSearchSep [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (U : Finset V) : Finset V := by
  classical
  exact if hU : IsConnectedSubset G U then
    if hw : 0 < setWeight w U then (cutAlg U hU hw).sep else ∅
  else ∅

/-- Helper lookup returning the heavier shore `A_U` of the oriented cut `(A_U, S_U, B_U)` chosen
by `cutAlg` on `U` (or `∅` if `U` is not a connected positive-weight subgraph). -/
noncomputable def graphSearchSideA [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (U : Finset V) : Finset V := by
  classical
  exact if hU : IsConnectedSubset G U then
    if hw : 0 < setWeight w U then (cutAlg U hU hw).orient.sideA else ∅
  else ∅

/-- On a connected positive-weight subgraph `U`, `graphSearchSep` equals `(cutAlg U hU hw).sep`. -/
theorem graphSearchSep_of_pos [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    {U : Finset V} (hU : IsConnectedSubset G U) (hw : 0 < setWeight w U) :
    graphSearchSep cutAlg U = (cutAlg U hU hw).sep := by
  classical
  simp [graphSearchSep, hU, hw]

/-- On a connected positive-weight subgraph `U`, `graphSearchSideA` equals
`(cutAlg U hU hw).orient.sideA`. -/
theorem graphSearchSideA_of_pos [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    {U : Finset V} (hU : IsConnectedSubset G U) (hw : 0 < setWeight w U) :
    graphSearchSideA cutAlg U = (cutAlg U hU hw).orient.sideA := by
  classical
  simp [graphSearchSideA, hU, hw]

/-- **Algorithm 2 (`main.tex:615-634`)** on a connected induced subgraph `U` of `G`: given any
Min-Ratio Vertex Cut oracle `cutAlg`, queries the cut separator `S_U` via `buildPartialOnSeparator`
and recursively grafts solutions for each component `H ∈ G[U \ S_U]`. Terminates immediately with
cost `0` when `w(U) = 0`. -/
noncomputable def graphSearchOn [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (U : Finset V) (hU : IsConnectedSubset G U) : DecisionTreeOn G U :=
  if hw : 0 < setWeight w U then
    let cut := cutAlg U hU hw
    let S := cut.sep
    have hSU : S ⊆ U := cut.sep_subset
    have hSne : S.Nonempty := cut.sep_nonempty hU
    let P := buildPartialOnSeparator G U hU S hSU
    P.graft fun H hH =>
      have hHcomp : H ∈ componentsAfterDelete G U S := by
        rwa [stopLeaves_buildPartialOnSeparator G U hU S hSU] at hH
      have _hlt : H.card < U.card :=
        card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ hHcomp
      graphSearchOn cutAlg H (isConnectedSubset_of_mem_componentsAfterDelete hHcomp)
  else
    arbitraryDecisionTreeOn G U hU
termination_by U.card

/-- Whole-graph **Algorithm 2 (`main.tex:615-634`)**. -/
noncomputable def graphSearch [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (hG : G.Connected) : DecisionTree G :=
  graphSearchOn cutAlg Finset.univ (isConnectedSubset_univ hG)

/-- The finset of all positive-weight subgraphs `𝒢` on which Algorithm 2 invokes `cutAlg`. -/
noncomputable def graphSearchFamily [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (U : Finset V) (hU : IsConnectedSubset G U) : Finset (Finset V) :=
  if hw : 0 < setWeight w U then
    let cut := cutAlg U hU hw
    let S := cut.sep
    have hSU : S ⊆ U := cut.sep_subset
    have hSne : S.Nonempty := cut.sep_nonempty hU
    insert U ((componentsAfterDelete G U S).attach.biUnion fun ⟨H, hH⟩ =>
      have _hlt : H.card < U.card :=
        card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ hH
      graphSearchFamily cutAlg H (isConnectedSubset_of_mem_componentsAfterDelete hH))
  else ∅
termination_by U.card

/-- Exact number of Min-Ratio Vertex Cut oracle calls made by Algorithm 2 on `U`. -/
noncomputable def graphSearchOracleCallsOn [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (U : Finset V) (hU : IsConnectedSubset G U) : ℕ :=
  if hw : 0 < setWeight w U then
    let cut := cutAlg U hU hw
    let S := cut.sep
    have hSU : S ⊆ U := cut.sep_subset
    have hSne : S.Nonempty := cut.sep_nonempty hU
    1 + ∑ H ∈ (componentsAfterDelete G U S).attach,
      have _hlt : H.1.card < U.card :=
        card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ H.2
      graphSearchOracleCallsOn cutAlg H.1 (isConnectedSubset_of_mem_componentsAfterDelete H.2)
  else 0
termination_by U.card

/-- Whole-graph oracle call count of Algorithm 2. -/
noncomputable def graphSearchOracleCalls [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (hG : G.Connected) : ℕ :=
  graphSearchOracleCallsOn cutAlg Finset.univ (isConnectedSubset_univ hG)

/-- Algorithm 2 makes at most `|U|` calls to the Min-Ratio Vertex Cut oracle on `U`. -/
theorem graphSearchOracleCallsOn_le [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (U : Finset V) (hU : IsConnectedSubset G U) :
    graphSearchOracleCallsOn cutAlg U hU ≤ U.card := by
  induction hN : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    rw [graphSearchOracleCallsOn]
    by_cases hw : 0 < setWeight w U
    · simp only [hw, ↓reduceDIte]
      let cut := cutAlg U hU hw
      let S := cut.sep
      have hSU : S ⊆ U := cut.sep_subset
      have hSne : S.Nonempty := cut.sep_nonempty hU
      have hRec : (∑ H ∈ (componentsAfterDelete G U S).attach,
          graphSearchOracleCallsOn cutAlg H.1
            (isConnectedSubset_of_mem_componentsAfterDelete H.2)) ≤
          ∑ H ∈ (componentsAfterDelete G U S).attach, H.1.card := by
        apply Finset.sum_le_sum
        intro H _
        have hlt : H.1.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ H.2
        exact ih H.1.card hlt H.1 (isConnectedSubset_of_mem_componentsAfterDelete H.2) rfl
      have hSumCard : (∑ H ∈ (componentsAfterDelete G U S).attach, H.1.card) =
          U.card - S.card := by
        rw [Finset.sum_attach (componentsAfterDelete G U S) Finset.card]
        have h2 : (∑ H ∈ componentsAfterDelete G U S, H.card) =
            ((componentsAfterDelete G U S).biUnion id).card :=
          (Finset.card_biUnion (pairwiseDisjoint_componentsAfterDelete G U S)).symm
        rw [h2, biUnion_componentsAfterDelete G U S, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hSU]
      have hScard : 1 ≤ S.card := hSne.card_pos
      have hSleU : S.card ≤ U.card := Finset.card_le_card hSU
      rw [← hN]
      change 1 + ∑ H ∈ (componentsAfterDelete G U S).attach,
        graphSearchOracleCallsOn cutAlg H.1
          (isConnectedSubset_of_mem_componentsAfterDelete H.2) ≤ U.card
      omega
    · rw [dite_eq_right_of_eq_false (eq_false hw)]
      exact Nat.zero_le _

/-- Every subgraph in `graphSearchFamily` is a connected, positive-weight subset of `U`. -/
theorem mem_graphSearchFamily_spec [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (U : Finset V) (hU : IsConnectedSubset G U) {U' : Finset V}
    (hU' : U' ∈ graphSearchFamily cutAlg U hU) :
    U' ⊆ U ∧ IsConnectedSubset G U' ∧ 0 < setWeight w U' := by
  induction hN : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    rw [graphSearchFamily] at hU'
    by_cases hw : 0 < setWeight w U
    · simp only [hw, ↓reduceDIte, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach,
        true_and, Subtype.exists] at hU'
      rcases hU' with rfl | ⟨H, hH, hU'H⟩
      · exact ⟨Finset.Subset.refl U', hU, hw⟩
      · let cut := cutAlg U hU hw
        have hSU : cut.sep ⊆ U := cut.sep_subset
        have hSne : cut.sep.Nonempty := cut.sep_nonempty hU
        have hlt : H.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ hH
        obtain ⟨hsub, hconn, hpos⟩ := ih H.card hlt H
          (isConnectedSubset_of_mem_componentsAfterDelete hH) hU'H rfl
        exact ⟨hsub.trans (subset_of_mem_componentsAfterDelete hH), hconn, hpos⟩
    · rw [dite_eq_right_of_eq_false (eq_false hw)] at hU'
      exact absurd hU' (Finset.notMem_empty _)

/-- Laminarity of `graphSearchFamily`: any two distinct overlapping subgraphs visited by
Algorithm 2 satisfy that one lies inside a component of the other after deleting its cut
separator. -/
theorem graphSearchFamily_laminar [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (U : Finset V) (hU : IsConnectedSubset G U) {U₁ U₂ : Finset V}
    (hU₁ : U₁ ∈ graphSearchFamily cutAlg U hU)
    (hU₂ : U₂ ∈ graphSearchFamily cutAlg U hU)
    (hne : U₁ ≠ U₂) (hOverlap : ¬Disjoint U₁ U₂) :
    (∃ H ∈ componentsAfterDelete G U₁ (graphSearchSep cutAlg U₁), U₂ ⊆ H) ∨
    (∃ H ∈ componentsAfterDelete G U₂ (graphSearchSep cutAlg U₂), U₁ ⊆ H) := by
  induction hN : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    rw [graphSearchFamily] at hU₁ hU₂
    by_cases hw : 0 < setWeight w U
    · let cut := cutAlg U hU hw
      have hSU : cut.sep ⊆ U := cut.sep_subset
      have hSne : cut.sep.Nonempty := cut.sep_nonempty hU
      simp only [hw, ↓reduceDIte, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach,
        true_and, Subtype.exists] at hU₁ hU₂
      rcases hU₁ with rfl | ⟨H₁, hH₁, hU₁H₁⟩
      · rcases hU₂ with rfl | ⟨H₂, hH₂, hU₂H₂⟩
        · exact absurd rfl hne
        · left
          refine ⟨H₂, ?_, (mem_graphSearchFamily_spec cutAlg H₂
            (isConnectedSubset_of_mem_componentsAfterDelete hH₂) hU₂H₂).1⟩
          rwa [graphSearchSep_of_pos cutAlg hU hw]
      · rcases hU₂ with rfl | ⟨H₂, hH₂, hU₂H₂⟩
        · right
          refine ⟨H₁, ?_, (mem_graphSearchFamily_spec cutAlg H₁
            (isConnectedSubset_of_mem_componentsAfterDelete hH₁) hU₁H₁).1⟩
          rwa [graphSearchSep_of_pos cutAlg hU hw]
        · have hsub₁ := (mem_graphSearchFamily_spec cutAlg H₁
            (isConnectedSubset_of_mem_componentsAfterDelete hH₁) hU₁H₁).1
          have hsub₂ := (mem_graphSearchFamily_spec cutAlg H₂
            (isConnectedSubset_of_mem_componentsAfterDelete hH₂) hU₂H₂).1
          have hEq : H₁ = H₂ := by
            by_contra hneH
            exact hOverlap (Disjoint.mono hsub₁ hsub₂
              (pairwiseDisjoint_componentsAfterDelete G U cut.sep hH₁ hH₂ hneH))
          subst hEq
          have hlt : H₁.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_nonempty
            ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ hH₁
          exact ih H₁.card hlt H₁ (isConnectedSubset_of_mem_componentsAfterDelete hH₁)
            hU₁H₁ hU₂H₂ rfl
    · rw [dite_eq_right_of_eq_false (eq_false hw)] at hU₁
      exact absurd hU₁ (Finset.notMem_empty _)

/-- Cost upper bound for Algorithm 2 in terms of the visited subgraphs (`main.tex:679`):
`c_U(D) ≤ ∑_{𝒢 ∈ family} w(𝒢) · c(S_𝒢)`. -/
theorem graphSearchOn_costOn_le [DecidableEq V] {G : SimpleGraph V} {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (c : V → ℕ) (U : Finset V) (hU : IsConnectedSubset G U) :
    (graphSearchOn cutAlg U hU).costOn c w ≤
      ∑ U' ∈ graphSearchFamily cutAlg U hU,
        setWeight w U' * setCost c (graphSearchSep cutAlg U') := by
  induction hN : U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    rw [graphSearchOn, graphSearchFamily]
    by_cases hw : 0 < setWeight w U
    · simp only [hw, ↓reduceDIte]
      let cut := cutAlg U hU hw
      let S := cut.sep
      have hSU : S ⊆ U := cut.sep_subset
      have hSne : S.Nonempty := cut.sep_nonempty hU
      let P := buildPartialOnSeparator G U hU S hSU
      have hq : P.queriedSet = S := queriedSet_buildPartialOnSeparator G U hU S hSU
      have hs : P.stopLeaves = componentsAfterDelete G U S :=
        stopLeaves_buildPartialOnSeparator G U hU S hSU
      have hgraft := P.graft_costOn_le c w (fun H hH =>
        have hHcomp : H ∈ componentsAfterDelete G U S := by rwa [hs] at hH
        graphSearchOn cutAlg H (isConnectedSubset_of_mem_componentsAfterDelete hHcomp))
      rw [hq] at hgraft
      have hRecSum :
          (∑ H ∈ P.stopLeaves.attach,
            (graphSearchOn cutAlg H.1
              (isConnectedSubset_of_mem_componentsAfterDelete
                (Eq.mp (congrArg (H.1 ∈ ·) hs) H.2))).costOn c w) ≤
          ∑ H ∈ (componentsAfterDelete G U S).attach,
            ∑ U' ∈ graphSearchFamily cutAlg H.1
              (isConnectedSubset_of_mem_componentsAfterDelete H.2),
              setWeight w U' * setCost c (graphSearchSep cutAlg U') := by
        let g : Finset V → ℕ := fun H =>
          if hH : H ∈ componentsAfterDelete G U S then
            (graphSearchOn cutAlg H
              (isConnectedSubset_of_mem_componentsAfterDelete hH)).costOn c w
          else 0
        have hLHS : (∑ H ∈ P.stopLeaves.attach,
            (graphSearchOn cutAlg H.1
              (isConnectedSubset_of_mem_componentsAfterDelete
                (Eq.mp (congrArg (H.1 ∈ ·) hs) H.2))).costOn c w) =
            ∑ H ∈ componentsAfterDelete G U S, g H := by
          have h1 : (∑ H ∈ P.stopLeaves.attach,
              (graphSearchOn cutAlg H.1
                (isConnectedSubset_of_mem_componentsAfterDelete
                  (Eq.mp (congrArg (H.1 ∈ ·) hs) H.2))).costOn c w) =
              ∑ H ∈ P.stopLeaves.attach, g H.1 := by
            apply Finset.sum_congr rfl
            intro H _
            rcases H with ⟨Hval, hH2⟩
            have hHcomp : Hval ∈ componentsAfterDelete G U S := by rwa [hs] at hH2
            simp [g, hHcomp]
          rw [h1, Finset.sum_attach P.stopLeaves g, hs]
        rw [hLHS, ← Finset.sum_attach (componentsAfterDelete G U S) g]
        apply Finset.sum_le_sum
        intro H _
        simp only [g, H.2, ↓reduceDIte]
        have hlt : H.1.card < n := hN ▸ card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ H.2
        exact ih H.1.card hlt H.1 (isConnectedSubset_of_mem_componentsAfterDelete H.2) rfl
      have hUnotMem : U ∉ (componentsAfterDelete G U S).attach.biUnion (fun H =>
          graphSearchFamily cutAlg H.1
            (isConnectedSubset_of_mem_componentsAfterDelete H.2)) := by
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, not_exists]
        intro H hH hUinH
        have hUsubH := (mem_graphSearchFamily_spec cutAlg H
          (isConnectedSubset_of_mem_componentsAfterDelete hH) hUinH).1
        have hlt := card_lt_of_mem_componentsAfterDelete_nonempty
          ⟨hSne.choose, hSne.choose_spec, hSU hSne.choose_spec⟩ hH
        have hle := Finset.card_le_card hUsubH
        omega
      have hDisjFam : ((componentsAfterDelete G U S).attach :
          Set {H // H ∈ componentsAfterDelete G U S}).PairwiseDisjoint
          (fun H => graphSearchFamily cutAlg H.1
            (isConnectedSubset_of_mem_componentsAfterDelete H.2)) := by
        intro H₁ _ H₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro U' hU'₁ hU'₂
        obtain ⟨hsub₁, hconn₁, _⟩ := mem_graphSearchFamily_spec cutAlg H₁.1
          (isConnectedSubset_of_mem_componentsAfterDelete H₁.2) hU'₁
        obtain ⟨hsub₂, _, _⟩ := mem_graphSearchFamily_spec cutAlg H₂.1
          (isConnectedSubset_of_mem_componentsAfterDelete H₂.2) hU'₂
        obtain ⟨v, hv⟩ := hconn₁.nonempty
        have hne' : H₁.1 ≠ H₂.1 := fun h => hne (Subtype.ext h)
        exact Finset.disjoint_left.mp
          (pairwiseDisjoint_componentsAfterDelete G U S H₁.2 H₂.2 hne') (hsub₁ hv) (hsub₂ hv)
      rw [Finset.sum_insert hUnotMem, Finset.sum_biUnion hDisjFam,
        graphSearchSep_of_pos cutAlg hU hw]
      exact hgraft.trans (Nat.add_le_add_left hRecSum _)
    · rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]
      have hw0 : setWeight w U = 0 := Nat.eq_zero_of_not_pos hw
      rw [DecisionTreeOn.costOn_eq_zero_of_weight_zero c w _ hw0]
      exact Nat.zero_le _

/-- **Lemma `up_graphs` (`main.tex:670-675, 1045-1048`)**:
summing over all visited subgraphs `𝒢 ∈ graphSearchFamily` and integer levels
`k ∈ [w(A_𝒢) + 1, w(𝒢)]`, active subgraphs at each fixed level `k` are pairwise disjoint, so the
double sum is bounded by `∑_{k = 0}^{w(G)} c(S_{⌊k/2⌋}^*)`. -/
theorem graphSearch_up_graphs [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {w : V → ℕ}
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    (c : V → ℕ) (D : DecisionTree G) :
    ∑ U' ∈ graphSearchFamily cutAlg Finset.univ (isConnectedSubset_univ hG),
      ∑ k ∈ Finset.Icc (setWeight w (graphSearchSideA cutAlg U') + 1) (setWeight w U'),
        setCost c (levelSeparator D w (k / 2) ∩ U') ≤
      ∑ k ∈ Finset.range (totalWeight w + 1), setCost c (levelSeparator D w (k / 2)) := by
  let F := graphSearchFamily cutAlg Finset.univ (isConnectedSubset_univ hG)
  let lo : Finset V → ℕ := fun U' => setWeight w (graphSearchSideA cutAlg U') + 1
  have hSwap :
      (∑ U' ∈ F, ∑ k ∈ Finset.Icc (lo U') (setWeight w U'),
        setCost c (levelSeparator D w (k / 2) ∩ U')) =
      ∑ k ∈ Finset.range (totalWeight w + 1),
        ∑ U' ∈ F.filter (fun U' => lo U' ≤ k ∧ k ≤ setWeight w U'),
          setCost c (levelSeparator D w (k / 2) ∩ U') := by
    have hInner : ∀ U' ∈ F,
        (∑ k ∈ Finset.Icc (lo U') (setWeight w U'),
          setCost c (levelSeparator D w (k / 2) ∩ U')) =
        ∑ k ∈ Finset.range (totalWeight w + 1),
          if lo U' ≤ k ∧ k ≤ setWeight w U' then
            setCost c (levelSeparator D w (k / 2) ∩ U')
          else 0 := by
      intro U' _
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext k
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        have hle : setWeight w U' ≤ totalWeight w := setWeight_le_totalWeight w U'
        omega
      · intro _ _
        rfl
    rw [Finset.sum_congr rfl hInner, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_filter]
  rw [hSwap]
  apply Finset.sum_le_sum
  intro k _
  let Ak := F.filter (fun U' => lo U' ≤ k ∧ k ≤ setWeight w U')
  -- Subgraphs active at level `k` are pairwise disjoint
  have hDisjAk : (Ak : Set (Finset V)).PairwiseDisjoint
      (fun U' => levelSeparator D w (k / 2) ∩ U') := by
    intro U₁ hU₁ U₂ hU₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hU₁ hU₂
    have hDisjU : Disjoint U₁ U₂ := by
      by_contra hOverlap
      rcases graphSearchFamily_laminar cutAlg Finset.univ (isConnectedSubset_univ hG)
          hU₁.1 hU₂.1 hne hOverlap with ⟨H, hH, hU₂H⟩ | ⟨H, hH, hU₁H⟩
      · obtain ⟨_, hconn₁, hpos₁⟩ :=
          mem_graphSearchFamily_spec cutAlg Finset.univ (isConnectedSubset_univ hG) hU₁.1
        rw [graphSearchSep_of_pos cutAlg hconn₁ hpos₁] at hH
        let cut₁ := (cutAlg U₁ hconn₁ hpos₁).orient
        have hH' : H ∈ componentsAfterDelete G U₁ cut₁.sep := by
          rwa [VertexCutOn.sep_orient]
        have hHleA : setWeight w H ≤ setWeight w cut₁.sideA := by
          rcases cut₁.component_subset_sideA_or_sideB hH' with hsubA | hsubB
          · exact setWeight_mono w hsubA
          · exact (setWeight_mono w hsubB).trans (VertexCutOn.sideB_le_sideA_orient _)
        have hU₂leA : setWeight w U₂ ≤ setWeight w cut₁.sideA :=
          (setWeight_mono w hU₂H).trans hHleA
        have hsideA : graphSearchSideA cutAlg U₁ = cut₁.sideA :=
          graphSearchSideA_of_pos cutAlg hconn₁ hpos₁
        have h1 : setWeight w cut₁.sideA + 1 ≤ k := by simpa only [lo, hsideA] using hU₁.2.1
        have h2 : k ≤ setWeight w U₂ := hU₂.2.2
        omega
      · obtain ⟨_, hconn₂, hpos₂⟩ :=
          mem_graphSearchFamily_spec cutAlg Finset.univ (isConnectedSubset_univ hG) hU₂.1
        rw [graphSearchSep_of_pos cutAlg hconn₂ hpos₂] at hH
        let cut₂ := (cutAlg U₂ hconn₂ hpos₂).orient
        have hH' : H ∈ componentsAfterDelete G U₂ cut₂.sep := by
          rwa [VertexCutOn.sep_orient]
        have hHleA : setWeight w H ≤ setWeight w cut₂.sideA := by
          rcases cut₂.component_subset_sideA_or_sideB hH' with hsubA | hsubB
          · exact setWeight_mono w hsubA
          · exact (setWeight_mono w hsubB).trans (VertexCutOn.sideB_le_sideA_orient _)
        have hU₁leA : setWeight w U₁ ≤ setWeight w cut₂.sideA :=
          (setWeight_mono w hU₁H).trans hHleA
        have hsideA : graphSearchSideA cutAlg U₂ = cut₂.sideA :=
          graphSearchSideA_of_pos cutAlg hconn₂ hpos₂
        have h1 : setWeight w cut₂.sideA + 1 ≤ k := by simpa only [lo, hsideA] using hU₂.2.1
        have h2 : k ≤ setWeight w U₁ := hU₁.2.2
        omega
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisjU
  rw [← setCost_biUnion c hDisjAk]
  apply setCost_mono c
  intro v hv
  rw [Finset.mem_biUnion] at hv
  obtain ⟨U', _, hvU'⟩ := hv
  exact (Finset.mem_inter.mp hvU').1

/-- **Section 4 Main Theorem (`main.tex:607-609`)**:
If `cutAlg` achieves approximation ratio `f ≥ 0` for the Min-Ratio Vertex Cut Problem on every
connected positive-weight induced subgraph of `G`, then Algorithm 2 (`graphSearch cutAlg hG`)
computes a decision tree `D` satisfying:
1. `(cost G c w D : ℝ) ≤ (12 + 4 * Real.sqrt 5) * f * (optCost G c w : ℝ)`, and
2. `graphSearchOracleCalls cutAlg hG ≤ Fintype.card V` (so Algorithm 2 runs in polynomial time
   whenever `cutAlg` runs in polynomial time). -/
theorem graphSearch_approx_theorem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (c w : V → ℕ)
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    {f : ℝ} (hf : 0 ≤ f)
    (hApprox : ∀ (U : Finset V) (hU : IsConnectedSubset G U) (hw : 0 < setWeight w U),
      vertexCutRatio c (cutAlg U hU hw) ≤ f * optMinRatioVertexCutOn G U c w) :
    (cost G c w (graphSearch cutAlg hG) : ℝ) ≤
      (12 + 4 * Real.sqrt 5) * f * (optCost G c w : ℝ) ∧
    graphSearchOracleCalls cutAlg hG ≤ Fintype.card V := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Dopt, hDopt⟩ := exists_optDecisionTree (G := G) hG c w
    let F := graphSearchFamily cutAlg Finset.univ (isConnectedSubset_univ hG)
    have hLamPos : 0 < lambdaConst := lambdaConst_pos
    have hCostLe : (cost G c w (graphSearch cutAlg hG) : ℝ) ≤
        ∑ U' ∈ F, (setWeight w U' : ℝ) * (setCost c (graphSearchSep cutAlg U') : ℝ) := by
      have hnat := graphSearchOn_costOn_le cutAlg c Finset.univ (isConnectedSubset_univ hG)
      have hcast : ((graphSearchOn cutAlg Finset.univ (isConnectedSubset_univ hG)).costOn c w : ℝ) ≤
          ((∑ U' ∈ F, setWeight w U' * setCost c (graphSearchSep cutAlg U') : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [graphSearch, cost_eq_costOn, Nat.cast_sum, Nat.cast_mul] using hcast
    have hEachTerm : ∀ U' ∈ F,
        (setWeight w U' : ℝ) * (setCost c (graphSearchSep cutAlg U') : ℝ) ≤
        lambdaConst * f *
          ∑ k ∈ Finset.Icc (setWeight w (graphSearchSideA cutAlg U') + 1) (setWeight w U'),
            (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ) := by
      intro U' hU'
      obtain ⟨_, hconn, hpos⟩ :=
        mem_graphSearchFamily_spec cutAlg Finset.univ (isConnectedSubset_univ hG) hU'
      rw [graphSearchSep_of_pos cutAlg hconn hpos, graphSearchSideA_of_pos cutAlg hconn hpos]
      let cut := (cutAlg U' hconn hpos).orient
      have hsepEq : (cutAlg U' hconn hpos).sep = cut.sep := (VertexCutOn.sep_orient _).symm
      rw [hsepEq]
      let Sstar := levelSeparator Dopt w (setWeight w U' / 2) ∩ U'
      have hRatio1 : vertexCutRatio c cut ≤ f * optMinRatioVertexCutOn G U' c w := by
        rw [vertexCutRatio_orient]
        exact hApprox U' hconn hpos
      have hRatio2 : optMinRatioVertexCutOn G U' c w ≤
          lambdaConst * (setCost c Sstar : ℝ) / (setWeight w U' : ℝ) ^ 2 :=
        optMinRatioVertexCutOn_le_lambda Dopt c w hpos
      have hRatio : vertexCutRatio c cut ≤
          f * (lambdaConst * (setCost c Sstar : ℝ) / (setWeight w U' : ℝ) ^ 2) :=
        hRatio1.trans (mul_le_mul_of_nonneg_left hRatio2 hf)
      have hWpos : (0 : ℝ) < (setWeight w U' : ℝ) := Nat.cast_pos.mpr hpos
      have hApos : (0 : ℝ) < (setWeight w (cut.sideA ∪ cut.sep) : ℝ) := Nat.cast_pos.mpr cut.pos_A
      have hBpos : (0 : ℝ) < (setWeight w (cut.sideB ∪ cut.sep) : ℝ) := Nat.cast_pos.mpr cut.pos_B
      have hAS_le_U : (setWeight w (cut.sideA ∪ cut.sep) : ℝ) ≤ (setWeight w U' : ℝ) := by
        apply Nat.cast_le.mpr
        exact setWeight_mono w (Finset.union_subset cut.sideA_subset cut.sep_subset)
      have hStep1 : (setWeight w U' : ℝ) * (setCost c cut.sep : ℝ) ≤
          lambdaConst * f *
            ((setWeight w (cut.sideA ∪ cut.sep) : ℝ) * (setWeight w (cut.sideB ∪ cut.sep) : ℝ) /
              (setWeight w U' : ℝ)) * (setCost c Sstar : ℝ) := by
        rw [vertexCutRatio_eq] at hRatio
        have hmul := mul_le_mul_of_nonneg_right hRatio
          (show 0 ≤ (setWeight w (cut.sideA ∪ cut.sep) : ℝ) *
            (setWeight w (cut.sideB ∪ cut.sep) : ℝ) * (setWeight w U' : ℝ) by positivity)
        have hL : (setCost c cut.sep : ℝ) /
            ((setWeight w (cut.sideA ∪ cut.sep) : ℝ) * (setWeight w (cut.sideB ∪ cut.sep) : ℝ)) *
            ((setWeight w (cut.sideA ∪ cut.sep) : ℝ) * (setWeight w (cut.sideB ∪ cut.sep) : ℝ) *
              (setWeight w U' : ℝ)) =
            (setWeight w U' : ℝ) * (setCost c cut.sep : ℝ) := by
          field_simp [hApos.ne', hBpos.ne']
        have hR : f * (lambdaConst * (setCost c Sstar : ℝ) / (setWeight w U' : ℝ) ^ 2) *
            ((setWeight w (cut.sideA ∪ cut.sep) : ℝ) * (setWeight w (cut.sideB ∪ cut.sep) : ℝ) *
              (setWeight w U' : ℝ)) =
            lambdaConst * f *
              ((setWeight w (cut.sideA ∪ cut.sep) : ℝ) * (setWeight w (cut.sideB ∪ cut.sep) : ℝ) /
                (setWeight w U' : ℝ)) * (setCost c Sstar : ℝ) := by
          field_simp [hWpos.ne']
        linarith
      have hStep2 :
          (setWeight w (cut.sideA ∪ cut.sep) : ℝ) * (setWeight w (cut.sideB ∪ cut.sep) : ℝ) /
            (setWeight w U' : ℝ) ≤ (setWeight w (cut.sideB ∪ cut.sep) : ℝ) := by
        rw [div_le_iff₀ hWpos, mul_comm (setWeight w (cut.sideB ∪ cut.sep) : ℝ)]
        exact mul_le_mul_of_nonneg_right hAS_le_U hBpos.le
      have hWtBS : setWeight w (cut.sideB ∪ cut.sep) = setWeight w U' - setWeight w cut.sideA := by
        have hsum := cut.weight_sideA_add_sideB_union_sep
        omega
      have hSplitNat := splitting_bound_nat Dopt c w U' (setWeight w cut.sideA)
      rw [← hWtBS] at hSplitNat
      have hSplit :
          (setWeight w (cut.sideB ∪ cut.sep) : ℝ) * (setCost c Sstar : ℝ) ≤
          ∑ k ∈ Finset.Icc (setWeight w cut.sideA + 1) (setWeight w U'),
            (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ) := by
        have hcast : ((setWeight w (cut.sideB ∪ cut.sep) * setCost c Sstar : ℕ) : ℝ) ≤
            ((∑ k ∈ Finset.Icc (setWeight w cut.sideA + 1) (setWeight w U'),
              setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℕ) : ℝ) :=
          Nat.cast_le.mpr hSplitNat
        simpa only [Nat.cast_mul, Nat.cast_sum] using hcast
      calc (setWeight w U' : ℝ) * (setCost c cut.sep : ℝ)
          ≤ lambdaConst * f *
              ((setWeight w (cut.sideA ∪ cut.sep) : ℝ) * (setWeight w (cut.sideB ∪ cut.sep) : ℝ) /
                (setWeight w U' : ℝ)) * (setCost c Sstar : ℝ) := hStep1
        _ ≤ lambdaConst * f * (setWeight w (cut.sideB ∪ cut.sep) : ℝ) * (setCost c Sstar : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hStep2 (by positivity))
              (Nat.cast_nonneg _)
        _ = lambdaConst * f *
              ((setWeight w (cut.sideB ∪ cut.sep) : ℝ) * (setCost c Sstar : ℝ)) := by
            ring
        _ ≤ lambdaConst * f *
              ∑ k ∈ Finset.Icc (setWeight w cut.sideA + 1) (setWeight w U'),
                (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ) :=
            mul_le_mul_of_nonneg_left hSplit (by positivity)
    have hUpGraphs :
        (∑ U' ∈ F, ∑ k ∈ Finset.Icc (setWeight w (graphSearchSideA cutAlg U') + 1) (setWeight w U'),
          (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ)) ≤
        ∑ k ∈ Finset.range (totalWeight w + 1),
          (setCost c (levelSeparator Dopt w (k / 2)) : ℝ) := by
      have hnat := graphSearch_up_graphs hG cutAlg c Dopt
      have hcast : ((∑ U' ∈ F,
          ∑ k ∈ Finset.Icc (setWeight w (graphSearchSideA cutAlg U') + 1) (setWeight w U'),
            setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℕ) : ℝ) ≤
          ((∑ k ∈ Finset.range (totalWeight w + 1),
            setCost c (levelSeparator Dopt w (k / 2)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_sum] using hcast
    have hLbOpt :
        (∑ k ∈ Finset.range (totalWeight w + 1),
          (setCost c (levelSeparator Dopt w (k / 2)) : ℝ)) ≤
        2 * (optCost G c w : ℝ) := by
      have hnat := sum_levelSeparator_half_le_two_mul_optCost c w hDopt
      have hcast : ((∑ k ∈ Finset.range (totalWeight w + 1),
          setCost c (levelSeparator Dopt w (k / 2)) : ℕ) : ℝ) ≤
          ((2 * optCost G c w : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hcast
    have hLamF_nn : 0 ≤ lambdaConst * f := by positivity
    calc (cost G c w (graphSearch cutAlg hG) : ℝ)
        ≤ ∑ U' ∈ F, (setWeight w U' : ℝ) * (setCost c (graphSearchSep cutAlg U') : ℝ) := hCostLe
      _ ≤ ∑ U' ∈ F, lambdaConst * f *
            ∑ k ∈ Finset.Icc (setWeight w (graphSearchSideA cutAlg U') + 1) (setWeight w U'),
              (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ) :=
          Finset.sum_le_sum hEachTerm
      _ = lambdaConst * f *
            ∑ U' ∈ F, ∑ k ∈ Finset.Icc (setWeight w (graphSearchSideA cutAlg U') + 1)
              (setWeight w U'), (setCost c (levelSeparator Dopt w (k / 2) ∩ U') : ℝ) :=
          (Finset.mul_sum ..).symm
      _ ≤ lambdaConst * f *
            ∑ k ∈ Finset.range (totalWeight w + 1),
              (setCost c (levelSeparator Dopt w (k / 2)) : ℝ) :=
          mul_le_mul_of_nonneg_left hUpGraphs hLamF_nn
      _ ≤ lambdaConst * f * (2 * (optCost G c w : ℝ)) :=
          mul_le_mul_of_nonneg_left hLbOpt hLamF_nn
      _ = (2 * lambdaConst) * f * (optCost G c w : ℝ) := by ring
      _ = (12 + 4 * Real.sqrt 5) * f * (optCost G c w : ℝ) := by rw [two_mul_lambdaConst]
  · simpa only [graphSearchOracleCalls, Finset.card_univ] using
      graphSearchOracleCallsOn_le cutAlg Finset.univ (isConnectedSubset_univ hG)

/-- **Section 4 `O(√(log n))` Corollary (`main.tex:605-606`)**:
combining `graphSearch_approx_theorem` with any `C · √(log n)`-approximation oracle for Min-Ratio
Vertex Cut (such as Feige–Hajiaghayi–Lee 2008, quoted as Theorem `approxmrvc`, `main.tex:596-603`)
yields a `(12 + 4√5) · C · √(log n)`-approximation for the Graph Search Problem. -/
theorem graphSearch_sqrt_log_corollary [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (c w : V → ℕ)
    (cutAlg : ∀ (U : Finset V), IsConnectedSubset G U → 0 < setWeight w U → VertexCutOn G U w)
    {C : ℝ} (hC : 0 ≤ C)
    (hApprox : ∀ (U : Finset V) (hU : IsConnectedSubset G U) (hw : 0 < setWeight w U),
      vertexCutRatio c (cutAlg U hU hw) ≤
        C * Real.sqrt (Real.log (Fintype.card V : ℝ)) * optMinRatioVertexCutOn G U c w) :
    (cost G c w (graphSearch cutAlg hG) : ℝ) ≤
      (12 + 4 * Real.sqrt 5) * (C * Real.sqrt (Real.log (Fintype.card V : ℝ))) *
        (optCost G c w : ℝ) ∧
    graphSearchOracleCalls cutAlg hG ≤ Fintype.card V :=
  graphSearch_approx_theorem G hG c w cutAlg (mul_nonneg hC (Real.sqrt_nonneg _)) hApprox

end GeneralGraphAlgorithm

section NonVacuityWitness

/-- Concrete 4-cycle graph `C_4` (`0 — 1 — 2 — 3 — 0`) on `Fin 4` (connected and non-acyclic). -/
private def cycle4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1) % 4 = v.1 ∨ (v.1 + 1) % 4 = u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

private theorem cycle4Graph_connected : cycle4Graph.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ x : Fin 4, cycle4Graph.Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (Or.inl rfl)
    · exact (SimpleGraph.Adj.reachable (Or.inl rfl : cycle4Graph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (Or.inl rfl : cycle4Graph.Adj 1 2))
    · exact SimpleGraph.Adj.reachable (Or.inr rfl : cycle4Graph.Adj 0 3)
  exact (h0 u).symm.trans (h0 v)

/-- Joint non-vacuity witness for `graphSearch_approx_theorem` on the non-degenerate 4-cycle `C_4`
with positive non-uniform costs and weights and an exact (`f = 1`) Min-Ratio Vertex Cut oracle. -/
theorem graphSearch_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 4)) (hG : G.Connected) (c w : Fin 4 → ℕ)
      (cutAlg : ∀ (U : Finset (Fin 4)), IsConnectedSubset G U → 0 < setWeight w U →
        VertexCutOn G U w),
      (∀ v, 0 < c v ∧ 0 < w v) ∧ c 0 ≠ c 1 ∧ w 0 ≠ w 1 ∧
      (∀ U hU hw, vertexCutRatio c (cutAlg U hU hw) ≤ 1 * optMinRatioVertexCutOn G U c w) ∧
      (cost G c w (graphSearch cutAlg hG) : ℝ) ≤
        (12 + 4 * Real.sqrt 5) * (optCost G c w : ℝ) ∧
      graphSearchOracleCalls cutAlg hG ≤ 4 ∧
      0 < optCost G c w := by
  let c : Fin 4 → ℕ := fun i => match i.1 with | 0 => 2 | 1 => 5 | 2 => 3 | _ => 4
  let w : Fin 4 → ℕ := fun i => match i.1 with | 0 => 3 | 1 => 1 | 2 => 4 | _ => 2
  let cutAlg : ∀ (U : Finset (Fin 4)), IsConnectedSubset cycle4Graph U → 0 < setWeight w U →
      VertexCutOn cycle4Graph U w :=
    fun U _ hw => (exists_optMinRatioVertexCutOn (G := cycle4Graph) (U := U) (w := w) c hw).choose
  have hApprox : ∀ (U : Finset (Fin 4)) (hU : IsConnectedSubset cycle4Graph U)
      (hw : 0 < setWeight w U),
      vertexCutRatio c (cutAlg U hU hw) ≤ 1 * optMinRatioVertexCutOn cycle4Graph U c w := by
    intro U hU hw
    rw [one_mul]
    exact le_of_eq
      (exists_optMinRatioVertexCutOn (G := cycle4Graph) (U := U) (w := w) c hw).choose_spec
  have hMain := graphSearch_approx_theorem cycle4Graph cycle4Graph_connected c w cutAlg
    zero_le_one hApprox
  refine ⟨cycle4Graph, cycle4Graph_connected, c, w, cutAlg, ?_, by decide, by decide, hApprox,
    by simpa only [mul_one] using hMain.1, by simpa only [Fintype.card_fin] using hMain.2, ?_⟩
  · intro v
    fin_cases v <;> decide
  · obtain ⟨D, hD⟩ := exists_optDecisionTree (G := cycle4Graph) cycle4Graph_connected c w
    rw [← hD, cost_eq_sum_candidateSet]
    have h0 : 0 < setWeight w (D.candidateSet 0) * c 0 := by
      have hmem : (0 : Fin 4) ∈ D.candidateSet 0 := D.self_mem_candidateSet (Finset.mem_univ 0)
      have hw0 : 3 ≤ setWeight w (D.candidateSet 0) := by
        have hsub : ({0} : Finset (Fin 4)) ⊆ D.candidateSet 0 :=
          Finset.singleton_subset_iff.mpr hmem
        have := setWeight_mono w hsub
        rw [setWeight_singleton] at this
        exact this
      have hc0 : c 0 = 2 := rfl
      rw [hc0]
      omega
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_univ 0, h0⟩

end NonVacuityWitness

end Papers.arxiv_2511_06564
