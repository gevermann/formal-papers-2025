module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleams Barra, "A Unified Approach to Total
   Vertex Irregularity Strength", arXiv:2506.17922, https://arxiv.org/abs/2506.17922. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17922.TwoRegularCycles
import Mathlib.Tactic.FinCases

/-!
# Total Vertex Irregularity Strength of Simple $2$-Regular Graphs

Exact evaluation $\mathrm{tvs}(G) = \lceil (|V(G)| + 2) / 3 \rceil = (|V(G)| + 4) / 3$ for every
finite simple $2$-regular graph $G$ (including the empty graph and single-cycle graphs),
corresponding to Section 3.5 of Aleams Barra, *A Unified Approach to Total Vertex Irregularity
Strength* (`arXiv:2506.17922`), formalized in Lean with standard Lean axioms.

## Main declarations

- **Greedy allocation and halving-capacity helpers**:
  `Papers.arxiv_2506_17922.exists_greedy_bounded_sum`,
  `Papers.arxiv_2506_17922.odd_count_mul_three_le_sum`,
  `Papers.arxiv_2506_17922.sum_le_two_mul_sum_div_two_add_odd_count`,
  `Papers.arxiv_2506_17922.le_sum_div_two_of_sum_eq`.
- **Cycle prefix sums and split-index selection**:
  `Papers.arxiv_2506_17922.cyclePrefixSum`,
  `Papers.arxiv_2506_17922.cyclePrefixSum_succ`,
  `Papers.arxiv_2506_17922.cyclePrefixSum_full`,
  `Papers.arxiv_2506_17922.exists_split_prefix_lt`.
- **Main theorem and boundary witness**:
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_of_isRegularOfDegree_two`,
  `Papers.arxiv_2506_17922.totalVertexIrregularityStrength_of_isRegularOfDegree_two_nat`,
  `Papers.arxiv_2506_17922.no_pos_prefix_cycle_sum_le_six_six`,
  `Papers.arxiv_2506_17922.disjointUnion_cycleSix_six_counterexample`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex`, Section 3.5
(lines 667–703): Theorem 3.9 for simple $2$-regular graphs, realizing the global
$\{1, s\}$-edge-labeling bucket partition $(V_2, V_{s+1}, V_{2s})$ across sorted cycle components
$3 \le L_0 \le L_1 \le \cdots \le L_{m-1}$ for $m \ge 2$ and reducing $m = 1$ to $C_n$.

## Formalization Notes

- **Prefix bound `k ≥ 1` and index typo `C_{k+1}` vs. `C_{k+2}` (lines 685–695)**:
  The proof text in lines 685–695 asserts the existence of a positive integer `k ≥ 1` with
  `∑_{i=1}^k |V(C_i)| ≤ s`, which fails whenever `|V(C_1)| > s` (for example on `C_5 ⊔ C_5`
  with `s = 4` or `C_6 ⊔ C_6` with `s = 5`, witnessed by
  `no_pos_prefix_cycle_sum_le_six_six`). In addition, line 689 writes `C_{k+1}` where `C_{k+2}` is
  meant when `|V(C_{k+1})| = a + 1`. Allowing `k = 0` and splitting the overflow onto `C_{k+2}`
  proves Theorem 3.9 cleanly for all finite $2$-regular simple graphs.
-/

@[expose] public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2506_17922

/-! ### 1. Single-Component Isomorphism and Greedy Sum-Allocation Helpers -/

private def disjointUnionFinOneIso {W : Type*} (G : Fin 1 → SimpleGraph W) :
    SimpleGraph.disjointUnion G ≃g G 0 where
  toFun x := x.2
  invFun y := ⟨0, y⟩
  left_inv x := by
    rcases x with ⟨i, y⟩
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact (SimpleGraph.disjointUnion_adj_mk_mk G 0 u v).symm

/-- Greedy bounded allocation: for any capacity vector `c : Fin t → ℕ` and target total
`T ≤ ∑ j, c j`, there exists `b : Fin t → ℕ` with `b j ≤ c j`, `∑ j, b j = T`, and `1 ≤ b 0`
whenever `0 < t`, `1 ≤ T`, and `1 ≤ c 0`. -/
theorem exists_greedy_bounded_sum :
    ∀ (t : ℕ) (c : Fin t → ℕ) (T : ℕ), T ≤ ∑ j : Fin t, c j →
      ∃ b : Fin t → ℕ,
        (∀ j, b j ≤ c j) ∧
        (∑ j, b j = T) ∧
        (∀ ht : 0 < t, 1 ≤ T → 1 ≤ c ⟨0, ht⟩ → 1 ≤ b ⟨0, ht⟩)
  | 0, c, T, hT => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hT
      obtain rfl : T = 0 := by omega
      exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, by simp, fun ht ↦ by omega⟩
  | t + 1, c, T, hT => by
      rw [Fin.sum_univ_succ] at hT
      let b₀ : ℕ := min T (c 0)
      have hb₀_le_T : b₀ ≤ T := Nat.min_le_left _ _
      have hb₀_le_c : b₀ ≤ c 0 := Nat.min_le_right _ _
      have hrem : T - b₀ ≤ ∑ j : Fin t, c j.succ := by omega
      obtain ⟨b', hb'_le, hb'_sum, _⟩ :=
        exists_greedy_bounded_sum t (fun j ↦ c j.succ) (T - b₀) hrem
      refine ⟨Fin.cons b₀ b', ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · simpa using hb₀_le_c
        · intro i
          simpa using hb'_le i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hb'_sum]
        omega
      · intro ht hT1 hc0
        have h0 : (⟨0, ht⟩ : Fin (t + 1)) = 0 := rfl
        rw [h0, Fin.cons_zero]
        rw [h0] at hc0
        dsimp only [b₀]
        omega

/-- If every odd entry of `M : Fin t → ℕ` is at least `3`, then three times the number of odd
entries is at most `∑ j, M j`. -/
theorem odd_count_mul_three_le_sum {t : ℕ} (M : Fin t → ℕ)
    (hodd : ∀ j, M j % 2 = 1 → 3 ≤ M j) :
    3 * #{j : Fin t | M j % 2 = 1} ≤ ∑ j, M j := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin t))
    (fun j ↦ M j % 2 = 1)]
  have h1 : 3 * #{j : Fin t | M j % 2 = 1} ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ M j % 2 = 1), M j := by
    calc
      3 * #{j : Fin t | M j % 2 = 1}
        = ∑ _j ∈ Finset.univ.filter (fun j : Fin t ↦ M j % 2 = 1), 3 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ M j % 2 = 1), M j :=
          Finset.sum_le_sum fun j hj ↦ hodd j (Finset.mem_filter.mp hj).2
  omega

/-- Every vector `M : Fin t → ℕ` satisfies `∑ j, M j ≤ 2 * (∑ j, M j / 2) + #{j | M j % 2 = 1}`.
-/
theorem sum_le_two_mul_sum_div_two_add_odd_count {t : ℕ} (M : Fin t → ℕ) :
    ∑ j, M j ≤ 2 * (∑ j, M j / 2) + #{j : Fin t | M j % 2 = 1} := by
  have hcard : #{j : Fin t | M j % 2 = 1} =
      ∑ j : Fin t, (if M j % 2 = 1 then 1 else 0) := by
    rw [Finset.card_filter]
  rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdiv := Nat.div_add_mod (M j) 2
  have hmod : M j % 2 < 2 := Nat.mod_lt _ (by omega)
  split_ifs <;> omega

/-- Capacity bound on halving sums: if every odd entry of `M : Fin t → ℕ` is at least `3`,
`∑ j, M j = 2 * B' + W'`, and `B' ≤ W' + 1`, then `B' ≤ ∑ j, M j / 2`. -/
theorem le_sum_div_two_of_sum_eq {t : ℕ} (M : Fin t → ℕ) {B' W' : ℕ}
    (hodd : ∀ j, M j % 2 = 1 → 3 ≤ M j) (hsum : ∑ j, M j = 2 * B' + W')
    (hBW : B' ≤ W' + 1) :
    B' ≤ ∑ j, M j / 2 := by
  have h1 : 3 * #{j : Fin t | M j % 2 = 1} ≤ 2 * B' + W' := by
    rw [← hsum]
    exact odd_count_mul_three_le_sum M hodd
  have h2 : 2 * B' + W' ≤ 2 * (∑ j, M j / 2) + #{j : Fin t | M j % 2 = 1} := by
    rw [← hsum]
    exact sum_le_two_mul_sum_div_two_add_odd_count M
  omega

/-! ### 2. Cycle Prefix Sums and Split-Index Selection -/

/-- Sum of the first `k` entries `L i` (`i.val < k`) of `L : Fin m → ℕ`. -/
def cyclePrefixSum {m : ℕ} (L : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin m, if i.val < k then L i else 0

lemma cyclePrefixSum_def {m : ℕ} (L : Fin m → ℕ) (k : ℕ) :
    cyclePrefixSum L k = ∑ i : Fin m, if i.val < k then L i else 0 := rfl

@[simp]
lemma cyclePrefixSum_zero {m : ℕ} (L : Fin m → ℕ) : cyclePrefixSum L 0 = 0 := by
  simp [cyclePrefixSum_def]

lemma cyclePrefixSum_succ {m : ℕ} (L : Fin m → ℕ) {k : ℕ} (hk : k < m) :
    cyclePrefixSum L (k + 1) = cyclePrefixSum L k + L ⟨k, hk⟩ := by
  rw [cyclePrefixSum_def, cyclePrefixSum_def]
  have hsplit : (∑ i : Fin m, if i.val < k + 1 then L i else 0) =
      (∑ i : Fin m, if i.val < k then L i else 0) +
        ∑ i : Fin m, if i.val = k then L i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega
  rw [hsplit]
  congr 1
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro i _ hne
    have hne' : i.val ≠ k := fun hv ↦ hne (Fin.ext hv)
    simp [hne']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

@[simp]
lemma cyclePrefixSum_full {m : ℕ} (L : Fin m → ℕ) :
    cyclePrefixSum L m = ∑ i : Fin m, L i := by
  rw [cyclePrefixSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.val < m := i.isLt
  split_ifs
  rfl

lemma cyclePrefixSum_mono {m : ℕ} (L : Fin m → ℕ) {a b : ℕ} (hab : a ≤ b) :
    cyclePrefixSum L a ≤ cyclePrefixSum L b := by
  rw [cyclePrefixSum_def, cyclePrefixSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs <;> omega

lemma cyclePrefixSum_pos_of_pos {m : ℕ} {L : Fin m → ℕ} (hL : ∀ i, 3 ≤ L i) {k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    3 ≤ cyclePrefixSum L k := by
  have hm0 : 0 < m := by omega
  have h1 : 3 ≤ cyclePrefixSum L 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, cyclePrefixSum_succ L hm0, cyclePrefixSum_zero, zero_add]
    exact hL ⟨0, hm0⟩
  exact h1.trans (cyclePrefixSum_mono L hk1)

/-- Whenever `U < ∑ i, L i`, there is a minimal split index `k < m` where the prefix sum up to
`k` is at most `U` and adding `L k` strictly exceeds `U`. -/
theorem exists_split_prefix_lt {m : ℕ} (L : Fin m → ℕ) {U : ℕ} (hU : U < ∑ i : Fin m, L i) :
    ∃ (k : ℕ) (hk : k < m), cyclePrefixSum L k ≤ U ∧ U < cyclePrefixSum L k + L ⟨k, hk⟩ := by
  classical
  have hEx : ∃ k : ℕ, k ≤ m ∧ U < cyclePrefixSum L k := ⟨m, le_rfl, by rwa [cyclePrefixSum_full]⟩
  let k₀ : ℕ := Nat.find hEx
  have hk₀_spec : k₀ ≤ m ∧ U < cyclePrefixSum L k₀ := Nat.find_spec hEx
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hk₀_eq : k₀ = 0 := by omega
    have hlt := hk₀_spec.2
    rw [hk₀_eq, cyclePrefixSum_zero] at hlt
    omega
  let k : ℕ := k₀ - 1
  have hk : k < m := by omega
  have hk_lt : k < k₀ := by omega
  have hnot := Nat.find_min hEx hk_lt
  have hprev : cyclePrefixSum L k ≤ U := by
    by_contra hgt
    exact hnot ⟨by omega, by omega⟩
  have hnext : U < cyclePrefixSum L k + L ⟨k, hk⟩ := by
    have heq : k + 1 = k₀ := by omega
    rw [← cyclePrefixSum_succ L hk, heq]
    exact hk₀_spec.2
  exact ⟨k, hk, hprev, hnext⟩

/-! ### 3. Realizing the $\{1, s\}$-Triple on Sorted Cycle Lengths ($m \ge 2$) -/

private lemma sum_dite_ge_eq_sum {m k : ℕ} (hk : k ≤ m) (f : Fin (m - k) → ℕ) :
    (∑ i : Fin m, if h : k ≤ i.val then f ⟨i.val - k, by omega⟩ else 0) =
      ∑ j : Fin (m - k), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) (fun i ↦ k ≤ i.val)]
  have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ k ≤ i.val),
      if h : k ≤ i.val then f ⟨i.val - k, by omega⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnot : ¬ k ≤ i.val := (Finset.mem_filter.mp hi).2
    split_ifs
    rfl
  rw [hzero, add_zero]
  refine Finset.sum_bij
      (fun i hi ↦ ⟨i.val - k, by
        have := (Finset.mem_filter.mp hi).2
        have := i.isLt
        omega⟩) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : k ≤ i₁.val := (Finset.mem_filter.mp hi₁).2
    have h2 : k ≤ i₂.val := (Finset.mem_filter.mp hi₂).2
    have hv := congrArg Fin.val heq
    dsimp only at hv
    exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨k + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
    exact Fin.ext (by simp)
  · intro i hi
    have h1 : k ≤ i.val := (Finset.mem_filter.mp hi).2
    split_ifs
    rfl

private lemma sum_tail_add_cyclePrefixSum {m k : ℕ} (hk : k ≤ m) (L : Fin m → ℕ) :
    cyclePrefixSum L k + ∑ j : Fin (m - k), L ⟨k + j.val, by omega⟩ = ∑ i : Fin m, L i := by
  have htail : (∑ j : Fin (m - k), L ⟨k + j.val, by omega⟩) =
      ∑ i : Fin m, if k ≤ i.val then L i else 0 := by
    rw [← sum_dite_ge_eq_sum hk (fun j ↦ L ⟨k + j.val, by omega⟩)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · have : (⟨k + (i.val - k), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      rw [this]
    · rfl
  rw [htail, cyclePrefixSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> omega

private lemma sum_ite_eq_single_nat {m k : ℕ} (hk : k < m) (c : Fin m → ℕ) :
    (∑ i : Fin m, if i.val = k then c i else 0) = c ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro i _ hne
    have hne' : i.val ≠ k := fun hv ↦ hne (Fin.ext hv)
    simp [hne']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma sum_w_of_sum_u_b {m n s : ℕ} {L u b w : Fin m → ℕ}
    (hn : ∑ i, L i = n) (h2sn : 2 * s ≤ n) (hs : 1 ≤ s)
    (hsum : ∀ i, u i + 2 * b i + w i = L i)
    (hu : ∑ i, u i = if s % 2 = 0 then s - 1 else s)
    (hb : ∑ i, 2 * b i = if s % 2 = 0 then s else s - 1) :
    ∑ i, w i = n + 1 - 2 * s := by
  have htot : (∑ i, u i) + (∑ i, 2 * b i) + (∑ i, w i) = n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hn]
    exact Finset.sum_congr rfl fun i _ ↦ hsum i
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · simp only [h, ↓reduceIte] at hu hb
    omega
  · have hne : s % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hu hb
    omega

private lemma exists_triple_of_sorted_cycles {m : ℕ} (hm : 2 ≤ m) {L : Fin m → ℕ}
    (hL : ∀ i, 3 ≤ L i) (hmono : Monotone L) :
    let n := ∑ i : Fin m, L i
    let s := (n + 4) / 3
    ∃ u b w : Fin m → ℕ,
      (∀ i, u i + 2 * b i + w i = L i) ∧
      (∀ i, (b i = 0 ∧ (u i = L i ∨ w i = L i)) ∨ 1 ≤ b i) ∧
      ∑ i, u i = (if s % 2 = 0 then s - 1 else s) ∧
      ∑ i, 2 * b i = (if s % 2 = 0 then s else s - 1) ∧
      ∑ i, w i = n + 1 - 2 * s := by
  intro n s
  have hn6 : 6 ≤ n := by
    have h3m : ∑ _ : Fin m, 3 ≤ ∑ i : Fin m, L i := Finset.sum_le_sum fun i _ ↦ hL i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3m
    have hm3 : 6 ≤ m * 3 := by omega
    omega
  have hdiv := Nat.div_add_mod (n + 4) 3
  have hmod : (n + 4) % 3 < 3 := Nat.mod_lt _ (by omega)
  change 3 * s + (n + 4) % 3 = n + 4 at hdiv
  have hs3 : 3 ≤ s := by omega
  have h2sn : 2 * s ≤ n := by omega
  let U : ℕ := if s % 2 = 0 then s - 1 else s
  let B : ℕ := s / 2
  let W : ℕ := n + 1 - 2 * s
  have h2B : 2 * B = if s % 2 = 0 then s else s - 1 := by
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · simp only [B, h, ↓reduceIte]; omega
    · have hne : s % 2 ≠ 0 := by omega
      simp only [B, hne, ↓reduceIte]; omega
  have hUB : U + 2 * B = 2 * s - 1 := by
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · simp only [U, h2B, h, ↓reduceIte]; omega
    · have hne : s % 2 ≠ 0 := by omega
      simp only [U, h2B, hne, ↓reduceIte]; omega
  have hUBW : U + 2 * B + W = n := by omega
  have hB1 : 1 ≤ B := by omega
  have hBW : B ≤ W + 1 := by
    have hdiv2 : 2 * B ≤ s := Nat.mul_div_le s 2
    omega
  have hUn : U < n := by
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · simp only [U, h, ↓reduceIte]; omega
    · have hne : s % 2 ≠ 0 := by omega
      simp only [U, hne, ↓reduceIte]; omega
  obtain ⟨k, hk, hprev, hstep⟩ := exists_split_prefix_lt L hUn
  let U' : ℕ := U - cyclePrefixSum L k
  have hU' : cyclePrefixSum L k + U' = U := by omega
  have hU'_lt : U' < L ⟨k, hk⟩ := by omega
  by_cases hkm : k = m - 1
  · let u : Fin m → ℕ := fun i ↦ if i.val < k then L i else U'
    let b : Fin m → ℕ := fun i ↦ if i.val < k then 0 else B
    let w : Fin m → ℕ := fun i ↦ if i.val < k then 0 else W
    have hfull_k : cyclePrefixSum L k + L ⟨k, hk⟩ = n := by
      have hk1 : k + 1 = m := by omega
      rw [← cyclePrefixSum_succ L hk, hk1, cyclePrefixSum_full]
    have hsum_eq : ∀ i, u i + 2 * b i + w i = L i := fun i ↦ by
      by_cases hi : i.val < k
      · simp [u, b, w, hi]
      · have hlt := i.isLt
        have hieq : i = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst hieq
        simp only [u, b, w, lt_self_iff_false, ↓reduceIte]
        omega
    have hu_sum : ∑ i, u i = U := by
      have husplit : ∑ i, u i =
          (∑ i : Fin m, if i.val < k then L i else 0) +
            ∑ i : Fin m, if i.val = k then U' else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlt := i.isLt
        dsimp only [u]
        split_ifs <;> omega
      rw [husplit, ← cyclePrefixSum_def, sum_ite_eq_single_nat hk (fun _ ↦ U'), hU']
    have hb_sum : ∑ i, 2 * b i = 2 * B := by
      have hbsplit : (∑ i : Fin m, 2 * b i) = ∑ i : Fin m, if i.val = k then 2 * B else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlt := i.isLt
        dsimp only [b]
        split_ifs <;> omega
      rw [hbsplit, sum_ite_eq_single_nat hk (fun _ ↦ 2 * B)]
    refine ⟨u, b, w, hsum_eq, fun i ↦ ?_, hu_sum, hb_sum.trans h2B,
      sum_w_of_sum_u_b rfl h2sn (by omega) hsum_eq hu_sum (hb_sum.trans h2B)⟩
    by_cases hi : i.val < k
    · exact Or.inl ⟨by simp [b, hi], Or.inl (by simp [u, hi])⟩
    · refine Or.inr ?_
      simp only [b, hi, ↓reduceIte]
      exact hB1
  · have hkm2 : k ≤ m - 2 := by omega
    by_cases hU'_le : U' ≤ L ⟨k, hk⟩ - 2
    · let t : ℕ := m - k
      have ht : 0 < t := by omega
      let M : Fin t → ℕ := fun j ↦
        if j.val = 0 then L ⟨k, hk⟩ - U' else L ⟨k + j.val, by omega⟩
      have hM_odd : ∀ j, M j % 2 = 1 → 3 ≤ M j := fun j hj ↦ by
        dsimp only [M] at hj ⊢
        split_ifs at hj ⊢ with hz
        · have := hL ⟨k, hk⟩; omega
        · exact hL ⟨k + j.val, by omega⟩
      have hM_sum : ∑ j, M j = 2 * B + W := by
        have hadd : (∑ j : Fin t, M j) + U' = ∑ j : Fin t, L ⟨k + j.val, by omega⟩ := by
          rw [← sum_ite_eq_single_nat ht (fun _ ↦ U'), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [M]
          split_ifs with hz
          · have hjk : (⟨k + j.val, by omega⟩ : Fin m) = ⟨k, hk⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hjk]; omega
          · rfl
        have hfull := sum_tail_add_cyclePrefixSum (by omega : k ≤ m) L
        change cyclePrefixSum L k + ∑ j : Fin t, L ⟨k + j.val, by omega⟩ = n at hfull
        omega
      have hcap : B ≤ ∑ j, M j / 2 := le_sum_div_two_of_sum_eq M hM_odd hM_sum hBW
      have hM0_ge2 : 2 ≤ M ⟨0, ht⟩ := by
        have := hL ⟨k, hk⟩
        simp only [M, ↓reduceIte]; omega
      obtain ⟨bTail, hb_le, hb_sum, hb_pos⟩ :=
        exists_greedy_bounded_sum t (fun j ↦ M j / 2) B hcap
      have hb0_pos : 1 ≤ bTail ⟨0, ht⟩ := hb_pos ht hB1 (by omega)
      let u : Fin m → ℕ := fun i ↦ if i.val < k then L i else if i.val = k then U' else 0
      let b : Fin m → ℕ := fun i ↦
        if h : k ≤ i.val then bTail ⟨i.val - k, by omega⟩ else 0
      let w : Fin m → ℕ := fun i ↦
        if h : k ≤ i.val then M ⟨i.val - k, by omega⟩ - 2 * bTail ⟨i.val - k, by omega⟩ else 0
      have hsum_eq : ∀ i, u i + 2 * b i + w i = L i := fun i ↦ by
        dsimp only [u, b, w]
        by_cases h1 : i.val < k
        · split_ifs <;> omega
        · by_cases h2 : i.val = k
          · have hj : (⟨i.val - k, by omega⟩ : Fin t) = ⟨0, ht⟩ := Fin.ext (by dsimp; omega)
            have hb_bd := hb_le ⟨0, ht⟩
            have hieq : i = ⟨k, hk⟩ := Fin.ext h2
            split_ifs
            · rw [hj]
              simp only [M, ↓reduceIte] at hb_bd ⊢
              rw [hieq]
              omega
            · omega
          · have hge : k ≤ i.val := by omega
            let j : Fin t := ⟨i.val - k, by omega⟩
            have hj0 : j.val ≠ 0 := by dsimp [j]; omega
            have hM_eq : M j = L i := by
              dsimp only [M, j]
              split_ifs with hz
              · exact absurd hz hj0
              · congr 1; exact Fin.ext (by dsimp; omega)
            have hb_bd := hb_le j
            rw [hM_eq] at hb_bd
            split_ifs
            change 0 + 2 * bTail j + (M j - 2 * bTail j) = L i
            rw [hM_eq]
            omega
      have hu_sum : ∑ i, u i = U := by
        have husplit : ∑ i, u i =
            (∑ i : Fin m, if i.val < k then L i else 0) +
              ∑ i : Fin m, if i.val = k then U' else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hlt := i.isLt
          dsimp only [u]
          split_ifs <;> omega
        rw [husplit, ← cyclePrefixSum_def, sum_ite_eq_single_nat hk (fun _ ↦ U'), hU']
      have hb_sum' : ∑ i, 2 * b i = 2 * B := by
        rw [← Finset.mul_sum, show (∑ i, b i) = ∑ j, bTail j from
          sum_dite_ge_eq_sum (by omega) bTail, hb_sum]
      refine ⟨u, b, w, hsum_eq, fun i ↦ ?_, hu_sum, hb_sum'.trans h2B,
        sum_w_of_sum_u_b rfl h2sn (by omega) hsum_eq hu_sum (hb_sum'.trans h2B)⟩
      by_cases hi : i.val < k
      · refine Or.inl ⟨?_, Or.inl ?_⟩
        · dsimp only [b]; split_ifs <;> omega
        · dsimp only [u]; split_ifs; omega
      · by_cases hik : i.val = k
        · refine Or.inr ?_
          have hge : k ≤ i.val := by omega
          have hj : (⟨i.val - k, by omega⟩ : Fin t) = ⟨0, ht⟩ := Fin.ext (by dsimp; omega)
          dsimp only [b]
          split_ifs
          rw [hj]; exact hb0_pos
        · have hge : k ≤ i.val := by omega
          let j : Fin t := ⟨i.val - k, by omega⟩
          have hj0 : j.val ≠ 0 := by dsimp [j]; omega
          have hMj : M j = L i := by
            dsimp only [M, j]
            split_ifs with hz
            · exact absurd hz hj0
            · congr 1; exact Fin.ext (by dsimp; omega)
          by_cases hbj : bTail j = 0
          · refine Or.inl ⟨?_, Or.inr ?_⟩
            · dsimp only [b]
              split_ifs
              exact hbj
            · dsimp only [w]
              split_ifs
              change M j - 2 * bTail j = L i
              rw [hbj, hMj]; omega
          · refine Or.inr ?_
            dsimp only [b]
            split_ifs
            exact Nat.pos_of_ne_zero hbj
    · have hU'_eq : U' = L ⟨k, hk⟩ - 1 := by omega
      have hs4 : 4 ≤ s := by
        by_contra hs_le3
        have hs_eq3 : s = 3 := by omega
        have hU_eq3 : U = 3 := by simp [U, hs_eq3]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hU'_eq3 : U' = 3 := by simp [U', hU_eq3]
          have hL0_eq4 : L ⟨0, hk⟩ = 4 := by have := hL ⟨0, hk⟩; omega
          have hL1_ge4 : 4 ≤ L ⟨1, by omega⟩ := by
            have hle : (⟨0, hk⟩ : Fin m) ≤ ⟨1, by omega⟩ := Fin.le_def.mpr (by simp)
            exact hL0_eq4 ▸ hmono hle
          have hc1 : cyclePrefixSum L 1 = L ⟨0, hk⟩ := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, cyclePrefixSum_succ L hk, cyclePrefixSum_zero,
              zero_add]
          have hc2 : 8 ≤ cyclePrefixSum L 2 := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, cyclePrefixSum_succ L (by omega), hc1]
            omega
          have hc_le : cyclePrefixSum L 2 ≤ n := by
            simpa [cyclePrefixSum_full] using cyclePrefixSum_mono L (by omega : 2 ≤ m)
          omega
        · have hpre3 : 3 ≤ cyclePrefixSum L k :=
            cyclePrefixSum_pos_of_pos hL hk_pos (by omega)
          have hL_ge3 := hL ⟨k, hk⟩
          omega
      have hB2 : 2 ≤ B := by omega
      let t : ℕ := m - (k + 1)
      have ht : 0 < t := by omega
      let M : Fin t → ℕ := fun j ↦
        if j.val = 0 then L ⟨k + 1, by omega⟩ - 1 else L ⟨k + 1 + j.val, by omega⟩
      have hM_odd : ∀ j, M j % 2 = 1 → 3 ≤ M j := fun j hj ↦ by
        dsimp only [M] at hj ⊢
        split_ifs at hj ⊢ with hz
        · have hLk1 := hL ⟨k + 1, by omega⟩; omega
        · exact hL ⟨k + 1 + j.val, by omega⟩
      have hM_sum : ∑ j, M j = 2 * (B - 1) + W := by
        have h1sum : (1 : ℕ) = ∑ j : Fin t, if j.val = 0 then 1 else 0 :=
          (sum_ite_eq_single_nat ht (fun _ ↦ 1)).symm
        have hadd : (∑ j : Fin t, M j) + 1 = ∑ j : Fin t, L ⟨k + 1 + j.val, by omega⟩ := by
          calc
            (∑ j : Fin t, M j) + 1
              = (∑ j : Fin t, M j) + ∑ j : Fin t, (if j.val = 0 then 1 else 0) :=
                congrArg ((∑ j : Fin t, M j) + ·) h1sum
            _ = ∑ j : Fin t, (M j + if j.val = 0 then 1 else 0) :=
                (Finset.sum_add_distrib).symm
            _ = ∑ j : Fin t, L ⟨k + 1 + j.val, by omega⟩ := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                dsimp only [M]
                split_ifs with hz
                · have hjk : (⟨k + 1 + j.val, by omega⟩ : Fin m) = ⟨k + 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  have hLk1 := hL ⟨k + 1, by omega⟩
                  rw [hjk]; omega
                · omega
        have hfull := sum_tail_add_cyclePrefixSum (by omega : k + 1 ≤ m) L
        rw [cyclePrefixSum_succ L hk] at hfull
        change cyclePrefixSum L k + L ⟨k, hk⟩ +
          ∑ j : Fin t, L ⟨k + 1 + j.val, by omega⟩ = n at hfull
        omega
      have hcap : B - 1 ≤ ∑ j, M j / 2 :=
        le_sum_div_two_of_sum_eq M hM_odd hM_sum (by omega)
      have hM0_ge2 : 2 ≤ M ⟨0, ht⟩ := by
        have hLk1 := hL ⟨k + 1, by omega⟩
        simp only [M, ↓reduceIte]; omega
      obtain ⟨bTail, hb_le, hb_sum, hb_pos⟩ :=
        exists_greedy_bounded_sum t (fun j ↦ M j / 2) (B - 1) hcap
      have hb0_pos : 1 ≤ bTail ⟨0, ht⟩ := hb_pos ht (by omega) (by omega)
      let u : Fin m → ℕ := fun i ↦
        if i.val < k then L i else if i.val = k then L i - 2 else if i.val = k + 1 then 1 else 0
      let b : Fin m → ℕ := fun i ↦
        if i.val = k then 1 else if h : k + 1 ≤ i.val then bTail ⟨i.val - (k + 1), by omega⟩ else 0
      let w : Fin m → ℕ := fun i ↦
        if h : k + 1 ≤ i.val then
          M ⟨i.val - (k + 1), by omega⟩ - 2 * bTail ⟨i.val - (k + 1), by omega⟩
        else 0
      have hsum_eq : ∀ i, u i + 2 * b i + w i = L i := fun i ↦ by
        dsimp only [u, b, w]
        by_cases h1 : i.val < k
        · split_ifs <;> omega
        · by_cases h2 : i.val = k
          · have := hL i
            split_ifs <;> omega
          · by_cases h3 : i.val = k + 1
            · have hj : (⟨i.val - (k + 1), by omega⟩ : Fin t) = ⟨0, ht⟩ :=
                Fin.ext (by dsimp; omega)
              have hb_bd := hb_le ⟨0, ht⟩
              have hieq : i = ⟨k + 1, by omega⟩ := Fin.ext h3
              split_ifs
              · rw [hj]
                simp only [M, ↓reduceIte] at hb_bd ⊢
                rw [hieq]
                have := hL ⟨k + 1, by omega⟩
                omega
              · omega
            · have hge : k + 1 ≤ i.val := by omega
              let j : Fin t := ⟨i.val - (k + 1), by omega⟩
              have hj0 : j.val ≠ 0 := by dsimp [j]; omega
              have hM_eq : M j = L i := by
                dsimp only [M, j]
                split_ifs with hz
                · exact absurd hz hj0
                · congr 1; exact Fin.ext (by dsimp; omega)
              have hb_bd := hb_le j
              rw [hM_eq] at hb_bd
              split_ifs
              change 0 + 2 * bTail j + (M j - 2 * bTail j) = L i
              rw [hM_eq]
              omega
      have hu_sum : ∑ i, u i = U := by
        have husplit : ∑ i, u i =
            (∑ i : Fin m, if i.val < k then L i else 0) +
              (∑ i : Fin m, if i.val = k then L i - 2 else 0) +
                ∑ i : Fin m, if i.val = k + 1 then 1 else 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [u]
          split_ifs <;> omega
        rw [husplit, ← cyclePrefixSum_def, sum_ite_eq_single_nat hk (fun i ↦ L i - 2),
          sum_ite_eq_single_nat (by omega : k + 1 < m) (fun _ ↦ 1)]
        have := hL ⟨k, hk⟩
        omega
      have hb_sum' : ∑ i, 2 * b i = 2 * B := by
        have hbsplit : ∑ i, b i =
            (∑ i : Fin m, if i.val = k then 1 else 0) +
              ∑ i : Fin m, if h : k + 1 ≤ i.val then
                bTail ⟨i.val - (k + 1), by omega⟩ else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [b]
          split_ifs <;> omega
        rw [← Finset.mul_sum, hbsplit, sum_ite_eq_single_nat hk (fun _ ↦ 1),
          sum_dite_ge_eq_sum (by omega : k + 1 ≤ m) bTail, hb_sum]
        omega
      refine ⟨u, b, w, hsum_eq, fun i ↦ ?_, hu_sum, hb_sum'.trans h2B,
        sum_w_of_sum_u_b rfl h2sn (by omega) hsum_eq hu_sum (hb_sum'.trans h2B)⟩
      by_cases hi : i.val < k
      · refine Or.inl ⟨?_, Or.inl ?_⟩
        · dsimp only [b]; split_ifs <;> omega
        · dsimp only [u]; split_ifs; omega
      · by_cases hik : i.val = k
        · refine Or.inr ?_
          dsimp only [b]; split_ifs; omega
        · have hge : k + 1 ≤ i.val := by omega
          by_cases hik1 : i.val = k + 1
          · refine Or.inr ?_
            have hj : (⟨i.val - (k + 1), by omega⟩ : Fin t) = ⟨0, ht⟩ :=
              Fin.ext (by dsimp; omega)
            dsimp only [b]
            split_ifs
            rw [hj]; exact hb0_pos
          · let j : Fin t := ⟨i.val - (k + 1), by omega⟩
            have hj0 : j.val ≠ 0 := by dsimp [j]; omega
            have hMj : M j = L i := by
              dsimp only [M, j]
              split_ifs with hz
              · exact absurd hz hj0
              · congr 1; exact Fin.ext (by dsimp; omega)
            by_cases hbj : bTail j = 0
            · refine Or.inl ⟨?_, Or.inr ?_⟩
              · dsimp only [b]
                split_ifs
                exact hbj
              · dsimp only [w]
                split_ifs
                change M j - 2 * bTail j = L i
                rw [hbj, hMj]; omega
            · refine Or.inr ?_
              dsimp only [b]
              split_ifs
              exact Nat.pos_of_ne_zero hbj

/-! ### 4. Main Theorem for Simple $2$-Regular Graphs and Boundary Witness -/

/-- **Total vertex irregularity strength of any finite simple $2$-regular graph** (rational ceiling
form): `totalVertexIrregularityStrength G = ⌈((Fintype.card V + 2 : ℚ) / 3)⌉₊`. Holds without a
`[Nonempty V]` hypothesis, covering the empty graph (`tvs = 1`), single cycles, and disconnected
unions of cycles. -/
theorem totalVertexIrregularityStrength_of_isRegularOfDegree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    totalVertexIrregularityStrength G = ⌈((Fintype.card V + 2 : ℚ) / 3)⌉₊ := by
  obtain ⟨m, L, hL, hmono, hsumL, ⟨e⟩⟩ := exists_sorted_cycle_decomposition hreg
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · obtain rfl : m = 0 := by omega
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsumL
    have hcard0 : Fintype.card V = 0 := hsumL.symm
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard0
    let lam : TotalLabeling G ℕ :=
      mkTotalLabeling (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)
    have hlam : IsTotalVertexIrregularLabeling 1 lam := by
      refine ⟨?_, fun u ↦ IsEmpty.elim hempty u⟩
      rw [isTotalKLabeling_mkTotalLabeling_iff]
      exact ⟨le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
    have htvs1 : totalVertexIrregularityStrength G = 1 :=
      totalVertexIrregularityStrength_eq_of_le_of_labeling
        (one_le_totalVertexIrregularityStrength G) hlam
    have hceil : ⌈((Fintype.card V + 2 : ℚ) / 3)⌉₊ = 1 := by
      rw [hcard0]
      have hcast : ((2 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) = ((0 : ℕ) + 2 : ℚ) / 3 := by
        norm_num
      rw [← hcast, ceil_div_nat_eq 2 3 (by omega)]
    exact htvs1.trans hceil.symm
  · let n₀ : ℕ := L 0
    have hn₀ : 3 ≤ n₀ := hL 0
    have hL_const : L = fun _ ↦ n₀ := funext fun i ↦ congrArg L (Fin.fin_one_eq_zero i)
    have hsum0 : n₀ = Fintype.card V := by simpa [n₀] using hsumL
    have he' : G ≃g SimpleGraph.disjointUnion (fun _ : Fin 1 ↦ SimpleGraph.cycleGraph n₀) := by
      change G ≃g SimpleGraph.disjointUnion
        (fun i : Fin 1 ↦ SimpleGraph.cycleGraph ((fun _ : Fin 1 ↦ n₀) i))
      rw [← hL_const]
      exact e
    have hiso : G ≃g SimpleGraph.cycleGraph n₀ :=
      he'.trans (disjointUnionFinOneIso (fun _ : Fin 1 ↦ SimpleGraph.cycleGraph n₀))
    rw [totalVertexIrregularityStrength_eq_of_iso hiso,
      totalVertexIrregularityStrength_cycleGraph hn₀, hsum0]
  · have hm_ge2 : 2 ≤ m := hm2
    have h3m : ∑ _ : Fin m, 3 ≤ ∑ i : Fin m, L i := Finset.sum_le_sum fun i _ ↦ hL i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3m
    have hm3 : 6 ≤ m * 3 := by omega
    have hcard6 : 6 ≤ Fintype.card V := by omega
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let s : ℕ := (Fintype.card V + 4) / 3
    have hdiv := Nat.div_add_mod (Fintype.card V + 4) 3
    have hmod : (Fintype.card V + 4) % 3 < 3 := Nat.mod_lt _ (by omega)
    change 3 * s + (Fintype.card V + 4) % 3 = Fintype.card V + 4 at hdiv
    have hs3 : 3 ≤ s := by omega
    have hceil : ⌈((Fintype.card V + 2 : ℚ) / 3)⌉₊ = s := by
      have hcast : ((Fintype.card V + 2 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) =
          ((Fintype.card V + 2 : ℚ) / 3) := by
        push_cast; rfl
      rw [← hcast, ceil_div_nat_eq (Fintype.card V + 2) 3 (by omega)]
      simp only [s]; congr 1
    have hlb : s ≤ totalVertexIrregularityStrength G := by
      have h := baca_lower_bound_of_isRegularOfDegree hreg
      have hcast : (↑(Fintype.card V) + ((2 : ℕ) : ℚ)) / (((2 : ℕ) : ℚ) + 1) =
          ((Fintype.card V + 2 : ℚ) / 3) := by
        norm_num
      rw [hcast, hceil] at h
      exact h
    obtain ⟨u, b, w, hsum_eq, hcase, hu, hb, hw⟩ :=
      exists_triple_of_sorted_cycles hm_ge2 hL hmono
    have hu' : ∑ i, u i = if s % 2 = 0 then s - 1 else s := by
      simpa [s, hsumL] using hu
    have hb' : ∑ i, 2 * b i = if s % 2 = 0 then s else s - 1 := by
      simpa [s, hsumL] using hb
    have hw' : ∑ i, w i = ∑ i, L i + 1 - 2 * s := by
      simpa [s, hsumL] using hw
    have hub : totalVertexIrregularityStrength G ≤ s := by
      rw [totalVertexIrregularityStrength_eq_of_iso e]
      exact totalVertexIrregularityStrength_disjointUnion_cycleGraph_of_triple (by omega) hL
        (by omega) hsum_eq hcase hu' hb' hw'
    rw [hceil]
    exact le_antisymm hub hlb

/-- **Total vertex irregularity strength of any finite simple $2$-regular graph** (natural-number
division form): `totalVertexIrregularityStrength G = (Fintype.card V + 4) / 3`. -/
theorem totalVertexIrregularityStrength_of_isRegularOfDegree_two_nat {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    totalVertexIrregularityStrength G = (Fintype.card V + 4) / 3 := by
  rw [totalVertexIrregularityStrength_of_isRegularOfDegree_two hreg]
  have hcast : ((Fintype.card V + 2 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) =
      ((Fintype.card V + 2 : ℚ) / 3) := by
    push_cast; rfl
  rw [← hcast, ceil_div_nat_eq (Fintype.card V + 2) 3 (by omega)]
  congr 1

/-- Counterexample witnessing why `k = 0` must be permitted in the prefix split: for `C₆ ⊔ C₆`
(`L = fun _ ↦ 6`, `m = 2`, `n = 12`, `s = 5`), no `k ≥ 1` has prefix cycle sum at most `5`. -/
theorem no_pos_prefix_cycle_sum_le_six_six :
    let L : Fin 2 → ℕ := fun _ ↦ 6
    ¬ ∃ k : ℕ, 1 ≤ k ∧ ∑ i : Fin 2, (if i.val < k then L i else 0) ≤ 5 := by
  intro L
  rintro ⟨k, hk, hsum⟩
  rw [Fin.sum_univ_two] at hsum
  simp only [L, Fin.val_zero, Fin.val_one] at hsum
  split_ifs at hsum <;> omega

/-- Genuine-carrier `SimpleGraph` counterexample on $G = C_6 \sqcup C_6$: `G` is a $2$-regular
simple graph on `12` vertices (`m = 2` cycles of order `6`), with odd target bound
`s = ⌈(12 + 2 : ℚ) / 3⌉₊ = 5`, yet no positive integer `k ≥ 1` satisfies
`cyclePrefixSum (fun _ : Fin 2 ↦ 6) k ≤ 5`. -/
theorem disjointUnion_cycleSix_six_counterexample :
    let G := SimpleGraph.disjointUnion (fun _ : Fin 2 ↦ SimpleGraph.cycleGraph 6)
    G.IsRegularOfDegree 2 ∧
      Fintype.card (Σ _ : Fin 2, Fin 6) = 12 ∧
      ⌈((Fintype.card (Σ _ : Fin 2, Fin 6) + 2 : ℚ) / 3)⌉₊ = 5 ∧
      Odd 5 ∧
      ¬ ∃ k : ℕ, 1 ≤ k ∧ cyclePrefixSum (fun _ : Fin 2 ↦ 6) k ≤ 5 := by
  refine ⟨isRegularOfDegree_disjointUnion_cycleGraph (fun _ ↦ by decide), by decide, ?_,
    ⟨2, rfl⟩, no_pos_prefix_cycle_sum_le_six_six⟩
  have hcard : Fintype.card (Σ _ : Fin 2, Fin 6) = 12 := by decide
  rw [hcard]
  have hcast : (((12 : ℕ) + 2 : ℚ) / 3) = ((14 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) := by norm_num
  rw [hcast, ceil_div_nat_eq 14 3 (by decide)]

end Papers.arxiv_2506_17922
