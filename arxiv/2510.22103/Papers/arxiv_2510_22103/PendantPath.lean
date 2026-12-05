module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carrion, Melissa M. Fuentes,
   Zaphenath Joseph, Alexander Nappo, "EKR-Type Theorems for Pendant Graph Constructions",
   arXiv:2510.22103v1, https://arxiv.org/abs/2510.22103v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2510_22103.PendantPathStars

/-!
# Counterexamples to the EKR Property for Pendant Path Graphs

This module formalizes Theorems 6–8 of Section 4 of Carrion, Fuentes, Joseph, and Nappo
(`arXiv:2510.22103v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
building on the unconditional $p_2$-star maximality in `Papers.arxiv_2510_22103.PendantPathStars`
to prove that the pendant path graph $P_n^*$ (`pendantPathGraph n`) fails to satisfy the
Erdős–Ko–Rado property in three infinite parameter regimes above the half-independence threshold:

1. **Subpath independence bound**: any independent set of `pendantPathGraph n` contains at most
   `(m + 1) / 2` base vertices on any contiguous block of length `m`
   (`card_baseInterval_pendantPathGraph_le`).
2. **Failure of `(n - k)`-EKR for `2 ≤ k` and `3 * k + 2 ≤ n`**: augmenting the star centered at
   $p_2$ by the tail pendant set $T_k = \{p_{k+1}, \dots, p_n\}$ (`pendantPathTailSet n k`) yields
   an intersecting `(n - k)`-independent family strictly larger than `maxIndepStarCard`
   (`not_isREKR_pendantPathGraph_sub`), together with the odd-parity ceiling witness
   `odd_ceil_half_counterexample_nine_two` and repaired ceiling bound `sub_k_ceil_bound_sharp`.
3. **Failure of `(n - 1)`-EKR for `6 ≤ n`**: augmenting the star centered at $p_2$ by the
   `(n - 1)`-pendant set $T' = \{p_i : i \ne 2\}$ (`pendantPathExceptSecondSet n`) refutes
   `(n - 1)`-EKR (`not_isREKR_pendantPathGraph_pred`).
4. **Failure of `n`-EKR for `4 ≤ n`**: characterizing the alternating parity sets $A$
   (`paritySetA n`) and $A^c$ (`paritySetAc n`) as the unique disjoint pair inside
   `indepFinsets (pendantPathGraph n) n` shows that removing $A^c$ produces an intersecting
   `n`-independent family of size `#(indepFinsets (pendantPathGraph n) n) - 1`, strictly exceeding
   the `n`-star at $p_2$ (`not_isREKR_pendantPathGraph_self`).

## Main declarations

- `Papers.arxiv_2510_22103.card_baseInterval_pendantPathGraph_le`: contiguous base-subpath
  independence bound in `pendantPathGraph n`.
- `Papers.arxiv_2510_22103.pendantPathTailSet`,
  `Papers.arxiv_2510_22103.odd_ceil_half_counterexample_nine_two`,
  `Papers.arxiv_2510_22103.sub_k_ceil_bound_sharp`,
  `Papers.arxiv_2510_22103.not_isREKR_pendantPathGraph_sub`,
  `Papers.arxiv_2510_22103.not_isStrictlyREKR_pendantPathGraph_sub`: non-`(n - k)`-EKR theorem for
  `2 ≤ k` and `3 * k + 2 ≤ n`.
- `Papers.arxiv_2510_22103.pendantPathExceptSecondSet`,
  `Papers.arxiv_2510_22103.not_isREKR_pendantPathGraph_pred`,
  `Papers.arxiv_2510_22103.not_isStrictlyREKR_pendantPathGraph_pred`: non-`(n - 1)`-EKR theorem
  for `6 ≤ n`.
- `Papers.arxiv_2510_22103.paritySetA`, `Papers.arxiv_2510_22103.paritySetAc`,
  `Papers.arxiv_2510_22103.eq_paritySet_of_disjoint_pendantPathGraph`,
  `Papers.arxiv_2510_22103.pair_eq_paritySet_of_disjoint_pendantPathGraph`,
  `Papers.arxiv_2510_22103.paperAuxSetC`, `Papers.arxiv_2510_22103.repairedAuxSetC`,
  `Papers.arxiv_2510_22103.not_isREKR_pendantPathGraph_self`,
  `Papers.arxiv_2510_22103.not_isStrictlyREKR_pendantPathGraph_self`: uniqueness of disjoint
  `n`-independent pairs and non-`n`-EKR theorem for `4 ≤ n`.

## Source correspondence

From `arXiv:2510.22103` (`arXiv:2510.22103v1`, Section 4 `\label{sec5}`):

- Theorem 6: `not_isREKR_pendantPathGraph_sub`.
- Theorem 7: `not_isREKR_pendantPathGraph_pred`.
- Theorem 8: `not_isREKR_pendantPathGraph_self`.

## Formalization notes

- In the proof of Theorem 6, line 611 asserts
  $\lceil (n-k)/2 \rceil \le (n-k)/2$ under $n \ge 3k+2$, which fails whenever $n - k$ is odd
  (witnessed at `k = 2, n = 9` by `odd_ceil_half_counterexample_nine_two`). Using
  $\lceil (n-k)/2 \rceil = \lfloor (n-k+1)/2 \rfloor$ still yields
  $k + \lceil (n-k)/2 \rceil < n - k$ for all $n \ge 3k+2$ (`sub_k_ceil_bound_sharp`).
- In the proof of Theorem 8, to show that at least two `n`-independent sets of
  $P_n^*$ avoid $p_2$ for `n ≥ 4`, the text displays
  $C = \{x_2, x_4\} \cup \{p_i : i \notin \{2, 4\}\}$ (`paperAuxSetC n`). When `n = 4` or `n = 5`,
  $C = A^c$ (`paperAuxSetC_eq_paritySetAc_four`, `paperAuxSetC_eq_paritySetAc_five`); replacing
  $C$ by $C' = \{x_2\} \cup \{p_i : i \ne 2\}$ (`repairedAuxSetC n`) gives an `n`-element
  independent set avoiding $p_2$ and distinct from $A^c$ for every `n ≥ 4`
  (`repairedAuxSetC_ne_paritySetAc`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2510_22103

/-! ### 1. Subpath independence bound and pair-count decomposition -/

section SubpathBound

private def pairCount {V : Type*} [DecidableEq V] (S : Finset (V ⊕ V)) (i : V) : ℕ :=
  (if Sum.inl i ∈ S then 1 else 0) + (if Sum.inr i ∈ S then 1 else 0)

private lemma card_eq_sum_pairCount {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (V ⊕ V)) :
    #S = ∑ i : V, pairCount S i := by
  have hcard : #S = ∑ x : V ⊕ V, (if x ∈ S then 1 else 0) := by simp
  rw [hcard, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

private lemma pairCount_le_one_of_isIndepSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset (V ⊕ V)} (hS : (pendantGraph G).IsIndepSet (S : Set (V ⊕ V))) (i : V) :
    pairCount S i ≤ 1 := by
  dsimp [pairCount]
  split_ifs with hinl hinr
  · exact (hS hinl hinr (by simp) ((G.coronaK1_adj_inl_inr i i).mpr rfl)).elim
  · omega
  · omega
  · omega

/-- In any independent set `S` of `pendantPathGraph n`, any contiguous block `[a, a + m)` of `m`
base indices contains at most `(m + 1) / 2` base vertices of `S`. -/
theorem card_baseInterval_pendantPathGraph_le {n : ℕ} {S : Finset (Fin n ⊕ Fin n)}
    (hS : (pendantPathGraph n).IsIndepSet (S : Set (Fin n ⊕ Fin n))) (a : ℕ) :
    ∀ m : ℕ,
      #(Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + m ∧ Sum.inl i ∈ S)) ≤
        (m + 1) / 2
  | 0 => by
    have hemp :
        Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + 0 ∧ Sum.inl i ∈ S) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [Finset.mem_filter] at hi
      omega
    rw [hemp]
    exact Nat.zero_le _
  | 1 => by
    have hle :
        #(Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + 1 ∧ Sum.inl i ∈ S)) ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj ↦ Fin.ext ?_
      rw [Finset.mem_filter] at hi hj
      omega
    exact hle
  | m + 2 => by
    let F := Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + (m + 2) ∧ Sum.inl i ∈ S)
    let F₁ := Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + m ∧ Sum.inl i ∈ S)
    let F₂ := Finset.univ.filter
      (fun i : Fin n ↦ (i.val = a + m ∨ i.val = a + m + 1) ∧ Sum.inl i ∈ S)
    have hsub : F ⊆ F₁ ∪ F₂ := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hlt : i.val < a + m
      · exact Or.inl ⟨Finset.mem_univ i, hi.2.1, hlt, hi.2.2.2⟩
      · exact Or.inr ⟨Finset.mem_univ i, by omega, hi.2.2.2⟩
    have hF₂ : #F₂ ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
      by_contra hij
      rw [Finset.mem_filter] at hi hj
      have hne_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      have hadj : (SimpleGraph.pathGraph n).Adj i j := by
        rw [SimpleGraph.pathGraph_adj]
        omega
      exact hS hi.2.2 hj.2.2 (Sum.inl_injective.ne hij)
        (((SimpleGraph.pathGraph n).coronaK1_adj_inl_inl i j).mpr hadj)
    have hF₁ : #F₁ ≤ (m + 1) / 2 := card_baseInterval_pendantPathGraph_le hS a m
    have hunion : #F ≤ #F₁ + #F₂ := (Finset.card_le_card hsub).trans (Finset.card_union_le F₁ F₂)
    change #F ≤ (m + 2 + 1) / 2
    omega

end SubpathBound

/-! ### 2. Failure of `(n - k)`-EKR for `2 ≤ k` and `3 * k + 2 ≤ n` -/

section SubK

/-- The tail pendant set $T_k = \{p_{k+1}, \dots, p_n\}$ (`{Sum.inr i | k ≤ i.val}`) in
`pendantPathGraph n`. -/
def pendantPathTailSet (n k : ℕ) : Finset (Fin n ⊕ Fin n) :=
  (Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val)).map ⟨Sum.inr, Sum.inr_injective⟩

/-- Definitional unfolding of `pendantPathTailSet`. -/
theorem pendantPathTailSet_def (n k : ℕ) :
    pendantPathTailSet n k =
      (Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  rfl

@[simp, grind =]
theorem mem_pendantPathTailSet_inl {n k : ℕ} {i : Fin n} :
    Sum.inl i ∈ pendantPathTailSet n k ↔ False := by
  simp [pendantPathTailSet_def]

@[simp, grind =]
theorem mem_pendantPathTailSet_inr {n k : ℕ} {i : Fin n} :
    Sum.inr i ∈ pendantPathTailSet n k ↔ k ≤ i.val := by
  simp [pendantPathTailSet_def]

/-- Full membership characterization of `pendantPathTailSet`. -/
theorem mem_pendantPathTailSet {n k : ℕ} {x : Fin n ⊕ Fin n} :
    x ∈ pendantPathTailSet n k ↔ ∃ i : Fin n, k ≤ i.val ∧ x = Sum.inr i := by
  cases x <;> simp

/-- For `k ≤ n`, `pendantPathTailSet n k` has cardinality `n - k`. -/
theorem card_pendantPathTailSet {n k : ℕ} (hkn : k ≤ n) :
    #(pendantPathTailSet n k) = n - k := by
  rw [pendantPathTailSet_def, Finset.card_map]
  trans #(Finset.univ : Finset (Fin (n - k)))
  · symm
    refine Finset.card_bij (fun j _ ↦ ⟨k + j.val, by omega⟩)
      (fun j _ ↦ by simp)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simp only [Fin.ext_iff] at h; omega))
      (fun i hi ↦ ⟨⟨i.val - k, by rw [Finset.mem_filter] at hi; omega⟩, Finset.mem_univ _,
        Fin.ext (by rw [Finset.mem_filter] at hi; dsimp; omega)⟩)
  · exact Finset.card_fin (n - k)

/-- For `k ≤ n`, `pendantPathTailSet n k` belongs to `indepFinsets (pendantPathGraph n) (n - k)`. -/
theorem pendantPathTailSet_mem_indepFinsets {n k : ℕ} (hkn : k ≤ n) :
    pendantPathTailSet n k ∈ indepFinsets (pendantPathGraph n) (n - k) := by
  rw [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, card_pendantPathTailSet hkn⟩
  intro x hx y hy _ hadj
  obtain ⟨i, _, rfl⟩ := mem_pendantPathTailSet.mp hx
  obtain ⟨j, _, rfl⟩ := mem_pendantPathTailSet.mp hy
  exact (SimpleGraph.pathGraph n).not_coronaK1_adj_inr_inr i j hadj

/-- Counterexample (`k = 2, n = 9`) to the proof-step inequality $\lceil (n-k)/2 \rceil \le (n-k)/2$
in Section 4 Theorem 6: when $n - k = 7$ is odd, $\lceil 7/2 \rceil = 4 > 7/2$.
-/
theorem odd_ceil_half_counterexample_nine_two :
    2 * 2 + 2 ≤ 9 ∧ 3 * 2 + 2 ≤ 9 ∧ 9 - 2 < 2 * ((9 - 2 + 1) / 2) := by
  decide

/-- Repaired ceiling bound for Section 4 Theorem 6: for all `n, k : ℕ` with
`3 * k + 2 ≤ n`, `k + (n - k + 1) / 2 < n - k` holds unconditionally regardless of parity. -/
theorem sub_k_ceil_bound_sharp {n k : ℕ} (hn : 3 * k + 2 ≤ n) :
    k + (n - k + 1) / 2 < n - k := by
  omega

/-- For `2 ≤ k` and `3 * k + 2 ≤ n`, the pendant path graph `pendantPathGraph n` ($P_n^*$) is not
`(n - k)`-EKR. -/
theorem not_isREKR_pendantPathGraph_sub {n k : ℕ} (hk : 2 ≤ k) (hn : 3 * k + 2 ≤ n) :
    ¬ IsREKR (pendantPathGraph n) (n - k) := by
  have hn2 : 2 ≤ n := by omega
  have hkn : k ≤ n := by omega
  let p₂ : Fin n ⊕ Fin n := Sum.inr ⟨1, by omega⟩
  let 𝓛₂ := indepStar (pendantPathGraph n) (n - k) p₂
  let T := pendantPathTailSet n k
  have hT_notMem : T ∉ 𝓛₂ := by
    rw [SimpleGraph.mem_indepStar_iff]
    rintro ⟨_, hp₂⟩
    have h1 : k ≤ 1 := mem_pendantPathTailSet_inr.mp hp₂
    omega
  have hmeet : ∀ S ∈ 𝓛₂, ¬ Disjoint S T := by
    intro S hS hdisj
    have hS_ind := (SimpleGraph.mem_indepStar_iff.mp hS).1
    have hcardS : #S = n - k := hS_ind.card_eq
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ i.val < k) (pairCount S)).symm
    rw [← card_eq_sum_pairCount S] at hpart
    have hhead_card : #(Finset.univ.filter (fun i : Fin n ↦ i.val < k)) = k := by
      trans #(Finset.univ : Finset (Fin k))
      · symm
        refine Finset.card_bij (fun j _ ↦ ⟨j.val, by omega⟩)
          (fun j _ ↦ by simp)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      · exact Finset.card_fin k
    have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), pairCount S i ≤ k := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), pairCount S i
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), 1 :=
            Finset.sum_le_sum fun i _ ↦ pairCount_le_one_of_isIndepSet hS_ind.isIndepSet i
        _ = k := by simp [hhead_card]
    have htail_eq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k), pairCount S i =
          #(Finset.univ.filter
            (fun i : Fin n ↦ k ≤ i.val ∧ i.val < k + (n - k) ∧ Sum.inl i ∈ S)) := by
      have hboole :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k), pairCount S i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k),
              (if Sum.inl i ∈ S then 1 else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hki : k ≤ i.val := by rw [Finset.mem_filter] at hi; omega
        have hinr_not : Sum.inr i ∉ S :=
          Finset.disjoint_right.mp hdisj (mem_pendantPathTailSet_inr.mpr hki)
        simp [pairCount, hinr_not]
      rw [hboole, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi_lt : i.val < n := i.isLt
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨by omega, h2⟩⟩
    have htail :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k), pairCount S i ≤
          (n - k + 1) / 2 := by
      rw [htail_eq]
      exact card_baseInterval_pendantPathGraph_le hS_ind.isIndepSet k (n - k)
    have hstrict := sub_k_ceil_bound_sharp hn
    omega
  let ℱ := insert T 𝓛₂
  have hℱ : IsIntersectingIndep (pendantPathGraph n) (n - k) ℱ := by
    rw [isIntersectingIndep_iff_not_disjoint]
    refine ⟨?_, ?_⟩
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA𝓛
      · exact pendantPathTailSet_mem_indepFinsets hkn
      · exact SimpleGraph.indepStar_subset_indepSetsOfCard _ _ _ hA𝓛
    · intro A hA B hB
      rcases Finset.mem_insert.mp hA with rfl | hA𝓛 <;>
        rcases Finset.mem_insert.mp hB with rfl | hB𝓛
      · rw [Finset.not_disjoint_iff]
        have hpos : 0 < #T := by rw [card_pendantPathTailSet hkn]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, hx, hx⟩
      · exact fun hd ↦ hmeet B hB𝓛 hd.symm
      · exact hmeet A hA𝓛
      · exact not_disjoint_of_mem_indepStar hA𝓛 hB𝓛
  refine not_isREKR_of_lt_card hℱ ?_
  rw [maxIndepStarCard_pendantPathGraph_eq_second hn2 (n - k)]
  change #𝓛₂ < #(insert T 𝓛₂)
  rw [Finset.card_insert_of_notMem hT_notMem]
  omega

/-- For `2 ≤ k` and `3 * k + 2 ≤ n`, `pendantPathGraph n` is not strictly `(n - k)`-EKR. -/
theorem not_isStrictlyREKR_pendantPathGraph_sub {n k : ℕ} (hk : 2 ≤ k) (hn : 3 * k + 2 ≤ n) :
    ¬ IsStrictlyREKR (pendantPathGraph n) (n - k) :=
  not_isStrictlyREKR_of_not_isREKR (not_isREKR_pendantPathGraph_sub hk hn)

end SubK

/-! ### 3. Failure of `(n - 1)`-EKR for `6 ≤ n` -/

section SubOne

/-- The pendant set $T' = \{p_i : i \ne 2\}$ (`{Sum.inr i | i.val ≠ 1}`) in `pendantPathGraph n`
omitting only the second pendant vertex. -/
def pendantPathExceptSecondSet (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  (Finset.univ.filter (fun i : Fin n ↦ i.val ≠ 1)).map ⟨Sum.inr, Sum.inr_injective⟩

/-- Definitional unfolding of `pendantPathExceptSecondSet`. -/
theorem pendantPathExceptSecondSet_def (n : ℕ) :
    pendantPathExceptSecondSet n =
      (Finset.univ.filter (fun i : Fin n ↦ i.val ≠ 1)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  rfl

@[simp, grind =]
theorem mem_pendantPathExceptSecondSet_inl {n : ℕ} {i : Fin n} :
    Sum.inl i ∈ pendantPathExceptSecondSet n ↔ False := by
  simp [pendantPathExceptSecondSet_def]

@[simp, grind =]
theorem mem_pendantPathExceptSecondSet_inr {n : ℕ} {i : Fin n} :
    Sum.inr i ∈ pendantPathExceptSecondSet n ↔ i.val ≠ 1 := by
  simp [pendantPathExceptSecondSet_def]

/-- Full membership characterization of `pendantPathExceptSecondSet`. -/
theorem mem_pendantPathExceptSecondSet {n : ℕ} {x : Fin n ⊕ Fin n} :
    x ∈ pendantPathExceptSecondSet n ↔ ∃ i : Fin n, i.val ≠ 1 ∧ x = Sum.inr i := by
  cases x <;> simp

/-- For `2 ≤ n`, `pendantPathExceptSecondSet n` has cardinality `n - 1`. -/
theorem card_pendantPathExceptSecondSet {n : ℕ} (hn : 2 ≤ n) :
    #(pendantPathExceptSecondSet n) = n - 1 := by
  rw [pendantPathExceptSecondSet_def, Finset.card_map]
  have herase :
      Finset.univ.filter (fun i : Fin n ↦ i.val ≠ 1) =
        (Finset.univ : Finset (Fin n)).erase ⟨1, by omega⟩ := by
    ext i
    simp [Fin.ext_iff]
  rw [herase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

/-- For `2 ≤ n`, `pendantPathExceptSecondSet n` belongs to
`indepFinsets (pendantPathGraph n) (n - 1)`. -/
theorem pendantPathExceptSecondSet_mem_indepFinsets {n : ℕ} (hn : 2 ≤ n) :
    pendantPathExceptSecondSet n ∈ indepFinsets (pendantPathGraph n) (n - 1) := by
  rw [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, card_pendantPathExceptSecondSet hn⟩
  intro x hx y hy _ hadj
  obtain ⟨i, _, rfl⟩ := mem_pendantPathExceptSecondSet.mp hx
  obtain ⟨j, _, rfl⟩ := mem_pendantPathExceptSecondSet.mp hy
  exact (SimpleGraph.pathGraph n).not_coronaK1_adj_inr_inr i j hadj

/-- For `6 ≤ n`, the pendant path graph `pendantPathGraph n` ($P_n^*$) is not `(n - 1)`-EKR. -/
theorem not_isREKR_pendantPathGraph_pred {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsREKR (pendantPathGraph n) (n - 1) := by
  have hn2 : 2 ≤ n := by omega
  let p₂ : Fin n ⊕ Fin n := Sum.inr ⟨1, by omega⟩
  let 𝓛₂ := indepStar (pendantPathGraph n) (n - 1) p₂
  let T' := pendantPathExceptSecondSet n
  have hT'_notMem : T' ∉ 𝓛₂ := by
    rw [SimpleGraph.mem_indepStar_iff]
    rintro ⟨_, hp₂⟩
    exact mem_pendantPathExceptSecondSet_inr.mp hp₂ rfl
  have hmeet : ∀ S ∈ 𝓛₂, ¬ Disjoint S T' := by
    intro S hS hdisj
    have hS_ind := (SimpleGraph.mem_indepStar_iff.mp hS).1
    have hcardS : #S = n - 1 := hS_ind.card_eq
    have hsum := card_eq_sum_pairCount S
    simp only [pairCount, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
    have hbase :
        #(Finset.univ.filter (fun i : Fin n ↦ Sum.inl i ∈ S)) ≤ (n + 1) / 2 := by
      have heq_f :
          Finset.univ.filter (fun i : Fin n ↦ Sum.inl i ∈ S) =
            Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < 0 + n ∧ Sum.inl i ∈ S) := by
        ext i
        simp
      rw [heq_f]
      exact card_baseInterval_pendantPathGraph_le hS_ind.isIndepSet 0 n
    have hpendant :
        #(Finset.univ.filter (fun i : Fin n ↦ Sum.inr i ∈ S)) ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj ↦ Fin.ext ?_
      rw [Finset.mem_filter] at hi hj
      by_contra hne
      rcases Ne.lt_or_gt hne with hlt | hgt
      · by_cases hi1 : i.val = 1
        · exact Finset.disjoint_left.mp hdisj hj.2
            (mem_pendantPathExceptSecondSet_inr.mpr (by omega))
        · exact Finset.disjoint_left.mp hdisj hi.2
            (mem_pendantPathExceptSecondSet_inr.mpr hi1)
      · by_cases hj1 : j.val = 1
        · exact Finset.disjoint_left.mp hdisj hi.2
            (mem_pendantPathExceptSecondSet_inr.mpr (by omega))
        · exact Finset.disjoint_left.mp hdisj hj.2
            (mem_pendantPathExceptSecondSet_inr.mpr hj1)
    omega
  let ℱ := insert T' 𝓛₂
  have hℱ : IsIntersectingIndep (pendantPathGraph n) (n - 1) ℱ := by
    rw [isIntersectingIndep_iff_not_disjoint]
    refine ⟨?_, ?_⟩
    · intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA𝓛
      · exact pendantPathExceptSecondSet_mem_indepFinsets hn2
      · exact SimpleGraph.indepStar_subset_indepSetsOfCard _ _ _ hA𝓛
    · intro A hA B hB
      rcases Finset.mem_insert.mp hA with rfl | hA𝓛 <;>
        rcases Finset.mem_insert.mp hB with rfl | hB𝓛
      · rw [Finset.not_disjoint_iff]
        have hpos : 0 < #T' := by rw [card_pendantPathExceptSecondSet hn2]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, hx, hx⟩
      · exact fun hd ↦ hmeet B hB𝓛 hd.symm
      · exact hmeet A hA𝓛
      · exact not_disjoint_of_mem_indepStar hA𝓛 hB𝓛
  refine not_isREKR_of_lt_card hℱ ?_
  rw [maxIndepStarCard_pendantPathGraph_eq_second hn2 (n - 1)]
  change #𝓛₂ < #(insert T' 𝓛₂)
  rw [Finset.card_insert_of_notMem hT'_notMem]
  omega

/-- For `6 ≤ n`, `pendantPathGraph n` is not strictly `(n - 1)`-EKR. -/
theorem not_isStrictlyREKR_pendantPathGraph_pred {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsStrictlyREKR (pendantPathGraph n) (n - 1) :=
  not_isStrictlyREKR_of_not_isREKR (not_isREKR_pendantPathGraph_pred hn)

end SubOne

/-! ### 4. Alternating parity sets, disjoint-pair uniqueness, and failure of `n`-EKR for `4 ≤ n` -/

section SelfN

private lemma inj_selector {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Function.Injective
      (fun i : Fin n ↦ if P i then (Sum.inl i : Fin n ⊕ Fin n) else Sum.inr i) := by
  intro i j hij; dsimp at hij; split_ifs at hij <;> simp_all

private def selectorSet {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ if P i then Sum.inl i else Sum.inr i)

private lemma mem_selectorSet_inl {n : ℕ} {P : Fin n → Prop} [DecidablePred P] {i : Fin n} :
    Sum.inl i ∈ selectorSet P ↔ P i := by
  simp only [selectorSet, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hPi ↦ ⟨i, by simp [hPi]⟩⟩
  split_ifs at hj with hPj
  cases hj; exact hPj

private lemma mem_selectorSet_inr {n : ℕ} {P : Fin n → Prop} [DecidablePred P] {i : Fin n} :
    Sum.inr i ∈ selectorSet P ↔ ¬ P i := by
  simp only [selectorSet, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hnPi ↦ ⟨i, by simp [hnPi]⟩⟩
  split_ifs at hj with hPj
  cases hj; exact hPj

private lemma card_selectorSet {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    #(selectorSet P) = n := by
  rw [selectorSet, Finset.card_image_of_injective _ (inj_selector P), Finset.card_fin]

private lemma selectorSet_mem_indepFinsets {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hind : ∀ i j : Fin n, P i → P j → ¬ (SimpleGraph.pathGraph n).Adj i j) :
    selectorSet P ∈ indepFinsets (pendantPathGraph n) n := by
  rw [SimpleGraph.mem_indepSetsOfCard_iff, SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, card_selectorSet P⟩
  intro x hx y hy _ hadj
  rcases x with i | i <;> rcases y with j | j
  · exact hind i j (mem_selectorSet_inl.mp hx) (mem_selectorSet_inl.mp hy)
      (((SimpleGraph.pathGraph n).coronaK1_adj_inl_inl i j).mp hadj)
  · have hij : i = j := ((SimpleGraph.pathGraph n).coronaK1_adj_inl_inr i j).mp hadj
    subst hij
    exact (mem_selectorSet_inr.mp hy) (mem_selectorSet_inl.mp hx)
  · have hij : i = j := ((SimpleGraph.pathGraph n).coronaK1_adj_inr_inl i j).mp hadj
    subst hij
    exact (mem_selectorSet_inr.mp hx) (mem_selectorSet_inl.mp hy)
  · exact (SimpleGraph.pathGraph n).not_coronaK1_adj_inr_inr i j hadj

/-- The alternating `n`-independent set $A = \{x_i : i \text{ odd}\} \cup \{p_i : i \text{ even}\}$
of `pendantPathGraph n` (in 0-based `Fin n` indexing: `Sum.inl i` when `Even i.val` and `Sum.inr i`
when `Odd i.val`, so $p_2$ = `Sum.inr ⟨1, _⟩ ∈ paritySetA n`). -/
def paritySetA (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ if Even i.val then Sum.inl i else Sum.inr i)

/-- Definitional presentation of `paritySetA`. -/
theorem paritySetA_def (n : ℕ) :
    paritySetA n =
      Finset.univ.image (fun i : Fin n ↦ if Even i.val then Sum.inl i else Sum.inr i) := by
  rfl

@[simp, grind =]
theorem mem_paritySetA_inl {n : ℕ} {i : Fin n} :
    Sum.inl i ∈ paritySetA n ↔ Even i.val :=
  mem_selectorSet_inl

@[simp, grind =]
theorem mem_paritySetA_inr {n : ℕ} {i : Fin n} :
    Sum.inr i ∈ paritySetA n ↔ Odd i.val :=
  mem_selectorSet_inr.trans Nat.not_even_iff_odd

/-- Full membership characterization of `paritySetA`. -/
theorem mem_paritySetA {n : ℕ} {x : Fin n ⊕ Fin n} :
    x ∈ paritySetA n ↔
      match x with
      | Sum.inl i => Even i.val
      | Sum.inr i => Odd i.val := by
  cases x <;> simp

/-- `paritySetA n` has cardinality `n`. -/
theorem card_paritySetA (n : ℕ) : #(paritySetA n) = n :=
  card_selectorSet _

/-- `paritySetA n` is an `n`-element independent set of `pendantPathGraph n`. -/
theorem paritySetA_mem_indepFinsets (n : ℕ) :
    paritySetA n ∈ indepFinsets (pendantPathGraph n) n := by
  refine selectorSet_mem_indepFinsets (fun i : Fin n ↦ Even i.val) fun i j hi hj hadj ↦ ?_
  rcases hi with ⟨a, ha⟩
  rcases hj with ⟨b, hb⟩
  rw [SimpleGraph.pathGraph_adj] at hadj
  omega

/-- The complementary alternating `n`-independent set
$A^c = \{x_i : i \text{ even}\} \cup \{p_i : i \text{ odd}\}$ of `pendantPathGraph n` (in 0-based
`Fin n` indexing: `Sum.inl i` when `Odd i.val` and `Sum.inr i` when `Even i.val`, avoiding $p_2$ =
`Sum.inr ⟨1, _⟩`). -/
def paritySetAc (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ if Odd i.val then Sum.inl i else Sum.inr i)

/-- Definitional presentation of `paritySetAc`. -/
theorem paritySetAc_def (n : ℕ) :
    paritySetAc n =
      Finset.univ.image (fun i : Fin n ↦ if Odd i.val then Sum.inl i else Sum.inr i) := by
  rfl

@[simp, grind =]
theorem mem_paritySetAc_inl {n : ℕ} {i : Fin n} :
    Sum.inl i ∈ paritySetAc n ↔ Odd i.val :=
  mem_selectorSet_inl

@[simp, grind =]
theorem mem_paritySetAc_inr {n : ℕ} {i : Fin n} :
    Sum.inr i ∈ paritySetAc n ↔ Even i.val :=
  mem_selectorSet_inr.trans Nat.not_odd_iff_even

/-- Full membership characterization of `paritySetAc`. -/
theorem mem_paritySetAc {n : ℕ} {x : Fin n ⊕ Fin n} :
    x ∈ paritySetAc n ↔
      match x with
      | Sum.inl i => Odd i.val
      | Sum.inr i => Even i.val := by
  cases x <;> simp

/-- `paritySetAc n` has cardinality `n`. -/
theorem card_paritySetAc (n : ℕ) : #(paritySetAc n) = n :=
  card_selectorSet _

/-- `paritySetAc n` is an `n`-element independent set of `pendantPathGraph n`. -/
theorem paritySetAc_mem_indepFinsets (n : ℕ) :
    paritySetAc n ∈ indepFinsets (pendantPathGraph n) n := by
  refine selectorSet_mem_indepFinsets (fun i : Fin n ↦ Odd i.val) fun i j hi hj hadj ↦ ?_
  rcases hi with ⟨a, ha⟩
  rcases hj with ⟨b, hb⟩
  rw [SimpleGraph.pathGraph_adj] at hadj
  omega

/-- `paritySetA n` and `paritySetAc n` are disjoint. -/
theorem disjoint_paritySetA_paritySetAc (n : ℕ) : Disjoint (paritySetA n) (paritySetAc n) := by
  rw [Finset.disjoint_left]
  intro x hxA hxAc
  rcases x with i | i
  · exact (Nat.not_odd_iff_even.mpr (mem_paritySetA_inl.mp hxA)) (mem_paritySetAc_inl.mp hxAc)
  · exact (Nat.not_odd_iff_even.mpr (mem_paritySetAc_inr.mp hxAc)) (mem_paritySetA_inr.mp hxA)

/-- Every `n`-element independent set `S` of `pendantPathGraph n` selects exactly one vertex from
each base–pendant pair `{Sum.inl i, Sum.inr i}`: `Sum.inr i ∈ S ↔ Sum.inl i ∉ S`. -/
private lemma mem_inr_iff_notMem_inl_of_mem_indepFinsets_self {n : ℕ} {S : Finset (Fin n ⊕ Fin n)}
    (hS : S ∈ indepFinsets (pendantPathGraph n) n) (i : Fin n) :
    Sum.inr i ∈ S ↔ Sum.inl i ∉ S := by
  have hS_ind := SimpleGraph.mem_indepSetsOfCard_iff.mp hS
  have hsum : ∑ j : Fin n, pairCount S j = ∑ _j : Fin n, 1 := by
    rw [← card_eq_sum_pairCount S, hS_ind.card_eq]
    simp
  have heq_one : pairCount S i = 1 :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ pairCount_le_one_of_isIndepSet hS_ind.isIndepSet j).mp
      hsum i (Finset.mem_univ i)
  by_cases hinl : Sum.inl i ∈ S <;> by_cases hinr : Sum.inr i ∈ S <;> simp_all [pairCount]

/-- **Uniqueness of disjoint `n`-independent pairs in `pendantPathGraph n`**: for `1 ≤ n`, if two
`n`-element independent sets `S` and `T` of `pendantPathGraph n` are disjoint, then
`(S = paritySetA n ∧ T = paritySetAc n)` or `(S = paritySetAc n ∧ T = paritySetA n)`. -/
theorem eq_paritySet_of_disjoint_pendantPathGraph {n : ℕ}
    (hn : 1 ≤ n) {S T : Finset (Fin n ⊕ Fin n)}
    (hS : S ∈ indepFinsets (pendantPathGraph n) n)
    (hT : T ∈ indepFinsets (pendantPathGraph n) n)
    (hdisj : Disjoint S T) :
    (S = paritySetA n ∧ T = paritySetAc n) ∨ (S = paritySetAc n ∧ T = paritySetA n) := by
  have hS_ind := SimpleGraph.mem_indepSetsOfCard_iff.mp hS
  have hT_ind := SimpleGraph.mem_indepSetsOfCard_iff.mp hT
  have hT_inl : ∀ i : Fin n, Sum.inl i ∈ T ↔ Sum.inl i ∉ S := by
    intro i
    constructor
    · intro hiT hiS
      exact Finset.disjoint_left.mp hdisj hiS hiT
    · intro hiS
      have hinrS : Sum.inr i ∈ S := (mem_inr_iff_notMem_inl_of_mem_indepFinsets_self hS i).mpr hiS
      have hinrT : Sum.inr i ∉ T := Finset.disjoint_left.mp hdisj hinrS
      by_contra hiT
      exact hinrT ((mem_inr_iff_notMem_inl_of_mem_indepFinsets_self hT i).mpr hiT)
  have hstep : ∀ k : ℕ, (hk : k + 1 < n) →
      (Sum.inl ⟨k + 1, hk⟩ ∈ S ↔ Sum.inl ⟨k, by omega⟩ ∉ S) := by
    intro k hk
    have hadj : (pendantPathGraph n).Adj (Sum.inl ⟨k, by omega⟩) (Sum.inl ⟨k + 1, hk⟩) := by
      simp [SimpleGraph.pathGraph_adj]
    constructor
    · intro hk1 hk0
      exact hS_ind.isIndepSet hk0 hk1 (by simp [Fin.ext_iff]) hadj
    · intro hnk0
      by_contra hnk1
      exact hT_ind.isIndepSet ((hT_inl _).mpr hnk0) ((hT_inl _).mpr hnk1)
        (by simp [Fin.ext_iff]) hadj
  let i₀ : Fin n := ⟨0, hn⟩
  have halt : ∀ k : ℕ, (hk : k < n) →
      (Sum.inl ⟨k, hk⟩ ∈ S ↔ (Even k ↔ Sum.inl i₀ ∈ S)) := by
    intro k
    induction k with
    | zero => intro _; simp [i₀]
    | succ k ih =>
      intro hk
      rw [hstep k hk, ih (by omega)]
      have hev : Even (k + 1) ↔ ¬ Even k := by rw [Nat.even_add_one]
      tauto
  by_cases h0 : Sum.inl i₀ ∈ S
  · left
    have hSeq : S = paritySetA n := by
      ext x
      rcases x with i | i
      · simpa [h0] using halt i.val i.isLt
      · rw [mem_inr_iff_notMem_inl_of_mem_indepFinsets_self hS i, mem_paritySetA_inr,
          ← Nat.not_even_iff_odd]
        have hiff := halt i.val i.isLt
        tauto
    refine ⟨hSeq, ?_⟩
    ext x
    rcases x with i | i
    · rw [hT_inl i, hSeq, mem_paritySetA_inl, mem_paritySetAc_inl, Nat.not_even_iff_odd]
    · rw [mem_inr_iff_notMem_inl_of_mem_indepFinsets_self hT i, hT_inl i, not_not, hSeq,
        mem_paritySetA_inl, mem_paritySetAc_inr]
  · right
    have hSeq : S = paritySetAc n := by
      ext x
      rcases x with i | i
      · have hiff := halt i.val i.isLt
        rw [mem_paritySetAc_inl, ← Nat.not_even_iff_odd]
        simpa [h0] using hiff
      · rw [mem_inr_iff_notMem_inl_of_mem_indepFinsets_self hS i, mem_paritySetAc_inr]
        have hiff := halt i.val i.isLt
        tauto
    refine ⟨hSeq, ?_⟩
    ext x
    rcases x with i | i
    · rw [hT_inl i, hSeq, mem_paritySetAc_inl, mem_paritySetA_inl, Nat.not_odd_iff_even]
    · rw [mem_inr_iff_notMem_inl_of_mem_indepFinsets_self hT i, hT_inl i, not_not, hSeq,
        mem_paritySetAc_inl, mem_paritySetA_inr]

/-- Unordered-pair formulation of `eq_paritySet_of_disjoint_pendantPathGraph`: any disjoint pair of
`n`-independent sets in `pendantPathGraph n` (`1 ≤ n`) equals `{paritySetA n, paritySetAc n}`. -/
theorem pair_eq_paritySet_of_disjoint_pendantPathGraph {n : ℕ}
    (hn : 1 ≤ n) {S T : Finset (Fin n ⊕ Fin n)}
    (hS : S ∈ indepFinsets (pendantPathGraph n) n)
    (hT : T ∈ indepFinsets (pendantPathGraph n) n)
    (hdisj : Disjoint S T) :
    ({S, T} : Finset (Finset (Fin n ⊕ Fin n))) = {paritySetA n, paritySetAc n} := by
  rcases eq_paritySet_of_disjoint_pendantPathGraph hn hS hT hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Finset.pair_comm _ _

/-- Removing `paritySetAc n` from `indepFinsets (pendantPathGraph n) n` yields an intersecting
`n`-independent family when `1 ≤ n`. -/
theorem isIntersectingIndep_indepFinsets_pendantPathGraph_erase_paritySetAc {n : ℕ}
    (hn : 1 ≤ n) :
    IsIntersectingIndep (pendantPathGraph n) n
      ((indepFinsets (pendantPathGraph n) n).erase (paritySetAc n)) := by
  rw [isIntersectingIndep_iff_not_disjoint]
  refine ⟨Finset.erase_subset _ _, fun S hS T hT hdisj ↦ ?_⟩
  obtain ⟨hS_ne, hS_mem⟩ := Finset.mem_erase.mp hS
  obtain ⟨hT_ne, hT_mem⟩ := Finset.mem_erase.mp hT
  rcases eq_paritySet_of_disjoint_pendantPathGraph hn hS_mem hT_mem hdisj with
    ⟨_, hTeq⟩ | ⟨hSeq, _⟩
  · exact hT_ne hTeq
  · exact hS_ne hSeq

/-- The auxiliary `n`-independent set $C = \{x_2, x_4\} \cup \{p_i : i \notin \{2, 4\}\}$ displayed
in the source proof (`Sum.inl i` when `i.val = 1 ∨ i.val = 3`, `Sum.inr i` otherwise). -/
def paperAuxSetC (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ if i.val = 1 ∨ i.val = 3 then Sum.inl i else Sum.inr i)

/-- Definitional presentation of `paperAuxSetC`. -/
theorem paperAuxSetC_def (n : ℕ) :
    paperAuxSetC n =
      Finset.univ.image
        (fun i : Fin n ↦ if i.val = 1 ∨ i.val = 3 then Sum.inl i else Sum.inr i) := by
  rfl

@[simp, grind =]
theorem mem_paperAuxSetC_inl {n : ℕ} {i : Fin n} :
    Sum.inl i ∈ paperAuxSetC n ↔ i.val = 1 ∨ i.val = 3 :=
  mem_selectorSet_inl

@[simp, grind =]
theorem mem_paperAuxSetC_inr {n : ℕ} {i : Fin n} :
    Sum.inr i ∈ paperAuxSetC n ↔ i.val ≠ 1 ∧ i.val ≠ 3 :=
  mem_selectorSet_inr.trans not_or

/-- Full membership characterization of `paperAuxSetC`. -/
theorem mem_paperAuxSetC {n : ℕ} {x : Fin n ⊕ Fin n} :
    x ∈ paperAuxSetC n ↔
      match x with
      | Sum.inl i => i.val = 1 ∨ i.val = 3
      | Sum.inr i => i.val ≠ 1 ∧ i.val ≠ 3 := by
  cases x <;> simp

/-- `paperAuxSetC n` has cardinality `n`. -/
theorem card_paperAuxSetC (n : ℕ) : #(paperAuxSetC n) = n :=
  card_selectorSet _

/-- `paperAuxSetC n` belongs to `indepFinsets (pendantPathGraph n) n`. -/
theorem paperAuxSetC_mem_indepFinsets (n : ℕ) :
    paperAuxSetC n ∈ indepFinsets (pendantPathGraph n) n := by
  refine selectorSet_mem_indepFinsets (fun i : Fin n ↦ i.val = 1 ∨ i.val = 3)
    fun i j hi hj hadj ↦ ?_
  rw [SimpleGraph.pathGraph_adj] at hadj
  omega

/-- At `n = 4`, the displayed set `paperAuxSetC 4` coincides with `paritySetAc 4`. -/
theorem paperAuxSetC_eq_paritySetAc_four : paperAuxSetC 4 = paritySetAc 4 := by
  ext x
  rcases x with i | i <;> simp [Nat.odd_iff, Nat.even_iff] <;> omega

/-- At `n = 5`, the displayed set `paperAuxSetC 5` coincides with `paritySetAc 5`. -/
theorem paperAuxSetC_eq_paritySetAc_five : paperAuxSetC 5 = paritySetAc 5 := by
  ext x
  rcases x with i | i <;> simp [Nat.odd_iff, Nat.even_iff] <;> omega

/-- For `6 ≤ n`, `paperAuxSetC n` is distinct from `paritySetAc n` (witnessed at index `5`,
1-based $x_6$). -/
theorem paperAuxSetC_ne_paritySetAc_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    paperAuxSetC n ≠ paritySetAc n := by
  intro heq
  have hmem := congrArg (fun S ↦ Sum.inl ⟨5, by omega⟩ ∈ S) heq
  simp [Nat.odd_iff] at hmem

/-- The repaired auxiliary `n`-independent set $C' = \{x_2\} \cup \{p_i : i \ne 2\}$
(`Sum.inl i` when `i.val = 1`, `Sum.inr i` otherwise), avoiding $p_2$ and remaining distinct from
`paritySetAc n` for every `4 ≤ n`. -/
def repairedAuxSetC (n : ℕ) : Finset (Fin n ⊕ Fin n) :=
  Finset.univ.image (fun i : Fin n ↦ if i.val = 1 then Sum.inl i else Sum.inr i)

/-- Definitional presentation of `repairedAuxSetC`. -/
theorem repairedAuxSetC_def (n : ℕ) :
    repairedAuxSetC n =
      Finset.univ.image (fun i : Fin n ↦ if i.val = 1 then Sum.inl i else Sum.inr i) := by
  rfl

@[simp, grind =]
theorem mem_repairedAuxSetC_inl {n : ℕ} {i : Fin n} :
    Sum.inl i ∈ repairedAuxSetC n ↔ i.val = 1 :=
  mem_selectorSet_inl

@[simp, grind =]
theorem mem_repairedAuxSetC_inr {n : ℕ} {i : Fin n} :
    Sum.inr i ∈ repairedAuxSetC n ↔ i.val ≠ 1 :=
  mem_selectorSet_inr

/-- Full membership characterization of `repairedAuxSetC`. -/
theorem mem_repairedAuxSetC {n : ℕ} {x : Fin n ⊕ Fin n} :
    x ∈ repairedAuxSetC n ↔
      match x with
      | Sum.inl i => i.val = 1
      | Sum.inr i => i.val ≠ 1 := by
  cases x <;> simp

/-- `repairedAuxSetC n` has cardinality `n`. -/
theorem card_repairedAuxSetC (n : ℕ) : #(repairedAuxSetC n) = n :=
  card_selectorSet _

/-- `repairedAuxSetC n` belongs to `indepFinsets (pendantPathGraph n) n`. -/
theorem repairedAuxSetC_mem_indepFinsets (n : ℕ) :
    repairedAuxSetC n ∈ indepFinsets (pendantPathGraph n) n := by
  refine selectorSet_mem_indepFinsets (fun i : Fin n ↦ i.val = 1) fun i j hi hj hadj ↦ ?_
  rw [SimpleGraph.pathGraph_adj] at hadj
  omega

/-- For `2 ≤ n`, `repairedAuxSetC n` avoids the second pendant vertex `Sum.inr ⟨1, _⟩` ($p_2$). -/
theorem second_pendant_notMem_repairedAuxSetC {n : ℕ} (hn : 2 ≤ n) :
    Sum.inr ⟨1, by omega⟩ ∉ repairedAuxSetC n := by
  simp

/-- For `4 ≤ n`, `repairedAuxSetC n` is distinct from `paritySetAc n` (witnessed at index `3`,
1-based $x_4$). -/
theorem repairedAuxSetC_ne_paritySetAc {n : ℕ} (hn : 4 ≤ n) :
    repairedAuxSetC n ≠ paritySetAc n := by
  intro heq
  have hmem := congrArg (fun S ↦ Sum.inl ⟨3, by omega⟩ ∈ S) heq
  simp [Nat.odd_iff] at hmem

/-- For all `4 ≤ n`, the pendant path graph `pendantPathGraph n` ($P_n^*$) is not `n`-EKR. -/
theorem not_isREKR_pendantPathGraph_self {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsREKR (pendantPathGraph n) n := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let p₂ : Fin n ⊕ Fin n := Sum.inr ⟨1, by omega⟩
  let 𝓛₂ := indepStar (pendantPathGraph n) n p₂
  let ℐ := indepFinsets (pendantPathGraph n) n
  let ℱ := ℐ.erase (paritySetAc n)
  have hℱ : IsIntersectingIndep (pendantPathGraph n) n ℱ :=
    isIntersectingIndep_indepFinsets_pendantPathGraph_erase_paritySetAc hn1
  have hAc_not_star : paritySetAc n ∉ 𝓛₂ := by
    rw [SimpleGraph.mem_indepStar_iff]
    rintro ⟨_, hp₂⟩
    have hev : Even (1 : ℕ) := mem_paritySetAc_inr.mp hp₂
    rw [Nat.even_iff] at hev
    omega
  have hC_not_star : repairedAuxSetC n ∉ 𝓛₂ := by
    rw [SimpleGraph.mem_indepStar_iff]
    rintro ⟨_, hp₂⟩
    exact second_pendant_notMem_repairedAuxSetC hn2 hp₂
  have hC_ne_Ac : repairedAuxSetC n ≠ paritySetAc n := repairedAuxSetC_ne_paritySetAc hn
  have hsub : insert (paritySetAc n) (insert (repairedAuxSetC n) 𝓛₂) ⊆ ℐ := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS'
    · exact paritySetAc_mem_indepFinsets n
    · rcases Finset.mem_insert.mp hS' with rfl | hS𝓛
      · exact repairedAuxSetC_mem_indepFinsets n
      · exact SimpleGraph.indepStar_subset_indepSetsOfCard _ _ _ hS𝓛
  have hAc_not_ins : paritySetAc n ∉ insert (repairedAuxSetC n) 𝓛₂ := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hC_ne_Ac.symm, hAc_not_star⟩
  have hcard_le : #𝓛₂ + 2 ≤ #ℐ := by
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem hAc_not_ins,
      Finset.card_insert_of_notMem hC_not_star] at hle
  have hcard_ℱ : #ℱ + 1 = #ℐ :=
    Finset.card_erase_add_one (paritySetAc_mem_indepFinsets n)
  refine not_isREKR_of_lt_card hℱ ?_
  rw [maxIndepStarCard_pendantPathGraph_eq_second hn2 n]
  change #𝓛₂ < #ℱ
  omega

/-- For all `4 ≤ n`, `pendantPathGraph n` is not strictly `n`-EKR. -/
theorem not_isStrictlyREKR_pendantPathGraph_self {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsStrictlyREKR (pendantPathGraph n) n :=
  not_isStrictlyREKR_of_not_isREKR (not_isREKR_pendantPathGraph_self hn)

end SelfN

/-! ### 5. Concrete benchmark instances -/

section Benchmarks

/-- Concrete benchmark instance (`k = 2, n = 8`): `pendantPathGraph 8` ($P_8^*$) is not `6`-EKR. -/
theorem not_isREKR_pendantPathGraph_eight_six : ¬ IsREKR (pendantPathGraph 8) 6 :=
  not_isREKR_pendantPathGraph_sub (k := 2) (by omega) (by omega)

/-- Concrete benchmark instance (`n = 6`): `pendantPathGraph 6` ($P_6^*$) is not `5`-EKR. -/
theorem not_isREKR_pendantPathGraph_six_five : ¬ IsREKR (pendantPathGraph 6) 5 :=
  not_isREKR_pendantPathGraph_pred (n := 6) (by omega)

/-- Concrete benchmark instance (`n = 4`): `pendantPathGraph 4` ($P_4^*$) is not `4`-EKR. -/
theorem not_isREKR_pendantPathGraph_four_four : ¬ IsREKR (pendantPathGraph 4) 4 :=
  not_isREKR_pendantPathGraph_self (n := 4) (by omega)

end Benchmarks

end Papers.arxiv_2510_22103
