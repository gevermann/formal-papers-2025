module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Maximum Percolation Time on
   the q-ary Hypercube", arXiv:2503.00990, https://arxiv.org/abs/2503.00990. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00990.Defs

/-!
# Infection Spread Lower Bounds for Pairs of Subcubes (`ST4`, `ST5`, `ST6`)

This module formalizes Lemmas `ST4`, `ST5`, and `ST6` from Section 3 of Fengxing Zhu,
*Maximum Percolation Time on the q-ary Hypercube* (`arXiv:2503.00990`), together with weight
comparison lemmas connecting `weightPrefixSuffix`, `weightSuffix`, `weightTwoBlock`, and `weight`.
All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **`ST4` (`not_mem_neighborBootstrapSet_prefix_suffix_of_weightTwoBlock`)**: lower bound for
   `[*]^k [0]^l ∪ [0]^k [*]^l`.
2. **`ST5` (`not_mem_neighborBootstrapSet_prefix_middleOne`)**: lower bounds for
   `[*]^k [0]^{l+1} ∪ [0]^k [*]^l i` (`i ≠ 0`), proved by block-swap and last-coordinate
   swap symmetry on `uniformHammingGraph`.
3. **`ST6` (`not_mem_neighborBootstrapSet_prefix_middleTwo`)**: lower bounds across all seven
   suffix regimes for `[*]^k [0]^{l+2} ∪ [0]^k [*]^l a b` (`a, b ≠ 0`).

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 485--612).

## Formalization Notes

In `main.tex:523` (proof of Lemma `ST5`), the claim that the neighbor
`z = [0]^k x_{k+1}⋯x_{n-1} j` is not in `A_t` fails when `j = i` because then
`z ∈ T = [0]^k [*]^l i ⊆ A_0 ⊆ A_t`. In that case, the last-coordinate neighbor
`y = x_1⋯x_{n-1} 0` fails to be in `A_t` by the same block-swap symmetry whenever the middle
block `[k, k+l)` has a nonzero coordinate (and if it does not, no `z` neighbor exists), so the
statement of Lemma `ST5` remains unconditionally valid.
-/

namespace Papers.arxiv_2503_00990

public section

open Finset SimpleGraph

section WeightLemmas

/-- `weightSuffix` is at most `weight`. -/
theorem weightSuffix_le_weight {n d q : ℕ} [NeZero q] (hd : d ≤ n) (a : Fin d → Fin q)
    (x : Fin n → Fin q) : weightSuffix hd a x ≤ weight x := by
  rw [weightSuffix_def, weight_def]
  split_ifs
  · refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
  · exact Nat.zero_le _

/-- `weightPrefixSuffix` is at most `weightSuffix`. -/
theorem weightPrefixSuffix_le_weightSuffix {n d q : ℕ} [NeZero q] (hd : d ≤ n) (n₁ : ℕ)
    (a : Fin d → Fin q) (x : Fin n → Fin q) :
    weightPrefixSuffix hd n₁ a x ≤ weightSuffix hd a x := by
  rw [weightPrefixSuffix_def, weightSuffix_def]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact False.elim (h₂ h₁.2)
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- `weightPrefixSuffix` is at most `weight`. -/
theorem weightPrefixSuffix_le_weight {n d q : ℕ} [NeZero q] (hd : d ≤ n) (n₁ : ℕ)
    (a : Fin d → Fin q) (x : Fin n → Fin q) : weightPrefixSuffix hd n₁ a x ≤ weight x :=
  (weightPrefixSuffix_le_weightSuffix hd n₁ a x).trans (weightSuffix_le_weight hd a x)

/-- When `x` has a nonzero coordinate in `[0, n₁)`, `weightPrefixSuffix` equals `weightSuffix`. -/
theorem weightPrefixSuffix_eq_weightSuffix {n d q : ℕ} [NeZero q] {hd : d ≤ n} {n₁ : ℕ}
    {a : Fin d → Fin q} {x : Fin n → Fin q} (hpre : ∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0) :
    weightPrefixSuffix hd n₁ a x = weightSuffix hd a x := by
  rw [weightPrefixSuffix_def, weightSuffix_def]; simp [hpre]

/-- `weightTwoBlock` is at most `weight`. -/
theorem weightTwoBlock_le_weight {n q : ℕ} [NeZero q]
    (n₁ n₂ : ℕ) (x : Fin n → Fin q) : weightTwoBlock n₁ n₂ x ≤ weight x := by
  rw [weightTwoBlock_def]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]

/-- When both `[0, n₁)` and `[n₁, n₁ + n₂)` contain a nonzero coordinate, `weightTwoBlock` equals
`weight`. -/
theorem weightTwoBlock_eq_weight {n q : ℕ} [NeZero q] {n₁ n₂ : ℕ} {x : Fin n → Fin q}
    (hpre : ∃ i : Fin n, i.1 < n₁ ∧ x i ≠ 0)
    (hmid : ∃ i : Fin n, n₁ ≤ i.1 ∧ i.1 < n₁ + n₂ ∧ x i ≠ 0) :
    weightTwoBlock n₁ n₂ x = weight x := by
  rw [weightTwoBlock_def]; simp [hpre, hmid]

private def blockWeight {n q : ℕ} [NeZero q] (m : ℕ) (x : Fin n → Fin q) : ℕ :=
  #{p : Fin n | p.1 < m ∧ x p ≠ 0}

private abbrev idxFst (k l : ℕ) : Fin (k + l + 2) := ⟨k + l, by omega⟩
private abbrev idxSnd (k l : ℕ) : Fin (k + l + 2) := ⟨k + l + 1, by omega⟩

private lemma idxFst_ne_idxSnd (k l : ℕ) : idxFst k l ≠ idxSnd k l :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv

private lemma ne_idxFst_of_lt {k l : ℕ} {p : Fin (k + l + 2)} (hp : p.1 < k) : p ≠ idxFst k l :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega

private lemma ne_idxSnd_of_lt {k l : ℕ} {p : Fin (k + l + 2)} (hp : p.1 < k) : p ≠ idxSnd k l :=
  fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega

private lemma blockWeight_update_zero {n q : ℕ} [NeZero q] {m : ℕ} {x : Fin n → Fin q} {p : Fin n}
    (hp : p.1 < m) (hx : x p ≠ 0) :
    blockWeight m (Function.update x p 0) + 1 = blockWeight m x := by
  have hfilt : (Finset.univ.filter fun r : Fin n ↦ r.1 < m ∧ Function.update x p 0 r ≠ 0) =
      (Finset.univ.filter fun r : Fin n ↦ r.1 < m ∧ x r ≠ 0).erase p := by
    ext r; by_cases hr : r = p <;> simp [hr]
  rw [blockWeight, hfilt, Finset.card_erase_add_one (by simp [hp, hx]), blockWeight]

private lemma blockWeight_le_of_eq_of_ne {n q : ℕ} [NeZero q] {m : ℕ} {x w : Fin n → Fin q}
    {p : Fin n} (hwp : w p ≠ 0) (heq : ∀ r, r ≠ p → x r = w r) :
    blockWeight m x ≤ blockWeight m w := by
  rw [blockWeight, blockWeight]; refine Finset.card_le_card fun r hr ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  refine ⟨hr.1, ?_⟩; by_cases hrp : r = p <;> [exact hrp ▸ hwp; exact (heq r hrp) ▸ hr.2]

private lemma blockWeight_update_ge {n q : ℕ} [NeZero q] {m : ℕ} {x w : Fin n → Fin q} {p : Fin n}
    (hp : m ≤ p.1) (heq : ∀ r, r ≠ p → x r = w r) :
    blockWeight m w = blockWeight m x := by
  rw [blockWeight, blockWeight]; refine congrArg Finset.card (Finset.ext fun r ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hrm : r.1 < m
  · simp [hrm, heq r (fun h ↦ by subst h; omega)]
  · simp [hrm]

private lemma exists_lt_of_blockWeight_pos {n q : ℕ} [NeZero q] {k l : ℕ} {x : Fin n → Fin q}
    (hpos : 0 < blockWeight (k + l) x) (hzero : ∀ r : Fin n, k ≤ r.1 → r.1 < k + l → x r = 0) :
    ∃ r : Fin n, r.1 < k ∧ x r ≠ 0 := by
  rw [blockWeight, Finset.card_pos] at hpos; obtain ⟨r, hr⟩ := hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact ⟨r, by_contra fun hge ↦ hr.2 (hzero r (Nat.le_of_not_lt hge) hr.1), hr.2⟩

private lemma update_eq_of_adj_at {ι α : Type*} [DecidableEq ι] {x w : ι → α} (p : ι)
    (heq : ∀ r, r ≠ p → x r = w r) : w = Function.update x p (w p) := by
  funext r; by_cases hr : r = p <;> simp [hr, fun h ↦ (heq r h).symm]

private lemma weightPrefixSuffix_one_eq_iff {k l q : ℕ} [NeZero q] {j : Fin q}
    {x : Fin (k + l + 1) → Fin q} {m : ℕ} (hm : 1 ≤ m) :
    m ≤ weightPrefixSuffix (d := 1) (by omega) k (fun _ ↦ j) x ↔
      (∃ p : Fin (k + l + 1), p.1 < k ∧ x p ≠ 0) ∧
        x (Fin.last (k + l)) = j ∧ m ≤ blockWeight (k + l) x := by
  rw [weightPrefixSuffix_def]
  have hsuf : (∀ r : Fin 1, x ⟨k + l + 1 - 1 + r.1, by omega⟩ = j) ↔
      x (Fin.last (k + l)) = j := ⟨fun h ↦ by convert h 0 using 2; ext; simp,
    fun h r ↦ by rw [Fin.eq_zero r]; convert h using 2; ext; simp⟩
  have hbw : #{p : Fin (k + l + 1) | p.1 < k + l + 1 - 1 ∧ x p ≠ 0} = blockWeight (k + l) x := by
    rw [blockWeight, show k + l + 1 - 1 = k + l by omega]
  split_ifs with h
  · rw [hsuf] at h; rw [hbw]; simp [h]
  · simp only [Nat.not_le.mpr hm, false_iff, not_and]
    intro h1 h2; exact False.elim (h ⟨h1, hsuf.mpr h2⟩)

private lemma le_weightPrefixSuffix_one {k l q : ℕ} [NeZero q] {j : Fin q}
    {x : Fin (k + l + 1) → Fin q} {m : ℕ}
    (hpre : ∃ p : Fin (k + l + 1), p.1 < k ∧ x p ≠ 0)
    (hsuf : x (Fin.last (k + l)) = j) (hm : m ≤ blockWeight (k + l) x) :
    m ≤ weightPrefixSuffix (d := 1) (by omega) k (fun _ ↦ j) x := by
  by_cases hm0 : m = 0
  · subst hm0; exact Nat.zero_le _
  · exact (weightPrefixSuffix_one_eq_iff (Nat.pos_of_ne_zero hm0)).mpr ⟨hpre, hsuf, hm⟩

private lemma weightPrefixSuffix_two_eq_iff {k l q : ℕ} [NeZero q] {u v : Fin q}
    {x : Fin (k + l + 2) → Fin q} {m : ℕ} (hm : 1 ≤ m) :
    m ≤ weightPrefixSuffix (d := 2) (by omega) k ![u, v] x ↔
      (∃ p : Fin (k + l + 2), p.1 < k ∧ x p ≠ 0) ∧
        x (idxFst k l) = u ∧ x (idxSnd k l) = v ∧ m ≤ blockWeight (k + l) x := by
  rw [weightPrefixSuffix_def]
  have hsuf : (∀ r : Fin 2, x ⟨k + l + 2 - 2 + r.1, by omega⟩ = ![u, v] r) ↔
      x (idxFst k l) = u ∧ x (idxSnd k l) = v := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hu, hv⟩ r ↦ ?_⟩
    · simpa using (by convert h 0 using 2; ext; simp : x (idxFst k l) = ![u, v] 0)
    · simpa using (by convert h 1 using 2; ext; simp : x (idxSnd k l) = ![u, v] 1)
    · fin_cases r <;> simpa using ‹_›
  have hbw : #{p : Fin (k + l + 2) | p.1 < k + l + 2 - 2 ∧ x p ≠ 0} = blockWeight (k + l) x := by
    rw [blockWeight, show k + l + 2 - 2 = k + l by omega]
  split_ifs with h
  · rw [hsuf] at h; rw [hbw]; simp [h]
  · simp only [Nat.not_le.mpr hm, false_iff, not_and]
    intro h1 h2 h3; exact False.elim (h ⟨h1, hsuf.mpr ⟨h2, h3⟩⟩)

private lemma le_weightPrefixSuffix_two {k l q : ℕ} [NeZero q] {u v : Fin q}
    {x : Fin (k + l + 2) → Fin q} {m : ℕ}
    (hpre : ∃ p : Fin (k + l + 2), p.1 < k ∧ x p ≠ 0)
    (hu : x (idxFst k l) = u) (hv : x (idxSnd k l) = v)
    (hm : m ≤ blockWeight (k + l) x) :
    m ≤ weightPrefixSuffix (d := 2) (by omega) k ![u, v] x := by
  by_cases hm0 : m = 0
  · subst hm0; exact Nat.zero_le _
  · exact (weightPrefixSuffix_two_eq_iff (Nat.pos_of_ne_zero hm0)).mpr ⟨hpre, hu, hv, hm⟩

end WeightLemmas

section Symmetry

private lemma not_mem_neighborBootstrapSet_succ_of_subsingleton {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {t : ℕ} {x : V}
    (hx : x ∉ G.neighborBootstrapSet 2 S t)
    (huniq : ∀ w₁ ∈ G.neighborBootstrapSet 2 S t, G.Adj x w₁ →
      ∀ w₂ ∈ G.neighborBootstrapSet 2 S t, G.Adj x w₂ → w₁ = w₂) :
    x ∉ G.neighborBootstrapSet 2 S (t + 1) := by
  classical
  rw [neighborBootstrapSet_succ, mem_neighborBootstrapStep]; push Not; refine ⟨hx, ?_⟩
  have hle : #{w ∈ G.neighborBootstrapSet 2 S t | G.Adj x w} ≤ 1 := by
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
    simp only [Finset.mem_filter] at hw₁ hw₂
    exact huniq w₁ hw₁.1 hw₁.2 w₂ hw₂.1 hw₂.2
  omega

private lemma not_mem_neighborBootstrapSet_succ_of_forall_eq {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {t : ℕ} {x : V}
    (hx : x ∉ G.neighborBootstrapSet 2 S t)
    (huniq : ∃ y : V, ∀ w ∈ G.neighborBootstrapSet 2 S t, G.Adj x w → w = y) :
    x ∉ G.neighborBootstrapSet 2 S (t + 1) :=
  huniq.elim fun _ hy ↦
    not_mem_neighborBootstrapSet_succ_of_subsingleton hx fun w₁ hw₁ h₁ w₂ hw₂ h₂ ↦
      (hy w₁ hw₁ h₁).trans (hy w₂ hw₂ h₂).symm

private lemma mem_neighborBootstrapSet_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) {S₁ : Finset V₁} {S₂ : Finset V₂} (hmap : ∀ u, u ∈ S₁ ↔ φ u ∈ S₂)
    (t : ℕ) (x : V₁) :
    x ∈ G₁.neighborBootstrapSet 2 S₁ t ↔ φ x ∈ G₂.neighborBootstrapSet 2 S₂ t := by
  classical
  have hs : S₁.map φ.toEquiv.toEmbedding = S₂ := by
    ext y; obtain ⟨u, rfl⟩ := φ.toEquiv.surjective y
    rw [Finset.mem_map_equiv]; change φ.symm (φ u) ∈ S₁ ↔ φ u ∈ S₂
    rw [RelIso.symm_apply_apply]; exact hmap u
  have hiso := Iso.map_neighborBootstrapSet φ 2 S₁ t
  rw [hs] at hiso; rw [← hiso, Finset.mem_map_equiv]
  change _ ↔ φ.symm (φ x) ∈ _; rw [RelIso.symm_apply_apply]

private def swapBlocksFn (k l d : ℕ) (p : Fin (k + l + d)) : Fin (l + k + d) :=
  if _ : p.1 < k then ⟨l + p.1, by omega⟩
  else if _ : p.1 < k + l then ⟨p.1 - k, by omega⟩
  else ⟨p.1, by omega⟩

private lemma swapBlocksFn_lt {k l d : ℕ} (p : Fin (k + l + d)) (hp : p.1 < k) :
    (swapBlocksFn k l d p).1 = l + p.1 := by simp [swapBlocksFn, hp]

private lemma swapBlocksFn_mid {k l d : ℕ} (p : Fin (k + l + d)) (h1 : k ≤ p.1)
    (h2 : p.1 < k + l) : (swapBlocksFn k l d p).1 = p.1 - k := by
  simp [swapBlocksFn, Nat.not_lt.mpr h1, h2]

private lemma swapBlocksFn_ge {k l d : ℕ} (p : Fin (k + l + d)) (hp : k + l ≤ p.1) :
    (swapBlocksFn k l d p).1 = p.1 := by
  simp [swapBlocksFn, Nat.not_lt.mpr (by omega : k ≤ p.1), Nat.not_lt.mpr hp]

private lemma swapBlocksFn_left_inv (k l d : ℕ) (p : Fin (k + l + d)) :
    swapBlocksFn l k d (swapBlocksFn k l d p) = p := by
  ext; by_cases h1 : p.1 < k
  · have hq := swapBlocksFn_lt p h1; rw [swapBlocksFn_mid _ (by omega) (by omega), hq]; omega
  · have hk : k ≤ p.1 := Nat.le_of_not_lt h1
    by_cases h2 : p.1 < k + l
    · have hq := swapBlocksFn_mid p hk h2; rw [swapBlocksFn_lt _ (by omega), hq]; omega
    · have hq := swapBlocksFn_ge p (Nat.le_of_not_lt h2); rw [swapBlocksFn_ge _ (by omega), hq]

private def swapBlocksEquiv (k l d : ℕ) : Fin (k + l + d) ≃ Fin (l + k + d) where
  toFun := swapBlocksFn k l d
  invFun := swapBlocksFn l k d
  left_inv := swapBlocksFn_left_inv k l d
  right_inv := swapBlocksFn_left_inv l k d

private lemma swapBlocksEquiv_lt_iff {k l d : ℕ} (p : Fin (k + l + d)) :
    (swapBlocksEquiv k l d p).1 < l + k ↔ p.1 < k + l := by
  change (swapBlocksFn k l d p).1 < l + k ↔ p.1 < k + l
  by_cases h1 : p.1 < k
  · rw [swapBlocksFn_lt p h1]; omega
  · have hk : k ≤ p.1 := Nat.le_of_not_lt h1
    by_cases h2 : p.1 < k + l
    · rw [swapBlocksFn_mid p hk h2]; omega
    · rw [swapBlocksFn_ge p (Nat.le_of_not_lt h2)]; omega

private lemma piHammingGraphCongr_apply_coord {ι₁ ι₂ : Type*} {β₁ : ι₁ → Type*}
    {β₂ : ι₂ → Type*} (eι : ι₁ ≃ ι₂) (eβ : ∀ i, β₁ i ≃ β₂ (eι i))
    (x : ∀ i, β₁ i) (i : ι₁) :
    piHammingGraphCongr eι eβ x (eι i) = eβ i (x i) := by
  have h := piHammingGraphCongr_symm_apply eι eβ (piHammingGraphCongr eι eβ x) i
  rw [RelIso.symm_apply_apply] at h; exact (Equiv.symm_apply_eq (eβ i)).mp h.symm

private noncomputable def swapBlocksIso (k l d q : ℕ)
    (eβ : Fin (k + l + d) → Fin q ≃ Fin q) :
    uniformHammingGraph (k + l + d) q ≃g uniformHammingGraph (l + k + d) q :=
  piHammingGraphCongr (β₁ := fun _ ↦ Fin q) (β₂ := fun _ ↦ Fin q) (swapBlocksEquiv k l d) eβ

private lemma swapBlocksIso_comp {k l d q : ℕ}
    (e₁ : Fin (k + l + d) → Fin q ≃ Fin q) (e₂ : Fin (l + k + d) → Fin q ≃ Fin q)
    (he : ∀ (p : Fin (k + l + d)) (c : Fin q), e₂ (swapBlocksEquiv k l d p) (e₁ p c) = c)
    (x : Fin (k + l + d) → Fin q) :
    swapBlocksIso l k d q e₂ (swapBlocksIso k l d q e₁ x) = x := by
  funext r
  have h1 := piHammingGraphCongr_apply_coord (β₁ := fun _ ↦ Fin q) (β₂ := fun _ ↦ Fin q)
    (swapBlocksEquiv k l d) e₁ x r
  change swapBlocksIso k l d q e₁ x (swapBlocksEquiv k l d r) = e₁ r (x r) at h1
  have h2 := piHammingGraphCongr_apply_coord (β₁ := fun _ ↦ Fin q) (β₂ := fun _ ↦ Fin q)
    (swapBlocksEquiv l k d) e₂ (swapBlocksIso k l d q e₁ x) (swapBlocksEquiv k l d r)
  have hsw : swapBlocksEquiv l k d (swapBlocksEquiv k l d r) = r := swapBlocksFn_left_inv k l d r
  change swapBlocksIso l k d q e₂ (swapBlocksIso k l d q e₁ x)
    (swapBlocksEquiv l k d (swapBlocksEquiv k l d r)) = _ at h2
  rw [hsw] at h2; rw [h2, h1, he r (x r)]

private lemma swapBlocksIso_apply_lt {k l d q : ℕ}
    (eβ : Fin (k + l + d) → Fin q ≃ Fin q)
    (heβ : ∀ p : Fin (k + l + d), p.1 < k + l → eβ p = Equiv.refl (Fin q))
    (x : Fin (k + l + d) → Fin q) (r : Fin (l + k + d)) (hr : r.1 < l) :
    swapBlocksIso k l d q eβ x r = x ⟨k + r.1, by omega⟩ := by
  have h1 := piHammingGraphCongr_apply_coord (β₁ := fun _ ↦ Fin q) (β₂ := fun _ ↦ Fin q)
    (swapBlocksEquiv k l d) eβ x ⟨k + r.1, by omega⟩
  have hsw : swapBlocksEquiv k l d ⟨k + r.1, by omega⟩ = r := by
    ext; change (swapBlocksFn k l d _).1 = r.1
    rw [swapBlocksFn_mid _ (by dsimp; omega) (by dsimp; omega)]; dsimp; omega
  rw [hsw, heβ _ (by dsimp; omega), Equiv.refl_apply] at h1; exact h1

private lemma swapBlocksIso_apply_mid {k l d q : ℕ}
    (eβ : Fin (k + l + d) → Fin q ≃ Fin q)
    (heβ : ∀ p : Fin (k + l + d), p.1 < k + l → eβ p = Equiv.refl (Fin q))
    (x : Fin (k + l + d) → Fin q) (r : Fin (l + k + d)) (hr1 : l ≤ r.1) (hr2 : r.1 < l + k) :
    swapBlocksIso k l d q eβ x r = x ⟨r.1 - l, by omega⟩ := by
  have h1 := piHammingGraphCongr_apply_coord (β₁ := fun _ ↦ Fin q) (β₂ := fun _ ↦ Fin q)
    (swapBlocksEquiv k l d) eβ x ⟨r.1 - l, by omega⟩
  have hsw : swapBlocksEquiv k l d ⟨r.1 - l, by omega⟩ = r := by
    ext; change (swapBlocksFn k l d _).1 = r.1
    rw [swapBlocksFn_lt _ (by dsimp; omega)]; dsimp; omega
  rw [hsw, heβ _ (by dsimp; omega), Equiv.refl_apply] at h1; exact h1

private lemma swapBlocksIso_apply_ge {k l d q : ℕ}
    (eβ : Fin (k + l + d) → Fin q ≃ Fin q) (x : Fin (k + l + d) → Fin q)
    (p : Fin (k + l + d)) (r : Fin (l + k + d)) (hp : k + l ≤ p.1) (hpr : p.1 = r.1) :
    swapBlocksIso k l d q eβ x r = eβ p (x p) := by
  have h1 := piHammingGraphCongr_apply_coord (β₁ := fun _ ↦ Fin q) (β₂ := fun _ ↦ Fin q)
    (swapBlocksEquiv k l d) eβ x p
  have hsw : swapBlocksEquiv k l d p = r := by
    ext; change (swapBlocksFn k l d p).1 = r.1; rw [swapBlocksFn_ge _ hp, hpr]
  rw [hsw] at h1; exact h1

private lemma blockWeight_swapBlocksIso {k l d q : ℕ} [NeZero q]
    (eβ : Fin (k + l + d) → Fin q ≃ Fin q)
    (heβ : ∀ p : Fin (k + l + d), p.1 < k + l → eβ p = Equiv.refl (Fin q))
    (x : Fin (k + l + d) → Fin q) :
    blockWeight (l + k) (swapBlocksIso k l d q eβ x) = blockWeight (k + l) x := by
  rw [blockWeight, blockWeight]
  refine Finset.card_bij (fun r _ ↦ (swapBlocksEquiv k l d).symm r)
    (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ (swapBlocksEquiv k l d).symm.injective h)
    (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    have hlt : ((swapBlocksEquiv k l d).symm r).1 < k + l := by
      rw [← swapBlocksEquiv_lt_iff (k := k) (l := l) (d := d), Equiv.apply_symm_apply]; exact hr.1
    refine ⟨hlt, ?_⟩
    have hcoord : swapBlocksIso k l d q eβ x r = x ((swapBlocksEquiv k l d).symm r) := by
      have h := piHammingGraphCongr_apply_coord (β₁ := fun _ ↦ Fin q) (β₂ := fun _ ↦ Fin q)
        (swapBlocksEquiv k l d) eβ x ((swapBlocksEquiv k l d).symm r)
      rw [Equiv.apply_symm_apply, heβ _ hlt, Equiv.refl_apply] at h; exact h
    rw [← hcoord]; exact hr.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨swapBlocksEquiv k l d p, ⟨(swapBlocksEquiv_lt_iff p).mpr hp.1, ?_⟩,
      (swapBlocksEquiv k l d).symm_apply_apply p⟩
    have hcoord : swapBlocksIso k l d q eβ x (swapBlocksEquiv k l d p) = x p := by
      have h := piHammingGraphCongr_apply_coord (β₁ := fun _ ↦ Fin q) (β₂ := fun _ ↦ Fin q)
        (swapBlocksEquiv k l d) eβ x p
      rw [heβ p hp.1, Equiv.refl_apply] at h; exact h
    rw [hcoord]; exact hp.2

end Symmetry

section ST4

/-- Lemma `ST4` (`main.tex:485`): any vertex `x` with `weightTwoBlock k l x ≥ t + 2` is not
infected by time `t` starting from `prefixStarCube k l q ∪ suffixStarCube k l q`. -/
theorem not_mem_neighborBootstrapSet_prefix_suffix_of_weightTwoBlock
    {k l q : ℕ} [NeZero q] {t : ℕ} {x : Fin (k + l) → Fin q}
    (hx : t + 2 ≤ weightTwoBlock k l x) :
    x ∉ (uniformHammingGraph (k + l) q).neighborBootstrapSet 2
      ((prefixStarCube k l q).vertFinset ∪ (suffixStarCube k l q).vertFinset) t := by
  induction t generalizing x with
  | zero =>
    have hpos : 0 < weightTwoBlock k l x := by omega
    rw [weightTwoBlock_def] at hpos; split_ifs at hpos with hcond
    · obtain ⟨⟨i₁, hi₁, hx₁⟩, ⟨i₂, hi₂k, _, hx₂⟩⟩ := hcond
      rw [neighborBootstrapSet_zero, Finset.mem_union, HammingSubcube.mem_vertFinset_iff,
        HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube, mem_verts_suffixStarCube]
      push Not; exact ⟨⟨i₂, hi₂k, hx₂⟩, ⟨i₁, hi₁, hx₁⟩⟩
    · simp at hpos
  | succ t ih =>
    have hnot := ih (by omega : t + 2 ≤ weightTwoBlock k l x)
    have hxpos : 0 < weightTwoBlock k l x := by omega
    rw [weightTwoBlock_def] at hxpos; split_ifs at hxpos with hcond
    swap; · simp at hxpos
    have hwx := weightTwoBlock_eq_weight hcond.1 hcond.2
    have hxw : t + 3 ≤ weight x := by omega
    refine not_mem_neighborBootstrapSet_succ_of_subsingleton hnot
      fun w₁ hw₁ hadj₁ w₂ hw₂ hadj₂ ↦ ?_
    have hprop : ∀ w ∈ (uniformHammingGraph (k + l) q).neighborBootstrapSet 2
        ((prefixStarCube k l q).vertFinset ∪ (suffixStarCube k l q).vertFinset) t,
        (uniformHammingGraph (k + l) q).Adj x w →
        ∃ p : Fin (k + l), w = Function.update x p 0 ∧ x p ≠ 0 ∧
          ((p.1 < k ∧ ∀ r : Fin (k + l), r.1 < k → x r ≠ 0 → r = p) ∨
           (k ≤ p.1 ∧ ∀ r : Fin (k + l), k ≤ r.1 → x r ≠ 0 → r = p)) := by
      intro w hw hadj
      rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, hne, heq⟩ := hadj
      have hwp0 : w p = 0 := by
        by_contra hwp
        have hcondw : (∃ r : Fin (k + l), r.1 < k ∧ w r ≠ 0) ∧
            (∃ r : Fin (k + l), k ≤ r.1 ∧ r.1 < k + l ∧ w r ≠ 0) := by
          refine ⟨?_, ?_⟩
          · obtain ⟨r, hr1, hr2⟩ := hcond.1; refine ⟨r, hr1, ?_⟩
            by_cases hrp : r = p <;> [exact hrp ▸ hwp; exact (heq r hrp) ▸ hr2]
          · obtain ⟨r, hr1, hr2, hr3⟩ := hcond.2; refine ⟨r, hr1, hr2, ?_⟩
            by_cases hrp : r = p <;> [exact hrp ▸ hwp; exact (heq r hrp) ▸ hr3]
        have hwt : weight x ≤ weight w := by
          rw [weight_def, weight_def]; refine Finset.card_le_card fun r hr ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          by_cases hrp : r = p <;> [exact hrp ▸ hwp; exact (heq r hrp) ▸ hr]
        have hwtw := weightTwoBlock_eq_weight hcondw.1 hcondw.2
        exact ih (by omega) hw
      have hxp : x p ≠ 0 := by rwa [hwp0] at hne
      have hwupd : w = Function.update x p 0 := by simpa [hwp0] using update_eq_of_adj_at p heq
      have hwy : weight w + 1 = weight x := by rw [hwupd]; exact weight_update_zero hxp
      have hnotw : ¬ ((∃ r : Fin (k + l), r.1 < k ∧ w r ≠ 0) ∧
          (∃ r : Fin (k + l), k ≤ r.1 ∧ r.1 < k + l ∧ w r ≠ 0)) := fun hcondw ↦
        ih (by have := weightTwoBlock_eq_weight hcondw.1 hcondw.2; omega) hw
      refine ⟨p, hwupd, hxp, ?_⟩; by_cases hpk : p.1 < k
      · left; refine ⟨hpk, fun r hrk hxr ↦ ?_⟩; by_contra hrp; apply hnotw
        refine ⟨⟨r, hrk, by rw [hwupd, Function.update_of_ne hrp]; exact hxr⟩, ?_⟩
        obtain ⟨r₂, hr₂k, hr₂lt, hxr₂⟩ := hcond.2
        exact ⟨r₂, hr₂k, hr₂lt, by
          rw [hwupd, Function.update_of_ne (fun h ↦ by subst h; omega)]; exact hxr₂⟩
      · right; refine ⟨Nat.le_of_not_lt hpk, fun r hrk hxr ↦ ?_⟩; by_contra hrp; apply hnotw
        refine ⟨?_, ⟨r, hrk, r.isLt, by rw [hwupd, Function.update_of_ne hrp]; exact hxr⟩⟩
        obtain ⟨r₁, hr₁lt, hxr₁⟩ := hcond.1
        exact ⟨r₁, hr₁lt, by
          rw [hwupd, Function.update_of_ne (fun h ↦ by subst h; omega)]; exact hxr₁⟩
    have hcontra : ∀ {q₁ q₂ : Fin (k + l)}, (∀ r : Fin (k + l), r.1 < k → x r ≠ 0 → r = q₁) →
        (∀ r : Fin (k + l), k ≤ r.1 → x r ≠ 0 → r = q₂) → False := by
      intro q₁ q₂ hq₁ hq₂
      have hsub : (Finset.univ.filter fun r : Fin (k + l) ↦ x r ≠ 0) ⊆ {q₁, q₂} := by
        intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hr ⊢
        by_cases hrk : r.1 < k
        · exact Or.inl (hq₁ r hrk hr)
        · exact Or.inr (hq₂ r (Nat.le_of_not_lt hrk) hr)
      have hle2 : weight x ≤ 2 := by
        rw [weight_def]; exact (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    obtain ⟨p₁, rfl, _, hp₁⟩ := hprop w₁ hw₁ hadj₁
    obtain ⟨p₂, rfl, hxp₂, hp₂⟩ := hprop w₂ hw₂ hadj₂
    rcases hp₁ with ⟨_, huniq₁⟩ | ⟨_, huniq₁⟩ <;>
      rcases hp₂ with ⟨hp₂lt, _⟩ | ⟨hp₂ge, huniq₂⟩
    · rw [huniq₁ p₂ hp₂lt hxp₂]
    · exact False.elim (hcontra huniq₁ huniq₂)
    · exact False.elim (hcontra ‹∀ r, r.1 < k → x r ≠ 0 → r = p₂› huniq₁)
    · rw [huniq₁ p₂ hp₂ge hxp₂]

end ST4

section ST5

private noncomputable def B₁ (k l q : ℕ) [NeZero q] (i : Fin q) (t : ℕ) :
    Finset (Fin (k + l + 1) → Fin q) :=
  (uniformHammingGraph (k + l + 1) q).neighborBootstrapSet 2
    ((prefixStarCube k (l + 1) q).vertFinset ∪ (middleStarCubeOne k l q i).vertFinset) t

private lemma mem_B₁_zero_iff {k l q : ℕ} [NeZero q] {i : Fin q}
    {w : Fin (k + l + 1) → Fin q} :
    w ∈ B₁ k l q i 0 ↔ (∀ r : Fin (k + l + 1), k ≤ r.1 → w r = 0) ∨
      ((∀ r : Fin (k + l + 1), r.1 < k → w r = 0) ∧ w (Fin.last (k + l)) = i) := by
  rw [B₁, neighborBootstrapSet_zero, Finset.mem_union, HammingSubcube.mem_vertFinset_iff,
    HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube, mem_verts_middleStarCubeOne]; rfl

private lemma not_mem_B₁_succ_of_subsingleton {k l q : ℕ} [NeZero q] {i : Fin q} {t : ℕ}
    {x : Fin (k + l + 1) → Fin q} (hx : x ∉ B₁ k l q i t)
    (huniq : ∀ w₁ ∈ B₁ k l q i t, (uniformHammingGraph (k + l + 1) q).Adj x w₁ →
      ∀ w₂ ∈ B₁ k l q i t, (uniformHammingGraph (k + l + 1) q).Adj x w₂ → w₁ = w₂) :
    x ∉ B₁ k l q i (t + 1) := by
  rw [B₁] at hx huniq ⊢
  exact not_mem_neighborBootstrapSet_succ_of_subsingleton hx huniq

private lemma not_mem_B₁_succ_of_forall_eq {k l q : ℕ} [NeZero q] {i : Fin q} {t : ℕ}
    {x : Fin (k + l + 1) → Fin q} (hx : x ∉ B₁ k l q i t)
    (huniq : ∃ y, ∀ w ∈ B₁ k l q i t, (uniformHammingGraph (k + l + 1) q).Adj x w → w = y) :
    x ∉ B₁ k l q i (t + 1) := by
  rw [B₁] at hx huniq ⊢; exact not_mem_neighborBootstrapSet_succ_of_forall_eq hx huniq

private def swapOneAlphabet (k l q : ℕ) [NeZero q] (i : Fin q) (p : Fin (k + l + 1)) :
    Fin q ≃ Fin q :=
  if p.1 < k + l then Equiv.refl (Fin q) else Equiv.swap 0 i

private lemma swapOneAlphabet_lt {k l q : ℕ} [NeZero q] (i : Fin q) (p : Fin (k + l + 1))
    (hp : p.1 < k + l) : swapOneAlphabet k l q i p = Equiv.refl (Fin q) := by
  simp [swapOneAlphabet, hp]

private noncomputable def swapOneIso (k l q : ℕ) [NeZero q] (i : Fin q) :
    uniformHammingGraph (k + l + 1) q ≃g uniformHammingGraph (l + k + 1) q :=
  swapBlocksIso k l 1 q (swapOneAlphabet k l q i)

private lemma swapOneIso_apply_last {k l q : ℕ} [NeZero q] {i : Fin q}
    {x : Fin (k + l + 1) → Fin q} :
    swapOneIso k l q i x (Fin.last (l + k)) = Equiv.swap 0 i (x (Fin.last (k + l))) := by
  rw [swapOneIso, swapBlocksIso_apply_ge _ _ (Fin.last (k + l)) (Fin.last (l + k)) (by simp)
    (by simp; omega)]; simp [swapOneAlphabet]

private lemma swapOneIso_comp {k l q : ℕ} [NeZero q] (i : Fin q) (x : Fin (k + l + 1) → Fin q) :
    swapOneIso l k q i (swapOneIso k l q i x) = x := by
  refine swapBlocksIso_comp _ _ (fun p c ↦ ?_) x
  by_cases hp : p.1 < k + l
  · have hq : (swapBlocksEquiv k l 1 p).1 < l + k := (swapBlocksEquiv_lt_iff p).mpr hp
    simp [swapOneAlphabet, hp, hq]
  · have hq : ¬ (swapBlocksEquiv k l 1 p).1 < l + k := by
      rw [swapBlocksEquiv_lt_iff]; exact hp
    simp only [swapOneAlphabet, hp, ↓reduceIte, hq]
    have h := (Equiv.swap (0 : Fin q) i).apply_symm_apply c; rwa [Equiv.symm_swap] at h

private lemma swapOne_seed_fwd {k l q : ℕ} [NeZero q] (i : Fin q) (u : Fin (k + l + 1) → Fin q)
    (hu : u ∈ (prefixStarCube k (l + 1) q).vertFinset ∪
      (middleStarCubeOne k l q i).vertFinset) :
    swapOneIso k l q i u ∈ (prefixStarCube l (k + 1) q).vertFinset ∪
      (middleStarCubeOne l k q i).vertFinset := by
  have hα := swapOneAlphabet_lt (k := k) (l := l) i
  simp only [Finset.mem_union, HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube,
    mem_verts_middleStarCubeOne] at hu ⊢
  rcases hu with huS | ⟨huT, hlast⟩
  · refine Or.inr ⟨fun r hr ↦ ?_, ?_⟩
    · rw [swapOneIso, swapBlocksIso_apply_lt _ hα _ r hr]
      exact huS ⟨k + r.1, by omega⟩ (by dsimp; omega)
    · rw [swapOneIso_apply_last, huS (Fin.last (k + l)) (by simp), Equiv.swap_apply_left]
  · refine Or.inl fun r hr ↦ ?_
    by_cases hrlk : r.1 < l + k
    · rw [swapOneIso, swapBlocksIso_apply_mid _ hα _ r hr hrlk]
      exact huT ⟨r.1 - l, by omega⟩ (by dsimp; omega)
    · have hrlast : r = Fin.last (l + k) := Fin.ext (by simp; omega)
      subst hrlast; rw [swapOneIso_apply_last, hlast, Equiv.swap_apply_right]

private lemma mem_neighborBootstrapSet_swapOneIso_iff {k l q : ℕ} [NeZero q] (i : Fin q)
    (t : ℕ) (x : Fin (k + l + 1) → Fin q) :
    x ∈ B₁ k l q i t ↔ swapOneIso k l q i x ∈ B₁ l k q i t := by
  rw [B₁, B₁]
  refine mem_neighborBootstrapSet_congr (swapOneIso k l q i) (fun u ↦ ⟨swapOne_seed_fwd i u,
    fun h ↦ by have := swapOne_seed_fwd i _ h; rwa [swapOneIso_comp] at this⟩) t x

private lemma classify_neighbor_one {k l q : ℕ} [NeZero q] (i j : Fin q)
    {x w : Fin (k + l + 1) → Fin q}
    (hpre : ∃ p₀ : Fin (k + l + 1), p₀.1 < k ∧ x p₀ ≠ 0)
    (hlast : x (Fin.last (k + l)) = j)
    (hadj : (uniformHammingGraph (k + l + 1) q).Adj x w) :
    (w (Fin.last (k + l)) ≠ j ∧
      w = Function.update x (Fin.last (k + l)) (w (Fin.last (k + l))) ∧
      (∃ r : Fin (k + l + 1), r.1 < k ∧ w r ≠ 0) ∧
      blockWeight (k + l) w = blockWeight (k + l) x) ∨
    (w (Fin.last (k + l)) = j ∧ (∃ r : Fin (k + l + 1), r.1 < k ∧ w r ≠ 0) ∧
      blockWeight (k + l) x ≤ blockWeight (k + l) w + 1) ∨
    (∃ p : Fin (k + l + 1), p.1 < k ∧ x p ≠ 0 ∧
      (∀ r : Fin (k + l + 1), r.1 < k → x r ≠ 0 → r = p) ∧
      w = Function.update x p 0 ∧
      blockWeight (l + k) (swapOneIso k l q i w) + 1 = blockWeight (k + l) x ∧
      (∀ r : Fin (l + k + 1), l ≤ r.1 → r.1 < l + k → swapOneIso k l q i w r = 0) ∧
      swapOneIso k l q i w (Fin.last (l + k)) = Equiv.swap 0 i j) := by
  obtain ⟨p₀, hp₀, hxp₀⟩ := hpre
  rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, hne, heq⟩ := hadj
  by_cases hplast : p = Fin.last (k + l)
  · subst hplast; left
    exact ⟨by rwa [← hlast, ne_comm], update_eq_of_adj_at _ heq,
      ⟨p₀, hp₀, by rw [← heq p₀ (fun h ↦ by subst h; simp at hp₀)]; exact hxp₀⟩,
      blockWeight_update_ge (m := k + l) (by simp) heq⟩
  · have hlast_w : w (Fin.last (k + l)) = j := by
      rw [← heq (Fin.last (k + l)) (Ne.symm hplast), hlast]
    by_cases hwp : w p = 0
    · have hxp : x p ≠ 0 := by rwa [hwp] at hne
      have hwupd : w = Function.update x p 0 := by simpa [hwp] using update_eq_of_adj_at p heq
      have hlt : p.1 < k + l := by by_contra hge; exact hplast (Fin.ext (by simp; omega))
      have hdec := blockWeight_update_zero hlt hxp; rw [← hwupd] at hdec
      by_cases hpk : p.1 < k
      · by_cases hpre_w : ∃ r : Fin (k + l + 1), r.1 < k ∧ w r ≠ 0
        · exact Or.inr (Or.inl ⟨hlast_w, hpre_w, by omega⟩)
        · push Not at hpre_w; right; right
          refine ⟨p, hpk, hxp, fun r hrk hxr ↦ ?_, hwupd, ?_, ?_, ?_⟩
          · by_contra hrp; exact hxr (by simpa [hwupd, hrp] using hpre_w r hrk)
          · rw [swapOneIso, blockWeight_swapBlocksIso _ (swapOneAlphabet_lt i)]; exact hdec
          · intro r hr1 hr2
            rw [swapOneIso, swapBlocksIso_apply_mid _ (swapOneAlphabet_lt i) _ r hr1 hr2]
            exact hpre_w ⟨r.1 - l, by omega⟩ (by dsimp; omega)
          · rw [swapOneIso_apply_last, hlast_w]
      · exact Or.inr (Or.inl ⟨hlast_w, ⟨p₀, hp₀, by
          rw [← heq p₀ (fun h ↦ by subst h; exact hpk hp₀)]; exact hxp₀⟩, by omega⟩)
    · refine Or.inr (Or.inl ⟨hlast_w, ⟨p₀, hp₀, ?_⟩, ?_⟩)
      · by_cases hrp : p₀ = p
        · subst hrp; exact hwp
        · rw [← heq p₀ hrp]; exact hxp₀
      · have := blockWeight_le_of_eq_of_ne (m := k + l) hwp heq; omega

private lemma not_mem_prefix_middleOne_part1 {q : ℕ} [NeZero q] {i : Fin q} (hi : i ≠ 0) :
    ∀ (t k' l' : ℕ) (j : Fin q) (x : Fin (k' + l' + 1) → Fin q), j ≠ 0 →
      t + 1 ≤ weightPrefixSuffix (d := 1) (by omega) k' (fun _ ↦ j) x → x ∉ B₁ k' l' q i t := by
  intro t; induction t with
  | zero =>
    intro k' l' j x hj hx; rw [weightPrefixSuffix_one_eq_iff (by omega)] at hx
    obtain ⟨⟨p, hp, hxp⟩, hlast, _⟩ := hx
    rw [mem_B₁_zero_iff]; push Not
    exact ⟨⟨Fin.last (k' + l'), by simp, by rwa [hlast]⟩, fun h _ ↦ absurd (h p hp) hxp⟩
  | succ t ih =>
    intro k' l' j x hj hx; rw [weightPrefixSuffix_one_eq_iff (by omega)] at hx
    obtain ⟨hpre, hlast, hbw⟩ := hx
    have hxt := ih k' l' j x hj (le_weightPrefixSuffix_one hpre hlast (by omega))
    refine not_mem_B₁_succ_of_subsingleton hxt fun w₁ hw₁ hadj₁ w₂ hw₂ hadj₂ ↦ ?_
    have hprop : ∀ w ∈ B₁ k' l' q i t, (uniformHammingGraph (k' + l' + 1) q).Adj x w →
        (w = Function.update x (Fin.last (k' + l')) 0 ∧
          ∀ r : Fin (k' + l' + 1), k' ≤ r.1 → r.1 < k' + l' → x r = 0) ∨
        (j = i ∧ ∃ p : Fin (k' + l' + 1), p.1 < k' ∧ x p ≠ 0 ∧
          (∀ r : Fin (k' + l' + 1), r.1 < k' → x r ≠ 0 → r = p) ∧
          w = Function.update x p 0 ∧
          ∃ r : Fin (k' + l' + 1), k' ≤ r.1 ∧ r.1 < k' + l' ∧ x r ≠ 0) := by
      intro w hw hadj
      rcases classify_neighbor_one i j hpre hlast hadj with
        ⟨_, hwupd, hpre_w, hbw_w⟩ | ⟨hlast_w, hpre_w, hbw_w⟩ |
        ⟨p, hpk, hxp, huniq_p, hwupd, hbw_w, hzero', hlast'⟩
      · by_cases hw0 : w (Fin.last (k' + l')) = 0
        · left; refine ⟨by simpa [hw0] using hwupd, ?_⟩
          by_contra hmid; push Not at hmid; obtain ⟨r₀, hr₀k, hr₀lt, hxr₀⟩ := hmid
          have hr₀ne : r₀ ≠ Fin.last (k' + l') := fun h ↦ by subst h; simp at hr₀lt
          have hpre' : ∃ r : Fin (l' + k' + 1), r.1 < l' ∧ swapOneIso k' l' q i w r ≠ 0 := by
            refine ⟨⟨r₀.1 - k', by omega⟩, by dsimp; omega, ?_⟩
            rw [swapOneIso, swapBlocksIso_apply_lt _ (swapOneAlphabet_lt i) _ _ (by dsimp; omega)]
            have hr₀' : (⟨k' + (r₀.1 - k'), by omega⟩ : Fin (k' + l' + 1)) = r₀ := by
              ext; simp; omega
            rw [hr₀', congrFun hwupd r₀, Function.update_of_ne hr₀ne]; exact hxr₀
          have hlast' : swapOneIso k' l' q i w (Fin.last (l' + k')) = i := by
            rw [swapOneIso_apply_last, hw0, Equiv.swap_apply_left]
          have hbw' : t + 1 ≤ blockWeight (l' + k') (swapOneIso k' l' q i w) := by
            rw [swapOneIso, blockWeight_swapBlocksIso _ (swapOneAlphabet_lt i)]; omega
          have hnotw' := ih l' k' i (swapOneIso k' l' q i w) hi
            (le_weightPrefixSuffix_one hpre' hlast' hbw')
          rw [← mem_neighborBootstrapSet_swapOneIso_iff] at hnotw'; exact hnotw' hw
        · exact False.elim (ih k' l' (w (Fin.last (k' + l'))) w hw0
            (le_weightPrefixSuffix_one hpre_w rfl (by omega)) hw)
      · exact False.elim (ih k' l' j w hj
          (le_weightPrefixSuffix_one hpre_w hlast_w (by omega)) hw)
      · have hmid_x : ∃ r : Fin (k' + l' + 1), k' ≤ r.1 ∧ r.1 < k' + l' ∧ x r ≠ 0 := by
          by_contra hnomid; push Not at hnomid
          have hsub : (Finset.univ.filter fun r : Fin (k' + l' + 1) ↦
              r.1 < k' + l' ∧ x r ≠ 0) ⊆ {p} := by
            intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton] at hr ⊢
            by_cases hrk : r.1 < k'
            · exact huniq_p r hrk hr.2
            · exact absurd (hnomid r (Nat.le_of_not_lt hrk) hr.1) hr.2
          have hle1 : blockWeight (k' + l') x ≤ 1 := by
            rw [blockWeight]; exact (Finset.card_le_card hsub).trans (Finset.card_singleton p).le
          omega
        by_cases hji : j = i
        · exact Or.inr ⟨hji, p, hpk, hxp, huniq_p, hwupd, hmid_x⟩
        · exfalso; have hpre' := exists_lt_of_blockWeight_pos (by omega) hzero'
          have hj' : Equiv.swap 0 i j ≠ 0 := fun h0 ↦ hji ((Equiv.swap 0 i).injective
            (by rw [h0, Equiv.swap_apply_right]))
          have hnotw' := ih l' k' (Equiv.swap 0 i j) (swapOneIso k' l' q i w) hj'
            (le_weightPrefixSuffix_one hpre' hlast' (by omega))
          rw [← mem_neighborBootstrapSet_swapOneIso_iff] at hnotw'; exact hnotw' hw
    rcases hprop w₁ hw₁ hadj₁ with ⟨rfl, hnomid₁⟩ | ⟨_, p₁, _, _, huniq₁, rfl, hmid₁⟩ <;>
      rcases hprop w₂ hw₂ hadj₂ with ⟨rfl, hnomid₂⟩ | ⟨_, p₂, hp₂, hxp₂, huniq₂, rfl, hmid₂⟩
    · rfl
    · exfalso; obtain ⟨r, hr1, hr2, hxr⟩ := hmid₂; exact hxr (hnomid₁ r hr1 hr2)
    · exfalso; obtain ⟨r, hr1, hr2, hxr⟩ := hmid₁; exact hxr (hnomid₂ r hr1 hr2)
    · rw [huniq₁ p₂ hp₂ hxp₂]

private lemma not_mem_prefix_middleOne_part2 {q : ℕ} [NeZero q] {i : Fin q} (hi : i ≠ 0) :
    ∀ (m k' l' : ℕ) (j : Fin q) (x : Fin (k' + l' + 1) → Fin q), j ≠ 0 → j ≠ i →
      m + 1 ≤ weightPrefixSuffix (d := 1) (by omega) k' (fun _ ↦ j) x →
      x ∉ B₁ k' l' q i (m + 1) := by
  intro m; induction m with
  | zero =>
    intro k' l' j x hj₀ hji hx; rw [weightPrefixSuffix_one_eq_iff (by omega)] at hx
    obtain ⟨⟨p₀, hp₀, hxp₀⟩, hlast, _⟩ := hx
    have hx0 : x ∉ B₁ k' l' q i 0 := by
      rw [mem_B₁_zero_iff]; push Not
      exact ⟨⟨Fin.last (k' + l'), by simp, by rwa [hlast]⟩, fun h _ ↦ absurd (h p₀ hp₀) hxp₀⟩
    refine not_mem_B₁_succ_of_forall_eq hx0
      ⟨Function.update x (Fin.last (k' + l')) 0, fun w hw hadj ↦ ?_⟩
    rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
    rw [mem_B₁_zero_iff] at hw
    rcases hw with hwS | ⟨hwT, hwlast⟩
    · have hw0 := hwS (Fin.last (k' + l')) (by simp)
      have hplast : p = Fin.last (k' + l') := by
        by_contra hnep; exact hj₀ (hlast ▸ (heq _ (Ne.symm hnep)).trans hw0)
      subst hplast; simpa [hw0] using update_eq_of_adj_at _ heq
    · exfalso
      have hplast : p = Fin.last (k' + l') := by
        by_contra hnep; exact hji (hlast ▸ (heq _ (Ne.symm hnep)).trans hwlast)
      subst hplast; exact hxp₀ ((heq p₀ (fun h ↦ by subst h; simp at hp₀)).trans (hwT p₀ hp₀))
  | succ m ih =>
    intro k' l' j x hj₀ hji hx; rw [weightPrefixSuffix_one_eq_iff (by omega)] at hx
    obtain ⟨hpre, hlast, hbw⟩ := hx
    have hxs := ih k' l' j x hj₀ hji (le_weightPrefixSuffix_one hpre hlast (by omega))
    refine not_mem_B₁_succ_of_forall_eq hxs
      ⟨Function.update x (Fin.last (k' + l')) 0, fun w hw hadj ↦ ?_⟩
    rcases classify_neighbor_one i j hpre hlast hadj with
      ⟨_, hwupd, hpre_w, hbw_w⟩ | ⟨hlast_w, hpre_w, hbw_w⟩ |
      ⟨_, _, _, _, _, hbw_w, hzero', hlast'⟩
    · by_cases hw0 : w (Fin.last (k' + l')) = 0
      · simpa [hw0] using hwupd
      · by_cases hwi : w (Fin.last (k' + l')) = i
        · exact False.elim (not_mem_prefix_middleOne_part1 hi (m + 1) k' l' i w hi
            (le_weightPrefixSuffix_one hpre_w hwi (by omega)) hw)
        · exact False.elim (ih k' l' (w (Fin.last (k' + l'))) w hw0 hwi
            (le_weightPrefixSuffix_one hpre_w rfl (by omega)) hw)
    · exact False.elim (ih k' l' j w hj₀ hji
        (le_weightPrefixSuffix_one hpre_w hlast_w (by omega)) hw)
    · exfalso; have hpre' := exists_lt_of_blockWeight_pos (by omega) hzero'
      rw [Equiv.swap_apply_of_ne_of_ne hj₀ hji] at hlast'
      have hnotw' := ih l' k' j (swapOneIso k' l' q i w) hj₀ hji
        (le_weightPrefixSuffix_one hpre' hlast' (by omega))
      rw [← mem_neighborBootstrapSet_swapOneIso_iff] at hnotw'; exact hnotw' hw

/-- Lemma `ST5` (`main.tex:501`): lower bounds for `[*]^k [0]^{l+1} ∪ [0]^k [*]^l i` (`i ≠ 0`).
Part 1 holds for all `j ≠ 0` and `t : ℕ` (including `j = i`); Part 2 holds for `1 ≤ t` and
`j ∉ {0, i}`. -/
theorem not_mem_neighborBootstrapSet_prefix_middleOne
    {k l q : ℕ} [NeZero q] {i : Fin q} (hi : i ≠ 0) :
    (∀ (t : ℕ) (j : Fin q) (x : Fin (k + l + 1) → Fin q),
      j ≠ 0 → t + 1 ≤ weightPrefixSuffix (d := 1) (by omega) k (fun _ ↦ j) x →
      x ∉ (uniformHammingGraph (k + l + 1) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 1) q).vertFinset ∪
          (middleStarCubeOne k l q i).vertFinset) t) ∧
    (∀ (t : ℕ) (j : Fin q) (x : Fin (k + l + 1) → Fin q),
      1 ≤ t → j ≠ 0 → j ≠ i →
      t ≤ weightPrefixSuffix (d := 1) (by omega) k (fun _ ↦ j) x →
      x ∉ (uniformHammingGraph (k + l + 1) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 1) q).vertFinset ∪
          (middleStarCubeOne k l q i).vertFinset) t) := by
  refine ⟨fun t j x hj hx ↦ ?_, fun t j x ht hj₀ hji hx ↦ ?_⟩
  · rw [← B₁]; exact not_mem_prefix_middleOne_part1 hi t k l j x hj hx
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [← B₁]; exact not_mem_prefix_middleOne_part2 hi m k l j x hj₀ hji hx

/-- Part 1 of Lemma `ST5` (`main.tex:505`) specialized to `j = i`. -/
theorem not_mem_neighborBootstrapSet_prefix_middleOne_eq
    {k l q : ℕ} [NeZero q] {i : Fin q} (hi : i ≠ 0) {t : ℕ} {x : Fin (k + l + 1) → Fin q}
    (hx : t + 1 ≤ weightPrefixSuffix (d := 1) (by omega) k (fun _ ↦ i) x) :
    x ∉ (uniformHammingGraph (k + l + 1) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 1) q).vertFinset ∪ (middleStarCubeOne k l q i).vertFinset) t :=
  (not_mem_neighborBootstrapSet_prefix_middleOne hi).1 t i x hi hx

/-- Part 1 of Lemma `ST5` for any `j ≠ 0`. -/
theorem not_mem_neighborBootstrapSet_prefix_middleOne_of_ne_zero
    {k l q : ℕ} [NeZero q] {i j : Fin q} (hi : i ≠ 0) (hj : j ≠ 0) {t : ℕ}
    {x : Fin (k + l + 1) → Fin q}
    (hx : t + 1 ≤ weightPrefixSuffix (d := 1) (by omega) k (fun _ ↦ j) x) :
    x ∉ (uniformHammingGraph (k + l + 1) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 1) q).vertFinset ∪ (middleStarCubeOne k l q i).vertFinset) t :=
  (not_mem_neighborBootstrapSet_prefix_middleOne hi).1 t j x hj hx

/-- Part 2 of Lemma `ST5` (`main.tex:507--508`) for `1 ≤ t` and `j ∉ {0, i}`. -/
theorem not_mem_neighborBootstrapSet_prefix_middleOne_of_ne
    {k l q : ℕ} [NeZero q] {i j : Fin q} (hi : i ≠ 0) {t : ℕ} (ht : 1 ≤ t)
    (hj₀ : j ≠ 0) (hji : j ≠ i) {x : Fin (k + l + 1) → Fin q}
    (hx : t ≤ weightPrefixSuffix (d := 1) (by omega) k (fun _ ↦ j) x) :
    x ∉ (uniformHammingGraph (k + l + 1) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 1) q).vertFinset ∪ (middleStarCubeOne k l q i).vertFinset) t :=
  (not_mem_neighborBootstrapSet_prefix_middleOne hi).2 t j x ht hj₀ hji hx

/-- Counterexample to the claim `z ∉ A_t` at `main.tex:523` (Lemma `ST5`): for `k = 1`, `l = 1`,
`q = 3`, `i = j = 1`, `t = 0`, vertex `x = ![1, 1, 1]` has `‖x‖_1^1 = 2 ≥ t + 2` and prefix
weight `1`, yet its neighbor `z = ![0, 1, 1]` lies in `T ⊆ A_0`. -/
theorem st5_step523_counterexample :
    let x : Fin (1 + 1 + 1) → Fin 3 := ![1, 1, 1]
    let z : Fin (1 + 1 + 1) → Fin 3 := ![0, 1, 1]
    (1 : Fin 3) ≠ 0 ∧ 2 ≤ weightPrefixSuffix (d := 1) (by omega) 1 (fun _ ↦ (1 : Fin 3)) x ∧
      #{r : Fin (1 + 1 + 1) | r.1 < 1 ∧ x r ≠ 0} = 1 ∧
      (uniformHammingGraph (1 + 1 + 1) 3).Adj x z ∧
      z ∈ (uniformHammingGraph (1 + 1 + 1) 3).neighborBootstrapSet 2
        ((prefixStarCube 1 (1 + 1) 3).vertFinset ∪
          (middleStarCubeOne 1 1 3 1).vertFinset) 0 := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · rw [weightPrefixSuffix_one_eq_iff (k := 1) (l := 1) (j := (1 : Fin 3)) (by omega)]
    refine ⟨⟨0, by decide, by decide⟩, by decide, ?_⟩
    change 2 ≤ #{p : Fin 3 | p.1 < 1 + 1 ∧ (![1, 1, 1] : Fin 3 → Fin 3) p ≠ 0}; decide
  · rw [uniformHammingGraph_adj]
    exact ⟨0, by decide, fun r hr ↦ by fin_cases r <;> first | exact absurd rfl hr | rfl⟩
  · rw [neighborBootstrapSet_zero, Finset.mem_union]; right
    rw [HammingSubcube.mem_vertFinset_iff, mem_verts_middleStarCubeOne]
    exact ⟨fun r hr ↦ by fin_cases r <;> first | rfl | exact absurd hr (by decide), rfl⟩

end ST5

section ST6

private noncomputable def B₂ (k l q : ℕ) [NeZero q] (a b : Fin q) (t : ℕ) :
    Finset (Fin (k + l + 2) → Fin q) :=
  (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
    ((prefixStarCube k (l + 2) q).vertFinset ∪ (middleStarCubeTwo k l q a b).vertFinset) t

private lemma mem_B₂_zero_iff {k l q : ℕ} [NeZero q] {a b : Fin q}
    {w : Fin (k + l + 2) → Fin q} :
    w ∈ B₂ k l q a b 0 ↔ (∀ r : Fin (k + l + 2), k ≤ r.1 → w r = 0) ∨
      ((∀ r : Fin (k + l + 2), r.1 < k → w r = 0) ∧
        w (idxFst k l) = a ∧ w (idxSnd k l) = b) := by
  rw [B₂, neighborBootstrapSet_zero, Finset.mem_union, HammingSubcube.mem_vertFinset_iff,
    HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube, mem_verts_middleStarCubeTwo]; rfl

private lemma B₂_mono {k l q : ℕ} [NeZero q] {a b : Fin q} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    {w : Fin (k + l + 2) → Fin q} (hw : w ∈ B₂ k l q a b t₁) : w ∈ B₂ k l q a b t₂ := by
  rw [B₂] at hw ⊢; exact neighborBootstrapSet_mono_time 2 _ h hw

private lemma not_mem_B₂_succ_of_forall_eq {k l q : ℕ} [NeZero q] {a b : Fin q} {t : ℕ}
    {x : Fin (k + l + 2) → Fin q} (hx : x ∉ B₂ k l q a b t)
    (huniq : ∃ y, ∀ w ∈ B₂ k l q a b t, (uniformHammingGraph (k + l + 2) q).Adj x w → w = y) :
    x ∉ B₂ k l q a b (t + 1) := by
  rw [B₂] at hx huniq ⊢; exact not_mem_neighborBootstrapSet_succ_of_forall_eq hx huniq

private def swapTwoAlphabet (k l q : ℕ) [NeZero q] (a b : Fin q) (p : Fin (k + l + 2)) :
    Fin q ≃ Fin q :=
  if p.1 < k + l then Equiv.refl (Fin q)
  else if p.1 = k + l then Equiv.swap 0 a
  else Equiv.swap 0 b

private lemma swapTwoAlphabet_lt {k l q : ℕ} [NeZero q] (a b : Fin q) (p : Fin (k + l + 2))
    (hp : p.1 < k + l) : swapTwoAlphabet k l q a b p = Equiv.refl (Fin q) := by
  simp [swapTwoAlphabet, hp]

private noncomputable def swapTwoIso (k l q : ℕ) [NeZero q] (a b : Fin q) :
    uniformHammingGraph (k + l + 2) q ≃g uniformHammingGraph (l + k + 2) q :=
  swapBlocksIso k l 2 q (swapTwoAlphabet k l q a b)

private lemma swapTwoIso_apply_fst {k l q : ℕ} [NeZero q] {a b : Fin q}
    {x : Fin (k + l + 2) → Fin q} :
    swapTwoIso k l q a b x (idxFst l k) = Equiv.swap 0 a (x (idxFst k l)) := by
  rw [swapTwoIso, swapBlocksIso_apply_ge _ _ (idxFst k l) (idxFst l k) (by dsimp; omega)
    (by dsimp; omega)]; simp [swapTwoAlphabet]

private lemma swapTwoIso_apply_snd {k l q : ℕ} [NeZero q] {a b : Fin q}
    {x : Fin (k + l + 2) → Fin q} :
    swapTwoIso k l q a b x (idxSnd l k) = Equiv.swap 0 b (x (idxSnd k l)) := by
  rw [swapTwoIso, swapBlocksIso_apply_ge _ _ (idxSnd k l) (idxSnd l k) (by dsimp; omega)
    (by dsimp; omega)]; simp [swapTwoAlphabet]

private lemma swapTwoIso_comp {k l q : ℕ} [NeZero q] (a b : Fin q)
    (x : Fin (k + l + 2) → Fin q) :
    swapTwoIso l k q a b (swapTwoIso k l q a b x) = x := by
  refine swapBlocksIso_comp _ _ (fun p c ↦ ?_) x
  by_cases hp1 : p.1 < k + l
  · have hq : (swapBlocksEquiv k l 2 p).1 < l + k := (swapBlocksEquiv_lt_iff p).mpr hp1
    simp [swapTwoAlphabet, hp1, hq]
  · have hq : ¬ (swapBlocksEquiv k l 2 p).1 < l + k := by
      rw [swapBlocksEquiv_lt_iff]; exact hp1
    have hge : (swapBlocksEquiv k l 2 p).1 = p.1 := by
      change (swapBlocksFn k l 2 p).1 = p.1; exact swapBlocksFn_ge p (Nat.le_of_not_lt hp1)
    by_cases hp2 : p.1 = k + l
    · have hq2 : (swapBlocksEquiv k l 2 p).1 = l + k := by omega
      simp [swapTwoAlphabet, hp2, hq2]
    · have hq2 : (swapBlocksEquiv k l 2 p).1 ≠ l + k := by omega
      simp [swapTwoAlphabet, hp1, hq, hp2, hq2]

private lemma swapTwo_seed_fwd {k l q : ℕ} [NeZero q] (a b : Fin q)
    (u : Fin (k + l + 2) → Fin q)
    (hu : u ∈ (prefixStarCube k (l + 2) q).vertFinset ∪
      (middleStarCubeTwo k l q a b).vertFinset) :
    swapTwoIso k l q a b u ∈ (prefixStarCube l (k + 2) q).vertFinset ∪
      (middleStarCubeTwo l k q a b).vertFinset := by
  have hα := swapTwoAlphabet_lt (k := k) (l := l) a b
  simp only [Finset.mem_union, HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube,
    mem_verts_middleStarCubeTwo] at hu ⊢
  rcases hu with huS | ⟨huT, hua, hub⟩
  · refine Or.inr ⟨fun r hr ↦ ?_, ?_, ?_⟩
    · rw [swapTwoIso, swapBlocksIso_apply_lt _ hα _ r hr]
      exact huS ⟨k + r.1, by omega⟩ (by dsimp; omega)
    · rw [swapTwoIso_apply_fst, huS (idxFst k l) (by dsimp; omega), Equiv.swap_apply_left]
    · rw [swapTwoIso_apply_snd, huS (idxSnd k l) (by dsimp; omega), Equiv.swap_apply_left]
  · refine Or.inl fun r hr ↦ ?_
    by_cases hrlk : r.1 < l + k
    · rw [swapTwoIso, swapBlocksIso_apply_mid _ hα _ r hr hrlk]
      exact huT ⟨r.1 - l, by omega⟩ (by dsimp; omega)
    · by_cases heq1 : r.1 = l + k
      · have hr1 : r = idxFst l k := Fin.ext heq1
        rw [hr1, swapTwoIso_apply_fst, hua, Equiv.swap_apply_right]
      · have hr_lt := r.isLt; have hr2 : r = idxSnd l k := Fin.ext (by dsimp; omega)
        rw [hr2, swapTwoIso_apply_snd, hub, Equiv.swap_apply_right]

private lemma mem_neighborBootstrapSet_swapTwoIso_iff {k l q : ℕ} [NeZero q] (a b : Fin q)
    (t : ℕ) (x : Fin (k + l + 2) → Fin q) :
    x ∈ B₂ k l q a b t ↔ swapTwoIso k l q a b x ∈ B₂ l k q a b t := by
  rw [B₂, B₂]
  refine mem_neighborBootstrapSet_congr (swapTwoIso k l q a b) (fun u ↦ ⟨swapTwo_seed_fwd a b u,
    fun h ↦ by have := swapTwo_seed_fwd a b _ h; rwa [swapTwoIso_comp] at this⟩) t x

private def swapLastTwoEquiv (k l : ℕ) : Fin (k + l + 2) ≃ Fin (k + l + 2) :=
  Equiv.swap (idxFst k l) (idxSnd k l)

private lemma swapLastTwoEquiv_idem {k l : ℕ} (r : Fin (k + l + 2)) :
    swapLastTwoEquiv k l (swapLastTwoEquiv k l r) = r := by
  have h := (Equiv.swap (idxFst k l) (idxSnd k l)).apply_symm_apply r
  rwa [Equiv.symm_swap] at h

private noncomputable def swapLastTwoIso (k l q : ℕ) :
    uniformHammingGraph (k + l + 2) q ≃g uniformHammingGraph (k + l + 2) q :=
  piHammingGraphCongr (β₁ := fun _ ↦ Fin q) (β₂ := fun _ ↦ Fin q)
    (swapLastTwoEquiv k l) (fun _ ↦ Equiv.refl (Fin q))

private lemma swapLastTwoIso_apply (k l q : ℕ) (x : Fin (k + l + 2) → Fin q)
    (r : Fin (k + l + 2)) :
    swapLastTwoIso k l q x r = x (swapLastTwoEquiv k l r) := by
  have h := piHammingGraphCongr_apply_coord (β₁ := fun _ ↦ Fin q) (β₂ := fun _ ↦ Fin q)
    (swapLastTwoEquiv k l) (fun _ ↦ Equiv.refl (Fin q)) x (swapLastTwoEquiv k l r)
  rw [Equiv.refl_apply, swapLastTwoEquiv_idem] at h; exact h

private lemma swapLastTwoIso_fst {k l q : ℕ} (x : Fin (k + l + 2) → Fin q) :
    swapLastTwoIso k l q x (idxFst k l) = x (idxSnd k l) := by
  rw [swapLastTwoIso_apply, swapLastTwoEquiv, Equiv.swap_apply_left]

private lemma swapLastTwoIso_snd {k l q : ℕ} (x : Fin (k + l + 2) → Fin q) :
    swapLastTwoIso k l q x (idxSnd k l) = x (idxFst k l) := by
  rw [swapLastTwoIso_apply, swapLastTwoEquiv, Equiv.swap_apply_right]

private lemma swapLastTwoEquiv_of_lt {k l : ℕ} {r : Fin (k + l + 2)} (hr : r.1 < k + l) :
    swapLastTwoEquiv k l r = r :=
  Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
    (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)

private lemma swapLastTwoEquiv_lt_iff (k l m : ℕ) (hm : m ≤ k + l) (r : Fin (k + l + 2)) :
    (swapLastTwoEquiv k l r).1 < m ↔ r.1 < m := by
  by_cases hr : r.1 < k + l
  · rw [swapLastTwoEquiv_of_lt hr]
  · have hr12 : r = idxFst k l ∨ r = idxSnd k l := by
      by_cases h1 : r.1 = k + l
      · exact Or.inl (Fin.ext h1)
      · have := r.isLt; exact Or.inr (Fin.ext (by dsimp; omega))
    rcases hr12 with rfl | rfl <;>
      simp only [swapLastTwoEquiv, Equiv.swap_apply_left, Equiv.swap_apply_right] <;> omega

private lemma swapLastTwoIso_comp (k l q : ℕ) (x : Fin (k + l + 2) → Fin q) :
    swapLastTwoIso k l q (swapLastTwoIso k l q x) = x := by
  ext r; rw [swapLastTwoIso_apply, swapLastTwoIso_apply, swapLastTwoEquiv_idem]

private lemma swapLastTwo_seed_fwd {k l q : ℕ} [NeZero q] (a b : Fin q)
    (u : Fin (k + l + 2) → Fin q)
    (hu : u ∈ (prefixStarCube k (l + 2) q).vertFinset ∪
      (middleStarCubeTwo k l q a b).vertFinset) :
    swapLastTwoIso k l q u ∈ (prefixStarCube k (l + 2) q).vertFinset ∪
      (middleStarCubeTwo k l q b a).vertFinset := by
  simp only [Finset.mem_union, HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube,
    mem_verts_middleStarCubeTwo] at hu ⊢
  rcases hu with huS | ⟨huT, hua, hub⟩
  · refine Or.inl fun r hr ↦ ?_
    rw [swapLastTwoIso_apply]
    exact huS _ (Nat.le_of_not_lt fun h ↦ by
      have := (swapLastTwoEquiv_lt_iff k l k (by omega) r).mp h; omega)
  · refine Or.inr ⟨fun r hr ↦ ?_, ?_, ?_⟩
    · rw [swapLastTwoIso_apply, swapLastTwoEquiv_of_lt (by omega)]; exact huT r hr
    · rw [swapLastTwoIso_fst, hub]
    · rw [swapLastTwoIso_snd, hua]

private lemma mem_B₂_swapLastTwoIso_iff {k l q : ℕ} [NeZero q] (a b : Fin q)
    (t : ℕ) (x : Fin (k + l + 2) → Fin q) :
    x ∈ B₂ k l q a b t ↔ swapLastTwoIso k l q x ∈ B₂ k l q b a t := by
  rw [B₂, B₂]
  refine mem_neighborBootstrapSet_congr (swapLastTwoIso k l q)
    (fun u ↦ ⟨swapLastTwo_seed_fwd a b u, fun h ↦ by
      have := swapLastTwo_seed_fwd b a _ h; rwa [swapLastTwoIso_comp] at this⟩) t x

private lemma le_weightPrefixSuffix_swapLastTwo {k l q : ℕ} [NeZero q] {u v : Fin q}
    {x : Fin (k + l + 2) → Fin q} {m : ℕ} (hm : 1 ≤ m)
    (hx : m ≤ weightPrefixSuffix (d := 2) (by omega) k ![u, v] x) :
    m ≤ weightPrefixSuffix (d := 2) (by omega) k ![v, u] (swapLastTwoIso k l q x) := by
  rw [weightPrefixSuffix_two_eq_iff hm] at hx ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hxp⟩ := hx.1; refine ⟨p, hp, ?_⟩
    rwa [swapLastTwoIso_apply, swapLastTwoEquiv_of_lt (by omega)]
  · rw [swapLastTwoIso_fst, hx.2.2.1]
  · rw [swapLastTwoIso_snd, hx.2.1]
  · have hbw : blockWeight (k + l) (swapLastTwoIso k l q x) = blockWeight (k + l) x := by
      rw [blockWeight, blockWeight]; refine congrArg Finset.card (Finset.ext fun r ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hr : r.1 < k + l
      · simp [hr, swapLastTwoIso_apply, swapLastTwoEquiv_of_lt hr]
      · simp [hr]
    rw [hbw]; exact hx.2.2.2

private lemma not_mem_B₂_swap_pair {k l q m t : ℕ} [NeZero q] {a b u v : Fin q}
    (hm : 1 ≤ m) {x : Fin (k + l + 2) → Fin q}
    (h : m ≤ weightPrefixSuffix (d := 2) (by omega) k ![v, u] (swapLastTwoIso k l q x) →
      swapLastTwoIso k l q x ∉ B₂ k l q b a t)
    (hx : m ≤ weightPrefixSuffix (d := 2) (by omega) k ![u, v] x) :
    x ∉ B₂ k l q a b t := by
  rw [mem_B₂_swapLastTwoIso_iff]; exact h (le_weightPrefixSuffix_swapLastTwo hm hx)

private lemma not_mem_B₂_one_of_snd_ne_zero {k l q : ℕ} [NeZero q] {a b u v : Fin q}
    (ha : a ≠ 0) (hv0 : v ≠ 0) {x : Fin (k + l + 2) → Fin q}
    (hpre : ∃ p₀ : Fin (k + l + 2), p₀.1 < k ∧ x p₀ ≠ 0)
    (hu : x (idxFst k l) = u) (hv : x (idxSnd k l) = v) : x ∉ B₂ k l q a b 1 := by
  obtain ⟨p₀, hp₀, hxp₀⟩ := hpre
  have hx0 : x ∉ B₂ k l q a b 0 := by
    rw [mem_B₂_zero_iff]; push Not
    exact ⟨⟨idxSnd k l, by dsimp; omega, by rwa [hv]⟩, fun h _ _ ↦ absurd (h p₀ hp₀) hxp₀⟩
  refine not_mem_B₂_succ_of_forall_eq hx0 ?_
  by_cases hu0 : u = 0
  · refine ⟨Function.update x (idxSnd k l) 0, fun w hw hadj ↦ ?_⟩
    rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
    rw [mem_B₂_zero_iff] at hw
    rcases hw with hwS | ⟨hwT, hwa, _⟩
    · have hw2 := hwS (idxSnd k l) (by dsimp; omega)
      have hp2 : p = idxSnd k l := by
        by_contra hnep; exact hv0 (hv ▸ (heq _ (Ne.symm hnep)).trans hw2)
      subst hp2; simpa [hw2] using update_eq_of_adj_at _ heq
    · exfalso; have hp1 : p = idxFst k l := by
        by_contra hnep; exact ha (hwa.symm.trans ((heq _ (Ne.symm hnep)).symm.trans (hu ▸ hu0)))
      rw [hp1] at heq; exact hxp₀ ((heq p₀ (ne_idxFst_of_lt hp₀)).trans (hwT p₀ hp₀))
  · refine ⟨Function.update x p₀ 0, fun w hw hadj ↦ ?_⟩
    rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
    rw [mem_B₂_zero_iff] at hw
    rcases hw with hwS | ⟨hwT, _, _⟩
    · exfalso
      have hp1 : p = idxFst k l := by
        by_contra hnep
        exact hu0 (hu ▸ (heq _ (Ne.symm hnep)).trans (hwS (idxFst k l) (by dsimp; omega)))
      have hp2 : p = idxSnd k l := by
        by_contra hnep
        exact hv0 (hv ▸ (heq _ (Ne.symm hnep)).trans (hwS (idxSnd k l) (by dsimp; omega)))
      exact idxFst_ne_idxSnd k l (hp1.symm.trans hp2)
    · have hp₀eq : p = p₀ := by
        by_contra hnep; exact hxp₀ ((heq p₀ (Ne.symm hnep)).trans (hwT p₀ hp₀))
      rw [hp₀eq] at heq; simpa [hwT p₀ hp₀] using update_eq_of_adj_at p₀ heq

private lemma not_mem_B₂_one_of_suffix_ne_zero {k l q : ℕ} [NeZero q] {a b u v : Fin q}
    (ha : a ≠ 0) (hb : b ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0) {x : Fin (k + l + 2) → Fin q}
    (hpre : ∃ p₀ : Fin (k + l + 2), p₀.1 < k ∧ x p₀ ≠ 0)
    (hu : x (idxFst k l) = u) (hv : x (idxSnd k l) = v) : x ∉ B₂ k l q a b 1 := by
  rcases huv with hu0 | hv0
  · rw [mem_B₂_swapLastTwoIso_iff]; obtain ⟨p₀, hp₀, hxp₀⟩ := hpre
    exact not_mem_B₂_one_of_snd_ne_zero hb hu0
      ⟨p₀, hp₀, by rwa [swapLastTwoIso_apply, swapLastTwoEquiv_of_lt (by omega)]⟩
      (by rw [swapLastTwoIso_fst, hv]) (by rw [swapLastTwoIso_snd, hu])
  · exact not_mem_B₂_one_of_snd_ne_zero ha hv0 hpre hu hv

private lemma not_mem_B₂_one_of_snd_ne {k l q : ℕ} [NeZero q] {a b u v : Fin q}
    (ha : a ≠ 0) (hv0 : v ≠ 0) (hvb : v ≠ b)
    {x : Fin (k + l + 2) → Fin q} (hu : x (idxFst k l) = u) (hv : x (idxSnd k l) = v) :
    x ∉ B₂ k l q a b 1 := by
  have hx0 : x ∉ B₂ k l q a b 0 := by
    rw [mem_B₂_zero_iff]; push Not
    exact ⟨⟨idxSnd k l, by dsimp; omega, by rwa [hv]⟩, fun _ _ h ↦ absurd (hv ▸ h) hvb⟩
  refine not_mem_B₂_succ_of_forall_eq hx0 ?_
  by_cases hu0 : u = 0
  · refine ⟨Function.update x (idxSnd k l) 0, fun w hw hadj ↦ ?_⟩
    rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
    rw [mem_B₂_zero_iff] at hw
    rcases hw with hwS | ⟨_, hwa, hwb⟩
    · have hw2 := hwS (idxSnd k l) (by dsimp; omega)
      have hp2 : p = idxSnd k l := by
        by_contra hnep; exact hv0 (hv ▸ (heq _ (Ne.symm hnep)).trans hw2)
      subst hp2; simpa [hw2] using update_eq_of_adj_at _ heq
    · exfalso
      have hp1 : p = idxFst k l := by
        by_contra hnep; exact ha (hwa.symm.trans ((heq _ (Ne.symm hnep)).symm.trans (hu ▸ hu0)))
      have hp2 : p = idxSnd k l := by
        by_contra hnep; exact hvb (hv ▸ (heq _ (Ne.symm hnep)).trans hwb)
      exact idxFst_ne_idxSnd k l (hp1.symm.trans hp2)
  · have hS : ∀ w : Fin (k + l + 2) → Fin q, (∀ r : Fin (k + l + 2), k ≤ r.1 → w r = 0) →
        (uniformHammingGraph (k + l + 2) q).Adj x w → False := by
      intro w hwS hadj
      rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
      have hp1 : p = idxFst k l := by
        by_contra hnep
        exact hu0 (hu ▸ (heq _ (Ne.symm hnep)).trans (hwS (idxFst k l) (by dsimp; omega)))
      have hp2 : p = idxSnd k l := by
        by_contra hnep
        exact hv0 (hv ▸ (heq _ (Ne.symm hnep)).trans (hwS (idxSnd k l) (by dsimp; omega)))
      exact idxFst_ne_idxSnd k l (hp1.symm.trans hp2)
    by_cases hua : u = a
    · refine ⟨Function.update x (idxSnd k l) b, fun w hw hadj ↦ ?_⟩
      rw [mem_B₂_zero_iff] at hw
      rcases hw with hwS | ⟨_, _, hwb⟩
      · exact False.elim (hS w hwS hadj)
      · rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
        have hp2 : p = idxSnd k l := by
          by_contra hnep; exact hvb (hv ▸ (heq _ (Ne.symm hnep)).trans hwb)
        subst hp2; simpa [hwb] using update_eq_of_adj_at _ heq
    · refine ⟨Function.update x (idxFst k l) a, fun w hw hadj ↦ ?_⟩
      rw [mem_B₂_zero_iff] at hw
      rcases hw with hwS | ⟨_, hwa, _⟩
      · exact False.elim (hS w hwS hadj)
      · rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
        have hp1 : p = idxFst k l := by
          by_contra hnep; exact hua (hu ▸ (heq _ (Ne.symm hnep)).trans hwa)
        subst hp1; simpa [hwa] using update_eq_of_adj_at _ heq

private lemma not_mem_B₂_one_of_ne {k l q : ℕ} [NeZero q] {a b u v : Fin q}
    (ha : a ≠ 0) (hb : b ≠ 0) (huv : (u ≠ 0 ∧ u ≠ a) ∨ (v ≠ 0 ∧ v ≠ b))
    {x : Fin (k + l + 2) → Fin q} (hu : x (idxFst k l) = u) (hv : x (idxSnd k l) = v) :
    x ∉ B₂ k l q a b 1 := by
  rcases huv with ⟨hu0, hua⟩ | ⟨hv0, hvb⟩
  · rw [mem_B₂_swapLastTwoIso_iff]
    exact not_mem_B₂_one_of_snd_ne hb hu0 hua
      (by rw [swapLastTwoIso_fst, hv]) (by rw [swapLastTwoIso_snd, hu])
  · exact not_mem_B₂_one_of_snd_ne ha hv0 hvb hu hv

private lemma not_mem_B₂_two_of_ne {k l q : ℕ} [NeZero q] {a b i j : Fin q}
    (ha : a ≠ 0) (hb : b ≠ 0) (hi0 : i ≠ 0) (hia : i ≠ a) (hj0 : j ≠ 0) (hjb : j ≠ b)
    {x : Fin (k + l + 2) → Fin q} (hi : x (idxFst k l) = i) (hj : x (idxSnd k l) = j) :
    x ∉ B₂ k l q a b 2 := by
  have hx1 := not_mem_B₂_one_of_ne ha hb (Or.inl ⟨hi0, hia⟩) hi hj
  refine not_mem_B₂_succ_of_forall_eq hx1 ⟨x, fun w hw hadj ↦ ?_⟩
  exfalso; rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, _, heq⟩ := hadj
  have hcondw : (w (idxFst k l) ≠ 0 ∧ w (idxFst k l) ≠ a) ∨
      (w (idxSnd k l) ≠ 0 ∧ w (idxSnd k l) ≠ b) := by
    by_cases hp1 : p = idxFst k l
    · right; rw [← heq _ (hp1 ▸ (idxFst_ne_idxSnd k l).symm), hj]; exact ⟨hj0, hjb⟩
    · left; rw [← heq _ (Ne.symm hp1), hi]; exact ⟨hi0, hia⟩
  exact not_mem_B₂_one_of_ne ha hb hcondw rfl rfl hw

private lemma classify_neighbor_two {k l q : ℕ} [NeZero q] (a b u v : Fin q)
    {x w : Fin (k + l + 2) → Fin q}
    (hpre : ∃ p₀ : Fin (k + l + 2), p₀.1 < k ∧ x p₀ ≠ 0)
    (hu : x (idxFst k l) = u) (hv : x (idxSnd k l) = v)
    (hadj : (uniformHammingGraph (k + l + 2) q).Adj x w) :
    (w (idxFst k l) ≠ u ∧ w (idxSnd k l) = v ∧
      w = Function.update x (idxFst k l) (w (idxFst k l)) ∧
      (∃ r : Fin (k + l + 2), r.1 < k ∧ w r ≠ 0) ∧
      blockWeight (k + l) w = blockWeight (k + l) x) ∨
    (w (idxFst k l) = u ∧ w (idxSnd k l) ≠ v ∧
      w = Function.update x (idxSnd k l) (w (idxSnd k l)) ∧
      (∃ r : Fin (k + l + 2), r.1 < k ∧ w r ≠ 0) ∧
      blockWeight (k + l) w = blockWeight (k + l) x) ∨
    (w (idxFst k l) = u ∧ w (idxSnd k l) = v ∧
      (∃ r : Fin (k + l + 2), r.1 < k ∧ w r ≠ 0) ∧
      blockWeight (k + l) x ≤ blockWeight (k + l) w + 1) ∨
    (∃ p : Fin (k + l + 2), p.1 < k ∧ x p ≠ 0 ∧
      (∀ r : Fin (k + l + 2), r.1 < k → x r ≠ 0 → r = p) ∧
      w = Function.update x p 0 ∧
      blockWeight (l + k) (swapTwoIso k l q a b w) + 1 = blockWeight (k + l) x ∧
      (∀ r : Fin (l + k + 2), l ≤ r.1 → r.1 < l + k → swapTwoIso k l q a b w r = 0) ∧
      swapTwoIso k l q a b w (idxFst l k) = Equiv.swap 0 a u ∧
      swapTwoIso k l q a b w (idxSnd l k) = Equiv.swap 0 b v) := by
  obtain ⟨p₀, hp₀, hxp₀⟩ := hpre
  rw [uniformHammingGraph_adj] at hadj; obtain ⟨p, hne, heq⟩ := hadj
  by_cases hp1 : p = idxFst k l
  · subst hp1; left
    exact ⟨by rwa [← hu, ne_comm], by rw [← heq _ (idxFst_ne_idxSnd k l).symm, hv],
      update_eq_of_adj_at _ heq, ⟨p₀, hp₀, by rw [← heq p₀ (ne_idxFst_of_lt hp₀)]; exact hxp₀⟩,
      blockWeight_update_ge (m := k + l) (by dsimp; omega) heq⟩
  · by_cases hp2 : p = idxSnd k l
    · subst hp2; right; left
      exact ⟨by rw [← heq _ (idxFst_ne_idxSnd k l), hu], by rwa [← hv, ne_comm],
        update_eq_of_adj_at _ heq, ⟨p₀, hp₀, by rw [← heq p₀ (ne_idxSnd_of_lt hp₀)]; exact hxp₀⟩,
        blockWeight_update_ge (m := k + l) (by dsimp; omega) heq⟩
    · have hu_w : w (idxFst k l) = u := by rw [← heq _ (Ne.symm hp1), hu]
      have hv_w : w (idxSnd k l) = v := by rw [← heq _ (Ne.symm hp2), hv]
      have hlt : p.1 < k + l := by
        have hp_lt := p.isLt; by_contra hge
        by_cases heqp : p.1 = k + l
        · exact hp1 (Fin.ext heqp)
        · exact hp2 (Fin.ext (by dsimp; omega))
      by_cases hwp : w p = 0
      · have hxp : x p ≠ 0 := by rwa [hwp] at hne
        have hwupd : w = Function.update x p 0 := by simpa [hwp] using update_eq_of_adj_at p heq
        have hdec := blockWeight_update_zero hlt hxp; rw [← hwupd] at hdec
        by_cases hpk : p.1 < k
        · by_cases hpre_w : ∃ r : Fin (k + l + 2), r.1 < k ∧ w r ≠ 0
          · exact Or.inr (Or.inr (Or.inl ⟨hu_w, hv_w, hpre_w, by omega⟩))
          · push Not at hpre_w; right; right; right
            refine ⟨p, hpk, hxp, fun r hrk hxr ↦ ?_, hwupd, ?_, ?_, ?_, ?_⟩
            · by_contra hrp; exact hxr (by simpa [hwupd, hrp] using hpre_w r hrk)
            · rw [swapTwoIso, blockWeight_swapBlocksIso _ (swapTwoAlphabet_lt a b)]; exact hdec
            · intro r hr1 hr2
              rw [swapTwoIso, swapBlocksIso_apply_mid _ (swapTwoAlphabet_lt a b) _ r hr1 hr2]
              exact hpre_w ⟨r.1 - l, by omega⟩ (by dsimp; omega)
            · rw [swapTwoIso_apply_fst, hu_w]
            · rw [swapTwoIso_apply_snd, hv_w]
        · exact Or.inr (Or.inr (Or.inl ⟨hu_w, hv_w, ⟨p₀, hp₀, by
            rw [← heq p₀ (fun h ↦ by subst h; exact hpk hp₀)]; exact hxp₀⟩, by omega⟩))
      · refine Or.inr (Or.inr (Or.inl ⟨hu_w, hv_w, ⟨p₀, hp₀, ?_⟩, ?_⟩))
        · by_cases hrp : p₀ = p
          · subst hrp; exact hwp
          · rw [← heq p₀ hrp]; exact hxp₀
        · have := blockWeight_le_of_eq_of_ne (m := k + l) hwp heq; omega

private structure ST6Inv (q : ℕ) [NeZero q] (m : ℕ) : Prop where
  c0b : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (x : Fin (k + l + 2) → Fin q),
    m + 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![0, b] x → x ∉ B₂ k l q a b (m + 1)
  c0j : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (j : Fin q) (x : Fin (k + l + 2) → Fin q),
    j ≠ 0 → j ≠ b → m + 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![0, j] x →
    x ∉ B₂ k l q a b (m + 2)
  caj : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (j : Fin q) (x : Fin (k + l + 2) → Fin q),
    j ≠ 0 → m + 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![a, j] x →
    x ∉ B₂ k l q a b (m + 2)
  cij : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (i j : Fin q)
    (x : Fin (k + l + 2) → Fin q), i ≠ 0 → i ≠ a → j ≠ 0 → j ≠ b →
    m + 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![i, j] x → x ∉ B₂ k l q a b (m + 3)

private lemma ST6Inv.ca0 {q m : ℕ} [NeZero q] (h : ST6Inv q m) {a b : Fin q}
    (ha : a ≠ 0) (hb : b ≠ 0) {k l : ℕ} (x : Fin (k + l + 2) → Fin q)
    (hx : m + 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![a, 0] x) :
    x ∉ B₂ k l q a b (m + 1) :=
  not_mem_B₂_swap_pair (by omega) (h.c0b hb ha _) hx

private lemma ST6Inv.ci0 {q m : ℕ} [NeZero q] (h : ST6Inv q m) {a b : Fin q}
    (ha : a ≠ 0) (hb : b ≠ 0) {k l : ℕ} (i : Fin q) (x : Fin (k + l + 2) → Fin q)
    (hi0 : i ≠ 0) (hia : i ≠ a)
    (hx : m + 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![i, 0] x) :
    x ∉ B₂ k l q a b (m + 2) :=
  not_mem_B₂_swap_pair (by omega) (h.c0j hb ha i _ hi0 hia) hx

private lemma ST6Inv.cib {q m : ℕ} [NeZero q] (h : ST6Inv q m) {a b : Fin q}
    (ha : a ≠ 0) (hb : b ≠ 0) {k l : ℕ} (i : Fin q) (x : Fin (k + l + 2) → Fin q)
    (hi0 : i ≠ 0) (hx : m + 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![i, b] x) :
    x ∉ B₂ k l q a b (m + 2) :=
  not_mem_B₂_swap_pair (by omega) (h.caj hb ha i _ hi0) hx

private lemma st6Inv_base {q : ℕ} [NeZero q] : ST6Inv q 0 := by
  have hc0b : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (x : Fin (k + l + 2) → Fin q),
      1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![0, b] x → x ∉ B₂ k l q a b 1 := by
    intro a b ha hb k l x hx; rw [weightPrefixSuffix_two_eq_iff (by omega)] at hx
    exact not_mem_B₂_one_of_suffix_ne_zero ha hb (Or.inr hb) hx.1 hx.2.1 hx.2.2.1
  have hc0j : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (j : Fin q)
      (x : Fin (k + l + 2) → Fin q), j ≠ 0 → j ≠ b →
      1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![0, j] x → x ∉ B₂ k l q a b 2 := by
    intro a b ha hb k l j x hj0 hjb hx; rw [weightPrefixSuffix_two_eq_iff (by omega)] at hx
    obtain ⟨hpre, hu, hv, _⟩ := hx
    refine not_mem_B₂_succ_of_forall_eq (not_mem_B₂_one_of_ne ha hb (Or.inr ⟨hj0, hjb⟩) hu hv)
      ⟨Function.update x (idxSnd k l) 0, fun w hw hadj ↦ ?_⟩
    rcases classify_neighbor_two a b 0 j hpre hu hv hadj with
      ⟨_, hvw, _, _, _⟩ | ⟨huw, hvw, hwupd, _, _⟩ | ⟨huw, hvw, _, _⟩ |
      ⟨p, hp, _, _, hwupd, _, _, _, _⟩
    · exact False.elim (not_mem_B₂_one_of_ne ha hb (Or.inr ⟨hj0, hjb⟩) rfl hvw hw)
    · by_cases hw0 : w (idxSnd k l) = 0
      · simpa [hw0] using hwupd
      · by_cases hwb : w (idxSnd k l) = b
        · obtain ⟨p₀, hp₀, hxp₀⟩ := hpre
          exact False.elim (not_mem_B₂_one_of_suffix_ne_zero ha hb (Or.inr hb)
            ⟨p₀, hp₀, by rw [hwupd, Function.update_of_ne (ne_idxSnd_of_lt hp₀)]; exact hxp₀⟩
            huw hwb hw)
        · exact False.elim (not_mem_B₂_one_of_ne ha hb (Or.inr ⟨hw0, hwb⟩) rfl rfl hw)
    · exact False.elim (not_mem_B₂_one_of_ne ha hb (Or.inr ⟨hj0, hjb⟩) huw hvw hw)
    · exfalso; have hsw2 : w (idxSnd k l) = j := by
        rw [hwupd, Function.update_of_ne (ne_idxSnd_of_lt hp).symm]; exact hv
      exact not_mem_B₂_one_of_ne ha hb (Or.inr ⟨hj0, hjb⟩) rfl hsw2 hw
  have hcaj : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (j : Fin q)
      (x : Fin (k + l + 2) → Fin q), j ≠ 0 →
      1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![a, j] x → x ∉ B₂ k l q a b 2 := by
    intro a b ha hb k l j x hj0 hx; rw [weightPrefixSuffix_two_eq_iff (by omega)] at hx
    obtain ⟨hpre, hu, hv, _⟩ := hx
    have hx1 := not_mem_B₂_one_of_suffix_ne_zero ha hb (Or.inl ha) hpre hu hv
    obtain ⟨p₀, hp₀, hxp₀⟩ := hpre
    refine not_mem_B₂_succ_of_forall_eq hx1 ⟨Function.update x p₀ 0, fun w hw hadj ↦ ?_⟩
    rcases classify_neighbor_two a b a j ⟨p₀, hp₀, hxp₀⟩ hu hv hadj with
      ⟨huw, hvw, _, hpre_w, _⟩ | ⟨huw, _, _, hpre_w, _⟩ | ⟨huw, hvw, hpre_w, _⟩ |
      ⟨p, hp, _, huniq_p, hwupd, _, _, _, _⟩
    · exfalso; by_cases hw0 : w (idxFst k l) = 0
      · exact not_mem_B₂_one_of_suffix_ne_zero ha hb (Or.inr hj0) hpre_w hw0 hvw hw
      · exact not_mem_B₂_one_of_ne ha hb (Or.inl ⟨hw0, huw⟩) rfl rfl hw
    · exact False.elim (not_mem_B₂_one_of_suffix_ne_zero ha hb (Or.inl ha) hpre_w huw rfl hw)
    · exact False.elim (not_mem_B₂_one_of_suffix_ne_zero ha hb (Or.inl ha) hpre_w huw hvw hw)
    · by_cases hjb : j = b
      · have hp' : p = p₀ := (huniq_p p₀ hp₀ hxp₀).symm; subst hp'; exact hwupd
      · exfalso; have hsw2 : w (idxSnd k l) = j := by
          rw [hwupd, Function.update_of_ne (ne_idxSnd_of_lt hp).symm]; exact hv
        exact not_mem_B₂_one_of_ne ha hb (Or.inr ⟨hj0, hjb⟩) rfl hsw2 hw
  refine ⟨hc0b, hc0j, hcaj, fun {a b} ha hb {k l} i j x hi0 hia hj0 hjb hx ↦ ?_⟩
  rw [weightPrefixSuffix_two_eq_iff (by omega)] at hx; obtain ⟨hpre, hu, hv, _⟩ := hx
  refine not_mem_B₂_succ_of_forall_eq (not_mem_B₂_two_of_ne ha hb hi0 hia hj0 hjb hu hv)
    ⟨x, fun w hw hadj ↦ ?_⟩
  exfalso
  rcases classify_neighbor_two a b i j hpre hu hv hadj with
    ⟨_, hvw, _, hpre_w, _⟩ | ⟨huw, _, _, hpre_w, _⟩ | ⟨huw, hvw, hpre_w, _⟩ |
    ⟨p, hp, _, _, hwupd, _, _, _, _⟩
  · by_cases hw0 : w (idxFst k l) = 0
    · exact hc0j ha hb j w hj0 hjb (le_weightPrefixSuffix_two hpre_w hw0 hvw (by omega)) hw
    · by_cases hwa : w (idxFst k l) = a
      · exact hcaj ha hb j w hj0 (le_weightPrefixSuffix_two hpre_w hwa hvw (by omega)) hw
      · exact not_mem_B₂_two_of_ne ha hb hw0 hwa hj0 hjb rfl hvw hw
  · by_cases hw0 : w (idxSnd k l) = 0
    · exact not_mem_B₂_swap_pair (by omega)
        (hc0j hb ha i _ hi0 hia) (le_weightPrefixSuffix_two hpre_w huw hw0 (by omega)) hw
    · by_cases hwb : w (idxSnd k l) = b
      · exact not_mem_B₂_swap_pair (by omega)
          (hcaj hb ha i _ hi0) (le_weightPrefixSuffix_two hpre_w huw hwb (by omega)) hw
      · exact not_mem_B₂_two_of_ne ha hb hi0 hia hw0 hwb huw rfl hw
  · exact not_mem_B₂_two_of_ne ha hb hi0 hia hj0 hjb huw hvw hw
  · have hsw1 : w (idxFst k l) = i := by
      rw [hwupd, Function.update_of_ne (ne_idxFst_of_lt hp).symm]; exact hu
    have hsw2 : w (idxSnd k l) = j := by
      rw [hwupd, Function.update_of_ne (ne_idxSnd_of_lt hp).symm]; exact hv
    exact not_mem_B₂_two_of_ne ha hb hi0 hia hj0 hjb hsw1 hsw2 hw

private lemma st6Inv_step {q m : ℕ} [NeZero q] (ih : ST6Inv q m) : ST6Inv q (m + 1) := by
  have hs0b : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (x : Fin (k + l + 2) → Fin q),
      m + 2 ≤ weightPrefixSuffix (d := 2) (by omega) k ![0, b] x →
      x ∉ B₂ k l q a b (m + 2) := by
    intro a b ha hb k l x hx; rw [weightPrefixSuffix_two_eq_iff (by omega)] at hx
    obtain ⟨hpre, hu, hv, hbw⟩ := hx
    have hxt := ih.c0b ha hb x (le_weightPrefixSuffix_two hpre hu hv (by omega))
    refine not_mem_B₂_succ_of_forall_eq hxt
      ⟨Function.update x (idxSnd k l) 0, fun w hw hadj ↦ ?_⟩
    rcases classify_neighbor_two a b 0 b hpre hu hv hadj with
      ⟨huw, hvw, _, hpre_w, hbw_w⟩ | ⟨huw, hvw, hwupd, hpre_w, hbw_w⟩ |
      ⟨huw, hvw, hpre_w, hbw_w⟩ | ⟨_, _, _, _, _, hbw_w, hzero', ha', hb'⟩
    · exact False.elim (ih.cib ha hb (w (idxFst k l)) w huw
        (le_weightPrefixSuffix_two hpre_w rfl hvw (by omega)) (B₂_mono (by omega) hw))
    · by_cases hw0 : w (idxSnd k l) = 0
      · simpa [hw0] using hwupd
      · exact False.elim (ih.c0j ha hb (w (idxSnd k l)) w hw0 hvw
          (le_weightPrefixSuffix_two hpre_w huw rfl (by omega)) (B₂_mono (by omega) hw))
    · exact False.elim (ih.c0b ha hb w (le_weightPrefixSuffix_two hpre_w huw hvw (by omega)) hw)
    · exfalso; have hpre' := exists_lt_of_blockWeight_pos (by omega) hzero'
      rw [Equiv.swap_apply_left] at ha'; rw [Equiv.swap_apply_right] at hb'
      have hw' := ih.ca0 ha hb (swapTwoIso k l q a b w)
        (le_weightPrefixSuffix_two hpre' ha' hb' (by omega))
      rw [← mem_neighborBootstrapSet_swapTwoIso_iff] at hw'; exact hw' hw
  have hsa0 : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (x : Fin (k + l + 2) → Fin q),
      m + 2 ≤ weightPrefixSuffix (d := 2) (by omega) k ![a, 0] x →
      x ∉ B₂ k l q a b (m + 2) := by
    intro a b ha hb k l x hx
    exact not_mem_B₂_swap_pair (by omega) (hs0b hb ha _) hx
  have hs0j : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (j : Fin q)
      (x : Fin (k + l + 2) → Fin q), j ≠ 0 → j ≠ b →
      m + 2 ≤ weightPrefixSuffix (d := 2) (by omega) k ![0, j] x →
      x ∉ B₂ k l q a b (m + 3) := by
    intro a b ha hb k l j x hj0 hjb hx; rw [weightPrefixSuffix_two_eq_iff (by omega)] at hx
    obtain ⟨hpre, hu, hv, hbw⟩ := hx
    have hxt := ih.c0j ha hb j x hj0 hjb (le_weightPrefixSuffix_two hpre hu hv (by omega))
    refine not_mem_B₂_succ_of_forall_eq hxt
      ⟨Function.update x (idxSnd k l) 0, fun w hw hadj ↦ ?_⟩
    rcases classify_neighbor_two a b 0 j hpre hu hv hadj with
      ⟨huw, hvw, _, hpre_w, hbw_w⟩ | ⟨huw, hvw, hwupd, hpre_w, hbw_w⟩ |
      ⟨huw, hvw, hpre_w, hbw_w⟩ | ⟨_, _, _, _, _, hbw_w, hzero', ha', hb'⟩
    · exfalso; by_cases hwa : w (idxFst k l) = a
      · exact ih.caj ha hb j w hj0 (le_weightPrefixSuffix_two hpre_w hwa hvw (by omega)) hw
      · exact ih.cij ha hb (w (idxFst k l)) j w huw hwa hj0 hjb
          (le_weightPrefixSuffix_two hpre_w rfl hvw (by omega)) (B₂_mono (by omega) hw)
    · by_cases hw0 : w (idxSnd k l) = 0
      · simpa [hw0] using hwupd
      · by_cases hwb : w (idxSnd k l) = b
        · exact False.elim (hs0b ha hb w (le_weightPrefixSuffix_two hpre_w huw hwb (by omega)) hw)
        · exact False.elim (ih.c0j ha hb (w (idxSnd k l)) w hw0 hwb
            (le_weightPrefixSuffix_two hpre_w huw rfl (by omega)) hw)
    · exact False.elim (ih.c0j ha hb j w hj0 hjb
        (le_weightPrefixSuffix_two hpre_w huw hvw (by omega)) hw)
    · exfalso; have hpre' := exists_lt_of_blockWeight_pos (by omega) hzero'
      rw [Equiv.swap_apply_left] at ha'; rw [Equiv.swap_apply_of_ne_of_ne hj0 hjb] at hb'
      have hw' := ih.caj ha hb j (swapTwoIso k l q a b w) hj0
        (le_weightPrefixSuffix_two hpre' ha' hb' (by omega))
      rw [← mem_neighborBootstrapSet_swapTwoIso_iff] at hw'; exact hw' hw
  have hsi0 : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (i : Fin q)
      (x : Fin (k + l + 2) → Fin q), i ≠ 0 → i ≠ a →
      m + 2 ≤ weightPrefixSuffix (d := 2) (by omega) k ![i, 0] x →
      x ∉ B₂ k l q a b (m + 3) := by
    intro a b ha hb k l i x hi0 hia hx
    exact not_mem_B₂_swap_pair (by omega) (hs0j hb ha i _ hi0 hia) hx
  have hsaj : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (j : Fin q)
      (x : Fin (k + l + 2) → Fin q), j ≠ 0 →
      m + 2 ≤ weightPrefixSuffix (d := 2) (by omega) k ![a, j] x →
      x ∉ B₂ k l q a b (m + 3) := by
    intro a b ha hb k l j x hj0 hx; rw [weightPrefixSuffix_two_eq_iff (by omega)] at hx
    obtain ⟨hpre, hu, hv, hbw⟩ := hx
    have hxt := ih.caj ha hb j x hj0 (le_weightPrefixSuffix_two hpre hu hv (by omega))
    obtain ⟨p₀, hp₀, hxp₀⟩ := hpre
    refine not_mem_B₂_succ_of_forall_eq hxt ⟨Function.update x p₀ 0, fun w hw hadj ↦ ?_⟩
    rcases classify_neighbor_two a b a j ⟨p₀, hp₀, hxp₀⟩ hu hv hadj with
      ⟨huw, hvw, _, hpre_w, hbw_w⟩ | ⟨huw, hvw, _, hpre_w, hbw_w⟩ |
      ⟨huw, hvw, hpre_w, hbw_w⟩ | ⟨p, _, _, huniq_p, hwupd, hbw_w, hzero', ha', hb'⟩
    · exfalso; by_cases hw0 : w (idxFst k l) = 0
      · by_cases hjb : j = b
        · exact hs0b ha hb w (le_weightPrefixSuffix_two hpre_w hw0 (hjb ▸ hvw) (by omega)) hw
        · exact ih.c0j ha hb j w hj0 hjb (le_weightPrefixSuffix_two hpre_w hw0 hvw (by omega)) hw
      · by_cases hjb : j = b
        · exact ih.cib ha hb (w (idxFst k l)) w hw0
            (le_weightPrefixSuffix_two hpre_w rfl (hjb ▸ hvw) (by omega)) hw
        · exact ih.cij ha hb (w (idxFst k l)) j w hw0 huw hj0 hjb
            (le_weightPrefixSuffix_two hpre_w rfl hvw (by omega)) (B₂_mono (by omega) hw)
    · exfalso; by_cases hw0 : w (idxSnd k l) = 0
      · exact hsa0 ha hb w (le_weightPrefixSuffix_two hpre_w huw hw0 (by omega)) hw
      · exact ih.caj ha hb (w (idxSnd k l)) w hw0
          (le_weightPrefixSuffix_two hpre_w huw rfl (by omega)) hw
    · exact False.elim (ih.caj ha hb j w hj0
        (le_weightPrefixSuffix_two hpre_w huw hvw (by omega)) hw)
    · by_cases hjb : j = b
      · have hp : p = p₀ := (huniq_p p₀ hp₀ hxp₀).symm; subst hp; exact hwupd
      · exfalso; have hpre' := exists_lt_of_blockWeight_pos (by omega) hzero'
        rw [Equiv.swap_apply_right] at ha'; rw [Equiv.swap_apply_of_ne_of_ne hj0 hjb] at hb'
        have hw' := ih.c0j ha hb j (swapTwoIso k l q a b w) hj0 hjb
          (le_weightPrefixSuffix_two hpre' ha' hb' (by omega))
        rw [← mem_neighborBootstrapSet_swapTwoIso_iff] at hw'; exact hw' hw
  have hsib : ∀ {a b : Fin q}, a ≠ 0 → b ≠ 0 → ∀ {k l : ℕ} (i : Fin q)
      (x : Fin (k + l + 2) → Fin q), i ≠ 0 →
      m + 2 ≤ weightPrefixSuffix (d := 2) (by omega) k ![i, b] x →
      x ∉ B₂ k l q a b (m + 3) := by
    intro a b ha hb k l i x hi0 hx
    exact not_mem_B₂_swap_pair (by omega) (hsaj hb ha i _ hi0) hx
  refine ⟨hs0b, hs0j, hsaj, fun {a b} ha hb {k l} i j x hi0 hia hj0 hjb hx ↦ ?_⟩
  rw [weightPrefixSuffix_two_eq_iff (by omega)] at hx; obtain ⟨hpre, hu, hv, hbw⟩ := hx
  have hxt := ih.cij ha hb i j x hi0 hia hj0 hjb (le_weightPrefixSuffix_two hpre hu hv (by omega))
  refine not_mem_B₂_succ_of_forall_eq hxt ⟨x, fun w hw hadj ↦ ?_⟩
  exfalso
  rcases classify_neighbor_two a b i j hpre hu hv hadj with
    ⟨huw, hvw, _, hpre_w, hbw_w⟩ | ⟨huw, hvw, _, hpre_w, hbw_w⟩ |
    ⟨huw, hvw, hpre_w, hbw_w⟩ | ⟨_, _, _, _, _, hbw_w, hzero', ha', hb'⟩
  · by_cases hw0 : w (idxFst k l) = 0
    · exact hs0j ha hb j w hj0 hjb (le_weightPrefixSuffix_two hpre_w hw0 hvw (by omega)) hw
    · by_cases hwa : w (idxFst k l) = a
      · exact hsaj ha hb j w hj0 (le_weightPrefixSuffix_two hpre_w hwa hvw (by omega)) hw
      · exact ih.cij ha hb (w (idxFst k l)) j w hw0 hwa hj0 hjb
          (le_weightPrefixSuffix_two hpre_w rfl hvw (by omega)) hw
  · by_cases hw0 : w (idxSnd k l) = 0
    · exact hsi0 ha hb i w hi0 hia (le_weightPrefixSuffix_two hpre_w huw hw0 (by omega)) hw
    · by_cases hwb : w (idxSnd k l) = b
      · exact hsib ha hb i w hi0 (le_weightPrefixSuffix_two hpre_w huw hwb (by omega)) hw
      · exact ih.cij ha hb i (w (idxSnd k l)) w hi0 hia hw0 hwb
          (le_weightPrefixSuffix_two hpre_w huw rfl (by omega)) hw
  · exact ih.cij ha hb i j w hi0 hia hj0 hjb
      (le_weightPrefixSuffix_two hpre_w huw hvw (by omega)) hw
  · have hpre' := exists_lt_of_blockWeight_pos (by omega) hzero'
    rw [Equiv.swap_apply_of_ne_of_ne hi0 hia] at ha'
    rw [Equiv.swap_apply_of_ne_of_ne hj0 hjb] at hb'
    have hw' := ih.cij ha hb i j (swapTwoIso k l q a b w) hi0 hia hj0 hjb
      (le_weightPrefixSuffix_two hpre' ha' hb' (by omega))
    rw [← mem_neighborBootstrapSet_swapTwoIso_iff] at hw'; exact hw' hw

private lemma st6Inv_all {q : ℕ} [NeZero q] (m : ℕ) : ST6Inv q m := by
  induction m with
  | zero => exact st6Inv_base
  | succ _ ih => exact st6Inv_step ih

/-- Lemma `ST6` (`main.tex:539`): lower bounds across all seven suffix regimes for
`[*]^k [0]^{l+2} ∪ [0]^k [*]^l a b` (`a, b ≠ 0`). -/
theorem not_mem_neighborBootstrapSet_prefix_middleTwo
    {k l q : ℕ} [NeZero q] {a b : Fin q} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ (t : ℕ) (x : Fin (k + l + 2) → Fin q), 1 ≤ t →
      t ≤ weightPrefixSuffix (d := 2) (by omega) k ![0, b] x →
      x ∉ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t) ∧
    (∀ (t : ℕ) (x : Fin (k + l + 2) → Fin q), 1 ≤ t →
      t ≤ weightPrefixSuffix (d := 2) (by omega) k ![a, 0] x →
      x ∉ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t) ∧
    (∀ (t : ℕ) (j : Fin q) (x : Fin (k + l + 2) → Fin q), 2 ≤ t → j ≠ 0 → j ≠ b →
      t - 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![0, j] x →
      x ∉ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t) ∧
    (∀ (t : ℕ) (i : Fin q) (x : Fin (k + l + 2) → Fin q), 2 ≤ t → i ≠ 0 → i ≠ a →
      t - 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![i, 0] x →
      x ∉ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t) ∧
    (∀ (t : ℕ) (j : Fin q) (x : Fin (k + l + 2) → Fin q), 2 ≤ t → j ≠ 0 →
      t - 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![a, j] x →
      x ∉ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t) ∧
    (∀ (t : ℕ) (i : Fin q) (x : Fin (k + l + 2) → Fin q), 2 ≤ t → i ≠ 0 →
      t - 1 ≤ weightPrefixSuffix (d := 2) (by omega) k ![i, b] x →
      x ∉ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t) ∧
    (∀ (t : ℕ) (i j : Fin q) (x : Fin (k + l + 2) → Fin q),
      3 ≤ t → i ≠ 0 → i ≠ a → j ≠ 0 → j ≠ b →
      t - 2 ≤ weightPrefixSuffix (d := 2) (by omega) k ![i, j] x →
      x ∉ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t) := by
  refine ⟨fun t x ht hx ↦ ?_, fun t x ht hx ↦ ?_, fun t j x ht hj0 hjb hx ↦ ?_,
    fun t i x ht hi0 hia hx ↦ ?_, fun t j x ht hj0 hx ↦ ?_, fun t i x ht hi0 hx ↦ ?_,
    fun t i j x ht hi0 hia hj0 hjb hx ↦ ?_⟩
  · rw [show t = (t - 1) + 1 by omega, ← B₂]
    exact (st6Inv_all (q := q) (t - 1)).c0b ha hb x (by omega)
  · rw [show t = (t - 1) + 1 by omega, ← B₂]
    exact (st6Inv_all (q := q) (t - 1)).ca0 ha hb x (by omega)
  · rw [show t = (t - 2) + 2 by omega, ← B₂]
    exact (st6Inv_all (q := q) (t - 2)).c0j ha hb j x hj0 hjb (by omega)
  · rw [show t = (t - 2) + 2 by omega, ← B₂]
    exact (st6Inv_all (q := q) (t - 2)).ci0 ha hb i x hi0 hia (by omega)
  · rw [show t = (t - 2) + 2 by omega, ← B₂]
    exact (st6Inv_all (q := q) (t - 2)).caj ha hb j x hj0 (by omega)
  · rw [show t = (t - 2) + 2 by omega, ← B₂]
    exact (st6Inv_all (q := q) (t - 2)).cib ha hb i x hi0 (by omega)
  · rw [show t = (t - 3) + 3 by omega, ← B₂]
    exact (st6Inv_all (q := q) (t - 3)).cij ha hb i j x hi0 hia hj0 hjb (by omega)

end ST6

end

end Papers.arxiv_2503_00990
