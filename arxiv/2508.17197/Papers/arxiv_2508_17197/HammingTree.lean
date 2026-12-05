module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Lvzhou Li, "Optimal Circuit
   Size for Fixed-Hamming-Weight Quantum States Preparation", arXiv:2508.17197,
   https://arxiv.org/abs/2508.17197. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed-Hamming-Weight States, Suffix Sets, and Hamming Trees (`arXiv:2508.17197`, §§1, 2.1, 2.3, 3)

This module formalizes fixed-Hamming-weight (HW-`k`) quantum states on `Cslib.Quantum.Qubits n`
using `Cslib.BitString.weight`, the suffix-constrained sets `ℬ_s^{n,k}` (Section 2.1, Eq. (3)),
full binary trees and their internal-to-leaf node count relation (Section 2.3), and the Hamming
tree construction of Algorithm 1 (`\label{alg:hamming_tree}`, Section 3).

## Main definitions

* `Papers.arxiv_2508_17197.IsHWState`: `n`-qubit normalized quantum state supported on
  computational basis strings of Hamming weight `k` (Section 1, Eq. (1)).
* `Papers.arxiv_2508_17197.suffixStrings`: the suffix-constrained set `ℬ_s^{n,k}` (Eq. (3)).
* `Papers.arxiv_2508_17197.nodeString`: the canonical node string `0^{p - ℓ} 1^ℓ b`.
* `Papers.arxiv_2508_17197.FullBinaryTree`: full binary trees (every internal node has two
  children).
* `Papers.arxiv_2508_17197.HammingNode`, `buildHammingTree`: Algorithm 1.

## Main results

* `Papers.arxiv_2508_17197.isHWState_iff_sum_ket`: equivalence with the explicit ket sum of
  Eq. (1).
* `Papers.arxiv_2508_17197.card_suffixStrings`: `|ℬ_s^{n,k}| = choose p ℓ`.
* `Papers.arxiv_2508_17197.FullBinaryTree.internalCount_add_one_eq_leafCount`: a full binary
  tree has one fewer internal node than leaf nodes (Section 2.3).
* `Papers.arxiv_2508_17197.mem_leaves_buildHammingTree_iff`, `leaves_buildHammingTree_nodup`,
  `leafCount_buildHammingTree`, `internalCount_buildHammingTree`: the leaves of the Hamming tree
  enumerate all `choose n k` strings of weight `k` without duplicates, and it has
  `choose n k - 1` internal nodes.
-/

public section

namespace Papers.arxiv_2508_17197

open Cslib Cslib.Quantum Finset

/-! ### Fixed-Hamming-weight quantum states (§1, Eq. (1)) -/

/-- An `n`-qubit quantum state `ψ` is an **HW-`k` state** (`arXiv:2508.17197`, §1, Eq. (1)) if
it is normalized (`‖ψ‖ = 1`) and every basis string with Hamming weight different from `k` has
amplitude `0`. -/
def IsHWState {n : ℕ} (k : ℕ) (ψ : Qubits n) : Prop :=
  ‖ψ‖ = 1 ∧ ∀ x : Fin n → Bool, BitString.weight x ≠ k → ψ.ofLp x = 0

/-- Definitional characterization of `IsHWState k ψ`. -/
theorem isHWState_iff {n k : ℕ} {ψ : Qubits n} :
    IsHWState k ψ ↔ ‖ψ‖ = 1 ∧ ∀ x : Fin n → Bool, BitString.weight x ≠ k → ψ.ofLp x = 0 := by
  rfl

/-- An HW-`k` state has unit norm. -/
theorem IsHWState.norm_eq_one {n k : ℕ} {ψ : Qubits n} (hψ : IsHWState k ψ) : ‖ψ‖ = 1 :=
  hψ.1

/-- An HW-`k` state has zero amplitude on every basis string of weight different from `k`. -/
theorem IsHWState.ofLp_eq_zero {n k : ℕ} {ψ : Qubits n} (hψ : IsHWState k ψ)
    {x : Fin n → Bool} (hx : BitString.weight x ≠ k) : ψ.ofLp x = 0 :=
  hψ.2 x hx

/-- The squared amplitudes of an HW-`k` state summed over the weight-`k` layer equal `1`. -/
theorem IsHWState.sum_norm_sq_weightLayer {n k : ℕ} {ψ : Qubits n} (hψ : IsHWState k ψ) :
    ∑ x ∈ BitString.weightLayer n k, ‖ψ.ofLp x‖ ^ 2 = 1 := by
  have hnorm : ∑ x : Fin n → Bool, ‖ψ.ofLp x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ.1, one_pow]
  rw [← hnorm]
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
  have hne : BitString.weight x ≠ k := by simpa [BitString.mem_weightLayer] using hx
  rw [hψ.2 x hne, norm_zero, zero_pow two_ne_zero]

/-- Characterization of `IsHWState k ψ` matching Eq. (1) of `arXiv:2508.17197`:
`ψ = ∑_{HW(x) = k} α_x |x⟩` with `∑_{HW(x) = k} |α_x|² = 1`. -/
theorem isHWState_iff_sum_ket {n k : ℕ} {ψ : Qubits n} :
    IsHWState k ψ ↔
      (∑ x ∈ BitString.weightLayer n k, ‖ψ.ofLp x‖ ^ 2 = 1) ∧
        ψ = ∑ x ∈ BitString.weightLayer n k, ψ.ofLp x • ket x := by
  constructor
  · intro hψ
    refine ⟨hψ.sum_norm_sq_weightLayer, ?_⟩
    conv_lhs => rw [← sum_smul_ket ψ]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    have hne : BitString.weight x ≠ k := by simpa [BitString.mem_weightLayer] using hx
    rw [hψ.2 x hne, zero_smul]
  · rintro ⟨hsum, heq⟩
    have hsupp : ∀ x : Fin n → Bool, BitString.weight x ≠ k → ψ.ofLp x = 0 := by
      intro x hx
      rw [heq, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hyk : BitString.weight y = k := BitString.mem_weightLayer.mp hy
      have hxy : x ≠ y := fun h => hx (h ▸ hyk)
      simp [ket_apply, hxy]
    have hnorm_sq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← hsum]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hne : BitString.weight x ≠ k := by simpa [BitString.mem_weightLayer] using hx
      rw [hsupp x hne, norm_zero, zero_pow two_ne_zero]
    have hnorm : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ]
    exact ⟨hnorm, hsupp⟩

/-- Any HW-`k` state on `n` qubits forces `k ≤ n`. -/
theorem IsHWState.le_length {n k : ℕ} {ψ : Qubits n} (hψ : IsHWState k ψ) : k ≤ n := by
  by_contra hlt
  have hzero : ∑ x ∈ BitString.weightLayer n k, ‖ψ.ofLp x‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have h1 : BitString.weight x = k := BitString.mem_weightLayer.mp hx
    have h2 : BitString.weight x ≤ n := BitString.weight_le_length x
    omega
  linarith [hψ.sum_norm_sq_weightLayer]

/-- Every computational basis state `|x⟩` is an HW-`weight(x)` state. -/
theorem isHWState_ket {n : ℕ} (x : Fin n → Bool) :
    IsHWState (BitString.weight x) (ket x) := by
  refine ⟨norm_ket x, fun y hy => ?_⟩
  rw [ket_apply]
  split_ifs with h
  · exact absurd (h ▸ rfl) hy
  · rfl

/-! ### Prefix/suffix weights and suffix-constrained sets `ℬ_s^{n,k}` (§2.1, Eq. (3)) -/

/-- Number of `1` bits of `x` in the prefix positions `0, …, p - 1`. -/
def prefWeight {n : ℕ} (p : ℕ) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j.val < p ∧ x j = true).card

/-- Number of `1` bits of `x` in the suffix positions `p, …, n - 1`. -/
def sufWeight {n : ℕ} (p : ℕ) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin n => p ≤ j.val ∧ x j = true).card

/-- Hamming weight decomposes as prefix weight plus suffix weight. -/
theorem weight_eq_prefWeight_add_sufWeight {n : ℕ} (p : ℕ) (x : Fin n → Bool) :
    BitString.weight x = prefWeight p x + sufWeight p x := by
  rw [BitString.weight, prefWeight, sufWeight, ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hx
      rcases lt_or_ge j.val p with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hx⟩
    · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega

/-- Prefix weight on `0, …, p - 1` is at most `p`. -/
theorem prefWeight_le {n : ℕ} (p : ℕ) (x : Fin n → Bool) : prefWeight p x ≤ p := by
  calc
    prefWeight p x ≤ (Finset.univ.filter fun j : Fin n => j.val < p).card :=
      Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
    _ ≤ (Finset.range p).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun j hj => ?_) (fun a _ b _ h => Fin.ext h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj)
    _ = p := Finset.card_range p

/-- Suffix weight at `p = n` is `0`. -/
@[simp] theorem sufWeight_length {n : ℕ} (x : Fin n → Bool) : sufWeight n x = 0 := by
  rw [sufWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  omega

/-- Suffix weight depends only on coordinates `j ≥ p`. -/
theorem sufWeight_congr {n p : ℕ} {s₁ s₂ : Fin n → Bool}
    (h : ∀ j : Fin n, p ≤ j.val → s₁ j = s₂ j) : sufWeight p s₁ = sufWeight p s₂ := by
  rw [sufWeight, sufWeight]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hj => by rw [h j hj]

/-- Extending a suffix at position `p` by `false` leaves the suffix weight unchanged. -/
theorem sufWeight_update_false {n p : ℕ} (hp : p < n) (suf : Fin n → Bool) :
    sufWeight p (Function.update suf ⟨p, hp⟩ false) = sufWeight (p + 1) suf := by
  rw [sufWeight, sufWeight]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j = ⟨p, hp⟩
  · subst hj; simp
  · have hne : j.val ≠ p := fun h => hj (Fin.ext h)
    rw [Function.update_of_ne hj]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

/-- Extending a suffix at position `p` by `true` adds `1` to the suffix weight. -/
theorem sufWeight_update_true {n p : ℕ} (hp : p < n) (suf : Fin n → Bool) :
    sufWeight p (Function.update suf ⟨p, hp⟩ true) = sufWeight (p + 1) suf + 1 := by
  rw [sufWeight, sufWeight]
  have heq : (Finset.univ.filter fun j : Fin n =>
      p ≤ j.val ∧ Function.update suf ⟨p, hp⟩ true j = true) =
      insert ⟨p, hp⟩ (Finset.univ.filter fun j : Fin n => p + 1 ≤ j.val ∧ suf j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = ⟨p, hp⟩
    · subst hj; simp
    · have hne : j.val ≠ p := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj]
      simp only [hj, false_or]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  rw [heq, Finset.card_insert_of_notMem]
  simp

/-- The suffix-constrained set `ℬ_s^{n,k}` (`arXiv:2508.17197`, §2.1, Eq. (3)): all `n`-bit
strings of Hamming weight `k` agreeing with `suf` on the suffix positions `p, …, n - 1`. -/
def suffixStrings {n : ℕ} (k p : ℕ) (suf : Fin n → Bool) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x => BitString.weight x = k ∧ ∀ j : Fin n, p ≤ j.val → x j = suf j

/-- Membership characterization for `suffixStrings`. -/
theorem mem_suffixStrings {n k p : ℕ} {suf x : Fin n → Bool} :
    x ∈ suffixStrings k p suf ↔
      BitString.weight x = k ∧ ∀ j : Fin n, p ≤ j.val → x j = suf j := by
  simp [suffixStrings]

/-- At `p = n` (empty suffix), `suffixStrings k n suf` is the full weight-`k` layer. -/
theorem suffixStrings_length {n : ℕ} (k : ℕ) (suf : Fin n → Bool) :
    suffixStrings k n suf = BitString.weightLayer n k := by
  ext x
  simp only [mem_suffixStrings, BitString.mem_weightLayer, and_iff_left_iff_imp]
  intro _ j hj
  omega

/-- `suffixStrings k p suf` depends only on coordinates `j ≥ p` of `suf`. -/
theorem suffixStrings_congr {n k p : ℕ} {s₁ s₂ : Fin n → Bool}
    (h : ∀ j : Fin n, p ≤ j.val → s₁ j = s₂ j) :
    suffixStrings k p s₁ = suffixStrings k p s₂ := by
  ext x
  simp only [mem_suffixStrings]
  exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [h j hj]

/-- The `0`-branch and `1`-branch suffix sets at position `p` are disjoint. -/
theorem disjoint_suffixStrings_split {n k p : ℕ} (hp : p < n) (suf : Fin n → Bool) :
    Disjoint (suffixStrings k p (Function.update suf ⟨p, hp⟩ false))
      (suffixStrings k p (Function.update suf ⟨p, hp⟩ true)) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  have h0 := (mem_suffixStrings.mp hx0).2 ⟨p, hp⟩ (le_refl p)
  have h1 := (mem_suffixStrings.mp hx1).2 ⟨p, hp⟩ (le_refl p)
  simp only [Function.update_self] at h0 h1
  rw [h0] at h1
  cases h1

/-- `suffixStrings k (p + 1) suf` partitions into the `0`-branch and `1`-branch at position `p`. -/
theorem suffixStrings_succ_eq_union {n k p : ℕ} (hp : p < n) (suf : Fin n → Bool) :
    suffixStrings k (p + 1) suf =
      suffixStrings k p (Function.update suf ⟨p, hp⟩ false) ∪
        suffixStrings k p (Function.update suf ⟨p, hp⟩ true) := by
  ext x
  simp only [Finset.mem_union, mem_suffixStrings]
  constructor
  · rintro ⟨hw, hs⟩
    cases hxp : x ⟨p, hp⟩
    · refine Or.inl ⟨hw, fun j hj => ?_⟩
      by_cases hjp : j = ⟨p, hp⟩
      · subst hjp; simp [hxp]
      · rw [Function.update_of_ne hjp]
        exact hs j (by have : j.val ≠ p := fun h => hjp (Fin.ext h); omega)
    · refine Or.inr ⟨hw, fun j hj => ?_⟩
      by_cases hjp : j = ⟨p, hp⟩
      · subst hjp; simp [hxp]
      · rw [Function.update_of_ne hjp]
        exact hs j (by have : j.val ≠ p := fun h => hjp (Fin.ext h); omega)
  · rintro (⟨hw, hs⟩ | ⟨hw, hs⟩)
    · refine ⟨hw, fun j hj => ?_⟩
      have hne : j ≠ ⟨p, hp⟩ := fun h => by have hval : j.val = p := congrArg Fin.val h; omega
      simpa [Function.update_of_ne hne] using hs j (by omega)
    · refine ⟨hw, fun j hj => ?_⟩
      have hne : j ≠ ⟨p, hp⟩ := fun h => by have hval : j.val = p := congrArg Fin.val h; omega
      simpa [Function.update_of_ne hne] using hs j (by omega)

/-- The canonical Hamming-tree node string `0^{p - ℓ} 1^ℓ b` (`arXiv:2508.17197`, §3), with
`p = n - i` prefix positions and suffix `b` stored in positions `p, …, n - 1` of `suf`. -/
def nodeString {n : ℕ} (p ℓ : ℕ) (suf : Fin n → Bool) : Fin n → Bool :=
  fun j => if j.val < p then decide (p - ℓ ≤ j.val) else suf j

/-- On prefix positions `j < p`, `nodeString p ℓ suf j` is `true` iff `p - ℓ ≤ j`. -/
theorem nodeString_of_lt {n p ℓ : ℕ} (suf : Fin n → Bool) {j : Fin n} (hj : j.val < p) :
    nodeString p ℓ suf j = decide (p - ℓ ≤ j.val) := by
  simp [nodeString, hj]

/-- On suffix positions `p ≤ j`, `nodeString p ℓ suf j = suf j`. -/
theorem nodeString_of_ge {n p ℓ : ℕ} (suf : Fin n → Bool) {j : Fin n} (hj : p ≤ j.val) :
    nodeString p ℓ suf j = suf j := by
  simp [nodeString, Nat.not_lt.mpr hj]

/-- `nodeString n 0 suf` is the all-`false` bitstring. -/
theorem nodeString_zero_allFalse (n : ℕ) (suf : Fin n → Bool) :
    nodeString n 0 suf = fun _ => false := by
  funext j
  rw [nodeString_of_lt suf j.isLt]
  simp [show ¬ n ≤ j.val by omega]

/-- `nodeString n n suf` is the all-`true` bitstring. -/
theorem nodeString_self_allTrue (n : ℕ) (suf : Fin n → Bool) :
    nodeString n n suf = fun _ => true := by
  funext j
  rw [nodeString_of_lt suf j.isLt]
  simp

/-- The prefix weight of `nodeString p ℓ suf` is `ℓ` when `ℓ ≤ p ≤ n`. -/
theorem prefWeight_nodeString {n p ℓ : ℕ} (hp : p ≤ n) (hℓ : ℓ ≤ p) (suf : Fin n → Bool) :
    prefWeight p (nodeString p ℓ suf) = ℓ := by
  by_cases hn : n = 0
  · subst hn
    have hp0 : p = 0 := by omega
    have hℓ0 : ℓ = 0 := by omega
    subst hp0; subst hℓ0
    simp [prefWeight]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rw [prefWeight]
    have hbij : (Finset.univ.filter fun j : Fin n => j.val < p ∧ nodeString p ℓ suf j = true).card =
        (Finset.Ico (p - ℓ) p).card := by
      refine Finset.card_nbij' Fin.val (fun m => ⟨m % n, Nat.mod_lt m hn_pos⟩)
        (fun j hj => ?_) (fun m hm => ?_) (fun j hj => ?_) (fun m hm => ?_)
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [nodeString_of_lt suf hj.1, decide_eq_true_eq] at hj
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hj.2, hj.1⟩)
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        have hmn : m < n := by omega
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.mod_eq_of_lt hmn]
        refine ⟨hm.2, ?_⟩
        rw [nodeString_of_lt suf hm.2, decide_eq_true_eq]
        exact hm.1
      · exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
      · simp only [Finset.mem_coe, Finset.mem_Ico] at hm
        exact Nat.mod_eq_of_lt (by omega)
    rw [hbij, Nat.card_Ico]
    omega

/-- The Hamming weight of `nodeString p ℓ suf` is `ℓ + sufWeight p suf`. -/
theorem weight_nodeString {n p ℓ : ℕ} (hp : p ≤ n) (hℓ : ℓ ≤ p) (suf : Fin n → Bool) :
    BitString.weight (nodeString p ℓ suf) = ℓ + sufWeight p suf := by
  rw [weight_eq_prefWeight_add_sufWeight p, prefWeight_nodeString hp hℓ]
  congr 1
  exact sufWeight_congr fun j hj => nodeString_of_ge suf hj

/-- When `ℓ = 0` and `sufWeight p suf = k`, `suffixStrings k p suf` is the singleton
`{nodeString p 0 suf}`. -/
theorem suffixStrings_eq_singleton_zero {n k p : ℕ} (hp : p ≤ n) {suf : Fin n → Bool}
    (hs : sufWeight p suf = k) :
    suffixStrings k p suf = {nodeString p 0 suf} := by
  ext x
  simp only [mem_suffixStrings, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, hagree⟩
    have hsx : sufWeight p x = k := (sufWeight_congr hagree).trans hs
    have hpx : prefWeight p x = 0 := by
      have := weight_eq_prefWeight_add_sufWeight p x
      omega
    funext j
    by_cases hj : j.val < p
    · rw [nodeString_of_lt suf hj]
      have hge : ¬ p - 0 ≤ j.val := by omega
      simp only [hge, decide_false]
      by_contra htrue
      have hx1 : x j = true := Bool.eq_true_of_not_eq_false htrue
      have hmem : j ∈ Finset.univ.filter (fun i : Fin n => i.val < p ∧ x i = true) := by
        simp [hj, hx1]
      have hpos : 0 < prefWeight p x := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    · rw [nodeString_of_ge suf (Nat.le_of_not_lt hj)]
      exact hagree j (Nat.le_of_not_lt hj)
  · rintro rfl
    refine ⟨?_, fun j hj => nodeString_of_ge suf hj⟩
    rw [weight_nodeString hp (Nat.zero_le p), zero_add, hs]

/-- When `ℓ = p` and `p + sufWeight p suf = k`, `suffixStrings k p suf` is the singleton
`{nodeString p p suf}`. -/
theorem suffixStrings_eq_singleton_self {n k p : ℕ} (hp : p ≤ n) {suf : Fin n → Bool}
    (hs : p + sufWeight p suf = k) :
    suffixStrings k p suf = {nodeString p p suf} := by
  ext x
  simp only [mem_suffixStrings, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, hagree⟩
    have hsx : sufWeight p x = sufWeight p suf := sufWeight_congr hagree
    have hpx : prefWeight p x = p := by
      have := weight_eq_prefWeight_add_sufWeight p x
      omega
    funext j
    by_cases hj : j.val < p
    · rw [nodeString_of_lt suf hj]
      simp only [Nat.sub_self, Nat.zero_le, decide_true]
      by_contra hfalse
      have hx0 : x j = false := Bool.eq_false_iff.mpr hfalse
      have hsub : (Finset.univ.filter fun i : Fin n => i.val < p ∧ x i = true) ⊂
          (Finset.univ.filter fun i : Fin n => i.val < p) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp [hj], by simp [hx0]⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.1
      have hcard_lt : prefWeight p x < (Finset.univ.filter fun i : Fin n => i.val < p).card :=
        Finset.card_lt_card hsub
      have hcard_le : (Finset.univ.filter fun i : Fin n => i.val < p).card ≤ p := by
        calc
          (Finset.univ.filter fun i : Fin n => i.val < p).card ≤ (Finset.range p).card := by
            refine Finset.card_le_card_of_injOn Fin.val (fun i hi => ?_)
              (fun a _ b _ h => Fin.ext h)
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
          _ = p := Finset.card_range p
      omega
    · rw [nodeString_of_ge suf (Nat.le_of_not_lt hj)]
      exact hagree j (Nat.le_of_not_lt hj)
  · rintro rfl
    refine ⟨?_, fun j hj => nodeString_of_ge suf hj⟩
    rw [weight_nodeString hp (le_refl p), hs]

/-- If `k < sufWeight p suf`, then `suffixStrings k p suf` is empty. -/
theorem suffixStrings_eq_empty_of_lt_sufWeight {n k p : ℕ} {suf : Fin n → Bool}
    (h : k < sufWeight p suf) : suffixStrings k p suf = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hw, hagree⟩ := mem_suffixStrings.mp hx
  have hsx : sufWeight p x = sufWeight p suf := sufWeight_congr hagree
  have := weight_eq_prefWeight_add_sufWeight p x
  omega

/-- Exact cardinality `|ℬ_s^{n,k}| = choose p ℓ` when `ℓ + sufWeight p suf = k` and `p ≤ n`. -/
theorem card_suffixStrings {n k p ℓ : ℕ} {suf : Fin n → Bool}
    (hp : p ≤ n) (hℓ : ℓ + sufWeight p suf = k) :
    (suffixStrings k p suf).card = Nat.choose p ℓ := by
  induction p generalizing ℓ suf with
  | zero =>
    cases ℓ with
    | zero =>
      rw [zero_add] at hℓ
      rw [suffixStrings_eq_singleton_zero (Nat.zero_le n) hℓ, Finset.card_singleton,
        Nat.choose_zero_right]
    | succ ℓ =>
      have hemp : suffixStrings k 0 suf = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hw, hagree⟩ := mem_suffixStrings.mp hx
        have hsx : sufWeight 0 x = sufWeight 0 suf := sufWeight_congr hagree
        have hpx : prefWeight 0 x ≤ 0 := prefWeight_le 0 x
        have := weight_eq_prefWeight_add_sufWeight 0 x
        omega
      rw [hemp, Finset.card_empty, Nat.choose_zero_succ]
  | succ p ih =>
    have hpn : p < n := by omega
    rw [suffixStrings_succ_eq_union hpn suf,
      Finset.card_union_of_disjoint (disjoint_suffixStrings_split hpn suf)]
    have h0 : ℓ + sufWeight p (Function.update suf ⟨p, hpn⟩ false) = k := by
      rw [sufWeight_update_false hpn suf]; exact hℓ
    rw [ih (by omega) h0]
    cases ℓ with
    | zero =>
      have hemp : suffixStrings k p (Function.update suf ⟨p, hpn⟩ true) = ∅ := by
        apply suffixStrings_eq_empty_of_lt_sufWeight
        rw [sufWeight_update_true hpn suf]
        omega
      rw [hemp, Finset.card_empty, add_zero, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ ℓ =>
      have h1 : ℓ + sufWeight p (Function.update suf ⟨p, hpn⟩ true) = k := by
        rw [sufWeight_update_true hpn suf]; omega
      rw [ih (by omega) h1, Nat.choose_succ_succ, add_comm]

/-- For `0 < k < n`, `n ≤ choose n k`. -/
theorem le_choose_of_pos_of_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    n ≤ Nat.choose n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk0) with rfl | hk1
    · simp
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkn) with rfl | hkn'
      · rw [Nat.choose_succ_self_right]
      · have h1 : n ≤ Nat.choose n k := ih hk0 hkn'
        have h2 : 1 ≤ Nat.choose n (k - 1) := Nat.choose_pos (by omega)
        have hsucc : Nat.choose (n + 1) k = Nat.choose n (k - 1) + Nat.choose n k := by
          cases k with
          | zero => omega
          | succ m => exact Nat.choose_succ_succ n m
        omega

/-- A suffix set has cardinality `> 1` iff `0 < ℓ < p`. -/
theorem one_lt_card_suffixStrings_iff {n k p ℓ : ℕ} {suf : Fin n → Bool}
    (hp : p ≤ n) (hℓp : ℓ ≤ p) (hℓ : ℓ + sufWeight p suf = k) :
    1 < (suffixStrings k p suf).card ↔ 0 < ℓ ∧ ℓ < p := by
  rw [card_suffixStrings hp hℓ]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra h0
      have h0' : ℓ = 0 := by omega
      subst h0'; simp at h
    · by_contra hge
      have heq : ℓ = p := by omega
      subst heq; simp at h
  · rintro ⟨h0, hlt⟩
    have hle := le_choose_of_pos_of_lt h0 hlt
    omega

/-! ### Full binary trees (§2.3) and Hamming trees (§3, Algorithm 1) -/

/-- A full binary tree in which every internal node has exactly two children (`arXiv:2508.17197`,
§2.3). -/
inductive FullBinaryTree (α : Type*) where
  /-- A leaf node storing a value. -/
  | leaf (val : α) : FullBinaryTree α
  /-- An internal node storing a value together with its left and right subtrees. -/
  | node (val : α) (left right : FullBinaryTree α) : FullBinaryTree α

namespace FullBinaryTree

/-- Number of leaf nodes of a full binary tree. -/
def leafCount {α : Type*} : FullBinaryTree α → ℕ
  | leaf _ => 1
  | node _ l r => l.leafCount + r.leafCount

/-- Number of internal nodes of a full binary tree. -/
def internalCount {α : Type*} : FullBinaryTree α → ℕ
  | leaf _ => 0
  | node _ l r => 1 + l.internalCount + r.internalCount

/-- Left-to-right list of leaf values of a full binary tree. -/
def leaves {α : Type*} : FullBinaryTree α → List α
  | leaf a => [a]
  | node _ l r => l.leaves ++ r.leaves

/-- Every full binary tree has one fewer internal node than leaf nodes
(`arXiv:2508.17197`, §2.3, `main.tex:257-258`). -/
theorem internalCount_add_one_eq_leafCount {α : Type*} (t : FullBinaryTree α) :
    t.internalCount + 1 = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node _ l r ihl ihr =>
    simp only [internalCount, leafCount]
    omega

/-- The length of `t.leaves` equals `t.leafCount`. -/
theorem length_leaves {α : Type*} (t : FullBinaryTree α) : t.leaves.length = t.leafCount := by
  induction t with
  | leaf _ => rfl
  | node _ l r ihl ihr =>
    simp only [leaves, leafCount, List.length_append, ihl, ihr]

end FullBinaryTree

/-- Data associated with a node of the Hamming tree (`arXiv:2508.17197`, §3, `main.tex:286-288`):
its bitstring `str` (`String(v)`) and depth `layer` (`Layer(v)`). -/
@[ext]
structure HammingNode (n : ℕ) where
  /-- The `n`-bit string `String(v)` associated with the node. -/
  str : Fin n → Bool
  /-- The depth `Layer(v)` of the node in the Hamming tree (root has layer `0`). -/
  layer : ℕ

/-- Recursive construction of a Hamming subtree at remaining prefix length `p = n - layer`,
remaining prefix Hamming weight `ℓ`, and suffix `suf` (`arXiv:2508.17197`, §3, Algorithm 1). -/
def buildHammingSubtree (n : ℕ) :
    (p : ℕ) → ℕ → (Fin n → Bool) → FullBinaryTree (HammingNode n)
  | 0, ℓ, suf => FullBinaryTree.leaf ⟨nodeString 0 ℓ suf, n⟩
  | p + 1, ℓ, suf =>
    if ℓ = 0 ∨ p + 1 ≤ ℓ then
      FullBinaryTree.leaf ⟨nodeString (p + 1) ℓ suf, n - (p + 1)⟩
    else if hpn : p < n then
      let suf₀ := Function.update suf ⟨p, hpn⟩ false
      let suf₁ := Function.update suf ⟨p, hpn⟩ true
      FullBinaryTree.node ⟨nodeString (p + 1) ℓ suf, n - (p + 1)⟩
        (buildHammingSubtree n p ℓ suf₀)
        (buildHammingSubtree n p (ℓ - 1) suf₁)
    else
      FullBinaryTree.leaf ⟨nodeString (p + 1) ℓ suf, n - (p + 1)⟩

/-- Constructing the Hamming tree for `n`-bit strings of Hamming weight `k`
(`arXiv:2508.17197`, Algorithm 1). -/
def buildHammingTree (n k : ℕ) : FullBinaryTree (HammingNode n) :=
  buildHammingSubtree n n k (fun _ => false)

/-- The leaves of `buildHammingSubtree n p ℓ suf` are exactly the elements of
`suffixStrings k p suf`, with no duplicates. -/
theorem leaves_buildHammingSubtree_spec {n k p ℓ : ℕ} {suf : Fin n → Bool}
    (hp : p ≤ n) (hℓp : ℓ ≤ p) (hℓ : ℓ + sufWeight p suf = k) :
    ((buildHammingSubtree n p ℓ suf).leaves.map HammingNode.str).Nodup ∧
      ∀ x : Fin n → Bool,
        x ∈ (buildHammingSubtree n p ℓ suf).leaves.map HammingNode.str ↔
          x ∈ suffixStrings k p suf := by
  induction p generalizing ℓ suf with
  | zero =>
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    rw [zero_add] at hℓ
    simp only [buildHammingSubtree, FullBinaryTree.leaves, List.map_cons, List.map_nil,
      List.nodup_singleton, true_and, List.mem_singleton]
    intro x
    rw [suffixStrings_eq_singleton_zero (Nat.zero_le n) hℓ, Finset.mem_singleton]
  | succ p ih =>
    by_cases hterm : ℓ = 0 ∨ p + 1 ≤ ℓ
    · simp only [buildHammingSubtree, hterm, ↓reduceIte, FullBinaryTree.leaves, List.map_cons,
        List.map_nil, List.nodup_singleton, true_and, List.mem_singleton]
      intro x
      rcases hterm with rfl | hge
      · rw [zero_add] at hℓ
        rw [suffixStrings_eq_singleton_zero hp hℓ, Finset.mem_singleton]
      · have heq : ℓ = p + 1 := by omega
        subst heq
        rw [suffixStrings_eq_singleton_self hp hℓ, Finset.mem_singleton]
    · have hpn : p < n := by omega
      have hℓ_pos : 0 < ℓ := by omega
      have hℓ_lt : ℓ ≤ p := by omega
      simp only [buildHammingSubtree, hterm, hpn, ↓reduceIte, ↓reduceDIte, FullBinaryTree.leaves,
        List.map_append]
      set suf₀ := Function.update suf ⟨p, hpn⟩ false
      set suf₁ := Function.update suf ⟨p, hpn⟩ true
      have h0 : ℓ + sufWeight p suf₀ = k := by
        rw [sufWeight_update_false hpn suf]; exact hℓ
      have h1 : (ℓ - 1) + sufWeight p suf₁ = k := by
        rw [sufWeight_update_true hpn suf]; omega
      obtain ⟨hnd0, hmem0⟩ := ih (by omega) hℓ_lt h0
      obtain ⟨hnd1, hmem1⟩ := ih (by omega) (by omega) h1
      refine ⟨List.nodup_append.mpr ⟨hnd0, hnd1, fun x hx0 y hy1 hxy => ?_⟩, fun x => ?_⟩
      · subst hxy
        exact Finset.disjoint_left.mp (disjoint_suffixStrings_split hpn suf)
          ((hmem0 x).mp hx0) ((hmem1 x).mp hy1)
      · rw [List.mem_append, hmem0, hmem1, suffixStrings_succ_eq_union hpn suf, Finset.mem_union]

/-- The leaves of `buildHammingTree n k` contain no duplicate bitstrings. -/
theorem leaves_buildHammingTree_nodup {n k : ℕ} (hk : k ≤ n) :
    ((buildHammingTree n k).leaves.map HammingNode.str).Nodup := by
  have hℓ : k + sufWeight n (fun _ : Fin n => false) = k := by simp
  exact (leaves_buildHammingSubtree_spec (le_refl n) hk hℓ).1

/-- The leaves of `buildHammingTree n k` encode all `n`-bit strings of Hamming weight `k`
(`arXiv:2508.17197`, §3, `main.tex:292`). -/
theorem mem_leaves_buildHammingTree_iff {n k : ℕ} (hk : k ≤ n) (x : Fin n → Bool) :
    x ∈ (buildHammingTree n k).leaves.map HammingNode.str ↔ BitString.weight x = k := by
  have hℓ : k + sufWeight n (fun _ : Fin n => false) = k := by simp
  rw [buildHammingTree, (leaves_buildHammingSubtree_spec (le_refl n) hk hℓ).2 x,
    suffixStrings_length, BitString.mem_weightLayer]

/-- The Hamming tree for `(n, k)` (`k ≤ n`) has exactly `choose n k` leaf nodes
(`arXiv:2508.17197`, §3, `main.tex:470`). -/
theorem leafCount_buildHammingTree {n k : ℕ} (hk : k ≤ n) :
    (buildHammingTree n k).leafCount = Nat.choose n k := by
  have hlen : ((buildHammingTree n k).leaves.map HammingNode.str).length =
      (buildHammingTree n k).leafCount := by
    rw [List.length_map, FullBinaryTree.length_leaves]
  rw [← hlen, ← List.toFinset_card_of_nodup (leaves_buildHammingTree_nodup hk)]
  have hset : ((buildHammingTree n k).leaves.map HammingNode.str).toFinset =
      BitString.weightLayer n k := by
    ext x
    rw [List.mem_toFinset, mem_leaves_buildHammingTree_iff hk, BitString.mem_weightLayer]
  rw [hset, BitString.card_weightLayer]

/-- The Hamming tree for `(n, k)` (`k ≤ n`) has exactly `choose n k - 1` internal nodes
(`arXiv:2508.17197`, §3, `main.tex:470`). -/
theorem internalCount_buildHammingTree {n k : ℕ} (hk : k ≤ n) :
    (buildHammingTree n k).internalCount = Nat.choose n k - 1 := by
  have h1 := (buildHammingTree n k).internalCount_add_one_eq_leafCount
  have h2 := leafCount_buildHammingTree hk
  omega

end Papers.arxiv_2508_17197
