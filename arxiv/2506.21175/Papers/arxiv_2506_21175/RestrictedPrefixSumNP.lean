module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2506_21175.RestrictedPrefixSumNPDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (NP-Completeness): Theorem 3.10 for Restricted `Min-Σ|Prefixsum|`

Completes the backward direction of `oneInTwoPartitionToOneNeg` (`main.tex:704-732`) via the
convex-combination 3-cap Abel-summation argument and proves **Theorem 3.10**
(`theoorem:prefsumsumweaknphard`, `main.tex:512-514`): the binary decision variant of
`Min-Σ|Prefixsum|` is NP-complete even when the input multiset `S` contains exactly one negative
element (or dually, exactly one positive element).

## Main definitions

* `Papers.arxiv_2506_21175.negateMinAbsPrefixSumInstance`: negation map reducing the
  one-negative case to the one-positive case.

## Main results

* `Papers.arxiv_2506_21175.polyTimeReducible_oneInTwoPartition_oneNeg`.
* `Papers.arxiv_2506_21175.theorem_minAbsPrefixSum_oneNeg_npComplete` and
  `Papers.arxiv_2506_21175.theorem_minAbsPrefixSum_onePos_npComplete`: **Theorem 3.10**
  (`main.tex:512-514`).
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private lemma npPair' {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair encA encB) :=
  ComputableInPolyTime.pair (enc := encPair encA encB) hf hg

private lemma npCongr' {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : f = g) :
    ComputableInPolyTime g encIn encOut :=
  h ▸ hf

private def tripleSortToFun (X : OneInTwoPartitionInstance) (t : Fin (3 * X.length)) :
    Fin (3 * X.length) :=
  if t.val % 3 = 0 then ⟨2 * X.length + t.val / 3, by omega⟩
  else if t.val % 3 = 1 then
    if (X[t.val / 3]'(by omega)).1 ≤ (X[t.val / 3]'(by omega)).2 then ⟨t.val / 3, by omega⟩
    else ⟨X.length + t.val / 3, by omega⟩
  else
    if (X[t.val / 3]'(by omega)).1 ≤ (X[t.val / 3]'(by omega)).2 then
      ⟨X.length + t.val / 3, by omega⟩
    else ⟨t.val / 3, by omega⟩

private def tripleSortInvFun (X : OneInTwoPartitionInstance) (u : Fin (3 * X.length)) :
    Fin (3 * X.length) :=
  if hu1 : u.val < X.length then
    if (X[u.val]'(by omega)).1 ≤ (X[u.val]'(by omega)).2 then ⟨3 * u.val + 1, by omega⟩
    else ⟨3 * u.val + 2, by omega⟩
  else if hu2 : u.val < 2 * X.length then
    if (X[u.val - X.length]'(by omega)).1 ≤ (X[u.val - X.length]'(by omega)).2 then
      ⟨3 * (u.val - X.length) + 2, by omega⟩
    else ⟨3 * (u.val - X.length) + 1, by omega⟩
  else ⟨3 * (u.val - 2 * X.length), by omega⟩

private lemma tripleSortInv_to (X : OneInTwoPartitionInstance) (t : Fin (3 * X.length)) :
    tripleSortInvFun X (tripleSortToFun X t) = t := by
  ext
  unfold tripleSortToFun
  split_ifs with h0 h1 hle hle
  · unfold tripleSortInvFun; dsimp only; split_ifs <;> dsimp only <;> omega
  · unfold tripleSortInvFun; dsimp only; split_ifs <;> dsimp only <;> omega
  · unfold tripleSortInvFun; dsimp only; split_ifs <;> dsimp only <;> try omega
    have heq : X.length + t.val / 3 - X.length = t.val / 3 := Nat.add_sub_cancel_left _ _
    simp_all; omega
  · unfold tripleSortInvFun; dsimp only; split_ifs <;> dsimp only <;> try omega
    have heq : X.length + t.val / 3 - X.length = t.val / 3 := Nat.add_sub_cancel_left _ _
    simp_all
  · unfold tripleSortInvFun; dsimp only; split_ifs <;> dsimp only <;> omega

private lemma tripleSortTo_inv (X : OneInTwoPartitionInstance) (u : Fin (3 * X.length)) :
    tripleSortToFun X (tripleSortInvFun X u) = u := by
  ext
  unfold tripleSortInvFun
  split_ifs with hu1 hle hu2 hle
  · unfold tripleSortToFun; dsimp only
    have hdiv : (3 * u.val + 1) / 3 = u.val := by omega
    have hrem : (3 * u.val + 1) % 3 = 1 := by omega
    simp only [hrem, one_ne_zero, ↓reduceIte, hdiv, hle]
  · unfold tripleSortToFun; dsimp only
    have hdiv : (3 * u.val + 2) / 3 = u.val := by omega
    have hrem : (3 * u.val + 2) % 3 = 2 := by omega
    simp only [hrem, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, hdiv, hle]
  · unfold tripleSortToFun; dsimp only
    have hdiv : (3 * (u.val - X.length) + 2) / 3 = u.val - X.length := by omega
    have hrem : (3 * (u.val - X.length) + 2) % 3 = 2 := by omega
    simp only [hrem, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, hdiv, hle]
    omega
  · unfold tripleSortToFun; dsimp only
    have hdiv : (3 * (u.val - X.length) + 1) / 3 = u.val - X.length := by omega
    have hrem : (3 * (u.val - X.length) + 1) % 3 = 1 := by omega
    simp only [hrem, one_ne_zero, ↓reduceIte, hdiv, hle]
    omega
  · unfold tripleSortToFun; dsimp only
    have hdiv : (3 * (u.val - 2 * X.length)) / 3 = u.val - 2 * X.length := by omega
    have hrem : (3 * (u.val - 2 * X.length)) % 3 = 0 := by omega
    simp only [hrem, ↓reduceIte, hdiv]
    omega

private def tripleSortEquiv (X : OneInTwoPartitionInstance) : Equiv.Perm (Fin (3 * X.length)) where
  toFun := tripleSortToFun X
  invFun := tripleSortInvFun X
  left_inv := tripleSortInv_to X
  right_inv := tripleSortTo_inv X

private lemma tripleSortEquiv_mod0 (X : OneInTwoPartitionInstance) {t : Fin (3 * X.length)}
    (hr : t.val % 3 = 0) :
    (tripleSortEquiv X t).val = 2 * X.length + t.val / 3 := by
  simp [tripleSortEquiv, tripleSortToFun, hr]

private lemma tripleSortEquiv_mod1 (X : OneInTwoPartitionInstance) {t : Fin (3 * X.length)}
    (hr : t.val % 3 = 1) :
    (tripleSortEquiv X t).val =
      if (X[t.val / 3]'(by omega)).1 ≤ (X[t.val / 3]'(by omega)).2 then t.val / 3
      else X.length + t.val / 3 := by
  simp only [tripleSortEquiv, Equiv.coe_fn_mk, tripleSortToFun, hr, one_ne_zero, ↓reduceIte]
  split_ifs <;> rfl

private lemma tripleSortEquiv_mod2 (X : OneInTwoPartitionInstance) {t : Fin (3 * X.length)}
    (hr : t.val % 3 = 2) :
    (tripleSortEquiv X t).val =
      if (X[t.val / 3]'(by omega)).1 ≤ (X[t.val / 3]'(by omega)).2 then X.length + t.val / 3
      else t.val / 3 := by
  simp only [tripleSortEquiv, Equiv.coe_fn_mk, tripleSortToFun, hr,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  split_ifs <;> rfl

private lemma tripleSortEquiv_mem (X : OneInTwoPartitionInstance) (t : Fin (3 * X.length)) :
    (tripleSortEquiv X t).val = t.val / 3 ∨
      (tripleSortEquiv X t).val = X.length + t.val / 3 ∨
      (tripleSortEquiv X t).val = 2 * X.length + t.val / 3 := by
  have hmod : t.val % 3 = 0 ∨ t.val % 3 = 1 ∨ t.val % 3 = 2 := by omega
  rcases hmod with hr | hr | hr
  · right; right; exact tripleSortEquiv_mod0 X hr
  · rw [tripleSortEquiv_mod1 X hr]; split_ifs <;> [left; (right; left)] <;> rfl
  · rw [tripleSortEquiv_mod2 X hr]; split_ifs <;> [(right; left); left] <;> rfl

private lemma backward_caseA_contra {m B : ℕ} (hm2 : 2 ≤ m) {S : List ℤ}
    (hSlen : S.length = 3 * m + 1) {π : Equiv.Perm (Fin S.length)}
    (hπ_le : minPrefixSumCost (fun i : Fin S.length => (S[i.val] : ℝ)) π ≤ (B : ℝ))
    {k : Fin S.length} {b : Fin (3 * m) → ℝ}
    (hb_pos : ∀ t : Fin (3 * m), 0 < b t)
    (hb_mono : ∀ t₁ t₂ : Fin (3 * m), t₁.val ≤ t₂.val → b t₁ ≤ b t₂)
    (hb_jump : ∀ i : ℕ, (hi1 : 1 ≤ i) → (him : i < m) →
      b ⟨3 * i - 1, by omega⟩ < b ⟨3 * i, by omega⟩)
    (hB_opt : ∑ t : Fin (3 * m), ((m - t.val / 3 : ℕ) : ℝ) * b t = (B : ℝ))
    (φ : Fin (3 * m) ≃ {j : Fin S.length // j ≠ k})
    (hS_φ : ∀ t : Fin (3 * m), (S[(π (φ t).val).val] : ℝ) = b t)
    (hcaseA : ∑ j : Fin S.length, ((if j.val < k.val then k.val - j.val
        else if j.val = k.val then 0 else S.length - j.val : ℕ) : ℝ) * (S[(π j).val] : ℝ) ≤
      minPrefixSumCost (fun i : Fin S.length => (S[i.val] : ℝ)) π) :
    False := by
  let wA : Fin (3 * m) → ℕ := fun t =>
    let j := (φ t).val
    if j.val < k.val then k.val - j.val else S.length - j.val
  have hwA_eq :
      ∑ j : Fin S.length, ((if j.val < k.val then k.val - j.val
          else if j.val = k.val then 0 else S.length - j.val : ℕ) : ℝ) *
        (S[(π j).val] : ℝ) =
      ∑ t : Fin (3 * m), (wA t : ℝ) * b t := by
    let fA : Fin S.length → ℝ := fun j =>
      ((if j.val < k.val then k.val - j.val
        else if j.val = k.val then 0 else S.length - j.val : ℕ) : ℝ) *
        (S[(π j).val] : ℝ)
    have hdrop : ∑ j : Fin S.length, fA j = ∑ j : {j : Fin S.length // j ≠ k}, fA j.val := by
      have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin S.length => j ≠ k), fA j =
          ∑ j : {j : Fin S.length // j ≠ k}, fA j.val :=
        Finset.sum_subtype _ (p := fun j => j ≠ k) (fun _ => by simp) fA
      rw [← hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ≠ k)]
      have hsing : (Finset.univ.filter fun j : Fin S.length => ¬ j ≠ k) = {k} := by
        ext j; simp
      rw [hsing, Finset.sum_singleton]; simp [fA]
    change ∑ j : Fin S.length, fA j = _
    rw [hdrop, ← Fintype.sum_equiv φ (fun t => (wA t : ℝ) * b t)]
    intro t
    have hne : (φ t).val.val ≠ k.val := fun hc => (φ t).property (Fin.ext hc)
    dsimp only [fA, wA]
    rw [hS_φ t]
    by_cases hlt : (φ t).val.val < k.val <;> simp [hlt, hne]
  have hcapA2 : ∀ c : ℕ, (Finset.univ.filter fun t : Fin (3 * m) => wA t ≤ c).card ≤ 2 * c := by
    intro c
    have hinj : ∀ t₁ t₂ : Fin (3 * m), (φ t₁).val = (φ t₂).val → t₁ = t₂ :=
      fun _ _ h => φ.injective (Subtype.ext h)
    let Lset := Finset.univ.filter fun t : Fin (3 * m) =>
      (φ t).val.val < k.val ∧ k.val - (φ t).val.val ≤ c
    let Rset := Finset.univ.filter fun t : Fin (3 * m) =>
      k.val < (φ t).val.val ∧ S.length - (φ t).val.val ≤ c
    have hsub : (Finset.univ.filter fun t : Fin (3 * m) => wA t ≤ c) ⊆ Lset ∪ Rset := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, wA] at ht
      have hne : (φ t).val.val ≠ k.val := fun hc => (φ t).property (Fin.ext hc)
      simp only [Finset.mem_union, Lset, Rset, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs at ht with hlt
      · exact Or.inl ⟨hlt, ht⟩
      · exact Or.inr ⟨by omega, ht⟩
    have hL : Lset.card ≤ c := by
      refine (Finset.card_le_card_of_injOn (fun t => k.val - (φ t).val.val - 1) ?_ ?_).trans
        (by simp : (Finset.range c).card ≤ c)
      · intro t ht
        simp only [Finset.mem_coe, Lset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Lset, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        dsimp only at heq; exact hinj t₁ t₂ (Fin.ext (by omega))
    have hR : Rset.card ≤ c := by
      refine (Finset.card_le_card_of_injOn (fun t => S.length - (φ t).val.val - 1) ?_ ?_).trans
        (by simp : (Finset.range c).card ≤ c)
      · intro t ht
        simp only [Finset.mem_coe, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have := (φ t).val.isLt
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have := (φ t₁).val.isLt; have := (φ t₂).val.isLt
        dsimp only at heq; exact hinj t₁ t₂ (Fin.ext (by omega))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le Lset Rset)
    omega
  have hcapA3 : ∀ c : ℕ, (Finset.univ.filter fun t : Fin (3 * m) => wA t ≤ c).card ≤ 3 * c :=
    fun c => (hcapA2 c).trans (by omega)
  have h3 := (weighted_sum_ge_three (by omega) b hb_pos hb_mono hb_jump wA hcapA3).2
  have hleB : ∑ t : Fin (3 * m), (wA t : ℝ) * b t ≤
      ∑ t : Fin (3 * m), ((m - t.val / 3 : ℕ) : ℝ) * b t := by
    rw [← hwA_eq, hB_opt]; linarith
  have heq3m := (h3 hleB).1 m le_rfl
  have hle2m := hcapA2 m
  omega

private lemma backward_caseB_tail_structure {m B : ℕ} (hm2 : 2 ≤ m) {S : List ℤ}
    (hSlen : S.length = 3 * m + 1) {π : Equiv.Perm (Fin S.length)}
    (hπ_le : minPrefixSumCost (fun i : Fin S.length => (S[i.val] : ℝ)) π ≤ (B : ℝ))
    {k ℓ : Fin S.length} (hk_le_ℓ : k.val ≤ ℓ.val) (hℓ_lt : ℓ.val + 1 < S.length)
    (hℓ_neg : prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 1) < 0)
    (hℓ_next_nn : 0 ≤ prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 2))
    {b : Fin (3 * m) → ℝ}
    (hb_pos : ∀ t : Fin (3 * m), 0 < b t)
    (hb_mono : ∀ t₁ t₂ : Fin (3 * m), t₁.val ≤ t₂.val → b t₁ ≤ b t₂)
    (hb_jump : ∀ i : ℕ, (hi1 : 1 ≤ i) → (him : i < m) →
      b ⟨3 * i - 1, by omega⟩ < b ⟨3 * i, by omega⟩)
    (hB_opt : ∑ t : Fin (3 * m), ((m - t.val / 3 : ℕ) : ℝ) * b t = (B : ℝ))
    (φ : Fin (3 * m) ≃ {j : Fin S.length // j ≠ k})
    (hS_φ : ∀ t : Fin (3 * m), (S[(π (φ t).val).val] : ℝ) = b t)
    (hcaseB : minPrefixSumCost (fun i : Fin S.length => (S[i.val] : ℝ)) π =
      (∑ j : Fin S.length, ((if j.val < k.val then k.val - j.val
        else if j.val = k.val then 0
        else if j.val ≤ ℓ.val then j.val - k.val
        else if j.val = ℓ.val + 1 then 0
        else S.length - j.val : ℕ) : ℝ) * (S[(π j).val] : ℝ)) +
      ((ℓ.val + 1 - k.val : ℕ) : ℝ) *
        (-prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 1)) +
      ((S.length - (ℓ.val + 1) : ℕ) : ℝ) *
        prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 2)) :
    k.val = m ∧
    prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (2 * m + 1) = 0 ∧
    (∀ r : Fin m, ∀ hjne : (⟨2 * m + 1 + r.val, by omega⟩ : Fin S.length) ≠ k,
      (φ.symm ⟨⟨2 * m + 1 + r.val, by omega⟩, hjne⟩).val / 3 = r.val) := by
  let jStar : Fin S.length := ⟨ℓ.val + 1, hℓ_lt⟩
  have hjStar_ne : jStar ≠ k := fun hc => by
    have := congrArg Fin.val hc; dsimp [jStar] at this; omega
  let tStar : Fin (3 * m) := φ.symm ⟨jStar, hjStar_ne⟩
  have hφ_tStar : (φ tStar).val = jStar := by
    have := φ.apply_symm_apply ⟨jStar, hjStar_ne⟩
    exact congrArg Subtype.val this
  have hα_pos : 0 < -prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 1) := by
    linarith
  have hαβ_eq :
      (-prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 1)) +
      prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 2) = b tStar := by
    have hstep :
        prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 2) -
        prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 1) =
        (S[(π jStar).val] : ℝ) := by
      rw [prefixSum_eq_sum, prefixSum_eq_sum]
      have hsplit : (Finset.univ.filter fun j : Fin S.length => j.val < ℓ.val + 2) =
          insert jStar (Finset.univ.filter fun j : Fin S.length => j.val < ℓ.val + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jStar]; omega
      have hnm : jStar ∉ Finset.univ.filter fun j : Fin S.length => j.val < ℓ.val + 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, jStar]; omega
      rw [hsplit, Finset.sum_insert hnm]; ring
    have hbt : (S[(π jStar).val] : ℝ) = b tStar := by
      simpa only [hφ_tStar] using hS_φ tStar
    linarith
  let wL : Fin (3 * m) → ℕ := fun t =>
    let j := (φ t).val
    if j.val < k.val then k.val - j.val
    else if j.val ≤ ℓ.val + 1 then j.val - k.val
    else S.length - j.val
  let wR : Fin (3 * m) → ℕ := fun t =>
    let j := (φ t).val
    if j.val < k.val then k.val - j.val
    else if j.val ≤ ℓ.val then j.val - k.val
    else S.length - j.val
  have hcap_gen : ∀ (cut : ℕ), k.val ≤ cut →
      ∀ c : ℕ, (Finset.univ.filter fun t : Fin (3 * m) =>
        (let j := (φ t).val
         if j.val < k.val then k.val - j.val
         else if j.val ≤ cut then j.val - k.val
         else S.length - j.val) ≤ c).card ≤ 3 * c := by
    intro cut hcut c
    dsimp only
    have hinj : ∀ t₁ t₂ : Fin (3 * m), (φ t₁).val = (φ t₂).val → t₁ = t₂ :=
      fun _ _ h => φ.injective (Subtype.ext h)
    let A1 := Finset.univ.filter fun t : Fin (3 * m) =>
      (φ t).val.val < k.val ∧ k.val - (φ t).val.val ≤ c
    let A2 := Finset.univ.filter fun t : Fin (3 * m) =>
      k.val < (φ t).val.val ∧ (φ t).val.val ≤ cut ∧ (φ t).val.val - k.val ≤ c
    let A3 := Finset.univ.filter fun t : Fin (3 * m) =>
      cut < (φ t).val.val ∧ S.length - (φ t).val.val ≤ c
    have hsub : (Finset.univ.filter fun t : Fin (3 * m) =>
        (if (φ t).val.val < k.val then k.val - (φ t).val.val
         else if (φ t).val.val ≤ cut then (φ t).val.val - k.val
         else S.length - (φ t).val.val) ≤ c) ⊆ A1 ∪ (A2 ∪ A3) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hne : (φ t).val.val ≠ k.val := fun hc => (φ t).property (Fin.ext hc)
      simp only [Finset.mem_union, A1, A2, A3, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs at ht with h1 h2
      · exact Or.inl ⟨h1, ht⟩
      · exact Or.inr (Or.inl ⟨by omega, h2, ht⟩)
      · exact Or.inr (Or.inr ⟨by omega, ht⟩)
    have h1 : A1.card ≤ c := by
      refine (Finset.card_le_card_of_injOn (fun t => k.val - (φ t).val.val - 1) ?_ ?_).trans
        (by simp : (Finset.range c).card ≤ c)
      · intro t ht
        simp only [Finset.mem_coe, A1, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, A1, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        dsimp only at heq; exact hinj t₁ t₂ (Fin.ext (by omega))
    have h2 : A2.card ≤ c := by
      refine (Finset.card_le_card_of_injOn (fun t => (φ t).val.val - k.val - 1) ?_ ?_).trans
        (by simp : (Finset.range c).card ≤ c)
      · intro t ht
        simp only [Finset.mem_coe, A2, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, A2, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        dsimp only at heq; exact hinj t₁ t₂ (Fin.ext (by omega))
    have h3 : A3.card ≤ c := by
      refine (Finset.card_le_card_of_injOn (fun t => S.length - (φ t).val.val - 1) ?_ ?_).trans
        (by simp : (Finset.range c).card ≤ c)
      · intro t ht
        simp only [Finset.mem_coe, A3, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have := (φ t).val.isLt
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, A3, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
        have := (φ t₁).val.isLt; have := (φ t₂).val.isLt
        dsimp only at heq; exact hinj t₁ t₂ (Fin.ext (by omega))
    have hu1 := Finset.card_union_le A1 (A2 ∪ A3)
    have hu2 := Finset.card_union_le A2 A3
    have hs := Finset.card_le_card hsub
    omega
  have hcapL : ∀ c : ℕ, (Finset.univ.filter fun t : Fin (3 * m) => wL t ≤ c).card ≤ 3 * c :=
    hcap_gen (ℓ.val + 1) (by omega)
  have hcapR : ∀ c : ℕ, (Finset.univ.filter fun t : Fin (3 * m) => wR t ≤ c).card ≤ 3 * c :=
    hcap_gen ℓ.val hk_le_ℓ
  have hL_ge : (B : ℝ) ≤ ∑ t : Fin (3 * m), (wL t : ℝ) * b t := by
    rw [← hB_opt]; exact (weighted_sum_ge_three (by omega) b hb_pos hb_mono hb_jump wL hcapL).1
  have hR_ge : (B : ℝ) ≤ ∑ t : Fin (3 * m), (wR t : ℝ) * b t := by
    rw [← hB_opt]; exact (weighted_sum_ge_three (by omega) b hb_pos hb_mono hb_jump wR hcapR).1
  have hbase_eq :
      (∑ j : Fin S.length, ((if j.val < k.val then k.val - j.val
          else if j.val = k.val then 0
          else if j.val ≤ ℓ.val then j.val - k.val
          else if j.val = ℓ.val + 1 then 0
          else S.length - j.val : ℕ) : ℝ) * (S[(π j).val] : ℝ)) =
      ∑ t : Fin (3 * m) with t ≠ tStar, (wL t : ℝ) * b t := by
    let f0 : Fin S.length → ℝ := fun j =>
      ((if j.val < k.val then k.val - j.val
        else if j.val = k.val then 0
        else if j.val ≤ ℓ.val then j.val - k.val
        else if j.val = ℓ.val + 1 then 0
        else S.length - j.val : ℕ) : ℝ) * (S[(π j).val] : ℝ)
    have hdrop : ∑ j : Fin S.length, f0 j = ∑ j : {j : Fin S.length // j ≠ k}, f0 j.val := by
      have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin S.length => j ≠ k), f0 j =
          ∑ j : {j : Fin S.length // j ≠ k}, f0 j.val :=
        Finset.sum_subtype _ (p := fun j => j ≠ k) (fun _ => by simp) f0
      rw [← hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ≠ k)]
      have hsing : (Finset.univ.filter fun j : Fin S.length => ¬ j ≠ k) = {k} := by
        ext j; simp
      rw [hsing, Finset.sum_singleton]; simp [f0]
    change ∑ j : Fin S.length, f0 j = _
    rw [hdrop, ← Fintype.sum_equiv φ (fun t => f0 (φ t).val) _ (fun _ => rfl)]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (3 * m)))
      (fun t => t ≠ tStar)]
    have hsing : (Finset.univ.filter fun t : Fin (3 * m) => ¬ t ≠ tStar) = {tStar} := by
      ext t; simp
    rw [hsing, Finset.sum_singleton]
    have hz : f0 (φ tStar).val = 0 := by
      rw [hφ_tStar]; dsimp [f0, jStar]
      have h1 : ¬ ℓ.val + 1 < k.val := by omega
      have h2 : ℓ.val + 1 ≠ k.val := by omega
      have h3 : ¬ ℓ.val + 1 ≤ ℓ.val := by omega
      simp [h1, h2, h3]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hne_t : t ≠ tStar := (Finset.mem_filter.mp ht).2
    have hne_k : (φ t).val.val ≠ k.val := fun hc => (φ t).property (Fin.ext hc)
    have hne_j : (φ t).val.val ≠ ℓ.val + 1 := fun hc =>
      hne_t (φ.injective (Subtype.ext (Fin.ext (by rw [hφ_tStar]; exact hc))))
    dsimp only [f0, wL]
    rw [hS_φ t]
    by_cases h1 : (φ t).val.val < k.val
    · simp [h1]
    · by_cases h2 : (φ t).val.val ≤ ℓ.val
      · have h2' : (φ t).val.val ≤ ℓ.val + 1 := by omega
        simp [h1, hne_k, h2, h2']
      · have h2' : ¬ (φ t).val.val ≤ ℓ.val + 1 := by omega
        simp [h1, hne_k, h2, h2', hne_j]
  have hwLR_other : ∀ t : Fin (3 * m), t ≠ tStar → wR t = wL t := by
    intro t hne
    have hne_j : (φ t).val.val ≠ ℓ.val + 1 := fun hc =>
      hne (φ.injective (Subtype.ext (Fin.ext (by rw [hφ_tStar]; exact hc))))
    dsimp only [wR, wL]
    by_cases h1 : (φ t).val.val < k.val
    · simp [h1]
    · by_cases h2 : (φ t).val.val ≤ ℓ.val
      · have h2' : (φ t).val.val ≤ ℓ.val + 1 := by omega
        simp [h1, h2, h2']
      · have h2' : ¬ (φ t).val.val ≤ ℓ.val + 1 := by omega
        simp [h1, h2, h2']
  have hwL_star : wL tStar = ℓ.val + 1 - k.val := by
    dsimp only [wL]; rw [hφ_tStar]; dsimp [jStar]
    have h1 : ¬ ℓ.val + 1 < k.val := by omega
    simp [h1]
  have hwR_star : wR tStar = S.length - (ℓ.val + 1) := by
    dsimp only [wR]; rw [hφ_tStar]; dsimp [jStar]
    have h1 : ¬ ℓ.val + 1 < k.val := by omega
    have h2 : ¬ ℓ.val + 1 ≤ ℓ.val := by omega
    simp [h1, h2]
  have hsumL_split : ∑ t : Fin (3 * m), (wL t : ℝ) * b t =
      (∑ t : Fin (3 * m) with t ≠ tStar, (wL t : ℝ) * b t) +
        ((ℓ.val + 1 - k.val : ℕ) : ℝ) * b tStar := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (3 * m)))
      (fun t => t ≠ tStar)]
    have hsing : (Finset.univ.filter fun t : Fin (3 * m) => ¬ t ≠ tStar) = {tStar} := by
      ext t; simp
    rw [hsing, Finset.sum_singleton, hwL_star]
  have hsumR_split : ∑ t : Fin (3 * m), (wR t : ℝ) * b t =
      (∑ t : Fin (3 * m) with t ≠ tStar, (wL t : ℝ) * b t) +
        ((S.length - (ℓ.val + 1) : ℕ) : ℝ) * b tStar := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (3 * m)))
      (fun t => t ≠ tStar)]
    have hsing : (Finset.univ.filter fun t : Fin (3 * m) => ¬ t ≠ tStar) = {tStar} := by
      ext t; simp
    rw [hsing, Finset.sum_singleton, hwR_star]
    congr 1
    refine Finset.sum_congr rfl fun t ht => by rw [hwLR_other t (Finset.mem_filter.mp ht).2]
  set α := -prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 1)
  set β := prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (ℓ.val + 2)
  have hconvex :
      b tStar * minPrefixSumCost (fun i : Fin S.length => (S[i.val] : ℝ)) π =
      α * (∑ t : Fin (3 * m), (wL t : ℝ) * b t) +
      β * (∑ t : Fin (3 * m), (wR t : ℝ) * b t) := by
    rw [hcaseB, hbase_eq, hsumL_split, hsumR_split]
    have hαβ : b tStar = α + β := hαβ_eq.symm
    rw [hαβ]; ring
  have hbt_pos : 0 < b tStar := hb_pos tStar
  have hmul_le : b tStar * minPrefixSumCost (fun i : Fin S.length => (S[i.val] : ℝ)) π ≤
      b tStar * (B : ℝ) := mul_le_mul_of_nonneg_left hπ_le hbt_pos.le
  have hL_eq : ∑ t : Fin (3 * m), (wL t : ℝ) * b t = (B : ℝ) := by
    have h1 : α * (B : ℝ) ≤ α * (∑ t : Fin (3 * m), (wL t : ℝ) * b t) :=
      mul_le_mul_of_nonneg_left hL_ge hα_pos.le
    have h2 : β * (B : ℝ) ≤ β * (∑ t : Fin (3 * m), (wR t : ℝ) * b t) :=
      mul_le_mul_of_nonneg_left hR_ge hℓ_next_nn
    have h3 : α * (∑ t : Fin (3 * m), (wL t : ℝ) * b t) +
        β * (∑ t : Fin (3 * m), (wR t : ℝ) * b t) ≤ α * (B : ℝ) + β * (B : ℝ) := by
      rw [← hconvex, ← add_mul, hαβ_eq]; exact hmul_le
    have h4 : α * (∑ t : Fin (3 * m), (wL t : ℝ) * b t) = α * (B : ℝ) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hα_pos) h4
  obtain ⟨_, hwL_exact⟩ :=
    (weighted_sum_ge_three (by omega) b hb_pos hb_mono hb_jump wL hcapL).2
      (by rw [hL_eq, hB_opt])
  have hL_region_sizes : k.val = m ∧ ℓ.val + 1 = 2 * m := by
    have hle_m : ∀ t : Fin (3 * m), wL t ≤ m := fun t => by rw [hwL_exact t]; omega
    have hk_le : k.val ≤ m := by
      by_cases hk0 : k.val = 0
      · omega
      · have hne0 : (⟨0, by omega⟩ : Fin S.length) ≠ k := fun hc =>
          hk0 (congrArg Fin.val hc).symm
        let t0 := φ.symm ⟨⟨0, by omega⟩, hne0⟩
        have hφ0 : (φ t0).val = ⟨0, by omega⟩ :=
          congrArg Subtype.val (φ.apply_symm_apply _)
        have hw0 := hle_m t0
        dsimp only [wL] at hw0; rw [hφ0] at hw0; dsimp at hw0
        have hlt : 0 < k.val := by omega
        simp only [hlt, ↓reduceIte] at hw0; omega
    have hmid_le : ℓ.val + 1 - k.val ≤ m := by
      have hw := hle_m tStar; rw [hwL_star] at hw; exact hw
    have htail_le : 3 * m - (ℓ.val + 1) ≤ m := by
      by_cases hlast : ℓ.val + 1 = 3 * m
      · omega
      · have hne : (⟨ℓ.val + 2, by omega⟩ : Fin S.length) ≠ k := fun hc => by
          have := congrArg Fin.val hc; dsimp at this; omega
        let tR := φ.symm ⟨⟨ℓ.val + 2, by omega⟩, hne⟩
        have hφR : (φ tR).val = ⟨ℓ.val + 2, by omega⟩ :=
          congrArg Subtype.val (φ.apply_symm_apply _)
        have hwR := hle_m tR
        dsimp only [wL] at hwR; rw [hφR] at hwR; dsimp at hwR
        have h1 : ¬ ℓ.val + 2 < k.val := by omega
        have h2 : ¬ ℓ.val + 2 ≤ ℓ.val + 1 := by omega
        simp only [h1, h2, ↓reduceIte] at hwR; omega
    omega
  obtain ⟨hk_eq, hℓ_eq⟩ := hL_region_sizes
  have hβ_zero : β = 0 := by
    by_contra hβ_ne
    have hβ_pos : 0 < β := lt_of_le_of_ne hℓ_next_nn (Ne.symm hβ_ne)
    have hR_eq : ∑ t : Fin (3 * m), (wR t : ℝ) * b t = (B : ℝ) := by
      have h3 : α * (∑ t : Fin (3 * m), (wL t : ℝ) * b t) +
          β * (∑ t : Fin (3 * m), (wR t : ℝ) * b t) ≤ α * (B : ℝ) + β * (B : ℝ) := by
        rw [← hconvex, ← add_mul, hαβ_eq]; exact hmul_le
      rw [hL_eq] at h3
      have h4 : β * (∑ t : Fin (3 * m), (wR t : ℝ) * b t) = β * (B : ℝ) := by
        have := mul_le_mul_of_nonneg_left hR_ge hβ_pos.le; linarith
      exact mul_left_cancel₀ (ne_of_gt hβ_pos) h4
    obtain ⟨_, hwR_exact⟩ :=
      (weighted_sum_ge_three (by omega) b hb_pos hb_mono hb_jump wR hcapR).2
        (by rw [hR_eq, hB_opt])
    have hstar := hwR_exact tStar
    rw [hwR_star] at hstar
    omega
  refine ⟨hk_eq, ?_, ?_⟩
  · have : ℓ.val + 2 = 2 * m + 1 := by omega
    rw [← this]; exact hβ_zero
  · intro r hjne
    let j : Fin S.length := ⟨2 * m + 1 + r.val, by omega⟩
    let t := φ.symm ⟨j, hjne⟩
    have hφt : (φ t).val = j := congrArg Subtype.val (φ.apply_symm_apply _)
    have hw := hwL_exact t
    dsimp only [wL] at hw; rw [hφt] at hw; dsimp [j] at hw
    have h1 : ¬ 2 * m + 1 + r.val < k.val := by omega
    have h2 : ¬ 2 * m + 1 + r.val ≤ ℓ.val + 1 := by omega
    simp only [h1, h2, ↓reduceIte] at hw
    dsimp only [t, j] at hw
    omega

private lemma backward_sorted_vals {X : OneInTwoPartitionInstance}
    (hval : validOneInTwoForRed X = true) :
    let S := redS1 X ++ redS2 X ++ redS3 X ++ [-((redM1 X + redM2 X : ℕ) : ℤ)]
    let m := X.length
    let hSlen : S.length = 3 * m + 1 := (validOneInTwoForRed_props hval).2.2.2.2.2.2.2.2.2.1
    let b : Fin (3 * m) → ℝ := fun t => (S[(tripleSortEquiv X t).val]'(by
      have := (tripleSortEquiv X t).isLt; omega) : ℝ)
    (∀ t : Fin (3 * m), 0 < b t) ∧
    (∀ t₁ t₂ : Fin (3 * m), t₁.val ≤ t₂.val → b t₁ ≤ b t₂) ∧
    (∀ i : ℕ, (hi1 : 1 ≤ i) → (him : i < m) →
      b ⟨3 * i - 1, by omega⟩ < b ⟨3 * i, by omega⟩) ∧
    (∑ t : Fin (3 * m), ((m - t.val / 3 : ℕ) : ℝ) * b t = (redBound X : ℝ)) := by
  obtain ⟨hm2, hallPos, _, _, hM_ge2, hltM, _, _, _, hSlen,
    hS_get_S1, hS_get_S2, hS_get_S3, _, hS_pos_lt, _, _, _, hB_eq, _⟩ :=
    validOneInTwoForRed_props hval
  set m := X.length
  set M := sumPairs X / 2
  set S := redS1 X ++ redS2 X ++ redS3 X ++ [-((redM1 X + redM2 X : ℕ) : ℤ)]
  set B := redBound X
  change ∀ j : Fin S.length, j.val < 3 * m → 0 < (S[j.val] : ℝ) at hS_pos_lt
  change (B : ℝ) = ∑ i : Fin m, ((m - i.val : ℕ) : ℝ) *
    (((m * (X[i.val].1 + (i.val + 1) * M) : ℕ) : ℝ) +
     ((m * (X[i.val].2 + (i.val + 1) * M) : ℕ) : ℝ) +
     (((i.val + 1) * m * M + 1 : ℕ) : ℝ)) at hB_eq
  let τ : Fin (3 * m) ≃ Fin (3 * m) := tripleSortEquiv X
  let b : Fin (3 * m) → ℝ := fun t => (S[(τ t).val]'(by have := (τ t).isLt; omega) : ℝ)
  have hb_pos : ∀ t : Fin (3 * m), 0 < b t := fun t =>
    hS_pos_lt ⟨(τ t).val, by have := (τ t).isLt; omega⟩ (τ t).isLt
  have hb_range : ∀ t : Fin (3 * m),
      (((t.val / 3 + 1) * m * M : ℕ) : ℝ) < b t ∧
      b t < (((t.val / 3 + 2) * m * M : ℕ) : ℝ) := by
    intro t
    set i := t.val / 3
    have hi : i < m := by omega
    have hp := hallPos X[i] (List.getElem_mem hi)
    have hl := hltM X[i] (List.getElem_mem hi)
    have hmod : t.val % 3 = 0 ∨ t.val % 3 = 1 ∨ t.val % 3 = 2 := by omega
    rcases hmod with hr | hr | hr
    · have hτ : (τ t).val = 2 * m + i := tripleSortEquiv_mod0 X hr
      have hget : b t = (((i + 1) * m * M + 1 : ℕ) : ℝ) := by
        dsimp only [b]; simp only [hτ]; rw [hS_get_S3 ⟨i, hi⟩]; push_cast; rfl
      rw [hget]
      have hlt1 : (i + 1) * m * M < (i + 1) * m * M + 1 := by omega
      have hlt2 : (i + 1) * m * M + 1 < (i + 2) * m * M := by nlinarith only [hm2, hM_ge2]
      exact ⟨by exact_mod_cast hlt1, by exact_mod_cast hlt2⟩
    · have hτ1 := tripleSortEquiv_mod1 X hr
      by_cases hle : X[i].1 ≤ X[i].2
      · have hτ : (τ t).val = i := by simpa [τ, i, hle] using hτ1
        have hget : b t = ((m * (X[i].1 + (i + 1) * M) : ℕ) : ℝ) := by
          dsimp only [b]; simp only [hτ]; rw [hS_get_S1 ⟨i, hi⟩]; push_cast; rfl
        rw [hget]
        have hlt1 : (i + 1) * m * M < m * (X[i].1 + (i + 1) * M) := by nlinarith only [hm2, hp.1]
        have hlt2 : m * (X[i].1 + (i + 1) * M) < (i + 2) * m * M := by nlinarith only [hm2, hl.1]
        exact ⟨by exact_mod_cast hlt1, by exact_mod_cast hlt2⟩
      · have hτ : (τ t).val = m + i := by simpa [τ, i, hle] using hτ1
        have hget : b t = ((m * (X[i].2 + (i + 1) * M) : ℕ) : ℝ) := by
          dsimp only [b]; simp only [hτ]; rw [hS_get_S2 ⟨i, hi⟩]; push_cast; rfl
        rw [hget]
        have hlt1 : (i + 1) * m * M < m * (X[i].2 + (i + 1) * M) := by nlinarith only [hm2, hp.2]
        have hlt2 : m * (X[i].2 + (i + 1) * M) < (i + 2) * m * M := by nlinarith only [hm2, hl.2]
        exact ⟨by exact_mod_cast hlt1, by exact_mod_cast hlt2⟩
    · have hτ2 := tripleSortEquiv_mod2 X hr
      by_cases hle : X[i].1 ≤ X[i].2
      · have hτ : (τ t).val = m + i := by simpa [τ, i, hle] using hτ2
        have hget : b t = ((m * (X[i].2 + (i + 1) * M) : ℕ) : ℝ) := by
          dsimp only [b]; simp only [hτ]; rw [hS_get_S2 ⟨i, hi⟩]; push_cast; rfl
        rw [hget]
        have hlt1 : (i + 1) * m * M < m * (X[i].2 + (i + 1) * M) := by nlinarith only [hm2, hp.2]
        have hlt2 : m * (X[i].2 + (i + 1) * M) < (i + 2) * m * M := by nlinarith only [hm2, hl.2]
        exact ⟨by exact_mod_cast hlt1, by exact_mod_cast hlt2⟩
      · have hτ : (τ t).val = i := by simpa [τ, i, hle] using hτ2
        have hget : b t = ((m * (X[i].1 + (i + 1) * M) : ℕ) : ℝ) := by
          dsimp only [b]; simp only [hτ]; rw [hS_get_S1 ⟨i, hi⟩]; push_cast; rfl
        rw [hget]
        have hlt1 : (i + 1) * m * M < m * (X[i].1 + (i + 1) * M) := by nlinarith only [hm2, hp.1]
        have hlt2 : m * (X[i].1 + (i + 1) * M) < (i + 2) * m * M := by nlinarith only [hm2, hl.1]
        exact ⟨by exact_mod_cast hlt1, by exact_mod_cast hlt2⟩
  have hb_mono : ∀ t₁ t₂ : Fin (3 * m), t₁.val ≤ t₂.val → b t₁ ≤ b t₂ := by
    intro t₁ t₂ hle
    by_cases hblk : t₁.val / 3 < t₂.val / 3
    · have h1 := (hb_range t₁).2
      have h2 := (hb_range t₂).1
      have hmid : (t₁.val / 3 + 2) * m * M ≤ (t₂.val / 3 + 1) * m * M := by
        have : t₁.val / 3 + 2 ≤ t₂.val / 3 + 1 := by omega
        exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right m this)
      have hmid' : (((t₁.val / 3 + 2) * m * M : ℕ) : ℝ) ≤
          (((t₂.val / 3 + 1) * m * M : ℕ) : ℝ) := by exact_mod_cast hmid
      linarith
    · have hsame : t₁.val / 3 = t₂.val / 3 := by omega
      set i := t₁.val / 3
      have hi : i < m := by omega
      have hp := hallPos X[i] (List.getElem_mem hi)
      have hmod1 : t₁.val % 3 = 0 ∨ t₁.val % 3 = 1 ∨ t₁.val % 3 = 2 := by omega
      have hmod2 : t₂.val % 3 = 0 ∨ t₂.val % 3 = 1 ∨ t₂.val % 3 = 2 := by omega
      have h12 : t₁.val % 3 ≤ t₂.val % 3 := by omega
      by_cases heq : t₁.val = t₂.val
      · rw [Fin.ext heq]
      · rcases hmod1 with r1 | r1 | r1 <;> rcases hmod2 with r2 | r2 | r2
        · omega
        · have hτ1 : (τ t₁).val = 2 * m + i := tripleSortEquiv_mod0 X r1
          have hb1 : b t₁ = (((i + 1) * m * M + 1 : ℕ) : ℝ) := by
            dsimp only [b]; simp only [hτ1]; rw [hS_get_S3 ⟨i, hi⟩]; push_cast; rfl
          have hτ2' := tripleSortEquiv_mod1 X r2
          by_cases hx : X[i].1 ≤ X[i].2
          · have hτ2 : (τ t₂).val = i := by simpa [τ, ← hsame, i, hx] using hτ2'
            have hb2 : b t₂ = ((m * (X[i].1 + (i + 1) * M) : ℕ) : ℝ) := by
              dsimp only [b]; simp only [hτ2]; rw [hS_get_S1 ⟨i, hi⟩]; push_cast; rfl
            rw [hb1, hb2]; exact_mod_cast (by nlinarith only [hm2, hp.1] : (i + 1) * m * M + 1 ≤
              m * (X[i].1 + (i + 1) * M))
          · have hτ2 : (τ t₂).val = m + i := by simpa [τ, ← hsame, i, hx] using hτ2'
            have hb2 : b t₂ = ((m * (X[i].2 + (i + 1) * M) : ℕ) : ℝ) := by
              dsimp only [b]; simp only [hτ2]; rw [hS_get_S2 ⟨i, hi⟩]; push_cast; rfl
            rw [hb1, hb2]; exact_mod_cast (by nlinarith only [hm2, hp.2] : (i + 1) * m * M + 1 ≤
              m * (X[i].2 + (i + 1) * M))
        · have hτ1 : (τ t₁).val = 2 * m + i := tripleSortEquiv_mod0 X r1
          have hb1 : b t₁ = (((i + 1) * m * M + 1 : ℕ) : ℝ) := by
            dsimp only [b]; simp only [hτ1]; rw [hS_get_S3 ⟨i, hi⟩]; push_cast; rfl
          have hτ2' := tripleSortEquiv_mod2 X r2
          by_cases hx : X[i].1 ≤ X[i].2
          · have hτ2 : (τ t₂).val = m + i := by simpa [τ, ← hsame, i, hx] using hτ2'
            have hb2 : b t₂ = ((m * (X[i].2 + (i + 1) * M) : ℕ) : ℝ) := by
              dsimp only [b]; simp only [hτ2]; rw [hS_get_S2 ⟨i, hi⟩]; push_cast; rfl
            rw [hb1, hb2]; exact_mod_cast (by nlinarith only [hm2, hp.2] : (i + 1) * m * M + 1 ≤
              m * (X[i].2 + (i + 1) * M))
          · have hτ2 : (τ t₂).val = i := by simpa [τ, ← hsame, i, hx] using hτ2'
            have hb2 : b t₂ = ((m * (X[i].1 + (i + 1) * M) : ℕ) : ℝ) := by
              dsimp only [b]; simp only [hτ2]; rw [hS_get_S1 ⟨i, hi⟩]; push_cast; rfl
            rw [hb1, hb2]; exact_mod_cast (by nlinarith only [hm2, hp.1] : (i + 1) * m * M + 1 ≤
              m * (X[i].1 + (i + 1) * M))
        · omega
        · omega
        · have hτ1' := tripleSortEquiv_mod1 X r1
          have hτ2' := tripleSortEquiv_mod2 X r2
          by_cases hx : X[i].1 ≤ X[i].2
          · have hτ1 : (τ t₁).val = i := by simpa [τ, i, hx] using hτ1'
            have hτ2 : (τ t₂).val = m + i := by simpa [τ, ← hsame, i, hx] using hτ2'
            have hb1 : b t₁ = ((m * (X[i].1 + (i + 1) * M) : ℕ) : ℝ) := by
              dsimp only [b]; simp only [hτ1]; rw [hS_get_S1 ⟨i, hi⟩]; push_cast; rfl
            have hb2 : b t₂ = ((m * (X[i].2 + (i + 1) * M) : ℕ) : ℝ) := by
              dsimp only [b]; simp only [hτ2]; rw [hS_get_S2 ⟨i, hi⟩]; push_cast; rfl
            rw [hb1, hb2]; exact_mod_cast (by nlinarith only [hx] : m * (X[i].1 + (i + 1) * M) ≤
              m * (X[i].2 + (i + 1) * M))
          · have hτ1 : (τ t₁).val = m + i := by simpa [τ, i, hx] using hτ1'
            have hτ2 : (τ t₂).val = i := by simpa [τ, ← hsame, i, hx] using hτ2'
            have hb1 : b t₁ = ((m * (X[i].2 + (i + 1) * M) : ℕ) : ℝ) := by
              dsimp only [b]; simp only [hτ1]; rw [hS_get_S2 ⟨i, hi⟩]; push_cast; rfl
            have hb2 : b t₂ = ((m * (X[i].1 + (i + 1) * M) : ℕ) : ℝ) := by
              dsimp only [b]; simp only [hτ2]; rw [hS_get_S1 ⟨i, hi⟩]; push_cast; rfl
            rw [hb1, hb2]; exact_mod_cast (by nlinarith only [hx] : m * (X[i].2 + (i + 1) * M) ≤
              m * (X[i].1 + (i + 1) * M))
        · omega
        · omega
        · omega
  have hb_jump : ∀ i : ℕ, (hi1 : 1 ≤ i) → (him : i < m) →
      b ⟨3 * i - 1, by omega⟩ < b ⟨3 * i, by omega⟩ := by
    intro i hi1 him
    have h1 := (hb_range ⟨3 * i - 1, by omega⟩).2
    have h2 := (hb_range ⟨3 * i, by omega⟩).1
    have hdiv1 : (3 * i - 1) / 3 + 2 = i + 1 := by omega
    have hdiv2 : (3 * i) / 3 + 1 = i + 1 := by omega
    simp only [hdiv1] at h1; simp only [hdiv2] at h2
    linarith
  have hB_opt : ∑ t : Fin (3 * m), ((m - t.val / 3 : ℕ) : ℝ) * b t = (B : ℝ) := by
    rw [hB_eq]
    let e3 : Fin m × Fin 3 ≃ Fin (3 * m) :=
      { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
        invFun := fun t => (⟨t.val / 3, by omega⟩, ⟨t.val % 3, by omega⟩)
        left_inv := fun ⟨⟨a, ha⟩, ⟨r, hr⟩⟩ => by apply Prod.ext <;> ext <;> dsimp <;> omega
        right_inv := fun t => by ext; dsimp; omega }
    rw [← Fintype.sum_equiv e3 _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_three]
    have hd0 : (e3 (i, 0)).val / 3 = i.val := by dsimp [e3]; omega
    have hd1 : (e3 (i, 1)).val / 3 = i.val := by dsimp [e3]; omega
    have hd2 : (e3 (i, 2)).val / 3 = i.val := by dsimp [e3]; omega
    have hb0 : b (e3 (i, 0)) = (((i.val + 1) * m * M + 1 : ℕ) : ℝ) := by
      have hrem : (e3 (i, 0)).val % 3 = 0 := by dsimp [e3]; omega
      have hτ : (τ (e3 (i, 0))).val = 2 * m + i.val := by
        simpa [τ, hd0] using tripleSortEquiv_mod0 X hrem
      dsimp only [b]; simp only [hτ]; rw [hS_get_S3 i]; push_cast; rfl
    have hb12 : b (e3 (i, 1)) + b (e3 (i, 2)) =
        ((m * (X[i.val].1 + (i.val + 1) * M) : ℕ) : ℝ) +
        ((m * (X[i.val].2 + (i.val + 1) * M) : ℕ) : ℝ) := by
      have hrem1 : (e3 (i, 1)).val % 3 = 1 := by dsimp [e3]; omega
      have hrem2 : (e3 (i, 2)).val % 3 = 2 := by dsimp [e3]; omega
      have hτ1' := tripleSortEquiv_mod1 X hrem1
      have hτ2' := tripleSortEquiv_mod2 X hrem2
      by_cases hx : X[i.val].1 ≤ X[i.val].2
      · have hτ1 : (τ (e3 (i, 1))).val = i.val := by simpa [τ, hd1, hx] using hτ1'
        have hτ2 : (τ (e3 (i, 2))).val = m + i.val := by simpa [τ, hd2, hx] using hτ2'
        dsimp only [b]; simp only [hτ1, hτ2]
        rw [hS_get_S1 i, hS_get_S2 i]; push_cast; ring
      · have hτ1 : (τ (e3 (i, 1))).val = m + i.val := by simpa [τ, hd1, hx] using hτ1'
        have hτ2 : (τ (e3 (i, 2))).val = i.val := by simpa [τ, hd2, hx] using hτ2'
        dsimp only [b]; simp only [hτ1, hτ2]
        rw [hS_get_S1 i, hS_get_S2 i]; push_cast; ring
    rw [hd0, hd1, hd2, hb0]
    linear_combination ((m - i.val : ℕ) : ℝ) * hb12
  exact ⟨hb_pos, hb_mono, hb_jump, hB_opt⟩

private lemma backward_extract_choice {X : OneInTwoPartitionInstance}
    (hval : validOneInTwoForRed X = true)
    {S : List ℤ} (hS_eq : S = redS1 X ++ redS2 X ++ redS3 X ++ [-((redM1 X + redM2 X : ℕ) : ℤ)])
    (hSlen : S.length = 3 * X.length + 1)
    (π : Equiv.Perm (Fin S.length))
    (hP2m1_zero : prefixSum (fun i : Fin S.length => (S[i.val] : ℝ)) π (2 * X.length + 1) = 0)
    (htail_mem : ∀ r : Fin X.length,
      let u := (π ⟨2 * X.length + 1 + r.val, by omega⟩).val
      u = r.val ∨ u = X.length + r.val ∨ u = 2 * X.length + r.val) :
    ∃ c : Fin X.length → Bool,
      ∑ i : Fin X.length, (if c i then X[i.val].1 else X[i.val].2) =
      ∑ i : Fin X.length, (if c i then X[i.val].2 else X[i.val].1) := by
  obtain ⟨hm2, _, _, h2M, _, _, hM1_eq, hM2_eq, hM1_ne_M2, _,
    hS_get_S1, hS_get_S2, hS_get_S3, _, _, _, hsum_S3, hsum_all_S, _, hsumPairs_fin⟩ :=
    validOneInTwoForRed_props hval
  simp only [← hS_eq] at hS_get_S1 hS_get_S2 hS_get_S3
  set M := sumPairs X / 2
  set tri := X.length * (X.length + 1) / 2
  set M1 := redM1 X
  set M2 := redM2 X
  have htail_sum_M1 :
      ∑ r : Fin X.length, (S[(π ⟨2 * X.length + 1 + r.val, by omega⟩).val] : ℝ) = (M1 : ℝ) := by
    have htot : ∑ j : Fin S.length, (S[(π j).val] : ℝ) = (M1 : ℝ) := by
      rw [Equiv.sum_comp π (fun i : Fin S.length => (S[i.val] : ℝ))]
      subst hS_eq
      exact hsum_all_S
    have hP2m1 : ∑ j : Fin S.length with j.val < 2 * X.length + 1, (S[(π j).val] : ℝ) = 0 := by
      simpa [prefixSum_eq_sum] using hP2m1_zero
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin S.length))
      (fun j : Fin S.length => j.val < 2 * X.length + 1) (fun j => (S[(π j).val] : ℝ))
    rw [hP2m1, zero_add, htot] at hpart
    rw [← hpart]
    refine Finset.sum_bij
      (fun (r : Fin X.length) _ => (⟨2 * X.length + 1 + r.val, by omega⟩ : Fin S.length))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro r₁ _ r₂ _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro j hj
      have hjge : ¬ j.val < 2 * X.length + 1 := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.val - (2 * X.length + 1), by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp; omega
  let cNat : Fin X.length → ℕ := fun r =>
    let u := (π ⟨2 * X.length + 1 + r.val, by omega⟩).val
    if u = r.val then X.length * (X[r.val].1 + (r.val + 1) * M)
    else if u = X.length + r.val then X.length * (X[r.val].2 + (r.val + 1) * M)
    else (r.val + 1) * X.length * M + 1
  have hcNat_eq : ∀ r : Fin X.length,
      (S[(π ⟨2 * X.length + 1 + r.val, by omega⟩).val] : ℝ) = (cNat r : ℝ) := by
    intro r
    rcases htail_mem r with h1 | h2 | h3
    · dsimp only [cNat]; simp only [h1, ↓reduceIte]
      rw [hS_get_S1 r]; push_cast; rfl
    · dsimp only [cNat]
      have hne1 : X.length + r.val ≠ r.val := by omega
      simp only [h2, hne1, ↓reduceIte]
      rw [hS_get_S2 r]; push_cast; rfl
    · dsimp only [cNat]
      have hne1 : 2 * X.length + r.val ≠ r.val := by omega
      have hne2 : 2 * X.length + r.val ≠ X.length + r.val := by omega
      simp only [h3, hne1, hne2, ↓reduceIte]
      rw [hS_get_S3 r]; push_cast; rfl
  have hsum_cNat : ∑ r : Fin X.length, cNat r = M1 := by
    have hreal : ((∑ r : Fin X.length, cNat r : ℕ) : ℝ) = (M1 : ℝ) := by
      push_cast; rw [← htail_sum_M1]
      exact Finset.sum_congr rfl fun r _ => (hcNat_eq r).symm
    exact_mod_cast hreal
  let s3Cnt := (Finset.univ.filter fun r : Fin X.length =>
    (π ⟨2 * X.length + 1 + r.val, by omega⟩).val = 2 * X.length + r.val).card
  have hmod_m : (∑ r : Fin X.length, cNat r) % X.length = s3Cnt % X.length := by
    have hdecomp_r : ∀ r : Fin X.length, ∃ q,
        cNat r = X.length * q + if (π ⟨2 * X.length + 1 + r.val, by omega⟩).val =
          2 * X.length + r.val then 1 else 0 := by
      intro r
      rcases htail_mem r with h1 | h2 | h3
      · refine ⟨X[r.val].1 + (r.val + 1) * M, ?_⟩
        dsimp only [cNat]
        simp only [h1, show r.val ≠ 2 * X.length + r.val by omega, ↓reduceIte, add_zero]
      · refine ⟨X[r.val].2 + (r.val + 1) * M, ?_⟩
        dsimp only [cNat]
        simp only [h2, show X.length + r.val ≠ r.val by omega,
          show X.length + r.val ≠ 2 * X.length + r.val by omega, ↓reduceIte, add_zero]
      · refine ⟨(r.val + 1) * M, ?_⟩
        dsimp only [cNat]
        simp only [h3, show 2 * X.length + r.val ≠ r.val by omega,
          show 2 * X.length + r.val ≠ X.length + r.val by omega, ↓reduceIte]; ring
    choose q hq using hdecomp_r
    have hsum_q : ∑ r : Fin X.length, cNat r = X.length * (∑ r : Fin X.length, q r) + s3Cnt := by
      calc
        ∑ r : Fin X.length, cNat r = ∑ r : Fin X.length, (X.length * q r +
            if (π ⟨2 * X.length + 1 + r.val, by omega⟩).val =
              2 * X.length + r.val then 1 else 0) :=
          Finset.sum_congr rfl fun r _ => hq r
        _ = X.length * (∑ r : Fin X.length, q r) +
            ∑ r : Fin X.length, if (π ⟨2 * X.length + 1 + r.val, by omega⟩).val =
              2 * X.length + r.val then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = X.length * (∑ r : Fin X.length, q r) + s3Cnt := by
          congr 1; rw [← Finset.sum_filter]; simp [s3Cnt]
    rw [hsum_q, Nat.mul_add_mod]
  have hM1_mod : M1 % X.length = 0 := by
    rw [hM1_eq]
    have : X.length * M + X.length * M * tri = X.length * (M + M * tri) := by ring
    rw [this, Nat.mul_mod_right]
  have hs3_le : s3Cnt ≤ X.length := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin X.length))
      (fun r : Fin X.length =>
        (π ⟨2 * X.length + 1 + r.val, by omega⟩).val = 2 * X.length + r.val)
    simpa using this
  have hs3_zero : s3Cnt = 0 := by
    have hdvd : X.length ∣ s3Cnt :=
      Nat.dvd_of_mod_eq_zero (by rw [← hmod_m, hsum_cNat, hM1_mod])
    rcases Nat.eq_zero_or_pos s3Cnt with h0 | hpos
    · exact h0
    · have hm_le : X.length ≤ s3Cnt := Nat.le_of_dvd hpos hdvd
      have hs3_all : s3Cnt = X.length := by omega
      have hall_S3 : ∀ r : Fin X.length,
          (π ⟨2 * X.length + 1 + r.val, by omega⟩).val = 2 * X.length + r.val := by
        have huniv := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hs3_all)
        intro r
        have : r ∈ Finset.univ.filter fun r : Fin X.length =>
            (π ⟨2 * X.length + 1 + r.val, by omega⟩).val = 2 * X.length + r.val := by
          rw [huniv]; exact Finset.mem_univ r
        exact (Finset.mem_filter.mp this).2
      have hM1_eq_M2 : M1 = M2 := by
        rw [← hsum_cNat, ← hsum_S3]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h3 := hall_S3 r
        dsimp only [cNat]
        simp only [h3, show 2 * X.length + r.val ≠ r.val by omega,
          show 2 * X.length + r.val ≠ X.length + r.val by omega, ↓reduceIte]
      exact absurd hM1_eq_M2 hM1_ne_M2
  have hno_S3 : ∀ r : Fin X.length,
      (π ⟨2 * X.length + 1 + r.val, by omega⟩).val ≠ 2 * X.length + r.val := by
    intro r hc
    have hmem : r ∈ Finset.univ.filter fun r : Fin X.length =>
        (π ⟨2 * X.length + 1 + r.val, by omega⟩).val = 2 * X.length + r.val :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have hpos := Finset.card_pos.mpr ⟨r, hmem⟩
    omega
  let c : Fin X.length → Bool := fun r =>
    decide ((π ⟨2 * X.length + 1 + r.val, by omega⟩).val = r.val)
  refine ⟨c, ?_⟩
  have hcNat_c : ∀ r : Fin X.length,
      cNat r = X.length * ((if c r then X[r.val].1 else X[r.val].2) + (r.val + 1) * M) := by
    intro r
    rcases htail_mem r with h1 | h2 | h3
    · dsimp only [cNat, c]
      simp only [h1, ↓reduceIte, decide_true]
    · dsimp only [cNat, c]
      have hne1 : X.length + r.val ≠ r.val := by omega
      simp only [h2, hne1, ↓reduceIte, decide_false, Bool.false_eq_true]
    · exact absurd h3 (hno_S3 r)
  have hsum_chosen : ∑ r : Fin X.length, (if c r then X[r.val].1 else X[r.val].2) = M := by
    have h1 : X.length * (∑ r : Fin X.length, (if c r then X[r.val].1 else X[r.val].2)) +
        X.length * M * tri = X.length * M + X.length * M * tri := by
      rw [← hM1_eq, ← hsum_cNat]
      calc
        X.length * (∑ r : Fin X.length, (if c r then X[r.val].1 else X[r.val].2)) +
            X.length * M * tri
            = ∑ r : Fin X.length, X.length * (if c r then X[r.val].1 else X[r.val].2) +
                ∑ r : Fin X.length, X.length * ((r.val + 1) * M) := by
          rw [Finset.mul_sum]
          congr 1
          dsimp only [tri]
          rw [← sum_range_succ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin X.length, cNat r := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [hcNat_c r]; ring
    have h2 : X.length * (∑ r : Fin X.length, (if c r then X[r.val].1 else X[r.val].2)) =
        X.length * M := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) h2
  have hsum_both :
      (∑ r : Fin X.length, if c r then X[r.val].1 else X[r.val].2) +
      (∑ r : Fin X.length, if c r then X[r.val].2 else X[r.val].1) = 2 * M := by
    rw [← Finset.sum_add_distrib, h2M, hsumPairs_fin]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> omega
  omega

private lemma oneInTwoPartitionToOneNeg_valid_backward {X : OneInTwoPartitionInstance}
    (hX0 : X.length ≠ 0) (hval : validOneInTwoForRed X = true)
    (hmem : oneInTwoPartitionToOneNeg X ∈ MinAbsPrefixSumOneNegDecision) :
    X ∈ OneInTwoPartition := by
  rw [oneInTwoPartitionToOneNeg_valid_eq hX0 hval, mem_minAbsPrefixSumOneNegDecision_iff,
    mem_minAbsPrefixSumDecision_iff] at hmem
  rw [mem_oneInTwoPartition_iff]
  obtain ⟨hm2, hallPos, hnd, _, hM_ge2, _, hM1_eq, _, _, hSlen,
    _, _, _, _, hS_pos_lt, _, _, hsum_all_S, _, _⟩ := validOneInTwoForRed_props hval
  set m := X.length
  set M1 := redM1 X
  set M2 := redM2 X
  set S := redS1 X ++ redS2 X ++ redS3 X ++ [-((M1 + M2 : ℕ) : ℤ)]
  change ∀ j : Fin S.length, j.val < 3 * m → 0 < (S[j.val] : ℝ) at hS_pos_lt
  rcases hmem with ⟨⟨π, hπ_le⟩, -⟩
  dsimp only at π hπ_le
  rw [flatPairs_eq] at hnd
  refine ⟨hallPos, hnd, ?_⟩
  let k : Fin S.length := π.symm ⟨3 * m, by omega⟩
  have hpos_other : ∀ j : Fin S.length, j ≠ k → 0 < (S[(π j).val] : ℝ) := by
    intro j hne
    have hlt : (π j).val < 3 * m := by
      have hne' : π j ≠ ⟨3 * m, by omega⟩ := fun hc =>
        hne (π.injective (by simpa [k] using hc))
      have hne'' : (π j).val ≠ 3 * m := fun h => hne' (Fin.ext h)
      have := (π j).isLt; omega
    exact hS_pos_lt (π j) hlt
  have hsum_pos : 0 < ∑ j : Fin S.length, (S[j.val] : ℝ) := by
    rw [hsum_all_S]
    have hM1_pos : 0 < M1 := by
      rw [hM1_eq]
      exact Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _
    exact_mod_cast hM1_pos
  obtain ⟨hb_pos, hb_mono, hb_jump, hB_opt⟩ := backward_sorted_vals hval
  let τ : Fin (3 * m) ≃ Fin (3 * m) := tripleSortEquiv X
  let b : Fin (3 * m) → ℝ := fun t => (S[(τ t).val]'(by have := (τ t).isLt; omega) : ℝ)
  let φ : Fin (3 * m) ≃ {j : Fin S.length // j ≠ k} :=
    { toFun := fun t =>
        ⟨π.symm ⟨(τ t).val, by omega⟩, fun hc => by
          have h1 : π (π.symm ⟨(τ t).val, by omega⟩) = π k := congrArg π hc
          simp only [k, Equiv.apply_symm_apply] at h1
          have := congrArg Fin.val h1; dsimp at this; omega⟩
      invFun := fun j =>
        τ.symm ⟨(π j.val).val, by
          have hne : π j.val ≠ ⟨3 * m, by omega⟩ := fun hc =>
            j.property (π.injective (by simpa [k] using hc))
          have hne' : (π j.val).val ≠ 3 * m := fun h => hne (Fin.ext h)
          have := (π j.val).isLt; omega⟩
      left_inv := fun t => by simp
      right_inv := fun j => by
        apply Subtype.ext
        apply π.injective
        dsimp only
        rw [π.apply_symm_apply]
        ext
        simp }
  have hS_φ : ∀ t : Fin (3 * m), (S[(π (φ t).val).val] : ℝ) = b t := by
    intro t
    have h1 : (π (φ t).val).val = (τ t).val :=
      congrArg Fin.val (π.apply_symm_apply ⟨(τ t).val, by omega⟩)
    dsimp only [b]; simp only [h1]
  have hdecomp := prefixSum_oneNeg_general_decomp (S := fun i : Fin S.length => (S[i.val] : ℝ))
    π k hpos_other hsum_pos
  rcases hdecomp with ⟨_, hcaseA⟩ | ⟨ℓ, hk_le_ℓ, hℓ_lt, hℓ_neg, hℓ_next_nn, hcaseB⟩
  · exact (backward_caseA_contra hm2 hSlen hπ_le hb_pos hb_mono hb_jump hB_opt φ hS_φ hcaseA).elim
  · obtain ⟨hk_eq, hP2m1_zero, htail_blk⟩ :=
      backward_caseB_tail_structure hm2 hSlen hπ_le hk_le_ℓ hℓ_lt hℓ_neg hℓ_next_nn
        hb_pos hb_mono hb_jump hB_opt φ hS_φ hcaseB
    have htail_mem : ∀ r : Fin m,
        let u := (π ⟨2 * m + 1 + r.val, by omega⟩).val
        u = r.val ∨ u = m + r.val ∨ u = 2 * m + r.val := by
      intro r
      let j : Fin S.length := ⟨2 * m + 1 + r.val, by omega⟩
      have hjne : j ≠ k := fun hc => by
        have := congrArg Fin.val hc; dsimp [j] at this; omega
      let t := φ.symm ⟨j, hjne⟩
      have hblk : t.val / 3 = r.val := htail_blk r hjne
      have hπj : (π j).val = (τ t).val := by
        have hφt : (φ t).val = j := congrArg Subtype.val (φ.apply_symm_apply _)
        have h1 : π (φ t).val = ⟨(τ t).val, by omega⟩ := π.apply_symm_apply _
        rw [hφt] at h1; exact congrArg Fin.val h1
      change (π j).val = _ ∨ (π j).val = _ ∨ (π j).val = _
      rw [hπj]
      have hmem_t := tripleSortEquiv_mem X t
      rw [hblk] at hmem_t
      exact hmem_t
    exact backward_extract_choice hval rfl hSlen π hP2m1_zero htail_mem

private lemma oneInTwoPartitionToOneNeg_mem_iff (X : OneInTwoPartitionInstance) :
    oneInTwoPartitionToOneNeg X ∈ MinAbsPrefixSumOneNegDecision ↔ X ∈ OneInTwoPartition := by
  by_cases hX0 : X.length = 0
  · exact oneInTwoPartitionToOneNeg_invalid_or_empty_iff (Or.inl hX0)
  · by_cases hval : validOneInTwoForRed X = true
    · exact ⟨oneInTwoPartitionToOneNeg_valid_backward hX0 hval,
        oneInTwoPartitionToOneNeg_valid_forward hX0 hval⟩
    · simp only [Bool.not_eq_true] at hval
      exact oneInTwoPartitionToOneNeg_invalid_or_empty_iff (Or.inr hval)

/-- `OneInTwoPartition` reduces in polynomial time to binary `MinAbsPrefixSumOneNegDecision`. -/
theorem polyTimeReducible_oneInTwoPartition_oneNeg :
    PolyTimeReducible encOneInTwoPartition encMinAbsPrefixSumBin
      OneInTwoPartition MinAbsPrefixSumOneNegDecision :=
  ⟨oneInTwoPartitionToOneNeg, computableInPolyTime_oneInTwoPartitionToOneNeg,
    fun X => (oneInTwoPartitionToOneNeg_mem_iff X).symm⟩

/-- **Theorem 3.10 (one negative element)** (`theoorem:prefsumsumweaknphard`, `main.tex:512-514`):
the binary decision variant of `Min-Σ|Prefixsum|` is NP-complete, even when the input multiset `S`
contains exactly one negative element. -/
theorem theorem_minAbsPrefixSum_oneNeg_npComplete :
    NPComplete encMinAbsPrefixSumBin MinAbsPrefixSumOneNegDecision :=
  ⟨minAbsPrefixSumOneNeg_mem_NP_bin,
    oneInTwoPartition_npHard.trans polyTimeReducible_oneInTwoPartition_oneNeg⟩

/-- Negating every element of a `MinAbsPrefixSumInstance` reduces `MinAbsPrefixSumOneNegDecision`
to `MinAbsPrefixSumOnePosDecision`. -/
def negateMinAbsPrefixSumInstance (inst : MinAbsPrefixSumInstance) : MinAbsPrefixSumInstance :=
  ⟨inst.elements.map (-·), inst.bound⟩

private lemma computableInPolyTime_negateMinAbsPrefixSumInstance :
    ComputableInPolyTime negateMinAbsPrefixSumInstance
      encMinAbsPrefixSumBin encMinAbsPrefixSumBin := by
  have hunpack : ComputableInPolyTime
      (fun inst : MinAbsPrefixSumInstance => (inst.elements, inst.bound))
      encMinAbsPrefixSumBin (encPair (encList encIntBin) encNat) :=
    ComputableInPolyTime.of_eq fun inst => (encMinAbsPrefixSumBin_apply inst).symm
  have helems : ComputableInPolyTime (fun inst : MinAbsPrefixSumInstance => inst.elements)
      encMinAbsPrefixSumBin (encList encIntBin) :=
    npCongr' ((ComputableInPolyTime.fst (encList encIntBin) encNat).comp hunpack) rfl
  have hbd : ComputableInPolyTime (fun inst : MinAbsPrefixSumInstance => inst.bound)
      encMinAbsPrefixSumBin encNat :=
    npCongr' ((ComputableInPolyTime.snd (encList encIntBin) encNat).comp hunpack) rfl
  have hneg : ComputableInPolyTime (fun inst : MinAbsPrefixSumInstance => inst.elements.map (-·))
      encMinAbsPrefixSumBin (encList encIntBin) :=
    npCongr' ((ComputableInPolyTime.map ComputableInPolyTime.intBin_neg).comp helems) rfl
  have hmk : ComputableInPolyTime
      (fun p : List ℤ × ℕ => (⟨p.1, p.2⟩ : MinAbsPrefixSumInstance))
      (encPair (encList encIntBin) encNat) encMinAbsPrefixSumBin :=
    ComputableInPolyTime.of_eq fun p => encMinAbsPrefixSumBin_apply ⟨p.1, p.2⟩
  exact npCongr' (hmk.comp (npPair' hneg hbd)) rfl

private lemma negateMinAbsPrefixSumInstance_mem_iff (inst : MinAbsPrefixSumInstance) :
    negateMinAbsPrefixSumInstance inst ∈ MinAbsPrefixSumOnePosDecision ↔
      inst ∈ MinAbsPrefixSumOneNegDecision := by
  simp only [negateMinAbsPrefixSumInstance, mem_minAbsPrefixSumOnePosDecision_iff,
    mem_minAbsPrefixSumOneNegDecision_iff, mem_minAbsPrefixSumDecision_iff]
  have hcnt : (inst.elements.map (-·)).countP (fun z => decide (0 < z)) =
      inst.elements.countP (fun z => decide (z < 0)) := by
    rw [List.countP_map]
    refine List.countP_congr fun z _ => by simp
  rw [hcnt]
  let e : Fin inst.elements.length ≃ Fin (inst.elements.map (-·)).length :=
    finCongr (by simp)
  have hcost : ∀ π : Equiv.Perm (Fin inst.elements.length),
      minPrefixSumCost (fun i : Fin (inst.elements.map (-·)).length =>
          ((inst.elements.map (-·))[i.val] : ℝ)) (e.symm.trans (π.trans e)) =
        minPrefixSumCost (fun i : Fin inst.elements.length => (inst.elements[i.val] : ℝ)) π := by
    intro π
    rw [minPrefixSumCost_eq_sum, minPrefixSumCost_eq_sum]
    refine (Fintype.sum_equiv e _ _ fun i => ?_).symm
    have hps : prefixSum (fun j : Fin (inst.elements.map (-·)).length =>
        ((inst.elements.map (-·))[j.val] : ℝ)) (e.symm.trans (π.trans e)) ((e i).val + 1) =
        -(prefixSum (fun j : Fin inst.elements.length => (inst.elements[j.val] : ℝ)) π (i.val +
          1)) := by
      rw [prefixSum_eq_sum, prefixSum_eq_sum, ← Finset.sum_neg_distrib]
      refine (Finset.sum_bij (fun (j : Fin inst.elements.length) _ => e j)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj)
        (fun _ _ _ _ h => e.injective h)
        (fun j hj => ⟨e.symm j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj,
          e.apply_symm_apply j⟩)
        (fun j _ => by
          simp only [Equiv.trans_apply, Equiv.symm_apply_apply, List.getElem_map, Int.cast_neg]
          rfl)).symm
    rw [hps, abs_neg]
  refine and_congr_left fun _ => ⟨fun ⟨π', hπ'⟩ => ?_, fun ⟨π, hπ⟩ => ?_⟩
  · refine ⟨e.trans (π'.trans e.symm), ?_⟩
    have hinv : e.symm.trans ((e.trans (π'.trans e.symm)).trans e) = π' := by ext i; simp
    rw [← hcost, hinv]; exact hπ'
  · exact ⟨e.symm.trans (π.trans e), by rw [hcost]; exact hπ⟩

/-- **Theorem 3.10 (one positive element, dual)** (`theoorem:prefsumsumweaknphard`,
`main.tex:512-514`): the binary decision variant of `Min-Σ|Prefixsum|` is NP-complete, even when
the input multiset `S` contains exactly one positive element. -/
theorem theorem_minAbsPrefixSum_onePos_npComplete :
    NPComplete encMinAbsPrefixSumBin MinAbsPrefixSumOnePosDecision :=
  ⟨minAbsPrefixSumOnePos_mem_NP_bin,
    theorem_minAbsPrefixSum_oneNeg_npComplete.2.trans
      ⟨negateMinAbsPrefixSumInstance, computableInPolyTime_negateMinAbsPrefixSumInstance,
        fun inst => (negateMinAbsPrefixSumInstance_mem_iff inst).symm⟩⟩

end Papers.arxiv_2506_21175
