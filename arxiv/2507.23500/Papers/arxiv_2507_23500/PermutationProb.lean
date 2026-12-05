module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Feldman, Simon Mauras, Divyarthi
   Mohan, Rebecca Reiffenhäuser, "Online Combinatorial Allocation with Interdependent Values",
   arXiv:2507.23500, https://arxiv.org/abs/2507.23500, DOI:
   https://doi.org/10.1145/3736252.3742518. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Permutation Conditioning and Subset-Averaging Utilities

This module provides exact combinatorial and probabilistic identities for uniform random arrival
orders `σ : Equiv.Perm (Fin n)` and uniform fixed-size subsets of `Fin n`, supporting the
3-step randomness decomposition of Section 3.1 (`main.tex`, lines 371–376), Lemma 1
(`lem:xos_items_prob`), Theorem 1 (`thm:secretary-algo-2e`), Theorem 2 (`thm:secretary-algo-XOSoS`),
Lemma 2 (`lem:4-approx-random-sampling`), Algorithm 3 (`sec:framework`), and the Section 4 analysis.

## Main definitions

* `Papers.arxiv_2507_23500.arrivedSet`: set `A^t` of the first `t` arriving agents under `σ`.
* `Papers.arxiv_2507_23500.permsWithPrefix`: fiber of permutations with `arrivedSet σ t = A`.
* `Papers.arxiv_2507_23500.expectPerm`: expectation under the uniform permutation distribution
  `Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))`.

## Main results

* `Papers.arxiv_2507_23500.card_permsWithPrefix`: exact fiber size `t! * (n - t)!`.
* `Papers.arxiv_2507_23500.sum_permsWithPrefix_succ_split`: prefix-order and last-element
  decomposition (`A^{ℓ+1} = A` split over `i ∈ A`).
* `Papers.arxiv_2507_23500.sum_permsWithPrefix_fix_next`: invariance of prefix-only functions
  when conditioning on the `(ℓ+1)`-th arrival.
* `Papers.arxiv_2507_23500.average_powersetCard_mono`: monotone averages increase with subset
  cardinality.
* `Papers.arxiv_2507_23500.uniformSubsetContaining_prob_ge`: exact marginal inclusion probability
  `(t - 1) / (n - 1)` for uniform `t`-subsets containing `i`.
-/

public section

namespace Papers.arxiv_2507_23500

open Finset

section ArrivedSet

variable {n : ℕ}

/-- The set `A^t = {i_1, ..., i_t}` of the first `t` agents to arrive under arrival order
`σ : Equiv.Perm (Fin n)` (`main.tex`, Section 2.3, line 356). -/
@[expose] def arrivedSet (σ : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun r : Fin n => r.val < t).image σ

theorem arrivedSet_eq_image (σ : Equiv.Perm (Fin n)) (t : ℕ) :
    arrivedSet σ t = (Finset.univ.filter fun r : Fin n => r.val < t).image σ :=
  rfl

theorem mem_arrivedSet_iff {σ : Equiv.Perm (Fin n)} {t : ℕ} {a : Fin n} :
    a ∈ arrivedSet σ t ↔ (σ.symm a).val < t := by
  simp only [arrivedSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simpa using hr
  · intro h
    exact ⟨σ.symm a, h, σ.apply_symm_apply a⟩

@[simp] theorem arrivedSet_zero (σ : Equiv.Perm (Fin n)) : arrivedSet σ 0 = ∅ := by
  ext a
  simp [mem_arrivedSet_iff]

theorem arrivedSet_eq_univ (σ : Equiv.Perm (Fin n)) {t : ℕ} (ht : n ≤ t) :
    arrivedSet σ t = Finset.univ := by
  ext a
  simp only [mem_arrivedSet_iff, Finset.mem_univ, iff_true]
  exact lt_of_lt_of_le (σ.symm a).isLt ht

theorem card_arrivedSet (σ : Equiv.Perm (Fin n)) {t : ℕ} (ht : t ≤ n) :
    (arrivedSet σ t).card = t := by
  rw [arrivedSet, Finset.card_image_of_injective _ σ.injective]
  have hbij : (Finset.univ.filter fun r : Fin n => r.val < t).card = t := by
    let e : Fin t ↪ Fin n := ⟨fun r => ⟨r.1, lt_of_lt_of_le r.2 ht⟩,
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hmap : Finset.univ.filter (fun r : Fin n => r.val < t) = Finset.univ.map e := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hr
        exact ⟨⟨r.1, hr⟩, rfl⟩
      · rintro ⟨s, rfl⟩
        exact s.2
    rw [hmap, Finset.card_map, Finset.card_fin]
  exact hbij

theorem notMem_arrivedSet_at (σ : Equiv.Perm (Fin n)) {t : ℕ} (ht : t < n) :
    σ ⟨t, ht⟩ ∉ arrivedSet σ t := by
  rw [mem_arrivedSet_iff]
  simp

theorem arrivedSet_succ (σ : Equiv.Perm (Fin n)) {t : ℕ} (ht : t < n) :
    arrivedSet σ (t + 1) = insert (σ ⟨t, ht⟩) (arrivedSet σ t) := by
  ext a
  simp only [mem_arrivedSet_iff, Finset.mem_insert]
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | heq
    · exact Or.inr hlt
    · left
      have hsymm : σ.symm a = ⟨t, ht⟩ := Fin.ext heq
      rw [← hsymm, σ.apply_symm_apply]
  · rintro (rfl | hlt)
    · simp
    · exact Nat.lt_succ_of_lt hlt

theorem arrivedSet_erase_last (σ : Equiv.Perm (Fin n)) {t : ℕ} (ht : t < n) :
    (arrivedSet σ (t + 1)).erase (σ ⟨t, ht⟩) = arrivedSet σ t := by
  rw [arrivedSet_succ σ ht, Finset.erase_insert (notMem_arrivedSet_at σ ht)]

theorem arrivedSet_mono (σ : Equiv.Perm (Fin n)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    arrivedSet σ t₁ ⊆ arrivedSet σ t₂ := by
  intro a ha
  rw [mem_arrivedSet_iff] at ha ⊢
  exact lt_of_lt_of_le ha h

end ArrivedSet

section PermEquiv

variable {n : ℕ}

/-- The set of arrival orders `σ : Equiv.Perm (Fin n)` whose first `t` agents are `A`. -/
@[expose] def permsWithPrefix (A : Finset (Fin n)) (t : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => arrivedSet σ t = A

theorem permsWithPrefix_eq_filter (A : Finset (Fin n)) (t : ℕ) :
    permsWithPrefix A t = Finset.univ.filter fun σ => arrivedSet σ t = A :=
  rfl

theorem mem_permsWithPrefix_iff {A : Finset (Fin n)} {t : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ permsWithPrefix A t ↔ arrivedSet σ t = A := by
  simp [permsWithPrefix]

/-- Expectation of `f` under the uniform distribution on `Equiv.Perm (Fin n)`. -/
@[expose] noncomputable def expectPerm (f : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), f σ

theorem expectPerm_eq_avg (f : Equiv.Perm (Fin n) → ℝ) :
    expectPerm f = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), f σ :=
  rfl

/-- `expectPerm` coincides with expectation under
`Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))`. -/
theorem expectPerm_eq_pmf (f : Equiv.Perm (Fin n) → ℝ) :
    expectPerm f = ∑ σ : Equiv.Perm (Fin n),
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) σ).toReal * f σ := by
  rw [expectPerm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

theorem expectPerm_const (c : ℝ) : expectPerm (n := n) (fun _ => c) = c := by
  rw [expectPerm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Fintype.card_ne_zero)
  field_simp [hpos]

theorem expectPerm_add (f g : Equiv.Perm (Fin n) → ℝ) :
    expectPerm (fun σ => f σ + g σ) = expectPerm f + expectPerm g := by
  simp only [expectPerm, Finset.sum_add_distrib, mul_add]

theorem expectPerm_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℝ) :
    expectPerm (fun σ => ∑ x ∈ s, f x σ) = ∑ x ∈ s, expectPerm (f x) := by
  simp only [expectPerm, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expectPerm_mono {f g : Equiv.Perm (Fin n) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    expectPerm f ≤ expectPerm g := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => h σ) ?_
  positivity

/-- Explicit bijection decomposing permutations with prefix set `A` (`|A| = t`) into a prefix
ordering `Fin t ≃ A` and a suffix ordering `Fin (n - t) ≃ {x // x ∉ A}`. -/
def permPrefixEquiv (A : Finset (Fin n)) {t : ℕ} (hA : A.card = t) :
    { σ : Equiv.Perm (Fin n) // arrivedSet σ t = A } ≃
      (Fin t ≃ { x : Fin n // x ∈ A }) × (Fin (n - t) ≃ { x : Fin n // x ∉ A }) where
  toFun := fun ⟨σ, hσ⟩ =>
    have ht : t ≤ n := hA ▸ (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
    ( { toFun := fun r =>
          ⟨σ ⟨r.1, lt_of_lt_of_le r.2 ht⟩, by
            rw [← hσ, mem_arrivedSet_iff]; simp⟩
        invFun := fun x =>
          ⟨(σ.symm x.1).1, by
            have hx : x.1 ∈ arrivedSet σ t := hσ.symm ▸ x.2
            exact mem_arrivedSet_iff.1 hx⟩
        left_inv := fun r => Fin.ext (by simp)
        right_inv := fun x => Subtype.ext (by simp) },
      { toFun := fun r =>
          ⟨σ ⟨t + r.1, by omega⟩, by
            rw [← hσ, mem_arrivedSet_iff]; simp⟩
        invFun := fun x =>
          ⟨(σ.symm x.1).1 - t, by
            have hx : x.1 ∉ arrivedSet σ t := hσ.symm ▸ x.2
            rw [mem_arrivedSet_iff] at hx
            have hlt := (σ.symm x.1).2; omega⟩
        left_inv := fun r => Fin.ext (by simp)
        right_inv := fun x => Subtype.ext (by
          have hx : x.1 ∉ arrivedSet σ t := hσ.symm ▸ x.2
          rw [mem_arrivedSet_iff] at hx
          have hadd : t + ((σ.symm x.1).1 - t) = (σ.symm x.1).1 := by omega
          simp [hadd]) } )
  invFun := fun ⟨e₁, e₂⟩ =>
    have ht : t ≤ n := hA ▸ (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun r =>
          if h : r.1 < t then (e₁ ⟨r.1, h⟩).1 else (e₂ ⟨r.1 - t, by omega⟩).1
        invFun := fun a =>
          if h : a ∈ A then ⟨(e₁.symm ⟨a, h⟩).1, lt_of_lt_of_le (e₁.symm ⟨a, h⟩).2 ht⟩
          else ⟨t + (e₂.symm ⟨a, h⟩).1, by have := (e₂.symm ⟨a, h⟩).2; omega⟩
        left_inv := fun r => by
          by_cases h : r.1 < t
          · simp only [h, ↓reduceDIte, (e₁ ⟨r.1, h⟩).2]
            exact Fin.ext (by
              change (e₁.symm (e₁ ⟨r.1, h⟩)).1 = r.1
              simp)
          · simp only [h, ↓reduceDIte, (e₂ ⟨r.1 - t, by omega⟩).2]
            exact Fin.ext (by
              change t + (e₂.symm (e₂ ⟨r.1 - t, by omega⟩)).1 = r.1
              simp only [Equiv.symm_apply_apply]
              omega)
        right_inv := fun a => by
          by_cases h : a ∈ A
          · simp only [h, ↓reduceDIte, (e₁.symm ⟨a, h⟩).2]
            change (e₁ (e₁.symm ⟨a, h⟩)).1 = a
            simp
          · have hnot : ¬ (t + (e₂.symm ⟨a, h⟩).1 < t) := by omega
            simp only [h, ↓reduceDIte, hnot, Nat.add_sub_cancel_left]
            change (e₂ (e₂.symm ⟨a, h⟩)).1 = a
            simp }
    ⟨σ, by
      ext a
      rw [mem_arrivedSet_iff]
      by_cases h : a ∈ A
      · simp only [σ, Equiv.coe_fn_symm_mk, h, ↓reduceDIte, (e₁.symm ⟨a, h⟩).2]
      · simp only [σ, Equiv.coe_fn_symm_mk, h, ↓reduceDIte, iff_false]
        omega⟩
  left_inv := fun ⟨σ, hσ⟩ => by
    ext r
    by_cases h : r.1 < t
    · simp [h]
    · have hadd : t + (r.1 - t) = r.1 := by omega
      simp [h, hadd]
  right_inv := fun ⟨e₁, e₂⟩ => by
    ext r
    · simp
    · simp

theorem permPrefixEquiv_symm_apply_ge (A : Finset (Fin n)) {t : ℕ} (hA : A.card = t)
    (e₁ : Fin t ≃ { x : Fin n // x ∈ A }) (e₂ : Fin (n - t) ≃ { x : Fin n // x ∉ A })
    (r : Fin n) (hr : t ≤ r.1) :
    ((permPrefixEquiv A hA).symm (e₁, e₂)).1 r = (e₂ ⟨r.1 - t, by omega⟩).1 := by
  have hnot : ¬ (r.1 < t) := by omega
  simp [permPrefixEquiv, hnot]

/-- Exact fiber cardinality: `|{σ : Equiv.Perm (Fin n) | A^t = A}| = t! * (n - t)!`. -/
theorem card_permsWithPrefix (A : Finset (Fin n)) {t : ℕ} (hA : A.card = t) :
    (permsWithPrefix A t).card = t.factorial * (n - t).factorial := by
  have h1 : (permsWithPrefix A t).card =
      Fintype.card { σ : Equiv.Perm (Fin n) // arrivedSet σ t = A } := by
    rw [permsWithPrefix, ← Fintype.card_subtype]
  rw [h1, Fintype.card_congr (permPrefixEquiv A hA), Fintype.card_prod]
  have hc1 : Fintype.card { x : Fin n // x ∈ A } = t := by
    rw [Fintype.card_coe, hA]
  have hc2 : Fintype.card { x : Fin n // x ∉ A } = n - t := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hA]
  have he1 : Fintype.card (Fin t ≃ { x : Fin n // x ∈ A }) = t.factorial := by
    have eqv : Fin t ≃ { x : Fin n // x ∈ A } :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hc1])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin t)) eqv.symm),
      Fintype.card_perm, Fintype.card_fin]
  have he2 : Fintype.card (Fin (n - t) ≃ { x : Fin n // x ∉ A }) = (n - t).factorial := by
    have eqv : Fin (n - t) ≃ { x : Fin n // x ∉ A } :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hc2])
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin (n - t))) eqv.symm),
      Fintype.card_perm, Fintype.card_fin]
  rw [he1, he2]

/-- Partition the sum over all `σ : Equiv.Perm (Fin n)` by the `t`-element prefix set
`arrivedSet σ t`. -/
theorem sum_perm_eq_sum_powersetCard {t : ℕ} (ht : t ≤ n) (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), f σ =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        ∑ σ ∈ permsWithPrefix A t, f σ := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      arrivedSet σ t ∈ (Finset.univ : Finset (Fin n)).powersetCard t := fun σ _ =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card_arrivedSet σ ht⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  rfl

/-- Split `permsWithPrefix A (ℓ + 1)` by the `(ℓ + 1)`-th arriving agent `i ∈ A`. -/
theorem sum_permsWithPrefix_succ_split (A : Finset (Fin n)) {ℓ : ℕ}
    (hℓ : ℓ < n) (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ σ ∈ permsWithPrefix A (ℓ + 1), f σ =
      ∑ i ∈ A, ∑ σ ∈ (permsWithPrefix (A.erase i) ℓ).filter (fun σ => σ ⟨ℓ, hℓ⟩ = i), f σ := by
  have hmaps : ∀ σ ∈ permsWithPrefix A (ℓ + 1), σ ⟨ℓ, hℓ⟩ ∈ A := by
    intro σ hσ
    rw [permsWithPrefix, Finset.mem_filter] at hσ
    rw [← hσ.2, arrivedSet_succ σ hℓ]
    exact Finset.mem_insert_self _ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun i hi => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp only [permsWithPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨harr, hlast⟩
    refine ⟨?_, hlast⟩
    rw [← hlast, ← harr, arrivedSet_erase_last σ hℓ]
  · rintro ⟨harr, hlast⟩
    refine ⟨?_, hlast⟩
    rw [arrivedSet_succ σ hℓ, hlast, harr, Finset.insert_erase hi]

/-- A function `g` that depends only on the first `ℓ` arrivals `σ 0, ..., σ (ℓ - 1)` has the same
average over `permsWithPrefix B ℓ` whether or not we condition on `σ ⟨ℓ, hℓ⟩ = i` (for `i ∉ B`). -/
theorem sum_permsWithPrefix_fix_next (B : Finset (Fin n)) {ℓ : ℕ}
    (hℓ : ℓ < n) (hB : B.card = ℓ) {i : Fin n} (hi : i ∉ B)
    (g : Equiv.Perm (Fin n) → ℝ)
    (hdep : ∀ σ τ : Equiv.Perm (Fin n),
      (∀ r : Fin n, r.1 < ℓ → σ r = τ r) → g σ = g τ) :
    ((n - ℓ : ℕ) : ℝ) *
      ∑ σ ∈ (permsWithPrefix B ℓ).filter (fun σ => σ ⟨ℓ, hℓ⟩ = i), g σ =
      ∑ σ ∈ permsWithPrefix B ℓ, g σ := by
  have hpos : 0 < n - ℓ := by omega
  let e := permPrefixEquiv B hB
  have htot : ∑ σ ∈ permsWithPrefix B ℓ, g σ =
      ∑ p : (Fin ℓ ≃ { x : Fin n // x ∈ B }) × (Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }),
        g (e.symm p).1 := by
    have hsub : ∑ σ ∈ permsWithPrefix B ℓ, g σ =
        ∑ x : { σ : Equiv.Perm (Fin n) // arrivedSet σ ℓ = B }, g x.1 := by
      rw [← Finset.sum_subtype (permsWithPrefix B ℓ) (p := fun σ => arrivedSet σ ℓ = B)
        (by intro σ; simp [permsWithPrefix])]
    rw [hsub]
    exact Fintype.sum_equiv e _ _ (fun x => by simp)
  have hfix : ∑ σ ∈ (permsWithPrefix B ℓ).filter (fun σ => σ ⟨ℓ, hℓ⟩ = i), g σ =
      ∑ p ∈ Finset.univ.filter
        (fun p : (Fin ℓ ≃ { x : Fin n // x ∈ B }) × (Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }) =>
          (p.2 ⟨0, hpos⟩).1 = i),
        g (e.symm p).1 := by
    have hsub : ∑ σ ∈ (permsWithPrefix B ℓ).filter (fun σ => σ ⟨ℓ, hℓ⟩ = i), g σ =
        ∑ x ∈ Finset.univ.filter
          (fun x : { σ : Equiv.Perm (Fin n) // arrivedSet σ ℓ = B } => x.1 ⟨ℓ, hℓ⟩ = i),
          g x.1 := by
      refine Finset.sum_bij (fun σ hσ => ⟨σ, (Finset.mem_filter.1
          (Finset.mem_filter.1 hσ).1).2⟩) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.1 hσ).2
      · intro σ₁ _ σ₂ _ h; exact congrArg Subtype.val h
      · intro x hx
        refine ⟨x.1, ?_, by simp⟩
        rw [Finset.mem_filter, permsWithPrefix, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, x.2⟩, (Finset.mem_filter.1 hx).2⟩
      · intro _ _; rfl
    rw [hsub]
    refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change x.1 ⟨ℓ + 0, _⟩ = i
      simpa using hx.2
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hval : (e.symm p).1 ⟨ℓ, hℓ⟩ = (p.2 ⟨0, hpos⟩).1 := by
        simp [e, permPrefixEquiv]
      rw [hval]
      exact hp.2
    · intro x _; simp
  have hind : ∀ (e₁ : Fin ℓ ≃ { x : Fin n // x ∈ B })
      (e₂ e₂' : Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }),
      g (e.symm (e₁, e₂)).1 = g (e.symm (e₁, e₂')).1 := by
    intro e₁ e₂ e₂'
    apply hdep
    intro r hr
    simp [e, permPrefixEquiv, hr]
  have hcardB : Fintype.card { x : Fin n // x ∉ B } = n - ℓ := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hB]
  have : Nonempty (Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }) :=
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcardB])⟩
  let e₂0 : Fin (n - ℓ) ≃ { x : Fin n // x ∉ B } := Classical.arbitrary _
  rw [htot, hfix, Fintype.sum_prod_type]
  have htot_simp : ∑ e₁ : Fin ℓ ≃ { x : Fin n // x ∈ B },
      ∑ e₂ : Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }, g (e.symm (e₁, e₂)).1 =
      (Fintype.card (Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }) : ℝ) *
        ∑ e₁ : Fin ℓ ≃ { x : Fin n // x ∈ B }, g (e.symm (e₁, e₂0)).1 := by
    have hinner : ∀ e₁, ∑ e₂ : Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }, g (e.symm (e₁, e₂)).1 =
        (Fintype.card (Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }) : ℝ) * g (e.symm (e₁, e₂0)).1 := by
      intro e₁
      rw [Finset.sum_congr rfl fun e₂ _ => hind e₁ e₂ e₂0, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [htot_simp]
  let S₂ : Finset (Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }) :=
    Finset.univ.filter fun e₂ => (e₂ ⟨0, hpos⟩).1 = i
  have hfilt : (Finset.univ.filter
      (fun p : (Fin ℓ ≃ { x : Fin n // x ∈ B }) × (Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }) =>
        (p.2 ⟨0, hpos⟩).1 = i)) = Finset.univ ×ˢ S₂ := by
    ext ⟨e₁, e₂⟩
    simp [S₂]
  rw [hfilt, Finset.sum_product]
  have hfix_simp : ∑ e₁ : Fin ℓ ≃ { x : Fin n // x ∈ B },
      ∑ e₂ ∈ S₂, g (e.symm (e₁, e₂)).1 =
      (S₂.card : ℝ) * ∑ e₁ : Fin ℓ ≃ { x : Fin n // x ∈ B }, g (e.symm (e₁, e₂0)).1 := by
    have hinner : ∀ e₁, ∑ e₂ ∈ S₂, g (e.symm (e₁, e₂)).1 =
        (S₂.card : ℝ) * g (e.symm (e₁, e₂0)).1 := by
      intro e₁
      rw [Finset.sum_congr rfl fun e₂ _ => hind e₁ e₂ e₂0, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hfix_simp, ← mul_assoc]
  have hcard_eq : (n - ℓ) * S₂.card =
      Fintype.card (Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }) := by
    have hfib : ∀ y : { x : Fin n // x ∉ B },
        (Finset.univ.filter fun e₂ : Fin (n - ℓ) ≃ { x : Fin n // x ∉ B } =>
          e₂ ⟨0, hpos⟩ = y).card = S₂.card := by
      intro y
      let sw := Equiv.swap y ⟨i, hi⟩
      refine Finset.card_bij (fun e₂ _ => e₂.trans sw) ?_ ?_ ?_
      · intro e₂ he₂
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at he₂ ⊢
        rw [he₂]
        simp [sw]
      · intro a _ b _ h
        apply Equiv.ext
        intro r
        have h1 := congrArg (fun f => sw.symm (f r)) h
        simpa [sw] using h1
      · intro e₂ he₂
        refine ⟨e₂.trans sw, ?_, by apply Equiv.ext; intro r; simp [sw]⟩
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at he₂ ⊢
        have heq : e₂ ⟨0, hpos⟩ = ⟨i, hi⟩ := Subtype.ext he₂
        rw [heq]
        simp [sw]
    have hsum_card : ∑ y : { x : Fin n // x ∉ B },
        (Finset.univ.filter fun e₂ : Fin (n - ℓ) ≃ { x : Fin n // x ∉ B } =>
          e₂ ⟨0, hpos⟩ = y).card =
        Fintype.card (Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e₂
        simp
      · intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.2 fun e₂ h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
    rw [Finset.sum_congr rfl fun y _ => hfib y, Finset.sum_const, Finset.card_univ, hcardB,
      smul_eq_mul] at hsum_card
    exact hsum_card
  have hcast : ((n - ℓ : ℕ) : ℝ) * (S₂.card : ℝ) =
      (Fintype.card (Fin (n - ℓ) ≃ { x : Fin n // x ∉ B }) : ℝ) := by
    exact_mod_cast hcard_eq
  rw [hcast]

/-- Two-phase expectation decomposition (Section 3.3 & Section 4.2): if `f σ` depends only on the
unordered first-`k₁` sample set `arrivedSet σ k₁` and the relative arrival order of the remaining
`n - k₁` agents `fun r : Fin (n - k₁) => σ ⟨k₁ + r.1, _⟩`, then `expectPerm f` equals the uniform
average over `k₁`-subsets `A` of the uniform average over orderings `e₂ : Fin (n - k₁) ≃ Aᶜ`. -/
theorem expectPerm_two_phase {k₁ : ℕ} (hk₁ : k₁ ≤ n)
    (f : Equiv.Perm (Fin n) → ℝ)
    (g : (A : Finset (Fin n)) → (Fin (n - k₁) ≃ { x : Fin n // x ∉ A }) → ℝ)
    (hfg : ∀ (A : Finset (Fin n)) (hA : A.card = k₁)
      (e₁ : Fin k₁ ≃ { x : Fin n // x ∈ A })
      (e₂ : Fin (n - k₁) ≃ { x : Fin n // x ∉ A }),
      f ((permPrefixEquiv A hA).symm (e₁, e₂)).1 = g A e₂) :
    expectPerm f =
      ((n.choose k₁ : ℝ)⁻¹) *
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k₁,
          (((n - k₁).factorial : ℝ)⁻¹) *
            ∑ e₂ : Fin (n - k₁) ≃ { x : Fin n // x ∉ A }, g A e₂ := by
  rw [expectPerm, sum_perm_eq_sum_powersetCard hk₁ f]
  have hcard_perm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hcard_perm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hAcard : A.card = k₁ := (Finset.mem_powersetCard.1 hA).2
  let e := permPrefixEquiv A hAcard
  have hfib : ∑ σ ∈ permsWithPrefix A k₁, f σ =
      (k₁.factorial : ℝ) * ∑ e₂ : Fin (n - k₁) ≃ { x : Fin n // x ∉ A }, g A e₂ := by
    have hsub : ∑ σ ∈ permsWithPrefix A k₁, f σ =
        ∑ x : { σ : Equiv.Perm (Fin n) // arrivedSet σ k₁ = A }, f x.1 := by
      rw [← Finset.sum_subtype (permsWithPrefix A k₁) (p := fun σ => arrivedSet σ k₁ = A)
        (by intro σ; simp [permsWithPrefix])]
    rw [hsub]
    rw [Fintype.sum_equiv e _ (fun p => f (e.symm p).1) (fun x => by simp)]
    rw [Fintype.sum_prod_type_right]
    have hc1 : Fintype.card (Fin k₁ ≃ { x : Fin n // x ∈ A }) = k₁.factorial := by
      have eqv : Fin k₁ ≃ { x : Fin n // x ∈ A } :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hAcard])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k₁)) eqv.symm),
        Fintype.card_perm, Fintype.card_fin]
    have hinner : ∀ e₂ : Fin (n - k₁) ≃ { x : Fin n // x ∉ A },
        ∑ e₁ : Fin k₁ ≃ { x : Fin n // x ∈ A }, f (e.symm (e₁, e₂)).1 =
        (k₁.factorial : ℝ) * g A e₂ := by
      intro e₂
      rw [Finset.sum_congr rfl fun e₁ _ => hfg A hAcard e₁ e₂, Finset.sum_const,
        Finset.card_univ, hc1, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hfib]
  have hfact : (n.factorial : ℝ) =
      (n.choose k₁ : ℝ) * (k₁.factorial : ℝ) * ((n - k₁).factorial : ℝ) := by
    have hnat : n.choose k₁ * k₁.factorial * (n - k₁).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hk₁
    exact_mod_cast hnat.symm
  have hch_ne : (n.choose k₁ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos hk₁).ne'
  have hk_ne : (k₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k₁)
  have hnk_ne : ((n - k₁).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [hfact]
  field_simp [hch_ne, hk_ne, hnk_ne]

end PermEquiv

section SubsetAverages

variable {α : Type*}

/-- Double-counting monotonicity of uniform subset averages: for any finite set `U`, any
`r < U.card`, and any monotone `f : Finset α → ℝ`, the average of `f` over `r`-subsets of `U` is
at most its average over `(r + 1)`-subsets of `U`. -/
theorem average_powersetCard_mono (U : Finset α) {r : ℕ} (hr : r < U.card)
    {f : Finset α → ℝ} (hf : Monotone f) :
    ((U.card.choose r : ℝ)⁻¹) * ∑ B ∈ U.powersetCard r, f B ≤
      ((U.card.choose (r + 1) : ℝ)⁻¹) * ∑ A ∈ U.powersetCard (r + 1), f A := by
  classical
  have h1 : ((U.card - r : ℕ) : ℝ) * ∑ B ∈ U.powersetCard r, f B =
      ∑ B ∈ U.powersetCard r, ∑ x ∈ U \ B, f B := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hBU, hBcard⟩ := Finset.mem_powersetCard.1 hB
    rw [Finset.sum_const, Finset.card_sdiff_of_subset hBU, hBcard, nsmul_eq_mul]
  have h2 : ∑ B ∈ U.powersetCard r, ∑ x ∈ U \ B, f B ≤
      ∑ B ∈ U.powersetCard r, ∑ x ∈ U \ B, f (insert x B) := by
    refine Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun x _ =>
      hf (Finset.subset_insert x B)
  have h3 : ∑ B ∈ U.powersetCard r, ∑ x ∈ U \ B, f (insert x B) =
      ((r + 1 : ℕ) : ℝ) * ∑ A ∈ U.powersetCard (r + 1), f A := by
    have hsigma :
        ∑ p ∈ (U.powersetCard r).sigma (fun B => U \ B), f (insert p.2 p.1) =
        ∑ q ∈ (U.powersetCard (r + 1)).sigma (fun A => A), f q.1 := by
      refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨B, x⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
        refine ⟨⟨Finset.insert_subset_iff.2 ⟨hp.2.1, hp.1.1⟩, ?_⟩, Finset.mem_insert_self x B⟩
        rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]
      · intro ⟨B₁, x₁⟩ h1 ⟨B₂, x₂⟩ h2 heq
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq
        rcases heq with ⟨hins, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_sdiff] at h1 h2
        have hB : B₁ = B₂ := by
          have := congrArg (fun s => s.erase x₁) hins
          simpa [Finset.erase_insert h1.2.2, Finset.erase_insert h2.2.2] using this
        subst hB; rfl
      · intro ⟨A, x⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
        refine ⟨⟨A.erase x, x⟩, ?_, by simp [Finset.insert_erase hq.2]⟩
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff,
          Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true]
        exact ⟨⟨(Finset.erase_subset x A).trans hq.1.1,
          by rw [Finset.card_erase_of_mem hq.2, hq.1.2]; omega⟩, hq.1.1 hq.2⟩
      · intro _ _; rfl
    rw [Finset.sum_sigma, Finset.sum_sigma] at hsigma
    rw [hsigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    dsimp only
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 hA).2, nsmul_eq_mul]
  have hcomb : ((U.card - r : ℕ) : ℝ) * ∑ B ∈ U.powersetCard r, f B ≤
      ((r + 1 : ℕ) : ℝ) * ∑ A ∈ U.powersetCard (r + 1), f A := by
    linarith
  have hchoose : (U.card.choose r : ℝ) * ((U.card - r : ℕ) : ℝ) =
      (U.card.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    have hnat : U.card.choose (r + 1) * (r + 1) = U.card.choose r * (U.card - r) :=
      Nat.choose_succ_right_eq U.card r
    exact_mod_cast hnat.symm
  have hc1_pos : (0 : ℝ) < (U.card.choose r : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (Nat.le_of_lt hr))
  have hc2_pos : (0 : ℝ) < (U.card.choose (r + 1) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (Nat.succ_le_of_lt hr))
  have hmr_pos : (0 : ℝ) < ((U.card - r : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos r)
  have hscale : ((U.card.choose r : ℝ) * ((U.card - r : ℕ) : ℝ))⁻¹ *
      (((U.card - r : ℕ) : ℝ) * ∑ B ∈ U.powersetCard r, f B) ≤
      ((U.card.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ))⁻¹ *
      (((r + 1 : ℕ) : ℝ) * ∑ A ∈ U.powersetCard (r + 1), f A) := by
    rw [← hchoose]
    exact mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hL : ((U.card.choose r : ℝ) * ((U.card - r : ℕ) : ℝ))⁻¹ *
      (((U.card - r : ℕ) : ℝ) * ∑ B ∈ U.powersetCard r, f B) =
      ((U.card.choose r : ℝ)⁻¹) * ∑ B ∈ U.powersetCard r, f B := by
    field_simp [hc1_pos.ne', hmr_pos.ne']
  have hR : ((U.card.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ))⁻¹ *
      (((r + 1 : ℕ) : ℝ) * ∑ A ∈ U.powersetCard (r + 1), f A) =
      ((U.card.choose (r + 1) : ℝ)⁻¹) * ∑ A ∈ U.powersetCard (r + 1), f A := by
    field_simp [hc2_pos.ne', hr1_pos.ne']
  rw [← hL, ← hR]
  exact hscale

/-- Iterated version of `average_powersetCard_mono` for `r₁ ≤ r₂ ≤ U.card`. -/
theorem average_powersetCard_mono_le (U : Finset α) {r₁ r₂ : ℕ}
    (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ U.card) {f : Finset α → ℝ} (hf : Monotone f) :
    ((U.card.choose r₁ : ℝ)⁻¹) * ∑ B ∈ U.powersetCard r₁, f B ≤
      ((U.card.choose r₂ : ℝ)⁻¹) * ∑ A ∈ U.powersetCard r₂, f A := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst this; exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.1 hlt) (Nat.le_of_succ_le h2)).trans
        (average_powersetCard_mono U (Nat.lt_of_succ_le h2) hf)

/-- Bijection between `t`-subsets of `Fin n` containing `i` and `(t - 1)`-subsets of
`Finset.univ.erase i`. -/
theorem sum_powersetCard_filter_mem {n t : ℕ} (ht : 1 ≤ t) (i : Fin n) (F : Finset (Fin n) → ℝ) :
    ∑ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard t).filter (fun A => i ∈ A), F A =
      ∑ B ∈ (Finset.univ.erase i).powersetCard (t - 1), F (insert i B) := by
  refine Finset.sum_bij (fun A _ => A.erase i) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase i hA.1.1, ?_⟩
    rw [Finset.card_erase_of_mem hA.2, hA.1.2]
  · intro A₁ h1 A₂ h2 heq
    rw [Finset.mem_filter] at h1 h2
    have := congrArg (insert i) heq
    simpa [Finset.insert_erase h1.2, Finset.insert_erase h2.2] using this
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    have hiB : i ∉ B := fun h => (Finset.mem_erase.1 (hB.1 h)).1 rfl
    refine ⟨insert i B, ?_, Finset.erase_insert hiB⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i B⟩
    rw [Finset.card_insert_of_notMem hiB, hB.2]
    omega
  · intro A hA
    rw [Finset.mem_filter] at hA
    rw [Finset.insert_erase hA.2]

theorem card_powersetCard_filter_mem {n t : ℕ} (ht : 1 ≤ t) (i : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard t).filter (fun A => i ∈ A)).card =
      (n - 1).choose (t - 1) := by
  have h := sum_powersetCard_filter_mem (n := n) ht i (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at h
  exact_mod_cast h

/-- Double-counting swap for Step `t` of Theorems 1 and 2 (`main.tex`, line 423):
`∑_{|A|=t} ∑_{i ∈ A} F A i = ∑_i ∑_{|A|=t, i ∈ A} F A i`. -/
theorem sum_powersetCard_mem_swap {n t : ℕ} (F : Finset (Fin n) → Fin n → ℝ) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard t, ∑ i ∈ A, F A i =
      ∑ i : Fin n, ∑ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard t).filter (i ∈ ·),
        F A i := by
  have hL : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
      ∑ i ∈ A, F A i = ∑ i : Fin n, if i ∈ A then F A i else 0 := fun A _ => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]

/-- Exact marginal inclusion probability for the uniform distribution over `t`-subsets of `Fin n`
containing a fixed agent `i` (`main.tex`, proof of Theorem 2, line 514):
for every `j : Fin n`, `Pr[j ∈ X] ≥ (t - 1) / (n - 1)`. -/
theorem uniformSubsetContaining_prob_ge {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htn : t ≤ n)
    (i : Fin n) :
    let S := ((Finset.univ : Finset (Fin n)).powersetCard t).filter (fun A => i ∈ A)
    have hS : S.Nonempty := by
      rw [← Finset.card_pos, card_powersetCard_filter_mem ht1 i]
      exact Nat.choose_pos (by omega)
    let μ := Cslib.Probability.PMF.uniformOfFinset S hS
    ∀ j : Fin n,
      ((t - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≤
        ∑ X : Finset (Fin n) with j ∈ X, (μ X).toReal := by
  intro S hS μ j
  have hS_card : S.card = (n - 1).choose (t - 1) := card_powersetCard_filter_mem ht1 i
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  have hsum_eq : ∑ X : Finset (Fin n) with j ∈ X, (μ X).toReal =
      ((S.filter (fun X => j ∈ X)).card : ℝ) / (S.card : ℝ) := by
    have hterm : ∀ X : Finset (Fin n),
        (μ X).toReal = if X ∈ S then (S.card : ℝ)⁻¹ else 0 := by
      intro X
      rw [Cslib.Probability.PMF.uniformOfFinset_apply]
      split_ifs
      · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
      · simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    congr 1
    congr 1
    congr 1
    ext X
    simp [and_comm]
  rw [hsum_eq]
  by_cases hji : j = i
  · subst hji
    have hfilt : S.filter (fun X => j ∈ X) = S := by
      ext X
      simp only [Finset.mem_filter, and_iff_left_iff_imp, S]
      intro hX; exact hX.2
    rw [hfilt, div_self hS_pos.ne']
    rw [div_le_one (Nat.cast_pos.2 (by omega))]
    exact_mod_cast (by omega : t - 1 ≤ n - 1)
  · rcases eq_or_lt_of_le ht1 with rfl | ht2
    · simp only [Nat.sub_self, Nat.cast_zero, zero_div]
      positivity
    · -- Count `S.filter (j ∈ ·)` via bijection with `(t - 2)`-subsets of `(univ.erase i).erase j`.
      have hcard_ij : (S.filter (fun X => j ∈ X)).card = (n - 2).choose (t - 2) := by
        have hbij : (S.filter (fun X => j ∈ X)).card =
            (((Finset.univ.erase i).erase j).powersetCard (t - 2)).card := by
          refine Finset.card_bij (fun X _ => (X.erase i).erase j) ?_ ?_ ?_
          · intro X hX
            simp only [Finset.mem_filter, S, Finset.mem_powersetCard] at hX
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.erase_subset_erase j (Finset.erase_subset_erase i hX.1.1.1), ?_⟩
            have hj_er : j ∈ X.erase i := Finset.mem_erase.2 ⟨hji, hX.2⟩
            rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hX.1.2, hX.1.1.2]
            omega
          · intro X₁ h1 X₂ h2 heq
            simp only [Finset.mem_filter, S] at h1 h2
            have hj1 : j ∈ X₁.erase i := Finset.mem_erase.2 ⟨hji, h1.2⟩
            have hj2 : j ∈ X₂.erase i := Finset.mem_erase.2 ⟨hji, h2.2⟩
            have h1' := congrArg (insert j) heq
            simp only [Finset.insert_erase hj1, Finset.insert_erase hj2] at h1'
            have h2' := congrArg (insert i) h1'
            simpa [Finset.insert_erase h1.1.2, Finset.insert_erase h2.1.2] using h2'
          · intro B hB
            rw [Finset.mem_powersetCard] at hB
            have hjB : j ∉ B := fun h => (Finset.mem_erase.1 (hB.1 h)).1 rfl
            have hiB : i ∉ B := fun h =>
              (Finset.mem_erase.1 (Finset.mem_erase.1 (hB.1 h)).2).1 rfl
            have hi_ins : i ∉ insert j B := by
              simp [Ne.symm hji, hiB]
            refine ⟨insert i (insert j B), ?_, ?_⟩
            · simp only [Finset.mem_filter, S, Finset.mem_powersetCard]
              refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i _⟩,
                Finset.mem_insert_of_mem (Finset.mem_insert_self j B)⟩
              rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjB, hB.2]
              omega
            · rw [Finset.erase_insert hi_ins, Finset.erase_insert hjB]
        rw [hbij, Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          show n - 1 - 1 = n - 2 by omega]
      rw [hcard_ij, hS_card]
      have hmul : (t - 1) * (n - 1).choose (t - 1) = (n - 1) * (n - 2).choose (t - 2) := by
        have h := Nat.add_one_mul_choose_eq (n - 2) (t - 2)
        have h1 : n - 2 + 1 = n - 1 := by omega
        have h2 : t - 2 + 1 = t - 1 := by omega
        rw [h1, h2] at h
        linarith
      have hcast : ((t - 1 : ℕ) : ℝ) * ((n - 1).choose (t - 1) : ℝ) =
          ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (t - 2) : ℝ) := by
        exact_mod_cast hmul
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have hch_pos : (0 : ℝ) < ((n - 1).choose (t - 1) : ℝ) := by
        rw [← hS_card]; exact hS_pos
      rw [div_le_div_iff₀ hnm1_pos hch_pos]
      linarith

end SubsetAverages

end Papers.arxiv_2507_23500
