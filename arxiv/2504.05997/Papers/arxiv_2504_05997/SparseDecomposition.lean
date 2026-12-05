module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Kurkin, Kevin Shen, Susanne Pielawa,
   Hao Wang, Vedran Dunjko, "Note on the Universality of Parameterized IQP Circuits with Hidden
   Units for Generating Probability Distributions", arXiv:2504.05997,
   https://arxiv.org/abs/2504.05997. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2504_05997.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Sparse Mixture Decompositions of Probability Distributions (Lemmas 4 and 5)

This module formalizes the two discrete probability decomposition lemmas from Section 3.2
(`main.tex:272-329`, `arXiv:2504.05997`):

* **Lemma 4** (`main.tex:275-316`): every `N`-dimensional probability vector `p` can be expressed
  as a uniform mixture of `N` 3-sparse probability vectors
  (`lemma4_uniform_mixture_three_sparse_vec` and `lemma4_uniform_mixture_three_sparse_pmf`).
* **3-sparse splitting** (`main.tex:318`): every 3-sparse probability vector is the midpoint of
  two 2-sparse probability vectors (`exists_two_sparse_midpoint_of_three_sparse`).
* **Lemma 5** (`main.tex:320-329`): every
  `N`-dimensional probability vector `p` can be expressed as a uniform mixture of `2 N` 2-sparse
  probability vectors (`lemma5_uniform_mixture_two_sparse_vec`,
  `lemma5_uniform_mixture_two_sparse_pmf`, and `lemma5_bitstring_uniform_mixture_two_sparse`).
-/

public section

namespace Papers.arxiv_2504_05997

open Finset

private lemma pmf_map_equiv_apply {α β : Type*} (e : α ≃ β) (p : PMF α) (b : β) :
    (p.map e) b = p (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (by rw [← e.symm_apply_apply a, ← h])
    simp [hne]

/-! ### Interval-overlap telescoping helper -/

private lemma max_zero_min_sub_max_eq_clamp_sub {u v x y : ℝ} (huv : u ≤ v) (hxy : x ≤ y) :
    max 0 (min v y - max u x) = min v (max u y) - min v (max u x) := by
  by_cases hyu : y ≤ u
  · have hxu : x ≤ u := hxy.trans hyu
    rw [max_eq_left hxu, max_eq_left hyu, min_eq_right huv, sub_self, max_eq_left]
    linarith [min_le_right v y, le_max_left u x]
  · push Not at hyu
    by_cases hvx : v ≤ x
    · have hvy : v ≤ y := hvx.trans hxy
      have hux : u ≤ x := huv.trans hvx
      have huy : u ≤ y := huv.trans hvy
      rw [max_eq_right hux, max_eq_right huy, min_eq_left hvx, min_eq_left hvy, sub_self,
        max_eq_left]
      linarith [min_le_left v y, le_max_right u x]
    · push Not at hvx
      have h1 : max u x ≤ v := max_le huv hvx.le
      have h2 : u ≤ min v y := le_min huv hyu.le
      have hminx : min v (max u x) = max u x := min_eq_right h1
      have hminy : min v (max u y) = min v y := by
        rw [max_eq_right hyu.le]
      rw [hminx, hminy, max_eq_right]
      exact sub_nonneg.mpr (le_min h1 (max_le hyu.le hxy))

private lemma sum_overlap_range {a : ℕ → ℝ} {lo hi : ℕ} (hle : lo ≤ hi)
    (hmono : ∀ t, lo ≤ t → t < hi → a t ≤ a (t + 1)) {u v : ℝ}
    (huv : u ≤ v) (hlo : a lo ≤ u) (hhi : v ≤ a hi) :
    ∑ t ∈ Finset.Ico lo hi, max 0 (min v (a (t + 1)) - max u (a t)) = v - u := by
  have htel :
      ∑ t ∈ Finset.Ico lo hi, max 0 (min v (a (t + 1)) - max u (a t)) =
        min v (max u (a hi)) - min v (max u (a lo)) := by
    have hcongr :
        ∑ t ∈ Finset.Ico lo hi, max 0 (min v (a (t + 1)) - max u (a t)) =
          ∑ t ∈ Finset.Ico lo hi, (min v (max u (a (t + 1))) - min v (max u (a t))) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_Ico] at ht
      exact max_zero_min_sub_max_eq_clamp_sub huv (hmono t ht.1 ht.2)
    rw [hcongr]
    exact Finset.sum_Ico_sub (fun t ↦ min v (max u (a t))) hle
  rw [htel, max_eq_left hlo, min_eq_right huv, max_eq_right (huv.trans hhi), min_eq_left hhi]

private lemma sum_overlap_fin_range {N : ℕ} {a : ℕ → ℝ} {lo : ℕ} (hloN : lo ≤ N)
    (hmono : ∀ t, lo ≤ t → t < N → a t ≤ a (t + 1)) {u v : ℝ}
    (huv : u ≤ v) (hlo : a lo ≤ u) (hhi : v ≤ a N) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ lo ≤ j.val),
        max 0 (min v (a (j.val + 1)) - max u (a j.val)) = v - u := by
  have hbij :
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ lo ≤ j.val),
          max 0 (min v (a (j.val + 1)) - max u (a j.val)) =
        ∑ t ∈ Finset.Ico lo N, max 0 (min v (a (t + 1)) - max u (a t)) := by
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩
    · intro j₁ _ j₂ _ hEq
      exact Fin.ext hEq
    · intro t ht
      rw [Finset.mem_Ico] at ht
      refine ⟨⟨t, ht.2⟩, ?_, rfl⟩
      simp [ht.1]
  rw [hbij]
  exact sum_overlap_range hloN hmono huv hlo hhi

/-! ### Lemma 4: Uniform mixture of `N` 3-sparse probability vectors -/

private lemma exists_allocation_matrix_of_monotone {N : ℕ} {p : Fin N → ℝ}
    (hp : IsProbVec p) (hmono : Monotone p) :
    ∃ Q : Fin N → Fin N → ℝ,
      (∀ i j, 0 ≤ Q i j) ∧
      (∀ i, ∑ j, Q i j = (N : ℝ)⁻¹) ∧
      (∀ j, ∑ i, Q i j = p j) ∧
      (∀ i, (Finset.univ.filter fun j : Fin N ↦ Q i j ≠ 0).card ≤ 3) := by
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hsum := hp.2
    simp at hsum
  have hNreal_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ p j < (N : ℝ)⁻¹
  let k : ℕ := S.card
  have hS_eq : S = Finset.univ.filter fun j : Fin N ↦ j.val < k := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub : Finset.Iic j ⊆ S := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_le_of_lt (hmono (Finset.mem_Iic.mp hi)) hj
      have hcard : (Finset.Iic j).card ≤ k := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      omega
    · have hkN : k ≤ N := by
        simpa [k] using Finset.card_le_univ S
      have hcard_lt : (Finset.univ.filter fun j : Fin N ↦ j.val < k).card = k := by
        trans (Finset.univ : Finset (Fin k)).card
        · refine Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ hEq; exact Fin.ext (by simpa using congrArg Fin.val hEq)
          · intro t _
            refine ⟨⟨t.val, lt_of_lt_of_le t.isLt hkN⟩, ?_, rfl⟩
            simp [t.isLt]
        · simp
      rw [hcard_lt]
  have hlt_iff : ∀ j : Fin N, p j < (N : ℝ)⁻¹ ↔ j.val < k := by
    intro j
    have hmem : j ∈ S ↔ j ∈ Finset.univ.filter fun j : Fin N ↦ j.val < k := by rw [hS_eq]
    simpa [S] using hmem
  have hge_iff : ∀ j : Fin N, (N : ℝ)⁻¹ ≤ p j ↔ k ≤ j.val := by
    intro j
    rw [← not_lt, ← not_lt]
    exact not_congr (hlt_iff j)
  have hk_le : k ≤ N := by
    simpa [k] using Finset.card_le_univ S
  let c : Fin N → ℝ := fun i ↦ if i.val < k then (N : ℝ)⁻¹ - p i else (N : ℝ)⁻¹
  have hc_nonneg : ∀ i : Fin N, 0 ≤ c i := by
    intro i
    simp only [c]
    split_ifs with hi
    · exact sub_nonneg.mpr ((hlt_iff i).mpr hi).le
    · positivity
  have hc_le : ∀ i : Fin N, c i ≤ (N : ℝ)⁻¹ := by
    intro i
    simp only [c]
    split_ifs
    · linarith [hp.1 i]
    · exact le_rfl
  let C : ℕ → ℝ := fun r ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < r), c i
  let P : ℕ → ℝ := fun s ↦ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ k ≤ ℓ.val ∧ ℓ.val < s), p ℓ
  have hC_zero : C 0 = 0 := by simp [C]
  have hP_k : P k = 0 := by
    simp only [P]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    omega
  have hC_succ : ∀ t (ht : t < N), C (t + 1) = C t + c ⟨t, ht⟩ := by
    intro t ht
    have hsplit : Finset.univ.filter (fun i : Fin N ↦ i.val < t + 1) =
        insert ⟨t, ht⟩ (Finset.univ.filter fun i : Fin N ↦ i.val < t) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨t, ht⟩ : Fin N) ∉ Finset.univ.filter (fun i : Fin N ↦ i.val < t) := by
      simp
    simp only [C, hsplit, Finset.sum_insert hnotmem, add_comm]
  have hP_succ : ∀ t (_ : k ≤ t) (ht : t < N), P (t + 1) = P t + p ⟨t, ht⟩ := by
    intro t hkt ht
    have hsplit : Finset.univ.filter (fun ℓ : Fin N ↦ k ≤ ℓ.val ∧ ℓ.val < t + 1) =
        insert ⟨t, ht⟩ (Finset.univ.filter fun ℓ : Fin N ↦ k ≤ ℓ.val ∧ ℓ.val < t) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem :
        (⟨t, ht⟩ : Fin N) ∉ Finset.univ.filter (fun ℓ : Fin N ↦ k ≤ ℓ.val ∧ ℓ.val < t) := by
      simp
    simp only [P, hsplit, Finset.sum_insert hnotmem, add_comm]
  have hC_mono : ∀ r₁ r₂, r₁ ≤ r₂ → C r₁ ≤ C r₂ := by
    intro r₁ r₂ hr
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ hc_nonneg i)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hP_mono : ∀ s₁ s₂, s₁ ≤ s₂ → P s₁ ≤ P s₂ := by
    intro s₁ s₂ hs
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ℓ _ _ ↦ hp.1 ℓ)
    intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    omega
  have hCN_eq_PN : C N = P N := by
    have hCN : C N = ∑ i : Fin N, c i := by
      simp only [C]
      congr 1
      ext i
      simp
    have hPN : P N = ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ k ≤ ℓ.val), p ℓ := by
      simp only [P]
      congr 1
      ext ℓ
      simp
    have hsum_c : ∑ i : Fin N, c i =
        1 - ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k), p i := by
      calc
        ∑ i : Fin N, c i
          = ∑ i : Fin N, ((N : ℝ)⁻¹ - if i.val < k then p i else 0) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [c]
              split_ifs <;> ring
        _ = (∑ _i : Fin N, (N : ℝ)⁻¹) - ∑ i : Fin N, (if i.val < k then p i else 0) :=
              Finset.sum_sub_distrib _ _
        _ = 1 - ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k), p i := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_inv_cancel₀ hNreal_pos.ne', Finset.sum_filter]
    have hpart :
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k), p i) +
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin N ↦ k ≤ ℓ.val), p ℓ) = 1 := by
      have hnot : (Finset.univ.filter fun ℓ : Fin N ↦ k ≤ ℓ.val) =
          Finset.univ.filter fun ℓ : Fin N ↦ ¬ ℓ.val < k := by
        ext ℓ; simp
      rw [hnot, Finset.sum_filter_add_sum_filter_not, hp.2]
    rw [hCN, hPN, hsum_c]
    linarith
  let Q : Fin N → Fin N → ℝ := fun i j ↦
    if j.val < k then (if i = j then p i else 0)
    else max 0 (min (C (i.val + 1)) (P (j.val + 1)) - max (C i.val) (P j.val))
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [Q]
    split_ifs
    · exact hp.1 i
    · exact le_rfl
    · exact le_max_left _ _
  · intro i
    have hsplit : ∑ j : Fin N, Q i j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), Q i j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ j.val), Q i j) := by
      have hnot : (Finset.univ.filter fun j : Fin N ↦ k ≤ j.val) =
          Finset.univ.filter fun j : Fin N ↦ ¬ j.val < k := by
        ext j; simp
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    have hpart1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), Q i j =
        if i.val < k then p i else 0 := by
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), Q i j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), (if i = j then p i else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [Q, (Finset.mem_filter.mp hj).2]
      rw [hcongr]
      split_ifs with hi
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hni; exact (hni (by simp [hi])).elim
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : i ≠ j := by
          intro hEq; subst hEq; exact hi (Finset.mem_filter.mp hj).2
        simp [hne]
    have hpart2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ j.val), Q i j = c i := by
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ j.val), Q i j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ k ≤ j.val),
            max 0 (min (C (i.val + 1)) (P (j.val + 1)) - max (C i.val) (P j.val)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hnotlt : ¬ j.val < k := not_lt.mpr (Finset.mem_filter.mp hj).2
        simp [Q, hnotlt]
      rw [hcongr]
      have htel := sum_overlap_fin_range (N := N) (a := P) (lo := k) hk_le
        (fun t _ _ ↦ hP_mono t (t + 1) (Nat.le_succ t))
        (hC_mono i.val (i.val + 1) (Nat.le_succ _))
        (by rw [hP_k, ← hC_zero]; exact hC_mono 0 i.val (Nat.zero_le _))
        (by rw [← hCN_eq_PN]; exact hC_mono (i.val + 1) N i.isLt)
      rw [htel, hC_succ i.val i.isLt]
      ring
    rw [hsplit, hpart1, hpart2]
    simp only [c]
    split_ifs <;> ring
  · intro j
    by_cases hjk : j.val < k
    · have hcongr : ∑ i : Fin N, Q i j = ∑ i : Fin N, (if i = j then p i else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ by simp [Q, hjk]
      rw [hcongr, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · simp
    · have hkj : k ≤ j.val := not_lt.mp hjk
      have hcongr : ∑ i : Fin N, Q i j =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 0 ≤ i.val),
            max 0 (min (P (j.val + 1)) (C (i.val + 1)) - max (P j.val) (C i.val)) := by
        have huniv : Finset.univ.filter (fun i : Fin N ↦ 0 ≤ i.val) = Finset.univ := by
          ext i; simp
        rw [huniv]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Q, hjk, ↓reduceIte, min_comm, max_comm]
      rw [hcongr]
      have htel := sum_overlap_fin_range (N := N) (a := C) (lo := 0) (Nat.zero_le N)
        (fun t _ _ ↦ hC_mono t (t + 1) (Nat.le_succ t))
        (hP_mono j.val (j.val + 1) (Nat.le_succ _))
        (by rw [hC_zero, ← hP_k]; exact hP_mono k j.val hkj)
        (by rw [hCN_eq_PN]; exact hP_mono (j.val + 1) N j.isLt)
      rw [htel, hP_succ j.val hkj j.isLt]
      ring
  · intro i
    let A := Finset.univ.filter fun j : Fin N ↦ Q i j ≠ 0
    let A₁ := A.filter fun j : Fin N ↦ j.val < k
    let A₂ := A.filter fun j : Fin N ↦ ¬ j.val < k
    have hcard_split : A.card = A₁.card + A₂.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext j
        simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
        tauto
      · rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [A₁, A₂, Finset.mem_filter] at h1 h2
        exact h2.2 h1.2
    have hA₁ : A₁.card ≤ 1 := by
      have hsub : A₁ ⊆ {i} := by
        intro j hj
        simp only [A₁, A, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton] at hj ⊢
        by_contra hne
        have h0 : Q i j = 0 := by simp [Q, hj.2, Ne.symm hne]
        exact hj.1 h0
      exact (Finset.card_le_card hsub).trans (by simp)
    have hA₂ : A₂.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ A₂.card := by omega
      let emb : Fin A₂.card ↪o Fin N := A₂.orderEmbOfFin rfl
      let ℓ₁ : Fin N := emb ⟨0, by omega⟩
      let ℓ₂ : Fin N := emb ⟨1, by omega⟩
      let ℓ₃ : Fin N := emb ⟨2, by omega⟩
      have h12 : ℓ₁ < ℓ₂ := emb.strictMono (by simp : (⟨0, by omega⟩ : Fin A₂.card) < ⟨1, by omega⟩)
      have h23 : ℓ₂ < ℓ₃ := emb.strictMono (by simp : (⟨1, by omega⟩ : Fin A₂.card) < ⟨2, by omega⟩)
      have h1mem : ℓ₁ ∈ A₂ := Finset.orderEmbOfFin_mem A₂ rfl ⟨0, by omega⟩
      have h2mem : ℓ₂ ∈ A₂ := Finset.orderEmbOfFin_mem A₂ rfl ⟨1, by omega⟩
      have h3mem : ℓ₃ ∈ A₂ := Finset.orderEmbOfFin_mem A₂ rfl ⟨2, by omega⟩
      simp only [A₂, A, Finset.mem_filter, Finset.mem_univ, true_and] at h1mem h2mem h3mem
      have h1pos : 0 < min (C (i.val + 1)) (P (ℓ₁.val + 1)) - max (C i.val) (P ℓ₁.val) := by
        have hne : Q i ℓ₁ ≠ 0 := h1mem.1
        have hnot : (ℓ₁.val < k) = False := eq_false h1mem.2
        simp only [Q, hnot, ↓reduceIte] at hne
        by_contra hle0
        exact hne (max_eq_left (not_lt.mp hle0))
      have h3pos : 0 < min (C (i.val + 1)) (P (ℓ₃.val + 1)) - max (C i.val) (P ℓ₃.val) := by
        have hne : Q i ℓ₃ ≠ 0 := h3mem.1
        have hnot : (ℓ₃.val < k) = False := eq_false h3mem.2
        simp only [Q, hnot, ↓reduceIte] at hne
        by_contra hle0
        exact hne (max_eq_left (not_lt.mp hle0))
      have hCi_lt : C i.val < P ℓ₂.val := by
        have h1 : C i.val < P (ℓ₁.val + 1) := by
          have : max (C i.val) (P ℓ₁.val) < min (C (i.val + 1)) (P (ℓ₁.val + 1)) := by linarith
          exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le this (min_le_right _ _))
        exact lt_of_lt_of_le h1 (hP_mono (ℓ₁.val + 1) ℓ₂.val h12)
      have hP2_lt : P (ℓ₂.val + 1) < C (i.val + 1) := by
        have h3 : P ℓ₃.val < C (i.val + 1) := by
          have : max (C i.val) (P ℓ₃.val) < min (C (i.val + 1)) (P (ℓ₃.val + 1)) := by linarith
          exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le this (min_le_left _ _))
        exact lt_of_le_of_lt (hP_mono (ℓ₂.val + 1) ℓ₃.val h23) h3
      have hkj2 : k ≤ ℓ₂.val := not_lt.mp h2mem.2
      have hp2_ge : (N : ℝ)⁻¹ ≤ p ℓ₂ := (hge_iff ℓ₂).mpr hkj2
      have hP2_step : P (ℓ₂.val + 1) - P ℓ₂.val = p ℓ₂ := by
        rw [hP_succ ℓ₂.val hkj2 ℓ₂.isLt]; ring
      have hCi_step : C (i.val + 1) - C i.val = c i := by
        rw [hC_succ i.val i.isLt]; ring
      linarith [hc_le i]
    change A.card ≤ 3
    omega

/-- **Lemma 4 (probability vector form)** (`main.tex:275-316`): every `N`-dimensional probability
vector `p` can be expressed as a uniform mixture of `N` 3-sparse probability vectors. -/
theorem lemma4_uniform_mixture_three_sparse_vec {N : ℕ} (p : Fin N → ℝ) (hp : IsProbVec p) :
    ∃ q : Fin N → Fin N → ℝ,
      (∀ i, IsProbVec (q i)) ∧
      (∀ i, IsKSparseVec 3 (q i)) ∧
      ∀ j, p j = ∑ i : Fin N, (N : ℝ)⁻¹ * q i j := by
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hsum := hp.2
    simp at hsum
  have hNreal_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let σ : Equiv.Perm (Fin N) := Tuple.sort p
  let pSorted : Fin N → ℝ := p ∘ σ
  have hpSorted : IsProbVec pSorted := by
    refine ⟨fun j ↦ hp.1 (σ j), ?_⟩
    exact (Equiv.sum_comp σ p).trans hp.2
  obtain ⟨Q, hQ_nonneg, hQ_row, hQ_col, hQ_sparse⟩ :=
    exists_allocation_matrix_of_monotone hpSorted (Tuple.monotone_sort p)
  let q : Fin N → Fin N → ℝ := fun i j ↦ (N : ℝ) * Q i (σ.symm j)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i
    refine ⟨fun j ↦ mul_nonneg hNreal_pos.le (hQ_nonneg i (σ.symm j)), ?_⟩
    calc
      ∑ j : Fin N, (N : ℝ) * Q i (σ.symm j)
        = (N : ℝ) * ∑ j : Fin N, Q i (σ.symm j) := (Finset.mul_sum _ _ _).symm
      _ = (N : ℝ) * ∑ j : Fin N, Q i j := by rw [Equiv.sum_comp σ.symm (Q i)]
      _ = (N : ℝ) * (N : ℝ)⁻¹ := by rw [hQ_row i]
      _ = 1 := mul_inv_cancel₀ hNreal_pos.ne'
  · intro i
    rw [isKSparseVec_iff]
    have hcard :
        (Finset.univ.filter fun j : Fin N ↦ q i j ≠ 0).card =
          (Finset.univ.filter fun j : Fin N ↦ Q i j ≠ 0).card := by
      refine Finset.card_bij (fun j _ ↦ σ.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q,
          mul_ne_zero_iff, hNreal_pos.ne', ne_eq, not_false_eq_true, true_and] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ hEq; exact σ.symm.injective hEq
      · intro j hj
        refine ⟨σ j, ?_, σ.symm_apply_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q, σ.symm_apply_apply,
          mul_ne_zero_iff, hNreal_pos.ne', ne_eq, not_false_eq_true, true_and] at hj ⊢
        exact hj
    rw [hcard]
    exact hQ_sparse i
  · intro j
    calc
      p j = pSorted (σ.symm j) := by simp [pSorted]
      _ = ∑ i : Fin N, Q i (σ.symm j) := (hQ_col (σ.symm j)).symm
      _ = ∑ i : Fin N, (N : ℝ)⁻¹ * q i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [q]
            field_simp [hNreal_pos.ne']

/-- **Lemma 4 (`PMF` form)** (`main.tex:275-316`): every probability distribution `p` on a finite
sample space `α` of cardinality `N` is a uniform mixture of `N` 3-sparse distributions. -/
theorem lemma4_uniform_mixture_three_sparse_pmf {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF α) :
    ∃ q : Fin (Fintype.card α) → PMF α,
      (∀ i, IsKSparse 3 (q i)) ∧
      p = (Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card α))).bind q := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let pFin : PMF (Fin (Fintype.card α)) := p.map e
  obtain ⟨qVec, hqProb, hqSparse, hqMix⟩ :=
    lemma4_uniform_mixture_three_sparse_vec (probVecOfPMF pFin) (isProbVec_probVecOfPMF pFin)
  let q : Fin (Fintype.card α) → PMF α := fun i ↦ (pmfOfProbVec (qVec i) (hqProb i)).map e.symm
  have hNpos : 0 < Fintype.card α := Fintype.card_pos
  have hNreal_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hNpos
  refine ⟨q, ?_, ?_⟩
  · intro i
    have hsp : IsKSparse 3 (pmfOfProbVec (qVec i) (hqProb i)) :=
      (isKSparse_pmfOfProbVec_iff 3 (qVec i) (hqProb i)).mpr (hqSparse i)
    rw [isKSparse_iff_card_filter_pos] at hsp ⊢
    have hcard :
        (Finset.univ.filter fun x : α ↦ (0 : ENNReal) < q i x).card =
          (Finset.univ.filter fun j : Fin (Fintype.card α) ↦
            (0 : ENNReal) < pmfOfProbVec (qVec i) (hqProb i) j).card := by
      refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q,
          pmf_map_equiv_apply, Equiv.symm_symm] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ hEq; exact e.injective hEq
      · intro j hj
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q,
          pmf_map_equiv_apply, Equiv.symm_symm, e.apply_symm_apply] at hj ⊢
        exact hj
    rw [hcard]
    exact hsp
  · ext x
    rw [PMF.bind_apply, tsum_fintype]
    have hLHS : p x = ENNReal.ofReal (probVecOfPMF pFin (e x)) := by
      simp only [probVecOfPMF_apply, pFin, pmf_map_equiv_apply, Equiv.symm_apply_apply,
        ENNReal.ofReal_toReal (p.apply_ne_top x)]
    rw [hLHS, hqMix (e x), ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr hNreal_pos.le) ((hqProb i).1 (e x))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [q]
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, pmf_map_equiv_apply,
      Equiv.symm_symm, pmfOfProbVec_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hNreal_pos.le),
      ENNReal.ofReal_inv_of_pos hNreal_pos, ENNReal.ofReal_natCast]

/-! ### 3-sparse splitting and Lemma 5: Uniform mixture of `2N` 2-sparse vectors -/

/-- Any 3-sparse probability vector can be written as the midpoint `(q₁ + q₂) / 2` of two 2-sparse
probability vectors (`main.tex:318`). -/
theorem exists_two_sparse_midpoint_of_three_sparse {N : ℕ} (r : Fin N → ℝ) (hr : IsProbVec r)
    (hsp : IsKSparseVec 3 r) :
    ∃ q₁ q₂ : Fin N → ℝ,
      IsProbVec q₁ ∧ IsProbVec q₂ ∧
      IsKSparseVec 2 q₁ ∧ IsKSparseVec 2 q₂ ∧
      ∀ j, r j = (q₁ j + q₂ j) / 2 := by
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ r j ≠ 0
  by_cases h2 : S.card ≤ 2
  · refine ⟨r, r, hr, hr, (isKSparseVec_iff 2 r).mpr h2, (isKSparseVec_iff 2 r).mpr h2,
      fun j ↦ by ring⟩
  · have h3 : S.card = 3 := by
      have hle : S.card ≤ 3 := (isKSparseVec_iff 3 r).mp hsp
      omega
    obtain ⟨x, y, z, hxy, hxz, hyz, hSxyz⟩ := Finset.card_eq_three.mp h3
    have hsort3 : ∃ a b c : Fin N, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} ∧
        r a ≤ r b ∧ r b ≤ r c := by
      by_cases h1 : r x ≤ r y
      · by_cases h2 : r y ≤ r z
        · exact ⟨x, y, z, hxy, hxz, hyz, hSxyz, h1, h2⟩
        · by_cases h3 : r x ≤ r z
          · refine ⟨x, z, y, hxz, hxy, hyz.symm, ?_, h3, le_of_not_ge h2⟩
            rw [hSxyz]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · refine ⟨z, x, y, hxz.symm, hyz.symm, hxy, ?_, le_of_not_ge h3, h1⟩
            rw [hSxyz]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · by_cases h2 : r x ≤ r z
        · refine ⟨y, x, z, hxy.symm, hyz, hxz, ?_, le_of_not_ge h1, h2⟩
          rw [hSxyz]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · by_cases h3 : r y ≤ r z
          · refine ⟨y, z, x, hyz, hxy.symm, hxz.symm, ?_, h3, le_of_not_ge h2⟩
            rw [hSxyz]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · refine ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, ?_, le_of_not_ge h3, le_of_not_ge h1⟩
            rw [hSxyz]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    obtain ⟨a, b, c, hab, hac, hbc, hSabc, hrab, hrbc⟩ := hsort3
    have hsum3 : r a + r b + r c = 1 := by
      have hsupp : ∑ j : Fin N, r j = ∑ j ∈ S, r j := by
        rw [Finset.sum_subset (Finset.subset_univ S)]
        intro j _ hjS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjS
        exact hjS
      rw [← hr.2, hsupp, hSabc, Finset.sum_insert (by simp [hab, hac]),
        Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
      ring
    have hra_nn : 0 ≤ r a := hr.1 a
    have hrb_nn : 0 ≤ r b := hr.1 b
    have h2ra_le : 2 * r a ≤ 1 := by linarith
    have h2rb_le : 2 * r b ≤ 1 := by linarith
    let q₁ : Fin N → ℝ := fun j ↦ if j = a then 2 * r a else if j = c then 1 - 2 * r a else 0
    let q₂ : Fin N → ℝ := fun j ↦ if j = b then 2 * r b else if j = c then 1 - 2 * r b else 0
    refine ⟨q₁, q₂, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [q₁]
        split_ifs <;> linarith
      · have hsub : ∑ j : Fin N, q₁ j = ∑ j ∈ ({a, c} : Finset (Fin N)), q₁ j := by
          rw [Finset.sum_subset (Finset.subset_univ ({a, c} : Finset (Fin N)))]
          intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [q₁, hj.1, hj.2]
        rw [hsub, Finset.sum_insert (by simp [hac]), Finset.sum_singleton]
        simp [q₁, hac.symm]
    · refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [q₂]
        split_ifs <;> linarith
      · have hsub : ∑ j : Fin N, q₂ j = ∑ j ∈ ({b, c} : Finset (Fin N)), q₂ j := by
          rw [Finset.sum_subset (Finset.subset_univ ({b, c} : Finset (Fin N)))]
          intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [q₂, hj.1, hj.2]
        rw [hsub, Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
        simp [q₂, hbc.symm]
    · rw [isKSparseVec_iff]
      have hsub : (Finset.univ.filter fun j : Fin N ↦ q₁ j ≠ 0) ⊆ {a, c} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q₁] at hj
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2] at hj
      exact (Finset.card_le_card hsub).trans (by simp [hac])
    · rw [isKSparseVec_iff]
      have hsub : (Finset.univ.filter fun j : Fin N ↦ q₂ j ≠ 0) ⊆ {b, c} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q₂] at hj
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2] at hj
      exact (Finset.card_le_card hsub).trans (by simp [hbc])
    · intro j
      by_cases hja : j = a
      · subst hja; simp [q₁, q₂, hab, hac]
      · by_cases hjb : j = b
        · subst hjb; simp [q₁, q₂, hab.symm, hbc]
        · by_cases hjc : j = c
          · subst hjc
            simp only [q₁, q₂, hac.symm, hbc.symm, ↓reduceIte]
            linarith
          · have hj0 : r j = 0 := by
              have hjnot : j ∉ S := by rw [hSabc]; simp [hja, hjb, hjc]
              simpa [S] using hjnot
            simp [q₁, q₂, hja, hjb, hjc, hj0]

/-- **Lemma 5 (probability vector form)** (`main.tex:320-329`): every `N`-dimensional
probability vector `p` can
be expressed as a uniform mixture of `2 N` 2-sparse probability vectors. -/
theorem lemma5_uniform_mixture_two_sparse_vec {N : ℕ} (p : Fin N → ℝ) (hp : IsProbVec p) :
    ∃ q : Fin (2 * N) → Fin N → ℝ,
      (∀ i, IsProbVec (q i)) ∧
      (∀ i, IsKSparseVec 2 (q i)) ∧
      ∀ j, p j = ∑ i : Fin (2 * N), ((2 * N : ℕ) : ℝ)⁻¹ * q i j := by
  classical
  obtain ⟨r, hrProb, hrSparse, hrMix⟩ := lemma4_uniform_mixture_three_sparse_vec p hp
  let split : Fin N → (Fin N → ℝ) × (Fin N → ℝ) := fun i ↦
    let h := exists_two_sparse_midpoint_of_three_sparse (r i) (hrProb i) (hrSparse i)
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hsplit : ∀ i,
      IsProbVec (split i).1 ∧ IsProbVec (split i).2 ∧
      IsKSparseVec 2 (split i).1 ∧ IsKSparseVec 2 (split i).2 ∧
      ∀ j, r i j = ((split i).1 j + (split i).2 j) / 2 := by
    intro i
    exact Classical.choose_spec (Classical.choose_spec
      (exists_two_sparse_midpoint_of_three_sparse (r i) (hrProb i) (hrSparse i)))
  let e : Fin (2 * N) ≃ Fin 2 × Fin N := finProdFinEquiv.symm
  let q : Fin (2 * N) → Fin N → ℝ := fun idx ↦
    if (e idx).1 = 0 then (split (e idx).2).1 else (split (e idx).2).2
  refine ⟨q, ?_, ?_, ?_⟩
  · intro idx
    simp only [q]
    split_ifs
    · exact (hsplit (e idx).2).1
    · exact (hsplit (e idx).2).2.1
  · intro idx
    simp only [q]
    split_ifs
    · exact (hsplit (e idx).2).2.2.1
    · exact (hsplit (e idx).2).2.2.2.1
  · intro j
    rw [hrMix j]
    have hsum :
        ∑ idx : Fin (2 * N), ((2 * N : ℕ) : ℝ)⁻¹ * q idx j =
          ∑ p2 : Fin 2 × Fin N, ((2 * N : ℕ) : ℝ)⁻¹ *
            (if p2.1 = 0 then (split p2.2).1 j else (split p2.2).2 j) := by
      have hq_apply : ∀ idx : Fin (2 * N),
          q idx j = if (e idx).1 = 0 then (split (e idx).2).1 j else (split (e idx).2).2 j := by
        intro idx
        simp only [q]
        split_ifs <;> rfl
      simp_rw [hq_apply]
      exact Equiv.sum_comp e fun p2 ↦ ((2 * N : ℕ) : ℝ)⁻¹ *
        (if p2.1 = 0 then (split p2.2).1 j else (split p2.2).2 j)
    rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hsplit i).2.2.2.2 j]
    push_cast
    ring

/-- **Lemma 5 (`PMF` form)** (`main.tex:320-329`): every probability distribution `p` on a finite
sample space `α` of cardinality `N` is a uniform mixture of `2 N` 2-sparse probability
distributions. -/
theorem lemma5_uniform_mixture_two_sparse_pmf {α : Type*} [Fintype α] [Nonempty α]
    (p : PMF α) :
    ∃ q : Fin (2 * Fintype.card α) → PMF α,
      (∀ i, IsKSparse 2 (q i)) ∧
      p = (Cslib.Probability.PMF.uniformOfFintype (Fin (2 * Fintype.card α))).bind q := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let pFin : PMF (Fin (Fintype.card α)) := p.map e
  obtain ⟨qVec, hqProb, hqSparse, hqMix⟩ :=
    lemma5_uniform_mixture_two_sparse_vec (probVecOfPMF pFin) (isProbVec_probVecOfPMF pFin)
  let q : Fin (2 * Fintype.card α) → PMF α :=
    fun i ↦ (pmfOfProbVec (qVec i) (hqProb i)).map e.symm
  have h2Npos : 0 < 2 * Fintype.card α := by
    have := Fintype.card_pos (α := α)
    omega
  have h2Nreal_pos : (0 : ℝ) < (2 * Fintype.card α : ℕ) := Nat.cast_pos.mpr h2Npos
  refine ⟨q, ?_, ?_⟩
  · intro i
    have hsp : IsKSparse 2 (pmfOfProbVec (qVec i) (hqProb i)) :=
      (isKSparse_pmfOfProbVec_iff 2 (qVec i) (hqProb i)).mpr (hqSparse i)
    rw [isKSparse_iff_card_filter_pos] at hsp ⊢
    have hcard :
        (Finset.univ.filter fun x : α ↦ (0 : ENNReal) < q i x).card =
          (Finset.univ.filter fun j : Fin (Fintype.card α) ↦
            (0 : ENNReal) < pmfOfProbVec (qVec i) (hqProb i) j).card := by
      refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q,
          pmf_map_equiv_apply, Equiv.symm_symm] at hx ⊢
        exact hx
      · intro x₁ _ x₂ _ hEq; exact e.injective hEq
      · intro j hj
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q,
          pmf_map_equiv_apply, Equiv.symm_symm, e.apply_symm_apply] at hj ⊢
        exact hj
    rw [hcard]
    exact hsp
  · ext x
    rw [PMF.bind_apply, tsum_fintype]
    have hLHS : p x = ENNReal.ofReal (probVecOfPMF pFin (e x)) := by
      simp only [probVecOfPMF_apply, pFin, pmf_map_equiv_apply, Equiv.symm_apply_apply,
        ENNReal.ofReal_toReal (p.apply_ne_top x)]
    rw [hLHS, hqMix (e x), ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr h2Nreal_pos.le) ((hqProb i).1 (e x))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [q]
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, pmf_map_equiv_apply,
      Equiv.symm_symm, pmfOfProbVec_apply, ENNReal.ofReal_mul (inv_nonneg.mpr h2Nreal_pos.le),
      ENNReal.ofReal_inv_of_pos h2Nreal_pos, ENNReal.ofReal_natCast]

/-- Bitstring specialization of **Lemma 5** (`main.tex:342`): every probability distribution `p`
over `{0,1}^n` is a uniform mixture of `2^{n + 1}` 2-sparse probability distributions indexed by
`Fin (n + 1) → Bool`. -/
theorem lemma5_bitstring_uniform_mixture_two_sparse (n : ℕ) (p : PMF (Fin n → Bool)) :
    ∃ q : (Fin (n + 1) → Bool) → PMF (Fin n → Bool),
      (∀ k, IsKSparse 2 (q k)) ∧
      p = (Cslib.Probability.PMF.uniformOfFintype (Fin (n + 1) → Bool)).bind q := by
  obtain ⟨qFin, hqSparse, hqMix⟩ := lemma5_uniform_mixture_two_sparse_pmf p
  have hcard : 2 * Fintype.card (Fin n → Bool) = 2 ^ (n + 1) := by
    simp [pow_succ, mul_comm]
  let e : (Fin (n + 1) → Bool) ≃ Fin (2 * Fintype.card (Fin n → Bool)) :=
    (Cslib.BitString.equivFin (n + 1)).trans (finCongr hcard.symm)
  refine ⟨fun k ↦ qFin (e k), fun k ↦ hqSparse (e k), ?_⟩
  rw [hqMix]
  ext b
  simp only [PMF.bind_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
  rw [hpow]
  exact (Equiv.sum_comp e fun i ↦ ((2 ^ (n + 1) : ℕ) : ENNReal)⁻¹ * qFin i b).symm

end Papers.arxiv_2504_05997
