/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases

/-!
# Exchangeable Sampling Kernel for the Single-Founder Feller Diffusion

This module formalizes the finite-sample ancestor sampling kernel
`P(A_n(s) = k | A_∞(s) = l)` for exchangeable binary coalescent trees, its combinatorial
derivation via uniform occupancy vectors (stars and bars), and its probability mass function
normalization under standard Lean axioms:

1. **Sampling kernel**: `samplingAncestorProb`, together with its support characterization
   (`samplingAncestorProb_of_mem`, `samplingAncestorProb_eq_zero_of_not_mem`) and bounds
   (`samplingAncestorProb_nonneg`, `samplingAncestorProb_le_one`).
2. **Combinatorial occupancy model**: `occupancyVectors`, the stars-and-bars count
   `card_occupancyVectors`, the fixed-support count `card_occupancyVectors_support_eq`, and the
   uniform-occupancy identity `samplingAncestorProb_eq_card_div`.
3. **PMF normalization**: finite-sum normalization `sum_samplingAncestorProb`, series
   normalization `hasSum_samplingAncestorProb`, and the bundled `PMF ℕ` `samplingAncestorPMF`.

## Main declarations

* `Papers.«arxiv-2504.19428».samplingAncestorProb`,
  `Papers.«arxiv-2504.19428».samplingAncestorProb_def`,
  `Papers.«arxiv-2504.19428».samplingAncestorProb_of_mem`,
  `Papers.«arxiv-2504.19428».samplingAncestorProb_eq_zero_of_not_mem`,
  `Papers.«arxiv-2504.19428».samplingAncestorProb_nonneg`,
  `Papers.«arxiv-2504.19428».samplingAncestorProb_le_one`.
* `Papers.«arxiv-2504.19428».occupancyVectors`,
  `Papers.«arxiv-2504.19428».occupancyVectors_def`,
  `Papers.«arxiv-2504.19428».mem_occupancyVectors`,
  `Papers.«arxiv-2504.19428».card_occupancyVectors`,
  `Papers.«arxiv-2504.19428».card_occupancyVectors_support_eq`,
  `Papers.«arxiv-2504.19428».samplingAncestorProb_eq_card_div`.
* `Papers.«arxiv-2504.19428».sum_samplingAncestorProb`,
  `Papers.«arxiv-2504.19428».hasSum_samplingAncestorProb`,
  `Papers.«arxiv-2504.19428».samplingAncestorPMF`,
  `Papers.«arxiv-2504.19428».samplingAncestorPMF_apply`.

## Source correspondence

* `paper_SingleFounder_v56_arxiv.tex` (arXiv:2504.19428):
  - `\label{lemma:probAnGivenAinf}`, `\label{probAnGivenAinf}`: `samplingAncestorProb`,
    `occupancyVectors`, `card_occupancyVectors`, `card_occupancyVectors_support_eq`,
    `samplingAncestorProb_eq_card_div`, `sum_samplingAncestorProb`,
    `samplingAncestorProb_le_one`, `hasSum_samplingAncestorProb`, `samplingAncestorPMF`.

-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2504_19428

/-! ### Private combinatorial and Pochhammer helpers -/

private lemma ascPochhammer_real_pos {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval (l : ℝ) :=
  ascPochhammer_pos n (l : ℝ) (by exact_mod_cast hl)

private lemma ascPochhammer_real_ne_zero {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    (ascPochhammer ℝ n).eval (l : ℝ) ≠ 0 :=
  (ascPochhammer_real_pos hl n).ne'

private lemma sum_range_choose_add (m n : ℕ) :
    ∑ r ∈ range (n + 1), (m + r).choose r = (m + n + 1).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h1 : m + (n + 1) + 1 = (m + n + 1) + 1 := by omega
    have h2 : m + n + 1 = m + (n + 1) := by omega
    rw [h1, Nat.choose_succ_succ (m + n + 1) n, h2]

/-! ### Sampling ancestor kernel and uniform occupancy model -/

/-- Conditional probability `P(A_n(s) = k | A_∞(s) = l)` that an i.i.d. sample of size `n` has `k`
ancestors among `l` population ancestors in a general binary exchangeable coalescent tree. Takes
value `0` outside `1 ≤ k ≤ min l n`. -/
def samplingAncestorProb (n l k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ l ∧ k ≤ n then
    (l.choose k : ℝ) * (n ! : ℝ) / ((ascPochhammer ℝ n).eval (l : ℝ)) *
      ((n - 1).choose (k - 1) : ℝ)
  else 0

/-- Defining formula for `samplingAncestorProb`. -/
theorem samplingAncestorProb_def (n l k : ℕ) :
    samplingAncestorProb n l k =
      if 1 ≤ k ∧ k ≤ l ∧ k ≤ n then
        (l.choose k : ℝ) * (n ! : ℝ) / ((ascPochhammer ℝ n).eval (l : ℝ)) *
          ((n - 1).choose (k - 1) : ℝ)
      else 0 :=
  (rfl)

/-- Evaluation of `samplingAncestorProb n l k` on its support `1 ≤ k`, `k ≤ l`, `k ≤ n`. -/
@[simp, grind =]
theorem samplingAncestorProb_of_mem {n l k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l) (hkn : k ≤ n) :
    samplingAncestorProb n l k =
      (l.choose k : ℝ) * (n ! : ℝ) / ((ascPochhammer ℝ n).eval (l : ℝ)) *
        ((n - 1).choose (k - 1) : ℝ) := by
  simp [samplingAncestorProb_def, hk1, hkl, hkn]

/-- `samplingAncestorProb n l k` vanishes outside `1 ≤ k ∧ k ≤ l ∧ k ≤ n`. -/
theorem samplingAncestorProb_eq_zero_of_not_mem {n l k : ℕ} (h : ¬(1 ≤ k ∧ k ≤ l ∧ k ≤ n)) :
    samplingAncestorProb n l k = 0 := by
  simp [samplingAncestorProb_def, h]

/-- Nonnegativity of `samplingAncestorProb n l k` for all `n, l, k : ℕ`. -/
theorem samplingAncestorProb_nonneg (n l k : ℕ) : 0 ≤ samplingAncestorProb n l k := by
  rw [samplingAncestorProb_def]
  split_ifs with h
  · have hpos : 0 < (ascPochhammer ℝ n).eval (l : ℝ) :=
      ascPochhammer_real_pos (le_trans h.1 h.2.1) n
    positivity
  · exact le_rfl

/-- The `Finset` of weak compositions (occupancy vectors) `c : Fin l → ℕ` summing to `n`,
representing how `n` sampled lineages are distributed among `l` ancestral blocks. -/
def occupancyVectors (l n : ℕ) : Finset (Fin l → ℕ) :=
  (Fintype.piFinset fun _ : Fin l ↦ Finset.range (n + 1)).filter (fun c ↦ ∑ i, c i = n)

/-- Defining formula for `occupancyVectors`. -/
theorem occupancyVectors_def (l n : ℕ) :
    occupancyVectors l n =
      (Fintype.piFinset fun _ : Fin l ↦ Finset.range (n + 1)).filter (fun c ↦ ∑ i, c i = n) :=
  (rfl)

/-- Membership characterization for `occupancyVectors l n`: `c` belongs to `occupancyVectors l n`
if and only if `∑ i, c i = n`. -/
@[simp, grind =]
theorem mem_occupancyVectors {l n : ℕ} {c : Fin l → ℕ} :
    c ∈ occupancyVectors l n ↔ ∑ i, c i = n := by
  simp only [occupancyVectors_def, mem_filter, Fintype.mem_piFinset, mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : c i ≤ ∑ j : Fin l, c j :=
    single_le_sum (f := c) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  omega

/-- Stars-and-bars cardinality of `occupancyVectors l n`: for `1 ≤ l`, there are
`Nat.choose (l + n - 1) n` weak compositions of `n` into `l` nonnegative parts. -/
theorem card_occupancyVectors {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    (occupancyVectors l n).card = (l + n - 1).choose n := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  induction m generalizing n with
  | zero =>
    have hcard : (occupancyVectors 1 n).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ ↦ n, Finset.ext fun c ↦ ?_⟩
      simp only [mem_occupancyVectors, mem_singleton, Fin.sum_univ_one]
      constructor
      · intro h; ext i; fin_cases i; exact h
      · rintro rfl; rfl
    simp [hcard]
  | succ m ih =>
    have hbij : (occupancyVectors (m + 2) n).card =
        ((range (n + 1)).sigma fun j ↦ occupancyVectors (m + 1) (n - j)).card := by
      refine Finset.card_bij
        (fun c _ ↦ ⟨c 0, fun i : Fin (m + 1) ↦ c i.succ⟩)
        (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_) (fun p hp ↦ ?_)
      · rw [mem_occupancyVectors, Fin.sum_univ_succ] at hc
        rw [mem_sigma, mem_range, mem_occupancyVectors]
        dsimp only
        exact ⟨by omega, by omega⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        ext i
        refine Fin.cases h.1 (fun j ↦ ?_) i
        exact congrFun h.2 j
      · rcases p with ⟨j, d⟩
        rw [mem_sigma, mem_range, mem_occupancyVectors] at hp
        dsimp only at hp
        refine ⟨Fin.cons j d, ?_, ?_⟩
        · rw [mem_occupancyVectors, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hbij, card_sigma]
    have hsum : ∑ j ∈ range (n + 1), (occupancyVectors (m + 1) (n - j)).card =
        ∑ j ∈ range (n + 1), (m + (n - j)).choose (n - j) := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [ih (n - j) (Nat.succ_le_succ (Nat.zero_le _)),
        show m + 1 + (n - j) - 1 = m + (n - j) by omega]
    rw [hsum]
    have href : ∑ j ∈ range (n + 1), (m + (n - j)).choose (n - j) =
        ∑ r ∈ range (n + 1), (m + r).choose r := by
      simpa only [Nat.add_sub_cancel] using
        sum_range_reflect (fun r ↦ (m + r).choose r) (n + 1)
    rw [href, sum_range_choose_add]
    congr 1
    omega

/-- Fixed-support stars-and-bars count: for `1 ≤ l`, `1 ≤ n`, and `1 ≤ k ≤ min l n`, the number of
occupancy vectors `c ∈ occupancyVectors l n` with exactly `k` strictly positive coordinates is
`l.choose k * (n - 1).choose (k - 1)`. -/
theorem card_occupancyVectors_support_eq {l n k : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkl : k ≤ l) (hkn : k ≤ n) :
    ((occupancyVectors l n).filter
      (fun c ↦ (Finset.univ.filter fun i ↦ 0 < c i).card = k)).card =
      l.choose k * (n - 1).choose (k - 1) := by
  let S := (occupancyVectors l n).filter
    (fun c ↦ (Finset.univ.filter fun i ↦ 0 < c i).card = k)
  let supp : (Fin l → ℕ) → Finset (Fin l) := fun c ↦ Finset.univ.filter fun i ↦ 0 < c i
  have hpart :
      S.card = ∑ A ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
        (S.filter (fun c ↦ supp c = A)).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := supp) fun c hc ↦ ?_
    rw [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, (mem_filter.mp (mem_coe.mp hc)).2⟩
  change S.card = _
  rw [hpart]
  have hfiber : ∀ A ∈ (Finset.univ : Finset (Fin l)).powersetCard k,
      (S.filter (fun c ↦ supp c = A)).card = (occupancyVectors k (n - k)).card := by
    intro A hA
    rw [mem_powersetCard] at hA
    let e : A ≃ Fin k := A.equivFinOfCardEq hA.2
    refine Finset.card_bij
      (fun c _ j ↦ c (e.symm j).1 - 1)
      (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) (fun d hd ↦ ?_)
    · rw [mem_filter] at hc
      rcases hc with ⟨hcS, hsupp⟩
      have hsum : ∑ i : Fin l, c i = n := mem_occupancyVectors.mp (mem_filter.mp hcS).1
      rw [mem_occupancyVectors]
      have hpos : ∀ j : Fin k, 1 ≤ c (e.symm j).1 := fun j ↦ by
        have hmem : (e.symm j).1 ∈ supp c := by rw [hsupp]; exact (e.symm j).2
        exact (mem_filter.mp hmem).2
      have hsum_add : (∑ j : Fin k, (c (e.symm j).1 - 1)) + k = ∑ j : Fin k, c (e.symm j).1 := by
        have : ∑ j : Fin k, ((c (e.symm j).1 - 1) + 1) = ∑ j : Fin k, c (e.symm j).1 :=
          sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hpos j)
        rw [← this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hsum_A : ∑ j : Fin k, c (e.symm j).1 = ∑ i ∈ A, c i := by
        rw [← Finset.sum_coe_sort A c]
        exact Fintype.sum_equiv e.symm (fun j ↦ c (e.symm j).1) (fun x : A ↦ c x.1) (fun _ ↦ rfl)
      have hsum_eq : ∑ i ∈ A, c i = ∑ i : Fin l, c i := by
        refine sum_subset (subset_univ A) fun i _ hi ↦ ?_
        have hnot : i ∉ supp c := by rwa [hsupp]
        simp only [supp, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hnot
        exact hnot
      omega
    · rw [mem_filter] at hc₁ hc₂
      ext i
      by_cases hi : i ∈ A
      · have hmem₁ : i ∈ supp c₁ := by rwa [hc₁.2]
        have hmem₂ : i ∈ supp c₂ := by rwa [hc₂.2]
        have hi₁ : 0 < c₁ i := (mem_filter.mp hmem₁).2
        have hi₂ : 0 < c₂ i := (mem_filter.mp hmem₂).2
        let j : Fin k := e ⟨i, hi⟩
        have hj : (e.symm j).1 = i := congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)
        have hsub : c₁ i - 1 = c₂ i - 1 := by simpa only [hj] using congrFun h j
        omega
      · have hnot₁ : i ∉ supp c₁ := by rwa [hc₁.2]
        have hnot₂ : i ∉ supp c₂ := by rwa [hc₂.2]
        simp only [supp, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hnot₁ hnot₂
        omega
    · rw [mem_occupancyVectors] at hd
      let c : Fin l → ℕ := fun i ↦ if hi : i ∈ A then d (e ⟨i, hi⟩) + 1 else 0
      have hsupp : supp c = A := by
        ext i
        simp only [supp, mem_filter, mem_univ, true_and, c]
        by_cases hi : i ∈ A <;> simp [hi]
      refine ⟨c, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_filter.mpr ⟨mem_occupancyVectors.mpr ?_,
          by change (supp c).card = k; rw [hsupp]; exact hA.2⟩, hsupp⟩
        have hsum_c : ∑ i : Fin l, c i = ∑ i ∈ A, c i := by
          symm
          refine sum_subset (subset_univ A) fun i _ hi ↦ ?_
          simp [c, hi]
        rw [hsum_c, ← Finset.sum_coe_sort A c]
        have hsum_e : ∑ x : A, c x.1 = ∑ j : Fin k, (d j + 1) := by
          refine Fintype.sum_equiv e (fun x : A ↦ c x.1) (fun j ↦ d j + 1) fun x ↦ ?_
          simp [c, x.2]
        rw [hsum_e, sum_add_distrib, hd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one]
        omega
      · ext j
        have hmem : (e.symm j).1 ∈ A := (e.symm j).2
        simp [c, hmem]
  rw [sum_congr rfl hfiber, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul,
    card_occupancyVectors hk1 (n - k)]
  have h1 : k + (n - k) - 1 = n - 1 := by omega
  have hsub_le : k - 1 ≤ n - 1 := by omega
  have h2 : n - 1 - (k - 1) = n - k := by omega
  have hle_l : 1 ≤ l ∧ k ≤ l := ⟨hl, hkl⟩
  have hpos_l : l.choose k = l.choose (l - k) := (Nat.choose_symm hle_l.2).symm
  rw [hpos_l, Nat.choose_symm hle_l.2, h1, ← Nat.choose_symm hsub_le, h2]

/-- Combinatorial uniform-occupancy representation of `samplingAncestorProb`: for `1 ≤ l`,
`1 ≤ n`, and `1 ≤ k ≤ min l n`, `samplingAncestorProb n l k` equals the fraction of occupancy
vectors in `occupancyVectors l n` having support cardinality `k`. -/
theorem samplingAncestorProb_eq_card_div {l n k : ℕ} (hl : 1 ≤ l) (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hkl : k ≤ l) (hkn : k ≤ n) :
    samplingAncestorProb n l k =
      (((occupancyVectors l n).filter
        (fun c ↦ (Finset.univ.filter fun i ↦ 0 < c i).card = k)).card : ℝ) /
        ((occupancyVectors l n).card : ℝ) := by
  rw [samplingAncestorProb_of_mem hk1 hkl hkn,
    card_occupancyVectors_support_eq hl hn hk1 hkl hkn, card_occupancyVectors hl n]
  push_cast
  have hpoch_ne : (ascPochhammer ℝ n).eval (l : ℝ) ≠ 0 := ascPochhammer_real_ne_zero hl n
  have hch_ne : ((l + n - 1).choose n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show n ≤ l + n - 1 by omega)).ne'
  have hbridge : ((l + n - 1).choose n : ℝ) * (n ! : ℝ) = (ascPochhammer ℝ n).eval (l : ℝ) := by
    rw [ascPochhammer_nat_eq_natCast_descFactorial ℝ l n,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  field_simp [hpoch_ne, hch_ne]
  rw [← hbridge]
  ring

/-- Finite-sum PMF normalization: for `1 ≤ l` and `1 ≤ n`, the probabilities
`samplingAncestorProb n l k` sum to `1` over `k ∈ Finset.Icc 1 (min l n)`. -/
theorem sum_samplingAncestorProb {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) :
    ∑ k ∈ Finset.Icc 1 (min l n), samplingAncestorProb n l k = 1 := by
  have hterm : ∀ k ∈ Finset.Icc 1 (min l n),
      samplingAncestorProb n l k =
        (((occupancyVectors l n).filter
          (fun c ↦ (Finset.univ.filter fun i ↦ 0 < c i).card = k)).card : ℝ) /
          ((occupancyVectors l n).card : ℝ) := by
    intro k hk
    rw [mem_Icc] at hk
    exact samplingAncestorProb_eq_card_div hl hn hk.1
      (le_trans hk.2 (min_le_left l n)) (le_trans hk.2 (min_le_right l n))
  rw [sum_congr rfl hterm, ← sum_div]
  have hmaps : ∀ c ∈ occupancyVectors l n,
      (Finset.univ.filter fun i ↦ 0 < c i).card ∈ Finset.Icc 1 (min l n) := by
    intro c hc
    rw [mem_occupancyVectors] at hc
    rw [mem_Icc]
    refine ⟨?_, le_min ?_ ?_⟩
    · by_contra hlt
      push Not at hlt
      have h0 : (Finset.univ.filter fun i ↦ 0 < c i) = ∅ :=
        Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
      have hall : ∀ i : Fin l, c i = 0 := fun i ↦ by
        by_contra hne
        have : i ∈ Finset.univ.filter fun i ↦ 0 < c i :=
          mem_filter.mpr ⟨mem_univ i, Nat.pos_of_ne_zero hne⟩
        rw [h0] at this
        exact notMem_empty i this
      have hsum0 : ∑ i : Fin l, c i = 0 := sum_eq_zero fun i _ ↦ hall i
      omega
    · exact le_trans (card_filter_le _ _) (by simp)
    · calc
        (Finset.univ.filter fun i ↦ 0 < c i).card
            = ∑ _i ∈ Finset.univ.filter (fun i ↦ 0 < c i), 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < c i), c i :=
            sum_le_sum fun i hi ↦ (mem_filter.mp hi).2
        _ ≤ ∑ i : Fin l, c i := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = n := hc
  have hpart : ∑ k ∈ Finset.Icc 1 (min l n),
      ((occupancyVectors l n).filter
        (fun c ↦ (Finset.univ.filter fun i ↦ 0 < c i).card = k)).card =
      (occupancyVectors l n).card :=
    (Finset.card_eq_sum_card_fiberwise hmaps).symm
  have hcard_ne : ((occupancyVectors l n).card : ℝ) ≠ 0 := by
    rw [card_occupancyVectors hl n]
    exact_mod_cast (Nat.choose_pos (show n ≤ l + n - 1 by omega)).ne'
  rw [← Nat.cast_sum, hpart, div_self hcard_ne]

/-- Every probability value `samplingAncestorProb n l k` is at most `1`. -/
theorem samplingAncestorProb_le_one (n l k : ℕ) : samplingAncestorProb n l k ≤ 1 := by
  by_cases h : 1 ≤ k ∧ k ≤ l ∧ k ≤ n
  · have hn : 1 ≤ n := le_trans h.1 h.2.2
    have hl : 1 ≤ l := le_trans h.1 h.2.1
    have hmem : k ∈ Finset.Icc 1 (min l n) := mem_Icc.mpr ⟨h.1, le_min h.2.1 h.2.2⟩
    calc
      samplingAncestorProb n l k
          ≤ ∑ j ∈ Finset.Icc 1 (min l n), samplingAncestorProb n l j :=
          Finset.single_le_sum (fun j _ ↦ samplingAncestorProb_nonneg n l j) hmem
      _ = 1 := sum_samplingAncestorProb hn hl
  · rw [samplingAncestorProb_eq_zero_of_not_mem h]
    exact zero_le_one

/-- `HasSum` PMF normalization: for `1 ≤ n` and `1 ≤ l`, `samplingAncestorProb n l` has sum `1`
over `ℕ`. -/
theorem hasSum_samplingAncestorProb {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) :
    HasSum (samplingAncestorProb n l) 1 := by
  rw [← sum_samplingAncestorProb hn hl]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  apply samplingAncestorProb_eq_zero_of_not_mem
  intro h
  exact hk (mem_Icc.mpr ⟨h.1, le_min h.2.1 h.2.2⟩)

/-- The conditional distribution of the number of ancestors `A_n(s)` given `A_∞(s) = l`, packaged
as a `PMF ℕ` for `1 ≤ n` and `1 ≤ l`. -/
def samplingAncestorPMF (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) : PMF ℕ :=
  PMF.ofFinset (fun k ↦ ENNReal.ofReal (samplingAncestorProb n l k)) (Finset.Icc 1 (min l n))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ samplingAncestorProb_nonneg n l k),
        sum_samplingAncestorProb hn hl, ENNReal.ofReal_one])
    (fun k hk ↦ by
      rw [samplingAncestorProb_eq_zero_of_not_mem, ENNReal.ofReal_zero]
      intro h
      exact hk (mem_Icc.mpr ⟨h.1, le_min h.2.1 h.2.2⟩))

/-- Pointwise evaluation of `samplingAncestorPMF`. -/
@[simp, grind =]
theorem samplingAncestorPMF_apply (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) (k : ℕ) :
    samplingAncestorPMF n l hn hl k = ENNReal.ofReal (samplingAncestorProb n l k) :=
  (rfl)

end Papers.arxiv_2504_19428

end
