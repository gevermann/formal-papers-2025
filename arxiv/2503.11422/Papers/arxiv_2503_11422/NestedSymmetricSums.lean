module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "Just another method for
   generating series of even powers of number Pi", arXiv:2503.11422 (v1),
   https://arxiv.org/abs/2503.11422v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-! # Elementary Symmetric Polynomials and Finite Nested Sums

This module formalizes the finite algebraic identities of Section 1 and Section 2 of Alois
Schiessl, *Just another method for generating series of even powers of number Pi*
(`arXiv:2503.11422v1`):

1. Recursive definition of the $k$-fold nested sum
   $$\sigma_{M,k}(x) = \sum_{\ell_k = k}^{M} \sum_{\ell_{k-1} = k-1}^{\ell_k - 1} \cdots
     \sum_{\ell_1 = 1}^{\ell_2 - 1} x_{\ell_1} x_{\ell_2} \cdots x_{\ell_k}$$
   together with its equality with the $k$-th elementary symmetric polynomial `Multiset.esymm`
   and the `k`-subset sum over `Finset.Icc 1 M`.
2. Finite product expansion $\prod_{k=1}^{M} (1 + x_k t) = 1 + \sum_{k=1}^{M} \sigma_{M,k}(x) t^k$.
3. Algebraic specialization $t = -x^2$, $x_k = (k - 1/2)^{-2} = 2^2 (2k - 1)^{-2}$, factoring
   $2^{2k}$ out of each $k$-fold nested sum, and exact rational evaluations of the partial sums
   for $n = 2$ ($M = 2, 3, 4$) and $n = 3$ ($M = 3, 4, 5$).

## Main declarations

- `Papers.arxiv_2503_11422.nestedSumWith`: accumulator form of the $k$-fold nested sum.
- `Papers.arxiv_2503_11422.nestedSum`: $k$-fold nested sum $\sigma_{M,k}(x)$ over
  `1 ≤ ℓ₁ < ⋯ < ℓₖ ≤ M`.
- `Papers.arxiv_2503_11422.nestedSum_eq_sum_powersetCard`: equivalence with `Finset.powersetCard`.
- `Papers.arxiv_2503_11422.nestedSum_eq_esymm`: equivalence with `Multiset.esymm`.
- `Papers.arxiv_2503_11422.prod_one_add_mul_eq_one_add_sum_nestedSum`: finite product expansion.
- `Papers.arxiv_2503_11422.oddRecipSq`: the odd reciprocal square $(2\ell - 1)^{-2}$.
- `Papers.arxiv_2503_11422.prod_one_sub_sq_div_sub_half_sq_eq_nestedSum`: polynomial expansion
  of $\prod_{k=1}^{M} (1 - x^2 / (k - 1/2)^2)$ in terms of `nestedSum M k oddRecipSq`.

## Source correspondence

- `main.tex` lines 74–120 (Section 1; German lines 842–898).
- `main.tex` lines 121–293 (Section 2 algebraic substitution;
  German lines 899–1092).
- `main.tex` lines 441–475 and 516–563 (Section 3 partial-sum
  examples for $n = 2$ and $n = 3$; German lines 1243–1278 and 1308–1356).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_11422

section NestedSum

variable {R : Type*} [CommSemiring R]

/-- Accumulator-style $k$-fold nested sum over strictly increasing indices
`1 ≤ ℓ₁ < ⋯ < ℓₖ ≤ M`, multiplying the product `x ℓ₁ * ⋯ * x ℓₖ` by `acc`. -/
def nestedSumWith (M : ℕ) : ℕ → (ℕ → R) → R → R
  | 0, _, acc => acc
  | k + 1, x, acc =>
      ∑ l ∈ Finset.Icc (k + 1) M, nestedSumWith (l - 1) k x (x l * acc)

/-- The $k$-fold nested sum
`∑_{ℓₖ = k}^M ∑_{ℓ_{k-1} = k-1}^{ℓₖ - 1} ⋯ ∑_{ℓ₁ = 1}^{ℓ₂ - 1} x ℓ₁ * ⋯ * x ℓₖ`,
representing the $k$-th elementary symmetric polynomial $\sigma_{M,k}(x_1, \dots, x_M)$. -/
def nestedSum (M k : ℕ) (x : ℕ → R) : R :=
  nestedSumWith M k x 1

@[simp]
theorem nestedSumWith_zero (M : ℕ) (x : ℕ → R) (acc : R) :
    nestedSumWith M 0 x acc = acc := by
  simp [nestedSumWith]

theorem nestedSumWith_succ (M k : ℕ) (x : ℕ → R) (acc : R) :
    nestedSumWith M (k + 1) x acc =
      ∑ l ∈ Finset.Icc (k + 1) M, nestedSumWith (l - 1) k x (x l * acc) := by
  simp [nestedSumWith]

theorem nestedSumWith_eq_mul_nestedSum (M k : ℕ) (x : ℕ → R) (acc : R) :
    nestedSumWith M k x acc = nestedSum M k x * acc := by
  induction k generalizing M acc with
  | zero => simp [nestedSum]
  | succ k ih =>
      simp only [nestedSum, nestedSumWith_succ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ih (l - 1) (x l * acc), ih (l - 1) (x l * 1), mul_one, mul_assoc]

@[simp]
theorem nestedSum_zero (M : ℕ) (x : ℕ → R) :
    nestedSum M 0 x = 1 := by
  simp [nestedSum]

theorem nestedSum_succ (M k : ℕ) (x : ℕ → R) :
    nestedSum M (k + 1) x =
      ∑ l ∈ Finset.Icc (k + 1) M, nestedSum (l - 1) k x * x l := by
  simp only [nestedSum, nestedSumWith_succ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [nestedSumWith_eq_mul_nestedSum, nestedSum, mul_one]

/-- When `M < k`, the outer summation range `Icc k M` is empty so `nestedSum M k x = 0`. -/
theorem nestedSum_eq_zero_of_lt {M k : ℕ} (h : M < k) (x : ℕ → R) :
    nestedSum M k x = 0 := by
  cases k with
  | zero => omega
  | succ k =>
      rw [nestedSum_succ, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Explicit 1-fold nested sum formula (`k = 1`). -/
theorem nestedSum_one (M : ℕ) (x : ℕ → R) :
    nestedSum M 1 x = ∑ l₁ ∈ Finset.Icc 1 M, x l₁ := by
  simp [nestedSum_succ]

/-- Explicit 2-fold nested sum formula (`k = 2`). -/
theorem nestedSum_two (M : ℕ) (x : ℕ → R) :
    nestedSum M 2 x =
      ∑ l₂ ∈ Finset.Icc 2 M, ∑ l₁ ∈ Finset.Icc 1 (l₂ - 1), x l₁ * x l₂ := by
  rw [nestedSum_succ]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [nestedSum_one, Finset.sum_mul]

/-- Explicit 3-fold nested sum formula (`k = 3`). -/
theorem nestedSum_three (M : ℕ) (x : ℕ → R) :
    nestedSum M 3 x =
      ∑ l₃ ∈ Finset.Icc 3 M, ∑ l₂ ∈ Finset.Icc 2 (l₃ - 1),
        ∑ l₁ ∈ Finset.Icc 1 (l₂ - 1), x l₁ * x l₂ * x l₃ := by
  rw [nestedSum_succ]
  refine Finset.sum_congr rfl fun l₃ _ => ?_
  rw [nestedSum_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [Finset.sum_mul]

/-- Explicit 4-fold nested sum formula (`k = 4`). -/
theorem nestedSum_four (M : ℕ) (x : ℕ → R) :
    nestedSum M 4 x =
      ∑ l₄ ∈ Finset.Icc 4 M, ∑ l₃ ∈ Finset.Icc 3 (l₄ - 1),
        ∑ l₂ ∈ Finset.Icc 2 (l₃ - 1), ∑ l₁ ∈ Finset.Icc 1 (l₂ - 1),
          x l₁ * x l₂ * x l₃ * x l₄ := by
  rw [nestedSum_succ]
  refine Finset.sum_congr rfl fun l₄ _ => ?_
  rw [nestedSum_three, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₃ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  rw [Finset.sum_mul]

private lemma card_le_max'_of_subset_Icc {M : ℕ} {s : Finset ℕ} (hs_sub : s ⊆ Finset.Icc 1 M)
    (hs_ne : s.Nonempty) : s.card ≤ s.max' hs_ne := by
  have hsub : s ⊆ Finset.Icc 1 (s.max' hs_ne) := by
    intro a ha
    rw [Finset.mem_Icc]
    exact ⟨(Finset.mem_Icc.mp (hs_sub ha)).1, Finset.le_max' s a ha⟩
  calc
    s.card ≤ (Finset.Icc 1 (s.max' hs_ne)).card := Finset.card_le_card hsub
    _ = s.max' hs_ne := by simp

private lemma powersetCard_succ_Icc_eq_biUnion (M k : ℕ) :
    (Finset.Icc 1 M).powersetCard (k + 1) =
      (Finset.Icc (k + 1) M).biUnion fun l =>
        ((Finset.Icc 1 (l - 1)).powersetCard k).image (insert l) := by
  ext s
  simp only [Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨hs_sub, hs_card⟩
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    set l := s.max' hs_ne
    have hl_mem : l ∈ s := Finset.max'_mem s hs_ne
    have hl_bounds : 1 ≤ l ∧ l ≤ M := Finset.mem_Icc.mp (hs_sub hl_mem)
    have hl_ge : k + 1 ≤ l := by
      have hle := card_le_max'_of_subset_Icc hs_sub hs_ne
      omega
    refine ⟨l, ⟨hl_ge, hl_bounds.2⟩, s.erase l, ⟨?_, ?_⟩, Finset.insert_erase hl_mem⟩
    · intro a ha
      rw [Finset.mem_Icc]
      have ha_ne : a ≠ l := (Finset.mem_erase.mp ha).1
      have ha_s : a ∈ s := (Finset.mem_erase.mp ha).2
      have ha_le : a ≤ l := Finset.le_max' s a ha_s
      exact ⟨(Finset.mem_Icc.mp (hs_sub ha_s)).1, by omega⟩
    · rw [Finset.card_erase_of_mem hl_mem, hs_card, Nat.add_sub_cancel]
  · rintro ⟨l, ⟨hl_ge, hl_le⟩, t, ⟨ht_sub, ht_card⟩, rfl⟩
    have hl_not_mem : l ∉ t := by
      intro hl_t
      have := (Finset.mem_Icc.mp (ht_sub hl_t)).2
      omega
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha_t
      · rw [Finset.mem_Icc]; omega
      · have ha_b := Finset.mem_Icc.mp (ht_sub ha_t)
        rw [Finset.mem_Icc]; omega
    · rw [Finset.card_insert_of_notMem hl_not_mem, ht_card]

/-- The $k$-fold nested sum equals the sum over all $k$-element subsets of `{1, ..., M}`. -/
theorem nestedSum_eq_sum_powersetCard (M k : ℕ) (x : ℕ → R) :
    nestedSum M k x = ∑ s ∈ (Finset.Icc 1 M).powersetCard k, ∏ i ∈ s, x i := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
      rw [nestedSum_succ, powersetCard_succ_Icc_eq_biUnion, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun l hl => ?_
        rw [ih (l - 1), Finset.sum_image, Finset.sum_mul]
        · refine Finset.sum_congr rfl fun t ht => ?_
          have hl_not_mem : l ∉ t := by
            intro hl_t
            have h1 := (Finset.mem_Icc.mp hl).1
            have h2 := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp ht).1 hl_t)).2
            omega
          rw [Finset.prod_insert hl_not_mem, mul_comm]
        · intro t₁ ht₁ t₂ ht₂ h_eq
          have hl_not_mem₁ : l ∉ t₁ := by
            intro hl_t
            have h1 := (Finset.mem_Icc.mp hl).1
            have h2 := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp ht₁).1 hl_t)).2
            omega
          have hl_not_mem₂ : l ∉ t₂ := by
            intro hl_t
            have h1 := (Finset.mem_Icc.mp hl).1
            have h2 := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp ht₂).1 hl_t)).2
            omega
          have h_er := congrArg (fun u => u.erase l) h_eq
          simpa [Finset.erase_insert hl_not_mem₁, Finset.erase_insert hl_not_mem₂] using h_er
      · intro l₁ hl₁ l₂ hl₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro s hs₁ hs₂
        rcases Finset.mem_image.mp hs₁ with ⟨t₁, ht₁, rfl⟩
        rcases Finset.mem_image.mp hs₂ with ⟨t₂, ht₂, h_eq⟩
        have h_max₁ : ∀ a ∈ insert l₁ t₁, a ≤ l₁ := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha_t
          · exact le_rfl
          · have h1 := (Finset.mem_Icc.mp hl₁).1
            have h2 := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp ht₁).1 ha_t)).2
            omega
        have h_max₂ : ∀ a ∈ insert l₂ t₂, a ≤ l₂ := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha_t
          · exact le_rfl
          · have h1 := (Finset.mem_Icc.mp hl₂).1
            have h2 := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp ht₂).1 ha_t)).2
            omega
        have hle₁ : l₂ ≤ l₁ := h_max₁ l₂ (h_eq ▸ Finset.mem_insert_self l₂ t₂)
        have hle₂ : l₁ ≤ l₂ := h_max₂ l₁ (h_eq.symm ▸ Finset.mem_insert_self l₁ t₁)
        exact hne (Nat.le_antisymm hle₂ hle₁)

/-- The $k$-fold nested sum equals the $k$-th elementary symmetric polynomial
`Multiset.esymm` evaluated on `[x 1, ..., x M]`. -/
theorem nestedSum_eq_esymm (M k : ℕ) (x : ℕ → R) :
    nestedSum M k x = ((Finset.Icc 1 M).val.map x).esymm k := by
  rw [nestedSum_eq_sum_powersetCard, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  simp only [Finset.powersetCard, Finset.sum_mk, Multiset.map_pmap, Function.comp_apply,
    Finset.prod_mk]
  rw [Multiset.pmap_eq_map]

/-- Finite product expansion into elementary symmetric polynomials / nested sums:
`∏ k ∈ Icc 1 M, (1 + x k * t) = ∑ k ∈ range (M + 1), nestedSum M k x * t ^ k`. -/
theorem prod_one_add_mul_eq_sum_nestedSum (M : ℕ) (x : ℕ → R) (t : R) :
    ∏ k ∈ Finset.Icc 1 M, (1 + x k * t) =
      ∑ k ∈ Finset.range (M + 1), nestedSum M k x * t ^ k := by
  rw [Finset.prod_one_add]
  have hmaps : ∀ s ∈ (Finset.Icc 1 M).powerset, s.card ∈ Finset.range (M + 1) := by
    intro s hs
    rw [Finset.mem_range]
    have hcard : s.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card (Finset.mem_powerset.mp hs)
    rw [Nat.card_Icc] at hcard
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nestedSum_eq_sum_powersetCard, Finset.sum_mul, Finset.powersetCard_eq_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsk : s.card = k := (Finset.mem_filter.mp hs).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hsk]

/-- Separated constant-term product identity matching Section 1 of the paper:
`∏ k ∈ Icc 1 M, (1 + x k * t) = 1 + ∑ k ∈ Icc 1 M, nestedSum M k x * t ^ k`. -/
theorem prod_one_add_mul_eq_one_add_sum_nestedSum (M : ℕ) (x : ℕ → R) (t : R) :
    ∏ k ∈ Finset.Icc 1 M, (1 + x k * t) =
      1 + ∑ k ∈ Finset.Icc 1 M, nestedSum M k x * t ^ k := by
  rw [prod_one_add_mul_eq_sum_nestedSum, Finset.sum_range_succ']
  simp only [nestedSum_zero, pow_zero, one_mul]
  have hico : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [add_comm, ← hico, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

end NestedSum

section CosineSpecialization

/-- The odd reciprocal square `1 / (2 * l - 1) ^ 2` appearing in the cosine product series. -/
noncomputable def oddRecipSq (l : ℕ) : ℝ :=
  1 / (2 * (l : ℝ) - 1) ^ 2

theorem oddRecipSq_def (l : ℕ) :
    oddRecipSq l = 1 / (2 * (l : ℝ) - 1) ^ 2 := by
  simp [oddRecipSq]

/-- Algebraic simplification `1 / (l - 1/2)^2 = 2^2 * (1 / (2*l - 1)^2)`. -/
theorem one_div_sub_half_sq (l : ℕ) :
    1 / ((l : ℝ) - 1 / 2) ^ 2 = (2 : ℝ) ^ 2 * oddRecipSq l := by
  rw [oddRecipSq_def]
  have h : (l : ℝ) - 1 / 2 = (2 * (l : ℝ) - 1) / 2 := by ring
  rw [h, div_pow, one_div_div]
  ring

/-- Complex version of `one_div_sub_half_sq`. -/
theorem complex_one_div_sub_half_sq (l : ℕ) :
    (1 : ℂ) / ((l : ℂ) - 1 / 2) ^ 2 = (2 : ℂ) ^ 2 * (oddRecipSq l : ℂ) := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (one_div_sub_half_sq l)
  simpa using h

/-- Factoring `2^(2*k)` out of the $k$-fold nested sum of `(l - 1/2)^(-2)`. -/
theorem nestedSum_one_div_sub_half_sq (M k : ℕ) :
    nestedSum M k (fun l => 1 / ((l : ℝ) - 1 / 2) ^ 2) =
      (2 : ℝ) ^ (2 * k) * nestedSum M k oddRecipSq := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
      rw [nestedSum_succ, nestedSum_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ih (l - 1), one_div_sub_half_sq]
      ring

/-- Finite real product expansion for cosine:
`∏ k ∈ Icc 1 M, (1 - x^2/(k - 1/2)^2)` equals
`1 + ∑ k ∈ Icc 1 M, (-1)^k * 2^(2*k) * nestedSum M k oddRecipSq * x^(2*k)`. -/
theorem prod_one_sub_sq_div_sub_half_sq_eq_nestedSum (M : ℕ) (x : ℝ) :
    ∏ k ∈ Finset.Icc 1 M, (1 - x ^ 2 / ((k : ℝ) - 1 / 2) ^ 2) =
      1 + ∑ k ∈ Finset.Icc 1 M,
        (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) * nestedSum M k oddRecipSq * x ^ (2 * k) := by
  have hprod :
      ∏ k ∈ Finset.Icc 1 M, (1 - x ^ 2 / ((k : ℝ) - 1 / 2) ^ 2) =
        ∏ k ∈ Finset.Icc 1 M, (1 + (1 / ((k : ℝ) - 1 / 2) ^ 2) * (-x ^ 2)) := by
    refine Finset.prod_congr rfl fun k _ => by ring
  rw [hprod, prod_one_add_mul_eq_one_add_sum_nestedSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nestedSum_one_div_sub_half_sq, neg_pow, pow_mul]
  ring

/-- Finite complex product expansion as a polynomial of degree `2 * M`:
`∏ k ∈ Icc 1 M, (1 - z^2/(k - 1/2)^2)` equals
`∑ k ∈ range (M + 1), (-1)^k * 2^(2*k) * nestedSum M k oddRecipSq * z^(2*k)`. -/
theorem complex_prod_one_sub_sq_div_sub_half_sq_eq_sum (M : ℕ) (z : ℂ) :
    ∏ k ∈ Finset.Icc 1 M, (1 - z ^ 2 / ((k : ℂ) - 1 / 2) ^ 2) =
      ∑ k ∈ Finset.range (M + 1),
        (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) *
          Complex.ofReal (nestedSum M k oddRecipSq) * z ^ (2 * k) := by
  have hscale : ∀ k m : ℕ,
      nestedSum m k (fun l : ℕ => (1 : ℂ) / ((l : ℂ) - 1 / 2) ^ 2) =
        (2 : ℂ) ^ (2 * k) * nestedSum m k (fun l => (oddRecipSq l : ℂ)) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ j ih =>
        intro m
        rw [nestedSum_succ, nestedSum_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ih (l - 1), complex_one_div_sub_half_sq]
        ring
  have hcast : ∀ k m : ℕ,
      Complex.ofReal (nestedSum m k oddRecipSq) = nestedSum m k (fun l => (oddRecipSq l : ℂ)) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ j ih =>
        intro m
        rw [nestedSum_succ, nestedSum_succ, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Complex.ofReal_mul, ih (l - 1)]
  have hprod :
      ∏ k ∈ Finset.Icc 1 M, (1 - z ^ 2 / ((k : ℂ) - 1 / 2) ^ 2) =
        ∏ k ∈ Finset.Icc 1 M, (1 + ((1 : ℂ) / ((k : ℂ) - 1 / 2) ^ 2) * (-z ^ 2)) := by
    refine Finset.prod_congr rfl fun k _ => by ring
  rw [hprod, prod_one_add_mul_eq_sum_nestedSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hscale k M, ← hcast k M, neg_pow, pow_mul]
  ring

/-- Explicit partial sum for `n = 2, M = 2` (Section 3 of the paper). -/
theorem nestedSum_oddRecipSq_two_two :
    nestedSum 2 2 oddRecipSq = 1 / (1 ^ 2 * 3 ^ 2) := by
  rw [nestedSum_two]
  norm_num [oddRecipSq, Finset.sum_Icc_succ_top]

/-- Explicit partial sum for `n = 2, M = 3` (Section 3 of the paper). -/
theorem nestedSum_oddRecipSq_three_two :
    nestedSum 3 2 oddRecipSq =
      1 / (1 ^ 2 * 3 ^ 2) + 1 / (1 ^ 2 * 5 ^ 2) + 1 / (3 ^ 2 * 5 ^ 2) := by
  rw [nestedSum_two]
  norm_num [oddRecipSq, Finset.sum_Icc_succ_top]

/-- Explicit partial sum for `n = 2, M = 4` (Section 3 of the paper). -/
theorem nestedSum_oddRecipSq_four_two :
    nestedSum 4 2 oddRecipSq =
      1 / (1 ^ 2 * 3 ^ 2) + 1 / (1 ^ 2 * 5 ^ 2) + 1 / (1 ^ 2 * 7 ^ 2) +
        1 / (3 ^ 2 * 5 ^ 2) + 1 / (3 ^ 2 * 7 ^ 2) + 1 / (5 ^ 2 * 7 ^ 2) := by
  rw [nestedSum_two]
  norm_num [oddRecipSq, Finset.sum_Icc_succ_top]

/-- Explicit partial sum for `n = 3, M = 3` (Section 3 of the paper). -/
theorem nestedSum_oddRecipSq_three_three :
    nestedSum 3 3 oddRecipSq = 1 / (1 ^ 2 * 3 ^ 2 * 5 ^ 2) := by
  rw [nestedSum_three]
  norm_num [oddRecipSq, Finset.sum_Icc_succ_top]

/-- Explicit partial sum for `n = 3, M = 4` (Section 3 of the paper). -/
theorem nestedSum_oddRecipSq_four_three :
    nestedSum 4 3 oddRecipSq =
      1 / (1 ^ 2 * 3 ^ 2 * 5 ^ 2) + 1 / (1 ^ 2 * 3 ^ 2 * 7 ^ 2) +
        1 / (1 ^ 2 * 5 ^ 2 * 7 ^ 2) + 1 / (3 ^ 2 * 5 ^ 2 * 7 ^ 2) := by
  rw [nestedSum_three]
  norm_num [oddRecipSq, Finset.sum_Icc_succ_top]

/-- Explicit partial sum for `n = 3, M = 5` (Section 3 of the paper). -/
theorem nestedSum_oddRecipSq_five_three :
    nestedSum 5 3 oddRecipSq =
      1 / (1 ^ 2 * 3 ^ 2 * 5 ^ 2) + 1 / (1 ^ 2 * 3 ^ 2 * 7 ^ 2) +
        1 / (1 ^ 2 * 3 ^ 2 * 9 ^ 2) + 1 / (1 ^ 2 * 5 ^ 2 * 7 ^ 2) +
        1 / (1 ^ 2 * 5 ^ 2 * 9 ^ 2) + 1 / (1 ^ 2 * 7 ^ 2 * 9 ^ 2) +
        1 / (3 ^ 2 * 5 ^ 2 * 7 ^ 2) + 1 / (3 ^ 2 * 5 ^ 2 * 9 ^ 2) +
        1 / (3 ^ 2 * 7 ^ 2 * 9 ^ 2) + 1 / (5 ^ 2 * 7 ^ 2 * 9 ^ 2) := by
  rw [nestedSum_three]
  norm_num [oddRecipSq, Finset.sum_Icc_succ_top]

end CosineSpecialization

end Papers.arxiv_2503_11422
