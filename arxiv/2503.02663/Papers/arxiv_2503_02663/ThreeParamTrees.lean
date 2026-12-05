module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Serena and William J Buchanan,
   "Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions",
   arXiv:2503.02663 (2025-03-04), https://arxiv.org/abs/2503.02663.
   Original paper copyright (c) 2025 David Serena and William J Buchanan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_02663.OrderedTrees

/-!
# Three-Parameter Two-Colored Rooted Binary Tree Classes (`K_{n,ℓ,c}`)

This module formalizes the combinatorial and recurrence part of Section 6
of David Serena and William J Buchanan, *Equivalence Classes Induced by Binary Tree Isomorphism --
Generating Functions* (`arXiv:2503.02663v1`, https://arxiv.org/abs/2503.02663) under standard Lean
axioms (see `Papers.arxiv_2503_02663.ThreeParamSeries` for the trivariate generating functions
and functional equations):

1. The three-parameter recurrence `threeParamCount n ℓ c` (`K_{n,ℓ,c}`), counting flip-isomorphism
   equivalence classes of two-colored (`Bool`-labeled) rooted binary trees with `n` internal
   nodes, `ℓ` non-isomorphic sibling pairs (equivalence class cardinality `2 ^ ℓ`), and `c` black
   (`true`) nodes: base cases, parity recurrences over `p, q, r ∈ {0, 1}`, and the unified
   rational recurrence.
2. Combinatorial bridge to `Quotient (flipSetoid Bool)` (`threeParamClasses`,
   `card_threeParamClasses`), color-inversion symmetry `K_{n,ℓ,n-c} = K_{n,ℓ,c}`, and the weighted
   class-size identity `∑_{ℓ=0}^n 2^ℓ K_{n,ℓ,c} = n.choose c * catalan n`.
3. Complete verification of Table 3 (`\label{tbla2}`) for `0 ≤ n ≤ 8`.

## Main declarations

* Three-parameter counts, base cases, and recurrences:
  `Papers.arxiv_2503_02663.threeParamCount`,
  `Papers.arxiv_2503_02663.threeParamCount_zero_zero_zero`,
  `Papers.arxiv_2503_02663.threeParamCount_eq_zero_of_out_of_bounds`,
  `Papers.arxiv_2503_02663.threeParamCount_sub_one`,
  `Papers.arxiv_2503_02663.threeParamCount_zero_siblings`,
  `Papers.arxiv_2503_02663.threeParamCount_zero_siblings_eq_one`,
  `Papers.arxiv_2503_02663.threeParamCount_zero_siblings_eq_zero`,
  `Papers.arxiv_2503_02663.two_mul_threeParamCount_two_mul`,
  `Papers.arxiv_2503_02663.two_mul_threeParamCount_two_mul_add_one_even`,
  `Papers.arxiv_2503_02663.two_mul_threeParamCount_two_mul_add_one_odd`,
  `Papers.arxiv_2503_02663.rat_threeParamCount_rec`.
* Combinatorial bridge, symmetries, and Table 3:
  `Papers.arxiv_2503_02663.threeParamClasses`,
  `Papers.arxiv_2503_02663.card_threeParamClasses`,
  `Papers.arxiv_2503_02663.threeParamCount_symm`,
  `Papers.arxiv_2503_02663.sum_two_pow_mul_threeParamCount`,
  `Papers.arxiv_2503_02663.threeParamCount_table3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.02663v1`),
Section 6 (lines 1123–1253, Table 3; see `Papers.arxiv_2503_02663.ThreeParamSeries` and
`README.md#formalization-notes` for lines 1294 and 1300).
-/

public section

open Finset

namespace Papers.arxiv_2503_02663

/-! ### Three-Parameter Recurrence `K_{n,ℓ,c}` -/

section Recurrence

private lemma sum_range_two_mul_of_symm (f : ℕ → ℕ) (m : ℕ)
    (hf : ∀ i < 2 * m, f (2 * m - 1 - i) = f i) :
    ∑ i ∈ Finset.range (2 * m), f i = 2 * ∑ i ∈ Finset.range m, f i := by
  have hsplit :
      ∑ i ∈ Finset.range (2 * m), f i =
        (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.range m, f (m + i) := by
    simpa [Nat.two_mul] using Finset.sum_range_add f m m
  have hrefl :
      ∑ i ∈ Finset.range m, f (m + i) = ∑ i ∈ Finset.range m, f i := by
    rw [← Finset.sum_range_reflect (fun i ↦ f (m + i)) m]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < m := Finset.mem_range.mp hi
    have hidx : m + (m - 1 - i) = 2 * m - 1 - i := by omega
    rw [hidx, hf i (by omega)]
  rw [hsplit, hrefl, Nat.two_mul]

private lemma even_sum_range_two_mul_of_symm (f : ℕ → ℕ) (m : ℕ)
    (hf : ∀ i < 2 * m, f (2 * m - 1 - i) = f i) :
    Even (∑ i ∈ Finset.range (2 * m), f i) := by
  rw [sum_range_two_mul_of_symm f m hf]
  exact even_two_mul _

private lemma sum_range_two_mul_add_one_of_symm (f : ℕ → ℕ) (m : ℕ)
    (hf : ∀ i < 2 * m + 1, f (2 * m - i) = f i) :
    ∑ i ∈ Finset.range (2 * m + 1), f i = (2 * ∑ i ∈ Finset.range m, f i) + f m := by
  have h1 : 2 * m + 1 = m + (m + 1) := by omega
  rw [h1, Finset.sum_range_add f m (m + 1)]
  have hhead :
      ∑ i ∈ Finset.range (m + 1), f (m + i) = f m + ∑ j ∈ Finset.range m, f (m + 1 + j) := by
    rw [Finset.sum_range_succ' (fun i ↦ f (m + i)) m]
    simp only [Nat.add_zero]
    have hcongr :
        ∑ k ∈ Finset.range m, f (m + (k + 1)) = ∑ j ∈ Finset.range m, f (m + 1 + j) :=
      Finset.sum_congr rfl fun k _ ↦ by ring_nf
    rw [hcongr, add_comm]
  have hrefl :
      ∑ j ∈ Finset.range m, f (m + 1 + j) = ∑ j ∈ Finset.range m, f j := by
    rw [← Finset.sum_range_reflect (fun j ↦ f (m + 1 + j)) m]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < m := Finset.mem_range.mp hj
    have hidx : m + 1 + (m - 1 - j) = 2 * m - j := by omega
    rw [hidx, hf j (by omega)]
  rw [hhead, hrefl]
  ring

private def threeParamConv (f : ℕ → ℕ → ℕ → ℕ) (N L C : ℕ) : ℕ :=
  ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range N, ∑ v ∈ Finset.range L,
    ∑ m ∈ Finset.range (C + 1 - δ),
      f k v m * f (N - 1 - k) (L - 1 - v) (C - δ - m)

private lemma sum_color_reflect (g : ℕ → ℕ → ℕ) (C δ : ℕ) :
    ∑ m ∈ Finset.range (C + 1 - δ), g m (C - δ - m) =
      ∑ m ∈ Finset.range (C + 1 - δ), g (C - δ - m) m := by
  rw [← Finset.sum_range_reflect (fun m ↦ g m (C - δ - m)) (C + 1 - δ)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m < C + 1 - δ := Finset.mem_range.mp hm
  have h1 : C + 1 - δ - 1 - m = C - δ - m := by omega
  have h2 : C - δ - (C - δ - m) = m := by omega
  rw [h1, h2]

private lemma even_threeParamConv_even_nodes (f : ℕ → ℕ → ℕ → ℕ) (n L C : ℕ) :
    Even (threeParamConv f (2 * n) L C) := by
  unfold threeParamConv
  refine Finset.even_sum _ fun δ _ ↦ ?_
  refine even_sum_range_two_mul_of_symm _ n fun k hk ↦ ?_
  rw [show 2 * n - 1 - (2 * n - 1 - k) = k by omega]
  rw [← Finset.sum_range_reflect (fun v ↦ ∑ m ∈ Finset.range (C + 1 - δ),
    f (2 * n - 1 - k) v m * f k (L - 1 - v) (C - δ - m)) L]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv' : v < L := Finset.mem_range.mp hv
  rw [show L - 1 - (L - 1 - v) = v by omega]
  rw [sum_color_reflect (fun a b ↦ f (2 * n - 1 - k) (L - 1 - v) a * f k v b) C δ]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

private lemma even_threeParamConv_even_sib (f : ℕ → ℕ → ℕ → ℕ) (N ℓ C : ℕ) :
    Even (threeParamConv f N (2 * ℓ) C) := by
  unfold threeParamConv
  refine Finset.even_sum _ fun δ _ ↦ ?_
  rw [Finset.sum_comm]
  refine even_sum_range_two_mul_of_symm _ ℓ fun v hv ↦ ?_
  rw [show 2 * ℓ - 1 - (2 * ℓ - 1 - v) = v by omega]
  rw [← Finset.sum_range_reflect (fun k ↦ ∑ m ∈ Finset.range (C + 1 - δ),
    f k (2 * ℓ - 1 - v) m * f (N - 1 - k) v (C - δ - m)) N]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k < N := Finset.mem_range.mp hk
  rw [show N - 1 - (N - 1 - k) = k by omega]
  rw [sum_color_reflect (fun a b ↦ f (N - 1 - k) (2 * ℓ - 1 - v) a * f k v b) C δ]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

private lemma exists_two_mul_add_sq_threeParamConv_odd_odd (f : ℕ → ℕ → ℕ → ℕ)
    (n ℓ c : ℕ) (r : Fin 2) :
    ∃ M : ℕ, threeParamConv f (2 * n + 1) (2 * ℓ + 1) (2 * c + r.val) =
      2 * M + f n ℓ c * f n ℓ c := by
  unfold threeParamConv
  have h2 :
      ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
          ∑ m ∈ Finset.range (2 * c + r.val + 1 - δ),
            f k v m * f (2 * n + 1 - 1 - k) (2 * ℓ + 1 - 1 - v) (2 * c + r.val - δ - m) =
        (∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
          ∑ m ∈ Finset.range (2 * c + r.val + 1 - r.val),
            f k v m * f (2 * n - k) (2 * ℓ - v) (2 * c + r.val - r.val - m)) +
        (∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
          ∑ m ∈ Finset.range (2 * c + r.val + 1 - (1 - r.val)),
            f k v m * f (2 * n - k) (2 * ℓ - v) (2 * c + r.val - (1 - r.val) - m)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    fin_cases r
    · simp only [Nat.sub_zero, Nat.add_sub_cancel]
    · simp only [Nat.sub_self, Nat.add_sub_cancel]
      exact Nat.add_comm _ _
  rw [h2]
  -- Off-parity `δ = 1 - r.val` has even color range `2 * (c + r.val)`, hence is even.
  have hoff_even :
      Even (∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
        ∑ m ∈ Finset.range (2 * c + r.val + 1 - (1 - r.val)),
          f k v m * f (2 * n - k) (2 * ℓ - v) (2 * c + r.val - (1 - r.val) - m)) := by
    have hcr : 2 * c + r.val + 1 - (1 - r.val) = 2 * (c + r.val) := by
      have := r.isLt; omega
    rw [hcr]
    rw [← Finset.sum_product']
    -- Reflect `(k, v)` together with `m` by pulling `m` outermost!
    have hcomm :
        (∑ p ∈ Finset.range (2 * n + 1) ×ˢ Finset.range (2 * ℓ + 1),
          ∑ m ∈ Finset.range (2 * (c + r.val)),
            f p.1 p.2 m * f (2 * n - p.1) (2 * ℓ - p.2) (2 * c + r.val - (1 - r.val) - m)) =
        ∑ m ∈ Finset.range (2 * (c + r.val)),
          ∑ p ∈ Finset.range (2 * n + 1) ×ˢ Finset.range (2 * ℓ + 1),
            f p.1 p.2 m * f (2 * n - p.1) (2 * ℓ - p.2) (2 * c + r.val - (1 - r.val) - m) :=
      Finset.sum_comm
    rw [hcomm]
    refine even_sum_range_two_mul_of_symm _ (c + r.val) fun m hm ↦ ?_
    rw [Finset.sum_product, Finset.sum_product]
    rw [← Finset.sum_range_reflect (fun k ↦ ∑ v ∈ Finset.range (2 * ℓ + 1),
      f k v (2 * (c + r.val) - 1 - m) *
        f (2 * n - k) (2 * ℓ - v) (2 * c + r.val - (1 - r.val) - (2 * (c + r.val) - 1 - m)))
      (2 * n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < 2 * n + 1 := Finset.mem_range.mp hk
    rw [← Finset.sum_range_reflect (fun v ↦
      f (2 * n + 1 - 1 - k) v (2 * (c + r.val) - 1 - m) *
        f (2 * n - (2 * n + 1 - 1 - k)) (2 * ℓ - v)
          (2 * c + r.val - (1 - r.val) - (2 * (c + r.val) - 1 - m))) (2 * ℓ + 1)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv' : v < 2 * ℓ + 1 := Finset.mem_range.mp hv
    have hrlt := r.isLt
    have he1 : 2 * n + 1 - 1 - k = 2 * n - k := by omega
    have he2 : 2 * n - (2 * n - k) = k := by omega
    have he3 : 2 * ℓ + 1 - 1 - v = 2 * ℓ - v := by omega
    have he4 : 2 * ℓ - (2 * ℓ - v) = v := by omega
    have he5 : 2 * (c + r.val) - 1 - m = 2 * c + r.val - (1 - r.val) - m := by omega
    have he6 : 2 * c + r.val - (1 - r.val) - (2 * c + r.val - (1 - r.val) - m) = m := by omega
    rw [he1, he2, he3, he4, he5, he6, mul_comm]
  -- Same-parity `δ = r.val` has odd ranges `2*n+1`, `2*ℓ+1`, `2*c+1`.
  have hon_eq :
      (∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
        ∑ m ∈ Finset.range (2 * c + r.val + 1 - r.val),
          f k v m * f (2 * n - k) (2 * ℓ - v) (2 * c + r.val - r.val - m)) =
      (∑ k ∈ Finset.range (2 * n + 1), ∑ v ∈ Finset.range (2 * ℓ + 1),
        ∑ m ∈ Finset.range (2 * c + 1),
          f k v m * f (2 * n - k) (2 * ℓ - v) (2 * c - m)) := by
    have hcr1 : 2 * c + r.val + 1 - r.val = 2 * c + 1 := by omega
    rw [hcr1]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show 2 * c + r.val - r.val - m = 2 * c - m by omega]
  rw [hon_eq]
  have hk_symm :
      ∑ k ∈ Finset.range (2 * n + 1),
          (∑ v ∈ Finset.range (2 * ℓ + 1), ∑ m ∈ Finset.range (2 * c + 1),
            f k v m * f (2 * n - k) (2 * ℓ - v) (2 * c - m)) =
        (2 * ∑ k ∈ Finset.range n, ∑ v ∈ Finset.range (2 * ℓ + 1),
          ∑ m ∈ Finset.range (2 * c + 1), f k v m * f (2 * n - k) (2 * ℓ - v) (2 * c - m)) +
        ∑ v ∈ Finset.range (2 * ℓ + 1), ∑ m ∈ Finset.range (2 * c + 1),
          f n v m * f n (2 * ℓ - v) (2 * c - m) := by
    rw [sum_range_two_mul_add_one_of_symm _ n]
    · simp [show 2 * n - n = n by omega]
    · intro k hk
      rw [show 2 * n - (2 * n - k) = k by omega]
      rw [← Finset.sum_range_reflect (fun v ↦ ∑ m ∈ Finset.range (2 * c + 1),
        f (2 * n - k) v m * f k (2 * ℓ - v) (2 * c - m)) (2 * ℓ + 1)]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv' : v < 2 * ℓ + 1 := Finset.mem_range.mp hv
      rw [show 2 * ℓ + 1 - 1 - v = 2 * ℓ - v by omega,
        show 2 * ℓ - (2 * ℓ - v) = v by omega]
      rw [← Finset.sum_range_reflect (fun m ↦
        f (2 * n - k) (2 * ℓ - v) m * f k v (2 * c - m)) (2 * c + 1)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' : m < 2 * c + 1 := Finset.mem_range.mp hm
      rw [show 2 * c + 1 - 1 - m = 2 * c - m by omega,
        show 2 * c - (2 * c - m) = m by omega, mul_comm]
  have hv_symm :
      ∑ v ∈ Finset.range (2 * ℓ + 1),
          (∑ m ∈ Finset.range (2 * c + 1), f n v m * f n (2 * ℓ - v) (2 * c - m)) =
        (2 * ∑ v ∈ Finset.range ℓ, ∑ m ∈ Finset.range (2 * c + 1),
          f n v m * f n (2 * ℓ - v) (2 * c - m)) +
        ∑ m ∈ Finset.range (2 * c + 1), f n ℓ m * f n ℓ (2 * c - m) := by
    rw [sum_range_two_mul_add_one_of_symm _ ℓ]
    · simp [show 2 * ℓ - ℓ = ℓ by omega]
    · intro v hv
      rw [show 2 * ℓ - (2 * ℓ - v) = v by omega]
      rw [← Finset.sum_range_reflect (fun m ↦
        f n (2 * ℓ - v) m * f n v (2 * c - m)) (2 * c + 1)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm' : m < 2 * c + 1 := Finset.mem_range.mp hm
      rw [show 2 * c + 1 - 1 - m = 2 * c - m by omega,
        show 2 * c - (2 * c - m) = m by omega, mul_comm]
  have hm_symm :
      ∑ m ∈ Finset.range (2 * c + 1), f n ℓ m * f n ℓ (2 * c - m) =
        (2 * ∑ m ∈ Finset.range c, f n ℓ m * f n ℓ (2 * c - m)) + f n ℓ c * f n ℓ c := by
    rw [sum_range_two_mul_add_one_of_symm _ c]
    · simp [show 2 * c - c = c by omega]
    · intro m hm
      rw [show 2 * c - (2 * c - m) = m by omega, mul_comm]
  rcases hoff_even with ⟨M₀, hM₀⟩
  rw [hk_symm, hv_symm, hm_symm, hM₀]
  refine ⟨(∑ k ∈ Finset.range n, ∑ v ∈ Finset.range (2 * ℓ + 1),
      ∑ m ∈ Finset.range (2 * c + 1), f k v m * f (2 * n - k) (2 * ℓ - v) (2 * c - m)) +
    (∑ v ∈ Finset.range ℓ, ∑ m ∈ Finset.range (2 * c + 1),
      f n v m * f n (2 * ℓ - v) (2 * c - m)) +
    (∑ m ∈ Finset.range c, f n ℓ m * f n ℓ (2 * c - m)) + M₀, ?_⟩
  ring

/-- Three-parameter count `K_{n,ℓ,c}` of flip-isomorphism equivalence classes of two-colored
(`Bool`-labeled) rooted binary trees with `n` internal nodes, `ℓ` non-isomorphic sibling pairs
(equivalence class cardinality `2 ^ ℓ`), and `c` black (`true`) nodes (Section
`\label{TCRBTIPNSCNISN}`). -/
def threeParamCount : ℕ → ℕ → ℕ → ℕ
  | 0, ℓ, c => if ℓ = 0 ∧ c = 0 then 1 else 0
  | n + 1, ℓ, c =>
    let S := ∑ δ ∈ Finset.range 2, ∑ k ∈ (Finset.range (n + 1)).attach,
      ∑ v ∈ Finset.range ℓ, ∑ m ∈ Finset.range (c + 1 - δ),
        threeParamCount k.1 v m * threeParamCount (n - k.1) (ℓ - 1 - v) (c - δ - m)
    if Even (n + 1) then
      S / 2
    else if Even ℓ then
      threeParamCount (n / 2) (ℓ / 2) (c / 2) + S / 2
    else
      (S - threeParamCount (n / 2) (ℓ / 2) (c / 2)) / 2
termination_by n _ _ => n
decreasing_by
  · exact Finset.mem_range.mp k.2
  · have := Finset.mem_range.mp k.2; omega
  · omega
  · omega

@[simp, grind =]
theorem threeParamCount_zero (ℓ c : ℕ) :
    threeParamCount 0 ℓ c = if ℓ = 0 ∧ c = 0 then 1 else 0 := by
  rw [threeParamCount]

/-- Base case `K_{0,0,0} = 1` (Section `\label{TCRBTIPNSCNISN}`). -/
@[grind =]
theorem threeParamCount_zero_zero_zero : threeParamCount 0 0 0 = 1 := by
  simp

private lemma threeParamCount_succ_eq (n ℓ c : ℕ) :
    threeParamCount (n + 1) ℓ c =
      let S := threeParamConv threeParamCount (n + 1) ℓ c
      if Even (n + 1) then
        S / 2
      else if Even ℓ then
        threeParamCount (n / 2) (ℓ / 2) (c / 2) + S / 2
      else
        (S - threeParamCount (n / 2) (ℓ / 2) (c / 2)) / 2 := by
  conv_lhs => rw [threeParamCount]
  unfold threeParamConv
  have hatt :
      (∑ δ ∈ Finset.range 2, ∑ k ∈ (Finset.range (n + 1)).attach,
        ∑ v ∈ Finset.range ℓ, ∑ m ∈ Finset.range (c + 1 - δ),
          threeParamCount k.1 v m * threeParamCount (n - k.1) (ℓ - 1 - v) (c - δ - m)) =
      ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (n + 1),
        ∑ v ∈ Finset.range ℓ, ∑ m ∈ Finset.range (c + 1 - δ),
          threeParamCount k v m * threeParamCount (n + 1 - 1 - k) (ℓ - 1 - v) (c - δ - m) := by
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    simpa using Finset.sum_attach (Finset.range (n + 1)) fun k ↦
      ∑ v ∈ Finset.range ℓ, ∑ m ∈ Finset.range (c + 1 - δ),
        threeParamCount k v m * threeParamCount (n - k) (ℓ - 1 - v) (c - δ - m)
  dsimp only
  rw [hatt]

/-- Exact integer recurrence for even node count (`p = 0`): for `1 ≤ n` and `q, r ∈ {0, 1}`,
`2 * K_{2n, 2ℓ+q, 2c+r}` equals the fourfold convolution sum. -/
theorem two_mul_threeParamCount_two_mul {n : ℕ} (ℓ c : ℕ) (q r : Fin 2) (hn : 1 ≤ n) :
    2 * threeParamCount (2 * n) (2 * ℓ + q.val) (2 * c + r.val) =
      ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (2 * n),
        ∑ v ∈ Finset.range (2 * ℓ + q.val), ∑ m ∈ Finset.range (2 * c + r.val + 1 - δ),
          threeParamCount k v m *
            threeParamCount (2 * n - 1 - k) (2 * ℓ + q.val - 1 - v)
              (2 * c + r.val - δ - m) := by
  have h2n : 2 * n = (2 * n - 1) + 1 := by omega
  rw [h2n, threeParamCount_succ_eq]
  rw [← h2n]
  have hev : Even (2 * n) := even_two_mul n
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
  have hconv_ev :=
    even_threeParamConv_even_nodes threeParamCount n (2 * ℓ + q.val) (2 * c + r.val)
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hconv_ev)

/-- Exact integer recurrence for odd node count and even sibling count (`p = 1, q = 0`): for all
`n, ℓ, c` and `r ∈ {0, 1}`, `2 * K_{2n+1, 2ℓ, 2c+r}` equals `2 * K_{n,ℓ,c}` plus the fourfold
convolution sum. -/
theorem two_mul_threeParamCount_two_mul_add_one_even (n ℓ c : ℕ) (r : Fin 2) :
    2 * threeParamCount (2 * n + 1) (2 * ℓ) (2 * c + r.val) =
      2 * threeParamCount n ℓ c +
        ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (2 * n + 1),
          ∑ v ∈ Finset.range (2 * ℓ), ∑ m ∈ Finset.range (2 * c + r.val + 1 - δ),
            threeParamCount k v m *
              threeParamCount (2 * n - k) (2 * ℓ - 1 - v) (2 * c + r.val - δ - m) := by
  rw [threeParamCount_succ_eq]
  have hodd : ¬ Even (2 * n + 1) := by rintro ⟨k, hk⟩; omega
  have hev_l : Even (2 * ℓ) := even_two_mul ℓ
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
    ite_eq_left_iff.mpr fun h ↦ absurd hev_l h]
  have hrlt := r.isLt
  have hdn : (2 * n) / 2 = n := by omega
  have hdl : (2 * ℓ) / 2 = ℓ := by omega
  have hdc : (2 * c + r.val) / 2 = c := by omega
  rw [hdn, hdl, hdc, Nat.mul_add]
  have hconv_ev := even_threeParamConv_even_sib threeParamCount (2 * n + 1) ℓ (2 * c + r.val)
  rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp hconv_ev)]
  rfl

/-- Exact integer recurrence for odd node count and odd sibling count (`p = 1, q = 1`): for all
`n, ℓ, c` and `r ∈ {0, 1}`, `2 * K_{2n+1, 2ℓ+1, 2c+r} + K_{n,ℓ,c}` equals the fourfold
convolution sum. -/
theorem two_mul_threeParamCount_two_mul_add_one_odd (n ℓ c : ℕ) (r : Fin 2) :
    2 * threeParamCount (2 * n + 1) (2 * ℓ + 1) (2 * c + r.val) + threeParamCount n ℓ c =
      ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (2 * n + 1),
        ∑ v ∈ Finset.range (2 * ℓ + 1), ∑ m ∈ Finset.range (2 * c + r.val + 1 - δ),
          threeParamCount k v m *
            threeParamCount (2 * n - k) (2 * ℓ - v) (2 * c + r.val - δ - m) := by
  rw [threeParamCount_succ_eq]
  have hodd : ¬ Even (2 * n + 1) := by rintro ⟨k, hk⟩; omega
  have hodd_l : ¬ Even (2 * ℓ + 1) := by rintro ⟨k, hk⟩; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd,
    ite_eq_right_iff.mpr fun h ↦ absurd h hodd_l]
  have hrlt := r.isLt
  have hdn : (2 * n) / 2 = n := by omega
  have hdl : (2 * ℓ + 1) / 2 = ℓ := by omega
  have hdc : (2 * c + r.val) / 2 = c := by omega
  rw [hdn, hdl, hdc]
  obtain ⟨M, hM⟩ := exists_two_mul_add_sq_threeParamConv_odd_odd threeParamCount n ℓ c r
  have hsq_ge : threeParamCount n ℓ c ≤ threeParamCount n ℓ c * threeParamCount n ℓ c :=
    Nat.le_self_pow (by omega : 2 ≠ 0) _ |>.trans_eq (sq _)
  have hsq_ev : Even (threeParamCount n ℓ c * threeParamCount n ℓ c - threeParamCount n ℓ c) := by
    cases hK : threeParamCount n ℓ c with
    | zero => simp
    | succ m =>
      rw [Nat.mul_succ, Nat.add_sub_cancel, mul_comm]
      exact Nat.even_mul_succ_self m
  rcases hsq_ev with ⟨D, hD⟩
  have hsub_ev :
      2 ∣ threeParamConv threeParamCount (2 * n + 1) (2 * ℓ + 1) (2 * c + r.val) -
          threeParamCount n ℓ c := by
    refine ⟨M + D, ?_⟩
    omega
  have hle :
      threeParamCount n ℓ c ≤
        threeParamConv threeParamCount (2 * n + 1) (2 * ℓ + 1) (2 * c + r.val) := by
    omega
  rw [Nat.mul_div_cancel' hsub_ev]
  exact Nat.sub_add_cancel hle

/-- Unified rational recurrence for `K_{2n+p, 2ℓ+q, 2c+r}` over `p, q, r ∈ {0, 1}` when
`0 < 2 * n + p` (Section `\label{TCRBTIPNSCNISN}`). -/
theorem rat_threeParamCount_rec {n ℓ c : ℕ} (p q r : Fin 2) (hpos : 0 < 2 * n + p.val) :
    (threeParamCount (2 * n + p.val) (2 * ℓ + q.val) (2 * c + r.val) : ℚ) =
      (p.val : ℚ) * (-(1 / 2 : ℚ)) ^ q.val * (threeParamCount n ℓ c : ℚ) +
        (1 / 2 : ℚ) * ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (2 * n + p.val),
          ∑ v ∈ Finset.range (2 * ℓ + q.val),
          ∑ m ∈ Finset.range (2 * c + r.val + 1 - δ),
            (threeParamCount k v m : ℚ) *
              (threeParamCount (2 * n + p.val - 1 - k)
                (2 * ℓ + q.val - 1 - v) (2 * c + r.val - δ - m) : ℚ) := by
  fin_cases p <;> fin_cases q
  · dsimp only [Fin.zero_eta, Fin.val_zero, Nat.add_zero] at hpos ⊢
    have hn : 1 ≤ n := by omega
    have h := congrArg (Nat.cast (R := ℚ))
      (two_mul_threeParamCount_two_mul ℓ c 0 r hn)
    dsimp only [Fin.val_zero, Nat.add_zero] at h
    push_cast at h ⊢
    linarith
  · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, Nat.add_zero] at hpos ⊢
    have hn : 1 ≤ n := by omega
    have h := congrArg (Nat.cast (R := ℚ))
      (two_mul_threeParamCount_two_mul ℓ c 1 r hn)
    dsimp only [Fin.val_one] at h
    push_cast at h ⊢
    linarith
  · dsimp only [Fin.mk_one, Fin.zero_eta, Fin.val_one, Fin.val_zero, Nat.add_zero]
    have h := congrArg (Nat.cast (R := ℚ))
      (two_mul_threeParamCount_two_mul_add_one_even n ℓ c r)
    push_cast at h ⊢
    linarith
  · dsimp only [Fin.mk_one, Fin.val_one]
    have h := congrArg (Nat.cast (R := ℚ))
      (two_mul_threeParamCount_two_mul_add_one_odd n ℓ c r)
    push_cast at h ⊢
    linarith

end Recurrence

/-! ### Combinatorial Bridge (`threeParamClasses`), Base Cases, and Symmetries -/

section CombinatorialBridge

/-- The finite set of flip-isomorphism equivalence classes of two-colored (`Bool`-labeled) binary
trees with `n` internal nodes, `ℓ` non-isomorphic sibling pairs, and `c` `true` (black) nodes. -/
def threeParamClasses (n ℓ c : ℕ) : Finset (Quotient (flipSetoid Bool)) :=
  ((treesOfNumNodesAndBlack n c).filter fun t ↦ numNonIsoSiblings t = ℓ).image
    (Quotient.mk (flipSetoid Bool))

/-- Definitional unfolding of `threeParamClasses`. -/
theorem threeParamClasses_def (n ℓ c : ℕ) :
    threeParamClasses n ℓ c =
      ((treesOfNumNodesAndBlack n c).filter fun t ↦ numNonIsoSiblings t = ℓ).image
        (Quotient.mk (flipSetoid Bool)) := by
  rfl

/-- Membership in `threeParamClasses n ℓ c` characterizes classes with `n` nodes, `ℓ`
non-isomorphic sibling pairs, and `c` `true` nodes. -/
@[simp, grind =]
theorem mem_threeParamClasses_iff {q : Quotient (flipSetoid Bool)} {n ℓ c : ℕ} :
    q ∈ threeParamClasses n ℓ c ↔
      qNumNodes q = n ∧ qNumNonIsoSiblings q = ℓ ∧ qCountLabel true q = c := by
  simp only [threeParamClasses_def, Finset.mem_image, Finset.mem_filter,
    mem_treesOfNumNodesAndBlack_iff]
  constructor
  · rintro ⟨t, ⟨⟨hn, hc⟩, hℓ⟩, rfl⟩
    exact ⟨hn, hℓ, hc⟩
  · rintro ⟨hn, hℓ, hc⟩
    induction q using Quotient.ind with
    | _ t => exact ⟨t, ⟨⟨hn, hc⟩, hℓ⟩, rfl⟩

/-- The number of flip-isomorphism classes of two-colored binary trees with `n` internal nodes,
`ℓ` non-isomorphic sibling pairs, and `c` black nodes equals `threeParamCount n ℓ c`
(`K_{n,ℓ,c}`). -/
theorem card_threeParamClasses (n ℓ c : ℕ) :
    #(threeParamClasses n ℓ c) = threeParamCount n ℓ c := by
  classical
  induction n using Nat.strong_induction_on generalizing ℓ c with
  | _ n ih =>
    cases n with
    | zero =>
      by_cases h0 : ℓ = 0 ∧ c = 0
      · rcases h0 with ⟨rfl, rfl⟩
        have hs : threeParamClasses 0 0 0 = {(⟦.nil⟧ : Quotient (flipSetoid Bool))} := by
          ext q
          simp only [mem_threeParamClasses_iff, Finset.mem_singleton, qNumNodes_eq_zero_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ by subst h; simp⟩
        simp [hs]
      · have hs : threeParamClasses 0 ℓ c = ∅ := by
          ext q
          simp only [mem_threeParamClasses_iff, Finset.notMem_empty, iff_false, not_and,
            qNumNodes_eq_zero_iff]
          rintro rfl hℓ hc
          simp only [qNumNonIsoSiblings_nil, qCountLabel_nil] at hℓ hc
          exact h0 ⟨hℓ.symm, hc.symm⟩
        simp [hs, h0]
    | succ m =>
      -- Partition `threeParamClasses (m + 1) ℓ c` into diagonal (`q₁ = q₂`) and off-diagonal
      -- (`q₁ ≠ q₂`) root decompositions.
      let OnDiag := (threeParamClasses (m + 1) ℓ c).filter
        fun q ↦ ∃ b q₀, q = nodeClass b s(q₀, q₀)
      let OffDiag := (threeParamClasses (m + 1) ℓ c).filter
        fun q ↦ ¬ ∃ b q₀, q = nodeClass b s(q₀, q₀)
      have hpart : #(threeParamClasses (m + 1) ℓ c) = #OnDiag + #OffDiag :=
        (Finset.card_filter_add_card_filter_not _).symm
      -- Build the ordered-pair disjoint union `Pairs` of cardinality `threeParamConv`.
      let Idx : Finset (ℕ × ℕ × ℕ × ℕ) :=
        (Finset.range 2).biUnion fun δ ↦
          (Finset.range (m + 1)).biUnion fun k ↦
            (Finset.range ℓ).biUnion fun v ↦
              (Finset.range (c + 1 - δ)).image fun u ↦ (δ, k, v, u)
      have hmem_Idx {x : ℕ × ℕ × ℕ × ℕ} :
          x ∈ Idx ↔ x.1 < 2 ∧ x.2.1 < m + 1 ∧ x.2.2.1 < ℓ ∧ x.2.2.2 < c + 1 - x.1 := by
        rcases x with ⟨δ, k, v, u⟩
        simp only [Idx, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨δ', hδ, k', hk, v', hv, u', hu, rfl, rfl, rfl, rfl⟩
          exact ⟨hδ, hk, hv, hu⟩
        · rintro ⟨hδ, hk, hv, hu⟩
          exact ⟨δ, hδ, k, hk, v, hv, u, hu, rfl, rfl, rfl, rfl⟩
      let Pairs : Finset (ℕ × Quotient (flipSetoid Bool) × Quotient (flipSetoid Bool)) :=
        Idx.biUnion fun x ↦
          ((threeParamClasses x.2.1 x.2.2.1 x.2.2.2) ×ˢ
            (threeParamClasses (m - x.2.1) (ℓ - 1 - x.2.2.1) (c - x.1 - x.2.2.2))).image
            fun pq ↦ (x.1, pq)
      have hmem_Pairs {w : ℕ × Quotient (flipSetoid Bool) × Quotient (flipSetoid Bool)} :
          w ∈ Pairs ↔
            w.1 < 2 ∧ 1 ≤ ℓ ∧ w.1 ≤ c ∧
              qNumNodes w.2.1 + qNumNodes w.2.2 = m ∧
              qNumNonIsoSiblings w.2.1 + qNumNonIsoSiblings w.2.2 = ℓ - 1 ∧
              qCountLabel true w.2.1 + qCountLabel true w.2.2 = c - w.1 := by
        rcases w with ⟨δ, q₁, q₂⟩
        simp only [Pairs, Finset.mem_biUnion, hmem_Idx, Finset.mem_image, Finset.mem_product,
          mem_threeParamClasses_iff, Prod.exists]
        constructor
        · rintro ⟨δ', k, v, u, ⟨hδ, hk, hv, hu⟩, q₁', q₂',
            ⟨⟨hk₁, hv₁, hu₁⟩, ⟨hk₂, hv₂, hu₂⟩⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
          omega
        · rintro ⟨hδ, hℓ, hcδ, hn_eq, hv_eq, hu_eq⟩
          refine ⟨δ, qNumNodes q₁, qNumNonIsoSiblings q₁, qCountLabel true q₁,
            ⟨hδ, by omega, by omega, by omega⟩, q₁, q₂,
            ⟨⟨rfl, rfl, rfl⟩, ⟨by omega, by omega, by omega⟩⟩, rfl⟩
      have hcard_Pairs :
          #Pairs = threeParamConv threeParamCount (m + 1) ℓ c := by
        rw [Finset.card_biUnion]
        · have hIdx_sum :
              ∀ g : ℕ × ℕ × ℕ × ℕ → ℕ,
                ∑ x ∈ Idx, g x =
                  ∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (m + 1),
                    ∑ v ∈ Finset.range ℓ, ∑ u ∈ Finset.range (c + 1 - δ), g (δ, k, v, u) := by
            intro g
            simp only [Idx]
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun δ _ ↦ ?_
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.sum_biUnion]
                · refine Finset.sum_congr rfl fun v _ ↦ ?_
                  exact Finset.sum_image fun _ _ _ _ h ↦ by simpa using h
                · intro v₁ _ v₂ _ hne
                  dsimp only [Function.onFun]
                  rw [Finset.disjoint_left]
                  intro x hx₁ hx₂
                  simp only [Finset.mem_image] at hx₁ hx₂
                  rcases hx₁ with ⟨u₁, _, rfl⟩
                  rcases hx₂ with ⟨u₂, _, heq⟩
                  simp only [Prod.mk.injEq] at heq
                  exact hne heq.2.2.1.symm
              · intro k₁ _ k₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro x hx₁ hx₂
                simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
                rcases hx₁ with ⟨v₁, _, u₁, _, rfl⟩
                rcases hx₂ with ⟨v₂, _, u₂, _, heq⟩
                simp only [Prod.mk.injEq] at heq
                exact hne heq.2.1.symm
            · intro δ₁ _ δ₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              simp only [Finset.mem_biUnion, Finset.mem_image] at hx₁ hx₂
              rcases hx₁ with ⟨k₁, _, v₁, _, u₁, _, rfl⟩
              rcases hx₂ with ⟨k₂, _, v₂, _, u₂, _, heq⟩
              simp only [Prod.mk.injEq] at heq
              exact hne heq.1.symm
          rw [hIdx_sum]
          unfold threeParamConv
          refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun k hk ↦
            Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          have hk' : k < m + 1 := Finset.mem_range.mp hk
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
            Finset.card_product, ih k (by omega), ih (m - k) (by omega)]
          simp
        · intro x₁ _ x₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          simp only [Finset.mem_image, Finset.mem_product, mem_threeParamClasses_iff] at hw₁ hw₂
          rcases hw₁ with ⟨⟨q₁, q₂⟩, ⟨⟨hn₁, hv₁, hu₁⟩, _⟩, rfl⟩
          rcases hw₂ with ⟨⟨q₁', q₂'⟩, ⟨⟨hn₁', hv₁', hu₁'⟩, _⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨hδ, heq'⟩
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
          rcases x₁ with ⟨δ₁, k₁, v₁, u₁⟩
          rcases x₂ with ⟨δ₂, k₂, v₂, u₂⟩
          dsimp only at hδ hn₁ hv₁ hu₁ hn₁' hv₁' hu₁'
          exact hne (by subst hδ hn₁ hv₁ hu₁ hn₁' hv₁' hu₁'; rfl)
      -- Split `Pairs` into `PairsDiag` (`q₁ = q₂`) and `PairsOff` (`q₁ ≠ q₂`).
      let PairsDiag := Pairs.filter fun w ↦ w.2.1 = w.2.2
      let PairsOff := Pairs.filter fun w ↦ ¬ w.2.1 = w.2.2
      have hPairs_part : #Pairs = #PairsDiag + #PairsOff :=
        (Finset.card_filter_add_card_filter_not _).symm
      -- Fiberwise double counting on `PairsOff → OffDiag` gives `#PairsOff = 2 * #OffDiag`.
      have hPairsOff_card : #PairsOff = 2 * #OffDiag := by
        let proj : ℕ × Quotient (flipSetoid Bool) × Quotient (flipSetoid Bool) →
            Quotient (flipSetoid Bool) :=
          fun w ↦ nodeClass (decide (w.1 = 1)) s(w.2.1, w.2.2)
        have hmaps : ∀ w ∈ PairsOff, proj w ∈ OffDiag := by
          intro w hw
          rcases w with ⟨δ, q₁, q₂⟩
          have hw' := Finset.mem_filter.mp hw
          rw [hmem_Pairs] at hw'
          rcases hw' with ⟨⟨hδ, hℓ, hcδ, hn_eq, hv_eq, hu_eq⟩, hne12⟩
          dsimp only [proj] at hδ hcδ hn_eq hv_eq hu_eq hne12 ⊢
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [mem_threeParamClasses_iff]
            rcases (by omega : δ = 0 ∨ δ = 1) with rfl | rfl <;>
              simp [hne12] <;> omega
          · rintro ⟨b, q₀, heq⟩
            have hs := (nodeClass_injective heq).2
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne12 rfl
        have hfib_sum := Finset.card_eq_sum_card_fiberwise (f := proj) hmaps
        rw [hfib_sum]
        have htwo :
            ∑ q ∈ OffDiag, #(PairsOff.filter fun w ↦ proj w = q) = ∑ _ ∈ OffDiag, 2 := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          obtain ⟨hq_mem, hq_nondiag⟩ := Finset.mem_filter.mp hq
          rw [mem_threeParamClasses_iff] at hq_mem
          rcases hq_mem with ⟨hq_n, hq_l, hq_c⟩
          have hne_nil : q ≠ (⟦.nil⟧ : Quotient (flipSetoid Bool)) := by
            intro h; rw [h, qNumNodes_nil] at hq_n; omega
          obtain ⟨b, s, rfl⟩ := exists_nodeClass_of_ne_nil hne_nil
          induction s using Sym2.ind with
          | _ q₁ q₂ =>
            have h12 : q₁ ≠ q₂ := fun h ↦ hq_nondiag ⟨b, q₁, by rw [h]⟩
            rw [qNumNodes_nodeClass] at hq_n
            rw [qNumNonIsoSiblings_nodeClass, ite_eq_right_iff.mpr fun h ↦ absurd h h12] at hq_l
            rw [qCountLabel_nodeClass] at hq_c
            let δ₀ : ℕ := if b = true then 1 else 0
            have hfib_eq :
                (PairsOff.filter fun w ↦ proj w = nodeClass b s(q₁, q₂)) =
                  {(δ₀, q₁, q₂), (δ₀, q₂, q₁)} := by
              ext ⟨δ, p₁, p₂⟩
              simp only [Finset.mem_filter, PairsOff, hmem_Pairs, proj, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨⟨hδ, _, _, _, _, _⟩, _⟩, heq⟩
                obtain ⟨hb_eq, hs_eq⟩ := nodeClass_injective heq
                have hδ_eq : δ = δ₀ := by cases b <;> simp [δ₀] at hb_eq ⊢ <;> omega
                rw [Sym2.eq_iff] at hs_eq
                rcases hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨hδ_eq, rfl, rfl⟩
                · exact Or.inr ⟨hδ_eq, rfl, rfl⟩
              · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
                · refine ⟨⟨⟨by cases b <;> simp [δ₀], by omega, by omega, by omega,
                    by omega, by omega⟩, h12⟩, ?_⟩
                  cases b <;> simp [δ₀]
                · refine ⟨⟨⟨by cases b <;> simp [δ₀], by omega, by omega, by omega,
                    by omega, by omega⟩, h12.symm⟩, ?_⟩
                  cases b <;> simp [δ₀, Sym2.eq_swap]
            have hpair_ne : (δ₀, q₁, q₂) ≠ (δ₀, q₂, q₁) := by
              intro h
              simp only [Prod.mk.injEq] at h
              exact h12 h.2.1
            rw [hfib_eq, Finset.card_pair hpair_ne]
        rw [htwo, Finset.sum_const, smul_eq_mul, mul_comm]
      -- Compute `#OnDiag` and `#PairsDiag` according to parities of `m + 1` and `ℓ`.
      have hOnDiag :
          #OnDiag =
            if ¬ Even (m + 1) ∧ Even ℓ then
              threeParamCount (m / 2) (ℓ / 2) (c / 2)
            else 0 := by
        split_ifs with hcond
        · rcases hcond with ⟨hodd_n, hev_l⟩
          have hm_ev : Even m := by
            rcases Nat.even_or_odd m with h | ⟨k, hk⟩
            · exact h
            · exfalso; exact hodd_n ⟨k + 1, by omega⟩
          rcases hm_ev with ⟨n₀, hn₀⟩
          rcases hev_l with ⟨ℓ₀, hℓ₀⟩
          let b₀ : Bool := decide (c % 2 = 1)
          have himg :
              OnDiag = (threeParamClasses (m / 2) (ℓ / 2) (c / 2)).image
                fun q₀ ↦ nodeClass b₀ s(q₀, q₀) := by
            ext q
            simp only [OnDiag, Finset.mem_filter, mem_threeParamClasses_iff, Finset.mem_image]
            constructor
            · rintro ⟨⟨hq_n, hq_l, hq_c⟩, b, q₀, rfl⟩
              simp only [qNumNodes_nodeClass, qNumNonIsoSiblings_nodeClass, ↓reduceIte,
                qCountLabel_nodeClass] at hq_n hq_l hq_c
              have hb_eq : b = b₀ := by
                cases b <;> simp [b₀] at hq_c ⊢ <;> omega
              subst hb_eq
              refine ⟨q₀, ⟨by omega, by omega, ?_⟩, rfl⟩
              by_cases hmod : c % 2 = 1 <;> simp [b₀, hmod] at hq_c <;> omega
            · rintro ⟨q₀, ⟨hn_q, hl_q, hc_q⟩, rfl⟩
              refine ⟨⟨?_, ?_, ?_⟩, b₀, q₀, rfl⟩
              · simp [hn_q]; omega
              · simp [hl_q]; omega
              · simp only [qCountLabel_nodeClass, hc_q]
                by_cases hmod : c % 2 = 1 <;> simp [b₀, hmod] <;> omega
          rw [himg, Finset.card_image_of_injective]
          · exact ih (m / 2) (by omega) _ _
          · intro q₁ q₂ heq
            have hs := (nodeClass_injective heq).2
            rw [Sym2.eq_iff] at hs
            rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        · have hemp : OnDiag = ∅ := by
            ext q
            simp only [OnDiag, Finset.mem_filter, mem_threeParamClasses_iff, Finset.notMem_empty,
              iff_false, not_and, not_exists]
            rintro ⟨hq_n, hq_l, _⟩ b q₀ rfl
            simp only [qNumNodes_nodeClass, qNumNonIsoSiblings_nodeClass, ↓reduceIte] at hq_n hq_l
            exact hcond ⟨by rintro ⟨k, hk⟩; omega, ⟨qNumNonIsoSiblings q₀, by omega⟩⟩
          simp [hemp]
      have hPairsDiag :
          #PairsDiag =
            if ¬ Even (m + 1) ∧ ¬ Even ℓ then
              threeParamCount (m / 2) (ℓ / 2) (c / 2)
            else 0 := by
        split_ifs with hcond
        · rcases hcond with ⟨hodd_n, hodd_l⟩
          have hm_ev : Even m := by
            rcases Nat.even_or_odd m with h | ⟨k, hk⟩
            · exact h
            · exfalso; exact hodd_n ⟨k + 1, by omega⟩
          have hl_odd : Odd ℓ := Nat.not_even_iff_odd.mp hodd_l
          rcases hm_ev with ⟨n₀, hn₀⟩
          rcases hl_odd with ⟨ℓ₀, hℓ₀⟩
          let r₀ : ℕ := c % 2
          have himg :
              PairsDiag = (threeParamClasses (m / 2) (ℓ / 2) (c / 2)).image
                fun q₀ ↦ (r₀, q₀, q₀) := by
            ext ⟨δ, q₁, q₂⟩
            simp only [PairsDiag, Finset.mem_filter, hmem_Pairs, mem_threeParamClasses_iff,
              Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hδ, _, hcδ, hn_eq, hv_eq, hu_eq⟩, h12⟩
              have h12' : q₁ = q₂ := h12
              subst h12'
              have hδ_eq : δ = r₀ := by dsimp [r₀]; omega
              exact ⟨q₁, ⟨by omega, by omega, by omega⟩, hδ_eq.symm, rfl, rfl⟩
            · rintro ⟨q₀, ⟨hn_q, hl_q, hc_q⟩, rfl, rfl, rfl⟩
              exact ⟨⟨by dsimp [r₀]; omega, by omega, by dsimp [r₀]; omega, by omega,
                by omega, by dsimp [r₀]; omega⟩, rfl⟩
          rw [himg, Finset.card_image_of_injective]
          · exact ih (m / 2) (by omega) _ _
          · intro q₁ q₂ heq
            simpa using heq
        · have hemp : PairsDiag = ∅ := by
            ext ⟨δ, q₁, q₂⟩
            simp only [PairsDiag, Finset.mem_filter, hmem_Pairs, Finset.notMem_empty, iff_false,
              not_and]
            rintro ⟨_, hℓ_ge, _, hn_eq, hv_eq, _⟩ h12
            have h12' : q₁ = q₂ := h12
            subst h12'
            exact hcond ⟨by rintro ⟨k, hk⟩; omega, by rintro ⟨k, hk⟩; omega⟩
          simp [hemp]
      -- Combine with parity recurrences to conclude!
      have hrec_eq :
          2 * threeParamCount (m + 1) ℓ c +
              (if ¬ Even (m + 1) ∧ ¬ Even ℓ then
                threeParamCount (m / 2) (ℓ / 2) (c / 2)
              else 0) =
            threeParamConv threeParamCount (m + 1) ℓ c +
              2 * (if ¬ Even (m + 1) ∧ Even ℓ then
                threeParamCount (m / 2) (ℓ / 2) (c / 2)
              else 0) := by
        let qf : Fin 2 := ⟨ℓ % 2, Nat.mod_lt _ (by omega)⟩
        let rf : Fin 2 := ⟨c % 2, Nat.mod_lt _ (by omega)⟩
        have hℓ_split : ℓ = 2 * (ℓ / 2) + qf.val := by dsimp [qf]; omega
        have hc_split : c = 2 * (c / 2) + rf.val := by dsimp [rf]; omega
        by_cases hev_m1 : Even (m + 1)
        · rcases hev_m1 with ⟨k, hk⟩
          have hk1 : 1 ≤ k := by omega
          have hm1 : m + 1 = 2 * k := by omega
          have hev' : Even (m + 1) := ⟨k, hk⟩
          simp only [hev', not_true_eq_false, false_and, ↓reduceIte, add_zero, mul_zero]
          rw [hm1, hℓ_split, hc_split]
          exact two_mul_threeParamCount_two_mul (ℓ / 2) (c / 2) qf rf hk1
        · have hm_ev : Even m := by
            rcases Nat.even_or_odd m with h | ⟨k, hk⟩
            · exact h
            · exfalso; exact hev_m1 ⟨k + 1, by omega⟩
          have hm1 : m + 1 = 2 * (m / 2) + 1 := by rcases hm_ev with ⟨k, hk⟩; omega
          by_cases hev_l : Even ℓ
          · simp only [hev_m1, not_false_eq_true, hev_l, not_true_eq_false, and_false, and_self,
              ↓reduceIte, add_zero]
            have hℓ_ev : ℓ = 2 * (ℓ / 2) := by rcases hev_l with ⟨k, hk⟩; omega
            have h := two_mul_threeParamCount_two_mul_add_one_even (m / 2) (ℓ / 2) (c / 2) rf
            rw [← hm1, ← hℓ_ev, ← hc_split] at h
            unfold threeParamConv
            rw [h, show m + 1 - 1 = 2 * (m / 2) by omega]
            omega
          · simp only [hev_m1, not_false_eq_true, hev_l, and_self, and_false, ↓reduceIte,
              mul_zero, add_zero]
            have hℓ_odd : ℓ = 2 * (ℓ / 2) + 1 := by
              rcases Nat.not_even_iff_odd.mp hev_l with ⟨k, hk⟩; omega
            have h := two_mul_threeParamCount_two_mul_add_one_odd (m / 2) (ℓ / 2) (c / 2) rf
            rw [← hm1, ← hℓ_odd, ← hc_split] at h
            unfold threeParamConv
            rw [show m + 1 - 1 = 2 * (m / 2) by omega,
              show ℓ - 1 = 2 * (ℓ / 2) by omega]
            exact h
      omega

/-- Base case `K_{n,ℓ,c} = 0` when `0 < n` and `n ≤ ℓ` (Section `\label{TCRBTIPNSCNISN}`). -/
theorem threeParamCount_eq_zero_of_le {n ℓ : ℕ} (c : ℕ) (hn : 0 < n) (hℓ : n ≤ ℓ) :
    threeParamCount n ℓ c = 0 := by
  rw [← card_threeParamClasses, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_threeParamClasses_iff] at hq
  have hlt := qNumNonIsoSiblings_lt_qNumNodes (q := q) (by omega)
  omega

/-- Base case `K_{n,ℓ,c} = 0` when `n < c` (Section `\label{TCRBTIPNSCNISN}`). -/
theorem threeParamCount_eq_zero_of_lt_color {n c : ℕ} (ℓ : ℕ) (hc : n < c) :
    threeParamCount n ℓ c = 0 := by
  rw [← card_threeParamClasses, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_threeParamClasses_iff] at hq
  have hle := qCountLabel_le_qNumNodes true q
  omega

/-- Combined out-of-bounds vanishing `K_{n,ℓ,c} = 0` when `(0 < n ∧ n ≤ ℓ) ∨ n < c` (Section
`\label{TCRBTIPNSCNISN}`). -/
theorem threeParamCount_eq_zero_of_out_of_bounds {n ℓ c : ℕ}
    (h : (0 < n ∧ n ≤ ℓ) ∨ n < c) :
    threeParamCount n ℓ c = 0 := by
  rcases h with ⟨hn, hℓ⟩ | hc
  · exact threeParamCount_eq_zero_of_le c hn hℓ
  · exact threeParamCount_eq_zero_of_lt_color ℓ hc

/-- Base case `K_{n, n-1, c} = n.choose c` for `1 ≤ n` (Section `\label{TCRBTIPNSCNISN}`). -/
theorem threeParamCount_sub_one {n : ℕ} (c : ℕ) (hn : 1 ≤ n) :
    threeParamCount n (n - 1) c = n.choose c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m generalizing c with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self]
    cases c with
    | zero =>
      have h := two_mul_threeParamCount_two_mul_add_one_even 0 0 0 0
      simp at h ⊢
      omega
    | succ c =>
      cases c with
      | zero =>
        have h := two_mul_threeParamCount_two_mul_add_one_even 0 0 0 1
        simp at h ⊢
        omega
      | succ c =>
        rw [threeParamCount_eq_zero_of_lt_color 0 (by omega),
          Nat.choose_eq_zero_of_lt (by omega)]
  | succ m ihm =>
    have ihm' (c' : ℕ) : threeParamCount (m + 1) m c' = (m + 1).choose c' := by
      simpa [Nat.add_comm 1 m] using ihm c'
    have hN : 1 + (m + 1) = m + 2 := by omega
    rw [hN, show m + 2 - 1 = m + 1 by omega]
    have h2K :
        2 * threeParamCount (m + 2) (m + 1) c =
          threeParamConv threeParamCount (m + 2) (m + 1) c := by
      let rf : Fin 2 := ⟨c % 2, Nat.mod_lt _ (by omega)⟩
      have hc_split : c = 2 * (c / 2) + rf.val := by dsimp [rf]; omega
      rcases Nat.even_or_odd (m + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk1 : 1 ≤ k := by omega
        let qf : Fin 2 := ⟨(m + 1) % 2, Nat.mod_lt _ (by omega)⟩
        have hl_split : m + 1 = 2 * ((m + 1) / 2) + qf.val := by dsimp [qf]; omega
        conv_lhs => rw [show m + 2 = 2 * k by omega, hl_split, hc_split]
        rw [two_mul_threeParamCount_two_mul ((m + 1) / 2) (c / 2) qf rf hk1]
        unfold threeParamConv
        rw [← hl_split, ← hc_split, show 2 * k = m + 2 by omega]
      · have hk1 : 1 ≤ k := by omega
        have hm2 : m + 2 = 2 * k + 1 := by omega
        have hm1 : m + 1 = 2 * k := by omega
        conv_lhs => rw [hm2, hm1, hc_split]
        rw [two_mul_threeParamCount_two_mul_add_one_even k k (c / 2) rf]
        rw [threeParamCount_eq_zero_of_le (c / 2) (by omega) (le_refl k)]
        unfold threeParamConv
        rw [← hc_split, ← hm2, ← hm1]
        simp
    have hslice (δ : ℕ) (hδc : δ ≤ c) :
        (∑ k ∈ Finset.range (m + 2), ∑ v ∈ Finset.range (m + 1),
          ∑ u ∈ Finset.range (c + 1 - δ),
            threeParamCount k v u *
              threeParamCount (m + 2 - 1 - k) (m + 1 - 1 - v) (c - δ - u)) =
          2 * (m + 1).choose (c - δ) := by
      rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ' _ m]
      have hmid :
          ∑ i ∈ Finset.range m, ∑ v ∈ Finset.range (m + 1),
            ∑ u ∈ Finset.range (c + 1 - δ),
              threeParamCount (i + 1) v u *
                threeParamCount (m + 2 - 1 - (i + 1)) (m + 1 - 1 - v) (c - δ - u) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun v _ ↦
          Finset.sum_eq_zero fun u _ ↦ ?_
        have hi' : i < m := Finset.mem_range.mp hi
        by_cases hvi : i + 1 ≤ v
        · rw [threeParamCount_eq_zero_of_le u (by omega) hvi, zero_mul]
        · rw [threeParamCount_eq_zero_of_le (c - δ - u) (by omega) (by omega), mul_zero]
      have hk0 :
          ∑ v ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (c + 1 - δ),
            threeParamCount 0 v u *
              threeParamCount (m + 2 - 1 - 0) (m + 1 - 1 - v) (c - δ - u) =
            (m + 1).choose (c - δ) := by
        rw [Finset.sum_range_succ' _ m]
        have hv_pos :
            ∑ x ∈ Finset.range m, ∑ u ∈ Finset.range (c + 1 - δ),
              threeParamCount 0 (x + 1) u *
                threeParamCount (m + 2 - 1 - 0) (m + 1 - 1 - (x + 1)) (c - δ - u) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun u _ ↦ by simp
        rw [hv_pos, zero_add]
        have hcd_pos : c + 1 - δ = (c - δ) + 1 := by omega
        rw [hcd_pos, Finset.sum_range_succ' _ (c - δ)]
        have hu_pos :
            ∑ x ∈ Finset.range (c - δ),
              threeParamCount 0 0 (x + 1) *
                threeParamCount (m + 2 - 1 - 0) (m + 1 - 1 - 0) (c - δ - (x + 1)) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp
        rw [hu_pos, zero_add, threeParamCount_zero_zero_zero, one_mul,
          show m + 2 - 1 - 0 = m + 1 by omega, show m + 1 - 1 - 0 = m by omega,
          Nat.sub_zero, ihm' (c - δ)]
      have hkm1 :
          ∑ v ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (c + 1 - δ),
            threeParamCount (m + 1) v u *
              threeParamCount (m + 2 - 1 - (m + 1)) (m + 1 - 1 - v) (c - δ - u) =
            (m + 1).choose (c - δ) := by
        rw [Finset.sum_range_succ _ m]
        have hv_lt :
            ∑ v ∈ Finset.range m, ∑ u ∈ Finset.range (c + 1 - δ),
              threeParamCount (m + 1) v u *
                threeParamCount (m + 2 - 1 - (m + 1)) (m + 1 - 1 - v) (c - δ - u) = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun u _ ↦ ?_
          have hv' : v < m := Finset.mem_range.mp hv
          rw [show m + 2 - 1 - (m + 1) = 0 by omega]
          simp [show m - v ≠ 0 by omega]
        rw [hv_lt, zero_add]
        have hcd_pos : c + 1 - δ = (c - δ) + 1 := by omega
        rw [hcd_pos, Finset.sum_range_succ _ (c - δ)]
        have hu_lt :
            ∑ u ∈ Finset.range (c - δ),
              threeParamCount (m + 1) m u *
                threeParamCount (m + 2 - 1 - (m + 1)) (m + 1 - 1 - m) (c - δ - u) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have hu' : u < c - δ := Finset.mem_range.mp hu
          have hcu : c - δ - u ≠ 0 := by omega
          rw [show m + 2 - 1 - (m + 1) = 0 by omega]
          simp [hcu]
        rw [hu_lt, zero_add, show m + 2 - 1 - (m + 1) = 0 by omega,
          show m + 1 - 1 - m = 0 by omega, Nat.sub_self, threeParamCount_zero_zero_zero, mul_one,
          ihm' (c - δ)]
      rw [hmid, zero_add, hk0, hkm1, Nat.two_mul]
    unfold threeParamConv at h2K
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h2K
    cases c with
    | zero =>
      rw [hslice 0 (le_refl 0)] at h2K
      simp only [Nat.zero_add, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
        Finset.sum_const_zero, Nat.choose_zero_right] at h2K ⊢
      omega
    | succ c =>
      rw [hslice 0 (by omega), hslice 1 (by omega)] at h2K
      simp only [Nat.sub_zero, Nat.add_sub_cancel] at h2K
      have hpasc : (m + 2).choose (c + 1) = (m + 1).choose c + (m + 1).choose (c + 1) :=
        Nat.choose_succ_succ (m + 1) c
      omega

section ZeroSiblings

private lemma exists_le_mersenne_iff (n : ℕ) :
    (∃ r ≤ n, 1 ≤ r ∧ n = 2 ^ r - 1) ↔ ∃ r ≥ 1, n = 2 ^ r - 1 := by
  constructor
  · rintro ⟨r, _, hr, hnr⟩
    exact ⟨r, hr, hnr⟩
  · rintro ⟨r, hr, hnr⟩
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    exact ⟨r, by omega, hr, hnr⟩

/-- Base case at `ℓ = 0` for `1 ≤ n`: `K_{n,0,c} = 1` if `n = 2^r - 1` (`1 ≤ r ≤ n`) and `c ≤ n`,
and `0` otherwise (Section `\label{TCRBTIPNSCNISN}`). -/
theorem threeParamCount_zero_siblings {n : ℕ} (c : ℕ) (hn : 1 ≤ n) :
    threeParamCount n 0 c =
      if (∃ r ≤ n, 1 ≤ r ∧ n = 2 ^ r - 1) ∧ c ≤ n then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    let rf : Fin 2 := ⟨c % 2, Nat.mod_lt _ (by omega)⟩
    have hc_split : c = 2 * (c / 2) + rf.val := by dsimp [rf]; omega
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm1 : 1 ≤ m := by omega
      have hrec : 2 * threeParamCount n 0 c = 0 := by
        rw [show n = 2 * m by omega, hc_split]
        have h := two_mul_threeParamCount_two_mul 0 (c / 2) 0 rf hm1
        simpa using h
      have hno : ¬ ∃ r ≤ n, 1 ≤ r ∧ n = 2 ^ r - 1 := by
        rw [exists_le_mersenne_iff]
        rintro ⟨r, hr, hnr⟩
        rcases Nat.exists_eq_add_of_le hr with ⟨d, rfl⟩
        cases d with
        | zero => omega
        | succ d =>
          have hpow : 2 ^ (1 + (d + 1)) = 2 * 2 ^ (d + 1) := by ring
          have hge : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
          omega
      simp only [hno, false_and, ↓reduceIte]
      omega
    · cases m with
      | zero =>
        have hn1 : n = 1 := by omega
        subst hn1
        have hrec : 2 * threeParamCount 1 0 c = 2 * threeParamCount 0 0 (c / 2) := by
          conv_lhs => rw [hc_split]
          have h := two_mul_threeParamCount_two_mul_add_one_even 0 0 (c / 2) rf
          simpa using h
        have hex : ∃ r ≤ 1, 1 ≤ r ∧ 1 = 2 ^ r - 1 := ⟨1, le_refl 1, le_refl 1, rfl⟩
        simp only [hex, true_and]
        rw [threeParamCount_zero] at hrec
        split_ifs with hc1 <;> simp [show c / 2 = 0 ↔ c ≤ 1 by omega, hc1] at hrec <;> omega
      | succ m =>
        have hm1 : 1 ≤ m + 1 := by omega
        have hrec : threeParamCount n 0 c = threeParamCount (m + 1) 0 (c / 2) := by
          have h2 : 2 * threeParamCount n 0 c = 2 * threeParamCount (m + 1) 0 (c / 2) := by
            conv_lhs => rw [show n = 2 * (m + 1) + 1 by omega, hc_split]
            have h := two_mul_threeParamCount_two_mul_add_one_even (m + 1) 0 (c / 2) rf
            simpa using h
          omega
        rw [hrec, ih (m + 1) (by omega) (c / 2) hm1]
        have hpow_iff :
            (∃ r ≤ m + 1, 1 ≤ r ∧ m + 1 = 2 ^ r - 1) ↔
              (∃ r ≤ n, 1 ≤ r ∧ n = 2 ^ r - 1) := by
          rw [exists_le_mersenne_iff, exists_le_mersenne_iff]
          constructor
          · rintro ⟨r, hr, hmr⟩
            refine ⟨r + 1, by omega, ?_⟩
            have hge : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
            have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
            omega
          · rintro ⟨r, hr, hnr⟩
            rcases Nat.exists_eq_add_of_le hr with ⟨d, rfl⟩
            cases d with
            | zero => omega
            | succ d =>
              refine ⟨d + 1, by omega, ?_⟩
              have hge : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
              have h2r : 2 ^ (1 + (d + 1)) = 2 * 2 ^ (d + 1) := by ring
              omega
        have hc_iff : c / 2 ≤ m + 1 ↔ c ≤ n := by omega
        by_cases hcond : (∃ r ≤ n, 1 ≤ r ∧ n = 2 ^ r - 1) ∧ c ≤ n <;>
          simp [hpow_iff, hc_iff, hcond]

/-- Base case `K_{2^r - 1, 0, c} = 1` for `1 ≤ r` and `c ≤ 2^r - 1` (Section
`\label{TCRBTIPNSCNISN}`). -/
theorem threeParamCount_zero_siblings_eq_one {n c r : ℕ} (hr : 1 ≤ r) (hn : n = 2 ^ r - 1)
    (hc : c ≤ n) :
    threeParamCount n 0 c = 1 := by
  have hn1 : 1 ≤ n := by
    have : 2 ≤ 2 ^ r := by
      rcases Nat.exists_eq_add_of_le hr with ⟨d, rfl⟩
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
      have : 2 ^ (1 + d) = 2 * 2 ^ d := by ring
      omega
    omega
  have hmem : ∃ r' ≤ n, 1 ≤ r' ∧ n = 2 ^ r' - 1 :=
    (exists_le_mersenne_iff n).mpr ⟨r, hr, hn⟩
  rw [threeParamCount_zero_siblings c hn1,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmem, hc⟩ h]

/-- Base case `K_{n, 0, c} = 0` when `1 ≤ n` and `n ≠ 2^r - 1` for all `r ≥ 1` (Section
`\label{TCRBTIPNSCNISN}`). -/
theorem threeParamCount_zero_siblings_eq_zero {n : ℕ} (c : ℕ) (hn : 1 ≤ n)
    (hpow : ∀ r ≥ 1, n ≠ 2 ^ r - 1) :
    threeParamCount n 0 c = 0 := by
  rw [threeParamCount_zero_siblings c hn, ite_eq_right_iff.mpr]
  rintro ⟨hmem, _⟩
  rcases (exists_le_mersenne_iff n).mp hmem with ⟨r, hr, hnr⟩
  exact (hpow r hr hnr).elim

end ZeroSiblings

private def qInvertColors : Quotient (flipSetoid Bool) → Quotient (flipSetoid Bool) :=
  Quotient.map invertColors fun _ _ h ↦ flipIso_invertColors_iff.mpr h

private lemma qInvertColors_involutive : Function.Involutive qInvertColors := by
  intro q
  induction q using Quotient.ind with
  | _ t => exact congrArg (Quotient.mk (flipSetoid Bool)) (invertColors_invertColors t)

private lemma qNumNodes_qInvertColors (q : Quotient (flipSetoid Bool)) :
    qNumNodes (qInvertColors q) = qNumNodes q := by
  induction q using Quotient.ind with
  | _ t => exact numNodes_invertColors t

private lemma qNumNonIsoSiblings_qInvertColors (q : Quotient (flipSetoid Bool)) :
    qNumNonIsoSiblings (qInvertColors q) = qNumNonIsoSiblings q := by
  induction q using Quotient.ind with
  | _ t => exact numNonIsoSiblings_invertColors t

private lemma qCountLabel_true_qInvertColors (q : Quotient (flipSetoid Bool)) :
    qCountLabel true (qInvertColors q) = qNumNodes q - qCountLabel true q := by
  induction q using Quotient.ind with
  | _ t => exact countLabel_true_invertColors t

/-- Color-inversion symmetry `K_{n,ℓ,n-c} = K_{n,ℓ,c}` for `c ≤ n`. -/
theorem threeParamCount_symm {n ℓ c : ℕ} (hc : c ≤ n) :
    threeParamCount n ℓ (n - c) = threeParamCount n ℓ c := by
  rw [← card_threeParamClasses, ← card_threeParamClasses]
  have himg : threeParamClasses n ℓ (n - c) = (threeParamClasses n ℓ c).image qInvertColors := by
    ext q
    simp only [mem_threeParamClasses_iff, Finset.mem_image]
    constructor
    · rintro ⟨hn, hℓ, hc'⟩
      refine ⟨qInvertColors q, ⟨?_, ?_, ?_⟩, qInvertColors_involutive q⟩
      · rw [qNumNodes_qInvertColors, hn]
      · rw [qNumNonIsoSiblings_qInvertColors, hℓ]
      · rw [qCountLabel_true_qInvertColors, hn, hc']
        omega
    · rintro ⟨q', ⟨hn, hℓ, hc'⟩, rfl⟩
      rw [qNumNodes_qInvertColors, qNumNonIsoSiblings_qInvertColors,
        qCountLabel_true_qInvertColors, hn, hℓ, hc']
      exact ⟨rfl, rfl, rfl⟩
  rw [himg, Finset.card_image_of_injective _ qInvertColors_involutive.injective]

/-- Orbit-counting sum identity: weighting each equivalence class of `n`-node trees with `c` black
nodes by its class cardinality `2 ^ ℓ` recovers `#(treesOfNumNodesAndBlack n c) = n.choose c *
catalan n`. -/
theorem sum_two_pow_mul_threeParamCount (n c : ℕ) :
    ∑ ℓ ∈ Finset.range (n + 1), 2 ^ ℓ * threeParamCount n ℓ c = n.choose c * catalan n := by
  rw [← card_treesOfNumNodesAndBlack]
  let AllClasses := (Finset.range (n + 1)).biUnion fun ℓ ↦ threeParamClasses n ℓ c
  have hmaps :
      ∀ t ∈ treesOfNumNodesAndBlack n c,
        (⟦t⟧ : Quotient (flipSetoid Bool)) ∈ AllClasses := by
    intro t ht
    rw [mem_treesOfNumNodesAndBlack_iff] at ht
    refine Finset.mem_biUnion.mpr ⟨numNonIsoSiblings t, ?_, ?_⟩
    · rw [Finset.mem_range]
      have := numNonIsoSiblings_le_numNodes t
      omega
    · rw [mem_threeParamClasses_iff]
      exact ⟨ht.1, rfl, ht.2⟩
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (flipSetoid Bool)) hmaps
  rw [hfib]
  have hbi :
      ∑ q ∈ AllClasses,
          #((treesOfNumNodesAndBlack n c).filter fun t ↦ (⟦t⟧ : Quotient (flipSetoid Bool)) = q) =
        ∑ ℓ ∈ Finset.range (n + 1), ∑ q ∈ threeParamClasses n ℓ c,
          #((treesOfNumNodesAndBlack n c).filter
            fun t ↦ (⟦t⟧ : Quotient (flipSetoid Bool)) = q) := by
    refine Finset.sum_biUnion ?_
    intro ℓ₁ _ ℓ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    rw [mem_threeParamClasses_iff] at hq₁ hq₂
    exact hne (hq₁.2.1.symm.trans hq₂.2.1)
  rw [hbi]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hclass_card :
      ∑ q ∈ threeParamClasses n ℓ c,
          #((treesOfNumNodesAndBlack n c).filter
            fun t ↦ (⟦t⟧ : Quotient (flipSetoid Bool)) = q) =
        ∑ _ ∈ threeParamClasses n ℓ c, 2 ^ ℓ := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [mem_threeParamClasses_iff] at hq
    induction q using Quotient.ind with
    | _ t₀ =>
      simp only [qNumNodes_mk, qNumNonIsoSiblings_mk, qCountLabel_mk] at hq
      have hfilt :
          ((treesOfNumNodesAndBlack n c).filter
              fun t ↦ (⟦t⟧ : Quotient (flipSetoid Bool)) = ⟦t₀⟧) =
            flipIsoClass t₀ := by
        ext t
        simp only [Finset.mem_filter, mem_treesOfNumNodesAndBlack_iff, quotient_mk_eq_iff,
          mem_flipIsoClass_iff]
        exact ⟨fun h ↦ h.2, fun h ↦
          ⟨⟨h.numNodes_eq.trans hq.1, (h.countLabel_eq true).trans hq.2.2⟩, h⟩⟩
      rw [hfilt, card_flipIsoClass_eq_two_pow, hq.2.1]
  rw [hclass_card, Finset.sum_const, smul_eq_mul, card_threeParamClasses, mul_comm]

end CombinatorialBridge

/-! ### Table 3 Verification (`0 ≤ n ≤ 8`) -/

section Table3

private def natSum : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

private lemma natSum_eq_sum_range (n : ℕ) (f : ℕ → ℕ) :
    natSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, ih, Finset.sum_range_succ]

private lemma natSum_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    natSum n f = natSum n g := by
  rw [natSum_eq_sum_range, natSum_eq_sum_range]
  exact Finset.sum_congr rfl fun i hi ↦ h i (Finset.mem_range.mp hi)

private def threeParamFastStep (rec : ℕ → ℕ → ℕ → ℕ) (N ℓ c : ℕ) : ℕ :=
  if N == 0 then
    if ℓ == 0 && c == 0 then 1 else 0
  else
    let S := natSum 2 fun δ ↦ natSum N fun k ↦ natSum ℓ fun v ↦
      natSum (c + 1 - δ) fun m ↦
        rec k v m * rec (N - 1 - k) (ℓ - 1 - v) (c - δ - m)
    if N % 2 == 0 then
      S / 2
    else if ℓ % 2 == 0 then
      rec ((N - 1) / 2) (ℓ / 2) (c / 2) + S / 2
    else
      (S - rec ((N - 1) / 2) (ℓ / 2) (c / 2)) / 2

private lemma threeParamFastStep_eq_threeParamCount (N ℓ c : ℕ) :
    threeParamFastStep threeParamCount N ℓ c = threeParamCount N ℓ c := by
  cases N with
  | zero =>
    simp only [threeParamFastStep, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      threeParamCount_zero]
  | succ n =>
    have hne : (n + 1 == 0) = false := by simp
    have hS :
        (natSum 2 fun δ ↦ natSum (n + 1) fun k ↦ natSum ℓ fun v ↦
          natSum (c + 1 - δ) fun m ↦
            threeParamCount k v m *
              threeParamCount (n - k) (ℓ - 1 - v) (c - δ - m)) =
          threeParamConv threeParamCount (n + 1) ℓ c := by
      simp only [natSum_eq_sum_range, threeParamConv, Nat.add_sub_cancel]
    have hev1 : ((n + 1) % 2 == 0) = true ↔ Even (n + 1) := by
      rw [beq_iff_eq, Nat.even_iff]
    have hev2 : (ℓ % 2 == 0) = true ↔ Even ℓ := by
      rw [beq_iff_eq, Nat.even_iff]
    simp only [threeParamFastStep, hne, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
      hev1, hev2, threeParamCount_succ_eq]
    rw [hS]

private def readListTab (tab : List (List (List ℕ))) (k v u : ℕ) : ℕ :=
  ((tab.getD k []).getD v []).getD u 0

private def buildListTab (B : ℕ) : ℕ → List (List (List ℕ))
  | 0 => []
  | n + 1 =>
    let prev := buildListTab B n
    prev ++ [(List.range (B + 1)).map fun ℓ ↦
      (List.range (B + 1)).map fun c ↦
        threeParamFastStep (readListTab prev) n ℓ c]

private lemma length_buildListTab (B n : ℕ) : (buildListTab B n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildListTab, ih]

private lemma list_getD_append_left {α : Type*} (xs ys : List α) (d : α) {k : ℕ}
    (hk : k < xs.length) :
    (xs ++ ys).getD k d = xs.getD k d := by
  simp [List.getD, hk, List.getElem?_append_left hk]

private lemma list_getD_append_singleton {α : Type*} (xs : List α) (a d : α) :
    (xs ++ [a]).getD xs.length d = a := by
  simp [List.getD]

private lemma list_getD_map_range {α : Type*} (M : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < M) :
    ((List.range M).map f).getD i d = f i := by
  simp [List.getD, hi]

private lemma readListTab_buildListTab_eq (B n : ℕ) :
    ∀ k < n, ∀ v ≤ B, ∀ u ≤ B,
      readListTab (buildListTab B n) k v u = threeParamCount k v u := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk v hv u hu
    by_cases hkn : k < n
    · unfold readListTab
      have hlen : n = (buildListTab B n).length := (length_buildListTab B n).symm
      rw [buildListTab, list_getD_append_left (buildListTab B n) _ [] (by omega)]
      exact ih k hkn v hv u hu
    · have hkeq : k = n := by omega
      subst hkeq
      have hlen : (buildListTab B k).length = k := length_buildListTab B k
      have hread :
          readListTab (buildListTab B (k + 1)) k v u =
            threeParamFastStep (readListTab (buildListTab B k)) k v u := by
        unfold readListTab
        rw [buildListTab]
        have h1 :
            (buildListTab B k ++
              [(List.range (B + 1)).map fun ℓ ↦
                (List.range (B + 1)).map fun c ↦
                  threeParamFastStep (readListTab (buildListTab B k)) k ℓ c]).getD k [] =
              (List.range (B + 1)).map fun ℓ ↦
                (List.range (B + 1)).map fun c ↦
                  threeParamFastStep (readListTab (buildListTab B k)) k ℓ c := by
          simpa only [hlen] using list_getD_append_singleton (buildListTab B k) _ []
        rw [h1,
          list_getD_map_range (B + 1) _ [] (by omega),
          list_getD_map_range (B + 1) _ 0 (by omega)]
        rfl
      rw [hread, ← threeParamFastStep_eq_threeParamCount]
      by_cases hk0 : k = 0
      · subst hk0
        simp [threeParamFastStep]
      · have hkbeq : (k == 0) = false := beq_false_of_ne hk0
        have hS :
            (natSum 2 fun δ ↦ natSum k fun k₁ ↦ natSum v fun v₁ ↦
              natSum (u + 1 - δ) fun m₁ ↦
                readListTab (buildListTab B k) k₁ v₁ m₁ *
                  readListTab (buildListTab B k) (k - 1 - k₁) (v - 1 - v₁) (u - δ - m₁)) =
            natSum 2 fun δ ↦ natSum k fun k₁ ↦ natSum v fun v₁ ↦
              natSum (u + 1 - δ) fun m₁ ↦
                threeParamCount k₁ v₁ m₁ *
                  threeParamCount (k - 1 - k₁) (v - 1 - v₁) (u - δ - m₁) := by
          refine natSum_congr fun δ _ ↦ natSum_congr fun k₁ hk₁ ↦
            natSum_congr fun v₁ hv₁ ↦ natSum_congr fun m₁ hm₁ ↦ ?_
          rw [ih k₁ hk₁ v₁ (by omega) m₁ (by omega),
            ih (k - 1 - k₁) (by omega) (v - 1 - v₁) (by omega) (u - δ - m₁) (by omega)]
        simp only [threeParamFastStep, hkbeq, Bool.false_eq_true, ↓reduceIte, hS,
          ih ((k - 1) / 2) (by omega) (v / 2) (by omega) (u / 2) (by omega)]

private def table8 : List (List (List ℕ)) :=
  buildListTab 8 9

/-- Complete verification of Table 3 (`\label{tbla2}`) for `0 ≤ n ≤ 8`, `0 ≤ c ≤ n`, and
`0 ≤ ℓ ≤ n`. -/
theorem threeParamCount_table3 :
    (List.range 9).map (fun n ↦
      (List.range (n + 1)).map (fun c ↦
        (List.range (n + 1)).map (fun ℓ ↦ threeParamCount n ℓ c))) =
      [ [[1]],
        [[1, 0],
         [1, 0]],
        [[0, 1, 0],
         [0, 2, 0],
         [0, 1, 0]],
        [[1, 0, 1, 0],
         [1, 1, 3, 0],
         [1, 1, 3, 0],
         [1, 0, 1, 0]],
        [[0, 1, 1, 1, 0],
         [0, 2, 5, 4, 0],
         [0, 2, 8, 6, 0],
         [0, 2, 5, 4, 0],
         [0, 1, 1, 1, 0]],
        [[0, 1, 2, 2, 1, 0],
         [0, 3, 5, 13, 5, 0],
         [0, 4, 9, 27, 10, 0],
         [0, 4, 9, 27, 10, 0],
         [0, 3, 5, 13, 5, 0],
         [0, 1, 2, 2, 1, 0]],
        [[0, 0, 3, 3, 4, 1, 0],
         [0, 0, 12, 15, 27, 6, 0],
         [0, 0, 21, 37, 70, 15, 0],
         [0, 0, 24, 50, 94, 20, 0],
         [0, 0, 21, 37, 70, 15, 0],
         [0, 0, 12, 15, 27, 6, 0],
         [0, 0, 3, 3, 4, 1, 0]],
        [[1, 0, 1, 7, 7, 6, 1, 0],
         [1, 1, 6, 34, 45, 48, 7, 0],
         [1, 2, 15, 76, 141, 148, 21, 0],
         [1, 3, 20, 108, 239, 250, 35, 0],
         [1, 3, 20, 108, 239, 250, 35, 0],
         [1, 2, 15, 76, 141, 148, 21, 0],
         [1, 1, 6, 34, 45, 48, 7, 0],
         [1, 0, 1, 7, 7, 6, 1, 0]],
        [[0, 1, 1, 6, 14, 14, 9, 1, 0],
         [0, 2, 5, 39, 86, 116, 78, 8, 0],
         [0, 2, 11, 109, 249, 426, 280, 28, 0],
         [0, 2, 17, 179, 447, 876, 566, 56, 0],
         [0, 2, 20, 206, 540, 1104, 710, 70, 0],
         [0, 2, 17, 179, 447, 876, 566, 56, 0],
         [0, 2, 11, 109, 249, 426, 280, 28, 0],
         [0, 2, 5, 39, 86, 116, 78, 8, 0],
         [0, 1, 1, 6, 14, 14, 9, 1, 0]] ] := by
  have heq :
      (List.range 9).map (fun n ↦
        (List.range (n + 1)).map (fun c ↦
          (List.range (n + 1)).map (fun ℓ ↦ threeParamCount n ℓ c))) =
      (List.range 9).map (fun n ↦
        (List.range (n + 1)).map (fun c ↦
          (List.range (n + 1)).map (fun ℓ ↦ readListTab table8 n ℓ c))) := by
    refine List.map_congr_left fun n hn ↦ ?_
    have hn' : n < 9 := List.mem_range.mp hn
    refine List.map_congr_left fun c hc ↦ ?_
    have hc' : c < n + 1 := List.mem_range.mp hc
    refine List.map_congr_left fun ℓ hℓ ↦ ?_
    have hℓ' : ℓ < n + 1 := List.mem_range.mp hℓ
    exact (readListTab_buildListTab_eq 8 9 n hn' ℓ (by omega) c (by omega)).symm
  rw [heq]
  decide

end Table3

end Papers.arxiv_2503_02663
