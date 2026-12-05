module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Li, Weichan Liu, Bjarne Schülke,
   Wanting Sun, "Infinitely many accumulation points of codegree Turán densities",
   arXiv:2502.13485, https://arxiv.org/abs/2502.13485. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2502_13485.Defs

import Papers.arxiv_2502_13485.AlgebraicGraph

/-!
# Partitioned Hypergraphs `H^r(η, n)` and `H^r_{𝔽_p}(η, n)`

This module constructs and analyzes the `r`-partitioned `k`-uniform hypergraphs `H^r(η, n)` and
`H^r_{𝔽_p}(η, n)` used in the inductive lower-bound construction for codegree Turán density
accumulation points:

1. **Balanced vertex partition** (`hrPartSize`, `hrIndex`, `hrPart`): partitions `Fin n` into
   `r - 1` parts of size `⌊(1 - η) * n / r⌋` and a final part of size
   `n - (r - 1) * ⌊(1 - η) * n / r⌋`.
2. **Hypergraphs `H^r(η, n)` and `H^r_{𝔽_p}(η, n)`** (`hrHypergraph`, `hrFpHypergraph`):
   `hrHypergraph` retains all `k`-subsets meeting at least two parts, while `hrFpHypergraph` places
   a copy of `fpHypergraph k p |V_{r-1}|` inside the final part `V_{r-1}`.
3. **Structural isomorphisms**:
   - `hrFpHypergraph_one`: at `r = 1`, `H^1_{𝔽_p}(η, n)` coincides with `fpHypergraph k p n`.
   - `restrict_last_hrFpHypergraph_isIso`: restricting `H^r_{𝔽_p}(η, n)` to the last part
     `V_{r-1}` yields an isomorphic copy of `fpHypergraph k p |V_{r-1}|`.
   - `delete_part_hrFpHypergraph_isIso`: deleting any earlier part `V_i` (`i < r`) from
     `H^{r+1}_{𝔽_p}(η, n)` yields an isomorphic copy of `H^r_{𝔽_p}(η', n')` with exact
     parameters `n' = n - s` and `η' = 1 - r * s / n'`.
4. **Minimum codegree lower bound** (`minCodegree_hrFpHypergraph_ge`): for the explicit parameters
   `η = 1 / (4 * r * p)` and `n = 4 * r ^ 2 * p ^ 2 * s` (`k < p`, `k ≤ s`), establishes
   `p ∣ |V_{r-1}|` and `((r - 1) / r + η / r) * n ≤ δ(H^r_{𝔽_p}(η, n))` using the sharp bound
   `le_minCodegree_fpHypergraph`.

## Main declarations

- `Papers.arxiv_2502_13485.hrPartSize`, `hrPartSize_mul_le`, `sub_mul_hrPartSize_nonneg`,
  `hrPartSize_mul_lt`
- `Papers.arxiv_2502_13485.hrIndex`, `hrPart`, `mem_hrPart_iff`, `hrPart_disjoint`,
  `biUnion_hrPart`, `card_hrPart_of_lt`, `card_hrPart_last`
- `Papers.arxiv_2502_13485.hrHypergraph`, `mem_edges_hrHypergraph_iff`
- `Papers.arxiv_2502_13485.hrFpHypergraph`, `mem_edges_hrFpHypergraph_iff`
- `Papers.arxiv_2502_13485.hrFpHypergraph_one`
- `Papers.arxiv_2502_13485.restrict_last_hrFpHypergraph_isIso`
- `Papers.arxiv_2502_13485.delete_part_hrFpHypergraph_isIso`
- `Papers.arxiv_2502_13485.minCodegree_hrFpHypergraph_ge`

## Source correspondence

All references below refer to `main.tex`
(`arXiv:2502.13485`, 2026-02-03):

- Section 3 (`main.tex:706-708`): definitions of `H^r(η, n)` (`hrHypergraph`) and
  `H^r_{𝔽_p}(η, n)` (`hrFpHypergraph`), together with `H^1_{𝔽_p}(η, n) = 𝔽_p^{(k)}(n)`
  (`hrFpHypergraph_one`).
- Section 3 (`main.tex:722-727`): parameter choice for `p, η, n` and minimum codegree lower bound
  `δ(H^r_{𝔽_p}(η, n)) ≥ ((r - 1) / r + η / r) * n` (`minCodegree_hrFpHypergraph_ge`).
- Section 3 (`main.tex:983-989`): part-deletion isomorphism
  `H^r_{𝔽_p}(η, n) - V_i ≅ H^{r-1}_{𝔽_p}(η', n')` (`delete_part_hrFpHypergraph_isIso`) and
  last-part isomorphism `H^r_{𝔽_p}(η, n)[V_r] ≅ 𝔽_p^{(k)}(|V_r|)`
  (`restrict_last_hrFpHypergraph_isIso`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_13485

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### Balanced vertex partition `V_0, …, V_{r-1}` -/

section Partition

/-- Part size `⌊(1 - η) * n / r⌋` for the first `r - 1` vertex parts of `H^r(η, n)`. -/
noncomputable def hrPartSize (r : ℕ) (η : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((1 - η) * (n : ℝ) / (r : ℝ))

/-- Definitional unfolding of `hrPartSize r η n`. -/
lemma hrPartSize_def (r : ℕ) (η : ℝ) (n : ℕ) :
    hrPartSize r η n = Nat.floor ((1 - η) * (n : ℝ) / (r : ℝ)) := by rfl

/-- When `0 ≤ η`, `r * hrPartSize r η n ≤ n`. -/
theorem hrPartSize_mul_le {r : ℕ} {η : ℝ} {n : ℕ} (hη : 0 ≤ η) :
    r * hrPartSize r η n ≤ n := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · rw [hrPartSize_def]
    by_cases hnonpos : (1 - η) * (n : ℝ) / (r : ℝ) ≤ 0
    · rw [Nat.floor_of_nonpos hnonpos, mul_zero]; exact Nat.zero_le n
    · have hpos : 0 < (1 - η) * (n : ℝ) / (r : ℝ) := lt_of_not_ge hnonpos
      have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      have hn_div : (1 - η) * (n : ℝ) / (r : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
        calc (1 - η) * (n : ℝ) / (r : ℝ) = (1 - η) * ((n : ℝ) / (r : ℝ)) := by ring
          _ ≤ 1 * ((n : ℝ) / (r : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (n : ℝ) / (r : ℝ) := one_mul _
      have hfl : (Nat.floor ((1 - η) * (n : ℝ) / (r : ℝ)) : ℝ) ≤ (n : ℝ) / (r : ℝ) :=
        (Nat.floor_le hpos.le).trans hn_div
      have hmul : (r : ℝ) * (Nat.floor ((1 - η) * (n : ℝ) / (r : ℝ)) : ℝ) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hfl hrR.le).trans_eq (mul_div_cancel₀ _ hrR.ne')
      exact_mod_cast hmul

/-- When `0 ≤ η`, `(r - 1) * hrPartSize r η n ≤ n`. -/
theorem sub_mul_hrPartSize_nonneg {r : ℕ} {η : ℝ} {n : ℕ} (hη : 0 ≤ η) :
    (r - 1) * hrPartSize r η n ≤ n :=
  (Nat.mul_le_mul_right _ (Nat.sub_le r 1)).trans (hrPartSize_mul_le hη)

/-- When `1 ≤ r`, `0 < η`, and `1 ≤ n`, the strict inequality `r * hrPartSize r η n < n` holds. -/
theorem hrPartSize_mul_lt {r : ℕ} {η : ℝ} {n : ℕ} (hr : 1 ≤ r) (hη : 0 < η) (hn : 1 ≤ n) :
    r * hrPartSize r η n < n := by
  rw [hrPartSize_def]
  by_cases hnonpos : (1 - η) * (n : ℝ) / (r : ℝ) ≤ 0
  · rw [Nat.floor_of_nonpos hnonpos, mul_zero]; exact hn
  · have hpos : 0 < (1 - η) * (n : ℝ) / (r : ℝ) := lt_of_not_ge hnonpos
    have hrR : (0 : ℝ) < (r : ℝ) := by positivity
    have hlt : (1 - η) * (n : ℝ) / (r : ℝ) < (n : ℝ) / (r : ℝ) := by
      calc (1 - η) * (n : ℝ) / (r : ℝ) = (1 - η) * ((n : ℝ) / (r : ℝ)) := by ring
        _ < 1 * ((n : ℝ) / (r : ℝ)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (n : ℝ) / (r : ℝ) := one_mul _
    have hfl : (Nat.floor ((1 - η) * (n : ℝ) / (r : ℝ)) : ℝ) < (n : ℝ) / (r : ℝ) :=
      (Nat.floor_le hpos.le).trans_lt hlt
    have hmul : (r : ℝ) * (Nat.floor ((1 - η) * (n : ℝ) / (r : ℝ)) : ℝ) < (n : ℝ) :=
      (mul_lt_mul_of_pos_left hfl hrR).trans_eq (mul_div_cancel₀ _ hrR.ne')
    exact_mod_cast hmul

/-- Part index `v ↦ i ∈ Fin r` assigning vertices to `V_0, …, V_{r-1}`. -/
noncomputable def hrIndex (r : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) (v : Fin n) : Fin r :=
  if h : hrPartSize r η n ≠ 0 ∧ v.val < (r - 1) * hrPartSize r η n then
    ⟨v.val / hrPartSize r η n,
      (Nat.div_lt_of_lt_mul (mul_comm (r - 1) (hrPartSize r η n) ▸ h.2)).trans_le
        (Nat.sub_le r 1)⟩
  else
    ⟨r - 1, by omega⟩

/-- Definitional unfolding of `hrIndex r η n hr v`. -/
lemma hrIndex_def (r : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) (v : Fin n) :
    hrIndex r η n hr v =
      if h : hrPartSize r η n ≠ 0 ∧ v.val < (r - 1) * hrPartSize r η n then
        ⟨v.val / hrPartSize r η n,
          (Nat.div_lt_of_lt_mul (mul_comm (r - 1) (hrPartSize r η n) ▸ h.2)).trans_le
            (Nat.sub_le r 1)⟩
      else ⟨r - 1, by omega⟩ := by rfl

private lemma hrIndex_of_lt {r : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r} {v : Fin n}
    (hs : hrPartSize r η n ≠ 0) (hv : v.val < (r - 1) * hrPartSize r η n) :
    hrIndex r η n hr v = ⟨v.val / hrPartSize r η n,
      (Nat.div_lt_of_lt_mul (mul_comm (r - 1) (hrPartSize r η n) ▸ hv)).trans_le
        (Nat.sub_le r 1)⟩ := by
  rw [hrIndex_def]; split_ifs with h1
  · rfl
  · exact absurd ⟨hs, hv⟩ h1

private lemma hrIndex_last {r : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r} {v : Fin n}
    (h : hrPartSize r η n = 0 ∨ (r - 1) * hrPartSize r η n ≤ v.val) :
    hrIndex r η n hr v = ⟨r - 1, by omega⟩ := by
  rw [hrIndex_def]; split_ifs with h1
  · rcases h with hs0 | hle
    · exact absurd hs0 h1.1
    · have := h1.2; omega
  · rfl

/-- The `i`-th vertex part `V_i = {v ∈ Fin n | hrIndex r η n hr v = i}` for `i : Fin r`. -/
noncomputable def hrPart (r : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) (i : Fin r) : Finset (Fin n) :=
  univ.filter fun v ↦ hrIndex r η n hr v = i

/-- Definitional unfolding of `hrPart r η n hr i`. -/
lemma hrPart_def (r : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) (i : Fin r) :
    hrPart r η n hr i = univ.filter fun v ↦ hrIndex r η n hr v = i := by rfl

/-- Membership characterization for `hrPart r η n hr i`. -/
@[simp, grind =] lemma mem_hrPart_iff {r : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r} {i : Fin r}
    {v : Fin n} :
    v ∈ hrPart r η n hr i ↔ hrIndex r η n hr v = i := by
  rw [hrPart_def, mem_filter]; simp

/-- Distinct vertex parts `hrPart r η n hr i` and `hrPart r η n hr j` are disjoint. -/
theorem hrPart_disjoint {r : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r} {i j : Fin r} (hij : i ≠ j) :
    Disjoint (hrPart r η n hr i) (hrPart r η n hr j) :=
  disjoint_left.mpr fun _ hvi hvj ↦ hij ((mem_hrPart_iff.mp hvi).symm.trans (mem_hrPart_iff.mp hvj))

/-- The parts `hrPart r η n hr i` (`i : Fin r`) partition `univ : Finset (Fin n)`. -/
theorem biUnion_hrPart (r : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) :
    (univ : Finset (Fin r)).biUnion (hrPart r η n hr) = univ := by
  ext v; simp only [mem_biUnion, mem_univ, mem_hrPart_iff, true_and, iff_true]
  exact ⟨hrIndex r η n hr v, rfl⟩

/-- Membership characterization for an earlier part `i.val < r - 1` of `hrPart`. -/
lemma mem_hrPart_of_lt_iff {r : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r} {i : Fin r}
    (hi : i.val < r - 1) {v : Fin n} :
    v ∈ hrPart r η n hr i ↔
      i.val * hrPartSize r η n ≤ v.val ∧ v.val < (i.val + 1) * hrPartSize r η n := by
  rw [mem_hrPart_iff, hrIndex_def]
  set s := hrPartSize r η n
  split_ifs with h
  · constructor
    · intro hEq
      have hdiv : v.val / s = i.val := congrArg Fin.val hEq
      have hspos : 0 < s := Nat.pos_of_ne_zero h.1
      have hrem : v.val % s < s := Nat.mod_lt v.val hspos
      have hdecomp : v.val = i.val * s + v.val % s := by
        rw [← hdiv, mul_comm]; exact (Nat.div_add_mod v.val s).symm
      rw [Nat.add_one_mul]; omega
    · rintro ⟨hle, hlt⟩
      apply Fin.ext; change v.val / s = i.val
      have hspos : 0 < s := Nat.pos_of_ne_zero h.1
      have hlt' : v.val < i.val * s + s := by rwa [Nat.add_one_mul] at hlt
      have hsub : v.val - i.val * s < s := by omega
      have hdecomp : v.val = s * i.val + (v.val - i.val * s) := by rw [mul_comm s i.val]; omega
      rw [hdecomp, Nat.mul_add_div hspos, Nat.div_eq_of_lt hsub, add_zero]
  · have hi_ne : (⟨r - 1, by omega⟩ : Fin r) ≠ i := fun hEq ↦ by
      have hval : r - 1 = i.val := congrArg Fin.val hEq; omega
    refine ⟨fun hEq ↦ absurd hEq hi_ne, fun ⟨_, hlt⟩ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · rw [hs0, mul_zero] at hlt; omega
    · exact absurd ⟨hspos.ne', hlt.trans_le (Nat.mul_le_mul_right s (by omega))⟩ h

/-- Membership characterization for the last part `⟨r - 1, _⟩` of `hrPart`. -/
lemma mem_hrPart_last_iff {r : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r} {v : Fin n} :
    v ∈ hrPart r η n hr ⟨r - 1, by omega⟩ ↔ (r - 1) * hrPartSize r η n ≤ v.val := by
  rw [mem_hrPart_iff, hrIndex_def]
  set s := hrPartSize r η n
  split_ifs with h
  · have hdiv : v.val / s < r - 1 := Nat.div_lt_of_lt_mul (mul_comm (r - 1) s ▸ h.2)
    refine ⟨fun hEq ↦ ?_, fun hle ↦ by omega⟩
    have hval : v.val / s = r - 1 := congrArg Fin.val hEq; omega
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · rw [hs0, mul_zero]; exact Nat.zero_le _
    · exact Nat.le_of_not_lt fun hlt ↦ h ⟨hspos.ne', hlt⟩

/-- When `0 ≤ η`, each earlier part `i.val < r - 1` has cardinality `hrPartSize r η n`. -/
theorem card_hrPart_of_lt {r : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r} (hη : 0 ≤ η) {i : Fin r}
    (hi : i.val < r - 1) : #(hrPart r η n hr i) = hrPartSize r η n := by
  set s := hrPartSize r η n
  have hbound : (i.val + 1) * s ≤ n :=
    (Nat.mul_le_mul_right s (by omega)).trans (sub_mul_hrPartSize_nonneg hη)
  simpa using card_bij (s := hrPart r η n hr i) (t := (univ : Finset (Fin s)))
    (fun v hv ↦ ⟨v.val - i.val * s, by
      have hmem : i.val * s ≤ v.val ∧ v.val < (i.val + 1) * s := (mem_hrPart_of_lt_iff hi).mp hv
      rw [Nat.add_one_mul] at hmem; omega⟩)
    (fun _ _ ↦ mem_univ _)
    (fun v₁ hv₁ v₂ hv₂ hEq ↦ Fin.ext (by
      have h1 : i.val * s ≤ v₁.val ∧ v₁.val < (i.val + 1) * s := (mem_hrPart_of_lt_iff hi).mp hv₁
      have h2 : i.val * s ≤ v₂.val ∧ v₂.val < (i.val + 1) * s := (mem_hrPart_of_lt_iff hi).mp hv₂
      have hval : v₁.val - i.val * s = v₂.val - i.val * s := congrArg Fin.val hEq
      omega))
    (fun q _ ↦ by
      have hlt_s : i.val * s + q.val < (i.val + 1) * s := by
        rw [Nat.add_one_mul]; exact Nat.add_lt_add_left q.isLt _
      refine ⟨⟨i.val * s + q.val, hlt_s.trans_le hbound⟩, ?_, Fin.ext (by
        change (i.val * s + q.val) - i.val * s = q.val; omega)⟩
      rw [mem_hrPart_of_lt_iff hi]
      exact ⟨Nat.le_add_right _ _, hlt_s⟩)

/-- When `0 ≤ η`, the final part `⟨r - 1, _⟩` has cardinality `n - (r - 1) * hrPartSize r η n`.
-/
theorem card_hrPart_last {r : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r} (hη : 0 ≤ η) :
    #(hrPart r η n hr ⟨r - 1, by omega⟩) = n - (r - 1) * hrPartSize r η n := by
  set s := hrPartSize r η n
  have hmul : (r - 1) * s ≤ n := sub_mul_hrPartSize_nonneg hη
  simpa using card_bij (s := hrPart r η n hr ⟨r - 1, by omega⟩)
    (t := (univ : Finset (Fin (n - (r - 1) * s))))
    (fun v hv ↦ ⟨v.val - (r - 1) * s, by
      have h1 : (r - 1) * s ≤ v.val := mem_hrPart_last_iff.mp hv; have := v.isLt; omega⟩)
    (fun _ _ ↦ mem_univ _)
    (fun v₁ hv₁ v₂ hv₂ hEq ↦ Fin.ext (by
      have h1 : (r - 1) * s ≤ v₁.val := mem_hrPart_last_iff.mp hv₁
      have h2 : (r - 1) * s ≤ v₂.val := mem_hrPart_last_iff.mp hv₂
      have hval : v₁.val - (r - 1) * s = v₂.val - (r - 1) * s := congrArg Fin.val hEq
      omega))
    (fun x _ ↦ ⟨⟨(r - 1) * s + x.val, by have := x.isLt; omega⟩,
      mem_hrPart_last_iff.mpr (Nat.le_add_right _ _),
      Fin.ext (by change ((r - 1) * s + x.val) - (r - 1) * s = x.val; omega)⟩)

end Partition

/-! ### Construction of `H^r(η, n)` and `H^r_{𝔽_p}(η, n)` -/

section Construction

/-- The `r`-partitioned `k`-uniform hypergraph `H^r(η, n)` on `Fin n` whose hyperedges are all
`k`-subsets not contained in any single part `hrPart r η n hr i`. -/
noncomputable def hrHypergraph (k r : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) :
    UniformHypergraph k (Fin n) where
  edges := ((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
    ∀ i : Fin r, ¬ e ⊆ hrPart r η n hr i
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `hrHypergraph k r η n hr`. -/
lemma hrHypergraph_def (k r : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) :
    hrHypergraph k r η n hr =
      ⟨((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
        ∀ i : Fin r, ¬ e ⊆ hrPart r η n hr i,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by
  rfl

/-- The hyperedge finset of `hrHypergraph k r η n hr`. -/
lemma edges_hrHypergraph (k r : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) :
    (hrHypergraph k r η n hr).edges =
      ((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
        ∀ i : Fin r, ¬ e ⊆ hrPart r η n hr i := by
  rfl

/-- Membership characterization for edges of `hrHypergraph k r η n hr`. -/
@[simp, grind =] lemma mem_edges_hrHypergraph_iff {k r : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r}
    {e : Finset (Fin n)} :
    e ∈ (hrHypergraph k r η n hr).edges ↔ #e = k ∧ ∀ i : Fin r, ¬ e ⊆ hrPart r η n hr i := by
  rw [edges_hrHypergraph, mem_filter, mem_powersetCard]
  simp

/-- The augmented `r`-partitioned `k`-uniform hypergraph `H^r_{𝔽_p}(η, n)` obtained from
`H^r(η, n)` by placing a copy of `fpHypergraph k p (n - (r - 1) * hrPartSize r η n)` on the
final part `V_{r-1}`. -/
noncomputable def hrFpHypergraph (k r p : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) :
    UniformHypergraph k (Fin n) where
  edges := ((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
    (∀ i : Fin r, ¬ e ⊆ hrPart r η n hr i) ∨
      ∃ E ∈ (fpHypergraph k p (n - (r - 1) * hrPartSize r η n)).edges,
        E.image (fun x : Fin (n - (r - 1) * hrPartSize r η n) ↦
          (⟨(r - 1) * hrPartSize r η n + x.val, by omega⟩ : Fin n)) = e
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `hrFpHypergraph k r p η n hr`. -/
lemma hrFpHypergraph_def (k r p : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) :
    hrFpHypergraph k r p η n hr =
      ⟨((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
        (∀ i : Fin r, ¬ e ⊆ hrPart r η n hr i) ∨
          ∃ E ∈ (fpHypergraph k p (n - (r - 1) * hrPartSize r η n)).edges,
            E.image (fun x : Fin (n - (r - 1) * hrPartSize r η n) ↦
              (⟨(r - 1) * hrPartSize r η n + x.val, by omega⟩ : Fin n)) = e,
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by
  rfl

/-- The hyperedge finset of `hrFpHypergraph k r p η n hr`. -/
lemma edges_hrFpHypergraph (k r p : ℕ) (η : ℝ) (n : ℕ) (hr : 1 ≤ r) :
    (hrFpHypergraph k r p η n hr).edges =
      ((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
        (∀ i : Fin r, ¬ e ⊆ hrPart r η n hr i) ∨
          ∃ E ∈ (fpHypergraph k p (n - (r - 1) * hrPartSize r η n)).edges,
            E.image (fun x : Fin (n - (r - 1) * hrPartSize r η n) ↦
              (⟨(r - 1) * hrPartSize r η n + x.val, by omega⟩ : Fin n)) = e := by
  rfl

/-- Membership characterization for edges of `hrFpHypergraph k r p η n hr`. -/
@[simp, grind =] lemma mem_edges_hrFpHypergraph_iff {k r p : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r}
    {e : Finset (Fin n)} :
    e ∈ (hrFpHypergraph k r p η n hr).edges ↔
      #e = k ∧ ((∀ i : Fin r, ¬ e ⊆ hrPart r η n hr i) ∨
        ∃ E ∈ (fpHypergraph k p (n - (r - 1) * hrPartSize r η n)).edges,
          E.image (fun x : Fin (n - (r - 1) * hrPartSize r η n) ↦
            (⟨(r - 1) * hrPartSize r η n + x.val, by omega⟩ : Fin n)) = e) := by
  rw [edges_hrFpHypergraph, mem_filter, mem_powersetCard]
  simp

private lemma exists_fpHypergraph_image_congr {k p n₁ n₂ m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (f₁ : Fin m₁ → Fin n₁) (f₂ : Fin m₂ → Fin n₂) (g : Fin n₁ → Fin n₂)
    (hfg : ∀ x : Fin m₁, g (f₁ x) = f₂ (Fin.cast hm x))
    (hg_inj : Function.Injective g) (e : Finset (Fin n₁)) :
    (∃ E ∈ (fpHypergraph k p m₁).edges, E.image f₁ = e) ↔
      (∃ E ∈ (fpHypergraph k p m₂).edges, E.image f₂ = e.image g) := by
  subst hm
  have hcomp : ∀ E : Finset (Fin m₁), (E.image f₁).image g = E.image f₂ := fun E ↦ by
    rw [image_image]
    exact image_congr fun x _ ↦ hfg x
  constructor
  · rintro ⟨E, hE, rfl⟩
    exact ⟨E, hE, (hcomp E).symm⟩
  · rintro ⟨E, hE, hEq⟩
    refine ⟨E, hE, Finset.image_injective hg_inj ?_⟩
    rw [hcomp E, hEq]

/-- At `r = 1`, `hrFpHypergraph k 1 p η n (by omega)` coincides with `fpHypergraph k p n`. -/
@[simp] theorem hrFpHypergraph_one (k p : ℕ) (η : ℝ) (n : ℕ) :
    hrFpHypergraph k 1 p η n (by omega) = fpHypergraph k p n := by
  ext e
  rw [mem_edges_hrFpHypergraph_iff]
  have hpart0 : hrPart 1 η n (by omega) ⟨0, by omega⟩ = univ :=
    eq_univ_iff_forall.mpr fun _ ↦ mem_hrPart_last_iff.mpr (by simp)
  have hnot_cross : ¬ ∀ i : Fin 1, ¬ e ⊆ hrPart 1 η n (by omega) i :=
    fun h ↦ h ⟨0, by omega⟩ (hpart0 ▸ subset_univ e)
  have himg_iff :
      (∃ E ∈ (fpHypergraph k p (n - (1 - 1) * hrPartSize 1 η n)).edges,
        E.image (fun x : Fin (n - (1 - 1) * hrPartSize 1 η n) ↦
          (⟨(1 - 1) * hrPartSize 1 η n + x.val, by omega⟩ : Fin n)) = e) ↔
        e ∈ (fpHypergraph k p n).edges := by
    have hcongr := exists_fpHypergraph_image_congr (k := k) (p := p) (by simp : n - (1 - 1) *
        hrPartSize 1 η n = n)
      (fun x : Fin (n - (1 - 1) * hrPartSize 1 η n) ↦
        (⟨(1 - 1) * hrPartSize 1 η n + x.val, by omega⟩ : Fin n))
      id id (fun _ ↦ Fin.ext (by simp)) Function.injective_id e
    rw [hcongr]; simp only [image_id]
    exact ⟨fun ⟨E, hE, hEq⟩ ↦ hEq ▸ hE, fun he ↦ ⟨e, he, rfl⟩⟩
  refine ⟨fun ⟨_, h⟩ ↦ himg_iff.mp (h.resolve_left hnot_cross), fun he ↦
    ⟨(fpHypergraph k p n).edge_card e he, Or.inr (himg_iff.mpr he)⟩⟩

end Construction

/-! ### Structural restriction isomorphisms -/

section RestrictionIsos

/-- When `0 ≤ η`, restricting `hrFpHypergraph k r p η n hr` to the final part `V_{r-1}` yields a
hypergraph isomorphic to `fpHypergraph k p (n - (r - 1) * hrPartSize r η n)`. -/
theorem restrict_last_hrFpHypergraph_isIso {k r p : ℕ} {η : ℝ} {n : ℕ} {hr : 1 ≤ r}
    (hη : 0 ≤ η) :
    (restrictToFinset (hrFpHypergraph k r p η n hr)
      (hrPart r η n hr ⟨r - 1, by omega⟩)).IsIso
      (fpHypergraph k p (n - (r - 1) * hrPartSize r η n)) := by
  let Vlast := hrPart r η n hr ⟨r - 1, by omega⟩
  let a := (r - 1) * hrPartSize r η n
  have ha_le : a ≤ n := sub_mul_hrPartSize_nonneg hη
  let φ : ↥Vlast ≃ Fin (n - a) :=
    { toFun := fun u ↦ ⟨u.val.val - a, by
        have h1 : a ≤ u.val.val := mem_hrPart_last_iff.mp u.2
        have := u.val.isLt; omega⟩
      invFun := fun x ↦ ⟨⟨a + x.val, by have := x.isLt; omega⟩, mem_hrPart_last_iff.mpr (by
        change (r - 1) * hrPartSize r η n ≤ a + x.val; dsimp only [a]; omega)⟩
      left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Fin.ext (by
        have hle : a ≤ u.val := mem_hrPart_last_iff.mp hu
        change a + (u.val - a) = u.val; omega))
      right_inv := fun x ↦ Fin.ext (by change (a + x.val) - a = x.val; omega) }
  refine isIso_iff.mpr ⟨⟨φ, fun e he ↦ ?_⟩⟩
  rw [mem_edges_restrictToFinset_iff, mem_edges_hrFpHypergraph_iff]
  have he_card : #(e.image Subtype.val) = k := by
    rwa [card_image_of_injective _ Subtype.val_injective]
  have he_sub : e.image Subtype.val ⊆ Vlast := fun v hv ↦ by
    rcases mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hnot_cross : ¬ ∀ i : Fin r, ¬ e.image Subtype.val ⊆ hrPart r η n hr i :=
    fun h ↦ h ⟨r - 1, by omega⟩ he_sub
  have himg_eq : ∀ E : Finset (Fin (n - a)),
      E.image (fun x : Fin (n - a) ↦ (⟨a + x.val, by have := x.isLt; omega⟩ : Fin n)) =
        (E.image φ.symm).image Subtype.val := fun E ↦ by rw [image_image]; rfl
  constructor
  · rintro ⟨_, h⟩
    rcases h.resolve_left hnot_cross with ⟨E, hE, hEeq⟩
    rw [himg_eq E] at hEeq
    have hE' : E.image φ.symm = e := Finset.image_injective Subtype.val_injective hEeq
    have heq_map : e.map φ.toEmbedding = E := by
      rw [← hE', map_eq_image, image_image]; ext x; simp
    rwa [heq_map]
  · intro hmem
    refine ⟨he_card, Or.inr ⟨e.map φ.toEmbedding, hmem, ?_⟩⟩
    rw [himg_eq]
    have hinv : (e.map φ.toEmbedding).image φ.symm = e := by
      rw [map_eq_image, image_image]; ext u; simp
    rw [hinv]

private lemma hrIndex_gap_eq {r : ℕ} {η η' : ℝ} {n : ℕ} (hr : 1 ≤ r)
    {i : Fin (r + 1)} (hi : i.val < r)
    (hs' : hrPartSize r η' (n - hrPartSize (r + 1) η n) = hrPartSize (r + 1) η n)
    (y : Fin (n - hrPartSize (r + 1) η n)) :
    hrIndex (r + 1) η n (by omega)
      (⟨if y.val < i.val * hrPartSize (r + 1) η n then y.val
        else y.val + hrPartSize (r + 1) η n, by
        split_ifs <;> have := y.isLt <;> omega⟩ : Fin n) =
      i.succAbove (hrIndex r η' (n - hrPartSize (r + 1) η n) hr y) := by
  let s := hrPartSize (r + 1) η n
  rcases Nat.eq_zero_or_pos s with hs0 | hspos
  · have hs0' : hrPartSize (r + 1) η n = 0 := hs0
    have hs'0 : hrPartSize r η' (n - hrPartSize (r + 1) η n) = 0 := hs'.trans hs0'
    rw [hrIndex_last (Or.inl hs0'), hrIndex_last (Or.inl hs'0)]
    apply Fin.ext
    rw [Fin.succAbove]
    have hnot_lt : ¬ (⟨r - 1, by omega⟩ : Fin r).castSucc < i := by
      change ¬ r - 1 < i.val
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt]
    change r = (r - 1) + 1
    omega
  · have hspos' : 0 < hrPartSize (r + 1) η n := hspos
    have hs'_ne : hrPartSize r η' (n - hrPartSize (r + 1) η n) ≠ 0 := by
      rw [hs']
      exact hspos'.ne'
    by_cases hy_last : y.val < (r - 1) * hrPartSize (r + 1) η n
    · have hy_last' : y.val < (r - 1) * hrPartSize r η' (n - hrPartSize (r + 1) η n) := by
        rwa [hs']
      rw [hrIndex_of_lt hs'_ne hy_last']
      by_cases hy_i : y.val < i.val * hrPartSize (r + 1) η n
      · have hle : i.val * s ≤ r * s := Nat.mul_le_mul_right s (by omega)
        have hlt_r : (if y.val < i.val * hrPartSize (r + 1) η n then y.val
            else y.val + hrPartSize (r + 1) η n) < (r + 1 - 1) * hrPartSize (r + 1) η n := by
          change (if y.val < i.val * s then y.val else y.val + s) < (r + 1 - 1) * s
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_i h, Nat.add_sub_cancel]
          exact hy_i.trans_le hle
        rw [hrIndex_of_lt hspos'.ne' hlt_r]
        have hq_lt' : (⟨y.val / hrPartSize r η' (n - hrPartSize (r + 1) η n),
            (Nat.div_lt_of_lt_mul (mul_comm (r - 1) _ ▸ hy_last')).trans_le
              (Nat.sub_le r 1)⟩ : Fin r).castSucc < i := by
          change y.val / hrPartSize r η' (n - hrPartSize (r + 1) η n) < i.val
          rw [hs']
          exact (Nat.div_lt_iff_lt_mul hspos).mpr hy_i
        apply Fin.ext
        rw [Fin.succAbove, ite_eq_left_iff.mpr fun h ↦ absurd hq_lt' h]
        change (if y.val < i.val * s then y.val else y.val + s) / s =
          y.val / hrPartSize r η' (n - hrPartSize (r + 1) η n)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_i h, hs']
      · have hy_ge : i.val * s ≤ y.val := Nat.le_of_not_lt hy_i
        have hlt_r : (if y.val < i.val * hrPartSize (r + 1) η n then y.val
            else y.val + hrPartSize (r + 1) η n) < (r + 1 - 1) * hrPartSize (r + 1) η n := by
          change (if y.val < i.val * s then y.val else y.val + s) < (r + 1 - 1) * s
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_i, Nat.add_sub_cancel]
          calc y.val + s < (r - 1) * s + s := Nat.add_lt_add_right hy_last s
            _ = r * s := by rw [← Nat.succ_mul]; congr 1; omega
        rw [hrIndex_of_lt hspos'.ne' hlt_r]
        have hnot_lt : ¬ (⟨y.val / hrPartSize r η' (n - hrPartSize (r + 1) η n),
            (Nat.div_lt_of_lt_mul (mul_comm (r - 1) _ ▸ hy_last')).trans_le
              (Nat.sub_le r 1)⟩ : Fin r).castSucc < i := by
          change ¬ y.val / hrPartSize r η' (n - hrPartSize (r + 1) η n) < i.val
          rw [hs']
          exact Nat.not_lt.mpr ((Nat.le_div_iff_mul_le hspos').mpr hy_ge)
        apply Fin.ext
        rw [Fin.succAbove, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt]
        change (if y.val < i.val * s then y.val else y.val + s) / s =
          y.val / hrPartSize r η' (n - hrPartSize (r + 1) η n) + 1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_i, hs']
        exact Nat.add_div_right y.val hspos
    · have hy_ge : (r - 1) * s ≤ y.val := Nat.le_of_not_lt hy_last
      have hy_ge' : (r - 1) * hrPartSize r η' (n - hrPartSize (r + 1) η n) ≤ y.val := by
        rwa [hs']
      have hnot_i : ¬ y.val < i.val * s := by
        have hle : i.val * s ≤ (r - 1) * s := Nat.mul_le_mul_right s (by omega)
        omega
      have hge_r : (r + 1 - 1) * hrPartSize (r + 1) η n ≤
          if y.val < i.val * hrPartSize (r + 1) η n then y.val
          else y.val + hrPartSize (r + 1) η n := by
        change (r + 1 - 1) * s ≤ if y.val < i.val * s then y.val else y.val + s
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_i, Nat.add_sub_cancel]
        calc r * s = (r - 1) * s + s := by rw [← Nat.succ_mul]; congr 1; omega
          _ ≤ y.val + s := Nat.add_le_add_right hy_ge s
      rw [hrIndex_last (Or.inr hge_r), hrIndex_last (Or.inr hy_ge')]
      have hnot_lt : ¬ (⟨r - 1, by omega⟩ : Fin r).castSucc < i := by
        change ¬ r - 1 < i.val
        omega
      apply Fin.ext
      rw [Fin.succAbove, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt]
      change r = (r - 1) + 1
      omega

private lemma delete_part_isIso_aux {k r p : ℕ} {η η' : ℝ} {n : ℕ} (hr : 1 ≤ r)
    {i : Fin (r + 1)} (hi : i.val < r)
    (hs' : hrPartSize r η' (n - hrPartSize (r + 1) η n) = hrPartSize (r + 1) η n)
    (hm : n - hrPartSize (r + 1) η n - (r - 1) * hrPartSize r η' (n - hrPartSize (r + 1) η n) =
      n - (r + 1 - 1) * hrPartSize (r + 1) η n)
    (hmul_lt : (r + 1) * hrPartSize (r + 1) η n < n) :
    (restrictToFinset (hrFpHypergraph k (r + 1) p η n (by omega))
      (univ \ hrPart (r + 1) η n (by omega) i)).IsIso
      (hrFpHypergraph k r p η' (n - hrPartSize (r + 1) η n) hr) := by
  set s := hrPartSize (r + 1) η n
  set n' := n - s
  set U := (univ : Finset (Fin n)) \ hrPart (r + 1) η n (by omega) i
  have hpart_i : ∀ u : Fin n, u ∈ hrPart (r + 1) η n (by omega) i ↔
      i.val * s ≤ u.val ∧ u.val < (i.val + 1) * s :=
    fun u ↦ mem_hrPart_of_lt_iff (r := r + 1) (by omega)
  let gap : Fin n' → Fin n := fun y ↦
    ⟨if y.val < i.val * s then y.val else y.val + s, by
      split_ifs <;> have := y.isLt <;> omega⟩
  have hgap_mem : ∀ y : Fin n', gap y ∈ U := fun y ↦ by
    simp only [U, mem_sdiff, mem_univ, true_and, mem_hrPart_iff]
    change hrIndex (r + 1) η n (by omega) (gap y) ≠ i
    rw [hrIndex_gap_eq hr hi hs' y]
    exact Fin.succAbove_ne i _
  have hinv_lt : ∀ u ∈ U, (if u.val < i.val * s then u.val else u.val - s) < n' := by
    intro u hu
    rcases mem_sdiff.mp hu with ⟨_, hu_not⟩
    rw [hpart_i u] at hu_not
    split_ifs with hlt
    · have hle_n' : i.val * s ≤ n' := by
        have hmul : (i.val + 1) * s < n :=
          ((Nat.mul_le_mul_right s (by omega : i.val + 1 ≤ r + 1))).trans_lt hmul_lt
        have : (i.val + 1) * s = i.val * s + s := Nat.add_one_mul _ _
        omega
      exact hlt.trans_le hle_n'
    · have hu_ge : (i.val + 1) * s ≤ u.val := by omega
      have hs_le : s ≤ u.val := (Nat.le_mul_of_pos_left s (by omega)).trans hu_ge
      have := u.isLt; omega
  let ψ : Fin n' ≃ ↥U :=
    { toFun := fun y ↦ ⟨gap y, hgap_mem y⟩
      invFun := fun u ↦ ⟨if u.val.val < i.val * s then u.val.val else u.val.val - s,
        hinv_lt u.val u.2⟩
      left_inv := fun y ↦ Fin.ext (by
        change (if (gap y).val < i.val * s then (gap y).val else (gap y).val - s) = y.val
        dsimp only [gap]; split_ifs <;> omega)
      right_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (Fin.ext (by
        rcases mem_sdiff.mp hu with ⟨_, hu_not⟩
        rw [hpart_i u] at hu_not; dsimp only [gap]
        by_cases hu_lt : u.val < i.val * s
        · split_ifs; omega
        · have hu_ge : (i.val + 1) * s ≤ u.val := by omega
          have hadd : (i.val + 1) * s = i.val * s + s := Nat.add_one_mul _ _
          split_ifs <;> omega)) }
  refine IsIso.symm (isIso_iff.mpr ⟨⟨ψ, fun e he ↦ ?_⟩⟩)
  have hmap_val : (e.map ψ.toEmbedding).image Subtype.val = e.image gap := by
    rw [map_eq_image, image_image]; rfl
  have hgap_inj : Function.Injective gap := fun _ _ hEq ↦ ψ.injective (Subtype.ext hEq)
  rw [mem_edges_hrFpHypergraph_iff, mem_edges_restrictToFinset_iff,
    mem_edges_hrFpHypergraph_iff, hmap_val, card_image_of_injective _ hgap_inj, he]
  have hcross_iff :
      (∀ j : Fin r, ¬ e ⊆ hrPart r η' n' hr j) ↔
        (∀ a : Fin (r + 1), ¬ e.image gap ⊆ hrPart (r + 1) η n (by omega) a) := by
    have hmem_succ : ∀ (j : Fin r) (y : Fin n'),
        gap y ∈ hrPart (r + 1) η n (by omega) (i.succAbove j) ↔ y ∈ hrPart r η' n' hr j := by
      intro j y
      rw [mem_hrPart_iff, mem_hrPart_iff, hrIndex_gap_eq hr hi hs' y,
        (Fin.succAbove_right_injective (p := i)).eq_iff]
    constructor
    · intro h j hsub
      rcases eq_or_ne j i with rfl | hji
      · by_cases he_ne : e.Nonempty
        · rcases he_ne with ⟨y, hy⟩
          exact (mem_sdiff.mp (hgap_mem y)).2 (hsub (mem_image_of_mem gap hy))
        · rw [not_nonempty_iff_eq_empty] at he_ne; subst he_ne
          exact h ⟨0, hr⟩ (empty_subset _)
      · obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hji
        exact h j₀ fun y hy ↦ (hmem_succ j₀ y).mp (hsub (mem_image_of_mem gap hy))
    · intro h j₀ hsub
      refine h (i.succAbove j₀) fun v hv ↦ ?_
      rcases mem_image.mp hv with ⟨y, hy, rfl⟩
      exact (hmem_succ j₀ y).mpr (hsub hy)
  have htype2_iff :
      (∃ E ∈ (fpHypergraph k p (n' - (r - 1) * hrPartSize r η' n')).edges,
        E.image (fun x : Fin (n' - (r - 1) * hrPartSize r η' n') ↦
          (⟨(r - 1) * hrPartSize r η' n' + x.val, by have := x.isLt; omega⟩ : Fin n')) = e) ↔
      (∃ E ∈ (fpHypergraph k p (n - (r + 1 - 1) * hrPartSize (r + 1) η n)).edges,
        E.image (fun x : Fin (n - (r + 1 - 1) * hrPartSize (r + 1) η n) ↦
          (⟨(r + 1 - 1) * hrPartSize (r + 1) η n + x.val, by have := x.isLt; omega⟩ : Fin n)) =
          e.image gap) := by
    refine exists_fpHypergraph_image_congr hm _ _ gap (fun x ↦ Fin.ext (by
      change (if (r - 1) * hrPartSize r η' n' + x.val < i.val * s then
        (r - 1) * hrPartSize r η' n' + x.val else
        (r - 1) * hrPartSize r η' n' + x.val + s) = (r + 1 - 1) * s + (Fin.cast hm x).val
      have hadd_eq : (r - 1) * hrPartSize r η' n' + x.val = (r - 1) * s + x.val :=
        congrArg (· + x.val) (congrArg ((r - 1) * ·) hs')
      rw [hadd_eq, Fin.val_cast]
      split_ifs with hlt
      · have hle : i.val * s ≤ (r - 1) * s := Nat.mul_le_mul_right s (by omega)
        omega
      · rw [Nat.add_sub_cancel]
        have hr1 : (r - 1) * s + s = r * s := by rw [← Nat.succ_mul]; congr 1; omega
        omega)) hgap_inj e
  exact ⟨fun ⟨_, h⟩ ↦ ⟨rfl, h.elim (fun h1 ↦ Or.inl (hcross_iff.mp h1))
      (fun h2 ↦ Or.inr (htype2_iff.mp h2))⟩,
    fun ⟨_, h⟩ ↦ ⟨rfl, h.elim (fun h1 ↦ Or.inl (hcross_iff.mpr h1))
      (fun h2 ↦ Or.inr (htype2_iff.mpr h2))⟩⟩

/-- Deleting any earlier part `V_i` (`i.val < r`) from `H^{r+1}_{𝔽_p}(η, n)` yields a
hypergraph isomorphic to `H^r_{𝔽_p}(η', n')` where `s = hrPartSize (r + 1) η n`, `n' = n - s`,
and `η' = 1 - r * s / n'`. -/
theorem delete_part_hrFpHypergraph_isIso {k r p : ℕ} {η : ℝ} {n : ℕ} (hr : 1 ≤ r)
    {i : Fin (r + 1)} (hi : i.val < r) (hη : 0 < η) (hn : 1 ≤ n) :
    let s := hrPartSize (r + 1) η n
    let n' := n - s
    let η' := 1 - ((r : ℝ) * (s : ℝ)) / (n' : ℝ)
    0 < η' ∧ η' ≤ 1 ∧ n' - (r - 1) * hrPartSize r η' n' = n - r * s ∧
      (restrictToFinset (hrFpHypergraph k (r + 1) p η n (by omega))
        (univ \ hrPart (r + 1) η n (by omega) i)).IsIso
        (hrFpHypergraph k r p η' n' hr) := by
  intro s n' η'
  have hmul_lt : (r + 1) * s < n := hrPartSize_mul_lt (by omega) hη hn
  have hrs_lt : r * s < n' := by
    have hadd : r * s + s = (r + 1) * s := (Nat.succ_mul r s).symm
    omega
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac_lt : ((r : ℝ) * (s : ℝ)) / (n' : ℝ) < 1 :=
    (div_lt_one hn'_pos).mpr (by exact_mod_cast hrs_lt)
  have hη'_pos : 0 < η' := sub_pos.mpr hfrac_lt
  have hη'_le : η' ≤ 1 := sub_le_self 1 (by positivity)
  have hs' : hrPartSize r η' n' = s := by
    rw [hrPartSize_def]
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have hval : (1 - η') * (n' : ℝ) / (r : ℝ) = (s : ℝ) := by
      dsimp only [η']; field_simp [hn'_pos.ne', hr0]; ring
    rw [hval, Nat.floor_natCast]
  have hm_eq : n' - (r - 1) * hrPartSize r η' n' = n - r * s := by
    rw [hs']; have hadd : (r - 1) * s + s = r * s := by rw [← Nat.succ_mul]; congr 1; omega
    dsimp only [n']; omega
  refine ⟨hη'_pos, hη'_le, hm_eq,
    delete_part_isIso_aux hr hi hs' (by rw [hm_eq, Nat.add_sub_cancel]) hmul_lt⟩

end RestrictionIsos

/-! ### Minimum codegree lower bound for `H^r_{𝔽_p}(η, n)` -/

section MinCodegreeBound

/-- For `k ≥ 3`, `r ≥ 1`, prime `p > k`, `s ≥ k`, and parameters `η = 1 / (4 * r * p)` and
`n = 4 * r ^ 2 * p ^ 2 * s`, we have `0 < η < 1`, `p ∣ |V_{r-1}|`, and
`((r - 1) / r + η / r) * n ≤ δ(H^r_{𝔽_p}(η, n))`. -/
theorem minCodegree_hrFpHypergraph_ge {k r p s : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hp_prime : Nat.Prime p) (hkp : k < p) (hs : k ≤ s) :
    let η : ℝ := 1 / (4 * (r : ℝ) * (p : ℝ))
    let n : ℕ := 4 * r ^ 2 * p ^ 2 * s
    (0 < η ∧ η < 1) ∧ p ∣ (n - (r - 1) * hrPartSize r η n) ∧
      (((r : ℝ) - 1) / (r : ℝ) + η / (r : ℝ)) * (n : ℝ) ≤
        (minCodegree (hrFpHypergraph k r p η n hr) : ℝ) := by
  intro η n
  have hp4 : 4 ≤ p := by omega
  have hs3 : 3 ≤ s := hk.trans hs
  have hr_posR : (0 : ℝ) < (r : ℝ) := by positivity
  have hp_posR : (0 : ℝ) < (p : ℝ) := by positivity
  have hden_gt : (1 : ℝ) < 4 * (r : ℝ) * (p : ℝ) := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have : (4 : ℝ) ≤ p := by exact_mod_cast hp4
    nlinarith
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 := div_lt_one (by positivity) |>.mpr hden_gt
  have h4rp1 : 1 ≤ 4 * r * p := Nat.mul_pos (Nat.mul_pos (by omega) hr) hp_prime.pos
  have hs_part_eq : hrPartSize r η n = p * s * (4 * r * p - 1) := by
    rw [hrPartSize_def]
    have hval : (1 - η) * (n : ℝ) / (r : ℝ) = ((p * s * (4 * r * p - 1) : ℕ) : ℝ) := by
      dsimp only [η, n]; push_cast [Nat.cast_sub h4rp1]; field_simp [hr_posR.ne', hp_posR.ne']
    rw [hval, Nat.floor_natCast]
  have hlast_eq : n - (r - 1) * hrPartSize r η n = p * s * (4 * r * p + r - 1) := by
    rw [hs_part_eq]
    have h4rpr : 1 ≤ 4 * r * p + r := by omega
    suffices h : p * s * (4 * r * p + r - 1) + (r - 1) * (p * s * (4 * r * p - 1)) = n by omega
    dsimp only [n]; zify [hr, h4rp1, h4rpr]; ring
  have hdvd : p ∣ (n - (r - 1) * hrPartSize r η n) :=
    hlast_eq ▸ dvd_mul_of_dvd_left (dvd_mul_right p s) _
  let M : ℕ := 4 * (r - 1) * r * p ^ 2 * s + p * s
  have hM_real : (((r : ℝ) - 1) / (r : ℝ) + η / (r : ℝ)) * (n : ℝ) = (M : ℝ) := by
    dsimp only [M, η, n]; push_cast [Nat.cast_sub hr]; field_simp [hr_posR.ne', hp_posR.ne']
  have hn_ge_k : k - 1 ≤ n := by
    have hpos4 : 0 < 4 * r ^ 2 * p ^ 2 := by positivity
    exact (by omega : k - 1 ≤ s).trans (Nat.le_mul_of_pos_left s hpos4)
  have hM_nat : M ≤ minCodegree (hrFpHypergraph k r p η n hr) := by
    have hcard : k - 1 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
    refine (le_minCodegree_iff hcard).mpr fun S hS ↦ ?_
    rw [← card_coneighborhood_eq_codegree (by omega) hS]
    let H := hrFpHypergraph k r p η n hr
    have hS_ne : S.Nonempty := card_pos.mp (by omega)
    by_cases hcross : ∀ i : Fin r, ¬ S ⊆ hrPart r η n hr i
    · have hsub : univ \ S ⊆ coneighborhood H S := fun w hw ↦ by
        have hwS : w ∉ S := (mem_sdiff.mp hw).2
        rw [mem_coneighborhood_iff, mem_edges_hrFpHypergraph_iff]
        refine ⟨by rw [card_insert_of_notMem hwS, hS]; omega,
          Or.inl fun i hsub' ↦ hcross i ((subset_insert w S).trans hsub')⟩
      have hcard_sdiff : #(univ \ S) = n - (k - 1) := by
        rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS]
      have hM_le_sdiff : M ≤ n - (k - 1) := by
        have hrp : 1 ≤ r * p := Nat.mul_pos hr hp_prime.pos
        have h4rp2 : 2 ≤ 4 * r * p := by rw [mul_assoc]; omega
        have hid : M + p * s * (4 * r * p - 1) = n := by dsimp only [M, n]; zify [hr, h4rp1]; ring
        have h1 : 1 ≤ p * (4 * r * p - 1) := Nat.mul_pos hp_prime.pos (by omega)
        have h2 : s ≤ s * (p * (4 * r * p - 1)) := Nat.le_mul_of_pos_right s h1
        have h3 : s * (p * (4 * r * p - 1)) = p * s * (4 * r * p - 1) := by ring
        omega
      exact hM_le_sdiff.trans (hcard_sdiff ▸ card_le_card hsub)
    · push Not at hcross
      rcases hcross with ⟨i, hi_sub⟩
      by_cases hi_lt : i.val < r - 1
      · have hsub : univ \ hrPart r η n hr i ⊆ coneighborhood H S := fun w hw ↦ by
          have hw_not : w ∉ hrPart r η n hr i := (mem_sdiff.mp hw).2
          rw [mem_coneighborhood_iff, mem_edges_hrFpHypergraph_iff]
          refine ⟨by rw [card_insert_of_notMem (fun hm ↦ hw_not (hi_sub hm)), hS]; omega,
            Or.inl fun j hsub' ↦ ?_⟩
          rcases eq_or_ne j i with rfl | hji
          · exact hw_not (hsub' (mem_insert_self w S))
          · rcases hS_ne with ⟨v, hv⟩
            exact (disjoint_left.mp (hrPart_disjoint hji) (hsub' (mem_insert_of_mem hv)))
              (hi_sub hv)
        have hcard_sdiff : #(univ \ hrPart r η n hr i) = n - hrPartSize r η n := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_hrPart_of_lt hη_pos.le hi_lt]
        have hM_eq_sdiff : M = n - hrPartSize r η n := by
          suffices h : M + hrPartSize r η n = n by omega
          rw [hs_part_eq]; dsimp only [M, n]; zify [hr, h4rp1]; ring
        exact hM_eq_sdiff.le.trans (hcard_sdiff ▸ card_le_card hsub)
      · have hi_eq : i = ⟨r - 1, by omega⟩ :=
          Fin.ext (show i.val = r - 1 by have := i.isLt; omega)
        set Vlast := hrPart r η n hr ⟨r - 1, by omega⟩
        have hi_sub' : S ⊆ Vlast := by dsimp only [Vlast]; rwa [← hi_eq]
        have hsub1 : univ \ Vlast ⊆ coneighborhood H S := fun w hw ↦ by
          have hw_not : w ∉ Vlast := (mem_sdiff.mp hw).2
          rw [mem_coneighborhood_iff, mem_edges_hrFpHypergraph_iff]
          refine ⟨by rw [card_insert_of_notMem (fun hm ↦ hw_not (hi_sub' hm)), hS]; omega,
            Or.inl fun j hsub' ↦ ?_⟩
          rcases eq_or_ne j ⟨r - 1, by omega⟩ with rfl | hji
          · exact hw_not (hsub' (mem_insert_self w S))
          · rcases hS_ne with ⟨v, hv⟩
            exact (disjoint_left.mp (hrPart_disjoint hji) (hsub' (mem_insert_of_mem hv)))
              (hi_sub' hv)
        have hdisj : Disjoint (univ \ Vlast) (coneighborhood H S ∩ Vlast) :=
          disjoint_left.mpr fun w hw1 hw2 ↦ (mem_sdiff.mp hw1).2 (mem_inter.mp hw2).2
        have hsum_le : #(univ \ Vlast) + #(coneighborhood H S ∩ Vlast) ≤
            #(coneighborhood H S) := by
          rw [← card_union_of_disjoint hdisj]
          exact card_le_card (union_subset hsub1 inter_subset_left)
        have hcard1 : #(univ \ Vlast) = (r - 1) * hrPartSize r η n := by
          have hmul_le : (r - 1) * hrPartSize r η n ≤ n := sub_mul_hrPartSize_nonneg hη_pos.le
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_hrPart_last hη_pos.le]
          omega
        let S₀ : Finset ↥Vlast := S.subtype (· ∈ Vlast)
        have hS₀_img : S₀.image Subtype.val = S := by
          ext x; simp only [S₀, mem_image, mem_subtype, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hi_sub' hx, hx⟩⟩
        have hS₀_card : #S₀ = k - 1 := by
          have hc := card_image_of_injective S₀ Subtype.val_injective
          rw [hS₀_img, hS] at hc; exact hc.symm
        have hcon_eq : #(coneighborhood H S ∩ Vlast) = (restrictToFinset H Vlast).codegree S₀ := by
          rw [← hS₀_img]; exact (coneighborhood_restrictToFinset_card (by omega) hS₀_card).symm
        rcases isIso_iff.mp (restrict_last_hrFpHypergraph_isIso (k := k) (p := p) hη_pos.le)
          with ⟨φ⟩
        have hS₀_φ_card : #(S₀.image φ) = k - 1 := by
          rw [card_image_of_injective _ (EquivLike.injective φ), hS₀_card]
        have hcodeg_ge : (n - (r - 1) * hrPartSize r η n) / p - (k - 2) ≤
            #(coneighborhood H S ∩ Vlast) := by
          rw [hcon_eq, show (restrictToFinset H Vlast).codegree S₀ =
            (fpHypergraph k p (n - (r - 1) * hrPartSize r η n)).codegree (S₀.image φ) from
              (iso_codegree_eq φ S₀).symm]
          exact (le_minCodegree_fpHypergraph hk hp_prime hkp hdvd).trans
            (minCodegree_le_codegree hS₀_φ_card)
        have hM_le_sum : M ≤ (r - 1) * hrPartSize r η n +
            ((n - (r - 1) * hrPartSize r η n) / p - (k - 2)) := by
          have hdiv_eq : (n - (r - 1) * hrPartSize r η n) / p = s * (4 * r * p + r - 1) := by
            rw [hlast_eq, mul_assoc, Nat.mul_div_cancel_left _ hp_prime.pos]
          rw [hdiv_eq, hs_part_eq]
          have h4rpr : 1 ≤ 4 * r * p + r := by omega
          have hk2_le : k - 2 ≤ s * (4 * r * p + r - 1) :=
            (by omega : k - 2 ≤ s).trans (Nat.le_mul_of_pos_right s (by omega))
          have hident : (r - 1) * (p * s * (4 * r * p - 1)) + s * (4 * r * p + r - 1) =
              M + (3 * r * p * s + (r - 1) * s) := by
            dsimp only [M]; zify [hr, h4rp1, h4rpr]; ring
          have hpos3rp : 0 < 3 * r * p := Nat.mul_pos (Nat.mul_pos (by omega) hr) hp_prime.pos
          have hk_le : k - 2 ≤ 3 * r * p * s + (r - 1) * s :=
            ((by omega : k - 2 ≤ s).trans (Nat.le_mul_of_pos_left s hpos3rp)).trans
              (Nat.le_add_right _ _)
          omega
        exact hM_le_sum.trans ((add_le_add hcard1.symm.le hcodeg_ge).trans hsum_le)
  refine ⟨⟨hη_pos, hη_lt⟩, hdvd, ?_⟩
  rw [hM_real]
  exact_mod_cast hM_nat

end MinCodegreeBound

end Papers.arxiv_2502_13485
