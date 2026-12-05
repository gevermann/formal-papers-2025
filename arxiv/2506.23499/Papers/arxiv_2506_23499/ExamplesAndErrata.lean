module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boris Y. Rubinstein, "Unbounded knapsack problem and double partitions", arXiv:2506.23499 (v1),
https://arxiv.org/abs/2506.23499v1. Original paper copyright (c) 2025 Boris Y. Rubinstein,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2506_23499.IntervalAnalysis

import Mathlib.Tactic.FinCases

/-!
# Figure 1 Intended-Domain Witness and Compiled-Source Discrepancy Counterexamples

Concrete verification of the paper's motivating example (Figure 1 of Rubinstein,
`arXiv:2506.23499v1`, `KnapsackV1.tex` lines 422–440) and compiling Lean counterexamples on
genuine UKP instances satisfying all standing hypotheses for all 6 compiled-TeX discrepancies
documented in `README.md#formalization-notes`.

## Main declarations

- **Figure 1 intended-domain witness**:
  `Papers.arxiv_2506_23499.fig1W`, `Papers.arxiv_2506_23499.fig1V`,
  `Papers.arxiv_2506_23499.fig1_hypotheses`, `Papers.arxiv_2506_23499.fig1_elimWeights`,
  `Papers.arxiv_2506_23499.fig1_optValue_W5`,
  `Papers.arxiv_2506_23499.fig1_green_chamber_W16_V6`,
  `Papers.arxiv_2506_23499.fig1_blue_chamber_W16_V1`.
- **Six compiled-source discrepancy counterexamples**:
  `Papers.arxiv_2506_23499.erratum6W`, `Papers.arxiv_2506_23499.erratum6V`,
  `Papers.arxiv_2506_23499.erratum_normal_cross_product_ne_one` (line 341 `\eqref{n_j}`),
  `Papers.arxiv_2506_23499.erratum_term_positivity_and_strict_target` (lines 443–444, 458),
  `Papers.arxiv_2506_23499.erratum_term_m_sub_two_shift` (line 456),
  `Papers.arxiv_2506_23499.erratum_interval_start_and_nonempty` (lines 420, 470–471),
  `Papers.arxiv_2506_23499.erratum_partial_sum_frozen_index` (line 476 `\eqref{Wpartial}`),
  `Papers.arxiv_2506_23499.erratum_subinterval_m_sub_two_pruning` (lines 496–497).

## Source correspondence

- `KnapsackV1.tex` (`arXiv:2506.23499v1`):
  - Figure 1 (`\label{fig1}`, lines 422–440): `fig1W`, `fig1V`, `fig1_hypotheses`,
    `fig1_elimWeights`, `fig1_optValue_W5`, `fig1_green_chamber_W16_V6`,
    `fig1_blue_chamber_W16_V1`.
  - Section 2 (`\eqref{n_j}`, line 341): `erratum_normal_cross_product_ne_one`.
  - Section 3.1 (lines 443–444, 456, 458): `erratum_term_positivity_and_strict_target`,
    `erratum_term_m_sub_two_shift`.
  - Section 3.2 (lines 420, 470–471, 476 `\eqref{Wpartial}`, 496–497):
    `erratum_interval_start_and_nonempty`, `erratum_partial_sum_frozen_index`, `erratum6W`,
    `erratum6V`, `erratum_subinterval_m_sub_two_pruning`.

## Formalization Notes

All 6 compiled-source statement discrepancies are formalized below as compiling Lean
counterexamples on genuine UKP instances satisfying `hw`, `hv`, `hcop`, and `hratio`, and
cataloged in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_23499

open PaperLib.Combinatorics Finset

section Helpers

private lemma scalarPartitionCount_fin3_eq_filter_card (d0 d1 d2 : ℕ)
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (n : ℕ) :
    scalarPartitionCount (![d0, d1, d2] : Fin 3 → ℕ) (n : ℤ) =
      #(((Finset.range (n / d1 + 1)) ×ˢ (Finset.range (n / d2 + 1))).filter
        fun p ↦ p.1 * d1 + p.2 * d2 ≤ n ∧ d0 ∣ n - (p.1 * d1 + p.2 * d2)) := by
  have hd : ∀ i : Fin 3, 0 < (![d0, d1, d2] : Fin 3 → ℕ) i := by
    intro i; fin_cases i <;> dsimp <;> first | exact hd0 | exact hd1 | exact hd2
  have hsum : ∀ e : Fin 3 →₀ ℕ,
      Finsupp.weight (![d0, d1, d2] : Fin 3 → ℕ) e = e 0 * d0 + e 1 * d1 + e 2 * d2 := by
    intro e
    simp [Finsupp.weight_eq_sum, Fin.sum_univ_three, add_assoc]
  rw [scalarPartitionCount_natCast hd n, ← Nat.card_eq_finsetCard]
  let S := ((Finset.range (n / d1 + 1)) ×ˢ (Finset.range (n / d2 + 1))).filter
    fun p ↦ p.1 * d1 + p.2 * d2 ≤ n ∧ d0 ∣ n - (p.1 * d1 + p.2 * d2)
  refine Nat.card_congr (α := {e : Fin 3 →₀ ℕ // Finsupp.weight ![d0, d1, d2] e = n})
    (β := S)
    { toFun := fun ⟨e, he⟩ ↦ ⟨(e 1, e 2), by
        have h := hsum e ▸ he
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd1).mpr (by dsimp only; omega)))
        · exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd2).mpr (by dsimp only; omega)))
        · dsimp only; omega
        · refine ⟨e 0, ?_⟩
          have hsub : n - (e 1 * d1 + e 2 * d2) = e 0 * d0 := by omega
          dsimp only
          rw [hsub, mul_comm]⟩
      invFun := fun p ↦
        ⟨Finsupp.equivFunOnFinite.symm ![(n - (p.1.1 * d1 + p.1.2 * d2)) / d0, p.1.1, p.1.2], by
          have hp := (Finset.mem_filter.mp p.2).2
          rw [hsum]
          have h0 : (Finsupp.equivFunOnFinite.symm
              ![(n - (p.1.1 * d1 + p.1.2 * d2)) / d0, p.1.1, p.1.2]) 0 =
              (n - (p.1.1 * d1 + p.1.2 * d2)) / d0 := by simp
          have h1 : (Finsupp.equivFunOnFinite.symm
              ![(n - (p.1.1 * d1 + p.1.2 * d2)) / d0, p.1.1, p.1.2]) 1 = p.1.1 := by simp
          have h2 : (Finsupp.equivFunOnFinite.symm
              ![(n - (p.1.1 * d1 + p.1.2 * d2)) / d0, p.1.1, p.1.2]) 2 = p.1.2 := by simp
          rw [h0, h1, h2]
          have hmul : (n - (p.1.1 * d1 + p.1.2 * d2)) / d0 * d0 = n - (p.1.1 * d1 + p.1.2 * d2) :=
            Nat.div_mul_cancel hp.2
          rw [add_assoc, hmul, Nat.sub_add_cancel hp.1]⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        have h := hsum e ▸ he
        refine Subtype.ext <| Finsupp.ext fun i ↦ ?_
        fin_cases i
        · have hsub : n - (e 1 * d1 + e 2 * d2) = e 0 * d0 := by omega
          simp [hsub, Nat.mul_div_cancel _ hd0]
        · simp
        · simp
      right_inv := fun ⟨⟨b, c⟩, _⟩ ↦ Subtype.ext <| Prod.ext (by simp) (by simp) }

private lemma cayleyTerm_fin3_eq_scalar {w v : Fin 3 → ℕ}
    (hw : ∀ i : Fin 3, 0 < w i) (hratio : StrictMono (ukpRatio w v))
    (W V : ℤ) (j : Fin 4) (e : Fin 3 ≃ {i : Fin 4 // i ≠ j})
    (d' : Fin 3 → ℕ)
    (hd' : ∀ k : Fin 3, d' k = (ukpElimWeights w v j (e k)).natAbs) :
    ukpCayleyTerm w v W V j =
      (-1 : ℤ) ^ (3 - (j : ℕ)) *
        (scalarPartitionCount d' (ukpTarget w v W V j + ukpTailShift w v j) : ℤ) := by
  rw [(ukpCayleyTerm_eq_alternating_tail hw hratio W V j).1]
  congr 2
  exact scalarPartitionCount_congr_equiv e.symm
    (d := fun i ↦ (ukpElimWeights w v j i).natAbs) (d' := d')
    (fun i ↦ by rw [hd' (e.symm i), e.apply_symm_apply]) _

private lemma ukp_strictMono_of_step {m : ℕ} {w v : Fin m → ℕ}
    (hstep : ∀ i : Fin m, ukpRatio w v i.castSucc < ukpRatio w v i.succ) :
    StrictMono (ukpRatio w v) :=
  Fin.strictMono_iff_lt_succ.mpr hstep

private def fin4Equiv3 : Fin 3 ≃ {i : Fin 4 // i ≠ 3} where
  toFun := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  invFun i := ⟨i.1.1, by have h := Fin.val_ne_of_ne i.2; have := i.1.isLt; omega⟩
  left_inv k := by fin_cases k <;> rfl
  right_inv i := by rcases i with ⟨i, hi⟩; fin_cases i <;> first | rfl | exact absurd rfl hi

private def fin4Equiv2 : Fin 3 ≃ {i : Fin 4 // i ≠ 2} where
  toFun := ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩]
  invFun i := if h : i.1.1 < 2 then ⟨i.1.1, by omega⟩ else 2
  left_inv k := by fin_cases k <;> rfl
  right_inv i := by rcases i with ⟨i, hi⟩; fin_cases i <;> first | rfl | exact absurd rfl hi

private def fin4Equiv1 : Fin 3 ≃ {i : Fin 4 // i ≠ 1} where
  toFun := ![⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  invFun i := if i.1.1 = 0 then 0 else if i.1.1 = 2 then 1 else 2
  left_inv k := by fin_cases k <;> rfl
  right_inv i := by rcases i with ⟨i, hi⟩; fin_cases i <;> first | rfl | exact absurd rfl hi

end Helpers

section FigureOne

/-- Figure 1 item weights `(w₁, w₂, w₃) = (4, 7, 5)` (`KnapsackV1.tex`, lines 427–428). -/
@[expose] def fig1W : Fin 3 → ℕ := ![4, 7, 5]

/-- Definitional unfolding of `Papers.arxiv_2506_23499.fig1W`. -/
theorem fig1W_def : fig1W = ![4, 7, 5] := rfl

/-- Figure 1 item values `(v₁, v₂, v₃) = (1, 3, 3)` (`KnapsackV1.tex`, lines 427–428). -/
@[expose] def fig1V : Fin 3 → ℕ := ![1, 3, 3]

/-- Definitional unfolding of `Papers.arxiv_2506_23499.fig1V`. -/
theorem fig1V_def : fig1V = ![1, 3, 3] := rfl

/-- Figure 1 satisfies every standing UKP assumption: positive weights, positive values,
pairwise coprime column entries, and strictly increasing value-to-weight ratios
`0 < 1/4 < 3/7 < 3/5`. -/
theorem fig1_hypotheses :
    (∀ i : Fin 3, 0 < fig1W i) ∧
      (∀ i : Fin 3, 0 < fig1V i) ∧
      (∀ i : Fin 3, Nat.Coprime (fig1W i) (fig1V i)) ∧
      StrictMono (ukpRatio fig1W fig1V) := by
  have hw : ∀ i : Fin 3, 0 < fig1W i := by intro i; fin_cases i <;> decide
  have hv : ∀ i : Fin 3, 0 < fig1V i := by intro i; fin_cases i <;> decide
  have hcop : ∀ i : Fin 3, Nat.Coprime (fig1W i) (fig1V i) := by
    intro i; fin_cases i <;> decide
  have hratio : StrictMono (ukpRatio fig1W fig1V) := by
    refine ukp_strictMono_of_step ?_
    intro i
    fin_cases i <;>
      · simp only [ukpRatio_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
        norm_num
  exact ⟨hw, hv, hcop, hratio⟩

/-- Exact Cayley eliminated generator weights `d_{j,i}` for Figure 1:
- row 3: `(3, 7, 6)`,
- row 2: `(3, 5, -6)`,
- row 1: `(1, -5, -7)`,
- row 0: `(-1, -3, -3)`. -/
theorem fig1_elimWeights :
    (ukpElimWeights fig1W fig1V 3 ⟨0, by decide⟩ = 3 ∧
      ukpElimWeights fig1W fig1V 3 ⟨1, by decide⟩ = 7 ∧
      ukpElimWeights fig1W fig1V 3 ⟨2, by decide⟩ = 6) ∧
    (ukpElimWeights fig1W fig1V 2 ⟨0, by decide⟩ = 3 ∧
      ukpElimWeights fig1W fig1V 2 ⟨1, by decide⟩ = 5 ∧
      ukpElimWeights fig1W fig1V 2 ⟨3, by decide⟩ = -6) ∧
    (ukpElimWeights fig1W fig1V 1 ⟨0, by decide⟩ = 1 ∧
      ukpElimWeights fig1W fig1V 1 ⟨2, by decide⟩ = -5 ∧
      ukpElimWeights fig1W fig1V 1 ⟨3, by decide⟩ = -7) ∧
    (ukpElimWeights fig1W fig1V 0 ⟨1, by decide⟩ = -1 ∧
      ukpElimWeights fig1W fig1V 0 ⟨2, by decide⟩ = -3 ∧
      ukpElimWeights fig1W fig1V 0 ⟨3, by decide⟩ = -3) := by
  simp only [ukpElimWeights_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
  decide

private lemma fig1_hd3 : ∀ k : Fin 3,
    (![3, 7, 6] : Fin 3 → ℕ) k = (ukpElimWeights fig1W fig1V 3 (fin4Equiv3 k)).natAbs := by
  intro k; fin_cases k <;> simp [fin4Equiv3, ukpElimWeights_def, ukpWeights_def, ukpValues_def,
    fig1W_def, fig1V_def]

private lemma fig1_hd2 : ∀ k : Fin 3,
    (![3, 5, 6] : Fin 3 → ℕ) k = (ukpElimWeights fig1W fig1V 2 (fin4Equiv2 k)).natAbs := by
  intro k; fin_cases k <;> simp [fin4Equiv2, ukpElimWeights_def, ukpWeights_def, ukpValues_def,
    fig1W_def, fig1V_def]

private lemma fig1_hd1 : ∀ k : Fin 3,
    (![1, 5, 7] : Fin 3 → ℕ) k = (ukpElimWeights fig1W fig1V 1 (fin4Equiv1 k)).natAbs := by
  intro k; fin_cases k <;> simp [fin4Equiv1, ukpElimWeights_def, ukpWeights_def, ukpValues_def,
    fig1W_def, fig1V_def]

private lemma fig1_pos3 : ∀ k : Fin 3, 0 < (![3, 7, 6] : Fin 3 → ℕ) k := by
  intro k; fin_cases k <;> decide

private lemma fig1_pos2 : ∀ k : Fin 3, 0 < (![3, 5, 6] : Fin 3 → ℕ) k := by
  intro k; fin_cases k <;> decide

private lemma fig1_pos1 : ∀ k : Fin 3, 0 < (![1, 5, 7] : Fin 3 → ℕ) k := by
  intro k; fin_cases k <;> decide

/-- Figure 1 red-chamber witness at `W = 5`: bounds are `(0, 1, 2, 3)`, `W_3(5, 3) = 1`,
`doublePartitionCount = 1`, and `ukpOptValue fig1W fig1V 5 = 3` (matching `x = (0, 0, 0, 1)`). -/
theorem fig1_optValue_W5 :
    (ukpBound fig1W fig1V 5 0 = 0 ∧ ukpBound fig1W fig1V 5 1 = 1 ∧
      ukpBound fig1W fig1V 5 2 = 2 ∧ ukpBound fig1W fig1V 5 3 = 3) ∧
      ukpCayleyTerm fig1W fig1V 5 3 3 = 1 ∧
      doublePartitionCount (ukpWeights fig1W) (fun i ↦ (ukpValues fig1V i : ℤ)) 5 3 = 1 ∧
      ukpOptValue fig1W fig1V 5 = 3 := by
  have ⟨hw, _, hcop, hratio⟩ := fig1_hypotheses
  have hb : ukpBound fig1W fig1V 5 0 = 0 ∧ ukpBound fig1W fig1V 5 1 = 1 ∧
      ukpBound fig1W fig1V 5 2 = 2 ∧ ukpBound fig1W fig1V 5 3 = 3 := by
    simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    decide
  have hw3 : ukpCayleyTerm fig1W fig1V 5 3 3 = 1 := by
    rw [cayleyTerm_fin3_eq_scalar hw hratio 5 3 3 fin4Equiv3 ![3, 7, 6] fig1_hd3]
    have ht : ukpTarget fig1W fig1V 5 3 3 + ukpTailShift fig1W fig1V 3 = 0 := by
      rw [show (3 : Fin 4) = Fin.last 3 from rfl, ukpTailShift_last, add_zero, ukpTarget_def]
      simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [ht, scalarPartitionCount_zero fig1_pos3]
    norm_num
  have hdbl :
      doublePartitionCount (ukpWeights fig1W) (fun i ↦ (ukpValues fig1V i : ℤ)) 5 3 = 1 := by
    have hps := (ukp_partial_sum_of_ukpBound_lt hw hcop hratio 5 3 (j := 2)
      (by change ukpBound fig1W fig1V 5 2 < 3; omega)).1
    rw [ukpPartialSum_def] at hps
    simp only [Nat.cast_ofNat] at hps
    have hfilt : univ.filter (fun k : Fin 4 ↦ (2 : Fin 3).succ ≤ k) = {3} := by
      ext k; fin_cases k <;> decide
    rw [hfilt, Finset.sum_singleton, hw3] at hps
    omega
  have hopt : ukpOptValue fig1W fig1V 5 = 3 := by
    have hle := (ukpOptValue_le_ukpBound_last hw hratio 5).1
    have hge : 3 ≤ ukpOptValue fig1W fig1V 5 := by
      apply ukpOptValue_le_of_feasible hw
      rw [ukp_feasible_iff_doublePartitionCount_pos hw 5 3]
      simp only [Nat.cast_ofNat, hdbl]
      exact Nat.zero_lt_one
    change ukpOptValue fig1W fig1V 5 ≤ ukpBound fig1W fig1V 5 3 at hle
    omega
  exact ⟨hb, hw3, hdbl, hopt⟩

/-- Figure 1 green-chamber witness at `(W = 16, V = 6)` (`6 ∈ I₂ = [5, 6]`):
`W_3 = 4`, `W_2 = -1`, and `doublePartitionCount = 3 = W_2 + W_3`. -/
theorem fig1_green_chamber_W16_V6 :
    6 ∈ ukpInterval fig1W fig1V 16 1 ∧
      ukpCayleyTerm fig1W fig1V 16 6 3 = 4 ∧
      ukpCayleyTerm fig1W fig1V 16 6 2 = -1 ∧
      doublePartitionCount (ukpWeights fig1W) (fun i ↦ (ukpValues fig1V i : ℤ)) 16 6 = 3 := by
  have ⟨hw, _, hcop, hratio⟩ := fig1_hypotheses
  have hmem : 6 ∈ ukpInterval fig1W fig1V 16 1 := by
    rw [mem_ukpInterval]
    change ukpBound fig1W fig1V 16 1 < 6 ∧ 6 ≤ ukpBound fig1W fig1V 16 2
    simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    decide
  have hw3 : ukpCayleyTerm fig1W fig1V 16 6 3 = 4 := by
    rw [cayleyTerm_fin3_eq_scalar hw hratio 16 6 3 fin4Equiv3 ![3, 7, 6] fig1_hd3]
    have ht : ukpTarget fig1W fig1V 16 6 3 + ukpTailShift fig1W fig1V 3 = ((18 : ℕ) : ℤ) := by
      rw [show (3 : Fin 4) = Fin.last 3 from rfl, ukpTailShift_last, add_zero, ukpTarget_def]
      simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [ht, scalarPartitionCount_fin3_eq_filter_card 3 7 6 (by decide) (by decide) (by decide) 18]
    have hc : #(((Finset.range (18 / 7 + 1)) ×ˢ (Finset.range (18 / 6 + 1))).filter
        fun p ↦ p.1 * 7 + p.2 * 6 ≤ 18 ∧ 3 ∣ 18 - (p.1 * 7 + p.2 * 6)) = 4 := by decide
    rw [hc]
    norm_num
  have hw2 : ukpCayleyTerm fig1W fig1V 16 6 2 = -1 := by
    have ht : ukpTarget fig1W fig1V 16 6 2 +
        ukpElimWeights fig1W fig1V 2 ⟨3, by decide⟩ = 0 := by
      simp [ukpTarget_def, ukpElimWeights_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [cayleyTerm_fin3_eq_scalar hw hratio 16 6 2 fin4Equiv2 ![3, 5, 6] fig1_hd2]
    have hts : ukpTarget fig1W fig1V 16 6 2 + ukpTailShift fig1W fig1V 2 = 0 := by
      rw [ukpTailShift_def]
      have hf : univ.filter (fun i : {i : Fin 4 // i ≠ 2} ↦ (2 : Fin 4) < i.1) =
          {⟨3, by decide⟩} := by
        ext ⟨i, hi⟩; fin_cases i <;> simp [Fin.lt_def]
      rw [hf, Finset.sum_singleton]
      exact ht
    rw [hts, scalarPartitionCount_zero fig1_pos2]
    norm_num
  have hdbl : doublePartitionCount (ukpWeights fig1W) (fun i ↦ (ukpValues fig1V i : ℤ)) 16 6 =
      3 := by
    have hps := ukp_partial_sum_mem_interval hw hcop hratio 16 6 hmem
    rw [ukpPartialSum_def] at hps
    simp only [Nat.cast_ofNat] at hps
    have hfilt : univ.filter (fun k : Fin 4 ↦ (1 : Fin 3).succ ≤ k) = {2, 3} := by
      ext k; fin_cases k <;> decide
    rw [hfilt, Finset.sum_pair (by decide), hw2, hw3] at hps
    omega
  exact ⟨hmem, hw3, hw2, hdbl⟩

/-- Figure 1 blue-chamber witness at `(W = 16, V = 1)` (`1 ∈ I₁ = [1, 4]`):
`W_0 = 0`, `W_1 = 1`, `W_2 = -10`, `W_3 = 10`, and `doublePartitionCount = 1 = W_1 + W_2 + W_3`.
-/
theorem fig1_blue_chamber_W16_V1 :
    1 ∈ ukpInterval fig1W fig1V 16 0 ∧
      ukpCayleyTerm fig1W fig1V 16 1 0 = 0 ∧
      ukpCayleyTerm fig1W fig1V 16 1 1 = 1 ∧
      ukpCayleyTerm fig1W fig1V 16 1 2 = -10 ∧
      ukpCayleyTerm fig1W fig1V 16 1 3 = 10 ∧
      doublePartitionCount (ukpWeights fig1W) (fun i ↦ (ukpValues fig1V i : ℤ)) 16 1 = 1 := by
  have ⟨hw, _, hcop, hratio⟩ := fig1_hypotheses
  have hmem : 1 ∈ ukpInterval fig1W fig1V 16 0 := by
    rw [mem_ukpInterval]
    change ukpBound fig1W fig1V 16 0 < 1 ∧ 1 ≤ ukpBound fig1W fig1V 16 1
    simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    decide
  have hw0 : ukpCayleyTerm fig1W fig1V 16 1 0 = 0 :=
    ukpCayleyTerm_zero_eq_zero (by decide) hw hratio 16 1
  have hw1 : ukpCayleyTerm fig1W fig1V 16 1 1 = 1 := by
    rw [cayleyTerm_fin3_eq_scalar hw hratio 16 1 1 fin4Equiv1 ![1, 5, 7] fig1_hd1]
    have hfilt : univ.filter (fun i : {i : Fin 4 // i ≠ 1} ↦ (1 : Fin 4) < i.1) =
        {⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp [Fin.lt_def]
    have ht : ukpTarget fig1W fig1V 16 1 1 + ukpTailShift fig1W fig1V 1 = 0 := by
      rw [ukpTailShift_def, hfilt, Finset.sum_pair (by decide), ukpTarget_def, ukpElimWeights_def,
        ukpElimWeights_def]
      simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [ht, scalarPartitionCount_zero fig1_pos1]
    norm_num
  have hw2 : ukpCayleyTerm fig1W fig1V 16 1 2 = -10 := by
    rw [cayleyTerm_fin3_eq_scalar hw hratio 16 1 2 fin4Equiv2 ![3, 5, 6] fig1_hd2]
    have hfilt : univ.filter (fun i : {i : Fin 4 // i ≠ 2} ↦ (2 : Fin 4) < i.1) =
        {⟨3, by decide⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp [Fin.lt_def]
    have ht : ukpTarget fig1W fig1V 16 1 2 + ukpTailShift fig1W fig1V 2 = ((35 : ℕ) : ℤ) := by
      rw [ukpTailShift_def, hfilt, Finset.sum_singleton, ukpTarget_def, ukpElimWeights_def]
      simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [ht, scalarPartitionCount_fin3_eq_filter_card 3 5 6 (by decide) (by decide) (by decide) 35]
    have hc : #(((Finset.range (35 / 5 + 1)) ×ˢ (Finset.range (35 / 6 + 1))).filter
        fun p ↦ p.1 * 5 + p.2 * 6 ≤ 35 ∧ 3 ∣ 35 - (p.1 * 5 + p.2 * 6)) = 10 := by decide
    rw [hc]
    norm_num
  have hw3 : ukpCayleyTerm fig1W fig1V 16 1 3 = 10 := by
    rw [cayleyTerm_fin3_eq_scalar hw hratio 16 1 3 fin4Equiv3 ![3, 7, 6] fig1_hd3]
    have ht : ukpTarget fig1W fig1V 16 1 3 + ukpTailShift fig1W fig1V 3 = ((43 : ℕ) : ℤ) := by
      rw [show (3 : Fin 4) = Fin.last 3 from rfl, ukpTailShift_last, add_zero, ukpTarget_def]
      simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [ht, scalarPartitionCount_fin3_eq_filter_card 3 7 6 (by decide) (by decide) (by decide) 43]
    have hc : #(((Finset.range (43 / 7 + 1)) ×ˢ (Finset.range (43 / 6 + 1))).filter
        fun p ↦ p.1 * 7 + p.2 * 6 ≤ 43 ∧ 3 ∣ 43 - (p.1 * 7 + p.2 * 6)) = 10 := by decide
    rw [hc]
    norm_num
  have hdbl : doublePartitionCount (ukpWeights fig1W) (fun i ↦ (ukpValues fig1V i : ℤ)) 16 1 =
      1 := by
    have hps := ukp_partial_sum_mem_interval hw hcop hratio 16 1 hmem
    rw [ukpPartialSum_def] at hps
    simp only [Nat.cast_ofNat, Nat.cast_one] at hps
    have hfilt : univ.filter (fun k : Fin 4 ↦ (0 : Fin 3).succ ≤ k) = {1, 2, 3} := by
      ext k; fin_cases k <;> decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hw1, hw2, hw3] at hps
    omega
  exact ⟨hmem, hw0, hw1, hw2, hw3, hdbl⟩

end FigureOne

section ErrataCounterexamples

/-- **Erratum 1 (line 341, `\eqref{n_j}`)**: on Figure 1 (`fig1W`, `fig1V`, satisfying all standing
UKP hypotheses), at `j = 1` (`c₁ = (4, 1)`, `n₁ = (1, -4)`), the 2D cross product is `17 ≠ 1`,
whereas `ukpCol_exists_bezout` exhibits a unit-determinant Bézout partner `b = (1, 0)`. -/
theorem erratum_normal_cross_product_ne_one :
    ukpNormal fig1W fig1V 1 0 * ukpCol fig1W fig1V 1 1 -
        ukpNormal fig1W fig1V 1 1 * ukpCol fig1W fig1V 1 0 = 17 ∧
      (17 : ℤ) ≠ 1 ∧
      ∃ b : Fin 2 → ℤ, b 0 * ukpCol fig1W fig1V 1 1 - b 1 * ukpCol fig1W fig1V 1 0 = 1 := by
  have h17 : ukpNormal fig1W fig1V 1 0 * ukpCol fig1W fig1V 1 1 -
      ukpNormal fig1W fig1V 1 1 * ukpCol fig1W fig1V 1 0 = 17 := by
    rw [ukpNormal_cross_ukpCol]
    simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
  have ⟨_, _, hcop, _⟩ := fig1_hypotheses
  have hcop1 : Nat.Coprime (ukpWeights fig1W 1) (ukpValues fig1V 1) := by
    simpa [ukpWeights_def, ukpValues_def] using hcop 0
  exact ⟨h17, by decide, ukpCol_exists_bezout hcop1⟩

/-- **Erratum 2 (lines 443–444 and 458)**: on Figure 1 (`fig1W`, `fig1V`):
(a) at `W = 5, V = 3`, `0 < V ≤ v₃ = 3` yet `l₃ = 0` (not `l₃ > 0`);
(b) at `W = 2, V = 1`, `0 < V ≤ v₃ = 1` and `l₃ = 1 > 0` yet `W₃ = 0` (not `W₃ > 0`);
(c) at `W = 4, V = 1`, `0 < V ≤ v₁ = 1` yet `W₁ = 0` (not `W₁ ≠ 0`). -/
theorem erratum_term_positivity_and_strict_target :
    (0 < 3 ∧ 3 ≤ ukpBound fig1W fig1V 5 3 ∧ ukpTarget fig1W fig1V 5 3 3 = 0) ∧
      (0 < 1 ∧ 1 ≤ ukpBound fig1W fig1V 2 3 ∧ 0 < ukpTarget fig1W fig1V 2 1 3 ∧
        ukpCayleyTerm fig1W fig1V 2 1 3 = 0) ∧
      (0 < 1 ∧ 1 ≤ ukpBound fig1W fig1V 4 1 ∧ ukpCayleyTerm fig1W fig1V 4 1 1 = 0) := by
  have ⟨hw, _, _, hratio⟩ := fig1_hypotheses
  have ha : 0 < 3 ∧ 3 ≤ ukpBound fig1W fig1V 5 3 ∧ ukpTarget fig1W fig1V 5 3 3 = 0 := by
    simp only [ukpBound_def, ukpTarget_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    decide
  have hb : 0 < 1 ∧ 1 ≤ ukpBound fig1W fig1V 2 3 ∧ 0 < ukpTarget fig1W fig1V 2 1 3 ∧
      ukpCayleyTerm fig1W fig1V 2 1 3 = 0 := by
    have hb1 : 0 < 1 ∧ 1 ≤ ukpBound fig1W fig1V 2 3 ∧ 0 < ukpTarget fig1W fig1V 2 1 3 := by
      simp only [ukpBound_def, ukpTarget_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
      decide
    have hb2 : ukpCayleyTerm fig1W fig1V 2 1 3 = 0 := by
      rw [cayleyTerm_fin3_eq_scalar hw hratio 2 1 3 fin4Equiv3 ![3, 7, 6] fig1_hd3]
      have ht : ukpTarget fig1W fig1V 2 1 3 + ukpTailShift fig1W fig1V 3 = ((1 : ℕ) : ℤ) := by
        rw [show (3 : Fin 4) = Fin.last 3 from rfl, ukpTailShift_last, add_zero, ukpTarget_def]
        simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
      rw [ht, scalarPartitionCount_fin3_eq_filter_card 3 7 6 (by decide) (by decide) (by decide) 1]
      have hc : #(((Finset.range (1 / 7 + 1)) ×ˢ (Finset.range (1 / 6 + 1))).filter
          fun p ↦ p.1 * 7 + p.2 * 6 ≤ 1 ∧ 3 ∣ 1 - (p.1 * 7 + p.2 * 6)) = 0 := by decide
      rw [hc]
      norm_num
    exact ⟨hb1.1, hb1.2.1, hb1.2.2, hb2⟩
  have hc : 0 < 1 ∧ 1 ≤ ukpBound fig1W fig1V 4 1 ∧ ukpCayleyTerm fig1W fig1V 4 1 1 = 0 := by
    have hc1 : 0 < 1 ∧ 1 ≤ ukpBound fig1W fig1V 4 1 := by
      simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
      decide
    have hc2 : ukpCayleyTerm fig1W fig1V 4 1 1 = 0 := by
      rw [cayleyTerm_fin3_eq_scalar hw hratio 4 1 1 fin4Equiv1 ![1, 5, 7] fig1_hd1]
      have hfilt : univ.filter (fun i : {i : Fin 4 // i ≠ 1} ↦ (1 : Fin 4) < i.1) =
          {⟨2, by decide⟩, ⟨3, by decide⟩} := by
        ext ⟨i, hi⟩; fin_cases i <;> simp [Fin.lt_def]
      have ht : ukpTarget fig1W fig1V 4 1 1 + ukpTailShift fig1W fig1V 1 = -12 := by
        rw [ukpTailShift_def, hfilt, Finset.sum_pair (by decide), ukpTarget_def,
          ukpElimWeights_def, ukpElimWeights_def]
        simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
      rw [ht, scalarPartitionCount_of_neg _ (by decide)]
      norm_num
    exact ⟨hc1.1, hc1.2, hc2⟩
  exact ⟨ha, hb, hc⟩

/-- **Erratum 3 (line 456)**: on Figure 1 at `W = 15, V = 1` (`0 < 1 ≤ v₁ = 3`), the true
shifted target for `W₁` is `l₁ + d_{1,2} + d_{1,3} = 11 - 5 - 7 = -1`, giving `W₁ = 0`; the
paper's formula `W(l₁ + d_{2,3} + d_{1,2}, |d₁|)` evaluates at `11 - 6 - 5 = 0`, returning
`1 ≠ 0`. -/
theorem erratum_term_m_sub_two_shift :
    (0 < 1 ∧ 1 ≤ ukpBound fig1W fig1V 15 1) ∧
      ukpCayleyTerm fig1W fig1V 15 1 1 = 0 ∧
      (scalarPartitionCount (fun i ↦ (ukpElimWeights fig1W fig1V 1 i).natAbs)
        (ukpTarget fig1W fig1V 15 1 1 +
          ukpElimWeights fig1W fig1V 2 ⟨3, by decide⟩ +
          ukpElimWeights fig1W fig1V 1 ⟨2, by decide⟩) : ℤ) = 1 := by
  have ⟨hw, _, _, hratio⟩ := fig1_hypotheses
  have hb : 0 < 1 ∧ 1 ≤ ukpBound fig1W fig1V 15 1 := by
    simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    decide
  have htrue : ukpCayleyTerm fig1W fig1V 15 1 1 = 0 := by
    have hsub2 := (ukpCayleyTerm_sub_two_eq (by decide) hw hratio 15 1).1
    have hneg : ukpTarget fig1W fig1V 15 1 1 +
        ukpElimWeights fig1W fig1V 1 ⟨2, by decide⟩ +
        ukpElimWeights fig1W fig1V 1 ⟨3, by decide⟩ = -1 := by
      simp [ukpTarget_def, ukpElimWeights_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    change ukpCayleyTerm fig1W fig1V 15 1 1 =
      (scalarPartitionCount (fun i ↦ (ukpElimWeights fig1W fig1V 1 i).natAbs)
        (ukpTarget fig1W fig1V 15 1 1 +
          ukpElimWeights fig1W fig1V 1 ⟨2, by decide⟩ +
          ukpElimWeights fig1W fig1V 1 ⟨3, by decide⟩) : ℤ) at hsub2
    rw [hsub2, hneg, scalarPartitionCount_of_neg _ (by decide)]
    rfl
  have hpaper : (scalarPartitionCount (fun i ↦ (ukpElimWeights fig1W fig1V 1 i).natAbs)
      (ukpTarget fig1W fig1V 15 1 1 +
        ukpElimWeights fig1W fig1V 2 ⟨3, by decide⟩ +
        ukpElimWeights fig1W fig1V 1 ⟨2, by decide⟩) : ℤ) = 1 := by
    have h0 : ukpTarget fig1W fig1V 15 1 1 +
        ukpElimWeights fig1W fig1V 2 ⟨3, by decide⟩ +
        ukpElimWeights fig1W fig1V 1 ⟨2, by decide⟩ = 0 := by
      simp [ukpTarget_def, ukpElimWeights_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    have hpos : ∀ i : {i : Fin 4 // i ≠ 1}, 0 < (ukpElimWeights fig1W fig1V 1 i).natAbs := by
      rintro ⟨i, hi⟩; fin_cases i <;> first | exact absurd rfl hi |
        simp [ukpElimWeights_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [h0, scalarPartitionCount_zero hpos]
    rfl
  exact ⟨hb, htrue, hpaper⟩

/-- **Erratum 4 (lines 420 and 470–471)**: on Figure 1:
(a) at `W = 1`, `v₃ = 0`, so the paper's search interval `[1, v₃]` is empty while `M(1) = 0`
(attained with `doublePartitionCount = 1`);
(b) at `W = 2`, `v₃ = 1` (`[1, v₃]` is nonempty), yet subintervals `I₁ = [1, 0]` and
`I₂ = [1, 0]` are empty. -/
theorem erratum_interval_start_and_nonempty :
    (ukpBound fig1W fig1V 1 3 = 0 ∧
      Finset.Icc 1 (ukpBound fig1W fig1V 1 3) = ∅ ∧
      ukpOptValue fig1W fig1V 1 = 0 ∧
      0 < doublePartitionCount (ukpWeights fig1W) (fun i ↦ (ukpValues fig1V i : ℤ)) 1 0) ∧
    (ukpBound fig1W fig1V 2 3 = 1 ∧
      ukpInterval fig1W fig1V 2 0 = ∅ ∧
      ukpInterval fig1W fig1V 2 1 = ∅) := by
  have ⟨hw, _, _, hratio⟩ := fig1_hypotheses
  have hb1 : ukpBound fig1W fig1V 1 3 = 0 := by
    simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    decide
  have hIcc1 : Finset.Icc 1 (ukpBound fig1W fig1V 1 3) = ∅ := by
    rw [hb1]; decide
  have hopt1 : ukpOptValue fig1W fig1V 1 = 0 := by
    have hle := (ukpOptValue_le_ukpBound_last hw hratio 1).1
    change ukpOptValue fig1W fig1V 1 ≤ ukpBound fig1W fig1V 1 3 at hle
    omega
  have hpos1 : 0 < doublePartitionCount (ukpWeights fig1W)
      (fun i ↦ (ukpValues fig1V i : ℤ)) 1 0 :=
    ukp_doublePartitionCount_zero_pos hw 1
  have hb2 : ukpBound fig1W fig1V 2 3 = 1 := by
    simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    decide
  have hI0 : ukpInterval fig1W fig1V 2 0 = ∅ := by
    rw [ukpInterval_def]
    simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    decide
  have hI1 : ukpInterval fig1W fig1V 2 1 = ∅ := by
    rw [ukpInterval_def]
    simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    decide
  exact ⟨⟨hb1, hIcc1, hopt1, hpos1⟩, ⟨hb2, hI0, hI1⟩⟩

/-- **Erratum 5 (line 476, `\eqref{Wpartial}`)**: on Figure 1 at `W = 5, V = 1` (`1 ∈ I₁`),
`doublePartitionCount = 1`, whereas the paper's frozen-`j` partial-sum expression
`∑_{k=1}^3 (-1)^{3-k} W(l₁ + d_{1,2} + d_{2,3}, |d₁|)` evaluates to `0 ≠ 1`. -/
theorem erratum_partial_sum_frozen_index :
    1 ∈ ukpInterval fig1W fig1V 5 0 ∧
      doublePartitionCount (ukpWeights fig1W) (fun i ↦ (ukpValues fig1V i : ℤ)) 5 1 = 1 ∧
      (∑ k ∈ Finset.Icc (1 : ℕ) 3, (-1 : ℤ) ^ (3 - k) *
        (scalarPartitionCount (fun i ↦ (ukpElimWeights fig1W fig1V 1 i).natAbs)
          (ukpTarget fig1W fig1V 5 1 1 +
            ukpElimWeights fig1W fig1V 1 ⟨2, by decide⟩ +
            ukpElimWeights fig1W fig1V 2 ⟨3, by decide⟩) : ℤ)) = 0 := by
  have ⟨hw, _, hcop, hratio⟩ := fig1_hypotheses
  have hmem : 1 ∈ ukpInterval fig1W fig1V 5 0 := by
    rw [mem_ukpInterval]
    change ukpBound fig1W fig1V 5 0 < 1 ∧ 1 ≤ ukpBound fig1W fig1V 5 1
    simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    decide
  have hw1 : ukpCayleyTerm fig1W fig1V 5 1 1 = 0 := by
    rw [cayleyTerm_fin3_eq_scalar hw hratio 5 1 1 fin4Equiv1 ![1, 5, 7] fig1_hd1]
    have hfilt : univ.filter (fun i : {i : Fin 4 // i ≠ 1} ↦ (1 : Fin 4) < i.1) =
        {⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp [Fin.lt_def]
    have ht : ukpTarget fig1W fig1V 5 1 1 + ukpTailShift fig1W fig1V 1 = -11 := by
      rw [ukpTailShift_def, hfilt, Finset.sum_pair (by decide), ukpTarget_def,
        ukpElimWeights_def, ukpElimWeights_def]
      simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [ht, scalarPartitionCount_of_neg _ (by decide)]
    norm_num
  have hw2 : ukpCayleyTerm fig1W fig1V 5 1 2 = 0 := by
    rw [cayleyTerm_fin3_eq_scalar hw hratio 5 1 2 fin4Equiv2 ![3, 5, 6] fig1_hd2]
    have hfilt : univ.filter (fun i : {i : Fin 4 // i ≠ 2} ↦ (2 : Fin 4) < i.1) =
        {⟨3, by decide⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp [Fin.lt_def]
    have ht : ukpTarget fig1W fig1V 5 1 2 + ukpTailShift fig1W fig1V 2 = ((2 : ℕ) : ℤ) := by
      rw [ukpTailShift_def, hfilt, Finset.sum_singleton, ukpTarget_def, ukpElimWeights_def]
      simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [ht, scalarPartitionCount_fin3_eq_filter_card 3 5 6 (by decide) (by decide) (by decide) 2]
    have hc : #(((Finset.range (2 / 5 + 1)) ×ˢ (Finset.range (2 / 6 + 1))).filter
        fun p ↦ p.1 * 5 + p.2 * 6 ≤ 2 ∧ 3 ∣ 2 - (p.1 * 5 + p.2 * 6)) = 0 := by decide
    rw [hc]
    norm_num
  have hw3 : ukpCayleyTerm fig1W fig1V 5 1 3 = 1 := by
    rw [cayleyTerm_fin3_eq_scalar hw hratio 5 1 3 fin4Equiv3 ![3, 7, 6] fig1_hd3]
    have ht : ukpTarget fig1W fig1V 5 1 3 + ukpTailShift fig1W fig1V 3 = ((10 : ℕ) : ℤ) := by
      rw [show (3 : Fin 4) = Fin.last 3 from rfl, ukpTailShift_last, add_zero, ukpTarget_def]
      simp [ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [ht, scalarPartitionCount_fin3_eq_filter_card 3 7 6 (by decide) (by decide) (by decide) 10]
    have hc : #(((Finset.range (10 / 7 + 1)) ×ˢ (Finset.range (10 / 6 + 1))).filter
        fun p ↦ p.1 * 7 + p.2 * 6 ≤ 10 ∧ 3 ∣ 10 - (p.1 * 7 + p.2 * 6)) = 1 := by decide
    rw [hc]
    norm_num
  have hdbl :
      doublePartitionCount (ukpWeights fig1W) (fun i ↦ (ukpValues fig1V i : ℤ)) 5 1 = 1 := by
    have hps := ukp_partial_sum_mem_interval hw hcop hratio 5 1 hmem
    rw [ukpPartialSum_def] at hps
    simp only [Nat.cast_ofNat, Nat.cast_one] at hps
    have hfilt : univ.filter (fun k : Fin 4 ↦ (0 : Fin 3).succ ≤ k) = {1, 2, 3} := by
      ext k; fin_cases k <;> decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hw1, hw2, hw3] at hps
    omega
  have hpaper : (∑ k ∈ Finset.Icc (1 : ℕ) 3, (-1 : ℤ) ^ (3 - k) *
      (scalarPartitionCount (fun i ↦ (ukpElimWeights fig1W fig1V 1 i).natAbs)
        (ukpTarget fig1W fig1V 5 1 1 +
          ukpElimWeights fig1W fig1V 1 ⟨2, by decide⟩ +
          ukpElimWeights fig1W fig1V 2 ⟨3, by decide⟩) : ℤ)) = 0 := by
    have hneg : ukpTarget fig1W fig1V 5 1 1 +
        ukpElimWeights fig1W fig1V 1 ⟨2, by decide⟩ +
        ukpElimWeights fig1W fig1V 2 ⟨3, by decide⟩ = -10 := by
      simp [ukpTarget_def, ukpElimWeights_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
    rw [hneg, scalarPartitionCount_of_neg _ (by decide)]
    simp
  exact ⟨hmem, hdbl, hpaper⟩

/-- Weights `w₂ = (7, 3, 6)` for the Section 3.2 `I_{m-2}` pruning counterexample. -/
@[expose] def erratum6W : Fin 3 → ℕ := ![7, 3, 6]

/-- Definitional unfolding of `Papers.arxiv_2506_23499.erratum6W`. -/
theorem erratum6W_def : erratum6W = ![7, 3, 6] := rfl

/-- Values `v₂ = (4, 2, 5)` for the Section 3.2 `I_{m-2}` pruning counterexample. -/
@[expose] def erratum6V : Fin 3 → ℕ := ![4, 2, 5]

/-- Definitional unfolding of `Papers.arxiv_2506_23499.erratum6V`. -/
theorem erratum6V_def : erratum6V = ![4, 2, 5] := rfl

private lemma erratum6_hd3 : ∀ k : Fin 3,
    (![5, 11, 3] : Fin 3 → ℕ) k =
      (ukpElimWeights erratum6W erratum6V 3 (fin4Equiv3 k)).natAbs := by
  intro k; fin_cases k <;> simp [fin4Equiv3, ukpElimWeights_def, ukpWeights_def, ukpValues_def,
    erratum6W_def, erratum6V_def]

private lemma erratum6_hd2 : ∀ k : Fin 3,
    (![2, 2, 3] : Fin 3 → ℕ) k =
      (ukpElimWeights erratum6W erratum6V 2 (fin4Equiv2 k)).natAbs := by
  intro k; fin_cases k <;> simp [fin4Equiv2, ukpElimWeights_def, ukpWeights_def, ukpValues_def,
    erratum6W_def, erratum6V_def]

private lemma erratum6_hd1 : ∀ k : Fin 3,
    (![4, 2, 11] : Fin 3 → ℕ) k =
      (ukpElimWeights erratum6W erratum6V 1 (fin4Equiv1 k)).natAbs := by
  intro k; fin_cases k <;> simp [fin4Equiv1, ukpElimWeights_def, ukpWeights_def, ukpValues_def,
    erratum6W_def, erratum6V_def]

private lemma erratum6_pos1 : ∀ k : Fin 3, 0 < (![4, 2, 11] : Fin 3 → ℕ) k := by
  intro k; fin_cases k <;> decide

/-- **Erratum 6 (lines 496–497)**: in `I_{m-2}` (even when all subintervals are nonempty),
(a) on the genuine UKP instance `erratum6W = ![7, 3, 6], erratum6V = ![4, 2, 5]` at `W = 5, V = 1`
(`1 ∈ I₁ = [1, 2]`, `I₂ = [3, 3]`, `I₃ = [4, 4]`), `W₃ + W₂ = 2 - 3 = -1 ≠ 0`, yet `W₁ = 1` cancels
it so `doublePartitionCount = 0` (`W₃ + W₂ ≠ doublePartitionCount`);
(b) on Figure 1 at `W = 16, V = 1` (`1 ∈ I₁ = [1, 4]`, `I₂ = [5, 6]`, `I₃ = [7, 9]`),
`W₃ + W₂ = 10 - 10 = 0` yet `W₁ = 1` gives `doublePartitionCount = 1 ≠ 0`. -/
theorem erratum_subinterval_m_sub_two_pruning :
    ((∀ i : Fin 3, 0 < erratum6W i) ∧ (∀ i : Fin 3, 0 < erratum6V i) ∧
      (∀ i : Fin 3, Nat.Coprime (erratum6W i) (erratum6V i)) ∧
      StrictMono (ukpRatio erratum6W erratum6V)) ∧
      ((ukpInterval erratum6W erratum6V 5 0).Nonempty ∧
        (ukpInterval erratum6W erratum6V 5 1).Nonempty ∧
        (ukpInterval erratum6W erratum6V 5 2).Nonempty) ∧
      (1 ∈ ukpInterval erratum6W erratum6V 5 0 ∧
        ukpCayleyTerm erratum6W erratum6V 5 1 3 + ukpCayleyTerm erratum6W erratum6V 5 1 2 = -1 ∧
        ukpCayleyTerm erratum6W erratum6V 5 1 1 = 1 ∧
        doublePartitionCount (ukpWeights erratum6W)
          (fun i ↦ (ukpValues erratum6V i : ℤ)) 5 1 = 0) ∧
      ((ukpInterval fig1W fig1V 16 0).Nonempty ∧ (ukpInterval fig1W fig1V 16 1).Nonempty ∧
        (ukpInterval fig1W fig1V 16 2).Nonempty) ∧
      (1 ∈ ukpInterval fig1W fig1V 16 0 ∧
        ukpCayleyTerm fig1W fig1V 16 1 3 + ukpCayleyTerm fig1W fig1V 16 1 2 = 0 ∧
        doublePartitionCount (ukpWeights fig1W) (fun i ↦ (ukpValues fig1V i : ℤ)) 16 1 = 1) := by
  have hw2 : ∀ i : Fin 3, 0 < erratum6W i := by intro i; fin_cases i <;> decide
  have hv2 : ∀ i : Fin 3, 0 < erratum6V i := by intro i; fin_cases i <;> decide
  have hcop2 : ∀ i : Fin 3, Nat.Coprime (erratum6W i) (erratum6V i) := by
    intro i; fin_cases i <;> decide
  have hratio2 : StrictMono (ukpRatio erratum6W erratum6V) := by
    refine ukp_strictMono_of_step ?_
    intro i
    fin_cases i <;>
      · simp only [ukpRatio_def, ukpWeights_def, ukpValues_def, erratum6W_def, erratum6V_def]
        norm_num
  have hnonempty2 : (ukpInterval erratum6W erratum6V 5 0).Nonempty ∧
      (ukpInterval erratum6W erratum6V 5 1).Nonempty ∧
      (ukpInterval erratum6W erratum6V 5 2).Nonempty := by
    refine ⟨⟨1, ?_⟩, ⟨3, ?_⟩, ⟨4, ?_⟩⟩ <;>
      · rw [mem_ukpInterval]
        simp only [ukpBound_def, ukpWeights_def, ukpValues_def, erratum6W_def, erratum6V_def]
        decide
  have hmem2 : 1 ∈ ukpInterval erratum6W erratum6V 5 0 := by
    rw [mem_ukpInterval]
    simp only [ukpBound_def, ukpWeights_def, ukpValues_def, erratum6W_def, erratum6V_def]
    decide
  have ht3 : ukpCayleyTerm erratum6W erratum6V 5 1 3 = 2 := by
    rw [cayleyTerm_fin3_eq_scalar hw2 hratio2 5 1 3 fin4Equiv3 ![5, 11, 3] erratum6_hd3]
    have ht : ukpTarget erratum6W erratum6V 5 1 3 +
        ukpTailShift erratum6W erratum6V 3 = ((19 : ℕ) : ℤ) := by
      rw [show (3 : Fin 4) = Fin.last 3 from rfl, ukpTailShift_last, add_zero, ukpTarget_def]
      simp [ukpWeights_def, ukpValues_def, erratum6W_def, erratum6V_def]
    rw [ht, scalarPartitionCount_fin3_eq_filter_card 5 11 3 (by decide) (by decide) (by decide) 19]
    have hc : #(((Finset.range (19 / 11 + 1)) ×ˢ (Finset.range (19 / 3 + 1))).filter
        fun p ↦ p.1 * 11 + p.2 * 3 ≤ 19 ∧ 5 ∣ 19 - (p.1 * 11 + p.2 * 3)) = 2 := by decide
    rw [hc]
    norm_num
  have ht2 : ukpCayleyTerm erratum6W erratum6V 5 1 2 = -3 := by
    rw [cayleyTerm_fin3_eq_scalar hw2 hratio2 5 1 2 fin4Equiv2 ![2, 2, 3] erratum6_hd2]
    have hfilt : univ.filter (fun i : {i : Fin 4 // i ≠ 2} ↦ (2 : Fin 4) < i.1) =
        {⟨3, by decide⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp [Fin.lt_def]
    have ht : ukpTarget erratum6W erratum6V 5 1 2 +
        ukpTailShift erratum6W erratum6V 2 = ((4 : ℕ) : ℤ) := by
      rw [ukpTailShift_def, hfilt, Finset.sum_singleton, ukpTarget_def, ukpElimWeights_def]
      simp [ukpWeights_def, ukpValues_def, erratum6W_def, erratum6V_def]
    rw [ht, scalarPartitionCount_fin3_eq_filter_card 2 2 3 (by decide) (by decide) (by decide) 4]
    have hc : #(((Finset.range (4 / 2 + 1)) ×ˢ (Finset.range (4 / 3 + 1))).filter
        fun p ↦ p.1 * 2 + p.2 * 3 ≤ 4 ∧ 2 ∣ 4 - (p.1 * 2 + p.2 * 3)) = 3 := by decide
    rw [hc]
    norm_num
  have ht1 : ukpCayleyTerm erratum6W erratum6V 5 1 1 = 1 := by
    rw [cayleyTerm_fin3_eq_scalar hw2 hratio2 5 1 1 fin4Equiv1 ![4, 2, 11] erratum6_hd1]
    have hfilt : univ.filter (fun i : {i : Fin 4 // i ≠ 1} ↦ (1 : Fin 4) < i.1) =
        {⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext ⟨i, hi⟩; fin_cases i <;> simp [Fin.lt_def]
    have ht : ukpTarget erratum6W erratum6V 5 1 1 + ukpTailShift erratum6W erratum6V 1 = 0 := by
      rw [ukpTailShift_def, hfilt, Finset.sum_pair (by decide), ukpTarget_def,
        ukpElimWeights_def, ukpElimWeights_def]
      simp [ukpWeights_def, ukpValues_def, erratum6W_def, erratum6V_def]
    rw [ht, scalarPartitionCount_zero erratum6_pos1]
    norm_num
  have hdbl2 : doublePartitionCount (ukpWeights erratum6W)
      (fun i ↦ (ukpValues erratum6V i : ℤ)) 5 1 = 0 := by
    have hps := ukp_partial_sum_mem_interval hw2 hcop2 hratio2 5 1 hmem2
    rw [ukpPartialSum_def] at hps
    simp only [Nat.cast_ofNat, Nat.cast_one] at hps
    have hfilt : univ.filter (fun k : Fin 4 ↦ (0 : Fin 3).succ ≤ k) = {1, 2, 3} := by
      ext k; fin_cases k <;> decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide), ht1, ht2, ht3] at hps
    omega
  have hnonempty1 : (ukpInterval fig1W fig1V 16 0).Nonempty ∧
      (ukpInterval fig1W fig1V 16 1).Nonempty ∧
      (ukpInterval fig1W fig1V 16 2).Nonempty := by
    refine ⟨⟨1, ?_⟩, ⟨5, ?_⟩, ⟨7, ?_⟩⟩ <;>
      · rw [mem_ukpInterval]
        simp only [ukpBound_def, ukpWeights_def, ukpValues_def, fig1W_def, fig1V_def]
        decide
  obtain ⟨hmem1, _, _, h1w2, h1w3, hdbl1⟩ := fig1_blue_chamber_W16_V1
  exact ⟨⟨hw2, hv2, hcop2, hratio2⟩, hnonempty2, ⟨hmem2, by omega, ht1, hdbl2⟩,
    hnonempty1, ⟨hmem1, by omega, hdbl1⟩⟩

end ErrataCounterexamples

end Papers.arxiv_2506_23499
