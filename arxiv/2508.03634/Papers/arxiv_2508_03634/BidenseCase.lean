module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Teng Liu, Aleksa Milojević,
   Benny Sudakov, "Cyclic Subsets of Tournaments", arXiv:2508.03634,
   https://arxiv.org/abs/2508.03634v1, DOI: https://doi.org/10.1002/rsa.70056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.Digraph.TournamentSemidegree
public import Papers.arxiv_2508_03634.Defs

import Papers.arxiv_2508_03634.DegreeConcentration

/-!
# Cyclic Subsets of Tournaments: Tournaments With No Almost-Directed Cuts (`arXiv:2508.03634`)

This module formalizes the bidense (no almost-directed cut) Hamiltonicity regime for `p`-biased
random induced subtournaments `T_p = T[S]` sampled under `setBer((Set.univ : Set V), p)` from
Hunter, Liu, Milojević, and Sudakov, *Cyclic subsets of tournaments* (`arXiv:2508.03634`):

1. **Directed-cut stability for non-Hamiltonian tournaments near the `|V| / 4` semidegree
   threshold**:
   `IsTournament.le_ncard_inDegree_lt_of_not_isHamiltonian`, showing that every finite
   non-Hamiltonian tournament `T` satisfying `(1 / 4 - δ ^ 2) * |V| ≤ δ^0(T)` for `δ ∈ (0, 1 / 2)`
   contains at least `(1 / 2 - 2 * δ) * |V|` vertices of indegree strictly below
   `(1 / 4 + 2 * δ) * |V|`.
2. **High-probability Hamiltonicity of `T_p` without almost-directed balanced bipartitions**:
   quantitative `∀ σ > 0, ∃ N : ℕ` bounds under `(Fintype.card V + 2) / 4 ≤ T.minSemidegree`
   (`IsTournament.eventually_setBernoulli_isHamiltonian_of_div_four_le`) and under the
   exact `⌊(|V| - 1 - t) / 4⌋ + t ≤ δ^0(T)` semidegree threshold for `t ≥ 1`
   (`IsTournament.eventually_setBernoulli_isHamiltonian_of_not_almostDirectedCut`), together
   with the explicit `o(1)` error-sequence form
   (`IsTournament.exists_tendsto_zero_isHamiltonian_of_not_almostDirectedCut`).
3. **Intended-domain joint non-vacuity on regular rotational tournaments**:
   exact balanced-bipartition crossing-arc count
   `2 * (rotationalTournament m).arcCountBetween A B = A.card * B.card`
   (`two_mul_arcCountBetween_rotationalTournament_of_isBalancedBipartition`), absence of
   `(1 - ε)`-almost-directed balanced bipartitions for all `ε < 1 / 2`
   (`not_almostDirectedCut_rotationalTournament`), and an explicit `m ≥ 2` witness on
   `rotationalTournament m` certifying all bidense-regime hypotheses with uniform sampled
   Hamiltonicity probability at least `9 / 10`
   (`exists_nontrivial_rotationalTournament_bidense_witness`).

## Main declarations

- `IsTournament.le_ncard_inDegree_lt_of_not_isHamiltonian`
- `IsTournament.eventually_setBernoulli_isHamiltonian_of_div_four_le`,
  `IsTournament.eventually_setBernoulli_isHamiltonian_of_not_almostDirectedCut`,
  `IsTournament.exists_tendsto_zero_isHamiltonian_of_not_almostDirectedCut`
- `two_mul_arcCountBetween_rotationalTournament_of_isBalancedBipartition`,
  `not_almostDirectedCut_rotationalTournament`,
  `exists_nontrivial_rotationalTournament_bidense_witness`

## Source correspondence

- `main.tex`:
  - `\label{claim:stability}` (lines 390–408):
    `IsTournament.le_ncard_inDegree_lt_of_not_isHamiltonian`.
  - `\label{lemma:bidense case}` (lines 314–317 and 410–422):
    `IsTournament.eventually_setBernoulli_isHamiltonian_of_div_four_le`,
    `IsTournament.eventually_setBernoulli_isHamiltonian_of_not_almostDirectedCut`,
    `IsTournament.exists_tendsto_zero_isHamiltonian_of_not_almostDirectedCut`,
    `two_mul_arcCountBetween_rotationalTournament_of_isBalancedBipartition`,
    `not_almostDirectedCut_rotationalTournament`,
    `exists_nontrivial_rotationalTournament_bidense_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03634

open Digraph Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

universe u

/-! ### 1. Stability of Non-Hamiltonian Tournaments Near the `|V| / 4` Semidegree Threshold -/

section Stability

private lemma real_two_mul_choose_two {c : ℕ} (hc : 1 ≤ c) :
    2 * (c.choose 2 : ℝ) = (c : ℝ) * ((c : ℝ) - 1) := by
  have hnat : 2 * c.choose 2 = c * (c - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self c)
  have hreal : ((2 * c.choose 2 : ℕ) : ℝ) = ((c * (c - 1) : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  simpa [Nat.cast_mul, Nat.cast_sub hc] using hreal

private lemma real_card_ge_of_mul_le_choose_two {c : ℕ} (hc : 1 ≤ c) {r : ℝ}
    (hle : (c : ℝ) * r ≤ (c.choose 2 : ℝ)) : 2 * r + 1 ≤ (c : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hmul : (c : ℝ) * (2 * r) ≤ (c : ℝ) * ((c : ℝ) - 1) := by
    calc
      (c : ℝ) * (2 * r) = 2 * ((c : ℝ) * r) := by ring
      _ ≤ 2 * (c.choose 2 : ℝ) := by linarith
      _ = (c : ℝ) * ((c : ℝ) - 1) := real_two_mul_choose_two hc
  linarith [le_of_mul_le_mul_left hmul hc_pos]

/-- **Stability of non-Hamiltonian tournaments near minimum semidegree `|V| / 4`**: if `T` is a
finite tournament on `V` with `¬ T.IsHamiltonian` and
`(1 / 4 - δ ^ 2) * Fintype.card V ≤ T.minSemidegree` for `δ ∈ (0, 1 / 2)`, then `T` has at least
`(1 / 2 - 2 * δ) * Fintype.card V` vertices of indegree strictly less than
`(1 / 4 + 2 * δ) * Fintype.card V`. -/
theorem IsTournament.le_ncard_inDegree_lt_of_not_isHamiltonian
    {V : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hdeg : (1 / 4 - δ ^ 2) * (Fintype.card V : ℝ) ≤ (T.minSemidegree : ℝ))
    (hnot : ¬ T.IsHamiltonian) :
    (1 / 2 - 2 * δ) * (Fintype.card V : ℝ) ≤
      ({v : V | (T.inDegree v : ℝ) < (1 / 4 + 2 * δ) * (Fintype.card V : ℝ)}.ncard : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hzero | hpos
  · rw [hzero, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  · classical
    set n : ℕ := Fintype.card V
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
    have hδ_sq : δ ^ 2 < 1 / 4 := by nlinarith
    have hmin_pos_real : (0 : ℝ) < (T.minSemidegree : ℝ) :=
      (mul_pos (by linarith) hn_pos).trans_le hdeg
    have hmin_pos : 1 ≤ T.minSemidegree := Nat.succ_le_of_lt (Nat.cast_pos.mp hmin_pos_real)
    have hcard3 : 3 ≤ Fintype.card V := by
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have hout := T.minSemidegree_le_outDegree v₀
      have hin := T.minSemidegree_le_inDegree v₀
      have hsum := hT.outDegree_add_inDegree v₀
      omega
    have hnot_sc : ¬ T.IsStronglyConnected := fun hsc ↦
      hnot ((hT.isHamiltonian_iff_isStronglyConnected hcard3).mpr hsc)
    obtain ⟨A, B, hcut⟩ := not_isStronglyConnected_iff_exists_isDirectedCut.mp hnot_sc
    have hB_pos : 1 ≤ B.card := hcut.2.1.card_pos
    have hA_pos : 1 ≤ A.card := hcut.1.card_pos
    have hB_sum_le : (B.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ)) ≤ (B.card.choose 2 : ℝ) := by
      calc
        (B.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ))
          = ∑ _v ∈ B, (1 / 4 - δ ^ 2) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ B, (T.outDegree v : ℝ) := Finset.sum_le_sum fun v _ ↦
            hdeg.trans (Nat.cast_le.mpr (T.minSemidegree_le_outDegree v))
        _ = (B.card.choose 2 : ℝ) := by
            exact_mod_cast hT.sum_outDegree_eq_choose_two_of_isDirectedCut hcut
    have hA_sum_eq : ∑ v ∈ A, (T.inDegree v : ℝ) = (A.card.choose 2 : ℝ) := by
      exact_mod_cast hT.sum_inDegree_eq_choose_two_of_isDirectedCut hcut
    have hA_sum_le : (A.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ)) ≤ (A.card.choose 2 : ℝ) := by
      calc
        (A.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ))
          = ∑ _v ∈ A, (1 / 4 - δ ^ 2) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ A, (T.inDegree v : ℝ) := Finset.sum_le_sum fun v _ ↦
            hdeg.trans (Nat.cast_le.mpr (T.minSemidegree_le_inDegree v))
        _ = (A.card.choose 2 : ℝ) := hA_sum_eq
    have hB_lo : (1 / 2 - 2 * δ ^ 2) * (n : ℝ) + 1 ≤ (B.card : ℝ) := by
      have h := real_card_ge_of_mul_le_choose_two hB_pos hB_sum_le
      linarith
    have hA_lo : (1 / 2 - 2 * δ ^ 2) * (n : ℝ) + 1 ≤ (A.card : ℝ) := by
      have h := real_card_ge_of_mul_le_choose_two hA_pos hA_sum_le
      linarith
    have hAB_sum : (A.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by
      exact_mod_cast hcut.card_add_card_eq
    have hA_hi : (A.card : ℝ) ≤ (1 / 2 + 2 * δ ^ 2) * (n : ℝ) - 1 := by linarith
    have hA_le_n : (A.card : ℝ) ≤ (n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) B.card]
    let H : Finset V := A.filter fun v ↦ (1 / 4 + 2 * δ) * (n : ℝ) ≤ (T.inDegree v : ℝ)
    let L : Finset V := A.filter fun v ↦ ¬ ((1 / 4 + 2 * δ) * (n : ℝ) ≤ (T.inDegree v : ℝ))
    have hHL_card : (H.card : ℝ) + (L.card : ℝ) = (A.card : ℝ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
        Finset.sum_filter_add_sum_filter_not A
          (fun v ↦ (1 / 4 + 2 * δ) * (n : ℝ) ≤ (T.inDegree v : ℝ))
          (fun _ ↦ (1 : ℝ))
    have hHL_sum :
        (∑ v ∈ H, (T.inDegree v : ℝ)) + (∑ v ∈ L, (T.inDegree v : ℝ)) = (A.card.choose 2 : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not A
        (fun v ↦ (1 / 4 + 2 * δ) * (n : ℝ) ≤ (T.inDegree v : ℝ))
        (fun v ↦ (T.inDegree v : ℝ))).trans hA_sum_eq
    have hH_sum :
        (H.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ) + 2 * δ * (n : ℝ)) ≤
          ∑ v ∈ H, (T.inDegree v : ℝ) := by
      calc
        (H.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ) + 2 * δ * (n : ℝ))
          = ∑ _v ∈ H, ((1 / 4 - δ ^ 2) * (n : ℝ) + 2 * δ * (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ H, (T.inDegree v : ℝ) := Finset.sum_le_sum fun v hv ↦ by
            have hv_ge := (Finset.mem_filter.mp hv).2
            have hsq_nn : 0 ≤ δ ^ 2 * (n : ℝ) := by positivity
            linarith
    have hL_sum :
        (L.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ)) ≤ ∑ v ∈ L, (T.inDegree v : ℝ) := by
      calc
        (L.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ))
          = ∑ _v ∈ L, (1 / 4 - δ ^ 2) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ L, (T.inDegree v : ℝ) := Finset.sum_le_sum fun v _ ↦
            hdeg.trans (Nat.cast_le.mpr (T.minSemidegree_le_inDegree v))
    have hcomb :
        2 * ((A.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ)) + (H.card : ℝ) * (2 * δ * (n : ℝ))) ≤
          (A.card : ℝ) * ((A.card : ℝ) - 1) := by
      have h1 :
          (A.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ)) + (H.card : ℝ) * (2 * δ * (n : ℝ)) =
            (H.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ) + 2 * δ * (n : ℝ)) +
              (L.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ)) := by
        rw [← hHL_card]; ring
      calc
        2 * ((A.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ)) + (H.card : ℝ) * (2 * δ * (n : ℝ)))
          ≤ 2 * (A.card.choose 2 : ℝ) := by linarith [h1, hH_sum, hL_sum, hHL_sum]
        _ = (A.card : ℝ) * ((A.card : ℝ) - 1) := real_two_mul_choose_two hA_pos
    have hH_mul :
        (H.card : ℝ) * (4 * δ * (n : ℝ)) ≤ (δ * (n : ℝ)) * (4 * δ * (n : ℝ)) := by
      have hdiff : (A.card : ℝ) - 1 - (1 / 2 - 2 * δ ^ 2) * (n : ℝ) ≤ 4 * δ ^ 2 * (n : ℝ) := by
        linarith [hA_hi]
      have hA_nn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      have h4δ2_nn : 0 ≤ 4 * δ ^ 2 * (n : ℝ) := by positivity
      calc
        (H.card : ℝ) * (4 * δ * (n : ℝ))
          ≤ (A.card : ℝ) * ((A.card : ℝ) - 1 - (1 / 2 - 2 * δ ^ 2) * (n : ℝ)) := by
            linarith [hcomb, show (A.card : ℝ) * ((A.card : ℝ) - 1 -
                (1 / 2 - 2 * δ ^ 2) * (n : ℝ)) =
              (A.card : ℝ) * ((A.card : ℝ) - 1) -
                2 * ((A.card : ℝ) * ((1 / 4 - δ ^ 2) * (n : ℝ))) by ring]
        _ ≤ (A.card : ℝ) * (4 * δ ^ 2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiff hA_nn
        _ ≤ (n : ℝ) * (4 * δ ^ 2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hA_le_n h4δ2_nn
        _ = (δ * (n : ℝ)) * (4 * δ * (n : ℝ)) := by ring
    have hH_le : (H.card : ℝ) ≤ δ * (n : ℝ) :=
      le_of_mul_le_mul_right hH_mul (by positivity)
    have h2δ2_le : 2 * δ ^ 2 * (n : ℝ) ≤ δ * (n : ℝ) := by
      have hδ_diff : 2 * δ ^ 2 ≤ δ := by
        have hpos_prod : 0 < δ * (1 - 2 * δ) := mul_pos hδ₀ (by linarith)
        linarith [show δ * (1 - 2 * δ) = δ - 2 * δ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hδ_diff hn_pos.le
    have hL_lo : (1 / 2 - 2 * δ) * (n : ℝ) ≤ (L.card : ℝ) := by
      linarith [hA_lo, hHL_card, hH_le, h2δ2_le]
    have hL_sub :
        (L : Set V) ⊆ {v : V | (T.inDegree v : ℝ) < (1 / 4 + 2 * δ) * (n : ℝ)} := by
      intro v hv
      simp only [Finset.mem_coe, L, Finset.mem_filter, not_le] at hv
      exact hv.2
    have hL_ncard :
        (L.card : ℝ) ≤
          ({v : V | (T.inDegree v : ℝ) < (1 / 4 + 2 * δ) * (n : ℝ)}.ncard : ℝ) := by
      rw [← Set.ncard_coe_finset L]
      exact_mod_cast Set.ncard_le_ncard hL_sub (Set.toFinite _)
    exact hL_lo.trans hL_ncard

end Stability

/-! ### 2. High-Probability Hamiltonicity Without Almost-Directed Cuts -/

section BidenseHamiltonicity

private lemma nat_div_four_le_floor_sub_div_four_add {n t : ℕ} (ht : 1 ≤ t) :
    (((n + 2) / 4 : ℕ) : ℤ) ≤ ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) := by
  set k : ℤ := ⌊((n : ℝ) - 1 - (t : ℝ)) / 4⌋
  have hk : ((n : ℝ) - 1 - (t : ℝ)) / 4 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hk4 : (n : ℝ) - 1 - (t : ℝ) < 4 * (k : ℝ) + 4 := by linarith
  have hint : (n : ℤ) - 1 - (t : ℤ) < 4 * k + 4 := by exact_mod_cast hk4
  omega

/-- Deterministic cut extraction: if more than `(1 / 2 - 3 * (ε / 40)) * |V|` vertices of a
tournament `T` have indegree at most `(1 / 4 + 3 * (ε / 40)) * |V|`, then for sufficiently large
`|V|`, `T` admits a balanced bipartition `(A, B)` with `(1 - ε) * |A| * |B| ≤ e_T(A, B)`. -/
private lemma exists_almostDirectedCut_of_many_low_inDegree
    {V : Type*} [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hcard2 : 2 ≤ Fintype.card V)
    (hcard_ε : 1 ≤ 6 * (ε / 40) * (Fintype.card V : ℝ))
    (hhigh : (1 / 2 - 3 * (ε / 40)) * (Fintype.card V : ℝ) <
      ({v : V | (T.inDegree v : ℝ) ≤ (1 / 4 + 3 * (ε / 40)) * (Fintype.card V : ℝ)}.ncard : ℝ)) :
    ∃ A B : Finset V, IsBalancedBipartition A B ∧
      (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (T.arcCountBetween A B : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  set δ : ℝ := ε / 40
  set α : ℝ := 1 / 2 - 3 * δ
  set β : ℝ := 1 / 4 + 3 * δ
  have hδ₀ : 0 < δ := by dsimp only [δ]; positivity
  let X : Finset V := Finset.univ.filter fun v : V ↦ (T.inDegree v : ℝ) ≤ β * (n : ℝ)
  have hX_coe : (X : Set V) = {v : V | (T.inDegree v : ℝ) ≤ β * (n : ℝ)} := by
    ext v; simp [X]
  have hX_card : α * (n : ℝ) < (X.card : ℝ) := by
    rwa [← hX_coe, Set.ncard_coe_finset] at hhigh
  obtain ⟨A, B, hbal, hAcard, hinter⟩ := exists_isBalancedBipartition_inter_card_ge hcard2 X
  have hn1 : 1 ≤ n := by omega
  have hn_div2 : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
    have hnat : n - 1 ≤ 2 * (n / 2) := by omega
    have hreal : ((n - 1 : ℕ) : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [Nat.cast_sub hn1] using hreal
  have hmin_ge : α * (n : ℝ) ≤ ((min X.card (n / 2) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min hX_card.le (by dsimp only [α]; linarith)
  let AX : Finset V := A.filter fun v ↦ v ∈ X
  have hAX_coe : (AX : Set V) = (A : Set V) ∩ (X : Set V) := by ext v; simp [AX]
  have hAX_card : α * (n : ℝ) ≤ (AX.card : ℝ) := by
    refine hmin_ge.trans ?_
    rw [← Set.ncard_coe_finset AX, hAX_coe]
    exact_mod_cast hinter
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard2
  have h1β_nn : 0 ≤ (1 - β) * (n : ℝ) - 1 := by
    have hβ_hi : β ≤ 13 / 40 := by dsimp only [β, δ]; linarith
    have hmul : (27 / 40 : ℝ) * (n : ℝ) ≤ (1 - β) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hsum_out :
      (α * (n : ℝ)) * ((1 - β) * (n : ℝ) - 1) ≤ ∑ v ∈ A, (T.outDegree v : ℝ) := by
    calc
      (α * (n : ℝ)) * ((1 - β) * (n : ℝ) - 1)
        ≤ (AX.card : ℝ) * ((1 - β) * (n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hAX_card h1β_nn
      _ = ∑ _v ∈ AX, ((1 - β) * (n : ℝ) - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ AX, (T.outDegree v : ℝ) := Finset.sum_le_sum fun v hv ↦ by
          have hvX : (T.inDegree v : ℝ) ≤ β * (n : ℝ) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
          have hdeg_sum : (T.outDegree v : ℝ) + (T.inDegree v : ℝ) = (n : ℝ) - 1 := by
            have h : T.outDegree v + T.inDegree v + 1 = n := by
              have h0 := hT.outDegree_add_inDegree v
              omega
            have hr : ((T.outDegree v + T.inDegree v + 1 : ℕ) : ℝ) = (n : ℝ) :=
              congrArg Nat.cast h
            push_cast at hr
            linarith
          linarith
      _ ≤ ∑ v ∈ A, (T.outDegree v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A)
            fun _ _ _ ↦ Nat.cast_nonneg _
  obtain ⟨-, -, hdisjAB, hunivAB, -, -⟩ := isBalancedBipartition_iff.mp hbal
  have hsum_eq :
      ∑ v ∈ A, (T.outDegree v : ℝ) = (A.card.choose 2 : ℝ) + (T.arcCountBetween A B : ℝ) := by
    exact_mod_cast hT.sum_outDegree_eq_choose_two_add_arcCountBetween hdisjAB hunivAB
  have hch_le : 8 * (A.card.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hch_nat : 8 * A.card.choose 2 ≤ n * n := by
      have hAc : A.card = n / 2 := hAcard
      rw [hAc]
      calc
        8 * (n / 2).choose 2
          = 4 * (2 * ((n / 2) * (n / 2 - 1) / 2)) := by rw [Nat.choose_two_right]; ring
        _ ≤ 4 * ((n / 2) * (n / 2 - 1)) := Nat.mul_le_mul_left 4 (Nat.mul_div_le _ 2)
        _ ≤ 4 * ((n / 2) * (n / 2)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        _ = (2 * (n / 2)) * (2 * (n / 2)) := by ring
        _ ≤ n * n := Nat.mul_le_mul (Nat.mul_div_le n 2) (Nat.mul_div_le n 2)
    have hreal : ((8 * A.card.choose 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr hch_nat
    simpa [Nat.cast_mul, sq] using hreal
  have hAB_sum : (A.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by
    exact_mod_cast hbal.card_add_card
  have hAB_prod : (A.card : ℝ) * (B.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    have hsq : 0 ≤ ((A.card : ℝ) - (B.card : ℝ)) ^ 2 := sq_nonneg _
    have hid_ab :
        ((A.card : ℝ) + (B.card : ℝ)) ^ 2 - 4 * ((A.card : ℝ) * (B.card : ℝ)) =
          ((A.card : ℝ) - (B.card : ℝ)) ^ 2 := by ring
    rw [hAB_sum] at hid_ab
    linarith
  have hslack :
      (1 - ε) * ((n : ℝ) ^ 2 / 4) ≤
        (α * (n : ℝ)) * ((1 - β) * (n : ℝ) - 1) - (n : ℝ) ^ 2 / 8 := by
    have hid :
        (α * (n : ℝ)) * ((1 - β) * (n : ℝ) - 1) - (n : ℝ) ^ 2 / 8 -
            (1 - ε) * ((n : ℝ) ^ 2 / 4) =
          (n : ℝ) * ((25 / 24) * (6 * δ * (n : ℝ) - 1) +
            13 / 24 + 9 * δ ^ 2 * (n : ℝ) + 3 * δ) := by
      dsimp only [α, β, δ]
      ring
    have hterm_nn :
        0 ≤ (25 / 24) * (6 * δ * (n : ℝ) - 1) + 13 / 24 + 9 * δ ^ 2 * (n : ℝ) + 3 * δ := by
      have h6 : 0 ≤ 6 * δ * (n : ℝ) - 1 := by linarith
      have h9 : 0 ≤ 9 * δ ^ 2 * (n : ℝ) := by positivity
      linarith
    have hprod_nn :
        0 ≤ (n : ℝ) * ((25 / 24) * (6 * δ * (n : ℝ) - 1) +
          13 / 24 + 9 * δ ^ 2 * (n : ℝ) + 3 * δ) :=
      mul_nonneg (Nat.cast_nonneg n) hterm_nn
    linarith
  refine ⟨A, B, hbal, ?_⟩
  have h1ε_pos : 0 < 1 - ε := by linarith
  have hmul_ab : (1 - ε) * ((A.card : ℝ) * (B.card : ℝ)) ≤ (1 - ε) * ((n : ℝ) ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left hAB_prod h1ε_pos.le
  linarith [show (1 - ε) * (A.card : ℝ) * (B.card : ℝ) =
    (1 - ε) * ((A.card : ℝ) * (B.card : ℝ)) by ring]

/-- Deterministic Hamiltonicity deduction on a sampled subset `S` satisfying both the induced
semidegree lower bound `(1 / 4 - δ ^ 2) * |S|` and the low-indegree vertex-count upper bound. -/
private lemma isHamiltonian_induce_of_good_sample
    {V : Type*} [Finite V] {T : Digraph V} (hT : T.IsTournament)
    {δ η₂ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hη₂ : η₂ ≤ δ / 2)
    {S : Set V} (hS_ne : S.Nonempty)
    (hdeg_S : ∀ v ∈ S,
      (1 / 4 - δ ^ 2) * (S.ncard : ℝ) ≤ ((T.outNeighborSet v ∩ S).ncard : ℝ) ∧
      (1 / 4 - δ ^ 2) * (S.ncard : ℝ) ≤ ((T.inNeighborSet v ∩ S).ncard : ℝ))
    (hlow_S :
      ({v ∈ S |
        ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤
          ((1 / 4 + 3 * δ) - δ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
        ((1 / 2 - 3 * δ) + η₂) * (S.ncard : ℝ)) :
    (T.induce S).IsHamiltonian := by
  let _ : Fintype S := Fintype.ofFinite S
  have hcardS : (Fintype.card S : ℝ) = (S.ncard : ℝ) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hs_pos : 0 < (S.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite S)).mpr hS_ne)
  have hminS : (1 / 4 - δ ^ 2) * (Fintype.card S : ℝ) ≤ ((T.induce S).minSemidegree : ℝ) := by
    rw [hcardS, ← induceMinSemidegree_eq_minSemidegree T S, real_le_induceMinSemidegree_iff hS_ne]
    exact hdeg_S
  by_contra hnot_ham
  have hstab :=
    IsTournament.le_ncard_inDegree_lt_of_not_isHamiltonian (hT.induce S) hδ₀ hδ₁ hminS hnot_ham
  rw [hcardS] at hstab
  have himg_sub :
      Subtype.val ''
        {u : S | ((T.induce S).inDegree u : ℝ) < (1 / 4 + 2 * δ) * (S.ncard : ℝ)} ⊆
        {v ∈ S |
          ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ ((1 / 4 + 3 * δ) - δ) * (S.ncard : ℝ)} := by
    rintro _ ⟨u, hu, rfl⟩
    simp only [Set.mem_ofPred_eq, inDegree_induce_eq_ncard] at hu
    exact ⟨u.2, by linarith⟩
  have hncard_le :
      ({u : S | ((T.induce S).inDegree u : ℝ) < (1 / 4 + 2 * δ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
        ({v ∈ S |
          ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤
            ((1 / 4 + 3 * δ) - δ) * (S.ncard : ℝ)}.ncard : ℝ) := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact_mod_cast Set.ncard_le_ncard himg_sub (Set.toFinite _)
  have hlt :
      ((1 / 2 - 3 * δ) + η₂) * (S.ncard : ℝ) < (1 / 2 - 2 * δ) * (S.ncard : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith) hs_pos
  linarith

/-- **High-probability Hamiltonicity of `T_p` under `(Fintype.card V + 2) / 4 ≤ T.minSemidegree`
without almost-directed cuts**: for all `p, ε ∈ (0, 1)` and `σ > 0`, there exists `N : ℕ` such
that every tournament `T` on a finite vertex type `V` with `N ≤ Fintype.card V`,
`(Fintype.card V + 2) / 4 ≤ T.minSemidegree`, and no balanced bipartition `(A, B)` satisfying
`(1 - ε) * A.card * B.card ≤ T.arcCountBetween A B` has `setBer(Set.univ, p)`-probability at least
`1 - σ` that `T.induce S` is Hamiltonian. -/
theorem IsTournament.eventually_setBernoulli_isHamiltonian_of_div_four_le
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        (Fintype.card V + 2) / 4 ≤ T.minSemidegree →
        (¬ ∃ A B : Finset V, IsBalancedBipartition A B ∧
          (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (T.arcCountBetween A B : ℝ)) →
        1 - σ ≤ (setBer((Set.univ : Set V), p)).real
          {S : Set V | (T.induce S).IsHamiltonian} := by
  let δ : ℝ := ε / 40
  have hδ₀ : 0 < δ := by dsimp only [δ]; positivity
  have hδ₁ : δ < 1 / 2 := by dsimp only [δ]; linarith
  have hδ_lt1 : δ < 1 := by linarith
  let α : ℝ := 1 / 2 - 3 * δ
  let β : ℝ := 1 / 4 + 3 * δ
  have hα₀ : 0 < α := by dsimp only [α, δ]; linarith
  have hα₁ : α < 1 := by dsimp only [α, δ]; linarith
  have hβ₀ : 0 < β := by dsimp only [β, δ]; linarith
  have hβ₁ : β < 1 := by dsimp only [β, δ]; linarith
  let η₁ : ℝ := min (δ ^ 2 / 2) (σ / 2)
  have hη₁_pos : 0 < η₁ := lt_min (by positivity) (by positivity)
  let η₂ : ℝ := min (δ / 2) (σ / 2)
  have hη₂_pos : 0 < η₂ := lt_min (by positivity) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_setBernoulli_degree_ratio_sub_le hp₀ hp₁ hη₁_pos
  obtain ⟨N₂, hN₂⟩ := IsTournament.eventually_setBernoulli_low_inDegree_ncard_le
    hp₀ hp₁ hα₀ hα₁ hβ₀ hβ₁ hδ₀ hδ_lt1 hη₂_pos
  let N₀ : ℕ := max 2 (max (Nat.ceil (1 / (6 * δ))) (Nat.ceil (1 / (2 * δ ^ 2))))
  refine ⟨max N₀ (max N₁ N₂), fun V _ hcard T hT hdeg hno_cut ↦ ?_⟩
  have hcard₀ : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hcard
  have hcard₁ : N₁ ≤ Fintype.card V :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hcard)
  have hcard₂ : N₂ ≤ Fintype.card V :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hcard)
  have hcard2 : 2 ≤ Fintype.card V := (le_max_left _ _).trans hcard₀
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_6δ : 1 ≤ 6 * δ * (n : ℝ) := by
    have hceil : Nat.ceil (1 / (6 * δ)) ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hcard₀)
    have hle : 1 / (6 * δ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
    have hmul := (div_le_iff₀ (by positivity)).mp hle
    linarith
  have hcard_2δ2 : 1 ≤ 2 * δ ^ 2 * (n : ℝ) := by
    have hceil : Nat.ceil (1 / (2 * δ ^ 2)) ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hcard₀)
    have hle : 1 / (2 * δ ^ 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
    have hmul := (div_le_iff₀ (by positivity)).mp hle
    linarith
  by_cases hlow_gt :
      α * (n : ℝ) < ({v : V | (T.inDegree v : ℝ) ≤ β * (n : ℝ)}.ncard : ℝ)
  · exact False.elim (hno_cut
      (exists_almostDirectedCut_of_many_low_inDegree hT hε₀ hε₁ hcard2 hcard_6δ hlow_gt))
  · have hlow_le : ({v : V | (T.inDegree v : ℝ) ≤ β * (n : ℝ)}.ncard : ℝ) ≤ α * (n : ℝ) :=
      not_lt.mp hlow_gt
    set μ := setBer((Set.univ : Set V), p)
    let E₁ : Set (Set V) :=
      {S : Set V | S.Nonempty ∧
        ∀ v ∈ S,
          |(((T.inNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
            (T.inDegree v : ℝ) / (n : ℝ)| ≤ η₁ ∧
          |(((T.outNeighborSet v ∩ S).ncard : ℝ) / (S.ncard : ℝ)) -
            (T.outDegree v : ℝ) / (n : ℝ)| ≤ η₁}
    let E₂ : Set (Set V) :=
      {S : Set V |
        ({v ∈ S |
          ((T.inNeighborSet v ∩ S).ncard : ℝ) ≤ (β - δ) * (S.ncard : ℝ)}.ncard : ℝ) ≤
          (α + η₂) * (S.ncard : ℝ)}
    let G : Set (Set V) := {S : Set V | (T.induce S).IsHamiltonian}
    have hmin_ratio : 1 / 4 - δ ^ 2 / 2 ≤ (T.minSemidegree : ℝ) / (n : ℝ) := by
      have h4_nat : n ≤ 4 * T.minSemidegree + 1 := by omega
      have h4_real : (n : ℝ) ≤ 4 * (T.minSemidegree : ℝ) + 1 := by exact_mod_cast h4_nat
      rw [le_div_iff₀ hn_pos]
      linarith
    have hsub : E₁ ∩ E₂ ⊆ G := by
      rintro S ⟨⟨hS_ne, hS_deg⟩, hS_low⟩
      have hs_pos : 0 < (S.ncard : ℝ) :=
        Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite S)).mpr hS_ne)
      have hη₁_le : η₁ ≤ δ ^ 2 / 2 := min_le_left _ _
      have hdeg_S : ∀ v ∈ S,
          (1 / 4 - δ ^ 2) * (S.ncard : ℝ) ≤ ((T.outNeighborSet v ∩ S).ncard : ℝ) ∧
          (1 / 4 - δ ^ 2) * (S.ncard : ℝ) ≤ ((T.inNeighborSet v ∩ S).ncard : ℝ) := by
        intro v hvS
        obtain ⟨hin_abs, hout_abs⟩ := hS_deg v hvS
        have hin_v : 1 / 4 - δ ^ 2 / 2 ≤ (T.inDegree v : ℝ) / (n : ℝ) :=
          hmin_ratio.trans ((div_le_div_iff_of_pos_right hn_pos).mpr
            (Nat.cast_le.mpr (T.minSemidegree_le_inDegree v)))
        have hout_v : 1 / 4 - δ ^ 2 / 2 ≤ (T.outDegree v : ℝ) / (n : ℝ) :=
          hmin_ratio.trans ((div_le_div_iff_of_pos_right hn_pos).mpr
            (Nat.cast_le.mpr (T.minSemidegree_le_outDegree v)))
        have hin_lo := (abs_le.mp hin_abs).1
        have hout_lo := (abs_le.mp hout_abs).1
        exact ⟨(le_div_iff₀ hs_pos).mp (by linarith), (le_div_iff₀ hs_pos).mp (by linarith)⟩
      exact isHamiltonian_induce_of_good_sample hT hδ₀ hδ₁ (min_le_left _ _) hS_ne hdeg_S hS_low
    have hE₁_prob : 1 - η₁ ≤ μ.real E₁ := hN₁ V hcard₁ T
    have hE₂_prob : 1 - η₂ ≤ μ.real E₂ := hN₂ V hcard₂ T hT hlow_le
    have hE₁c : μ.real E₁ᶜ ≤ σ / 2 := by
      rw [probReal_compl_eq_one_sub (Set.toFinite E₁).countable.measurableSet]
      linarith [min_le_right (δ ^ 2 / 2) (σ / 2)]
    have hE₂c : μ.real E₂ᶜ ≤ σ / 2 := by
      rw [probReal_compl_eq_one_sub (Set.toFinite E₂).countable.measurableSet]
      linarith [min_le_right (δ / 2) (σ / 2)]
    have hGc : μ.real Gᶜ ≤ σ := by
      calc
        μ.real Gᶜ ≤ μ.real (E₁ ∩ E₂)ᶜ :=
          measureReal_mono (Set.compl_subset_compl.mpr hsub) (measure_ne_top _ _)
        _ = μ.real (E₁ᶜ ∪ E₂ᶜ) := by rw [Set.compl_inter]
        _ ≤ μ.real E₁ᶜ + μ.real E₂ᶜ := measureReal_union_le _ _
        _ ≤ σ / 2 + σ / 2 := add_le_add hE₁c hE₂c
        _ = σ := add_halves σ
    have hcompl : μ.real Gᶜ = 1 - μ.real G :=
      probReal_compl_eq_one_sub (Set.toFinite G).countable.measurableSet
    linarith

/-- **High-probability Hamiltonicity of `T_p` without almost-directed balanced bipartitions
(quantitative form)**: for all `p, ε ∈ (0, 1)`, `t ≥ 1`, and `σ > 0`, there exists `N : ℕ` such
that for every finite vertex type `V` with `N ≤ Fintype.card V` and every tournament `T : Digraph V`
satisfying `⌊(Fintype.card V - 1 - t) / 4⌋ + t ≤ T.minSemidegree` and admitting no balanced
bipartition `(A, B)` with `(1 - ε) * A.card * B.card ≤ T.arcCountBetween A B`, the random induced
subtournament `T.induce S` under `setBer(Set.univ, p)` is Hamiltonian with probability at least
`1 - σ`. -/
theorem IsTournament.eventually_setBernoulli_isHamiltonian_of_not_almostDirectedCut
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {t : ℕ} (ht : 1 ≤ t) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (V : Type*) [Fintype V], N ≤ Fintype.card V →
      ∀ (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (T.minSemidegree : ℤ) →
        (¬ ∃ A B : Finset V, IsBalancedBipartition A B ∧
          (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (T.arcCountBetween A B : ℝ)) →
        1 - σ ≤ (setBer((Set.univ : Set V), p)).real
          {S : Set V | (T.induce S).IsHamiltonian} := by
  obtain ⟨N, hN⟩ :=
    IsTournament.eventually_setBernoulli_isHamiltonian_of_div_four_le hp₀ hp₁ hε₀ hε₁ hσ
  refine ⟨N, fun V _ hcard T hT hdeg hno_cut ↦ hN V hcard T hT ?_ hno_cut⟩
  exact Int.ofNat_le.mp ((nat_div_four_le_floor_sub_div_four_add ht).trans hdeg)

private lemma iso_minSemidegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.minSemidegree = E.minSemidegree := by
  have hout : Set.range D.outDegree = Set.range E.outDegree :=
    (congrArg Set.range (funext fun u ↦ (φ.outDegree_eq u).symm)).trans
      (φ.toEquiv.surjective.range_comp E.outDegree)
  have hin : Set.range D.inDegree = Set.range E.inDegree :=
    (congrArg Set.range (funext fun u ↦ (φ.inDegree_eq u).symm)).trans
      (φ.toEquiv.surjective.range_comp E.inDegree)
  rw [minSemidegree_def, minSemidegree_def, minOutDegree_def, minOutDegree_def,
    minInDegree_def, minInDegree_def, hout, hin]

private lemma iso_arcCountBetween_map {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (A B : Finset V) :
    E.arcCountBetween (A.map φ.toEquiv.toEmbedding) (B.map φ.toEquiv.toEmbedding) =
      D.arcCountBetween A B := by
  classical
  rw [arcCountBetween_eq_card_filter, arcCountBetween_eq_card_filter]
  refine (Finset.card_bij (fun p _ ↦ (φ p.1, φ p.2))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_) (fun q hq ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨Finset.mem_map.mpr ⟨p.1, hp.1.1, rfl⟩,
      Finset.mem_map.mpr ⟨p.2, hp.1.2, rfl⟩⟩, φ.map_rel_iff.mpr hp.2⟩
  · exact Prod.ext (φ.injective (Prod.mk.inj hEq).1) (φ.injective (Prod.mk.inj hEq).2)
  · simp only [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨a, haA, hφa⟩ := Finset.mem_map.mp hq.1.1
    obtain ⟨b, hbB, hφb⟩ := Finset.mem_map.mp hq.1.2
    refine ⟨(a, b), ?_, Prod.ext hφa hφb⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨haA, hbB⟩, φ.map_rel_iff.mp ?_⟩
    change E.Adj (φ.toEquiv.toEmbedding a) (φ.toEquiv.toEmbedding b)
    rw [hφa, hφb]
    exact hq.2

private lemma iso_isBalancedBipartition_map {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {A B : Finset V} (h : IsBalancedBipartition A B) :
    IsBalancedBipartition (A.map φ.toEquiv.toEmbedding) (B.map φ.toEquiv.toEmbedding) := by
  obtain ⟨hA, hB, hdisj, huniv, hAB, hBA⟩ := isBalancedBipartition_iff.mp h
  have hdisj_map : Disjoint (A.map φ.toEquiv.toEmbedding) (B.map φ.toEquiv.toEmbedding) := by
    refine Finset.disjoint_left.mpr fun w hwA hwB ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hwA
    obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp hwB
    exact Finset.disjoint_left.mp hdisj ha (φ.injective hEq ▸ hb)
  refine isBalancedBipartition_iff.mpr ⟨hA.map, hB.map, hdisj_map, ?_,
    by simpa using hAB, by simpa using hBA⟩
  ext w
  simp only [Set.mem_union, Finset.mem_coe, Finset.mem_map_equiv, Set.mem_univ, iff_true]
  have hw : φ.symm w ∈ (A : Set V) ∪ (B : Set V) := huniv ▸ Set.mem_univ _
  exact hw

/-- **High-probability Hamiltonicity of `T_p` without almost-directed balanced bipartitions
(`o(1)` sequence form)**: for all `p, ε ∈ (0, 1)` and `t ≥ 1`, there exists a nonnegative sequence
`err : ℕ → ℝ` tending to `0` at `Filter.atTop` such that for every finite vertex type `V` and
every tournament `T : Digraph V` satisfying `⌊(Fintype.card V - 1 - t) / 4⌋ + t ≤ T.minSemidegree`
and admitting no balanced bipartition `(A, B)` with
`(1 - ε) * A.card * B.card ≤ T.arcCountBetween A B`, the random induced subtournament `T.induce S`
under `setBer(Set.univ, p)` is Hamiltonian with probability at least `1 - err (Fintype.card V)`. -/
theorem IsTournament.exists_tendsto_zero_isHamiltonian_of_not_almostDirectedCut
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    ∃ err : ℕ → ℝ,
      Filter.Tendsto err Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, 0 ≤ err n) ∧
      ∀ (V : Type u) [Fintype V] (T : Digraph V), T.IsTournament →
        ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (T.minSemidegree : ℤ) →
        (¬ ∃ A B : Finset V, IsBalancedBipartition A B ∧
          (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (T.arcCountBetween A B : ℝ)) →
        1 - err (Fintype.card V) ≤
          (setBer((Set.univ : Set V), p)).real {S : Set V | (T.induce S).IsHamiltonian} := by
  let P : ∀ {V : Type u} [Fintype V], Digraph V → Prop := fun {V} _ D ↦
    ⌊((Fintype.card V : ℝ) - 1 - (t : ℝ)) / 4⌋ + (t : ℤ) ≤ (D.minSemidegree : ℤ) ∧
      ¬ ∃ A B : Finset V, IsBalancedBipartition A B ∧
        (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤ (D.arcCountBetween A B : ℝ)
  let f : ∀ {V : Type u} [Fintype V], Digraph V → ℝ := fun {V} _ D ↦
    1 - (setBer((Set.univ : Set V), p)).real {S : Set V | (D.induce S).IsHamiltonian}
  have hP_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → P D → P E := by
    intro V W _ _ D E φ ⟨hdeg, hno_cut⟩
    have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
    refine ⟨?_, fun ⟨A', B', hbal', harc'⟩ ↦ hno_cut ?_⟩
    · rw [← hcard, ← iso_minSemidegree_eq φ]; exact hdeg
    · refine ⟨A'.map φ.symm.toEquiv.toEmbedding, B'.map φ.symm.toEquiv.toEmbedding,
        iso_isBalancedBipartition_map φ.symm hbal', ?_⟩
      rw [Finset.card_map, Finset.card_map, iso_arcCountBetween_map φ.symm A' B']
      exact harc'
  have hf_iso : ∀ {V W : Type u} [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W},
      D.Iso E → f D = f E := by
    intro V W _ _ D E φ
    dsimp only [f]
    congr 1
    rw [← setBernoulli_real_equiv_image_eq φ.toEquiv p]
    congr 1
    ext S
    let eS : S ≃ (φ.toEquiv '' S) :=
      { toFun := fun x ↦ ⟨φ x.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨φ.symm y.1, by
          obtain ⟨x, hxS, hφx⟩ := y.2
          have hx_eq : x = φ.symm y.1 := by
            rw [← hφx]; exact (φ.symm_apply_apply x).symm
          rwa [← hx_eq]⟩
        left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
    let ψ : (D.induce S).Iso (E.induce (φ.toEquiv '' S)) :=
      { toEquiv := eS
        map_rel_iff' := fun {x y} ↦ by
          rw [induce_adj, induce_adj]
          exact φ.map_rel_iff }
    exact ψ.isHamiltonian_iff
  have hev : ∀ σ : ℝ, 0 < σ → ∃ N : ℕ, ∀ (V : Type u) [Fintype V],
      N ≤ Fintype.card V → ∀ (T : Digraph V), T.IsTournament → P T → f T ≤ σ := by
    intro σ hσ
    obtain ⟨N, hN⟩ :=
      IsTournament.eventually_setBernoulli_isHamiltonian_of_not_almostDirectedCut
        hp₀ hp₁ hε₀ hε₁ ht hσ
    exact ⟨N, fun V _ hcard T hT ⟨hdeg, hno_cut⟩ ↦ by
      dsimp only [f]
      linarith [hN V hcard T hT hdeg hno_cut]⟩
  obtain ⟨err, herr_tend, herr_nn, hbound⟩ :=
    IsTournament.exists_tendsto_zero_le_of_eventually hP_iso hf_iso hev
  exact ⟨err, herr_tend, herr_nn, fun V _ T hT hdeg hno_cut ↦ by
    have h := hbound V T hT ⟨hdeg, hno_cut⟩
    dsimp only [f] at h
    linarith⟩

end BidenseHamiltonicity

/-! ### 3. Regular Rotational Tournaments and Joint Non-Vacuity Witness -/

section RotationalWitness

/-- Across every balanced bipartition `(A, B)` of `Fin (2 * m + 1)`, the regular rotational
tournament `rotationalTournament m` directs exactly half of the crossing arcs from `A` to `B`:
`2 * (rotationalTournament m).arcCountBetween A B = A.card * B.card`. -/
theorem two_mul_arcCountBetween_rotationalTournament_of_isBalancedBipartition
    {m : ℕ} {A B : Finset (Fin (2 * m + 1))} (hbal : IsBalancedBipartition A B) :
    2 * (rotationalTournament m).arcCountBetween A B = A.card * B.card := by
  obtain ⟨hAne, -, hdisj, huniv, hAB, hBA⟩ := isBalancedBipartition_iff.mp hbal
  have hsum :=
    (isTournament_rotationalTournament m).sum_outDegree_eq_choose_two_add_arcCountBetween
      hdisj huniv
  simp only [outDegree_rotationalTournament, Finset.sum_const, smul_eq_mul] at hsum
  have hcard : A.card + B.card = 2 * m + 1 := by
    simpa [Fintype.card_fin] using hbal.card_add_card
  have hch : 2 * A.card.choose 2 = A.card * (A.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self A.card)
  rcases (show (A.card = m ∧ B.card = m + 1) ∨ (A.card = m + 1 ∧ B.card = m) by omega) with
    ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have hm1 : 1 ≤ m := by
      have hpos : 1 ≤ A.card := Finset.one_le_card.mpr hAne
      omega
    rw [hA] at hsum hch
    rw [hA, hB]
    have hmul : m * (m - 1) + m = m * m := by
      calc
        m * (m - 1) + m = m * (m - 1 + 1) := by ring
        _ = m * m := by rw [Nat.sub_add_cancel hm1]
    have hmul2 : m * (m + 1) = m * m + m := by ring
    omega
  · rw [hA] at hsum hch
    rw [hA, hB]
    have h1 : (m + 1) * (m + 1 - 1) = (m + 1) * m := rfl
    rw [h1] at hch
    have hcomm : (m + 1) * m = m * (m + 1) := Nat.mul_comm _ _
    omega

/-- For every `m : ℕ` and every `ε < 1 / 2`, `rotationalTournament m` admits no balanced
bipartition `(A, B)` satisfying
`(1 - ε) * A.card * B.card ≤ (rotationalTournament m).arcCountBetween A B`. -/
theorem not_almostDirectedCut_rotationalTournament {m : ℕ} {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ ∃ A B : Finset (Fin (2 * m + 1)), IsBalancedBipartition A B ∧
      (1 - ε) * (A.card : ℝ) * (B.card : ℝ) ≤
        ((rotationalTournament m).arcCountBetween A B : ℝ) := by
  rintro ⟨A, B, hbal, harc⟩
  obtain ⟨hAne, hBne, -, -, -, -⟩ := isBalancedBipartition_iff.mp hbal
  have h2 :=
    congrArg (Nat.cast : ℕ → ℝ)
      (two_mul_arcCountBetween_rotationalTournament_of_isBalancedBipartition hbal)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h2
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBne.card_pos
  have hprod_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := mul_pos hA_pos hB_pos
  have hlt :
      (1 / 2 : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) <
        (1 - ε) * ((A.card : ℝ) * (B.card : ℝ)) :=
    mul_lt_mul_of_pos_right (by linarith) hprod_pos
  linarith [show (1 - ε) * (A.card : ℝ) * (B.card : ℝ) =
    (1 - ε) * ((A.card : ℝ) * (B.card : ℝ)) by ring]

/-- **Intended-domain `[Nontrivial]` non-vacuity witness on regular rotational tournaments**:
there exists `m ≥ 2` such that `rotationalTournament m` on `Fin (2 * m + 1)` is a nontrivial
regular tournament admitting balanced bipartitions, satisfying the exact semidegree threshold
`⌊(|V| - 1 - 1) / 4⌋ + 1 ≤ minSemidegree` (`t = 1`), having no `(1 - 1 / 4)`-almost-directed
balanced bipartition (`ε = 1 / 4`), and having uniform `p = 1 / 2` random induced subtournament
Hamiltonian with probability at least `9 / 10`. -/
theorem exists_nontrivial_rotationalTournament_bidense_witness :
    ∃ (m : ℕ) (_ : Nontrivial (Fin (2 * m + 1))),
      2 ≤ m ∧
      (rotationalTournament m).IsTournament ∧
      (∃ A B : Finset (Fin (2 * m + 1)), IsBalancedBipartition A B) ∧
      ⌊((Fintype.card (Fin (2 * m + 1)) : ℝ) - 1 - ((1 : ℕ) : ℝ)) / 4⌋ + ((1 : ℕ) : ℤ) ≤
        ((rotationalTournament m).minSemidegree : ℤ) ∧
      (¬ ∃ A B : Finset (Fin (2 * m + 1)), IsBalancedBipartition A B ∧
        (1 - (1 / 4 : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ≤
          ((rotationalTournament m).arcCountBetween A B : ℝ)) ∧
      (9 / 10 : ℝ) ≤
        (setBer((Set.univ : Set (Fin (2 * m + 1))), ⟨1 / 2, by norm_num⟩)).real
          {S : Set (Fin (2 * m + 1)) | ((rotationalTournament m).induce S).IsHamiltonian} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp₀ : 0 < (p : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hp₁ : (p : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨N, hN⟩ :=
    IsTournament.eventually_setBernoulli_isHamiltonian_of_not_almostDirectedCut
      hp₀ hp₁ (ε := 1 / 4) (by norm_num) (by norm_num) (t := 1) le_rfl (σ := 1 / 10) (by norm_num)
  let m : ℕ := max 2 N
  have hm2 : 2 ≤ m := le_max_left _ _
  have hN_le : N ≤ Fintype.card (Fin (2 * m + 1)) := by
    rw [Fintype.card_fin]
    have hNm : N ≤ m := le_max_right _ _
    omega
  have hnt : Nontrivial (Fin (2 * m + 1)) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hbal_ex : ∃ A B : Finset (Fin (2 * m + 1)), IsBalancedBipartition A B := by
    obtain ⟨A, B, hbal, -, -⟩ :=
      exists_isBalancedBipartition_inter_card_ge
        (V := Fin (2 * m + 1)) (by rw [Fintype.card_fin]; omega) ∅
    exact ⟨A, B, hbal⟩
  have hdeg :
      ⌊((Fintype.card (Fin (2 * m + 1)) : ℝ) - 1 - ((1 : ℕ) : ℝ)) / 4⌋ + ((1 : ℕ) : ℤ) ≤
        ((rotationalTournament m).minSemidegree : ℤ) := by
    rw [Fintype.card_fin, minSemidegree_rotationalTournament]
    set k : ℤ := ⌊(((2 * m + 1 : ℕ) : ℝ) - 1 - ((1 : ℕ) : ℝ)) / 4⌋
    have hk_le : (k : ℝ) ≤ (((2 * m + 1 : ℕ) : ℝ) - 1 - ((1 : ℕ) : ℝ)) / 4 := Int.floor_le _
    have hk4 : 4 * (k : ℝ) ≤ 2 * (m : ℝ) - 1 := by push_cast at hk_le; linarith
    have hint : 4 * k ≤ 2 * (m : ℤ) - 1 := by exact_mod_cast hk4
    omega
  have hno_cut :
      ¬ ∃ A B : Finset (Fin (2 * m + 1)), IsBalancedBipartition A B ∧
        (1 - (1 / 4 : ℝ)) * (A.card : ℝ) * (B.card : ℝ) ≤
          ((rotationalTournament m).arcCountBetween A B : ℝ) :=
    not_almostDirectedCut_rotationalTournament (by norm_num)
  have hprob := hN (Fin (2 * m + 1)) hN_le (rotationalTournament m)
    (isTournament_rotationalTournament m) hdeg hno_cut
  exact ⟨m, hnt, hm2, isTournament_rotationalTournament m, hbal_ex, hdeg, hno_cut,
    by linarith⟩

end RotationalWitness

end Papers.arxiv_2508_03634
