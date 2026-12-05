module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Approximating the
   Average-Case Graph Search Problem with Non-Uniform Costs", arXiv:2511.06564,
   https://arxiv.org/abs/2511.06564, DOI: https://doi.org/10.1007/978-981-95-7127-7_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06564.TreeSeparatorDP
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bicriteria FPTAS for Weighted Tree Separators (Section 3 & Appendix C)

This module formalizes Algorithm 3 (`SeparatorFPTAS`, `main.tex:967-985`), Appendix C Lemmas 1–2
(`main.tex:987-1017`), and **Theorem `bicriteriaFPTAS`** (`main.tex:411-418`) of Michał
Szyfelbein's *Approximating the Average-Case Graph Search Problem with Non-Uniform Costs*
(`arXiv:2511.06564`).

## Main definitions

* `separatorFPTASOn`, `separatorFPTASOnWork`, `separatorFPTAS`: weight-scaling bicriteria FPTAS
  invoking `treeSeparatorDPOn` on scaled weights `w'(v) = ⌊w(v) / K⌋` with `k' = ⌊|U| / δ⌋`.

## Main results

* `separatorFPTASOn_cost_le`: Appendix C Lemma 1 (`main.tex:987-1001`).
* `separatorFPTASOn_component_weight_le`: Appendix C Lemma 2 (`main.tex:1002-1014`).
* `separatorFPTASOnWork_le`, `separatorFPTASOnWork_le_cubic`: `O(n^3 / δ^2)` work bound.
* `bicriteriaFPTAS_theorem`: **Theorem `bicriteriaFPTAS`** (`main.tex:411-418`).
-/

public section

namespace Papers.arxiv_2511_06564

section BicriteriaFPTAS

variable {V : Type*}

/-- Algorithm 3 (`SeparatorFPTAS`, `main.tex:967-985`) on a connected subtree `U` of an acyclic
graph `T`: scales weights by `K = δ · w(U) / (|U| · α)`, floors them to `w'(v) = ⌊w(v) / K⌋`,
and runs `treeSeparatorDPOn` with integer threshold `k' = ⌊|U| / δ⌋` (which equals
`⌊w'(U) / α'⌋` whenever `w'(U) > 0`). Returns `∅` when `w(U) = 0`. -/
noncomputable def separatorFPTASOn [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (α δ : ℝ) : Finset V :=
  if setWeight w U = 0 then ∅
  else
    let K : ℝ := δ * (setWeight w U : ℝ) / ((U.card : ℝ) * α)
    let w' : V → ℕ := fun v => ⌊(w v : ℝ) / K⌋₊
    let k' : ℕ := ⌊(U.card : ℝ) / δ⌋₊
    treeSeparatorDPOn T hAcyc U hU c w' k'

/-- Operation count of `separatorFPTASOn`: `1` when `w(U) = 0`, otherwise `U.card` rounding steps
plus `treeSeparatorDPOnWork` at `k' = ⌊|U| / δ⌋`. -/
noncomputable def separatorFPTASOnWork [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (w : V → ℕ) (δ : ℝ) : ℕ :=
  if setWeight w U = 0 then 1
  else U.card + treeSeparatorDPOnWork T hAcyc U hU ⌊(U.card : ℝ) / δ⌋₊

/-- `separatorFPTASOn` returns a subset of `U`. -/
theorem separatorFPTASOn_subset [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) (α δ : ℝ) :
    separatorFPTASOn T hAcyc U hU c w α δ ⊆ U := by
  unfold separatorFPTASOn
  split_ifs
  · exact Finset.empty_subset U
  · exact treeSeparatorDPOn_subset T hAcyc U hU c _ _

/-- **Appendix C Lemma 1 (`main.tex:987-1001`)**:
for every valid `α`-separator `S` on `U`, `c(S') ≤ c(S)`. -/
theorem separatorFPTASOn_cost_le [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) {S : Finset V} (hS : IsAlphaSeparatorOn T U w α S) :
    setCost c (separatorFPTASOn T hAcyc U hU c w α δ) ≤ setCost c S := by
  obtain ⟨hSU, hSbound⟩ := isAlphaSeparatorOn_iff.mp hS
  unfold separatorFPTASOn
  split_ifs with hw0
  · simp
  · have hwPos : (0 : ℝ) < (setWeight w U : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
    have hcardPos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.nonempty.card_pos
    let K : ℝ := δ * (setWeight w U : ℝ) / ((U.card : ℝ) * α)
    have hKPos : 0 < K := by positivity
    let w' : V → ℕ := fun v => ⌊(w v : ℝ) / K⌋₊
    let k' : ℕ := ⌊(U.card : ℝ) / δ⌋₊
    apply treeSeparatorDPOn_cost_le T hAcyc U hU c w' k' hSU
    intro H hH
    apply Nat.le_floor
    have hFloorSum : K * (setWeight w' H : ℝ) ≤ (setWeight w H : ℝ) := by
      rw [setWeight_eq_sum, setWeight_eq_sum, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      have h1 : (w' v : ℝ) ≤ (w v : ℝ) / K := Nat.floor_le (by positivity)
      calc K * (w' v : ℝ) ≤ K * ((w v : ℝ) / K) := mul_le_mul_of_nonneg_left h1 hKPos.le
        _ = (w v : ℝ) := mul_div_cancel₀ _ hKPos.ne'
    have hAlphaH : (setWeight w H : ℝ) ≤ (setWeight w U : ℝ) / α := hSbound H hH
    have hKey : (setWeight w U : ℝ) / α = K * ((U.card : ℝ) / δ) := by
      dsimp only [K]
      field_simp [hδ.ne', hα.ne', hcardPos.ne']
    have hMul : K * (setWeight w' H : ℝ) ≤ K * ((U.card : ℝ) / δ) :=
      hFloorSum.trans (hAlphaH.trans_eq hKey)
    exact le_of_mul_le_mul_left hMul hKPos

/-- **Appendix C Lemma 2 (`main.tex:1002-1014`)**:
for every component `H ∈ T[U \ S']`, `w(H) ≤ (1 + δ) · w(U) / α`. -/
theorem separatorFPTASOn_component_weight_le [DecidableEq V] (T : SimpleGraph V)
    (hAcyc : T.IsAcyclic) (U : Finset V) (hU : IsConnectedSubset T U) (c w : V → ℕ)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {H : Finset V}
    (hH : H ∈ componentsAfterDelete T U (separatorFPTASOn T hAcyc U hU c w α δ)) :
    (setWeight w H : ℝ) ≤ (1 + δ) * (setWeight w U : ℝ) / α := by
  unfold separatorFPTASOn at hH
  split_ifs at hH with hw0
  · have hHsub := subset_of_mem_componentsAfterDelete hH
    have hle : setWeight w H ≤ setWeight w U := setWeight_mono w hHsub
    have h0 : setWeight w H = 0 := Nat.le_zero.mp (hw0 ▸ hle)
    simp [h0, hw0]
  · have hwPos : (0 : ℝ) < (setWeight w U : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0)
    have hcardPos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.nonempty.card_pos
    let K : ℝ := δ * (setWeight w U : ℝ) / ((U.card : ℝ) * α)
    have hKPos : 0 < K := by positivity
    let w' : V → ℕ := fun v => ⌊(w v : ℝ) / K⌋₊
    let k' : ℕ := ⌊(U.card : ℝ) / δ⌋₊
    have hBoundW' : setWeight w' H ≤ k' :=
      treeSeparatorDPOn_component_weight_le T hAcyc U hU c w' k' hH
    have hBoundReal : (setWeight w' H : ℝ) ≤ (U.card : ℝ) / δ :=
      (Nat.cast_le.mpr hBoundW').trans (Nat.floor_le (by positivity))
    have hHcard : (H.card : ℝ) ≤ (U.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (subset_of_mem_componentsAfterDelete hH))
    have hSumBound : (setWeight w H : ℝ) ≤ K * (setWeight w' H : ℝ) + K * (H.card : ℝ) := by
      have hcardK : K * (H.card : ℝ) = ∑ _v ∈ H, K := by
        simp [mul_comm]
      rw [setWeight_eq_sum, setWeight_eq_sum, Nat.cast_sum, Nat.cast_sum,
        Finset.mul_sum, hcardK, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro v _
      have hlt : (w v : ℝ) / K < (w' v : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul : K * ((w v : ℝ) / K) ≤ K * ((w' v : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlt.le hKPos.le
      rw [mul_div_cancel₀ _ hKPos.ne'] at hmul
      linarith
    have h1 : K * (setWeight w' H : ℝ) ≤ (setWeight w U : ℝ) / α := by
      calc K * (setWeight w' H : ℝ)
          ≤ K * ((U.card : ℝ) / δ) := mul_le_mul_of_nonneg_left hBoundReal hKPos.le
        _ = (setWeight w U : ℝ) / α := by
            dsimp only [K]
            field_simp [hδ.ne', hα.ne', hcardPos.ne']
    have h2 : K * (H.card : ℝ) ≤ δ * (setWeight w U : ℝ) / α := by
      calc K * (H.card : ℝ)
          ≤ K * (U.card : ℝ) := mul_le_mul_of_nonneg_left hHcard hKPos.le
        _ = δ * (setWeight w U : ℝ) / α := by
            dsimp only [K]
            field_simp [hα.ne', hcardPos.ne']
    calc (setWeight w H : ℝ)
        ≤ K * (setWeight w' H : ℝ) + K * (H.card : ℝ) := hSumBound
      _ ≤ (setWeight w U : ℝ) / α + δ * (setWeight w U : ℝ) / α := add_le_add h1 h2
      _ = (1 + δ) * (setWeight w U : ℝ) / α := by ring

/-- Exact work bound for `separatorFPTASOn`: `≤ 6 · |U| · (⌊|U| / δ⌋ + 1)^2`. -/
theorem separatorFPTASOnWork_le [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (w : V → ℕ) (δ : ℝ) :
    separatorFPTASOnWork T hAcyc U hU w δ ≤ 6 * U.card * (⌊(U.card : ℝ) / δ⌋₊ + 1) ^ 2 := by
  unfold separatorFPTASOnWork
  have hcard : 1 ≤ U.card := hU.nonempty.card_pos
  split_ifs
  · have h1 : 1 ≤ (⌊(U.card : ℝ) / δ⌋₊ + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  · have hdp := treeSeparatorDPOnWork_le T hAcyc U hU ⌊(U.card : ℝ) / δ⌋₊
    have h1 : 1 ≤ (⌊(U.card : ℝ) / δ⌋₊ + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith

/-- For `0 < δ ≤ 1`, `separatorFPTASOnWork` satisfies the literal `O(n^3 / δ^2)` bound
`≤ 24 · |U|^3 / δ^2` (`main.tex:416, 1016`). -/
theorem separatorFPTASOnWork_le_cubic [DecidableEq V] (T : SimpleGraph V) (hAcyc : T.IsAcyclic)
    (U : Finset V) (hU : IsConnectedSubset T U) (w : V → ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (separatorFPTASOnWork T hAcyc U hU w δ : ℝ) ≤ 24 * (U.card : ℝ) ^ 3 / δ ^ 2 := by
  have h1 : (separatorFPTASOnWork T hAcyc U hU w δ : ℝ) ≤
      6 * (U.card : ℝ) * ((⌊(U.card : ℝ) / δ⌋₊ : ℝ) + 1) ^ 2 := by
    exact_mod_cast separatorFPTASOnWork_le T hAcyc U hU w δ
  have hcard : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr hU.nonempty.card_pos
  have hfl : (⌊(U.card : ℝ) / δ⌋₊ : ℝ) ≤ (U.card : ℝ) / δ := Nat.floor_le (by positivity)
  have h1le : (1 : ℝ) ≤ (U.card : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hsum : (⌊(U.card : ℝ) / δ⌋₊ : ℝ) + 1 ≤ 2 * ((U.card : ℝ) / δ) := by linarith
  have hsq : ((⌊(U.card : ℝ) / δ⌋₊ : ℝ) + 1) ^ 2 ≤ (2 * ((U.card : ℝ) / δ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  calc (separatorFPTASOnWork T hAcyc U hU w δ : ℝ)
      ≤ 6 * (U.card : ℝ) * ((⌊(U.card : ℝ) / δ⌋₊ : ℝ) + 1) ^ 2 := h1
    _ ≤ 6 * (U.card : ℝ) * (2 * ((U.card : ℝ) / δ)) ^ 2 := by gcongr
    _ = 24 * (U.card : ℝ) ^ 3 / δ ^ 2 := by ring

/-- Whole-tree bicriteria FPTAS `SeparatorFPTAS(T, c, w, α, δ)` (`main.tex:411-418, 967-985`). -/
noncomputable def separatorFPTAS [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (c w : V → ℕ) (α δ : ℝ) : Finset V :=
  separatorFPTASOn T hT.isAcyclic Finset.univ (isConnectedSubset_univ hT.connected) c w α δ

/-- **Theorem `bicriteriaFPTAS` (`main.tex:411-418`)**:
For any finite tree `T`, cost `c`, weight `w`, `α > 0`, and `δ > 0`, `separatorFPTAS` returns a
separator `S'` such that:
1. `c(S') ≤ c(S)` for every `α`-separator `S` of `(T, c, w, α)`;
2. `w(H) ≤ (1 + δ) · w(T) / α` for every connected component `H ∈ T - S'`;
3. the operation count is `≤ 6 · n · (⌊n / δ⌋ + 1)^2` (and `≤ 24 · n^3 / δ^2` when `δ ≤ 1`). -/
theorem bicriteriaFPTAS_theorem [Fintype V] [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (c w : V → ℕ) {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    (∀ S : Finset V, IsAlphaSeparator T w α S →
      setCost c (separatorFPTAS T hT c w α δ) ≤ setCost c S) ∧
    (∀ H ∈ componentsAfterDelete T Finset.univ (separatorFPTAS T hT c w α δ),
      (setWeight w H : ℝ) ≤ (1 + δ) * (totalWeight w : ℝ) / α) ∧
    separatorFPTASOnWork T hT.isAcyclic Finset.univ (isConnectedSubset_univ hT.connected) w δ ≤
      6 * Fintype.card V * (⌊(Fintype.card V : ℝ) / δ⌋₊ + 1) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    apply separatorFPTASOn_cost_le T hT.isAcyclic Finset.univ
      (isConnectedSubset_univ hT.connected) c w hα hδ
    rw [isAlphaSeparatorOn_iff]
    refine ⟨Finset.subset_univ S, ?_⟩
    intro H hH
    simpa only [setWeight_univ] using (isAlphaSeparator_iff.mp hS) H hH
  · intro H hH
    simpa only [setWeight_univ] using
      separatorFPTASOn_component_weight_le T hT.isAcyclic Finset.univ
        (isConnectedSubset_univ hT.connected) c w hα hδ hH
  · simpa only [Finset.card_univ] using
      separatorFPTASOnWork_le T hT.isAcyclic Finset.univ
        (isConnectedSubset_univ hT.connected) w δ

end BicriteriaFPTAS

end Papers.arxiv_2511_06564
