module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Joshi, "Multi-Way Co-Ranking:
   Index-Space Partitioning of Sorted Sequences Without Merge", arXiv:2510.22882,
   https://arxiv.org/abs/2510.22882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Int
public import Papers.arxiv_2510_22882.Algorithm
public import Papers.arxiv_2510_22882.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Local Extremal Optimality, Exchange Refutations, and Greedy Optimality

Formalization of Section 6 (`sec:correctness`, `main.tex:242-295`) of
Amit Joshi, *Multi-Way Co-Ranking: Index-Space Partitioning of Sorted Sequences Without Merge*,
`arXiv:2510.22882`.

## Main definitions

- `unitTransfer`, `IsFeasibleTransfer`, `IsExtremalTransfer`: feasible unit (infinitesimal)
  index-mass transfers and extremal donor/receiver pairs `(p, q)`.
- `applyTransfers`, `IsFeasibleSeq`, `IsStrictlyDecreasingSeq`: finite transfer sequences and
  strict `Φ`-decrease predicates.
- `IsGreedyExtremalSeq`, `greedySeq`: greedy extremal unit-transfer trajectories.

## Main results

- `lemma_local_extremal_optimality`: **Lemma 1** (`main.tex:248-253`) — when `Φ(i) > 0`, any
  extremal unit transfer `(p, q)` is feasible, non-increasing in `Φ`, and achieves a weakly
  smaller resulting potential `Φ` than every other feasible unit transfer `(u, v)`.
- `lemma_exchange_order_refuted_dynamic_infeasible`,
  `lemma_exchange_order_refuted_dynamic_worsens_phi`,
  `lemma_exchange_order_refuted_static_worsens_phi`: formal refutations of **Lemma 2**
  (`main.tex:264-268`) as stated, under both dynamic and static interpretations of extremality,
  including counterexamples on strictly distinct sorted sequences where every permutation is
  feasible and `Φ` strictly decreases at every step.
- `adjacent_extremal_exchange`: sharp 2-step repair — swapping `[(u, v), (p, q)]` to
  `[(p, q), (u, v)]` when `(p, q)` is extremal at the starting state preserves feasibility and
  never worsens `Φ`.
- `greedy_extremal_sequence_optimal`: global `k`-step exchange repair — at every intermediate
  step `s ≤ k`, any greedy extremal unit-transfer sequence achieves `Φ(g_s) ≤ Φ(i_s)` compared
  to any feasible unit-transfer sequence of the same length.
- `phi_strictly_increases_in_alg_step`: counterexample to the intermediate proof-sketch assertion
  (`main.tex:288`) that `Φ` strictly decreases at every halving round of Algorithm 2.
-/

public section

namespace Papers.arxiv_2510_22882

section UnitTransfers

variable {α : Type*} {m : ℕ}

/-- Transfer 1 unit of index mass from donor `u` to receiver `v` (`main.tex:250`). -/
@[expose] public def unitTransfer (idx : Fin m → ℕ) (u v : Fin m) : Fin m → ℕ :=
  Function.update (Function.update idx u (idx u - 1)) v (idx v + 1)

/-- Feasibility of a unit transfer `(u, v)` from state `idx`: distinct indices with `idx u > 0`
and `idx v < |L_v|` (`main.tex:250`). -/
@[expose] public def IsFeasibleTransfer (L : Fin m → List α) (idx : Fin m → ℕ)
    (u v : Fin m) : Prop :=
  u ≠ v ∧ 0 < idx u ∧ idx v < (L v).length

/-- Extremality of `(p, q)` at state `idx`: `p ∈ argmax_t ℓ_t` and `q ∈ argmin_t r_t`
(`main.tex:249`). -/
@[expose] public def IsExtremalTransfer [LinearOrder α] (L : Fin m → List α) (idx : Fin m → ℕ)
    (hm : 0 < m) (p q : Fin m) : Prop :=
  leftVal L idx p = maxLeftVal L idx hm ∧ rightVal L idx q = minRightVal L idx hm

/-- Evaluation of `unitTransfer idx u v` at `u` when `u ≠ v`. -/
public theorem unitTransfer_donor {idx : Fin m → ℕ} {u v : Fin m} (huv : u ≠ v) :
    unitTransfer idx u v u = idx u - 1 := by
  simp [unitTransfer, Function.update_of_ne huv]

/-- Evaluation of `unitTransfer idx u v` at `v`. -/
public theorem unitTransfer_receiver (idx : Fin m → ℕ) (u v : Fin m) :
    unitTransfer idx u v v = idx v + 1 := by
  simp [unitTransfer]

/-- Evaluation of `unitTransfer idx u v` at any index `t ∉ {u, v}`. -/
public theorem unitTransfer_other {idx : Fin m → ℕ} {u v t : Fin m}
    (htu : t ≠ u) (htv : t ≠ v) : unitTransfer idx u v t = idx t := by
  simp [unitTransfer, Function.update_of_ne htv, Function.update_of_ne htu]

/-- A feasible unit transfer preserves cut-vector feasibility (`0 ≤ i_t ≤ n_t` and `∑ i_t = K`). -/
public theorem IsFeasibleTransfer.isFeasible {L : Fin m → List α} {K : ℕ} {idx : Fin m → ℕ}
    {u v : Fin m} (hfeas : IsFeasible L K idx) (htr : IsFeasibleTransfer L idx u v) :
    IsFeasible L K (unitTransfer idx u v) := by
  obtain ⟨huv, hu, hv⟩ := htr
  refine ⟨fun t ↦ ?_, ?_⟩
  · by_cases htv : t = v
    · subst htv; rw [unitTransfer_receiver]; omega
    · by_cases htu : t = u
      · subst htu; rw [unitTransfer_donor huv]; have := hfeas.1 t; omega
      · rw [unitTransfer_other htu htv]; exact hfeas.1 t
  · let idx1 := Function.update idx u (idx u - 1)
    have h1 : (∑ t : Fin m, idx1 t) + 1 = ∑ t : Fin m, idx t := by
      rw [← Finset.add_sum_erase _ idx1 (Finset.mem_univ u),
        ← Finset.add_sum_erase _ idx (Finset.mem_univ u)]
      have hcongr : ∑ t ∈ Finset.univ.erase u, idx1 t = ∑ t ∈ Finset.univ.erase u, idx t :=
        Finset.sum_congr rfl fun t ht ↦ Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
      simp only [idx1, Function.update_self, hcongr]
      omega
    have h2 : ∑ t : Fin m, unitTransfer idx u v t = (∑ t : Fin m, idx1 t) + 1 := by
      change ∑ t : Fin m, Function.update idx1 v (idx v + 1) t = _
      rw [← Finset.add_sum_erase _ (Function.update idx1 v (idx v + 1)) (Finset.mem_univ v),
        ← Finset.add_sum_erase _ idx1 (Finset.mem_univ v)]
      have hcongr :
          ∑ t ∈ Finset.univ.erase v, Function.update idx1 v (idx v + 1) t =
            ∑ t ∈ Finset.univ.erase v, idx1 t :=
        Finset.sum_congr rfl fun t ht ↦ Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
      have hidx1_v : idx1 v = idx v := Function.update_of_ne huv.symm _ _
      rw [Function.update_self, hcongr, hidx1_v]
      omega
    rw [h2, h1, hfeas.2]

/-- Two unit transfers commute as vector updates whenever both intermediate states stay
nonnegative (`0 < idx u` and `0 < idx p`, plus `1 < idx u` if `u = p`). -/
public theorem unitTransfer_comm {idx : Fin m → ℕ} {u v p q : Fin m}
    (huv : u ≠ v) (hpq : p ≠ q)
    (hu1 : 0 < idx u) (hp1 : 0 < idx p)
    (hup : u = p → 1 < idx u ∨ v = u ∨ q = u) :
    unitTransfer (unitTransfer idx u v) p q = unitTransfer (unitTransfer idx p q) u v := by
  funext t
  by_cases htu : t = u <;> by_cases htv : t = v <;>
    by_cases htp : t = p <;> by_cases htq : t = q
  · exact (huv (htu.symm.trans htv)).elim
  · exact (huv (htu.symm.trans htv)).elim
  · exact (huv (htu.symm.trans htv)).elim
  · exact (huv (htu.symm.trans htv)).elim
  · exact (hpq (htp.symm.trans htq)).elim
  · subst htu htp
    have h2 : 1 < idx t := by
      rcases hup rfl with h | h | h
      · exact h
      · exact (huv h.symm).elim
      · exact (hpq h.symm).elim
    simp only [unitTransfer_donor huv, unitTransfer_donor hpq]
  · subst htu htq
    simp only [unitTransfer_receiver, unitTransfer_donor huv]
    omega
  · subst htu
    simp only [unitTransfer_other htp htq, unitTransfer_donor huv]
  · exact (hpq (htp.symm.trans htq)).elim
  · subst htv htp
    simp only [unitTransfer_donor hpq, unitTransfer_receiver]
    omega
  · subst htv htq
    simp only [unitTransfer_receiver]
  · subst htv
    simp only [unitTransfer_other htp htq, unitTransfer_receiver]
  · exact (hpq (htp.symm.trans htq)).elim
  · subst htp
    simp only [unitTransfer_donor hpq, unitTransfer_other htu htv]
  · subst htq
    simp only [unitTransfer_receiver, unitTransfer_other htu htv]
  · simp only [unitTransfer_other htu htv, unitTransfer_other htp htq]

/-- `leftVal` at the receiver `v` after a unit transfer equals the old `rightVal L idx v`. -/
private theorem leftVal_unitTransfer_receiver {L : Fin m → List α} {idx : Fin m → ℕ}
    {u v : Fin m} (hv : idx v < (L v).length) :
    leftVal L (unitTransfer idx u v) v = rightVal L idx v := by
  rw [leftVal_of_pos L (unitTransfer idx u v) (by rw [unitTransfer_receiver]; omega)
      (by rw [unitTransfer_receiver]; omega),
    rightVal_of_lt L idx hv]
  simp [unitTransfer_receiver]

/-- `rightVal` at the donor `u` after a unit transfer equals the old `leftVal L idx u`. -/
private theorem rightVal_unitTransfer_donor {L : Fin m → List α} {idx : Fin m → ℕ}
    {u v : Fin m} (huv : u ≠ v) (hu_pos : 0 < idx u) (hu_le : idx u ≤ (L u).length) :
    rightVal L (unitTransfer idx u v) u = leftVal L idx u := by
  rw [rightVal_of_lt L (unitTransfer idx u v) (by rw [unitTransfer_donor huv]; omega),
    leftVal_of_pos L idx hu_pos hu_le]
  simp [unitTransfer_donor huv]

section Lemma1

variable [LinearOrder α]

/-- Whenever `minRightVal < maxLeftVal` on sorted sequences, any extremal pair `(p, q)` is a
feasible unit transfer (`p ≠ q`, `0 < idx p`, `idx q < |L_q|`). -/
public theorem IsExtremalTransfer.isFeasibleTransfer {L : Fin m → List α}
    (hL : ∀ t, (L t).SortedLE) {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {p q : Fin m}
    (hfeas : IsFeasible L K idx) (hlt : minRightVal L idx hm < maxLeftVal L idx hm)
    (hext : IsExtremalTransfer L idx hm p q) :
    IsFeasibleTransfer L idx p q := by
  have hlt_pq : rightVal L idx q < leftVal L idx p := by
    rw [hext.1, hext.2]
    exact hlt
  have hpq : p ≠ q := by
    intro hEq
    subst hEq
    exact not_lt_of_ge (leftVal_le_rightVal hL (hfeas.1 p)) hlt_pq
  have hp_pos : 0 < idx p := by
    by_contra h0
    have hp0 : idx p = 0 := by omega
    rw [leftVal_zero L idx hp0] at hlt_pq
    exact not_lt_of_ge (negInf_le _) hlt_pq
  have hq_lt : idx q < (L q).length := by
    by_contra hge
    rw [rightVal_of_ge L idx (not_lt.mp hge)] at hlt_pq
    exact not_lt_of_ge (le_posInf _) hlt_pq
  exact ⟨hpq, hp_pos, hq_lt⟩

/-- Applying an extremal unit transfer `(p, q)` does not increase `maxLeftVal`. -/
public theorem maxLeftVal_extremal_le {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {p q : Fin m}
    (hfeas : IsFeasible L K idx) (hlt : minRightVal L idx hm < maxLeftVal L idx hm)
    (hext : IsExtremalTransfer L idx hm p q) :
    maxLeftVal L (unitTransfer idx p q) hm ≤ maxLeftVal L idx hm := by
  have ⟨hpq, _, hq_lt⟩ := hext.isFeasibleTransfer hL hfeas hlt
  refine Finset.sup'_le _ _ fun t _ ↦ ?_
  by_cases htp : t = p
  · subst htp
    have hle : leftVal L (unitTransfer idx t q) t ≤ leftVal L idx t :=
      leftVal_mono hL (by rw [unitTransfer_donor hpq]; omega) (hfeas.1 t)
    exact hle.trans (leftVal_le_maxLeftVal L idx hm t)
  · by_cases htq : t = q
    · subst htq
      rw [leftVal_unitTransfer_receiver hq_lt, hext.2]
      exact le_of_lt hlt
    · rw [leftVal_congr (unitTransfer_other htp htq)]
      exact leftVal_le_maxLeftVal L idx hm t

/-- Applying an extremal unit transfer `(p, q)` does not decrease `minRightVal`. -/
public theorem le_minRightVal_extremal {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {p q : Fin m}
    (hfeas : IsFeasible L K idx) (hlt : minRightVal L idx hm < maxLeftVal L idx hm)
    (hext : IsExtremalTransfer L idx hm p q) :
    minRightVal L idx hm ≤ minRightVal L (unitTransfer idx p q) hm := by
  have ⟨hpq, hp_pos, _⟩ := hext.isFeasibleTransfer hL hfeas hlt
  refine Finset.le_inf' _ _ fun t _ ↦ ?_
  by_cases htq : t = q
  · subst htq
    have hle : rightVal L idx t ≤ rightVal L (unitTransfer idx p t) t :=
      rightVal_mono hL (by rw [unitTransfer_receiver]; omega)
    exact (minRightVal_le_rightVal L idx hm t).trans hle
  · by_cases htp : t = p
    · subst htp
      rw [rightVal_unitTransfer_donor hpq hp_pos (hfeas.1 t), hext.1]
      exact le_of_lt hlt
    · rw [rightVal_congr (unitTransfer_other htp htq)]
      exact minRightVal_le_rightVal L idx hm t

/-- Among all feasible unit transfers `(u, v)`, an extremal transfer `(p, q)` minimizes the
resulting `maxLeftVal`. -/
public theorem maxLeftVal_extremal_le_transfer {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {p q u v : Fin m}
    (hfeas : IsFeasible L K idx) (hlt : minRightVal L idx hm < maxLeftVal L idx hm)
    (hext : IsExtremalTransfer L idx hm p q) (huv : IsFeasibleTransfer L idx u v) :
    maxLeftVal L (unitTransfer idx p q) hm ≤ maxLeftVal L (unitTransfer idx u v) hm := by
  have ⟨hpq, _, hq_lt⟩ := hext.isFeasibleTransfer hL hfeas hlt
  by_cases hup : u = p
  · subst hup
    refine Finset.sup'_le _ _ fun t _ ↦ ?_
    by_cases htu : t = u
    · subst htu
      have hsame : leftVal L (unitTransfer idx t q) t = leftVal L (unitTransfer idx t v) t :=
        leftVal_congr (by rw [unitTransfer_donor hpq, unitTransfer_donor huv.1])
      rw [hsame]
      exact leftVal_le_maxLeftVal L (unitTransfer idx t v) hm t
    · by_cases htq : t = q
      · subst htq
        rw [leftVal_unitTransfer_receiver hq_lt, hext.2]
        have h1 : minRightVal L idx hm ≤ rightVal L idx v := minRightVal_le_rightVal L idx hm v
        have h2 : rightVal L idx v = leftVal L (unitTransfer idx u v) v :=
          (leftVal_unitTransfer_receiver huv.2.2).symm
        exact h1.trans (h2 ▸ leftVal_le_maxLeftVal L (unitTransfer idx u v) hm v)
      · rw [leftVal_congr (unitTransfer_other htu htq)]
        by_cases htv : t = v
        · subst htv
          have h1 : leftVal L idx t ≤ rightVal L idx t := leftVal_le_rightVal hL (hfeas.1 t)
          have h2 : rightVal L idx t = leftVal L (unitTransfer idx u t) t :=
            (leftVal_unitTransfer_receiver huv.2.2).symm
          exact h1.trans (h2 ▸ leftVal_le_maxLeftVal L (unitTransfer idx u t) hm t)
        · rw [← leftVal_congr (unitTransfer_other htu htv)]
          exact leftVal_le_maxLeftVal L (unitTransfer idx u v) hm t
  · have hge : maxLeftVal L idx hm ≤ maxLeftVal L (unitTransfer idx u v) hm := by
      rw [← hext.1]
      have hmono : leftVal L idx p ≤ leftVal L (unitTransfer idx u v) p := by
        by_cases hpv : p = v
        · subst hpv
          rw [leftVal_unitTransfer_receiver huv.2.2]
          exact leftVal_le_rightVal hL (hfeas.1 p)
        · rw [leftVal_congr (unitTransfer_other (Ne.symm hup) hpv)]
      exact hmono.trans (leftVal_le_maxLeftVal L (unitTransfer idx u v) hm p)
    exact (maxLeftVal_extremal_le hL hfeas hlt hext).trans hge

/-- Among all feasible unit transfers `(u, v)`, an extremal transfer `(p, q)` maximizes the
resulting `minRightVal`. -/
public theorem minRightVal_transfer_le_extremal {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {p q u v : Fin m}
    (hfeas : IsFeasible L K idx) (hlt : minRightVal L idx hm < maxLeftVal L idx hm)
    (hext : IsExtremalTransfer L idx hm p q) (huv : IsFeasibleTransfer L idx u v) :
    minRightVal L (unitTransfer idx u v) hm ≤ minRightVal L (unitTransfer idx p q) hm := by
  have ⟨hpq, hp_pos, _⟩ := hext.isFeasibleTransfer hL hfeas hlt
  by_cases hvq : v = q
  · subst hvq
    refine Finset.le_inf' _ _ fun t _ ↦ ?_
    by_cases htv : t = v
    · subst htv
      have hsame : rightVal L (unitTransfer idx p t) t = rightVal L (unitTransfer idx u t) t :=
        rightVal_congr (by rw [unitTransfer_receiver, unitTransfer_receiver])
      rw [hsame]
      exact minRightVal_le_rightVal L (unitTransfer idx u t) hm t
    · by_cases htp : t = p
      · subst htp
        rw [rightVal_unitTransfer_donor hpq hp_pos (hfeas.1 t), hext.1]
        have h1 : leftVal L idx u ≤ maxLeftVal L idx hm := leftVal_le_maxLeftVal L idx hm u
        have h2 : leftVal L idx u = rightVal L (unitTransfer idx u v) u :=
          (rightVal_unitTransfer_donor huv.1 huv.2.1 (hfeas.1 u)).symm
        exact (h2 ▸ minRightVal_le_rightVal L (unitTransfer idx u v) hm u).trans h1
      · rw [rightVal_congr (unitTransfer_other htp htv)]
        by_cases htu : t = u
        · subst htu
          have h1 : leftVal L idx t ≤ rightVal L idx t := leftVal_le_rightVal hL (hfeas.1 t)
          have h2 : leftVal L idx t = rightVal L (unitTransfer idx t v) t :=
            (rightVal_unitTransfer_donor huv.1 huv.2.1 (hfeas.1 t)).symm
          exact (h2 ▸ minRightVal_le_rightVal L (unitTransfer idx t v) hm t).trans h1
        · rw [← rightVal_congr (unitTransfer_other htu htv)]
          exact minRightVal_le_rightVal L (unitTransfer idx u v) hm t
  · have hle : minRightVal L (unitTransfer idx u v) hm ≤ minRightVal L idx hm := by
      rw [← hext.2]
      have hmono : rightVal L (unitTransfer idx u v) q ≤ rightVal L idx q := by
        by_cases hqu : q = u
        · subst hqu
          rw [rightVal_unitTransfer_donor huv.1 huv.2.1 (hfeas.1 q)]
          exact leftVal_le_rightVal hL (hfeas.1 q)
        · rw [rightVal_congr (unitTransfer_other hqu (Ne.symm hvq))]
      exact (minRightVal_le_rightVal L (unitTransfer idx u v) hm q).trans hmono
    exact hle.trans (le_minRightVal_extremal hL hfeas hlt hext)

end Lemma1

section Lemma1Potential

variable [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- **Lemma 1 (Local extremal optimality)** (`main.tex:248-253`):
If `Φ(i) > 0`, let `p ∈ argmax_t ℓ_t` and `q ∈ argmin_t r_t`. Then transferring 1 unit from `p`
to `q` is feasible (preserving `∑ t, i_t = K`), does not increase `Φ`, and achieves a resulting
potential `Φ` at least as small as any other feasible unit transfer `(u, v)`. -/
public theorem lemma_local_extremal_optimality {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {p q u v : Fin m}
    (hfeas : IsFeasible L K idx)
    (hpos : ((0 : α) : WithBot α) < imbalancePotential L idx hm)
    (hext : IsExtremalTransfer L idx hm p q)
    (huv : IsFeasibleTransfer L idx u v) :
    IsFeasibleTransfer L idx p q ∧
    IsFeasible L K (unitTransfer idx p q) ∧
    imbalancePotential L (unitTransfer idx p q) hm ≤ imbalancePotential L idx hm ∧
    imbalancePotential L (unitTransfer idx p q) hm ≤
      imbalancePotential L (unitTransfer idx u v) hm := by
  have hlt : minRightVal L idx hm < maxLeftVal L idx hm :=
    (zero_lt_imbalancePotential_iff L idx hm).mp hpos
  have hpq_tr := hext.isFeasibleTransfer hL hfeas hlt
  refine ⟨hpq_tr, hpq_tr.isFeasible hfeas, ?_, ?_⟩
  · exact extSub_le_extSub (maxLeftVal_ne_posInf L idx hm)
      (minRightVal_ne_negInf L (unitTransfer idx p q) hm) (minRightVal_ne_negInf L idx hm)
      (maxLeftVal_extremal_le hL hfeas hlt hext) (le_minRightVal_extremal hL hfeas hlt hext)
  · exact extSub_le_extSub (maxLeftVal_ne_posInf L (unitTransfer idx u v) hm)
      (minRightVal_ne_negInf L (unitTransfer idx p q) hm)
      (minRightVal_ne_negInf L (unitTransfer idx u v) hm)
      (maxLeftVal_extremal_le_transfer hL hfeas hlt hext huv)
      (minRightVal_transfer_le_extremal hL hfeas hlt hext huv)

end Lemma1Potential

end UnitTransfers

section TransferSequences

variable {α : Type*} {m : ℕ}

/-- Apply a finite sequence of unit transfers `(u, v)` sequentially from left to right. -/
@[expose] public def applyTransfers (idx : Fin m → ℕ) : List (Fin m × Fin m) → (Fin m → ℕ)
  | [] => idx
  | (u, v) :: rest => applyTransfers (unitTransfer idx u v) rest

/-- Feasibility of a finite sequence of unit transfers starting from `idx`. -/
@[expose] public def IsFeasibleSeq (L : Fin m → List α) (idx : Fin m → ℕ) :
    List (Fin m × Fin m) → Prop
  | [] => True
  | (u, v) :: rest =>
    IsFeasibleTransfer L idx u v ∧ IsFeasibleSeq L (unitTransfer idx u v) rest

/-- Strict monotonic decrease of the imbalance potential `Φ` along a transfer sequence. -/
@[expose] public def IsStrictlyDecreasingSeq [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (L : Fin m → List α) (hm : 0 < m) (idx : Fin m → ℕ) :
    List (Fin m × Fin m) → Prop
  | [] => True
  | (u, v) :: rest =>
    imbalancePotential L (unitTransfer idx u v) hm < imbalancePotential L idx hm ∧
      IsStrictlyDecreasingSeq L hm (unitTransfer idx u v) rest

/-- `applyTransfers` along a feasible sequence preserves `IsFeasible L K`. -/
public theorem IsFeasibleSeq.isFeasible {L : Fin m → List α} {K : ℕ} {idx : Fin m → ℕ}
    {moves : List (Fin m × Fin m)} (hfeas : IsFeasible L K idx) (hseq : IsFeasibleSeq L idx moves) :
    IsFeasible L K (applyTransfers idx moves) := by
  induction moves generalizing idx with
  | nil => exact hfeas
  | cons mv rest ih =>
    rcases mv with ⟨u, v⟩
    exact ih (hseq.1.isFeasible hfeas) hseq.2

/-- Prefix of a feasible sequence is feasible. -/
public theorem IsFeasibleSeq.take {L : Fin m → List α} {idx : Fin m → ℕ}
    {moves : List (Fin m × Fin m)} (hseq : IsFeasibleSeq L idx moves) (k : ℕ) :
    IsFeasibleSeq L idx (moves.take k) := by
  induction moves generalizing idx k with
  | nil => simp [IsFeasibleSeq]
  | cons mv rest ih =>
    cases k with
    | zero => trivial
    | succ k =>
      rcases mv with ⟨u, v⟩
      exact ⟨hseq.1, ih hseq.2 k⟩

/-! ### Repaired Exchange Theorem 1: Adjacent Extremal Exchange -/

/-- **Adjacent extremal exchange** (sharp 2-step repair of Lemma 2):
If `[(u, v), (p, q)]` is a feasible 2-step transfer sequence starting at a feasible state `idx`
with `Φ(idx) > 0` where `(p, q)` is extremal at `idx`, then swapping to `[(p, q), (u, v)]`
is always feasible, reaches the exact same final cut vector, and achieves a weakly smaller
intermediate potential `Φ(idx + (p, q)) ≤ Φ(idx + (u, v))`. -/
public theorem adjacent_extremal_exchange
    [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {u v p q : Fin m}
    (hfeas : IsFeasible L K idx)
    (hpos : ((0 : α) : WithBot α) < imbalancePotential L idx hm)
    (hext : IsExtremalTransfer L idx hm p q)
    (hseq : IsFeasibleSeq L idx [(u, v), (p, q)]) :
    IsFeasibleSeq L idx [(p, q), (u, v)] ∧
    applyTransfers idx [(p, q), (u, v)] = applyTransfers idx [(u, v), (p, q)] ∧
    imbalancePotential L (unitTransfer idx p q) hm ≤
      imbalancePotential L (unitTransfer idx u v) hm := by
  have huv : IsFeasibleTransfer L idx u v := hseq.1
  have hpq_after : IsFeasibleTransfer L (unitTransfer idx u v) p q := hseq.2.1
  have hlem1 := lemma_local_extremal_optimality hL hfeas hpos hext huv
  have hpq : IsFeasibleTransfer L idx p q := hlem1.1
  have huv_after : IsFeasibleTransfer L (unitTransfer idx p q) u v := by
    refine ⟨huv.1, ?_, ?_⟩
    · by_cases hup : u = p
      · subst hup
        rw [unitTransfer_donor hpq.1]
        have hp_after := hpq_after.2.1
        rw [unitTransfer_donor huv.1] at hp_after
        omega
      · by_cases huq : u = q
        · subst huq
          rw [unitTransfer_receiver]
          omega
        · rw [unitTransfer_other hup huq]
          exact huv.2.1
    · by_cases hvq : v = q
      · subst hvq
        rw [unitTransfer_receiver]
        have hq_after := hpq_after.2.2
        rw [unitTransfer_receiver] at hq_after
        omega
      · by_cases hvp : v = p
        · subst hvp
          rw [unitTransfer_donor hpq.1]
          have := huv.2.2
          omega
        · rw [unitTransfer_other hvp hvq]
          exact huv.2.2
  have hup_guard : u = p → 1 < idx u ∨ v = u ∨ q = u := by
    intro hup
    subst hup
    have hp_after := hpq_after.2.1
    rw [unitTransfer_donor huv.1] at hp_after
    exact Or.inl (by omega)
  refine ⟨⟨hpq, huv_after, trivial⟩, ?_, hlem1.2.2.2⟩
  simp only [applyTransfers]
  exact (unitTransfer_comm huv.1 hpq.1 huv.2.1 hpq.2.1 hup_guard).symm

/-! ### Repaired Exchange Theorem 2: Global `k`-Step Greedy Extremal Optimality -/

/-- A trajectory `g : ℕ → (Fin m → ℕ)` is a greedy extremal unit-transfer sequence from `idx`
if `g 0 = idx`, every step with `Φ(g r) > 0` applies an extremal transfer `(p, q)` at `g r`,
and once `Φ(g r) ≤ 0` the trajectory stays fixed. -/
public def IsGreedyExtremalSeq [AddCommGroup α] [LinearOrder α]
    (L : Fin m → List α) (hm : 0 < m) (idx : Fin m → ℕ) (g : ℕ → Fin m → ℕ) : Prop :=
  g 0 = idx ∧
  ∀ r : ℕ,
    (((0 : α) : WithBot α) < imbalancePotential L (g r) hm →
      ∃ p q : Fin m, IsExtremalTransfer L (g r) hm p q ∧ g (r + 1) = unitTransfer (g r) p q) ∧
    (imbalancePotential L (g r) hm ≤ ((0 : α) : WithBot α) → g (r + 1) = g r)

/-- Canonical existence of a greedy extremal unit-transfer trajectory from any starting state. -/
public noncomputable def greedyStep [AddCommGroup α] [LinearOrder α]
    (L : Fin m → List α) (hm : 0 < m) (idx : Fin m → ℕ) : Fin m → ℕ :=
  if ((0 : α) : WithBot α) < imbalancePotential L idx hm then
    unitTransfer idx (Classical.choose (exists_maxLeftVal L idx hm))
      (Classical.choose (exists_minRightVal L idx hm))
  else
    idx

/-- Canonical `k`-step greedy trajectory `(greedyStep L hm)^[k] idx`. -/
public noncomputable def greedySeq [AddCommGroup α] [LinearOrder α]
    (L : Fin m → List α) (hm : 0 < m) (idx : Fin m → ℕ) (k : ℕ) : Fin m → ℕ :=
  (greedyStep L hm)^[k] idx

/-- `greedySeq L hm idx` satisfies `IsGreedyExtremalSeq`. -/
public theorem greedySeq_isGreedy [AddCommGroup α] [LinearOrder α]
    (L : Fin m → List α) (hm : 0 < m) (idx : Fin m → ℕ) :
    IsGreedyExtremalSeq L hm idx (greedySeq L hm idx) := by
  refine ⟨rfl, fun r ↦ ⟨?_, ?_⟩⟩
  · intro hpos
    refine ⟨Classical.choose (exists_maxLeftVal L (greedySeq L hm idx r) hm),
      Classical.choose (exists_minRightVal L (greedySeq L hm idx r) hm),
      ⟨Classical.choose_spec (exists_maxLeftVal L (greedySeq L hm idx r) hm),
       Classical.choose_spec (exists_minRightVal L (greedySeq L hm idx r) hm)⟩, ?_⟩
    rw [greedySeq, Function.iterate_succ_apply']
    change greedyStep L hm (greedySeq L hm idx r) = _
    unfold greedyStep
    exact ite_eq_left hpos
  · intro hle
    have hnot : ¬(((0 : α) : WithBot α) < imbalancePotential L (greedySeq L hm idx r) hm) :=
      not_lt_of_ge hle
    rw [greedySeq, Function.iterate_succ_apply']
    change greedyStep L hm (greedySeq L hm idx r) = _
    unfold greedyStep
    exact ite_eq_right hnot

section GreedyOptimalityProof

private theorem prefixMultiset_unitTransfer {L : Fin m → List α} {idx : Fin m → ℕ}
    {u v : Fin m} (hu_le : idx u ≤ (L u).length) (htr : IsFeasibleTransfer L idx u v) :
    prefixMultiset L (unitTransfer idx u v) +
        ({(L u)[idx u - 1]'(by have := htr.2.1; omega)} : Multiset α) =
      prefixMultiset L idx + ({(L v)[idx v]'htr.2.2} : Multiset α) := by
  obtain ⟨huv, hu_pos, hv_lt⟩ := htr
  have htake_u :
      ((L u).take (idx u) : Multiset α) =
        ((L u).take (idx u - 1) : Multiset α) + {((L u)[idx u - 1]'(by omega))} := by
    have hlen : idx u - 1 + 1 = idx u := by omega
    conv_lhs => rw [← hlen, List.take_add_one]
    rw [List.getElem?_eq_getElem (by omega : idx u - 1 < (L u).length), Option.toList_some,
      ← Multiset.coe_add]
    rfl
  have htake_v :
      ((L v).take (idx v + 1) : Multiset α) =
        ((L v).take (idx v) : Multiset α) + {(L v)[idx v]'hv_lt} := by
    rw [List.take_add_one, List.getElem?_eq_getElem hv_lt, Option.toList_some, ← Multiset.coe_add]
    rfl
  rw [prefixMultiset_eq_sum, prefixMultiset_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ hv_mem]
  have hrest :
      ∑ t ∈ (Finset.univ.erase u).erase v,
          ((L t).take (unitTransfer idx u v t) : Multiset α) =
        ∑ t ∈ (Finset.univ.erase u).erase v, ((L t).take (idx t) : Multiset α) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htv : t ≠ v := Finset.ne_of_mem_erase ht
    have htu : t ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
    rw [unitTransfer_other htu htv]
  rw [unitTransfer_donor huv, unitTransfer_receiver, hrest, htake_u, htake_v]
  abel

private theorem suffixMultiset_unitTransfer {L : Fin m → List α} {idx : Fin m → ℕ}
    {u v : Fin m} (hu_le : idx u ≤ (L u).length) (htr : IsFeasibleTransfer L idx u v) :
    suffixMultiset L (unitTransfer idx u v) + ({(L v)[idx v]'htr.2.2} : Multiset α) =
      suffixMultiset L idx + ({(L u)[idx u - 1]'(by have := htr.2.1; omega)} : Multiset α) := by
  have hu_lt : idx u - 1 < (L u).length := by have := htr.2.1; omega
  have h1 := prefixMultiset_add_suffixMultiset L (unitTransfer idx u v)
  have h2 := prefixMultiset_add_suffixMultiset L idx
  have hpre := prefixMultiset_unitTransfer hu_le htr
  have heq :
      prefixMultiset L (unitTransfer idx u v) + suffixMultiset L (unitTransfer idx u v) =
        prefixMultiset L idx + suffixMultiset L idx := h1.trans h2.symm
  have hadd :
      (prefixMultiset L (unitTransfer idx u v) + {(L u)[idx u - 1]'hu_lt}) +
          (suffixMultiset L (unitTransfer idx u v) + {(L v)[idx v]'htr.2.2}) =
        (prefixMultiset L idx + {(L v)[idx v]'htr.2.2}) +
          (suffixMultiset L idx + {(L u)[idx u - 1]'hu_lt}) := by
    calc
      (prefixMultiset L (unitTransfer idx u v) + {(L u)[idx u - 1]'hu_lt}) +
          (suffixMultiset L (unitTransfer idx u v) + {(L v)[idx v]'htr.2.2})
        = (prefixMultiset L (unitTransfer idx u v) + suffixMultiset L (unitTransfer idx u v)) +
            ({(L u)[idx u - 1]'hu_lt} + {(L v)[idx v]'htr.2.2}) := by abel
      _ = (prefixMultiset L idx + suffixMultiset L idx) +
            ({(L v)[idx v]'htr.2.2} + {(L u)[idx u - 1]'hu_lt}) := by rw [heq]; abel
      _ = (prefixMultiset L idx + {(L v)[idx v]'htr.2.2}) +
            (suffixMultiset L idx + {(L u)[idx u - 1]'hu_lt}) := by abel
  rw [hpre] at hadd
  exact add_left_cancel hadd

private theorem filter_card_prefix_step {L : Fin m → List α} {idx : Fin m → ℕ}
    {u v : Fin m} (hu_le : idx u ≤ (L u).length) (htr : IsFeasibleTransfer L idx u v)
    (P : α → Prop) [DecidablePred P] :
    ((prefixMultiset L idx).filter P).card ≤
      ((prefixMultiset L (unitTransfer idx u v)).filter P).card + 1 := by
  have hu_lt : idx u - 1 < (L u).length := by have := htr.2.1; omega
  have h := congrArg (fun M ↦ (M.filter P).card) (prefixMultiset_unitTransfer hu_le htr)
  simp only [Multiset.filter_add, Multiset.card_add] at h
  have h1 : (({(L u)[idx u - 1]'hu_lt} : Multiset α).filter P).card ≤ 1 := by
    rw [Multiset.filter_singleton]; split_ifs <;> simp
  omega

private theorem filter_card_suffix_step {L : Fin m → List α} {idx : Fin m → ℕ}
    {u v : Fin m} (hu_le : idx u ≤ (L u).length) (htr : IsFeasibleTransfer L idx u v)
    (P : α → Prop) [DecidablePred P] :
    ((suffixMultiset L idx).filter P).card ≤
      ((suffixMultiset L (unitTransfer idx u v)).filter P).card + 1 := by
  have h := congrArg (fun M ↦ (M.filter P).card) (suffixMultiset_unitTransfer hu_le htr)
  simp only [Multiset.filter_add, Multiset.card_add] at h
  have h1 : (({(L v)[idx v]'htr.2.2} : Multiset α).filter P).card ≤ 1 := by
    rw [Multiset.filter_singleton]; split_ifs <;> simp
  omega

private theorem filter_card_prefix_seq {L : Fin m → List α} {K : ℕ} {idx : Fin m → ℕ}
    {moves : List (Fin m × Fin m)} (hfeas : IsFeasible L K idx) (hseq : IsFeasibleSeq L idx moves)
    (P : α → Prop) [DecidablePred P] :
    ((prefixMultiset L idx).filter P).card ≤
      ((prefixMultiset L (applyTransfers idx moves)).filter P).card + moves.length := by
  induction moves generalizing idx with
  | nil => simp [applyTransfers]
  | cons mv rest ih =>
    rcases mv with ⟨u, v⟩
    have hstep := filter_card_prefix_step (hfeas.1 u) hseq.1 P
    have hrec := ih (hseq.1.isFeasible hfeas) hseq.2
    simp only [applyTransfers, List.length_cons]
    omega

private theorem filter_card_suffix_seq {L : Fin m → List α} {K : ℕ} {idx : Fin m → ℕ}
    {moves : List (Fin m × Fin m)} (hfeas : IsFeasible L K idx) (hseq : IsFeasibleSeq L idx moves)
    (P : α → Prop) [DecidablePred P] :
    ((suffixMultiset L idx).filter P).card ≤
      ((suffixMultiset L (applyTransfers idx moves)).filter P).card + moves.length := by
  induction moves generalizing idx with
  | nil => simp [applyTransfers]
  | cons mv rest ih =>
    rcases mv with ⟨u, v⟩
    have hstep := filter_card_suffix_step (hfeas.1 u) hseq.1 P
    have hrec := ih (hseq.1.isFeasible hfeas) hseq.2
    simp only [applyTransfers, List.length_cons]
    omega

variable [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

private theorem greedy_feasible {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {g : ℕ → Fin m → ℕ}
    (hfeas : IsFeasible L K idx) (hg : IsGreedyExtremalSeq L hm idx g) :
    ∀ r : ℕ, IsFeasible L K (g r) := by
  intro r
  induction r with
  | zero => rw [hg.1]; exact hfeas
  | succ r ih =>
    by_cases hpos : ((0 : α) : WithBot α) < imbalancePotential L (g r) hm
    · obtain ⟨p, q, hext, hstep⟩ := (hg.2 r).1 hpos
      rw [hstep]
      have hlt := (zero_lt_imbalancePotential_iff L (g r) hm).mp hpos
      exact (hext.isFeasibleTransfer hL ih hlt).isFeasible ih
    · rw [(hg.2 r).2 (not_lt.mp hpos)]
      exact ih

private theorem greedy_maxLeftVal_le {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {g : ℕ → Fin m → ℕ}
    (hfeas : IsFeasible L K idx) (hg : IsGreedyExtremalSeq L hm idx g)
    {moves : List (Fin m × Fin m)} (hseq : IsFeasibleSeq L idx moves) :
    maxLeftVal L (g moves.length) hm ≤ maxLeftVal L (applyTransfers idx moves) hm := by
  let s := moves.length
  let j := applyTransfers idx moves
  have hj : IsFeasible L K j := hseq.isFeasible hfeas
  by_cases hval : ∃ r ≤ s, imbalancePotential L (g r) hm ≤ ((0 : α) : WithBot α)
  · obtain ⟨r, hrs, hle⟩ := hval
    have hconst : ∀ d : ℕ, g (r + d) = g r := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, (hg.2 (r + d)).2 (ih ▸ hle), ih]
    have hgs : g s = g r := by
      have : r + (s - r) = s := by omega
      rw [← this, hconst (s - r)]
    have hvalid : IsValidCoRank L K (g r) :=
      (isValidCoRank_iff_imbalancePotential_le_zero hm).mpr ⟨greedy_feasible hL hfeas hg r, hle⟩
    rw [hgs]
    exact hvalid.maxLeftVal_le hL hm hj
  · push Not at hval
    by_contra hlt
    push Not at hlt
    obtain ⟨p_s, hp_s⟩ := exists_maxLeftVal L (g s) hm
    rw [← hp_s] at hlt
    rcases eq_negInf_or_exists_ofVal (leftVal_ne_posInf L (g s) p_s) with hneg | ⟨a, ha⟩
    · rw [hneg] at hlt
      exact not_lt_of_ge (negInf_le _) hlt
    · rw [ha] at hlt
      have hgs_feas := greedy_feasible hL hfeas hg s
      have hj_lt : ∀ x ∈ prefixMultiset L j, x < a := by
        intro x hx
        obtain ⟨t, hxt⟩ := mem_prefixMultiset_iff.mp hx
        have h1 : ofVal x ≤ leftVal L j t := ofVal_le_leftVal_of_mem_take hL (hj.1 t) hxt
        have h2 : leftVal L j t ≤ maxLeftVal L j hm := leftVal_le_maxLeftVal L j hm t
        exact ofVal_lt_ofVal.mp (lt_of_le_of_lt (h1.trans h2) hlt)
      have hcount_j_ge : K ≤ ((totalMultiset L).filter (· < a)).card := by
        rw [← prefixMultiset_add_suffixMultiset L j, Multiset.filter_add, Multiset.card_add]
        rw [Multiset.filter_eq_self.mpr hj_lt, card_prefixMultiset hj]
        exact Nat.le_add_right K _
      have hcount_init_le : ((prefixMultiset L idx).filter (a ≤ ·)).card ≤ s := by
        have hle := filter_card_prefix_seq hfeas hseq (a ≤ ·)
        have hzero : (prefixMultiset L j).filter (a ≤ ·) = 0 :=
          Multiset.filter_eq_nil.mpr fun x hx ↦ not_le_of_gt (hj_lt x hx)
        rw [show applyTransfers idx moves = j from rfl, hzero, Multiset.card_zero, zero_add] at hle
        exact hle
      by_cases hmid : ∃ r < s, ofVal a ≤ minRightVal L (g r) hm
      · obtain ⟨r, hrs, hr_ge⟩ := hmid
        have hgr_feas := greedy_feasible hL hfeas hg r
        have hgr_pos : ((0 : α) : WithBot α) < imbalancePotential L (g r) hm :=
          hval r (le_of_lt hrs)
        have hgr_lt : minRightVal L (g r) hm < maxLeftVal L (g r) hm :=
          (zero_lt_imbalancePotential_iff L (g r) hm).mp hgr_pos
        obtain ⟨pr, hpr⟩ := exists_maxLeftVal L (g r) hm
        have hpr_gt : ofVal a < leftVal L (g r) pr := by
          rw [hpr]; exact lt_of_le_of_lt hr_ge hgr_lt
        have hpr_pos : 0 < g r pr := by
          by_contra h0
          have : g r pr = 0 := by omega
          rw [leftVal_zero L (g r) this] at hpr_gt
          exact not_lt_of_ge (negInf_le _) hpr_gt
        let b_r := (L pr)[g r pr - 1]'(by have := hgr_feas.1 pr; omega)
        have hbr_gt : a < b_r := by
          rw [leftVal_of_pos L (g r) hpr_pos (hgr_feas.1 pr), ofVal_lt_ofVal] at hpr_gt
          exact hpr_gt
        have hbr_mem : b_r ∈ prefixMultiset L (g r) := by
          rw [mem_prefixMultiset_iff]
          refine ⟨pr, List.mem_iff_getElem.mpr ⟨g r pr - 1, ?_, List.getElem_take⟩⟩
          rw [List.length_take, min_eq_left (hgr_feas.1 pr)]
          omega
        have hsuf_ge : ∀ x ∈ suffixMultiset L (g r), a ≤ x := by
          intro x hx
          obtain ⟨t, hxt⟩ := mem_suffixMultiset_iff.mp hx
          have h1 : ofVal a ≤ rightVal L (g r) t :=
            hr_ge.trans (minRightVal_le_rightVal L (g r) hm t)
          have h2 : rightVal L (g r) t ≤ ofVal x := rightVal_le_ofVal_of_mem_drop hL hxt
          exact ofVal_le_ofVal.mp (h1.trans h2)
        have hcount_gr : ((totalMultiset L).filter (· < a)).card < K := by
          rw [← prefixMultiset_add_suffixMultiset L (g r), Multiset.filter_add, Multiset.card_add]
          have hsuf0 : (suffixMultiset L (g r)).filter (· < a) = 0 :=
            Multiset.filter_eq_nil.mpr fun x hx ↦ not_lt_of_ge (hsuf_ge x hx)
          rw [hsuf0, Multiset.card_zero, add_zero, ← card_prefixMultiset hgr_feas]
          apply Multiset.card_lt_card
          rw [Multiset.lt_iff_cons_le]
          refine ⟨b_r, ?_⟩
          rw [Multiset.le_iff_count]
          intro x
          by_cases hx : x = b_r
          · subst hx
            have hpos := Multiset.count_pos.mpr hbr_mem
            have hnot : ¬(b_r < a) := not_lt_of_gt hbr_gt
            simp only [Multiset.count_cons_self, Multiset.count_filter, hnot, ↓reduceIte]
            omega
          · simp only [Multiset.count_cons_of_ne hx, Multiset.count_filter]
            split_ifs <;> omega
        omega
      · push Not at hmid
        -- Every step r < s adds an element < a; backward induction shows ≥ 1 + (s - r) items ≥ a.
        have hback : ∀ d ≤ s, 1 + d ≤ ((prefixMultiset L (g (s - d))).filter (a ≤ ·)).card := by
          intro d
          induction d with
          | zero =>
            intro _
            simp only [Nat.sub_zero, add_zero]
            have ha_mem : a ∈ prefixMultiset L (g s) := by
              have hp_pos : 0 < g s p_s := by
                by_contra h0
                have : g s p_s = 0 := by omega
                rw [leftVal_zero L (g s) this] at ha
                exact ofVal_ne_negInf a ha.symm
              rw [leftVal_of_pos L (g s) hp_pos (hgs_feas.1 p_s), ofVal_eq_ofVal] at ha
              rw [mem_prefixMultiset_iff]
              refine ⟨p_s, List.mem_iff_getElem.mpr
                ⟨g s p_s - 1, ?_, by rw [List.getElem_take]; exact ha⟩⟩
              rw [List.length_take, min_eq_left (hgs_feas.1 p_s)]
              omega
            have hmem_filt : a ∈ (prefixMultiset L (g s)).filter (a ≤ ·) :=
              Multiset.mem_filter.mpr ⟨ha_mem, le_rfl⟩
            exact Multiset.card_pos.mpr (fun h ↦ by simp [h] at hmem_filt)
          | succ d ih =>
            intro hd
            have hrec := ih (by omega)
            let r := s - (d + 1)
            have hr_lt : r < s := by omega
            have hr_succ : r + 1 = s - d := by omega
            have hgr_feas := greedy_feasible hL hfeas hg r
            have hgr_pos := hval r (le_of_lt hr_lt)
            obtain ⟨pr, qr, hext_r, hstep_r⟩ := (hg.2 r).1 hgr_pos
            have hgr_lt := (zero_lt_imbalancePotential_iff L (g r) hm).mp hgr_pos
            have htr_r := hext_r.isFeasibleTransfer hL hgr_feas hgr_lt
            have hpr_lt_len : g r pr - 1 < (L pr).length := by
              have := htr_r.2.1; have := hgr_feas.1 pr; omega
            have hqr_lt_a : (L qr)[g r qr]'htr_r.2.2 < a := by
              have hmin_lt := hmid r hr_lt
              rw [← hext_r.2, rightVal_of_lt L (g r) htr_r.2.2, ofVal_lt_ofVal] at hmin_lt
              exact hmin_lt
            have hpre_eq := congrArg (fun M ↦ (M.filter (a ≤ ·)).card)
              (prefixMultiset_unitTransfer (hgr_feas.1 pr) htr_r)
            rw [← hstep_r, hr_succ] at hpre_eq
            simp only [Multiset.filter_add, Multiset.card_add] at hpre_eq
            have hq_filt :
                (({(L qr)[g r qr]'htr_r.2.2} : Multiset α).filter (a ≤ ·)).card = 0 := by
              rw [Multiset.filter_singleton, ite_eq_right (not_le_of_gt hqr_lt_a)]
              simp
            rw [hq_filt, add_zero] at hpre_eq
            have hgr_nonempty : 0 < ((prefixMultiset L (g r)).filter (a ≤ ·)).card := by
              have hp_filt_le :
                  (({(L pr)[g r pr - 1]'hpr_lt_len} : Multiset α).filter (a ≤ ·)).card ≤ 1 := by
                rw [Multiset.filter_singleton]; split_ifs <;> simp
              omega
            obtain ⟨x, hx_filt⟩ := Multiset.exists_mem_of_ne_zero
              (Multiset.card_pos.mp hgr_nonempty)
            have ⟨hx_mem, hax⟩ := Multiset.mem_filter.mp hx_filt
            have hpr_ge_a : a ≤ (L pr)[g r pr - 1]'hpr_lt_len := by
              obtain ⟨t, hxt⟩ := mem_prefixMultiset_iff.mp hx_mem
              have h1 : ofVal x ≤ leftVal L (g r) t :=
                ofVal_le_leftVal_of_mem_take hL (hgr_feas.1 t) hxt
              have h2 : leftVal L (g r) t ≤ leftVal L (g r) pr := by
                rw [hext_r.1]; exact leftVal_le_maxLeftVal L (g r) hm t
              rw [leftVal_of_pos L (g r) htr_r.2.1 (hgr_feas.1 pr)] at h2
              exact le_trans hax (ofVal_le_ofVal.mp (h1.trans h2))
            have hp_filt :
                (({(L pr)[g r pr - 1]'hpr_lt_len} : Multiset α).filter (a ≤ ·)).card = 1 := by
              rw [Multiset.filter_singleton, ite_eq_left hpr_ge_a, Multiset.card_singleton]
            rw [hp_filt] at hpre_eq
            change 1 + (d + 1) ≤ ((prefixMultiset L (g r)).filter (a ≤ ·)).card
            omega
        have h0 := hback s le_rfl
        rw [Nat.sub_self, hg.1] at h0
        omega

private theorem greedy_le_minRightVal {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {g : ℕ → Fin m → ℕ}
    (hfeas : IsFeasible L K idx) (hg : IsGreedyExtremalSeq L hm idx g)
    {moves : List (Fin m × Fin m)} (hseq : IsFeasibleSeq L idx moves) :
    minRightVal L (applyTransfers idx moves) hm ≤ minRightVal L (g moves.length) hm := by
  let s := moves.length
  let j := applyTransfers idx moves
  have hj : IsFeasible L K j := hseq.isFeasible hfeas
  by_cases hval : ∃ r ≤ s, imbalancePotential L (g r) hm ≤ ((0 : α) : WithBot α)
  · obtain ⟨r, hrs, hle⟩ := hval
    have hconst : ∀ d : ℕ, g (r + d) = g r := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, (hg.2 (r + d)).2 (ih ▸ hle), ih]
    have hgs : g s = g r := by
      have : r + (s - r) = s := by omega
      rw [← this, hconst (s - r)]
    have hvalid : IsValidCoRank L K (g r) :=
      (isValidCoRank_iff_imbalancePotential_le_zero hm).mpr ⟨greedy_feasible hL hfeas hg r, hle⟩
    rw [hgs]
    exact hvalid.le_minRightVal hL hm hj
  · push Not at hval
    by_contra hlt
    push Not at hlt
    obtain ⟨q_s, hq_s⟩ := exists_minRightVal L (g s) hm
    rw [← hq_s] at hlt
    rcases eq_posInf_or_exists_ofVal (rightVal_ne_negInf L (g s) q_s) with hpos | ⟨b, hb⟩
    · rw [hpos] at hlt
      exact not_lt_of_ge (le_posInf _) hlt
    · rw [hb] at hlt
      have hgs_feas := greedy_feasible hL hfeas hg s
      have hj_gt : ∀ x ∈ suffixMultiset L j, b < x := by
        intro x hx
        obtain ⟨t, hxt⟩ := mem_suffixMultiset_iff.mp hx
        have h1 : minRightVal L j hm ≤ rightVal L j t := minRightVal_le_rightVal L j hm t
        have h2 : rightVal L j t ≤ ofVal x := rightVal_le_ofVal_of_mem_drop hL hxt
        exact ofVal_lt_ofVal.mp (lt_of_lt_of_le hlt (h1.trans h2))
      have hcount_init_le : ((suffixMultiset L idx).filter (· ≤ b)).card ≤ s := by
        have hle := filter_card_suffix_seq hfeas hseq (· ≤ b)
        have hzero : (suffixMultiset L j).filter (· ≤ b) = 0 :=
          Multiset.filter_eq_nil.mpr fun x hx ↦ not_le_of_gt (hj_gt x hx)
        rw [show applyTransfers idx moves = j from rfl, hzero, Multiset.card_zero, zero_add] at hle
        exact hle
      by_cases hmid : ∃ r < s, maxLeftVal L (g r) hm ≤ ofVal b
      · obtain ⟨r, hrs, hr_le⟩ := hmid
        have hgr_feas := greedy_feasible hL hfeas hg r
        have hgr_pos : ((0 : α) : WithBot α) < imbalancePotential L (g r) hm :=
          hval r (le_of_lt hrs)
        have hgr_lt : minRightVal L (g r) hm < maxLeftVal L (g r) hm :=
          (zero_lt_imbalancePotential_iff L (g r) hm).mp hgr_pos
        obtain ⟨qr, hqr⟩ := exists_minRightVal L (g r) hm
        have hqr_lt : rightVal L (g r) qr < ofVal b := by
          rw [hqr]; exact lt_of_lt_of_le hgr_lt hr_le
        have hqr_idx : g r qr < (L qr).length := by
          by_contra hge
          rw [rightVal_of_ge L (g r) (not_lt.mp hge)] at hqr_lt
          exact not_lt_of_ge (le_posInf _) hqr_lt
        let a_r := (L qr)[g r qr]'hqr_idx
        have har_lt : a_r < b := by
          rw [rightVal_of_lt L (g r) hqr_idx, ofVal_lt_ofVal] at hqr_lt
          exact hqr_lt
        have har_mem : a_r ∈ suffixMultiset L (g r) := by
          rw [mem_suffixMultiset_iff]
          refine ⟨qr, List.mem_iff_getElem.mpr ⟨0, ?_, by rw [List.getElem_drop]; simp [a_r]⟩⟩
          rw [List.length_drop]
          omega
        have hpre_le : ∀ x ∈ prefixMultiset L (g r), x ≤ b := by
          intro x hx
          obtain ⟨t, hxt⟩ := mem_prefixMultiset_iff.mp hx
          have h1 : ofVal x ≤ leftVal L (g r) t :=
            ofVal_le_leftVal_of_mem_take hL (hgr_feas.1 t) hxt
          have h2 : leftVal L (g r) t ≤ ofVal b :=
            (leftVal_le_maxLeftVal L (g r) hm t).trans hr_le
          exact ofVal_le_ofVal.mp (h1.trans h2)
        have hcard_suf_eq : (suffixMultiset L j).card = (suffixMultiset L (g r)).card := by
          have h1 := congrArg Multiset.card (prefixMultiset_add_suffixMultiset L j)
          have h2 := congrArg Multiset.card (prefixMultiset_add_suffixMultiset L (g r))
          rw [Multiset.card_add, card_prefixMultiset hj] at h1
          rw [Multiset.card_add, card_prefixMultiset hgr_feas] at h2
          omega
        have hcount_j_ge :
            (suffixMultiset L (g r)).card ≤ ((totalMultiset L).filter (b < ·)).card := by
          rw [← hcard_suf_eq, ← prefixMultiset_add_suffixMultiset L j, Multiset.filter_add,
            Multiset.card_add, Multiset.filter_eq_self.mpr hj_gt]
          exact Nat.le_add_left _ _
        have hcount_gr :
            ((totalMultiset L).filter (b < ·)).card < (suffixMultiset L (g r)).card := by
          rw [← prefixMultiset_add_suffixMultiset L (g r), Multiset.filter_add, Multiset.card_add]
          have hpre0 : (prefixMultiset L (g r)).filter (b < ·) = 0 :=
            Multiset.filter_eq_nil.mpr fun x hx ↦ not_lt_of_ge (hpre_le x hx)
          rw [hpre0, Multiset.card_zero, zero_add]
          apply Multiset.card_lt_card
          rw [Multiset.lt_iff_cons_le]
          refine ⟨a_r, ?_⟩
          rw [Multiset.le_iff_count]
          intro x
          by_cases hx : x = a_r
          · subst hx
            have hpos := Multiset.count_pos.mpr har_mem
            have hnot : ¬(b < a_r) := not_lt_of_gt har_lt
            simp only [Multiset.count_cons_self, Multiset.count_filter, hnot, ↓reduceIte]
            omega
          · simp only [Multiset.count_cons_of_ne hx, Multiset.count_filter]
            split_ifs <;> omega
        omega
      · push Not at hmid
        have hback : ∀ d ≤ s, 1 + d ≤ ((suffixMultiset L (g (s - d))).filter (· ≤ b)).card := by
          intro d
          induction d with
          | zero =>
            intro _
            simp only [Nat.sub_zero, add_zero]
            have hb_mem : b ∈ suffixMultiset L (g s) := by
              have hq_lt : g s q_s < (L q_s).length := by
                by_contra hge
                rw [rightVal_of_ge L (g s) (not_lt.mp hge)] at hb
                exact ofVal_ne_posInf b hb.symm
              rw [rightVal_of_lt L (g s) hq_lt, ofVal_eq_ofVal] at hb
              rw [mem_suffixMultiset_iff]
              refine ⟨q_s, List.mem_iff_getElem.mpr
                ⟨0, ?_, by rw [List.getElem_drop]; simpa using hb⟩⟩
              rw [List.length_drop]
              omega
            have hmem_filt : b ∈ (suffixMultiset L (g s)).filter (· ≤ b) :=
              Multiset.mem_filter.mpr ⟨hb_mem, le_rfl⟩
            exact Multiset.card_pos.mpr (fun h ↦ by simp [h] at hmem_filt)
          | succ d ih =>
            intro hd
            have hrec := ih (by omega)
            let r := s - (d + 1)
            have hr_lt : r < s := by omega
            have hr_succ : r + 1 = s - d := by omega
            have hgr_feas := greedy_feasible hL hfeas hg r
            have hgr_pos := hval r (le_of_lt hr_lt)
            obtain ⟨pr, qr, hext_r, hstep_r⟩ := (hg.2 r).1 hgr_pos
            have hgr_lt := (zero_lt_imbalancePotential_iff L (g r) hm).mp hgr_pos
            have htr_r := hext_r.isFeasibleTransfer hL hgr_feas hgr_lt
            have hpr_lt_len : g r pr - 1 < (L pr).length := by
              have := htr_r.2.1; have := hgr_feas.1 pr; omega
            have hpr_gt_b : b < (L pr)[g r pr - 1]'hpr_lt_len := by
              have hmax_gt := hmid r hr_lt
              rw [← hext_r.1, leftVal_of_pos L (g r) htr_r.2.1 (hgr_feas.1 pr),
                ofVal_lt_ofVal] at hmax_gt
              exact hmax_gt
            have hsuf_eq := congrArg (fun M ↦ (M.filter (· ≤ b)).card)
              (suffixMultiset_unitTransfer (hgr_feas.1 pr) htr_r)
            rw [← hstep_r, hr_succ] at hsuf_eq
            simp only [Multiset.filter_add, Multiset.card_add] at hsuf_eq
            have hp_filt :
                (({(L pr)[g r pr - 1]'hpr_lt_len} : Multiset α).filter (· ≤ b)).card = 0 := by
              rw [Multiset.filter_singleton, ite_eq_right (not_le_of_gt hpr_gt_b)]
              simp
            rw [hp_filt, add_zero] at hsuf_eq
            have hgr_nonempty : 0 < ((suffixMultiset L (g r)).filter (· ≤ b)).card := by
              have hq_filt_le :
                  (({(L qr)[g r qr]'htr_r.2.2} : Multiset α).filter (· ≤ b)).card ≤ 1 := by
                rw [Multiset.filter_singleton]; split_ifs <;> simp
              omega
            obtain ⟨x, hx_filt⟩ := Multiset.exists_mem_of_ne_zero
              (Multiset.card_pos.mp hgr_nonempty)
            have ⟨hx_mem, hxb⟩ := Multiset.mem_filter.mp hx_filt
            have hqr_le_b : (L qr)[g r qr]'htr_r.2.2 ≤ b := by
              obtain ⟨t, hxt⟩ := mem_suffixMultiset_iff.mp hx_mem
              have h1 : rightVal L (g r) qr ≤ rightVal L (g r) t := by
                rw [hext_r.2]; exact minRightVal_le_rightVal L (g r) hm t
              have h2 : rightVal L (g r) t ≤ ofVal x := rightVal_le_ofVal_of_mem_drop hL hxt
              rw [rightVal_of_lt L (g r) htr_r.2.2] at h1
              exact le_trans (ofVal_le_ofVal.mp (h1.trans h2)) hxb
            have hq_filt :
                (({(L qr)[g r qr]'htr_r.2.2} : Multiset α).filter (· ≤ b)).card = 1 := by
              rw [Multiset.filter_singleton, ite_eq_left hqr_le_b, Multiset.card_singleton]
            rw [hq_filt] at hsuf_eq
            change 1 + (d + 1) ≤ ((suffixMultiset L (g r)).filter (· ≤ b)).card
            omega
        have h0 := hback s le_rfl
        rw [Nat.sub_self, hg.1] at h0
        omega

/-- **Global `k`-step greedy extremal optimality** (structural exchange repair of Lemma 2):
Starting from any feasible cut vector `idx`, for any finite sequence `moves` of feasible unit
transfers and every intermediate step `s ≤ moves.length`, any greedy extremal trajectory `g`
achieves a weakly smaller imbalance potential `Φ(g s) ≤ Φ(applyTransfers idx (moves.take s))`. -/
public theorem greedy_extremal_sequence_optimal {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idx : Fin m → ℕ} {hm : 0 < m} {g : ℕ → Fin m → ℕ}
    (hfeas : IsFeasible L K idx) (hg : IsGreedyExtremalSeq L hm idx g)
    {moves : List (Fin m × Fin m)} (hseq : IsFeasibleSeq L idx moves)
    {s : ℕ} (hs : s ≤ moves.length) :
    imbalancePotential L (g s) hm ≤
      imbalancePotential L (applyTransfers idx (moves.take s)) hm := by
  have htake_seq := hseq.take s
  have hlen : (moves.take s).length = s := by rw [List.length_take, min_eq_left hs]
  have h1 := greedy_maxLeftVal_le hL hfeas hg htake_seq
  have h2 := greedy_le_minRightVal hL hfeas hg htake_seq
  rw [hlen] at h1 h2
  exact extSub_le_extSub (maxLeftVal_ne_posInf L (applyTransfers idx (moves.take s)) hm)
    (minRightVal_ne_negInf L (g s) hm)
    (minRightVal_ne_negInf L (applyTransfers idx (moves.take s)) hm) h1 h2

end GreedyOptimalityProof

end TransferSequences

section Lemma2Refutations

/-! ### Formal Refutations of Lemma 2 (`main.tex:264-268`) and Proof-Sketch Overshoot (`L288`) -/

/-- Counterexample family 1 for Lemma 2 (`main.tex:264-268`, dynamic infeasibility):
3 sorted sequences `[[1, 2], [3, 11], [0, 1, 7]]`. -/
@[expose] public def cexDynamicInfeasL : Fin 3 → List ℤ :=
  ![[1, 2], [3, 11], [0, 1, 7]]

/-- Initial cut vector `(0, 0, 3)` (`K = 3`) for counterexample 1. -/
@[expose] public def cexDynamicInfeasIdx : Fin 3 → ℕ :=
  ![0, 0, 3]

/-- **Refutation 1 of Lemma 2 (`main.tex:264-268`, dynamic extremality / infeasibility)**:
On sorted integer sequences `L = ![[1, 2], [3, 11], [0, 1, 7]]` and feasible `idx = ![0, 0, 3]`
(`K = 3`), the 2-step sequence `[(2, 1), (1, 0)]` is feasible and strictly decreases `Φ` at every
step (`6 → 2 → -1`), with step 1 non-extremal and step 2 dynamically extremal at `i_1`, yet
reordering to place the extremal transfer first (`[(1, 0), (2, 1)]`) is **infeasible** at `idx`. -/
public theorem lemma_exchange_order_refuted_dynamic_infeasible :
    let hm : 0 < 3 := by decide
    (∀ t : Fin 3, (cexDynamicInfeasL t).SortedLE) ∧
    IsFeasible cexDynamicInfeasL 3 cexDynamicInfeasIdx ∧
    IsFeasibleSeq cexDynamicInfeasL cexDynamicInfeasIdx [(2, 1), (1, 0)] ∧
    IsStrictlyDecreasingSeq cexDynamicInfeasL hm cexDynamicInfeasIdx [(2, 1), (1, 0)] ∧
    ¬IsExtremalTransfer cexDynamicInfeasL cexDynamicInfeasIdx hm 2 1 ∧
    IsExtremalTransfer cexDynamicInfeasL (unitTransfer cexDynamicInfeasIdx 2 1) hm 1 0 ∧
    ¬IsFeasibleSeq cexDynamicInfeasL cexDynamicInfeasIdx [(1, 0), (2, 1)] := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; fin_cases t <;> decide
  · refine ⟨fun t ↦ by fin_cases t <;> decide, by decide⟩
  · refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, trivial⟩
  · refine ⟨by decide, by decide, trivial⟩
  · unfold IsExtremalTransfer; decide
  · unfold IsExtremalTransfer; decide
  · intro h
    have h0 : 0 < cexDynamicInfeasIdx 1 := h.1.2.1
    simp [cexDynamicInfeasIdx] at h0

/-- Counterexample family 2 for Lemma 2 (`main.tex:264-268`, dynamic extremality with all elements
strictly distinct and all permutations feasible): `[[3, 11, 12], [2, 5, 8], [6, 7, 9]]`. -/
@[expose] public def cexDynamicWorsenL : Fin 3 → List ℤ :=
  ![[3, 11, 12], [2, 5, 8], [6, 7, 9]]

/-- Initial cut vector `(2, 2, 1)` (`K = 5`) for counterexample 2. -/
@[expose] public def cexDynamicWorsenIdx : Fin 3 → ℕ :=
  ![2, 2, 1]

/-- **Refutation 2 of Lemma 2 (`main.tex:264-268`, dynamic extremality / strictly worsens `Φ`)**:
Even on strictly sorted sequences with all 9 elements pairwise distinct (`L = ![[3, 11, 12],
[2, 5, 8], [6, 7, 9]]`) and interior feasible `idx = ![2, 2, 1]` (`K = 5`) where both orders of
`[(0, 1), (1, 2)]` are feasible, the sequence `[(0, 1), (1, 2)]` strictly decreases `Φ` at every
step (`4 → 1 → -1`) with `(0, 1)` non-extremal at `i_0` and `(1, 2)` dynamically extremal at
`i_1`, yet executing `(1, 2)` before `(0, 1)` strictly **worsens** `Φ` at step 1 (`6 > 1`, and
even `6 > 4 = Φ(i_0)`). -/
public theorem lemma_exchange_order_refuted_dynamic_worsens_phi :
    let hm : 0 < 3 := by decide
    (∀ t : Fin 3, (cexDynamicWorsenL t).SortedLE) ∧
    IsFeasible cexDynamicWorsenL 5 cexDynamicWorsenIdx ∧
    IsFeasibleSeq cexDynamicWorsenL cexDynamicWorsenIdx [(0, 1), (1, 2)] ∧
    IsFeasibleSeq cexDynamicWorsenL cexDynamicWorsenIdx [(1, 2), (0, 1)] ∧
    IsStrictlyDecreasingSeq cexDynamicWorsenL hm cexDynamicWorsenIdx [(0, 1), (1, 2)] ∧
    ¬IsExtremalTransfer cexDynamicWorsenL cexDynamicWorsenIdx hm 0 1 ∧
    IsExtremalTransfer cexDynamicWorsenL (unitTransfer cexDynamicWorsenIdx 0 1) hm 1 2 ∧
    imbalancePotential cexDynamicWorsenL (unitTransfer cexDynamicWorsenIdx 0 1) hm <
      imbalancePotential cexDynamicWorsenL (unitTransfer cexDynamicWorsenIdx 1 2) hm := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; fin_cases t <;> decide
  · refine ⟨fun t ↦ by fin_cases t <;> decide, by decide⟩
  · refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, trivial⟩
  · refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, trivial⟩
  · refine ⟨by decide, by decide, trivial⟩
  · unfold IsExtremalTransfer; decide
  · unfold IsExtremalTransfer; decide
  · decide

/-- Counterexample family 3 for Lemma 2 (`main.tex:264-268`, static initial extremality with all
elements strictly distinct and all permutations feasible):
`[[8, 10, 13], [3, 9, 11], [1, 2, 6]]`. -/
@[expose] public def cexStaticWorsenL : Fin 3 → List ℤ :=
  ![[8, 10, 13], [3, 9, 11], [1, 2, 6]]

/-- Initial cut vector `(2, 1, 1)` (`K = 4`) for counterexample 3. -/
@[expose] public def cexStaticWorsenIdx : Fin 3 → ℕ :=
  ![2, 1, 1]

private theorem perm_two_elems {β : Type*} {a b : β} {l : List β} (h : l.Perm [a, b]) :
    l = [a, b] ∨ l = [b, a] := by
  have hlen : l.length = 2 := by simpa using h.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have hx : x = a ∨ x = b := by
      have := h.mem_iff.mp (by simp : x ∈ [x, y])
      simpa using this
    rcases hx with rfl | rfl
    · have hy : [y].Perm [b] := (List.perm_cons x).mp h
      have hyeq : y = b := by
        have := hy.mem_iff.mp (by simp : y ∈ [y])
        simpa using this
      exact Or.inl (by rw [hyeq])
    · have h2 : [x, y].Perm [x, a] := h.trans (List.Perm.swap x a [])
      have hy : [y].Perm [a] := (List.perm_cons x).mp h2
      have hyeq : y = a := by
        have := hy.mem_iff.mp (by simp : y ∈ [y])
        simpa using this
      exact Or.inr (by rw [hyeq])
  · simp at hlen

/-- **Refutation 3 of Lemma 2 (`main.tex:264-268`, static extremality / every reordering worsens
`Φ`)**: On strictly sorted sequences with all 9 elements pairwise distinct (`L = ![[8, 10, 13],
[3, 9, 11], [1, 2, 6]]`) and feasible `idx = ![2, 1, 1]` (`K = 4`), the 3-step sequence
`moves = [(1, 2), (0, 1), (0, 2)]` is feasible and strictly decreases `Φ` at every step
(`8 → 7 → 2 → -2`), with `(0, 2)` extremal at both `i_0` and `i_2` and both `(1, 2)` and `(0, 1)`
non-extremal at `i_0`. Every permutation `moves'` of `moves` that places the extremal transfer
`(0, 2)` first (namely `[(0, 2), (1, 2), (0, 1)]` and `[(0, 2), (0, 1), (1, 2)]`) strictly
**worsens** `Φ` at intermediate step 2 (`5 > 2` and `3 > 2`, respectively). -/
public theorem lemma_exchange_order_refuted_static_worsens_phi :
    let hm : 0 < 3 := by decide
    let moves : List (Fin 3 × Fin 3) := [(1, 2), (0, 1), (0, 2)]
    (∀ t : Fin 3, (cexStaticWorsenL t).SortedLE) ∧
    IsFeasible cexStaticWorsenL 4 cexStaticWorsenIdx ∧
    IsFeasibleSeq cexStaticWorsenL cexStaticWorsenIdx moves ∧
    IsStrictlyDecreasingSeq cexStaticWorsenL hm cexStaticWorsenIdx moves ∧
    IsExtremalTransfer cexStaticWorsenL cexStaticWorsenIdx hm 0 2 ∧
    IsExtremalTransfer cexStaticWorsenL
      (applyTransfers cexStaticWorsenIdx [(1, 2), (0, 1)]) hm 0 2 ∧
    ∀ moves' : List (Fin 3 × Fin 3),
      moves'.Perm moves → moves'.head? = some (0, 2) →
      ∃ r ≤ 3,
        imbalancePotential cexStaticWorsenL
            (applyTransfers cexStaticWorsenIdx (moves.take r)) hm <
          imbalancePotential cexStaticWorsenL
            (applyTransfers cexStaticWorsenIdx (moves'.take r)) hm := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; fin_cases t <;> decide
  · refine ⟨fun t ↦ by fin_cases t <;> decide, by decide⟩
  · refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide⟩, trivial⟩
  · refine ⟨by decide, by decide, by decide, trivial⟩
  · unfold IsExtremalTransfer; decide
  · unfold IsExtremalTransfer; decide
  · intro moves' hperm hhead
    cases moves' with
    | nil => simp at hhead
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hperm_rest : rest.Perm [(1, 2), (0, 1)] := by
        have h1 : ((0, 2) :: rest).Perm ((0, 2) :: [(1, 2), (0, 1)]) := by
          refine hperm.trans ?_
          exact List.Perm.trans (List.Perm.swap _ _ _)
            (List.Perm.cons _ (List.Perm.swap _ _ _)) |>.symm
        exact (List.perm_cons (0, 2)).mp h1
      rcases perm_two_elems hperm_rest with rfl | rfl
      · exact ⟨2, by omega, by decide⟩
      · exact ⟨2, by omega, by decide⟩

/-- **Proof-sketch note (`main.tex:288`)**: A single halving round of Algorithm 2 can strictly
increase the imbalance potential `Φ(i) = max_t ℓ_t - min_t r_t`. On `L = ![[0, 0, 10],
[5, 100, 100]]` with `K = 3`, round 1 moves from `i = (3, 0)` (`Φ = 5`) to `i' = (1, 2)`
(`Φ = 100 > 5`). Theorem 1 remains unconditionally true via `halvingPotential`. -/
public theorem phi_strictly_increases_in_alg_step :
    let L : Fin 2 → List ℤ := ![[0, 0, 10], [5, 100, 100]]
    let hm : 0 < 2 := by decide
    let s0 := (initCoRankStateWithCost L 3).1
    (∀ t : Fin 2, (L t).SortedLE) ∧
    3 ≤ totalLen L ∧
    ∃ s1 p q delta swaps,
      coRankStep L s0 = .stepped s1 p q delta swaps ∧
      imbalancePotential L s0.idx hm < imbalancePotential L s1.idx hm := by
  dsimp only
  let L : Fin 2 → List ℤ := ![[0, 0, 10], [5, 100, 100]]
  let hm : 0 < 2 := by decide
  let s0 := (initCoRankStateWithCost L 3).1
  have hL : ∀ t : Fin 2, (L t).SortedLE := fun t ↦ by fin_cases t <;> decide
  have hK : 3 ≤ totalLen L := by decide
  refine ⟨hL, hK, ?_⟩
  let idxStar : Fin 2 → ℕ := ![2, 1]
  have hstar : IsCanonicalCoRank L 3 idxStar := by
    refine ⟨⟨fun t ↦ by fin_cases t <;> decide, by decide⟩, fun s t ↦ ?_⟩
    fin_cases s <;> fin_cases t <;> decide
  have hinit := initCoRankStateWithCost_spec L hK hstar
  have hs0_idx : s0.idx = ![3, 0] := by
    have hwf := waterFill_eq_prefix L (k := 1) (K := 3) (by decide)
    funext t
    rw [congrFun (initCoRankStateWithCost_idx L 3) t]
    have ht := hwf t
    fin_cases t <;> simpa [L] using ht
  have hne : s0.idx ≠ idxStar := by
    intro h
    have h0 := congrFun h 0
    rw [hs0_idx] at h0
    simp [idxStar] at h0
  obtain ⟨s1, p, q, delta, swaps, hstep, hp_gt, hq_lt, hpq, hdelta, _, _, _, hs1_idx_eq,
      _, _, _⟩ :=
    coRankStep_spec_of_ne hL hm hinit.1 hstar hne
  have hp0 : p = 0 := by
    fin_cases p
    · rfl
    · rw [hs0_idx] at hp_gt; simp [idxStar] at hp_gt
  have hq1 : q = 1 := by
    fin_cases q
    · rw [hs0_idx] at hq_lt; simp [idxStar] at hq_lt
    · rfl
  subst hp0 hq1
  have hdelta2 : delta = 2 := by
    rw [hdelta, hs0_idx]
    decide
  have hs1_idx : s1.idx = ![1, 2] := by
    rw [hs1_idx_eq, hdelta2, hs0_idx]
    funext t
    fin_cases t <;> decide
  refine ⟨s1, 0, 1, delta, swaps, hstep, ?_⟩
  rw [hs0_idx, hs1_idx]
  decide

end Lemma2Refutations

end Papers.arxiv_2510_22882
