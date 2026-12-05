module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Khaitan, Ishan Mata, Bhargav
   Narayanan, "Elementary symmetric polynomials under the fixed point measure",
   arXiv:2505.12178, https://arxiv.org/abs/2505.12178. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12178.CalculusAndBounds

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Monotone Flow, Critical-Point Uniqueness, and the $n \ge 4$ Fixed-Point Inequality

Construction of the monotone flow differential operators and completion of the $n \ge 4$ case of
*Elementary symmetric polynomials under the fixed point measure* (`arXiv:2505.12178`):
the differential operators `diffOp` ($\mathcal{O}_k$), the flow factor `flowFactor` ($S_k$), the
individual terms `flowTerm` ($F_k$), the pairing argument and an explicit odd-$n$ counterexample at
the middle index $k = \lfloor n/2 \rfloor$, the even-$n$ and odd-$n$ auxiliary functions
`evenFlowFn` and `oddFlowFn` (repaired to cover $t = 0$ when $n$ is odd), uniqueness of the
positive critical point $\mathbf{1}$, and nonnegativity with strict equality characterization of
`diffFn` ($f_n$) for all $n \ge 4$.

## Main declarations

- `Papers.arxiv_2505_12178.diffOp`, `Papers.arxiv_2505_12178.flowFactor`,
  `Papers.arxiv_2505_12178.diffOp_diffFn_eq`: differential operator
  $\mathcal{O}_k = x_k \partial_k - x_n \partial_n$, factor $S_k$, and factorization
  $\mathcal{O}_k f_n(\mathbf{x}) = \frac{1}{n!}(x_k - x_n) S_k(\mathbf{x})$.
- `Papers.arxiv_2505_12178.flowTerm`,
  `Papers.arxiv_2505_12178.flowFactor_ge_sum_flowTerm`,
  `Papers.arxiv_2505_12178.flowTerm_pos_of_le`,
  `Papers.arxiv_2505_12178.flowFactor_last_pos`: individual terms $F_k$ and positivity of
  $S_{n-1}$ when $x_{n-1} < x_n$.
- `Papers.arxiv_2505_12178.flowTerm_pair_pos`,
  `Papers.arxiv_2505_12178.flowFactor_pos_of_pairing`,
  `Papers.arxiv_2505_12178.counterexample_pairing_odd_half`: pairing lower bound for
  $\lceil n/2 \rceil \le k$ and counterexample to the paper's odd-$n$ pairing step at
  $n = 5$, $k = 2$ (1-indexed).
- `Papers.arxiv_2505_12178.evenFlowFn`, `Papers.arxiv_2505_12178.evenFlowFn_le_flowFactor`,
  `Papers.arxiv_2505_12178.evenFlowFn_pos`, `Papers.arxiv_2505_12178.oddFlowFn`,
  `Papers.arxiv_2505_12178.oddFlowFn_le_flowFactor`, `Papers.arxiv_2505_12178.oddFlowFn_pos`:
  even-$n$ and odd-$n$ auxiliary functions and positivity across all remaining jump indices.
- `Papers.arxiv_2505_12178.eq_ones_of_fderiv_diffFn_eq_zero`,
  `Papers.arxiv_2505_12178.diffFn_nonneg_of_four_le`,
  `Papers.arxiv_2505_12178.diffFn_eq_zero_iff_of_four_le`: uniqueness of the positive critical
  point $\mathbf{1}$ and the main inequality for $n \ge 4$ under standard Lean axioms.

## Source correspondence

- `fixed_point_measures.tex`:
  - Section 2: $\mathcal{O}_k$, $S_k$, $F_k$, pairing
    estimates, even-$n$ lemma, odd-$n$ lemma, critical-point uniqueness, and
    completion of the proof for $n \ge 4$.

## Formalization Notes

- Section 2 (pairing argument for $\lfloor n/2 \rfloor \le k \le n - 2$): when $n = 2\ell + 1$ is
  odd and $k = \ell = \lfloor n/2 \rfloor$, the pair index $n - (\ell + 1) = \ell = k$ is excluded
  from $S_k(\mathbf{x})$ and from $\sum_{i \ne k, n} F_k(x_i)$. Explicit counterexample
  formalized in `counterexample_pairing_odd_half` at $n = 5$; repaired by extending `oddFlowFn`
  to $t = 0$ ($\lceil n/2 \rceil \le k$ for the pairing lemma).
-/

@[expose] public section

namespace Papers.arxiv_2505_12178

open Finset Equiv
open scoped Topology

noncomputable section

/-! ### Combinatorial and coordinate-deletion helpers -/

private lemma notMem_map_succAbove {m : ℕ} (p : Fin (m + 1)) (T : Finset (Fin m)) :
    p ∉ T.map ⟨p.succAbove, Fin.succAbove_right_injective⟩ := by
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨u, _, hu⟩
  exact Fin.succAbove_ne p u hu

/-- Deletion-contraction identity for `elemSymm` with respect to coordinate `p`. -/
theorem elemSymm_succ_eq_removeCoord {m : ℕ} (p : Fin (m + 1)) (j : ℕ)
    (y : Fin (m + 1) → ℝ) :
    elemSymm (m + 1) (j + 1) y =
      elemSymm m (j + 1) (removeCoord p y) + y p * elemSymm m j (removeCoord p y) := by
  rw [elemSymm_def, elemSymm_def, elemSymm_def]
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.powersetCard (j + 1) (Finset.univ : Finset (Fin (m + 1)))) (fun S ↦ p ∈ S),
    add_comm]
  let emb : Fin m ↪ Fin (m + 1) := ⟨p.succAbove, Fin.succAbove_right_injective⟩
  congr 1
  · refine (Finset.sum_bij (fun T _ ↦ T.map emb) ?_ ?_ ?_ ?_).symm
    · intro T hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hT).2]⟩,
        notMem_map_succAbove p T⟩
    · exact fun _ _ _ _ h ↦ Finset.map_injective emb h
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      let T : Finset (Fin m) := Finset.univ.filter (fun u ↦ p.succAbove u ∈ S)
      have hTmap : T.map emb = S := by
        ext s
        simp only [T, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        refine ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hs ↦ ?_⟩
        have hsp : s ≠ p := fun h ↦ hS.2 (h ▸ hs)
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hsp
        exact ⟨u, hs, rfl⟩
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [← Finset.card_map emb, hTmap, hS.1.2]⟩, hTmap⟩
    · intro T _
      simp only [emb, Finset.prod_map, Function.Embedding.coeFn_mk, removeCoord_apply]
  · rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun T _ ↦ insert p (T.map emb)) ?_ ?_ ?_ ?_).symm
    · intro T hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (notMem_map_succAbove p T), Finset.card_map,
          (Finset.mem_powersetCard.mp hT).2]⟩, Finset.mem_insert_self _ _⟩
    · intro T₁ _ T₂ _ h
      have her := congrArg (fun S ↦ Finset.erase S p) h
      rw [Finset.erase_insert (notMem_map_succAbove p T₁),
        Finset.erase_insert (notMem_map_succAbove p T₂)] at her
      exact Finset.map_injective emb her
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      let T : Finset (Fin m) := Finset.univ.filter (fun u ↦ p.succAbove u ∈ S.erase p)
      have hTmap : T.map emb = S.erase p := by
        ext s
        simp only [T, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_erase]
        refine ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hs ↦ ?_⟩
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hs.1
        exact ⟨u, hs, rfl⟩
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [← Finset.card_map emb, hTmap, Finset.card_erase_of_mem hS.2, hS.1.2,
          Nat.add_sub_cancel]⟩,
        by rw [hTmap, Finset.insert_erase hS.2]⟩
    · intro T _
      rw [Finset.prod_insert (notMem_map_succAbove p T), Finset.prod_map]
      simp [removeCoord_apply]

/-- Sum of coordinates after removing one coordinate `p`. -/
theorem sum_removeCoord {n : ℕ} (p : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, removeCoord p f j = ∑ i ∈ Finset.univ.erase p, f i := by
  refine Finset.sum_bij (fun j _ ↦ p.succAbove j)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne p j, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
    (fun i hi ↦ by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hi)
      exact ⟨j, Finset.mem_univ j, rfl⟩)
    fun j _ ↦ removeCoord_apply p f j

/-- Sum of coordinates after removing two distinct coordinates `p ≠ q`. -/
theorem sum_removeTwoCoords {n : ℕ} {p q : Fin (n + 2)} (hpq : p ≠ q)
    (f : Fin (n + 2) → ℝ) :
    ∑ j : Fin n, removeTwoCoords hpq f j = ∑ i ∈ (Finset.univ.erase p).erase q, f i := by
  let q' : Fin (n + 1) := (finSuccAboveEquiv p).symm ⟨q, hpq.symm⟩
  have hq' : p.succAbove q' = q :=
    congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨q, hpq.symm⟩)
  rw [show removeTwoCoords hpq f = removeCoord q' (removeCoord p f) from removeTwoCoords_def hpq f,
    sum_removeCoord]
  refine Finset.sum_bij (fun u _ ↦ p.succAbove u) ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hu
      (Fin.succAbove_right_injective (h.trans hq'.symm)),
      Finset.mem_erase.mpr ⟨Fin.succAbove_ne p u, Finset.mem_univ _⟩⟩
  · exact fun _ _ _ _ h ↦ Fin.succAbove_right_injective h
  · intro i hi
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
    exact ⟨u, Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hi (h ▸ hq'),
      Finset.mem_univ _⟩, rfl⟩
  · exact fun u _ ↦ removeCoord_apply p f u

/-- Lower bound on `elemSymm m r z` from a subset `T` of coordinates that are at least `1`. -/
theorem choose_le_elemSymm_of_subset {m r : ℕ} {z : Fin m → ℝ}
    (hz : ∀ u, 0 ≤ z u) {T : Finset (Fin m)} (hT : ∀ u ∈ T, 1 ≤ z u) :
    (T.card.choose r : ℝ) ≤ elemSymm m r z := by
  rw [elemSymm_def]
  have h1 : (T.card.choose r : ℝ) ≤ ∑ S ∈ T.powersetCard r, ∏ u ∈ S, z u := by
    have hconst : ∑ _S ∈ T.powersetCard r, (1 : ℝ) = (T.card.choose r : ℝ) := by
      simp [Finset.card_powersetCard]
    rw [← hconst]
    exact Finset.sum_le_sum fun S hS ↦
      Finset.one_le_prod₀ fun u hu ↦ hT u ((Finset.mem_powersetCard.mp hS).1 hu)
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.powersetCard_mono (Finset.subset_univ T))
    fun S _ _ ↦ Finset.prod_nonneg fun u _ ↦ hz u)

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, f i = ∑ j ∈ Finset.range N, f (j + 1) := by
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
    (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; omega)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1])

private lemma sum_choose_mul_numDerangements_succ_sub (N : ℕ) :
    ∑ j ∈ Finset.range N, N.choose j * numDerangements (N + 1 - j) = N * N.factorial := by
  have hN1 := Nat.sum_choose_mul_numDerangements_sub (N + 1)
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, numDerangements_zero, mul_one] at hN1
  have hsplit :
      ∑ j ∈ Finset.range (N + 1), (N + 1).choose j * numDerangements (N + 1 - j) =
        (∑ j ∈ Finset.range (N + 1), N.choose j * numDerangements (N + 1 - j)) +
          ∑ k ∈ Finset.range N, N.choose k * numDerangements (N - k) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := fun j ↦ N.choose j * _)]
    have h0 : (N + 1).choose 0 * numDerangements (N + 1 - 0) =
        N.choose 0 * numDerangements (N + 1 - 0) := by simp
    have hstep :
        ∑ k ∈ Finset.range N, (N + 1).choose (k + 1) * numDerangements (N + 1 - (k + 1)) =
          (∑ k ∈ Finset.range N, N.choose (k + 1) * numDerangements (N + 1 - (k + 1))) +
            ∑ k ∈ Finset.range N, N.choose k * numDerangements (N - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, show N + 1 - (k + 1) = N - k by omega, add_mul, add_comm]
    rw [h0, hstep]; ring
  have hA :
      ∑ j ∈ Finset.range (N + 1), N.choose j * numDerangements (N + 1 - j) =
        ∑ j ∈ Finset.range N, N.choose j * numDerangements (N + 1 - j) := by
    rw [Finset.sum_range_succ, Nat.choose_self, show N + 1 - N = 1 by omega,
      numDerangements_one, mul_zero, add_zero]
  have hB : (∑ k ∈ Finset.range N, N.choose k * numDerangements (N - k)) + 1 = N.factorial := by
    have hsum := Nat.sum_choose_mul_numDerangements_sub N
    rwa [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, numDerangements_zero, mul_one]
      at hsum
  rw [hsplit, hA, Nat.factorial_succ, Nat.succ_mul, add_assoc, hB] at hN1
  exact Nat.add_right_cancel hN1

private lemma sum_choose_mul_numDerangements_lt {N s : ℕ} (hN : 1 ≤ N) (hs : s ≤ N) :
    ∑ k ∈ Finset.range (N - 1), s.choose k * numDerangements (N - k) < N.factorial := by
  have hle :
      ∑ k ∈ Finset.range (N - 1), s.choose k * numDerangements (N - k) ≤
        ∑ k ∈ Finset.range (N - 1), N.choose k * numDerangements (N - k) :=
    Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ (Nat.choose_le_choose k hs)
  have hsum := Nat.sum_choose_mul_numDerangements_sub N
  rw [show N + 1 = (N - 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ] at hsum
  have hlast1 : N.choose (N - 1 + 1) * numDerangements (N - (N - 1 + 1)) = 1 := by
    rw [show N - 1 + 1 = N by omega, Nat.choose_self, Nat.sub_self, numDerangements_zero]
  have hlast0 : N.choose (N - 1) * numDerangements (N - (N - 1)) = 0 := by
    rw [show N - (N - 1) = 1 by omega, numDerangements_one, mul_zero]
  omega

/-! ### Differential operator $\mathcal{O}_k$ and factor $S_k$ -/

/-- The differential operator $\mathcal{O}_k f_n(\mathbf{x}) = x_k \partial_k f_n(\mathbf{x})
- x_{\mathrm{last}} \partial_{\mathrm{last}} f_n(\mathbf{x})$ for `k : Fin n`. -/
def diffOp (n : ℕ) (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  let last : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) k.isLt) zero_lt_one⟩
  x k * fderiv ℝ (diffFn n) x (Pi.single k 1) -
    x last * fderiv ℝ (diffFn n) x (Pi.single last 1)

/-- Definitional unfolding of `diffOp`. -/
theorem diffOp_def (n : ℕ) (k : Fin n) (x : Fin n → ℝ) :
    diffOp n k x =
      let last : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) k.isLt) zero_lt_one⟩
      x k * fderiv ℝ (diffFn n) x (Pi.single k 1) -
        x last * fderiv ℝ (diffFn n) x (Pi.single last 1) := rfl

/-- On `Fin (m + 2)`, `diffOp` uses the last index `Fin.last (m + 1)`. -/
theorem diffOp_eq_last {m : ℕ} (k : Fin (m + 2)) (x : Fin (m + 2) → ℝ) :
    diffOp (m + 2) k x =
      x k * fderiv ℝ (diffFn (m + 2)) x (Pi.single k 1) -
        x (Fin.last (m + 1)) * fderiv ℝ (diffFn (m + 2)) x (Pi.single (Fin.last (m + 1)) 1) := rfl

/-- At a critical point of `diffFn n`, `diffOp n k x` vanishes. -/
theorem diffOp_eq_zero_of_fderiv_eq_zero {n : ℕ} (k : Fin n) {x : Fin n → ℝ}
    (hcrit : fderiv ℝ (diffFn n) x = 0) :
    diffOp n k x = 0 := by
  rw [diffOp_def, hcrit]; simp

/-- The monotone flow factor $S_k(\mathbf{x})$ for $n = m + 2$ and `k ≠ Fin.last (m + 1)`. -/
def flowFactor {m : ℕ} (k : Fin (m + 2)) (hk : k ≠ Fin.last (m + 1))
    (x : Fin (m + 2) → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m,
      (numDerangements (m + 2 - i) : ℝ) * elemSymm m (i - 1) (removeTwoCoords hk x) -
    (m.factorial : ℝ) *
      ∑ i ∈ (Finset.univ.erase k).erase (Fin.last (m + 1)),
        Real.sqrt (x i) / (Real.sqrt (x k) + Real.sqrt (x (Fin.last (m + 1))))

/-- Definitional unfolding of `flowFactor`. -/
theorem flowFactor_def {m : ℕ} (k : Fin (m + 2)) (hk : k ≠ Fin.last (m + 1))
    (x : Fin (m + 2) → ℝ) :
    flowFactor k hk x =
      ∑ i ∈ Finset.Icc 1 m,
          (numDerangements (m + 2 - i) : ℝ) * elemSymm m (i - 1) (removeTwoCoords hk x) -
        (m.factorial : ℝ) *
          ∑ i ∈ (Finset.univ.erase k).erase (Fin.last (m + 1)),
            Real.sqrt (x i) / (Real.sqrt (x k) + Real.sqrt (x (Fin.last (m + 1)))) := rfl

private lemma sum_derangement_removeCoord_eq {m : ℕ} {p q : Fin (m + 2)} (hpq : p ≠ q)
    (x : Fin (m + 2) → ℝ) :
    ∑ i ∈ Finset.range (m + 2),
        (numDerangements (m + 1 - i) : ℝ) * elemSymm (m + 1) i (removeCoord p x) =
      (numDerangements (m + 1) : ℝ) +
        ∑ j ∈ Finset.range (m + 1), (numDerangements (m - j) : ℝ) *
          (elemSymm m (j + 1) (removeTwoCoords hpq x) +
            x q * elemSymm m j (removeTwoCoords hpq x)) := by
  let q' : Fin (m + 1) := (finSuccAboveEquiv p).symm ⟨q, hpq.symm⟩
  have hq' : p.succAbove q' = q :=
    congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨q, hpq.symm⟩)
  have hz : removeCoord q' (removeCoord p x) = removeTwoCoords hpq x :=
    (removeTwoCoords_def hpq x).symm
  rw [Finset.sum_range_succ', Nat.sub_zero, elemSymm_zero, mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show m + 1 - (j + 1) = m - j by omega,
    elemSymm_succ_eq_removeCoord q' j (removeCoord p x), hz, removeCoord_apply, hq']

/-- Factorization identity
$\mathcal{O}_k f_n(\mathbf{x}) = \frac{1}{n!} (x_k - x_{\mathrm{last}}) S_k(\mathbf{x})$
on the positive orthant for $n = m + 2$. -/
theorem diffOp_diffFn_eq {m : ℕ} (k : Fin (m + 2)) (hk : k ≠ Fin.last (m + 1))
    {x : Fin (m + 2) → ℝ} (hx : ∀ i, 0 < x i) :
    diffOp (m + 2) k x =
      (1 / ((m + 2).factorial : ℝ)) * (x k - x (Fin.last (m + 1))) * flowFactor k hk x := by
  let last : Fin (m + 2) := Fin.last (m + 1)
  rw [diffOp_eq_last, flowFactor_def,
    fderiv_diffFn_apply_stdBasis hx k,
    fderiv_diffFn_apply_stdBasis hx last]
  have hfac_m2 : ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) = ((m + 2).factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  have hfac_full :
      (((m + 2) * (m + 1) : ℕ) : ℝ) * (m.factorial : ℝ) = ((m + 2).factorial : ℝ) := by
    exact_mod_cast (show (m + 2) * (m + 1) * m.factorial = (m + 2).factorial by
      rw [mul_assoc, ← Nat.factorial_succ m, ← Nat.factorial_succ (m + 1)])
  let z : Fin m → ℝ := removeTwoCoords hk x
  have hL :
      x k * ((1 / ((m + 2 : ℕ) : ℝ)) * fixedPointExpectation (m + 1) (removeCoord k x)) -
          x last * ((1 / ((m + 2 : ℕ) : ℝ)) *
            fixedPointExpectation (m + 1) (removeCoord last x)) =
        (1 / ((m + 2).factorial : ℝ)) * (x k - x last) *
          ∑ i ∈ Finset.Icc 1 m,
            (numDerangements (m + 2 - i) : ℝ) * elemSymm m (i - 1) z := by
    rw [fixedPointExpectation_eq_sum_derangement_elemSymm,
      fixedPointExpectation_eq_sum_derangement_elemSymm]
    have hsum_k := sum_derangement_removeCoord_eq hk x
    have hsum_l := sum_derangement_removeCoord_eq hk.symm x
    rw [removeTwoCoords_comm hk x] at hsum_l
    have hid_sum :
        (numDerangements (m + 1) : ℝ) +
            ∑ j ∈ Finset.range m, (numDerangements (m - j) : ℝ) * elemSymm m (j + 1) z =
          ∑ i ∈ Finset.Icc 1 m, (numDerangements (m + 2 - i) : ℝ) * elemSymm m (i - 1) z := by
      rw [sum_Icc_one_eq_sum_range]
      rcases m with _ | m'
      · simp [numDerangements_one]
      · simp only [Nat.add_sub_cancel]
        have hd1 : (numDerangements 1 : ℝ) = 0 := by simp [numDerangements_one]
        rw [Finset.sum_range_succ (n := m'), Finset.sum_range_succ' (n := m'),
          show m' + 1 - m' = 1 by omega, hd1, zero_mul, add_zero,
          show m' + 1 + 2 - (0 + 1) = m' + 2 by omega, elemSymm_zero, mul_one]
        have hcongr :
            ∑ j ∈ Finset.range m',
                (numDerangements (m' + 1 - j) : ℝ) * elemSymm (m' + 1) (j + 1) z =
              ∑ j ∈ Finset.range m',
                (numDerangements (m' + 1 + 2 - (j + 1 + 1)) : ℝ) *
                  elemSymm (m' + 1) (j + 1) z := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show m' + 1 + 2 - (j + 1 + 1) = m' + 1 - j by omega]
        rw [hcongr, show m' + 1 + 1 = m' + 2 by omega]
        ring
    have hsub_sum :
        (∑ j ∈ Finset.range (m + 1), x k * ((numDerangements (m - j) : ℝ) *
            (elemSymm m (j + 1) z + x last * elemSymm m j z))) -
          (∑ j ∈ Finset.range (m + 1), x last * ((numDerangements (m - j) : ℝ) *
            (elemSymm m (j + 1) z + x k * elemSymm m j z))) =
          (x k - x last) *
            ∑ j ∈ Finset.range m, (numDerangements (m - j) : ℝ) * elemSymm m (j + 1) z := by
      rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, Nat.sub_self,
        elemSymm_eq_zero_of_lt (Nat.lt_succ_self m), zero_add,
        show x k * ((numDerangements 0 : ℝ) * (x last * elemSymm m m z)) -
          x last * ((numDerangements 0 : ℝ) * (0 + x k * elemSymm m m z)) = 0 by ring,
        add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hdiff_sum :
        x k * ∑ i ∈ Finset.range (m + 2),
            (numDerangements (m + 1 - i) : ℝ) * elemSymm (m + 1) i (removeCoord k x) -
          x last * ∑ i ∈ Finset.range (m + 2),
            (numDerangements (m + 1 - i) : ℝ) * elemSymm (m + 1) i (removeCoord last x) =
        (x k - x last) *
          ∑ i ∈ Finset.Icc 1 m, (numDerangements (m + 2 - i) : ℝ) * elemSymm m (i - 1) z := by
      rw [hsum_k, hsum_l, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      calc
        x k * (numDerangements (m + 1) : ℝ) +
              (∑ j ∈ Finset.range (m + 1), x k * ((numDerangements (m - j) : ℝ) *
                (elemSymm m (j + 1) z + x last * elemSymm m j z))) -
            (x last * (numDerangements (m + 1) : ℝ) +
              ∑ j ∈ Finset.range (m + 1), x last * ((numDerangements (m - j) : ℝ) *
                (elemSymm m (j + 1) z + x k * elemSymm m j z)))
            = (x k - x last) * (numDerangements (m + 1) : ℝ) +
                ((x k - x last) * ∑ j ∈ Finset.range m,
                  (numDerangements (m - j) : ℝ) * elemSymm m (j + 1) z) := by
              rw [← hsub_sum]; ring
        _ = (x k - x last) * ((numDerangements (m + 1) : ℝ) +
              ∑ j ∈ Finset.range m, (numDerangements (m - j) : ℝ) * elemSymm m (j + 1) z) := by
            ring
        _ = (x k - x last) *
              ∑ i ∈ Finset.Icc 1 m, (numDerangements (m + 2 - i) : ℝ) * elemSymm m (i - 1) z := by
            rw [hid_sum]
    have hfac1 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    calc
      x k * ((1 / ((m + 2 : ℕ) : ℝ)) * ((∑ i ∈ Finset.range (m + 2),
            (numDerangements (m + 1 - i) : ℝ) * elemSymm (m + 1) i (removeCoord k x)) /
            ((m + 1).factorial : ℝ))) -
          x last * ((1 / ((m + 2 : ℕ) : ℝ)) * ((∑ i ∈ Finset.range (m + 2),
            (numDerangements (m + 1 - i) : ℝ) * elemSymm (m + 1) i (removeCoord last x)) /
            ((m + 1).factorial : ℝ)))
          = (1 / (((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ))) *
              (x k * ∑ i ∈ Finset.range (m + 2),
                  (numDerangements (m + 1 - i) : ℝ) * elemSymm (m + 1) i (removeCoord k x) -
                x last * ∑ i ∈ Finset.range (m + 2),
                  (numDerangements (m + 1 - i) : ℝ) *
                    elemSymm (m + 1) i (removeCoord last x)) := by ring
      _ = (1 / ((m + 2).factorial : ℝ)) * (x k - x last) *
            ∑ i ∈ Finset.Icc 1 m, (numDerangements (m + 2 - i) : ℝ) * elemSymm m (i - 1) z := by
          rw [hfac_m2, hdiff_sum]; ring
  have hR :
      x k * ((1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.erase k, Real.sqrt (x j / x k)) -
          x last * ((1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.erase last, Real.sqrt (x j / x last)) =
        (1 / ((m + 2).factorial : ℝ)) * (x k - x last) *
          ((m.factorial : ℝ) * ∑ i ∈ (Finset.univ.erase k).erase last,
            Real.sqrt (x i) / (Real.sqrt (x k) + Real.sqrt (x last))) := by
    have hmul_sqrt : ∀ p j : Fin (m + 2),
        x p * Real.sqrt (x j / x p) = Real.sqrt (x p) * Real.sqrt (x j) := fun p j ↦ by
      rw [Real.sqrt_div (hx j).le]
      have hsp : Real.sqrt (x p) ≠ 0 := (Real.sqrt_pos.mpr (hx p)).ne'
      have hsq : Real.sqrt (x p) ^ 2 = x p := Real.sq_sqrt (hx p).le
      field_simp; rw [hsq]; ring
    have hsplit_k :
        ∑ j ∈ Finset.univ.erase k, x k * Real.sqrt (x j / x k) =
          Real.sqrt (x k) * Real.sqrt (x last) +
            ∑ j ∈ (Finset.univ.erase k).erase last, Real.sqrt (x k) * Real.sqrt (x j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩), hmul_sqrt]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ hmul_sqrt k j)
    have hsplit_l :
        ∑ j ∈ Finset.univ.erase last, x last * Real.sqrt (x j / x last) =
          Real.sqrt (x last) * Real.sqrt (x k) +
            ∑ j ∈ (Finset.univ.erase k).erase last, Real.sqrt (x last) * Real.sqrt (x j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩),
        Finset.erase_right_comm, hmul_sqrt]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ hmul_sqrt last j)
    have hdiff_sqrt :
        (x k - x last) / (Real.sqrt (x k) + Real.sqrt (x last)) =
          Real.sqrt (x k) - Real.sqrt (x last) := by
      have hden : Real.sqrt (x k) + Real.sqrt (x last) ≠ 0 :=
        (add_pos (Real.sqrt_pos.mpr (hx k)) (Real.sqrt_pos.mpr (hx last))).ne'
      have hsqk : Real.sqrt (x k) ^ 2 = x k := Real.sq_sqrt (hx k).le
      have hsql : Real.sqrt (x last) ^ 2 = x last := Real.sq_sqrt (hx last).le
      rw [div_eq_iff hden]; nlinarith
    have hR_sum :
        (∑ j ∈ (Finset.univ.erase k).erase last, Real.sqrt (x k) * Real.sqrt (x j)) -
            (∑ j ∈ (Finset.univ.erase k).erase last, Real.sqrt (x last) * Real.sqrt (x j)) =
          (x k - x last) * ∑ i ∈ (Finset.univ.erase k).erase last,
            Real.sqrt (x i) / (Real.sqrt (x k) + Real.sqrt (x last)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (x k - x last) * (Real.sqrt (x j) / (Real.sqrt (x k) + Real.sqrt (x last))) =
        ((x k - x last) / (Real.sqrt (x k) + Real.sqrt (x last))) * Real.sqrt (x j) by ring,
        hdiff_sqrt]
      ring
    have hcoeff :
        (1 / ((m + 2).factorial : ℝ)) * (m.factorial : ℝ) =
          (1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) := by
      have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hden_ne : (((m + 2) * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [← hfac_full]; field_simp
    have hk_pull :
        x k * ((1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.erase k, Real.sqrt (x j / x k)) =
          (1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.erase k, x k * Real.sqrt (x j / x k) := by
      rw [← mul_assoc, mul_comm (x k), mul_assoc, Finset.mul_sum]
    have hl_pull :
        x last * ((1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.erase last, Real.sqrt (x j / x last)) =
          (1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.erase last, x last * Real.sqrt (x j / x last) := by
      rw [← mul_assoc, mul_comm (x last), mul_assoc, Finset.mul_sum]
    rw [hk_pull, hl_pull, ← mul_sub, hsplit_k, hsplit_l, add_sub_add_comm,
      mul_comm (Real.sqrt (x last)) (Real.sqrt (x k)), sub_self, zero_add, hR_sum, ← hcoeff]
    ring
  linarith [hL, hR]

/-! ### Flow terms $F_k$ and the $k = n - 2$ case -/

/-- The individual term $F_k(z)$ used to lower-bound the flow factor $S_k(\mathbf{x})$. -/
def flowTerm {m : ℕ} (k : Fin (m + 2)) (x : Fin (m + 2) → ℝ) (z : ℝ) : ℝ :=
  (numDerangements (m + 1) : ℝ) / (m : ℝ) + (numDerangements m : ℝ) * z -
    (m.factorial : ℝ) * (Real.sqrt z / (Real.sqrt (x k) + Real.sqrt (x (Fin.last (m + 1)))))

/-- Definitional unfolding of `flowTerm`. -/
theorem flowTerm_def {m : ℕ} (k : Fin (m + 2)) (x : Fin (m + 2) → ℝ) (z : ℝ) :
    flowTerm k x z =
      (numDerangements (m + 1) : ℝ) / (m : ℝ) + (numDerangements m : ℝ) * z -
        (m.factorial : ℝ) *
          (Real.sqrt z / (Real.sqrt (x k) + Real.sqrt (x (Fin.last (m + 1))))) := rfl

private lemma derang_succ_div_ge {m : ℕ} (hm : 2 ≤ m) :
    (m.factorial : ℝ) / 3 ≤ (numDerangements (m + 1) : ℝ) / (m : ℝ) := by
  have hcm1 : ((m + 1).factorial : ℝ) / 3 ≤ (numDerangements (m + 1) : ℝ) :=
    factorial_div_three_le_numDerangements (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfac1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have h1 : (m.factorial : ℝ) / 3 ≤ ((m + 1).factorial : ℝ) / (3 * (m : ℝ)) := by
    rw [hfac1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (m : ℝ) * (m.factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      gcongr; norm_num
    linarith
  have h2 : ((m + 1).factorial : ℝ) / (3 * (m : ℝ)) ≤ (numDerangements (m + 1) : ℝ) / (m : ℝ) := by
    rw [show ((m + 1).factorial : ℝ) / (3 * (m : ℝ)) = ((m + 1).factorial : ℝ) / 3 / (m : ℝ) by
      ring]
    exact div_le_div_of_nonneg_right hcm1 hm_pos.le
  exact h1.trans h2

/-- For $n = m + 2 \ge 4$ and nonnegative coordinates, $\sum_{i \ne k, \mathrm{last}} F_k(x_i)
\le S_k(\mathbf{x})$. -/
theorem flowFactor_ge_sum_flowTerm {m : ℕ} (hm : 2 ≤ m) {k : Fin (m + 2)}
    (hk : k ≠ Fin.last (m + 1)) {x : Fin (m + 2) → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i ∈ (Finset.univ.erase k).erase (Fin.last (m + 1)), flowTerm k x (x i) ≤
      flowFactor k hk x := by
  let S : Finset (Fin (m + 2)) := (Finset.univ.erase k).erase (Fin.last (m + 1))
  have hS_card : S.card = m := by
    have hmem : Fin.last (m + 1) ∈ Finset.univ.erase k :=
      Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩
    dsimp only [S]
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hsum_F :
      ∑ i ∈ S, flowTerm k x (x i) =
        (numDerangements (m + 1) : ℝ) +
          (numDerangements m : ℝ) * elemSymm m 1 (removeTwoCoords hk x) -
          (m.factorial : ℝ) * ∑ i ∈ S,
            Real.sqrt (x i) / (Real.sqrt (x k) + Real.sqrt (x (Fin.last (m + 1)))) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp_rw [flowTerm_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      hS_card, nsmul_eq_mul, ← Finset.mul_sum, elemSymm_one, sum_removeTwoCoords hk x]
    rw [mul_div_cancel₀ _ hm0]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 m := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Icc]; omega
  have hIcc_ge :
      (numDerangements (m + 1) : ℝ) +
          (numDerangements m : ℝ) * elemSymm m 1 (removeTwoCoords hk x) ≤
        ∑ i ∈ Finset.Icc 1 m,
          (numDerangements (m + 2 - i) : ℝ) * elemSymm m (i - 1) (removeTwoCoords hk x) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i ↦ (numDerangements (m + 2 - i) : ℝ) *
        elemSymm m (i - 1) (removeTwoCoords hk x))
      fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (elemSymm_nonneg (removeTwoCoords_nonneg hk hx))
    rw [Finset.sum_insert (by decide), Finset.sum_singleton] at hle
    simpa [elemSymm_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] using hle
  rw [hsum_F, flowFactor_def]
  linarith

/-- For $n = m + 2 \ge 4$, if $0 < z \le x_k$ and $1 \le x_{\mathrm{last}}$, then $F_k(z) > 0$. -/
theorem flowTerm_pos_of_le {m : ℕ} (hm : 2 ≤ m) (k : Fin (m + 2))
    {x : Fin (m + 2) → ℝ} (hlast : 1 ≤ x (Fin.last (m + 1))) {z : ℝ} (hz : 0 < z)
    (hzk : z ≤ x k) :
    0 < flowTerm k x z := by
  rw [flowTerm_def]
  have hcm : (m.factorial : ℝ) / 3 ≤ (numDerangements m : ℝ) :=
    factorial_div_three_le_numDerangements hm
  have hc1_ge := derang_succ_div_ge hm
  have hlast_pos : 0 < x (Fin.last (m + 1)) := lt_of_lt_of_le zero_lt_one hlast
  have hden_pos : 0 < Real.sqrt z + Real.sqrt (x (Fin.last (m + 1))) :=
    add_pos (Real.sqrt_pos.mpr hz) (Real.sqrt_pos.mpr hlast_pos)
  have hratio_le :
      Real.sqrt z / (Real.sqrt (x k) + Real.sqrt (x (Fin.last (m + 1)))) ≤
        Real.sqrt z / (Real.sqrt z + Real.sqrt (x (Fin.last (m + 1)))) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg z) hden_pos (by linarith [Real.sqrt_le_sqrt hzk])
  let y : ℝ := Real.sqrt z / Real.sqrt (x (Fin.last (m + 1)))
  have hy_nonneg : 0 ≤ y := div_nonneg (Real.sqrt_nonneg z) (Real.sqrt_nonneg _)
  have hy_div :
      Real.sqrt z / (Real.sqrt z + Real.sqrt (x (Fin.last (m + 1)))) = y / (y + 1) := by
    have hsl : Real.sqrt (x (Fin.last (m + 1))) ≠ 0 := (Real.sqrt_pos.mpr hlast_pos).ne'
    dsimp only [y]; field_simp
  have hy_sq : y ^ 2 ≤ z := by
    have hsqz : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz.le
    have hsql : Real.sqrt (x (Fin.last (m + 1))) ^ 2 = x (Fin.last (m + 1)) :=
      Real.sq_sqrt hlast_pos.le
    rw [show y ^ 2 = z / x (Fin.last (m + 1)) by dsimp only [y]; rw [div_pow, hsqz, hsql]]
    exact div_le_self hz.le hlast
  have hpoly : 0 < 1 / 3 + y ^ 2 / 3 - y / (y + 1) := by
    have hnum : 0 < y * (y - 1) ^ 2 + 3 * (y - 1 / 2) ^ 2 + 1 / 4 := by positivity
    have hid :
        1 / 3 + y ^ 2 / 3 - y / (y + 1) =
          (y * (y - 1) ^ 2 + 3 * (y - 1 / 2) ^ 2 + 1 / 4) / (3 * (y + 1)) := by
      have hy1 : y + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [hid]
    exact div_pos hnum (by linarith)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hterm2 : (m.factorial : ℝ) / 3 * y ^ 2 ≤ (numDerangements m : ℝ) * z :=
    mul_le_mul hcm hy_sq (sq_nonneg y) (by positivity)
  have hterm3 :
      (m.factorial : ℝ) * (Real.sqrt z / (Real.sqrt (x k) + Real.sqrt (x (Fin.last (m + 1))))) ≤
        (m.factorial : ℝ) * (y / (y + 1)) := by
    rw [← hy_div]
    exact mul_le_mul_of_nonneg_left hratio_le hfac_pos.le
  nlinarith [mul_pos hfac_pos hpoly]

/-- For $n = m + 2 \ge 4$ with $0 < x_0 \le \dots \le x_{\mathrm{last}}$ and
$1 \le x_{\mathrm{last}}$, we have $S_{n-1}(\mathbf{x}) > 0$. -/
theorem flowFactor_last_pos {m : ℕ} (hm : 2 ≤ m) {x : Fin (m + 2) → ℝ}
    (hx : ∀ i, 0 < x i) (hmono : Monotone x) (hlast : 1 ≤ x (Fin.last (m + 1))) :
    0 < flowFactor ⟨m, by omega⟩ (by simp [Fin.ext_iff]) x := by
  let k : Fin (m + 2) := ⟨m, by omega⟩
  have hk : k ≠ Fin.last (m + 1) := by simp [k, Fin.ext_iff]
  have hge := flowFactor_ge_sum_flowTerm hm hk (fun i ↦ (hx i).le)
  let S : Finset (Fin (m + 2)) := (Finset.univ.erase k).erase (Fin.last (m + 1))
  have hne : S.Nonempty := ⟨0, Finset.mem_erase.mpr
    ⟨by simp [Fin.ext_iff], Finset.mem_erase.mpr
      ⟨by simp [k, Fin.ext_iff]; omega, Finset.mem_univ _⟩⟩⟩
  have hsum_pos : 0 < ∑ i ∈ S, flowTerm k x (x i) := by
    refine Finset.sum_pos (fun i hi ↦ ?_) hne
    have hi_ne_last : i ≠ Fin.last (m + 1) := Finset.ne_of_mem_erase hi
    have hi_ne_k : i ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    have hik : i ≤ k := by
      have hi1 : i.val < m + 1 :=
        lt_of_le_of_ne (by omega) (by simpa [Fin.ext_iff] using hi_ne_last)
      have hi2 : i.val ≠ m := by simpa [k, Fin.ext_iff] using hi_ne_k
      exact Nat.le_of_lt_succ (by omega)
    exact flowTerm_pos_of_le hm k hlast (hx i) (hmono hik)
  exact lt_of_lt_of_le hsum_pos hge

/-! ### Pairing lemma and odd-$n$ middle-index counterexample -/

/-- Pairing positivity: when $0 < x_i \le x_k$, $1 \le x_{\mathrm{last}}$, and
$x_j = x_{\mathrm{last}}$, we have $F_k(x_i) + F_k(x_j) > 0$. -/
theorem flowTerm_pair_pos {m : ℕ} (hm : 2 ≤ m) (k : Fin (m + 2))
    {x : Fin (m + 2) → ℝ} {i j : Fin (m + 2)} (hi : 0 < x i) (hik : x i ≤ x k)
    (hlast : 1 ≤ x (Fin.last (m + 1))) (hj : x j = x (Fin.last (m + 1))) :
    0 < flowTerm k x (x i) + flowTerm k x (x j) := by
  rw [flowTerm_def, flowTerm_def]
  have hcm : (m.factorial : ℝ) / 3 ≤ (numDerangements m : ℝ) :=
    factorial_div_three_le_numDerangements hm
  have hc1_ge := derang_succ_div_ge hm
  have hlast_pos : 0 < x (Fin.last (m + 1)) := lt_of_lt_of_le zero_lt_one hlast
  have hsl_pos : 0 < Real.sqrt (x (Fin.last (m + 1))) := Real.sqrt_pos.mpr hlast_pos
  let y : ℝ := Real.sqrt (x i) / Real.sqrt (x (Fin.last (m + 1)))
  let z : ℝ := Real.sqrt (x k) / Real.sqrt (x (Fin.last (m + 1)))
  have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr hi) hsl_pos
  have hyz : y ≤ z := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hik) hsl_pos.le
  have hy_sq : y ^ 2 ≤ x i := by
    have hsqi : Real.sqrt (x i) ^ 2 = x i := Real.sq_sqrt hi.le
    have hsql : Real.sqrt (x (Fin.last (m + 1))) ^ 2 = x (Fin.last (m + 1)) :=
      Real.sq_sqrt hlast_pos.le
    dsimp only [y]; rw [div_pow, hsqi, hsql]
    exact div_le_self hi.le hlast
  have hdiv_i :
      Real.sqrt (x i) / (Real.sqrt (x k) + Real.sqrt (x (Fin.last (m + 1)))) = y / (z + 1) := by
    have hsl : Real.sqrt (x (Fin.last (m + 1))) ≠ 0 := hsl_pos.ne'
    dsimp only [y, z]; field_simp
  have hdiv_j :
      Real.sqrt (x j) / (Real.sqrt (x k) + Real.sqrt (x (Fin.last (m + 1)))) = 1 / (z + 1) := by
    have hsl : Real.sqrt (x (Fin.last (m + 1))) ≠ 0 := hsl_pos.ne'
    dsimp only [z]; rw [hj]; field_simp
  have hratio_le : (y + 1) / (z + 1) ≤ 1 := by
    rw [div_le_one (by linarith [div_nonneg (Real.sqrt_nonneg (x k)) hsl_pos.le])]
    linarith
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hxi_term : (m.factorial : ℝ) / 3 * y ^ 2 ≤ (numDerangements m : ℝ) * x i :=
    mul_le_mul hcm hy_sq (sq_nonneg y) (by positivity)
  have hxj_term : (m.factorial : ℝ) / 3 ≤ (numDerangements m : ℝ) * x j := by
    have hxj1 : 1 ≤ x j := hj.symm ▸ hlast
    nlinarith [hcm]
  have hsub_le : (m.factorial : ℝ) * ((y + 1) / (z + 1)) ≤ (m.factorial : ℝ) :=
    mul_le_of_le_one_right hfac_pos.le hratio_le
  have hsub_eq :
      (m.factorial : ℝ) * (y / (z + 1)) + (m.factorial : ℝ) * (1 / (z + 1)) =
        (m.factorial : ℝ) * ((y + 1) / (z + 1)) := by ring
  rw [hdiv_i, hdiv_j]
  linarith [mul_pos hfac_pos (show 0 < y ^ 2 / 3 by positivity)]

private lemma erase_split_lt_gt {m : ℕ} (k : Fin (m + 2)) :
    let S : Finset (Fin (m + 2)) := (Finset.univ.erase k).erase (Fin.last (m + 1))
    S = S.filter (fun j ↦ k < j) ∪ S.filter (fun i ↦ i < k) ∧
      Disjoint (S.filter (fun j ↦ k < j)) (S.filter (fun i ↦ i < k)) := by
  intro S
  refine ⟨?_, Finset.disjoint_left.mpr fun i h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2⟩
  ext i
  simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨hi_last, hi_k⟩
    rcases lt_or_gt_of_ne hi_k with hlt | hgt
    · right; exact ⟨⟨hi_last, hi_k⟩, hlt⟩
    · left; exact ⟨⟨hi_last, hi_k⟩, hgt⟩
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi

private lemma card_filter_gt_erase {m : ℕ} {k : Fin (m + 2)} (hk : k ≠ Fin.last (m + 1)) :
    (((Finset.univ.erase k).erase (Fin.last (m + 1))).filter (fun j ↦ k < j)).card =
      m - k.val := by
  let S_gt := ((Finset.univ.erase k).erase (Fin.last (m + 1))).filter (fun j ↦ k < j)
  have hk_le : k.val ≤ m := by
    have : k.val ≠ m + 1 := by simpa [Fin.ext_iff] using hk
    omega
  have heq : S_gt = (Finset.Icc (k.val + 1) m).attach.image
      (fun a ↦ ⟨a.1, by have := (Finset.mem_Icc.mp a.2).2; omega⟩) := by
    ext j
    simp only [S_gt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj_last, _⟩, hkj⟩
      have h1 : j.val ≠ m + 1 := by simpa [Fin.ext_iff] using hj_last
      have h2 : k.val < j.val := hkj
      exact ⟨j.val, ⟨by omega, by omega⟩, Fin.ext rfl⟩
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      exact ⟨⟨by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩,
        by simp [Fin.lt_def]; omega⟩
  change S_gt.card = m - k.val
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Nat.card_Icc]
  omega

private lemma card_filter_lt_erase {m : ℕ} {k : Fin (m + 2)} (hk : k ≠ Fin.last (m + 1)) :
    (((Finset.univ.erase k).erase (Fin.last (m + 1))).filter (fun i ↦ i < k)).card =
      k.val := by
  let S_lt := ((Finset.univ.erase k).erase (Fin.last (m + 1))).filter (fun i ↦ i < k)
  have hk_le : k.val ≤ m := by
    have : k.val ≠ m + 1 := by simpa [Fin.ext_iff] using hk
    omega
  have heq : S_lt = (Finset.range k.val).attach.image
      (fun a ↦ ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) := by
    ext i
    simp only [S_lt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    constructor
    · rintro ⟨_, hik⟩; exact ⟨i.val, hik, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩,
        by simp [Fin.lt_def]; omega⟩
  change S_lt.card = k.val
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

/-- Pairing lower bound for $\lceil n/2 \rceil \le k_1 \le n - 2$ (0-indexed: `(m + 3) / 2 ≤
k.val + 1` and `k.val < m`): if $0 < x_0 \le \dots \le x_{\mathrm{last}}$ and
$x_{k+1} = \dots = x_{\mathrm{last}} \ge 1$, then $S_k(\mathbf{x}) > 0$. -/
theorem flowFactor_pos_of_pairing {m : ℕ} (hm : 2 ≤ m) {k : Fin (m + 2)}
    (hk_lt_m : k.val < m) (hk_half : (m + 3) / 2 ≤ k.val + 1)
    {x : Fin (m + 2) → ℝ} (hx : ∀ i, 0 < x i) (hmono : Monotone x)
    (hlast : 1 ≤ x (Fin.last (m + 1)))
    (hconst : ∀ j : Fin (m + 2), k < j → x j = x (Fin.last (m + 1))) :
    0 < flowFactor k (by simp [Fin.ext_iff]; omega) x := by
  have hk : k ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]; omega
  have hge := flowFactor_ge_sum_flowTerm hm hk (fun i ↦ (hx i).le)
  let S : Finset (Fin (m + 2)) := (Finset.univ.erase k).erase (Fin.last (m + 1))
  let S_gt : Finset (Fin (m + 2)) := S.filter (fun j ↦ k < j)
  let S_lt : Finset (Fin (m + 2)) := S.filter (fun i ↦ i < k)
  obtain ⟨hS_split, hS_disj⟩ := erase_split_lt_gt k
  have hm_le_2k : m ≤ 2 * k.val := by omega
  let mate : Fin (m + 2) → Fin (m + 2) := fun j ↦ ⟨m - j.val, by omega⟩
  have hmate_mem : ∀ j ∈ S_gt, mate j ∈ S_lt := fun j hj ↦ by
    rw [Finset.mem_filter] at hj
    have hj_last : j ≠ Fin.last (m + 1) := Finset.ne_of_mem_erase hj.1
    have hj_le_m : j.val ≤ m := by
      have : j.val ≠ m + 1 := by simpa [Fin.ext_iff] using hj_last
      omega
    have hk_lt_j : k.val < j.val := hj.2
    have hm_lt : m - j.val < k.val := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨by simp [Fin.ext_iff, mate]; omega, Finset.mem_erase.mpr
        ⟨by simp [Fin.ext_iff, mate]; omega, Finset.mem_univ _⟩⟩,
      by simp [Fin.lt_def, mate]; omega⟩
  let S_pair : Finset (Fin (m + 2)) := S_gt.image mate
  have hSpair_sub : S_pair ⊆ S_lt := Finset.image_subset_iff.mpr hmate_mem
  have hmate_inj : ∀ a ∈ S_gt, ∀ b ∈ S_gt, mate a = mate b → a = b := by
    intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    have ha_le : a.val ≤ m := by
      have : a ≠ Fin.last (m + 1) := Finset.ne_of_mem_erase ha.1
      have : a.val ≠ m + 1 := by simpa [Fin.ext_iff] using this
      omega
    have hb_le : b.val ≤ m := by
      have : b ≠ Fin.last (m + 1) := Finset.ne_of_mem_erase hb.1
      have : b.val ≠ m + 1 := by simpa [Fin.ext_iff] using this
      omega
    exact Fin.ext (by have := congrArg Fin.val hab; dsimp only [mate] at this; omega)
  have hS_lt_split : ∑ i ∈ S_lt, flowTerm k x (x i) =
      (∑ i ∈ S_pair, flowTerm k x (x i)) + ∑ i ∈ S_lt \ S_pair, flowTerm k x (x i) :=
    (Finset.sum_sdiff hSpair_sub).symm.trans (add_comm _ _)
  have hS_pair_eq : ∑ i ∈ S_pair, flowTerm k x (x i) =
      ∑ j ∈ S_gt, flowTerm k x (x (mate j)) := Finset.sum_image hmate_inj
  have hsum_eq :
      ∑ i ∈ S, flowTerm k x (x i) =
        (∑ j ∈ S_gt, (flowTerm k x (x j) + flowTerm k x (x (mate j)))) +
          ∑ i ∈ S_lt \ S_pair, flowTerm k x (x i) := by
    change ∑ i ∈ (Finset.univ.erase k).erase (Fin.last (m + 1)), flowTerm k x (x i) = _
    rw [hS_split]
    dsimp only [S_gt, S_lt, S] at hS_disj hS_lt_split hS_pair_eq ⊢
    rw [Finset.sum_union hS_disj, hS_lt_split, hS_pair_eq, ← add_assoc,
      ← Finset.sum_add_distrib]
  have hgt_ne : S_gt.Nonempty := by
    refine ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨by simp [Fin.ext_iff], Finset.mem_erase.mpr
        ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩⟩,
      by simp [Fin.lt_def, hk_lt_m]⟩⟩
  have hpair_pos :
      0 < ∑ j ∈ S_gt, (flowTerm k x (x j) + flowTerm k x (x (mate j))) := by
    refine Finset.sum_pos (fun j hj ↦ ?_) hgt_ne
    have hmk : mate j < k := (Finset.mem_filter.mp (hmate_mem j hj)).2
    have hjk : k < j := (Finset.mem_filter.mp hj).2
    rw [add_comm]
    exact flowTerm_pair_pos hm k (hx (mate j)) (hmono hmk.le) hlast (hconst j hjk)
  have hunpaired_nonneg : 0 ≤ ∑ i ∈ S_lt \ S_pair, flowTerm k x (x i) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hik : i < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    exact (flowTerm_pos_of_le hm k hlast (hx i) (hmono hik.le)).le
  linarith

/-- Explicit counterexample at $n = 5$, $k = 2 = \lfloor 5/2 \rfloor$ (0-indexed `k = 1`) showing
that the naive middle-index pairing inequality fails at the odd middle index: $\mathbf{x} =
(1/4, 1/4, 1, 1, 1)$ lies in `interior (compactDomain 5)` and satisfies every hypothesis, yet the
paired sum $\sum_{j=k+1}^{n-1} (F_k(x_j) + F_k(x_{n-j}))$ strictly exceeds
$\sum_{i \ne k, n} F_k(x_i)$ (indeed $j = 2$ pairs with $3 - 2 = 1 = k$). -/
theorem counterexample_pairing_odd_half :
    let k : Fin 5 := 1
    let x : Fin 5 → ℝ := fun i ↦ if i.val ≤ 1 then 1 / 4 else 1
    (∀ i, 0 < x i) ∧ Monotone x ∧ x ∈ interior (compactDomain 5) ∧
      x k < x 2 ∧ (∀ j : Fin 5, k < j → x j = x (Fin.last 4)) ∧
      1 ≤ x (Fin.last 4) ∧
      (∑ i ∈ (Finset.univ.erase k).erase (Fin.last 4), flowTerm k x (x i)) <
        ∑ j ∈ Finset.Icc 2 3,
          (flowTerm k x (x (Fin.ofNat 5 j)) +
            flowTerm k x (x (Fin.ofNat 5 (3 - j)))) := by
  intro k x
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by dsimp only [x]; split_ifs <;> norm_num
  have hmono : Monotone x := fun i j hij ↦ by
    have hij' : i.val ≤ j.val := hij
    dsimp only [x]
    split_ifs <;> first | exact le_rfl | norm_num; done | omega
  have hsum_lt : ∑ i : Fin 5, x i < 6 * (5 : ℝ) := by rw [Fin.sum_univ_five]; norm_num [x]
  have hint : x ∈ interior (compactDomain 5) :=
    (interior_compactDomain (by decide) x).mpr ⟨hx_pos, hsum_lt⟩
  have hxk : x k < x 2 := by norm_num [k, x]
  have hconst : ∀ j : Fin 5, k < j → x j = x (Fin.last 4) := fun j hj ↦ by
    have hjv : 1 < j.val := hj
    have h4 : (Fin.last 4).val = 4 := rfl
    dsimp only [x]; split_ifs <;> first | (exfalso; omega) | rfl
  have hlast : 1 ≤ x (Fin.last 4) := by norm_num [x]
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hf_quarter : flowTerm (m := 3) k x (1 / 4) = 3 / 2 := by
    rw [flowTerm_def]
    have hd4 : numDerangements 4 = 9 := rfl
    have hd3 : numDerangements 3 = 2 := rfl
    have hf3 : (3 : ℕ).factorial = 6 := rfl
    have hxk_eq : x k = 1 / 4 := by norm_num [k, x]
    have hxl_eq : x (Fin.last 4) = 1 := by norm_num [x]
    rw [hd4, hd3, hf3, hxk_eq, hxl_eq, hsq, Real.sqrt_one]; norm_num
  have hf_one : flowTerm (m := 3) k x 1 = 1 := by
    rw [flowTerm_def]
    have hd4 : numDerangements 4 = 9 := rfl
    have hd3 : numDerangements 3 = 2 := rfl
    have hf3 : (3 : ℕ).factorial = 6 := rfl
    have hxk_eq : x k = 1 / 4 := by norm_num [k, x]
    have hxl_eq : x (Fin.last 4) = 1 := by norm_num [x]
    rw [hd4, hd3, hf3, hxk_eq, hxl_eq, hsq, Real.sqrt_one]; norm_num
  have hx0 : x 0 = 1 / 4 := by norm_num [x]
  have hx1 : x 1 = 1 / 4 := by norm_num [x]
  have hx2 : x 2 = 1 := by norm_num [x]
  have hx3 : x 3 = 1 := by norm_num [x]
  have hlhs :
      ∑ i ∈ (Finset.univ.erase k).erase (Fin.last 4), flowTerm k x (x i) = 7 / 2 := by
    have hset : (Finset.univ.erase k).erase (Fin.last 4) = ({0, 2, 3} : Finset (Fin 5)) := by
      decide
    rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hx0, hx2, hx3, hf_quarter, hf_one]
    norm_num
  have hrhs :
      ∑ j ∈ Finset.Icc 2 3,
          (flowTerm k x (x (Fin.ofNat 5 j)) +
            flowTerm k x (x (Fin.ofNat 5 (3 - j)))) = 5 := by
    have hIcc : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hc2 : Fin.ofNat 5 2 = 2 := rfl
    have hc3 : Fin.ofNat 5 3 = 3 := rfl
    have hc1 : Fin.ofNat 5 (3 - 2) = 1 := rfl
    have hc0 : Fin.ofNat 5 (3 - 3) = 0 := rfl
    rw [hc2, hc3, hc1, hc0, hx0, hx1, hx2, hx3, hf_quarter, hf_one]
    norm_num
  refine ⟨hx_pos, hmono, hint, hxk, hconst, hlast, ?_⟩
  linarith

/-! ### Even-$n$ and odd-$n$ monotone flow lemmas -/

private def flowBoundFn (m s p : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 m, (numDerangements (m + 2 - i) : ℝ) * (s.choose (i - 1) : ℝ) -
    (m.factorial : ℝ) * ((s : ℝ) / (y + 1) + (p : ℝ) * (y / (y + 1)))

private lemma flowBoundFn_le_flowFactor {m : ℕ} {k : Fin (m + 2)}
    (hk : k ≠ Fin.last (m + 1)) {x : Fin (m + 2) → ℝ} (hx : ∀ i, 0 < x i)
    (hmono : Monotone x) (hlast : 1 ≤ x (Fin.last (m + 1)))
    (hconst : ∀ j : Fin (m + 2), k < j → x j = x (Fin.last (m + 1))) :
    flowBoundFn m (m - k.val) k.val (Real.sqrt (x k / x (Fin.last (m + 1)))) ≤
      flowFactor k hk x := by
  let last : Fin (m + 2) := Fin.last (m + 1)
  let l' : Fin (m + 1) := (finSuccAboveEquiv k).symm ⟨last, hk.symm⟩
  have hl' : k.succAbove l' = last :=
    congrArg Subtype.val ((finSuccAboveEquiv k).apply_symm_apply ⟨last, hk.symm⟩)
  let idx : Fin m → Fin (m + 2) := fun u ↦ k.succAbove (l'.succAbove u)
  let T : Finset (Fin m) := Finset.univ.filter (fun u ↦ k < idx u)
  have hT_ge : ∀ u ∈ T, 1 ≤ removeTwoCoords hk x u := fun u hu ↦ by
    rw [removeTwoCoords_apply]
    exact hconst (idx u) (Finset.mem_filter.mp hu).2 ▸ hlast
  have hT_card : T.card = m - k.val := by
    let S_gt := ((Finset.univ.erase k).erase last).filter (fun j ↦ k < j)
    have hT_bij : T.card = S_gt.card := by
      refine Finset.card_bij (fun u _ ↦ idx u) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun h ↦ Fin.succAbove_ne l' u (Fin.succAbove_right_injective (h.trans hl'.symm)),
            Finset.mem_erase.mpr ⟨Fin.succAbove_ne k _, Finset.mem_univ _⟩⟩,
          (Finset.mem_filter.mp hu).2⟩
      · exact fun _ _ _ _ h ↦ Fin.succAbove_right_injective (Fin.succAbove_right_injective h)
      · intro j hj
        rw [Finset.mem_filter] at hj
        obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj.1))
        have hv : v ≠ l' := fun h ↦ Finset.ne_of_mem_erase hj.1 (by rw [h, hl'])
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hv
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩
    exact hT_bij.trans (card_filter_gt_erase hk)
  have hL_ge :
      ∑ i ∈ Finset.Icc 1 m,
          (numDerangements (m + 2 - i) : ℝ) * ((m - k.val).choose (i - 1) : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 m,
          (numDerangements (m + 2 - i) : ℝ) * elemSymm m (i - 1) (removeTwoCoords hk x) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← hT_card]
    exact choose_le_elemSymm_of_subset (removeTwoCoords_nonneg hk fun j ↦ (hx j).le) hT_ge
  let S : Finset (Fin (m + 2)) := (Finset.univ.erase k).erase last
  let S_gt : Finset (Fin (m + 2)) := S.filter (fun j ↦ k < j)
  let S_lt : Finset (Fin (m + 2)) := S.filter (fun i ↦ i < k)
  obtain ⟨hS_split, hS_disj⟩ := erase_split_lt_gt k
  have hSgt_card : S_gt.card = m - k.val := card_filter_gt_erase hk
  have hSlt_card : S_lt.card = k.val := card_filter_lt_erase hk
  let y : ℝ := Real.sqrt (x k / x last)
  have hlast_pos : 0 < x last := lt_of_lt_of_le zero_lt_one hlast
  have hsl_pos : 0 < Real.sqrt (x last) := Real.sqrt_pos.mpr hlast_pos
  have hy_eq : y = Real.sqrt (x k) / Real.sqrt (x last) := Real.sqrt_div (hx k).le _
  have hden_pos : 0 < Real.sqrt (x k) + Real.sqrt (x last) :=
    add_pos (Real.sqrt_pos.mpr (hx k)) hsl_pos
  have hgt_term :
      ∑ j ∈ S_gt, Real.sqrt (x j) / (Real.sqrt (x k) + Real.sqrt (x last)) =
        ((m - k.val : ℕ) : ℝ) / (y + 1) := by
    have hterm : ∀ j ∈ S_gt,
        Real.sqrt (x j) / (Real.sqrt (x k) + Real.sqrt (x last)) = 1 / (y + 1) := fun j hj ↦ by
      rw [hconst j (Finset.mem_filter.mp hj).2, hy_eq]
      have hsl_ne : Real.sqrt (x last) ≠ 0 := hsl_pos.ne'
      change Real.sqrt (x last) / (Real.sqrt (x k) + Real.sqrt (x last)) = _
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hSgt_card, nsmul_eq_mul]; ring
  have hlt_term :
      ∑ i ∈ S_lt, Real.sqrt (x i) / (Real.sqrt (x k) + Real.sqrt (x last)) ≤
        (k.val : ℝ) * (y / (y + 1)) := by
    have hterm : ∀ i ∈ S_lt,
        Real.sqrt (x i) / (Real.sqrt (x k) + Real.sqrt (x last)) ≤ y / (y + 1) := fun i hi ↦ by
      have hid : Real.sqrt (x k) / (Real.sqrt (x k) + Real.sqrt (x last)) = y / (y + 1) := by
        have hsl_ne : Real.sqrt (x last) ≠ 0 := hsl_pos.ne'
        rw [hy_eq]; field_simp
      rw [← hid]
      exact div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (hmono (Finset.mem_filter.mp hi).2.le)) hden_pos.le
    calc
      ∑ i ∈ S_lt, Real.sqrt (x i) / (Real.sqrt (x k) + Real.sqrt (x last))
          ≤ ∑ _i ∈ S_lt, y / (y + 1) := Finset.sum_le_sum hterm
      _ = (k.val : ℝ) * (y / (y + 1)) := by rw [Finset.sum_const, hSlt_card, nsmul_eq_mul]
  have hR_le :
      ∑ i ∈ S, Real.sqrt (x i) / (Real.sqrt (x k) + Real.sqrt (x last)) ≤
        ((m - k.val : ℕ) : ℝ) / (y + 1) + (k.val : ℝ) * (y / (y + 1)) := by
    dsimp only [S]
    change ∑ i ∈ (Finset.univ.erase k).erase (Fin.last (m + 1)), _ ≤ _
    rw [hS_split]
    dsimp only [S_gt, S_lt, S] at hS_disj hgt_term hlt_term ⊢
    rw [Finset.sum_union hS_disj]; linarith
  have hR_mul :=
    mul_le_mul_of_nonneg_left hR_le (Nat.cast_nonneg m.factorial : 0 ≤ (m.factorial : ℝ))
  rw [flowBoundFn, flowFactor_def]
  change _ ≤ _
  linarith

private lemma flowBoundFn_pos {N s p : ℕ} (hN : 1 ≤ N) (hsN : s ≤ N) (hps : p < s)
    {y : ℝ} (hy : 0 < y) :
    0 < flowBoundFn N s p y := by
  let D : ℕ → ℝ := fun u ↦
    ∑ i ∈ Finset.Icc 1 N, (numDerangements (N + 2 - i) : ℝ) * (u.choose (i - 1) : ℝ) -
      (N.factorial : ℝ) * (u : ℝ)
  have hDN : D N = 0 := by
    dsimp only [D]
    rw [sum_Icc_one_eq_sum_range]
    have hcongr :
        ∑ j ∈ Finset.range N,
            (numDerangements (N + 2 - (j + 1)) : ℝ) * (N.choose (j + 1 - 1) : ℝ) =
          ∑ j ∈ Finset.range N, (N.choose j : ℝ) * (numDerangements (N + 1 - j) : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Nat.add_sub_cancel, show N + 2 - (j + 1) = N + 1 - j by omega, mul_comm]
    have hnat :
        (∑ j ∈ Finset.range N, (N.choose j : ℝ) * (numDerangements (N + 1 - j) : ℝ)) =
          (N.factorial : ℝ) * (N : ℝ) := by
      exact_mod_cast (sum_choose_mul_numDerangements_succ_sub N).trans (mul_comm N N.factorial)
    rw [hcongr, hnat, sub_self]
  have hD_step : ∀ u : ℕ, u < N → D (u + 1) < D u := fun u hu ↦ by
    dsimp only [D]
    have hdiff :
        (∑ i ∈ Finset.Icc 1 N,
            (numDerangements (N + 2 - i) : ℝ) * ((u + 1).choose (i - 1) : ℝ)) -
          (∑ i ∈ Finset.Icc 1 N,
            (numDerangements (N + 2 - i) : ℝ) * (u.choose (i - 1) : ℝ)) =
          ∑ k ∈ Finset.range (N - 1), (u.choose k : ℝ) * (numDerangements (N - k) : ℝ) := by
      rw [← Finset.sum_sub_distrib, sum_Icc_one_eq_sum_range]
      have hsub :
          ∑ j ∈ Finset.range N,
              ((numDerangements (N + 2 - (j + 1)) : ℝ) * ((u + 1).choose (j + 1 - 1) : ℝ) -
                (numDerangements (N + 2 - (j + 1)) : ℝ) * (u.choose (j + 1 - 1) : ℝ)) =
            ∑ j ∈ Finset.range ((N - 1) + 1),
              (numDerangements (N + 1 - j) : ℝ) *
                (((u + 1).choose j : ℝ) - (u.choose j : ℝ)) := by
        rw [show (N - 1) + 1 = N by omega]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.add_sub_cancel, show N + 2 - (j + 1) = N + 1 - j by omega]; ring
      rw [hsub, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, sub_self, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Nat.choose_succ_succ, Nat.cast_add, add_sub_cancel_right,
        show N + 1 - (k + 1) = N - k by omega, mul_comm]
    have hlt :
        ∑ k ∈ Finset.range (N - 1), (u.choose k : ℝ) * (numDerangements (N - k) : ℝ) <
          (N.factorial : ℝ) := by
      exact_mod_cast sum_choose_mul_numDerangements_lt hN hu.le
    have hcast : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
    rw [hcast]; linarith
  have hD_nonneg : ∀ d : ℕ, d ≤ N → 0 ≤ D (N - d) := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hDN.ge
    | succ d ih =>
      intro hd
      have h2 : N - d = N - (d + 1) + 1 := by omega
      have hlt := hD_step (N - (d + 1)) (by omega)
      rw [← h2] at hlt
      linarith [ih (by omega)]
  have hDs : 0 ≤ D s := by
    have h := hD_nonneg (N - s) (Nat.sub_le N s)
    rwa [Nat.sub_sub_self hsN] at h
  have hid :
      flowBoundFn N s p y = D s + (N.factorial : ℝ) * ((s : ℝ) - (p : ℝ)) * (y / (y + 1)) := by
    dsimp only [flowBoundFn, D]
    have hy1 : y + 1 ≠ 0 := by linarith
    field_simp; ring
  have hsp_pos : 0 < (s : ℝ) - (p : ℝ) := by
    have : (p : ℝ) < (s : ℝ) := Nat.cast_lt.mpr hps
    linarith
  have hterm_pos : 0 < (N.factorial : ℝ) * ((s : ℝ) - (p : ℝ)) * (y / (y + 1)) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) hsp_pos)
      (div_pos hy (by linarith))
  linarith

/-- The auxiliary monotone-flow function $f(y, t)$ in the even case $n = 2\ell$. -/
def evenFlowFn (l : ℕ) (y : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (2 * l - 2),
      (numDerangements (2 * l - i) : ℝ) * ((l + t).choose (i - 1) : ℝ) -
    ((2 * l - 2).factorial : ℝ) *
      ((l + t : ℝ) / (y + 1) + ((l - t - 2 : ℕ) : ℝ) * (y / (y + 1)))

/-- Definitional unfolding of `evenFlowFn`. -/
theorem evenFlowFn_def (l : ℕ) (y : ℝ) (t : ℕ) :
    evenFlowFn l y t =
      ∑ i ∈ Finset.Icc 1 (2 * l - 2),
          (numDerangements (2 * l - i) : ℝ) * ((l + t).choose (i - 1) : ℝ) -
        ((2 * l - 2).factorial : ℝ) *
          ((l + t : ℝ) / (y + 1) + ((l - t - 2 : ℕ) : ℝ) * (y / (y + 1))) := rfl

private lemma evenFlowFn_eq_flowBoundFn (l t : ℕ) (y : ℝ) :
    evenFlowFn l y t = flowBoundFn (2 * l - 2) (l + t) (l - t - 2) y := by
  rw [evenFlowFn_def, flowBoundFn]
  have hsum :
      ∑ i ∈ Finset.Icc 1 (2 * l - 2),
          (numDerangements (2 * l - i) : ℝ) * ((l + t).choose (i - 1) : ℝ) =
        ∑ i ∈ Finset.Icc 1 (2 * l - 2),
          (numDerangements (2 * l - 2 + 2 - i) : ℝ) * ((l + t).choose (i - 1) : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rcases l with _ | _ | l'
      · omega
      · omega
      · rw [show 2 * (l' + 2) - 2 + 2 - i = 2 * (l' + 2) - i by omega]
  rw [hsum]; push_cast; rfl

/-- For $n = 2\ell$ with $\ell \ge 2$ and $k = \ell - t - 2$ (0-indexed, $t \le \ell - 2$),
$f(y, t) \le S_k(\mathbf{x})$ where $y = \sqrt{x_k / x_{\mathrm{last}}}$. -/
theorem evenFlowFn_le_flowFactor {m l : ℕ} (hl : 2 ≤ l) (hm : m + 2 = 2 * l)
    {t : ℕ} (ht : t ≤ l - 2) {k : Fin (m + 2)} (hk : k ≠ Fin.last (m + 1))
    (hk_val : k.val = l - t - 2) {x : Fin (m + 2) → ℝ} (hx : ∀ i, 0 < x i)
    (hmono : Monotone x) (hlast : 1 ≤ x (Fin.last (m + 1)))
    (hconst : ∀ j : Fin (m + 2), k < j → x j = x (Fin.last (m + 1))) :
    evenFlowFn l (Real.sqrt (x k / x (Fin.last (m + 1)))) t ≤ flowFactor k hk x := by
  have hgen := flowBoundFn_le_flowFactor hk hx hmono hlast hconst
  have hm_eq : m = 2 * l - 2 := by omega
  have hsub_eq : m - k.val = l + t := by omega
  rw [evenFlowFn_eq_flowBoundFn, ← hm_eq, ← hsub_eq, ← hk_val]
  exact hgen

/-- For $\ell \ge 2$, $t \le \ell - 2$, and $y \in (0, 1]$, we have $f(y, t) > 0$. -/
theorem evenFlowFn_pos {l t : ℕ} (hl : 2 ≤ l) (ht : t ≤ l - 2)
    {y : ℝ} (hy : y ∈ Set.Ioc 0 1) :
    0 < evenFlowFn l y t := by
  rw [evenFlowFn_eq_flowBoundFn]
  exact flowBoundFn_pos (by omega) (by omega) (by omega) hy.1

/-- The auxiliary monotone-flow function $g(y, t)$ in the odd case $n = 2\ell + 1$, defined for
all $0 \le t \le \ell - 1$ (including $t = 0$). -/
def oddFlowFn (l : ℕ) (y : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (2 * l - 1),
      (numDerangements (2 * l + 1 - i) : ℝ) * ((l + t).choose (i - 1) : ℝ) -
    ((2 * l - 1).factorial : ℝ) *
      ((l + t : ℝ) / (y + 1) + ((l - t - 1 : ℕ) : ℝ) * (y / (y + 1)))

/-- Definitional unfolding of `oddFlowFn`. -/
theorem oddFlowFn_def (l : ℕ) (y : ℝ) (t : ℕ) :
    oddFlowFn l y t =
      ∑ i ∈ Finset.Icc 1 (2 * l - 1),
          (numDerangements (2 * l + 1 - i) : ℝ) * ((l + t).choose (i - 1) : ℝ) -
        ((2 * l - 1).factorial : ℝ) *
          ((l + t : ℝ) / (y + 1) + ((l - t - 1 : ℕ) : ℝ) * (y / (y + 1))) := rfl

private lemma oddFlowFn_eq_flowBoundFn {l : ℕ} (hl : 1 ≤ l) (t : ℕ) (y : ℝ) :
    oddFlowFn l y t = flowBoundFn (2 * l - 1) (l + t) (l - t - 1) y := by
  rw [oddFlowFn_def, flowBoundFn]
  have hsum :
      ∑ i ∈ Finset.Icc 1 (2 * l - 1),
          (numDerangements (2 * l + 1 - i) : ℝ) * ((l + t).choose (i - 1) : ℝ) =
        ∑ i ∈ Finset.Icc 1 (2 * l - 1),
          (numDerangements (2 * l - 1 + 2 - i) : ℝ) * ((l + t).choose (i - 1) : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [show 2 * l - 1 + 2 - i = 2 * l + 1 - i by omega]
  rw [hsum]; push_cast; rfl

/-- For $n = 2\ell + 1$ with $\ell \ge 2$ and $k = \ell - t - 1$ (0-indexed, $t \le \ell - 1$),
$g(y, t) \le S_k(\mathbf{x})$ where $y = \sqrt{x_k / x_{\mathrm{last}}}$. -/
theorem oddFlowFn_le_flowFactor {m l : ℕ} (hl : 2 ≤ l) (hm : m + 2 = 2 * l + 1)
    {t : ℕ} (ht : t ≤ l - 1) {k : Fin (m + 2)} (hk : k ≠ Fin.last (m + 1))
    (hk_val : k.val = l - t - 1) {x : Fin (m + 2) → ℝ} (hx : ∀ i, 0 < x i)
    (hmono : Monotone x) (hlast : 1 ≤ x (Fin.last (m + 1)))
    (hconst : ∀ j : Fin (m + 2), k < j → x j = x (Fin.last (m + 1))) :
    oddFlowFn l (Real.sqrt (x k / x (Fin.last (m + 1)))) t ≤ flowFactor k hk x := by
  have hgen := flowBoundFn_le_flowFactor hk hx hmono hlast hconst
  have hm_eq : m = 2 * l - 1 := by omega
  have hsub_eq : m - k.val = l + t := by omega
  rw [oddFlowFn_eq_flowBoundFn (by omega), ← hm_eq, ← hsub_eq, ← hk_val]
  exact hgen

/-- For $\ell \ge 2$, $t \le \ell - 1$ (including $t = 0$), and $y \in (0, 1]$, we have
$g(y, t) > 0$. -/
theorem oddFlowFn_pos {l t : ℕ} (hl : 2 ≤ l) (ht : t ≤ l - 1)
    {y : ℝ} (hy : y ∈ Set.Ioc 0 1) :
    0 < oddFlowFn l y t := by
  rw [oddFlowFn_eq_flowBoundFn (by omega)]
  exact flowBoundFn_pos (by omega) (by omega) (by omega) hy.1

/-! ### Critical-point uniqueness and main $n \ge 4$ theorem -/

private lemma fderiv_diffFn_comp_perm_eq_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hcrit : fderiv ℝ (diffFn n) x = 0) (σ : Equiv.Perm (Fin n)) :
    fderiv ℝ (diffFn n) (x ∘ σ) = 0 := by
  have hxi : ∀ i : Fin n, fderiv ℝ (diffFn n) (x ∘ σ) (Pi.single i 1) = 0 := by
    intro i
    have hline1 : HasDerivAt (fun t : ℝ ↦ x ∘ σ + t • Pi.single i 1) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add (x ∘ σ)
    have hcomp1 :
        HasDerivAt (fun t : ℝ ↦ diffFn n (x ∘ σ + t • Pi.single i 1))
          (fderiv ℝ (diffFn n) (x ∘ σ) (Pi.single i 1)) 0 :=
      (differentiableAt_diffFn fun j ↦ hx (σ j)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        hline1 (by ext j; simp)
    have hline2 : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single (σ i) 1) (Pi.single (σ i) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (σ i) (1 : ℝ))).const_add x
    have hcomp2 :
        HasDerivAt (fun t : ℝ ↦ diffFn n (x + t • Pi.single (σ i) 1))
          (fderiv ℝ (diffFn n) x (Pi.single (σ i) 1)) 0 :=
      (differentiableAt_diffFn hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline2 (by simp)
    have heqfun :
        (fun t : ℝ ↦ diffFn n (x ∘ σ + t • Pi.single i 1)) =
          (fun t : ℝ ↦ diffFn n (x + t • Pi.single (σ i) 1)) := by
      ext t
      rw [← diffFn_perm n (x ∘ σ + t • Pi.single i 1) σ⁻¹]
      congr 1
      ext j
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Equiv.Perm.inv_def, σ.apply_symm_apply, σ.symm_apply_eq]
    rw [heqfun] at hcomp1
    rw [hcomp1.unique hcomp2, hcrit]; simp
  rw [continuousLinearMap_eq_gradCLM (fderiv ℝ (diffFn n) (x ∘ σ))]
  ext v
  simp [gradCLM_apply, hxi]

/-- For $n \ge 4$, the only critical point of `diffFn n` on $(0, \infty)^n$ is $\mathbf{1}$. -/
theorem eq_ones_of_fderiv_diffFn_eq_zero {n : ℕ} (hn : 4 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hcrit : fderiv ℝ (diffFn n) x = 0) :
    x = fun _ ↦ 1 := by
  let σ : Equiv.Perm (Fin n) := Tuple.sort x
  let x' : Fin n → ℝ := x ∘ σ
  have hx' : ∀ i, 0 < x' i := fun i ↦ hx (σ i)
  have hmono : Monotone x' := Tuple.monotone_sort x
  have hcrit' : fderiv ℝ (diffFn n) x' = 0 :=
    fderiv_diffFn_comp_perm_eq_zero hx hcrit σ
  suffices h : x' = fun _ ↦ 1 by
    ext i
    have hi := congrFun h (σ⁻¹ i)
    simpa [x'] using hi
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 2 ≤ m := by omega
  let last : Fin (m + 2) := Fin.last (m + 1)
  rcases eq_or_lt_of_le (hmono (Fin.zero_le last)) with heq | hlt
  · have hconst : ∀ i, x' i = x' 0 := fun i ↦
      le_antisymm ((hmono (Fin.le_last i)).trans heq.symm.le) (hmono (Fin.zero_le i))
    rcases lt_trichotomy (x' 0) 1 with hlt1 | heq1 | hgt1
    · exfalso
      exact fderiv_diffFn_ne_zero_of_mem_Ioo (by omega) hx' (fun i ↦ (hconst i).symm ▸ hlt1) hcrit'
    · ext i; exact (hconst i).trans heq1
    · exfalso
      exact fderiv_diffFn_ne_zero_of_one_lt (by omega) (fun i ↦ (hconst i).symm ▸ hgt1) hcrit'
  · have hlast_ge : 1 ≤ x' last := by
      by_contra hlt1
      push Not at hlt1
      exact fderiv_diffFn_ne_zero_of_mem_Ioo (by omega) hx'
        (fun i ↦ lt_of_le_of_lt (hmono (Fin.le_last i)) hlt1) hcrit'
    let S : Finset (Fin (m + 2)) := Finset.univ.filter (fun i ↦ x' i < x' last)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    let k : Fin (m + 2) := S.max' hS_ne
    have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
    have hxk_lt : x' k < x' last := (Finset.mem_filter.mp hk_mem).2
    have hk_ne : k ≠ last := fun h ↦ hxk_lt.ne (congrArg x' h)
    have hconst : ∀ j : Fin (m + 2), k < j → x' j = x' last := fun j hj ↦ by
      have hj_not : j ∉ S := fun hj_mem ↦ (not_le_of_gt hj) (Finset.le_max' S j hj_mem)
      rw [Finset.mem_filter] at hj_not
      push Not at hj_not
      exact le_antisymm (hmono (Fin.le_last j)) (hj_not (Finset.mem_univ j))
    have hflow_pos : 0 < flowFactor k hk_ne x' := by
      have hk_le_m : k.val ≤ m := by
        have : k.val ≠ m + 1 := by simpa [last, Fin.ext_iff] using hk_ne
        omega
      rcases eq_or_lt_of_le hk_le_m with hk_eq | hk_lt_m
      · have hkeq : k = ⟨m, by omega⟩ := Fin.ext hk_eq
        have hcast :
            ∀ (a : Fin (m + 2)) (ha : a ≠ last),
              a = ⟨m, by omega⟩ → 0 < flowFactor a ha x' := by
          rintro _ _ rfl
          exact flowFactor_last_pos hm hx' hmono hlast_ge
        exact hcast k hk_ne hkeq
      · let y : ℝ := Real.sqrt (x' k / x' last)
        have hlast_pos : 0 < x' last := lt_of_lt_of_le zero_lt_one hlast_ge
        have hy_mem : y ∈ Set.Ioc 0 1 := by
          refine ⟨Real.sqrt_pos.mpr (div_pos (hx' k) hlast_pos), ?_⟩
          rw [Real.sqrt_le_one]
          exact (div_le_one hlast_pos).mpr hxk_lt.le
        rcases Nat.even_or_odd' (m + 2) with ⟨l, hl_eq | hl_eq⟩
        · have hl : 2 ≤ l := by omega
          by_cases hk_half : (m + 3) / 2 ≤ k.val + 1
          · exact flowFactor_pos_of_pairing hm hk_lt_m hk_half hx' hmono hlast_ge hconst
          · let t : ℕ := l - 2 - k.val
            have ht : t ≤ l - 2 := by omega
            have hk_val : k.val = l - t - 2 := by omega
            exact lt_of_lt_of_le (evenFlowFn_pos hl ht hy_mem)
              (evenFlowFn_le_flowFactor hl hl_eq ht hk_ne hk_val hx' hmono hlast_ge hconst)
        · have hl : 2 ≤ l := by omega
          by_cases hk_half : (m + 3) / 2 ≤ k.val + 1
          · exact flowFactor_pos_of_pairing hm hk_lt_m hk_half hx' hmono hlast_ge hconst
          · let t : ℕ := l - 1 - k.val
            have ht : t ≤ l - 1 := by omega
            have hk_val : k.val = l - t - 1 := by omega
            exact lt_of_lt_of_le (oddFlowFn_pos hl ht hy_mem)
              (oddFlowFn_le_flowFactor hl hl_eq ht hk_ne hk_val hx' hmono hlast_ge hconst)
    have hdiffOp_neg : diffOp (m + 2) k x' < 0 := by
      rw [diffOp_diffFn_eq k hk_ne hx']
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hxk_lt)) hflow_pos
    have hdiffOp_zero : diffOp (m + 2) k x' = 0 :=
      diffOp_eq_zero_of_fderiv_eq_zero k hcrit'
    linarith

/-- For $n \ge 4$ and any $\mathbf{x} \in \mathbb{R}_{\ge 0}^n$, $f_n(\mathbf{x}) \ge 0$. -/
theorem diffFn_nonneg_of_four_le {n : ℕ} (hn : 4 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    0 ≤ diffFn n x := by
  refine (diffFn_nonneg_iff_on_compactDomain hn).mpr (fun y hy ↦ ?_) x hx
  obtain ⟨x₀, hx₀_int, hx₀_min, hx₀_crit⟩ := exists_interior_critical_isMinOn hn
  have hx₀_pos : ∀ i, 0 < x₀ i := ((interior_compactDomain (by omega) x₀).mp hx₀_int).1
  have hx₀_ones : x₀ = fun _ ↦ 1 := eq_ones_of_fderiv_diffFn_eq_zero hn hx₀_pos hx₀_crit
  have hle := hx₀_min hy
  rwa [hx₀_ones, diffFn_ones (by omega)] at hle

/-- For $n \ge 4$ and $\mathbf{x} \in \mathbb{R}_{\ge 0}^n$, $f_n(\mathbf{x}) = 0$ if and only
if $\mathbf{x} = \mathbf{1}$. -/
theorem diffFn_eq_zero_iff_of_four_le {n : ℕ} (hn : 4 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    diffFn n x = 0 ↔ x = fun _ ↦ 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ by rw [h1, diffFn_ones (by omega)]⟩
  have hsum_le : ∑ i, x i ≤ 6 * (n : ℝ) := by
    by_contra hgt
    push Not at hgt
    have h56 := five_sixth_le_diffFn_of_six_mul_le hn hx hgt.le
    linarith
  have hx_dom : x ∈ compactDomain n := (mem_compactDomain_iff).mpr ⟨hx, hsum_le⟩
  have hx_min : IsMinOn (diffFn n) (compactDomain n) x := fun y hy ↦ by
    rw [h0]
    exact diffFn_nonneg_of_four_le hn (mem_compactDomain_iff.mp hy).1
  have hx_not_fr : x ∉ frontier (compactDomain n) :=
    fun hfr ↦ not_isMinOn_compactDomain_of_mem_frontier hn hfr hx_min
  have hx_int : x ∈ interior (compactDomain n) := by
    by_contra hx_not_int
    refine hx_not_fr ?_
    rw [frontier, (isClosed_compactDomain n).closure_eq]
    exact ⟨hx_dom, hx_not_int⟩
  have hx_pos : ∀ i, 0 < x i := ((interior_compactDomain (by omega) x).mp hx_int).1
  have hx_loc : IsLocalMin (diffFn n) x := by
    have hnhds : compactDomain n ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx_int) interior_subset
    exact Filter.Eventually.mono hnhds fun y hy ↦ hx_min hy
  exact eq_ones_of_fderiv_diffFn_eq_zero hn hx_pos hx_loc.fderiv_eq_zero

end

end Papers.arxiv_2505_12178
