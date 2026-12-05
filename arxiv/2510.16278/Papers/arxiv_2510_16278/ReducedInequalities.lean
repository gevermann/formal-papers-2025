module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16278.Cones
public import Papers.arxiv_2510_16278.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reduced Column and Row Inequalities for Column-Row Cones

Formalization of Section 8 of *On the computation of
Kronecker coefficients I: column-row polytopes* (`arXiv:2510.16278`) under standard Lean axioms.

## Source correspondence

`computing_kronecker_2.tex` (`arXiv:2510.16278`):
* `\label{sec:column and row ineqs}` & `\label{subsec:column-ineq}`:
  `firstLevel_apply_eq_diagEntry_of_isAntiDiagConst`, `firstLevel_colSum_eq_sum_diagEntry`,
  `firstLevel_colTailSum_eq_sum_diagEntry`, `reducedColSum_eq_colLevelSum_add_of_le`,
  `reducedColSum_add_rows`, `holdsColIneqC_iff_of_le`,
  `satisfiesColIneq_iff_holdsColIneqC`, `satisfiesColIneq_iff_holdsColIneqC_split`,
  `holdsColIneqC_of_mem_crCone`.
* `\label{tabla:ejemplo de elemento en CR}` & `\label{ejem:col ineq-figura 1}`:
  `table1_vanishing_4_11_3`, `exampleReducedColSum_4_11_3`,
  `holdsColIneqC_ex_2_1`, `holdsColIneqC_ex_4_6`.
* `\label{subsec:row-ineq}` & `\label{ecua:desigualdad Ris}`:
  `diagEntry_transpose3_eq`, `firstLevel_rowSum_eq_sum_diagEntry`,
  `firstLevel_rowTailSum_eq_sum_diagEntry`, `reducedRowSum_eq_rowLevelSum_add_of_le`,
  `reducedRowSum_add_cols`, `satisfiesRowIneq_iff_holdsRowIneqR`,
  `holdsRowIneqR_of_mem_crCone`, `mem_crCone_iff_reduced`, `mem_crCone_iff_reduced_split`.
* `\label{tabla:ejemplo X-row de elemento en CR}` & `\label{ejem:row ineq-figura 2}`:
  `table2_vanishing_3_8_3`, `exampleReducedRowSum_3_8_3`,
  `holdsRowIneqR_ex_2_1`, `holdsRowIneqR_ex_1_8`, `holdsRowIneqR_ex_2_11`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_16278

/-! ### First-level coordinates and partial sums -/

section FirstLevelSums

/-- Under first-level anti-diagonal constancy, `diagEntry (transpose3 X) j = diagEntry X j`. -/
theorem diagEntry_transpose3_eq {p q r : ℕ} (hr : 0 < r) {X : Tensor3 p q r ℝ}
    (hanti : IsAntiDiagConstMatrix (X ⟨0, hr⟩)) (j : ℕ) :
    diagEntry (transpose3 X) j = diagEntry X j := by
  by_cases hjp : j < p <;> by_cases hjq : j < q
  · rw [diagEntry_of_lt (transpose3 X) hr hjq hjp, diagEntry_of_lt X hr hjp hjq,
      transpose3_apply]
    exact hanti.eq_of_add_eq (by dsimp; omega)
  · rw [diagEntry_of_le (transpose3 X) (not_lt.mp hjq), diagEntry_def,
      dite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hjq]
  · rw [diagEntry_of_le X (not_lt.mp hjp), diagEntry_def,
      dite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hjp]
  · rw [diagEntry_of_le (transpose3 X) (not_lt.mp hjq), diagEntry_of_le X (not_lt.mp hjp)]

/-- Explicit `diagEntry` representation of $X^{(1)}$ under `IsAntiDiagConstMatrix (X ⟨0, hr⟩)`
when $p \le q$ and $r > 0$. -/
theorem firstLevel_apply_eq_diagEntry_of_isAntiDiagConst {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hanti : IsAntiDiagConstMatrix (X ⟨0, hr⟩))
    (i : Fin p) {j : ℕ} (hj : j < q) :
    X ⟨0, hr⟩ i ⟨j, hj⟩ = if i.1 + j < p then diagEntry X (i.1 + j) else 0 := by
  split_ifs with hlt
  · rw [diagEntry_of_lt X hr hlt (lt_of_lt_of_le hlt hpq)]
    exact hanti.eq_of_add_eq (by dsimp; omega)
  · exact (isAntiDiagConstMatrix_iff.mp hanti).1 i ⟨j, hj⟩ (by dsimp; omega)

private lemma firstLevel_colTailSum_eq_sum_diagEntry_aux {p q r m : ℕ} (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hm_p : m ≤ p)
    (hanti : ∀ (i : Fin p) (j : Fin q),
      X ⟨0, hr⟩ i j = if i.1 + j.1 < m then diagEntry X (i.1 + j.1) else 0)
    (i₀ : ℕ) {j : ℕ} (hj : j < q) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i₀ ≤ i.1), X ⟨0, hr⟩ i ⟨j, hj⟩) =
      ∑ u ∈ Finset.Ico (i₀ + j) m, diagEntry X u := by
  have hrew : (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i₀ ≤ i.1), X ⟨0, hr⟩ i ⟨j, hj⟩) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i₀ ≤ i.1 ∧ i.1 + j < m),
        diagEntry X (i.1 + j) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hanti i ⟨j, hj⟩]
    by_cases hi : i₀ ≤ i.1 <;> by_cases hij : i.1 + j < m <;> simp [hi, hij]
  rw [hrew]
  refine Finset.sum_bij (fun i _ ↦ i.1 + j)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr ⟨by omega, hi.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun u hu ↦ by
      simp only [Finset.mem_Ico] at hu
      refine ⟨⟨u - j, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- Tail sum along column `j` of $X^{(1)}$ from row `i₀` downwards in terms of `diagEntry`. -/
theorem firstLevel_colTailSum_eq_sum_diagEntry {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hanti : IsAntiDiagConstMatrix (X ⟨0, hr⟩))
    (i₀ : Fin p) {j : ℕ} (hj : j < q) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i₀.1 ≤ i.1), X ⟨0, hr⟩ i ⟨j, hj⟩) =
      ∑ u ∈ Finset.Ico (i₀.1 + j) p, diagEntry X u :=
  firstLevel_colTailSum_eq_sum_diagEntry_aux hr le_rfl
    (fun i j' ↦ firstLevel_apply_eq_diagEntry_of_isAntiDiagConst hpq hr hanti i j'.isLt)
    i₀.1 hj

/-- Full column sum of $X^{(1)}$ in column `j` in terms of `diagEntry`. -/
theorem firstLevel_colSum_eq_sum_diagEntry {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hanti : IsAntiDiagConstMatrix (X ⟨0, hr⟩))
    {j : ℕ} (hj : j < q) :
    (∑ i : Fin p, X ⟨0, hr⟩ i ⟨j, hj⟩) = ∑ u ∈ Finset.Ico j p, diagEntry X u := by
  have h := firstLevel_colTailSum_eq_sum_diagEntry_aux hr le_rfl
    (fun i j' ↦ firstLevel_apply_eq_diagEntry_of_isAntiDiagConst hpq hr hanti i j'.isLt) 0 hj
  simpa using h

/-- Tail sum along row `i` of $X^{(1)}$ from column `j₀` rightwards in terms of `diagEntry`. -/
theorem firstLevel_rowTailSum_eq_sum_diagEntry {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hanti : IsAntiDiagConstMatrix (X ⟨0, hr⟩))
    (i : Fin p) (j₀ : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j₀ ≤ j.1), X ⟨0, hr⟩ i j) =
      ∑ u ∈ Finset.Ico (i.1 + j₀) p, diagEntry X u := by
  have hantiT : ∀ (j : Fin q) (i' : Fin p),
      (transpose3 X) ⟨0, hr⟩ j i' =
        if j.1 + i'.1 < p then diagEntry (transpose3 X) (j.1 + i'.1) else 0 := by
    intro j i'
    rw [transpose3_apply, firstLevel_apply_eq_diagEntry_of_isAntiDiagConst hpq hr hanti i' j.isLt,
      diagEntry_transpose3_eq hr hanti]
    simp [add_comm]
  have h := firstLevel_colTailSum_eq_sum_diagEntry_aux hr hpq hantiT j₀ i.isLt
  simpa [transpose3_apply, diagEntry_transpose3_eq hr hanti, add_comm] using h

/-- Full row sum of $X^{(1)}$ in row `i` in terms of `diagEntry`. -/
theorem firstLevel_rowSum_eq_sum_diagEntry {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hanti : IsAntiDiagConstMatrix (X ⟨0, hr⟩)) (i : Fin p) :
    (∑ j : Fin q, X ⟨0, hr⟩ i j) = ∑ u ∈ Finset.Ico i.1 p, diagEntry X u := by
  simpa using firstLevel_rowTailSum_eq_sum_diagEntry hpq hr hanti i 0

end FirstLevelSums

/-! ### Reduced sum decomposition formulas (`c_t`, `d_t` and `e_s`, `f_s`) -/

section ReducedSumFormulas

private lemma div_add_one_mod_spec {p r t : ℕ} (hp : 0 < p) (ht1 : 1 ≤ t)
    (htr : t ≤ p * (r - 1)) :
    let c := (t - 1) / p
    let d := (t - 1) % p + 1
    t = c * p + d ∧ 1 ≤ d ∧ d ≤ p ∧ c + 2 ≤ r := by
  intro c d
  have hmod : (t - 1) % p < p := Nat.mod_lt (t - 1) hp
  have hdm : c * p + (t - 1) % p = t - 1 := by
    dsimp [c]
    rw [mul_comm, Nat.div_add_mod]
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have : r - 1 = 0 := by omega
    rw [this, Nat.mul_zero] at htr
    omega
  have hcp : c * p < p * (r - 1) := by omega
  have hcr : c < r - 1 := by
    rw [mul_comm] at hcp
    exact Nat.lt_of_mul_lt_mul_left hcp
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Decomposition of $S_{j+1, t}^c$ via $t = c_t p + d_t$ with $c_t = \lfloor (t-1)/p \rfloor$
and $d_t = ((t-1) \bmod p) + 1 \in \{1, \dots, p\}$. -/
theorem reducedColSum_eq_colLevelSum_add_of_le {p q r : ℕ} (X : Tensor3 p q r ℝ) {j t : ℕ}
    (hp : 0 < p) (hj : j < q) (ht1 : 1 ≤ t) (htr : t ≤ p * (r - 1)) :
    let c := (t - 1) / p
    let d := (t - 1) % p + 1
    reducedColSum X j t =
      (∑ m : Fin c,
          colLevelSum X ⟨m.1 + 1, Nat.add_lt_of_lt_sub (Nat.lt_trans m.isLt
            (Nat.div_lt_of_lt_mul (by omega : t - 1 < p * (r - 1))))⟩ ⟨j, hj⟩) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ p - d ≤ i.1),
          X ⟨c + 1, Nat.add_lt_of_lt_sub
            (Nat.div_lt_of_lt_mul (by omega : t - 1 < p * (r - 1)))⟩ i ⟨j, hj⟩ := by
  intro c d
  obtain ⟨ht, _, hdp, hcr⟩ := div_add_one_mod_spec hp ht1 htr
  dsimp only [c, d]
  conv_lhs => rw [ht]
  exact reducedColSum_eq_colLevelSum_add X hp hj hdp hcr

/-- Splitting off the full second-level column sum $\gamma_{j+1}^{(2)}$ from
`reducedColSum X j (p + u)` when $0 < p$ and $2 \le r$. -/
theorem reducedColSum_add_rows {p q r : ℕ} (X : Tensor3 p q r ℝ) {j : ℕ}
    (hp : 0 < p) (hj : j < q) (hr : 2 ≤ r) (u : ℕ) :
    reducedColSum X j (p + u) =
      colLevelSum X ⟨1, hr⟩ ⟨j, hj⟩ +
        ∑ v ∈ Finset.range u,
          if hv : 2 + v / p < r then
            X ⟨2 + v / p, hv⟩ ⟨p - 1 - v % p, by omega⟩ ⟨j, hj⟩
          else 0 := by
  have hcond : 0 < p ∧ j < q := ⟨hp, hj⟩
  rw [reducedColSum_def, dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_range_add]
  congr 1
  · rw [colLevelSum_apply]
    refine Finset.sum_bij (fun x _ ↦ (⟨p - 1 - x, by omega⟩ : Fin p))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        simp only [Finset.mem_range] at hx₁ hx₂
        have hv := congrArg Fin.val heq; dsimp only at hv; omega)
      (fun i _ ↦ ⟨p - 1 - i.1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)
      fun x hx ↦ ?_
    simp only [Finset.mem_range] at hx
    have hdiv : x / p = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hx)
    have hmod : x % p = x := Nat.mod_eq_of_lt hx
    have hx' : 1 + x / p < r := by omega
    rw [dite_eq_left_of_eq_true (eq_true hx')]
    exact congrArg₂ (X · · ⟨j, hj⟩) (Fin.ext (by simp [hdiv])) (Fin.ext (by simp [hmod]))
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hdiv : (p + v) / p = 1 + v / p := by
      rw [add_comm, Nat.add_div_right _ hp, add_comm]
    have hmod : (p + v) % p = v % p := by
      rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
    have h1 : 1 + (p + v) / p = 2 + v / p := by omega
    by_cases hv : 2 + v / p < r
    · have hv' : 1 + (p + v) / p < r := by omega
      rw [dite_eq_left_of_eq_true (eq_true hv'), dite_eq_left_of_eq_true (eq_true hv)]
      exact congrArg₂ (X · · ⟨j, hj⟩) (Fin.ext h1) (Fin.ext (by simp [hmod]))
    · have hv' : ¬(1 + (p + v) / p < r) := by omega
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hv'),
        dite_eq_right_iff.mpr (fun h ↦ absurd h hv)]

/-- For $0 < p$, $j < q$, and $2 \le r$, `reducedColSum X j p` equals the full second-level
column sum $\gamma_{j+1}^{(2)}$. -/
theorem reducedColSum_rows_eq_colLevelSum {p q r : ℕ} (X : Tensor3 p q r ℝ) {j : ℕ}
    (hp : 0 < p) (hj : j < q) (hr : 2 ≤ r) :
    reducedColSum X j p = colLevelSum X ⟨1, hr⟩ ⟨j, hj⟩ := by
  simpa using reducedColSum_add_rows X hp hj hr 0

private lemma rowLevelSum_eq_colLevelSum_transpose3 {p q r : ℕ} (X : Tensor3 p q r ℝ)
    (k : Fin r) (i : Fin p) : rowLevelSum X k i = colLevelSum (transpose3 X) k i := by
  rw [rowLevelSum_apply, colLevelSum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ (transpose3_apply X k j i).symm

/-- Decomposition of $S_{i+1, s}^r$ via $s = e_s q + f_s$ with $e_s = \lfloor (s-1)/q \rfloor$
and $f_s = ((s-1) \bmod q) + 1 \in \{1, \dots, q\}$. -/
theorem reducedRowSum_eq_rowLevelSum_add_of_le {p q r : ℕ} (X : Tensor3 p q r ℝ) {i s : ℕ}
    (hq : 0 < q) (hi : i < p) (hs1 : 1 ≤ s) (hsr : s ≤ q * (r - 1)) :
    let e := (s - 1) / q
    let f := (s - 1) % q + 1
    reducedRowSum X i s =
      (∑ m : Fin e,
          rowLevelSum X ⟨m.1 + 1, Nat.add_lt_of_lt_sub (Nat.lt_trans m.isLt
            (Nat.div_lt_of_lt_mul (by omega : s - 1 < q * (r - 1))))⟩ ⟨i, hi⟩) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ q - f ≤ j.1),
          X ⟨e + 1, Nat.add_lt_of_lt_sub
            (Nat.div_lt_of_lt_mul (by omega : s - 1 < q * (r - 1)))⟩ ⟨i, hi⟩ j := by
  intro e f
  obtain ⟨hs, _, hfq, her⟩ := div_add_one_mod_spec hq hs1 hsr
  dsimp only [e, f]
  conv_lhs => rw [hs]
  exact reducedRowSum_eq_rowLevelSum_add X hq hi hfq her

/-- Splitting off the full second-level row sum $\rho_{i+1}^{(2)}$ from
`reducedRowSum X i (q + v)` when $0 < q$ and $2 \le r$. -/
theorem reducedRowSum_add_cols {p q r : ℕ} (X : Tensor3 p q r ℝ) {i : ℕ}
    (hq : 0 < q) (hi : i < p) (hr : 2 ≤ r) (v : ℕ) :
    reducedRowSum X i (q + v) =
      rowLevelSum X ⟨1, hr⟩ ⟨i, hi⟩ +
        ∑ w ∈ Finset.range v,
          if hw : 2 + w / q < r then
            X ⟨2 + w / q, hw⟩ ⟨i, hi⟩ ⟨q - 1 - w % q, by omega⟩
          else 0 := by
  rw [reducedRowSum_eq_reducedColSum_transpose3,
    reducedColSum_add_rows (transpose3 X) hq hi hr v,
    rowLevelSum_eq_colLevelSum_transpose3]
  simp_rw [transpose3_apply]

/-- For $0 < q$, $i < p$, and $2 \le r$, `reducedRowSum X i q` equals the full second-level
row sum $\rho_{i+1}^{(2)}$. -/
theorem reducedRowSum_cols_eq_rowLevelSum {p q r : ℕ} (X : Tensor3 p q r ℝ) {i : ℕ}
    (hq : 0 < q) (hi : i < p) (hr : 2 ≤ r) :
    reducedRowSum X i q = rowLevelSum X ⟨1, hr⟩ ⟨i, hi⟩ := by
  rw [reducedRowSum_eq_reducedColSum_transpose3,
    reducedColSum_rows_eq_colLevelSum (transpose3 X) hq hi hr,
    rowLevelSum_eq_colLevelSum_transpose3]

/-- For columns $j \ge p$, `diagEntry X j = 0`, so `HoldsColIneqC X j t` simplifies to
`reducedColSum X (j + 1) t ≤ reducedColSum X j (t - 1)`. -/
@[grind =]
theorem holdsColIneqC_iff_of_le {p q r : ℕ} {X : Tensor3 p q r ℝ} {j t : ℕ} (hj : p ≤ j) :
    HoldsColIneqC X j t ↔ reducedColSum X (j + 1) t ≤ reducedColSum X j (t - 1) := by
  rw [holdsColIneqC_iff, diagEntry_of_le X hj, zero_add]

end ReducedSumFormulas

/-! ### Exact column and row inequality equivalences and cone characterization -/

section ReducedInequalities

private lemma div_mod_mul_add {a m n : ℕ} (hm : 0 < m) (hn : n < m) :
    (m * a + n) / m = a ∧ (m * a + n) % m = n :=
  ⟨by rw [Nat.mul_add_div hm, Nat.div_eq_zero_iff.mpr (Or.inr hn), Nat.add_zero],
   by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hn]⟩

private def colTailSum {p q r : ℕ} (X : Tensor3 p q r ℝ) (k₀ i₀ j : ℕ) : ℝ :=
  ∑ k : Fin r, ∑ i : Fin p,
    if k.1 < k₀ ∨ (k.1 = k₀ ∧ i₀ ≤ i.1) then if hj : j < q then X k i ⟨j, hj⟩ else 0 else 0

private lemma colTailSum_def {p q r : ℕ} (X : Tensor3 p q r ℝ) (k₀ i₀ j : ℕ) :
    colTailSum X k₀ i₀ j =
      ∑ k : Fin r, ∑ i : Fin p,
        if k.1 < k₀ ∨ (k.1 = k₀ ∧ i₀ ≤ i.1) then
          if hj : j < q then X k i ⟨j, hj⟩ else 0 else 0 := rfl

private lemma matCol_eq_zero_of_mul_le {p q r : ℕ} {X : Tensor3 p q r ℝ}
    (hvan : MatrixColVanish (matCol X)) (u : Fin (p * r)) (j : Fin q)
    (hle : p * r ≤ u.1 + j.1) : matCol X u j = 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ absurd u.isLt (by simp [h0])
  have hr := Nat.div_lt_of_lt_mul u.isLt
  have := Nat.div_add_mod u.1 p
  have : p * r = p * (u.1 / p) + p * (r - u.1 / p) := by rw [← Nat.mul_add]; congr 1; omega
  rw [matCol_apply]
  refine (matrixColVanish_matCol_iff.mp hvan) _ _ j ?_
  simp only [Fin.val_rev]
  rw [show r - (u.1 / p + 1) + 1 = r - u.1 / p by omega]
  omega

private lemma sum_filter_matCol_drop_ub {p q r : ℕ} {X : Tensor3 p q r ℝ}
    (hvan : MatrixColVanish (matCol X)) (P : Fin (p * r) → Prop) [DecidablePred P]
    {j : ℕ} (hj : j < q) :
    (∑ u ∈ Finset.univ.filter (fun u ↦ P u ∧ u.1 + j < p * r), matCol X u ⟨j, hj⟩) =
      ∑ u ∈ Finset.univ.filter P, matCol X u ⟨j, hj⟩ :=
  Finset.sum_subset (fun _ hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hu).2.1⟩) fun u hu hnu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hu hnu
    exact matCol_eq_zero_of_mul_le hvan u ⟨j, hj⟩ (not_lt.mp (hnu hu))

private lemma levelBlockIdx_injective {m r : ℕ} :
    Function.Injective (fun x : Fin r × Fin m ↦ levelBlockIdx x.1 x.2) := by
  rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h
  have hm := Nat.zero_lt_of_lt i₁.isLt
  have hv : m * k₁.rev.1 + i₁.1 = m * k₂.rev.1 + i₂.1 := by
    simpa [val_levelBlockIdx] using congrArg Fin.val h
  have h₁ := div_mod_mul_add (a := k₁.rev.1) hm i₁.isLt
  have h₂ := div_mod_mul_add (a := k₂.rev.1) hm i₂.isLt
  exact Prod.ext (Fin.rev_inj.mp (Fin.ext (by rw [← h₁.1, hv, h₂.1])))
    (Fin.ext (by rw [← h₁.2, hv, h₂.2]))

private lemma le_levelBlockIdx_iff {p r : ℕ} (k₀ k : Fin r) (i₀ i : Fin p) {d : ℕ} (hd : d ≤ 1) :
    (levelBlockIdx k₀ i₀).1 + d ≤ (levelBlockIdx k i).1 ↔
      k.1 < k₀.1 ∨ (k.1 = k₀.1 ∧ i₀.1 + d ≤ i.1) := by
  simp only [val_levelBlockIdx, Fin.val_rev]
  rcases lt_trichotomy k.1 k₀.1 with h | h | h
  · have := Nat.mul_le_mul_left p (show r - (k₀.1 + 1) + 1 ≤ r - (k.1 + 1) by omega)
    rw [Nat.mul_add_one] at this
    have := i₀.isLt
    exact iff_of_true (by omega) (Or.inl h)
  · simp [h, add_assoc]
  · have := Nat.mul_le_mul_left p (show r - (k.1 + 1) + 1 ≤ r - (k₀.1 + 1) by omega)
    rw [Nat.mul_add_one] at this
    have := i.isLt
    exact iff_of_false (by omega) (by omega)

private lemma sum_filter_matCol_levelBlockIdx {p q r : ℕ} (X : Tensor3 p q r ℝ)
    (k₀ : Fin r) (i₀ : Fin p) {j : ℕ} (hj : j < q) {d : ℕ} (hd : d ≤ 1) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin (p * r) ↦ (levelBlockIdx k₀ i₀).1 + d ≤ u.1),
      matCol X u ⟨j, hj⟩) = colTailSum X k₀.1 (i₀.1 + d) j := by
  let P (x : Fin r × Fin p) : Prop := x.1.1 < k₀.1 ∨ (x.1.1 = k₀.1 ∧ i₀.1 + d ≤ x.2.1)
  have hbij : (∑ u ∈ Finset.univ.filter (fun u : Fin (p * r) ↦
        (levelBlockIdx k₀ i₀).1 + d ≤ u.1), matCol X u ⟨j, hj⟩) =
      ∑ x ∈ Finset.univ.filter P, X x.1 x.2 ⟨j, hj⟩ := by
    symm
    refine Finset.sum_bij (fun x _ ↦ levelBlockIdx x.1 x.2)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (le_levelBlockIdx_iff k₀ x.1 i₀ x.2 hd).mpr (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ levelBlockIdx_injective h) (fun u hu ↦ by
        let x : Fin r × Fin p := (Fin.rev ⟨u.1 / p, Nat.div_lt_of_lt_mul u.isLt⟩,
          ⟨u.1 % p, Nat.mod_lt u.1 (Nat.zero_lt_of_lt i₀.isLt)⟩)
        have hx : levelBlockIdx x.1 x.2 = u :=
          Fin.ext (by simp [x, val_levelBlockIdx, Nat.div_add_mod])
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (le_levelBlockIdx_iff k₀ x.1 i₀ x.2 hd).mp (by simpa [hx] using
            (Finset.mem_filter.mp hu).2)⟩, hx⟩)
      fun x _ ↦ (matCol_levelBlockIdx X x.1 x.2 ⟨j, hj⟩).symm
  rw [hbij, Finset.sum_filter, Fintype.sum_prod_type, colTailSum_def]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp [hj]

private lemma satisfiesColIneq_iff_colTailSum {p q r : ℕ} {X : Tensor3 p q r ℝ}
    (h0 : ∀ k i j, 0 ≤ X k i j) (hvan : MatrixColVanish (matCol X)) :
    SatisfiesColIneq X ↔ ∀ (j : ℕ), j + 1 < q → ∀ (k₀ : Fin r) (i₀ : Fin p),
      colTailSum X k₀.1 i₀.1 (j + 1) ≤ colTailSum X k₀.1 (i₀.1 + 1) j := by
  have htail : SatisfiesColIneq X ↔ ∀ (j : ℕ) (hj : j + 1 < q) (a : ℕ),
      (∑ u ∈ Finset.univ.filter (fun u : Fin (p * r) ↦ a ≤ u.1), matCol X u ⟨j + 1, hj⟩) ≤
      ∑ u ∈ Finset.univ.filter (fun u : Fin (p * r) ↦ a + 1 ≤ u.1),
        matCol X u ⟨j, Nat.lt_of_succ_lt hj⟩ := by
    rw [satisfiesColIneq_iff, matrixColIneq_iff]
    refine ⟨fun hc j hj a ↦ ?_, fun ht j hj i h1 h2 ↦ ?_⟩
    · by_cases hlt : a + (j + 1) < p * r ∧ j + 1 < p * r
      · have hci := hc j (lt_min hlt.2 hj) (a + 1) (Nat.succ_pos _) (by omega)
        simp only [Nat.add_assoc, Nat.add_le_add_iff_right] at hci
        rwa [sum_filter_matCol_drop_ub hvan _ hj,
          sum_filter_matCol_drop_ub hvan _ (Nat.lt_of_succ_lt hj)] at hci
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun u hu ↦
          matCol_eq_zero_of_mul_le hvan u ⟨j + 1, hj⟩
            (by have := (Finset.mem_filter.mp hu).2; dsimp; omega)))
          (Finset.sum_nonneg fun _ _ ↦ by rw [matCol_apply]; exact h0 _ _ _)
    · have hj1 := lt_of_lt_of_le hj (Nat.min_le_right _ _)
      have h := ht j hj1 (i - 1)
      rw [← sum_filter_matCol_drop_ub hvan _ hj1,
        ← sum_filter_matCol_drop_ub hvan _ (Nat.lt_of_succ_lt hj1)] at h
      convert h using 2 <;> exact Finset.filter_congr fun u _ ↦ by omega
  rw [htail]
  refine ⟨fun ht j hj k₀ i₀ ↦ ?_, fun h j hj a ↦ ?_⟩
  · have h1 := ht j hj (levelBlockIdx k₀ i₀).1
    rwa [← Nat.add_zero (levelBlockIdx k₀ i₀).1,
      sum_filter_matCol_levelBlockIdx X k₀ i₀ hj (d := 0) zero_le_one, Nat.add_zero,
      sum_filter_matCol_levelBlockIdx X k₀ i₀ (Nat.lt_of_succ_lt hj) (d := 1) le_rfl] at h1
  · by_cases ha : a < p * r
    · have hp : 0 < p := Nat.pos_of_ne_zero fun h0' ↦ by simp [h0'] at ha
      let k₀ := Fin.rev ⟨a / p, Nat.div_lt_of_lt_mul ha⟩
      let i₀ : Fin p := ⟨a % p, Nat.mod_lt a hp⟩
      have heq : (levelBlockIdx k₀ i₀).1 = a := by simp [k₀, i₀, val_levelBlockIdx, Nat.div_add_mod]
      have hL := sum_filter_matCol_levelBlockIdx X k₀ i₀ hj (d := 0) zero_le_one
      have hR := sum_filter_matCol_levelBlockIdx X k₀ i₀ (Nat.lt_of_succ_lt hj) (d := 1) le_rfl
      simp only [Nat.add_zero, heq] at hL hR
      rw [hL, hR]
      exact h j hj k₀ i₀
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun u hu ↦ by
        have := (Finset.mem_filter.mp hu).2; omega))
        (Finset.sum_nonneg fun _ _ ↦ by rw [matCol_apply]; exact h0 _ _ _)

private lemma colTailSum_zero_eq {p q r m : ℕ} (hr : 0 < r) {X : Tensor3 p q r ℝ} (hm_p : m ≤ p)
    (hanti : ∀ (i : Fin p) (j : Fin q),
      X ⟨0, hr⟩ i j = if i.1 + j.1 < m then diagEntry X (i.1 + j.1) else 0)
    (i₀ : ℕ) {j : ℕ} (hj : j < q) :
    colTailSum X 0 i₀ j = ∑ u ∈ Finset.Ico (i₀ + j) m, diagEntry X u := by
  rw [colTailSum_def]
  rw [Finset.sum_eq_single ⟨0, hr⟩
    (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have h1 : (∑ i : Fin p, if (0 : ℕ) < 0 ∨ (0 = 0 ∧ i₀ ≤ i.1) then
        if hj' : j < q then X ⟨0, hr⟩ i ⟨j, hj'⟩ else 0 else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i₀ ≤ i.1), X ⟨0, hr⟩ i ⟨j, hj⟩ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [hj]
  rw [h1]
  exact firstLevel_colTailSum_eq_sum_diagEntry_aux hr hm_p hanti i₀ hj

private lemma colTailSum_succ_eq {p q r m : ℕ} (hr : 0 < r) {X : Tensor3 p q r ℝ} (hm_p : m ≤ p)
    (hanti : ∀ (i : Fin p) (j : Fin q),
      X ⟨0, hr⟩ i j = if i.1 + j.1 < m then diagEntry X (i.1 + j.1) else 0)
    {c : ℕ} (hcr : c + 2 ≤ r) (i₀ : ℕ) {j : ℕ} (hj : j < q) :
    colTailSum X (c + 1) i₀ j =
      (∑ u ∈ Finset.Ico j m, diagEntry X u) +
        (∑ k : Fin c, colLevelSum X ⟨k.1 + 1, by omega⟩ ⟨j, hj⟩) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i₀ ≤ i.1),
          X ⟨c + 1, by omega⟩ i ⟨j, hj⟩ := by
  let G (k : ℕ) : ℝ :=
    if hk : k < r then
      ∑ i : Fin p, if k < c + 1 ∨ (k = c + 1 ∧ i₀ ≤ i.1) then X ⟨k, hk⟩ i ⟨j, hj⟩ else 0
    else 0
  have hG : colTailSum X (c + 1) i₀ j = ∑ k ∈ Finset.range r, G k := by
    rw [colTailSum_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [G, dite_eq_left_of_eq_true (eq_true k.isLt)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hj]
  have hr_split : ∑ k ∈ Finset.range r, G k =
      (∑ k ∈ Finset.range (c + 2), G k) + ∑ k ∈ Finset.range (r - (c + 2)), G (c + 2 + k) := by
    conv_lhs => rw [show r = (c + 2) + (r - (c + 2)) by omega, Finset.sum_range_add]
  have hzero : (∑ k ∈ Finset.range (r - (c + 2)), G (c + 2 + k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only [G]
    split_ifs with hk
    · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)
    · rfl
  rw [hG, hr_split, hzero, add_zero, Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : G 0 = ∑ u ∈ Finset.Ico j m, diagEntry X u := by
    dsimp only [G]
    rw [dite_eq_left_of_eq_true (eq_true hr)]
    have hs0 : (∑ i : Fin p, if (0 : ℕ) < c + 1 ∨ (0 = c + 1 ∧ i₀ ≤ i.1) then
          X ⟨0, hr⟩ i ⟨j, hj⟩ else 0) = ∑ i : Fin p, X ⟨0, hr⟩ i ⟨j, hj⟩ :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (Nat.succ_pos _)) h
    rw [hs0]
    have hfl := firstLevel_colTailSum_eq_sum_diagEntry_aux hr hm_p hanti 0 hj
    simpa using hfl
  have hmid : (∑ k ∈ Finset.range c, G (k + 1)) =
      ∑ k : Fin c, colLevelSum X ⟨k.1 + 1, by omega⟩ ⟨j, hj⟩ := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [G]
    have hk' : k.1 + 1 < r := by omega
    rw [dite_eq_left_of_eq_true (eq_true hk'), colLevelSum_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by omega)) h
  have htop : G (c + 1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i₀ ≤ i.1), X ⟨c + 1, by omega⟩ i ⟨j, hj⟩ := by
    dsimp only [G]
    have hk' : c + 1 < r := by omega
    rw [dite_eq_left_of_eq_true (eq_true hk'), Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [h0, hmid, htop]
  ring

private lemma reducedColSum_pred_eq_of_anti {p q r : ℕ} (X : Tensor3 p q r ℝ)
    {c : ℕ} (hcr : c + 2 ≤ r) (i₀ : Fin p) {j : ℕ} (hj : j < q) :
    reducedColSum X j (c * p + (p - i₀.1) - 1) =
      (∑ k : Fin c, colLevelSum X ⟨k.1 + 1, by omega⟩ ⟨j, hj⟩) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i₀.1 + 1 ≤ i.1),
          X ⟨c + 1, by omega⟩ i ⟨j, hj⟩ := by
  have hp : 0 < p := i₀.pos
  have hi := i₀.isLt
  by_cases hi1 : i₀.1 + 1 < p
  · have hsub : c * p + (p - i₀.1) - 1 = c * p + (p - i₀.1 - 1) := by omega
    rw [hsub, reducedColSum_eq_colLevelSum_add X hp hj (by omega) hcr]
    congr 1
    exact Finset.sum_congr (Finset.filter_congr fun i _ ↦ by omega) fun _ _ ↦ rfl
  · have heq : i₀.1 + 1 = p := by omega
    have hsub : c * p + (p - i₀.1) - 1 = c * p := by omega
    have hfilt0 : Finset.univ.filter (fun i : Fin p ↦ i₀.1 + 1 ≤ i.1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ by have := i.isLt; omega
    rw [hsub, hfilt0, Finset.sum_empty, add_zero]
    rcases c with _ | c'
    · simp
    · rw [show (c' + 1) * p = c' * p + p by ring,
        reducedColSum_eq_colLevelSum_add X hp hj le_rfl (by omega),
        Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ rfl) ?_
      rw [colLevelSum_apply]
      have hfull : Finset.univ.filter (fun i : Fin p ↦ p - p ≤ i.1) = Finset.univ :=
        Finset.filter_eq_self.mpr fun _ _ ↦ by omega
      rw [hfull]
      rfl

private lemma sum_Ico_diagEntry_split {p q r m : ℕ} (hr : 0 < r) {X : Tensor3 p q r ℝ}
    (hanti : ∀ (i : Fin p) (j : Fin q),
      X ⟨0, hr⟩ i j = if i.1 + j.1 < m then diagEntry X (i.1 + j.1) else 0)
    (j : ℕ) :
    (∑ u ∈ Finset.Ico j m, diagEntry X u) =
      diagEntry X j + ∑ u ∈ Finset.Ico (j + 1) m, diagEntry X u := by
  by_cases hjm : j < m
  · rw [Finset.sum_eq_sum_Ico_succ_bot hjm]
  · have h1 : Finset.Ico j m = ∅ := Finset.Ico_eq_empty_of_le (not_lt.mp hjm)
    have h2 : Finset.Ico (j + 1) m = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have hd : diagEntry X j = 0 := by
      rw [diagEntry_def]
      split_ifs with h
      · rw [hanti ⟨0, Nat.zero_lt_of_lt h.2.1⟩ ⟨j, h.2.2⟩]
        exact ite_eq_right_iff.mpr fun hlt ↦ by dsimp at hlt; omega
      · rfl
    simp [h1, h2, hd]

private lemma satisfiesColIneq_iff_holdsColIneqC_of_anti {p q r m : ℕ} (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (h0 : ∀ k i j, 0 ≤ X k i j) (hvan : MatrixColVanish (matCol X))
    (hm_p : m ≤ p)
    (hanti : ∀ (i : Fin p) (j : Fin q),
      X ⟨0, hr⟩ i j = if i.1 + j.1 < m then diagEntry X (i.1 + j.1) else 0) :
    SatisfiesColIneq X ↔
      ∀ (j : ℕ), j + 1 < q → ∀ (t : ℕ), 1 ≤ t → t ≤ p * (r - 1) → HoldsColIneqC X j t := by
  rw [satisfiesColIneq_iff_colTailSum h0 hvan]
  have hstep (j : ℕ) (hj : j + 1 < q) {c : ℕ} (hcr : c + 2 ≤ r) (i₀ : Fin p) :
      colTailSum X (c + 1) i₀.1 (j + 1) ≤ colTailSum X (c + 1) (i₀.1 + 1) j ↔
        HoldsColIneqC X j (c * p + (p - i₀.1)) := by
    have hp : 0 < p := i₀.pos
    have hj0 : j < q := Nat.lt_of_succ_lt hj
    have hL : colTailSum X (c + 1) i₀.1 (j + 1) =
        (∑ u ∈ Finset.Ico (j + 1) m, diagEntry X u) +
          reducedColSum X (j + 1) (c * p + (p - i₀.1)) := by
      rw [colTailSum_succ_eq hr hm_p hanti hcr i₀.1 hj,
        reducedColSum_eq_colLevelSum_add X hp hj (by omega) hcr, add_assoc]
      congr 1; congr 1
      exact Finset.sum_congr (Finset.filter_congr fun _ _ ↦ by omega) fun _ _ ↦ rfl
    have hR : colTailSum X (c + 1) (i₀.1 + 1) j =
        (∑ u ∈ Finset.Ico (j + 1) m, diagEntry X u) +
          (diagEntry X j + reducedColSum X j (c * p + (p - i₀.1) - 1)) := by
      rw [colTailSum_succ_eq hr hm_p hanti hcr (i₀.1 + 1) hj0,
        sum_Ico_diagEntry_split hr hanti j,
        reducedColSum_pred_eq_of_anti X hcr i₀ hj0]
      ring
    rw [hL, hR, add_le_add_iff_left, holdsColIneqC_iff]
  refine ⟨fun h j hj t ht1 htr ↦ ?_, fun h j hj k₀ i₀ ↦ ?_⟩
  · have hp : 0 < p := by
      by_contra h0'; have : p = 0 := by omega
      simp [this] at htr; omega
    obtain ⟨ht, hd1, hdp, hcr⟩ := div_add_one_mod_spec hp ht1 htr
    let c := (t - 1) / p
    let d := (t - 1) % p + 1
    let k₀ : Fin r := ⟨c + 1, by omega⟩
    let i₀ : Fin p := ⟨p - d, by omega⟩
    have hcpd : c * p + (p - i₀.1) = t := by
      dsimp [i₀]
      rw [Nat.sub_sub_self hdp, ← ht]
    exact hcpd ▸ (hstep j hj hcr i₀).mp (h j hj k₀ i₀)
  · rcases hk0 : k₀.1 with _ | c
    · rw [colTailSum_zero_eq hr hm_p hanti i₀.1 hj,
        colTailSum_zero_eq hr hm_p hanti (i₀.1 + 1) (Nat.lt_of_succ_lt hj),
        show i₀.1 + (j + 1) = i₀.1 + 1 + j by omega]
    · have hcr : c + 2 ≤ r := by have := k₀.isLt; omega
      have hp : 0 < p := i₀.pos
      have ht1 : 1 ≤ c * p + (p - i₀.1) := by
        have := i₀.isLt
        omega
      have htr : c * p + (p - i₀.1) ≤ p * (r - 1) := by
        calc c * p + (p - i₀.1) ≤ c * p + p := by omega
          _ = (c + 1) * p := (Nat.add_one_mul c p).symm
          _ ≤ (r - 1) * p := Nat.mul_le_mul_right p (by omega)
          _ = p * (r - 1) := mul_comm _ _
      rw [hstep j hj hcr i₀]
      exact h j hj (c * p + (p - i₀.1)) ht1 htr

/-- **Exact equivalence for column inequalities (`subsec:column-ineq`, `ecua:desigualdad Cjt`)**:
under `p ≤ q`, `0 < r`, nonnegativity, vanishing, and first-level anti-diagonal constancy,
`SatisfiesColIneq X` holds iff `HoldsColIneqC X j t` holds for all `j + 1 < q` and
`1 ≤ t ≤ p * (r - 1)`. -/
theorem satisfiesColIneq_iff_holdsColIneqC {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (h0 : ∀ k i j, 0 ≤ X k i j) (hvan : SatisfiesVanishing X)
    (hanti : IsAntiDiagConstMatrix (X ⟨0, hr⟩)) :
    SatisfiesColIneq X ↔
      ∀ (j : ℕ), j + 1 < q → ∀ (t : ℕ), 1 ≤ t → t ≤ p * (r - 1) → HoldsColIneqC X j t :=
  satisfiesColIneq_iff_holdsColIneqC_of_anti hr h0 (satisfiesVanishing_iff.mp hvan).1 le_rfl
    fun i j ↦ firstLevel_apply_eq_diagEntry_of_isAntiDiagConst hpq hr hanti i j.isLt

/-- Split version of `satisfiesColIneq_iff_holdsColIneqC` separating columns `j < p` (`C(j+1, t)`)
from columns `p ≤ j` (`reducedColSum X (j + 1) t ≤ reducedColSum X j (t - 1)`). -/
theorem satisfiesColIneq_iff_holdsColIneqC_split {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (h0 : ∀ k i j, 0 ≤ X k i j) (hvan : SatisfiesVanishing X)
    (hanti : IsAntiDiagConstMatrix (X ⟨0, hr⟩)) :
    SatisfiesColIneq X ↔
      (∀ (j : ℕ), j < p → j + 1 < q → ∀ (t : ℕ), 1 ≤ t → t ≤ p * (r - 1) →
          HoldsColIneqC X j t) ∧
      (∀ (j : ℕ), p ≤ j → j + 1 < q → ∀ (t : ℕ), 1 ≤ t → t ≤ p * (r - 1) →
          reducedColSum X (j + 1) t ≤ reducedColSum X j (t - 1)) := by
  rw [satisfiesColIneq_iff_holdsColIneqC hpq hr h0 hvan hanti]
  refine ⟨fun h ↦ ⟨fun j _ hjq t ht1 htr ↦ h j hjq t ht1 htr,
      fun j hjp hjq t ht1 htr ↦ (holdsColIneqC_iff_of_le hjp).mp (h j hjq t ht1 htr)⟩,
    fun ⟨h1, h2⟩ j hjq t ht1 htr ↦ ?_⟩
  by_cases hjp : j < p
  · exact h1 j hjp hjq t ht1 htr
  · exact (holdsColIneqC_iff_of_le (not_lt.mp hjp)).mpr (h2 j (not_lt.mp hjp) hjq t ht1 htr)

/-- Every `X ∈ crCone p q r` (with `p ≤ q`, `0 < r`) satisfies `HoldsColIneqC X j t` for all
`j + 1 < q` and `1 ≤ t ≤ p * (r - 1)`. -/
theorem holdsColIneqC_of_mem_crCone {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hX : X ∈ crCone p q r) {j t : ℕ} (hj : j + 1 < q)
    (ht1 : 1 ≤ t) (htr : t ≤ p * (r - 1)) : HoldsColIneqC X j t := by
  have hanti := firstLevel_isAntiDiagConst_of_le hpq hr hX
  rcases mem_crCone_iff.mp hX with ⟨h0, hvan, hc, _⟩
  exact ((satisfiesColIneq_iff_holdsColIneqC hpq hr h0 hvan hanti).mp hc) j hj t ht1 htr

/-- **Exact equivalence for row inequalities (`subsec:row-ineq`, `ecua:desigualdad Ris`)**:
under `p ≤ q`, `0 < r`, nonnegativity, vanishing, and first-level anti-diagonal constancy,
`SatisfiesRowIneq X` holds iff `HoldsRowIneqR X i s` holds for all `i + 1 < p` and
`1 ≤ s ≤ q * (r - 1)`. -/
theorem satisfiesRowIneq_iff_holdsRowIneqR {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (h0 : ∀ k i j, 0 ≤ X k i j) (hvan : SatisfiesVanishing X)
    (hanti : IsAntiDiagConstMatrix (X ⟨0, hr⟩)) :
    SatisfiesRowIneq X ↔
      ∀ (i : ℕ), i + 1 < p → ∀ (s : ℕ), 1 ≤ s → s ≤ q * (r - 1) → HoldsRowIneqR X i s := by
  have hvanT : MatrixColVanish (matCol (transpose3 X)) := by
    rw [← transpose_matRow]
    exact matrixRowVanish_iff_colVanish_transpose.mp (satisfiesVanishing_iff.mp hvan).2
  have hantiT : ∀ (j : Fin q) (i : Fin p),
      (transpose3 X) ⟨0, hr⟩ j i =
        if j.1 + i.1 < p then diagEntry (transpose3 X) (j.1 + i.1) else 0 := by
    intro j i
    rw [transpose3_apply, firstLevel_apply_eq_diagEntry_of_isAntiDiagConst hpq hr hanti i j.isLt,
      diagEntry_transpose3_eq hr hanti]
    simp [add_comm]
  rw [satisfiesRowIneq_iff_colIneq_transpose3]
  have heq := satisfiesColIneq_iff_holdsColIneqC_of_anti hr
    (fun k j i ↦ by rw [transpose3_apply]; exact h0 k i j) hvanT hpq hantiT
  rw [heq]
  refine forall₂_congr fun i _ ↦ forall₃_congr fun s _ _ ↦ ?_
  rw [holdsColIneqC_iff, holdsRowIneqR_iff, reducedRowSum_eq_reducedColSum_transpose3,
    reducedRowSum_eq_reducedColSum_transpose3, diagEntry_transpose3_eq hr hanti]

/-- Every `X ∈ crCone p q r` (with `p ≤ q`, `0 < r`) satisfies `HoldsRowIneqR X i s` for all
`i + 1 < p` and `1 ≤ s ≤ q * (r - 1)`. -/
theorem holdsRowIneqR_of_mem_crCone {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r)
    {X : Tensor3 p q r ℝ} (hX : X ∈ crCone p q r) {i s : ℕ} (hi : i + 1 < p)
    (hs1 : 1 ≤ s) (hsr : s ≤ q * (r - 1)) : HoldsRowIneqR X i s := by
  have hanti := firstLevel_isAntiDiagConst_of_le hpq hr hX
  rcases mem_crCone_iff.mp hX with ⟨h0, hvan, _, hrow⟩
  exact ((satisfiesRowIneq_iff_holdsRowIneqR hpq hr h0 hvan hanti).mp hrow) i hi s hs1 hsr

/-- **Reduced characterization of `crCone p q r`**: when `p ≤ q` and `0 < r`, `X ∈ crCone p q r`
iff `X` is entrywise nonnegative, satisfies vanishing, has anti-diagonal constant first level
`X ⟨0, hr⟩`, satisfies all reduced column inequalities `HoldsColIneqC X j t`, and satisfies all
reduced row inequalities `HoldsRowIneqR X i s`. -/
theorem mem_crCone_iff_reduced {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r) {X : Tensor3 p q r ℝ} :
    X ∈ crCone p q r ↔
      (∀ k i j, 0 ≤ X k i j) ∧ SatisfiesVanishing X ∧ IsAntiDiagConstMatrix (X ⟨0, hr⟩) ∧
        (∀ (j : ℕ), j + 1 < q → ∀ (t : ℕ), 1 ≤ t → t ≤ p * (r - 1) → HoldsColIneqC X j t) ∧
        (∀ (i : ℕ), i + 1 < p → ∀ (s : ℕ), 1 ≤ s → s ≤ q * (r - 1) → HoldsRowIneqR X i s) := by
  refine ⟨fun hX ↦ ?_, fun ⟨h0, hvan, hanti, hc, hrow⟩ ↦ ?_⟩
  · have hanti := firstLevel_isAntiDiagConst_of_le hpq hr hX
    rcases mem_crCone_iff.mp hX with ⟨h0, hvan, hc, hrow⟩
    exact ⟨h0, hvan, hanti,
      (satisfiesColIneq_iff_holdsColIneqC hpq hr h0 hvan hanti).mp hc,
      (satisfiesRowIneq_iff_holdsRowIneqR hpq hr h0 hvan hanti).mp hrow⟩
  · exact mem_crCone_iff.mpr ⟨h0, hvan,
      (satisfiesColIneq_iff_holdsColIneqC hpq hr h0 hvan hanti).mpr hc,
      (satisfiesRowIneq_iff_holdsRowIneqR hpq hr h0 hvan hanti).mpr hrow⟩

/-- Split form of `mem_crCone_iff_reduced` separating column inequalities for `j < p` from
`p ≤ j`. -/
theorem mem_crCone_iff_reduced_split {p q r : ℕ} (hpq : p ≤ q) (hr : 0 < r) {X : Tensor3 p q r ℝ} :
    X ∈ crCone p q r ↔
      (∀ k i j, 0 ≤ X k i j) ∧ SatisfiesVanishing X ∧ IsAntiDiagConstMatrix (X ⟨0, hr⟩) ∧
        (∀ (j : ℕ), j < p → j + 1 < q → ∀ (t : ℕ), 1 ≤ t → t ≤ p * (r - 1) →
          HoldsColIneqC X j t) ∧
        (∀ (j : ℕ), p ≤ j → j + 1 < q → ∀ (t : ℕ), 1 ≤ t → t ≤ p * (r - 1) →
          reducedColSum X (j + 1) t ≤ reducedColSum X j (t - 1)) ∧
        (∀ (i : ℕ), i + 1 < p → ∀ (s : ℕ), 1 ≤ s → s ≤ q * (r - 1) →
          HoldsRowIneqR X i s) := by
  rw [mem_crCone_iff_reduced hpq hr]
  refine ⟨fun ⟨h0, hvan, hanti, hc, hrow⟩ ↦ ⟨h0, hvan, hanti,
      fun j _ hjq t ht1 htr ↦ hc j hjq t ht1 htr,
      fun j hjp hjq t ht1 htr ↦ (holdsColIneqC_iff_of_le hjp).mp (hc j hjq t ht1 htr), hrow⟩,
    fun ⟨h0, hvan, hanti, hc1, hc2, hrow⟩ ↦ ⟨h0, hvan, hanti, fun j hjq t ht1 htr ↦ ?_, hrow⟩⟩
  by_cases hjp : j < p
  · exact hc1 j hjp hjq t ht1 htr
  · exact (holdsColIneqC_iff_of_le (not_lt.mp hjp)).mpr (hc2 j (not_lt.mp hjp) hjq t ht1 htr)

end ReducedInequalities

/-! ### Concrete examples (`ejem:col ineq-figura 1`, `ejem:row ineq-figura 2`) -/

section Examples

/-- Vanishing entries displayed in Table 1 (`tabla:ejemplo de elemento en CR`) for
$(p, q, r) = (4, 11, 3)$. -/
theorem table1_vanishing_4_11_3 {X : Tensor3 4 11 3 ℝ} (hX : X ∈ crCone 4 11 3) :
    (∀ (i : Fin 4) (j : Fin 11), 4 ≤ i.1 + j.1 → X 0 i j = 0) ∧
      (∀ (i : Fin 4) (j : Fin 11), 8 ≤ i.1 + j.1 → X 1 i j = 0) ∧
      X 2 2 10 = 0 ∧ X 2 3 9 = 0 ∧ X 2 3 10 = 0 := by
  have hv := (satisfiesVanishing_iff_entries.mp (mem_crCone_iff.mp hX).2.1).1
  refine ⟨fun i j hij ↦ hv 0 i j (by dsimp; omega),
    fun i j hij ↦ hv 1 i j (by dsimp; omega),
    hv 2 2 10 (by decide), hv 2 3 9 (by decide), hv 2 3 10 (by decide)⟩

/-- Explicit evaluation of $S_{4,6}^c$ for $(p, q, r) = (4, 11, 3)$ (`subsec:column-ineq`). -/
theorem exampleReducedColSum_4_11_3 (X : Tensor3 4 11 3 ℝ) :
    reducedColSum X 3 6 = colLevelSum X 1 3 + X 2 3 3 + X 2 2 3 := by
  have h := reducedColSum_eq_colLevelSum_add X (j := 3) (c := 1) (d := 2)
    (by decide) (by decide) (by decide) (by decide)
  rw [show 1 * 4 + 2 = 6 by decide] at h
  rw [h]
  simp only [Fin.sum_univ_one, Fin.val_zero]
  have hset : Finset.univ.filter (fun i : Fin 4 ↦ 4 - 2 ≤ i.1) = {2, 3} := by
    ext i; fin_cases i <;> simp
  rw [hset, Finset.sum_pair (by decide)]
  change colLevelSum X 1 3 + (X 2 2 3 + X 2 3 3) = _
  ring

/-- Concrete check of $\mathrm{C}(2, 1)$ for $(p, q, r) = (4, 11, 3)$ (`ejem:col ineq-figura 1`). -/
theorem holdsColIneqC_ex_2_1 (X : Tensor3 4 11 3 ℝ) :
    HoldsColIneqC X 1 1 ↔ X 1 3 2 ≤ X 0 0 1 := by
  rw [holdsColIneqC_iff, reducedColSum_zero, add_zero,
    diagEntry_of_lt X (by decide) (by decide) (by decide),
    reducedColSum_of_le_rows X (by decide) (by decide) (by decide) (by decide)]
  have hset : Finset.univ.filter (fun i : Fin 4 ↦ 4 - 1 ≤ i.1) = {3} := by
    ext i; fin_cases i <;> simp
  rw [hset, Finset.sum_singleton]
  rfl

/-- Concrete check of $\mathrm{C}(4, 6)$ for $(p, q, r) = (4, 11, 3)$ (`ejem:col ineq-figura 1`). -/
theorem holdsColIneqC_ex_4_6 (X : Tensor3 4 11 3 ℝ) :
    HoldsColIneqC X 3 6 ↔
      colLevelSum X 1 4 + X 2 3 4 + X 2 2 4 ≤ X 0 0 3 + colLevelSum X 1 3 + X 2 3 3 := by
  rw [holdsColIneqC_iff, diagEntry_of_lt X (by decide) (by decide) (by decide)]
  have hL : reducedColSum X 4 6 = colLevelSum X 1 4 + X 2 3 4 + X 2 2 4 := by
    have h := reducedColSum_eq_colLevelSum_add X (j := 4) (c := 1) (d := 2)
      (by decide) (by decide) (by decide) (by decide)
    rw [show 1 * 4 + 2 = 6 by decide] at h
    rw [h]
    simp only [Fin.sum_univ_one, Fin.val_zero]
    have hset : Finset.univ.filter (fun i : Fin 4 ↦ 4 - 2 ≤ i.1) = {2, 3} := by
      ext i; fin_cases i <;> simp
    rw [hset, Finset.sum_pair (by decide)]
    change colLevelSum X 1 4 + (X 2 2 4 + X 2 3 4) = _
    ring
  have hR : reducedColSum X 3 5 = colLevelSum X 1 3 + X 2 3 3 := by
    have h := reducedColSum_eq_colLevelSum_add X (j := 3) (c := 1) (d := 1)
      (by decide) (by decide) (by decide) (by decide)
    rw [show 1 * 4 + 1 = 5 by decide] at h
    rw [h]
    simp only [Fin.sum_univ_one, Fin.val_zero]
    have hset : Finset.univ.filter (fun i : Fin 4 ↦ 4 - 1 ≤ i.1) = {3} := by
      ext i; fin_cases i <;> simp
    rw [hset, Finset.sum_singleton]
    rfl
  rw [hL, show (6 - 1 : ℕ) = 5 by decide, hR]
  change _ ≤ X 0 0 3 + (colLevelSum X 1 3 + X 2 3 3) ↔ _
  constructor <;> intro h <;> linarith

/-- Vanishing entries displayed in Table 2 (`tabla:ejemplo X-row de elemento en CR`) for
$(p, q, r) = (3, 8, 3)$. -/
theorem table2_vanishing_3_8_3 {X : Tensor3 3 8 3 ℝ} (hX : X ∈ crCone 3 8 3) :
    (∀ (i : Fin 3) (j : Fin 8), 3 ≤ i.1 + j.1 → X 0 i j = 0) ∧
      (∀ (i : Fin 3) (j : Fin 8), 6 ≤ i.1 + j.1 → X 1 i j = 0) ∧
      X 2 2 7 = 0 := by
  have hv := (satisfiesVanishing_iff_entries.mp (mem_crCone_iff.mp hX).2.1).1
  refine ⟨fun i j hij ↦ hv 0 i j (by dsimp; omega),
    fun i j hij ↦ hv 1 i j (by dsimp; omega),
    hv 2 2 7 (by decide)⟩

/-- Explicit evaluation of $S_{2,11}^r$ for $(p, q, r) = (3, 8, 3)$ (`subsec:row-ineq`). -/
theorem exampleReducedRowSum_3_8_3 (X : Tensor3 3 8 3 ℝ) :
    reducedRowSum X 1 11 = rowLevelSum X 1 1 + X 2 1 7 + X 2 1 6 + X 2 1 5 := by
  have h := reducedRowSum_eq_rowLevelSum_add X (i := 1) (e := 1) (f := 3)
    (by decide) (by decide) (by decide) (by decide)
  rw [show 1 * 8 + 3 = 11 by decide] at h
  rw [h]
  simp only [Fin.sum_univ_one, Fin.val_zero]
  have hset : Finset.univ.filter (fun j : Fin 8 ↦ 8 - 3 ≤ j.1) = {5, 6, 7} := by
    ext j; fin_cases j <;> simp
  rw [hset, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  change rowLevelSum X 1 1 + (X 2 1 5 + (X 2 1 6 + X 2 1 7)) = _
  ring

/-- Concrete check of $\mathrm{R}(2, 1)$ for $(p, q, r) = (3, 8, 3)$ (`ejem:row ineq-figura 2`). -/
theorem holdsRowIneqR_ex_2_1 (X : Tensor3 3 8 3 ℝ) :
    HoldsRowIneqR X 1 1 ↔ X 1 2 7 ≤ X 0 0 1 := by
  rw [holdsRowIneqR_iff, reducedRowSum_zero, add_zero,
    diagEntry_of_lt X (by decide) (by decide) (by decide),
    reducedRowSum_of_le_cols X (by decide) (by decide) (by decide) (by decide)]
  have hset : Finset.univ.filter (fun j : Fin 8 ↦ 8 - 1 ≤ j.1) = {7} := by
    ext j; fin_cases j <;> simp
  rw [hset, Finset.sum_singleton]
  rfl

/-- Concrete check of $\mathrm{R}(1, 8)$ for $(p, q, r) = (3, 8, 3)$ (`ejem:row ineq-figura 2`). -/
theorem holdsRowIneqR_ex_1_8 (X : Tensor3 3 8 3 ℝ) :
    HoldsRowIneqR X 0 8 ↔
      rowLevelSum X 1 1 ≤
        X 0 0 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin 8 ↦ 1 ≤ j.1), X 1 0 j := by
  rw [holdsRowIneqR_iff, diagEntry_of_lt X (by decide) (by decide) (by decide),
    reducedRowSum_cols_eq_rowLevelSum X (by decide) (by decide) (by decide),
    show (8 - 1 : ℕ) = 7 by decide,
    reducedRowSum_of_le_cols X (by decide) (by decide) (by decide) (by decide)]
  rfl

/-- Concrete check of $\mathrm{R}(2, 11)$ for $(p, q, r) = (3, 8, 3)$ (`ejem:row ineq-figura 2`). -/
theorem holdsRowIneqR_ex_2_11 (X : Tensor3 3 8 3 ℝ) :
    HoldsRowIneqR X 1 11 ↔
      rowLevelSum X 1 2 + X 2 2 7 + X 2 2 6 + X 2 2 5 ≤
        X 0 0 1 + rowLevelSum X 1 1 + X 2 1 7 + X 2 1 6 := by
  rw [holdsRowIneqR_iff, diagEntry_of_lt X (by decide) (by decide) (by decide)]
  have hL : reducedRowSum X 2 11 = rowLevelSum X 1 2 + X 2 2 7 + X 2 2 6 + X 2 2 5 := by
    have h := reducedRowSum_eq_rowLevelSum_add X (i := 2) (e := 1) (f := 3)
      (by decide) (by decide) (by decide) (by decide)
    rw [show 1 * 8 + 3 = 11 by decide] at h
    rw [h]
    simp only [Fin.sum_univ_one, Fin.val_zero]
    have hset : Finset.univ.filter (fun j : Fin 8 ↦ 8 - 3 ≤ j.1) = {5, 6, 7} := by
      ext j; fin_cases j <;> simp
    rw [hset, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    change rowLevelSum X 1 2 + (X 2 2 5 + (X 2 2 6 + X 2 2 7)) = _
    ring
  have hR : reducedRowSum X 1 10 = rowLevelSum X 1 1 + X 2 1 7 + X 2 1 6 := by
    have h := reducedRowSum_eq_rowLevelSum_add X (i := 1) (e := 1) (f := 2)
      (by decide) (by decide) (by decide) (by decide)
    rw [show 1 * 8 + 2 = 10 by decide] at h
    rw [h]
    simp only [Fin.sum_univ_one, Fin.val_zero]
    have hset : Finset.univ.filter (fun j : Fin 8 ↦ 8 - 2 ≤ j.1) = {6, 7} := by
      ext j; fin_cases j <;> simp
    rw [hset, Finset.sum_pair (by decide)]
    change rowLevelSum X 1 1 + (X 2 1 6 + X 2 1 7) = _
    ring
  rw [hL, show (11 - 1 : ℕ) = 10 by decide, hR]
  change _ ≤ X 0 0 1 + (rowLevelSum X 1 1 + X 2 1 7 + X 2 1 6) ↔ _
  constructor <;> intro h <;> linarith

end Examples

end Papers.arxiv_2510_16278
