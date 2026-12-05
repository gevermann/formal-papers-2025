module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayantu Guteta Fite, Hunduma Legesse Geleta,
   "Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a
   simply connected bounded Domain", arXiv:2503.08105, https://arxiv.org/abs/2503.08105.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08105.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Wilmshurst's Harmonic Polynomial Zero Bound for `arXiv:2503.08105`

This module formalizes Wilmshurst's upper bound on the zeros of complex-valued harmonic polynomials
under standard Lean axioms, together with its multiplicity refinement, conjugation symmetry and
decomposition invariance of harmonic vanishing order, the equal-degree infinite-zero phenomenon,
and the Bshouty–Hengartner–Suez $n = 2$ sharpness witness, corresponding to Section 2 of Ayantu
Guteta Fite and Hunduma Legesse Geleta, *Boundary values and zeros of Harmonic Product of
Complex-valued Harmonic Functions in a simply connected bounded Domain* (`arXiv:2503.08105v1`).

## Main declarations

* `Papers.«arxiv-2503.08105».conj_evalHarmonicPoly`: complex conjugation swaps the analytic and
  co-analytic components of `evalHarmonicPoly`.
* `Papers.«arxiv-2503.08105».wilmshurst_zeros_finite`: finiteness of the zero set of
  `evalHarmonicPoly h g` when `h.degree = n` and `g.degree < n`.
* `Papers.«arxiv-2503.08105».wilmshurst_ncard_zeros_le`: Wilmshurst's upper bound
  `{z : ℂ | evalHarmonicPoly h g z = 0}.ncard ≤ n ^ 2` when `h.degree = n` and `g.degree < n`.
* `Papers.«arxiv-2503.08105».wilmshurst_ncard_zeros_le_of_degree_eq`: explicit two-degree form
  for `h.degree = n`, `g.degree = m`, and `m < n`.
* `Papers.«arxiv-2503.08105».wilmshurst_ncard_zeros_le_of_lt_degree_right`: co-analytic dominant
  form for `g.degree = n` and `h.degree < n`.
* `Papers.«arxiv-2503.08105».harmonicPolyZeroOrder`: algebraic vanishing order of
  `evalHarmonicPoly h g` at `z₀ ∈ ℂ`, together with `harmonicPolyZeroOrder_def`,
  `harmonicPolyZeroOrder_eq_zero_of_ne_zero`, `harmonicPolyZeroOrder_swap`,
  `harmonicPolyZeroOrder_eq_of_evalHarmonicPoly_eq`, and `one_le_harmonicPolyZeroOrder`.
* `Papers.«arxiv-2503.08105».wilmshurst_sum_zeroOrder_le`,
  `Papers.«arxiv-2503.08105».wilmshurst_sum_zeroOrder_le_of_lt_degree_right`:
  multiplicity-counted Wilmshurst bounds bounding the sum of `harmonicPolyZeroOrder h g z` over all
  zeros by `n ^ 2` in both analytic-dominant and co-analytic-dominant regimes.
* `Papers.«arxiv-2503.08105».exists_equal_degree_harmonicPoly_infinite_zeros`: equal-degree
  counterexample (`h.degree = g.degree = n`, `1 ≤ n`) with infinitely many zeros on the real axis.
* `Papers.«arxiv-2503.08105».wilmshurst_sharp_deg_two`: explicit `n = 2` sharpness witness
  `z ^ 2 + 2 * conj z` attaining `4 = 2 ^ 2` distinct zeros in `ℂ`.

## Source correspondence

* Section 2, Theorem 2.4 (`First_article_tex-Ayantu.tex`, lines 192–195; Wilmshurst 1998):
  `wilmshurst_zeros_finite`, `wilmshurst_ncard_zeros_le`,
  `wilmshurst_ncard_zeros_le_of_degree_eq`, `wilmshurst_ncard_zeros_le_of_lt_degree_right`,
  `wilmshurst_sum_zeroOrder_le`, `wilmshurst_sum_zeroOrder_le_of_lt_degree_right`,
  `exists_equal_degree_harmonicPoly_infinite_zeros`.
* Section 2, discussion immediately following Theorem 2.4 (`First_article_tex-Ayantu.tex`,
  line 196; Bshouty–Hengartner–Suez 1995): `wilmshurst_sharp_deg_two`.
-/

public section

namespace Papers.arxiv_2503_08105

open Complex Finset Matrix Polynomial Set
open scoped ComplexConjugate

/-! ### Section 1: Base case (`g.degree ≤ 0`) and Sylvester resultant matrix (`1 ≤ m < n`) -/

/-- Complex conjugation relates `evalHarmonicPoly h g z` and `evalHarmonicPoly g h z`. -/
theorem conj_evalHarmonicPoly (h g : Polynomial ℂ) (z : ℂ) :
    starRingEnd ℂ (evalHarmonicPoly h g z) = evalHarmonicPoly g h z := by
  rw [evalHarmonicPoly_apply, evalHarmonicPoly_apply, map_add, conj_conj, add_comm]

/-- When `g.degree ≤ 0`, `g` is constant and `evalHarmonicPoly h g` coincides with evaluation of
the analytic polynomial `h + C (conj (g.eval 0))`. -/
private lemma evalHarmonicPoly_eq_eval_add_C_of_degree_le_zero {h g : Polynomial ℂ}
    (hg : g.degree ≤ 0) (z : ℂ) :
    evalHarmonicPoly h g z = (h + Polynomial.C (starRingEnd ℂ (g.eval 0))).eval z := by
  have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_degree_le_zero hg
  rw [evalHarmonicPoly_apply, hgC, eval_add, eval_C, eval_C, eval_C]

/-- Base case of Wilmshurst's bound when `g.degree ≤ 0` and `h.degree = n`: the zero set of
`evalHarmonicPoly h g` is finite of cardinality at most `n` (and hence at most `n ^ 2`). -/
private lemma wilmshurst_base_of_degree_le_zero {h g : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hg : g.degree ≤ 0) (hmn : g.degree < (n : WithBot ℕ)) :
    {z : ℂ | evalHarmonicPoly h g z = 0}.Finite ∧
      {z : ℂ | evalHarmonicPoly h g z = 0}.ncard ≤ n := by
  let P : Polynomial ℂ := h + Polynomial.C (starRingEnd ℂ (g.eval 0))
  have hset : {z : ℂ | evalHarmonicPoly h g z = 0} = {z : ℂ | P.eval z = 0} := by
    ext z; simp only [Set.mem_ofPred_eq, evalHarmonicPoly_eq_eval_add_C_of_degree_le_zero hg, P]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hg_zero : g = 0 := by
      apply Polynomial.degree_eq_bot.mp
      rcases eq_or_ne g 0 with rfl | hg_ne
      · exact Polynomial.degree_zero
      · exact (not_lt_of_ge (Polynomial.zero_le_degree_iff.mpr hg_ne) hmn).elim
    have hhC : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_degree_eq_zero hh
    have hh_ne : h ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.degree_zero] at hh; exact WithBot.bot_ne_coe hh
    have ha0 : h.coeff 0 ≠ 0 := fun hc0 ↦ hh_ne (by rw [hhC, hc0, map_zero])
    have hempty : {z : ℂ | evalHarmonicPoly h g z = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [evalHarmonicPoly_apply, hg_zero, eval_zero, map_zero, add_zero, hhC, eval_C]
      exact ha0
    rw [hempty]; exact ⟨finite_empty, by simp⟩
  · have hdegP : P.degree = (n : WithBot ℕ) := by
      dsimp only [P]; rw [Polynomial.degree_add_C (hh ▸ WithBot.coe_lt_coe.mpr hn_pos)]; exact hh
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.degree_zero] at hdegP; exact WithBot.bot_ne_coe hdegP
    have hnatP : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hdegP
    have hfin : {z : ℂ | P.eval z = 0}.Finite := Polynomial.finite_setOfPred_isRoot hP_ne
    have hsub : {z : ℂ | P.eval z = 0} ⊆ (P.roots.toFinset : Set ℂ) := fun z hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      exact hz
    have hcard : {z : ℂ | P.eval z = 0}.ncard ≤ n := calc
      {z : ℂ | P.eval z = 0}.ncard ≤ ((P.roots.toFinset : Finset ℂ) : Set ℂ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = P.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = n := hnatP
    rw [hset]; exact ⟨hfin, hcard⟩

/-- Generic evaluation of a shifted polynomial row `(c ↦ if c = d + r then P₀ else if r ≤ c < d + r
then P(d + r - c) else 0)` against the descending power vector `c ↦ w ^ (M - 1 - c)`. -/
private lemma shifted_row_dot_powers {M r d : ℕ} (hrd : d + r < M) (P₀ : ℂ) (P : ℕ → ℂ) (w : ℂ) :
    (∑ c : Fin M,
      (if c.val = d + r then P₀
        else if r ≤ c.val ∧ c.val < d + r then P (d + r - c.val) else 0) *
        w ^ (M - 1 - c.val)) =
      w ^ (M - 1 - (d + r)) * (P₀ + ∑ k ∈ Finset.Icc 1 d, P k * w ^ k) := by
  let S₁ : Finset (Fin M) := {⟨d + r, hrd⟩}
  let S₂ : Finset (Fin M) := Finset.univ.filter fun c : Fin M ↦ r ≤ c.val ∧ c.val < d + r
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    rintro ⟨_, _, hlt⟩
    exact Nat.lt_irrefl _ hlt
  have hsum : (∑ c : Fin M,
      (if c.val = d + r then P₀
        else if r ≤ c.val ∧ c.val < d + r then P (d + r - c.val) else 0) *
        w ^ (M - 1 - c.val)) =
      (∑ c ∈ S₁ ∪ S₂,
        (if c.val = d + r then P₀
          else if r ≤ c.val ∧ c.val < d + r then P (d + r - c.val) else 0) *
          w ^ (M - 1 - c.val)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or, Fin.ext_iff] at hc
    rw [ite_eq_right hc.1, ite_eq_right hc.2, zero_mul]
  rw [hsum, Finset.sum_union hdisj]
  have h1 : (∑ c ∈ S₁,
      (if c.val = d + r then P₀
        else if r ≤ c.val ∧ c.val < d + r then P (d + r - c.val) else 0) *
        w ^ (M - 1 - c.val)) = P₀ * w ^ (M - 1 - (d + r)) := by
    simp [S₁]
  have h2 : (∑ c ∈ S₂,
      (if c.val = d + r then P₀
        else if r ≤ c.val ∧ c.val < d + r then P (d + r - c.val) else 0) *
        w ^ (M - 1 - c.val)) =
      w ^ (M - 1 - (d + r)) * ∑ k ∈ Finset.Icc 1 d, P k * w ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun c _ ↦ d + r - c.val) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [Finset.mem_Icc]
      omega
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      ext
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨⟨d + r - k, by omega⟩, ?_, by simp; omega⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro c hc
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hne : c.val ≠ d + r := by omega
      rw [ite_eq_right hne, ite_eq_left hc]
      have hexp : M - 1 - c.val = (M - 1 - (d + r)) + (d + r - c.val) := by omega
      rw [hexp, pow_add]
      ring
  rw [h1, h2]
  ring

/-- The `(m + n) × (m + n)` Sylvester resultant matrix over `Polynomial ℂ` associated with the
bivariate system `∑_{k=1}^n conj(h_k) w^k + (conj(h_0) + g(X)) = 0` and
`∑_{ℓ=1}^m conj(g_ℓ) w^ℓ + (conj(g_0) + h(X)) = 0` in the auxiliary variable `w = conj z`.
Columns `c : Fin (m + n)` correspond to descending powers `w ^ (m + n - 1 - c)`. -/
private noncomputable def harmonicSylvesterMatrix (h g : Polynomial ℂ) (m n : ℕ) :
    Matrix (Fin (m + n)) (Fin (m + n)) (Polynomial ℂ) :=
  Matrix.of fun r c ↦
    if r.val < m then
      if c.val = n + r.val then
        Polynomial.C (starRingEnd ℂ (h.coeff 0)) + g
      else if r.val ≤ c.val ∧ c.val < n + r.val then
        Polynomial.C (starRingEnd ℂ (h.coeff (n + r.val - c.val)))
      else
        0
    else
      let j := r.val - m
      if c.val = m + j then
        Polynomial.C (starRingEnd ℂ (g.coeff 0)) + h
      else if j ≤ c.val ∧ c.val < m + j then
        Polynomial.C (starRingEnd ℂ (g.coeff (m + j - c.val)))
      else
        0

/-- The univariate resultant polynomial `det (harmonicSylvesterMatrix h g m n) : Polynomial ℂ`. -/
private noncomputable def harmonicSylvesterPoly (h g : Polynomial ℂ) (m n : ℕ) : Polynomial ℂ :=
  (harmonicSylvesterMatrix h g m n).det

private lemma harmonicSylvesterMatrix_top {h g : Polynomial ℂ} {m n : ℕ}
    {r c : Fin (m + n)} (hr : r.val < m) :
    harmonicSylvesterMatrix h g m n r c =
      if c.val = n + r.val then
        Polynomial.C (starRingEnd ℂ (h.coeff 0)) + g
      else if r.val ≤ c.val ∧ c.val < n + r.val then
        Polynomial.C (starRingEnd ℂ (h.coeff (n + r.val - c.val)))
      else
        0 := by
  simp [harmonicSylvesterMatrix, hr]

private lemma harmonicSylvesterMatrix_bot {h g : Polynomial ℂ} {m n : ℕ}
    {r c : Fin (m + n)} (hr : m ≤ r.val) :
    harmonicSylvesterMatrix h g m n r c =
      if c.val = m + (r.val - m) then
        Polynomial.C (starRingEnd ℂ (g.coeff 0)) + h
      else if r.val - m ≤ c.val ∧ c.val < m + (r.val - m) then
        Polynomial.C (starRingEnd ℂ (g.coeff (m + (r.val - m) - c.val)))
      else
        0 := by
  have hnot : ¬ r.val < m := not_lt.mpr hr
  simp [harmonicSylvesterMatrix, hnot]

/-- Evaluation of `conj(p(z))` for a polynomial `p` of `natDegree ≤ d` as a finite sum in
`w = conj z`. -/
private lemma conj_eval_eq_sum_Icc {p : Polynomial ℂ} {d : ℕ} (hd : p.natDegree ≤ d) (z : ℂ) :
    starRingEnd ℂ (p.eval z) =
      starRingEnd ℂ (p.coeff 0) +
        ∑ k ∈ Finset.Icc 1 d, starRingEnd ℂ (p.coeff k) * (starRingEnd ℂ z) ^ k := by
  have heval : p.eval z = ∑ k ∈ Finset.range (d + 1), p.coeff k * z ^ k :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) z
  rw [heval, map_sum, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, map_mul, map_pow, add_comm (starRingEnd ℂ (p.coeff 0))]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rfl

/-- Evaluation of any row `row` of `harmonicSylvesterMatrix p q m n` at `x` against the descending
power vector `k ↦ y ^ (m + n - 1 - k)`. -/
private lemma eval_sylvester_row_dot_powers {p q : Polynomial ℂ} {m n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ m) (x y : ℂ) (row : Fin (m + n)) :
    (∑ k : Fin (m + n), (harmonicSylvesterMatrix p q m n row k).eval x *
      y ^ (m + n - 1 - k.val)) =
      if row.val < m then
        y ^ (m - 1 - row.val) *
          (starRingEnd ℂ (p.eval (starRingEnd ℂ y)) + q.eval x)
      else
        y ^ (n - 1 - (row.val - m)) *
          (starRingEnd ℂ (q.eval (starRingEnd ℂ y)) + p.eval x) := by
  have hy_conj : starRingEnd ℂ (starRingEnd ℂ y) = y := conj_conj y
  by_cases hrow_lt : row.val < m
  · rw [ite_eq_left hrow_lt]
    have hentry : ∀ k : Fin (m + n), (harmonicSylvesterMatrix p q m n row k).eval x =
        if k.val = n + row.val then starRingEnd ℂ (p.coeff 0) + q.eval x
        else if row.val ≤ k.val ∧ k.val < n + row.val then
          starRingEnd ℂ (p.coeff (n + row.val - k.val))
        else 0 := by
      intro k
      rw [harmonicSylvesterMatrix_top hrow_lt]
      split_ifs <;> simp
    simp_rw [hentry]
    rw [shifted_row_dot_powers (M := m + n) (r := row.val) (d := n) (by omega)
      (starRingEnd ℂ (p.coeff 0) + q.eval x) (fun k ↦ starRingEnd ℂ (p.coeff k)) y]
    have hexp : m + n - 1 - (n + row.val) = m - 1 - row.val := by omega
    rw [hexp, conj_eval_eq_sum_Icc hp (starRingEnd ℂ y), hy_conj]
    ring
  · rw [ite_eq_right hrow_lt]
    have hge : m ≤ row.val := le_of_not_gt hrow_lt
    have hentry : ∀ k : Fin (m + n), (harmonicSylvesterMatrix p q m n row k).eval x =
        if k.val = m + (row.val - m) then starRingEnd ℂ (q.coeff 0) + p.eval x
        else if row.val - m ≤ k.val ∧ k.val < m + (row.val - m) then
          starRingEnd ℂ (q.coeff (m + (row.val - m) - k.val))
        else 0 := by
      intro k
      rw [harmonicSylvesterMatrix_bot hge]
      split_ifs <;> simp
    simp_rw [hentry]
    rw [shifted_row_dot_powers (M := m + n) (r := row.val - m) (d := m) (by omega)
      (starRingEnd ℂ (q.coeff 0) + p.eval x) (fun ℓ ↦ starRingEnd ℂ (q.coeff ℓ)) y]
    have hexp : m + n - 1 - (m + (row.val - m)) = n - 1 - (row.val - m) := by omega
    rw [hexp, conj_eval_eq_sum_Icc hq (starRingEnd ℂ y), hy_conj]
    ring

/-- Every zero `z ∈ ℂ` of `evalHarmonicPoly h g z = 0` is a root of the Sylvester resultant
polynomial `harmonicSylvesterPoly h g m n` when `h.natDegree ≤ n`, `g.natDegree ≤ m`, and
`1 ≤ m + n`. -/
private lemma eval_harmonicSylvesterPoly_eq_zero_of_zero {h g : Polynomial ℂ} {m n : ℕ}
    (hh : h.natDegree ≤ n) (hg : g.natDegree ≤ m) (hmn_pos : 1 ≤ m + n) {z : ℂ}
    (hz : evalHarmonicPoly h g z = 0) :
    (harmonicSylvesterPoly h g m n).eval z = 0 := by
  let w : ℂ := starRingEnd ℂ z
  let Sz : Matrix (Fin (m + n)) (Fin (m + n)) ℂ :=
    (harmonicSylvesterMatrix h g m n).map (Polynomial.evalRingHom z)
  let v : Fin (m + n) → ℂ := fun c ↦ w ^ (m + n - 1 - c.val)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hlast : v ⟨m + n - 1, by omega⟩ = 0 := congrFun hv0 ⟨m + n - 1, by omega⟩
    simp only [v, Nat.sub_self, pow_zero, one_ne_zero] at hlast
  have hconj_zero : starRingEnd ℂ (h.eval z) + g.eval z = 0 := by
    have h1 := congrArg (starRingEnd ℂ) hz
    rw [map_zero, conj_evalHarmonicPoly, evalHarmonicPoly_apply] at h1
    rwa [add_comm]
  have hmul : Sz *ᵥ v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Sz, Matrix.map_apply, coe_evalRingHom, v]
    rw [eval_sylvester_row_dot_powers hh hg z w r]
    have hw_conj : starRingEnd ℂ w = z := conj_conj z
    rw [hw_conj]
    split_ifs
    · rw [hconj_zero, mul_zero]
    · have hg_zero : starRingEnd ℂ (g.eval z) + h.eval z = 0 := by
        rw [add_comm, ← evalHarmonicPoly_apply]
        exact hz
      rw [hg_zero, mul_zero]
  have hdet_Sz : Sz.det = 0 := by
    by_contra hdet_ne
    have hisUnit : IsUnit Sz := (Matrix.isUnit_iff_isUnit_det Sz).mpr (Ne.isUnit hdet_ne)
    have hinj : Function.Injective Sz.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hisUnit
    exact hv_ne (hinj (hmul.trans (Matrix.mulVec_zero Sz).symm))
  have hmap_det : (Polynomial.evalRingHom z) (harmonicSylvesterMatrix h g m n).det = Sz.det :=
    RingHom.map_det (Polynomial.evalRingHom z) (harmonicSylvesterMatrix h g m n)
  simpa only [harmonicSylvesterPoly, coe_evalRingHom, hdet_Sz] using hmap_det

/-! ### Section 2: Exact degree `n ^ 2` of the Sylvester resultant polynomial -/

/-- Upper bound on the `natDegree` of every entry of `harmonicSylvesterMatrix h g m n`. -/
private lemma natDegree_harmonicSylvesterMatrix_le {h g : Polynomial ℂ} {m n : ℕ}
    (hh : h.natDegree ≤ n) (hg : g.natDegree ≤ m) (r c : Fin (m + n)) :
    (harmonicSylvesterMatrix h g m n r c).natDegree ≤
      if r.val < m then
        if c.val = n + r.val then m else 0
      else
        if c.val = m + (r.val - m) then n else 0 := by
  by_cases hr : r.val < m
  · rw [harmonicSylvesterMatrix_top hr, ite_eq_left hr]
    split_ifs with hc1 hc2
    · rw [Polynomial.natDegree_C_add]
      exact hg
    · exact (Polynomial.natDegree_C _).le
    · exact Polynomial.natDegree_zero.le
  · have hge : m ≤ r.val := le_of_not_gt hr
    rw [harmonicSylvesterMatrix_bot hge, ite_eq_right hr]
    split_ifs with hc1 hc2
    · rw [Polynomial.natDegree_C_add]
      exact hh
    · exact (Polynomial.natDegree_C _).le
    · exact Polynomial.natDegree_zero.le

/-- Any permutation `σ : Equiv.Perm (Fin (m + n))` fixing `{m, ..., m + n - 1}` pointwise and
satisfying `i ≤ (σ i)` for all `i < m` must be the identity permutation `1`. -/
private lemma perm_eq_one_of_bot_fixed_and_top_ge {m n : ℕ} (σ : Equiv.Perm (Fin (m + n)))
    (hbot : ∀ j : Fin n, σ ⟨m + j.val, by omega⟩ = ⟨m + j.val, by omega⟩)
    (htop : ∀ i : Fin m, i.val ≤ (σ ⟨i.val, by omega⟩).val) :
    σ = 1 := by
  have hsum_all : (∑ x : Fin (m + n), (σ x).val) = ∑ x : Fin (m + n), x.val :=
    Equiv.sum_comp σ (fun x : Fin (m + n) ↦ x.val)
  let eSplit : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  have hsum_split : ∀ f : Fin (m + n) → ℕ,
      (∑ x : Fin (m + n), f x) =
        (∑ i : Fin m, f ⟨i.val, by omega⟩) + (∑ j : Fin n, f ⟨m + j.val, by omega⟩) := by
    intro f
    rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ congrArg f ?_
      exact Fin.ext (Fin.val_castAdd n i)
    · refine Finset.sum_congr rfl fun j _ ↦ congrArg f ?_
      exact Fin.ext (Fin.val_natAdd m j)
  rw [hsum_split (fun x ↦ (σ x).val), hsum_split (fun x ↦ x.val)] at hsum_all
  have hbot_sum : (∑ j : Fin n, (σ ⟨m + j.val, by omega⟩).val) = ∑ j : Fin n, (m + j.val) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hbot j]
  have hbot_rhs : (∑ j : Fin n, (⟨m + j.val, by omega⟩ : Fin (m + n)).val) =
      ∑ j : Fin n, (m + j.val) := rfl
  have htop_rhs : (∑ i : Fin m, (⟨i.val, by omega⟩ : Fin (m + n)).val) =
      ∑ i : Fin m, i.val := rfl
  rw [hbot_sum, hbot_rhs, htop_rhs] at hsum_all
  have htop_sum : (∑ i : Fin m, (σ ⟨i.val, by omega⟩).val) = ∑ i : Fin m, i.val := by
    omega
  have htop_eq : ∀ i : Fin m, (σ ⟨i.val, by omega⟩).val = i.val := by
    intro i
    have hdiff : (∑ k : Fin m, ((σ ⟨k.val, by omega⟩).val - k.val)) = 0 := by
      rw [Finset.sum_tsub_distrib _ fun k _ ↦ htop k, htop_sum, Nat.sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Nat.zero_le _).mp hdiff i
      (Finset.mem_univ i)
    have hge := htop i
    omega
  ext x
  simp only [Equiv.Perm.one_apply]
  by_cases hx : x.val < m
  · have hx_mk : x = ⟨x.val, by omega⟩ := Fin.ext rfl
    rw [hx_mk, htop_eq ⟨x.val, hx⟩]
  · have hx_mk : x = ⟨m + (x.val - m), by omega⟩ := Fin.ext (by dsimp; omega)
    have hj := hbot ⟨x.val - m, by omega⟩
    rw [hx_mk, hj]

/-- For every non-identity permutation `τ ≠ 1` in `Equiv.Perm (Fin (m + n))`, the product
`∏ r, S r (τ r)` either vanishes or has `natDegree < n ^ 2` whenever `m < n`, `h.natDegree ≤ n`,
and `g.natDegree ≤ m`. -/
private lemma natDegree_prod_sylvester_lt_of_ne_one {h g : Polynomial ℂ} {m n : ℕ}
    (hh : h.natDegree ≤ n) (hg : g.natDegree ≤ m) (hmn : m < n)
    {τ : Equiv.Perm (Fin (m + n))} (hτ : τ ≠ 1) :
    (∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r (τ r)) = 0 ∨
      (∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r (τ r)).natDegree < n ^ 2 := by
  let P := ∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r (τ r)
  by_cases hP0 : P = 0
  · exact Or.inl hP0
  right
  let A : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ (τ ⟨i.val, by omega⟩).val = n + i.val
  let B : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ (τ ⟨m + j.val, by omega⟩).val = m + j.val
  let emb : Fin m ↪ Fin n :=
    ⟨fun i ↦ ⟨n - m + i.val, by omega⟩, fun i₁ i₂ heq ↦ by
      simp only [Fin.mk.injEq] at heq
      ext
      omega⟩
  have hmaps : (A.map emb) ⊆ Finset.univ \ B := by
    intro j hj
    rw [Finset.mem_map] at hj
    obtain ⟨i, hiA, rfl⟩ := hj
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_filter] at hiA ⊢
    rintro ⟨_, hτj⟩
    have hemb_val : (emb i).val = n - m + i.val := rfl
    have hidx : m + (emb i).val = n + i.val := by rw [hemb_val]; omega
    have hfin_eq : (⟨m + (emb i).val, by omega⟩ : Fin (m + n)) = ⟨n + i.val, by omega⟩ :=
      Fin.ext hidx
    rw [hfin_eq, hidx] at hτj
    have hτ_eq : τ ⟨i.val, by omega⟩ = τ ⟨n + i.val, by omega⟩ :=
      Fin.ext (hiA.2.trans hτj.symm)
    have hinj := τ.injective hτ_eq
    simp only [Fin.mk.injEq] at hinj
    omega
  have hcard_AB : A.card + B.card ≤ n := by
    have h1 : (A.map emb).card ≤ (Finset.univ \ B).card := Finset.card_le_card hmaps
    rw [Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin] at h1
    have hB_le : B.card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hB_le
    omega
  have hdeg_P : P.natDegree ≤ A.card * m + B.card * n := by
    have h1 : P.natDegree ≤
        ∑ r : Fin (m + n), (harmonicSylvesterMatrix h g m n r (τ r)).natDegree :=
      Polynomial.natDegree_prod_le Finset.univ fun r ↦ harmonicSylvesterMatrix h g m n r (τ r)
    have h2 : ∀ r : Fin (m + n), (harmonicSylvesterMatrix h g m n r (τ r)).natDegree ≤
        if hr : r.val < m then
          if ⟨r.val, hr⟩ ∈ A then m else 0
        else
          if ⟨r.val - m, by omega⟩ ∈ B then n else 0 := by
      intro r
      have hle := natDegree_harmonicSylvesterMatrix_le hh hg r (τ r)
      by_cases hr : r.val < m
      · rw [dite_eq_left hr]
        rw [ite_eq_left hr] at hle
        have hmem : (⟨r.val, hr⟩ ∈ A) ↔ (τ r).val = n + r.val := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.eta]
        by_cases hc : (τ r).val = n + r.val
        · rw [ite_eq_left (hmem.mpr hc)]
          simpa [hc] using hle
        · rw [ite_eq_right (mt hmem.mp hc)]
          simpa [hc] using hle
      · rw [dite_eq_right hr]
        rw [ite_eq_right hr] at hle
        have h_eta : (⟨m + (r.val - m), by omega⟩ : Fin (m + n)) = r :=
          Fin.ext (by dsimp; omega)
        have hmem : (⟨r.val - m, by omega⟩ ∈ B) ↔ (τ r).val = m + (r.val - m) := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, h_eta]
        by_cases hc : (τ r).val = m + (r.val - m)
        · rw [ite_eq_left (hmem.mpr hc)]
          simpa [hc] using hle
        · rw [ite_eq_right (mt hmem.mp hc)]
          simpa [hc] using hle
    have hsum_bound :
        (∑ r : Fin (m + n), (harmonicSylvesterMatrix h g m n r (τ r)).natDegree) ≤
          A.card * m + B.card * n := by
      refine (Finset.sum_le_sum fun r _ ↦ h2 r).trans ?_
      let eSplit : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
      rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
      have hleft : (∑ i : Fin m,
          (if hr : (eSplit (Sum.inl i)).val < m then
            if ⟨(eSplit (Sum.inl i)).val, hr⟩ ∈ A then m else 0
          else
            if ⟨(eSplit (Sum.inl i)).val - m, by omega⟩ ∈ B then n else 0)) = A.card * m := by
        have hcongr : ∀ i : Fin m,
            (if hr : (eSplit (Sum.inl i)).val < m then
              if ⟨(eSplit (Sum.inl i)).val, hr⟩ ∈ A then m else 0
            else
              if ⟨(eSplit (Sum.inl i)).val - m, by omega⟩ ∈ B then n else 0) =
            if i ∈ A then m else 0 := by
          intro i
          have hv : (eSplit (Sum.inl i)).val = i.val := Fin.val_castAdd n i
          rw [dite_eq_left (hv ▸ i.isLt)]
          have hi : (⟨(eSplit (Sum.inl i)).val, hv ▸ i.isLt⟩ : Fin m) = i := Fin.ext hv
          rw [hi]
        simp_rw [hcongr]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul]
      have hright : (∑ j : Fin n,
          (if hr : (eSplit (Sum.inr j)).val < m then
            if ⟨(eSplit (Sum.inr j)).val, hr⟩ ∈ A then m else 0
          else
            if ⟨(eSplit (Sum.inr j)).val - m, by omega⟩ ∈ B then n else 0)) = B.card * n := by
        have hcongr : ∀ j : Fin n,
            (if hr : (eSplit (Sum.inr j)).val < m then
              if ⟨(eSplit (Sum.inr j)).val, hr⟩ ∈ A then m else 0
            else
              if ⟨(eSplit (Sum.inr j)).val - m, by omega⟩ ∈ B then n else 0) =
            if j ∈ B then n else 0 := by
          intro j
          have hv : (eSplit (Sum.inr j)).val = m + j.val := Fin.val_natAdd m j
          have hnot : ¬ (eSplit (Sum.inr j)).val < m := by omega
          rw [dite_eq_right hnot]
          have hj : (⟨(eSplit (Sum.inr j)).val - m, by omega⟩ : Fin n) = j :=
            Fin.ext (by dsimp; omega)
          rw [hj]
        simp_rw [hcongr]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          smul_eq_mul]
      rw [hleft, hright]
    exact h1.trans hsum_bound
  by_cases hB_eq : B.card = n
  · exfalso
    have hB_univ : B = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ B) (by simp [hB_eq])
    have hbot : ∀ j : Fin n, τ ⟨m + j.val, by omega⟩ = ⟨m + j.val, by omega⟩ := by
      intro j
      have hjB : j ∈ B := hB_univ ▸ Finset.mem_univ j
      rw [Finset.mem_filter] at hjB
      exact Fin.ext hjB.2
    have htop : ∀ i : Fin m, i.val ≤ (τ ⟨i.val, by omega⟩).val := by
      intro i
      by_contra hlt
      push Not at hlt
      let r₀ : Fin (m + n) := ⟨i.val, by omega⟩
      have hr₀_lt : r₀.val < m := i.isLt
      have hSr0 : harmonicSylvesterMatrix h g m n r₀ (τ r₀) = 0 := by
        rw [harmonicSylvesterMatrix_top hr₀_lt]
        have hne : (τ r₀).val ≠ n + r₀.val := by dsimp [r₀] at hlt ⊢; omega
        have hnot : ¬ (r₀.val ≤ (τ r₀).val ∧ (τ r₀).val < n + r₀.val) := by
          dsimp [r₀] at hlt ⊢; omega
        rw [ite_eq_right hne, ite_eq_right hnot]
      apply hP0
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) hSr0
    exact hτ (perm_eq_one_of_bot_fixed_and_top_ge τ hbot htop)
  · have hB_lt : B.card < n := lt_of_le_of_ne (by omega) hB_eq
    have hstrict : A.card * m + B.card * n < n ^ 2 := by
      rcases Nat.eq_zero_or_pos A.card with hA0 | hA_pos
      · rw [hA0, zero_mul, zero_add, sq]
        exact Nat.mul_lt_mul_of_pos_right hB_lt (by omega)
      · have h1 : A.card * m + B.card * n ≤ A.card * m + (n - A.card) * n := by
          gcongr
          omega
        have h2 : A.card * m + (n - A.card) * n < n ^ 2 := by
          have hA_le : A.card ≤ n := by omega
          have hsub : (n - A.card) * n = n * n - A.card * n := Nat.sub_mul n A.card n
          have hlt_mul : A.card * m < A.card * n := Nat.mul_lt_mul_of_pos_left hmn hA_pos
          have hle_nn : A.card * n ≤ n * n := Nat.mul_le_mul_right n hA_le
          rw [sq, hsub]
          omega
        exact lt_of_le_of_lt h1 h2
    exact lt_of_le_of_lt hdeg_P hstrict

/-- For `h.degree = n`, `g.degree = m`, and `1 ≤ m < n`, the Sylvester resultant polynomial
`harmonicSylvesterPoly h g m n` has exact degree `n ^ 2` and leading coefficient
`(conj (h.coeff n)) ^ m * (h.coeff n) ^ n ≠ 0`. -/
private lemma degree_harmonicSylvesterPoly_eq {h g : Polynomial ℂ} {m n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hg : g.degree = (m : WithBot ℕ))
    (_hm : 1 ≤ m) (hmn : m < n) :
    (harmonicSylvesterPoly h g m n).degree = ((n ^ 2 : ℕ) : WithBot ℕ) ∧
      (harmonicSylvesterPoly h g m n).natDegree = n ^ 2 ∧
      (harmonicSylvesterPoly h g m n).coeff (n ^ 2) =
        (starRingEnd ℂ (h.coeff n)) ^ m * (h.coeff n) ^ n ∧
      harmonicSylvesterPoly h g m n ≠ 0 := by
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.degree_zero] at hh; exact WithBot.bot_ne_coe hh
  have hh_nat : h.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hh
  have hg_nat : g.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hg
  have han_ne : h.coeff n ≠ 0 := hh_nat ▸ Polynomial.leadingCoeff_ne_zero.mpr hh_ne
  let eSplit : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  have hdet_eq : harmonicSylvesterPoly h g m n =
      ∑ τ : Equiv.Perm (Fin (m + n)),
        Equiv.Perm.sign τ • ∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r (τ r) := by
    rw [harmonicSylvesterPoly, ← Matrix.det_transpose, Matrix.det_apply]; rfl
  have htop_diag : ∀ i : Fin m,
      harmonicSylvesterMatrix h g m n (eSplit (Sum.inl i)) (eSplit (Sum.inl i)) =
        Polynomial.C (starRingEnd ℂ (h.coeff n)) := by
    intro i
    have hv : (eSplit (Sum.inl i)).val = i.val := Fin.val_castAdd n i
    rw [harmonicSylvesterMatrix_top (hv ▸ i.isLt)]
    have hne : i.val ≠ n + i.val := by omega
    have hcond : i.val ≤ i.val ∧ i.val < n + i.val := ⟨le_rfl, by omega⟩
    simp only [hv, ite_eq_right hne, ite_eq_left hcond, Nat.add_sub_cancel_right]
  have hbot_diag : ∀ j : Fin n,
      harmonicSylvesterMatrix h g m n (eSplit (Sum.inr j)) (eSplit (Sum.inr j)) =
        Polynomial.C (starRingEnd ℂ (g.coeff 0)) + h := by
    intro j
    have hv : (eSplit (Sum.inr j)).val = m + j.val := Fin.val_natAdd m j
    rw [harmonicSylvesterMatrix_bot (by omega : m ≤ (eSplit (Sum.inr j)).val)]
    exact ite_eq_left (by omega)
  have hprod_one : (∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r r) =
      Polynomial.C ((starRingEnd ℂ (h.coeff n)) ^ m) *
        (Polynomial.C (starRingEnd ℂ (g.coeff 0)) + h) ^ n := by
    rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]
    simp only [htop_diag, hbot_diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← map_pow]
  have hterm_deg_le : ∀ τ : Equiv.Perm (Fin (m + n)),
      (Equiv.Perm.sign τ •
        ∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r (τ r)).natDegree ≤ n ^ 2 := by
    intro τ
    have hsmul : (Equiv.Perm.sign τ •
        ∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r (τ r)).natDegree ≤
        (∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r (τ r)).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
    refine hsmul.trans ?_
    by_cases hτ : τ = 1
    · subst hτ
      simp only [Equiv.Perm.one_apply, hprod_one]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_pow_le).trans ?_
      rw [Polynomial.natDegree_C_add, hh_nat, sq]
    · rcases natDegree_prod_sylvester_lt_of_ne_one hh_nat.le hg_nat.le hmn hτ with h0 | hlt
      · simp [h0]
      · exact hlt.le
  have hdeg_le : (harmonicSylvesterPoly h g m n).natDegree ≤ n ^ 2 := by
    rw [hdet_eq]
    exact Polynomial.natDegree_sum_le_of_forall_le Finset.univ
      (fun τ ↦ Equiv.Perm.sign τ • ∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r (τ r))
      fun τ _ ↦ hterm_deg_le τ
  have hcoeff_one : (∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r r).coeff (n ^ 2) =
      (starRingEnd ℂ (h.coeff n)) ^ m * (h.coeff n) ^ n := by
    rw [hprod_one, Polynomial.coeff_C_mul]; congr 1
    let Q : Polynomial ℂ := Polynomial.C (starRingEnd ℂ (g.coeff 0)) + h
    have hQ_deg : Q.natDegree = n := by dsimp [Q]; rw [Polynomial.natDegree_C_add, hh_nat]
    have hQ_coeff : Q.coeff n = h.coeff n := by
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C, show ¬ n = 0 by omega, ↓reduceIte,
        zero_add]
    have hprod_coeff := Polynomial.coeff_prod_of_natDegree_le (Finset.univ : Finset (Fin n))
      (fun _ ↦ Q) n (fun _ _ ↦ hQ_deg.le)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hQ_coeff] at hprod_coeff
    rwa [sq]
  have hcoeff_det : (harmonicSylvesterPoly h g m n).coeff (n ^ 2) =
      (starRingEnd ℂ (h.coeff n)) ^ m * (h.coeff n) ^ n := by
    rw [hdet_eq, Polynomial.finsetSum_coeff, Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + n)))]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, hcoeff_one]
    · intro τ _ hτ
      have hsmul_coeff :
          (Equiv.Perm.sign τ •
            ∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r (τ r)).coeff (n ^ 2) =
            Equiv.Perm.sign τ •
              (∏ r : Fin (m + n), harmonicSylvesterMatrix h g m n r (τ r)).coeff (n ^ 2) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
      rw [hsmul_coeff]
      rcases natDegree_prod_sylvester_lt_of_ne_one hh_nat.le hg_nat.le hmn hτ with h0 | hlt
      · simp [h0]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, smul_zero]
    · exact fun hnot ↦ (hnot (Finset.mem_univ 1)).elim
  have hlead_ne : (starRingEnd ℂ (h.coeff n)) ^ m * (h.coeff n) ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero m ((map_ne_zero (starRingEnd ℂ)).mpr han_ne)) (pow_ne_zero n han_ne)
  have hcoeff_ne : (harmonicSylvesterPoly h g m n).coeff (n ^ 2) ≠ 0 :=
    hcoeff_det.symm ▸ hlead_ne
  have hnat_eq : (harmonicSylvesterPoly h g m n).natDegree = n ^ 2 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le hcoeff_ne
  have hpoly_ne : harmonicSylvesterPoly h g m n ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
  have hdeg_eq : (harmonicSylvesterPoly h g m n).degree = ((n ^ 2 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hpoly_ne, hnat_eq]
  exact ⟨hdeg_eq, hnat_eq, hcoeff_det, hpoly_ne⟩

/-! ### Section 3: Wilmshurst's Theorem on the finite cardinality of harmonic polynomial zeros -/

/-- Core combined finiteness and `n ^ 2` cardinality bound for the zeros of a complex-valued
harmonic polynomial `evalHarmonicPoly h g` when `h.degree = n` and `g.degree < n`. -/
private lemma wilmshurst_finite_and_ncard_le {h g : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hmn : g.degree < (n : WithBot ℕ)) :
    {z : ℂ | evalHarmonicPoly h g z = 0}.Finite ∧
      {z : ℂ | evalHarmonicPoly h g z = 0}.ncard ≤ n ^ 2 := by
  by_cases hg0 : g.degree ≤ 0
  · obtain ⟨hfin, hle⟩ := wilmshurst_base_of_degree_le_zero hh hg0 hmn
    exact ⟨hfin, hle.trans (by rcases Nat.eq_zero_or_pos n with rfl | _ <;> nlinarith)⟩
  · push Not at hg0
    have hg_ne : g ≠ 0 := Polynomial.ne_zero_of_degree_gt hg0
    let m : ℕ := g.natDegree
    have hg_deg : g.degree = (m : WithBot ℕ) := Polynomial.degree_eq_natDegree hg_ne
    have hm_pos : 1 ≤ m := by rw [hg_deg] at hg0; exact_mod_cast hg0
    have hmn_nat : m < n := by rw [hg_deg] at hmn; exact_mod_cast hmn
    have hh_nat : h.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hh
    obtain ⟨_, hR_nat, _, hR_ne⟩ := degree_harmonicSylvesterPoly_eq hh hg_deg hm_pos hmn_nat
    let R := harmonicSylvesterPoly h g m n
    have hsub : {z : ℂ | evalHarmonicPoly h g z = 0} ⊆ (R.roots.toFinset : Set ℂ) := fun z hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
      exact eval_harmonicSylvesterPoly_eq_zero_of_zero hh_nat.le le_rfl (by omega) hz
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    calc
      {z : ℂ | evalHarmonicPoly h g z = 0}.ncard ≤
          ((R.roots.toFinset : Finset ℂ) : Set ℂ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = R.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ Multiset.card R.roots := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
      _ = n ^ 2 := hR_nat

/-- **Wilmshurst's Theorem (finiteness)**: if `h, g : Polynomial ℂ` satisfy `h.degree = n` and
`g.degree < n`, then the zero set `{z : ℂ | evalHarmonicPoly h g z = 0}` is finite, proved under
standard Lean axioms. -/
theorem wilmshurst_zeros_finite {h g : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hmn : g.degree < (n : WithBot ℕ)) :
    {z : ℂ | evalHarmonicPoly h g z = 0}.Finite :=
  (wilmshurst_finite_and_ncard_le hh hmn).1

/-- **Wilmshurst's Theorem (zero bound)**: if `h, g : Polynomial ℂ` satisfy `h.degree = n` and
`g.degree < n`, then the harmonic polynomial `evalHarmonicPoly h g` has at most `n ^ 2` zeros in
`ℂ`, proved under standard Lean axioms. -/
theorem wilmshurst_ncard_zeros_le {h g : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hmn : g.degree < (n : WithBot ℕ)) :
    {z : ℂ | evalHarmonicPoly h g z = 0}.ncard ≤ n ^ 2 :=
  (wilmshurst_finite_and_ncard_le hh hmn).2

/-- **Wilmshurst's Theorem (explicit degree form)**: if `h, g : Polynomial ℂ` have degrees `n` and
`m` with `m < n`, then `evalHarmonicPoly h g` has finitely many zeros in `ℂ` and at most `n ^ 2`
zeros in `ℂ`, proved under standard Lean axioms. -/
theorem wilmshurst_ncard_zeros_le_of_degree_eq {h g : Polynomial ℂ} {n m : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hg : g.degree = (m : WithBot ℕ)) (hmn : m < n) :
    {z : ℂ | evalHarmonicPoly h g z = 0}.Finite ∧
      {z : ℂ | evalHarmonicPoly h g z = 0}.ncard ≤ n ^ 2 :=
  wilmshurst_finite_and_ncard_le hh (hg ▸ WithBot.coe_lt_coe.mpr hmn)

/-- **Wilmshurst's Theorem (co-analytic dominant form)**: if `g.degree = n` and `h.degree < n`,
then `evalHarmonicPoly h g` has finitely many zeros in `ℂ` and at most `n ^ 2` zeros. -/
theorem wilmshurst_ncard_zeros_le_of_lt_degree_right {h g : Polynomial ℂ} {n : ℕ}
    (hg : g.degree = (n : WithBot ℕ)) (hmn : h.degree < (n : WithBot ℕ)) :
    {z : ℂ | evalHarmonicPoly h g z = 0}.Finite ∧
      {z : ℂ | evalHarmonicPoly h g z = 0}.ncard ≤ n ^ 2 := by
  have hset : {z : ℂ | evalHarmonicPoly h g z = 0} = {z : ℂ | evalHarmonicPoly g h z = 0} := by
    ext z; simp only [Set.mem_ofPred_eq, ← conj_evalHarmonicPoly h g z, map_eq_zero]
  exact hset ▸ wilmshurst_finite_and_ncard_le hg hmn

/-! ### Section 4: Harmonic polynomial zero order and multiplicity bound -/

/-- The zero order (algebraic vanishing order in Duren's sense) of a complex-valued harmonic
polynomial `evalHarmonicPoly h g` at `z₀ ∈ ℂ`: equal to `0` if `evalHarmonicPoly h g z₀ ≠ 0`,
equal to the analytic root multiplicity of `h + C (conj (g.eval 0))` at `z₀` when `g` is constant
(`g.degree ≤ 0`), equal to the root multiplicity of `g + C (conj (h.eval 0))` at `z₀` when `h` is
constant (`h.degree ≤ 0`), and equal to `min ((h - C (h.eval z₀)).rootMultiplicity z₀)
((g - C (g.eval z₀)).rootMultiplicity z₀)` when `0 < h.degree` and `0 < g.degree`. -/
noncomputable def harmonicPolyZeroOrder (h g : Polynomial ℂ) (z₀ : ℂ) : ℕ :=
  if evalHarmonicPoly h g z₀ = 0 then
    if g.degree ≤ 0 then
      (h + Polynomial.C (starRingEnd ℂ (g.eval 0))).rootMultiplicity z₀
    else if h.degree ≤ 0 then
      (g + Polynomial.C (starRingEnd ℂ (h.eval 0))).rootMultiplicity z₀
    else
      min ((h - Polynomial.C (h.eval z₀)).rootMultiplicity z₀)
        ((g - Polynomial.C (g.eval z₀)).rootMultiplicity z₀)
  else
    0

/-- Unfolding lemma for `harmonicPolyZeroOrder`. -/
lemma harmonicPolyZeroOrder_def (h g : Polynomial ℂ) (z₀ : ℂ) :
    harmonicPolyZeroOrder h g z₀ =
      if evalHarmonicPoly h g z₀ = 0 then
        if g.degree ≤ 0 then
          (h + Polynomial.C (starRingEnd ℂ (g.eval 0))).rootMultiplicity z₀
        else if h.degree ≤ 0 then
          (g + Polynomial.C (starRingEnd ℂ (h.eval 0))).rootMultiplicity z₀
        else
          min ((h - Polynomial.C (h.eval z₀)).rootMultiplicity z₀)
            ((g - Polynomial.C (g.eval z₀)).rootMultiplicity z₀)
      else
        0 := by
  rfl

/-- `harmonicPolyZeroOrder h g z₀` vanishes outside the zero set of `evalHarmonicPoly h g`. -/
@[grind =]
theorem harmonicPolyZeroOrder_eq_zero_of_ne_zero {h g : Polynomial ℂ} {z₀ : ℂ}
    (hz₀ : evalHarmonicPoly h g z₀ ≠ 0) :
    harmonicPolyZeroOrder h g z₀ = 0 := by
  rw [harmonicPolyZeroOrder_def, ite_eq_right hz₀]

/-- Conjugation symmetry of `harmonicPolyZeroOrder`: swapping the analytic and co-analytic
components preserves the vanishing order at every point `z₀ ∈ ℂ`. -/
theorem harmonicPolyZeroOrder_swap (h g : Polynomial ℂ) (z₀ : ℂ) :
    harmonicPolyZeroOrder g h z₀ = harmonicPolyZeroOrder h g z₀ := by
  have hz_iff : evalHarmonicPoly g h z₀ = 0 ↔ evalHarmonicPoly h g z₀ = 0 := by
    rw [← conj_evalHarmonicPoly, map_eq_zero]
  have hP0 : ∀ {p q : Polynomial ℂ}, p.degree ≤ 0 → q.degree ≤ 0 →
      evalHarmonicPoly p q z₀ = 0 → p + Polynomial.C (starRingEnd ℂ (q.eval 0)) = 0 := by
    intro p q hp hq hpq
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_degree_le_zero hp
    have hev := (evalHarmonicPoly_eq_eval_add_C_of_degree_le_zero hq z₀).symm.trans hpq
    rw [hpC, ← map_add] at hev ⊢
    rw [Polynomial.eval_C] at hev
    rw [hev, map_zero]
  by_cases hz₀ : evalHarmonicPoly h g z₀ = 0
  · have hz₀' : evalHarmonicPoly g h z₀ = 0 := hz_iff.mpr hz₀
    rw [harmonicPolyZeroOrder_def, harmonicPolyZeroOrder_def, ite_eq_left hz₀', ite_eq_left hz₀]
    split_ifs with hh0 hg0
    · rw [hP0 hg0 hh0 hz₀', hP0 hh0 hg0 hz₀]
    · rfl
    · rfl
    · exact min_comm _ _
  · rw [harmonicPolyZeroOrder_eq_zero_of_ne_zero (mt hz_iff.mp hz₀),
      harmonicPolyZeroOrder_eq_zero_of_ne_zero hz₀]

/-- Decomposition invariance of `harmonicPolyZeroOrder`: if two polynomial pairs `(h₁, g₁)` and
`(h₂, g₂)` define the same harmonic polynomial everywhere on `ℂ`, then they have the same
`harmonicPolyZeroOrder` at every point `z₀ ∈ ℂ`. -/
theorem harmonicPolyZeroOrder_eq_of_evalHarmonicPoly_eq {h₁ g₁ h₂ g₂ : Polynomial ℂ}
    (heval : ∀ z : ℂ, evalHarmonicPoly h₁ g₁ z = evalHarmonicPoly h₂ g₂ z) (z₀ : ℂ) :
    harmonicPolyZeroOrder h₁ g₁ z₀ = harmonicPolyZeroOrder h₂ g₂ z₀ := by
  have hdeg_add : ∀ (p : Polynomial ℂ) (a : ℂ), (p + Polynomial.C a).degree ≤ 0 ↔ p.degree ≤ 0 :=
    fun p a ↦ ⟨fun h ↦ by
      have hp : p = (p + Polynomial.C a) + Polynomial.C (-a) := by simp
      exact hp ▸ (Polynomial.degree_add_le _ _).trans (max_le h Polynomial.degree_C_le),
      fun h ↦ (Polynomial.degree_add_le _ _).trans (max_le h Polynomial.degree_C_le)⟩
  obtain ⟨c, rfl, rfl⟩ := exists_eq_add_C_of_evalHarmonicPoly_eq heval
  have hdeg_g : (g₂ - Polynomial.C (starRingEnd ℂ c)).degree ≤ 0 ↔ g₂.degree ≤ 0 := by
    rw [sub_eq_add_neg, ← map_neg]; exact hdeg_add g₂ (-starRingEnd ℂ c)
  have hdeg_h : (h₂ + Polynomial.C c).degree ≤ 0 ↔ h₂.degree ≤ 0 := hdeg_add h₂ c
  have h_br1 : (h₂ + Polynomial.C c) +
      Polynomial.C (starRingEnd ℂ ((g₂ - Polynomial.C (starRingEnd ℂ c)).eval 0)) =
      h₂ + Polynomial.C (starRingEnd ℂ (g₂.eval 0)) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_C, map_sub, conj_conj]; ring
  have h_br2 : (g₂ - Polynomial.C (starRingEnd ℂ c)) +
      Polynomial.C (starRingEnd ℂ ((h₂ + Polynomial.C c).eval 0)) =
      g₂ + Polynomial.C (starRingEnd ℂ (h₂.eval 0)) := by
    simp only [Polynomial.eval_add, Polynomial.eval_C, map_add]; ring
  have h_sub1 : (h₂ + Polynomial.C c) - Polynomial.C ((h₂ + Polynomial.C c).eval z₀) =
      h₂ - Polynomial.C (h₂.eval z₀) := by
    simp only [Polynomial.eval_add, Polynomial.eval_C, map_add]; ring
  have h_sub2 : (g₂ - Polynomial.C (starRingEnd ℂ c)) -
      Polynomial.C ((g₂ - Polynomial.C (starRingEnd ℂ c)).eval z₀) =
      g₂ - Polynomial.C (g₂.eval z₀) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_C, map_sub]; ring
  simp only [harmonicPolyZeroOrder_def, heval z₀, hdeg_g, hdeg_h, h_br1, h_br2, h_sub1, h_sub2]

/-- At any zero `z₀` of `evalHarmonicPoly h g` where `h.degree = n` and `g.degree < n`, the
harmonic zero order `harmonicPolyZeroOrder h g z₀` is at least `1`. -/
theorem one_le_harmonicPolyZeroOrder {h g : Polynomial ℂ} {n : ℕ} {z₀ : ℂ}
    (hh : h.degree = (n : WithBot ℕ)) (hmn : g.degree < (n : WithBot ℕ))
    (hz₀ : evalHarmonicPoly h g z₀ = 0) :
    1 ≤ harmonicPolyZeroOrder h g z₀ := by
  rw [harmonicPolyZeroOrder_def, ite_eq_left hz₀]
  by_cases hg0 : g.degree ≤ 0
  · rw [ite_eq_left hg0]
    let P := h + Polynomial.C (starRingEnd ℂ (g.eval 0))
    have hPz₀ : P.eval z₀ = 0 :=
      (evalHarmonicPoly_eq_eval_add_C_of_degree_le_zero hg0 z₀).symm.trans hz₀
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn_eq : n = 0 := by omega
      subst hn_eq
      obtain ⟨hfin, hcard⟩ := wilmshurst_base_of_degree_le_zero hh hg0 hmn
      have hpos : 0 < {z : ℂ | evalHarmonicPoly h g z = 0}.ncard :=
        (Set.ncard_pos hfin).mpr ⟨z₀, hz₀⟩
      omega
    have hdegP : P.degree = (n : WithBot ℕ) := by
      dsimp only [P]; rw [Polynomial.degree_add_C (hh ▸ WithBot.coe_lt_coe.mpr hn_pos)]; exact hh
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.degree_zero] at hdegP; exact WithBot.bot_ne_coe hdegP
    exact Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hP_ne).mpr hPz₀)
  · rw [ite_eq_right hg0]
    push Not at hg0
    have hh_pos : (0 : WithBot ℕ) < h.degree := hh ▸ hg0.trans hmn
    rw [ite_eq_right (not_le_of_gt hh_pos)]
    have hh_sub_ne : h - Polynomial.C (h.eval z₀) ≠ 0 := fun h0 ↦
      not_lt_of_ge ((sub_eq_zero.mp h0) ▸ Polynomial.degree_C_le) hh_pos
    have hg_sub_ne : g - Polynomial.C (g.eval z₀) ≠ 0 := fun h0 ↦
      not_lt_of_ge ((sub_eq_zero.mp h0) ▸ Polynomial.degree_C_le) hg0
    exact le_min
      (Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hh_sub_ne).mpr (by simp)))
      (Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hg_sub_ne).mpr (by simp)))

/-- Upper-triangular unipotent `N × N` Pascal basis-change matrix over `R` encoding the binomial
shift `(W + w₀) ^ (N - 1 - k) = ∑_{ℓ ≥ k} U_{k, ℓ} W ^ (N - 1 - ℓ)`. -/
private def pascalUpperMatrix {R : Type*} [CommRing R] (N : ℕ) (w₀ : R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun k ℓ ↦
    if k.val ≤ ℓ.val then
      ((N - 1 - k.val).choose (ℓ.val - k.val) : R) * w₀ ^ (ℓ.val - k.val)
    else
      0

private lemma det_pascalUpperMatrix {R : Type*} [CommRing R] (N : ℕ) (w₀ : R) :
    (pascalUpperMatrix N w₀).det = 1 := by
  have htri : (pascalUpperMatrix N w₀).IsUpperTriangular := by
    intro i j hij
    have hlt_val : j.val < i.val := hij
    have hnot : ¬ i.val ≤ j.val := not_le_of_gt hlt_val
    dsimp [pascalUpperMatrix]
    rw [ite_eq_right hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [pascalUpperMatrix]

/-- Binomial identity relating `(W + w₀) ^ d` to the row of `pascalUpperMatrix`. -/
private lemma add_pow_eq_sum_pascalUpper {R : Type*} [CommRing R] {N : ℕ} (k : Fin N) (W w₀ : R) :
    (W + w₀) ^ (N - 1 - k.val) =
      ∑ ℓ : Fin N, pascalUpperMatrix N w₀ k ℓ * W ^ (N - 1 - ℓ.val) := by
  let d := N - 1 - k.val
  have hbin : (w₀ + W) ^ d = ∑ s ∈ Finset.range (d + 1), w₀ ^ s * W ^ (d - s) * (d.choose s : R) :=
    add_pow w₀ W d
  rw [add_comm W w₀, hbin]
  let S_ge : Finset (Fin N) := Finset.univ.filter fun ℓ : Fin N ↦ k.val ≤ ℓ.val
  have hsupp : (∑ ℓ : Fin N, pascalUpperMatrix N w₀ k ℓ * W ^ (N - 1 - ℓ.val)) =
      ∑ ℓ ∈ S_ge, pascalUpperMatrix N w₀ k ℓ * W ^ (N - 1 - ℓ.val) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ℓ _ hℓ ↦ ?_
    simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    dsimp [pascalUpperMatrix]
    rw [ite_eq_right hℓ, zero_mul]
  rw [hsupp]
  refine Finset.sum_bij (fun s hs ↦ ⟨k.val + s, by rw [Finset.mem_range] at hs; omega⟩)
    ?_ ?_ ?_ ?_
  · intro s _
    simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro s₁ _ s₂ _ heq
    simp only [Fin.mk.injEq] at heq
    omega
  · intro ℓ hℓ
    simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    refine ⟨ℓ.val - k.val, Finset.mem_range.mpr (by dsimp [d]; omega), Fin.ext (by dsimp; omega)⟩
  · intro s hs
    rw [Finset.mem_range] at hs
    have hle : k.val ≤ k.val + s := Nat.le_add_right _ _
    simp only [pascalUpperMatrix, Matrix.of_apply, ite_eq_left hle, add_tsub_cancel_left]
    have hd_sub : N - 1 - (k.val + s) = d - s := by dsimp [d]; omega
    rw [hd_sub]
    ring

/-- Block-upper-triangular unipotent row-change matrix `L` over `Polynomial ℂ` connecting the
Taylor-shifted Sylvester matrix to the Sylvester matrix of the Taylor-shifted polynomials. -/
private noncomputable def sylvesterRowShiftMatrix (m n : ℕ) (w₀ : ℂ) :
    Matrix (Fin (m + n)) (Fin (m + n)) (Polynomial ℂ) :=
  Matrix.of fun r r' ↦
    if r.val < m then
      if r'.val < m ∧ r.val ≤ r'.val then
        Polynomial.C (((m - 1 - r.val).choose (r'.val - r.val) : ℂ) * w₀ ^ (r'.val - r.val))
      else
        0
    else
      if m ≤ r'.val ∧ r.val ≤ r'.val then
        Polynomial.C (((m + n - 1 - r.val).choose (r'.val - r.val) : ℂ) * w₀ ^ (r'.val - r.val))
      else
        0

private lemma det_sylvesterRowShiftMatrix (m n : ℕ) (w₀ : ℂ) :
    (sylvesterRowShiftMatrix m n w₀).det = 1 := by
  have htri : (sylvesterRowShiftMatrix m n w₀).IsUpperTriangular := by
    intro r r' hlt
    have hlt_val : r'.val < r.val := hlt
    dsimp [sylvesterRowShiftMatrix]
    by_cases hr : r.val < m
    · rw [ite_eq_left hr]
      have hnot : ¬ (r'.val < m ∧ r.val ≤ r'.val) := by omega
      rw [ite_eq_right hnot]
    · rw [ite_eq_right hr]
      have hnot : ¬ (m ≤ r'.val ∧ r.val ≤ r'.val) := by omega
      rw [ite_eq_right hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  by_cases hr : r.val < m
  · simp [sylvesterRowShiftMatrix, hr]
  · have hge : m ≤ r.val := le_of_not_gt hr
    simp [sylvesterRowShiftMatrix, hr, hge]

/-- Polynomial identity over `ℂ`: if two vectors `a, b : Fin N → ℂ` give identical linear
combinations of descending powers `W ^ (N - 1 - ℓ)` for all `W : ℂ`, then `a = b`. -/
private lemma eq_of_sum_mul_pow_eq {N : ℕ} {a b : Fin N → ℂ}
    (h : ∀ W : ℂ,
      (∑ ℓ : Fin N, a ℓ * W ^ (N - 1 - ℓ.val)) = ∑ ℓ : Fin N, b ℓ * W ^ (N - 1 - ℓ.val)) :
    a = b := by
  let Pa : Polynomial ℂ := ∑ ℓ : Fin N, Polynomial.C (a ℓ) * Polynomial.X ^ (N - 1 - ℓ.val)
  let Pb : Polynomial ℂ := ∑ ℓ : Fin N, Polynomial.C (b ℓ) * Polynomial.X ^ (N - 1 - ℓ.val)
  have hPa_eq_Pb : Pa = Pb := by
    refine Polynomial.funext fun W : ℂ ↦ ?_
    simpa [Pa, Pb, Polynomial.eval_finsetSum] using h W
  ext ℓ₀
  have hcoeff := congrArg (fun P : Polynomial ℂ ↦ P.coeff (N - 1 - ℓ₀.val)) hPa_eq_Pb
  have hcalc : ∀ c : Fin N → ℂ,
      (∑ ℓ : Fin N, Polynomial.C (c ℓ) * Polynomial.X ^ (N - 1 - ℓ.val)).coeff
        (N - 1 - ℓ₀.val) = c ℓ₀ := by
    intro c
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single ℓ₀]
    · simp
    · intro ℓ _ hne
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne_exp : N - 1 - ℓ₀.val ≠ N - 1 - ℓ.val := by
        have h1 := ℓ₀.isLt
        have h2 := ℓ.isLt
        have h3 : ℓ.val ≠ ℓ₀.val := Fin.val_ne_of_ne hne
        omega
      rw [ite_eq_right hne_exp]
    · intro hnot
      exact (hnot (Finset.mem_univ ℓ₀)).elim
  dsimp only [Pa, Pb] at hcoeff
  rwa [hcalc a, hcalc b] at hcoeff

/-- Translation invariance of the Sylvester resultant polynomial: for `h.natDegree ≤ n`,
`g.natDegree ≤ m`, and `z₀ ∈ ℂ`, the Sylvester resultant of the Taylor-shifted polynomials
`(h.comp (X + C z₀), g.comp (X + C z₀))` equals `(harmonicSylvesterPoly h g m n).comp (X + C z₀)`.
-/
private lemma harmonicSylvesterPoly_taylor_eq {h g : Polynomial ℂ} {m n : ℕ}
    (hh : h.natDegree ≤ n) (hg : g.natDegree ≤ m) (z₀ : ℂ) :
    harmonicSylvesterPoly (h.comp (Polynomial.X + Polynomial.C z₀))
        (g.comp (Polynomial.X + Polynomial.C z₀)) m n =
      (harmonicSylvesterPoly h g m n).comp (Polynomial.X + Polynomial.C z₀) := by
  let w₀ : ℂ := starRingEnd ℂ z₀
  let h₁ := h.comp (Polynomial.X + Polynomial.C z₀)
  let g₁ := g.comp (Polynomial.X + Polynomial.C z₀)
  have hh₁_deg : h₁.natDegree ≤ n := by
    have heq : h₁ = Polynomial.taylor z₀ h := rfl
    rw [heq, Polynomial.natDegree_taylor]
    exact hh
  have hg₁_deg : g₁.natDegree ≤ m := by
    have heq : g₁ = Polynomial.taylor z₀ g := rfl
    rw [heq, Polynomial.natDegree_taylor]
    exact hg
  let taylorHom : Polynomial ℂ →+* Polynomial ℂ := (Polynomial.taylorAlgHom z₀).toRingHom
  let S_shift := (harmonicSylvesterMatrix h g m n).map taylorHom
  let S₁ := harmonicSylvesterMatrix h₁ g₁ m n
  let U := pascalUpperMatrix (m + n) (Polynomial.C w₀)
  let L := sylvesterRowShiftMatrix m n w₀
  have hmat_eq : S_shift * U = L * S₁ := by
    refine Matrix.ext fun r ℓ ↦ ?_
    refine Polynomial.funext fun Z : ℂ ↦ ?_
    let rowL : Fin (m + n) → ℂ := fun c ↦ ((S_shift * U) r c).eval Z
    let rowR : Fin (m + n) → ℂ := fun c ↦ ((L * S₁) r c).eval Z
    suffices hrow : rowL = rowR from congrFun hrow ℓ
    refine eq_of_sum_mul_pow_eq fun W ↦ ?_
    have hLHS_eval : ∀ c : Fin (m + n),
        rowL c = ∑ k : Fin (m + n),
          (harmonicSylvesterMatrix h g m n r k).eval (Z + z₀) *
            pascalUpperMatrix (m + n) w₀ k c := by
      intro c
      simp only [rowL, Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul, S_shift,
        Matrix.map_apply]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· * ·) ?_ ?_
      · change ((Polynomial.taylor z₀) (harmonicSylvesterMatrix h g m n r k)).eval Z = _
        exact Polynomial.taylor_eval z₀ _ Z
      · dsimp [U, pascalUpperMatrix]
        split_ifs <;> simp
    have hLHS_sum : (∑ c : Fin (m + n), rowL c * W ^ (m + n - 1 - c.val)) =
        ∑ k : Fin (m + n), (harmonicSylvesterMatrix h g m n r k).eval (Z + z₀) *
          (W + w₀) ^ (m + n - 1 - k.val) := by
      simp_rw [hLHS_eval, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [← add_pow_eq_sum_pascalUpper k W w₀]
    have hRHS_eval : ∀ c : Fin (m + n),
        rowR c = ∑ r' : Fin (m + n),
          (L r r').eval Z * (S₁ r' c).eval Z := by
      intro c
      simp only [rowR, Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul]
    have hRHS_sum : (∑ c : Fin (m + n), rowR c * W ^ (m + n - 1 - c.val)) =
        ∑ r' : Fin (m + n), (L r r').eval Z *
          (∑ c : Fin (m + n), (S₁ r' c).eval Z * W ^ (m + n - 1 - c.val)) := by
      simp_rw [hRHS_eval, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hLHS_sum, hRHS_sum]
    rw [eval_sylvester_row_dot_powers hh hg (Z + z₀) (W + w₀) r]
    have hw_conj : starRingEnd ℂ (W + w₀) = starRingEnd ℂ W + z₀ := by
      simp [w₀, map_add]
    have hh₁_eval_Z : h₁.eval Z = h.eval (Z + z₀) := by simp [h₁]
    have hg₁_eval_Z : g₁.eval Z = g.eval (Z + z₀) := by simp [g₁]
    have hh₁_eval_W : h₁.eval (starRingEnd ℂ W) = h.eval (starRingEnd ℂ W + z₀) := by simp [h₁]
    have hg₁_eval_W : g₁.eval (starRingEnd ℂ W) = g.eval (starRingEnd ℂ W + z₀) := by simp [g₁]
    by_cases hr : r.val < m
    · rw [ite_eq_left hr, hw_conj]
      let eSplit : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
      rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
      have hbot_zero : (∑ j : Fin n, (L r (eSplit (Sum.inr j))).eval Z *
          (∑ c : Fin (m + n), (S₁ (eSplit (Sum.inr j)) c).eval Z * W ^ (m + n - 1 - c.val))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hv : (eSplit (Sum.inr j)).val = m + j.val := Fin.val_natAdd m j
          have hnot : ¬ (eSplit (Sum.inr j)).val < m := by omega
          simp [L, sylvesterRowShiftMatrix, hr, hnot]
      rw [hbot_zero, add_zero]
      have htop_sum : (∑ i : Fin m, (L r (eSplit (Sum.inl i))).eval Z *
          (∑ c : Fin (m + n), (S₁ (eSplit (Sum.inl i)) c).eval Z * W ^ (m + n - 1 - c.val))) =
          (∑ i : Fin m, pascalUpperMatrix m w₀ ⟨r.val, hr⟩ i * W ^ (m - 1 - i.val)) *
            (starRingEnd ℂ (h.eval (starRingEnd ℂ W + z₀)) + g.eval (Z + z₀)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hv : (eSplit (Sum.inl i)).val = i.val := Fin.val_castAdd n i
        have hi_lt : (eSplit (Sum.inl i)).val < m := hv ▸ i.isLt
        rw [eval_sylvester_row_dot_powers hh₁_deg hg₁_deg Z W (eSplit (Sum.inl i)),
          ite_eq_left hi_lt, hh₁_eval_W, hg₁_eval_Z]
        have hL_eval : (L r (eSplit (Sum.inl i))).eval Z =
            pascalUpperMatrix m w₀ ⟨r.val, hr⟩ i := by
          dsimp [L, sylvesterRowShiftMatrix, pascalUpperMatrix]
          rw [ite_eq_left hr]
          have hcond_iff : ((eSplit (Sum.inl i)).val < m ∧ r.val ≤ (eSplit (Sum.inl i)).val) ↔
              r.val ≤ i.val := by
            rw [hv]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨i.isLt, h⟩⟩
          by_cases hle : r.val ≤ i.val
          · rw [ite_eq_left (hcond_iff.mpr hle), ite_eq_left hle, Polynomial.eval_C, hv]
          · rw [ite_eq_right (mt hcond_iff.mp hle), ite_eq_right hle, Polynomial.eval_zero]
        rw [hL_eval, hv]
        ring
      rw [htop_sum, ← add_pow_eq_sum_pascalUpper ⟨r.val, hr⟩ W w₀]
    · rw [ite_eq_right hr, hw_conj]
      have hge : m ≤ r.val := le_of_not_gt hr
      let eSplit : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
      rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
      have htop_zero : (∑ i : Fin m, (L r (eSplit (Sum.inl i))).eval Z *
          (∑ c : Fin (m + n), (S₁ (eSplit (Sum.inl i)) c).eval Z * W ^ (m + n - 1 - c.val))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hv : (eSplit (Sum.inl i)).val = i.val := Fin.val_castAdd n i
          have hnot : ¬ m ≤ (eSplit (Sum.inl i)).val := by omega
          simp [L, sylvesterRowShiftMatrix, hr, hnot]
      rw [htop_zero, zero_add]
      have hbot_sum : (∑ j : Fin n, (L r (eSplit (Sum.inr j))).eval Z *
          (∑ c : Fin (m + n), (S₁ (eSplit (Sum.inr j)) c).eval Z * W ^ (m + n - 1 - c.val))) =
          (∑ j : Fin n, pascalUpperMatrix n w₀ ⟨r.val - m, by omega⟩ j * W ^ (n - 1 - j.val)) *
            (starRingEnd ℂ (g.eval (starRingEnd ℂ W + z₀)) + h.eval (Z + z₀)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hv : (eSplit (Sum.inr j)).val = m + j.val := Fin.val_natAdd m j
        have hj_not_lt : ¬ (eSplit (Sum.inr j)).val < m := by omega
        rw [eval_sylvester_row_dot_powers hh₁_deg hg₁_deg Z W (eSplit (Sum.inr j)),
          ite_eq_right hj_not_lt, hg₁_eval_W, hh₁_eval_Z]
        have hL_eval : (L r (eSplit (Sum.inr j))).eval Z =
            pascalUpperMatrix n w₀ ⟨r.val - m, by omega⟩ j := by
          dsimp [L, sylvesterRowShiftMatrix, pascalUpperMatrix]
          rw [ite_eq_right hr]
          have hcond_iff : (m ≤ (eSplit (Sum.inr j)).val ∧ r.val ≤ (eSplit (Sum.inr j)).val) ↔
              r.val - m ≤ j.val := by omega
          by_cases hle : r.val - m ≤ j.val
          · rw [ite_eq_left (hcond_iff.mpr hle), ite_eq_left hle, Polynomial.eval_C]
            have hchoose1 : m + n - 1 - r.val = n - 1 - (r.val - m) := by omega
            have hchoose2 : (eSplit (Sum.inr j)).val - r.val = j.val - (r.val - m) := by omega
            rw [hchoose1, hchoose2]
          · rw [ite_eq_right (mt hcond_iff.mp hle), ite_eq_right hle, Polynomial.eval_zero]
        rw [hL_eval, hv, Nat.add_sub_cancel_left]
        ring
      rw [hbot_sum, ← add_pow_eq_sum_pascalUpper ⟨r.val - m, by omega⟩ W w₀]
  have hdet_mul := congrArg Matrix.det hmat_eq
  rw [Matrix.det_mul, Matrix.det_mul, det_pascalUpperMatrix, det_sylvesterRowShiftMatrix,
    mul_one, one_mul] at hdet_mul
  have hmap_det : taylorHom (harmonicSylvesterMatrix h g m n).det = S_shift.det :=
    RingHom.map_det taylorHom (harmonicSylvesterMatrix h g m n)
  exact hdet_mul.symm.trans hmap_det.symm

/-- Key local multiplicity bound: at any zero `z₀` of `evalHarmonicPoly h g` with `1 ≤ m < n`,
`harmonicPolyZeroOrder h g z₀ ≤ (harmonicSylvesterPoly h g m n).rootMultiplicity z₀`. -/
private lemma harmonicPolyZeroOrder_le_rootMultiplicity_sylvester
    {h g : Polynomial ℂ} {m n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hg : g.degree = (m : WithBot ℕ))
    (hm : 1 ≤ m) (hmn : m < n) (z₀ : ℂ) :
    harmonicPolyZeroOrder h g z₀ ≤ (harmonicSylvesterPoly h g m n).rootMultiplicity z₀ := by
  by_cases hz₀ : evalHarmonicPoly h g z₀ = 0
  · let r := harmonicPolyZeroOrder h g z₀
    obtain ⟨_, _, _, hR_ne⟩ := degree_harmonicSylvesterPoly_eq hh hg hm hmn
    have hh_nat : h.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hh
    have hg_nat : g.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hg
    have hg_not_le : ¬ g.degree ≤ 0 :=
      hg ▸ not_le_of_gt (WithBot.coe_lt_coe.mpr (by omega : 0 < m))
    have hh_not_le : ¬ h.degree ≤ 0 :=
      hh ▸ not_le_of_gt (WithBot.coe_lt_coe.mpr (by omega : 0 < n))
    have hr_eq : r = min ((h - Polynomial.C (h.eval z₀)).rootMultiplicity z₀)
        ((g - Polynomial.C (g.eval z₀)).rootMultiplicity z₀) := by
      dsimp [r]
      rw [harmonicPolyZeroOrder_def, ite_eq_left hz₀, ite_eq_right hg_not_le,
        ite_eq_right hh_not_le]
    let h₁ := h.comp (Polynomial.X + Polynomial.C z₀)
    let g₁ := g.comp (Polynomial.X + Polynomial.C z₀)
    have h_dvd_p : ∀ (p q : Polynomial ℂ),
        r ≤ (p - Polynomial.C (p.eval z₀)).rootMultiplicity z₀ →
        p.eval z₀ + starRingEnd ℂ (q.eval z₀) = 0 →
        Polynomial.X ^ r ∣
          Polynomial.C (starRingEnd ℂ ((q.comp (Polynomial.X + Polynomial.C z₀)).coeff 0)) +
            p.comp (Polynomial.X + Polynomial.C z₀) := by
      intro p q hr_le hzero
      obtain ⟨u, hu⟩ := (pow_dvd_pow _ hr_le).trans (Polynomial.pow_rootMultiplicity_dvd _ z₀)
      have hcomp := congrArg (fun f : Polynomial ℂ ↦ f.comp (Polynomial.X + Polynomial.C z₀)) hu
      simp only [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp, add_sub_cancel_right] at hcomp
      have hq0 : (q.comp (Polynomial.X + Polynomial.C z₀)).coeff 0 = q.eval z₀ := by
        rw [Polynomial.coeff_zero_eq_eval_zero]; simp
      rw [hq0, eq_neg_of_add_eq_zero_right hzero, map_neg, add_comm, ← sub_eq_add_neg, hcomp]
      exact dvd_mul_right _ _
    have hzero_hg : h.eval z₀ + starRingEnd ℂ (g.eval z₀) = 0 := by
      simpa [evalHarmonicPoly_apply] using hz₀
    have hzero_gh : g.eval z₀ + starRingEnd ℂ (h.eval z₀) = 0 := by
      have h1 := congrArg (starRingEnd ℂ) hz₀
      rwa [map_zero, conj_evalHarmonicPoly, evalHarmonicPoly_apply] at h1
    have h_dvd_h₁ : Polynomial.X ^ r ∣ Polynomial.C (starRingEnd ℂ (g₁.coeff 0)) + h₁ :=
      h_dvd_p h g (hr_eq ▸ min_le_left _ _) hzero_hg
    have h_dvd_g₁ : Polynomial.X ^ r ∣ Polynomial.C (starRingEnd ℂ (h₁.coeff 0)) + g₁ :=
      h_dvd_p g h (hr_eq ▸ min_le_right _ _) hzero_gh
    let c_last : Fin (m + n) := ⟨m + n - 1, by omega⟩
    have hcol_dvd : ∀ row : Fin (m + n),
        Polynomial.X ^ r ∣ harmonicSylvesterMatrix h₁ g₁ m n row c_last := by
      intro row
      by_cases hrow : row.val < m
      · rw [harmonicSylvesterMatrix_top hrow]
        by_cases hc1 : c_last.val = n + row.val
        · rwa [ite_eq_left hc1]
        · have hnot : ¬ (row.val ≤ c_last.val ∧ c_last.val < n + row.val) := by
            dsimp [c_last] at hc1 ⊢; omega
          rw [ite_eq_right hc1, ite_eq_right hnot]; exact dvd_zero _
      · rw [harmonicSylvesterMatrix_bot (le_of_not_gt hrow)]
        by_cases hc1 : c_last.val = m + (row.val - m)
        · rwa [ite_eq_left hc1]
        · have hnot : ¬ (row.val - m ≤ c_last.val ∧ c_last.val < m + (row.val - m)) := by
            dsimp [c_last] at hc1 ⊢; omega
          rw [ite_eq_right hc1, ite_eq_right hnot]; exact dvd_zero _
    have hdet_dvd : Polynomial.X ^ r ∣ harmonicSylvesterPoly h₁ g₁ m n := by
      rw [harmonicSylvesterPoly, Matrix.det_apply']
      refine Finset.dvd_sum fun σ _ ↦ dvd_mul_of_dvd_right ?_ _
      exact dvd_trans (hcol_dvd (σ c_last))
        (Finset.dvd_prod_of_mem (fun i ↦ harmonicSylvesterMatrix h₁ g₁ m n (σ i) i)
          (Finset.mem_univ c_last))
    rw [harmonicSylvesterPoly_taylor_eq hh_nat.le hg_nat.le z₀] at hdet_dvd
    have hdvd_R : (Polynomial.X - Polynomial.C z₀) ^ r ∣ harmonicSylvesterPoly h g m n := by
      obtain ⟨Q, hQ⟩ := hdet_dvd
      have hunshift := congrArg (fun p : Polynomial ℂ ↦ p.comp (Polynomial.X - Polynomial.C z₀)) hQ
      simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp] at hunshift
      rw [hunshift]; exact dvd_mul_right _ _
    exact (Polynomial.le_rootMultiplicity_iff hR_ne).mpr hdvd_R
  · rw [harmonicPolyZeroOrder_eq_zero_of_ne_zero hz₀]; exact Nat.zero_le _

/-- Helper bounding the sum of root multiplicities of any polynomial over any `Finset`. -/
private lemma sum_rootMultiplicity_le_natDegree (P : Polynomial ℂ) (S : Finset ℂ) :
    (∑ z ∈ S, P.rootMultiplicity z) ≤ P.natDegree := by
  classical
  have hsub : S.filter (fun z ↦ z ∈ P.roots) ⊆ P.roots.toFinset :=
    fun z hz ↦ Multiset.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
  have hsum_eq : (∑ z ∈ S, P.rootMultiplicity z) =
      ∑ z ∈ S.filter (fun z ↦ z ∈ P.roots), P.rootMultiplicity z := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun z hzS hnot ↦ ?_).symm
    rw [Finset.mem_filter, not_and] at hnot
    rw [← Polynomial.count_roots, Multiset.count_eq_zero_of_notMem (hnot hzS)]
  have htoFinset_sum : (∑ z ∈ P.roots.toFinset, P.rootMultiplicity z) = Multiset.card P.roots := by
    simp_rw [← Polynomial.count_roots]; exact Multiset.toFinset_sum_count_eq P.roots
  calc
    (∑ z ∈ S, P.rootMultiplicity z) =
        ∑ z ∈ S.filter (fun z ↦ z ∈ P.roots), P.rootMultiplicity z := hsum_eq
    _ ≤ ∑ z ∈ P.roots.toFinset, P.rootMultiplicity z := Finset.sum_le_sum_of_subset hsub
    _ = Multiset.card P.roots := htoFinset_sum
    _ ≤ P.natDegree := Polynomial.card_roots' P

/-- **Wilmshurst's Theorem (counting multiplicities)**: for `h, g : Polynomial ℂ` with
`h.degree = n` and `g.degree < n`, the sum of `harmonicPolyZeroOrder h g z` over all zeros `z ∈ ℂ`
of `evalHarmonicPoly h g` is at most `n ^ 2`, proved under standard Lean axioms. -/
theorem wilmshurst_sum_zeroOrder_le {h g : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hmn : g.degree < (n : WithBot ℕ)) :
    (∑ z ∈ (wilmshurst_zeros_finite hh hmn).toFinset, harmonicPolyZeroOrder h g z) ≤ n ^ 2 := by
  set Z := (wilmshurst_zeros_finite hh hmn).toFinset
  by_cases hg0 : g.degree ≤ 0
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hcard0 : {z : ℂ | evalHarmonicPoly h g z = 0}.ncard ≤ 0 :=
        (wilmshurst_base_of_degree_le_zero hh hg0 hmn).2
      have hempty : {z : ℂ | evalHarmonicPoly h g z = 0} = ∅ :=
        (Set.ncard_eq_zero (wilmshurst_zeros_finite hh hmn)).mp (Nat.eq_zero_of_le_zero hcard0)
      have hZ_empty : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        have hmem : z ∈ {w : ℂ | evalHarmonicPoly h g w = 0} := (Set.Finite.mem_toFinset _).mp hz
        rwa [hempty] at hmem
      rw [hZ_empty, Finset.sum_empty]; exact Nat.zero_le _
    · let P := h + Polynomial.C (starRingEnd ℂ (g.eval 0))
      have hdegP : P.degree = (n : WithBot ℕ) := by
        dsimp only [P]; rw [Polynomial.degree_add_C (hh ▸ WithBot.coe_lt_coe.mpr hn_pos)]; exact hh
      have hnatP : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hdegP
      have hsum_eq : (∑ z ∈ Z, harmonicPolyZeroOrder h g z) = ∑ z ∈ Z, P.rootMultiplicity z :=
        Finset.sum_congr rfl fun z hz ↦ by
          have hz0 : evalHarmonicPoly h g z = 0 := (Set.Finite.mem_toFinset _).mp hz
          rw [harmonicPolyZeroOrder_def, ite_eq_left hz0, ite_eq_left hg0]
      rw [hsum_eq]
      exact (sum_rootMultiplicity_le_natDegree P Z).trans (hnatP.trans_le (by nlinarith))
  · push Not at hg0
    have hg_ne : g ≠ 0 := Polynomial.ne_zero_of_degree_gt hg0
    let m : ℕ := g.natDegree
    have hg_deg : g.degree = (m : WithBot ℕ) := Polynomial.degree_eq_natDegree hg_ne
    have hm_pos : 1 ≤ m := by rw [hg_deg] at hg0; exact_mod_cast hg0
    have hmn_nat : m < n := by rw [hg_deg] at hmn; exact_mod_cast hmn
    obtain ⟨_, hR_nat, _, _⟩ := degree_harmonicSylvesterPoly_eq hh hg_deg hm_pos hmn_nat
    let R := harmonicSylvesterPoly h g m n
    calc
      (∑ z ∈ Z, harmonicPolyZeroOrder h g z) ≤ ∑ z ∈ Z, R.rootMultiplicity z :=
        Finset.sum_le_sum fun z _ ↦
          harmonicPolyZeroOrder_le_rootMultiplicity_sylvester hh hg_deg hm_pos hmn_nat z
      _ ≤ R.natDegree := sum_rootMultiplicity_le_natDegree R Z
      _ = n ^ 2 := hR_nat

/-- **Wilmshurst's Theorem (co-analytic dominant form, counting multiplicities)**: for
`h, g : Polynomial ℂ` with `g.degree = n` and `h.degree < n`, the sum of
`harmonicPolyZeroOrder h g z` over all zeros `z ∈ ℂ` of `evalHarmonicPoly h g` is at most `n ^ 2`,
proved under standard Lean axioms. -/
theorem wilmshurst_sum_zeroOrder_le_of_lt_degree_right {h g : Polynomial ℂ} {n : ℕ}
    (hg : g.degree = (n : WithBot ℕ)) (hmn : h.degree < (n : WithBot ℕ)) :
    (∑ z ∈ (wilmshurst_ncard_zeros_le_of_lt_degree_right hg hmn).1.toFinset,
      harmonicPolyZeroOrder h g z) ≤ n ^ 2 := by
  have hfin_eq : (wilmshurst_ncard_zeros_le_of_lt_degree_right hg hmn).1.toFinset =
      (wilmshurst_zeros_finite hg hmn).toFinset := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← conj_evalHarmonicPoly h g z,
      map_eq_zero]
  rw [hfin_eq]
  simp_rw [harmonicPolyZeroOrder_swap g h]
  exact wilmshurst_sum_zeroOrder_le hg hmn

/-! ### Section 5: Equal-degree infinite-zero phenomenon and `n = 2` sharpness witness -/

/-- When the strict degree inequality `g.degree < h.degree` is relaxed to equality
`h.degree = g.degree = n` (`1 ≤ n`), a non-identically-zero harmonic polynomial
`evalHarmonicPoly h g` can have infinitely many zeros in `ℂ`: specifically, `h = X ^ n` and
`g = -X ^ n` both have degree `n`, do not vanish identically on `ℂ`, and vanish on the entire real
axis. -/
theorem exists_equal_degree_harmonicPoly_infinite_zeros {n : ℕ} (hn : 1 ≤ n) :
    ∃ h g : Polynomial ℂ,
      h.degree = (n : WithBot ℕ) ∧
        g.degree = (n : WithBot ℕ) ∧
        (∃ z : ℂ, evalHarmonicPoly h g z ≠ 0) ∧
        {z : ℂ | evalHarmonicPoly h g z = 0}.Infinite := by
  refine ⟨Polynomial.X ^ n, -(Polynomial.X ^ n), by simp, by simp, ?_, ?_⟩
  · let θ : ℝ := Real.pi / (2 * (n : ℝ))
    let z₀ : ℂ := Complex.exp (↑θ * Complex.I)
    refine ⟨z₀, ?_⟩
    rw [evalHarmonicPoly_apply, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_pow,
      Polynomial.eval_X, map_neg, map_pow]
    have hz₀_pow : z₀ ^ n = Complex.I := by
      dsimp [z₀, θ]; rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (↑(Real.pi / (2 * (n : ℝ))) * Complex.I) =
          (↑Real.pi / 2) * Complex.I := by
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hn_ne]
      rw [harg, Complex.exp_pi_div_two_mul_I]
    have hconj_pow : (starRingEnd ℂ z₀) ^ n = -Complex.I := by
      rw [← map_pow, hz₀_pow, Complex.conj_I]
    rw [hz₀_pow, hconj_pow, neg_neg]
    intro h2I
    have him := congrArg Complex.im h2I; simp at him
  · have hreal_sub : Set.range ((↑) : ℝ → ℂ) ⊆
        {z : ℂ | evalHarmonicPoly (Polynomial.X ^ n) (-(Polynomial.X ^ n)) z = 0} := by
      rintro z ⟨x, rfl⟩; simp [Set.mem_ofPred_eq, evalHarmonicPoly_apply]
    exact (Set.infinite_range_of_injective Complex.ofReal_injective).mono hreal_sub

/-- Explicit sharpness of Wilmshurst's `n ^ 2` bound for `n = 2` (Bshouty–Hengartner–Suez /
Wilmshurst): for `h = X ^ 2` (degree `2`) and `g = 2 * X` (degree `1 < 2`), the harmonic
polynomial `evalHarmonicPoly (X ^ 2) (2 * X)` has `4 = 2 ^ 2` distinct zeros in `ℂ`, namely `0`,
`-2`, `1 + I * √3`, and `1 - I * √3`. -/
theorem wilmshurst_sharp_deg_two :
    let h : Polynomial ℂ := Polynomial.X ^ 2
    let g : Polynomial ℂ := 2 * Polynomial.X
    h.degree = (2 : WithBot ℕ) ∧
      g.degree < (2 : WithBot ℕ) ∧
      {z : ℂ | evalHarmonicPoly h g z = 0}.ncard = 2 ^ 2 := by
  dsimp only
  have hh_deg : (Polynomial.X ^ 2 : Polynomial ℂ).degree = (2 : WithBot ℕ) := by simp
  have hg_deg : (2 * Polynomial.X : Polynomial ℂ).degree < (2 : WithBot ℕ) := by
    have h2 : (2 * Polynomial.X : Polynomial ℂ) = Polynomial.C 2 * Polynomial.X := by
      simp [Polynomial.C_ofNat]
    rw [h2, Polynomial.degree_C_mul_X (by norm_num)]; decide
  refine ⟨hh_deg, hg_deg, ?_⟩
  let r₃ : ℝ := Real.sqrt 3
  let z₀ : ℂ := 0
  let z₁ : ℂ := -2
  let z₂ : ℂ := ⟨1, r₃⟩
  let z₃ : ℂ := ⟨1, -r₃⟩
  have hr₃_sq : r₃ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hset_eq :
      {z : ℂ | evalHarmonicPoly (Polynomial.X ^ 2) (2 * Polynomial.X) z = 0} =
        ({z₀, z₁, z₂, z₃} : Set ℂ) := by
    ext z
    simp only [Set.mem_ofPred_eq, evalHarmonicPoly_apply, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, map_mul, map_ofNat, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro hz
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.conj_re,
        Complex.im_ofNat, Complex.conj_im, sub_zero, Complex.zero_re,
        Complex.add_im, Complex.mul_im, zero_mul, add_zero, Complex.zero_im] at hre him
      have him_fac : z.im * (z.re - 1) = 0 := by linarith
      rcases mul_eq_zero.mp him_fac with him0 | hre1
      · rw [him0] at hre
        have hre_fac : z.re * (z.re + 2) = 0 := by linarith
        rcases mul_eq_zero.mp hre_fac with hre0 | hre_neg2
        · exact Or.inl (Complex.ext hre0 him0)
        · exact Or.inr (Or.inl (Complex.ext (by simp [z₁]; linarith) (by simp [z₁, him0])))
      · have hre_val : z.re = 1 := by linarith
        rw [hre_val] at hre
        have him_sq : z.im ^ 2 = r₃ ^ 2 := by rw [hr₃_sq]; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him_pos | him_neg
        · exact Or.inr (Or.inr (Or.inl (Complex.ext hre_val him_pos)))
        · exact Or.inr (Or.inr (Or.inr (Complex.ext hre_val him_neg)))
    · rintro (rfl | rfl | rfl | rfl)
      · simp [z₀]
      · simp only [z₁, map_neg, map_ofNat]; norm_num
      · exact Complex.ext (by simp [z₂, sq]; nlinarith [hr₃_sq]) (by simp [z₂, sq]; ring)
      · exact Complex.ext (by simp [z₃, sq]; nlinarith [hr₃_sq]) (by simp [z₃, sq]; ring)
  rw [hset_eq]
  have hr₃_pos : 0 < r₃ := Real.sqrt_pos.mpr (by norm_num)
  have h01 : z₀ ≠ z₁ := fun h ↦ by have := congrArg Complex.re h; norm_num [z₀, z₁] at this
  have h02 : z₀ ≠ z₂ := fun h ↦ by have := congrArg Complex.re h; norm_num [z₀, z₂] at this
  have h03 : z₀ ≠ z₃ := fun h ↦ by have := congrArg Complex.re h; norm_num [z₀, z₃] at this
  have h12 : z₁ ≠ z₂ := fun h ↦ by have := congrArg Complex.re h; norm_num [z₁, z₂] at this
  have h13 : z₁ ≠ z₃ := fun h ↦ by have := congrArg Complex.re h; norm_num [z₁, z₃] at this
  have h23 : z₂ ≠ z₃ := fun h ↦ by have := congrArg Complex.im h; simp [z₂, z₃] at this; linarith
  rw [Set.ncard_insert_of_notMem (by simp [h01, h02, h03]),
    Set.ncard_insert_of_notMem (by simp [h12, h13]),
    Set.ncard_pair h23]
  norm_num

end Papers.arxiv_2503_08105
