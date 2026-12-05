module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas, Sadok
   Kallel, "Constrained polynomial roots and a modulated approach to Schur stability",
   arXiv:2503.11252, https://arxiv.org/abs/2503.11252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11252.Algorithm
public import Papers.arxiv_2503_11252.DegreeTwo

import Mathlib.Topology.Algebra.Polynomial

/-!
# Quintic Benchmark and Delayed Cournot Oligopoly Applications (`arXiv:2503.11252`, Section 6)

Formalization of Examples 6.1 and 6.2 (`\label{Sec-Applications}`, lines 866–983) of Ziyad
AlSharawi, Jose S. Cánovas, and Sadok Kallel, *"Constrained polynomial roots and a modulated
approach to Schur stability"* (`arXiv:2503.11252v1`, `RevisedV4.tex`), proved under standard Lean
axioms:

1. **Numerical quintic benchmark**:
   `exampleOneCoeffs`, `exampleOnePoly`, existence of a real root in $(0, 1)$, Jury necessary
   conditions (`exampleOnePoly_has_root_in_Ioo_and_necessary`), explicit closed-form verification of
   all five iterates in Table 3 (`exampleOne_iterCoeffs_steps`, `exampleOne_l1_sums`), and Schur
   stability `isSchurStablePoly_exampleOnePoly`.
2. **Delayed Cournot oligopoly (`\label{Ex-2}`, `\eqref{Eq-Theocharis}`)**:
   the delayed $N$-firm Cournot map `cournotDelayedMap`, interior Cournot equilibrium
   `cournotEquilibrium` (under symmetric marginal costs), its Fréchet-derivative Jacobian
   `cournotJacobian` with characteristic-polynomial factorizations for $N = 2$
   (`charpoly_cournotJacobian_two`) and $N = 3$ (`charpoly_cournotJacobian_three`), Schur
   stability of the eigenvalue factors `cournotPoly1`, `cournotPoly2`, and `cournotPoly3` via the
   $\ell_1$-criterion and $k$-step companion decay (`isSchurStablePoly_cournotPoly3`), and local
   asymptotic stability of the delayed Cournot equilibrium for $N = 2$ and $N = 3$.

## Main declarations

- `Papers.arxiv_2503_11252.exampleOneCoeffs`, `Papers.arxiv_2503_11252.exampleOnePoly`,
  `Papers.arxiv_2503_11252.exampleOnePoly_has_root_in_Ioo_and_necessary`,
  `Papers.arxiv_2503_11252.exampleOne_iterCoeffs_steps`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_exampleOnePoly`
- `Papers.arxiv_2503_11252.cournotDelayedMap`,
  `Papers.arxiv_2503_11252.cournotDelayCoeffs`,
  `Papers.arxiv_2503_11252.cournotPoly1`, `Papers.arxiv_2503_11252.cournotPoly2`,
  `Papers.arxiv_2503_11252.cournotPoly3`,
  `Papers.arxiv_2503_11252.cournotJacobian`,
  `Papers.arxiv_2503_11252.charpoly_cournotJacobian_two`,
  `Papers.arxiv_2503_11252.charpoly_cournotJacobian_three`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_cournotPoly1`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_cournotPoly2`,
  `Papers.arxiv_2503_11252.isSchurStablePoly_cournotPoly3`

## Source correspondence

Corresponds to `RevisedV4.tex` (`arXiv:2503.11252v1`), Section 6:

- Example 6.1 (`\label{Ex-1}`, `\eqref{Eq-Example-p(x)}`,
  lines 871–932).
- Example 6.2 (`\label{Ex-2}`, `\eqref{Eq-Theocharis}`, lines 934–983).

## Formalization Notes

In `RevisedV4.tex` Example 6.2 (`\eqref{Eq-Theocharis}`, lines 937 and 941), the aggregate
competitor output term is printed as $\sum_{j=1}^N (x^j - x^i)$ instead of
$(\sum_{j=1}^N x^j) - x^i = \sum_{j \ne i} x^j$. `cournotDelayedMap` formalizes the standard
Cournot total-competitor term $\sum_{j \ne i} x^j_{n-k}$; the discrepancy is documented with a
counterexample in `README.md#formalization-notes` and `Papers/arxiv_2503_11252/Errata.lean`.
-/

public section

namespace Papers.arxiv_2503_11252

open PaperLib

/-! ### 1. Example 6.1: Quintic Numerical Benchmark -/

/-- Coefficient tuple `![-1/2, -1/2, 0, 0, 1/2]` for $p(x) = x^5 + \frac{1}{2} x^4 -
\frac{1}{2} x - \frac{1}{2}$. -/
noncomputable def exampleOneCoeffs : Fin 5 → ℝ :=
  ![-1 / 2, -1 / 2, 0, 0, 1 / 2]

theorem exampleOneCoeffs_def :
    exampleOneCoeffs = ![-1 / 2, -1 / 2, 0, 0, 1 / 2] := by rfl

/-- The quintic polynomial $p(x) = x^5 + \frac{1}{2} x^4 - \frac{1}{2} x - \frac{1}{2}$ of
Example 6.1. -/
noncomputable def exampleOnePoly : Polynomial ℝ :=
  TauCeti.Polynomial.monicOfCoeff exampleOneCoeffs

theorem exampleOnePoly_def :
    exampleOnePoly = TauCeti.Polynomial.monicOfCoeff exampleOneCoeffs := by rfl

/-- Polynomial expansion of `exampleOnePoly`. -/
theorem exampleOnePoly_eq :
    exampleOnePoly =
      Polynomial.X ^ 5 + Polynomial.C (1 / 2) * Polynomial.X ^ 4 -
        Polynomial.C (1 / 2) * Polynomial.X - Polynomial.C (1 / 2) := by
  have hmonic :
      (Polynomial.X ^ 5 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 4 -
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X - Polynomial.C (1 / 2 : ℝ)).Monic := by
    have hlt : (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 4 -
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X - Polynomial.C (1 / 2 : ℝ)).degree <
        ((5 : ℕ) : WithBot ℕ) := by
      compute_degree!
    have heq : (Polynomial.X ^ 5 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 4 -
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X - Polynomial.C (1 / 2 : ℝ)) =
        Polynomial.X ^ 5 + (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 4 -
          Polynomial.C (1 / 2 : ℝ) * Polynomial.X - Polynomial.C (1 / 2 : ℝ)) := by
      ring
    rw [heq]
    exact Polynomial.monic_X_pow_add hlt
  have hdeg :
      (Polynomial.X ^ 5 + Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 4 -
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X - Polynomial.C (1 / 2 : ℝ)).natDegree = 5 := by
    compute_degree!
  have hback := TauCeti.Polynomial.monicOfCoeff_coeff hmonic hdeg
  rw [← hback, exampleOnePoly_def]
  congr 1
  ext i
  fin_cases i
  · rw [exampleOneCoeffs_def]
    simp only [Fin.zero_eta, Fin.isValue, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, Polynomial.mul_coeff_zero,
      Polynomial.coeff_C_zero, mul_zero, add_zero, Polynomial.coeff_X_zero, sub_self, zero_sub,
      Matrix.cons_val_zero]
    norm_num
  · rw [exampleOneCoeffs_def]
    simp only [Fin.mk_one, Fin.isValue, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, Polynomial.coeff_C_mul, mul_zero,
      add_zero, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, zero_sub, Polynomial.coeff_C_succ,
      sub_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  · rw [exampleOneCoeffs_def]
    simp only [Fin.reduceFinMk, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
      Polynomial.coeff_C_succ, sub_zero, Matrix.cons_val_two]
    norm_num
  · rw [exampleOneCoeffs_def]
    simp only [Fin.reduceFinMk, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
      Polynomial.coeff_C_succ, sub_zero, Matrix.cons_val_three]
    norm_num
  · rw [exampleOneCoeffs_def]
    simp only [Fin.reduceFinMk, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_C_mul, mul_one,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_succ, sub_zero, Matrix.cons_val_four]
    norm_num

/-- Evaluation formula for `exampleOnePoly`. -/
theorem eval_exampleOnePoly (x : ℝ) :
    exampleOnePoly.eval x = x ^ 5 + (1 / 2 : ℝ) * x ^ 4 - (1 / 2 : ℝ) * x - 1 / 2 := by
  rw [exampleOnePoly_eq]
  simp [sub_eq_add_neg]

/-- `exampleOnePoly` has a real root strictly inside $(0, 1)$, and satisfies the three Jury
necessary conditions $|p(0)| < 1$, $0 < p(1)$, and $0 < (-1)^5 p(-1)$. -/
theorem exampleOnePoly_has_root_in_Ioo_and_necessary :
    (∃ r ∈ Set.Ioo (0 : ℝ) 1, exampleOnePoly.eval r = 0) ∧
      |exampleOnePoly.eval 0| < 1 ∧
      0 < exampleOnePoly.eval 1 ∧
      0 < (-1 : ℝ) ^ 5 * exampleOnePoly.eval (-1) := by
  have hp0 : exampleOnePoly.eval 0 = -1 / 2 := by rw [eval_exampleOnePoly]; norm_num
  have hp1 : exampleOnePoly.eval 1 = 1 / 2 := by rw [eval_exampleOnePoly]; norm_num
  have hpm1 : exampleOnePoly.eval (-1) = -1 / 2 := by rw [eval_exampleOnePoly]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (exampleOnePoly.eval 0) (exampleOnePoly.eval 1) := by
    rw [hp0, hp1]; norm_num
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      (Polynomial.continuousOn (p := exampleOnePoly)) hmem
  change exampleOnePoly.eval r = 0 at hr_eq
  have hr_ne0 : r ≠ 0 := fun h ↦ by rw [h] at hr_eq; rw [hp0] at hr_eq; norm_num at hr_eq
  have hr_ne1 : r ≠ 1 := fun h ↦ by rw [h] at hr_eq; rw [hp1] at hr_eq; norm_num at hr_eq
  refine ⟨⟨r, ⟨lt_of_le_of_ne hr_mem.1 hr_ne0.symm, lt_of_le_of_ne hr_mem.2 hr_ne1⟩, hr_eq⟩,
    ?_, ?_, ?_⟩
  · rw [hp0]; norm_num
  · rw [hp1]; norm_num
  · rw [hpm1]; norm_num

/-- Exact Table 3 iterates of `iterCoeffs exampleOneCoeffs` for steps
`m = 0, 1, 2, 3, 4` (`Step 1` to `Step 5` in the paper). -/
theorem exampleOne_iterCoeffs_steps :
    iterCoeffs exampleOneCoeffs 0 = ![1 / 2, 1 / 2, 0, 0, -1 / 2] ∧
    iterCoeffs exampleOneCoeffs 1 = ![-1 / 4, 1 / 4, 1 / 2, 0, 1 / 4] ∧
    iterCoeffs exampleOneCoeffs 2 = ![1 / 8, -1 / 8, 1 / 4, 1 / 2, -1 / 8] ∧
    iterCoeffs exampleOneCoeffs 3 = ![-1 / 16, 1 / 16, -1 / 8, 1 / 4, 9 / 16] ∧
    iterCoeffs exampleOneCoeffs 4 = ![9 / 32, 7 / 32, 1 / 16, -1 / 8, -1 / 32] := by
  have h0 : iterCoeffs exampleOneCoeffs 0 = ![1 / 2, 1 / 2, 0, 0, -1 / 2] := by
    ext r; fin_cases r <;> norm_num [exampleOneCoeffs_def]
  have h1 : iterCoeffs exampleOneCoeffs 1 = ![-1 / 4, 1 / 4, 1 / 2, 0, 1 / 4] := by
    ext r; fin_cases r <;>
    · rw [iterCoeffs_succ_apply, h0]; norm_num [exampleOneCoeffs_def]
  have h2 : iterCoeffs exampleOneCoeffs 2 = ![1 / 8, -1 / 8, 1 / 4, 1 / 2, -1 / 8] := by
    ext r; fin_cases r <;>
    · rw [iterCoeffs_succ_apply, h1]; norm_num [exampleOneCoeffs_def]
  have h3 : iterCoeffs exampleOneCoeffs 3 = ![-1 / 16, 1 / 16, -1 / 8, 1 / 4, 9 / 16] := by
    ext r; fin_cases r <;>
    · rw [iterCoeffs_succ_apply, h2]; norm_num [exampleOneCoeffs_def]
  have h4 : iterCoeffs exampleOneCoeffs 4 = ![9 / 32, 7 / 32, 1 / 16, -1 / 8, -1 / 32] := by
    ext r; fin_cases r <;>
    · rw [iterCoeffs_succ_apply, h3]; norm_num [exampleOneCoeffs_def]
  exact ⟨h0, h1, h2, h3, h4⟩

/-- Exact $\ell_1$-norms of the five polynomials `iterPoly exampleOneCoeffs m` ($m = 0, \dots, 4$)
in Table 3. -/
theorem exampleOne_l1_sums :
    (∑ r : Fin 5, |iterCoeffs exampleOneCoeffs 0 r| = 3 / 2) ∧
    (∑ r : Fin 5, |iterCoeffs exampleOneCoeffs 1 r| = 5 / 4) ∧
    (∑ r : Fin 5, |iterCoeffs exampleOneCoeffs 2 r| = 9 / 8) ∧
    (∑ r : Fin 5, |iterCoeffs exampleOneCoeffs 3 r| = 17 / 16) ∧
    (∑ r : Fin 5, |iterCoeffs exampleOneCoeffs 4 r| = 23 / 32) := by
  rcases exampleOne_iterCoeffs_steps with ⟨h0, h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · first | rw [h0] | rw [h1] | rw [h2] | rw [h3] | rw [h4]
    rw [Fin.sum_univ_five]
    norm_num

/-- `exampleOnePoly` is Schur-stable, deduced at iteration depth `m = 4` (`Step 5` of Table 3,
with $\ell_1$-norm $1 + 23/32 < 2$). -/
theorem isSchurStablePoly_exampleOnePoly : IsSchurStablePoly exampleOnePoly := by
  rw [exampleOnePoly_def]
  refine isSchurStablePoly_of_iterCoeffs_sum_lt_one (m := 4) ?_
  rw [exampleOne_l1_sums.2.2.2.2]
  norm_num

/-! ### 2. Example 6.2: Delayed Cournot Oligopoly -/

/-- Delayed $N$-firm Cournot oligopoly map with adaptive weight $\lambda$, constant marginal costs
`c`, demand intercept/slope ratio `(a - c i) / (2 * b)`, and competitor delay $k \ge 0$ (`u m i`
records competitor $i$ at lag $m$ steps in the past, $m \in \{0, \dots, k\}$). -/
noncomputable def cournotDelayedMap (N k : ℕ) (a b lam : ℝ) (c : Fin N → ℝ)
    (u : Fin (k + 1) → Fin N → ℝ) : Fin (k + 1) → Fin N → ℝ :=
  fun m i ↦
    if hm : m.1 = 0 then
      max 0 ((1 - lam) * u 0 i +
        lam * ((a - c i) / (2 * b) -
          (1 / 2) * ∑ j : Fin N, if j = i then 0 else u ⟨k, by omega⟩ j))
    else
      u ⟨m.1 - 1, by omega⟩ i

theorem cournotDelayedMap_def (N k : ℕ) (a b lam : ℝ) (c : Fin N → ℝ) :
    cournotDelayedMap N k a b lam c = fun u m i ↦
      if hm : m.1 = 0 then
        max 0 ((1 - lam) * u 0 i +
          lam * ((a - c i) / (2 * b) -
            (1 / 2) * ∑ j : Fin N, if j = i then 0 else u ⟨k, by omega⟩ j))
      else
        u ⟨m.1 - 1, by omega⟩ i := by rfl

/-- Symmetric interior Cournot equilibrium state vector `(fun _ _ ↦ (a - c₀) / (b * (N + 1)))`
when all $N$ firms share constant marginal cost `c₀`. -/
noncomputable def cournotEquilibrium (N k : ℕ) (a b c₀ : ℝ) : Fin (k + 1) → Fin N → ℝ :=
  fun _ _ ↦ (a - c₀) / (b * ((N : ℝ) + 1))

theorem cournotEquilibrium_def (N k : ℕ) (a b c₀ : ℝ) :
    cournotEquilibrium N k a b c₀ = fun _ _ ↦ (a - c₀) / (b * ((N : ℝ) + 1)) := by rfl

/-- Under `0 ≤ (a - c₀) / (b * (N + 1))` and `b ≠ 0`, `cournotEquilibrium N k a b c₀` is a
fixed point of `cournotDelayedMap N k a b lam (fun _ ↦ c₀)`. -/
theorem cournotDelayedMap_fixedPt {N k : ℕ} {a b lam c₀ : ℝ} (hb : b ≠ 0)
    (hx_nonneg : 0 ≤ (a - c₀) / (b * ((N : ℝ) + 1))) :
    cournotDelayedMap N k a b lam (fun _ ↦ c₀) (cournotEquilibrium N k a b c₀) =
      cournotEquilibrium N k a b c₀ := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  ext m i
  rw [cournotDelayedMap_def, cournotEquilibrium_def]
  dsimp only
  split_ifs with hm
  · have hsum : (∑ j : Fin N, if j = i then (0 : ℝ) else (a - c₀) / (b * ((N : ℝ) + 1))) =
        ((N : ℝ) - 1) * ((a - c₀) / (b * ((N : ℝ) + 1))) := by
      have hcard : (Finset.univ.erase i : Finset (Fin N)).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hfil : Finset.filter (fun j : Fin N ↦ j ≠ i) Finset.univ = Finset.univ.erase i := by
        ext j; simp [Finset.mem_erase]
      have hite : (∑ j : Fin N, if j = i then (0 : ℝ) else (a - c₀) / (b * ((N : ℝ) + 1))) =
          ∑ j : Fin N, if j ≠ i then (a - c₀) / (b * ((N : ℝ) + 1)) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj]
      rw [hite, ← Finset.sum_filter, hfil, Finset.sum_const, hcard]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact Fin.elim0 i
      · rw [nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
    have hexpr : (1 - lam) * ((a - c₀) / (b * ((N : ℝ) + 1))) +
        lam * ((a - c₀) / (2 * b) - (1 / 2) * (((N : ℝ) - 1) *
          ((a - c₀) / (b * ((N : ℝ) + 1))))) = (a - c₀) / (b * ((N : ℝ) + 1)) := by
      field_simp [hb, hN1]
      ring
    rw [hsum, hexpr, max_eq_right hx_nonneg]
  · rfl

/-- Jacobian matrix of `cournotDelayedMap` at an interior positive equilibrium (where `max 0` is
strictly positive): index `(m, i) : Fin (k + 1) × Fin N` represents firm `i` at lag `m`. -/
noncomputable def cournotJacobian (N k : ℕ) (lam : ℝ) :
    Matrix (Fin (k + 1) × Fin N) (Fin (k + 1) × Fin N) ℝ :=
  Matrix.of fun r s ↦
    if r.1.1 = 0 then
      (if s.1.1 = 0 ∧ s.2 = r.2 then 1 - lam else 0) +
        (if s.1.1 = k ∧ s.2 ≠ r.2 then -lam / 2 else 0)
    else
      if s.1.1 = r.1.1 - 1 ∧ s.2 = r.2 then 1 else 0

theorem cournotJacobian_def (N k : ℕ) (lam : ℝ) :
    cournotJacobian N k lam =
      Matrix.of fun r s ↦
        if r.1.1 = 0 then
          (if s.1.1 = 0 ∧ s.2 = r.2 then 1 - lam else 0) +
            (if s.1.1 = k ∧ s.2 ≠ r.2 then -lam / 2 else 0)
        else
          if s.1.1 = r.1.1 - 1 ∧ s.2 = r.2 then 1 else 0 := by rfl

/-- Coefficient tuple for `x^{k+1} - (1 - lam) * x^k + c0` in `Fin (k + 1) → ℝ`. -/
noncomputable def cournotDelayCoeffs (k : ℕ) (lam c0 : ℝ) : Fin (k + 1) → ℝ :=
  fun r ↦ (if r.1 = 0 then c0 else 0) + (if r.1 = k then -(1 - lam) else 0)

theorem cournotDelayCoeffs_def (k : ℕ) (lam c0 : ℝ) :
    cournotDelayCoeffs k lam c0 =
      fun r : Fin (k + 1) ↦
        (if r.1 = 0 then c0 else 0) + (if r.1 = k then -(1 - lam) else 0) := by
  rfl

/-- Evaluation of `TauCeti.Polynomial.monicOfCoeff (cournotDelayCoeffs k lam c0)` as
$x^{k+1} - (1 - \lambda) x^k + c_0$. -/
theorem eval_monicOfCoeff_cournotDelayCoeffs {A : Type*} [CommRing A] [Algebra ℝ A]
    (k : ℕ) (lam c0 : ℝ) (x : A) :
    Polynomial.aeval x (TauCeti.Polynomial.monicOfCoeff (cournotDelayCoeffs k lam c0)) =
      x ^ (k + 1) - algebraMap ℝ A (1 - lam) * x ^ k + algebraMap ℝ A c0 := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, TauCeti.Polynomial.map_monicOfCoeff,
    TauCeti.Polynomial.eval_monicOfCoeff]
  simp only [cournotDelayCoeffs_def, map_add, add_mul]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ r : Fin (k + 1),
      (algebraMap ℝ A) (if r.1 = 0 then c0 else 0) * x ^ r.1) = algebraMap ℝ A c0 := by
    rw [Fin.sum_univ_succ]
    have hzero : (∑ i : Fin k,
        (algebraMap ℝ A) (if (i.succ : Fin (k + 1)).1 = 0 then c0 else 0) * x ^ (i.succ).1) =
        0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [hzero]
    simp
  have h2 : (∑ r : Fin (k + 1),
      (algebraMap ℝ A) (if r.1 = k then -(1 - lam) else 0) * x ^ r.1) =
      -(algebraMap ℝ A (1 - lam) * x ^ k) := by
    rw [Fin.sum_univ_castSucc]
    have hzero : (∑ i : Fin k,
        (algebraMap ℝ A) (if (i.castSucc : Fin (k + 1)).1 = k then -(1 - lam) else 0) *
          x ^ i.castSucc.1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hne : (i.castSucc : Fin (k + 1)).1 ≠ k := by simp; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, map_zero, zero_mul]
    rw [hzero]
    simp only [Fin.val_last, ↓reduceIte, map_neg, map_sub, map_one, zero_add]
    ring
  rw [h1, h2]
  ring

/-- Polynomial $p_1(x) = x^{k+1} - (1 - \lambda) x^k - \lambda/2$ of Example 6.2. -/
noncomputable def cournotPoly1 (k : ℕ) (lam : ℝ) : Polynomial ℝ :=
  TauCeti.Polynomial.monicOfCoeff (cournotDelayCoeffs k lam (-lam / 2))

theorem cournotPoly1_def (k : ℕ) (lam : ℝ) :
    cournotPoly1 k lam =
      TauCeti.Polynomial.monicOfCoeff (cournotDelayCoeffs k lam (-lam / 2)) := by rfl

/-- Polynomial $p_2(x) = x^{k+1} - (1 - \lambda) x^k + \lambda/2$ of Example 6.2. -/
noncomputable def cournotPoly2 (k : ℕ) (lam : ℝ) : Polynomial ℝ :=
  TauCeti.Polynomial.monicOfCoeff (cournotDelayCoeffs k lam (lam / 2))

theorem cournotPoly2_def (k : ℕ) (lam : ℝ) :
    cournotPoly2 k lam =
      TauCeti.Polynomial.monicOfCoeff (cournotDelayCoeffs k lam (lam / 2)) := by rfl

/-- Polynomial $p_3(x) = x^{k+1} - (1 - \lambda) x^k + \lambda$ of Example 6.2. -/
noncomputable def cournotPoly3 (k : ℕ) (lam : ℝ) : Polynomial ℝ :=
  TauCeti.Polynomial.monicOfCoeff (cournotDelayCoeffs k lam lam)

theorem cournotPoly3_def (k : ℕ) (lam : ℝ) :
    cournotPoly3 k lam =
      TauCeti.Polynomial.monicOfCoeff (cournotDelayCoeffs k lam lam) := by rfl

private lemma charpoly_cournotBlock_eq (k : ℕ) (lam c₀ : ℝ) :
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 0 then 1 - lam else 0) + (if j.1 = k then -c₀ else 0)
      else if j.1 = i.1 - 1 then 1 else 0
    B.charpoly = TauCeti.Polynomial.monicOfCoeff (cournotDelayCoeffs k lam c₀) := by
  intro B
  let p := TauCeti.Polynomial.monicOfCoeff (cournotDelayCoeffs k lam c₀)
  let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.companion (k + 1) p
  let e : Fin (k + 1) ≃ Fin (k + 1) := Fin.revPerm
  have hconj : B = C.transpose.reindex e e := by
    ext i j
    have hre : (C.transpose.reindex e e) i j = C j.rev i.rev := by
      simp [e, Matrix.reindex_apply, Matrix.transpose_apply]
    rw [hre]
    change B i j = Matrix.companion (k + 1) p j.rev i.rev
    rw [Matrix.companion_apply]
    have hrev_i : i.rev.1 = k - i.1 := by rw [Fin.val_rev]; omega
    have hrev_j : j.rev.1 = k - j.1 := by rw [Fin.val_rev]; omega
    have hi_le : i.1 ≤ k := Nat.le_of_lt_succ i.2
    have hj_le : j.1 ≤ k := Nat.le_of_lt_succ j.2
    change (if i.1 = 0 then (if j.1 = 0 then 1 - lam else 0) +
        (if j.1 = k then -c₀ else 0) else if j.1 = i.1 - 1 then 1 else 0) = _
    by_cases hi0 : i.1 = 0
    · have hnot_i : ¬ i.rev.1 + 1 < k + 1 := by omega
      have hite_i : (if i.1 = 0 then (if j.1 = 0 then 1 - lam else 0) +
          (if j.1 = k then -c₀ else 0) else if j.1 = i.1 - 1 then 1 else 0) =
          (if j.1 = 0 then 1 - lam else 0) + (if j.1 = k then -c₀ else 0) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hi0 h
      have hite_comp : (if i.rev.1 + 1 < k + 1 then
          if j.rev.1 = i.rev.1 + 1 then (1 : ℝ) else 0 else -p.coeff j.rev.1) =
          -p.coeff j.rev.1 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_i
      rw [hite_i, hite_comp, show p.coeff j.rev.1 = cournotDelayCoeffs k lam c₀ j.rev from
          TauCeti.Polynomial.coeff_monicOfCoeff (cournotDelayCoeffs k lam c₀) j.rev,
        cournotDelayCoeffs_def]
      dsimp only
      have hj0 : j.1 = 0 ↔ j.rev.1 = k := by omega
      have hjk : j.1 = k ↔ j.rev.1 = 0 := by omega
      by_cases h0 : j.1 = 0 <;> by_cases hk : j.1 = k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hjk.mp hk) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hj0.mp h0) h)]
        ring
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hjk.not.mp hk)),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hj0.mp h0) h)]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hjk.mp hk) h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hj0.not.mp h0))]
        ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hjk.not.mp hk)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hj0.not.mp h0))]
        ring
    · have hlt_i : i.rev.1 + 1 < k + 1 := by omega
      have hite_i : (if i.1 = 0 then (if j.1 = 0 then 1 - lam else 0) +
          (if j.1 = k then -c₀ else 0) else if j.1 = i.1 - 1 then 1 else 0) =
          if j.1 = i.1 - 1 then 1 else 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hi0
      have hite_comp : (if i.rev.1 + 1 < k + 1 then
          if j.rev.1 = i.rev.1 + 1 then (1 : ℝ) else 0 else -p.coeff j.rev.1) =
          if j.rev.1 = i.rev.1 + 1 then 1 else 0 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hlt_i h
      rw [hite_i, hite_comp]
      have hcond : j.1 = i.1 - 1 ↔ j.rev.1 = i.rev.1 + 1 := by omega
      by_cases hij : j.1 = i.1 - 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hcond.mp hij) h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (hcond.not.mp hij))]
  rw [hconj, Matrix.charpoly_reindex, Matrix.charpoly_transpose]
  refine Matrix.charpoly_companion (TauCeti.Polynomial.monic_monicOfCoeff _) ?_
  rw [Polynomial.degree_eq_natDegree (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero,
    TauCeti.Polynomial.natDegree_monicOfCoeff]

/-- Characteristic-polynomial factorization of the $N = 2$ delayed Cournot Jacobian:
`charpoly (cournotJacobian 2 k lam) = cournotPoly1 k lam * cournotPoly2 k lam`. -/
theorem charpoly_cournotJacobian_two (k : ℕ) (lam : ℝ) :
    (cournotJacobian 2 k lam).charpoly = cournotPoly1 k lam * cournotPoly2 k lam := by
  let B₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 - lam else 0) + (if j.1 = k then -(-lam / 2) else 0)
    else if j.1 = i.1 - 1 then 1 else 0
  let B₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 - lam else 0) + (if j.1 = k then -(lam / 2) else 0)
    else if j.1 = i.1 - 1 then 1 else 0
  have h1 : B₁.charpoly = cournotPoly1 k lam := by
    rw [cournotPoly1_def]
    exact charpoly_cournotBlock_eq k lam (-lam / 2)
  have h2 : B₂.charpoly = cournotPoly2 k lam := by
    rw [cournotPoly2_def]
    exact charpoly_cournotBlock_eq k lam (lam / 2)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
  let Qinv : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of ![![1, 1], ![1, -1]]
  have hQinv : Q * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hQinv' : Qinv * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let P : Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) ℝ :=
    Matrix.of fun r s ↦ if r.1 = s.1 then Q r.2 s.2 else 0
  let Pinv : Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) ℝ :=
    Matrix.of fun r s ↦ if r.1 = s.1 then Qinv r.2 s.2 else 0
  have hP_mul : P * Pinv = 1 ∧ Pinv * P = 1 := by
    constructor
    · ext r s
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, P, Pinv, Matrix.of_apply,
        Matrix.one_apply, Prod.ext_iff]
      rw [Finset.sum_eq_single r.1]
      · by_cases hrs : r.1 = s.1
        · have hq := congrFun (congrFun hQinv r.2) s.2
          simpa [Matrix.mul_apply, Matrix.one_apply, hrs] using hq
        · simp [hrs]
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
      · intro hx; exact absurd (Finset.mem_univ r.1) hx
    · ext r s
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, P, Pinv, Matrix.of_apply,
        Matrix.one_apply, Prod.ext_iff]
      rw [Finset.sum_eq_single r.1]
      · by_cases hrs : r.1 = s.1
        · have hq := congrFun (congrFun hQinv' r.2) s.2
          simpa [Matrix.mul_apply, Matrix.one_apply, hrs] using hq
        · simp [hrs]
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
      · intro hx; exact absurd (Finset.mem_univ r.1) hx
  have hP_unit : IsUnit P := ⟨⟨P, Pinv, hP_mul.1, hP_mul.2⟩, rfl⟩
  have hP_det : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit).ne_zero
  let BD : Matrix (Fin (k + 1) × Fin 2) (Fin (k + 1) × Fin 2) ℝ :=
    Matrix.blockDiagonal (fun a : Fin 2 ↦ if a = 0 then B₂ else B₁)
  have hmul : cournotJacobian 2 k lam * P = P * BD := by
    ext r s
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, P, BD, Matrix.blockDiagonal_apply,
      Matrix.of_apply]
    have hL : (∑ x : Fin (k + 1), ∑ y : Fin 2,
        cournotJacobian 2 k lam r (x, y) * (if x = s.1 then Q y s.2 else 0)) =
        ∑ y : Fin 2, cournotJacobian 2 k lam r (s.1, y) * Q y s.2 := by
      rw [Finset.sum_eq_single s.1]
      · refine Finset.sum_congr rfl fun y _ ↦ by simp
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
      · intro hx; exact absurd (Finset.mem_univ s.1) hx
    have hR : (∑ x : Fin (k + 1), ∑ y : Fin 2,
        (if r.1 = x then Q r.2 y else 0) *
          (if y = s.2 then (if y = 0 then B₂ else B₁) x s.1 else 0)) =
        Q r.2 s.2 * (if s.2 = 0 then B₂ else B₁) r.1 s.1 := by
      rw [Finset.sum_eq_single r.1]
      · rw [Finset.sum_eq_single s.2]
        · simp
        · intro y _ hy; simp [hy]
        · intro hy; exact absurd (Finset.mem_univ s.2) hy
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
      · intro hx; exact absurd (Finset.mem_univ r.1) hx
    rw [hL, hR, Fin.sum_univ_two]
    rcases r with ⟨r1, r2⟩
    rcases s with ⟨s1, s2⟩
    dsimp [cournotJacobian, Q, B₁, B₂]
    by_cases hr0 : r1.1 = 0
    · have hr0' : r1 = 0 := Fin.ext hr0
      by_cases hs0 : s1.1 = 0 <;> by_cases hsk : s1.1 = k
      · have hs0' : s1 = 0 := Fin.ext hs0
        have hk0 : k = 0 := hsk.symm.trans hs0
        fin_cases r2 <;> fin_cases s2 <;> simp [hr0', hs0', hk0] <;> ring
      · have hs0' : s1 = 0 := Fin.ext hs0
        have hk0 : k ≠ 0 := fun hk ↦ hsk (hs0.trans hk.symm)
        fin_cases r2 <;> fin_cases s2 <;> simp [hr0', hs0', hk0.symm]
      · have hs0' : s1 ≠ 0 := fun h ↦ hs0 (congrArg Fin.val h)
        have hk0 : k ≠ 0 := fun hk ↦ hs0 (hsk.trans hk)
        fin_cases r2 <;> fin_cases s2 <;> simp [hr0', hs0', hsk, hk0] <;> ring
      · have hs0' : s1 ≠ 0 := fun h ↦ hs0 (congrArg Fin.val h)
        fin_cases r2 <;> fin_cases s2 <;> simp [hr0', hs0', hsk]
    · have hr0' : r1 ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
      by_cases hrs : s1.1 = r1.1 - 1
      · fin_cases r2 <;> fin_cases s2 <;> simp [hr0, hr0', hrs]
      · fin_cases r2 <;> fin_cases s2 <;> simp [hr0, hr0', hrs]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hP_det hmul]
  have hBD : BD.charpoly = B₂.charpoly * B₁.charpoly := by
    have htrig : BD.BlockTriangular Prod.snd :=
      Matrix.blockTriangular_blockDiagonal (fun a : Fin 2 ↦ if a = 0 then B₂ else B₁)
    rw [htrig.charpoly]
    have himg : Finset.image Prod.snd (Finset.univ : Finset (Fin (k + 1) × Fin 2)) =
        {0, 1} := by
      ext a
      fin_cases a <;> simp [Prod.exists]
    rw [himg, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    congr 1
    · let e0 : {i : Fin (k + 1) × Fin 2 // i.2 = 0} ≃ Fin (k + 1) :=
        ⟨fun i ↦ i.1.1, fun m ↦ ⟨(m, 0), rfl⟩,
          fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h.symm), fun _ ↦ rfl⟩
      rw [← Matrix.charpoly_reindex e0]
      exact congrArg Matrix.charpoly (Matrix.ext fun i j ↦ by
        change (Matrix.blockDiagonal (fun a : Fin 2 ↦ if a = 0 then B₂ else B₁)) (i, 0) (j, 0) =
          B₂ i j
        exact Matrix.blockDiagonal_apply_eq _ i j 0)
    · let e1 : {i : Fin (k + 1) × Fin 2 // i.2 = 1} ≃ Fin (k + 1) :=
        ⟨fun i ↦ i.1.1, fun m ↦ ⟨(m, 1), rfl⟩,
          fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h.symm), fun _ ↦ rfl⟩
      rw [← Matrix.charpoly_reindex e1]
      exact congrArg Matrix.charpoly (Matrix.ext fun i j ↦ by
        change (Matrix.blockDiagonal (fun a : Fin 2 ↦ if a = 0 then B₂ else B₁)) (i, 1) (j, 1) =
          B₁ i j
        exact Matrix.blockDiagonal_apply_eq _ i j 1)
  rw [hBD, h1, h2, mul_comm]

/-- Characteristic-polynomial factorization of the $N = 3$ delayed Cournot Jacobian:
`charpoly (cournotJacobian 3 k lam) = cournotPoly1 k lam ^ 2 * cournotPoly3 k lam`. -/
theorem charpoly_cournotJacobian_three (k : ℕ) (lam : ℝ) :
    (cournotJacobian 3 k lam).charpoly = cournotPoly1 k lam ^ 2 * cournotPoly3 k lam := by
  let B₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 - lam else 0) + (if j.1 = k then -(-lam / 2) else 0)
    else if j.1 = i.1 - 1 then 1 else 0
  let B₃ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦
    if i.1 = 0 then (if j.1 = 0 then 1 - lam else 0) + (if j.1 = k then -lam else 0)
    else if j.1 = i.1 - 1 then 1 else 0
  have h1 : B₁.charpoly = cournotPoly1 k lam := by
    rw [cournotPoly1_def]
    exact charpoly_cournotBlock_eq k lam (-lam / 2)
  have h3 : B₃.charpoly = cournotPoly3 k lam := by
    rw [cournotPoly3_def]
    exact charpoly_cournotBlock_eq k lam lam
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![-1, 1, 1], ![0, -1, 1]]
  let Qinv : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 3 : ℝ) • Matrix.of ![![2, -1, -1], ![1, 1, -2], ![1, 1, 1]]
  have hQinv : Q * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQinv' : Qinv * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  let P : Matrix (Fin (k + 1) × Fin 3) (Fin (k + 1) × Fin 3) ℝ :=
    Matrix.of fun r s ↦ if r.1 = s.1 then Q r.2 s.2 else 0
  let Pinv : Matrix (Fin (k + 1) × Fin 3) (Fin (k + 1) × Fin 3) ℝ :=
    Matrix.of fun r s ↦ if r.1 = s.1 then Qinv r.2 s.2 else 0
  have hP_mul : P * Pinv = 1 ∧ Pinv * P = 1 := by
    constructor
    · ext r s
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, P, Pinv, Matrix.of_apply,
        Matrix.one_apply, Prod.ext_iff]
      rw [Finset.sum_eq_single r.1]
      · by_cases hrs : r.1 = s.1
        · have hq := congrFun (congrFun hQinv r.2) s.2
          simpa [Matrix.mul_apply, Matrix.one_apply, hrs] using hq
        · simp [hrs]
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
      · intro hx; exact absurd (Finset.mem_univ r.1) hx
    · ext r s
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, P, Pinv, Matrix.of_apply,
        Matrix.one_apply, Prod.ext_iff]
      rw [Finset.sum_eq_single r.1]
      · by_cases hrs : r.1 = s.1
        · have hq := congrFun (congrFun hQinv' r.2) s.2
          simpa [Matrix.mul_apply, Matrix.one_apply, hrs] using hq
        · simp [hrs]
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
      · intro hx; exact absurd (Finset.mem_univ r.1) hx
  have hP_unit : IsUnit P := ⟨⟨P, Pinv, hP_mul.1, hP_mul.2⟩, rfl⟩
  have hP_det : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit).ne_zero
  let BD : Matrix (Fin (k + 1) × Fin 3) (Fin (k + 1) × Fin 3) ℝ :=
    Matrix.blockDiagonal (fun a : Fin 3 ↦ if a = 2 then B₃ else B₁)
  have hmul : cournotJacobian 3 k lam * P = P * BD := by
    ext r s
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, P, BD, Matrix.blockDiagonal_apply,
      Matrix.of_apply]
    have hL : (∑ x : Fin (k + 1), ∑ y : Fin 3,
        cournotJacobian 3 k lam r (x, y) * (if x = s.1 then Q y s.2 else 0)) =
        ∑ y : Fin 3, cournotJacobian 3 k lam r (s.1, y) * Q y s.2 := by
      rw [Finset.sum_eq_single s.1]
      · refine Finset.sum_congr rfl fun y _ ↦ by simp
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
      · intro hx; exact absurd (Finset.mem_univ s.1) hx
    have hR : (∑ x : Fin (k + 1), ∑ y : Fin 3,
        (if r.1 = x then Q r.2 y else 0) *
          (if y = s.2 then (if y = 2 then B₃ else B₁) x s.1 else 0)) =
        Q r.2 s.2 * (if s.2 = 2 then B₃ else B₁) r.1 s.1 := by
      rw [Finset.sum_eq_single r.1]
      · rw [Finset.sum_eq_single s.2]
        · simp
        · intro y _ hy; simp [hy]
        · intro hy; exact absurd (Finset.mem_univ s.2) hy
      · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hx]
      · intro hx; exact absurd (Finset.mem_univ r.1) hx
    rw [hL, hR, Fin.sum_univ_three]
    rcases r with ⟨r1, r2⟩
    rcases s with ⟨s1, s2⟩
    dsimp [cournotJacobian, Q, B₁, B₃]
    by_cases hr0 : r1.1 = 0
    · have hr0' : r1 = 0 := Fin.ext hr0
      by_cases hs0 : s1.1 = 0 <;> by_cases hsk : s1.1 = k
      · have hs0' : s1 = 0 := Fin.ext hs0
        have hk0 : k = 0 := hsk.symm.trans hs0
        fin_cases r2 <;> fin_cases s2 <;> simp [hr0', hs0', hk0] <;> ring
      · have hs0' : s1 = 0 := Fin.ext hs0
        have hk0 : k ≠ 0 := fun hk ↦ hsk (hs0.trans hk.symm)
        fin_cases r2 <;> fin_cases s2 <;> simp [hr0', hs0', hk0.symm]
      · have hs0' : s1 ≠ 0 := fun h ↦ hs0 (congrArg Fin.val h)
        have hk0 : k ≠ 0 := fun hk ↦ hs0 (hsk.trans hk)
        fin_cases r2 <;> fin_cases s2 <;> simp [hr0', hs0', hsk, hk0]
      · have hs0' : s1 ≠ 0 := fun h ↦ hs0 (congrArg Fin.val h)
        fin_cases r2 <;> fin_cases s2 <;> simp [hr0', hs0', hsk]
    · have hr0' : r1 ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
      by_cases hrs : s1.1 = r1.1 - 1
      · fin_cases r2 <;> fin_cases s2 <;> simp [hr0, hr0', hrs]
      · fin_cases r2 <;> fin_cases s2 <;> simp [hr0, hr0', hrs]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hP_det hmul]
  have hBD : BD.charpoly = B₁.charpoly ^ 2 * B₃.charpoly := by
    have htrig : BD.BlockTriangular Prod.snd :=
      Matrix.blockTriangular_blockDiagonal (fun a : Fin 3 ↦ if a = 2 then B₃ else B₁)
    rw [htrig.charpoly]
    have himg : Finset.image Prod.snd (Finset.univ : Finset (Fin (k + 1) × Fin 3)) =
        Finset.univ := by
      ext a
      simp [Prod.exists]
    rw [himg, Fin.prod_univ_three]
    have hsub : ∀ a : Fin 3,
        (BD.toSquareBlock Prod.snd a).charpoly = (if a = 2 then B₃ else B₁).charpoly := by
      intro a
      let ea : {i : Fin (k + 1) × Fin 3 // i.2 = a} ≃ Fin (k + 1) :=
        ⟨fun i ↦ i.1.1, fun m ↦ ⟨(m, a), rfl⟩,
          fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h.symm), fun _ ↦ rfl⟩
      rw [← Matrix.charpoly_reindex ea]
      congr 1; ext i j
      change (Matrix.blockDiagonal (fun a : Fin 3 ↦ if a = 2 then B₃ else B₁)) (i, a) (j, a) =
        (if a = 2 then B₃ else B₁) i j
      exact Matrix.blockDiagonal_apply_eq _ i j a
    rw [hsub 0, hsub 1, hsub 2]
    simp [pow_two]
  rw [hBD, h1, h3]

private lemma sum_abs_cournotDelayCoeffs_le (k : ℕ) (lam c0 : ℝ) :
    ∑ r : Fin (k + 1), |cournotDelayCoeffs k lam c0 r| ≤ |c0| + |1 - lam| := by
  calc
    ∑ r : Fin (k + 1), |cournotDelayCoeffs k lam c0 r|
      ≤ ∑ r : Fin (k + 1),
          (|if r.1 = 0 then c0 else 0| + |if r.1 = k then -(1 - lam) else 0|) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [cournotDelayCoeffs_def]
          exact abs_add_le _ _
    _ = (∑ r : Fin (k + 1), if r.1 = 0 then |c0| else 0) +
          (∑ r : Fin (k + 1), if r.1 = k then |1 - lam| else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
          · split_ifs <;> simp
          · split_ifs <;> simp [abs_sub_comm]
    _ = |c0| + |1 - lam| := by
          have h1 : (∑ r : Fin (k + 1), if r.1 = 0 then |c0| else 0) = |c0| := by
            rw [Fin.sum_univ_succ]
            have hz : (∑ i : Fin k, if (i.succ : Fin (k + 1)).1 = 0 then |c0| else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by simp
            rw [hz]
            simp
          have h2 : (∑ r : Fin (k + 1), if r.1 = k then |1 - lam| else 0) = |1 - lam| := by
            rw [Fin.sum_univ_castSucc]
            have hz :
                (∑ i : Fin k, if (i.castSucc : Fin (k + 1)).1 = k then |1 - lam| else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by
                have hne : (i.castSucc : Fin (k + 1)).1 ≠ k := by simp; omega
                exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
            rw [hz]
            simp
          rw [h1, h2]

/-- Both `cournotPoly1 k lam` and `cournotPoly2 k lam` satisfy $\|p_i\|_1 < 2$ and are therefore
Schur-stable for every delay $k \ge 0$ and adaptive weight $\lambda \in (0, 1]$. -/
theorem isSchurStablePoly_cournotPoly1 (k : ℕ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    IsSchurStablePoly (cournotPoly1 k lam) := by
  rw [cournotPoly1_def]
  refine isSchurStablePoly_monicOfCoeff_of_polyL1Norm_lt_two ?_
  rw [polyL1Norm_monicOfCoeff]
  have hle := sum_abs_cournotDelayCoeffs_le k lam (-lam / 2)
  have habs1 : |-lam / 2| = lam / 2 := by rw [neg_div, abs_neg, abs_of_pos (by linarith)]
  have habs2 : |1 - lam| = 1 - lam := abs_of_nonneg (by linarith)
  linarith

/-- `cournotPoly2 k lam` is Schur-stable for every $k \ge 0$ and $0 < \lambda \le 1$. -/
theorem isSchurStablePoly_cournotPoly2 (k : ℕ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    IsSchurStablePoly (cournotPoly2 k lam) := by
  rw [cournotPoly2_def]
  refine isSchurStablePoly_monicOfCoeff_of_polyL1Norm_lt_two ?_
  rw [polyL1Norm_monicOfCoeff]
  have hle := sum_abs_cournotDelayCoeffs_le k lam (lam / 2)
  have habs1 : |lam / 2| = lam / 2 := abs_of_pos (by linarith)
  have habs2 : |1 - lam| = 1 - lam := abs_of_nonneg (by linarith)
  linarith

/-- For $N = 3$ and $k \ge 1$, the first-step $\ell_1$-norm of `cournotPoly3 k lam` equals $2$, and
its associated linear difference map `linearDiffMap (cournotDelayCoeffs k lam lam)` admits
infinitely many pseudo-fixed points `(x, -x)` ($x \ne 0$). -/
theorem cournotPoly3_l1_eq_two_and_pseudoFixedPt {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    polyL1Norm (cournotPoly3 k lam) = 2 ∧
      ∀ x : ℝ, x ≠ 0 →
        IsPseudoFixedPt (coeffTau (cournotDelayCoeffs k lam lam))
          (linearDiffMap (cournotDelayCoeffs k lam lam)) x (-x) := by
  have hk_ne : k ≠ 0 := by omega
  have ha_eq : ∀ r : Fin (k + 1),
      cournotDelayCoeffs k lam lam r =
        if r.1 = 0 then lam else if r.1 = k then -(1 - lam) else 0 := by
    intro r
    rw [cournotDelayCoeffs_def]
    dsimp only
    by_cases hr0 : r.1 = 0
    · have hrk : r.1 ≠ k := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hrk)]
      simp [hr0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), zero_add,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hr0)]
  have hnorm : polyL1Norm (cournotPoly3 k lam) = 2 := by
    rw [cournotPoly3_def, polyL1Norm_monicOfCoeff]
    have hsum : ∑ r : Fin (k + 1), |cournotDelayCoeffs k lam lam r| = 1 := by
      rw [Fin.sum_univ_succ]
      have h0_val : |cournotDelayCoeffs k lam lam 0| = lam := by
        rw [ha_eq]; simp [abs_of_nonneg h0]
      have hsub_eq : (∑ i : Fin k, |cournotDelayCoeffs k lam lam i.succ|) = 1 - lam := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
        rw [Fin.sum_univ_castSucc]
        have hmid : (∑ i : Fin m,
            |cournotDelayCoeffs (m + 1) lam lam i.castSucc.succ|) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [ha_eq]
          have hne0 : (i.castSucc.succ : Fin (m + 1 + 1)).1 ≠ 0 := by simp
          have hnek : (i.castSucc.succ : Fin (m + 1 + 1)).1 ≠ m + 1 := by simp; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnek, abs_zero]
        have hlast_eq : |cournotDelayCoeffs (m + 1) lam lam (Fin.last m).succ| = 1 - lam := by
          rw [ha_eq]
          have hne0 : ((Fin.last m).succ : Fin (m + 1 + 1)).1 ≠ 0 := by simp
          have heqk : ((Fin.last m).succ : Fin (m + 1 + 1)).1 = m + 1 := by simp
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
            ite_eq_left_iff.mpr fun h ↦ absurd heqk h, abs_neg,
            abs_of_nonneg (by linarith : 0 ≤ 1 - lam)]
        rw [hmid, hlast_eq, zero_add]
      rw [h0_val, hsub_eq]
      ring
    linarith
  refine ⟨hnorm, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le h0 with rfl | h0_pos
  · have hs : linearPosSum (cournotDelayCoeffs k 0 0) = 1 := by
      rw [linearPosSum_def, Fin.sum_univ_castSucc]
      have hz : (∑ i : Fin k, if cournotDelayCoeffs k 0 0 i.castSucc < 0 then
          -cournotDelayCoeffs k 0 0 i.castSucc else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [ha_eq]
          have hne : (i.castSucc : Fin (k + 1)).1 ≠ k := by simp; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          split_ifs <;> linarith
      have hl : (if cournotDelayCoeffs k 0 0 (Fin.last k) < 0 then
          -cournotDelayCoeffs k 0 0 (Fin.last k) else 0) = 1 := by
        rw [ha_eq]; simp [hk_ne]
      rw [hz, hl, zero_add]
    have ht : linearNegSum (cournotDelayCoeffs k 0 0) = 0 := by
      rw [linearNegSum_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [ha_eq]
      split_ifs <;> linarith
    rw [isPseudoFixedPt_iff]
    refine ⟨fun h ↦ hx (by linarith), ?_, ?_⟩
    · rw [linearDiffMap_pTau_coeffTau, hs, ht]; ring
    · rw [linearDiffMap_pTauDual_coeffTau, hs, ht]; ring
  · have hpos : linearPosSum (cournotDelayCoeffs k lam lam) = 1 - lam := by
      rw [linearPosSum_def, Fin.sum_univ_castSucc]
      have hz : (∑ i : Fin k, if cournotDelayCoeffs k lam lam i.castSucc < 0 then
          -cournotDelayCoeffs k lam lam i.castSucc else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [ha_eq]
          have hne : (i.castSucc : Fin (k + 1)).1 ≠ k := by simp; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          split_ifs <;> linarith
      have hl : (if cournotDelayCoeffs k lam lam (Fin.last k) < 0 then
          -cournotDelayCoeffs k lam lam (Fin.last k) else 0) = 1 - lam := by
        have hlast_eq : cournotDelayCoeffs k lam lam (Fin.last k) = -(1 - lam) := by
          rw [ha_eq]
          have hne0 : (Fin.last k : Fin (k + 1)).1 ≠ 0 := by simp; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
            ite_eq_left_iff.mpr fun h ↦ absurd (Fin.val_last k) h]
        rw [hlast_eq]
        split_ifs with hlt
        · ring
        · linarith
      rw [hz, hl, zero_add]
    have hneg : linearNegSum (cournotDelayCoeffs k lam lam) = -lam := by
      rw [linearNegSum_def, Fin.sum_univ_succ]
      have h0_term : (if 0 ≤ cournotDelayCoeffs k lam lam 0 then
          -cournotDelayCoeffs k lam lam 0 else 0) = -lam := by
        rw [ha_eq]; simp [h0]
      have hz : (∑ i : Fin k, if 0 ≤ cournotDelayCoeffs k lam lam i.succ then
          -cournotDelayCoeffs k lam lam i.succ else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [ha_eq]
          have hne0 : (i.succ : Fin (k + 1)).1 ≠ 0 := by simp
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0]
          split_ifs <;> linarith
      rw [h0_term, hz, add_zero]
    rw [isPseudoFixedPt_iff]
    refine ⟨fun h ↦ hx (by linarith), ?_, ?_⟩
    · rw [linearDiffMap_pTau_coeffTau, hpos, hneg]; ring
    · rw [linearDiffMap_pTauDual_coeffTau, hpos, hneg]; ring

private lemma iterCoeffs_cournotPoly3_eq (k : ℕ) (lam : ℝ) :
    ∀ m ≤ k, ∀ r : Fin (k + 1),
      iterCoeffs (cournotDelayCoeffs k lam lam) m r =
        (if r.1 = k then (1 - lam) ^ (m + 1) else 0) +
          (if r.1 ≤ m then -lam * (1 - lam) ^ (m - r.1) else 0) := by
  intro m
  induction m with
  | zero =>
    intro _ r
    rw [iterCoeffs_zero, cournotDelayCoeffs_def]
    dsimp only
    by_cases hr0 : r.1 = 0
    · have hle : r.1 ≤ 0 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hr0]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hne : (0 : ℕ) ≠ k := fun h ↦ hk0 h.symm
        simp [hne]
    · have hnle : ¬ r.1 ≤ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnle), zero_add, add_zero]
      by_cases hrk : r.1 = k
      · simp [hrk]
      · simp [hrk]
  | succ m ih =>
    intro hm r
    have hih := ih (by omega)
    rw [iterCoeffs_succ_apply]
    have hk_ne : k ≠ 0 := by omega
    have hlast_eq :
        iterCoeffs (cournotDelayCoeffs k lam lam) m (Fin.last k) = (1 - lam) ^ (m + 1) := by
      rw [hih (Fin.last k)]
      have hlastk : (Fin.last k : Fin (k + 1)).1 = k := Fin.val_last k
      have hnle : ¬ (Fin.last k : Fin (k + 1)).1 ≤ m := by simp; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlastk h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnle]
      ring
    have ha_eq : cournotDelayCoeffs k lam lam r =
        (if r.1 = 0 then lam else 0) + (if r.1 = k then -(1 - lam) else 0) := by
      rfl
    rw [hlast_eq, ha_eq]
    by_cases hr0 : 0 < r.1
    · have hdite : (if h : 0 < r.1 then
          iterCoeffs (cournotDelayCoeffs k lam lam) m ⟨r.1 - 1, by omega⟩ else 0) =
          iterCoeffs (cournotDelayCoeffs k lam lam) m ⟨r.1 - 1, by omega⟩ :=
        dite_eq_left_iff.mpr fun h ↦ absurd hr0 h
      rw [hdite, hih ⟨r.1 - 1, by omega⟩]
      have hne_r0 : r.1 ≠ 0 := by omega
      have h1_ne_k : (⟨r.1 - 1, by omega⟩ : Fin (k + 1)).1 ≠ k := by simp; omega
      have ha0 : (if r.1 = 0 then lam else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hne_r0
      have h1k : (if (⟨r.1 - 1, by omega⟩ : Fin (k + 1)).1 = k then
          (1 - lam) ^ (m + 1) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h h1_ne_k
      have hsub_eq : m - (⟨r.1 - 1, by omega⟩ : Fin (k + 1)).1 = (m + 1) - r.1 := by
        simp; omega
      rw [ha0, h1k, zero_add, zero_add, hsub_eq]
      by_cases hrk : r.1 = k
      · have hne_lam : ¬ r.1 ≤ m + 1 ∨ (r.1 = m + 1 ∧ m + 1 = k) := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrk h,
          ite_eq_left_iff.mpr fun h ↦ absurd hrk h]
        rcases hne_lam with hnle | ⟨heq, _⟩
        · have hnle1 : ¬ (⟨r.1 - 1, by omega⟩ : Fin (k + 1)).1 ≤ m := by simp; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnle]
          ring
        · have hle1 : (⟨r.1 - 1, by omega⟩ : Fin (k + 1)).1 ≤ m := by simp; omega
          have hle2 : r.1 ≤ m + 1 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hle1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hle2 h, heq, Nat.sub_self, pow_zero]
          ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrk,
          ite_eq_right_iff.mpr fun h ↦ absurd h hrk]
        by_cases hle : r.1 ≤ m + 1
        · have hle1 : (⟨r.1 - 1, by omega⟩ : Fin (k + 1)).1 ≤ m := by simp; omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hle1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hle h]
          ring
        · have hnle1 : ¬ (⟨r.1 - 1, by omega⟩ : Fin (k + 1)).1 ≤ m := by simp; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hle]
          ring
    · have hr_zero : r.1 = 0 := by omega
      have hle : r.1 ≤ m + 1 := by omega
      have hne_k : r.1 ≠ k := by omega
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hr0,
        ite_eq_left_iff.mpr fun h ↦ absurd hr_zero h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne_k,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne_k,
        ite_eq_left_iff.mpr fun h ↦ absurd hle h, hr_zero, Nat.sub_zero]
      ring

/-- Closed-form expression and strict $\ell_1$ bound `< 1` at iteration depth `k` for
`cournotPoly3 k lam` when $0 < \lambda < 1$: $\ell_1$ sum equals
$|(1 - \lambda)^{k+1} - \lambda| + \sum_{j=1}^k \lambda (1 - \lambda)^j < 1$. -/
theorem cournotPoly3_iterCoeffs_sum_lt_one (k : ℕ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∑ r : Fin (k + 1), |iterCoeffs (cournotDelayCoeffs k lam lam) k r| =
      |(1 - lam) ^ (k + 1) - lam| + ∑ j ∈ Finset.range k, lam * (1 - lam) ^ (j + 1) ∧
      ∑ r : Fin (k + 1), |iterCoeffs (cournotDelayCoeffs k lam lam) k r| < 1 := by
  have h01 : 0 < 1 - lam := by linarith
  have hformula : ∀ r : Fin (k + 1),
      iterCoeffs (cournotDelayCoeffs k lam lam) k r =
        if r.1 = k then (1 - lam) ^ (k + 1) - lam
        else -lam * (1 - lam) ^ (k - r.1) := by
    intro r
    rw [iterCoeffs_cournotPoly3_eq k lam k le_rfl r]
    have hle : r.1 ≤ k := Nat.le_of_lt_succ r.2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    by_cases hrk : r.1 = k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrk h,
        ite_eq_left_iff.mpr fun h ↦ absurd hrk h, hrk, Nat.sub_self, pow_zero]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hrk]
      ring
  have hsum_eq : ∑ r : Fin (k + 1), |iterCoeffs (cournotDelayCoeffs k lam lam) k r| =
      |(1 - lam) ^ (k + 1) - lam| + ∑ j ∈ Finset.range k, lam * (1 - lam) ^ (j + 1) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : |iterCoeffs (cournotDelayCoeffs k lam lam) k (Fin.last k)| =
        |(1 - lam) ^ (k + 1) - lam| := by
      rw [hformula (Fin.last k)]; simp
    have hfront : ∑ i : Fin k, |iterCoeffs (cournotDelayCoeffs k lam lam) k i.castSucc| =
        ∑ j ∈ Finset.range k, lam * (1 - lam) ^ (j + 1) := by
      have hterm : ∀ i : Fin k,
          |iterCoeffs (cournotDelayCoeffs k lam lam) k i.castSucc| =
            lam * (1 - lam) ^ ((k - 1 - i.1) + 1) := fun i ↦ by
        rw [hformula i.castSucc]
        have hne : (i.castSucc : Fin (k + 1)).1 ≠ k := by simp; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, neg_mul, abs_neg, abs_mul, abs_of_pos h0,
          abs_pow, abs_of_pos h01]
        have hi : i.1 < k := i.2
        have hexp : k - (i.castSucc : Fin (k + 1)).1 = k - 1 - i.1 + 1 := by
          simp only [Fin.val_castSucc]
          omega
        rw [hexp]
      simp_rw [hterm]
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ lam * (1 - lam) ^ (j + 1)) k]
      exact Finset.sum_bijective (fun i : Fin k ↦ i.rev)
        (Fin.rev_bijective) (by simp) (fun i _ ↦ by
          have hk : k - 1 - i.1 = i.rev.1 := by simp [Fin.val_rev]; omega
          rw [hk])
    rw [hlast, hfront, add_comm]
  have hgeom : (1 - lam) ^ (k + 1) + lam + ∑ j ∈ Finset.range k, lam * (1 - lam) ^ (j + 1) = 1 := by
    clear hformula hsum_eq
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hid : (1 - lam) ^ (k + 1 + 1) + lam * (1 - lam) ^ (k + 1) = (1 - lam) ^ (k + 1) := by
        ring
      linarith
  have hstrict : |(1 - lam) ^ (k + 1) - lam| < (1 - lam) ^ (k + 1) + lam := by
    have hp : 0 < (1 - lam) ^ (k + 1) := pow_pos h01 (k + 1)
    rcases le_or_gt lam ((1 - lam) ^ (k + 1)) with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    · rw [abs_of_neg (sub_neg.mpr hlt)]; linarith
  exact ⟨hsum_eq, by linarith⟩

/-- For every delay $k \ge 0$ and $0 < \lambda < 1$, `cournotPoly3 k lam` is Schur-stable. -/
theorem isSchurStablePoly_cournotPoly3 (k : ℕ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsSchurStablePoly (cournotPoly3 k lam) := by
  rw [cournotPoly3_def]
  exact isSchurStablePoly_of_iterCoeffs_sum_lt_one
    (cournotPoly3_iterCoeffs_sum_lt_one k h0 h1).2

/-- The Jacobian matrix `cournotJacobian 2 k lam` is Schur-stable for all $k \ge 0$ and
$\lambda \in (0, 1]$. -/
theorem isSchurStable_cournotJacobian_two (k : ℕ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (cournotJacobian 2 k lam).IsSchurStable := by
  rw [isSchurStable_iff_isSchurStablePoly_charpoly, charpoly_cournotJacobian_two,
    isSchurStablePoly_mul_iff]
  exact ⟨isSchurStablePoly_cournotPoly1 k h0 h1, isSchurStablePoly_cournotPoly2 k h0 h1⟩

/-- The Jacobian matrix `cournotJacobian 3 k lam` is Schur-stable for all $k \ge 0$ and
$\lambda \in (0, 1)$. -/
theorem isSchurStable_cournotJacobian_three (k : ℕ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    (cournotJacobian 3 k lam).IsSchurStable := by
  rw [isSchurStable_iff_isSchurStablePoly_charpoly, charpoly_cournotJacobian_three,
    isSchurStablePoly_mul_iff, pow_two, isSchurStablePoly_mul_iff]
  have h1s := isSchurStablePoly_cournotPoly1 k h0 h1.le
  exact ⟨⟨h1s, h1s⟩, isSchurStablePoly_cournotPoly3 k h0 h1⟩

end Papers.arxiv_2503_11252
