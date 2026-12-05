module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaqiao Li, "Undecidability of Polynomial
   Inequalities in Subset Densities and Additive Energies", arXiv:2505.07378 (v1),
   https://arxiv.org/abs/2505.07378, DOI: https://doi.org/10.1016/j.tcs.2026.115911. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.BollobasClique
public import Papers.arxiv_2505_07378.EnergyRegionCalculus

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Reciprocal Homogenization and Hatami–Norine Bollobás-Region Concavity Reduction

Formalization of the deterministic polynomial reductions underlying Lemma 6
(`\label{lem:und_p_on_Sk}`, Section 3.2) and Lemma 3 (`\label{lem:q-undecidable}`, Section 2.1,
adapting Hatami and Norine, Lemma 5.4) of Yaqiao Li, *Undecidability of Polynomial Inequalities in
Subset Densities and Additive Energies* (`arXiv:2505.07378`), together with a clarifying witness for
the Turán-knot evaluation step (`main.tex` lines 391–395). All declarations in this module are
proved unconditionally under standard Lean axioms.

## Main declarations

* `shiftedSqSubOne`, `exists_eval_nat_eq_zero_iff_not_forall_pos_nat_nonneg`, `padVars`,
  `forall_pos_nat_nonneg_iff_padVars`: reduction of Diophantine solvability over `ℕ^k` (`P(w) = 0`)
  to refutation of positive-integer polynomial non-negativity over `(ℕ+)^k`, and variable padding to
  higher arity `k' ≥ k`.
* `reciprocalHomogenizeWith`, `reciprocalHomogenize`, `eval_map_reciprocalHomogenizeWith`,
  `forall_pos_nat_nonneg_iff_unitReciprocalSet_of_le`,
  `forall_pos_nat_nonneg_iff_unitReciprocalSet`: reciprocal homogenization
  `p(x) = (∏_i x_i ^ D) q(1 / x_1, ..., 1 / x_k)` reducing `(ℕ+)^k` non-negativity to `S^k`
  non-negativity.
* `flipUnitVars`, `bollobasPenaltyConst`, `bollobasReductionPolyWith`, `bollobasReductionPoly`,
  `exists_turan_knot_eval_lt_zero_of_not_bollobasRegion_nonneg`,
  `exists_turan_knot_eval_lt_zero_bollobasReductionPoly`,
  `forall_unitReciprocalSet_nonneg_iff_bollobasRegion_of_le`,
  `forall_unitReciprocalSet_nonneg_iff_bollobasRegion`: Hatami–Norine strict-concavity reduction
  from `S^k` non-negativity to `DenseGraphLimits.bollobasRegion^k` non-negativity and Turán-knot
  witness extraction (`\label{lem:q-undecidable}`, `main.tex` lines 391–395).
* `exists_bollobasRegion_neg_yet_all_turan_knots_nonneg`: explicit `6`-variable integer polynomial
  negative on `DenseGraphLimits.bollobasRegion^6` yet nonnegative at every Turán tuple
  `(1 - 1 / n_i, 2 (1 - 1 / n_i)^2 - (1 - 1 / n_i))`.

## Source correspondence

Corresponds to Sections 2.1, 2.2, and 3.2 of `main.tex`
(`arXiv:2505.07378`), in `namespace Papers.arxiv_2505_07378`:

* `lem:und_p_on_Sk`: `shiftedSqSubOne`, `exists_eval_nat_eq_zero_iff_not_forall_pos_nat_nonneg`,
  `padVars`, `forall_pos_nat_nonneg_iff_padVars`, `reciprocalHomogenizeWith`,
  `reciprocalHomogenize`, `eval_map_reciprocalHomogenizeWith`,
  `forall_pos_nat_nonneg_iff_unitReciprocalSet_of_le`,
  `forall_pos_nat_nonneg_iff_unitReciprocalSet`
* `eq:R_for_tLA`, `lem:q-undecidable`: `flipUnitVars`, `bollobasPenaltyConst`,
  `bollobasReductionPolyWith`, `bollobasReductionPoly`,
  `exists_turan_knot_eval_lt_zero_of_not_bollobasRegion_nonneg`,
  `exists_turan_knot_eval_lt_zero_bollobasReductionPoly`,
  `forall_unitReciprocalSet_nonneg_iff_bollobasRegion_of_le`,
  `forall_unitReciprocalSet_nonneg_iff_bollobasRegion`,
  `exists_bollobasRegion_neg_yet_all_turan_knots_nonneg`

## Formalization notes

* **Section 2.2 (`main.tex` lines 391–395), Turán-knot witness extraction**: In the proof of
  Theorem 1, the passage from `q(x, y) < 0` on `R^k` to a Turán witness
  `x*_j = 1 - 1 / n_j, y*_j = 2 (x*_j)^2 - x*_j` with `q(x*, y*) < 0` (citing Hatami–Norine,
  Lemma 5.4) holds specifically for polynomials produced by the Hatami–Norine Bollobás-penalty
  construction (`exists_turan_knot_eval_lt_zero_of_not_bollobasRegion_nonneg`), rather than for
  every `q ∈ ℤ[x_1, ..., x_k, y_1, ..., y_k]` as quantified in Lemma 3: for instance,
  `q = (12 x_1 - 5)^2 + y_1 - 1` satisfies `q(5 / 12, 0) = -1 < 0` with `(5 / 12, 0) ∈ R`, while
  `q(x*, y*) ≥ 0` for all Turán tuples (`exists_bollobasRegion_neg_yet_all_turan_knots_nonneg`).
  Because undecidability of Theorem 1 reduces directly through the Hatami–Norine family
  `bollobasReductionPolyWith M p`, Theorem 1 itself holds in full generality without modification.
-/

@[expose] public section

namespace Papers.arxiv_2505_07378

open scoped BigOperators Topology

/-! ### 1. Zero-Locus over `ℕ` to Positive-Integer Non-Negativity and Variable Padding -/

/-- Shifts variables by `-1` and forms `P(X_1 - 1, ..., X_k - 1)^2 - 1`, which is negative at a
positive-integer tuple `(n_1, ..., n_k) ∈ (ℕ+)^k` if and only if `P(n_1 - 1, ..., n_k - 1) = 0`. -/
noncomputable def shiftedSqSubOne {k : ℕ} (P : MvPolynomial (Fin k) ℤ) :
    MvPolynomial (Fin k) ℤ :=
  (MvPolynomial.aeval (fun i : Fin k ↦ MvPolynomial.X i - 1) P) ^ 2 - 1

/-- Definitional unfolding of `shiftedSqSubOne`. -/
theorem shiftedSqSubOne_def {k : ℕ} (P : MvPolynomial (Fin k) ℤ) :
    shiftedSqSubOne P = (MvPolynomial.aeval (fun i : Fin k ↦ MvPolynomial.X i - 1) P) ^ 2 - 1 := rfl

private lemma eval_aeval_int {k : ℕ} (f : Fin k → MvPolynomial (Fin k) ℤ)
    (P : MvPolynomial (Fin k) ℤ) (z : Fin k → ℤ) :
    MvPolynomial.eval z (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval z (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p₁ i ih => rw [map_mul, MvPolynomial.aeval_X, map_mul, map_mul, MvPolynomial.eval_X, ih]

/-- Evaluation formula for `shiftedSqSubOne`. -/
@[simp, grind =]
theorem eval_shiftedSqSubOne {k : ℕ} (P : MvPolynomial (Fin k) ℤ) (z : Fin k → ℤ) :
    MvPolynomial.eval z (shiftedSqSubOne P) =
      (MvPolynomial.eval (fun i ↦ z i - 1) P) ^ 2 - 1 := by
  rw [shiftedSqSubOne, map_sub, map_pow, map_one, eval_aeval_int]
  simp

/-- A polynomial `P ∈ ℤ[X_1, ..., X_k]` has a root in `ℕ^k` if and only if `shiftedSqSubOne P` is
not everywhere nonnegative on `(ℕ+)^k`. -/
theorem exists_eval_nat_eq_zero_iff_not_forall_pos_nat_nonneg {k : ℕ}
    (P : MvPolynomial (Fin k) ℤ) :
    (∃ w : Fin k → ℕ, MvPolynomial.eval (fun i ↦ (w i : ℤ)) P = 0) ↔
      ¬ (∀ n : Fin k → ℕ, (∀ i, 1 ≤ n i) →
        0 ≤ MvPolynomial.eval (fun i ↦ (n i : ℤ)) (shiftedSqSubOne P)) := by
  push Not
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨fun i ↦ w i + 1, fun _ ↦ Nat.le_add_left 1 _, ?_⟩,
    fun ⟨n, hn, hlt⟩ ↦ ⟨fun i ↦ n i - 1, ?_⟩⟩
  · rw [eval_shiftedSqSubOne]
    have hsub : (fun i : Fin k ↦ ((w i + 1 : ℕ) : ℤ) - 1) = fun i ↦ (w i : ℤ) := by
      ext i; push_cast; ring
    rw [hsub, hw]; norm_num
  · rw [eval_shiftedSqSubOne] at hlt
    have hsub : (fun i : Fin k ↦ (n i : ℤ) - 1) = fun i ↦ ((n i - 1 : ℕ) : ℤ) := by
      ext i; have := hn i; omega
    rw [hsub] at hlt
    set v : ℤ := MvPolynomial.eval (fun i ↦ ((n i - 1 : ℕ) : ℤ)) P
    have hv0 : v ^ 2 = 0 := by nlinarith [sq_nonneg v]
    exact sq_eq_zero_iff.mp hv0

/-- Embeds a `k`-variable integer polynomial into `k' ≥ k` variables via `Fin.castLE`. -/
noncomputable def padVars {k k' : ℕ} (hk : k ≤ k') (P : MvPolynomial (Fin k) ℤ) :
    MvPolynomial (Fin k') ℤ :=
  MvPolynomial.rename (Fin.castLE hk) P

/-- Definitional unfolding of `padVars`. -/
theorem padVars_def {k k' : ℕ} (hk : k ≤ k') (P : MvPolynomial (Fin k) ℤ) :
    padVars hk P = MvPolynomial.rename (Fin.castLE hk) P := rfl

/-- Evaluation formula for `padVars`. -/
@[simp]
theorem eval_padVars {k k' : ℕ} (hk : k ≤ k') (P : MvPolynomial (Fin k) ℤ) (z : Fin k' → ℤ) :
    MvPolynomial.eval z (padVars hk P) = MvPolynomial.eval (z ∘ Fin.castLE hk) P := by
  rw [padVars, MvPolynomial.eval_rename]

/-- Positive-integer non-negativity is preserved under variable padding `k ≤ k'`. -/
theorem forall_pos_nat_nonneg_iff_padVars {k k' : ℕ} (hk : k ≤ k')
    (P : MvPolynomial (Fin k) ℤ) :
    (∀ n : Fin k → ℕ, (∀ i, 1 ≤ n i) → 0 ≤ MvPolynomial.eval (fun i ↦ (n i : ℤ)) P) ↔
      (∀ n : Fin k' → ℕ, (∀ i, 1 ≤ n i) →
        0 ≤ MvPolynomial.eval (fun i ↦ (n i : ℤ)) (padVars hk P)) := by
  refine ⟨fun h n' hn' ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [eval_padVars]
    exact h (fun j ↦ n' (Fin.castLE hk j)) fun j ↦ hn' (Fin.castLE hk j)
  · let n' : Fin k' → ℕ := fun i ↦ if hi : i.1 < k then n ⟨i.1, hi⟩ else 1
    have hn' : ∀ i, 1 ≤ n' i := fun i ↦ by
      dsimp only [n']; split_ifs with hi
      · exact hn ⟨i.1, hi⟩
      · exact le_rfl
    have hval := h n' hn'
    rw [eval_padVars] at hval
    have heq : ((fun i : Fin k' ↦ (n' i : ℤ)) ∘ Fin.castLE hk) = fun j ↦ (n j : ℤ) := by
      ext j; simp [n', j.2]
    rwa [heq] at hval

/-! ### 2. Reciprocal Homogenization for Lemma 6 -/

/-- Reciprocal homogenization `(∏_{i=1}^k x_i ^ D) q(1 / x_1, ..., 1 / x_k)` at degree bound `D`
(`main.tex` line 572). -/
noncomputable def reciprocalHomogenizeWith {k : ℕ} (D : ℕ) (q : MvPolynomial (Fin k) ℤ) :
    MvPolynomial (Fin k) ℤ :=
  ∑ m ∈ q.support,
    MvPolynomial.monomial (∑ i : Fin k, Finsupp.single i (D - m i)) (q.coeff m)

/-- Definitional unfolding of `reciprocalHomogenizeWith`. -/
theorem reciprocalHomogenizeWith_def {k : ℕ} (D : ℕ) (q : MvPolynomial (Fin k) ℤ) :
    reciprocalHomogenizeWith D q =
      ∑ m ∈ q.support,
        MvPolynomial.monomial (∑ i : Fin k, Finsupp.single i (D - m i)) (q.coeff m) := rfl

/-- Canonical reciprocal homogenization of `q` at `D = q.totalDegree` (`main.tex` line 572). -/
noncomputable def reciprocalHomogenize {k : ℕ} (q : MvPolynomial (Fin k) ℤ) :
    MvPolynomial (Fin k) ℤ :=
  reciprocalHomogenizeWith q.totalDegree q

/-- Definitional unfolding of `reciprocalHomogenize`. -/
theorem reciprocalHomogenize_def {k : ℕ} (q : MvPolynomial (Fin k) ℤ) :
    reciprocalHomogenize q = reciprocalHomogenizeWith q.totalDegree q := rfl

/-- Evaluation identity `(reciprocalHomogenizeWith D q)(x) = (∏_i x_i ^ D) * q(x_1⁻¹, ..., x_k⁻¹)`
whenever `q.totalDegree ≤ D` and `∀ i, x i ≠ 0` (`main.tex` line 572). -/
theorem eval_map_reciprocalHomogenizeWith {k : ℕ} {D : ℕ} {q : MvPolynomial (Fin k) ℤ}
    (hD : q.totalDegree ≤ D) {x : Fin k → ℝ} (hx : ∀ i, x i ≠ 0) :
    MvPolynomial.eval x ((reciprocalHomogenizeWith D q).map (Int.castRingHom ℝ)) =
      (∏ i : Fin k, x i ^ D) * MvPolynomial.eval (fun i ↦ (x i)⁻¹) (q.map (Int.castRingHom ℝ)) := by
  rw [reciprocalHomogenizeWith, map_sum, map_sum, MvPolynomial.eval_map,
    MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
  have hexp : ∀ j : Fin k, (∑ i : Fin k, Finsupp.single i (D - m i)) j = D - m j := fun j ↦ by
    have hsum_ap : ∀ s : Finset (Fin k),
        (∑ i ∈ s, Finsupp.single i (D - m i)) j = ∑ i ∈ s, (Finsupp.single i (D - m i)) j := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finsupp.add_apply, ih, Finset.sum_insert has]
    rw [hsum_ap, Fintype.sum_eq_single j (fun i hij ↦ Finsupp.single_eq_of_ne hij.symm),
      Finsupp.single_eq_same]
  have hprod_lhs : (∑ i : Fin k, Finsupp.single i (D - m i)).prod (fun i e ↦ x i ^ e) =
      ∏ i : Fin k, x i ^ (D - m i) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hexp i]
  have hprod_rhs : (∏ i ∈ m.support, (x i)⁻¹ ^ m i) = ∏ i : Fin k, (x i)⁻¹ ^ m i :=
    Finset.prod_subset (Finset.subset_univ m.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hprod_lhs, hprod_rhs]
  have hterm : (∏ i : Fin k, x i ^ (D - m i)) =
      (∏ i : Fin k, x i ^ D) * ∏ i : Fin k, (x i)⁻¹ ^ m i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmi_le : m i ≤ D := by
      have h1 : m i ≤ m.sum fun _ e ↦ e := by
        rw [Finsupp.sum]
        by_cases h0 : m i = 0
        · omega
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
      exact (h1.trans (MvPolynomial.le_totalDegree hm)).trans hD
    have hpow : x i ^ (D - m i) * x i ^ m i = x i ^ D := by
      rw [← pow_add, Nat.sub_add_cancel hmi_le]
    rw [inv_pow, ← hpow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hx i)), mul_one]
  rw [hterm]; ring

/-- Evaluation identity for `reciprocalHomogenize` on `(ℝˣ)^k`. -/
theorem eval_map_reciprocalHomogenize {k : ℕ} (q : MvPolynomial (Fin k) ℤ)
    {x : Fin k → ℝ} (hx : ∀ i, x i ≠ 0) :
    MvPolynomial.eval x ((reciprocalHomogenize q).map (Int.castRingHom ℝ)) =
      (∏ i : Fin k, x i ^ q.totalDegree) *
        MvPolynomial.eval (fun i ↦ (x i)⁻¹) (q.map (Int.castRingHom ℝ)) :=
  eval_map_reciprocalHomogenizeWith le_rfl hx

/-- Equivalence of positive-integer non-negativity and `unitReciprocalSet^k` non-negativity for
`reciprocalHomogenizeWith D q` (`q.totalDegree ≤ D`). -/
theorem forall_pos_nat_nonneg_iff_unitReciprocalSet_of_le {k : ℕ} {D : ℕ}
    {q : MvPolynomial (Fin k) ℤ} (hD : q.totalDegree ≤ D) :
    (∀ n : Fin k → ℕ, (∀ i, 1 ≤ n i) → 0 ≤ MvPolynomial.eval (fun i ↦ (n i : ℤ)) q) ↔
      (∀ x : Fin k → ℝ, (∀ i, x i ∈ unitReciprocalSet) →
        0 ≤ MvPolynomial.eval x ((reciprocalHomogenizeWith D q).map (Int.castRingHom ℝ))) := by
  have hcast_eval : ∀ n : Fin k → ℕ,
      MvPolynomial.eval (fun i ↦ (n i : ℝ)) (q.map (Int.castRingHom ℝ)) =
        ((MvPolynomial.eval (fun i ↦ (n i : ℤ)) q : ℤ) : ℝ) := fun n ↦ by
    rw [MvPolynomial.eval_map]
    exact (MvPolynomial.eval₂_comp (Int.castRingHom ℝ) (fun i ↦ (n i : ℤ)) q).symm
  refine ⟨fun hq x hx ↦ ?_, fun hp n hn ↦ ?_⟩
  · have hx_pos : ∀ i, 0 < x i := fun i ↦ (unitReciprocalSet_subset_Ioc (hx i)).1
    choose n hn hxeq using hx
    rw [eval_map_reciprocalHomogenizeWith hD fun i ↦ (hx_pos i).ne']
    have hinv : (fun i ↦ (x i)⁻¹) = fun i ↦ (n i : ℝ) := by
      ext i; rw [hxeq i, one_div, inv_inv]
    rw [hinv, hcast_eval]
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx_pos i).le D)
      (by exact_mod_cast hq n hn)
  · let x : Fin k → ℝ := fun i ↦ 1 / (n i : ℝ)
    have hx : ∀ i, x i ∈ unitReciprocalSet :=
      fun i ↦ one_div_natCast_mem_unitReciprocalSet (hn i)
    have hx_pos : ∀ i, 0 < x i := fun i ↦ (unitReciprocalSet_subset_Ioc (hx i)).1
    have hval := hp x hx
    rw [eval_map_reciprocalHomogenizeWith hD fun i ↦ (hx_pos i).ne'] at hval
    have hinv : (fun i ↦ (x i)⁻¹) = fun i ↦ (n i : ℝ) := by
      ext i; dsimp only [x]; rw [one_div, inv_inv]
    rw [hinv, hcast_eval] at hval
    have hprod_pos : 0 < ∏ i : Fin k, x i ^ D :=
      Finset.prod_pos fun i _ ↦ pow_pos (hx_pos i) D
    have hreal : (0 : ℝ) ≤ (MvPolynomial.eval (fun i ↦ (n i : ℤ)) q : ℤ) :=
      nonneg_of_mul_nonneg_right hval hprod_pos
    exact_mod_cast hreal

/-- Canonical Lemma 6 equivalence: `q ≥ 0` on `(ℕ+)^k` if and only if `reciprocalHomogenize q ≥ 0`
on `unitReciprocalSet^k`. -/
theorem forall_pos_nat_nonneg_iff_unitReciprocalSet {k : ℕ} (q : MvPolynomial (Fin k) ℤ) :
    (∀ n : Fin k → ℕ, (∀ i, 1 ≤ n i) → 0 ≤ MvPolynomial.eval (fun i ↦ (n i : ℤ)) q) ↔
      (∀ x : Fin k → ℝ, (∀ i, x i ∈ unitReciprocalSet) →
        0 ≤ MvPolynomial.eval x ((reciprocalHomogenize q).map (Int.castRingHom ℝ))) :=
  forall_pos_nat_nonneg_iff_unitReciprocalSet_of_le le_rfl

/-! ### 3. Hatami–Norine Bollobás-Region Concavity Reduction for Lemma 3 -/

/-- Reflects each variable across `[0, 1]` via `x_i ↦ 1 - x_i`, mapping `{1 / t : t ≥ 1}` to the
Turán edge densities `{1 - 1 / t : t ≥ 1}`. -/
noncomputable def flipUnitVars {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    MvPolynomial (Fin k) ℤ :=
  MvPolynomial.aeval (fun i : Fin k ↦ 1 - MvPolynomial.X i) p

/-- Definitional unfolding of `flipUnitVars`. -/
theorem flipUnitVars_def {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    flipUnitVars p = MvPolynomial.aeval (fun i : Fin k ↦ 1 - MvPolynomial.X i) p := rfl

/-- Evaluation of `(flipUnitVars p).map (Int.castRingHom ℝ)` at `x : Fin k → ℝ`. -/
@[grind =]
theorem eval_map_flipUnitVars {k : ℕ} (p : MvPolynomial (Fin k) ℤ) (x : Fin k → ℝ) :
    MvPolynomial.eval x ((flipUnitVars p).map (Int.castRingHom ℝ)) =
      MvPolynomial.eval (fun i ↦ 1 - x i) (p.map (Int.castRingHom ℝ)) := by
  rw [flipUnitVars]
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, ih₁, ih₂, map_add, map_add]
  | mul_X p₁ i ih =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul, map_mul, ih, map_mul, map_mul]
    simp

/-- Subadditive integer penalty `1 + energyDerivWeight (flipUnitVars p)` ensuring strict concavity
of the Bollobás-penalized objective on every Turán subinterval `[1 - 1 / t, 1 - 1 / (t + 1)]`. -/
noncomputable def bollobasPenaltyConst {k : ℕ} (p : MvPolynomial (Fin k) ℤ) : ℕ :=
  1 + energyDerivWeight (flipUnitVars p)

/-- Definitional unfolding of `bollobasPenaltyConst`. -/
theorem bollobasPenaltyConst_def {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    bollobasPenaltyConst p = 1 + energyDerivWeight (flipUnitVars p) := rfl

/-- `bollobasPenaltyConst p` is always at least `1`. -/
theorem one_le_bollobasPenaltyConst {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    1 ≤ bollobasPenaltyConst p := Nat.le_add_right 1 _

/-- Hatami–Norine Bollobás-region reduction polynomial
`p(1 - x_1, ..., 1 - x_k) + M ∑_{i=1}^k (y_i - (2 x_i ^ 2 - x_i))` with penalty `M`. -/
noncomputable def bollobasReductionPolyWith {k : ℕ} (M : ℕ) (p : MvPolynomial (Fin k) ℤ) :
    MvPolynomial (Fin k ⊕ Fin k) ℤ :=
  (flipUnitVars p).rename Sum.inl +
    MvPolynomial.C (M : ℤ) *
      ∑ i : Fin k,
        (MvPolynomial.X (Sum.inr i) -
          (2 * MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i)))

/-- Definitional unfolding of `bollobasReductionPolyWith`. -/
theorem bollobasReductionPolyWith_def {k : ℕ} (M : ℕ) (p : MvPolynomial (Fin k) ℤ) :
    bollobasReductionPolyWith M p =
      (flipUnitVars p).rename Sum.inl +
        MvPolynomial.C (M : ℤ) *
          ∑ i : Fin k,
            (MvPolynomial.X (Sum.inr i) -
              (2 * MvPolynomial.X (Sum.inl i) ^ 2 - MvPolynomial.X (Sum.inl i))) := rfl

/-- Canonical Hatami–Norine Bollobás-region reduction polynomial with `M = bollobasPenaltyConst p`.
-/
noncomputable def bollobasReductionPoly {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    MvPolynomial (Fin k ⊕ Fin k) ℤ :=
  bollobasReductionPolyWith (bollobasPenaltyConst p) p

/-- Definitional unfolding of `bollobasReductionPoly`. -/
theorem bollobasReductionPoly_def {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    bollobasReductionPoly p = bollobasReductionPolyWith (bollobasPenaltyConst p) p := rfl

/-- Evaluation of `(bollobasReductionPolyWith M p).map (Int.castRingHom ℝ)` on `(x, y)`. -/
@[grind =]
theorem eval_map_bollobasReductionPolyWith {k : ℕ} (M : ℕ) (p : MvPolynomial (Fin k) ℤ)
    (x y : Fin k → ℝ) :
    MvPolynomial.eval (Sum.elim x y) ((bollobasReductionPolyWith M p).map (Int.castRingHom ℝ)) =
      MvPolynomial.eval (fun i ↦ 1 - x i) (p.map (Int.castRingHom ℝ)) +
        (M : ℝ) * ∑ i : Fin k, (y i - (2 * x i ^ 2 - x i)) := by
  have hev : MvPolynomial.eval (Sum.elim x y)
      (((flipUnitVars p).rename Sum.inl).map (Int.castRingHom ℝ)) =
      MvPolynomial.eval (fun i ↦ 1 - x i) (p.map (Int.castRingHom ℝ)) := by
    rw [MvPolynomial.map_rename, MvPolynomial.eval_rename]
    exact eval_map_flipUnitVars p x
  rw [bollobasReductionPolyWith, map_add, map_add, hev]
  simp [MvPolynomial.eval_map]

/-- Evaluation of `(bollobasReductionPoly p).map (Int.castRingHom ℝ)` on `(x, y)`. -/
@[grind =]
theorem eval_map_bollobasReductionPoly {k : ℕ} (p : MvPolynomial (Fin k) ℤ) (x y : Fin k → ℝ) :
    MvPolynomial.eval (Sum.elim x y) ((bollobasReductionPoly p).map (Int.castRingHom ℝ)) =
      MvPolynomial.eval (fun i ↦ 1 - x i) (p.map (Int.castRingHom ℝ)) +
        (bollobasPenaltyConst p : ℝ) * ∑ i : Fin k, (y i - (2 * x i ^ 2 - x i)) :=
  eval_map_bollobasReductionPolyWith (bollobasPenaltyConst p) p x y

/-! #### Concavity Helpers on Turán Subintervals -/

private lemma poly_eval_sum' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (α : ℝ) :
    (∑ a ∈ s, f a).eval α = ∑ a ∈ s, (f a).eval α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Polynomial.eval_add, ih, Finset.sum_insert has]

private noncomputable def bollobasSlicePoly {k : ℕ} (q : MvPolynomial (Fin k) ℤ) (x : Fin k → ℝ)
    (i : Fin k) : Polynomial ℝ :=
  ∑ m ∈ q.support,
    Polynomial.monomial (m i) ((q.coeff m : ℝ) * ∏ j ∈ Finset.univ.erase i, x j ^ m j)

private lemma eval_bollobasSlicePoly {k : ℕ} (q : MvPolynomial (Fin k) ℤ) (x : Fin k → ℝ)
    (i : Fin k) (α : ℝ) :
    (bollobasSlicePoly q x i).eval α =
      MvPolynomial.eval (Function.update x i α) (q.map (Int.castRingHom ℝ)) := by
  rw [bollobasSlicePoly, poly_eval_sum', MvPolynomial.eval_map, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_monomial, Finset.prod_subset (Finset.subset_univ m.support)
    (fun j _ hj ↦ by rw [Finsupp.notMem_support_iff.mp hj, pow_zero])]
  have hprod : (∏ j : Fin k, Function.update x i α j ^ m j) =
      α ^ m i * ∏ j ∈ Finset.univ.erase i, x j ^ m j := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Function.update x i α j ^ m j)
      (Finset.mem_univ i), Function.update_self]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp only [eq_intCast]; rw [hprod]; ring

private lemma abs_bollobasSlicePoly_deriv2_le {k : ℕ} (q : MvPolynomial (Fin k) ℤ) {x : Fin k → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) (i : Fin k) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |(bollobasSlicePoly q x i).derivative.derivative.eval z| ≤ energyDerivWeight q := by
  have habs_int : ∀ c : ℤ, |(c : ℝ)| = (c.natAbs : ℝ) := fun c ↦ by
    rcases Int.natAbs_eq c with h | h <;> rw [h] <;> simp
  have hprod_le : ∀ m : Fin k →₀ ℕ, |∏ j ∈ Finset.univ.erase i, x j ^ m j| ≤ 1 := fun m ↦ by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx j).1 _)]
    have haux : ∀ s : Finset (Fin k), ∏ j ∈ s, x j ^ m j ≤ 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hjs ih =>
        rw [Finset.prod_insert hjs]
        exact (mul_le_mul (pow_le_one₀ (hx j).1 (hx j).2) ih
          (Finset.prod_nonneg fun r _ ↦ pow_nonneg (hx r).1 _) zero_le_one).trans_eq (one_mul 1)
    exact haux _
  have hdeg : ∀ m : Fin k →₀ ℕ, m i ≤ m.sum fun _ e ↦ e := fun m ↦ by
    rw [Finsupp.sum]
    by_cases hmi : m i = 0
    · omega
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hmi)
  have hw : energyDerivWeight q =
      ∑ m ∈ q.support, (q.coeff m).natAbs * (m.sum fun _ e ↦ e) * ((m.sum fun _ e ↦ e) + 1) := rfl
  rw [hw, Nat.cast_sum, bollobasSlicePoly, Polynomial.derivative_sum,
    Polynomial.derivative_sum, poly_eval_sum']
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [Polynomial.derivative_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial,
    abs_mul, abs_mul, abs_mul, abs_mul, habs_int, Nat.abs_cast, Nat.abs_cast,
    abs_of_nonneg (pow_nonneg hz.1 _)]
  have hm_le : (m i : ℝ) * ((m i - 1 : ℕ) : ℝ) ≤
      (m.sum fun _ e ↦ e : ℕ) * (((m.sum fun _ e ↦ e : ℕ) : ℝ) + 1) := by
    have hd : (m i : ℝ) ≤ (m.sum fun _ e ↦ e : ℕ) := Nat.cast_le.mpr (hdeg m)
    have hd1 : ((m i - 1 : ℕ) : ℝ) ≤ ((m.sum fun _ e ↦ e : ℕ) : ℝ) + 1 := by
      have : m i - 1 ≤ (m.sum fun _ e ↦ e) + 1 := by have := hdeg m; omega
      exact_mod_cast this
    exact mul_le_mul hd hd1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpz : z ^ (m i - 1 - 1) ≤ 1 := pow_le_one₀ hz.1 hz.2
  have h12 : ((q.coeff m).natAbs : ℝ) * |∏ j ∈ Finset.univ.erase i, x j ^ m j| ≤
      (q.coeff m).natAbs :=
    (mul_le_mul_of_nonneg_left (hprod_le m) (Nat.cast_nonneg _)).trans_eq (mul_one _)
  have h34 : (m i : ℝ) * ((m i - 1 : ℕ) : ℝ) * z ^ (m i - 1 - 1) ≤
      (m.sum fun _ e ↦ e : ℕ) * (((m.sum fun _ e ↦ e : ℕ) : ℝ) + 1) :=
    (mul_le_mul hm_le hpz (pow_nonneg hz.1 _) (by positivity)).trans_eq (mul_one _)
  have hassoc : ((q.coeff m).natAbs : ℝ) * |∏ j ∈ Finset.univ.erase i, x j ^ m j| *
      (m i : ℝ) * ((m i - 1 : ℕ) : ℝ) * z ^ (m i - 1 - 1) =
      (((q.coeff m).natAbs : ℝ) * |∏ j ∈ Finset.univ.erase i, x j ^ m j|) *
        ((m i : ℝ) * ((m i - 1 : ℕ) : ℝ) * z ^ (m i - 1 - 1)) := by ring
  rw [hassoc]
  exact (mul_le_mul h12 h34
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hz.1 _))
    (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)

private lemma min_le_poly_eval_of_deriv2_nonpos' {R : Polynomial ℝ} {a b : ℝ}
    (hderiv2 : ∀ x ∈ Set.Icc a b, R.derivative.derivative.eval x ≤ 0)
    {α : ℝ} (hα : α ∈ Set.Icc a b) :
    min (R.eval a) (R.eval b) ≤ R.eval α := by
  have hcont : ∀ Q : Polynomial ℝ, ContinuousOn (fun x ↦ Q.eval x) (Set.Icc a b) := fun Q ↦
    (continuous_iff_continuousAt.mpr fun x ↦ (Q.hasDerivAt x).continuousAt).continuousOn
  have hmono : ∀ {Q : Polynomial ℝ} {u v : ℝ}, a ≤ u → v ≤ b → u < v →
      (∀ x ∈ Set.Icc u v, 0 ≤ Q.derivative.eval x) → Q.eval u ≤ Q.eval v := by
    intro Q u v hau hvb huv hd
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope (fun x ↦ Q.eval x)
      (fun x ↦ Q.derivative.eval x) huv
      ((continuous_iff_continuousAt.mpr fun x ↦ (Q.hasDerivAt x).continuousAt).continuousOn)
      (fun x _ ↦ Q.hasDerivAt x)
    have hpos : 0 < v - u := sub_pos.mpr huv
    have := mul_nonneg (hd c ⟨hc.1.le, hc.2.le⟩) hpos.le
    rw [hs, div_mul_cancel₀ _ hpos.ne'] at this; linarith
  rcases hα.1.eq_or_lt with rfl | hlt_a
  · exact min_le_left _ _
  · rcases hα.2.eq_or_lt with rfl | hlt_b
    · exact min_le_right _ _
    · obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope (fun x ↦ R.eval x)
        (fun x ↦ R.derivative.eval x) hlt_a
        ((hcont R).mono (Set.Icc_subset_Icc le_rfl hα.2)) (fun x _ ↦ R.hasDerivAt x)
      obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope (fun x ↦ R.eval x)
        (fun x ↦ R.derivative.eval x) hlt_b
        ((hcont R).mono (Set.Icc_subset_Icc hα.1 le_rfl)) (fun x _ ↦ R.hasDerivAt x)
      have hantitone : R.derivative.eval c₂ ≤ R.derivative.eval c₁ := by
        have hneg := hmono (Q := -R.derivative) hc₁.1.le hc₂.2.le (hc₁.2.trans hc₂.1) fun x hx ↦ by
          rw [Polynomial.derivative_neg, Polynomial.eval_neg, neg_nonneg]
          exact hderiv2 x ⟨hc₁.1.le.trans hx.1, hx.2.trans hc₂.2.le⟩
        simpa using hneg
      by_cases hd1 : 0 ≤ R.derivative.eval c₁
      · have hpos1 : 0 < α - a := sub_pos.mpr hlt_a
        have := mul_nonneg hd1 hpos1.le
        rw [hs₁, div_mul_cancel₀ _ hpos1.ne'] at this
        exact (min_le_left _ _).trans (by linarith)
      · have hd2 : R.derivative.eval c₂ ≤ 0 := hantitone.trans (le_of_not_ge hd1)
        have hpos2 : 0 < b - α := sub_pos.mpr hlt_b
        have := mul_nonpos_of_nonpos_of_nonneg hd2 hpos2.le
        rw [hs₂, div_mul_cancel₀ _ hpos2.ne'] at this
        exact (min_le_right _ _).trans (by linarith)

/-- 1D concavity minimization for `P(α) + M * (bollobasTriangleBound α - (2 α^2 - α))` on `[0, 1]`.
-/
private lemma exists_turan_or_one_le_bollobasPenalized (P : Polynomial ℝ) {B₂ M : ℝ}
    (hB₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.derivative.eval x| ≤ B₂)
    (hM : B₂ ≤ 4 * M) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α₀ : ℝ, (α₀ = 1 ∨ ∃ t : ℕ, 1 ≤ t ∧ α₀ = 1 - 1 / (t : ℝ)) ∧
      P.eval α₀ ≤
        P.eval α + M * (DenseGraphLimits.bollobasTriangleBound α - (2 * α ^ 2 - α)) := by
  rcases hα.2.eq_or_lt with rfl | hlt1
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [DenseGraphLimits.bollobasTriangleBound_one]; norm_num
  · have hsub_pos : 0 < 1 - α := sub_pos.mpr hlt1
    let t : ℕ := ⌊(1 - α)⁻¹⌋₊
    have ht1 : 1 ≤ t := Nat.le_floor (by
      rw [Nat.cast_one]; exact (one_le_inv₀ hsub_pos).mpr (by linarith [hα.1]))
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    have hfl_le : (t : ℝ) ≤ (1 - α)⁻¹ := Nat.floor_le (by positivity)
    have hfl_lt : (1 - α)⁻¹ < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    let a : ℝ := 1 - 1 / (t : ℝ)
    let b : ℝ := 1 - 1 / ((t : ℝ) + 1)
    have ha0 : 0 ≤ a := sub_nonneg.mpr (div_le_one_of_le₀ (Nat.one_le_cast.mpr ht1) ht_pos.le)
    have hb1 : b ≤ 1 := by
      dsimp only [b]; linarith [show (0 : ℝ) < 1 / ((t : ℝ) + 1) by positivity]
    have hα_ab : α ∈ Set.Icc a b := by
      have h1 : 1 - α ≤ 1 / (t : ℝ) := one_div (t : ℝ) ▸ (le_inv_comm₀ ht_pos hsub_pos).mp hfl_le
      have h2 : 1 / ((t : ℝ) + 1) < 1 - α :=
        one_div ((t : ℝ) + 1) ▸ (inv_lt_comm₀ hsub_pos (by linarith)).mp hfl_lt
      exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    let Q : Polynomial ℝ :=
      Polynomial.C (-2 * M) * Polynomial.X ^ 2 +
        Polynomial.C (2 * M * (a + b)) * Polynomial.X - Polynomial.C (2 * M * a * b)
    let R : Polynomial ℝ := P + Q
    have hQ_eval : ∀ x : ℝ, Q.eval x = M * (2 * (x - a) * (b - x)) := fun x ↦ by simp [Q]; ring
    have hQ_deriv2 : ∀ x : ℝ, Q.derivative.derivative.eval x = -4 * M := fun x ↦ by
      simp [Q]; ring
    have hmin : min (R.eval a) (R.eval b) ≤ R.eval α := by
      refine min_le_poly_eval_of_deriv2_nonpos' (fun z hz ↦ ?_) hα_ab
      have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0.trans hz.1, hz.2.trans hb1⟩
      have hP2 := (le_abs_self _).trans (hB₂ z hz01)
      simp only [R, Polynomial.derivative_add, Polynomial.eval_add, hQ_deriv2]
      linarith
    have hRa : R.eval a = P.eval a := by simp [R, hQ_eval]
    have hRb : R.eval b = P.eval b := by simp [R, hQ_eval]
    have hRα : R.eval α = P.eval α +
        M * (DenseGraphLimits.bollobasTriangleBound α - (2 * α ^ 2 - α)) := by
      rw [Polynomial.eval_add, hQ_eval,
        DenseGraphLimits.bollobasTriangleBound_sub_two_mul_sq_sub_of_mem_Icc ht1 hα_ab]
    rw [hRa, hRb, hRα] at hmin
    rcases min_cases (P.eval a) (P.eval b) with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact ⟨a, Or.inr ⟨t, ht1, rfl⟩, heq ▸ hmin⟩
    · exact ⟨b, Or.inr ⟨t + 1, by omega, by dsimp [b]; push_cast; rfl⟩, heq ▸ hmin⟩

private lemma continuous_eval_real' {σ : Type*} (q : MvPolynomial σ ℝ) :
    Continuous fun x : σ → ℝ ↦ MvPolynomial.eval x q := by
  classical
  have hsum : ∀ s : Finset (σ →₀ ℕ),
      Continuous fun x : σ → ℝ ↦ ∑ d ∈ s, q.coeff d * ∏ i ∈ d.support, x i ^ d i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert d s hds ih =>
      simp_rw [Finset.sum_insert hds]; refine Continuous.add (continuous_const.mul ?_) ih
      have hprod : ∀ t : Finset σ, Continuous fun x : σ → ℝ ↦ ∏ i ∈ t, x i ^ d i := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i t hit iht =>
          simp_rw [Finset.prod_insert hit]; exact ((continuous_apply i).pow (d i)).mul iht
      exact hprod d.support
  exact (funext fun x ↦ MvPolynomial.eval_eq x q) ▸ hsum q.support

/-- Hatami–Norine Turán-knot witness extraction (`main.tex` lines 391–395): whenever
`M ≥ bollobasPenaltyConst p` and `bollobasReductionPolyWith M p` fails to be everywhere nonnegative
on `DenseGraphLimits.bollobasRegion^k`, there exist positive integers `n : Fin k → ℕ`
(`∀ i, 1 ≤ n i`) such that the Turán tuple `x* i = 1 - 1 / n_i, y* i = 2 (x* i)^2 - x* i` lies in
`DenseGraphLimits.bollobasRegion^k` and satisfies `bollobasReductionPolyWith M p (x*, y*) < 0`. -/
theorem exists_turan_knot_eval_lt_zero_of_not_bollobasRegion_nonneg {k : ℕ}
    {p : MvPolynomial (Fin k) ℤ} {M : ℕ} (hM : bollobasPenaltyConst p ≤ M)
    (hnot : ¬ (∀ x y : Fin k → ℝ,
      (∀ i, (x i, y i) ∈ DenseGraphLimits.bollobasRegion) →
      0 ≤ MvPolynomial.eval (Sum.elim x y)
        ((bollobasReductionPolyWith M p).map (Int.castRingHom ℝ)))) :
    ∃ n : Fin k → ℕ, (∀ i, 1 ≤ n i) ∧
      (∀ i, (1 - 1 / (n i : ℝ),
        2 * (1 - 1 / (n i : ℝ)) ^ 2 - (1 - 1 / (n i : ℝ))) ∈
          DenseGraphLimits.bollobasRegion) ∧
      MvPolynomial.eval
        (Sum.elim (fun i ↦ 1 - 1 / (n i : ℝ))
          (fun i ↦ 2 * (1 - 1 / (n i : ℝ)) ^ 2 - (1 - 1 / (n i : ℝ))))
        ((bollobasReductionPolyWith M p).map (Int.castRingHom ℝ)) < 0 := by
  push Not at hnot
  rcases hnot with ⟨x, y, hxy, hlt0⟩
  let pFlip := flipUnitVars p
  let gap (u : ℝ) : ℝ := DenseGraphLimits.bollobasTriangleBound u - (2 * u ^ 2 - u)
  let qTilde (v : Fin k → ℝ) : ℝ :=
    MvPolynomial.eval v (pFlip.map (Int.castRingHom ℝ)) + (M : ℝ) * ∑ i : Fin k, gap (v i)
  have hqTilde_lt : qTilde x < 0 := by
    refine lt_of_le_of_lt ?_ hlt0
    rw [eval_map_bollobasReductionPolyWith, ← eval_map_flipUnitVars]
    dsimp only [qTilde, pFlip, gap]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    gcongr with i
    exact (DenseGraphLimits.mem_bollobasRegion_iff.mp (hxy i)).2.2
  have hMR : (1 : ℝ) + (energyDerivWeight pFlip : ℝ) ≤ M := by
    have : 1 + energyDerivWeight pFlip ≤ M := hM
    exact_mod_cast this
  let isKnot (u : ℝ) : Prop := u = 1 ∨ ∃ t : ℕ, 1 ≤ t ∧ u = 1 - 1 / (t : ℝ)
  have hknot_01 : ∀ {u : ℝ}, isKnot u → u ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨zero_le_one, le_rfl⟩
    · exact (DenseGraphLimits.mem_bollobasRegion_iff.mp
        (DenseGraphLimits.one_sub_inv_pair_mem_bollobasRegion ht)).1
  have hknot_gap : ∀ {u : ℝ}, isKnot u → gap u = 0 := fun hu ↦
    sub_eq_zero.mpr
      ((DenseGraphLimits.bollobasTriangleBound_eq_two_mul_sq_sub_iff (hknot_01 hu)).mpr hu)
  have hstep : ∀ (m : ℕ), m ≤ k → ∀ v : Fin k → ℝ, (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) →
      (∀ j : Fin k, j.1 < m → isKnot (v j)) →
      ∃ z : Fin k → ℝ, (∀ j, isKnot (z j)) ∧ qTilde z ≤ qTilde v := by
    intro m hm; obtain ⟨d, hd⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
    induction d generalizing m with
    | zero => intro v _ hvm; exact ⟨v, fun j ↦ hvm j (by omega), le_rfl⟩
    | succ d ih =>
      intro v hv01 hvm; let i : Fin k := ⟨m, by omega⟩
      have hB0 : (0 : ℝ) ≤ energyDerivWeight pFlip := Nat.cast_nonneg _
      obtain ⟨α₀, hα₀_knot, hα₀_le⟩ :=
        exists_turan_or_one_le_bollobasPenalized (bollobasSlicePoly pFlip v i)
          (B₂ := (energyDerivWeight pFlip : ℝ)) (M := (M : ℝ))
          (fun z hz ↦ abs_bollobasSlicePoly_deriv2_le pFlip hv01 i hz) (by linarith) (hv01 i)
      let v' := Function.update v i α₀
      have hv'01 : ∀ j, v' j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa [v'] using hknot_01 hα₀_knot
        · simpa [v', Function.update_of_ne hji] using hv01 j
      have hv'm : ∀ j : Fin k, j.1 < m + 1 → isKnot (v' j) := fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; dsimp only [v']; rw [Function.update_self]; exact hα₀_knot
        · have hjm : j.1 ≠ m := by simpa [i] using Fin.val_ne_of_ne hji
          dsimp only [v']; rw [Function.update_of_ne hji]; exact hvm j (by omega)
      have hq_le : qTilde v' ≤ qTilde v := by
        dsimp only [qTilde]; rw [← eval_bollobasSlicePoly pFlip v i α₀]
        have hev_v : MvPolynomial.eval v (pFlip.map (Int.castRingHom ℝ)) =
            (bollobasSlicePoly pFlip v i).eval (v i) := by
          conv_lhs => rw [(Function.update_eq_self i v).symm]
          exact (eval_bollobasSlicePoly pFlip v i (v i)).symm
        rw [hev_v, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun j ↦ gap (v j)) (Finset.mem_univ i)]
        have herase : ∑ j ∈ Finset.univ.erase i, gap (v' j) =
            ∑ j ∈ Finset.univ.erase i, gap (v j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            simp [v', Function.update_of_ne (Finset.mem_erase.mp hj).1]
        have hgap0 : gap α₀ = 0 := hknot_gap hα₀_knot
        simp only [v', Function.update_self, hgap0] at herase ⊢; rw [herase]; linarith
      obtain ⟨z, hz_knot, hz_le⟩ := ih (m + 1) (by omega) (by omega) v' hv'01 hv'm
      exact ⟨z, hz_knot, hz_le.trans hq_le⟩
  obtain ⟨z, hz_knot, hz_le⟩ := hstep 0 (Nat.zero_le k) x
    (fun i ↦ (DenseGraphLimits.mem_bollobasRegion_iff.mp (hxy i)).1)
    (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
  have hz_eval_lt : MvPolynomial.eval z (pFlip.map (Int.castRingHom ℝ)) < 0 := by
    have hq_z : qTilde z = MvPolynomial.eval z (pFlip.map (Int.castRingHom ℝ)) := by
      dsimp only [qTilde]
      rw [Finset.sum_eq_zero fun i _ ↦ hknot_gap (hz_knot i), mul_zero, add_zero]
    linarith
  let seq : ℕ → Fin k → ℝ := fun N i ↦ if z i = 1 then 1 - 1 / ((N : ℝ) + 1) else z i
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 z) := tendsto_pi_nhds.mpr fun i ↦ by
    dsimp only [seq]; split_ifs with h1
    · rw [h1]
      have ht0 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at ht0
    · exact tendsto_const_nhds
  have hev_tend : Filter.Tendsto
      (fun N ↦ MvPolynomial.eval (seq N) (pFlip.map (Int.castRingHom ℝ))) Filter.atTop
      (𝓝 (MvPolynomial.eval z (pFlip.map (Int.castRingHom ℝ)))) :=
    (continuous_eval_real' _).continuousAt.tendsto.comp htend
  have hevent : ∀ᶠ N in Filter.atTop,
      MvPolynomial.eval (seq N) (pFlip.map (Int.castRingHom ℝ)) < 0 :=
    hev_tend.eventually (gt_mem_nhds hz_eval_lt)
  obtain ⟨N₀, hN₀_lt⟩ := hevent.exists
  have hseq_knot : ∀ i, ∃ t : ℕ, 1 ≤ t ∧ seq N₀ i = 1 - 1 / (t : ℝ) := fun i ↦ by
    dsimp only [seq]; split_ifs with h1
    · exact ⟨N₀ + 1, by omega, by push_cast; rfl⟩
    · exact (hz_knot i).resolve_left h1
  choose n hn hneq using hseq_knot
  refine ⟨n, hn, fun i ↦ DenseGraphLimits.one_sub_inv_pair_mem_bollobasRegion (hn i), ?_⟩
  rw [eval_map_bollobasReductionPolyWith, ← eval_map_flipUnitVars]
  have hseq_eq : (fun i ↦ 1 - 1 / (n i : ℝ)) = seq N₀ := funext fun i ↦ (hneq i).symm
  have hsum0 : ∑ i : Fin k, (2 * (1 - 1 / (n i : ℝ)) ^ 2 - (1 - 1 / (n i : ℝ)) -
      (2 * (1 - 1 / (n i : ℝ)) ^ 2 - (1 - 1 / (n i : ℝ)))) = 0 := by simp
  rw [hsum0, mul_zero, add_zero, hseq_eq]
  exact hN₀_lt

/-- Specialization of `exists_turan_knot_eval_lt_zero_of_not_bollobasRegion_nonneg` to
`bollobasReductionPoly p`. -/
theorem exists_turan_knot_eval_lt_zero_bollobasReductionPoly {k : ℕ}
    {p : MvPolynomial (Fin k) ℤ}
    (hnot : ¬ (∀ x y : Fin k → ℝ,
      (∀ i, (x i, y i) ∈ DenseGraphLimits.bollobasRegion) →
      0 ≤ MvPolynomial.eval (Sum.elim x y) ((bollobasReductionPoly p).map (Int.castRingHom ℝ)))) :
    ∃ n : Fin k → ℕ, (∀ i, 1 ≤ n i) ∧
      (∀ i, (1 - 1 / (n i : ℝ),
        2 * (1 - 1 / (n i : ℝ)) ^ 2 - (1 - 1 / (n i : ℝ))) ∈
          DenseGraphLimits.bollobasRegion) ∧
      MvPolynomial.eval
        (Sum.elim (fun i ↦ 1 - 1 / (n i : ℝ))
          (fun i ↦ 2 * (1 - 1 / (n i : ℝ)) ^ 2 - (1 - 1 / (n i : ℝ))))
        ((bollobasReductionPoly p).map (Int.castRingHom ℝ)) < 0 :=
  exists_turan_knot_eval_lt_zero_of_not_bollobasRegion_nonneg le_rfl hnot

/-- Hatami–Norine equivalence (`\label{lem:q-undecidable}`, Lemma 5.4): for any
`M ≥ bollobasPenaltyConst p`, `p ≥ 0` on `unitReciprocalSet^k` if and only if
`bollobasReductionPolyWith M p ≥ 0` on `DenseGraphLimits.bollobasRegion^k`. -/
theorem forall_unitReciprocalSet_nonneg_iff_bollobasRegion_of_le {k : ℕ}
    (p : MvPolynomial (Fin k) ℤ) {M : ℕ} (hM : bollobasPenaltyConst p ≤ M) :
    (∀ u : Fin k → ℝ, (∀ i, u i ∈ unitReciprocalSet) →
      0 ≤ MvPolynomial.eval u (p.map (Int.castRingHom ℝ))) ↔
    (∀ x y : Fin k → ℝ, (∀ i, (x i, y i) ∈ DenseGraphLimits.bollobasRegion) →
      0 ≤ MvPolynomial.eval (Sum.elim x y)
        ((bollobasReductionPolyWith M p).map (Int.castRingHom ℝ))) := by
  refine ⟨fun hp ↦ ?_, fun hq u hu ↦ ?_⟩
  · by_contra hnot
    obtain ⟨n, hn, _, hlt⟩ := exists_turan_knot_eval_lt_zero_of_not_bollobasRegion_nonneg hM hnot
    rw [eval_map_bollobasReductionPolyWith] at hlt
    have hflip : (fun i : Fin k ↦ 1 - (1 - 1 / (n i : ℝ))) = fun i ↦ 1 / (n i : ℝ) := by
      ext i; ring
    simp only [sub_self, Finset.sum_const_zero, mul_zero, add_zero, hflip] at hlt
    exact hlt.not_ge (hp _ fun i ↦ one_div_natCast_mem_unitReciprocalSet (hn i))
  · choose n hn hueq using hu
    let x : Fin k → ℝ := fun i ↦ 1 - 1 / (n i : ℝ)
    let y : Fin k → ℝ := fun i ↦ 2 * (x i) ^ 2 - x i
    have hval := hq x y fun i ↦ DenseGraphLimits.one_sub_inv_pair_mem_bollobasRegion (hn i)
    rw [eval_map_bollobasReductionPolyWith] at hval
    have hx_sub : (fun i ↦ 1 - x i) = u := by ext i; dsimp [x]; rw [hueq i]; ring
    simpa [y, hx_sub] using hval

/-- Canonical Hatami–Norine equivalence for `bollobasReductionPoly p`.
-/
theorem forall_unitReciprocalSet_nonneg_iff_bollobasRegion {k : ℕ}
    (p : MvPolynomial (Fin k) ℤ) :
    (∀ u : Fin k → ℝ, (∀ i, u i ∈ unitReciprocalSet) →
      0 ≤ MvPolynomial.eval u (p.map (Int.castRingHom ℝ))) ↔
    (∀ x y : Fin k → ℝ, (∀ i, (x i, y i) ∈ DenseGraphLimits.bollobasRegion) →
      0 ≤ MvPolynomial.eval (Sum.elim x y) ((bollobasReductionPoly p).map (Int.castRingHom ℝ))) :=
  forall_unitReciprocalSet_nonneg_iff_bollobasRegion_of_le p le_rfl

/-- Clarifying counterexample on `Fin 6 ⊕ Fin 6` (`main.tex` lines 391–395): there exists an
explicit integer polynomial `q` (namely `(12 x_1 - 5)^2 + y_1 - 1`) that takes the value `-1 < 0` on
`DenseGraphLimits.bollobasRegion^6` at `(5 / 12, 0)`, yet satisfies `0 ≤ q(x*, y*)` at every
Turán tuple `x* i = 1 - 1 / n_i, y* i = 2 (x* i)^2 - x* i` (`1 ≤ n_i`). -/
theorem exists_bollobasRegion_neg_yet_all_turan_knots_nonneg :
    ∃ q : MvPolynomial (Fin 6 ⊕ Fin 6) ℤ,
      (∃ x y : Fin 6 → ℝ, (∀ i, (x i, y i) ∈ DenseGraphLimits.bollobasRegion) ∧
        MvPolynomial.eval (Sum.elim x y) (q.map (Int.castRingHom ℝ)) < 0) ∧
      ∀ n : Fin 6 → ℕ, (∀ i, 1 ≤ n i) →
        0 ≤ MvPolynomial.eval
          (Sum.elim (fun i ↦ 1 - 1 / (n i : ℝ))
            (fun i ↦ 2 * (1 - 1 / (n i : ℝ)) ^ 2 - (1 - 1 / (n i : ℝ))))
          (q.map (Int.castRingHom ℝ)) := by
  let q : MvPolynomial (Fin 6 ⊕ Fin 6) ℤ :=
    (12 * MvPolynomial.X (Sum.inl 0) - 5) ^ 2 + MvPolynomial.X (Sum.inr 0) - 1
  refine ⟨q, ?_, fun n hn ↦ ?_⟩
  · let x : Fin 6 → ℝ := Function.update 0 0 (5 / 12)
    let y : Fin 6 → ℝ := 0
    refine ⟨x, y, fun i ↦ ?_, ?_⟩
    · rw [DenseGraphLimits.mem_bollobasRegion_iff]
      by_cases hi0 : i = 0
      · subst hi0
        have hb : DenseGraphLimits.bollobasTriangleBound (5 / 12) = 0 := by
          rw [DenseGraphLimits.bollobasTriangleBound_eq_bollobasLine_of_mem_Ico
            (t := 1) le_rfl (by norm_num), DenseGraphLimits.bollobasLine_one]
        simp only [x, y, Function.update_self, Pi.zero_apply, hb]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩, le_rfl⟩
      · simp only [x, y, Function.update_of_ne hi0, Pi.zero_apply,
          DenseGraphLimits.bollobasTriangleBound_zero]
        exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, le_rfl⟩
    · simp [q, x, y]; norm_num
  · simp only [q, MvPolynomial.eval_map, map_sub, map_add, map_pow, map_mul, map_ofNat, map_one,
      MvPolynomial.eval₂_X, Sum.elim_inl, Sum.elim_inr]
    have hm1 : 1 ≤ n 0 := hn 0
    have hy0 : 0 ≤ 2 * (1 - 1 / (n 0 : ℝ)) ^ 2 - (1 - 1 / (n 0 : ℝ)) :=
      (DenseGraphLimits.mem_bollobasRegion_iff.mp
        (DenseGraphLimits.one_sub_inv_pair_mem_bollobasRegion hm1)).2.1.1
    have hsq : 1 ≤ (12 * (1 - 1 / (n 0 : ℝ)) - 5) ^ 2 := by
      by_cases h1 : n 0 = 1
      · rw [h1]; norm_num
      · by_cases h2 : n 0 = 2
        · rw [h2]; norm_num
        · have hm3_nat : 3 ≤ n 0 := by omega
          have hm3 : (3 : ℝ) ≤ n 0 := by exact_mod_cast hm3_nat
          have hdiv : 12 / (n 0 : ℝ) ≤ 4 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have hge3 : 3 ≤ 12 * (1 - 1 / (n 0 : ℝ)) - 5 := by
            have : 12 * (1 - 1 / (n 0 : ℝ)) - 5 = 7 - 12 / (n 0 : ℝ) := by ring
            linarith
          nlinarith
    linarith

end Papers.arxiv_2505_07378

end
