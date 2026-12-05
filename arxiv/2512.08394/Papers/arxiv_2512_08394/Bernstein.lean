module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Balada Gaggioli, Didier Henrion,
   Milan Korda, "Global optimization of low-rank polynomials", arXiv:2512.08394,
   https://arxiv.org/abs/2512.08394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08394.Defs
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Bernstein Basis Conditioning, Benchmark Global Optimum, and Coefficient Stability

This module formalizes Section 4.2 and Appendix D of *Global optimization of low-rank polynomials*
(`arXiv:2512.08394`):

1. **Affine-rescaled univariate Bernstein basis on `[-1, 1]`**: `bernsteinIntervalPoly d j` via
   `s(x) = (x + 1) / 2 ∈ [0, 1]`, nonnegativity on `[-1, 1]`, partition of unity, endpoint values
   at `x = -1` and `x = 1`, and convex-hull coefficient bounds `le_eval_bernsteinPoly` and
   `eval_bernsteinPoly_le`.
2. **Large-scale Bernstein benchmark family (Section 4.2)**: on the unit box `[-1, 1]^n` cut out
   by `unitBoxConstraints n i = 1 - X i ^ 2`, choosing `b_{l, i, 0} = 1` and
   `b_{l, i, j} ∈ [1 + δ / n, 1 + 2 δ / n]` for `j ≥ 1` guarantees that the exact global minimum
   of `cpPoly r n (fun l i ↦ bernsteinPoly d (b l i))` is `r`, attained at `(-1, …, -1)`
   (`popOptVal_bernsteinBenchmark`).
3. **Univariate and low-rank coefficient stability (Appendix D, Lemmas D.1–D.2)**:
   - `abs_eval_bernsteinPoly_sub_le` (Lemma D.1): Lipschitz constant at most `1` from `ℓ_∞`
     Bernstein coefficients to `L^∞([-1, 1])`.
   - `abs_eval_cpPoly_bernstein_sub_le` (Lemma D.2): Lipschitz bound `r * n * M ^ (n - 1)` when
     all coefficients satisfy `|b_{l, i, j}| ≤ M`.
   - `abs_eval_cpPoly_bernstein_sub_le_exp`: linear dimension scaling `(r * exp (2 * δ)) * n`
     under the `M = 1 + 2 * δ / n` initialization.

## Main declarations

- `Papers.«arxiv-2512.08394».bernsteinIntervalPoly`,
  `Papers.«arxiv-2512.08394».bernsteinIntervalPoly_nonneg`,
  `Papers.«arxiv-2512.08394».sum_bernsteinIntervalPoly`,
  `Papers.«arxiv-2512.08394».bernsteinPoly`,
  `Papers.«arxiv-2512.08394».le_eval_bernsteinPoly`,
  `Papers.«arxiv-2512.08394».eval_bernsteinPoly_le`.
- `Papers.«arxiv-2512.08394».unitBoxConstraints`,
  `Papers.«arxiv-2512.08394».popOptVal_bernsteinBenchmark`.
- `Papers.«arxiv-2512.08394».abs_eval_bernsteinPoly_sub_le`,
  `Papers.«arxiv-2512.08394».abs_eval_cpPoly_bernstein_sub_le`,
  `Papers.«arxiv-2512.08394».abs_eval_cpPoly_bernstein_sub_le_exp`.

## Source correspondence

Corresponds to `Full_draft.tex` (`arXiv:2512.08394`):
- Section 4.2 (`lines 798–813`): `bernsteinIntervalPoly`, `bernsteinIntervalPoly_nonneg`,
  `sum_bernsteinIntervalPoly`, `bernsteinPoly`, `le_eval_bernsteinPoly`, `eval_bernsteinPoly_le`,
  `unitBoxConstraints`, `popOptVal_bernsteinBenchmark`.
- Appendix D (`\label{bases}`, `lines 1178–1232`): `abs_eval_bernsteinPoly_sub_le` and
  `eval_bernsteinPoly_const_one` (Lemma D.1, Univariate Stability),
  `abs_eval_cpPoly_bernstein_sub_le` (Lemma D.2, LR Coefficient Stability),
  `abs_eval_cpPoly_bernstein_sub_le_exp`.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares

namespace Papers.arxiv_2512_08394

/-! ### Affine-Rescaled Univariate Bernstein Basis on `[-1, 1]` -/

section UnivariateBernstein

/-- The `j`-th degree-`d` Bernstein basis polynomial composed with `s(x) = (x + 1) / 2`. -/
noncomputable def bernsteinIntervalPoly (d j : ℕ) : Polynomial ℝ :=
  (bernsteinPolynomial ℝ d j).comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1))

/-- Evaluation formula for `bernsteinIntervalPoly d j` at `x : ℝ`. -/
@[simp, grind =] theorem eval_bernsteinIntervalPoly (d j : ℕ) (x : ℝ) :
    (bernsteinIntervalPoly d j).eval x =
      (d.choose j : ℝ) * ((x + 1) / 2) ^ j * (1 - (x + 1) / 2) ^ (d - j) := by
  dsimp only [bernsteinIntervalPoly, bernsteinPolynomial]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_natCast]
  ring

/-- Every `bernsteinIntervalPoly d j` is nonnegative on `[-1, 1]`. -/
theorem bernsteinIntervalPoly_nonneg {d j : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (bernsteinIntervalPoly d j).eval x := by
  rw [eval_bernsteinIntervalPoly]
  have hs0 : 0 ≤ (x + 1) / 2 := by linarith [hx.1]
  have hs1 : 0 ≤ 1 - (x + 1) / 2 := by linarith [hx.2]
  positivity

/-- Partition of unity for `bernsteinIntervalPoly d j` over `j ∈ Finset.range (d + 1)`. -/
theorem sum_bernsteinIntervalPoly (d : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range (d + 1), (bernsteinIntervalPoly d j).eval x = 1 := by
  have hsum := congrArg (Polynomial.eval ((x + 1) / 2)) (bernsteinPolynomial.sum ℝ d)
  rw [← Polynomial.coe_evalRingHom, map_sum, map_one] at hsum
  simp only [Polynomial.coe_evalRingHom] at hsum
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [bernsteinIntervalPoly]
  rw [Polynomial.eval_comp]
  congr 1
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C]
  ring

/-- Partition of unity indexed by `Fin (d + 1)`. -/
theorem sum_fin_bernsteinIntervalPoly (d : ℕ) (x : ℝ) :
    ∑ j : Fin (d + 1), (bernsteinIntervalPoly d j).eval x = 1 := by
  rw [Fin.sum_univ_eq_sum_range fun j ↦ (bernsteinIntervalPoly d j).eval x]
  exact sum_bernsteinIntervalPoly d x

/-- Univariate polynomial represented in the degree-`d` Bernstein basis on `[-1, 1]` with
coefficients `b : Fin (d + 1) → ℝ`. -/
noncomputable def bernsteinPoly (d : ℕ) (b : Fin (d + 1) → ℝ) : Polynomial ℝ :=
  ∑ j : Fin (d + 1), Polynomial.C (b j) * bernsteinIntervalPoly d j

/-- Definitional formula for `bernsteinPoly`. -/
theorem bernsteinPoly_def (d : ℕ) (b : Fin (d + 1) → ℝ) :
    bernsteinPoly d b = ∑ j : Fin (d + 1), Polynomial.C (b j) * bernsteinIntervalPoly d j := rfl

/-- Evaluation formula for `bernsteinPoly d b`. -/
@[simp, grind =] theorem eval_bernsteinPoly (d : ℕ) (b : Fin (d + 1) → ℝ) (x : ℝ) :
    (bernsteinPoly d b).eval x = ∑ j : Fin (d + 1), b j * (bernsteinIntervalPoly d j).eval x := by
  rw [bernsteinPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

/-- At the left endpoint `x = -1` (`s = 0`), `bernsteinPoly d b` evaluates to `b 0`. -/
theorem bernsteinPoly_eval_neg_one (d : ℕ) (b : Fin (d + 1) → ℝ) :
    (bernsteinPoly d b).eval (-1) = b 0 := by
  rw [eval_bernsteinPoly, Finset.sum_eq_single 0]
  · simp [eval_bernsteinIntervalPoly]
  · intro j _ hj0
    have hval : j.val ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
    simp [eval_bernsteinIntervalPoly, zero_pow hval]
  · intro h
    exact (h (Finset.mem_univ 0)).elim

/-- Lower convex-hull bound on `[-1, 1]`: if `c ≤ b j` for all `j`, then `c ≤ q(x)`. -/
theorem le_eval_bernsteinPoly {d : ℕ} {b : Fin (d + 1) → ℝ} {c : ℝ}
    (hc : ∀ j : Fin (d + 1), c ≤ b j) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    c ≤ (bernsteinPoly d b).eval x := by
  rw [eval_bernsteinPoly]
  calc c = c * ∑ j : Fin (d + 1), (bernsteinIntervalPoly d j).eval x := by
          rw [sum_fin_bernsteinIntervalPoly, mul_one]
    _ = ∑ j : Fin (d + 1), c * (bernsteinIntervalPoly d j).eval x := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin (d + 1), b j * (bernsteinIntervalPoly d j).eval x :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hc j) (bernsteinIntervalPoly_nonneg hx)

/-- Upper convex-hull bound on `[-1, 1]`: if `b j ≤ c` for all `j`, then `q(x) ≤ c`. -/
theorem eval_bernsteinPoly_le {d : ℕ} {b : Fin (d + 1) → ℝ} {c : ℝ}
    (hc : ∀ j : Fin (d + 1), b j ≤ c) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (bernsteinPoly d b).eval x ≤ c := by
  rw [eval_bernsteinPoly]
  calc ∑ j : Fin (d + 1), b j * (bernsteinIntervalPoly d j).eval x
      ≤ ∑ j : Fin (d + 1), c * (bernsteinIntervalPoly d j).eval x :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (hc j) (bernsteinIntervalPoly_nonneg hx)
    _ = c * ∑ j : Fin (d + 1), (bernsteinIntervalPoly d j).eval x := (Finset.mul_sum _ _ _).symm
    _ = c := by rw [sum_fin_bernsteinIntervalPoly, mul_one]

/-- Uniform `L^∞([-1, 1])` bound `|q(x)| ≤ M` when `|b j| ≤ M` for all `j`. -/
theorem abs_eval_bernsteinPoly_le {d : ℕ} {b : Fin (d + 1) → ℝ} {M : ℝ}
    (hM : ∀ j : Fin (d + 1), |b j| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(bernsteinPoly d b).eval x| ≤ M := by
  rw [abs_le]
  exact ⟨le_eval_bernsteinPoly (fun j ↦ (abs_le.mp (hM j)).1) hx,
    eval_bernsteinPoly_le (fun j ↦ (abs_le.mp (hM j)).2) hx⟩

/-- **Lemma D.1 (Univariate Stability, `Full_draft.tex:1180`)**: the coefficient-to-function map
`b ↦ q_b` has Lipschitz constant at most `1` with respect to `ℓ_∞` on coefficients and
`L^∞([-1, 1])` on values. -/
theorem abs_eval_bernsteinPoly_sub_le {d : ℕ} {b b' : Fin (d + 1) → ℝ} {ε : ℝ}
    (hε : ∀ j : Fin (d + 1), |b j - b' j| ≤ ε) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(bernsteinPoly d b).eval x - (bernsteinPoly d b').eval x| ≤ ε := by
  have hsub : (bernsteinPoly d b).eval x - (bernsteinPoly d b').eval x =
      (bernsteinPoly d (fun j ↦ b j - b' j)).eval x := by
    simp [eval_bernsteinPoly, sub_mul, Finset.sum_sub_distrib]
  rw [hsub]
  exact abs_eval_bernsteinPoly_le hε hx

/-- **Sharpness of Lemma D.1 (`Full_draft.tex:1180`)**: for `b = 1` and `b' = 0`, every
coefficient difference has magnitude `1` and `(bernsteinPoly d 1).eval x = 1`, showing the
Lipschitz constant of `b ↦ q_b` is equal to `1`. -/
theorem eval_bernsteinPoly_const_one (d : ℕ) (x : ℝ) :
    (bernsteinPoly d (fun _ ↦ (1 : ℝ))).eval x = 1 := by
  rw [eval_bernsteinPoly]
  simpa only [one_mul] using sum_fin_bernsteinIntervalPoly d x

end UnivariateBernstein

/-! ### Large-Scale Bernstein Benchmark Family (Section 4.2) -/

section BenchmarkFamily

private lemma one_le_fin_prod {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i : Fin m, 1 ≤ w i) :
    1 ≤ ∏ i : Fin m, w i := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    exact one_le_mul_of_one_le_of_one_le (hw 0) (ih fun i ↦ hw i.succ)

/-- Unit hypercube constraints `g_i(x) = 1 - x_i^2` cutting out `[-1, 1]^n`. -/
noncomputable def unitBoxConstraints (n : ℕ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun i ↦ 1 - X i ^ 2

/-- Membership in `popFeasible (unitBoxConstraints n)` is equivalent to `x i ∈ [-1, 1]` for all
`i : Fin n`. -/
@[grind =] theorem mem_popFeasible_unitBoxConstraints_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ popFeasible (unitBoxConstraints n) ↔ ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [mem_popFeasible_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [unitBoxConstraints, map_sub, map_one, map_pow, eval_X, sub_nonneg, Set.mem_Icc]
  constructor
  · intro h
    have habs : |x i| ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
    exact abs_le.mp habs
  · rintro ⟨h1, h2⟩
    nlinarith

/-- The all-`(-1)` point `fun _ ↦ (-1 : ℝ)` belongs to `popFeasible (unitBoxConstraints n)`. -/
theorem negOne_mem_popFeasible_unitBoxConstraints (n : ℕ) :
    (fun _ : Fin n ↦ (-1 : ℝ)) ∈ popFeasible (unitBoxConstraints n) := by
  rw [mem_popFeasible_unitBoxConstraints_iff]
  intro _
  norm_num

/-- **Section 4.2 Benchmark Global Minimum**: for any `r, n, d : ℕ` and `δ > 0`, if the Bernstein
coefficients `b l i` satisfy `b l i 0 = 1` and `b l i j.succ ∈ [1 + δ / n, 1 + 2 * δ / n]`, then
every univariate factor satisfies `1 ≤ (bernsteinPoly d (b l i)).eval (x i)` on `[-1, 1]` with
equality at `x i = -1`, so the global minimum of `cpPoly r n (fun l i ↦ bernsteinPoly d (b l i))`
over `[-1, 1]^n` equals `r`. -/
theorem popOptVal_bernsteinBenchmark {r n d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (b : Fin r → Fin n → Fin (d + 1) → ℝ)
    (hb0 : ∀ l i, b l i 0 = 1)
    (hbpos : ∀ (l : Fin r) (i : Fin n) (j : Fin d),
      b l i j.succ ∈ Set.Icc (1 + δ / (n : ℝ)) (1 + 2 * δ / (n : ℝ))) :
    popOptVal (cpPoly r n fun l i ↦ bernsteinPoly d (b l i)) (unitBoxConstraints n) = (r : ℝ) := by
  let f := cpPoly r n fun l i ↦ bernsteinPoly d (b l i)
  have hge_one : ∀ (l : Fin r) (i : Fin n) {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 →
      1 ≤ (bernsteinPoly d (b l i)).eval t := fun l i t ht ↦ by
    refine le_eval_bernsteinPoly (fun j ↦ ?_) ht
    rcases j with ⟨_ | j, hj⟩
    · have h0 : (⟨0, hj⟩ : Fin (d + 1)) = 0 := rfl
      rw [h0, hb0 l i]
    · have hsucc : (⟨j + 1, hj⟩ : Fin (d + 1)) =
          Fin.succ ⟨j, Nat.succ_lt_succ_iff.mp hj⟩ := rfl
      have hnonneg : 0 ≤ δ / (n : ℝ) := div_nonneg hδ.le (Nat.cast_nonneg n)
      rw [hsucc]
      linarith [(hbpos l i ⟨j, Nat.succ_lt_succ_iff.mp hj⟩).1]
  have hge_r : ∀ x ∈ popFeasible (unitBoxConstraints n), (r : ℝ) ≤ eval x f := fun x hx ↦ by
    rw [mem_popFeasible_unitBoxConstraints_iff] at hx
    dsimp only [f]
    rw [eval_cpPoly]
    calc (r : ℝ) = ∑ _ : Fin r, (1 : ℝ) := by simp
      _ ≤ ∑ l : Fin r, ∏ i : Fin n, (bernsteinPoly d (b l i)).eval (x i) :=
        Finset.sum_le_sum fun l _ ↦
          one_le_fin_prod fun i ↦ hge_one l i (hx i)
  have hat_negOne : eval (fun _ : Fin n ↦ (-1 : ℝ)) f = (r : ℝ) := by
    dsimp only [f]
    rw [eval_cpPoly]
    simp only [bernsteinPoly_eval_neg_one, hb0, Finset.prod_const_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine le_antisymm ?_ (le_popOptVal ⟨_, negOne_mem_popFeasible_unitBoxConstraints n⟩ hge_r)
  have hbdd : BddBelow ((fun x ↦ eval x f) '' popFeasible (unitBoxConstraints n)) :=
    ⟨(r : ℝ), fun _ ⟨x, hx, hr⟩ ↦ hr ▸ hge_r x hx⟩
  exact hat_negOne ▸ popOptVal_le_eval hbdd (negOne_mem_popFeasible_unitBoxConstraints n)

end BenchmarkFamily

/-! ### Low-Rank Bernstein Coefficient Stability (Appendix D, Lemma D.2) -/

section LowRankStability

private lemma abs_fin_prod_le {m : ℕ} {w : Fin m → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i : Fin m, |w i| ≤ M) : |∏ i : Fin m, w i| ≤ M ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, abs_mul, pow_succ']
    exact mul_le_mul (hw 0) (ih (fun i ↦ hw i.succ)) (abs_nonneg _) hM

/-- Telescoping bound on the difference of two `n`-fold real products: if `|u i| ≤ M` and
`|v i| ≤ M` (`0 ≤ M`) and `|u i - v i| ≤ ε` (`0 ≤ ε`) for all `i : Fin n`, then
`|∏ i, u i - ∏ i, v i| ≤ n * M ^ (n - 1) * ε`. -/
theorem abs_prod_sub_prod_le {n : ℕ} {u v : Fin n → ℝ} {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hu : ∀ i : Fin n, |u i| ≤ M) (hv : ∀ i : Fin n, |v i| ≤ M)
    (hdiff : ∀ i : Fin n, |u i - v i| ≤ ε) :
    |∏ i : Fin n, u i - ∏ i : Fin n, v i| ≤ (n : ℝ) * M ^ (n - 1) * ε := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : u 0 * (∏ i : Fin m, u i.succ) - v 0 * (∏ i : Fin m, v i.succ) =
        (u 0 - v 0) * (∏ i : Fin m, u i.succ) +
          v 0 * ((∏ i : Fin m, u i.succ) - (∏ i : Fin m, v i.succ)) := by ring
    rw [hsplit]
    have hprod_u : |∏ i : Fin m, u i.succ| ≤ M ^ m := abs_fin_prod_le hM (fun i ↦ hu i.succ)
    have h1 : |(u 0 - v 0) * ∏ i : Fin m, u i.succ| ≤ ε * M ^ m := by
      rw [abs_mul]
      exact mul_le_mul (hdiff 0) hprod_u (abs_nonneg _) hε
    have hih := ih (fun i ↦ hu i.succ) (fun i ↦ hv i.succ) (fun i ↦ hdiff i.succ)
    have h2 : |v 0 * (∏ i : Fin m, u i.succ - ∏ i : Fin m, v i.succ)| ≤
        M * ((m : ℝ) * M ^ (m - 1) * ε) := by
      rw [abs_mul]
      exact mul_le_mul (hv 0) hih (abs_nonneg _) hM
    refine (abs_add_le _ _).trans ?_
    rcases m with _ | k
    · simp only [Nat.cast_zero, zero_mul, mul_zero] at h2
      simp only [pow_zero, mul_one, Finset.univ_eq_empty, Finset.prod_empty] at h1
      norm_num
      linarith
    · have hpow : M * M ^ k = M ^ (k + 1) := by rw [pow_succ']
      calc |((u 0 - v 0) * ∏ i : Fin (k + 1), u i.succ)| +
              |v 0 * (∏ i : Fin (k + 1), u i.succ - ∏ i : Fin (k + 1), v i.succ)|
          ≤ ε * M ^ (k + 1) + M * (((k + 1 : ℕ) : ℝ) * M ^ k * ε) := by
            simpa using add_le_add h1 h2
        _ = (((k + 1 : ℕ) : ℝ) + 1) * (M * M ^ k) * ε := by ring
        _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ε := by
            rw [hpow]
            push_cast
            ring

/-- **Lemma D.2 (LR Coefficient Stability, `Full_draft.tex:1202`)**: if every Bernstein coefficient
of `f_b` and `f_{b'}` is bounded in absolute value by `M ≥ 0` and satisfies
`|b l i j - b' l i j| ≤ ε` (`ε ≥ 0`), then for every `x ∈ [-1, 1]^n`,
`|f_b(x) - f_{b'}(x)| ≤ r * n * M ^ (n - 1) * ε`. -/
theorem abs_eval_cpPoly_bernstein_sub_le {r n d : ℕ}
    {b b' : Fin r → Fin n → Fin (d + 1) → ℝ} {M ε : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hb : ∀ l i j, |b l i j| ≤ M) (hb' : ∀ l i j, |b' l i j| ≤ M)
    (hdiff : ∀ l i j, |b l i j - b' l i j| ≤ ε)
    {x : Fin n → ℝ} (hx : x ∈ popFeasible (unitBoxConstraints n)) :
    |eval x (cpPoly r n fun l i ↦ bernsteinPoly d (b l i)) -
        eval x (cpPoly r n fun l i ↦ bernsteinPoly d (b' l i))| ≤
      (r : ℝ) * (n : ℝ) * M ^ (n - 1) * ε := by
  rw [mem_popFeasible_unitBoxConstraints_iff] at hx
  simp only [eval_cpPoly, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ l : Fin r,
        |∏ i : Fin n, (bernsteinPoly d (b l i)).eval (x i) -
          ∏ i : Fin n, (bernsteinPoly d (b' l i)).eval (x i)|
      ≤ ∑ _ : Fin r, (n : ℝ) * M ^ (n - 1) * ε :=
        Finset.sum_le_sum fun l _ ↦
          abs_prod_sub_prod_le hM hε
            (fun i ↦ abs_eval_bernsteinPoly_le (hb l i) (hx i))
            (fun i ↦ abs_eval_bernsteinPoly_le (hb' l i) (hx i))
            (fun i ↦ abs_eval_bernsteinPoly_sub_le (hdiff l i) (hx i))
    _ = (r : ℝ) * (n : ℝ) * M ^ (n - 1) * ε := by simp [mul_assoc]

/-- **Linear Dimension Scaling under `O(1 / n)` Bernstein Initialization**: when `1 ≤ n`, `0 ≤ δ`,
and `|b l i j|, |b' l i j| ≤ 1 + 2 * δ / n`, the Lipschitz bound simplifies via
`(1 + 2 * δ / n) ^ (n - 1) ≤ exp (2 * δ)` to `(r * Real.exp (2 * δ)) * n * ε`. -/
theorem abs_eval_cpPoly_bernstein_sub_le_exp {r n d : ℕ} (hn : 1 ≤ n) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {b b' : Fin r → Fin n → Fin (d + 1) → ℝ}
    (hb : ∀ l i j, |b l i j| ≤ 1 + 2 * δ / (n : ℝ))
    (hb' : ∀ l i j, |b' l i j| ≤ 1 + 2 * δ / (n : ℝ))
    (hdiff : ∀ l i j, |b l i j - b' l i j| ≤ ε)
    {x : Fin n → ℝ} (hx : x ∈ popFeasible (unitBoxConstraints n)) :
    |eval x (cpPoly r n fun l i ↦ bernsteinPoly d (b l i)) -
        eval x (cpPoly r n fun l i ↦ bernsteinPoly d (b' l i))| ≤
      (r : ℝ) * Real.exp (2 * δ) * (n : ℝ) * ε := by
  have hnonneg : 0 ≤ 2 * δ / (n : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg n)
  have hM : 0 ≤ 1 + 2 * δ / (n : ℝ) := by linarith
  have h1 : 1 ≤ 1 + 2 * δ / (n : ℝ) := by linarith
  have hpow_le : (1 + 2 * δ / (n : ℝ)) ^ (n - 1) ≤ Real.exp (2 * δ) := by
    calc (1 + 2 * δ / (n : ℝ)) ^ (n - 1)
        ≤ (1 + 2 * δ / (n : ℝ)) ^ n := pow_le_pow_right₀ h1 (Nat.sub_le n 1)
      _ ≤ (Real.exp (2 * δ / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ hM (by linarith [Real.add_one_le_exp (2 * δ / (n : ℝ))]) n
      _ = Real.exp ((n : ℝ) * (2 * δ / (n : ℝ))) := by
        rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * δ) := by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn_ne]
  have hbase := abs_eval_cpPoly_bernstein_sub_le hM hε hb hb' hdiff hx
  have hrnε : 0 ≤ (r : ℝ) * (n : ℝ) * ε := by positivity
  calc |eval x (cpPoly r n fun l i ↦ bernsteinPoly d (b l i)) -
          eval x (cpPoly r n fun l i ↦ bernsteinPoly d (b' l i))|
      ≤ (r : ℝ) * (n : ℝ) * (1 + 2 * δ / (n : ℝ)) ^ (n - 1) * ε := hbase
    _ = ((r : ℝ) * (n : ℝ) * ε) * (1 + 2 * δ / (n : ℝ)) ^ (n - 1) := by ring
    _ ≤ ((r : ℝ) * (n : ℝ) * ε) * Real.exp (2 * δ) :=
      mul_le_mul_of_nonneg_left hpow_le hrnε
    _ = (r : ℝ) * Real.exp (2 * δ) * (n : ℝ) * ε := by ring

end LowRankStability

end Papers.arxiv_2512_08394
