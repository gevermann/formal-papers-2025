module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjian Yuan, "On Gegenbauer polynomials and
   Wronskian determinants of trigonometric functions", arXiv:2501.11092,
   https://arxiv.org/abs/2501.11092 (DOI: 10.1080/10652469.2026.2620429). Original paper
   copyright (c) 2025 Minjian Yuan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.SpecialFunctions.BarnesG

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Trigonometric Wronskians, Jet Columns, and Larsen's Identity

Jet column vectors $\mathbf{V}_n(f)$, the parameterized trigonometric Wronskian family and
determinant $W_n^{(k)}(x)$, the target Gegenbauer closed-form expression $\widetilde{W}_n^{(k)}(x)$,
the common-factor Wronskian reduction identity (together with a smooth counterexample to the
unprimed display), reusable Wronskian column-operation and triangular polynomial-basis reduction
lemmas, Chebyshev $U_m$ degree and coefficient properties, and Larsen's formula for $W_n^{(0)}(x)$.

## Main declarations

* `Papers.arxiv_2501_11092.jetCol`,
  `Papers.arxiv_2501_11092.analyticWronskianMatrix_eq_of_jetCol`,
  `Papers.arxiv_2501_11092.det_jetCol_eq_analyticWronskian`: jet column vectors
  $\mathbf{V}_n(f)(x)$ and their bridge to `ODE.analyticWronskianMatrix` and
  `ODE.analyticWronskian`.
* `Papers.arxiv_2501_11092.trigWronskianFamily`, `Papers.arxiv_2501_11092.trigWronskian`,
  `Papers.arxiv_2501_11092.trigWronskian_one_left`,
  `Papers.arxiv_2501_11092.trigWronskian_at_zero`,
  `Papers.arxiv_2501_11092.trigWronskian_add_pi`: the trigonometric function tuple
  $(\sin x, \sin 2x, \dots, \sin((n - 1)x), \sin((n + k)x))$ and its Wronskian $W_n^{(k)}(x)$.
* `Papers.arxiv_2501_11092.trigWronskianTilde`,
  `Papers.arxiv_2501_11092.trigWronskianTilde_one_left`,
  `Papers.arxiv_2501_11092.trigWronskianTilde_zero_right`,
  `Papers.arxiv_2501_11092.trigWronskianTilde_one_right`,
  `Papers.arxiv_2501_11092.trigWronskianTilde_at_zero`,
  `Papers.arxiv_2501_11092.trigWronskianTilde_add_pi`: the Gegenbauer expression
  $\widetilde{W}_n^{(k)}(x)$ and its boundary and $\pi$-shift symmetries.
* `Papers.arxiv_2501_11092.analyticWronskian_cons_mul`,
  `Papers.arxiv_2501_11092.analyticWronskian_cons_mul_of_contDiff`,
  `Papers.arxiv_2501_11092.det_jetCol_cons_mul`,
  `Papers.arxiv_2501_11092.prop1_unprimed_counterexample`: common-factor Wronskian reduction
  $\mathrm{Wr}\{f, f g_1, \dots, f g_m\} = f^{m+1} \mathrm{Wr}\{g_1', \dots, g_m'\}$ and smooth
  counterexample to the unprimed display.
* `Papers.arxiv_2501_11092.analyticWronskian_mul_const_col`,
  `Papers.arxiv_2501_11092.analyticWronskian_linearCombination`,
  `Papers.arxiv_2501_11092.analyticWronskian_mul_eval_poly_eq_pow`,
  `Papers.arxiv_2501_11092.analyticWronskian_snoc_mul_eval_poly_eq`,
  `Papers.arxiv_2501_11092.sin_succ_mul_eq_sin_mul_eval_chebyshevU`,
  `Papers.arxiv_2501_11092.natDegree_chebyshevU_nat`,
  `Papers.arxiv_2501_11092.coeff_chebyshevU_nat_self`,
  `Papers.arxiv_2501_11092.coeff_chebyshevU_nat_succ_self`: column operations, triangular
  polynomial-basis reduction, last-column lower-degree replacement, and Chebyshev $U_m$ degree
  and leading-coefficient identities.
* `Papers.arxiv_2501_11092.barnesG_add_one_eq_prod_factorial`,
  `Papers.arxiv_2501_11092.trigWronskian_zero_k`,
  `Papers.arxiv_2501_11092.trigWronskian_zero_k_eq_tilde`: Barnes $G$ superfactorial product and
  Larsen's closed-form evaluation of $W_n^{(0)}(x)$.

## Source correspondence

- `Wronskian_Determinant.tex` (`arXiv:2501.11092`):
  - `\eqref{W_n^0}` and superfactorial formula: `barnesG_add_one_eq_prod_factorial`,
    `trigWronskian_zero_k`, `trigWronskian_zero_k_eq_tilde`.
  - Definitions of $W_1^{(k)}$ and $W_n^{(k)}$: `trigWronskianFamily`, `trigWronskian`,
    `trigWronskian_one_left`, `trigWronskianFamily_succ_eq_snoc`.
  - Jet column vector $\mathbf{V}_n$: `jetCol`, `analyticWronskianMatrix_eq_of_jetCol`,
    `det_jetCol_eq_analyticWronskian`.
  - `\label{Prop1}` and `\eqref{Prop1:eqn1}`: `analyticWronskian_cons_mul`,
    `analyticWronskian_cons_mul_of_contDiff`, `det_jetCol_cons_mul`,
    `prop1_unprimed_counterexample`.
  - `\eqref{eq_Un}` and `\eqref{omit}` polynomial column reductions:
    `sin_succ_mul_eq_sin_mul_eval_chebyshevU`, `natDegree_chebyshevU_nat`,
    `coeff_chebyshevU_nat_self`, `coeff_chebyshevU_nat_succ_self`,
    `analyticWronskian_mul_eval_poly_eq_pow`, `analyticWronskian_snoc_mul_eval_poly_eq`.
  - `\eqref{def:tildeWnk}`: `trigWronskianTilde`, `trigWronskianTilde_one_left`,
    `trigWronskianTilde_zero_right`, `trigWronskianTilde_one_right`.

## Formalization Notes

In `\label{Prop1}`, the unnumbered display
`\mathrm{Wr}\{f, f g_1, \dots, f g_{n-1}\} = f^n \mathrm{Wr}\{g_1, \dots, g_{n-1}\}` omits the
first-derivative primes on `g_1, \dots, g_{n-1}` that appear in `\eqref{Prop1:eqn1}` immediately
below; this statement discrepancy is witnessed on smooth functions by
`Papers.arxiv_2501_11092.prop1_unprimed_counterexample` and proved in repaired form as
`Papers.arxiv_2501_11092.analyticWronskian_cons_mul` and
`Papers.arxiv_2501_11092.det_jetCol_cons_mul`.
-/

@[expose] public section

open scoped ContDiff Matrix Polynomial

namespace Papers.arxiv_2501_11092

/-! ### 1. Jet Column Vectors -/

/-- The jet column vector `\mathbf{V}_n(f)(x) = (f(x), f'(x), \dots, f^{(n)}(x))` in
`Fin (n + 1) → ℝ`. -/
noncomputable def jetCol (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ deriv^[i.val] f x

/-- Definitional formula for `Papers.arxiv_2501_11092.jetCol`. -/
theorem jetCol_def (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    jetCol n f x = fun i ↦ deriv^[i.val] f x := rfl

@[simp, grind =]
theorem jetCol_apply (n : ℕ) (f : ℝ → ℝ) (x : ℝ) (i : Fin (n + 1)) :
    jetCol n f x i = deriv^[i.val] f x := rfl

/-- The `(n + 1) × (n + 1)` analytic Wronskian matrix of `h` at `x` has columns `jetCol n (h j) x`.
-/
theorem analyticWronskianMatrix_eq_of_jetCol {n : ℕ} (h : Fin (n + 1) → ℝ → ℝ) (x : ℝ) :
    ODE.analyticWronskianMatrix h x = Matrix.of fun i j ↦ jetCol n (h j) x i := by
  ext i j
  rw [ODE.analyticWronskianMatrix_apply, Matrix.of_apply, jetCol_apply]

/-- The determinant of the matrix with jet columns `jetCol n (h j) x` equals
`ODE.analyticWronskian h x`. -/
theorem det_jetCol_eq_analyticWronskian {n : ℕ} (h : Fin (n + 1) → ℝ → ℝ) (x : ℝ) :
    (Matrix.of fun i j ↦ jetCol n (h j) x i).det = ODE.analyticWronskian h x := by
  rw [ODE.analyticWronskian_def, analyticWronskianMatrix_eq_of_jetCol]

/-! ### 2. Column Scaling and Trigonometric Wronskian Family $W_n^{(k)}(x)$ -/

/-- Scaling each column `j` of an analytic Wronskian by a constant `c j` multiplies the determinant
by `∏ j, c j`, without smoothness hypotheses. -/
theorem analyticWronskian_mul_const_col {m : ℕ} (c : Fin m → ℝ) (h : Fin m → ℝ → ℝ) (x : ℝ) :
    ODE.analyticWronskian (fun j t ↦ c j * h j t) x =
      (∏ j, c j) * ODE.analyticWronskian h x := by
  have hmat : ODE.analyticWronskianMatrix (fun j t ↦ c j * h j t) x =
      ODE.analyticWronskianMatrix h x * Matrix.diagonal c := by
    ext i j
    simp only [ODE.analyticWronskianMatrix_apply, Matrix.mul_diagonal, ← iteratedDeriv_eq_iterate,
      iteratedDeriv_const_mul_field, mul_comm]
  rw [ODE.analyticWronskian_def, hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm,
    ODE.analyticWronskian_def]

/-- The `n`-tuple of trigonometric functions
`(sin x, sin (2x), ..., sin ((n - 1)x), sin ((n + k)x))` indexed by `Fin n`. -/
noncomputable def trigWronskianFamily (n k : ℕ) : Fin n → ℝ → ℝ :=
  fun i x ↦ Real.sin ((if i.val + 1 = n then ((n + k : ℕ) : ℝ) else ((i.val + 1 : ℕ) : ℝ)) * x)

/-- Definitional formula for `Papers.arxiv_2501_11092.trigWronskianFamily`. -/
theorem trigWronskianFamily_def (n k : ℕ) :
    trigWronskianFamily n k =
      fun i x ↦ Real.sin ((if i.val + 1 = n then ((n + k : ℕ) : ℝ)
        else ((i.val + 1 : ℕ) : ℝ)) * x) := rfl

@[simp, grind =]
theorem trigWronskianFamily_apply (n k : ℕ) (i : Fin n) (x : ℝ) :
    trigWronskianFamily n k i x =
      Real.sin ((if i.val + 1 = n then ((n + k : ℕ) : ℝ) else ((i.val + 1 : ℕ) : ℝ)) * x) := rfl

/-- On any non-terminal index `i.val + 1 < n`, `trigWronskianFamily n k i x = sin ((i + 1) x)`. -/
theorem trigWronskianFamily_of_lt {n k : ℕ} {i : Fin n} (hi : i.val + 1 < n) (x : ℝ) :
    trigWronskianFamily n k i x = Real.sin (((i.val + 1 : ℕ) : ℝ) * x) := by
  simp [hi.ne]

/-- Prefix entries of `trigWronskianFamily (m + 1) k` are `sin ((i + 1) x)`. -/
theorem trigWronskianFamily_castSucc (m k : ℕ) (i : Fin m) (x : ℝ) :
    trigWronskianFamily (m + 1) k i.castSucc x = Real.sin (((i.val + 1 : ℕ) : ℝ) * x) :=
  trigWronskianFamily_of_lt (by simp [Nat.add_lt_add_right i.isLt 1]) x

/-- Terminal entry of `trigWronskianFamily (m + 1) k` is `sin ((m + 1 + k) x)`. -/
theorem trigWronskianFamily_last (m k : ℕ) (x : ℝ) :
    trigWronskianFamily (m + 1) k (Fin.last m) x = Real.sin (((m + 1 + k : ℕ) : ℝ) * x) := by
  simp

/-- Decomposition of `trigWronskianFamily (m + 1) k` via `Fin.snoc` into its `m` harmonic prefix
modes and terminal mode `sin ((m + 1 + k) x)`. -/
theorem trigWronskianFamily_succ_eq_snoc (m k : ℕ) :
    trigWronskianFamily (m + 1) k =
      Fin.snoc (fun i : Fin m ↦ fun x ↦ Real.sin (((i.val + 1 : ℕ) : ℝ) * x))
        (fun x ↦ Real.sin (((m + 1 + k : ℕ) : ℝ) * x)) := by
  ext j x
  refine Fin.lastCases ?_ ?_ j
  · rw [trigWronskianFamily_last, Fin.snoc_last]
  · intro i
    rw [trigWronskianFamily_castSucc, Fin.snoc_castSucc]

/-- At shift `k = 0`, `trigWronskianFamily n 0` is the consecutive harmonic family
`i ↦ (x ↦ sin ((i + 1) x))`. -/
theorem trigWronskianFamily_zero_k (n : ℕ) :
    trigWronskianFamily n 0 = fun i x ↦ Real.sin (((i.val + 1 : ℕ) : ℝ) * x) := by
  ext i x
  simp only [trigWronskianFamily_apply, add_zero]
  split_ifs with h
  · rw [h]
  · rfl

/-- Every entry of `trigWronskianFamily n k` is `C^∞` on `ℝ`. -/
theorem contDiff_trigWronskianFamily (n k : ℕ) :
    ∀ i, ContDiff ℝ ∞ (trigWronskianFamily n k i) := by
  intro i
  rw [trigWronskianFamily_def]
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- The parameterized trigonometric Wronskian determinant
`W_n^{(k)}(x) = Wr{sin x, sin (2x), ..., sin ((n - 1)x), sin ((n + k)x)}`. -/
noncomputable def trigWronskian (n k : ℕ) (x : ℝ) : ℝ :=
  ODE.analyticWronskian (trigWronskianFamily n k) x

/-- Definitional formula for `Papers.arxiv_2501_11092.trigWronskian`. -/
theorem trigWronskian_def (n k : ℕ) (x : ℝ) :
    trigWronskian n k x = ODE.analyticWronskian (trigWronskianFamily n k) x := rfl

@[simp]
theorem trigWronskian_zero_left (k : ℕ) (x : ℝ) : trigWronskian 0 k x = 1 := by
  simp [trigWronskian_def]

@[simp]
theorem trigWronskian_one_left (k : ℕ) (x : ℝ) :
    trigWronskian 1 k x = Real.sin (((k + 1 : ℕ) : ℝ) * x) := by
  rw [trigWronskian_def, ODE.analyticWronskian_one, trigWronskianFamily_apply]
  simp [add_comm 1 k]

/-- Vanishing of `W_n^{(k)}(0)` for every `n ≥ 1`. -/
theorem trigWronskian_at_zero {n k : ℕ} (hn : 1 ≤ n) : trigWronskian n k 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [trigWronskian_def, ODE.analyticWronskian_def]
  refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (m + 1)) fun j ↦ ?_
  simp

private lemma sin_add_nat_mul_pi (y : ℝ) :
    ∀ r : ℕ, Real.sin (y + (r : ℝ) * Real.pi) = (-1 : ℝ) ^ r * Real.sin y
  | 0 => by simp
  | r + 1 => by
    rw [show y + ((r + 1 : ℕ) : ℝ) * Real.pi = (y + (r : ℝ) * Real.pi) + Real.pi by
      push_cast; ring, Real.sin_add_pi, sin_add_nat_mul_pi y r, pow_succ]
    ring

private lemma sum_range_succ_id :
    ∀ m : ℕ, (∑ i ∈ Finset.range m, (i + 1)) + (m + 1) = (m + 1) * (m + 2) / 2
  | 0 => rfl
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_succ_id m]
    have h : (m + 2) * (m + 3) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
    rw [h, Nat.add_mul_div_left _ _ two_pos]

/-- Translation symmetry of `W_n^{(k)}` by `π` for `n ≥ 1`:
`W_n^{(k)}(x + π) = (-1)^{n(n + 1)/2 + k} W_n^{(k)}(x)`. -/
theorem trigWronskian_add_pi {n k : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    trigWronskian n k (x + Real.pi) =
      (-1 : ℝ) ^ (n * (n + 1) / 2 + k) * trigWronskian n k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcomp := ODE.analyticWronskian_comp (m := m + 1) (η := fun t ↦ t + Real.pi)
    (f := trigWronskianFamily (m + 1) k) (x := x)
    (contDiffAt_id.add contDiffAt_const)
    (fun j ↦ ((contDiff_trigWronskianFamily (m + 1) k j).contDiffAt).of_le (by simp))
  have hderiv : deriv (fun t : ℝ ↦ t + Real.pi) x = 1 := by simp
  rw [hderiv, one_pow, one_mul] at hcomp
  let freq : Fin (m + 1) → ℕ := fun j ↦ if j.val + 1 = m + 1 then m + 1 + k else j.val + 1
  have hshift : (fun j t ↦ trigWronskianFamily (m + 1) k j (t + Real.pi)) =
      fun j t ↦ (-1 : ℝ) ^ freq j * trigWronskianFamily (m + 1) k j t := by
    ext j t
    simp only [trigWronskianFamily_apply, freq]
    split_ifs with hj
    · rw [mul_add, sin_add_nat_mul_pi]
    · rw [mul_add, sin_add_nat_mul_pi]
  have hsum : ∑ j : Fin (m + 1), freq j = (m + 1) * (m + 1 + 1) / 2 + k := by
    rw [Fin.sum_univ_castSucc]
    have hpre : ∑ i : Fin m, freq i.castSucc = ∑ i ∈ Finset.range m, (i + 1) := by
      have hcast : ∀ i : Fin m, freq i.castSucc = i.val + 1 := fun i ↦ by
        simp [freq, i.isLt.ne]
      simp only [hcast]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) m
    have hlast : freq (Fin.last m) = m + 1 + k := by simp [freq]
    rw [hpre, hlast, ← add_assoc, sum_range_succ_id m]
  rw [trigWronskian_def, ← hcomp, hshift, analyticWronskian_mul_const_col,
    Finset.prod_pow_eq_pow_sum, hsum, ← trigWronskian_def]

/-! ### 3. Target Gegenbauer Expression $\widetilde{W}_n^{(k)}(x)$ -/

/-- Trigonometric identity `\sin((m + 1)x) = \sin(x) U_m(\cos x)` for Chebyshev polynomials of the
second kind. -/
theorem sin_succ_mul_eq_sin_mul_eval_chebyshevU (m : ℕ) (x : ℝ) :
    Real.sin (((m + 1 : ℕ) : ℝ) * x) =
      Real.sin x * (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos x) := by
  have h := Polynomial.Chebyshev.U_real_cos x (m : ℤ)
  rw [mul_comm] at h
  simpa [Nat.cast_add, Nat.cast_one] using h.symm

/-- The target Gegenbauer expression
`\widetilde{W}_n^{(k)}(x) = (-2)^{n(n-1)/2} (\sin x)^{n(n+1)/2} G(n + 1) C_k^{(n)}(\cos x)`. -/
noncomputable def trigWronskianTilde (n k : ℕ) (x : ℝ) : ℝ :=
  (-2 : ℝ) ^ (n * (n - 1) / 2) * (Real.sin x) ^ (n * (n + 1) / 2) * Real.barnesG ((n : ℝ) + 1) *
    (Polynomial.gegenbauerPoly ℝ (n : ℝ) k).eval (Real.cos x)

/-- Definitional formula for `Papers.arxiv_2501_11092.trigWronskianTilde`. -/
theorem trigWronskianTilde_def (n k : ℕ) (x : ℝ) :
    trigWronskianTilde n k x =
      (-2 : ℝ) ^ (n * (n - 1) / 2) * (Real.sin x) ^ (n * (n + 1) / 2) *
        Real.barnesG ((n : ℝ) + 1) *
        (Polynomial.gegenbauerPoly ℝ (n : ℝ) k).eval (Real.cos x) := rfl

/-- At `n = 1`, `\widetilde{W}_1^{(k)}(x) = \sin((k + 1)x)`. -/
theorem trigWronskianTilde_one_left (k : ℕ) (x : ℝ) :
    trigWronskianTilde 1 k x = Real.sin (((k + 1 : ℕ) : ℝ) * x) := by
  rw [trigWronskianTilde_def, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.barnesG_two,
    Polynomial.gegenbauerPoly_one_eq_chebyshevU, sin_succ_mul_eq_sin_mul_eval_chebyshevU]
  norm_num

/-- At `k = 0`, `\widetilde{W}_n^{(0)}(x) = (-2)^{n(n-1)/2} (\sin x)^{n(n+1)/2} G(n + 1)`. -/
theorem trigWronskianTilde_zero_right (n : ℕ) (x : ℝ) :
    trigWronskianTilde n 0 x =
      (-2 : ℝ) ^ (n * (n - 1) / 2) * (Real.sin x) ^ (n * (n + 1) / 2) *
        Real.barnesG ((n : ℝ) + 1) := by
  rw [trigWronskianTilde_def, Polynomial.gegenbauerPoly_zero]
  simp

/-- At `k = 1`,
`\widetilde{W}_n^{(1)}(x) = (-2)^{n(n-1)/2} (\sin x)^{n(n+1)/2} G(n + 1) (2n\cos x)`. -/
theorem trigWronskianTilde_one_right (n : ℕ) (x : ℝ) :
    trigWronskianTilde n 1 x =
      (-2 : ℝ) ^ (n * (n - 1) / 2) * (Real.sin x) ^ (n * (n + 1) / 2) *
        Real.barnesG ((n : ℝ) + 1) * (2 * (n : ℝ) * Real.cos x) := by
  rw [trigWronskianTilde_def, Polynomial.gegenbauerPoly_one]
  simp

/-- Vanishing of `\widetilde{W}_n^{(k)}(0)` for every `n ≥ 1`. -/
theorem trigWronskianTilde_at_zero {n k : ℕ} (hn : 1 ≤ n) : trigWronskianTilde n k 0 = 0 := by
  have hpos : n * (n + 1) / 2 ≠ 0 := by
    have h2 : 2 ≤ n * (n + 1) := by nlinarith
    have h1 : 2 / 2 ≤ n * (n + 1) / 2 := Nat.div_le_div_right h2
    omega
  rw [trigWronskianTilde_def, Real.sin_zero, zero_pow hpos]
  ring

/-- Translation symmetry of `\widetilde{W}_n^{(k)}` by `π`:
`\widetilde{W}_n^{(k)}(x + π) = (-1)^{n(n + 1)/2 + k} \widetilde{W}_n^{(k)}(x)`. -/
theorem trigWronskianTilde_add_pi (n k : ℕ) (x : ℝ) :
    trigWronskianTilde n k (x + Real.pi) =
      (-1 : ℝ) ^ (n * (n + 1) / 2 + k) * trigWronskianTilde n k x := by
  rw [trigWronskianTilde_def, trigWronskianTilde_def, Real.sin_add_pi, Real.cos_add_pi,
    Polynomial.gegenbauerPoly_eval_neg,
    show (-Real.sin x) ^ (n * (n + 1) / 2) =
      (-1 : ℝ) ^ (n * (n + 1) / 2) * (Real.sin x) ^ (n * (n + 1) / 2) by
      rw [← mul_pow, neg_one_mul],
    pow_add]
  ring

/-! ### 4. Common-Factor Wronskian Reduction and Smooth Counterexample -/

private lemma iterate_deriv_zero : ∀ i : ℕ, deriv^[i] (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0
  | 0 => rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', iterate_deriv_zero i]
    exact deriv_const' 0

private lemma analyticWronskian_cons_one {m : ℕ} (g : Fin m → ℝ → ℝ) (x : ℝ) :
    ODE.analyticWronskian (Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ)) g) x =
      ODE.analyticWronskian (fun j ↦ deriv (g j)) x := by
  rw [ODE.analyticWronskian_def, ODE.analyticWronskian_def, Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, ODE.analyticWronskianMatrix_apply, Fin.cons_zero,
      Function.iterate_zero_apply, Fin.succAbove_zero]
    congr 1
  · intro i _ hi0
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    have hzero :
        ODE.analyticWronskianMatrix
          (Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ)) g) x r.succ 0 = 0 := by
      simp only [ODE.analyticWronskianMatrix_apply, Fin.cons_zero, Fin.val_succ,
        Function.iterate_succ_apply, deriv_const', iterate_deriv_zero]
    rw [hzero, mul_zero, zero_mul]
  · intro h0
    exact (h0 (Finset.mem_univ 0)).elim

/-- Common-factor Wronskian reduction: for `C^{m + 1}` functions `f` and `g_0, ..., g_{m - 1}` at
`x`, `Wr{f, f g_0, ..., f g_{m - 1}}(x) = f(x)^{m + 1} Wr{g_0', ..., g_{m - 1}'}(x)`. -/
theorem analyticWronskian_cons_mul {m : ℕ} {f : ℝ → ℝ} {g : Fin m → ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (m + 1 : ℕ) f x) (hg : ∀ j, ContDiffAt ℝ (m + 1 : ℕ) (g j) x) :
    ODE.analyticWronskian (Fin.cons (α := fun _ ↦ ℝ → ℝ) f (fun j t ↦ f t * g j t)) x =
      (f x) ^ (m + 1) * ODE.analyticWronskian (fun j ↦ deriv (g j)) x := by
  have hcons : Fin.cons (α := fun _ ↦ ℝ → ℝ) f (fun j t ↦ f t * g j t) =
      fun k t ↦ f t * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ)) g k t := by
    ext k t
    refine Fin.cases ?_ ?_ k
    · simp
    · intro j; simp
  have hg1 : ∀ k : Fin (m + 1),
      ContDiffAt ℝ (m + 1 : ℕ) (Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ : ℝ ↦ (1 : ℝ)) g k) x :=
    fun k ↦ Fin.cases contDiffAt_const hg k
  rw [hcons, ODE.analyticWronskian_mul_left hf hg1, analyticWronskian_cons_one]

/-- Smooth specialization of `Papers.arxiv_2501_11092.analyticWronskian_cons_mul` for `C^∞`
functions on `ℝ`. -/
theorem analyticWronskian_cons_mul_of_contDiff {m : ℕ} {f : ℝ → ℝ} {g : Fin m → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ∀ j, ContDiff ℝ ∞ (g j)) (x : ℝ) :
    ODE.analyticWronskian (Fin.cons (α := fun _ ↦ ℝ → ℝ) f (fun j t ↦ f t * g j t)) x =
      (f x) ^ (m + 1) * ODE.analyticWronskian (fun j ↦ deriv (g j)) x :=
  analyticWronskian_cons_mul (hf.contDiffAt.of_le (by simp))
    (fun j ↦ (hg j).contDiffAt.of_le (by simp))

/-- Jet-column determinant formulation of common-factor Wronskian reduction:
`det(V_{m + 1}(f), V_{m + 1}(f g_0), ..., V_{m + 1}(f g_m))` equals
`f^{m + 2} det(V_m(g_0'), ..., V_m(g_m'))`. -/
theorem det_jetCol_cons_mul {m : ℕ} {f : ℝ → ℝ} {g : Fin (m + 1) → ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (m + 2 : ℕ) f x) (hg : ∀ j, ContDiffAt ℝ (m + 2 : ℕ) (g j) x) :
    (Matrix.of fun i j ↦
      jetCol (m + 1) (Fin.cons (α := fun _ ↦ ℝ → ℝ) f (fun k t ↦ f t * g k t) j) x i).det =
      (f x) ^ (m + 2) * (Matrix.of fun i j ↦ jetCol m (deriv (g j)) x i).det := by
  rw [det_jetCol_eq_analyticWronskian, det_jetCol_eq_analyticWronskian,
    analyticWronskian_cons_mul hf hg]

/-- Smooth counterexample showing that `Wr{f, f g₁}` does not equal `f^2 Wr{g₁}` when the first
derivative on `g₁` is omitted (`f(t) = e^t`, `g₁(t) = t` at `t = 0`). -/
theorem prop1_unprimed_counterexample :
    ∃ f g₁ : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g₁ ∧
      ODE.analyticWronskian ![f, fun t ↦ f t * g₁ t] 0 ≠
        (f 0) ^ 2 * ODE.analyticWronskian ![g₁] 0 := by
  refine ⟨Real.exp, id, Real.contDiff_exp, contDiff_id, ?_⟩
  rw [ODE.analyticWronskian_pair, ODE.analyticWronskian_one]
  simp

/-! ### 5. Wronskian Column-Operation and Polynomial-Basis Reduction Lemmas -/

private lemma iterate_deriv_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℝ → ℝ} {x : ℝ} (k : ℕ) (hF : ∀ i ∈ s, ContDiffAt ℝ (k : ℕ) (F i) x) :
    deriv^[k] (fun t ↦ ∑ i ∈ s, F i t) x = ∑ i ∈ s, deriv^[k] (F i) x := by
  classical
  simp only [← iteratedDeriv_eq_iterate]
  induction s using Finset.induction_on with
  | empty =>
    simp [iteratedDeriv_eq_iterate]
  | @insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, F i t) = fun t ↦ F a t + ∑ i ∈ s, F i t := by
      ext t; exact Finset.sum_insert ha
    have ha_cd : ContDiffAt ℝ (k : ℕ) (F a) x := hF a (Finset.mem_insert_self a s)
    have hs_cd : ContDiffAt ℝ (k : ℕ) (fun t ↦ ∑ i ∈ s, F i t) x :=
      ContDiffAt.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [hsum, iteratedDeriv_fun_add ha_cd hs_cd, Finset.sum_insert ha,
      ← ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))]

/-- Right matrix linearity of `ODE.analyticWronskian`: transforming a `C^{m - 1}` tuple `h` on the
right by `M : Matrix (Fin m) (Fin m) ℝ` multiplies the Wronskian by `M.det`. -/
theorem analyticWronskian_linearCombination {m : ℕ} {h : Fin m → ℝ → ℝ} {x : ℝ}
    (M : Matrix (Fin m) (Fin m) ℝ) (hh : ∀ i, ContDiffAt ℝ (m - 1 : ℕ) (h i) x) :
    ODE.analyticWronskian (fun j t ↦ ∑ i : Fin m, M i j * h i t) x =
      M.det * ODE.analyticWronskian h x := by
  have hmat : ODE.analyticWronskianMatrix (fun j t ↦ ∑ i : Fin m, M i j * h i t) x =
      ODE.analyticWronskianMatrix h x * M := by
    ext r j
    simp only [ODE.analyticWronskianMatrix_apply, Matrix.mul_apply]
    have hr : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ContDiffAt ℝ (r.val : ℕ) (fun t ↦ M i j * h i t) x := fun i _ ↦
      contDiffAt_const.mul ((hh i).of_le (by exact_mod_cast (by omega : r.val ≤ m - 1)))
    rw [iterate_deriv_finset_sum Finset.univ r.val hr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← iteratedDeriv_eq_iterate, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
      mul_comm]
  rw [ODE.analyticWronskian_def, hmat, Matrix.det_mul, mul_comm, ODE.analyticWronskian_def]

/-- Triangular polynomial-basis reduction: if `deg(P_j) ≤ j` for all `j < m`, then
`Wr(a · P_j(b)) = (∏_j [X^j] P_j) · Wr(a · b^j)` for smooth `a, b : ℝ → ℝ`. -/
theorem analyticWronskian_mul_eval_poly_eq_pow {m : ℕ} {a b : ℝ → ℝ} {P : Fin m → ℝ[X]}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hdeg : ∀ j : Fin m, (P j).natDegree ≤ j.val) (x : ℝ) :
    ODE.analyticWronskian (fun j t ↦ a t * (P j).eval (b t)) x =
      (∏ j : Fin m, (P j).coeff j.val) *
        ODE.analyticWronskian (fun (j : Fin m) t ↦ a t * (b t) ^ j.val) x := by
  let M : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if i.val ≤ j.val then (P j).coeff i.val else 0
  have hlin : (fun j t ↦ a t * (P j).eval (b t)) =
      fun j t ↦ ∑ i : Fin m, M i j * (a t * (b t) ^ i.val) := by
    ext j t
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg j)), Finset.mul_sum]
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ j.val),
        (P j).coeff i.val * (a t * (b t) ^ i.val) =
        ∑ k ∈ Finset.range (j.val + 1), a t * ((P j).coeff k * (b t) ^ k) :=
      Finset.sum_nbij (fun i : Fin m ↦ i.val)
        (fun _ hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ ↦ Fin.ext)
        (fun k hk ↦ by
          have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact ⟨⟨k, lt_of_le_of_lt hk' j.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩)
        (fun _ _ ↦ by ring)
    rw [← hbij, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [M, Matrix.of_apply]; split_ifs <;> ring
  have hh : ∀ i : Fin m, ContDiffAt ℝ (m - 1 : ℕ) (fun t ↦ a t * (b t) ^ i.val) x :=
    fun i ↦ ((ha.mul (hb.pow i.val)).contDiffAt).of_le (by simp)
  have htri : M.IsUpperTriangular := fun i j hij ↦ by
    have hlt : j < i := hij
    simp [M, not_le.mpr hlt]
  rw [hlin, analyticWronskian_linearCombination M hh, Matrix.det_of_isUpperTriangular htri]
  simp [M]

private lemma exists_poly_eq_sum_of_coeff_eq_zero :
    ∀ (m : ℕ) (P : Fin m → ℝ[X]) (_ : ∀ j : Fin m, (P j).natDegree ≤ j.val)
      (_ : ∀ j : Fin m, (P j).coeff j.val ≠ 0) (D : ℝ[X]) (_ : ∀ d, m ≤ d → D.coeff d = 0),
      ∃ c : Fin m → ℝ, D = ∑ j : Fin m, Polynomial.C (c j) * P j
  | 0, _, _, _, D, hD =>
    ⟨fun j ↦ j.elim0, by
      ext d
      simp [hD d (Nat.zero_le d)]⟩
  | k + 1, P, hdeg, hlead, D, hD => by
    let clast : ℝ := D.coeff k / (P (Fin.last k)).coeff k
    let D' : ℝ[X] := D - Polynomial.C clast * P (Fin.last k)
    have hD' : ∀ d, k ≤ d → D'.coeff d = 0 := fun d hkd ↦ by
      simp only [D', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hkd with rfl | hlt
      · have hne : (P (Fin.last k)).coeff k ≠ 0 := by simpa using hlead (Fin.last k)
        dsimp only [clast]
        rw [div_mul_cancel₀ _ hne, sub_self]
      · have hPk : (P (Fin.last k)).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (by simpa using hdeg (Fin.last k)) hlt)
        rw [hD d (Nat.succ_le_of_lt hlt), hPk, mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := exists_poly_eq_sum_of_coeff_eq_zero k (fun i ↦ P i.castSucc)
      (fun i ↦ by simpa using hdeg i.castSucc) (fun i ↦ by simpa using hlead i.castSucc) D' hD'
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) c' clast, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hc', D', sub_add_cancel]

private lemma contDiff_eval_poly {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (p : ℝ[X]) :
    ContDiff ℝ ∞ (fun t ↦ p.eval (b t)) := by
  have heq : (fun t ↦ p.eval (b t)) =
      fun t ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (b t) ^ k := by
    ext t
    exact p.eval_eq_sum_range (b t)
  rw [heq]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (hb.pow k)

/-- Last-column polynomial replacement: if `P_0, ..., P_{m - 1}` have `deg(P_j) ≤ j` and nonzero
`j`-th coefficients, and `Q, R` agree in all degrees `d ≥ m`, then replacing `a · Q(b)` by
`a · R(b)` in the last column leaves the Wronskian unchanged. -/
theorem analyticWronskian_snoc_mul_eval_poly_eq {m : ℕ} {a b : ℝ → ℝ} {P : Fin m → ℝ[X]}
    {Q R : ℝ[X]} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hdeg : ∀ j : Fin m, (P j).natDegree ≤ j.val)
    (hlead : ∀ j : Fin m, (P j).coeff j.val ≠ 0)
    (hQR : ∀ d, m ≤ d → Q.coeff d = R.coeff d) (x : ℝ) :
    ODE.analyticWronskian
        (Fin.snoc (α := fun _ ↦ ℝ → ℝ)
          (fun j t ↦ a t * (P j).eval (b t)) (fun t ↦ a t * Q.eval (b t))) x =
      ODE.analyticWronskian
        (Fin.snoc (α := fun _ ↦ ℝ → ℝ)
          (fun j t ↦ a t * (P j).eval (b t)) (fun t ↦ a t * R.eval (b t))) x := by
  obtain ⟨c, hc⟩ := exists_poly_eq_sum_of_coeff_eq_zero m P hdeg hlead (Q - R) fun d hd ↦ by
    rw [Polynomial.coeff_sub, hQR d hd, sub_self]
  have hQ_eq : Q = R + ∑ r : Fin m, Polynomial.C (c r) * P r := by
    rw [← hc]; ring
  let hR : Fin (m + 1) → ℝ → ℝ :=
    Fin.snoc (α := fun _ ↦ ℝ → ℝ)
      (fun r t ↦ a t * (P r).eval (b t)) (fun t ↦ a t * R.eval (b t))
  let hQ : Fin (m + 1) → ℝ → ℝ :=
    Fin.snoc (α := fun _ ↦ ℝ → ℝ)
      (fun r t ↦ a t * (P r).eval (b t)) (fun t ↦ a t * Q.eval (b t))
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦
      if i = j then 1 else if j = Fin.last m then Fin.snoc (α := fun _ ↦ ℝ) c 0 i else 0
  have hlin : hQ = fun j t ↦ ∑ i : Fin (m + 1), M i j * hR i t := by
    ext j t
    refine Fin.lastCases ?_ ?_ j
    · simp only [hQ, Fin.snoc_last]
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ r : Fin m, M r.castSucc (Fin.last m) * hR r.castSucc t =
          c r * (a t * (P r).eval (b t)) := fun r ↦ by
        have hne : r.castSucc ≠ Fin.last m := Fin.castSucc_ne_last r
        simp [M, hR, hne]
      have hlast : M (Fin.last m) (Fin.last m) * hR (Fin.last m) t = a t * R.eval (b t) := by
        simp [M, hR]
      simp only [hcast, hlast]
      rw [hQ_eq, Polynomial.eval_add, Polynomial.eval_finsetSum, mul_add, Finset.mul_sum,
        add_comm (a t * R.eval (b t))]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      ring
    · intro r
      have hne_last : r.castSucc ≠ Fin.last m := Fin.castSucc_ne_last r
      rw [Finset.sum_eq_single r.castSucc]
      · simp [hQ, hR, M]
      · intro i _ hir
        simp [M, hir, hne_last]
      · intro hr
        exact (hr (Finset.mem_univ _)).elim
  have hhR : ∀ i : Fin (m + 1), ContDiffAt ℝ (m + 1 - 1 : ℕ) (hR i) x := fun i ↦ by
    refine Fin.lastCases ?_ ?_ i
    · simpa [hR] using ((ha.mul (contDiff_eval_poly hb R)).contDiffAt).of_le (by simp)
    · intro r
      simpa [hR] using ((ha.mul (contDiff_eval_poly hb (P r))).contDiffAt).of_le (by simp)
  have htri : M.IsUpperTriangular := fun i j hij ↦ by
    have hlt : j.val < i.val := hij
    have hij_ne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hj_last : j ≠ Fin.last m := fun h ↦ by
      subst h
      exact not_lt_of_ge (Nat.le_of_lt_succ i.isLt) hlt
    simp [M, hij_ne, hj_last]
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [M]
  change ODE.analyticWronskian hQ x = ODE.analyticWronskian hR x
  rw [hlin, analyticWronskian_linearCombination M hhR, hdet, one_mul]

/-- Exact natural degree `natDegree (U_m) = m` for Chebyshev polynomials of the second kind over
`ℝ`. -/
theorem natDegree_chebyshevU_nat (m : ℕ) :
    (Polynomial.Chebyshev.U ℝ (m : ℤ)).natDegree = m := by
  rw [← Polynomial.gegenbauerPoly_one_eq_chebyshevU ℝ m]
  exact Polynomial.natDegree_gegenbauerPoly one_pos m

/-- Leading coefficient `[X^m] U_m(X) = 2^m` for Chebyshev polynomials of the second kind over `ℝ`.
-/
theorem coeff_chebyshevU_nat_self (m : ℕ) :
    (Polynomial.Chebyshev.U ℝ (m : ℤ)).coeff m = (2 : ℝ) ^ m := by
  rw [← Polynomial.gegenbauerPoly_one_eq_chebyshevU ℝ m, Polynomial.coeff_gegenbauerPoly_self]
  simp [Ring.choose_natCast]

/-- Sub-leading coefficient `[X^m] U_{m + 1}(X) = 0` by parity of Chebyshev polynomials of the
second kind. -/
theorem coeff_chebyshevU_nat_succ_self :
    ∀ m : ℕ, (Polynomial.Chebyshev.U ℝ ((m + 1 : ℕ) : ℤ)).coeff m = 0
  | 0 => by
    rw [← Polynomial.gegenbauerPoly_one_eq_chebyshevU ℝ 1, Polynomial.gegenbauerPoly_one]
    simp
  | 1 => by
    rw [← Polynomial.gegenbauerPoly_one_eq_chebyshevU ℝ 2, Polynomial.gegenbauerPoly_add_two,
      Polynomial.gegenbauerPoly_one, Polynomial.gegenbauerPoly_zero,
      Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul]
    simp [Polynomial.coeff_one]
  | k + 2 => by
    have ih := coeff_chebyshevU_nat_succ_self (k + 1)
    rw [← Polynomial.gegenbauerPoly_one_eq_chebyshevU ℝ (k + 2)] at ih
    rw [← Polynomial.gegenbauerPoly_one_eq_chebyshevU ℝ (k + 3),
      show k + 3 = (k + 1) + 2 by omega, Polynomial.gegenbauerPoly_add_two,
      Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih,
      Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Polynomial.natDegree_gegenbauerPoly_le ℝ 1 (k + 1)) (by omega))]
    ring

/-! ### 6. Larsen's Formula for $W_n^{(0)}(x)$ -/

/-- Superfactorial product formula `G(n + 1) = ∏_{j = 0}^{n - 1} j!` for the Barnes `G`-function. -/
theorem barnesG_add_one_eq_prod_factorial (n : ℕ) :
    Real.barnesG ((n : ℝ) + 1) = ∏ j ∈ Finset.range n, (j.factorial : ℝ) :=
  Real.barnesG_nat_add_one n

private lemma prod_fin_succ_cast :
    ∀ k : ℕ, (∏ r : Fin k, -((r.val + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ k * (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_fin_succ_cast k]
    simp only [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma deriv_cos_pow_succ (r : ℕ) :
    deriv (fun t : ℝ ↦ (Real.cos t) ^ (r + 1)) =
      fun t ↦ -((r + 1 : ℕ) : ℝ) * (Real.sin t * (Real.cos t) ^ r) := by
  ext t
  rw [((Real.hasDerivAt_cos t).fun_pow (r + 1)).deriv]
  push_cast
  ring

private lemma analyticWronskian_sin_mul_cos_pow :
    ∀ (m : ℕ) (x : ℝ),
      ODE.analyticWronskian (fun j : Fin (m + 1) ↦ fun t ↦ Real.sin t * (Real.cos t) ^ j.val) x =
        (-1 : ℝ) ^ ((m + 1) * m / 2) * (Real.sin x) ^ ((m + 1) * (m + 2) / 2) *
          Real.barnesG (((m + 1 : ℕ) : ℝ) + 1)
  | 0, x => by
    rw [ODE.analyticWronskian_one]
    simp [show (1 : ℝ) + 1 = 2 by norm_num, Real.barnesG_two]
  | m + 1, x => by
    have hcons : (fun j : Fin (m + 2) ↦ fun t ↦ Real.sin t * (Real.cos t) ^ j.val) =
        Fin.cons (α := fun _ ↦ ℝ → ℝ) Real.sin
          (fun r : Fin (m + 1) ↦ fun t ↦ Real.sin t * (Real.cos t) ^ (r.val + 1)) := by
      ext j t
      refine Fin.cases ?_ ?_ j
      · simp
      · intro r; simp
    have hg : ∀ r : Fin (m + 1), ContDiff ℝ ∞ (fun t : ℝ ↦ (Real.cos t) ^ (r.val + 1)) :=
      fun r ↦ Real.contDiff_cos.pow (r.val + 1)
    rw [hcons, analyticWronskian_cons_mul_of_contDiff Real.contDiff_sin hg]
    have hderiv : (fun r : Fin (m + 1) ↦ deriv (fun t : ℝ ↦ (Real.cos t) ^ (r.val + 1))) =
        fun r t ↦ -((r.val + 1 : ℕ) : ℝ) * (Real.sin t * (Real.cos t) ^ r.val) := by
      ext r t
      rw [deriv_cos_pow_succ]
    have hexp1 : (m + 2) * (m + 1) / 2 = (m + 1) * m / 2 + (m + 1) := by
      have h : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [h, Nat.add_mul_div_left _ _ two_pos]
    have hexp2 : (m + 2) * (m + 3) / 2 = (m + 1) * (m + 2) / 2 + (m + 2) := by
      have h : (m + 2) * (m + 3) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
      rw [h, Nat.add_mul_div_left _ _ two_pos]
    have hG : Real.barnesG (((m + 2 : ℕ) : ℝ) + 1) =
        ((m + 1).factorial : ℝ) * Real.barnesG (((m + 1 : ℕ) : ℝ) + 1) := by
      have hne : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      rw [show ((m + 2 : ℕ) : ℝ) + 1 = (((m + 1 : ℕ) : ℝ) + 1) + 1 by push_cast; ring,
        Real.barnesG_add_one hne, Real.Gamma_nat_eq_factorial (m + 1)]
    rw [hderiv, analyticWronskian_mul_const_col, prod_fin_succ_cast (m + 1),
      analyticWronskian_sin_mul_cos_pow m x, hexp1, hexp2, pow_add, pow_add, hG]
    ring

/-- **Larsen's formula**: for every `n ≥ 1` and `x : ℝ`,
`W_n^{(0)}(x) = (-2)^{n(n - 1)/2} (\sin x)^{n(n + 1)/2} G(n + 1)`. -/
theorem trigWronskian_zero_k {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    trigWronskian n 0 x =
      (-2 : ℝ) ^ (n * (n - 1) / 2) * (Real.sin x) ^ (n * (n + 1) / 2) *
        Real.barnesG ((n : ℝ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfam : trigWronskianFamily (m + 1) 0 =
      fun j t ↦ Real.sin t * (Polynomial.Chebyshev.U ℝ (j.val : ℤ)).eval (Real.cos t) := by
    rw [trigWronskianFamily_zero_k]
    ext j t
    exact sin_succ_mul_eq_sin_mul_eval_chebyshevU j.val t
  have hsum : ∑ j : Fin (m + 1), j.val = (m + 1) * m / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) (m + 1)]
    exact Finset.sum_range_id (m + 1)
  rw [trigWronskian_def, hfam,
    analyticWronskian_mul_eval_poly_eq_pow Real.contDiff_sin Real.contDiff_cos
      (fun j ↦ (natDegree_chebyshevU_nat j.val).le)]
  simp only [coeff_chebyshevU_nat_self, Finset.prod_pow_eq_pow_sum, hsum]
  rw [analyticWronskian_sin_mul_cos_pow m x, Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc,
    ← mul_pow]
  norm_num

/-- Equality `W_n^{(0)}(x) = \widetilde{W}_n^{(0)}(x)` for all `n ≥ 1`. -/
theorem trigWronskian_zero_k_eq_tilde {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    trigWronskian n 0 x = trigWronskianTilde n 0 x := by
  rw [trigWronskian_zero_k hn, trigWronskianTilde_zero_right]

end Papers.arxiv_2501_11092
