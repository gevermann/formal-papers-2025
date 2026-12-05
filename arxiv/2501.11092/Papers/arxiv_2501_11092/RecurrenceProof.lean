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

public import Papers.arxiv_2501_11092.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Recurrence-Relation Proof of the Trigonometric Wronskian Formula

Direct recurrence-relation proof of the closed-form evaluation of the parameterized trigonometric
Wronskian determinant $W_n^{(k)}(x) = \mathrm{Wr}\{\sin x, \sin 2x, \dots, \sin((n - 1)x),
\sin((n + k)x)\}$ in terms of the Barnes $G$-function and Gegenbauer polynomials
$C_k^{(n)}(\cos x)$:

1. **Boundary specialization $k = 1$**: column reduction via Chebyshev polynomials of the second
   kind and the common-factor Wronskian reduction identity yield the single-step recursion
   $W_{m+1}^{(1)}(x) = (-2)^m (m + 1) (m - 1)! \sin^{m+1}(x) W_m^{(1)}(x)$ and hence the closed
   form $W_n^{(1)}(x) = \widetilde{W}_n^{(1)}(x)$.
2. **Two-step recurrence for $W_n^{(k)}(x)$**: splitting the terminal Chebyshev polynomial
   $U_{n+k+1}(\cos x)$ via its three-term recurrence and trigonometric addition identities yields
   $W_n^{(k+2)}(x) = W_n^{(k)}(x) + (-2)^{n-1}(n + k + 1)(n - 2)! \sin^n(x) W_{n-1}^{(k+2)}(x)$
   for all $n \ge 2$ and $k \ge 0$.
3. **Matching Gegenbauer recurrence for $\widetilde{W}_n^{(k)}(x)$**: combining the adjacent-degree
   shift identities for $C_k^{(\lambda)}$ establishes the same two-step recurrence for
   $\widetilde{W}_n^{(k)}(x)$.
4. **Main theorem**: double induction on $(n, k)$ from the boundary lines $n = 1$, $k = 0$, and
   $k = 1$ proves $W_n^{(k)}(x) = \widetilde{W}_n^{(k)}(x)$ for all $n \ge 1$ and $k \ge 0$.

## Main declarations

* `Papers.arxiv_2501_11092.trigWronskian_one_right_succ`,
  `Papers.arxiv_2501_11092.trigWronskian_one_right`,
  `Papers.arxiv_2501_11092.trigWronskian_one_right_eq_tilde`: recursion and closed-form evaluation
  of $W_n^{(1)}(x)$ for all $n \ge 1$.
* `Papers.arxiv_2501_11092.trigWronskian_add_two_right`: two-step recurrence relating
  $W_n^{(k+2)}(x)$, $W_n^{(k)}(x)$, and $W_{n-1}^{(k+2)}(x)$ for $n \ge 2$.
* `Papers.arxiv_2501_11092.gegenbauerPoly_shift_recurrence`,
  `Papers.arxiv_2501_11092.eval_gegenbauerPoly_add_two_sub_eq`,
  `Papers.arxiv_2501_11092.trigWronskianTilde_add_two_right`: Gegenbauer parameter-shift
  identity and the matching two-step recurrence for $\widetilde{W}_n^{(k)}(x)$.
* `Papers.arxiv_2501_11092.trigWronskian_eq_tilde`,
  `Papers.arxiv_2501_11092.trigWronskian_eq`,
  `Papers.arxiv_2501_11092.trigWronskian_eval_three_two`: main identity
  $W_n^{(k)}(x) = \widetilde{W}_n^{(k)}(x)$ for all $n \ge 1$ and $k \ge 0$, together with a
  nonvanishing specialization at $(n, k, x) = (3, 2, \pi / 4)$.

## Source correspondence

- `Wronskian_Determinant.tex` (`arXiv:2501.11092`):
  - `\label{Lemma1}` and `\eqref{eqn:W1n}`: `trigWronskian_one_right_succ`,
    `trigWronskian_one_right`, `trigWronskian_one_right_eq_tilde`.
  - `\label{Lemma2}` and `\eqref{eqn:Wnk_recurrence}`: `trigWronskian_add_two_right`.
  - `\label{Lemma 3}`, `\eqref{eqn:Cnk_recurrence}`, and `\eqref{eqn:tildeW_recurrence}`:
    `gegenbauerPoly_shift_recurrence`, `eval_gegenbauerPoly_add_two_sub_eq`,
    `trigWronskianTilde_add_two_right`.
  - `\label{thm1}` and `\eqref{eqn:Wkn_thm1}`: `trigWronskian_eq_tilde`, `trigWronskian_eq`,
    `trigWronskian_eval_three_two`.
-/

public section

open scoped ContDiff Matrix Polynomial

namespace Papers.arxiv_2501_11092

/-! ### 1. Calculus, Product, and Wronskian Column Helpers -/

private lemma prod_fin_neg_succ_cast :
    ∀ k : ℕ, (∏ r : Fin k, -((r.val + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ k * (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_fin_neg_succ_cast k]
    simp only [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma prod_fin_succ_cast :
    ∀ k : ℕ, (∏ r : Fin k, ((r.val + 1 : ℕ) : ℝ)) = (k.factorial : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_fin_succ_cast k]
    simp only [Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma tri_succ_left : ∀ n : ℕ, (n + 1) * n / 2 = n + n * (n - 1) / 2
  | 0 => rfl
  | m + 1 => by
    have h : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [Nat.add_sub_cancel, h, Nat.add_mul_div_left _ _ two_pos]
    omega

private lemma tri_succ_right (n : ℕ) :
    (n + 1) * (n + 2) / 2 = (n + 1) + n * (n + 1) / 2 := by
  have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ two_pos]
  omega

private lemma barnesG_nat_add_two_eq_factorial_mul (n : ℕ) :
    Real.barnesG (((n + 1 : ℕ) : ℝ) + 1) =
      (n.factorial : ℝ) * Real.barnesG ((n : ℝ) + 1) := by
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 by push_cast; ring,
    Real.barnesG_add_one hne, Real.Gamma_nat_eq_factorial n]

private lemma deriv_cos_pow_succ (r : ℕ) :
    deriv (fun t : ℝ ↦ (Real.cos t) ^ (r + 1)) =
      fun t ↦ -((r + 1 : ℕ) : ℝ) * (Real.sin t * (Real.cos t) ^ r) := by
  ext t
  rw [((Real.hasDerivAt_cos t).fun_pow (r + 1)).deriv]
  push_cast
  ring

private lemma deriv_cos_nat_mul (N : ℕ) :
    deriv (fun t : ℝ ↦ Real.cos ((N : ℝ) * t)) =
      fun t ↦ -(N : ℝ) * Real.sin ((N : ℝ) * t) := by
  ext t
  have h : HasDerivAt (fun s : ℝ ↦ Real.cos ((N : ℝ) * s))
      (-Real.sin ((N : ℝ) * t) * ((N : ℝ) * 1)) t :=
    (Real.hasDerivAt_cos ((N : ℝ) * t)).comp t ((hasDerivAt_id t).const_mul (N : ℝ))
  rw [h.deriv]
  ring

private lemma deriv_eval_poly_cos (p : ℝ[X]) :
    deriv (fun t : ℝ ↦ p.eval (Real.cos t)) =
      fun t ↦ (-1 : ℝ) * (Real.sin t * p.derivative.eval (Real.cos t)) := by
  ext t
  have h : HasDerivAt (fun s : ℝ ↦ p.eval (Real.cos s))
      (p.derivative.eval (Real.cos t) * (-Real.sin t)) t :=
    (p.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  rw [h.deriv]
  ring

private lemma contDiff_eval_poly {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (p : ℝ[X]) :
    ContDiff ℝ ∞ (fun t ↦ p.eval (b t)) := by
  have heq : (fun t ↦ p.eval (b t)) =
      fun t ↦ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (b t) ^ k := by
    ext t
    exact p.eval_eq_sum_range (b t)
  rw [heq]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (hb.pow k)

private lemma trigWronskianFamily_succ_eq_sin_mul_chebyshevU (r k : ℕ) :
    trigWronskianFamily (r + 1) k =
      Fin.snoc (α := fun _ ↦ ℝ → ℝ)
        (fun j : Fin r ↦
          fun t ↦ Real.sin t * (Polynomial.Chebyshev.U ℝ (j.val : ℤ)).eval (Real.cos t))
        (fun t ↦ Real.sin t *
          (Polynomial.Chebyshev.U ℝ ((r + k : ℕ) : ℤ)).eval (Real.cos t)) := by
  rw [trigWronskianFamily_succ_eq_snoc]
  ext j t
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.snoc_last]
    rw [show r + 1 + k = (r + k) + 1 by omega]
    exact sin_succ_mul_eq_sin_mul_eval_chebyshevU (r + k) t
  · intro i
    simp only [Fin.snoc_castSucc]
    exact sin_succ_mul_eq_sin_mul_eval_chebyshevU i.val t

private lemma analyticWronskian_snoc_const_mul {m : ℕ} (g : Fin m → ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ)
    (x : ℝ) :
    ODE.analyticWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ) g (fun t ↦ c * f t)) x =
      c * ODE.analyticWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ) g f) x := by
  let scale : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin m ↦ (1 : ℝ)) c
  have hcol : Fin.snoc (α := fun _ ↦ ℝ → ℝ) g (fun t ↦ c * f t) =
      fun j t ↦ scale j * Fin.snoc (α := fun _ ↦ ℝ → ℝ) g f j t := by
    ext j t
    refine Fin.lastCases ?_ ?_ j
    · simp [scale]
    · intro i; simp [scale]
  have hprod : ∏ j : Fin (m + 1), scale j = c := by
    rw [Fin.prod_univ_castSucc]
    simp [scale]
  rw [hcol, analyticWronskian_mul_const_col, hprod]

private lemma analyticWronskian_snoc_add {m : ℕ} {g : Fin m → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (hf₁ : ContDiffAt ℝ (m : ℕ) f₁ x) (hf₂ : ContDiffAt ℝ (m : ℕ) f₂ x) :
    ODE.analyticWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ) g (fun t ↦ f₁ t + f₂ t)) x =
      ODE.analyticWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ) g f₁) x +
        ODE.analyticWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ) g f₂) x := by
  let M := ODE.analyticWronskianMatrix (Fin.snoc (α := fun _ ↦ ℝ → ℝ) g f₁) x
  let u : Fin (m + 1) → ℝ := fun i ↦ deriv^[i.val] f₁ x
  let v : Fin (m + 1) → ℝ := fun i ↦ deriv^[i.val] f₂ x
  have hM1 : M.updateCol (Fin.last m) u = M := by
    ext i j
    refine Fin.lastCases ?_ ?_ j
    · simp [M, u]
    · intro r
      rw [Matrix.updateCol_ne (Fin.castSucc_ne_last r)]
  have hM2 : M.updateCol (Fin.last m) v =
      ODE.analyticWronskianMatrix (Fin.snoc (α := fun _ ↦ ℝ → ℝ) g f₂) x := by
    ext i j
    refine Fin.lastCases ?_ ?_ j
    · simp [M, v]
    · intro r
      rw [Matrix.updateCol_ne (Fin.castSucc_ne_last r)]
      simp only [M, ODE.analyticWronskianMatrix_apply, Fin.snoc_castSucc]
  have hM12 : M.updateCol (Fin.last m) (u + v) =
      ODE.analyticWronskianMatrix (Fin.snoc (α := fun _ ↦ ℝ → ℝ) g (fun t ↦ f₁ t + f₂ t)) x := by
    ext i j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Matrix.updateCol_self, Pi.add_apply, u, v, ODE.analyticWronskianMatrix_apply,
        Fin.snoc_last, ← iteratedDeriv_eq_iterate]
      have h1 : ContDiffAt ℝ (i.val : ℕ) f₁ x :=
        hf₁.of_le (by exact_mod_cast (Nat.lt_succ_iff.mp i.isLt))
      have h2 : ContDiffAt ℝ (i.val : ℕ) f₂ x :=
        hf₂.of_le (by exact_mod_cast (Nat.lt_succ_iff.mp i.isLt))
      exact (iteratedDeriv_fun_add h1 h2).symm
    · intro r
      rw [Matrix.updateCol_ne (Fin.castSucc_ne_last r)]
      simp [M]
  rw [ODE.analyticWronskian_def, ← hM12, Matrix.det_updateCol_add, hM1, hM2,
    ODE.analyticWronskian_def, ODE.analyticWronskian_def]

private lemma analyticWronskian_snoc_mul_eval_poly_prefix {m : ℕ} {a b : ℝ → ℝ}
    {P : Fin m → ℝ[X]} {lastCol : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hlast : ContDiff ℝ ∞ lastCol)
    (hdeg : ∀ j : Fin m, (P j).natDegree ≤ j.val) (x : ℝ) :
    ODE.analyticWronskian
        (Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun j t ↦ a t * (P j).eval (b t)) lastCol) x =
      (∏ j : Fin m, (P j).coeff j.val) *
        ODE.analyticWronskian
          (Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun (j : Fin m) t ↦ a t * (b t) ^ j.val) lastCol) x := by
  let base : Fin (m + 1) → ℝ → ℝ :=
    Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun (j : Fin m) t ↦ a t * (b t) ^ j.val) lastCol
  let M₀ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if i.val ≤ j.val then (P j).coeff i.val else 0
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases 0 (fun j' ↦ M₀ i' j') j) i
  have hlin : Fin.snoc (α := fun _ ↦ ℝ → ℝ) (fun j t ↦ a t * (P j).eval (b t)) lastCol =
      fun j t ↦ ∑ i : Fin (m + 1), M i j * base i t := by
    ext j t
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last]
      rw [Finset.sum_eq_single (Fin.last m)]
      · simp [M, base]
      · intro i _ hi
        obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        simp [M]
      · intro h0
        exact (h0 (Finset.mem_univ _)).elim
    · intro r
      simp only [Fin.snoc_castSucc]
      rw [Fin.sum_univ_castSucc]
      have hlast0 : M (Fin.last m) r.castSucc * base (Fin.last m) t = 0 := by
        simp [M]
      rw [hlast0, add_zero, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg r)),
        Finset.mul_sum]
      have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ r.val),
          (P r).coeff i.val * (a t * (b t) ^ i.val) =
          ∑ k ∈ Finset.range (r.val + 1), a t * ((P r).coeff k * (b t) ^ k) :=
        Finset.sum_nbij (fun i : Fin m ↦ i.val)
          (fun _ hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
          (fun _ _ _ _ ↦ Fin.ext)
          (fun k hk ↦ by
            have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact ⟨⟨k, lt_of_le_of_lt hk' r.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩)
          (fun _ _ ↦ by ring)
      rw [← hbij, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [M, M₀, base, Matrix.of_apply, Fin.lastCases_castSucc, Fin.snoc_castSucc]
      split_ifs <;> ring
  have hbase_cd : ∀ i : Fin (m + 1), ContDiffAt ℝ (m + 1 - 1 : ℕ) (base i) x := fun i ↦ by
    refine Fin.lastCases ?_ ?_ i
    · simpa [base] using hlast.contDiffAt.of_le (by simp)
    · intro r
      simpa [base] using ((ha.mul (hb.pow r.val)).contDiffAt).of_le (by simp)
  have htri : M.IsUpperTriangular := by
    intro i j hij
    have hlt : j < i := hij
    simp only [M, M₀, Matrix.of_apply]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp at hlt
      | cast r => simp
    | cast i' =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hlt
        omega
      | cast j' =>
        simp only [Fin.lt_def, Fin.val_castSucc] at hlt
        simp only [Fin.lastCases_castSucc]
        exact ite_eq_right (not_le.mpr hlt)
  have hdet : M.det = ∏ j : Fin m, (P j).coeff j.val := by
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]
    simp [M, M₀]
  rw [hlin, analyticWronskian_linearCombination M hbase_cd, hdet]

private lemma trigWronskian_one_right_reduce (r : ℕ) (x : ℝ) :
    trigWronskian (r + 1) 1 x =
      ((∏ i : Fin r, (2 : ℝ) ^ i.val) * (2 : ℝ) ^ (r + 1)) *
        ODE.analyticWronskian
          (Fin.snoc (α := fun _ ↦ ℝ → ℝ)
            (fun i : Fin r ↦ fun t ↦ Real.sin t * (Real.cos t) ^ i.val)
            (fun t ↦ Real.sin t * (Real.cos t) ^ (r + 1))) x := by
  let P : Fin r → ℝ[X] := fun i ↦ Polynomial.Chebyshev.U ℝ (i.val : ℤ)
  let R : ℝ[X] := Polynomial.C ((2 : ℝ) ^ (r + 1)) * Polynomial.X ^ (r + 1)
  have hdeg : ∀ i : Fin r, (P i).natDegree ≤ i.val := fun i ↦
    (natDegree_chebyshevU_nat i.val).le
  have hlead : ∀ i : Fin r, (P i).coeff i.val ≠ 0 := fun i ↦ by
    rw [coeff_chebyshevU_nat_self]
    positivity
  have hQR : ∀ d, r ≤ d →
      (Polynomial.Chebyshev.U ℝ ((r + 1 : ℕ) : ℤ)).coeff d = R.coeff d := by
    intro d hd
    rcases eq_or_lt_of_le hd with rfl | hgt
    · rw [coeff_chebyshevU_nat_succ_self r]
      simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        show r ≠ r + 1 by omega, ↓reduceIte, mul_zero]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
      · rw [coeff_chebyshevU_nat_self (r + 1)]
        simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
      · have hU0 : (Polynomial.Chebyshev.U ℝ ((r + 1 : ℕ) : ℤ)).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_chebyshevU_nat (r + 1)).le hgt2)
        rw [hU0]
        simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hgt2.ne', ↓reduceIte,
          mul_zero]
  have hlast_cd : ContDiff ℝ ∞ (fun t ↦ Real.sin t * R.eval (Real.cos t)) :=
    Real.contDiff_sin.mul (contDiff_eval_poly Real.contDiff_cos R)
  have hlast_eq : (fun t ↦ Real.sin t * R.eval (Real.cos t)) =
      fun t ↦ (2 : ℝ) ^ (r + 1) * (Real.sin t * (Real.cos t) ^ (r + 1)) := by
    ext t
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [trigWronskian_def, trigWronskianFamily_succ_eq_sin_mul_chebyshevU r 1,
    analyticWronskian_snoc_mul_eval_poly_eq Real.contDiff_sin Real.contDiff_cos hdeg hlead hQR,
    analyticWronskian_snoc_mul_eval_poly_prefix (P := P) Real.contDiff_sin Real.contDiff_cos
      hlast_cd hdeg x,
    hlast_eq, analyticWronskian_snoc_const_mul]
  simp only [P, coeff_chebyshevU_nat_self]
  ring

/-! ### 2. Boundary Specialization $k = 1$ -/

/-- Single-step recursion for `W_{m + 1}^{(1)}(x)` when `1 ≤ m`:
`W_{m + 1}^{(1)}(x) = (-2)^m (m + 1) (m - 1)! sin^{m + 1}(x) W_m^{(1)}(x)`. -/
theorem trigWronskian_one_right_succ {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    trigWronskian (m + 1) 1 x =
      (-2 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) * ((m - 1).factorial : ℝ) *
        (Real.sin x) ^ (m + 1) * trigWronskian m 1 x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel]
  let P : Fin (r + 1) → ℝ[X] := fun i ↦ Polynomial.Chebyshev.U ℝ (i.val : ℤ)
  let R : ℝ[X] := Polynomial.C ((2 : ℝ) ^ (r + 2)) * Polynomial.X ^ (r + 2)
  have hdeg : ∀ i : Fin (r + 1), (P i).natDegree ≤ i.val := fun i ↦
    (natDegree_chebyshevU_nat i.val).le
  have hlead : ∀ i : Fin (r + 1), (P i).coeff i.val ≠ 0 := fun i ↦ by
    rw [coeff_chebyshevU_nat_self]
    positivity
  have hQR : ∀ d, r + 1 ≤ d →
      (Polynomial.Chebyshev.U ℝ ((r + 1 + 1 : ℕ) : ℤ)).coeff d = R.coeff d := by
    intro d hd
    rcases eq_or_lt_of_le hd with rfl | hgt
    · rw [coeff_chebyshevU_nat_succ_self (r + 1)]
      simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        show r + 1 ≠ r + 2 by omega, ↓reduceIte, mul_zero]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
      · rw [coeff_chebyshevU_nat_self (r + 2)]
        simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
      · have hU0 : (Polynomial.Chebyshev.U ℝ ((r + 1 + 1 : ℕ) : ℤ)).coeff d = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_chebyshevU_nat (r + 1 + 1)).le hgt2)
        rw [hU0]
        simp only [R, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hgt2.ne', ↓reduceIte,
          mul_zero]
  have hlast_cd : ContDiff ℝ ∞ (fun t ↦ Real.sin t * R.eval (Real.cos t)) :=
    Real.contDiff_sin.mul (contDiff_eval_poly Real.contDiff_cos R)
  have hlast_eq : (fun t ↦ Real.sin t * R.eval (Real.cos t)) =
      fun t ↦ (2 : ℝ) ^ (r + 2) * (Real.sin t * (Real.cos t) ^ (r + 2)) := by
    ext t
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [trigWronskian_def, trigWronskianFamily_succ_eq_sin_mul_chebyshevU (r + 1) 1,
    analyticWronskian_snoc_mul_eval_poly_eq Real.contDiff_sin Real.contDiff_cos hdeg hlead hQR,
    analyticWronskian_snoc_mul_eval_poly_prefix (P := P) Real.contDiff_sin Real.contDiff_cos
      hlast_cd hdeg x,
    hlast_eq, analyticWronskian_snoc_const_mul]
  let g : Fin (r + 1) → ℝ → ℝ := Fin.snoc (α := fun _ ↦ ℝ → ℝ)
    (fun i : Fin r ↦ fun t ↦ (Real.cos t) ^ (i.val + 1))
    (fun t ↦ (Real.cos t) ^ (r + 2))
  have hcons : Fin.snoc (α := fun _ ↦ ℝ → ℝ)
      (fun i : Fin (r + 1) ↦ fun t ↦ Real.sin t * (Real.cos t) ^ i.val)
      (fun t ↦ Real.sin t * (Real.cos t) ^ (r + 2)) =
      Fin.cons (α := fun _ ↦ ℝ → ℝ) Real.sin
        (fun k : Fin (r + 1) ↦ fun t ↦ Real.sin t * g k t) := by
    ext j t
    refine Fin.cases ?_ ?_ j
    · simp
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · simp [g]
      · intro i
        rw [Fin.cons_succ, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        simp [g]
  have hg_cd : ∀ k : Fin (r + 1), ContDiff ℝ ∞ (g k) := fun k ↦ by
    refine Fin.lastCases ?_ ?_ k
    · simpa [g] using Real.contDiff_cos.pow (r + 2)
    · intro i; simpa [g] using Real.contDiff_cos.pow (i.val + 1)
  rw [hcons, analyticWronskian_cons_mul_of_contDiff Real.contDiff_sin hg_cd]
  let coeff : Fin (r + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ)
    (fun i : Fin r ↦ -((i.val + 1 : ℕ) : ℝ)) (-((r + 2 : ℕ) : ℝ))
  let h_base : Fin (r + 1) → ℝ → ℝ := Fin.snoc (α := fun _ ↦ ℝ → ℝ)
    (fun i : Fin r ↦ fun t ↦ Real.sin t * (Real.cos t) ^ i.val)
    (fun t ↦ Real.sin t * (Real.cos t) ^ (r + 1))
  have hderiv_g : (fun k : Fin (r + 1) ↦ deriv (g k)) =
      fun k t ↦ coeff k * h_base k t := by
    ext k t
    refine Fin.lastCases ?_ ?_ k
    · simp only [g, coeff, h_base, Fin.snoc_last]
      rw [deriv_cos_pow_succ (r + 1), show r + 1 + 1 = r + 2 by omega]
    · intro i
      simp only [g, coeff, h_base, Fin.snoc_castSucc]
      rw [deriv_cos_pow_succ i.val]
  have hprod_coeff : (∏ k : Fin (r + 1), coeff k) =
      ((-1 : ℝ) ^ r * (r.factorial : ℝ)) * -((r + 2 : ℕ) : ℝ) := by
    rw [Fin.prod_univ_castSucc]
    simp only [coeff, Fin.snoc_castSucc, Fin.snoc_last, prod_fin_neg_succ_cast]
  have hprod_P : (∏ i : Fin (r + 1), (P i).coeff i.val) =
      (∏ i : Fin r, (2 : ℝ) ^ i.val) * (2 : ℝ) ^ r := by
    rw [Fin.prod_univ_castSucc]
    simp [P, coeff_chebyshevU_nat_self]
  rw [hderiv_g, analyticWronskian_mul_const_col, hprod_coeff, hprod_P,
    trigWronskian_one_right_reduce r x]
  have hpow2 : (∏ i : Fin r, (2 : ℝ) ^ i.val) * (2 : ℝ) ^ r * ((2 : ℝ) ^ (r + 2) *
      ((Real.sin x) ^ (r + 1 + 1) *
        (((-1 : ℝ) ^ r * (r.factorial : ℝ)) * -((r + 2 : ℕ) : ℝ) *
          ODE.analyticWronskian h_base x))) =
      (-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1) * ((r + 1 + 1 : ℕ) : ℝ) * (r.factorial : ℝ) *
        (Real.sin x) ^ (r + 1 + 1) *
        (((∏ i : Fin r, (2 : ℝ) ^ i.val) * (2 : ℝ) ^ (r + 1)) *
          ODE.analyticWronskian h_base x) := by
    have h2 : (2 : ℝ) ^ r * (2 : ℝ) ^ (r + 2) = (2 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [pow_succ (-1 : ℝ) r]
    linear_combination (∏ i : Fin r, (2 : ℝ) ^ i.val) * (Real.sin x) ^ (r + 1 + 1) *
      ((-1 : ℝ) ^ r * (r.factorial : ℝ)) * -((r + 2 : ℕ) : ℝ) *
      ODE.analyticWronskian h_base x * h2
  have hneg2 : (-2 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (r + 1) := by
    rw [← mul_pow]
    norm_num
  rw [hneg2]
  exact hpow2

/-- Closed-form evaluation of `W_n^{(1)}(x)` for all `n ≥ 1`:
`W_n^{(1)}(x) = (-2)^{n(n - 1)/2} (\sin x)^{n(n + 1)/2} G(n + 1) (2n \cos x)`. -/
theorem trigWronskian_one_right {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    trigWronskian n 1 x =
      (-2 : ℝ) ^ (n * (n - 1) / 2) * (Real.sin x) ^ (n * (n + 1) / 2) *
        Real.barnesG ((n : ℝ) + 1) * (2 * (n : ℝ) * Real.cos x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [trigWronskian_one_left]
    simp only [zero_add, Nat.sub_self, Nat.zero_div, pow_zero, one_mul, Nat.cast_one,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.barnesG_two, mul_one]
    rw [show ((2 : ℕ) : ℝ) * x = 2 * x by push_cast; ring, Real.sin_two_mul]
    ring
  | succ m ih =>
    rw [trigWronskian_one_right_succ (by omega : 1 ≤ m + 1) x, ih (by omega : 1 ≤ m + 1),
      Nat.add_sub_cancel, show m + 1 + 1 - 1 = m + 1 by omega,
      tri_succ_left (m + 1), tri_succ_right (m + 1), pow_add, pow_add,
      barnesG_nat_add_two_eq_factorial_mul (m + 1), Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

/-- Equality `W_n^{(1)}(x) = \widetilde{W}_n^{(1)}(x)` for all `n ≥ 1`. -/
theorem trigWronskian_one_right_eq_tilde {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    trigWronskian n 1 x = trigWronskianTilde n 1 x := by
  rw [trigWronskian_one_right hn, trigWronskianTilde_one_right]

/-! ### 3. Two-Step Recurrence Relation for $W_n^{(k)}(x)$ -/

/-- Two-step recurrence relation for `W_n^{(k)}(x)` for `n ≥ 2` and `k ≥ 0`:
`W_n^{(k + 2)}(x) = W_n^{(k)}(x) + (-2)^{n - 1} (n + k + 1) (n - 2)! (\sin x)^n
W_{n - 1}^{(k + 2)}(x)`. -/
theorem trigWronskian_add_two_right {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (x : ℝ) :
    trigWronskian n (k + 2) x =
      trigWronskian n k x +
        (-2 : ℝ) ^ (n - 1) * ((n + k + 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) *
          (Real.sin x) ^ n * trigWronskian (n - 1) (k + 2) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    show m + 2 + k + 1 = m + k + 3 by omega]
  let P_m : Fin (m + 1) → ℝ → ℝ :=
    fun j t ↦ Real.sin t * (Polynomial.Chebyshev.U ℝ (j.val : ℤ)).eval (Real.cos t)
  rw [trigWronskian_def, trigWronskianFamily_succ_eq_sin_mul_chebyshevU (m + 1) (k + 2)]
  have hcheb : (fun t ↦ Real.sin t *
      (Polynomial.Chebyshev.U ℝ ((m + 1 + (k + 2) : ℕ) : ℤ)).eval (Real.cos t)) =
      fun t ↦ (-1 : ℝ) * (Real.sin t *
          (Polynomial.Chebyshev.U ℝ ((m + 1 + k : ℕ) : ℤ)).eval (Real.cos t)) +
        (2 * Real.cos t) * (Real.sin t *
          (Polynomial.Chebyshev.U ℝ ((m + k + 2 : ℕ) : ℤ)).eval (Real.cos t)) := by
    ext t
    have hrec := congrArg (Polynomial.eval (Real.cos t))
      (Polynomial.Chebyshev.U_add_two ℝ ((m + k + 1 : ℕ) : ℤ))
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X] at hrec
    have hz1 : ((m + k + 1 : ℕ) : ℤ) + 2 = ((m + 1 + (k + 2) : ℕ) : ℤ) := by push_cast; ring
    have hz2 : ((m + k + 1 : ℕ) : ℤ) + 1 = ((m + k + 2 : ℕ) : ℤ) := by push_cast; ring
    have hz3 : ((m + k + 1 : ℕ) : ℤ) = ((m + 1 + k : ℕ) : ℤ) := by push_cast; ring
    rw [hz1, hz2, hz3] at hrec
    rw [hrec]
    ring
  have hf1_cd : ContDiff ℝ ∞
      (fun t ↦ (-1 : ℝ) * (Real.sin t *
        (Polynomial.Chebyshev.U ℝ ((m + 1 + k : ℕ) : ℤ)).eval (Real.cos t))) :=
    contDiff_const.mul (Real.contDiff_sin.mul (contDiff_eval_poly Real.contDiff_cos _))
  have hf2_cd : ContDiff ℝ ∞
      (fun t ↦ (2 * Real.cos t) * (Real.sin t *
        (Polynomial.Chebyshev.U ℝ ((m + k + 2 : ℕ) : ℤ)).eval (Real.cos t))) :=
    (contDiff_const.mul Real.contDiff_cos).mul
      (Real.contDiff_sin.mul (contDiff_eval_poly Real.contDiff_cos _))
  change ODE.analyticWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ) P_m _) x = _
  rw [hcheb, analyticWronskian_snoc_add (hf1_cd.contDiffAt.of_le (by simp))
    (hf2_cd.contDiffAt.of_le (by simp)), analyticWronskian_snoc_const_mul]
  have hW_k : ODE.analyticWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ) P_m
      (fun t ↦ Real.sin t *
        (Polynomial.Chebyshev.U ℝ ((m + 1 + k : ℕ) : ℤ)).eval (Real.cos t))) x =
      trigWronskian (m + 2) k x := by
    rw [trigWronskian_def, trigWronskianFamily_succ_eq_sin_mul_chebyshevU (m + 1) k]
  rw [hW_k]
  have htrig : (fun t ↦ (2 * Real.cos t) * (Real.sin t *
      (Polynomial.Chebyshev.U ℝ ((m + k + 2 : ℕ) : ℤ)).eval (Real.cos t))) =
      fun t ↦ (2 : ℝ) * (Real.sin t *
          (Polynomial.Chebyshev.U ℝ ((m + 1 + k : ℕ) : ℤ)).eval (Real.cos t)) +
        (2 : ℝ) * (Real.sin t * Real.cos (((m + k + 3 : ℕ) : ℝ) * t)) := by
    ext t
    rw [← sin_succ_mul_eq_sin_mul_eval_chebyshevU (m + k + 2) t,
      ← sin_succ_mul_eq_sin_mul_eval_chebyshevU (m + 1 + k) t]
    have hsub : Real.sin (((m + 1 + k + 1 : ℕ) : ℝ) * t) =
        Real.sin (((m + k + 3 : ℕ) : ℝ) * t) * Real.cos t -
          Real.cos (((m + k + 3 : ℕ) : ℝ) * t) * Real.sin t := by
      have harg : ((m + 1 + k + 1 : ℕ) : ℝ) * t = ((m + k + 3 : ℕ) : ℝ) * t - t := by
        push_cast; ring
      rw [harg, Real.sin_sub]
    rw [hsub]
    ring
  have hg1_cd : ContDiff ℝ ∞
      (fun t ↦ (2 : ℝ) * (Real.sin t *
        (Polynomial.Chebyshev.U ℝ ((m + 1 + k : ℕ) : ℤ)).eval (Real.cos t))) :=
    contDiff_const.mul (Real.contDiff_sin.mul (contDiff_eval_poly Real.contDiff_cos _))
  have hg2_cd : ContDiff ℝ ∞
      (fun t ↦ (2 : ℝ) * (Real.sin t * Real.cos (((m + k + 3 : ℕ) : ℝ) * t))) :=
    contDiff_const.mul
      (Real.contDiff_sin.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  rw [htrig, analyticWronskian_snoc_add (hg1_cd.contDiffAt.of_le (by simp))
    (hg2_cd.contDiffAt.of_le (by simp)), analyticWronskian_snoc_const_mul,
    analyticWronskian_snoc_const_mul, hW_k]
  let g : Fin (m + 1) → ℝ → ℝ := Fin.snoc (α := fun _ ↦ ℝ → ℝ)
    (fun i : Fin m ↦ fun t ↦ (Polynomial.Chebyshev.U ℝ ((i.val + 1 : ℕ) : ℤ)).eval (Real.cos t))
    (fun t ↦ Real.cos (((m + k + 3 : ℕ) : ℝ) * t))
  have hcons : Fin.snoc (α := fun _ ↦ ℝ → ℝ) P_m
      (fun t ↦ Real.sin t * Real.cos (((m + k + 3 : ℕ) : ℝ) * t)) =
      Fin.cons (α := fun _ ↦ ℝ → ℝ) Real.sin
        (fun r : Fin (m + 1) ↦ fun t ↦ Real.sin t * g r t) := by
    ext j t
    refine Fin.cases ?_ ?_ j
    · simp [P_m]
    · intro r
      refine Fin.lastCases ?_ ?_ r
      · simp [g]
      · intro i
        rw [Fin.cons_succ, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        simp [P_m, g]
  have hg_cd : ∀ r : Fin (m + 1), ContDiff ℝ ∞ (g r) := fun r ↦ by
    refine Fin.lastCases ?_ ?_ r
    · dsimp only [g]
      rw [Fin.snoc_last]
      exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    · intro i
      dsimp only [g]
      rw [Fin.snoc_castSucc]
      exact contDiff_eval_poly Real.contDiff_cos _
  rw [hcons, analyticWronskian_cons_mul_of_contDiff Real.contDiff_sin hg_cd]
  let coeff : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ)
    (fun _ : Fin m ↦ (-1 : ℝ)) (-((m + k + 3 : ℕ) : ℝ))
  let h_mid : Fin (m + 1) → ℝ → ℝ := Fin.snoc (α := fun _ ↦ ℝ → ℝ)
    (fun i : Fin m ↦ fun t ↦ Real.sin t *
      ((Polynomial.Chebyshev.U ℝ ((i.val + 1 : ℕ) : ℤ)).derivative).eval (Real.cos t))
    (fun t ↦ Real.sin (((m + k + 3 : ℕ) : ℝ) * t))
  have hderiv_g : (fun r : Fin (m + 1) ↦ deriv (g r)) =
      fun r t ↦ coeff r * h_mid r t := by
    ext r t
    refine Fin.lastCases ?_ ?_ r
    · simp only [g, coeff, h_mid, Fin.snoc_last]
      rw [deriv_cos_nat_mul (m + k + 3)]
    · intro i
      simp only [g, coeff, h_mid, Fin.snoc_castSucc]
      rw [deriv_eval_poly_cos]
  have hprod_coeff : (∏ r : Fin (m + 1), coeff r) = (-1 : ℝ) ^ m * -((m + k + 3 : ℕ) : ℝ) := by
    rw [Fin.prod_univ_castSucc]
    simp [coeff]
  rw [hderiv_g, analyticWronskian_mul_const_col, hprod_coeff]
  let dU : Fin m → ℝ[X] := fun i ↦ (Polynomial.Chebyshev.U ℝ ((i.val + 1 : ℕ) : ℤ)).derivative
  have hdU_deg : ∀ i : Fin m, (dU i).natDegree ≤ i.val := fun i ↦ by
    have h1 := Polynomial.natDegree_derivative_le (Polynomial.Chebyshev.U ℝ ((i.val + 1 : ℕ) : ℤ))
    rw [natDegree_chebyshevU_nat (i.val + 1), Nat.add_sub_cancel] at h1
    exact h1
  have hdU_coeff : ∀ i : Fin m, (dU i).coeff i.val =
      ((i.val + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (i.val + 1) := fun i ↦ by
    simp only [dU, Polynomial.coeff_derivative, coeff_chebyshevU_nat_self]
    push_cast
    ring
  let Um : Fin m → ℝ[X] := fun i ↦ Polynomial.Chebyshev.U ℝ (i.val : ℤ)
  have hUm_deg : ∀ i : Fin m, (Um i).natDegree ≤ i.val := fun i ↦
    (natDegree_chebyshevU_nat i.val).le
  have hlast_cd : ContDiff ℝ ∞ (fun t ↦ Real.sin (((m + k + 3 : ℕ) : ℝ) * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hmid_eq := analyticWronskian_snoc_mul_eval_poly_prefix (P := dU)
    Real.contDiff_sin Real.contDiff_cos hlast_cd hdU_deg x
  have hW_sub : trigWronskian (m + 1) (k + 2) x =
      (∏ i : Fin m, (2 : ℝ) ^ i.val) *
        ODE.analyticWronskian (Fin.snoc (α := fun _ ↦ ℝ → ℝ)
          (fun i : Fin m ↦ fun t ↦ Real.sin t * (Real.cos t) ^ i.val)
          (fun t ↦ Real.sin (((m + k + 3 : ℕ) : ℝ) * t))) x := by
    rw [trigWronskian_def, trigWronskianFamily_succ_eq_snoc]
    have hfam : Fin.snoc (α := fun _ ↦ ℝ → ℝ)
        (fun i : Fin m ↦ fun t ↦ Real.sin (((i.val + 1 : ℕ) : ℝ) * t))
        (fun t ↦ Real.sin (((m + 1 + (k + 2) : ℕ) : ℝ) * t)) =
        Fin.snoc (α := fun _ ↦ ℝ → ℝ)
          (fun i : Fin m ↦ fun t ↦ Real.sin t * (Um i).eval (Real.cos t))
          (fun t ↦ Real.sin (((m + k + 3 : ℕ) : ℝ) * t)) := by
      ext j t
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last]
        rw [show m + 1 + (k + 2) = m + k + 3 by omega]
      · intro i
        simp only [Fin.snoc_castSucc, Um]
        exact sin_succ_mul_eq_sin_mul_eval_chebyshevU i.val t
    rw [hfam, analyticWronskian_snoc_mul_eval_poly_prefix (P := Um)
      Real.contDiff_sin Real.contDiff_cos hlast_cd hUm_deg x]
    simp [Um, coeff_chebyshevU_nat_self]
  have hprod_dU : (∏ i : Fin m, (dU i).coeff i.val) =
      (m.factorial : ℝ) * (2 : ℝ) ^ m * (∏ i : Fin m, (2 : ℝ) ^ i.val) := by
    simp_rw [hdU_coeff, Finset.prod_mul_distrib, prod_fin_succ_cast, pow_succ,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  change -1 * trigWronskian (m + 2) k x + (2 * trigWronskian (m + 2) k x +
    2 * ((Real.sin x) ^ (m + 2) * ((-1 : ℝ) ^ m * -((m + k + 3 : ℕ) : ℝ) *
      ODE.analyticWronskian h_mid x))) = _
  rw [hmid_eq, hprod_dU, hW_sub]
  have hneg2 : (-2 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
    rw [← mul_pow]
    norm_num
  rw [hneg2, pow_succ (-1 : ℝ) m, pow_succ (2 : ℝ) m]
  ring

/-! ### 4. Gegenbauer Parameter-Shift Identity and Matching Recurrence -/

private lemma gegenbauer_shift_core {K : Type*} [Field K] [CharZero K] (lam : K) (k : ℕ)
    (hA1 : Polynomial.C (((k + 1 : ℕ) : K) + lam) * Polynomial.gegenbauerPoly K lam (k + 1) =
      Polynomial.C lam * (Polynomial.gegenbauerPoly K (lam + 1) (k + 1) -
        if k + 1 < 2 then 0 else Polynomial.gegenbauerPoly K (lam + 1) (k + 1 - 2)))
    (hB0 : Polynomial.C ((k : K) + 2 * lam) * Polynomial.gegenbauerPoly K lam k =
      Polynomial.C (2 * lam) * (Polynomial.gegenbauerPoly K (lam + 1) k -
        if k = 0 then 0 else Polynomial.X * Polynomial.gegenbauerPoly K (lam + 1) (k - 1))) :
    Polynomial.C ((k : K) + 2) * Polynomial.gegenbauerPoly K lam (k + 2) =
      Polynomial.C (2 * lam) *
        (Polynomial.X * Polynomial.gegenbauerPoly K (lam + 1) (k + 1) -
          Polynomial.gegenbauerPoly K (lam + 1) k) := by
  have hrec := Polynomial.gegenbauerPoly_recurrence K lam k
  rw [Polynomial.smul_eq_C_mul] at hrec
  have hstep : Polynomial.C (2 * ((k : K) + 1 + lam)) * Polynomial.X *
      Polynomial.gegenbauerPoly K lam (k + 1) =
      Polynomial.C 2 * Polynomial.X *
        (Polynomial.C (((k + 1 : ℕ) : K) + lam) * Polynomial.gegenbauerPoly K lam (k + 1)) := by
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]
    ring
  rw [hrec, hstep, hA1, hB0]
  rcases k with _ | k'
  · simp only [Nat.zero_add, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
      Polynomial.gegenbauerPoly_zero, map_mul, map_ofNat]
    ring
  · simp only [show ¬(k' + 1 + 1 < 2) by omega, ↓reduceIte,
      show k' + 1 + 1 - 2 = k' by omega, Nat.succ_ne_zero,
      show k' + 1 - 1 = k' by omega, map_mul, map_ofNat]
    ring

private lemma gegenbauer_shift_pair {K : Type*} [Field K] [CharZero K] (lam : K) (n : ℕ) :
    (Polynomial.C ((n : K) + lam) * Polynomial.gegenbauerPoly K lam n =
      Polynomial.C lam * (Polynomial.gegenbauerPoly K (lam + 1) n -
        if n < 2 then 0 else Polynomial.gegenbauerPoly K (lam + 1) (n - 2))) ∧
    (Polynomial.C ((n : K) + 2 * lam) * Polynomial.gegenbauerPoly K lam n =
      Polynomial.C (2 * lam) * (Polynomial.gegenbauerPoly K (lam + 1) n -
        if n = 0 then 0 else Polynomial.X * Polynomial.gegenbauerPoly K (lam + 1) (n - 1))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => constructor <;> simp
    | 1 =>
      constructor
      · simp only [Nat.cast_one, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
          Polynomial.gegenbauerPoly_one, map_add, map_mul, map_ofNat, map_one]
        ring
      · simp only [Nat.cast_one, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self,
          Polynomial.gegenbauerPoly_one, Polynomial.gegenbauerPoly_zero, mul_one, map_add,
          map_mul, map_ofNat, map_one]
        ring
    | k + 2 =>
      have hn2 : (Polynomial.C ((k : K) + 2) : K[X]) ≠ 0 := by
        rw [Ne, Polynomial.C_eq_zero]
        exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hrec1 := Polynomial.gegenbauerPoly_recurrence K (lam + 1) k
      rw [Polynomial.smul_eq_C_mul] at hrec1
      have hcore := gegenbauer_shift_core lam k (ih (k + 1) (by omega)).1 (ih k (by omega)).2
      constructor
      · simp only [show ¬(k + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel,
          show ((k + 2 : ℕ) : K) + lam = (k : K) + 2 + lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : Polynomial.C ((k : K) + 2) *
            (Polynomial.gegenbauerPoly K (lam + 1) (k + 2) -
              Polynomial.gegenbauerPoly K (lam + 1) k) =
            Polynomial.C (2 * ((k : K) + 2 + lam)) *
              (Polynomial.X * Polynomial.gegenbauerPoly K (lam + 1) (k + 1) -
                Polynomial.gegenbauerPoly K (lam + 1) k) := by
          rw [mul_sub, hrec1]
          simp only [map_mul, map_add, map_ofNat, map_one]
          ring
        simp only [map_mul, map_add, map_ofNat] at hcore hdiff ⊢
        linear_combination (Polynomial.C (k : K) + 2 + Polynomial.C lam) * hcore -
          Polynomial.C lam * hdiff
      · simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
          show ((k + 2 : ℕ) : K) + 2 * lam = (k : K) + 2 + 2 * lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : Polynomial.C ((k : K) + 2) *
            (Polynomial.gegenbauerPoly K (lam + 1) (k + 2) -
              Polynomial.X * Polynomial.gegenbauerPoly K (lam + 1) (k + 1)) =
            Polynomial.C ((k : K) + 2 + 2 * lam) *
              (Polynomial.X * Polynomial.gegenbauerPoly K (lam + 1) (k + 1) -
                Polynomial.gegenbauerPoly K (lam + 1) k) := by
          rw [mul_sub, hrec1]
          simp only [map_mul, map_add, map_ofNat, map_one]
          ring
        linear_combination Polynomial.C ((k : K) + 2 + 2 * lam) * hcore -
          Polynomial.C (2 * lam) * hdiff

/-- Adjacent-parameter shift identity for Gegenbauer polynomials:
`2 (λ + k) C_k^{(λ)} = 2 λ (C_k^{(λ + 1)} - C_{k - 2}^{(λ + 1)})`. -/
theorem gegenbauerPoly_shift_recurrence (K : Type*) [Field K] [CharZero K] (lam : K) (k : ℕ) :
    ((2 : K) * (lam + (k : K))) • Polynomial.gegenbauerPoly K lam k =
      ((2 : K) * lam) • (Polynomial.gegenbauerPoly K (lam + 1) k -
        (match k with | 0 | 1 => 0 | k' + 2 => Polynomial.gegenbauerPoly K (lam + 1) k')) := by
  have h1 := (gegenbauer_shift_pair lam k).1
  rw [add_comm (k : K) lam] at h1
  have h2 := congrArg (fun p : K[X] ↦ Polynomial.C (2 : K) * p) h1
  rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul] at h2
  have h3 : ((2 : K) * (lam + (k : K))) • Polynomial.gegenbauerPoly K lam k =
      ((2 : K) * lam) • (Polynomial.gegenbauerPoly K (lam + 1) k -
        if k < 2 then 0 else Polynomial.gegenbauerPoly K (lam + 1) (k - 2)) := by
    simpa only [Polynomial.smul_eq_C_mul] using h2
  rcases k with _ | _ | k'
  · simpa only [show (0 : ℕ) < 2 by omega, ↓reduceIte] using h3
  · simpa only [show (1 : ℕ) < 2 by omega, ↓reduceIte] using h3
  · simpa only [show ¬(k' + 1 + 1 < 2) by omega, ↓reduceIte,
      show k' + 1 + 1 - 2 = k' by omega] using h3

/-- Pointwise two-step recurrence for `C_k^{(n)}(u)` when `n ≥ 2`:
`C_{k + 2}^{(n)}(u) = C_k^{(n)}(u) + ((n + k + 1) / (n - 1)) C_{k + 2}^{(n - 1)}(u)`. -/
theorem eval_gegenbauerPoly_add_two_sub_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (u : ℝ) :
    (Polynomial.gegenbauerPoly ℝ (n : ℝ) (k + 2)).eval u =
      (Polynomial.gegenbauerPoly ℝ (n : ℝ) k).eval u +
        (((n + k + 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
          (Polynomial.gegenbauerPoly ℝ ((n - 1 : ℕ) : ℝ) (k + 2)).eval u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + k + 1 = m + k + 3 by omega]
  have hshift := congrArg (Polynomial.eval u)
    (gegenbauerPoly_shift_recurrence ℝ ((m + 1 : ℕ) : ℝ) (k + 2))
  simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_sub] at hshift
  have hlam : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  have hnum : ((m + 1 : ℕ) : ℝ) + ((k + 2 : ℕ) : ℝ) = ((m + k + 3 : ℕ) : ℝ) := by
    push_cast; ring
  have hden : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hlam, hnum] at hshift
  field_simp [hden] at hshift ⊢
  linarith

/-- Matching two-step recurrence for `\widetilde{W}_n^{(k)}(x)` for `n ≥ 2` and `k ≥ 0`. -/
theorem trigWronskianTilde_add_two_right {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (x : ℝ) :
    trigWronskianTilde n (k + 2) x =
      trigWronskianTilde n k x +
        (-2 : ℝ) ^ (n - 1) * ((n + k + 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) *
          (Real.sin x) ^ n * trigWronskianTilde (n - 1) (k + 2) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    show m + 2 + k + 1 = m + k + 3 by omega]
  rw [trigWronskianTilde_def, trigWronskianTilde_def, trigWronskianTilde_def,
    eval_gegenbauerPoly_add_two_sub_eq (by omega : 2 ≤ m + 2) k (Real.cos x),
    show m + 2 - 1 = m + 1 by omega, show m + 2 + k + 1 = m + k + 3 by omega,
    tri_succ_left (m + 1), tri_succ_right (m + 1),
    pow_add (-2 : ℝ) (m + 1), pow_add (Real.sin x) (m + 2),
    barnesG_nat_add_two_eq_factorial_mul (m + 1)]
  have hfac : ((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_left₀ _ hne]
  have hG_div : ((m + 1).factorial : ℝ) * Real.barnesG (((m + 1 : ℕ) : ℝ) + 1) *
      (((m + k + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
      ((m + k + 3 : ℕ) : ℝ) * (m.factorial : ℝ) * Real.barnesG (((m + 1 : ℕ) : ℝ) + 1) := by
    calc ((m + 1).factorial : ℝ) * Real.barnesG (((m + 1 : ℕ) : ℝ) + 1) *
          (((m + k + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))
        = ((m + k + 3 : ℕ) : ℝ) * (((m + 1).factorial : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            Real.barnesG (((m + 1 : ℕ) : ℝ) + 1) := by ring
      _ = ((m + k + 3 : ℕ) : ℝ) * (m.factorial : ℝ) *
            Real.barnesG (((m + 1 : ℕ) : ℝ) + 1) := by rw [hfac]
  calc (-2 : ℝ) ^ (m + 1) * (-2 : ℝ) ^ ((m + 1) * (m + 1 - 1) / 2) *
        ((Real.sin x) ^ (m + 2) * (Real.sin x) ^ ((m + 1) * (m + 2) / 2)) *
        (((m + 1).factorial : ℝ) * Real.barnesG (((m + 1 : ℕ) : ℝ) + 1)) *
        ((Polynomial.gegenbauerPoly ℝ ((m + 2 : ℕ) : ℝ) k).eval (Real.cos x) +
          ((m + k + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) *
            (Polynomial.gegenbauerPoly ℝ ((m + 1 : ℕ) : ℝ) (k + 2)).eval (Real.cos x))
      = (-2 : ℝ) ^ (m + 1) * (-2 : ℝ) ^ ((m + 1) * (m + 1 - 1) / 2) *
          ((Real.sin x) ^ (m + 2) * (Real.sin x) ^ ((m + 1) * (m + 2) / 2)) *
          (((m + 1).factorial : ℝ) * Real.barnesG (((m + 1 : ℕ) : ℝ) + 1)) *
          (Polynomial.gegenbauerPoly ℝ ((m + 2 : ℕ) : ℝ) k).eval (Real.cos x) +
        (-2 : ℝ) ^ (m + 1) * (Real.sin x) ^ (m + 2) *
          (((m + 1).factorial : ℝ) * Real.barnesG (((m + 1 : ℕ) : ℝ) + 1) *
            (((m + k + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) *
          ((-2 : ℝ) ^ ((m + 1) * (m + 1 - 1) / 2) * (Real.sin x) ^ ((m + 1) * (m + 2) / 2) *
            (Polynomial.gegenbauerPoly ℝ ((m + 1 : ℕ) : ℝ) (k + 2)).eval (Real.cos x)) := by
        ring
    _ = _ := by
        rw [hG_div]
        ring

/-! ### 5. Main Theorem: Closed-Form Evaluation of $W_n^{(k)}(x)$ -/

/-- Agreement `W_n^{(k)}(x) = \widetilde{W}_n^{(k)}(x)` for all `n ≥ 1`, `k ≥ 0`, and `x : ℝ`. -/
theorem trigWronskian_eq_tilde {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : ℝ) :
    trigWronskian n k x = trigWronskianTilde n k x := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    rcases k with _ | _ | k'
    · exact trigWronskian_zero_k_eq_tilde hn x
    · exact trigWronskian_one_right_eq_tilde hn x
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      induction m with
      | zero =>
        rw [zero_add, trigWronskian_one_left, trigWronskianTilde_one_left]
      | succ m ihn =>
        rw [trigWronskian_add_two_right (by omega : 2 ≤ m + 2) k' x,
          trigWronskianTilde_add_two_right (by omega : 2 ≤ m + 2) k' x,
          ih k' (by omega) (by omega : 1 ≤ m + 2),
          show m + 2 - 1 = m + 1 by omega, ihn (by omega : 1 ≤ m + 1)]

/-- Closed-form evaluation of the trigonometric Wronskian determinant for all `n ≥ 1` and `k ≥ 0`:
`W_n^{(k)}(x) = (-2)^{n(n - 1)/2} (\sin x)^{n(n + 1)/2} G(n + 1) C_k^{(n)}(\cos x)`. -/
theorem trigWronskian_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (x : ℝ) :
    trigWronskian n k x =
      (-2 : ℝ) ^ (n * (n - 1) / 2) * (Real.sin x) ^ (n * (n + 1) / 2) *
        Real.barnesG ((n : ℝ) + 1) * (Polynomial.gegenbauerPoly ℝ (n : ℝ) k).eval (Real.cos x) := by
  rw [trigWronskian_eq_tilde hn k x, trigWronskianTilde_def]

/-- Intended-domain evaluation witness at `(n, k, x) = (3, 2, π / 4)`, confirming nonvanishing and
agreement between `trigWronskian` and `trigWronskianTilde`. -/
theorem trigWronskian_eval_three_two :
    trigWronskian 3 2 (Real.pi / 4) ≠ 0 ∧
      trigWronskian 3 2 (Real.pi / 4) = trigWronskianTilde 3 2 (Real.pi / 4) := by
  refine ⟨?_, trigWronskian_eq_tilde (by omega) 2 (Real.pi / 4)⟩
  rw [trigWronskian_eq (by omega) 2 (Real.pi / 4),
    Polynomial.gegenbauerPoly_add_two, Polynomial.gegenbauerPoly_one,
    Polynomial.gegenbauerPoly_zero]
  simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd,
    show (3 : ℝ) + 1 = 4 by norm_num, Real.barnesG_four, Real.sin_pi_div_four,
    Real.cos_pi_div_four, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  norm_num
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show 4 * (Real.sqrt 2 / 2) * (6 * (Real.sqrt 2 / 2)) - 3 = 6 * Real.sqrt 2 ^ 2 - 3 by ring,
    hsq]
  norm_num

end Papers.arxiv_2501_11092
