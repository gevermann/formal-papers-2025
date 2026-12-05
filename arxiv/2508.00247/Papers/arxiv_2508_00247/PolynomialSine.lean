module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Gleyzer, Hanh Nguyen, Dinesh P.
   Ramakrishnan, Eric A. F. Reinhardt, "Sinusoidal Approximation Theorem for Kolmogorov-Arnold
   Networks", arXiv:2508.00247 (v1), https://arxiv.org/abs/2508.00247. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2508_00247.TaylorSine
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Bernstein Weierstrass Approximation, Polynomial Representation, and 1D Sinusoidal Approximation

This module formalizes Lemma 3 (Weierstrass approximation via Bernstein polynomials), Lemma 4
(exact representation of degree-$\le N$ polynomials as linear combinations of sinusoidal Taylor
polynomials $T_N(\omega_k, \alpha_k, x)$), and Theorem 1 (the one-dimensional Sinusoidal Universal
Approximation Theorem on $[0, 1]$ with linearly spaced phases $\frac{k\alpha}{N+1}$) from Section 2
of `arXiv:2508.00247v1`.

## Main declarations

* `Papers.arxiv_2508_00247.bernsteinPoly`: the explicit degree-$N$ Bernstein polynomial
  $B_N(f, x) = \sum_{l=0}^N f(l/N) \binom{N}{l} x^l (1-x)^{N-l}$.
* `Papers.arxiv_2508_00247.exists_sSup_abs_sub_bernsteinPoly_lt`: uniform convergence of
  Bernstein polynomials on $[0, 1]$.
* `Papers.arxiv_2508_00247.sineVandermondeMatrix`: the $(N+1) \times (N+1)$ matrix
  $M_{l, k} = \omega_k^l \sin(\alpha_k + l\pi/2)$ from the proof of `\label{lem:04}`.
* `Papers.arxiv_2508_00247.exists_det_sineVandermondeMatrix_ne_zero`: existence of frequencies
  $\omega_k \in (0, 2\pi]$ making `sineVandermondeMatrix` invertible.
* `Papers.arxiv_2508_00247.exists_eq_sum_sinTaylorPoly`,
  `Papers.arxiv_2508_00247.exists_polynomial_eq_sum_sinTaylorPoly`: exact polynomial
  representation via sinusoidal Taylor polynomials.
* `Papers.arxiv_2508_00247.exists_sinusoidal_approx_unitInterval`,
  `Papers.arxiv_2508_00247.exists_sinusoidal_approx_unitInterval_forall`: the 1D Sinusoidal
  Universal Approximation Theorem on $[0, 1]$.

## Source correspondence

* `\label{eq:003}` (`sinusoidal_approximation.tex:228`): `bernsteinPoly`
* `\label{lem:03}` (`sinusoidal_approximation.tex:222`): `exists_sSup_abs_sub_bernsteinPoly_lt`
* `\label{eq:004}`, `\label{lem:04}` (`sinusoidal_approximation.tex:234–267`):
  `sineVandermondeMatrix`, `exists_det_sineVandermondeMatrix_ne_zero`,
  `exists_eq_sum_sinTaylorPoly`, `exists_polynomial_eq_sum_sinTaylorPoly`
* `\label{eq:006}`, `\label{thm:05}` (`sinusoidal_approximation.tex:154–159, 269–288`):
  `exists_sinusoidal_approx_unitInterval`, `exists_sinusoidal_approx_unitInterval_forall`

## Formalization Notes

* In the proof of `\label{thm:05}` (`sinusoidal_approximation.tex:280`), the linearly spaced phases
  are $\alpha_k = \frac{k\alpha}{N+1}$ for $0 \le k \le N$, so $\alpha_0 = 0$ sits at the left
  boundary of $(0, \pi/2)$ while $\alpha_k \in (0, \pi/2)$ for $1 \le k \le N$. For every $N \ge 1$,
  the matrix $M$ in `\label{lem:04}` remains invertible with $\alpha_0 = 0$ and $\alpha_k \in
  (0, \pi/2)$ for $1 \le k \le N$, and scaling frequencies $\omega_k = h t_k \in [0, 2\pi]$ as
  $h \to 0^+$ makes the Taylor remainder $O(h^{-N} \cdot h^{N+1}) = O(h) < \epsilon / 2$, so the
  statement of `\label{thm:05}` holds without change.
-/

public section

namespace Papers.arxiv_2508_00247

open Filter Matrix Polynomial Set
open scoped Topology Nat unitInterval

/-! ### Lemma 3: Weierstrass Approximation via Bernstein Polynomials -/

/-- The degree-$N$ Bernstein polynomial of $f : \mathbb{R} \to \mathbb{R}$,
$$B_N(f, x) = \sum_{l=0}^N f\left(\frac{l}{N}\right) \binom{N}{l} x^l (1 - x)^{N - l}.$$ -/
noncomputable def bernsteinPoly (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (N + 1),
    f ((l : ℝ) / (N : ℝ)) * (N.choose l : ℝ) * x ^ l * (1 - x) ^ (N - l)

lemma bernsteinPoly_def (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinPoly N f x =
      ∑ l ∈ Finset.range (N + 1),
        f ((l : ℝ) / (N : ℝ)) * (N.choose l : ℝ) * x ^ l * (1 - x) ^ (N - l) := by
  rfl

/-- The Bernstein polynomial of $f : \mathbb{R} \to \mathbb{R}$ as an algebraic polynomial in
$\mathbb{R}[X]$. -/
noncomputable def bernsteinRealPolynomial (N : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  ∑ l ∈ Finset.range (N + 1), C (f ((l : ℝ) / (N : ℝ))) * bernsteinPolynomial ℝ N l

@[simp]
lemma eval_bernsteinRealPolynomial (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (bernsteinRealPolynomial N f).eval x = bernsteinPoly N f x := by
  simp only [bernsteinRealPolynomial, bernsteinPoly, eval_finsetSum, eval_mul, eval_C,
    bernsteinPolynomial, eval_pow, eval_X, eval_sub, eval_one, eval_natCast]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma natDegree_bernsteinPolynomial_le (N l : ℕ) (hl : l ≤ N) :
    (bernsteinPolynomial ℝ N l).natDegree ≤ N := by
  rw [bernsteinPolynomial]
  refine (natDegree_mul_le.trans ?_).trans (by omega : l + (N - l) ≤ N)
  refine add_le_add ?_ ?_
  · refine natDegree_mul_le.trans ?_
    simp
  · refine natDegree_pow_le.trans ?_
    have h1 : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (natDegree_add_le 1 (-X)).trans ?_
      simp
    exact mul_le_of_le_one_right (Nat.zero_le (N - l)) h1

/-- Degree bound for `bernsteinRealPolynomial N f`. -/
lemma natDegree_bernsteinRealPolynomial_le (N : ℕ) (f : ℝ → ℝ) :
    (bernsteinRealPolynomial N f).natDegree ≤ N := by
  rw [bernsteinRealPolynomial]
  refine natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
  rw [Finset.mem_range_succ_iff] at hl
  refine (natDegree_C_mul_le _ _).trans (natDegree_bernsteinPolynomial_le N l hl)

/-- Expansion of `bernsteinPoly N f x` in the monomial basis $\sum_{l=0}^N b_l x^l$. -/
theorem bernsteinPoly_eq_sum_monomial (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bernsteinPoly N f x =
      ∑ l ∈ Finset.range (N + 1), (bernsteinRealPolynomial N f).coeff l * x ^ l := by
  rw [← eval_bernsteinRealPolynomial,
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_bernsteinRealPolynomial_le N f))]

private lemma bernsteinPoly_eq_bernsteinApproximation (N : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (x : I) :
    bernsteinPoly N f (x : ℝ) =
      bernsteinApproximation N ⟨(Icc (0 : ℝ) 1).domRestrict f, hf.domRestrict⟩ x := by
  rw [bernsteinApproximation.apply, bernsteinPoly, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernstein_apply, smul_eq_mul]
  change f ((k : ℝ) / (N : ℝ)) * (N.choose (k : ℕ) : ℝ) * (x : ℝ) ^ (k : ℕ) *
      (1 - (x : ℝ)) ^ (N - (k : ℕ)) =
    (N.choose (k : ℕ) : ℝ) * (x : ℝ) ^ (k : ℕ) * (1 - (x : ℝ)) ^ (N - (k : ℕ)) *
      f ((k : ℝ) / (N : ℝ))
  ring

/-- Uniform convergence of Bernstein polynomials $B_N(f, x)$ to any continuous function $f$ on
$[0, 1]$: for any $\epsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $N > N_0$,
$$\sup_{0 \le x \le 1} \left|f(x) - B_N(f, x)\right| < \epsilon.$$ -/
theorem exists_sSup_abs_sub_bernsteinPoly_lt {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N > N₀,
      sSup ((fun x ↦ |f x - bernsteinPoly N f x|) '' Icc (0 : ℝ) 1) < ε := by
  let fI : C(I, ℝ) := ⟨(Icc (0 : ℝ) 1).domRestrict f, hf.domRestrict⟩
  have h_unif := bernsteinApproximation_uniform fI
  rw [Metric.tendsto_atTop] at h_unif
  obtain ⟨N₀, hN₀⟩ := h_unif (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h_dist : dist (bernsteinApproximation N fI) fI < ε / 2 := hN₀ N (le_of_lt hN)
  have h_le :
      sSup ((fun x ↦ |f x - bernsteinPoly N f x|) '' Icc (0 : ℝ) 1) ≤ ε / 2 := by
    refine csSup_le (Set.nonempty_Icc.mpr zero_le_one |>.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    let xI : I := ⟨x, hx⟩
    have hx_eq : |f x - bernsteinPoly N f x| = dist (bernsteinApproximation N fI xI) (fI xI) := by
      rw [bernsteinPoly_eq_bernsteinApproximation N hf xI, Real.dist_eq, abs_sub_comm]
      rfl
    change |f x - bernsteinPoly N f x| ≤ ε / 2
    rw [hx_eq]
    exact (ContinuousMap.dist_apply_le_dist xI).trans (le_of_lt h_dist)
  linarith

/-! ### Lemma 4: Generalized Sine-Vandermonde Matrix and Polynomial Representation -/

/-- The $(N + 1) \times (N + 1)$ generalized sine-Vandermonde matrix
$$M_{l, k} = \omega_k^l \sin\left(\alpha_k + \frac{l\pi}{2}\right)$$
for $0 \le l, k \le N$. -/
noncomputable def sineVandermondeMatrix (N : ℕ) (ω α : ℕ → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun l k ↦ (ω (k : ℕ)) ^ (l : ℕ) * Real.sin (α (k : ℕ) + ((l : ℕ) : ℝ) * Real.pi / 2)

@[simp]
lemma sineVandermondeMatrix_apply (N : ℕ) (ω α : ℕ → ℝ) (l k : Fin (N + 1)) :
    sineVandermondeMatrix N ω α l k =
      (ω (k : ℕ)) ^ (l : ℕ) * Real.sin (α (k : ℕ) + ((l : ℕ) : ℝ) * Real.pi / 2) := by
  rfl

/-- Algebraic rearrangement of $\sum_{k=0}^N A_k T_N(\omega_k, \alpha_k, x)$ into the monomial
basis $\sum_{l=0}^N c_l x^l$. -/
theorem sum_mul_sinTaylorPoly_eq (N : ℕ) (ω α A : ℕ → ℝ) (x : ℝ) :
    (∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x) =
      ∑ l ∈ Finset.range (N + 1),
        ((∑ k ∈ Finset.range (N + 1),
            A k * (ω k) ^ l * Real.sin (α k + (l : ℝ) * Real.pi / 2)) / (l ! : ℝ)) * x ^ l := by
  simp_rw [sinTaylorPoly_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For any $\theta \in (0, \pi/2)$ and $l \in \mathbb{N}$, $\sin(\theta + l\pi/2) \ne 0$. -/
lemma sin_add_mul_pi_div_two_ne_zero {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (l : ℕ) :
    Real.sin (θ + (l : ℝ) * Real.pi / 2) ≠ 0 := by
  exact (sin_and_cos_ne_zero hθ l).1
where
  sin_and_cos_ne_zero {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) (m : ℕ) :
      Real.sin (θ + (m : ℝ) * Real.pi / 2) ≠ 0 ∧
        Real.cos (θ + (m : ℝ) * Real.pi / 2) ≠ 0 := by
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (half_lt_self Real.pi_pos))
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    induction m with
    | zero =>
      simpa using ⟨ne_of_gt hsin_pos, ne_of_gt hcos_pos⟩
    | succ m ih =>
      have h_eq :
          θ + ((m + 1 : ℕ) : ℝ) * Real.pi / 2 =
            (θ + (m : ℝ) * Real.pi / 2) + Real.pi / 2 := by
        push_cast
        ring
      rw [h_eq, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, neg_ne_zero]
      exact ⟨ih.2, ih.1⟩

/-- Every nonzero polynomial in $\mathbb{R}[X]$ has a non-root in $(0, 2\pi]$. -/
lemma exists_mem_Ioc_two_pi_eval_ne_zero {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ t ∈ Ioc (0 : ℝ) (2 * Real.pi), P.eval t ≠ 0 := by
  have h_inf : (Ioo (0 : ℝ) (2 * Real.pi)).Infinite :=
    Set.Ioo_infinite (by positivity : (0 : ℝ) < 2 * Real.pi)
  have h_fin : (P.rootSet ℝ).Finite := P.rootSet_finite ℝ
  obtain ⟨t, ht_Ioo, ht_not_root⟩ := (h_inf.sdiff h_fin).nonempty
  refine ⟨t, Ioo_subset_Ioc_self ht_Ioo, ?_⟩
  intro h_eval
  apply ht_not_root
  rw [mem_rootSet]
  exact ⟨hP, by simpa using h_eval⟩

/-- Inductive step for the determinant of `sineVandermondeMatrix`: if $\omega_0, \dots, \omega_N \in
(0, 2\pi]$ make the $(N+1) \times (N+1)$ matrix invertible and $\alpha_{N+1} \in (0, \pi/2)$, then
we can choose $\omega_{N+1} \in (0, 2\pi]$ (keeping $\omega_0, \dots, \omega_N$ unchanged) so that
the $(N+2) \times (N+2)$ matrix is invertible. -/
lemma exists_det_sineVandermondeMatrix_succ_ne_zero (N : ℕ) (ω α : ℕ → ℝ)
    (hω : ∀ k ≤ N, ω k ∈ Ioc (0 : ℝ) (2 * Real.pi))
    (hdet : (sineVandermondeMatrix N ω α).det ≠ 0)
    (hα_succ : α (N + 1) ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    ∃ ω' : ℕ → ℝ,
      (∀ k ≤ N + 1, ω' k ∈ Ioc (0 : ℝ) (2 * Real.pi)) ∧
      (sineVandermondeMatrix (N + 1) ω' α).det ≠ 0 := by
  classical
  let M₀ : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ := sineVandermondeMatrix (N + 1) ω α
  let c : Fin (N + 2) → ℝ := fun i ↦
    (-1 : ℝ) ^ ((i : ℕ) + (N + 1)) *
      Real.sin (α (N + 1) + ((i : ℕ) : ℝ) * Real.pi / 2) *
      (M₀.submatrix i.succAbove (Fin.last (N + 1)).succAbove).det
  let P : ℝ[X] := ∑ i : Fin (N + 2), C (c i) * X ^ (i : ℕ)
  have hP_coeff :
      P.coeff (N + 1) =
        Real.sin (α (N + 1) + ((N + 1 : ℕ) : ℝ) * Real.pi / 2) *
          (sineVandermondeMatrix N ω α).det := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single (Fin.last (N + 1))]
    · simp only [Fin.val_last, ↓reduceIte, mul_one, c]
      have h_sign : (-1 : ℝ) ^ (N + 1 + (N + 1)) = 1 := by
        rw [← two_mul]
        exact Even.neg_one_pow ⟨N + 1, by ring⟩
      have h_sub :
          M₀.submatrix (Fin.last (N + 1)).succAbove (Fin.last (N + 1)).succAbove =
            sineVandermondeMatrix N ω α := by
        ext i j
        simp [M₀, sineVandermondeMatrix, Fin.succAbove_last]
      rw [h_sign, one_mul, h_sub]
    · intro i _ hi
      have h_ne : ¬ (N + 1 = (i : ℕ)) := fun h_val ↦ hi (Fin.ext h_val.symm)
      simp [h_ne]
    · intro h_abs
      exact False.elim (h_abs (Finset.mem_univ _))
  have hP_ne_zero : P ≠ 0 := by
    intro hP0
    have h_c0 : P.coeff (N + 1) = 0 := by simp [hP0]
    rw [hP_coeff] at h_c0
    exact mul_ne_zero (sin_add_mul_pi_div_two_ne_zero hα_succ (N + 1)) hdet h_c0
  obtain ⟨t, ht_mem, ht_eval⟩ := exists_mem_Ioc_two_pi_eval_ne_zero hP_ne_zero
  let ω' : ℕ → ℝ := Function.update ω (N + 1) t
  refine ⟨ω', ?_, ?_⟩
  · intro k hk
    rcases Nat.of_le_succ hk with hk_le | rfl
    · have hk_ne : k ≠ N + 1 := by omega
      simpa [ω', hk_ne] using hω k hk_le
    · simpa [ω'] using ht_mem
  · have h_det_eq : (sineVandermondeMatrix (N + 1) ω' α).det = P.eval t := by
      rw [Matrix.det_succ_column (sineVandermondeMatrix (N + 1) ω' α) (Fin.last (N + 1))]
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [c, Fin.val_last]
      have h_entry :
          sineVandermondeMatrix (N + 1) ω' α i (Fin.last (N + 1)) =
            t ^ (i : ℕ) * Real.sin (α (N + 1) + ((i : ℕ) : ℝ) * Real.pi / 2) := by
        simp [sineVandermondeMatrix, ω']
      have h_sub :
          (sineVandermondeMatrix (N + 1) ω' α).submatrix i.succAbove
              (Fin.last (N + 1)).succAbove =
            M₀.submatrix i.succAbove (Fin.last (N + 1)).succAbove := by
        ext r s
        simp only [submatrix_apply, Fin.succAbove_last, sineVandermondeMatrix_apply, M₀,
          Fin.val_castSucc]
        have hs_ne : (s : ℕ) ≠ N + 1 := Nat.ne_of_lt s.isLt
        simp [ω', hs_ne]
      rw [h_entry, h_sub]
      ring
    rwa [h_det_eq]

/-- When all phases satisfy $0 < \alpha_k < \pi/2$ ($0 \le k \le N$), there exist frequencies
$\omega_k \in (0, 2\pi]$ such that $\det M \ne 0$. -/
theorem exists_det_sineVandermondeMatrix_ne_zero (N : ℕ) (α : ℕ → ℝ)
    (hα : ∀ k ≤ N, α k ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    ∃ ω : ℕ → ℝ,
      (∀ k ≤ N, ω k ∈ Ioc (0 : ℝ) (2 * Real.pi)) ∧
      (sineVandermondeMatrix N ω α).det ≠ 0 := by
  induction N with
  | zero =>
    refine ⟨fun _ ↦ 1, ?_, ?_⟩
    · intro k _
      exact ⟨zero_lt_one, by linarith [Real.two_le_pi]⟩
    · rw [Matrix.det_fin_one]
      simpa [sineVandermondeMatrix] using
        sin_add_mul_pi_div_two_ne_zero (hα 0 le_rfl) 0
  | succ N ih =>
    obtain ⟨ω, hω, hdet⟩ := ih (fun k hk ↦ hα k (Nat.le_succ_of_le hk))
    exact exists_det_sineVandermondeMatrix_succ_ne_zero N ω α hω hdet (hα (N + 1) le_rfl)

/-- When $N \ge 1$, $\alpha_0 = 0$, and $0 < \alpha_k < \pi/2$ for $1 \le k \le N$ (as occurs for
linearly spaced phases $\alpha_k = \frac{k\alpha}{N+1}$), there exist frequencies
$\omega_k \in (0, 2\pi]$ such that $\det M \ne 0$. -/
theorem exists_det_sineVandermondeMatrix_ne_zero_of_zero_first {N : ℕ} (hN : 1 ≤ N) (α : ℕ → ℝ)
    (hα0 : α 0 = 0) (hα : ∀ k, 1 ≤ k → k ≤ N → α k ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    ∃ ω : ℕ → ℝ,
      (∀ k ≤ N, ω k ∈ Ioc (0 : ℝ) (2 * Real.pi)) ∧
      (sineVandermondeMatrix N ω α).det ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 1, ?_, ?_⟩
    · intro k _
      exact ⟨zero_lt_one, by linarith [Real.two_le_pi]⟩
    · rw [Matrix.det_fin_two]
      simp only [sineVandermondeMatrix_apply, Fin.val_zero, pow_zero, Nat.cast_zero, zero_mul,
        zero_div, add_zero, hα0, Real.sin_zero, mul_zero, Fin.val_one, pow_one, Nat.cast_one,
        one_mul, zero_sub, neg_ne_zero]
      rw [zero_add, Real.sin_pi_div_two, mul_one]
      have h1 := hα 1 le_rfl le_rfl
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h1.1 (h1.2.trans (half_lt_self Real.pi_pos)))
  | succ m ih =>
    obtain ⟨ω, hω, hdet⟩ := ih (Nat.le_add_left 1 m)
      (fun k hk1 hkm ↦ hα k hk1 (Nat.le_succ_of_le hkm))
    exact exists_det_sineVandermondeMatrix_succ_ne_zero (m + 1) ω α hω hdet
      (hα (m + 2) (by omega) le_rfl)

/-- Given an invertible `sineVandermondeMatrix N t α` and a scaling parameter $h \ne 0$, the scaled
frequencies $\omega_k = h t_k$ and explicit inverse amplitudes $A_k(h)$ reproduce any polynomial
$\sum_{l=0}^N b_l x^l$ identically via $\sum_{k=0}^N A_k(h) T_N(\omega_k, \alpha_k, x)$. -/
theorem sum_scaled_sinTaylorPoly_eq_poly (N : ℕ) (t α b : ℕ → ℝ)
    (hdet : (sineVandermondeMatrix N t α).det ≠ 0) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    let B := (sineVandermondeMatrix N t α)⁻¹
    let A : ℕ → ℝ := fun k ↦
      if hk : k < N + 1 then
        ∑ m : Fin (N + 1), B ⟨k, hk⟩ m * (b (m : ℕ) * ((m : ℕ)! : ℝ) / h ^ (m : ℕ))
      else 0
    (∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (h * t k) (α k) x) =
      ∑ l ∈ Finset.range (N + 1), b l * x ^ l := by
  classical
  intro B A
  have h_unit : IsUnit (sineVandermondeMatrix N t α).det := isUnit_iff_ne_zero.mpr hdet
  have hMB : sineVandermondeMatrix N t α * B = 1 :=
    Matrix.mul_nonsing_inv (sineVandermondeMatrix N t α) h_unit
  rw [sum_mul_sinTaylorPoly_eq]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  let lFin : Fin (N + 1) := ⟨l, hl⟩
  have h_inner :
      (∑ k ∈ Finset.range (N + 1),
          A k * (h * t k) ^ l * Real.sin (α k + (l : ℝ) * Real.pi / 2)) =
        b l * (l ! : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      (∑ k : Fin (N + 1),
          A (k : ℕ) * (h * t (k : ℕ)) ^ l * Real.sin (α (k : ℕ) + (l : ℝ) * Real.pi / 2))
        = h ^ l * ∑ k : Fin (N + 1),
            sineVandermondeMatrix N t α lFin k *
              (∑ m : Fin (N + 1), B k m * (b (m : ℕ) * ((m : ℕ)! : ℝ) / h ^ (m : ℕ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [A, k.isLt, ↓reduceDIte, sineVandermondeMatrix_apply, lFin, mul_pow]
          ring
      _ = h ^ l * ∑ m : Fin (N + 1),
            (∑ k : Fin (N + 1), sineVandermondeMatrix N t α lFin k * B k m) *
              (b (m : ℕ) * ((m : ℕ)! : ℝ) / h ^ (m : ℕ)) := by
          congr 1
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = h ^ l * (b l * (l ! : ℝ) / h ^ l) := by
          congr 1
          rw [Finset.sum_eq_single lFin]
          · have h_one :
                (∑ k : Fin (N + 1), sineVandermondeMatrix N t α lFin k * B k lFin) = 1 := by
              simpa [Matrix.mul_apply] using congr_fun (congr_fun hMB lFin) lFin
            rw [h_one, one_mul]
          · intro m _ hm
            have h_zero :
                (∑ k : Fin (N + 1), sineVandermondeMatrix N t α lFin k * B k m) = 0 := by
              have := congr_fun (congr_fun hMB lFin) m
              simpa [Matrix.mul_apply, Matrix.one_apply, hm.symm] using this
            rw [h_zero, zero_mul]
          · intro h_abs
            exact False.elim (h_abs (Finset.mem_univ _))
      _ = b l * (l ! : ℝ) := by
          have hpow : h ^ l ≠ 0 := pow_ne_zero l hh
          exact mul_div_cancel₀ _ hpow
  rw [h_inner, mul_div_cancel_right₀ (b l) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))]

/-- Exact polynomial representation via sinusoidal Taylor polynomials:
for any polynomial $p(x) = \sum_{l=0}^N b_l x^l$ and any phases $\alpha_k \in (0, \pi/2)$
($0 \le k \le N$), there exist frequencies $\omega_k \in [0, 2\pi]$ and amplitudes
$A_k \in \mathbb{R}$ ($0 \le k \le N$) such that for all $x \in \mathbb{R}$,
$$\sum_{l=0}^N b_l x^l = \sum_{k=0}^N A_k T_N(\omega_k, \alpha_k, x).$$ -/
theorem exists_eq_sum_sinTaylorPoly (N : ℕ) (b α : ℕ → ℝ)
    (hα : ∀ k ≤ N, α k ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    ∃ (ω A : ℕ → ℝ),
      (∀ k ≤ N, ω k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      ∀ x : ℝ, (∑ l ∈ Finset.range (N + 1), b l * x ^ l) =
        ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x := by
  obtain ⟨t, ht, hdet⟩ := exists_det_sineVandermondeMatrix_ne_zero N α hα
  let B := (sineVandermondeMatrix N t α)⁻¹
  let A : ℕ → ℝ := fun k ↦
    if hk : k < N + 1 then
      ∑ m : Fin (N + 1), B ⟨k, hk⟩ m * (b (m : ℕ) * ((m : ℕ)! : ℝ) / (1 : ℝ) ^ (m : ℕ))
    else 0
  refine ⟨t, A, fun k hk ↦ Ioc_subset_Icc_self (ht k hk), fun x ↦ ?_⟩
  have h_eq := sum_scaled_sinTaylorPoly_eq_poly N t α b hdet one_ne_zero x
  simpa [B, A] using h_eq.symm

/-- Exact polynomial representation via sinusoidal Taylor polynomials on Mathlib's `ℝ[X]` carrier:
for any polynomial $p \in \mathbb{R}[X]$ of degree $\le N$ and any phases $\alpha_k \in (0, \pi/2)$
($0 \le k \le N$), there exist frequencies $\omega_k \in [0, 2\pi]$ and amplitudes
$A_k \in \mathbb{R}$ ($0 \le k \le N$) such that
$p(x) = \sum_{k=0}^N A_k T_N(\omega_k, \alpha_k, x)$ for all $x \in \mathbb{R}$. -/
theorem exists_polynomial_eq_sum_sinTaylorPoly (N : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ N)
    (α : ℕ → ℝ) (hα : ∀ k ≤ N, α k ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    ∃ (ω A : ℕ → ℝ),
      (∀ k ≤ N, ω k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      ∀ x : ℝ, p.eval x =
        ∑ k ∈ Finset.range (N + 1), A k * sinTaylorPoly N (ω k) (α k) x := by
  obtain ⟨ω, A, hω, h_eq⟩ := exists_eq_sum_sinTaylorPoly N (fun l ↦ p.coeff l) α hα
  refine ⟨ω, A, hω, fun x ↦ ?_⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), h_eq x]

/-! ### Frequency-Scaling Polynomial Approximation and Theorem 1 -/

/-- Given a base frequency tuple $t_0, \dots, t_N \in (0, 2\pi]$ with $\det M(t) \ne 0$, any finite
family of degree-$\le N$ polynomials $\sum_{l=0}^N b^{(r)}_l x^l$ ($r \in \iota$) can be
simultaneously approximated to accuracy $\eta > 0$ on $[-R, R]$ by sinusoidal sums
$\sum_{k=0}^N A^{(r)}_k \sin(\omega_k x + \alpha_k)$ with a single shared frequency vector
$\omega_k = h t_k \in [0, 2\pi]$. -/
theorem exists_shared_freq_sin_approx_poly_family {ι : Type*} [Finite ι]
    (N : ℕ) (t α : ℕ → ℝ) (b : ι → ℕ → ℝ)
    (ht : ∀ k ≤ N, t k ∈ Ioc (0 : ℝ) (2 * Real.pi))
    (hdet : (sineVandermondeMatrix N t α).det ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) {η : ℝ} (hη : 0 < η) :
    ∃ (ω : ℕ → ℝ) (A : ι → ℕ → ℝ),
      (∀ k ≤ N, ω k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ r : ι, ∀ x : ℝ,
        (∑ l ∈ Finset.range (N + 1), b r l * x ^ l) =
          ∑ k ∈ Finset.range (N + 1), A r k * sinTaylorPoly N (ω k) (α k) x) ∧
      ∀ r : ι, ∀ x : ℝ, |x| ≤ R →
        |(∑ l ∈ Finset.range (N + 1), b r l * x ^ l) -
            ∑ k ∈ Finset.range (N + 1), A r k * Real.sin (ω k * x + α k)| < η := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let B := (sineVandermondeMatrix N t α)⁻¹
  let C : ι → ℕ → ℝ := fun r k ↦
    if hk : k < N + 1 then
      ∑ m : Fin (N + 1), |B ⟨k, hk⟩ m| * (|b r (m : ℕ)| * ((m : ℕ)! : ℝ))
    else 0
  let K : ℝ :=
    ∑ r : ι, ∑ k ∈ Finset.range (N + 1),
      C r k * ((2 * Real.pi * R) ^ (N + 1) / ((N + 1)! : ℝ))
  have hC_nonneg : ∀ r k, 0 ≤ C r k := by
    intro r k
    dsimp only [C]
    split_ifs with hk
    · refine Finset.sum_nonneg fun m _ ↦ by positivity
    · exact le_rfl
  have hK_nonneg : 0 ≤ K := by
    refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg (hC_nonneg r k) (by positivity)
  let h : ℝ := min 1 ((η / 2) / (K + 1))
  have hh_pos : 0 < h := by
    refine lt_min zero_lt_one ?_
    positivity
  have hh_le_one : h ≤ 1 := min_le_left _ _
  have hh_bound : K * h < η := by
    have hh_le : h ≤ (η / 2) / (K + 1) := min_le_right _ _
    have hK_lt : K < K + 1 := lt_add_one K
    have hK1_pos : 0 < K + 1 := by linarith
    calc
      K * h ≤ K * ((η / 2) / (K + 1)) := mul_le_mul_of_nonneg_left hh_le hK_nonneg
      _ ≤ (K + 1) * ((η / 2) / (K + 1)) := by gcongr
      _ = η / 2 := mul_div_cancel₀ (η / 2) (ne_of_gt hK1_pos)
      _ < η := half_lt_self hη
  let ω : ℕ → ℝ := fun k ↦ h * t k
  let A : ι → ℕ → ℝ := fun r k ↦
    if hk : k < N + 1 then
      ∑ m : Fin (N + 1), B ⟨k, hk⟩ m * (b r (m : ℕ) * ((m : ℕ)! : ℝ) / h ^ (m : ℕ))
    else 0
  refine ⟨ω, A, ?_, ?_, ?_⟩
  · intro k hk
    have htk := ht k hk
    refine ⟨mul_nonneg (le_of_lt hh_pos) (le_of_lt htk.1), ?_⟩
    calc
      h * t k ≤ 1 * (2 * Real.pi) :=
        mul_le_mul hh_le_one htk.2 (le_of_lt htk.1) zero_le_one
      _ = 2 * Real.pi := one_mul _
  · intro r x
    exact (sum_scaled_sinTaylorPoly_eq_poly N t α (b r) hdet (ne_of_gt hh_pos) x).symm
  · intro r x hx
    have h_poly_eq := sum_scaled_sinTaylorPoly_eq_poly N t α (b r) hdet (ne_of_gt hh_pos) x
    dsimp only at h_poly_eq
    rw [← h_poly_eq, ← Finset.sum_sub_distrib]
    have hA_bound : ∀ k ≤ N, |A r k| * h ^ N ≤ C r k := by
      intro k hk
      have hk_lt : k < N + 1 := Nat.lt_succ_of_le hk
      simp only [A, C, hk_lt, ↓reduceDIte]
      calc
        |∑ m : Fin (N + 1), B ⟨k, hk_lt⟩ m * (b r (m : ℕ) * ((m : ℕ)! : ℝ) / h ^ (m : ℕ))| * h ^ N
          ≤ (∑ m : Fin (N + 1), |B ⟨k, hk_lt⟩ m * (b r (m : ℕ) * ((m : ℕ)! : ℝ) / h ^ (m : ℕ))|) *
              h ^ N := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m : Fin (N + 1),
              |B ⟨k, hk_lt⟩ m| * (|b r (m : ℕ)| * ((m : ℕ)! : ℝ)) * (h ^ N / h ^ (m : ℕ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hfact_pos : (0 : ℝ) < ((m : ℕ)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
            have hpow_pos : (0 : ℝ) < h ^ (m : ℕ) := pow_pos hh_pos _
            rw [abs_mul, abs_div, abs_of_pos hpow_pos, abs_mul, abs_of_pos hfact_pos]
            ring
        _ ≤ ∑ m : Fin (N + 1), |B ⟨k, hk_lt⟩ m| * (|b r (m : ℕ)| * ((m : ℕ)! : ℝ)) * 1 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            have hm_le : (m : ℕ) ≤ N := Nat.le_of_lt_succ m.isLt
            have h_pow_le : h ^ N ≤ h ^ (m : ℕ) :=
              pow_le_pow_of_le_one (le_of_lt hh_pos) hh_le_one hm_le
            have h_div_le : h ^ N / h ^ (m : ℕ) ≤ 1 :=
              div_le_one_of_le₀ h_pow_le (le_of_lt (pow_pos hh_pos _))
            gcongr
        _ = ∑ m : Fin (N + 1), |B ⟨k, hk_lt⟩ m| * (|b r (m : ℕ)| * ((m : ℕ)! : ℝ)) := by
            simp
    have h_term_bound :
        |(∑ k ∈ Finset.range (N + 1),
            (A r k * sinTaylorPoly N (ω k) (α k) x - A r k * Real.sin (ω k * x + α k)))| ≤
          (∑ k ∈ Finset.range (N + 1),
            C r k * ((2 * Real.pi * R) ^ (N + 1) / ((N + 1)! : ℝ))) * h := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range_succ_iff] at hk
      rw [← mul_sub, abs_mul, abs_sub_comm]
      have htk := ht k hk
      have hωk_nonneg : 0 ≤ ω k := mul_nonneg (le_of_lt hh_pos) (le_of_lt htk.1)
      have hωk_le : ω k ≤ h * (2 * Real.pi) := by
        dsimp [ω]
        have := htk.2
        gcongr
      have h_rem := abs_sin_sub_sinTaylorPoly_le_of_abs_le hωk_nonneg (α k) N hx
      have h_rem2 :
          |Real.sin (ω k * x + α k) - sinTaylorPoly N (ω k) (α k) x| ≤
            h ^ (N + 1) * ((2 * Real.pi * R) ^ (N + 1) / ((N + 1)! : ℝ)) := by
        refine h_rem.trans ?_
        have h_mul_le : ω k * R ≤ h * (2 * Real.pi * R) := by
          calc
            ω k * R ≤ (h * (2 * Real.pi)) * R := mul_le_mul_of_nonneg_right hωk_le hR
            _ = h * (2 * Real.pi * R) := by ring
        calc
          (ω k * R) ^ (N + 1) / ((N + 1)! : ℝ)
            ≤ (h * (2 * Real.pi * R)) ^ (N + 1) / ((N + 1)! : ℝ) := by
              gcongr
          _ = h ^ (N + 1) * ((2 * Real.pi * R) ^ (N + 1) / ((N + 1)! : ℝ)) := by
              rw [mul_pow, mul_div_assoc]
      calc
        |A r k| * |Real.sin (ω k * x + α k) - sinTaylorPoly N (ω k) (α k) x|
          ≤ |A r k| * (h ^ (N + 1) * ((2 * Real.pi * R) ^ (N + 1) / ((N + 1)! : ℝ))) := by
            gcongr
        _ = (|A r k| * h ^ N) * ((2 * Real.pi * R) ^ (N + 1) / ((N + 1)! : ℝ)) * h := by
            rw [pow_succ]
            ring
        _ ≤ C r k * ((2 * Real.pi * R) ^ (N + 1) / ((N + 1)! : ℝ)) * h := by
            have := hA_bound k hk
            gcongr
    have h_le_K :
        (∑ k ∈ Finset.range (N + 1),
          C r k * ((2 * Real.pi * R) ^ (N + 1) / ((N + 1)! : ℝ))) ≤ K := by
      dsimp [K]
      refine Finset.single_le_sum
        (f := fun r' : ι ↦ ∑ k ∈ Finset.range (N + 1),
          C r' k * ((2 * Real.pi * R) ^ (N + 1) / ((N + 1)! : ℝ)))
        (fun r' _ ↦ Finset.sum_nonneg fun k _ ↦ ?_) (Finset.mem_univ r)
      exact mul_nonneg (hC_nonneg r' k) (by positivity)
    calc
      |(∑ k ∈ Finset.range (N + 1),
          (A r k * sinTaylorPoly N (ω k) (α k) x - A r k * Real.sin (ω k * x + α k)))|
        ≤ (∑ k ∈ Finset.range (N + 1),
            C r k * ((2 * Real.pi * R) ^ (N + 1) / ((N + 1)! : ℝ))) * h := h_term_bound
      _ ≤ K * h := mul_le_mul_of_nonneg_right h_le_K (le_of_lt hh_pos)
      _ < η := hh_bound

/-- Linearly spaced phases $\alpha_k = \frac{k\alpha}{N+1}$ satisfy $\alpha_0 = 0$ and
$\alpha_k \in (0, \pi/2)$ for $1 \le k \le N$ whenever $0 < \alpha \le \pi/2$. -/
lemma linearPhase_mem_Ioo {N : ℕ} {α : ℝ} (hα : α ∈ Ioc 0 (Real.pi / 2))
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (k : ℝ) * α / ((N + 1 : ℕ) : ℝ) ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hk_lt : (k : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_of_le hkN)
  refine ⟨div_pos (mul_pos hk_pos hα.1) hN1_pos, ?_⟩
  rw [div_lt_iff₀ hN1_pos]
  calc
    (k : ℝ) * α ≤ (k : ℝ) * (Real.pi / 2) := mul_le_mul_of_nonneg_left hα.2 (le_of_lt hk_pos)
    _ < ((N + 1 : ℕ) : ℝ) * (Real.pi / 2) :=
      mul_lt_mul_of_pos_right hk_lt (half_pos Real.pi_pos)
    _ = Real.pi / 2 * ((N + 1 : ℕ) : ℝ) := mul_comm _ _

/-- Sinusoidal Universal Approximation Theorem on $[0, 1]$:
for any continuous function $f$ on $[0, 1]$, any $0 < \alpha \le \pi/2$, and any $\epsilon > 0$,
there exists $N_0 \in \mathbb{N}$ such that for all $N > N_0$, there exist frequencies
$\omega_k \in [0, 2\pi]$ and amplitudes $A_k \in \mathbb{R}$ ($0 \le k \le N$) satisfying
$$\sup_{0 \le x \le 1} \left|f(x) - \sum_{k=0}^N A_k \sin\left(\omega_k x +
  \frac{k\alpha}{N+1}\right)\right| < \epsilon.$$ -/
theorem exists_sinusoidal_approx_unitInterval {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {α : ℝ} (hα : α ∈ Ioc 0 (Real.pi / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N > N₀, ∃ (ω A : ℕ → ℝ),
      (∀ k ≤ N, ω k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      sSup ((fun x ↦ |f x - ∑ k ∈ Finset.range (N + 1),
          A k * Real.sin (ω k * x + (k : ℝ) * α / ((N + 1 : ℕ) : ℝ))|) '' Icc (0 : ℝ) 1) <
        ε := by
  obtain ⟨N₁, hN₁⟩ := exists_sSup_abs_sub_bernsteinPoly_lt hf (half_pos hε)
  refine ⟨max N₁ 1, fun N hN ↦ ?_⟩
  have hN_gt_N₁ : N > N₁ := lt_of_le_of_lt (le_max_left N₁ 1) hN
  have hN_ge_one : 1 ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right N₁ 1) hN)
  have h_bern : sSup ((fun x ↦ |f x - bernsteinPoly N f x|) '' Icc (0 : ℝ) 1) < ε / 2 :=
    hN₁ N hN_gt_N₁
  let phase : ℕ → ℝ := fun k ↦ (k : ℝ) * α / ((N + 1 : ℕ) : ℝ)
  have hphase0 : phase 0 = 0 := by simp [phase]
  have hphase_Ioo : ∀ k, 1 ≤ k → k ≤ N → phase k ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    fun k hk1 hkN ↦ linearPhase_mem_Ioo hα hk1 hkN
  obtain ⟨t, ht, hdet⟩ := exists_det_sineVandermondeMatrix_ne_zero_of_zero_first hN_ge_one phase
    hphase0 hphase_Ioo
  let b : Unit → ℕ → ℝ := fun _ l ↦ (bernsteinRealPolynomial N f).coeff l
  obtain ⟨ω, A, hω, _, h_poly_approx⟩ :=
    exists_shared_freq_sin_approx_poly_family N t phase b ht hdet zero_le_one (half_pos hε)
  refine ⟨ω, A (), hω, ?_⟩
  set δ₁ : ℝ := sSup ((fun x ↦ |f x - bernsteinPoly N f x|) '' Icc (0 : ℝ) 1)
  have h_bdd_bern : BddAbove ((fun x ↦ |f x - bernsteinPoly N f x|) '' Icc (0 : ℝ) 1) := by
    have h_eq :
        (fun x ↦ |f x - bernsteinPoly N f x|) =
          fun x ↦ |f x - (bernsteinRealPolynomial N f).eval x| := by
      ext x
      rw [eval_bernsteinRealPolynomial]
    rw [h_eq]
    have h_cont :
        ContinuousOn (fun x ↦ |f x - (bernsteinRealPolynomial N f).eval x|) (Icc (0 : ℝ) 1) :=
      ContinuousOn.abs (hf.sub (bernsteinRealPolynomial N f).continuous.continuousOn)
    exact (isCompact_Icc.image_of_continuousOn h_cont).bddAbove
  have h_pt : ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range (N + 1), A () k * Real.sin (ω k * x + phase k)| ≤
        δ₁ + ε / 2 := by
    intro x hx
    have hx_abs : |x| ≤ 1 := by
      rw [abs_of_nonneg hx.1]
      exact hx.2
    have h1 : |f x - bernsteinPoly N f x| ≤ δ₁ :=
      le_csSup h_bdd_bern ⟨x, hx, rfl⟩
    have h2 : |bernsteinPoly N f x -
        ∑ k ∈ Finset.range (N + 1), A () k * Real.sin (ω k * x + phase k)| ≤ ε / 2 := by
      rw [bernsteinPoly_eq_sum_monomial]
      exact le_of_lt (h_poly_approx () x hx_abs)
    calc
      |f x - ∑ k ∈ Finset.range (N + 1), A () k * Real.sin (ω k * x + phase k)|
        ≤ |f x - bernsteinPoly N f x| +
            |bernsteinPoly N f x -
              ∑ k ∈ Finset.range (N + 1), A () k * Real.sin (ω k * x + phase k)| :=
          abs_sub_le _ _ _
      _ ≤ δ₁ + ε / 2 := add_le_add h1 h2
  have h_sSup_le :
      sSup ((fun x ↦ |f x - ∑ k ∈ Finset.range (N + 1),
          A () k * Real.sin (ω k * x + phase k)|) '' Icc (0 : ℝ) 1) ≤ δ₁ + ε / 2 := by
    refine csSup_le (Set.nonempty_Icc.mpr zero_le_one |>.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h_pt x hx
  linarith

/-- Pointwise form of the 1D Sinusoidal Universal Approximation Theorem on $[0, 1]$: for any
continuous function $f$ on $[0, 1]$, any $0 < \alpha \le \pi/2$, and any $\epsilon > 0$, there
exists $N_0 \in \mathbb{N}$ such that for all $N > N_0$, there exist frequencies
$\omega_k \in [0, 2\pi]$ and amplitudes $A_k \in \mathbb{R}$ ($0 \le k \le N$) satisfying
$\left|f(x) - \sum_{k=0}^N A_k \sin(\omega_k x + \frac{k\alpha}{N+1})\right| < \epsilon$ for all
$x \in [0, 1]$. -/
theorem exists_sinusoidal_approx_unitInterval_forall {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {α : ℝ} (hα : α ∈ Ioc 0 (Real.pi / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N > N₀, ∃ (ω A : ℕ → ℝ),
      (∀ k ≤ N, ω k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        |f x - ∑ k ∈ Finset.range (N + 1),
          A k * Real.sin (ω k * x + (k : ℝ) * α / ((N + 1 : ℕ) : ℝ))| < ε := by
  obtain ⟨N₀, hN₀⟩ := exists_sinusoidal_approx_unitInterval hf hα hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨ω, A, hω, h_sup⟩ := hN₀ N hN
  refine ⟨ω, A, hω, fun x hx ↦ ?_⟩
  have h_cont : ContinuousOn (fun t ↦ |f t - ∑ k ∈ Finset.range (N + 1),
      A k * Real.sin (ω k * t + (k : ℝ) * α / ((N + 1 : ℕ) : ℝ))|) (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.abs (hf.sub ?_)
    have h_sin : Continuous (fun t : ℝ ↦ ∑ k ∈ Finset.range (N + 1),
        A k * Real.sin (ω k * t + (k : ℝ) * α / ((N + 1 : ℕ) : ℝ))) := by fun_prop
    exact h_sin.continuousOn
  have h_bdd : BddAbove ((fun t ↦ |f t - ∑ k ∈ Finset.range (N + 1),
      A k * Real.sin (ω k * t + (k : ℝ) * α / ((N + 1 : ℕ) : ℝ))|) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn h_cont).bddAbove
  exact (le_csSup h_bdd ⟨x, hx, rfl⟩).trans_lt h_sup

end Papers.arxiv_2508_00247
