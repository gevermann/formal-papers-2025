module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajir Al Zadjali, Farrukh Mukhamedov,
   "Unital Kadison-Schwarz Maps", arXiv:2509.16368 (v1), https://arxiv.org/abs/2509.16368, DOI:
   https://doi.org/10.1142/S1230161225500076. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16368.KadisonSchwarzMaps

/-!
# Diagonal Unital Kadison–Schwarz Maps and Sharp Characterization

Formalization of the second half of Section 4 of *Unital Kadison-Schwarz Maps*
(`arXiv:2509.16368v1`): the polar-coordinate boundary objective functions $F(x,y), m_1, m_3, m_4$
(compiled Eqs. 4.20, 4.22, 4.30, 4.38), Case 1 boundary analysis, the sharp
necessary-and-sufficient condition $2k^2 + |\lambda| \le 1$ for
$\Phi_{(\lambda,0,0), (0, k_2, k_3)}$ with $|k_2| = |k_3| = k$, and Theorem 4.6 (compiled Eq.
4.39).

## Main declarations

- `Papers.arxiv_2509_16368.paperF`, `Papers.arxiv_2509_16368.paperM1`,
  `Papers.arxiv_2509_16368.paperM3`, `Papers.arxiv_2509_16368.paperM4`: boundary objective
  functions from Section 4 (compiled Eqs. 4.20, 4.22, 4.30, 4.38).
- `Papers.arxiv_2509_16368.paperF_zero_le_paperM1`: Case 1 ($x = 0$) maximum $F(0,y) \le m_1$.
- `Papers.arxiv_2509_16368.special_ks_diff_coords`: explicit coordinate formula for
  $\Phi(x^* x) - \Phi(x)^* \Phi(x)$ when $\boldsymbol{\lambda} = (\lambda, 0, 0)$ and
  $T = \mathrm{diag}(0, k_2, k_3)$.
- `Papers.arxiv_2509_16368.two_mul_sq_add_abs_le_one_of_isKadisonSchwarz`: necessity of
  $2k^2 + |\lambda| \le 1$.
- `Papers.arxiv_2509_16368.isKadisonSchwarz_lambda1_diag023_iff`: exact iff characterization
  `IsKadisonSchwarz (realUnitalPauliMap lamVec (Matrix.diagonal ![0, k₂, k₃])) ↔`
  `2 * k ^ 2 + |lam| ≤ 1`.
- `Papers.arxiv_2509_16368.theorem_4_6_paper`: Theorem 4.6 (compiled Eq. 4.39, cited in prose as
  Theorem 4.2 / Eq. 4.40).

## Source correspondence

- `hzmf-KS-19.7.2025.tex` (`arXiv:2509.16368v1`):
  - Section 4, compiled Eqs. (4.20), (4.22), (4.30), (4.38), Case 1 (lines 410–532): `paperF`,
    `paperM1`, `paperM3`, `paperM4`, `paperF_zero_le_paperM1`.
  - Section 4, Theorem 4.6, compiled Eq. (4.39) (lines 533–541): `theorem_4_6_paper`, strengthened
    to the exact necessary-and-sufficient criterion `isKadisonSchwarz_lambda1_diag023_iff`.

## Formalization notes

In Theorem 4.6, the hypothesis $\max\{m_1, m_4\} \le 1 - k^2$ already implies
$m_1 = k^2 + a \le 1 - k^2$, i.e., $2k^2 + |\lambda| \le 1$, which is itself both necessary and
sufficient (`isKadisonSchwarz_lambda1_diag023_iff`). Counterexamples and algebraic comparisons for
the intermediate polar-coordinate bounds (compiled Eqs. 4.15, 4.17–4.20, 4.28–4.30, 4.36, 4.38,
and line 532) are proved in `ExamplesAndErrata.lean`; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2509_16368

/-! ### Section 4 boundary objective $F(x,y)$, $m_1$, $m_3$, $m_4$, and sharp iff theorem -/

section PolarAndSharpCharacterization

/-- Polar boundary objective function
$F(x,y) = 2k\sqrt{\frac{k^2}{4} y^2 + x(1 - x + a y)} + a y + (a^2 - k^2) x$. -/
def paperF (a k x y : ℝ) : ℝ :=
  2 * k * √((k ^ 2 / 4) * y ^ 2 + x * (1 - x + a * y)) + a * y + (a ^ 2 - k ^ 2) * x

/-- Definitional unfolding of `paperF`. -/
theorem paperF_def (a k x y : ℝ) :
    paperF a k x y =
      2 * k * √((k ^ 2 / 4) * y ^ 2 + x * (1 - x + a * y)) + a * y + (a ^ 2 - k ^ 2) * x := rfl

/-- Boundary maximum $m_1(a, k) = k^2 + a$ of $F(0, y)$ on $[0, 1]$ (compiled Eq. 4.22). -/
def paperM1 (a k : ℝ) : ℝ :=
  k ^ 2 + a

/-- Definitional unfolding of `paperM1`. -/
theorem paperM1_def (a k : ℝ) : paperM1 a k = k ^ 2 + a := rfl

/-- Boundary critical-point expression $m_3(a, k)$ for $y = 0$ when $a^2 - k^2 < 0$
(compiled Eq. 4.30):
$m_3(a, k) = \frac{4k^2 - (a^2 - k^2)^2}{2\sqrt{(4k^2 + (a^2 - k^2)^2)^3}} + \frac{a^2 - k^2}{2}$.
-/
def paperM3 (a k : ℝ) : ℝ :=
  (4 * k ^ 2 - (a ^ 2 - k ^ 2) ^ 2) / (2 * √((4 * k ^ 2 + (a ^ 2 - k ^ 2) ^ 2) ^ 3)) +
    (a ^ 2 - k ^ 2) / 2

/-- Definitional unfolding of `paperM3`. -/
theorem paperM3_def (a k : ℝ) :
    paperM3 a k =
      (4 * k ^ 2 - (a ^ 2 - k ^ 2) ^ 2) / (2 * √((4 * k ^ 2 + (a ^ 2 - k ^ 2) ^ 2) ^ 3)) +
        (a ^ 2 - k ^ 2) / 2 := rfl

/-- Diagonal-boundary expression $m_4(a, k)$ associated with $x + y = 1$ (compiled Eq. 4.38). -/
def paperM4 (a k : ℝ) : ℝ :=
  let D := (a ^ 2 - k ^ 2 - a) ^ 2 + k ^ 2 * (4 + 4 * a - k ^ 2)
  let B := 2 * (k ^ 2 / 4 - (1 + a))
  2 * k ^ 3 * (1 + a) / √D - (1 + a) * (a ^ 2 - k ^ 2 - a) / B + a ^ 2 - k ^ 2 +
    √((a * (a * (a - 1) ^ 2 + 2 * k ^ 2 * (3 - a)) * (1 + a) ^ 2 + k ^ 4 * (1 + a)) / D) / B

/-- Definitional unfolding of `paperM4`. -/
theorem paperM4_def (a k : ℝ) :
    paperM4 a k =
      let D := (a ^ 2 - k ^ 2 - a) ^ 2 + k ^ 2 * (4 + 4 * a - k ^ 2)
      let B := 2 * (k ^ 2 / 4 - (1 + a))
      2 * k ^ 3 * (1 + a) / √D - (1 + a) * (a ^ 2 - k ^ 2 - a) / B + a ^ 2 - k ^ 2 +
        √((a * (a * (a - 1) ^ 2 + 2 * k ^ 2 * (3 - a)) * (1 + a) ^ 2 + k ^ 4 * (1 + a)) / D) /
          B := rfl

/-- Case 1 ($x = 0$) maximum: for $0 \le y \le 1$, $a \ge 0$, $k \ge 0$,
$F(0, y) = y (k^2 + a) \le m_1 = F(0, 1)$. -/
theorem paperF_zero_le_paperM1 {a k y : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    paperF a k 0 y ≤ paperM1 a k := by
  have hF0 : paperF a k 0 y = y * (k ^ 2 + a) := by
    rw [paperF, zero_mul, add_zero, mul_zero, add_zero]
    have hsq : √((k ^ 2 / 4) * y ^ 2) = (k * y) / 2 := by
      have hrew : (k ^ 2 / 4) * y ^ 2 = ((k * y) / 2) ^ 2 := by ring
      rw [hrew, Real.sqrt_sq (by positivity)]
    rw [hsq]
    ring
  rw [hF0, paperM1]
  nlinarith [add_nonneg (sq_nonneg k) ha]

/-- Explicit real-coordinate expansion of $\Phi(x^* x) - \Phi(x)^* \Phi(x)$ for
$\boldsymbol{\lambda} = (\lambda, 0, 0)$ and $T = \mathrm{diag}(0, k_2, k_3)$. -/
theorem special_ks_diff_coords (lam k₂ k₃ : ℝ) (w₀ : ℂ) (w : Fin 3 → ℂ) :
    let Φ := realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0])
      (Matrix.diagonal ![0, k₂, k₃])
    let x₁ := (w 0).re
    let y₁ := (w 0).im
    let x₂ := (w 1).re
    let y₂ := (w 1).im
    let x₃ := (w 2).re
    let y₃ := (w 2).im
    let sR : ℝ := (1 - lam ^ 2) * (x₁ ^ 2 + y₁ ^ 2) +
      (1 - k₂ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) + (1 - k₃ ^ 2) * (x₃ ^ 2 + y₃ ^ 2) -
      2 * lam * (x₂ * y₃ - x₃ * y₂)
    let v : Fin 3 → ℝ :=
      ![ 2 * k₂ * k₃ * (x₂ * y₃ - x₃ * y₂),
         -2 * k₂ * (lam * x₁ * x₂ + lam * y₁ * y₂ - x₁ * y₃ + x₃ * y₁),
         -2 * k₃ * (lam * x₁ * x₃ + lam * y₁ * y₃ + x₁ * y₂ - x₂ * y₁) ]
    Φ (star (pauliCombine w₀ w) * pauliCombine w₀ w) -
      star (Φ (pauliCombine w₀ w)) * Φ (pauliCombine w₀ w) =
      realPauli sR ((WithLp.equiv 2 (Fin 3 → ℝ)).symm v) := by
  intro Φ x₁ y₁ x₂ y₂ x₃ y₃ sR v
  rw [realUnitalPauliMap_ks_diff, realPauli_def, realPauli_def]
  have hnorm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hc2_0 : (![lam, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have hc2_k : (![0, k₂, k₃] : Fin 3 → ℝ) 2 = k₃ := rfl
  congr 1
  · congr 1
    simp only [cvecNormSq_def, dotProduct, cross_apply, Fin.sum_univ_three,
      WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc2_0, hc2_k,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.isValue, one_ne_zero,
      not_false_eq_true, Fin.reduceEq, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
    rw [hnorm_sq w₀, hnorm_sq (w 0), hnorm_sq (w 1), hnorm_sq (w 2),
      hnorm_sq (w₀ + (lam : ℂ) * w 0), hnorm_sq (0 : ℂ), hnorm_sq ((k₂ : ℂ) * w 1),
      hnorm_sq ((k₃ : ℂ) * w 2)]
    simp [sR, x₁, y₁, x₂, y₂, x₃, y₃]
    ring
  · ext i
    congr 1
    simp only [WithLp.equiv_symm_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, hc2_0, Complex.ofReal_zero, zero_mul, add_zero]
    fin_cases i <;>
      simp [cross_apply, hc2_k, v, x₁, y₁, x₂, y₂, x₃, y₃] <;>
      ring

/-- **Necessity of $2k^2 + |\lambda| \le 1$**: if
`realUnitalPauliMap ![lam, 0, 0] (diag ![0, k₂, k₃])` with $|k_2| = |k_3| = k$ is a
Kadison–Schwarz map, then $2k^2 + |\lambda| \le 1$. -/
theorem two_mul_sq_add_abs_le_one_of_isKadisonSchwarz {lam k₂ k₃ k : ℝ}
    (hk₂ : |k₂| = k) (hk₃ : |k₃| = k)
    (hKS : IsKadisonSchwarz
      (realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0])
        (Matrix.diagonal ![0, k₂, k₃]))) :
    2 * k ^ 2 + |lam| ≤ 1 := by
  have hk2_sq : k₂ ^ 2 = k ^ 2 := by rw [← sq_abs k₂, hk₂]
  have hk3_sq : k₃ ^ 2 = k ^ 2 := by rw [← sq_abs k₃, hk₃]
  have htest (s : ℝ) (hs : s ^ 2 = 1) : 2 * k ^ 2 + s * lam ≤ 1 := by
    let Φ := realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0])
      (Matrix.diagonal ![0, k₂, k₃])
    let w : Fin 3 → ℂ := ![0, 1, (s : ℂ) * Complex.I]
    have hw0 : w 0 = 0 := rfl
    have hw1 : w 1 = 1 := rfl
    have hw2 : w 2 = (s : ℂ) * Complex.I := rfl
    have hpos : (0 : QubitMat) ≤
        Φ (star (pauliCombine 0 w) * pauliCombine 0 w) -
          star (Φ (pauliCombine 0 w)) * Φ (pauliCombine 0 w) :=
      sub_nonneg.mpr (hKS.schwarz (pauliCombine 0 w))
    rw [special_ks_diff_coords lam k₂ k₃ 0 w, realPauli_nonneg_iff] at hpos
    set vTest : Fin 3 → ℝ :=
      ![2 * k₂ * k₃ * ((w 1).re * (w 2).im - (w 2).re * (w 1).im),
        -2 * k₂ * (lam * (w 0).re * (w 1).re + lam * (w 0).im * (w 1).im -
          (w 0).re * (w 2).im + (w 2).re * (w 0).im),
        -2 * k₃ * (lam * (w 0).re * (w 2).re + lam * (w 0).im * (w 2).im +
          (w 0).re * (w 1).im - (w 1).re * (w 0).im)]
    have hv0 : vTest 0 = 2 * k₂ * k₃ * s := by
      change 2 * k₂ * k₃ * ((w 1).re * (w 2).im - (w 2).re * (w 1).im) = _
      rw [hw1, hw2]
      simp
    have hv1 : vTest 1 = 0 := by
      change -2 * k₂ * (lam * (w 0).re * (w 1).re + lam * (w 0).im * (w 1).im -
        (w 0).re * (w 2).im + (w 2).re * (w 0).im) = 0
      rw [hw0, hw1, hw2]
      simp
    have hv2 : vTest 2 = 0 := by
      change -2 * k₃ * (lam * (w 0).re * (w 2).re + lam * (w 0).im * (w 2).im +
        (w 0).re * (w 1).im - (w 1).re * (w 0).im) = 0
      rw [hw0, hw1, hw2]
      simp
    have hnorm : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm vTest‖ = 2 * k ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [WithLp.equiv_symm_apply, hv0, hv1, hv2, Real.norm_eq_abs, sq_abs,
        zero_pow (by decide : 2 ≠ 0), add_zero]
      have hrew : (2 * k₂ * k₃ * s) ^ 2 = (2 * k ^ 2) ^ 2 := by
        calc (2 * k₂ * k₃ * s) ^ 2 = 4 * k₂ ^ 2 * k₃ ^ 2 * s ^ 2 := by ring
          _ = 4 * k ^ 2 * k ^ 2 * 1 := by rw [hk2_sq, hk3_sq, hs]
          _ = (2 * k ^ 2) ^ 2 := by ring
      rw [hrew, Real.sqrt_sq (by positivity)]
    have hsR : (1 - lam ^ 2) * ((w 0).re ^ 2 + (w 0).im ^ 2) +
        (1 - k₂ ^ 2) * ((w 1).re ^ 2 + (w 1).im ^ 2) +
        (1 - k₃ ^ 2) * ((w 2).re ^ 2 + (w 2).im ^ 2) -
        2 * lam * ((w 1).re * (w 2).im - (w 2).re * (w 1).im) =
        2 * (1 - k ^ 2 - s * lam) := by
      rw [hw0, hw1, hw2, hk2_sq, hk3_sq]
      simp only [Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      linear_combination (1 - k ^ 2) * hs
    rw [hnorm, hsR] at hpos
    linarith
  rcases le_total 0 lam with hlam | hlam
  · rw [abs_of_nonneg hlam]
    simpa using htest 1 (by norm_num)
  · rw [abs_of_nonpos hlam]
    simpa using htest (-1) (by norm_num)

private lemma twoByTwo_op_bound (u₁ v₁ u₂ v₂ x₁ y₁ : ℝ) :
    let r := x₁ ^ 2 + y₁ ^ 2
    let fro := u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2
    let detC := u₁ * v₂ - v₁ * u₂
    (u₁ * x₁ + v₁ * y₁) ^ 2 + (u₂ * x₁ + v₂ * y₁) ^ 2 ≤
      (fro + √(fro ^ 2 - 4 * detC ^ 2)) / 2 * r := by
  intro r fro detC
  let A := (u₁ * x₁ + v₁ * y₁) ^ 2 + (u₂ * x₁ + v₂ * y₁) ^ 2
  let B := (-u₁ * y₁ + v₁ * x₁) ^ 2 + (-u₂ * y₁ + v₂ * x₁) ^ 2
  have hsum : A + B = fro * r := by dsimp [A, B, fro, r]; ring
  have hprod : detC ^ 2 * r ^ 2 ≤ A * B := by
    have hid : A * B - detC ^ 2 * r ^ 2 =
        ((u₁ * v₁ + u₂ * v₂) * (x₁ ^ 2 - y₁ ^ 2) -
          (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2) * x₁ * y₁) ^ 2 := by
      dsimp [A, B, detC, r]
      ring
    linarith [sq_nonneg ((u₁ * v₁ + u₂ * v₂) * (x₁ ^ 2 - y₁ ^ 2) -
      (u₁ ^ 2 + u₂ ^ 2 - v₁ ^ 2 - v₂ ^ 2) * x₁ * y₁)]
  have hdisc_r : 0 ≤ (fro ^ 2 - 4 * detC ^ 2) * r ^ 2 := by
    have hAB : (A - B) ^ 2 = (A + B) ^ 2 - 4 * (A * B) := by ring
    have hle : (A - B) ^ 2 ≤ (fro ^ 2 - 4 * detC ^ 2) * r ^ 2 := by
      calc (A - B) ^ 2 = (fro * r) ^ 2 - 4 * (A * B) := by rw [hAB, hsum]
        _ ≤ (fro * r) ^ 2 - 4 * (detC ^ 2 * r ^ 2) := by linarith
        _ = (fro ^ 2 - 4 * detC ^ 2) * r ^ 2 := by ring
    exact le_trans (sq_nonneg _) hle
  have hdiff_sq : (2 * A - fro * r) ^ 2 ≤ (√(fro ^ 2 - 4 * detC ^ 2) * r) ^ 2 := by
    by_cases hr0 : r = 0
    · have hx0 : x₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
      have hy0 : y₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
      simp [A, hr0, hx0, hy0]
    · have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
      have hdisc_nn : 0 ≤ fro ^ 2 - 4 * detC ^ 2 :=
        nonneg_of_mul_nonneg_left hdisc_r hr2_pos
      rw [mul_pow, Real.sq_sqrt hdisc_nn]
      have h2A : 2 * A - fro * r = A - B := by linarith
      rw [h2A]
      calc (A - B) ^ 2 = (fro * r) ^ 2 - 4 * (A * B) := by rw [← hsum]; ring
        _ ≤ (fro * r) ^ 2 - 4 * (detC ^ 2 * r ^ 2) := by linarith
        _ = (fro ^ 2 - 4 * detC ^ 2) * r ^ 2 := by ring
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hle_abs := (abs_le_of_sq_le_sq' hdiff_sq (mul_nonneg (Real.sqrt_nonneg _) hr_nn)).2
  linarith

private lemma boundary_quad_nonneg {a r u v : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let k2v := (1 - a) / 2
    let M := u ^ 2 + v ^ 2
    let H := u ^ 2 - v ^ 2
    let S := (1 - a ^ 2) * r + (1 - k2v) * M - a * H
    k2v ^ 2 * H ^ 2 +
      2 * k2v * r * ((1 + a ^ 2) * M - 2 * a * H + (1 - a ^ 2) * (2 * u * v)) ≤ S ^ 2 := by
  intro k2v M H S
  suffices hquad : 0 ≤ S ^ 2 - (k2v ^ 2 * H ^ 2 +
      2 * k2v * r * ((1 + a ^ 2) * M - 2 * a * H + (1 - a ^ 2) * (2 * u * v))) by linarith
  let c₂ : ℝ := (1 - a ^ 2) ^ 2
  let c₁_neg : ℝ := a ^ 2 * u ^ 2 - a ^ 2 * u * v - a ^ 2 * v ^ 2 - a * u ^ 2 - a * v ^ 2 + u * v
  let c₁ : ℝ := -2 * (1 - a) * c₁_neg
  let c₀ : ℝ := v ^ 2 * (1 + a) * ((1 - a) * u ^ 2 + 2 * a * v ^ 2)
  have hexpand : S ^ 2 - (k2v ^ 2 * H ^ 2 +
      2 * k2v * r * ((1 + a ^ 2) * M - 2 * a * H + (1 - a ^ 2) * (2 * u * v))) =
      c₂ * r ^ 2 + c₁ * r + c₀ := by
    dsimp [S, k2v, M, H, c₂, c₁, c₁_neg, c₀]
    ring
  rw [hexpand]
  have h1a : 0 ≤ 1 - a := by linarith
  have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
  rcases le_or_gt c₁_neg 0 with hc1_le | hc1_gt
  · have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; nlinarith
    have hc₂_nn : 0 ≤ c₂ := sq_nonneg _
    have h1 : 0 ≤ c₂ * r ^ 2 := mul_nonneg hc₂_nn (sq_nonneg r)
    have h2 : 0 ≤ c₁ * r := mul_nonneg hc₁_nn hr
    linarith
  · by_cases ha_eq1 : a = 1
    · have hc₂_0 : c₂ = 0 := by dsimp [c₂]; rw [ha_eq1]; norm_num
      have hc₁_0 : c₁ = 0 := by dsimp [c₁]; rw [ha_eq1]; norm_num
      rw [hc₂_0, hc₁_0, zero_mul, zero_mul, zero_add, zero_add]
      exact hc₀_nn
    · have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_eq1
      have hc₂_pos : 0 < c₂ := sq_pos_of_pos (by nlinarith)
      let f₂ : ℝ := a ^ 2 * u ^ 2 - 2 * a ^ 2 * u * v + a ^ 2 * v ^ 2 - a * u ^ 2 +
        3 * a * v ^ 2 + 2 * u * v + 2 * v ^ 2
      have hf₂_diff : f₂ - c₁_neg = v * (1 + a) * ((1 - a) * u + 2 * (1 + a) * v) := by
        dsimp [f₂, c₁_neg]
        ring
      have hf₂_nn : 0 ≤ f₂ := by
        have hdiff_nn : 0 ≤ v * (1 + a) * ((1 - a) * u + 2 * (1 + a) * v) := by positivity
        linarith
      have hdisc : 4 * c₂ * c₀ - c₁ ^ 2 =
          4 * a * (1 - a) ^ 2 * ((1 - a) * u ^ 2 + (1 + a) * v ^ 2) * f₂ := by
        dsimp [c₂, c₀, c₁, c₁_neg, f₂]
        ring
      have hdisc_nn : 0 ≤ 4 * c₂ * c₀ - c₁ ^ 2 := by rw [hdisc]; positivity
      have h4c2 : 4 * c₂ * (c₂ * r ^ 2 + c₁ * r + c₀) =
          (2 * c₂ * r + c₁) ^ 2 + (4 * c₂ * c₀ - c₁ ^ 2) := by ring
      have hprod_nn : 0 ≤ 4 * c₂ * (c₂ * r ^ 2 + c₁ * r + c₀) := by rw [h4c2]; positivity
      exact nonneg_of_mul_nonneg_right hprod_nn (by positivity)

private lemma cross_op_bound {lam k₂ k₃ a k2v : ℝ}
    (ha0 : 0 ≤ a) (ha_le1 : a ≤ 1) (hlam_sq : lam ^ 2 = a ^ 2)
    (hk₂ : k₂ ^ 2 = k2v) (hk₃ : k₃ ^ 2 = k2v) (hk2v_nn : 0 ≤ k2v)
    {sgn : ℝ} (hsgn_sq : sgn ^ 2 = 1) (hlam_eq : lam = sgn * a)
    (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    let r := x₁ ^ 2 + y₁ ^ 2
    let M := x₂ ^ 2 + y₂ ^ 2 + x₃ ^ 2 + y₃ ^ 2
    let H := sgn * 2 * (x₂ * y₃ - x₃ * y₂)
    let v0 := 2 * k₂ * k₃ * (x₂ * y₃ - x₃ * y₂)
    let v1 := -2 * k₂ * (lam * x₁ * x₂ + lam * y₁ * y₂ - x₁ * y₃ + x₃ * y₁)
    let v2 := -2 * k₃ * (lam * x₁ * x₃ + lam * y₁ * y₃ + x₁ * y₂ - x₂ * y₁)
    0 ≤ M ^ 2 - H ^ 2 ∧
      v0 ^ 2 + v1 ^ 2 + v2 ^ 2 ≤
        k2v ^ 2 * H ^ 2 +
          2 * k2v * r * ((1 + a ^ 2) * M - 2 * a * H + (1 - a ^ 2) * √(M ^ 2 - H ^ 2)) := by
  intro r M H v0 v1 v2
  have hMH_diff : M ^ 2 - H ^ 2 =
      ((x₂ ^ 2 - y₂ ^ 2 + x₃ ^ 2 - y₃ ^ 2) ^ 2 + (2 * x₂ * y₂ + 2 * x₃ * y₃) ^ 2) := by
    dsimp [M, H]
    linear_combination -4 * (x₂ * y₃ - x₃ * y₂) ^ 2 * hsgn_sq
  have hMH_nn : 0 ≤ M ^ 2 - H ^ 2 := by rw [hMH_diff]; positivity
  have hv0 : v0 ^ 2 = k2v ^ 2 * H ^ 2 := by
    dsimp [v0, H]
    calc (2 * k₂ * k₃ * (x₂ * y₃ - x₃ * y₂)) ^ 2
        = k₂ ^ 2 * k₃ ^ 2 * 4 * (x₂ * y₃ - x₃ * y₂) ^ 2 := by ring
      _ = k2v ^ 2 * 4 * (x₂ * y₃ - x₃ * y₂) ^ 2 := by rw [hk₂, hk₃]; ring
      _ = k2v ^ 2 * (sgn * 2 * (x₂ * y₃ - x₃ * y₂)) ^ 2 := by
        linear_combination -4 * k2v ^ 2 * (x₂ * y₃ - x₃ * y₂) ^ 2 * hsgn_sq
  let u₁ := lam * x₂ - y₃
  let v₁ := lam * y₂ + x₃
  let u₂ := lam * x₃ + y₂
  let v₂ := lam * y₃ - x₂
  have hv12_eq : v1 ^ 2 + v2 ^ 2 =
      4 * k2v * ((u₁ * x₁ + v₁ * y₁) ^ 2 + (u₂ * x₁ + v₂ * y₁) ^ 2) := by
    have hk2_4 : v1 ^ 2 = 4 * k₂ ^ 2 * (u₁ * x₁ + v₁ * y₁) ^ 2 := by dsimp [v1, u₁, v₁]; ring
    have hk3_4 : v2 ^ 2 = 4 * k₃ ^ 2 * (u₂ * x₁ + v₂ * y₁) ^ 2 := by dsimp [v2, u₂, v₂]; ring
    rw [hk2_4, hk3_4, hk₂, hk₃]
    ring
  have hop := twoByTwo_op_bound u₁ v₁ u₂ v₂ x₁ y₁
  dsimp only at hop
  have hfro : u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2 = (1 + a ^ 2) * M - 2 * a * H := by
    have hexp : u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2 =
        (1 + lam ^ 2) * M - 2 * lam * (2 * (x₂ * y₃ - x₃ * y₂)) := by
      dsimp [u₁, v₁, u₂, v₂, M]; ring
    rw [hexp, hlam_sq, hlam_eq]
    dsimp [H]
    ring
  have hdisc : (u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2) ^ 2 - 4 * (u₁ * v₂ - v₁ * u₂) ^ 2 =
      (1 - a ^ 2) ^ 2 * (M ^ 2 - H ^ 2) := by
    have hid : (u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2) ^ 2 - 4 * (u₁ * v₂ - v₁ * u₂) ^ 2 =
        (1 - lam ^ 2) ^ 2 * (M ^ 2 - 4 * (x₂ * y₃ - x₃ * y₂) ^ 2) := by
      dsimp [u₁, v₁, u₂, v₂, M]; ring
    have hH2 : H ^ 2 = 4 * (x₂ * y₃ - x₃ * y₂) ^ 2 := by
      dsimp [H]
      linear_combination 4 * (x₂ * y₃ - x₃ * y₂) ^ 2 * hsgn_sq
    rw [hid, ← hH2, hlam_sq]
  have h1a2_nn : 0 ≤ 1 - a ^ 2 := by
    have ha2 : a ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith) ha_le1
    linarith
  have hsqrt_disc : √((u₁ ^ 2 + v₁ ^ 2 + u₂ ^ 2 + v₂ ^ 2) ^ 2 - 4 * (u₁ * v₂ - v₁ * u₂) ^ 2) =
      (1 - a ^ 2) * √(M ^ 2 - H ^ 2) := by
    rw [hdisc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1a2_nn]
  let Q : ℝ := (1 + a ^ 2) * M - 2 * a * H + (1 - a ^ 2) * √(M ^ 2 - H ^ 2)
  have hopQ : (u₁ * x₁ + v₁ * y₁) ^ 2 + (u₂ * x₁ + v₂ * y₁) ^ 2 ≤ Q / 2 * r := by
    change _ ≤ ((1 + a ^ 2) * M - 2 * a * H + (1 - a ^ 2) * √(M ^ 2 - H ^ 2)) / 2 * r
    rw [← hfro, ← hsqrt_disc]
    exact hop
  have hmul : 4 * k2v * ((u₁ * x₁ + v₁ * y₁) ^ 2 + (u₂ * x₁ + v₂ * y₁) ^ 2) ≤ 2 * k2v * r * Q :=
    calc 4 * k2v * ((u₁ * x₁ + v₁ * y₁) ^ 2 + (u₂ * x₁ + v₂ * y₁) ^ 2)
        ≤ 4 * k2v * (Q / 2 * r) := mul_le_mul_of_nonneg_left hopQ (by positivity)
      _ = 2 * k2v * r * Q := by ring
  refine ⟨hMH_nn, ?_⟩
  calc v0 ^ 2 + v1 ^ 2 + v2 ^ 2
      = v0 ^ 2 + (v1 ^ 2 + v2 ^ 2) := add_assoc _ _ _
    _ = k2v ^ 2 * H ^ 2 + 4 * k2v * ((u₁ * x₁ + v₁ * y₁) ^ 2 + (u₂ * x₁ + v₂ * y₁) ^ 2) := by
        rw [hv0, hv12_eq]
    _ ≤ k2v ^ 2 * H ^ 2 + 2 * k2v * r * Q := add_le_add_right hmul _ |> fun h ↦ by linarith

private lemma boundary_algebraic_bound {lam k₂ k₃ : ℝ} (hlam : |lam| ≤ 1)
    (hk₂ : k₂ ^ 2 = (1 - |lam|) / 2) (hk₃ : k₃ ^ 2 = (1 - |lam|) / 2)
    (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    let sR : ℝ := (1 - lam ^ 2) * (x₁ ^ 2 + y₁ ^ 2) +
      (1 - k₂ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) + (1 - k₃ ^ 2) * (x₃ ^ 2 + y₃ ^ 2) -
      2 * lam * (x₂ * y₃ - x₃ * y₂)
    let v0 : ℝ := 2 * k₂ * k₃ * (x₂ * y₃ - x₃ * y₂)
    let v1 : ℝ := -2 * k₂ * (lam * x₁ * x₂ + lam * y₁ * y₂ - x₁ * y₃ + x₃ * y₁)
    let v2 : ℝ := -2 * k₃ * (lam * x₁ * x₃ + lam * y₁ * y₃ + x₁ * y₂ - x₂ * y₁)
    0 ≤ sR ∧ v0 ^ 2 + v1 ^ 2 + v2 ^ 2 ≤ sR ^ 2 := by
  intro sR v0 v1 v2
  set a : ℝ := |lam|
  have ha0 : 0 ≤ a := abs_nonneg lam
  have hlam_sq : lam ^ 2 = a ^ 2 := (sq_abs lam).symm
  let sgn : ℝ := if 0 ≤ lam then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hlam_eq : lam = sgn * a := by
    dsimp [sgn, a]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  set k2v : ℝ := (1 - a) / 2
  have hk2v_nn : 0 ≤ k2v := by dsimp [k2v]; linarith
  obtain ⟨hMH_nn, hv_le⟩ :=
    cross_op_bound ha0 hlam hlam_sq hk₂ hk₃ hk2v_nn hsgn_sq hlam_eq x₁ y₁ x₂ y₂ x₃ y₃
  set r : ℝ := x₁ ^ 2 + y₁ ^ 2
  set M : ℝ := x₂ ^ 2 + y₂ ^ 2 + x₃ ^ 2 + y₃ ^ 2
  set H : ℝ := sgn * 2 * (x₂ * y₃ - x₃ * y₂)
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hH_abs : |H| ≤ M := by
    have hsq : H ^ 2 ≤ M ^ 2 := by linarith
    exact abs_le.mpr ⟨(abs_le_of_sq_le_sq' hsq hM_nn).1, (abs_le_of_sq_le_sq' hsq hM_nn).2⟩
  let u : ℝ := √((M + H) / 2)
  let v : ℝ := √((M - H) / 2)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = (M + H) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hH_abs).1])
  have hv2 : v ^ 2 = (M - H) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hH_abs).2])
  have hM_uv : M = u ^ 2 + v ^ 2 := by linarith
  have hH_uv : H = u ^ 2 - v ^ 2 := by linarith
  have hsqrt_uv : √(M ^ 2 - H ^ 2) = 2 * u * v := by
    have hprod : (2 * u * v) ^ 2 = M ^ 2 - H ^ 2 := by
      calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
        _ = 4 * ((M + H) / 2) * ((M - H) / 2) := by rw [hu2, hv2]
        _ = M ^ 2 - H ^ 2 := by ring
    rw [← hprod, Real.sqrt_sq (by positivity)]
  have hsR_eq : sR = (1 - a ^ 2) * r + (1 - k2v) * M - a * H := by
    change (1 - lam ^ 2) * r + (1 - k₂ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) +
      (1 - k₃ ^ 2) * (x₃ ^ 2 + y₃ ^ 2) - 2 * lam * (x₂ * y₃ - x₃ * y₂) = _
    rw [hlam_sq, hk₂, hk₃, hlam_eq]
    dsimp only [M, H]
    ring
  have hsR_nn : 0 ≤ sR := by
    rw [hsR_eq]
    have ha2 : a ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith) hlam
    have h1a2 : 0 ≤ (1 - a ^ 2) * r := mul_nonneg (by linarith) hr_nn
    have hHM : H ≤ M := (abs_le.mp hH_abs).2
    have h2term : 0 ≤ (1 - k2v) * M - a * H := by
      have hk_def : 1 - k2v = (1 + a) / 2 := by dsimp [k2v]; ring
      rw [hk_def]
      have hdiff : ((1 + a) / 2) * M - a * H = ((1 - a) / 2) * M + a * (M - H) := by ring
      rw [hdiff]
      have h1a : 0 ≤ 1 - a := by linarith
      have hMH0 : 0 ≤ M - H := by linarith
      positivity
    linarith
  have hquad := boundary_quad_nonneg ha0 hlam hr_nn hu_nn hv_nn
  change k2v ^ 2 * (u ^ 2 - v ^ 2) ^ 2 +
    2 * k2v * r * ((1 + a ^ 2) * (u ^ 2 + v ^ 2) - 2 * a * (u ^ 2 - v ^ 2) +
      (1 - a ^ 2) * (2 * u * v)) ≤
    ((1 - a ^ 2) * r + (1 - k2v) * (u ^ 2 + v ^ 2) - a * (u ^ 2 - v ^ 2)) ^ 2 at hquad
  rw [← hM_uv, ← hH_uv, ← hsqrt_uv, ← hsR_eq] at hquad
  exact ⟨hsR_nn, le_trans hv_le hquad⟩

private lemma boundary_ks_lambda1_diag023 {lam k₂ k₃ : ℝ} (hlam : |lam| ≤ 1)
    (hk₂ : k₂ ^ 2 = (1 - |lam|) / 2) (hk₃ : k₃ ^ 2 = (1 - |lam|) / 2) :
    IsKadisonSchwarz
      (realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0])
        (Matrix.diagonal ![0, k₂, k₃])) := by
  refine ⟨isUnitalMap_realUnitalPauliMap _ _, fun X ↦ ?_⟩
  obtain ⟨⟨w₀, w⟩, rfl⟩ := pauliEquiv.surjective X
  rw [pauliEquiv_apply, ← sub_nonneg, special_ks_diff_coords, realPauli_nonneg_iff]
  dsimp only
  obtain ⟨hsR_nn, hbound⟩ :=
    boundary_algebraic_bound hlam hk₂ hk₃ (w 0).re (w 0).im (w 1).re (w 1).im (w 2).re (w 2).im
  set sR : ℝ := (1 - lam ^ 2) * ((w 0).re ^ 2 + (w 0).im ^ 2) +
    (1 - k₂ ^ 2) * ((w 1).re ^ 2 + (w 1).im ^ 2) +
    (1 - k₃ ^ 2) * ((w 2).re ^ 2 + (w 2).im ^ 2) -
    2 * lam * ((w 1).re * (w 2).im - (w 2).re * (w 1).im)
  set vVec : Fin 3 → ℝ :=
    ![2 * k₂ * k₃ * ((w 1).re * (w 2).im - (w 2).re * (w 1).im),
      -2 * k₂ * (lam * (w 0).re * (w 1).re + lam * (w 0).im * (w 1).im -
        (w 0).re * (w 2).im + (w 2).re * (w 0).im),
      -2 * k₃ * (lam * (w 0).re * (w 2).re + lam * (w 0).im * (w 2).im +
        (w 0).re * (w 1).im - (w 1).re * (w 0).im)]
  have hv2 : vVec 2 = -2 * k₃ * (lam * (w 0).re * (w 2).re + lam * (w 0).im * (w 2).im +
      (w 0).re * (w 1).im - (w 1).re * (w 0).im) := rfl
  have hnorm_sq : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm vVec‖ ^ 2 ≤ sR ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [WithLp.equiv_symm_apply, hv2, Real.norm_eq_abs, sq_abs]
    exact hbound
  exact (abs_le_of_sq_le_sq' hnorm_sq hsR_nn).2

/-- **Sharp Characterization of $\Phi_{(\lambda,0,0), (0, k_2, k_3)}$**: for any $\lambda \in
\mathbb{R}$ and $k_2, k_3 \in \mathbb{R}$ with $|k_2| = |k_3| = k \ge 0$, the unital qubit map
$\Phi = \mathrm{realUnitalPauliMap}\,(\lambda, 0, 0)\,\mathrm{diag}(0, k_2, k_3)$ is a
Kadison–Schwarz map if and only if $2 k^2 + |\lambda| \le 1$. -/
theorem isKadisonSchwarz_lambda1_diag023_iff {lam k₂ k₃ k : ℝ}
    (hk₂ : |k₂| = k) (hk₃ : |k₃| = k) :
    IsKadisonSchwarz
      (realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0])
        (Matrix.diagonal ![0, k₂, k₃])) ↔
      2 * k ^ 2 + |lam| ≤ 1 := by
  refine ⟨two_mul_sq_add_abs_le_one_of_isKadisonSchwarz hk₂ hk₃, fun hbound ↦ ?_⟩
  have hk_nn : 0 ≤ k := hk₂ ▸ abs_nonneg k₂
  have hlam_le : |lam| ≤ 1 := by nlinarith [sq_nonneg k]
  let k_max : ℝ := √((1 - |lam|) / 2)
  have hk_max_nn : 0 ≤ k_max := Real.sqrt_nonneg _
  have hk_max_sq : k_max ^ 2 = (1 - |lam|) / 2 := Real.sq_sqrt (by linarith)
  have hk_le_max : k ≤ k_max := by
    have hsq : k ^ 2 ≤ k_max ^ 2 := by rw [hk_max_sq]; linarith
    exact (abs_le_of_sq_le_sq' hsq hk_max_nn).2
  by_cases hmax0 : k_max = 0
  · have hk0 : k = 0 := le_antisymm (hmax0 ▸ hk_le_max) hk_nn
    have hk2_0 : k₂ = 0 := abs_eq_zero.mp (hk₂.trans hk0)
    have hk3_0 : k₃ = 0 := abs_eq_zero.mp (hk₃.trans hk0)
    have hlam1 : |lam| = 1 := by
      have hsq0 : (1 - |lam|) / 2 = 0 := by rw [← hk_max_sq, hmax0, sq, mul_zero]
      linarith
    subst hk2_0 hk3_0
    exact boundary_ks_lambda1_diag023 hlam_le (by rw [hlam1]; norm_num) (by rw [hlam1]; norm_num)
  · have hk_max_pos : 0 < k_max := lt_of_le_of_ne hk_max_nn (Ne.symm hmax0)
    let ε₂ : ℝ := if 0 ≤ k₂ then 1 else -1
    let ε₃ : ℝ := if 0 ≤ k₃ then 1 else -1
    have hε₂_sq : ε₂ ^ 2 = 1 := by dsimp [ε₂]; split_ifs <;> norm_num
    have hε₃_sq : ε₃ ^ 2 = 1 := by dsimp [ε₃]; split_ifs <;> norm_num
    have hk₂_eq : k₂ = ε₂ * k := by
      dsimp [ε₂]
      split_ifs with h
      · rw [← hk₂, abs_of_nonneg h, one_mul]
      · rw [← hk₂, abs_of_neg (not_le.mp h)]; ring
    have hk₃_eq : k₃ = ε₃ * k := by
      dsimp [ε₃]
      split_ifs with h
      · rw [← hk₃, abs_of_nonneg h, one_mul]
      · rw [← hk₃, abs_of_neg (not_le.mp h)]; ring
    let T_pos : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, ε₂ * k_max, ε₃ * k_max]
    let T_neg : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, -(ε₂ * k_max), -(ε₃ * k_max)]
    let lamVec : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0]
    have hKS_pos : IsKadisonSchwarz (realUnitalPauliMap lamVec T_pos) :=
      boundary_ks_lambda1_diag023 hlam_le
        (by rw [mul_pow, hε₂_sq, one_mul, hk_max_sq])
        (by rw [mul_pow, hε₃_sq, one_mul, hk_max_sq])
    have hKS_neg : IsKadisonSchwarz (realUnitalPauliMap lamVec T_neg) :=
      boundary_ks_lambda1_diag023 hlam_le
        (by rw [neg_sq, mul_pow, hε₂_sq, one_mul, hk_max_sq])
        (by rw [neg_sq, mul_pow, hε₃_sq, one_mul, hk_max_sq])
    let s : ℝ := k / k_max
    have hs0 : 0 ≤ s := div_nonneg hk_nn hk_max_pos.le
    have hs1 : s ≤ 1 := (div_le_one hk_max_pos).mpr hk_le_max
    let t₁ : ℝ := (1 + s) / 2
    let t₂ : ℝ := (1 - s) / 2
    have ht₁ : 0 ≤ t₁ := by dsimp [t₁]; linarith
    have ht₂ : 0 ≤ t₂ := by dsimp [t₂]; linarith
    have htsum : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; ring
    have htsub : (t₁ - t₂) * k_max = k := by
      have : t₁ - t₂ = s := by dsimp [t₁, t₂]; ring
      rw [this]
      exact div_mul_cancel₀ k hk_max_pos.ne'
    have hconv := convex_isKadisonSchwarz hKS_pos hKS_neg ht₁ ht₂ htsum
    have hlin : t₁ • realUnitalPauliMap lamVec T_pos + t₂ • realUnitalPauliMap lamVec T_neg =
        realUnitalPauliMap lamVec (Matrix.diagonal ![0, k₂, k₃]) := by
      refine LinearMap.ext fun X ↦ ?_
      obtain ⟨⟨w₀, w⟩, rfl⟩ := pauliEquiv.surjective X
      rw [pauliEquiv_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      have hc1 : t₁ • realUnitalPauliMap lamVec T_pos (pauliCombine w₀ w) =
          (t₁ : ℂ) • realUnitalPauliMap lamVec T_pos (pauliCombine w₀ w) := by
        ext a b; simp [Complex.real_smul]
      have hc2 : t₂ • realUnitalPauliMap lamVec T_neg (pauliCombine w₀ w) =
          (t₂ : ℂ) • realUnitalPauliMap lamVec T_neg (pauliCombine w₀ w) := by
        ext a b; simp [Complex.real_smul]
      rw [hc1, hc2, realUnitalPauliMap_pauliCombine, realUnitalPauliMap_pauliCombine,
        realUnitalPauliMap_pauliCombine, pauliCombine_smul, pauliCombine_smul, pauliCombine_add]
      congr 1
      · have htsumC : (t₁ : ℂ) + (t₂ : ℂ) = 1 := by exact_mod_cast htsum
        calc (t₁ : ℂ) * (w₀ + ∑ i : Fin 3, (lamVec i : ℂ) * w i) +
              (t₂ : ℂ) * (w₀ + ∑ i : Fin 3, (lamVec i : ℂ) * w i)
            = ((t₁ : ℂ) + (t₂ : ℂ)) * (w₀ + ∑ i : Fin 3, (lamVec i : ℂ) * w i) := by ring
          _ = w₀ + ∑ i : Fin 3, (lamVec i : ℂ) * w i := by rw [htsumC, one_mul]
      · ext i
        have htsubC : ((t₁ : ℂ) - (t₂ : ℂ)) * (k_max : ℂ) = (k : ℂ) := by exact_mod_cast htsub
        fin_cases i
        · simp [T_pos, T_neg, Fin.sum_univ_three]
        · have hp1 : T_pos 1 1 = ε₂ * k_max := rfl
          have hn1 : T_neg 1 1 = -(ε₂ * k_max) := rfl
          have hd1 : (Matrix.diagonal ![0, k₂, k₃] : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = ε₂ * k :=
            hk₂_eq
          simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
          have hp0 : T_pos 1 0 = 0 := rfl
          have hp2 : T_pos 1 2 = 0 := rfl
          have hn0 : T_neg 1 0 = 0 := rfl
          have hn2 : T_neg 1 2 = 0 := rfl
          have hd0 : (Matrix.diagonal ![0, k₂, k₃] : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 := rfl
          have hd2 : (Matrix.diagonal ![0, k₂, k₃] : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 := rfl
          rw [hp0, hp1, hp2, hn0, hn1, hn2, hd0, hd1, hd2]
          push_cast
          linear_combination (ε₂ : ℂ) * w 1 * htsubC
        · have hp2 : T_pos 2 2 = ε₃ * k_max := rfl
          have hn2 : T_neg 2 2 = -(ε₃ * k_max) := rfl
          have hd2 : (Matrix.diagonal ![0, k₂, k₃] : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = ε₃ * k :=
            hk₃_eq
          simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
          have hp0 : T_pos 2 0 = 0 := rfl
          have hp1 : T_pos 2 1 = 0 := rfl
          have hn0 : T_neg 2 0 = 0 := rfl
          have hn1 : T_neg 2 1 = 0 := rfl
          have hd0 : (Matrix.diagonal ![0, k₂, k₃] : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := rfl
          have hd1 : (Matrix.diagonal ![0, k₂, k₃] : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := rfl
          rw [hp0, hp1, hp2, hn0, hn1, hn2, hd0, hd1, hd2]
          push_cast
          linear_combination (ε₃ : ℂ) * w 2 * htsubC
    exact hlin ▸ hconv

/-- **Polar-Boundary Sufficiency Criterion**: for $\boldsymbol{\lambda} = (\lambda, 0, 0)$ and
$\mathbf{k} = (0, k_2, k_3)$ with $|k_2| = |k_3| = k$ and $\max\{m_1(|\lambda|, k),
m_4(|\lambda|, k)\} \le 1 - k^2$, the unital map $\Phi_{(\lambda, 0, 0), \mathrm{diag}(0, k_2,
k_3)}$ is a Kadison–Schwarz map. -/
theorem theorem_4_6_paper {lam k₂ k₃ k : ℝ} (hk₂ : |k₂| = k) (hk₃ : |k₃| = k)
    (hmax : max (paperM1 |lam| k) (paperM4 |lam| k) ≤ 1 - k ^ 2) :
    IsKadisonSchwarz
      (realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0])
        (Matrix.diagonal ![0, k₂, k₃])) := by
  rw [isKadisonSchwarz_lambda1_diag023_iff hk₂ hk₃]
  have hm1 : paperM1 |lam| k ≤ 1 - k ^ 2 := le_trans (le_max_left _ _) hmax
  rw [paperM1] at hm1
  linarith

end PolarAndSharpCharacterization

end Papers.arxiv_2509_16368
