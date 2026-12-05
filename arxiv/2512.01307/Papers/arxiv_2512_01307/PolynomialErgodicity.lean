module

public import Papers.arxiv_2512_01307.Defs

/-!
# Polynomial SDE Ergodicity Conditions (Example 3.1)

This module formalizes Example 3.1 (`\label{ex1}`, lines 710–727) of Hongyu Liu and Zhihui Liu,
*Inversions of stochastic processes from ergodic measures of Nonlinear SDEs* (`arXiv:2512.01307`),
*J. Inverse Ill-Posed Probl.* 34 (2026), no. 2, 321–332:

* **Example 3.1 (`\label{ex1}`, `polynomial_sde_satisfies_example1`)**: Verification that
  one-dimensional polynomial drift-diffusion pairs `b(x) = ∑_{i=0}^{2k+1} a_i x^i` and
  `σ(x) = ∑_{j=0}^{k+1} c_j x^j` (`k ≥ 1`) with leading-order negativity
  `2 a_{2k+1} + (k+1)^2 c_{k+1}^2 < 0` and nonvanishing `σ(x) ≠ 0` satisfy all four structural
  conditions `\eqref{mon-}`–`\eqref{non}` (`SatisfiesExample1Conditions1D`).

## Source correspondence

`SIP-20251201.tex` (`arXiv:2512.01307v1`), Example 3.1
(lines 710–727).

## Formalization notes

In Example 3.1 of `arXiv:2512.01307v1`, the stated leading-coefficient inequality
`2 a_{2k+1} + c_{k+1}^2 < 0` suffices for coercivity (Eq. (3.22)) but does not imply the coupled
monotonicity condition (Eq. (3.21)), and nondegeneracy (Eq. (3.24)) requires `σ(x) ≠ 0`
everywhere. Accordingly, `polynomial_sde_satisfies_example1` assumes
`2 a_{2k+1} + (k + 1)^2 c_{k+1}^2 < 0` and `∀ x, σ(x) ≠ 0`. See `README.md#formalization-notes`
Item 5.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_01307

/-! ### Polynomial growth, remainder, and geometric-sum bounds -/

private lemma abs_pow_le_one_add_pow {x : ℝ} {i m : ℕ} (him : i ≤ m) :
    |x| ^ i ≤ 1 + |x| ^ m := by
  rcases le_total |x| 1 with hle | hge
  · calc
      |x| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg x) hle
      _ ≤ 1 + |x| ^ m := le_add_of_nonneg_right (pow_nonneg (abs_nonneg x) m)
  · calc
      |x| ^ i ≤ |x| ^ m := pow_le_pow_right₀ hge him
      _ ≤ 1 + |x| ^ m := le_add_of_nonneg_left zero_le_one

private lemma abs_poly_le (N : ℕ) (coeff : ℕ → ℝ) (x : ℝ) :
    |∑ i ∈ Finset.range (N + 1), coeff i * x ^ i| ≤
      (∑ i ∈ Finset.range (N + 1), |coeff i|) * (1 + |x| ^ N) := by
  calc
    |∑ i ∈ Finset.range (N + 1), coeff i * x ^ i|
      ≤ ∑ i ∈ Finset.range (N + 1), |coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (N + 1), |coeff i| * |x| ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range (N + 1), |coeff i| * (1 + |x| ^ N) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left (abs_pow_le_one_add_pow him) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range (N + 1), |coeff i|) * (1 + |x| ^ N) := by
        rw [Finset.sum_mul]

private lemma poly_sub_eq_mul (N : ℕ) (coeff : ℕ → ℝ) (x y : ℝ) :
    (∑ i ∈ Finset.range (N + 1), coeff i * x ^ i) -
        (∑ i ∈ Finset.range (N + 1), coeff i * y ^ i) =
      (x - y) * ∑ i ∈ Finset.range N, coeff (i + 1) *
        ∑ r ∈ Finset.range (i + 1), x ^ r * y ^ (i - r) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, mul_one, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgeom : (∑ r ∈ Finset.range (i + 1), x ^ r * y ^ (i - r)) * (x - y) =
      x ^ (i + 1) - y ^ (i + 1) := by
    simpa [Nat.add_sub_cancel] using geom_sum₂_mul x y (i + 1)
  calc
    coeff (i + 1) * x ^ (i + 1) - coeff (i + 1) * y ^ (i + 1)
      = coeff (i + 1) * (x ^ (i + 1) - y ^ (i + 1)) := by ring
    _ = (x - y) * (coeff (i + 1) * ∑ r ∈ Finset.range (i + 1), x ^ r * y ^ (i - r)) := by
        rw [← hgeom]; ring

private lemma abs_monomial_prod_le {r i N : ℕ} (hri : r ≤ i) (hiN : i ≤ N) (x y : ℝ) :
    |x ^ r * y ^ (i - r)| ≤ 1 + |x| ^ N + |y| ^ N := by
  let M := max |x| |y|
  have hM : 0 ≤ M := le_trans (abs_nonneg x) (le_max_left _ _)
  have hxM : |x| ≤ M := le_max_left _ _
  have hyM : |y| ≤ M := le_max_right _ _
  calc
    |x ^ r * y ^ (i - r)|
      = |x| ^ r * |y| ^ (i - r) := by rw [abs_mul, abs_pow, abs_pow]
    _ ≤ M ^ r * M ^ (i - r) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hxM r)
          (pow_le_pow_left₀ (abs_nonneg y) hyM (i - r))
          (pow_nonneg (abs_nonneg y) _) (pow_nonneg hM _)
    _ = M ^ i := by rw [← pow_add, Nat.add_sub_of_le hri]
    _ ≤ 1 + M ^ N := by
        have hMabs : |M| = M := abs_of_nonneg hM
        simpa [hMabs] using abs_pow_le_one_add_pow (x := M) hiN
    _ ≤ 1 + |x| ^ N + |y| ^ N := by
        have hMN : M ^ N ≤ |x| ^ N + |y| ^ N := by
          rcases le_total |x| |y| with hxy | hyx
          · have : M = |y| := max_eq_right hxy
            rw [this]; linarith [pow_nonneg (abs_nonneg x) N]
          · have : M = |x| := max_eq_left hyx
            rw [this]; linarith [pow_nonneg (abs_nonneg y) N]
        linarith

private lemma oddGeomSum_lower {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    (1 / 2 : ℝ) * (x ^ (2 * k) + y ^ (2 * k)) ≤
      ∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r) := by
  have hx2k : x ^ (2 * k) = |x| ^ (2 * k) := by rw [pow_mul, ← sq_abs, ← pow_mul]
  have hy2k : y ^ (2 * k) = |y| ^ (2 * k) := by rw [pow_mul, ← sq_abs, ← pow_mul]
  rcases le_or_gt 0 (x * y) with hxy | hxy_lt
  · have hterm_nn : ∀ r ∈ Finset.range (2 * k + 1), 0 ≤ x ^ r * y ^ (2 * k - r) := by
      intro r hr
      have hrle : r ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hrem : 2 * k - (m + m) = 2 * (k - m) := by omega
        rw [hrem, show m + m = 2 * m by omega, pow_mul, pow_mul]
        exact mul_nonneg (pow_nonneg (sq_nonneg x) m) (pow_nonneg (sq_nonneg y) (k - m))
      · have hrem : 2 * k - (2 * m + 1) = 2 * (k - 1 - m) + 1 := by omega
        rw [hrem, pow_succ', pow_succ', pow_mul, pow_mul]
        have hrearr : (x * (x ^ 2) ^ m) * (y * (y ^ 2) ^ (k - 1 - m)) =
            (x * y) * ((x ^ 2) ^ m * (y ^ 2) ^ (k - 1 - m)) := by ring
        rw [hrearr]
        exact mul_nonneg hxy (mul_nonneg (pow_nonneg (sq_nonneg x) m)
          (pow_nonneg (sq_nonneg y) (k - 1 - m)))
    have h0_mem : 0 ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    have h2k_mem : 2 * k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    have hsum_ge : x ^ 0 * y ^ (2 * k - 0) + x ^ (2 * k) * y ^ (2 * k - 2 * k) ≤
        ∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r) := by
      have hsub := Finset.add_sum_erase (Finset.range (2 * k + 1))
        (fun r ↦ x ^ r * y ^ (2 * k - r)) h0_mem
      have h2k_in : 2 * k ∈ (Finset.range (2 * k + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, h2k_mem⟩
      have hsub2 := Finset.add_sum_erase ((Finset.range (2 * k + 1)).erase 0)
        (fun r ↦ x ^ r * y ^ (2 * k - r)) h2k_in
      have hrest_nn : 0 ≤ ∑ r ∈ ((Finset.range (2 * k + 1)).erase 0).erase (2 * k),
          x ^ r * y ^ (2 * k - r) :=
        Finset.sum_nonneg fun r hr ↦
          hterm_nn r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
      linarith
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one] at hsum_ge
    have hnn : 0 ≤ x ^ (2 * k) + y ^ (2 * k) := by
      rw [hx2k, hy2k]; positivity
    linarith
  · have hne : x - y ≠ 0 := by
      intro heq
      have : x = y := sub_eq_zero.mp heq
      subst this
      nlinarith [sq_nonneg x]
    let u := |x|
    let v := |y|
    have hu : 0 < u := abs_pos.mpr (left_ne_zero_of_mul hxy_lt.ne)
    have hv : 0 < v := abs_pos.mpr (right_ne_zero_of_mul hxy_lt.ne)
    have huv : 0 < u + v := by linarith
    have hgeom : (x - y) ^ 2 * (∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r)) =
        (x ^ (2 * k + 1) - y ^ (2 * k + 1)) * (x - y) := by
      have hg : (∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r)) * (x - y) =
          x ^ (2 * k + 1) - y ^ (2 * k + 1) := by
        simpa [Nat.add_sub_cancel] using geom_sum₂_mul x y (2 * k + 1)
      calc
        (x - y) ^ 2 * (∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r))
          = ((∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r)) * (x - y)) * (x - y) := by
              ring
        _ = (x ^ (2 * k + 1) - y ^ (2 * k + 1)) * (x - y) := by rw [hg]
    have hopp : (x - y) ^ 2 = (u + v) ^ 2 ∧
        (x ^ (2 * k + 1) - y ^ (2 * k + 1)) * (x - y) =
          (u ^ (2 * k + 1) + v ^ (2 * k + 1)) * (u + v) := by
      rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
      · have hygt : 0 < y := by nlinarith
        have hux : u = -x := abs_of_neg hxlt
        have hvy : v = y := abs_of_pos hygt
        have hxp : x ^ (2 * k + 1) = -(u ^ (2 * k + 1)) := by
          rw [hux, Odd.neg_pow ⟨k, rfl⟩, neg_neg]
        have hyp : y ^ (2 * k + 1) = v ^ (2 * k + 1) := by rw [hvy]
        rw [hxp, hyp, show x = -u by linarith, show y = v by linarith]
        refine ⟨?_, ?_⟩ <;> ring
      · exfalso; simp at hxy_lt
      · have hylt : y < 0 := by nlinarith
        have hux : u = x := abs_of_pos hxgt
        have hvy : v = -y := abs_of_neg hylt
        have hxp : x ^ (2 * k + 1) = u ^ (2 * k + 1) := by rw [hux]
        have hyp : y ^ (2 * k + 1) = -(v ^ (2 * k + 1)) := by
          rw [hvy, Odd.neg_pow ⟨k, rfl⟩, neg_neg]
        rw [hxp, hyp, show x = u by linarith, show y = -v by linarith]
        refine ⟨?_, ?_⟩ <;> ring
    have hrearr : (u ^ (2 * k) + v ^ (2 * k)) * (u + v) ≤
        2 * (u ^ (2 * k + 1) + v ^ (2 * k + 1)) := by
      have hmon : 0 ≤ (u ^ (2 * k) - v ^ (2 * k)) * (u - v) := by
        rcases le_total u v with huv_le | hvu_le
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (pow_le_pow_left₀ hu.le huv_le _)) (sub_nonpos.mpr huv_le)
        · exact mul_nonneg
            (sub_nonneg.mpr (pow_le_pow_left₀ hv.le hvu_le _)) (sub_nonneg.mpr hvu_le)
      have hpowu : u ^ (2 * k + 1) = u ^ (2 * k) * u := pow_succ u (2 * k)
      have hpowv : v ^ (2 * k + 1) = v ^ (2 * k) * v := pow_succ v (2 * k)
      linarith
    rw [hx2k, hy2k]
    change (1 / 2 : ℝ) * (u ^ (2 * k) + v ^ (2 * k)) ≤ _
    rw [hopp.1, hopp.2] at hgeom
    have hsq_pos : 0 < (u + v) ^ 2 := sq_pos_of_pos huv
    rw [← mul_le_mul_iff_of_pos_left hsq_pos, hgeom]
    calc
      (u + v) ^ 2 * ((1 / 2 : ℝ) * (u ^ (2 * k) + v ^ (2 * k)))
        = (1 / 2 : ℝ) * (u + v) * ((u ^ (2 * k) + v ^ (2 * k)) * (u + v)) := by ring
      _ ≤ (1 / 2 : ℝ) * (u + v) * (2 * (u ^ (2 * k + 1) + v ^ (2 * k + 1))) :=
          mul_le_mul_of_nonneg_left hrearr (by positivity)
      _ = (u ^ (2 * k + 1) + v ^ (2 * k + 1)) * (u + v) := by ring

private lemma evenGeomSumSq_le {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) ^ 2 ≤
      ((k + 1 : ℝ) ^ 2) * ∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r) := by
  have hx2k : x ^ (2 * k) = |x| ^ (2 * k) := by rw [pow_mul, ← sq_abs, ← pow_mul]
  have hy2k : y ^ (2 * k) = |y| ^ (2 * k) := by rw [pow_mul, ← sq_abs, ← pow_mul]
  have hsq_le : (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) ^ 2 ≤
      ((k + 1 : ℝ) ^ 2) * (x ^ (2 * k) + y ^ (2 * k)) := by
    let M := max |x| |y|
    have hM : 0 ≤ M := le_trans (abs_nonneg x) (le_max_left _ _)
    have hsum_abs : |∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)| ≤
        (k + 1 : ℝ) * M ^ k := by
      calc
        |∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)|
          ≤ ∑ r ∈ Finset.range (k + 1), |x ^ r * y ^ (k - r)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range (k + 1), M ^ k := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            calc
              |x ^ r * y ^ (k - r)| = |x| ^ r * |y| ^ (k - r) := by rw [abs_mul, abs_pow, abs_pow]
              _ ≤ M ^ r * M ^ (k - r) :=
                  mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ _) r)
                    (pow_le_pow_left₀ (abs_nonneg y) (le_max_right _ _) (k - r))
                    (pow_nonneg (abs_nonneg y) _) (pow_nonneg hM _)
              _ = M ^ k := by rw [← pow_add, Nat.add_sub_of_le hrk]
        _ = (k + 1 : ℝ) * M ^ k := by simp
    have hsq1 : (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) ^ 2 ≤
        ((k + 1 : ℝ) * M ^ k) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    have hM2k : M ^ (2 * k) ≤ x ^ (2 * k) + y ^ (2 * k) := by
      rw [hx2k, hy2k]
      rcases le_total |x| |y| with hxy | hyx
      · have : M = |y| := max_eq_right hxy
        rw [this]; linarith [pow_nonneg (abs_nonneg x) (2 * k)]
      · have : M = |x| := max_eq_left hyx
        rw [this]; linarith [pow_nonneg (abs_nonneg y) (2 * k)]
    calc
      (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) ^ 2
        ≤ ((k + 1 : ℝ) * M ^ k) ^ 2 := hsq1
      _ = ((k + 1 : ℝ) ^ 2) * M ^ (2 * k) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ ((k + 1 : ℝ) ^ 2) * (x ^ (2 * k) + y ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left hM2k (sq_nonneg _)
  rcases le_or_gt 0 (x * y) with hxy | hxy_lt
  · have hterm_nn : ∀ r ∈ Finset.range (2 * k + 1), 0 ≤ x ^ r * y ^ (2 * k - r) := by
      intro r hr
      have hrle : r ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hrem : 2 * k - (m + m) = 2 * (k - m) := by omega
        rw [hrem, show m + m = 2 * m by omega, pow_mul, pow_mul]
        exact mul_nonneg (pow_nonneg (sq_nonneg x) m) (pow_nonneg (sq_nonneg y) (k - m))
      · have hrem : 2 * k - (2 * m + 1) = 2 * (k - 1 - m) + 1 := by omega
        rw [hrem, pow_succ', pow_succ', pow_mul, pow_mul]
        have hrearr : (x * (x ^ 2) ^ m) * (y * (y ^ 2) ^ (k - 1 - m)) =
            (x * y) * ((x ^ 2) ^ m * (y ^ 2) ^ (k - 1 - m)) := by ring
        rw [hrearr]
        exact mul_nonneg hxy (mul_nonneg (pow_nonneg (sq_nonneg x) m)
          (pow_nonneg (sq_nonneg y) (k - 1 - m)))
    have h0_mem : 0 ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    have h2k_mem : 2 * k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    have hsum_ge : x ^ (2 * k) + y ^ (2 * k) ≤
        ∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r) := by
      have hsub := Finset.add_sum_erase (Finset.range (2 * k + 1))
        (fun r ↦ x ^ r * y ^ (2 * k - r)) h0_mem
      have h2k_in : 2 * k ∈ (Finset.range (2 * k + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, h2k_mem⟩
      have hsub2 := Finset.add_sum_erase ((Finset.range (2 * k + 1)).erase 0)
        (fun r ↦ x ^ r * y ^ (2 * k - r)) h2k_in
      have hrest_nn : 0 ≤ ∑ r ∈ ((Finset.range (2 * k + 1)).erase 0).erase (2 * k),
          x ^ r * y ^ (2 * k - r) :=
        Finset.sum_nonneg fun r hr ↦
          hterm_nn r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one] at hsub hsub2
      linarith
    exact hsq_le.trans (mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg _))
  · have hne : x - y ≠ 0 := by
      intro heq
      have : x = y := sub_eq_zero.mp heq
      subst this
      nlinarith [sq_nonneg x]
    let u := |x|
    let v := |y|
    have hu : 0 < u := abs_pos.mpr (left_ne_zero_of_mul hxy_lt.ne)
    have hv : 0 < v := abs_pos.mpr (right_ne_zero_of_mul hxy_lt.ne)
    have huv : 0 < u + v := by linarith
    have hsum_alt : |∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)| ≤ u ^ k + v ^ k := by
      have hmul_abs : |∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)| * |x - y| =
          |x ^ (k + 1) - y ^ (k + 1)| := by
        rw [← abs_mul]
        have hg : (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) * (x - y) =
            x ^ (k + 1) - y ^ (k + 1) := by
          simpa [Nat.add_sub_cancel] using geom_sum₂_mul x y (k + 1)
        rw [hg]
      have hxy_abs : |x - y| = u + v := by
        rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
        · have hygt : 0 < y := by nlinarith
          dsimp only [u, v]
          rw [abs_of_neg hxlt, abs_of_pos hygt, abs_of_neg (by linarith)]
          ring
        · exfalso; simp at hxy_lt
        · have hylt : y < 0 := by nlinarith
          dsimp only [u, v]
          rw [abs_of_pos hxgt, abs_of_neg hylt, abs_of_pos (by linarith)]
          ring
      have hnum_le : |x ^ (k + 1) - y ^ (k + 1)| ≤ (u ^ k + v ^ k) * (u + v) := by
        calc
          |x ^ (k + 1) - y ^ (k + 1)|
            ≤ |x ^ (k + 1)| + |y ^ (k + 1)| := abs_sub _ _
          _ = u ^ (k + 1) + v ^ (k + 1) := by rw [abs_pow, abs_pow]
          _ ≤ (u ^ k + v ^ k) * (u + v) := by
              rw [pow_succ u k, pow_succ v k]
              nlinarith [pow_nonneg hu.le k, pow_nonneg hv.le k]
      rw [hxy_abs] at hmul_abs
      exact le_of_mul_le_mul_right (hmul_abs.symm ▸ hnum_le) huv
    have hS₂_le : (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) ^ 2 ≤
        2 * (x ^ (2 * k) + y ^ (2 * k)) := by
      have h1 : (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) ^ 2 ≤ (u ^ k + v ^ k) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r))])
          hsum_alt
      have h2 : (u ^ k + v ^ k) ^ 2 ≤ 2 * (u ^ (2 * k) + v ^ (2 * k)) := by
        have hu2 : u ^ (2 * k) = (u ^ k) ^ 2 := by rw [← pow_mul]; ring
        have hv2 : v ^ (2 * k) = (v ^ k) ^ 2 := by rw [← pow_mul]; ring
        rw [hu2, hv2]
        nlinarith [sq_nonneg (u ^ k - v ^ k)]
      rw [hx2k, hy2k]
      exact h1.trans h2
    have h4_le : (4 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hS₁_nn : 0 ≤ ∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r) := by
      have hnn : 0 ≤ (1 / 2 : ℝ) * (x ^ (2 * k) + y ^ (2 * k)) := by
        rw [hx2k, hy2k]; positivity
      exact hnn.trans (oddGeomSum_lower hk x y)
    calc
      (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) ^ 2
        ≤ 2 * (x ^ (2 * k) + y ^ (2 * k)) := hS₂_le
      _ = 4 * ((1 / 2 : ℝ) * (x ^ (2 * k) + y ^ (2 * k))) := by ring
      _ ≤ 4 * ∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r) :=
          mul_le_mul_of_nonneg_left (oddGeomSum_lower hk x y) (by norm_num)
      _ ≤ ((k + 1 : ℝ) ^ 2) * ∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r) :=
          mul_le_mul_of_nonneg_right h4_le hS₁_nn

/-! ### Growth, coercivity, and monotonicity for Example 3.1 -/

private lemma poly_example1_growth (k : ℕ) (a : ℕ → ℝ) :
    ∃ L₃ L₄ q : ℝ, 0 < L₃ ∧ 0 < L₄ ∧ 0 < q ∧
      ∀ x : ℝ,
        |∑ i ∈ Finset.range (2 * k + 2), a i * x ^ i| ≤ L₃ + L₄ * |x| ^ q := by
  let Sb : ℝ := ∑ i ∈ Finset.range (2 * k + 2), |a i|
  have hSb_nn : 0 ≤ Sb := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨Sb + 1, Sb + 1, (2 * k + 1 : ℕ), by positivity, by positivity,
    by positivity, fun x ↦ ?_⟩
  rw [Real.rpow_natCast]
  have hbound := abs_poly_le (2 * k + 1) a x
  have h1 : Sb * (1 + |x| ^ (2 * k + 1)) ≤ (Sb + 1) + (Sb + 1) * |x| ^ (2 * k + 1) := by
    nlinarith [pow_nonneg (abs_nonneg x) (2 * k + 1)]
  exact hbound.trans h1

private lemma poly_example1_coercive {k : ℕ} (hk : 1 ≤ k) (a c : ℕ → ℝ)
    (hα : 2 * a (2 * k + 1) + (c (k + 1)) ^ 2 < 0) :
    ∃ L₁ L₂ : ℝ, 0 < L₁ ∧ 0 < L₂ ∧
      ∀ x : ℝ,
        2 * ((∑ i ∈ Finset.range (2 * k + 2), a i * x ^ i) * x) +
          (∑ j ∈ Finset.range (k + 2), c j * x ^ j) ^ 2 ≤ L₁ - L₂ * x ^ 2 := by
  let b : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range (2 * k + 2), a i * x ^ i
  let σ : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (k + 2), c j * x ^ j
  let α : ℝ := 2 * a (2 * k + 1) + (c (k + 1)) ^ 2
  let b_rem : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range (2 * k + 1), a i * x ^ i
  let σ_rem : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (k + 1), c j * x ^ j
  let Sb_rem : ℝ := ∑ i ∈ Finset.range (2 * k + 1), |a i|
  let Sσ_rem : ℝ := ∑ j ∈ Finset.range (k + 1), |c j|
  have hSb_rem_nn : 0 ≤ Sb_rem := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSσ_rem_nn : 0 ≤ Sσ_rem := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let CR : ℝ := 4 * Sb_rem + 4 * |c (k + 1)| * Sσ_rem + 6 * Sσ_rem ^ 2 + 1
  have hCR_pos : 0 < CR := by positivity
  have hcoe_decomp : ∀ x : ℝ,
      2 * (b x * x) + (σ x) ^ 2 ≤ α * x ^ (2 * k + 2) + CR * (1 + |x| ^ (2 * k + 1)) := by
    intro x
    have hb_split : b x = b_rem x + a (2 * k + 1) * x ^ (2 * k + 1) :=
      Finset.sum_range_succ _ (2 * k + 1)
    have hσ_split : σ x = σ_rem x + c (k + 1) * x ^ (k + 1) :=
      Finset.sum_range_succ _ (k + 1)
    have hid : 2 * (b x * x) + (σ x) ^ 2 =
        α * x ^ (2 * k + 2) +
          (2 * b_rem x * x + 2 * c (k + 1) * x ^ (k + 1) * σ_rem x + (σ_rem x) ^ 2) := by
      rw [hb_split, hσ_split]
      dsimp only [α]
      have hp1 : x ^ (2 * k + 1) * x = x ^ (2 * k + 2) := (pow_succ x (2 * k + 1)).symm
      have hp2 : (x ^ (k + 1)) ^ 2 = x ^ (2 * k + 2) := by
        rw [← pow_mul]; congr 1; omega
      calc
        2 * ((b_rem x + a (2 * k + 1) * x ^ (2 * k + 1)) * x) +
            (σ_rem x + c (k + 1) * x ^ (k + 1)) ^ 2
          = 2 * a (2 * k + 1) * (x ^ (2 * k + 1) * x) + (c (k + 1)) ^ 2 * (x ^ (k + 1)) ^ 2 +
              (2 * b_rem x * x + 2 * c (k + 1) * x ^ (k + 1) * σ_rem x + (σ_rem x) ^ 2) := by ring
        _ = (2 * a (2 * k + 1) + (c (k + 1)) ^ 2) * x ^ (2 * k + 2) +
              (2 * b_rem x * x + 2 * c (k + 1) * x ^ (k + 1) * σ_rem x + (σ_rem x) ^ 2) := by
              rw [hp1, hp2]; ring
    have hb_rem_le : |b_rem x| ≤ Sb_rem * (1 + |x| ^ (2 * k)) := abs_poly_le (2 * k) a x
    have hσ_rem_le : |σ_rem x| ≤ Sσ_rem * (1 + |x| ^ k) := abs_poly_le k c x
    have h1 : |2 * b_rem x * x| ≤ 4 * Sb_rem * (1 + |x| ^ (2 * k + 1)) := by
      have hx1 : |x| ≤ 1 + |x| ^ (2 * k + 1) := by
        simpa using abs_pow_le_one_add_pow (x := x) (i := 1) (m := 2 * k + 1) (by omega)
      have hx2k1 : |x| ^ (2 * k) * |x| = |x| ^ (2 * k + 1) := (pow_succ |x| (2 * k)).symm
      calc
        |2 * b_rem x * x| = 2 * |b_rem x| * |x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * (Sb_rem * (1 + |x| ^ (2 * k))) * |x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_rem_le (by norm_num))
              (abs_nonneg x)
        _ = 2 * Sb_rem * (|x| + |x| ^ (2 * k + 1)) := by
            rw [← hx2k1]; ring
        _ ≤ 2 * Sb_rem * (2 * (1 + |x| ^ (2 * k + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
        _ = 4 * Sb_rem * (1 + |x| ^ (2 * k + 1)) := by ring
    have h2 : |2 * c (k + 1) * x ^ (k + 1) * σ_rem x| ≤
        4 * |c (k + 1)| * Sσ_rem * (1 + |x| ^ (2 * k + 1)) := by
      have hxk1 : |x| ^ (k + 1) ≤ 1 + |x| ^ (2 * k + 1) :=
        abs_pow_le_one_add_pow (by omega)
      have hx2k1 : |x| ^ (k + 1) * |x| ^ k = |x| ^ (2 * k + 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        |2 * c (k + 1) * x ^ (k + 1) * σ_rem x|
          = 2 * |c (k + 1)| * |x| ^ (k + 1) * |σ_rem x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_pow,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * |c (k + 1)| * |x| ^ (k + 1) * (Sσ_rem * (1 + |x| ^ k)) :=
            mul_le_mul_of_nonneg_left hσ_rem_le (by positivity)
        _ = 2 * |c (k + 1)| * Sσ_rem * (|x| ^ (k + 1) + |x| ^ (2 * k + 1)) := by
            rw [← hx2k1]; ring
        _ ≤ 2 * |c (k + 1)| * Sσ_rem * (2 * (1 + |x| ^ (2 * k + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
        _ = 4 * |c (k + 1)| * Sσ_rem * (1 + |x| ^ (2 * k + 1)) := by ring
    have h3 : |(σ_rem x) ^ 2| ≤ 6 * Sσ_rem ^ 2 * (1 + |x| ^ (2 * k + 1)) := by
      have hx2k : |x| ^ (2 * k) ≤ 1 + |x| ^ (2 * k + 1) :=
        abs_pow_le_one_add_pow (by omega)
      have hsq_bound : (1 + |x| ^ k) ^ 2 ≤ 6 * (1 + |x| ^ (2 * k + 1)) := by
        have h1k : |x| ^ k ≤ 1 + |x| ^ (2 * k) := abs_pow_le_one_add_pow (by omega)
        have hpow2k : (|x| ^ k) ^ 2 = |x| ^ (2 * k) := by rw [← pow_mul]; ring
        have hpow_nn : 0 ≤ |x| ^ (2 * k + 1) := pow_nonneg (abs_nonneg x) _
        rw [show (1 + |x| ^ k) ^ 2 = 1 + 2 * |x| ^ k + (|x| ^ k) ^ 2 by ring, hpow2k]
        linarith
      calc
        |(σ_rem x) ^ 2| = |σ_rem x| ^ 2 := abs_pow _ 2
        _ ≤ (Sσ_rem * (1 + |x| ^ k)) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (σ_rem x)]) hσ_rem_le
        _ = Sσ_rem ^ 2 * (1 + |x| ^ k) ^ 2 := by ring
        _ ≤ Sσ_rem ^ 2 * (6 * (1 + |x| ^ (2 * k + 1))) :=
            mul_le_mul_of_nonneg_left hsq_bound (sq_nonneg _)
        _ = 6 * Sσ_rem ^ 2 * (1 + |x| ^ (2 * k + 1)) := by ring
    rw [hid]
    have hrem_abs :
        2 * b_rem x * x + 2 * c (k + 1) * x ^ (k + 1) * σ_rem x + (σ_rem x) ^ 2 ≤
          CR * (1 + |x| ^ (2 * k + 1)) := by
      have htri : |2 * b_rem x * x + 2 * c (k + 1) * x ^ (k + 1) * σ_rem x + (σ_rem x) ^ 2| ≤
          |2 * b_rem x * x| + |2 * c (k + 1) * x ^ (k + 1) * σ_rem x| + |(σ_rem x) ^ 2| := by
        linarith [abs_add_le (2 * b_rem x * x + 2 * c (k + 1) * x ^ (k + 1) * σ_rem x)
          ((σ_rem x) ^ 2),
          abs_add_le (2 * b_rem x * x) (2 * c (k + 1) * x ^ (k + 1) * σ_rem x)]
      have hnonneg_fac : 0 ≤ 1 + |x| ^ (2 * k + 1) := by positivity
      dsimp only [CR]
      linarith [le_abs_self (2 * b_rem x * x + 2 * c (k + 1) * x ^ (k + 1) * σ_rem x +
        (σ_rem x) ^ 2)]
    linarith
  let M_coe : ℝ := max 1 (2 * (CR + 1) / (-α))
  have hM_coe1 : 1 ≤ M_coe := le_max_left _ _
  have hM_coe_pos : 0 < M_coe := by linarith
  let L₁ : ℝ := CR + M_coe ^ 2 + CR * (1 + M_coe ^ (2 * k + 1)) + 1
  refine ⟨L₁, 1, by dsimp only [L₁]; positivity, zero_lt_one, fun x ↦ ?_⟩
  have hx_even : x ^ (2 * k + 2) = |x| ^ (2 * k + 2) := by
    have heq : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [heq, pow_mul x 2 (k + 1), ← sq_abs, pow_mul |x| 2 (k + 1)]
  have hx_sq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rcases le_total |x| M_coe with hle | hge
  · have hα_nonpos : α * x ^ (2 * k + 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hα.le (by rw [hx_even]; positivity)
    have hx2_le : x ^ 2 ≤ M_coe ^ 2 := by
      rw [hx_sq]; exact pow_le_pow_left₀ (abs_nonneg x) hle 2
    have hx2k1_le : |x| ^ (2 * k + 1) ≤ M_coe ^ (2 * k + 1) :=
      pow_le_pow_left₀ (abs_nonneg x) hle (2 * k + 1)
    have hCR_le : CR * (1 + |x| ^ (2 * k + 1)) ≤ CR * (1 + M_coe ^ (2 * k + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hCR_pos.le
    dsimp only [L₁]
    linarith [hcoe_decomp x]
  · have hx1 : 1 ≤ |x| := hM_coe1.trans hge
    have hx2_le : x ^ 2 ≤ |x| ^ (2 * k + 1) := by
      rw [hx_sq]; exact pow_le_pow_right₀ hx1 (by omega)
    have hM_bound : 2 * (CR + 1) ≤ (-α) * |x| := by
      have hdiv : 2 * (CR + 1) / (-α) ≤ |x| := (le_max_right _ _).trans hge
      have hnegα : 0 < -α := neg_pos.mpr hα
      rw [div_le_iff₀ hnegα] at hdiv
      linarith
    have hx2k2 : |x| ^ (2 * k + 2) = |x| * |x| ^ (2 * k + 1) := pow_succ' |x| (2 * k + 1)
    have hlead_dom : α * x ^ (2 * k + 2) ≤ -2 * (CR + 1) * |x| ^ (2 * k + 1) := by
      rw [hx_even, hx2k2]
      have hpow_nn : 0 ≤ |x| ^ (2 * k + 1) := pow_nonneg (abs_nonneg x) _
      nlinarith
    have hpow_ge1 : 1 ≤ |x| ^ (2 * k + 1) := one_le_pow₀ hx1
    dsimp only [L₁]
    have hM2_nn : 0 ≤ M_coe ^ 2 := sq_nonneg _
    have hCM_nn : 0 ≤ CR * (1 + M_coe ^ (2 * k + 1)) := by positivity
    nlinarith [hcoe_decomp x]

private lemma poly_example1_monotone {k : ℕ} (hk : 1 ≤ k) (a c : ℕ → ℝ)
    (hlead : 2 * a (2 * k + 1) + ((k + 1 : ℝ) ^ 2) * (c (k + 1)) ^ 2 < 0) :
    ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ x y : ℝ,
        2 * (((∑ i ∈ Finset.range (2 * k + 2), a i * x ^ i) -
          (∑ i ∈ Finset.range (2 * k + 2), a i * y ^ i)) * (x - y)) +
        ((∑ j ∈ Finset.range (k + 2), c j * x ^ j) -
          (∑ j ∈ Finset.range (k + 2), c j * y ^ j)) ^ 2 ≤ L₀ * (x - y) ^ 2 := by
  let b : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range (2 * k + 2), a i * x ^ i
  let σ : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (k + 2), c j * x ^ j
  let C_b_rem : ℝ := ∑ i ∈ Finset.range (2 * k), |a (i + 1)| * (i + 1 : ℝ)
  let C_σ_rem : ℝ := ∑ j ∈ Finset.range k, |c (j + 1)| * (j + 1 : ℝ)
  let C_σ_lead : ℝ := |c (k + 1)| * (k + 1 : ℝ)
  have hCb_nn : 0 ≤ C_b_rem := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCσ_nn : 0 ≤ C_σ_rem := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCσl_nn : 0 ≤ C_σ_lead := by positivity
  obtain ⟨γ, hγ, hγ_eq⟩ :
      ∃ γ : ℝ, γ < 0 ∧ γ = 2 * a (2 * k + 1) + ((k + 1 : ℝ) ^ 2) * (c (k + 1)) ^ 2 :=
    ⟨_, hlead, rfl⟩
  obtain ⟨CP, hCP_pos, hCP_eq⟩ :
      ∃ CP : ℝ, 0 < CP ∧ CP = 2 * C_b_rem + 2 * C_σ_lead * C_σ_rem + C_σ_rem ^ 2 + 1 :=
    ⟨_, by positivity, rfl⟩
  let R_mon : ℝ := max 1 (18 * CP / (-γ))
  have hR_ge1 : 1 ≤ R_mon := le_max_left _ _
  have hR_pos : 0 < R_mon := by linarith
  let L₀ : ℝ := 9 * CP * R_mon ^ (2 * k - 1) + 1
  refine ⟨L₀, by dsimp only [L₀]; positivity, fun x y ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · let S₁ : ℝ := ∑ r ∈ Finset.range (2 * k + 1), x ^ r * y ^ (2 * k - r)
    let S₂ : ℝ := (∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)) ^ 2
    let Qb_rem : ℝ := ∑ i ∈ Finset.range (2 * k), a (i + 1) *
      ∑ r ∈ Finset.range (i + 1), x ^ r * y ^ (i - r)
    let Qσ_rem : ℝ := ∑ j ∈ Finset.range k, c (j + 1) *
      ∑ r ∈ Finset.range (j + 1), x ^ r * y ^ (j - r)
    let Qσ_lead : ℝ := c (k + 1) * ∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)
    have hb_diff : b x - b y = (x - y) * (Qb_rem + a (2 * k + 1) * S₁) := by
      dsimp only [b, Qb_rem, S₁]
      rw [poly_sub_eq_mul (2 * k + 1) a x y, Finset.sum_range_succ]
    have hσ_diff : σ x - σ y = (x - y) * (Qσ_rem + Qσ_lead) := by
      dsimp only [σ, Qσ_rem, Qσ_lead]
      rw [poly_sub_eq_mul (k + 1) c x y, Finset.sum_range_succ]
    have hfactor : 2 * ((b x - b y) * (x - y)) + (σ x - σ y) ^ 2 =
        (x - y) ^ 2 * ((2 * a (2 * k + 1) * S₁ + (c (k + 1)) ^ 2 * S₂) +
          (2 * Qb_rem + 2 * Qσ_lead * Qσ_rem + Qσ_rem ^ 2)) := by
      rw [hb_diff, hσ_diff]
      have hS₂_eq : Qσ_lead ^ 2 = (c (k + 1)) ^ 2 * S₂ := by
        dsimp only [Qσ_lead, S₂]; ring
      calc
        2 * ((x - y) * (Qb_rem + a (2 * k + 1) * S₁) * (x - y)) +
            ((x - y) * (Qσ_rem + Qσ_lead)) ^ 2
          = (x - y) ^ 2 * ((2 * a (2 * k + 1) * S₁ + Qσ_lead ^ 2) +
              (2 * Qb_rem + 2 * Qσ_lead * Qσ_rem + Qσ_rem ^ 2)) := by ring
        _ = (x - y) ^ 2 * ((2 * a (2 * k + 1) * S₁ + (c (k + 1)) ^ 2 * S₂) +
              (2 * Qb_rem + 2 * Qσ_lead * Qσ_rem + Qσ_rem ^ 2)) := by rw [hS₂_eq]
    have hlead_le : 2 * a (2 * k + 1) * S₁ + (c (k + 1)) ^ 2 * S₂ ≤ γ * S₁ := by
      rw [hγ_eq]
      have hS₂_bound := evenGeomSumSq_le hk x y
      change S₂ ≤ ((k + 1 : ℝ) ^ 2) * S₁ at hS₂_bound
      nlinarith [sq_nonneg (c (k + 1))]
    let M₁ : ℝ := max 1 (max |x| |y|)
    have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
    have hM₁_pos : 0 < M₁ := by linarith
    have hx_le_M₁ : |x| ≤ M₁ := (le_max_left _ _).trans (le_max_right _ _)
    have hy_le_M₁ : |y| ≤ M₁ := (le_max_right _ _).trans (le_max_right _ _)
    have htriple_le : ∀ m : ℕ, 1 + |x| ^ m + |y| ^ m ≤ 3 * M₁ ^ m := by
      intro m
      have h1 : 1 ≤ M₁ ^ m := one_le_pow₀ hM₁_ge1
      have h2 : |x| ^ m ≤ M₁ ^ m := pow_le_pow_left₀ (abs_nonneg x) hx_le_M₁ m
      have h3 : |y| ^ m ≤ M₁ ^ m := pow_le_pow_left₀ (abs_nonneg y) hy_le_M₁ m
      linarith
    have hQb_le : |Qb_rem| ≤ 3 * C_b_rem * M₁ ^ (2 * k - 1) := by
      have hraw : |Qb_rem| ≤ C_b_rem * (1 + |x| ^ (2 * k - 1) + |y| ^ (2 * k - 1)) := by
        dsimp only [Qb_rem, C_b_rem]
        calc
          |∑ i ∈ Finset.range (2 * k), a (i + 1) *
              ∑ r ∈ Finset.range (i + 1), x ^ r * y ^ (i - r)|
            ≤ ∑ i ∈ Finset.range (2 * k), |a (i + 1) *
                ∑ r ∈ Finset.range (i + 1), x ^ r * y ^ (i - r)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range (2 * k),
                |a (i + 1)| * (i + 1 : ℝ) * (1 + |x| ^ (2 * k - 1) + |y| ^ (2 * k - 1)) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi2k : i ≤ 2 * k - 1 := by
                have := Finset.mem_range.mp hi; omega
              rw [abs_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc
                |∑ r ∈ Finset.range (i + 1), x ^ r * y ^ (i - r)|
                  ≤ ∑ r ∈ Finset.range (i + 1), |x ^ r * y ^ (i - r)| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _r ∈ Finset.range (i + 1), (1 + |x| ^ (2 * k - 1) + |y| ^ (2 * k - 1)) := by
                    refine Finset.sum_le_sum fun r hr ↦ ?_
                    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                    exact abs_monomial_prod_le hri hi2k x y
                _ = (i + 1 : ℝ) * (1 + |x| ^ (2 * k - 1) + |y| ^ (2 * k - 1)) := by simp; ring
          _ = (∑ i ∈ Finset.range (2 * k), |a (i + 1)| * (i + 1 : ℝ)) *
                (1 + |x| ^ (2 * k - 1) + |y| ^ (2 * k - 1)) := by rw [Finset.sum_mul]
      calc
        |Qb_rem| ≤ C_b_rem * (1 + |x| ^ (2 * k - 1) + |y| ^ (2 * k - 1)) := hraw
        _ ≤ C_b_rem * (3 * M₁ ^ (2 * k - 1)) :=
            mul_le_mul_of_nonneg_left (htriple_le (2 * k - 1)) hCb_nn
        _ = 3 * C_b_rem * M₁ ^ (2 * k - 1) := by ring
    have hQσ_rem_le : |Qσ_rem| ≤ 3 * C_σ_rem * M₁ ^ (k - 1) := by
      have hraw : |Qσ_rem| ≤ C_σ_rem * (1 + |x| ^ (k - 1) + |y| ^ (k - 1)) := by
        dsimp only [Qσ_rem, C_σ_rem]
        calc
          |∑ j ∈ Finset.range k, c (j + 1) *
              ∑ r ∈ Finset.range (j + 1), x ^ r * y ^ (j - r)|
            ≤ ∑ j ∈ Finset.range k, |c (j + 1) *
                ∑ r ∈ Finset.range (j + 1), x ^ r * y ^ (j - r)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range k,
                |c (j + 1)| * (j + 1 : ℝ) * (1 + |x| ^ (k - 1) + |y| ^ (k - 1)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjk : j ≤ k - 1 := by
                have := Finset.mem_range.mp hj; omega
              rw [abs_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc
                |∑ r ∈ Finset.range (j + 1), x ^ r * y ^ (j - r)|
                  ≤ ∑ r ∈ Finset.range (j + 1), |x ^ r * y ^ (j - r)| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _r ∈ Finset.range (j + 1), (1 + |x| ^ (k - 1) + |y| ^ (k - 1)) := by
                    refine Finset.sum_le_sum fun r hr ↦ ?_
                    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                    exact abs_monomial_prod_le hrj hjk x y
                _ = (j + 1 : ℝ) * (1 + |x| ^ (k - 1) + |y| ^ (k - 1)) := by simp; ring
          _ = (∑ j ∈ Finset.range k, |c (j + 1)| * (j + 1 : ℝ)) *
                (1 + |x| ^ (k - 1) + |y| ^ (k - 1)) := by rw [Finset.sum_mul]
      calc
        |Qσ_rem| ≤ C_σ_rem * (1 + |x| ^ (k - 1) + |y| ^ (k - 1)) := hraw
        _ ≤ C_σ_rem * (3 * M₁ ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left (htriple_le (k - 1)) hCσ_nn
        _ = 3 * C_σ_rem * M₁ ^ (k - 1) := by ring
    have hQσ_lead_le : |Qσ_lead| ≤ 3 * C_σ_lead * M₁ ^ k := by
      have hraw : |Qσ_lead| ≤ C_σ_lead * (1 + |x| ^ k + |y| ^ k) := by
        dsimp only [Qσ_lead, C_σ_lead]
        rw [abs_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc
          |∑ r ∈ Finset.range (k + 1), x ^ r * y ^ (k - r)|
            ≤ ∑ r ∈ Finset.range (k + 1), |x ^ r * y ^ (k - r)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ Finset.range (k + 1), (1 + |x| ^ k + |y| ^ k) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              exact abs_monomial_prod_le hrk le_rfl x y
          _ = (k + 1 : ℝ) * (1 + |x| ^ k + |y| ^ k) := by simp; ring
      calc
        |Qσ_lead| ≤ C_σ_lead * (1 + |x| ^ k + |y| ^ k) := hraw
        _ ≤ C_σ_lead * (3 * M₁ ^ k) :=
            mul_le_mul_of_nonneg_left (htriple_le k) hCσl_nn
        _ = 3 * C_σ_lead * M₁ ^ k := by ring
    have hcross_le : |2 * Qσ_lead * Qσ_rem| ≤
        18 * C_σ_lead * C_σ_rem * M₁ ^ (2 * k - 1) := by
      have hpow_add_k : M₁ ^ k * M₁ ^ (k - 1) = M₁ ^ (2 * k - 1) := by
        rw [← pow_add]; congr 1; omega
      calc
        |2 * Qσ_lead * Qσ_rem|
          = 2 * |Qσ_lead| * |Qσ_rem| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * (3 * C_σ_lead * M₁ ^ k) * (3 * C_σ_rem * M₁ ^ (k - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQσ_lead_le (by norm_num)) hQσ_rem_le
              (abs_nonneg _) (by positivity)
        _ = 18 * C_σ_lead * C_σ_rem * (M₁ ^ k * M₁ ^ (k - 1)) := by ring
        _ = 18 * C_σ_lead * C_σ_rem * M₁ ^ (2 * k - 1) := by rw [hpow_add_k]
    have hsq_rem_le : |Qσ_rem ^ 2| ≤ 9 * C_σ_rem ^ 2 * M₁ ^ (2 * k - 1) := by
      have hpow_le : (M₁ ^ (k - 1)) ^ 2 ≤ M₁ ^ (2 * k - 1) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hM₁_ge1 (by omega)
      calc
        |Qσ_rem ^ 2| = |Qσ_rem| ^ 2 := abs_pow _ 2
        _ ≤ (3 * C_σ_rem * M₁ ^ (k - 1)) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg Qσ_rem]) hQσ_rem_le
        _ = 9 * C_σ_rem ^ 2 * (M₁ ^ (k - 1)) ^ 2 := by ring
        _ ≤ 9 * C_σ_rem ^ 2 * M₁ ^ (2 * k - 1) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hrem_total : 2 * Qb_rem + 2 * Qσ_lead * Qσ_rem + Qσ_rem ^ 2 ≤
        9 * CP * M₁ ^ (2 * k - 1) := by
      have htri : |2 * Qb_rem + 2 * Qσ_lead * Qσ_rem + Qσ_rem ^ 2| ≤
          2 * |Qb_rem| + |2 * Qσ_lead * Qσ_rem| + |Qσ_rem ^ 2| := by
        have h2 : |2 * Qb_rem| = 2 * |Qb_rem| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [← h2]
        linarith [abs_add_le (2 * Qb_rem + 2 * Qσ_lead * Qσ_rem) (Qσ_rem ^ 2),
          abs_add_le (2 * Qb_rem) (2 * Qσ_lead * Qσ_rem)]
      have hCP_expand : 6 * C_b_rem + 18 * C_σ_lead * C_σ_rem + 9 * C_σ_rem ^ 2 ≤ 9 * CP := by
        linarith [hCP_eq]
      have hcoef_le :
          (6 * C_b_rem + 18 * C_σ_lead * C_σ_rem + 9 * C_σ_rem ^ 2) * M₁ ^ (2 * k - 1) ≤
            9 * CP * M₁ ^ (2 * k - 1) :=
        mul_le_mul_of_nonneg_right hCP_expand (pow_nonneg hM₁_pos.le _)
      have h2Q : 2 * |Qb_rem| ≤ 2 * (3 * C_b_rem * M₁ ^ (2 * k - 1)) :=
        mul_le_mul_of_nonneg_left hQb_le (by norm_num)
      linarith [le_abs_self (2 * Qb_rem + 2 * Qσ_lead * Qσ_rem + Qσ_rem ^ 2)]
    have hquot_le_L₀ :
        (2 * a (2 * k + 1) * S₁ + (c (k + 1)) ^ 2 * S₂) +
          (2 * Qb_rem + 2 * Qσ_lead * Qσ_rem + Qσ_rem ^ 2) ≤ L₀ := by
      have hx2k : x ^ (2 * k) = |x| ^ (2 * k) := by
        rw [pow_mul x 2 k, ← sq_abs, pow_mul |x| 2 k]
      have hy2k : y ^ (2 * k) = |y| ^ (2 * k) := by
        rw [pow_mul y 2 k, ← sq_abs, pow_mul |y| 2 k]
      have hU_nonneg : 0 ≤ x ^ (2 * k) + y ^ (2 * k) := by rw [hx2k, hy2k]; positivity
      have hS₁_low := oddGeomSum_lower hk x y
      change (1 / 2 : ℝ) * (x ^ (2 * k) + y ^ (2 * k)) ≤ S₁ at hS₁_low
      have hγ_S₁ : γ * S₁ ≤ (γ / 2) * (x ^ (2 * k) + y ^ (2 * k)) := by
        calc
          γ * S₁ ≤ γ * ((1 / 2 : ℝ) * (x ^ (2 * k) + y ^ (2 * k))) :=
            mul_le_mul_of_nonpos_left hS₁_low hγ.le
          _ = (γ / 2) * (x ^ (2 * k) + y ^ (2 * k)) := by ring
      rcases le_or_gt M₁ R_mon with hsmall | hlarge
      · have hγ_nonpos : γ * S₁ ≤ 0 :=
          hγ_S₁.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hU_nonneg)
        have hrem_small : 9 * CP * M₁ ^ (2 * k - 1) ≤ 9 * CP * R_mon ^ (2 * k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM₁_pos.le hsmall _) (by positivity)
        dsimp only [L₀]
        linarith
      · have hmax_gt : 1 < max |x| |y| := by
          by_contra hle1
          push Not at hle1
          have hM₁_eq1 : M₁ = 1 := max_eq_left hle1
          linarith [hR_ge1, hlarge, hM₁_eq1]
        have hM₁_eq : M₁ = max |x| |y| := max_eq_right hmax_gt.le
        have hM₁_2k : M₁ ^ (2 * k) ≤ x ^ (2 * k) + y ^ (2 * k) := by
          rw [hx2k, hy2k, hM₁_eq]
          rcases le_total |x| |y| with hxy_abs | hyx_abs
          · rw [max_eq_right hxy_abs]
            linarith [pow_nonneg (abs_nonneg x) (2 * k)]
          · rw [max_eq_left hyx_abs]
            linarith [pow_nonneg (abs_nonneg y) (2 * k)]
        have hM₁_succ : M₁ ^ (2 * k) = M₁ * M₁ ^ (2 * k - 1) := by
          have heq : 2 * k = (2 * k - 1) + 1 := by omega
          conv_lhs => rw [heq, pow_succ']
        have hnegγ : 0 < -γ := neg_pos.mpr hγ
        have hM₁_bound : 18 * CP ≤ (-γ) * M₁ := by
          have hdiv : 18 * CP / (-γ) ≤ M₁ := (le_max_right _ _).trans hlarge.le
          rw [div_le_iff₀ hnegγ] at hdiv
          linarith
        have hdom_coef : (γ / 2) * M₁ + 9 * CP ≤ 0 := by linarith
        have hdom : (γ / 2) * M₁ ^ (2 * k) + 9 * CP * M₁ ^ (2 * k - 1) ≤ 0 := by
          rw [hM₁_succ]
          have hfac : (γ / 2) * (M₁ * M₁ ^ (2 * k - 1)) + 9 * CP * M₁ ^ (2 * k - 1) =
              ((γ / 2) * M₁ + 9 * CP) * M₁ ^ (2 * k - 1) := by ring
          rw [hfac]
          exact mul_nonpos_of_nonpos_of_nonneg hdom_coef (pow_nonneg hM₁_pos.le _)
        have hγ_M₁ : (γ / 2) * (x ^ (2 * k) + y ^ (2 * k)) ≤ (γ / 2) * M₁ ^ (2 * k) :=
          mul_le_mul_of_nonpos_left hM₁_2k (by linarith)
        dsimp only [L₀]
        have hL₀_pos : 0 ≤ 9 * CP * R_mon ^ (2 * k - 1) + 1 := by positivity
        linarith
    rw [hfactor]
    exact (mul_le_mul_of_nonneg_left hquot_le_L₀ (sq_nonneg (x - y))).trans_eq (mul_comm _ _)

/-- **Example 3.1 (`\label{ex1}`, `\eqref{mon-}`–`\eqref{non}`)**: In one dimension, polynomial
drift `b(x) = ∑_{i=0}^{2k+1} a_i x^i` and polynomial diffusion `σ(x) = ∑_{j=0}^{k+1} c_j x^j`
with `k ≥ 1`, nonvanishing `σ(x) ≠ 0`, and leading-order negativity
`2 a_{2k+1} + (k + 1)^2 c_{k+1}^2 < 0` satisfy all four structural conditions of Example 3.1. -/
theorem polynomial_sde_satisfies_example1 {k : ℕ} (hk : 1 ≤ k)
    (a c : ℕ → ℝ)
    (hlead : 2 * a (2 * k + 1) + ((k + 1 : ℝ) ^ 2) * (c (k + 1)) ^ 2 < 0)
    (hσ : ∀ x : ℝ, (∑ j ∈ Finset.range (k + 2), c j * x ^ j) ≠ 0) :
    SatisfiesExample1Conditions1D
      (fun x ↦ ∑ i ∈ Finset.range (2 * k + 2), a i * x ^ i)
      (fun x ↦ ∑ j ∈ Finset.range (k + 2), c j * x ^ j) := by
  have hα : 2 * a (2 * k + 1) + (c (k + 1)) ^ 2 < 0 := by
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_ge : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
    have hc_nn : 0 ≤ (c (k + 1)) ^ 2 := sq_nonneg _
    nlinarith
  obtain ⟨L₃, L₄, q, hL₃, hL₄, hq, hpol⟩ := poly_example1_growth k a
  obtain ⟨L₁, L₂, hL₁, hL₂, hcoe⟩ := poly_example1_coercive hk a c hα
  obtain ⟨L₀, hL₀, hmon⟩ := poly_example1_monotone hk a c hlead
  refine (satisfiesExample1Conditions1D_iff _ _).mpr
    ⟨L₀, L₁, L₂, L₃, L₄, q, hL₀, hL₁, hL₂, hL₃, hL₄, hq, hmon, hcoe, hpol, fun x ↦ ?_⟩
  rw [diffusionTensorOfSigma1D_apply]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero (hσ x))

end Papers.arxiv_2512_01307
