module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "An improved lower bound
   to Erdos' problem concerning products of distances for fixed diameter", arXiv:2512.14251
   (2025-12-16), https://arxiv.org/abs/2512.14251. Original paper copyright (c) 2025 Nat
   Sothanaphan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2512_14251.FlowDiameter
public import Papers.arxiv_2512_14251.RiemannSum

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Taylor Expansion and Quadratic Riemann-Sum Reduction (`arXiv:2512.14251`)

This module formalizes Sections 4.2, 4.3.1, and 4.3.2 of Nat Sothanaphan, *An improved lower bound
to Erdos' problem concerning products of distances for fixed diameter* (`arXiv:2512.14251`):

1. **Fourth-order logarithmic expansion (`Section 4.2`)**: `log_norm_one_add_approx` proves
   `Real.log ‖1 + w‖ = w.re - (w ^ 2).re / 2 + (w ^ 3).re / 3 + O(‖w‖ ^ 4)` for `‖w‖ ≤ 1 / 4`.
2. **Antipodal odd-power cancellation (`Section 4.2` & `Section 4.3.2`)**:
   `antipodalIdx`, `vertexRatio_antipodalIdx`, `sum_vertexRatio_eq_zero`,
   `sum_vertexRatio_cube_eq_zero`, and `log_polyDiscrAbs_flowVertex_approx`.
3. **Quadratic sum identity and Riemann-sum asymptotic (`Section 4.3.1`)**:
   `sum_vertexRatio_sq_eq` reduces `∑_{i ≠ j} ρ_{ij}^2` to
   `4 ∑_{0 ≤ i ≠ j < m} erdosIntegrand (2π i / m) (2π j / m)`, and
   `exists_sum_vertexRatio_sq_re_bound` deduces the `O(1 / m)` convergence of
   `(π^2 / m^2) ∑_{i ≠ j} Re(ρ_{ij}^2)` to `erdosIntegral.re`.

## Main declarations

* `log_norm_one_add_approx`.
* `antipodalIdx`, `antipodalIdx_def`, `vertexRatio_antipodalIdx`, `sum_vertexRatio_eq_zero`,
  `sum_vertexRatio_cube_eq_zero`.
* `log_polyDiscrAbs_flowVertex_approx`.
* `sum_vertexRatio_sq_eq`, `exists_sum_vertexRatio_sq_re_bound`.

## Source correspondence

* `main.tex`, Section 4.2 (lines 119–136), Section 4.3.1
  (lines 141–150), and Section 4.3.2 (lines 151–158).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2512_14251

section TaylorLog

private lemma norm_one_add_sq (w : ℂ) :
    ‖1 + w‖ ^ 2 = 1 + (2 * w.re + ‖w‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, Complex.sq_norm]
  simp only [Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, Complex.mul_re]
  ring

/-- Fourth-order Taylor approximation of `Real.log ‖1 + w‖` for `‖w‖ ≤ 1 / 4`. -/
theorem log_norm_one_add_approx {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    |Real.log ‖1 + w‖ - (w.re - (w ^ 2).re / 2 + (w ^ 3).re / 3)| ≤ 640 * ‖w‖ ^ 4 := by
  have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
  have hw_le_one : ‖w‖ ≤ 1 := by linarith
  set r2 : ℝ := ‖w‖ ^ 2
  set u : ℝ := 2 * w.re + r2
  have hre_abs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have hr2_eq : r2 = w.re ^ 2 + w.im ^ 2 := by
    dsimp only [r2]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hr2_le : r2 ≤ ‖w‖ := by
    dsimp only [r2]
    nlinarith
  have hu_abs_le_three : |u| ≤ 3 * ‖w‖ := by
    calc
      |u| = |2 * w.re + r2| := rfl
      _ ≤ |2 * w.re| + |r2| := abs_add_le _ _
      _ = 2 * |w.re| + r2 := by
            rw [abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg ‖w‖)]
      _ ≤ 2 * ‖w‖ + ‖w‖ := by linarith
      _ = 3 * ‖w‖ := by ring
  have hu_abs_lt : |u| < 1 := by linarith
  have hu_abs_le_34 : |u| ≤ 3 / 4 := by linarith
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu_abs_le_34).1]
  have hnorm_pos : 0 < ‖1 + w‖ := by
    have hsq : 0 < ‖1 + w‖ ^ 2 := by rw [norm_one_add_sq]; exact h1u_pos
    nlinarith [norm_nonneg (1 + w)]
  have hlog_half : Real.log ‖1 + w‖ = (1 / 2) * Real.log (1 + u) := by
    have h1 : Real.log (‖1 + w‖ ^ 2) = 2 * Real.log ‖1 + w‖ := by
      rw [Real.log_pow, Nat.cast_ofNat]
    rw [norm_one_add_sq] at h1
    dsimp only [u, r2]
    linarith
  have hseries := Real.abs_log_sub_add_sum_range_le (x := -u) (by rwa [abs_neg]) 4
  have hsum4 :
      (∑ i ∈ Finset.range 4, (-u) ^ (i + 1) / ((i : ℝ) + 1)) =
        -u + u ^ 2 / 2 - u ^ 3 / 3 + u ^ 4 / 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
    ring
  rw [sub_neg_eq_add, hsum4, abs_neg] at hseries
  have hseries' :
      |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)| ≤
        |u| ^ 5 / (1 - |u|) := by
    have heq :
        (-u + u ^ 2 / 2 - u ^ 3 / 3 + u ^ 4 / 4) + Real.log (1 + u) =
          Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) := by ring
    rwa [heq] at hseries
  have hrem1 : (1 / 2) * |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)| ≤
      486 * ‖w‖ ^ 4 := by
    have h1mu : 1 / 4 ≤ 1 - |u| := by linarith
    have hu5 : |u| ^ 5 ≤ 243 * ‖w‖ ^ 4 := by
      calc
        |u| ^ 5 ≤ (3 * ‖w‖) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hu_abs_le_three 5
        _ = 243 * ‖w‖ ^ 4 * ‖w‖ := by ring
        _ ≤ 243 * ‖w‖ ^ 4 * 1 := by gcongr
        _ = 243 * ‖w‖ ^ 4 := by ring
    calc
      (1 / 2) * |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)|
          ≤ (1 / 2) * (|u| ^ 5 / (1 - |u|)) := by gcongr
      _ ≤ (1 / 2) * ((243 * ‖w‖ ^ 4) / (1 / 4)) := by gcongr
      _ = 486 * ‖w‖ ^ 4 := by ring
  have hw2_re : (w ^ 2).re = 2 * w.re ^ 2 - r2 := by
    rw [sq, Complex.mul_re, hr2_eq]
    ring
  have hw3_re : (w ^ 3).re = 4 * w.re ^ 3 - 3 * w.re * r2 := by
    have h3 : w ^ 3 = w ^ 2 * w := by ring
    rw [h3, Complex.mul_re, sq, Complex.mul_re, Complex.mul_im, hr2_eq]
    ring
  have hpoly_diff :
      (1 / 2) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) -
        (w.re - (w ^ 2).re / 2 + (w ^ 3).re / 3) =
        -(1 / 4) * r2 ^ 2 + 2 * w.re ^ 2 * r2 + w.re * r2 ^ 2 +
          (1 / 6) * r2 ^ 3 - (1 / 8) * u ^ 4 := by
    rw [hw2_re, hw3_re]
    dsimp only [u]
    ring
  have hpoly_bound :
      |(1 / 2) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) -
        (w.re - (w ^ 2).re / 2 + (w ^ 3).re / 3)| ≤ 120 * ‖w‖ ^ 4 := by
    rw [hpoly_diff]
    have ht1 : |-(1 / 4) * r2 ^ 2| ≤ (1 / 4) * ‖w‖ ^ 4 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        abs_of_nonneg (sq_nonneg r2)]
      dsimp only [r2]
      have : (‖w‖ ^ 2) ^ 2 = ‖w‖ ^ 4 := by ring
      linarith
    have ht2 : |2 * w.re ^ 2 * r2| ≤ 2 * ‖w‖ ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg w.re),
        abs_of_nonneg (sq_nonneg ‖w‖)]
      have hre2 : w.re ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [abs_nonneg w.re]
      calc
        2 * w.re ^ 2 * ‖w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 * ‖w‖ ^ 2 := by gcongr
        _ = 2 * ‖w‖ ^ 4 := by ring
    have ht3 : |w.re * r2 ^ 2| ≤ ‖w‖ ^ 4 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r2)]
      dsimp only [r2]
      calc
        |w.re| * (‖w‖ ^ 2) ^ 2 ≤ ‖w‖ * (‖w‖ ^ 2) ^ 2 := by gcongr
        _ = ‖w‖ ^ 4 * ‖w‖ := by ring
        _ ≤ ‖w‖ ^ 4 * 1 := by gcongr
        _ = ‖w‖ ^ 4 := by ring
    have ht4 : |(1 / 6) * r2 ^ 3| ≤ (1 / 6) * ‖w‖ ^ 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_of_nonneg (by positivity)]
      dsimp only [r2]
      calc
        (1 / 6) * (‖w‖ ^ 2) ^ 3 = (1 / 6) * ‖w‖ ^ 4 * ‖w‖ ^ 2 := by ring
        _ ≤ (1 / 6) * ‖w‖ ^ 4 * 1 := by
              have : ‖w‖ ^ 2 ≤ 1 := by nlinarith
              gcongr
        _ = (1 / 6) * ‖w‖ ^ 4 := by ring
    have ht5 : |(1 / 8) * u ^ 4| ≤ (81 / 8) * ‖w‖ ^ 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_pow]
      calc
        (1 / 8) * |u| ^ 4 ≤ (1 / 8) * (3 * ‖w‖) ^ 4 := by
              gcongr
        _ = (81 / 8) * ‖w‖ ^ 4 := by ring
    have htri :
        |-(1 / 4) * r2 ^ 2 + 2 * w.re ^ 2 * r2 + w.re * r2 ^ 2 + (1 / 6) * r2 ^ 3 -
          (1 / 8) * u ^ 4| ≤
          |-(1 / 4) * r2 ^ 2| + |2 * w.re ^ 2 * r2| + |w.re * r2 ^ 2| + |(1 / 6) * r2 ^ 3| +
            |(1 / 8) * u ^ 4| := by
      calc
        |-(1 / 4) * r2 ^ 2 + 2 * w.re ^ 2 * r2 + w.re * r2 ^ 2 + (1 / 6) * r2 ^ 3 -
            (1 / 8) * u ^ 4|
            ≤ |-(1 / 4) * r2 ^ 2 + 2 * w.re ^ 2 * r2 + w.re * r2 ^ 2 + (1 / 6) * r2 ^ 3| +
                |(1 / 8) * u ^ 4| := abs_sub _ _
        _ ≤ |-(1 / 4) * r2 ^ 2 + 2 * w.re ^ 2 * r2 + w.re * r2 ^ 2| + |(1 / 6) * r2 ^ 3| +
              |(1 / 8) * u ^ 4| := by gcongr; exact abs_add_le _ _
        _ ≤ |-(1 / 4) * r2 ^ 2 + 2 * w.re ^ 2 * r2| + |w.re * r2 ^ 2| + |(1 / 6) * r2 ^ 3| +
              |(1 / 8) * u ^ 4| := by gcongr; exact abs_add_le _ _
        _ ≤ |-(1 / 4) * r2 ^ 2| + |2 * w.re ^ 2 * r2| + |w.re * r2 ^ 2| + |(1 / 6) * r2 ^ 3| +
              |(1 / 8) * u ^ 4| := by gcongr; exact abs_add_le _ _
    have hnonneg : 0 ≤ ‖w‖ ^ 4 := by positivity
    linarith
  rw [hlog_half]
  have hsplit :
      (1 / 2) * Real.log (1 + u) - (w.re - (w ^ 2).re / 2 + (w ^ 3).re / 3) =
        (1 / 2) * (Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)) +
          ((1 / 2) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) -
            (w.re - (w ^ 2).re / 2 + (w ^ 3).re / 3)) := by ring
  rw [hsplit]
  have habs_half :
      |(1 / 2) * (Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4))| =
        (1 / 2) * |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    |(1 / 2) * (Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)) +
        ((1 / 2) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) -
          (w.re - (w ^ 2).re / 2 + (w ^ 3).re / 3))|
        ≤ |(1 / 2) * (Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4))| +
            |(1 / 2) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) -
              (w.re - (w ^ 2).re / 2 + (w ^ 3).re / 3)| := abs_add_le _ _
    _ ≤ 486 * ‖w‖ ^ 4 + 120 * ‖w‖ ^ 4 := by linarith
    _ ≤ 640 * ‖w‖ ^ 4 := by
          have : 0 ≤ ‖w‖ ^ 4 := by positivity
          linarith

end TaylorLog

section OddCancellation

/-- Antipodal vertex index `j ↦ (j + m) mod (2 * m)` on `Fin (2 * m)`. -/
def antipodalIdx (m : ℕ) (j : Fin (2 * m)) : Fin (2 * m) :=
  have := j.isLt
  ⟨((j : ℕ) + m) % (2 * m), Nat.mod_lt _ (by omega)⟩

/-- Definitional unfolding of `antipodalIdx`. -/
theorem antipodalIdx_def (m : ℕ) (j : Fin (2 * m)) :
    antipodalIdx m j = ⟨((j : ℕ) + m) % (2 * m), Nat.mod_lt _ (by have := j.isLt; omega)⟩ :=
  rfl

private lemma antipodalIdx_involutive (m : ℕ) : Function.Involutive (antipodalIdx m) := by
  intro j
  have hj : (j : ℕ) < 2 * m := j.isLt
  ext
  dsimp only [antipodalIdx]
  by_cases h : (j : ℕ) < m
  · have h1 : ((j : ℕ) + m) % (2 * m) = (j : ℕ) + m := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : (j : ℕ) + m + m = (j : ℕ) + 2 * m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have h1 : (j : ℕ) + m = ((j : ℕ) - m) + 2 * m := by omega
    have h2 : ((j : ℕ) - m) % (2 * m) = (j : ℕ) - m := Nat.mod_eq_of_lt (by omega)
    have h3 : (j : ℕ) - m + m = (j : ℕ) := by omega
    rw [h1, Nat.add_mod_right, h2, h3, Nat.mod_eq_of_lt hj]

private lemma regVertex_antipodalIdx {m : ℕ} (j : Fin (2 * m)) :
    regVertex (2 * m) (antipodalIdx m j) = -regVertex (2 * m) j := by
  have hj : (j : ℕ) < 2 * m := j.isLt
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [regVertex_def, regVertex_def]
  have hval : ((antipodalIdx m j : Fin (2 * m)) : ℕ) =
      if (j : ℕ) < m then (j : ℕ) + m else (j : ℕ) - m := by
    dsimp only [antipodalIdx]
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · have : (j : ℕ) + m = ((j : ℕ) - m) + 2 * m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hval]
  split_ifs with h
  · have harg : 2 * Real.pi * Complex.I * (((j : ℕ) + m : ℕ) : ℂ) / ↑(2 * m) =
        Real.pi * Complex.I + 2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) / ↑(2 * m) := by
      push_cast
      field_simp [hm0]
      ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  · have hsub : (((j : ℕ) - m : ℕ) : ℂ) = ((j : ℕ) : ℂ) - (m : ℂ) := by
      rw [Nat.cast_sub (by omega)]
    have harg : 2 * Real.pi * Complex.I * (((j : ℕ) - m : ℕ) : ℂ) / ↑(2 * m) =
        -(Real.pi * Complex.I) + 2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) / ↑(2 * m) := by
      rw [hsub]
      push_cast
      field_simp [hm0]
      ring
    rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring

private lemma erdosVectorField_regVertex_antipodalIdx {m : ℕ} (j : Fin (2 * m)) :
    erdosVectorField (regVertex (2 * m) (antipodalIdx m j)) =
      erdosVectorField (regVertex (2 * m) j) := by
  rw [regVertex_antipodalIdx]
  exact erdosVectorField_neg (regVertex_ne_zero _ _)

/-- Antipodal negation symmetry `ρ_{i + m, j + m} = -ρ_{i, j}`. -/
theorem vertexRatio_antipodalIdx (m : ℕ) (i j : Fin (2 * m)) :
    vertexRatio m (antipodalIdx m i) (antipodalIdx m j) = -vertexRatio m i j := by
  rw [vertexRatio_def, vertexRatio_def, erdosVectorField_regVertex_antipodalIdx,
    erdosVectorField_regVertex_antipodalIdx, regVertex_antipodalIdx, regVertex_antipodalIdx]
  have hden : -regVertex (2 * m) i - -regVertex (2 * m) j =
      -(regVertex (2 * m) i - regVertex (2 * m) j) := by ring
  rw [hden, div_neg]

private lemma sum_antipodalIdx_inv {m : ℕ} (f : Fin (2 * m) → Fin (2 * m) → ℂ)
    (hf : ∀ i j, f (antipodalIdx m i) (antipodalIdx m j) = -f i j) :
    ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, f i j = 0 := by
  let e : Fin (2 * m) ≃ Fin (2 * m) := (antipodalIdx_involutive m).toPerm (antipodalIdx m)
  have hreindex :
      ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i,
          f (antipodalIdx m i) (antipodalIdx m j) := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have herase : Finset.univ.erase (e i) = (Finset.univ.erase i).map e.toEmbedding := by
      ext x
      simp
    rw [herase, Finset.sum_map]
    rfl
  have hneg :
      ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, f (antipodalIdx m i) (antipodalIdx m j) =
        -(∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, f i j) := by
    simp only [hf, Finset.sum_neg_distrib]
  have h2 : (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, f i j) =
      -(∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, f i j) :=
    hreindex.trans hneg
  exact CharZero.eq_neg_self_iff.mp h2

/-- First-order odd-power cancellation: `∑_{i ≠ j} ρ_{ij} = 0`. -/
theorem sum_vertexRatio_eq_zero (m : ℕ) :
    ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, vertexRatio m i j = 0 :=
  sum_antipodalIdx_inv _ (vertexRatio_antipodalIdx m)

/-- Third-order odd-power cancellation: `∑_{i ≠ j} ρ_{ij}^3 = 0`. -/
theorem sum_vertexRatio_cube_eq_zero (m : ℕ) :
    ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, vertexRatio m i j ^ 3 = 0 :=
  sum_antipodalIdx_inv _ fun i j ↦ by
    rw [vertexRatio_antipodalIdx]
    ring

/-- Fourth-order logarithmic discriminant expansion along `flowVertex m t`:
`log Δ(z(t)) = (2m) log(2m) - (t^2 / 2) ∑_{i ≠ j} Re(ρ_{ij}^2) + O(m^2 t^4)`. -/
theorem log_polyDiscrAbs_flowVertex_approx {m : ℕ} (hm : 1000 ≤ m) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ tLowerBound m) :
    |Real.log (polyDiscrAbs (rootFamilyPoly (flowVertex m t))) -
        ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) +
          (t ^ 2 / 2) *
            ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (vertexRatio m i j ^ 2).re| ≤
      40960 * (m : ℝ) ^ 2 * t ^ 4 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ub : t ≤ Real.pi ^ 2 / (8 * (m : ℝ)) := ht.trans (tLowerBound_le m)
  have hw_le : ∀ i j : Fin (2 * m), ‖(t : ℂ) * vertexRatio m i j‖ ≤ 1 / 4 := by
    intro i j
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hrho := norm_vertexRatio_le_two m i j
    have hm_ge : (1000 : ℝ) ≤ m := by exact_mod_cast hm
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_le_four, Real.pi_pos]
    calc
      t * ‖vertexRatio m i j‖ ≤ (Real.pi ^ 2 / (8 * (m : ℝ))) * 2 := by gcongr
      _ ≤ (16 / (8 * (1000 : ℝ))) * 2 := by gcongr
      _ ≤ 1 / 4 := by norm_num
  have hfactor : ∀ i : Fin (2 * m), ∀ j ∈ Finset.univ.erase i,
      flowVertex m t i - flowVertex m t j =
        (regVertex (2 * m) i - regVertex (2 * m) j) * (1 + (t : ℂ) * vertexRatio m i j) := by
    intro i j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hne : regVertex (2 * m) i - regVertex (2 * m) j ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hij (regVertex_injective (2 * m) h)
    rw [flowVertex_def, flowVertex_def, vertexRatio_def]
    field_simp [hne]
    ring
  have hpos_term : ∀ i : Fin (2 * m), ∀ j ∈ Finset.univ.erase i,
      0 < ‖flowVertex m t i - flowVertex m t j‖ := by
    intro i j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hdz : 0 < ‖regVertex (2 * m) i - regVertex (2 * m) j‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hij (regVertex_injective (2 * m) h))
    have h1w : 1 / 2 ≤ ‖1 + (t : ℂ) * vertexRatio m i j‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * vertexRatio m i j))
      rw [sub_neg_eq_add, norm_one, norm_neg] at h1
      linarith [hw_le i j]
    rw [hfactor i j hj, norm_mul]
    positivity
  have hlog_prod :
      Real.log (polyDiscrAbs (rootFamilyPoly (flowVertex m t))) =
        ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) +
          ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i,
            Real.log ‖1 + (t : ℂ) * vertexRatio m i j‖ := by
    rw [polyDiscrAbs_rootFamilyPoly_eq_prod_erase, Real.log_prod fun i _ ↦
      (Finset.prod_pos fun j hj ↦ hpos_term i j hj).ne']
    have hinner : ∀ i : Fin (2 * m),
        Real.log (∏ j ∈ Finset.univ.erase i, ‖flowVertex m t i - flowVertex m t j‖) =
          (∑ j ∈ Finset.univ.erase i, Real.log ‖regVertex (2 * m) i - regVertex (2 * m) j‖) +
            (∑ j ∈ Finset.univ.erase i, Real.log ‖1 + (t : ℂ) * vertexRatio m i j‖) := by
      intro i
      rw [Real.log_prod fun j hj ↦ (hpos_term i j hj).ne', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hdz : 0 < ‖regVertex (2 * m) i - regVertex (2 * m) j‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hij (regVertex_injective (2 * m) h))
      have h1w : 0 < ‖1 + (t : ℂ) * vertexRatio m i j‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * vertexRatio m i j))
        rw [sub_neg_eq_add, norm_one, norm_neg] at h1
        linarith [hw_le i j]
      rw [hfactor i j hj, norm_mul, Real.log_mul hdz.ne' h1w.ne']
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    have hreg_prod :
        Real.log (polyDiscrAbs (rootFamilyPoly (regVertex (2 * m)))) =
          ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i,
            Real.log ‖regVertex (2 * m) i - regVertex (2 * m) j‖ := by
      rw [polyDiscrAbs_rootFamilyPoly_eq_prod_erase, Real.log_prod fun i _ ↦ ?_]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.log_prod fun j hj ↦ ?_]
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        exact (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hij (regVertex_injective (2 * m) h))).ne'
      · refine (Finset.prod_pos fun j hj ↦ ?_).ne'
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hij (regVertex_injective (2 * m) h))
    rw [← hreg_prod, polyDiscrAbs_regVertex_even (by omega), Real.log_pow]
  have hsum1_re :
      ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, ((t : ℂ) * vertexRatio m i j).re = 0 := by
    have h1 : ∀ i j, ((t : ℂ) * vertexRatio m i j).re = t * (vertexRatio m i j).re := by
      intro i j
      simp
    simp_rw [h1, ← Finset.mul_sum]
    have hre : (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, vertexRatio m i j).re = 0 := by
      rw [sum_vertexRatio_eq_zero, Complex.zero_re]
    simp only [Complex.re_sum] at hre
    rw [hre, mul_zero]
  have hsum2_re :
      ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (((t : ℂ) * vertexRatio m i j) ^ 2).re / 2 =
        (t ^ 2 / 2) *
          ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (vertexRatio m i j ^ 2).re := by
    have h2 : ∀ i j,
        (((t : ℂ) * vertexRatio m i j) ^ 2).re / 2 =
          (t ^ 2 / 2) * (vertexRatio m i j ^ 2).re := by
      intro i j
      rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      ring
    simp_rw [h2, ← Finset.mul_sum]
  have hsum3_re :
      ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (((t : ℂ) * vertexRatio m i j) ^ 3).re / 3 =
        0 := by
    have h3 : ∀ i j,
        (((t : ℂ) * vertexRatio m i j) ^ 3).re / 3 =
          (t ^ 3 / 3) * (vertexRatio m i j ^ 3).re := by
      intro i j
      rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      ring
    simp_rw [h3, ← Finset.mul_sum]
    have hre :
        (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, vertexRatio m i j ^ 3).re = 0 := by
      rw [sum_vertexRatio_cube_eq_zero, Complex.zero_re]
    simp only [Complex.re_sum] at hre
    rw [hre, mul_zero]
  rw [hlog_prod]
  have hdiff_eq :
      ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) +
          (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i,
            Real.log ‖1 + (t : ℂ) * vertexRatio m i j‖) -
        ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) +
        (t ^ 2 / 2) *
          ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (vertexRatio m i j ^ 2).re =
        ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i,
          (Real.log ‖1 + (t : ℂ) * vertexRatio m i j‖ -
            (((t : ℂ) * vertexRatio m i j).re -
              (((t : ℂ) * vertexRatio m i j) ^ 2).re / 2 +
              (((t : ℂ) * vertexRatio m i j) ^ 3).re / 3)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum1_re, hsum2_re, hsum3_re]
    ring
  rw [hdiff_eq]
  calc
    |∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i,
        (Real.log ‖1 + (t : ℂ) * vertexRatio m i j‖ -
          (((t : ℂ) * vertexRatio m i j).re -
            (((t : ℂ) * vertexRatio m i j) ^ 2).re / 2 +
            (((t : ℂ) * vertexRatio m i j) ^ 3).re / 3))|
        ≤ ∑ i : Fin (2 * m), |∑ j ∈ Finset.univ.erase i,
            (Real.log ‖1 + (t : ℂ) * vertexRatio m i j‖ -
              (((t : ℂ) * vertexRatio m i j).re -
                (((t : ℂ) * vertexRatio m i j) ^ 2).re / 2 +
                (((t : ℂ) * vertexRatio m i j) ^ 3).re / 3))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i,
          |Real.log ‖1 + (t : ℂ) * vertexRatio m i j‖ -
            (((t : ℂ) * vertexRatio m i j).re -
              (((t : ℂ) * vertexRatio m i j) ^ 2).re / 2 +
              (((t : ℂ) * vertexRatio m i j) ^ 3).re / 3)| := by
          gcongr with i
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (2 * m), ∑ _j ∈ Finset.univ.erase i, (10240 * t ^ 4) := by
          gcongr with i _ j _
          refine (log_norm_one_add_approx (hw_le i j)).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
          have hrho := norm_vertexRatio_le_two m i j
          calc
            640 * (t * ‖vertexRatio m i j‖) ^ 4 ≤ 640 * (t * 2) ^ 4 := by gcongr
            _ = 10240 * t ^ 4 := by ring
    _ ≤ ∑ _i : Fin (2 * m), ∑ _j : Fin (2 * m), (10240 * t ^ 4) := by
          gcongr with i
          exact Finset.subset_univ _
    _ = ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * (10240 * t ^ 4)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = 40960 * (m : ℝ) ^ 2 * t ^ 4 := by
          push_cast
          ring

end OddCancellation

section QuadraticReduction

private def loIdx (m : ℕ) (k : Fin m) : Fin (2 * m) :=
  ⟨k, by omega⟩

private def hiIdx (m : ℕ) (k : Fin m) : Fin (2 * m) :=
  ⟨k + m, by omega⟩

private lemma antipodalIdx_loIdx (m : ℕ) (k : Fin m) :
    antipodalIdx m (loIdx m k) = hiIdx m k := by
  ext
  dsimp only [antipodalIdx, loIdx, hiIdx]
  exact Nat.mod_eq_of_lt (by omega)

private lemma vertexRatio_sq_diag_zero (m : ℕ) (i : Fin (2 * m)) :
    vertexRatio m i i ^ 2 = 0 := by
  simp [vertexRatio_def]

private lemma vertexRatio_sq_loIdx_hiIdx_self (m : ℕ) (k : Fin m) :
    vertexRatio m (loIdx m k) (hiIdx m k) ^ 2 = 0 := by
  rw [← antipodalIdx_loIdx, vertexRatio_def, erdosVectorField_regVertex_antipodalIdx]
  simp

private lemma vertexRatio_sq_loIdx_pair {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    vertexRatio m (loIdx m i) (loIdx m j) ^ 2 + vertexRatio m (loIdx m i) (hiIdx m j) ^ 2 =
      2 * erdosIntegrand (2 * Real.pi * (i : ℕ) / m) (2 * Real.pi * (j : ℕ) / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  set zi : ℂ := regVertex (2 * m) (loIdx m i)
  set zj : ℂ := regVertex (2 * m) (loIdx m j)
  set vi : ℂ := erdosVectorField zi
  set vj : ℂ := erdosVectorField zj
  have hlo_hi : vertexRatio m (loIdx m i) (hiIdx m j) = (vi - vj) / (zi + zj) := by
    rw [← antipodalIdx_loIdx, vertexRatio_def, erdosVectorField_regVertex_antipodalIdx,
      regVertex_antipodalIdx]
    dsimp only [zi, zj, vi, vj]
    ring
  have hlo_lo : vertexRatio m (loIdx m i) (loIdx m j) = (vi - vj) / (zi - zj) := rfl
  have hsub_ne : zi - zj ≠ 0 := by
    refine sub_ne_zero.mpr fun h ↦ hij ?_
    have hinj := regVertex_injective (2 * m) h
    have hval := congrArg (Fin.val (n := 2 * m)) hinj
    exact Fin.ext hval
  have hadd_ne : zi + zj ≠ 0 := by
    refine fun h ↦ ?_
    have heq : regVertex (2 * m) (loIdx m i) = regVertex (2 * m) (antipodalIdx m (loIdx m j)) := by
      rw [regVertex_antipodalIdx]
      dsimp only [zi, zj] at h
      linear_combination h
    have hinj := regVertex_injective (2 * m) heq
    have hval := congrArg (Fin.val (n := 2 * m)) hinj
    dsimp only [loIdx, antipodalIdx] at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hsq_ne : zi ^ 2 - zj ^ 2 ≠ 0 := by
    have hfac : zi ^ 2 - zj ^ 2 = (zi - zj) * (zi + zj) := by ring
    rw [hfac]
    exact mul_ne_zero hsub_ne hadd_ne
  set x : ℝ := 2 * Real.pi * (i : ℕ) / m
  set y : ℝ := 2 * Real.pi * (j : ℕ) / m
  have hzi_exp : zi = Complex.exp (Complex.I * (x : ℂ) / 2) := by
    dsimp only [zi, loIdx, x]
    rw [regVertex_def]
    congr 1
    push_cast
    field_simp [hm_ne]
  have hzj_exp : zj = Complex.exp (Complex.I * (y : ℂ) / 2) := by
    dsimp only [zj, loIdx, y]
    rw [regVertex_def]
    congr 1
    push_cast
    field_simp [hm_ne]
  have hzi2 : zi ^ 2 = Complex.exp (Complex.I * (x : ℂ)) := by
    rw [hzi_exp, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hzj2 : zj ^ 2 = Complex.exp (Complex.I * (y : ℂ)) := by
    rw [hzj_exp, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hvi_eq : vi = (1 - (x : ℂ) / Real.pi) * Complex.exp (Complex.I * (x : ℂ) / 2) := by
    dsimp only [vi, zi, loIdx]
    rw [erdosVectorField_regVertex_lt i.isLt, ← hzi_exp]
    congr 1
    dsimp only [x]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [h2m_ne, hm_pos.ne', hpi]
    ring
  have hvj_eq : vj = (1 - (y : ℂ) / Real.pi) * Complex.exp (Complex.I * (y : ℂ) / 2) := by
    dsimp only [vj, zj, loIdx]
    rw [erdosVectorField_regVertex_lt j.isLt, ← hzj_exp]
    congr 1
    dsimp only [y]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [h2m_ne, hm_pos.ne', hpi]
    ring
  rw [hlo_lo, hlo_hi, erdosIntegrand_def, ← hzi2, ← hzj2, ← hvi_eq, ← hvj_eq]
  field_simp [hsub_ne, hadd_ne, hsq_ne]
  ring

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    (∑ i : Fin (2 * m), f i) = (∑ k : Fin m, f (loIdx m k)) + (∑ k : Fin m, f (hiIdx m k)) := by
  let e : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
  rw [← e.sum_comp, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (Finset.sum_congr rfl fun k _ ↦ ?_)
  · congr 1
  · congr 1
    ext
    simp [e, hiIdx]

/-- Exact quadratic sum identity (`Section 4.3.1`):
`∑_{i ≠ j} ρ_{ij}^2 = 4 ∑_{0 ≤ i ≠ j < m} erdosIntegrand (2π i / m) (2π j / m)`. -/
theorem sum_vertexRatio_sq_eq (m : ℕ) :
    ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, vertexRatio m i j ^ 2 =
      4 *
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          erdosIntegrand (2 * Real.pi * (i : ℕ) / m) (2 * Real.pi * (j : ℕ) / m) := by
  have herase_full :
      ∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, vertexRatio m i j ^ 2 =
        ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), vertexRatio m i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : vertexRatio m i i ^ 2 = 0 := vertexRatio_sq_diag_zero m i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), h0, zero_add]
  rw [herase_full, sum_fin_two_mul]
  simp_rw [sum_fin_two_mul]
  have hhi_hi : ∀ i j : Fin m,
      vertexRatio m (hiIdx m i) (hiIdx m j) ^ 2 = vertexRatio m (loIdx m i) (loIdx m j) ^ 2 := by
    intro i j
    rw [← antipodalIdx_loIdx, ← antipodalIdx_loIdx, vertexRatio_antipodalIdx, neg_sq]
  have hhi_lo : ∀ i j : Fin m,
      vertexRatio m (hiIdx m i) (loIdx m j) ^ 2 = vertexRatio m (loIdx m i) (hiIdx m j) ^ 2 := by
    intro i j
    have h1 :
        vertexRatio m (hiIdx m i) (loIdx m j) =
          vertexRatio m (antipodalIdx m (loIdx m i))
            (antipodalIdx m (antipodalIdx m (loIdx m j))) := by
      rw [antipodalIdx_loIdx, antipodalIdx_involutive]
    rw [h1, vertexRatio_antipodalIdx, neg_sq, antipodalIdx_loIdx]
  simp_rw [hhi_hi, hhi_lo, ← Finset.sum_add_distrib]
  have hfull_m :
      (∑ i : Fin m, ∑ j : Fin m,
        ((vertexRatio m (loIdx m i) (loIdx m j) ^ 2 +
            vertexRatio m (loIdx m i) (hiIdx m j) ^ 2) +
          (vertexRatio m (loIdx m i) (hiIdx m j) ^ 2 +
            vertexRatio m (loIdx m i) (loIdx m j) ^ 2))) =
        4 *
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            erdosIntegrand (2 * Real.pi * (i : ℕ) / m) (2 * Real.pi * (j : ℕ) / m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      vertexRatio_sq_diag_zero, vertexRatio_sq_loIdx_hiIdx_self]
    simp only [add_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hpair := vertexRatio_sq_loIdx_pair hij
    linear_combination 2 * hpair
  exact hfull_m

/-- Riemann-sum asymptotic for the real part of the quadratic differential sum:
`(π^2 / m^2) ∑_{i ≠ j} Re(ρ_{ij}^2) = Re(I) + O(1 / m)`. -/
theorem exists_sum_vertexRatio_sq_re_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 2 ≤ m →
      |(Real.pi ^ 2 / (m : ℝ) ^ 2) *
          (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (vertexRatio m i j ^ 2).re) -
        erdosIntegral.re| ≤ K / m := by
  obtain ⟨K, hK0, hK⟩ := exists_riemannSum_erdosIntegrand_bound
  refine ⟨K, hK0, fun m hm ↦ ?_⟩
  have hre :
      (Real.pi ^ 2 / (m : ℝ) ^ 2) *
          (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (vertexRatio m i j ^ 2).re) -
        erdosIntegral.re =
        (((4 * Real.pi ^ 2 / (m : ℝ) ^ 2 : ℂ) *
            (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
              erdosIntegrand (2 * Real.pi * (i : ℕ) / m) (2 * Real.pi * (j : ℕ) / m))) -
          erdosIntegral).re := by
    have hsum_re :
        (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, (vertexRatio m i j ^ 2).re) =
          (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, vertexRatio m i j ^ 2).re := by
      simp [Complex.re_sum]
    have hcoef :
        (4 * Real.pi ^ 2 / (m : ℝ) ^ 2 : ℂ) =
          (((4 * Real.pi ^ 2 / (m : ℝ) ^ 2 : ℝ) : ℂ)) := by
      push_cast
      rfl
    have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := rfl
    rw [hsum_re, sum_vertexRatio_sq_eq, hcoef, h4]
    simp only [Complex.sub_re, Complex.re_ofReal_mul]
    ring
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans (hK m hm)

end QuadraticReduction

end Papers.arxiv_2512_14251
