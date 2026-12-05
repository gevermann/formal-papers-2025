module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Three-parameter
   generalizations of formulas due to Guillera", arXiv:2502.15249,
   https://arxiv.org/abs/2502.15249, DOI: https://doi.org/10.1007/s11139-026-01417-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15249.DoubleAcceleration
public import Papers.arxiv_2502_15249.SeedEvaluations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Rapid-Convergence Series Examples (`-1 / 1024`) via Theorem 2

This module derives Guillera's 2002 `-1 / 1024` series for `1 / π²` and all six additional
`-1 / 1024` convergence-rate identities from Section 1 and Subsection 3.1 of Campbell
(`arXiv:2502.15249`), using `hasSum_thm2Term`, `f_b_succ`, the seed evaluations in
`SeedEvaluations`, and Pochhammer duplication.

## Main declarations

* `Papers.arxiv_2502_15249.guillera_2002_1024`
* `Papers.arxiv_2502_15249.example9_motivating2`
* `Papers.arxiv_2502_15249.example10`
* `Papers.arxiv_2502_15249.example11`
* `Papers.arxiv_2502_15249.amdeberhanZeilberger_zeta_three`
* `Papers.arxiv_2502_15249.chuZhang_ex62_zeta_three`
* `Papers.arxiv_2502_15249.pi_sq_81_div_16_series`

## Source correspondence

* `main.tex` (`arXiv:2502.15249`):
  - Section 1 (`L114-120`) and Subsection 3.1 (`L658`):
    `guillera_2002_1024`.
  - Section 1 (`L163-174`) and Subsection 3.1 (`L662-665`):
    `example9_motivating2`.
  - Subsection 3.1 (`L667-679`): `example10`.
  - Subsection 3.1 (`L681-694`): `example11`.
  - Subsection 3.1 (`L696-703`): `amdeberhanZeilberger_zeta_three`.
  - Subsection 3.1 (`L703-705`): `chuZhang_ex62_zeta_three`.
  - Subsection 3.1 (`L706-717`): `pi_sq_81_div_16_series`.

## Formalization Notes

* In Subsection 3.1 (`main.tex:677, 692`), the printed polynomials inside `\sum_{k=0}^\infty` use
  dummy variable `j` instead of `k`.
-/

public section

namespace Papers.arxiv_2502_15249

/-! ### Shared Reindexing and Pochhammer Duplication Helpers -/

private lemma rapid_series_of_thm2 {a b n : ℝ} (ha : a < (2 * n + 1) / 4)
    (hGab : Real.Gamma (a + b) ≠ 0) (hGna : Real.Gamma (1 + n - a) ≠ 0)
    (hGnab : Real.Gamma (1 + n - a + b) ≠ 0)
    (g : ℕ → ℝ) (s : ℕ) (c target : ℝ) (hc : c ≠ 0)
    (hmatch : ∀ j : ℕ, thm2Term a b n ((j : ℤ) - 1) = c * g (j + s))
    (hsum : f a b n / c + ∑ k ∈ Finset.range s, g k = target) :
    target = ∑' k : ℕ, g k := by
  have hs : HasSum (fun j : ℕ ↦ thm2Term a b n ((j : ℤ) - 1)) (f a b n) :=
    hasSum_thm2Term ha hGab hGna hGnab
  have hs_shift : HasSum (fun j : ℕ ↦ g (j + s)) (target - ∑ k ∈ Finset.range s, g k) := by
    have hmul : HasSum (fun j : ℕ ↦ c⁻¹ * thm2Term a b n ((j : ℤ) - 1)) (c⁻¹ * f a b n) :=
      hs.mul_left c⁻¹
    have hfun : (fun j : ℕ ↦ c⁻¹ * thm2Term a b n ((j : ℤ) - 1)) = fun j : ℕ ↦ g (j + s) := by
      ext j
      rw [hmatch j, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [hfun, inv_mul_eq_div, show f a b n / c = target - ∑ k ∈ Finset.range s, g k by linarith]
      at hmul
    exact hmul
  exact ((hasSum_nat_add_iff' s).mp hs_shift).tsum_eq.symm

private lemma gamma_pos_ne {x : ℝ} (hx : 0 < x) : Real.Gamma x ≠ 0 :=
  (Real.Gamma_pos_of_pos hx).ne'

private lemma gamma_neg_half_ne : Real.Gamma (-1 / 2 : ℝ) ≠ 0 := by
  intro h0
  have h1 : Real.Gamma (1 / 2 : ℝ) = 0 := by
    rw [show (1 / 2 : ℝ) = -1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h0, mul_zero]
  exact gamma_pos_ne (by norm_num : (0 : ℝ) < 1 / 2) h1

private lemma pochhammer_at_zero {a : ℝ} (ha : 0 < a := by norm_num) : pochhammer a 0 = 1 :=
  pochhammer_zero_of_ne_zero (gamma_pos_ne ha)

private lemma pochhammer_at_one {a : ℝ} (ha : 0 < a := by norm_num) : pochhammer a 1 = a :=
  pochhammer_one ha.ne' (gamma_pos_ne ha)

private lemma pne {a x : ℝ} (ha : 0 < a := by norm_num) (hx : 0 ≤ x := by positivity) :
    pochhammer a x ≠ 0 :=
  (pochhammer_pos ha (by linarith)).ne'

private lemma pochhammer_two_mul_nat {x : ℝ} (hx : 0 < x) (k : ℕ) :
    pochhammer x (2 * (k : ℝ)) =
      4 ^ k * pochhammer (x / 2) (k : ℝ) * pochhammer ((x + 1) / 2) (k : ℝ) := by
  induction k with
  | zero =>
    simp [pochhammer_at_zero hx, pochhammer_at_zero (by linarith : 0 < x / 2),
      pochhammer_at_zero (by linarith : 0 < (x + 1) / 2)]
  | succ k ih =>
    have h1 : x + 2 * (k : ℝ) ≠ 0 := by positivity
    have h2 : x + (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : x / 2 + (k : ℝ) ≠ 0 := by positivity
    have h4 : (x + 1) / 2 + (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, show 2 * ((k : ℝ) + 1) = (2 * (k : ℝ) + 1) + 1 by ring,
      pochhammer_add_one_right x (2 * (k : ℝ) + 1) h2,
      pochhammer_add_one_right x (2 * (k : ℝ)) h1,
      pochhammer_add_one_right (x / 2) (k : ℝ) h3,
      pochhammer_add_one_right ((x + 1) / 2) (k : ℝ) h4, ih, pow_succ]
    ring

private lemma pochhammer_thm2_denom {d : ℝ} (hd : 0 < d) (b : ℝ) (j : ℕ) :
    pochhammer (d + 1) ((j : ℝ) - 1) * pochhammer (d + (j : ℝ)) ((j : ℝ) + b) =
      d⁻¹ * pochhammer d (2 * (j : ℝ) + b) := by
  have h1 : pochhammer d (j : ℝ) = d * pochhammer (d + 1) ((j : ℝ) - 1) := by
    conv_lhs => rw [show (j : ℝ) = ((j : ℝ) - 1) + 1 by ring]
    exact pochhammer_add_one_left d ((j : ℝ) - 1)
  have h2 : pochhammer d (2 * (j : ℝ) + b) =
      pochhammer d (j : ℝ) * pochhammer (d + (j : ℝ)) ((j : ℝ) + b) := by
    rw [show 2 * (j : ℝ) + b = (j : ℝ) + ((j : ℝ) + b) by ring]
    exact pochhammer_add d (j : ℝ) ((j : ℝ) + b) (gamma_pos_ne (by positivity))
  rw [h2, h1, mul_assoc, inv_mul_cancel_left₀ hd.ne']

private lemma thm2Term_nat_sub_one_comb {a b n : ℝ} (hd : 0 < n - a + 1) (j : ℕ) :
    thm2Term a b n ((j : ℤ) - 1) =
      s₁ a n * (-4 * (-1 / 4 : ℝ) ^ j) *
        ((q₁ a b n ((j : ℤ) - 1) + s₂ a b n ((j : ℤ) - 1)) / q₂ a n ((j : ℤ) - 1)) *
        ((pochhammer (n - 2 * a + 2) ((j : ℝ) - 1)) ^ 5 * (pochhammer a ((j : ℝ) + b)) ^ 4 /
          (pochhammer (n - 2 * a + 3 / 2) ((j : ℝ) - 1) *
            ((n - a + 1)⁻¹ * pochhammer (n - a + 1) (2 * (j : ℝ) + b)) ^ 4)) := by
  rw [thm2Term_eq]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [sub_eq_add_neg (j : ℤ) 1, zpow_add₀ (by norm_num : (-1 / 4 : ℝ) ≠ 0),
    zpow_natCast, show (-1 / 4 : ℝ) ^ (-1 : ℤ) = -4 by norm_num, mul_comm ((-1 / 4 : ℝ) ^ j) (-4),
    ← sub_eq_add_neg (j : ℤ) 1, show (j : ℝ) - 1 + b + 1 = (j : ℝ) + b by ring,
    show n + ((j : ℝ) - 1) - a + 2 = n - a + 1 + (j : ℝ) by ring,
    mul_assoc (s₁ a n * (-4 * (-1 / 4 : ℝ) ^ j) *
      ((q₁ a b n ((j : ℤ) - 1) + s₂ a b n ((j : ℤ) - 1)) / q₂ a n ((j : ℤ) - 1))),
    div_mul_div_comm, mul_assoc (pochhammer (n - 2 * a + 3 / 2) ((j : ℝ) - 1)), ← mul_pow,
    show n - a + 2 = (n - a + 1) + 1 by ring, pochhammer_thm2_denom hd b j]

private lemma neg_quarter_div_four_pow4 (m : ℕ) :
    (-1 / 4 : ℝ) ^ m / ((4 : ℝ) ^ m) ^ 4 = (-1 / 1024 : ℝ) ^ m := by
  rw [div_eq_mul_inv, ← pow_mul, mul_comm m 4, pow_mul, ← inv_pow, ← mul_pow]
  norm_num

/-! ### Common Pochhammer Shift Helpers -/

private lemma pochhammer_add_two_left (a x : ℝ) :
    pochhammer a (x + 2) = a * (a + 1) * pochhammer (a + 2) x := by
  rw [show x + 2 = (x + 1) + 1 by ring, pochhammer_add_one_left, pochhammer_add_one_left,
    add_assoc, one_add_one_eq_two, mul_assoc]

private lemma pochhammer_add_three_left (a x : ℝ) :
    pochhammer a (x + 3) = a * (a + 1) * (a + 2) * pochhammer (a + 3) x := by
  rw [show x + 3 = (x + 1) + 2 by ring, pochhammer_add_two_left, pochhammer_add_one_left,
    show a + 2 + 1 = a + 3 by ring]
  ring

private lemma pochhammer_two_sub_one_eq_one (j : ℕ) :
    pochhammer 2 ((j : ℝ) - 1) = pochhammer 1 (j : ℝ) := by
  conv_rhs => rw [show (j : ℝ) = ((j : ℝ) - 1) + 1 by ring]
  rw [pochhammer_add_one_left, show (1 : ℝ) + 1 = 2 by norm_num, one_mul]

private lemma pochhammer_half_succ_eq_five_halves (j : ℕ) :
    pochhammer (5 / 2) ((j : ℝ) - 1) = (4 / 3 : ℝ) * pochhammer (1 / 2) ((j : ℝ) + 1) := by
  have h := pochhammer_add_two_left (1 / 2) ((j : ℝ) - 1)
  rw [show ((j : ℝ) - 1) + 2 = (j : ℝ) + 1 by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    show (1 / 2 : ℝ) + 2 = 5 / 2 by norm_num] at h
  linarith

private lemma pochhammer_neg_half_succ_eq_five_halves (j : ℕ) :
    pochhammer (5 / 2) ((j : ℝ) - 1) =
      -(4 / 3 : ℝ) * (2 * (j : ℝ) + 1) * pochhammer (-1 / 2) ((j : ℝ) + 1) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 := pochhammer_add_two_left (-1 / 2) ((j : ℝ) - 1)
  have h2 := pochhammer_add_one_left (3 / 2) ((j : ℝ) - 1)
  have h3 := pochhammer_add_one_right (3 / 2) ((j : ℝ) - 1) (by linarith)
  rw [show ((j : ℝ) - 1) + 2 = (j : ℝ) + 1 by ring,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, show (-1 / 2 : ℝ) + 2 = 3 / 2 by norm_num] at h1
  rw [show ((j : ℝ) - 1) + 1 = (j : ℝ) by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h2
  rw [show ((j : ℝ) - 1) + 1 = (j : ℝ) by ring,
    show (3 / 2 : ℝ) + ((j : ℝ) - 1) = (j : ℝ) + 1 / 2 by ring] at h3
  have h32 : pochhammer (3 / 2) ((j : ℝ) - 1) = -4 * pochhammer (-1 / 2) ((j : ℝ) + 1) := by
    linarith
  rw [h32] at h3; linarith [h2, h3]

private lemma pochhammer_two_sub_one_eq_one_succ (j : ℕ) :
    pochhammer 2 ((j : ℝ) - 1) = ((j : ℝ) + 1)⁻¹ * pochhammer 1 ((j : ℝ) + 1) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 := pochhammer_add_one_left 1 (j : ℝ)
  have h2 := pochhammer_add_one_right 2 ((j : ℝ) - 1) (by linarith)
  rw [show (1 : ℝ) + 1 = 2 by norm_num, one_mul] at h1
  rw [show ((j : ℝ) - 1) + 1 = (j : ℝ) by ring,
    show (2 : ℝ) + ((j : ℝ) - 1) = (j : ℝ) + 1 by ring] at h2
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [h1, h2]; field_simp

private lemma pochhammer_one_two_mul_succ (j : ℕ) :
    pochhammer 2 (2 * (j : ℝ) + 1) =
      4 ^ (j + 1) * pochhammer (1 / 2) ((j : ℝ) + 1) * pochhammer 1 ((j : ℝ) + 1) := by
  have h := pochhammer_two_mul_nat (x := 1) (by norm_num) (j + 1)
  have h1 := pochhammer_add_one_left 1 (2 * (j : ℝ) + 1)
  rw [show 2 * ((j + 1 : ℕ) : ℝ) = (2 * (j : ℝ) + 1) + 1 by push_cast; ring,
    show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring,
    show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num] at h
  rw [show (1 : ℝ) + 1 = 2 by norm_num, one_mul] at h1
  rw [← h1, h]

private lemma pochhammer_two_two_mul (j : ℕ) :
    pochhammer 2 (2 * (j : ℝ)) =
      (2 * (j : ℝ) + 1) * 4 ^ j * pochhammer (1 / 2) (j : ℝ) * pochhammer 1 (j : ℝ) := by
  have h1 := pochhammer_add_one_left 1 (2 * (j : ℝ))
  have h2 := pochhammer_add_one_right 1 (2 * (j : ℝ)) (by positivity)
  rw [show (1 : ℝ) + 1 = 2 by norm_num, one_mul] at h1
  rw [pochhammer_two_mul_nat (x := 1) (by norm_num) j,
    show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num] at h2
  rw [← h1, h2]; ring

private lemma pochhammer_three_two_mul (j : ℕ) :
    pochhammer 3 (2 * (j : ℝ)) =
      (2 * (j : ℝ) + 1) * 4 ^ j * pochhammer (1 / 2) (j : ℝ) * pochhammer 1 ((j : ℝ) + 1) := by
  have h1 := pochhammer_add_two_left 1 (2 * (j : ℝ))
  have h2 := pochhammer_add_one_right 1 (2 * (j : ℝ) + 1) (by positivity)
  have h3 := pochhammer_add_one_right 1 (2 * (j : ℝ)) (by positivity)
  have h4 := pochhammer_add_one_right 1 (j : ℝ) (by positivity)
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num, one_mul] at h1
  rw [show 2 * (j : ℝ) + 1 + 1 = 2 * (j : ℝ) + 2 by ring,
    show (1 : ℝ) + (2 * (j : ℝ) + 1) = 2 * (j : ℝ) + 2 by ring] at h2
  rw [show (1 : ℝ) + 2 * (j : ℝ) = 2 * (j : ℝ) + 1 by ring,
    pochhammer_two_mul_nat (x := 1) (by norm_num) j,
    show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num] at h3
  rw [show (1 : ℝ) + (j : ℝ) = (j : ℝ) + 1 by ring] at h4
  have h1' : 2 * pochhammer 3 (2 * (j : ℝ)) =
      (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) *
        (4 ^ j * pochhammer (1 / 2) (j : ℝ) * pochhammer 1 (j : ℝ)) := by
    rw [← h1, h2, h3]; ring
  calc pochhammer 3 (2 * (j : ℝ))
      = (2 * pochhammer 3 (2 * (j : ℝ))) / 2 := by ring
    _ = (2 * (j : ℝ) + 1) * 4 ^ j * pochhammer (1 / 2) (j : ℝ) *
          (((j : ℝ) + 1) * pochhammer 1 (j : ℝ)) := by rw [h1']; ring
    _ = (2 * (j : ℝ) + 1) * 4 ^ j * pochhammer (1 / 2) (j : ℝ) *
          pochhammer 1 ((j : ℝ) + 1) := by rw [← h4]

private lemma pochhammer_four_two_mul (j : ℕ) :
    ((j : ℝ) + 2) * pochhammer 4 (2 * (j : ℝ)) =
      (1 / 3 : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1) * 4 ^ j *
        pochhammer (1 / 2) (j : ℝ) * pochhammer 1 ((j : ℝ) + 2) := by
  have h1 := pochhammer_add_three_left 1 (2 * (j : ℝ))
  have h2 := pochhammer_add_one_right 1 (2 * (j : ℝ) + 2) (by positivity)
  have h3 := pochhammer_add_one_right 1 (2 * (j : ℝ) + 1) (by positivity)
  have h4 := pochhammer_add_one_right 1 (2 * (j : ℝ)) (by positivity)
  have hs1 := pochhammer_add_one_right 1 ((j : ℝ) + 1) (by positivity)
  have hs2 := pochhammer_add_one_right 1 (j : ℝ) (by positivity)
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
    show (1 : ℝ) + 3 = 4 by norm_num] at h1
  rw [show 2 * (j : ℝ) + 2 + 1 = 2 * (j : ℝ) + 3 by ring,
    show (1 : ℝ) + (2 * (j : ℝ) + 2) = 2 * (j : ℝ) + 3 by ring] at h2
  rw [show 2 * (j : ℝ) + 1 + 1 = 2 * (j : ℝ) + 2 by ring,
    show (1 : ℝ) + (2 * (j : ℝ) + 1) = 2 * (j : ℝ) + 2 by ring] at h3
  rw [show (1 : ℝ) + 2 * (j : ℝ) = 2 * (j : ℝ) + 1 by ring,
    pochhammer_two_mul_nat (x := 1) (by norm_num) j,
    show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) / 2 = 1 by norm_num] at h4
  have hs : ((j : ℝ) + 2) * ((j : ℝ) + 1) * pochhammer 1 (j : ℝ) =
      pochhammer 1 ((j : ℝ) + 2) := by
    rw [show ((j : ℝ) + 1) + 1 = (j : ℝ) + 2 by ring,
      show (1 : ℝ) + ((j : ℝ) + 1) = (j : ℝ) + 2 by ring] at hs1
    rw [show (1 : ℝ) + (j : ℝ) = (j : ℝ) + 1 by ring] at hs2
    rw [hs1, hs2, mul_assoc]
  have hp4 : 6 * pochhammer 4 (2 * (j : ℝ)) =
      (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) *
        (4 ^ j * pochhammer (1 / 2) (j : ℝ) * pochhammer 1 (j : ℝ)) := by
    rw [show 6 * pochhammer 4 (2 * (j : ℝ)) = 1 * 2 * 3 * pochhammer 4 (2 * (j : ℝ)) by ring,
      ← h1, h2, h3, h4]
    ring
  calc ((j : ℝ) + 2) * pochhammer 4 (2 * (j : ℝ))
      = ((j : ℝ) + 2) * (6 * pochhammer 4 (2 * (j : ℝ))) / 6 := by ring
    _ = (1 / 3 : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1) * 4 ^ j *
          pochhammer (1 / 2) (j : ℝ) *
          (((j : ℝ) + 2) * ((j : ℝ) + 1) * pochhammer 1 (j : ℝ)) := by rw [hp4]; ring
    _ = (1 / 3 : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1) * 4 ^ j *
          pochhammer (1 / 2) (j : ℝ) * pochhammer 1 ((j : ℝ) + 2) := by rw [hs]

private lemma pochhammer_three_fourths_shift (x : ℝ) (hx : 0 ≤ x) :
    (x + 3 / 4) * pochhammer (3 / 4) x = (3 / 4 : ℝ) * pochhammer (7 / 4) x := by
  have h1 := pochhammer_add_one_left (3 / 4) x
  have h2 := pochhammer_add_one_right (3 / 4) x (by linarith)
  rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at h1
  linarith

/-! ### Guillera (2002) and Examples 9–11 (`1 / π²` Series) -/

private lemma guillera_hqsum (j : ℕ) :
    q₁ (1 / 2) 1 (3 / 2) ((j : ℤ) - 1) + s₂ (1 / 2) 1 (3 / 2) ((j : ℤ) - 1) =
      -(820 * ((j : ℝ) + 1) ^ 2 + 180 * ((j : ℝ) + 1) + 13) / 64 := by
  have h23 : 2 * (j : ℝ) + 3 ≠ 0 := by positivity
  rw [q₁_def, s₂_def]; push_cast
  rw [show -2 * (1 / 2 : ℝ) + ((j : ℝ) - 1) + 3 / 2 + 2 = (2 * (j : ℝ) + 3) / 2 by ring,
    show 2 * (1 : ℝ) + 3 * ((j : ℝ) - 1) + 3 / 2 + 4 = (6 * (j : ℝ) + 9) / 2 by ring,
    show -(1 / 2 : ℝ) + 1 + 2 * ((j : ℝ) - 1) + 3 / 2 + 3 = 2 * (j : ℝ) + 3 by ring]
  field_simp; ring

private lemma guillera_match_alg (q p4 j1 poly P Q : ℝ)
    (hj1 : j1 ≠ 0) (hp4 : p4 ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (-243 / 4096 : ℝ) * (16 * q) * ((-poly / 64) / (-2 * j1)) *
        ((4 / 3 * P) ^ 5 * P ^ 4 / (j1⁻¹ * Q * (2⁻¹ * (p4 * P * Q)) ^ 4)) =
      (-1 / 2 : ℝ) * ((q / p4 ^ 4) * (P ^ 5 / Q ^ 5) * poly) := by
  field_simp; ring

/-- Guillera's 2002 `-1 / 1024` series for `128 / π²` (`main.tex:114-120, 658`), derived from
Theorem 2 at `(a, b, n) = (1 / 2, 1, 3 / 2)` via `k = j + 1` and ratio `-1 / 2`. -/
theorem guillera_2002_1024 :
    (128 : ℝ) / Real.pi ^ 2 =
      ∑' k : ℕ, (-1 / 1024 : ℝ) ^ k *
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2] [1, 1, 1, 1, 1] (k : ℝ) *
        (820 * (k : ℝ) ^ 2 + 180 * (k : ℝ) + 13) := by
  have hf : f (1 / 2) 1 (3 / 2) = 13 / 2 - 64 / Real.pi ^ 2 := by
    have h := f_b_succ (a := 1 / 2) (b := 0) (n := 3 / 2) (by norm_num)
    rw [zero_add, f_half_zero_three_halves, F_def, hypergeomBracket_four_four] at h
    simp only [Nat.cast_zero, add_zero, show (1 : ℝ) + 3 / 2 - 1 / 2 = 2 by norm_num,
      pochhammer_at_zero (a := 1 / 2), pochhammer_at_zero (a := 2)] at h
    rw [h]; ring
  refine rapid_series_of_thm2 (a := 1 / 2) (b := 1) (n := 3 / 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 1 (-1 / 2) _ (by norm_num) (fun j ↦ ?_) ?_
  · rw [thm2Term_nat_sub_one_comb (by norm_num)]
    have hs1 : s₁ (1 / 2) (3 / 2) = -243 / 4096 := by rw [s₁_def]; norm_num
    have hq2 : q₂ (1 / 2) (3 / 2) ((j : ℤ) - 1) = -2 * ((j : ℝ) + 1) := by
      rw [q₂_def]; push_cast; ring
    rw [hs1, hq2, guillera_hqsum,
      show (3 / 2 : ℝ) - 2 * (1 / 2) + 2 = 5 / 2 by norm_num,
      show (3 / 2 : ℝ) - 2 * (1 / 2) + 3 / 2 = 2 by norm_num,
      show (3 / 2 : ℝ) - 1 / 2 + 1 = 2 by norm_num,
      show (-4 : ℝ) * (-1 / 4 : ℝ) ^ j = 16 * (-1 / 4 : ℝ) ^ (j + 1) by rw [pow_succ]; ring,
      show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      pochhammer_half_succ_eq_five_halves, pochhammer_two_sub_one_eq_one_succ,
      pochhammer_one_two_mul_succ, hypergeomBracket_five_five]
    have hmain := guillera_match_alg ((-1 / 4 : ℝ) ^ (j + 1)) ((4 : ℝ) ^ (j + 1))
      ((j : ℝ) + 1) (820 * ((j : ℝ) + 1) ^ 2 + 180 * ((j : ℝ) + 1) + 13)
      (pochhammer (1 / 2) ((j : ℝ) + 1)) (pochhammer 1 ((j : ℝ) + 1))
      (by positivity) (by positivity) pne pne
    rw [neg_quarter_div_four_pow4 (j + 1)] at hmain
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using hmain
  · simp only [Finset.sum_range_one, Nat.cast_zero, hypergeomBracket_five_five,
      pochhammer_at_zero (a := 1 / 2), pochhammer_at_zero (a := 1)]
    rw [hf]; ring

private lemma example9_hqsum (j : ℕ) :
    q₁ (1 / 2) 0 (3 / 2) ((j : ℤ) - 1) + s₂ (1 / 2) 0 (3 / 2) ((j : ℤ) - 1) =
      (-(2 * (j : ℝ) + 1) * (6560 * ((j : ℝ) + 1) ^ 5 - 528 * ((j : ℝ) + 1) ^ 4 +
        176 * ((j : ℝ) + 1) ^ 3 + 8 * ((j : ℝ) + 1) ^ 2 - 6 * ((j : ℝ) + 1) - 1) / 64) /
        (16 * ((j : ℝ) + 1) ^ 4) := by
  have hj1 : ((j : ℝ) + 1) ^ 4 ≠ 0 := by positivity
  rw [q₁_def, s₂_def]; push_cast
  rw [show -2 * (1 / 2 : ℝ) + ((j : ℝ) - 1) + 3 / 2 + 2 = (j : ℝ) + 3 / 2 by ring,
    show 2 * (0 : ℝ) + 3 * ((j : ℝ) - 1) + 3 / 2 + 4 = 3 * (j : ℝ) + 5 / 2 by ring,
    show -(1 / 2 : ℝ) + 0 + 2 * ((j : ℝ) - 1) + 3 / 2 + 3 = 2 * ((j : ℝ) + 1) by ring,
    show (2 * ((j : ℝ) + 1)) ^ 4 = 16 * ((j : ℝ) + 1) ^ 4 by ring]
  field_simp; ring

private lemma example9_match_alg (q p4 j1 j2 poly P R R0 Q : ℝ)
    (hj1 : j1 ≠ 0) (hj2 : j2 ≠ 0) (hp4 : p4 ≠ 0) (hR0 : R0 ≠ 0) (hQ : Q ≠ 0) :
    (-243 / 4096 : ℝ) * (-4 * q) * (((-j2 * poly / 64) / (16 * j1 ^ 4)) / (-2 * j1)) *
        ((-(4 / 3) * j2 * P) ^ 3 * (4 / 3 * R) ^ 2 * R0 ^ 4 /
          (j1⁻¹ * Q * (2⁻¹ * j2 * p4 * R0 * j1⁻¹ * Q) ^ 4)) =
      8 * (((-1 / 1024 : ℝ) * (q / p4 ^ 4)) * (P ^ 3 * R ^ 2 / Q ^ 5) * poly) := by
  field_simp; ring

/-- Example 9 (`\label{motivating2}`, `main.tex:163-174, 662-665`), derived from Theorem 2 at
`(a, b, n) = (1 / 2, 0, 3 / 2)` via `k = j + 1` and ratio `8`. -/
theorem example9_motivating2 :
    -(8 : ℝ) / Real.pi ^ 2 =
      ∑' k : ℕ, (-1 / 1024 : ℝ) ^ k *
        hypergeomBracket [-1 / 2, -1 / 2, -1 / 2, 1 / 2, 1 / 2] [1, 1, 1, 1, 1] (k : ℝ) *
        (6560 * (k : ℝ) ^ 5 - 528 * (k : ℝ) ^ 4 + 176 * (k : ℝ) ^ 3 +
          8 * (k : ℝ) ^ 2 - 6 * (k : ℝ) - 1) := by
  refine rapid_series_of_thm2 (a := 1 / 2) (b := 0) (n := 3 / 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 1 8 _ (by norm_num) (fun j ↦ ?_) ?_
  · rw [thm2Term_nat_sub_one_comb (by norm_num)]
    have hs1 : s₁ (1 / 2) (3 / 2) = -243 / 4096 := by rw [s₁_def]; norm_num
    have hq2 : q₂ (1 / 2) (3 / 2) ((j : ℤ) - 1) = -2 * ((j : ℝ) + 1) := by
      rw [q₂_def]; push_cast; ring
    have hnum5 : pochhammer (5 / 2) ((j : ℝ) - 1) ^ 5 =
        (-(4 / 3 : ℝ) * (2 * (j : ℝ) + 1) * pochhammer (-1 / 2) ((j : ℝ) + 1)) ^ 3 *
          ((4 / 3 : ℝ) * pochhammer (1 / 2) ((j : ℝ) + 1)) ^ 2 := by
      rw [show pochhammer (5 / 2) ((j : ℝ) - 1) ^ 5 =
        pochhammer (5 / 2) ((j : ℝ) - 1) ^ 3 * pochhammer (5 / 2) ((j : ℝ) - 1) ^ 2 by ring]
      nth_rw 1 [pochhammer_neg_half_succ_eq_five_halves]
      rw [pochhammer_half_succ_eq_five_halves]
    have hp1 : pochhammer 1 (j : ℝ) = ((j : ℝ) + 1)⁻¹ * pochhammer 1 ((j : ℝ) + 1) := by
      have h := pochhammer_add_one_right 1 (j : ℝ) (by positivity)
      rw [show (1 : ℝ) + (j : ℝ) = (j : ℝ) + 1 by ring] at h
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      rw [h]; field_simp
    rw [hs1, hq2, example9_hqsum,
      show (3 / 2 : ℝ) - 2 * (1 / 2) + 2 = 5 / 2 by norm_num,
      show (3 / 2 : ℝ) - 2 * (1 / 2) + 3 / 2 = 2 by norm_num,
      show (3 / 2 : ℝ) - 1 / 2 + 1 = 2 by norm_num,
      show (j : ℝ) + 0 = (j : ℝ) by ring, show 2 * (j : ℝ) + 0 = 2 * (j : ℝ) by ring,
      hnum5, pochhammer_two_sub_one_eq_one_succ, pochhammer_two_two_mul, hp1,
      hypergeomBracket_three_two_five]
    have hmain := example9_match_alg ((-1 / 4 : ℝ) ^ j) ((4 : ℝ) ^ j) ((j : ℝ) + 1)
      (2 * (j : ℝ) + 1)
      (6560 * ((j : ℝ) + 1) ^ 5 - 528 * ((j : ℝ) + 1) ^ 4 + 176 * ((j : ℝ) + 1) ^ 3 +
        8 * ((j : ℝ) + 1) ^ 2 - 6 * ((j : ℝ) + 1) - 1)
      (pochhammer (-1 / 2) ((j : ℝ) + 1)) (pochhammer (1 / 2) ((j : ℝ) + 1))
      (pochhammer (1 / 2) (j : ℝ)) (pochhammer 1 ((j : ℝ) + 1))
      (by positivity) (by positivity) (by positivity) pne pne
    rw [neg_quarter_div_four_pow4 j, ← pow_succ'] at hmain
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using hmain
  · simp only [Finset.sum_range_one, Nat.cast_zero, hypergeomBracket_three_two_five,
      pochhammer_zero_of_ne_zero gamma_neg_half_ne, pochhammer_at_zero (a := 1 / 2),
      pochhammer_at_zero (a := 1)]
    rw [f_half_zero_three_halves]; norm_num; ring

private lemma pochhammer_three_halves_succ_eq_seven_halves (j : ℕ) :
    pochhammer (7 / 2) ((j : ℝ) - 1) = (4 / 15 : ℝ) * pochhammer (3 / 2) ((j : ℝ) + 1) := by
  have h := pochhammer_add_two_left (3 / 2) ((j : ℝ) - 1)
  rw [show ((j : ℝ) - 1) + 2 = (j : ℝ) + 1 by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num,
    show (3 / 2 : ℝ) + 2 = 7 / 2 by norm_num] at h
  linarith

private lemma pochhammer_neg_half_succ_eq_seven_halves (j : ℕ) :
    pochhammer (7 / 2) ((j : ℝ) - 1) =
      -(4 / 15 : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1) *
        pochhammer (-1 / 2) ((j : ℝ) + 1) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 := pochhammer_add_two_left (-1 / 2) ((j : ℝ) - 1)
  have h2 := pochhammer_add_two_left (3 / 2) ((j : ℝ) - 1)
  have h3 := pochhammer_add_one_right (3 / 2) (j : ℝ) (by positivity)
  have h4 := pochhammer_add_one_right (3 / 2) ((j : ℝ) - 1) (by linarith)
  rw [show ((j : ℝ) - 1) + 2 = (j : ℝ) + 1 by ring,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, show (-1 / 2 : ℝ) + 2 = 3 / 2 by norm_num] at h1
  rw [show ((j : ℝ) - 1) + 2 = (j : ℝ) + 1 by ring,
    show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, show (3 / 2 : ℝ) + 2 = 7 / 2 by norm_num] at h2
  rw [show (3 / 2 : ℝ) + (j : ℝ) = (j : ℝ) + 3 / 2 by ring] at h3
  rw [show ((j : ℝ) - 1) + 1 = (j : ℝ) by ring,
    show (3 / 2 : ℝ) + ((j : ℝ) - 1) = (j : ℝ) + 1 / 2 by ring] at h4
  have h32 : pochhammer (3 / 2) ((j : ℝ) - 1) = -4 * pochhammer (-1 / 2) ((j : ℝ) + 1) := by
    linarith
  have hprod : ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1)) * pochhammer (3 / 2) ((j : ℝ) - 1) =
      15 * pochhammer (7 / 2) ((j : ℝ) - 1) := by
    calc ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1)) * pochhammer (3 / 2) ((j : ℝ) - 1)
        = 4 * ((j : ℝ) + 3 / 2) * (((j : ℝ) + 1 / 2) * pochhammer (3 / 2) ((j : ℝ) - 1)) := by
            ring
      _ = 4 * (((j : ℝ) + 3 / 2) * pochhammer (3 / 2) (j : ℝ)) := by rw [← h4]; ring
      _ = 4 * pochhammer (3 / 2) ((j : ℝ) + 1) := by rw [← h3]
      _ = 15 * pochhammer (7 / 2) ((j : ℝ) - 1) := by linarith [h2]
  rw [h32] at hprod; linarith

private lemma pochhammer_three_sub_one_eq_two_succ (j : ℕ) :
    pochhammer 3 ((j : ℝ) - 1) = (2 * ((j : ℝ) + 2))⁻¹ * pochhammer 2 ((j : ℝ) + 1) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 := pochhammer_add_one_left 2 (j : ℝ)
  have h2 := pochhammer_add_one_right 3 ((j : ℝ) - 1) (by linarith)
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at h1
  rw [show ((j : ℝ) - 1) + 1 = (j : ℝ) by ring,
    show (3 : ℝ) + ((j : ℝ) - 1) = (j : ℝ) + 2 by ring] at h2
  have hj2 : 2 * ((j : ℝ) + 2) ≠ 0 := by positivity
  rw [h1, h2]; field_simp

private lemma example10_hqsum (j : ℕ) :
    q₁ (1 / 2) 0 (5 / 2) ((j : ℤ) - 1) + s₂ (1 / 2) 0 (5 / 2) ((j : ℤ) - 1) =
      (-(13120 * ((j : ℝ) + 1) ^ 6 + 34368 * ((j : ℝ) + 1) ^ 5 +
        36144 * ((j : ℝ) + 1) ^ 4 + 17888 * ((j : ℝ) + 1) ^ 3 +
        2956 * ((j : ℝ) + 1) ^ 2 - 540 * ((j : ℝ) + 1) - 99) / 64) /
        (2 * (j : ℝ) + 3) ^ 4 := by
  have hh3 : (2 * (j : ℝ) + 3) ^ 4 ≠ 0 := by positivity
  rw [q₁_def, s₂_def]; push_cast
  rw [show -2 * (1 / 2 : ℝ) + ((j : ℝ) - 1) + 5 / 2 + 2 = (j : ℝ) + 5 / 2 by ring,
    show 2 * (0 : ℝ) + 3 * ((j : ℝ) - 1) + 5 / 2 + 4 = 3 * (j : ℝ) + 7 / 2 by ring,
    show -(1 / 2 : ℝ) + 0 + 2 * ((j : ℝ) - 1) + 5 / 2 + 3 = 2 * (j : ℝ) + 3 by ring]
  field_simp; ring

private lemma example10_match_alg (q p4 j2 h1 h3 poly P R R0 Q1 Q2 : ℝ)
    (hj2 : j2 ≠ 0) (hh1 : h1 ≠ 0) (hh3 : h3 ≠ 0) (hp4 : p4 ≠ 0) (hR0 : R0 ≠ 0)
    (hQ1 : Q1 ≠ 0) (hQ2 : Q2 ≠ 0) :
    (-3125 / 41472 : ℝ) * (-4 * q) * (((-poly / 64) / h3 ^ 4) / (-2 * j2)) *
        ((-(4 / 15) * h3 * h1 * P) ^ 4 * (4 / 15 * R) * R0 ^ 4 /
          ((2 * j2)⁻¹ * Q2 * (3⁻¹ * h1 * p4 * R0 * Q1) ^ 4)) =
      (-128 / 243 : ℝ) * (((-1 / 1024 : ℝ) * (q / p4 ^ 4)) *
        ((P ^ 4 * R) / (Q1 ^ 4 * Q2)) * poly) := by
  field_simp; ring

/-- Example 10 (`main.tex:667-679`), derived from Theorem 2 at `(a, b, n) = (1 / 2, 0, 5 / 2)`
via `k = j + 1` and ratio `-128 / 243`. -/
theorem example10 :
    -(1024 : ℝ) / Real.pi ^ 2 =
      ∑' k : ℕ, (-1 / 1024 : ℝ) ^ k *
        hypergeomBracket [-1 / 2, -1 / 2, -1 / 2, -1 / 2, 3 / 2] [1, 1, 1, 1, 2] (k : ℝ) *
        (13120 * (k : ℝ) ^ 6 + 34368 * (k : ℝ) ^ 5 + 36144 * (k : ℝ) ^ 4 +
          17888 * (k : ℝ) ^ 3 + 2956 * (k : ℝ) ^ 2 - 540 * (k : ℝ) - 99) := by
  refine rapid_series_of_thm2 (a := 1 / 2) (b := 0) (n := 5 / 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 1 (-128 / 243) _ (by norm_num) (fun j ↦ ?_) ?_
  · rw [thm2Term_nat_sub_one_comb (by norm_num)]
    have hs1 : s₁ (1 / 2) (5 / 2) = -3125 / 41472 := by rw [s₁_def]; norm_num
    have hq2 : q₂ (1 / 2) (5 / 2) ((j : ℤ) - 1) = -2 * ((j : ℝ) + 2) := by
      rw [q₂_def]; push_cast; ring
    have hnum5 : pochhammer (7 / 2) ((j : ℝ) - 1) ^ 5 =
        (-(4 / 15 : ℝ) * (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1) *
          pochhammer (-1 / 2) ((j : ℝ) + 1)) ^ 4 *
          ((4 / 15 : ℝ) * pochhammer (3 / 2) ((j : ℝ) + 1)) := by
      rw [show pochhammer (7 / 2) ((j : ℝ) - 1) ^ 5 =
        pochhammer (7 / 2) ((j : ℝ) - 1) ^ 4 * pochhammer (7 / 2) ((j : ℝ) - 1) by ring]
      nth_rw 1 [pochhammer_neg_half_succ_eq_seven_halves]
      rw [pochhammer_three_halves_succ_eq_seven_halves]
    rw [hs1, hq2, example10_hqsum,
      show (5 / 2 : ℝ) - 2 * (1 / 2) + 2 = 7 / 2 by norm_num,
      show (5 / 2 : ℝ) - 2 * (1 / 2) + 3 / 2 = 3 by norm_num,
      show (5 / 2 : ℝ) - 1 / 2 + 1 = 3 by norm_num,
      show (j : ℝ) + 0 = (j : ℝ) by ring, show 2 * (j : ℝ) + 0 = 2 * (j : ℝ) by ring,
      hnum5, pochhammer_three_sub_one_eq_two_succ, pochhammer_three_two_mul,
      hypergeomBracket_four_one_four_one]
    have hmain := example10_match_alg ((-1 / 4 : ℝ) ^ j) ((4 : ℝ) ^ j) ((j : ℝ) + 2)
      (2 * (j : ℝ) + 1) (2 * (j : ℝ) + 3)
      (13120 * ((j : ℝ) + 1) ^ 6 + 34368 * ((j : ℝ) + 1) ^ 5 +
        36144 * ((j : ℝ) + 1) ^ 4 + 17888 * ((j : ℝ) + 1) ^ 3 +
        2956 * ((j : ℝ) + 1) ^ 2 - 540 * ((j : ℝ) + 1) - 99)
      (pochhammer (-1 / 2) ((j : ℝ) + 1)) (pochhammer (3 / 2) ((j : ℝ) + 1))
      (pochhammer (1 / 2) (j : ℝ)) (pochhammer 1 ((j : ℝ) + 1)) (pochhammer 2 ((j : ℝ) + 1))
      (by positivity) (by positivity) (by positivity) (by positivity) pne pne pne
    rw [neg_quarter_div_four_pow4 j, ← pow_succ'] at hmain
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using hmain
  · simp only [Finset.sum_range_one, Nat.cast_zero, hypergeomBracket_four_one_four_one,
      pochhammer_zero_of_ne_zero gamma_neg_half_ne, pochhammer_at_zero (a := 3 / 2),
      pochhammer_at_zero (a := 1), pochhammer_at_zero (a := 2)]
    rw [f_half_zero_five_halves]; norm_num; ring

private lemma pochhammer_three_halves_add_two_eq_nine_halves (j : ℕ) :
    pochhammer (9 / 2) ((j : ℝ) - 1) = (8 / 105 : ℝ) * pochhammer (3 / 2) ((j : ℝ) + 2) := by
  have h := pochhammer_add_three_left (3 / 2) ((j : ℝ) - 1)
  rw [show ((j : ℝ) - 1) + 3 = (j : ℝ) + 2 by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num,
    show (3 / 2 : ℝ) + 2 = 7 / 2 by norm_num, show (3 / 2 : ℝ) + 3 = 9 / 2 by norm_num] at h
  linarith

private lemma pochhammer_four_sub_one_eq_two_add_two (j : ℕ) :
    pochhammer 4 ((j : ℝ) - 1) = (6 * ((j : ℝ) + 3))⁻¹ * pochhammer 2 ((j : ℝ) + 2) := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 := pochhammer_add_two_left 2 (j : ℝ)
  have h2 := pochhammer_add_one_right 4 ((j : ℝ) - 1) (by linarith)
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) + 2 = 4 by norm_num] at h1
  rw [show ((j : ℝ) - 1) + 1 = (j : ℝ) by ring,
    show (4 : ℝ) + ((j : ℝ) - 1) = (j : ℝ) + 3 by ring] at h2
  have hj3 : 6 * ((j : ℝ) + 3) ≠ 0 := by positivity
  rw [h1, h2]; field_simp; ring

private lemma example11_hqsum (j : ℕ) :
    q₁ (1 / 2) 0 (7 / 2) ((j : ℤ) - 1) + s₂ (1 / 2) 0 (7 / 2) ((j : ℤ) - 1) =
      (-(13120 * ((j : ℝ) + 2) ^ 6 - 2368 * ((j : ℝ) + 2) ^ 5 -
        2320 * ((j : ℝ) + 2) ^ 4 - 4320 * ((j : ℝ) + 2) ^ 3 -
        1620 * ((j : ℝ) + 2) ^ 2 + 972 * ((j : ℝ) + 2) + 729) / 64) /
        (16 * ((j : ℝ) + 2) ^ 4) := by
  have hj2 : ((j : ℝ) + 2) ^ 4 ≠ 0 := by positivity
  rw [q₁_def, s₂_def]; push_cast
  rw [show -2 * (1 / 2 : ℝ) + ((j : ℝ) - 1) + 7 / 2 + 2 = (j : ℝ) + 7 / 2 by ring,
    show 2 * (0 : ℝ) + 3 * ((j : ℝ) - 1) + 7 / 2 + 4 = 3 * (j : ℝ) + 9 / 2 by ring,
    show -(1 / 2 : ℝ) + 0 + 2 * ((j : ℝ) - 1) + 7 / 2 + 3 = 2 * ((j : ℝ) + 2) by ring,
    show (2 * ((j : ℝ) + 2)) ^ 4 = 16 * ((j : ℝ) + 2) ^ 4 by ring]
  field_simp; ring

private lemma example11_match_alg (q p4 j2 j3 h1 h3 poly P R0 Q1 Q2 : ℝ)
    (hj2 : j2 ≠ 0) (hj3 : j3 ≠ 0) (hh1 : h1 ≠ 0) (hh3 : h3 ≠ 0)
    (hp4 : p4 ≠ 0) (hR0 : R0 ≠ 0) (hQ1 : Q1 ≠ 0) (hQ2 : Q2 ≠ 0) :
    (-16807 / 196608 : ℝ) * (-4 * q) * (((-poly / 64) / (16 * j2 ^ 4)) / (-2 * j3)) *
        ((8 / 105 * P) ^ 5 * R0 ^ 4 /
          ((6 * j3)⁻¹ * Q2 * ((12 * j2)⁻¹ * h3 * h1 * p4 * R0 * Q1) ^ 4)) =
      (524288 / 9375 : ℝ) * (((1 / 1024 ^ 2 : ℝ) * (q / p4 ^ 4)) *
        (P ^ 5 / (Q1 ^ 4 * Q2)) * (poly / (h1 ^ 4 * h3 ^ 4))) := by
  field_simp; ring

/-- Example 11 (`main.tex:681-694`), derived from Theorem 2 at `(a, b, n) = (1 / 2, 0, 7 / 2)`
via `k = j + 2` and ratio `524288 / 9375`. -/
theorem example11 :
    -(64 : ℝ) / Real.pi ^ 2 =
      ∑' k : ℕ, (-1 / 1024 : ℝ) ^ k *
        hypergeomBracket [3 / 2, 3 / 2, 3 / 2, 3 / 2, 3 / 2] [1, 1, 1, 1, 2] (k : ℝ) *
        ((13120 * (k : ℝ) ^ 6 - 2368 * (k : ℝ) ^ 5 - 2320 * (k : ℝ) ^ 4 -
          4320 * (k : ℝ) ^ 3 - 1620 * (k : ℝ) ^ 2 + 972 * (k : ℝ) + 729) /
          ((2 * (k : ℝ) - 3) ^ 4 * (2 * (k : ℝ) - 1) ^ 4)) := by
  refine rapid_series_of_thm2 (a := 1 / 2) (b := 0) (n := 7 / 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 2 (524288 / 9375) _ (by norm_num) (fun j ↦ ?_) ?_
  · rw [thm2Term_nat_sub_one_comb (by norm_num)]
    have hs1 : s₁ (1 / 2) (7 / 2) = -16807 / 196608 := by rw [s₁_def]; norm_num
    have hq2 : q₂ (1 / 2) (7 / 2) ((j : ℤ) - 1) = -2 * ((j : ℝ) + 3) := by
      rw [q₂_def]; push_cast; ring
    have hden4 : (4 : ℝ)⁻¹ * pochhammer 4 (2 * (j : ℝ)) =
        (12 * ((j : ℝ) + 2))⁻¹ * (2 * ((j : ℝ) + 2) - 1) * (2 * ((j : ℝ) + 2) - 3) *
          (4 : ℝ) ^ j * pochhammer (1 / 2) (j : ℝ) * pochhammer 1 ((j : ℝ) + 2) := by
      have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
      have h4 := pochhammer_four_two_mul j
      rw [show 2 * (j : ℝ) + 3 = 2 * ((j : ℝ) + 2) - 1 by ring,
        show 2 * (j : ℝ) + 1 = 2 * ((j : ℝ) + 2) - 3 by ring] at h4
      calc (4 : ℝ)⁻¹ * pochhammer 4 (2 * (j : ℝ))
          = (4 * ((j : ℝ) + 2))⁻¹ * (((j : ℝ) + 2) * pochhammer 4 (2 * (j : ℝ))) := by
              field_simp
        _ = (12 * ((j : ℝ) + 2))⁻¹ * (2 * ((j : ℝ) + 2) - 1) * (2 * ((j : ℝ) + 2) - 3) *
              (4 : ℝ) ^ j * pochhammer (1 / 2) (j : ℝ) * pochhammer 1 ((j : ℝ) + 2) := by
              rw [h4]; field_simp; ring
    rw [hs1, hq2, example11_hqsum,
      show (7 / 2 : ℝ) - 2 * (1 / 2) + 2 = 9 / 2 by norm_num,
      show (7 / 2 : ℝ) - 2 * (1 / 2) + 3 / 2 = 4 by norm_num,
      show (7 / 2 : ℝ) - 1 / 2 + 1 = 4 by norm_num,
      show (j : ℝ) + 0 = (j : ℝ) by ring, show 2 * (j : ℝ) + 0 = 2 * (j : ℝ) by ring,
      pochhammer_three_halves_add_two_eq_nine_halves, pochhammer_four_sub_one_eq_two_add_two,
      hden4, hypergeomBracket_five_four_one]
    have hmain := example11_match_alg ((-1 / 4 : ℝ) ^ j) ((4 : ℝ) ^ j) ((j : ℝ) + 2)
      ((j : ℝ) + 3) (2 * ((j : ℝ) + 2) - 3) (2 * ((j : ℝ) + 2) - 1)
      (13120 * ((j : ℝ) + 2) ^ 6 - 2368 * ((j : ℝ) + 2) ^ 5 -
        2320 * ((j : ℝ) + 2) ^ 4 - 4320 * ((j : ℝ) + 2) ^ 3 -
        1620 * ((j : ℝ) + 2) ^ 2 + 972 * ((j : ℝ) + 2) + 729)
      (pochhammer (3 / 2) ((j : ℝ) + 2)) (pochhammer (1 / 2) (j : ℝ))
      (pochhammer 1 ((j : ℝ) + 2)) (pochhammer 2 ((j : ℝ) + 2))
      (by positivity) (by positivity)
      (by rw [show 2 * ((j : ℝ) + 2) - 3 = 2 * (j : ℝ) + 1 by ring]; positivity)
      (by rw [show 2 * ((j : ℝ) + 2) - 1 = 2 * (j : ℝ) + 3 by ring]; positivity)
      (by positivity) pne pne pne
    rw [neg_quarter_div_four_pow4 j,
      show (1 / 1024 ^ 2 : ℝ) * (-1 / 1024 : ℝ) ^ j = (-1 / 1024 : ℝ) ^ (j + 2) by
        rw [pow_add]; ring] at hmain
    simpa only [Nat.cast_add, Nat.cast_ofNat, mul_assoc] using hmain
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, hypergeomBracket_five_four_one,
      pochhammer_at_zero (a := 3 / 2), pochhammer_at_zero (a := 1), pochhammer_at_zero (a := 2),
      pochhammer_at_one (a := 3 / 2), pochhammer_at_one (a := 1), pochhammer_at_one (a := 2)]
    rw [f_half_zero_seven_halves]; norm_num; ring

/-! ### Apéry Zeta and `π²` Series (`ζ(3)` and `81 π² / 16`) -/

private lemma amdeberhan_hqsum (j : ℕ) :
    q₁ 1 0 2 ((j : ℤ) - 1) + s₂ 1 0 2 ((j : ℤ) - 1) =
      -(205 * (j : ℝ) ^ 2 + 250 * (j : ℝ) + 77) / 16 := by
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [q₁_def, s₂_def]; push_cast
  rw [show -2 * (1 : ℝ) + ((j : ℝ) - 1) + 2 + 2 = (j : ℝ) + 1 by ring,
    show 2 * (0 : ℝ) + 3 * ((j : ℝ) - 1) + 2 + 4 = 3 * ((j : ℝ) + 1) by ring,
    show -(1 : ℝ) + 0 + 2 * ((j : ℝ) - 1) + 2 + 3 = 2 * ((j : ℝ) + 1) by ring]
  field_simp; ring

private lemma amdeberhan_match_alg (q p4 jr poly P Q : ℝ)
    (hjr : 2 * jr + 1 ≠ 0) (hp4 : p4 ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (-1 / 64 : ℝ) * (-4 * q) * ((-poly / 16) / -(2 * jr + 1)) *
        (P ^ 5 * P ^ 4 / ((jr + 1 / 2)⁻¹ * Q * (2⁻¹ * p4 * P * Q) ^ 4)) =
      (1 / 32 : ℝ) * ((q / p4 ^ 4) * (P ^ 5 / Q ^ 5) * poly) := by
  field_simp; ring

/-- Apéry's constant `-1 / 1024` series due to Amdeberhan and Zeilberger
(`main.tex:696-703`), derived from Theorem 2 at `(a, b, n) = (1, 0, 2)` via `k = j` and
ratio `1 / 32`. -/
theorem amdeberhanZeilberger_zeta_three :
    64 * (riemannZeta 3).re =
      ∑' k : ℕ, (-1 / 1024 : ℝ) ^ k *
        hypergeomBracket [1, 1, 1, 1, 1] [3 / 2, 3 / 2, 3 / 2, 3 / 2, 3 / 2] (k : ℝ) *
        (205 * (k : ℝ) ^ 2 + 250 * (k : ℝ) + 77) := by
  refine rapid_series_of_thm2 (a := 1) (b := 0) (n := 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 0 (1 / 32) _ (by norm_num) (fun j ↦ ?_) ?_
  · rw [thm2Term_nat_sub_one_comb (by norm_num)]
    have hs1 : s₁ 1 2 = -1 / 64 := by rw [s₁_def]; norm_num
    have hq2 : q₂ 1 2 ((j : ℤ) - 1) = -(2 * (j : ℝ) + 1) := by
      rw [q₂_def]; push_cast; ring
    have hp32 : pochhammer (3 / 2) ((j : ℝ) - 1) =
        ((j : ℝ) + 1 / 2)⁻¹ * pochhammer (3 / 2) (j : ℝ) := by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have h := pochhammer_add_one_right (3 / 2) ((j : ℝ) - 1) (by linarith)
      rw [show ((j : ℝ) - 1) + 1 = (j : ℝ) by ring,
        show (3 / 2 : ℝ) + ((j : ℝ) - 1) = (j : ℝ) + 1 / 2 by ring] at h
      have hjh : (j : ℝ) + 1 / 2 ≠ 0 := by positivity
      rw [h]; field_simp
    rw [hs1, hq2, amdeberhan_hqsum,
      show (2 : ℝ) - 2 * 1 + 2 = 2 by norm_num,
      show (2 : ℝ) - 2 * 1 + 3 / 2 = 3 / 2 by norm_num,
      show (2 : ℝ) - 1 + 1 = 2 by norm_num,
      show (j : ℝ) + 0 = (j : ℝ) by ring, show 2 * (j : ℝ) + 0 = 2 * (j : ℝ) by ring,
      pochhammer_two_sub_one_eq_one, hp32, pochhammer_two_mul_nat (x := 2) (by norm_num) j,
      show (2 : ℝ) / 2 = 1 by norm_num, show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num,
      hypergeomBracket_five_five]
    have hmain := amdeberhan_match_alg ((-1 / 4 : ℝ) ^ j) ((4 : ℝ) ^ j) (j : ℝ)
      (205 * (j : ℝ) ^ 2 + 250 * (j : ℝ) + 77)
      (pochhammer 1 (j : ℝ)) (pochhammer (3 / 2) (j : ℝ))
      (by positivity) (by positivity) pne pne
    rw [neg_quarter_div_four_pow4 j] at hmain
    simpa only [add_zero, mul_assoc] using hmain
  · simp only [Finset.sum_range_zero, add_zero]
    rw [f_one_zero_two]; ring

private lemma chuZhang_hqsum (j : ℕ) :
    q₁ (1 / 2) 0 1 ((j : ℤ) - 1) + s₂ (1 / 2) 0 1 ((j : ℤ) - 1) =
      (-(2 * (j : ℝ) + 1) * (3280 * (j : ℝ) ^ 5 + 10888 * (j : ℝ) ^ 4 +
        14236 * (j : ℝ) ^ 3 + 9122 * (j : ℝ) ^ 2 + 2844 * (j : ℝ) + 341) / 32) /
        (16 * ((j : ℝ) + 3 / 4) ^ 4) := by
  have hj34 : ((j : ℝ) + 3 / 4) ^ 4 ≠ 0 := by positivity
  rw [q₁_def, s₂_def]; push_cast
  rw [show -2 * (1 / 2 : ℝ) + ((j : ℝ) - 1) + 1 + 2 = (j : ℝ) + 1 by ring,
    show 2 * (0 : ℝ) + 3 * ((j : ℝ) - 1) + 1 + 4 = 3 * (j : ℝ) + 2 by ring,
    show -(1 / 2 : ℝ) + 0 + 2 * ((j : ℝ) - 1) + 1 + 3 = 2 * ((j : ℝ) + 3 / 4) by ring, mul_pow]
  field_simp; ring

private lemma chuZhang_match_alg (q p4 jr j34 poly P Q A B : ℝ)
    (hjr : 2 * jr + 1 ≠ 0) (hj34 : j34 ≠ 0) (hp4 : p4 ≠ 0)
    (hP : P ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    (-4 / 81 : ℝ) * (-4 * q) * (((-(2 * jr + 1) * poly / 32) / (16 * j34 ^ 4)) /
        -(2 * jr + 1)) *
        (Q ^ 5 * P ^ 4 / ((2 * P) * (2⁻¹ * j34⁻¹ * p4 * A * B) ^ 4)) =
      (1 / 324 : ℝ) * ((q / p4 ^ 4) * ((P ^ 3 * Q ^ 5) / (A ^ 4 * B ^ 4)) * poly) := by
  simp only [mul_pow, inv_pow]
  field_simp; ring

/-- Chu and Zhang's Example 62 `-1 / 1024` series for `567 / 2 * ζ(3)` (`main.tex:703-705`),
derived from Theorem 2 at `(a, b, n) = (1 / 2, 0, 1)` via `k = j` and ratio `1 / 324`. -/
theorem chuZhang_ex62_zeta_three :
    567 / 2 * (riemannZeta 3).re =
      ∑' k : ℕ, (-1 / 1024 : ℝ) ^ k *
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1, 1, 1, 1, 1]
          [5 / 4, 5 / 4, 5 / 4, 5 / 4, 7 / 4, 7 / 4, 7 / 4, 7 / 4] (k : ℝ) *
        (3280 * (k : ℝ) ^ 5 + 10888 * (k : ℝ) ^ 4 + 14236 * (k : ℝ) ^ 3 +
          9122 * (k : ℝ) ^ 2 + 2844 * (k : ℝ) + 341) := by
  refine rapid_series_of_thm2 (a := 1 / 2) (b := 0) (n := 1) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 0 (1 / 324) _ (by norm_num) (fun j ↦ ?_) ?_
  · rw [thm2Term_nat_sub_one_comb (by norm_num)]
    have hs1 : s₁ (1 / 2) 1 = -4 / 81 := by rw [s₁_def]; norm_num
    have hq2 : q₂ (1 / 2) 1 ((j : ℤ) - 1) = -(2 * (j : ℝ) + 1) := by
      rw [q₂_def]; push_cast; ring
    have hp32 : pochhammer (3 / 2) ((j : ℝ) - 1) = 2 * pochhammer (1 / 2) (j : ℝ) := by
      conv_rhs => rw [show (j : ℝ) = ((j : ℝ) - 1) + 1 by ring]
      rw [pochhammer_add_one_left, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]; ring
    have hden32 : (3 / 2 : ℝ)⁻¹ * pochhammer (3 / 2) (2 * (j : ℝ)) =
        2⁻¹ * ((j : ℝ) + 3 / 4)⁻¹ * (4 : ℝ) ^ j * pochhammer (5 / 4) (j : ℝ) *
          pochhammer (7 / 4) (j : ℝ) := by
      have hj34 : (j : ℝ) + 3 / 4 ≠ 0 := by positivity
      rw [pochhammer_two_mul_nat (x := 3 / 2) (by norm_num) j,
        show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num,
        show ((3 / 2 : ℝ) + 1) / 2 = 5 / 4 by norm_num,
        show pochhammer (3 / 4) (j : ℝ) =
          ((j : ℝ) + 3 / 4)⁻¹ * (3 / 4 * pochhammer (7 / 4) (j : ℝ)) by
          rw [← pochhammer_three_fourths_shift (j : ℝ) (Nat.cast_nonneg j),
            ← mul_assoc, inv_mul_cancel₀ hj34, one_mul]]
      ring
    rw [hs1, hq2, chuZhang_hqsum,
      show (1 : ℝ) - 2 * (1 / 2) + 2 = 2 by norm_num,
      show (1 : ℝ) - 2 * (1 / 2) + 3 / 2 = 3 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 + 1 = 3 / 2 by norm_num,
      show (j : ℝ) + 0 = (j : ℝ) by ring, show 2 * (j : ℝ) + 0 = 2 * (j : ℝ) by ring,
      pochhammer_two_sub_one_eq_one, hp32, hden32, hypergeomBracket_three_five_four_four]
    have hmain := chuZhang_match_alg ((-1 / 4 : ℝ) ^ j) ((4 : ℝ) ^ j) (j : ℝ) ((j : ℝ) + 3 / 4)
      (3280 * (j : ℝ) ^ 5 + 10888 * (j : ℝ) ^ 4 + 14236 * (j : ℝ) ^ 3 +
        9122 * (j : ℝ) ^ 2 + 2844 * (j : ℝ) + 341)
      (pochhammer (1 / 2) (j : ℝ)) (pochhammer 1 (j : ℝ))
      (pochhammer (5 / 4) (j : ℝ)) (pochhammer (7 / 4) (j : ℝ))
      (by positivity) (by positivity) (by positivity) pne pne pne
    rw [neg_quarter_div_four_pow4 j] at hmain
    simpa only [add_zero, mul_assoc] using hmain
  · simp only [Finset.sum_range_zero, add_zero]
    rw [f_half_zero_one]; ring

private lemma pi81_hqsum (j : ℕ) :
    q₁ 1 1 (5 / 2) ((j : ℤ) - 1) + s₂ 1 1 (5 / 2) ((j : ℤ) - 1) =
      (-(1640 * ((j : ℝ) + 1) ^ 6 + 5936 * ((j : ℝ) + 1) ^ 5 + 8738 * ((j : ℝ) + 1) ^ 4 +
        6664 * ((j : ℝ) + 1) ^ 3 + 2762 * ((j : ℝ) + 1) ^ 2 + 587 * ((j : ℝ) + 1) + 50) / 8) /
        (16 * ((j : ℝ) + 7 / 4) ^ 4) := by
  have hj74 : ((j : ℝ) + 7 / 4) ^ 4 ≠ 0 := by positivity
  rw [q₁_def, s₂_def]; push_cast
  rw [show -2 * (1 : ℝ) + ((j : ℝ) - 1) + 5 / 2 + 2 = (j : ℝ) + 3 / 2 by ring,
    show 2 * (1 : ℝ) + 3 * ((j : ℝ) - 1) + 5 / 2 + 4 = 3 * (j : ℝ) + 11 / 2 by ring,
    show -(1 : ℝ) + 1 + 2 * ((j : ℝ) - 1) + 5 / 2 + 3 = 2 * ((j : ℝ) + 7 / 4) by ring, mul_pow]
  field_simp; ring

private lemma pi81_match_alg (q p4 j1 j74 poly P Q A B : ℝ)
    (hj1 : j1 ≠ 0) (hj74 : j74 ≠ 0) (hp4 : p4 ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    (-243 / 10000 : ℝ) * (16 * q) * (((-poly / 8) / (16 * j74 ^ 4)) / (-2 * j1)) *
        ((4 / 3 * P) ^ 5 * Q ^ 4 / (j1⁻¹ * Q * (5⁻¹ * j74⁻¹ * p4 * A * B) ^ 4)) =
      (-4 : ℝ) * ((q / p4 ^ 4) * ((P ^ 5 * Q ^ 3) / (A ^ 4 * B ^ 4)) * poly) := by
  simp only [mul_pow, inv_pow]
  field_simp; ring

/-- Rapid `-1 / 1024` series for `81 π² / 16` (`main.tex:706-717`), derived from Theorem 2
at `(a, b, n) = (1, 1, 5 / 2)` via `k = j + 1` and ratio `-4`. -/
theorem pi_sq_81_div_16_series :
    81 * Real.pi ^ 2 / 16 =
      ∑' k : ℕ, (-1 / 1024 : ℝ) ^ k *
        hypergeomBracket [1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 1, 1]
          [5 / 4, 5 / 4, 5 / 4, 5 / 4, 7 / 4, 7 / 4, 7 / 4, 7 / 4] (k : ℝ) *
        (1640 * (k : ℝ) ^ 6 + 5936 * (k : ℝ) ^ 5 + 8738 * (k : ℝ) ^ 4 +
          6664 * (k : ℝ) ^ 3 + 2762 * (k : ℝ) ^ 2 + 587 * (k : ℝ) + 50) := by
  refine rapid_series_of_thm2 (a := 1) (b := 1) (n := 5 / 2) (by norm_num)
    (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num)) (gamma_pos_ne (by norm_num))
    _ 1 (-4) _ (by norm_num) (fun j ↦ ?_) ?_
  · rw [thm2Term_nat_sub_one_comb (by norm_num)]
    have hs1 : s₁ 1 (5 / 2) = -243 / 10000 := by rw [s₁_def]; norm_num
    have hq2 : q₂ 1 (5 / 2) ((j : ℤ) - 1) = -2 * ((j : ℝ) + 1) := by
      rw [q₂_def]; push_cast; ring
    have hden52 : (5 / 2 : ℝ)⁻¹ * pochhammer (5 / 2) (2 * (j : ℝ) + 1) =
        5⁻¹ * ((j : ℝ) + 7 / 4)⁻¹ * (4 : ℝ) ^ (j + 1) *
          pochhammer (5 / 4) ((j : ℝ) + 1) * pochhammer (7 / 4) ((j : ℝ) + 1) := by
      have hj74 : (j : ℝ) + 7 / 4 ≠ 0 := by positivity
      have hl := pochhammer_add_one_left (3 / 2) (2 * (j : ℝ) + 1)
      have hd := pochhammer_two_mul_nat (x := 3 / 2) (by norm_num) (j + 1)
      rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hl
      rw [show 2 * ((j + 1 : ℕ) : ℝ) = (2 * (j : ℝ) + 1) + 1 by push_cast; ring,
        show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring,
        show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num,
        show ((3 / 2 : ℝ) + 1) / 2 = 5 / 4 by norm_num] at hd
      have h34 : pochhammer (3 / 4) ((j : ℝ) + 1) =
          ((j : ℝ) + 7 / 4)⁻¹ * (3 / 4 * pochhammer (7 / 4) ((j : ℝ) + 1)) := by
        have hs := pochhammer_three_fourths_shift ((j : ℝ) + 1) (by positivity)
        rw [show (j : ℝ) + 1 + 3 / 4 = (j : ℝ) + 7 / 4 by ring] at hs
        rw [← hs, ← mul_assoc, inv_mul_cancel₀ hj74, one_mul]
      calc (5 / 2 : ℝ)⁻¹ * pochhammer (5 / 2) (2 * (j : ℝ) + 1)
          = (5 / 2 : ℝ)⁻¹ * ((2 / 3 : ℝ) * pochhammer (3 / 2) ((2 * (j : ℝ) + 1) + 1)) := by
              rw [hl]; ring
        _ = (5 / 2 : ℝ)⁻¹ * ((2 / 3 : ℝ) * (4 ^ (j + 1) *
              (((j : ℝ) + 7 / 4)⁻¹ * (3 / 4 * pochhammer (7 / 4) ((j : ℝ) + 1))) *
              pochhammer (5 / 4) ((j : ℝ) + 1))) := by rw [hd, h34]
        _ = 5⁻¹ * ((j : ℝ) + 7 / 4)⁻¹ * (4 : ℝ) ^ (j + 1) *
              pochhammer (5 / 4) ((j : ℝ) + 1) * pochhammer (7 / 4) ((j : ℝ) + 1) := by ring
    rw [hs1, hq2, pi81_hqsum,
      show (5 / 2 : ℝ) - 2 * 1 + 2 = 5 / 2 by norm_num,
      show (5 / 2 : ℝ) - 2 * 1 + 3 / 2 = 2 by norm_num,
      show (5 / 2 : ℝ) - 1 + 1 = 5 / 2 by norm_num,
      show (-4 : ℝ) * (-1 / 4 : ℝ) ^ j = 16 * (-1 / 4 : ℝ) ^ (j + 1) by rw [pow_succ]; ring,
      show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      pochhammer_half_succ_eq_five_halves, pochhammer_two_sub_one_eq_one_succ,
      hden52, hypergeomBracket_five_three_four_four]
    have hmain := pi81_match_alg ((-1 / 4 : ℝ) ^ (j + 1)) ((4 : ℝ) ^ (j + 1))
      ((j : ℝ) + 1) ((j : ℝ) + 7 / 4)
      (1640 * ((j : ℝ) + 1) ^ 6 + 5936 * ((j : ℝ) + 1) ^ 5 + 8738 * ((j : ℝ) + 1) ^ 4 +
        6664 * ((j : ℝ) + 1) ^ 3 + 2762 * ((j : ℝ) + 1) ^ 2 + 587 * ((j : ℝ) + 1) + 50)
      (pochhammer (1 / 2) ((j : ℝ) + 1)) (pochhammer 1 ((j : ℝ) + 1))
      (pochhammer (5 / 4) ((j : ℝ) + 1)) (pochhammer (7 / 4) ((j : ℝ) + 1))
      (by positivity) (by positivity) (by positivity) pne pne
    rw [neg_quarter_div_four_pow4 (j + 1)] at hmain
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using hmain
  · simp only [Finset.sum_range_one, Nat.cast_zero, hypergeomBracket_five_three_four_four,
      pochhammer_at_zero (a := 1 / 2), pochhammer_at_zero (a := 1),
      pochhammer_at_zero (a := 5 / 4), pochhammer_at_zero (a := 7 / 4)]
    rw [f_one_one_five_halves]; ring

end Papers.arxiv_2502_15249
