module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Weyers, N. V. Vinodchandran, "Fast
   Rational Search via Stern-Brocot Tree", arXiv:2512.18036 (v1),
   https://arxiv.org/abs/2512.18036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2512_18036.Algorithm

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Alternating Paths and the $2.4189 \log_2 n$ Lower Bound

This module formalizes Section 3.3 of Connor Weyers and N. V. Vinodchandran, *Fast Rational Search
via Stern-Brocot Tree* (`arXiv:2512.18036v1`), establishing the two-step denominator recurrence,
the limiting odd/even denominator ratios $\phi_a$ and $\phi_b$ for alternating paths $(L^a R^b)^k$,
the exact second-order recurrence and Binet formula for the alternating path denominators, the
asymptotic `Filter.Tendsto` limits $d_{2k+1}/d_{2k} \to \phi_a$, $d_{2k+2}/d_{2k+1} \to \phi_b$,
and $\mathrm{pathQueryCost}((L^a R^b)^k)/\log_2 D_k \to \mathrm{altRate}(a, b)$, the numerical
lower bound $\frac{8}{\log_2(5 + 2\sqrt{6})} > 2.4189$ achieved at $(a, b) = (8, 1)$, the global
optimality of $(a, b) = (8, 1)$ over all positive integer pairs $(a, b) \in \mathbb{N}^2$ with
$a, b \ge 1$, and the asymptotic execution lower bound for `runRationalSearch` and
`runRationalSearchEarly`.

## Main declarations

- `Papers.arxiv_2512_18036.segDen_two_step_mul_nat`,
  `Papers.arxiv_2512_18036.segDen_two_step_real`,
  `Papers.arxiv_2512_18036.segDen_ratio_two_step_real`:
  two-step denominator identity $d_i = d_{i-1} + x_i (d_{i-1} - (d_{i-1} - d_{i-2}) / x_{i-1})$ and
  consecutive denominator ratio recurrence
  $d_i / d_{i-1} = 1 + x_i - x_i / x_{i-1} + (d_{i-2} / d_{i-1}) (x_i / x_{i-1})$.
- `Papers.arxiv_2512_18036.phiA`, `Papers.arxiv_2512_18036.phiB`,
  `Papers.arxiv_2512_18036.phiProd`, `Papers.arxiv_2512_18036.phiConj`,
  `Papers.arxiv_2512_18036.phiA_eq_system`, `Papers.arxiv_2512_18036.phiB_eq_system`,
  `Papers.arxiv_2512_18036.phiA_mul_phiB`, `Papers.arxiv_2512_18036.phiProd_sq`:
  closed-form limiting ratios $\phi_a, \phi_b$, proof that they solve the coupled limiting system,
  their product identity $\phi_a \phi_b = \frac{2 + ab + \sqrt{4ab + a^2 b^2}}{2}$, and the
  characteristic quadratic equation.
- `Papers.arxiv_2512_18036.altPath`, `Papers.arxiv_2512_18036.altPathQueryCost`,
  `Papers.arxiv_2512_18036.altDen`, `Papers.arxiv_2512_18036.altDenOdd`,
  `Papers.arxiv_2512_18036.altPrevDen`, `Papers.arxiv_2512_18036.altDen_rec`,
  `Papers.arxiv_2512_18036.altDen_eq_binet`, `Papers.arxiv_2512_18036.phiProd_pow_le_altDen`,
  `Papers.arxiv_2512_18036.altDen_le_one_add_div_mul_phiProd_pow`:
  alternating compressed paths $(L^a R^b)^k$, query count $k (G(a) + G(b))$, exact second-order
  denominator recurrence $D_{k+2} + D_k = (2 + ab) D_{k+1}$, exact Binet decomposition, and
  two-sided exponential bounds $(\phi_a \phi_b)^k \le D_k \le (1 + a/b)(\phi_a \phi_b)^k$.
- `Papers.arxiv_2512_18036.tendsto_altDen_succ_div_altDen`,
  `Papers.arxiv_2512_18036.tendsto_altDenOdd_div_altDen`,
  `Papers.arxiv_2512_18036.tendsto_altDen_succ_div_altDenOdd`,
  `Papers.arxiv_2512_18036.tendsto_altPathQueryCost_div_logb`:
  `Filter.Tendsto` convergence of odd/even consecutive denominator ratios to $\phi_a, \phi_b$ and
  of $\mathrm{pathQueryCost}((L^a R^b)^k) / \log_2 D_k$ to $\mathrm{altRate}(a, b)$.
- `Papers.arxiv_2512_18036.altRate`, `Papers.arxiv_2512_18036.lowerBoundConst`,
  `Papers.arxiv_2512_18036.lowerBoundApproxConst`,
  `Papers.arxiv_2512_18036.lowerBoundApproxConst_lt_lowerBoundConst`,
  `Papers.arxiv_2512_18036.altRate_le_lowerBoundConst`,
  `Papers.arxiv_2512_18036.altPath_eight_one_query_lower_bound`,
  `Papers.arxiv_2512_18036.runRationalSearch_altPath_eight_one`,
  `Papers.arxiv_2512_18036.runRationalSearchEarly_altPath_eight_one`,
  `Papers.arxiv_2512_18036.exists_altPath_eight_one_lower_bound_oracle`:
  asymptotic comparison rate $\frac{G(a) + G(b)}{\log_2(\phi_a \phi_b)}$, worst-case evaluation at
  $(a, b) = (8, 1)$ giving $\frac{8}{\log_2(5 + 2\sqrt{6})} > 2.4189$, global optimality over all
  $a, b \ge 1$ in $\mathbb{N}$, finite-$k$ query bounds, and actual oracle execution lower bounds
  for `runRationalSearch` and `runRationalSearchEarly` exceeding $2.4189 \log_2 n$.

## Source correspondence

- Section 3.3 (`algorithm.tex` lines 416–428): `segDen_two_step_mul_nat`, `segDen_two_step_real`,
  `segDen_ratio_two_step_real`.
- Section 3.3 (`algorithm.tex` lines 430–443): `phiA`, `phiB`, `phiProd`, `phiConj`,
  `phiA_eq_system`, `phiB_eq_system`, `phiA_mul_phiB`, `phiProd_sq`,
  `tendsto_altDen_succ_div_altDen`, `tendsto_altDenOdd_div_altDen`,
  `tendsto_altDen_succ_div_altDenOdd`.
- Section 3.3 (`algorithm.tex` lines 414–415, 444–448): `altPath`, `altPathQueryCost`,
  `altPathQueryCost_eq`, `pathQueryCost_altPath`, `altDen`, `altDenOdd`, `altPrevDen`,
  `altDen_succ`, `altPrevDen_succ`, `altDen_rec`, `binetCPlus`, `binetCMinus`, `altDen_eq_binet`,
  `phiProd_pow_le_altDen`, `altDen_le_one_add_div_mul_phiProd_pow`,
  `tendsto_altPathQueryCost_div_logb`.
- Section 3.3 (`algorithm.tex` lines 446–451): `altRate`, `lowerBoundConst`,
  `lowerBoundApproxConst`, `phiProd_eight_one`, `altRate_eight_one`,
  `lowerBoundApproxConst_lt_lowerBoundConst`, `altRate_le_lowerBoundConst`,
  `altPath_eight_one_query_lower_bound`, `runRationalSearch_altPath_eight_one`,
  `runRationalSearchEarly_altPath_eight_one`, `altPath_eight_one_eventually_gt_approx`,
  `exists_altPath_eight_one_lower_bound_oracle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_18036

/-! ### Section 3.3: Two-Step Denominator Identity and Ratio Recurrence -/

/-- Natural-number cleared-denominator form of the two-step compressed denominator relation
$x_1 (d_i - d_{i-1}) = x_2 (x_1 d_{i-1} - (d_{i-1} - d_{i-2}))$ for any prefix `xs` and segment
lengths $x_1 \ge 1$ and $x_2$. -/
theorem segDen_two_step_mul_nat {x₁ : ℕ} (xs : List ℕ) (hx₁ : 1 ≤ x₁) (x₂ : ℕ) :
    x₁ * (segDen (xs ++ [x₁, x₂]) - segDen (xs ++ [x₁])) =
      x₂ * (x₁ * segDen (xs ++ [x₁]) - (segDen (xs ++ [x₁]) - segDen xs)) := by
  have h_app : xs ++ [x₁, x₂] = xs ++ [x₁] ++ [x₂] := by simp
  have hle1 : segDen xs ≤ segDen (xs ++ [x₁]) := segDen_le_segDen_concat xs x₁
  have hle2 : segDen (xs ++ [x₁]) ≤ segDen (xs ++ [x₁] ++ [x₂]) :=
    segDen_le_segDen_concat (xs ++ [x₁]) x₂
  have hle3 : segDen (xs ++ [x₁]) - segDen xs ≤ x₁ * segDen (xs ++ [x₁]) := by
    have hm : prevSegDen xs ≤ segDen (xs ++ [x₁]) :=
      (prevSegDen_le_segDen xs).trans hle1
    calc
      segDen (xs ++ [x₁]) - segDen xs = x₁ * prevSegDen xs := by
        rw [segDen_concat, Nat.add_sub_cancel_left]
      _ ≤ x₁ * segDen (xs ++ [x₁]) := Nat.mul_le_mul_left x₁ hm
  rw [h_app]
  zify [hle1, hle2, hle3]
  rw [segDen_concat (xs ++ [x₁]) x₂, prevSegDen_concat xs x₁, segDen_concat xs x₁]
  zify [hx₁]
  ring

/-- Real two-step denominator identity
$d_i = d_{i-1} + x_2 \left(d_{i-1} - \frac{d_{i-1} - d_{i-2}}{x_1}\right)$ for any
compressed prefix `xs` and consecutive segments $x_1 \ge 1$ and $x_2$. -/
theorem segDen_two_step_real {x₁ : ℕ} (xs : List ℕ) (hx₁ : 1 ≤ x₁) (x₂ : ℕ) :
    (segDen (xs ++ [x₁, x₂]) : ℝ) =
      (segDen (xs ++ [x₁]) : ℝ) +
        (x₂ : ℝ) *
          ((segDen (xs ++ [x₁]) : ℝ) -
            ((segDen (xs ++ [x₁]) : ℝ) - (segDen xs : ℝ)) / (x₁ : ℝ)) := by
  have hx₁_ne : (x₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_app : xs ++ [x₁, x₂] = xs ++ [x₁] ++ [x₂] := by simp
  rw [h_app, segDen_concat (xs ++ [x₁]) x₂, prevSegDen_concat xs x₁, segDen_concat xs x₁]
  push_cast [Nat.cast_sub hx₁]
  field_simp [hx₁_ne]
  ring

/-- Real consecutive denominator ratio recurrence
$\frac{d_i}{d_{i-1}} = 1 + x_2 - \frac{x_2}{x_1} + \frac{d_{i-2}}{d_{i-1}} \cdot \frac{x_2}{x_1}$
for any compressed prefix `xs` and consecutive segments $x_1 \ge 1$ and $x_2$. -/
theorem segDen_ratio_two_step_real {x₁ : ℕ} (xs : List ℕ) (hx₁ : 1 ≤ x₁) (x₂ : ℕ) :
    (segDen (xs ++ [x₁, x₂]) : ℝ) / (segDen (xs ++ [x₁]) : ℝ) =
      1 + (x₂ : ℝ) - (x₂ : ℝ) / (x₁ : ℝ) +
        ((segDen xs : ℝ) / (segDen (xs ++ [x₁]) : ℝ)) * ((x₂ : ℝ) / (x₁ : ℝ)) := by
  have hx₁_ne : (x₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (segDen (xs ++ [x₁]) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (segDen_pos (xs ++ [x₁])))
  rw [segDen_two_step_real xs hx₁ x₂]
  field_simp [hx₁_ne, hd_ne]
  ring

/-! ### Section 3.3: Limiting Ratios $\phi_a, \phi_b$, System Solution, and Eigenvalue Product -/

/-- Limiting odd-step denominator ratio
$\phi_a = \frac{2 - 2(b/a) + ab + \sqrt{4ab + a^2 b^2}}{2(1 + b - b/a)}$ for alternating compressed
paths $(L^a R^b)^k$. -/
noncomputable def phiA (a b : ℕ) : ℝ :=
  (2 - 2 * ((b : ℝ) / (a : ℝ)) + (a : ℝ) * (b : ℝ) +
    Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) /
  (2 * (1 + (b : ℝ) - (b : ℝ) / (a : ℝ)))

/-- Definitional formula for `phiA`. -/
theorem phiA_def (a b : ℕ) :
    phiA a b =
      (2 - 2 * ((b : ℝ) / (a : ℝ)) + (a : ℝ) * (b : ℝ) +
        Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) /
      (2 * (1 + (b : ℝ) - (b : ℝ) / (a : ℝ))) := by
  rfl

/-- Limiting even-step denominator ratio
$\phi_b = \frac{2 - 2(a/b) + ab + \sqrt{4ab + a^2 b^2}}{2(1 + a - a/b)}$ for alternating compressed
paths $(L^a R^b)^k$. -/
noncomputable def phiB (a b : ℕ) : ℝ :=
  (2 - 2 * ((a : ℝ) / (b : ℝ)) + (a : ℝ) * (b : ℝ) +
    Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) /
  (2 * (1 + (a : ℝ) - (a : ℝ) / (b : ℝ)))

/-- Definitional formula for `phiB`. -/
theorem phiB_def (a b : ℕ) :
    phiB a b =
      (2 - 2 * ((a : ℝ) / (b : ℝ)) + (a : ℝ) * (b : ℝ) +
        Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) /
      (2 * (1 + (a : ℝ) - (a : ℝ) / (b : ℝ))) := by
  rfl

/-- Two-step limiting denominator growth factor
$\phi_a \phi_b = \frac{2 + ab + \sqrt{4ab + a^2 b^2}}{2}$ per $(L^a R^b)$ block. -/
noncomputable def phiProd (a b : ℕ) : ℝ :=
  (2 + (a : ℝ) * (b : ℝ) +
    Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) / 2

/-- Definitional formula for `phiProd`. -/
theorem phiProd_def (a b : ℕ) :
    phiProd a b =
      (2 + (a : ℝ) * (b : ℝ) +
        Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) / 2 := by
  rfl

/-- Conjugate characteristic root
$\frac{2 + ab - \sqrt{4ab + a^2 b^2}}{2} = (\phi_a \phi_b)^{-1}$ of the two-step recurrence. -/
noncomputable def phiConj (a b : ℕ) : ℝ :=
  (2 + (a : ℝ) * (b : ℝ) -
    Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) / 2

/-- Definitional formula for `phiConj`. -/
theorem phiConj_def (a b : ℕ) :
    phiConj a b =
      (2 + (a : ℝ) * (b : ℝ) -
        Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) / 2 := by
  rfl

/-- Symmetry $\phi_b(a, b) = \phi_a(b, a)$ under swapping $a$ and $b$. -/
theorem phiB_eq_phiA_swap (a b : ℕ) : phiB a b = phiA b a := by
  rw [phiB_def, phiA_def]
  congr 1
  · congr 1
    · ring
    · congr 1
      ring

/-- Symmetry of `phiProd` under swapping $a$ and $b$. -/
theorem phiProd_comm (a b : ℕ) : phiProd a b = phiProd b a := by
  rw [phiProd_def, phiProd_def]
  congr 1
  congr 1
  · ring
  · congr 1
    ring

/-- Symmetry of `phiConj` under swapping $a$ and $b$. -/
theorem phiConj_comm (a b : ℕ) : phiConj a b = phiConj b a := by
  rw [phiConj_def, phiConj_def]
  congr 1
  congr 1
  · ring
  · congr 1
    ring

private theorem sq_sqrt_disc (a b : ℕ) :
    (Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) ^ 2 =
      4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2 := by
  apply Real.sq_sqrt
  positivity

private theorem mul_lt_sqrt_disc {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a : ℝ) * (b : ℝ) < Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (a : ℝ) * (b : ℝ))]
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith

/-- Characteristic quadratic identity $\lambda_+^2 = (2 + ab)\lambda_+ - 1$ for
$\lambda_+ = \mathrm{phiProd}\, a\, b$. -/
theorem phiProd_sq (a b : ℕ) :
    (phiProd a b) ^ 2 = (2 + (a : ℝ) * (b : ℝ)) * phiProd a b - 1 := by
  rw [phiProd_def]
  have hsq := sq_sqrt_disc a b
  linear_combination (1 / 4 : ℝ) * hsq

/-- Characteristic quadratic identity $\lambda_-^2 = (2 + ab)\lambda_- - 1$ for
$\lambda_- = \mathrm{phiConj}\, a\, b$. -/
theorem phiConj_sq (a b : ℕ) :
    (phiConj a b) ^ 2 = (2 + (a : ℝ) * (b : ℝ)) * phiConj a b - 1 := by
  rw [phiConj_def]
  have hsq := sq_sqrt_disc a b
  linear_combination (1 / 4 : ℝ) * hsq

/-- Trace identity $\mathrm{phiProd}\, a\, b + \mathrm{phiConj}\, a\, b = 2 + ab$. -/
@[simp, grind =]
theorem phiProd_add_phiConj (a b : ℕ) :
    phiProd a b + phiConj a b = 2 + (a : ℝ) * (b : ℝ) := by
  rw [phiProd_def, phiConj_def]
  ring

/-- Determinant identity $\mathrm{phiProd}\, a\, b \cdot \mathrm{phiConj}\, a\, b = 1$. -/
@[simp, grind =]
theorem phiProd_mul_phiConj (a b : ℕ) :
    phiProd a b * phiConj a b = 1 := by
  rw [phiProd_def, phiConj_def]
  have hsq := sq_sqrt_disc a b
  linear_combination -(1 / 4 : ℝ) * hsq

/-- For $a, b \ge 1$, `phiProd a b` is strictly greater than $1 + ab$. -/
theorem one_add_mul_lt_phiProd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 + (a : ℝ) * (b : ℝ) < phiProd a b := by
  rw [phiProd_def]
  have h := mul_lt_sqrt_disc ha hb
  linarith

/-- For $a, b \ge 1$, `1 < phiProd a b`. -/
theorem one_lt_phiProd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 < phiProd a b := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := one_add_mul_lt_phiProd ha hb
  nlinarith

/-- Positivity `0 < phiProd a b` for $a, b \ge 1$. -/
theorem phiProd_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < phiProd a b :=
  lt_trans zero_lt_one (one_lt_phiProd ha hb)

/-- For $a, b \ge 1$, the conjugate root `phiConj a b` lies strictly in $(0, 1)$. -/
theorem phiConj_mem_Ioo {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < phiConj a b ∧ phiConj a b < 1 := by
  have hprod : phiProd a b * phiConj a b = 1 := phiProd_mul_phiConj a b
  have hgt : 1 < phiProd a b := one_lt_phiProd ha hb
  have hpos : 0 < phiProd a b := lt_trans zero_lt_one hgt
  have hconj_eq : phiConj a b = (phiProd a b)⁻¹ := by
    apply mul_left_cancel₀ (ne_of_gt hpos)
    rw [hprod, mul_inv_cancel₀ (ne_of_gt hpos)]
  rw [hconj_eq]
  exact ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ hgt⟩

/-- Expressing `phiA a b` in terms of `phiProd a b`:
$\phi_a = \frac{\mathrm{phiProd}(a, b) - b / a}{1 + b - b / a}$. -/
theorem phiA_eq_of_phiProd (a b : ℕ) :
    phiA a b = (phiProd a b - (b : ℝ) / (a : ℝ)) / (1 + (b : ℝ) - (b : ℝ) / (a : ℝ)) := by
  rw [phiA_def, phiProd_def]
  have hnum :
      2 - 2 * ((b : ℝ) / (a : ℝ)) + (a : ℝ) * (b : ℝ) +
          Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2) =
        2 * ((2 + (a : ℝ) * (b : ℝ) +
          Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) / 2 -
          (b : ℝ) / (a : ℝ)) := by
    ring
  rw [hnum, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Expressing `phiB a b` in terms of `phiProd a b`:
$\phi_b = \frac{\mathrm{phiProd}(a, b) - a / b}{1 + a - a / b}$. -/
theorem phiB_eq_of_phiProd (a b : ℕ) :
    phiB a b = (phiProd a b - (a : ℝ) / (b : ℝ)) / (1 + (a : ℝ) - (a : ℝ) / (b : ℝ)) := by
  rw [phiB_eq_phiA_swap, phiA_eq_of_phiProd, phiProd_comm]

private theorem one_le_denom_phiA {a b : ℕ} (ha : 1 ≤ a) :
    1 ≤ 1 + (b : ℝ) - (b : ℝ) / (a : ℝ) := by
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hdiv : (b : ℝ) / (a : ℝ) ≤ (b : ℝ) := div_le_self hb0 ha1
  linarith

/-- Strict inequality `1 < phiA a b` for all $a, b \ge 1$. -/
theorem one_lt_phiA {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 < phiA a b := by
  have hden : 0 < 1 + (b : ℝ) - (b : ℝ) / (a : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_denom_phiA ha)
  rw [phiA_eq_of_phiProd, one_lt_div hden]
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hprod := one_add_mul_lt_phiProd ha hb
  nlinarith

/-- Strict inequality `1 < phiB a b` for all $a, b \ge 1$. -/
theorem one_lt_phiB {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 < phiB a b := by
  rw [phiB_eq_phiA_swap]
  exact one_lt_phiA hb ha

/-- Positivity `0 < phiA a b` for all $a, b \ge 1$. -/
theorem phiA_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < phiA a b :=
  lt_trans zero_lt_one (one_lt_phiA ha hb)

/-- Positivity `0 < phiB a b` for all $a, b \ge 1$. -/
theorem phiB_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < phiB a b :=
  lt_trans zero_lt_one (one_lt_phiB ha hb)

/-- Product identity $\phi_a \phi_b = \mathrm{phiProd}(a, b)$ for all $a, b \ge 1$. -/
theorem phiA_mul_phiB {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    phiA a b * phiB a b = phiProd a b := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdenA : 1 + (b : ℝ) - (b : ℝ) / (a : ℝ) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_denom_phiA ha))
  have hdenB : 1 + (a : ℝ) - (a : ℝ) / (b : ℝ) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_denom_phiA hb))
  have hA :
      phiA a b * (1 + (b : ℝ) - (b : ℝ) / (a : ℝ)) = phiProd a b - (b : ℝ) / (a : ℝ) := by
    rw [phiA_eq_of_phiProd, div_mul_cancel₀ _ hdenA]
  have hB :
      phiB a b * (1 + (a : ℝ) - (a : ℝ) / (b : ℝ)) = phiProd a b - (a : ℝ) / (b : ℝ) := by
    rw [phiB_eq_of_phiProd, div_mul_cancel₀ _ hdenB]
  apply mul_right_cancel₀ (mul_ne_zero hdenA hdenB)
  calc
    phiA a b * phiB a b *
        ((1 + (b : ℝ) - (b : ℝ) / (a : ℝ)) * (1 + (a : ℝ) - (a : ℝ) / (b : ℝ))) =
      (phiA a b * (1 + (b : ℝ) - (b : ℝ) / (a : ℝ))) *
        (phiB a b * (1 + (a : ℝ) - (a : ℝ) / (b : ℝ))) := by
      ring
    _ = (phiProd a b - (b : ℝ) / (a : ℝ)) * (phiProd a b - (a : ℝ) / (b : ℝ)) := by
      rw [hA, hB]
    _ = phiProd a b *
        ((1 + (b : ℝ) - (b : ℝ) / (a : ℝ)) * (1 + (a : ℝ) - (a : ℝ) / (b : ℝ))) := by
      have hsq := phiProd_sq a b
      field_simp [ha_ne, hb_ne]
      linear_combination (a : ℝ) * (b : ℝ) * hsq

/-- The closed-form ratios $(\phi_a, \phi_b)$ satisfy the first limiting ratio equation
$\phi_a = 1 + a - \frac{a}{b} + \phi_b^{-1} \cdot \frac{a}{b}$ for all $a, b \ge 1$. -/
theorem phiA_eq_system {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    phiA a b = 1 + (a : ℝ) - (a : ℝ) / (b : ℝ) + (phiB a b)⁻¹ * ((a : ℝ) / (b : ℝ)) := by
  have hB_ne : phiB a b ≠ 0 := ne_of_gt (phiB_pos ha hb)
  have hdenB : 1 + (a : ℝ) - (a : ℝ) / (b : ℝ) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_denom_phiA hb))
  apply mul_right_cancel₀ hB_ne
  rw [phiA_mul_phiB ha hb]
  have hB :
      (1 + (a : ℝ) - (a : ℝ) / (b : ℝ)) * phiB a b = phiProd a b - (a : ℝ) / (b : ℝ) := by
    rw [phiB_eq_of_phiProd, mul_div_cancel₀ _ hdenB]
  calc
    phiProd a b = (phiProd a b - (a : ℝ) / (b : ℝ)) + (a : ℝ) / (b : ℝ) := by ring
    _ = (1 + (a : ℝ) - (a : ℝ) / (b : ℝ)) * phiB a b + (a : ℝ) / (b : ℝ) := by rw [hB]
    _ = (1 + (a : ℝ) - (a : ℝ) / (b : ℝ) + (phiB a b)⁻¹ * ((a : ℝ) / (b : ℝ))) *
          phiB a b := by
      rw [add_mul, mul_right_comm (phiB a b)⁻¹, inv_mul_cancel₀ hB_ne, one_mul]

/-- The closed-form ratios $(\phi_a, \phi_b)$ satisfy the second limiting ratio equation
$\phi_b = 1 + b - \frac{b}{a} + \phi_a^{-1} \cdot \frac{b}{a}$ for all $a, b \ge 1$. -/
theorem phiB_eq_system {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    phiB a b = 1 + (b : ℝ) - (b : ℝ) / (a : ℝ) + (phiA a b)⁻¹ * ((b : ℝ) / (a : ℝ)) := by
  rw [phiB_eq_phiA_swap, ← phiB_eq_phiA_swap b a]
  exact phiA_eq_system hb ha

/-! ### Section 3.3: Alternating Paths $(L^a R^b)^k$, 2-Step Recurrence, and Binet Formula -/

/-- Compressed segment list `[a, b, a, b, …, a, b]` of $k$ alternating blocks $(L^a R^b)^k$. -/
def altPath (a b : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => altPath a b k ++ [a, b]

/-- Definitional formula for `altPath`. -/
theorem altPath_def (a b k : ℕ) :
    altPath a b k = match k with | 0 => [] | k + 1 => altPath a b k ++ [a, b] := by
  cases k <;> rfl

@[simp, grind =]
theorem altPath_zero (a b : ℕ) : altPath a b 0 = [] := by
  rfl

@[simp, grind =]
theorem altPath_succ (a b k : ℕ) : altPath a b (k + 1) = altPath a b k ++ [a, b] := by
  rfl

/-- `altPath a b k` has length $2k$. -/
@[simp, grind =]
theorem altPath_length (a b k : ℕ) : (altPath a b k).length = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [ih]
    omega

/-- For $a, b \ge 1$, every alternating path `altPath a b k` is a valid compressed path. -/
theorem validCompressedPath_altPath {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    ValidCompressedPath (altPath a b k) := by
  rw [validCompressedPath_iff]
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    simp only [altPath_succ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact ih x hx
    · exact ha
    · exact hb

/-- Total comparison cost $\sum_{i=1}^{2k} G(x_i)$ of the alternating path $(L^a R^b)^k$. -/
def altPathQueryCost (a b k : ℕ) : ℕ :=
  pathQueryCost (altPath a b k)

/-- Definitional formula for `altPathQueryCost`. -/
theorem altPathQueryCost_def (a b k : ℕ) :
    altPathQueryCost a b k = pathQueryCost (altPath a b k) := by
  rfl

/-- The total comparison cost of $(L^a R^b)^k$ is $k (G(a) + G(b))$. -/
@[simp, grind =]
theorem altPathQueryCost_eq (a b k : ℕ) :
    altPathQueryCost a b k = k * (queryCost a + queryCost b) := by
  rw [altPathQueryCost_def]
  induction k with
  | zero => simp [pathQueryCost_nil]
  | succ k ih =>
    rw [altPath_succ, pathQueryCost_append, pathQueryCost_pair, ih]
    ring

/-- The total comparison cost `pathQueryCost (altPath a b k)` is $k (G(a) + G(b))$. -/
@[simp, grind =]
theorem pathQueryCost_altPath (a b k : ℕ) :
    pathQueryCost (altPath a b k) = k * (queryCost a + queryCost b) :=
  altPathQueryCost_eq a b k

/-- Active denominator $D_k = d_{2k}$ after $k$ alternating blocks $(L^a R^b)^k$. -/
def altDen (a b k : ℕ) : ℕ :=
  segDen (altPath a b k)

/-- Definitional formula for `altDen`. -/
theorem altDen_def (a b k : ℕ) : altDen a b k = segDen (altPath a b k) := by
  rfl

/-- Odd-step active denominator $d_{2k+1}$ after $k$ blocks $(L^a R^b)^k$ followed by $L^a$. -/
def altDenOdd (a b k : ℕ) : ℕ :=
  segDen (altPath a b k ++ [a])

/-- Definitional formula for `altDenOdd`. -/
theorem altDenOdd_def (a b k : ℕ) : altDenOdd a b k = segDen (altPath a b k ++ [a]) := by
  rfl

/-- One-step-back denominator $M_k = m_{2k}$ after $k$ alternating blocks $(L^a R^b)^k$. -/
def altPrevDen (a b k : ℕ) : ℕ :=
  prevSegDen (altPath a b k)

/-- Definitional formula for `altPrevDen`. -/
theorem altPrevDen_def (a b k : ℕ) : altPrevDen a b k = prevSegDen (altPath a b k) := by
  rfl

/-- Closed form $d_{2k+1} = D_k + a M_k$ for the odd-step alternating denominator. -/
theorem altDenOdd_eq_add (a b k : ℕ) :
    altDenOdd a b k = altDen a b k + a * altPrevDen a b k := by
  rw [altDenOdd_def, segDen_concat, ← altDen_def, ← altPrevDen_def]

@[simp, grind =]
theorem altDen_zero (a b : ℕ) : altDen a b 0 = 1 := by
  rw [altDen_def, altPath_zero, segDen_nil]

@[simp, grind =]
theorem altPrevDen_zero (a b : ℕ) : altPrevDen a b 0 = 1 := by
  rw [altPrevDen_def, altPath_zero, prevSegDen_nil]

/-- Closed form $D_1 = ab + a + 1$ after one alternating block $(L^a R^b)^1$ with $a \ge 1$. -/
theorem altDen_one {a b : ℕ} (ha : 1 ≤ a) :
    altDen a b 1 = a * b + a + 1 := by
  change segDen [a, b] = a * b + a + 1
  exact segDen_pair ha

/-- Closed form $M_1 = ab + 1$ after one alternating block $(L^a R^b)^1$ with $a, b \ge 1$. -/
theorem altPrevDen_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    altPrevDen a b 1 = a * b + 1 := by
  change prevSegDen [a, b] = a * b + 1
  exact prevSegDen_pair ha hb

/-- Linear transition for `altDen`:
$D_{k+1} = (1 + b) D_k + (a + ab - b) M_k$ for all $a \ge 1$ and $b, k \in \mathbb{N}$. -/
theorem altDen_succ {a b : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    altDen a b (k + 1) = (1 + b) * altDen a b k + (a + a * b - b) * altPrevDen a b k := by
  have hab : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  have hab' : b ≤ a + a * b := hab.trans (Nat.le_add_left _ _)
  rw [altDen_def, altPath_succ, show altPath a b k ++ [a, b] = altPath a b k ++ [a] ++ [b] by simp,
    segDen_concat, prevSegDen_concat, segDen_concat, ← altDen_def, ← altPrevDen_def]
  zify [ha, hab']
  ring

/-- Linear transition for `altPrevDen`:
$M_{k+1} = b D_k + (ab + 1 - b) M_k$ for all $a, b \ge 1$ and $k \in \mathbb{N}$. -/
theorem altPrevDen_succ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    altPrevDen a b (k + 1) = b * altDen a b k + (a * b + 1 - b) * altPrevDen a b k := by
  have hab : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  have hab' : b ≤ a * b + 1 := hab.trans (Nat.le_add_right _ _)
  rw [altPrevDen_def, altPath_succ,
    show altPath a b k ++ [a, b] = altPath a b k ++ [a] ++ [b] by simp,
    prevSegDen_concat, prevSegDen_concat, segDen_concat, ← altDen_def, ← altPrevDen_def]
  zify [ha, hb, hab']
  ring

/-- Second-order linear recurrence $D_{k+2} + D_k = (2 + ab) D_{k+1}$ for the alternating path
denominators `altDen a b k` when $a, b \ge 1$. -/
theorem altDen_rec {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    altDen a b (k + 2) + altDen a b k = (2 + a * b) * altDen a b (k + 1) := by
  have hab : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  have hab1 : b ≤ a + a * b := hab.trans (Nat.le_add_left _ _)
  have hab2 : b ≤ a * b + 1 := hab.trans (Nat.le_add_right _ _)
  rw [show k + 2 = (k + 1) + 1 by rfl, altDen_succ ha (k + 1), altDen_succ ha k,
    altPrevDen_succ ha hb k]
  zify [hab1, hab2]
  ring

/-- Second-order linear recurrence $M_{k+2} + M_k = (2 + ab) M_{k+1}$ for the one-step-back
alternating path denominators `altPrevDen a b k` when $a, b \ge 1$. -/
theorem altPrevDen_rec {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    altPrevDen a b (k + 2) + altPrevDen a b k = (2 + a * b) * altPrevDen a b (k + 1) := by
  have hab : b ≤ a * b := Nat.le_mul_of_pos_left b ha
  have hab1 : b ≤ a + a * b := hab.trans (Nat.le_add_left _ _)
  have hab2 : b ≤ a * b + 1 := hab.trans (Nat.le_add_right _ _)
  rw [show k + 2 = (k + 1) + 1 by rfl, altPrevDen_succ ha hb (k + 1), altDen_succ ha k,
    altPrevDen_succ ha hb k]
  zify [hab1, hab2]
  ring

/-- Leading Binet coefficient
$c_+(a, b) = \frac{1}{2} + \frac{ab + 2a}{2 \sqrt{4ab + a^2 b^2}}$ for `altDen a b k`. -/
noncomputable def binetCPlus (a b : ℕ) : ℝ :=
  1 / 2 + ((a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) /
    (2 * Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2))

/-- Definitional formula for `binetCPlus`. -/
theorem binetCPlus_def (a b : ℕ) :
    binetCPlus a b =
      1 / 2 + ((a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) /
        (2 * Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
  rfl

/-- Conjugate Binet coefficient
$c_-(a, b) = \frac{1}{2} - \frac{ab + 2a}{2 \sqrt{4ab + a^2 b^2}}$ for `altDen a b k`. -/
noncomputable def binetCMinus (a b : ℕ) : ℝ :=
  1 / 2 - ((a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) /
    (2 * Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2))

/-- Definitional formula for `binetCMinus`. -/
theorem binetCMinus_def (a b : ℕ) :
    binetCMinus a b =
      1 / 2 - ((a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) /
        (2 * Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
  rfl

/-- The Binet coefficients sum to $1$: $c_+(a, b) + c_-(a, b) = 1$. -/
@[simp, grind =]
theorem binetCPlus_add_binetCMinus (a b : ℕ) :
    binetCPlus a b + binetCMinus a b = 1 := by
  rw [binetCPlus_def, binetCMinus_def]
  ring

/-- For $a, b \ge 1$, the conjugate Binet coefficient `binetCMinus a b` is strictly negative. -/
theorem binetCMinus_neg {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    binetCMinus a b < 0 := by
  rw [binetCMinus_def]
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have hS_lt :
      Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2) <
        (a : ℝ) * (b : ℝ) + 2 * (a : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) + 2 * (a : ℝ))]
    apply Real.sqrt_lt_sqrt (by positivity)
    have hdiff :
        ((a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) ^ 2 -
          (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2) =
        4 * (a : ℝ) * ((a : ℝ) - 1) * (b : ℝ) + 4 * (a : ℝ) ^ 2 := by
      ring
    have hsub_nonneg : 0 ≤ (a : ℝ) - 1 := sub_nonneg.mpr ha1
    have hterm1 : 0 ≤ 4 * (a : ℝ) * ((a : ℝ) - 1) * (b : ℝ) := by positivity
    have hterm2 : 0 < 4 * (a : ℝ) ^ 2 := by positivity
    linarith
  have hS_pos : 0 < Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2) :=
    lt_of_le_of_lt (by positivity) (mul_lt_sqrt_disc ha hb)
  have hdiv :
      1 / 2 <
        ((a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) /
          (2 * Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

/-- For $a, b \ge 1$, the leading Binet coefficient `binetCPlus a b` satisfies
$1 < c_+(a, b) < 1 + a / b$. -/
theorem binetCPlus_bounds {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 < binetCPlus a b ∧ binetCPlus a b < 1 + (a : ℝ) / (b : ℝ) := by
  have hsum := binetCPlus_add_binetCMinus a b
  have hneg := binetCMinus_neg ha hb
  refine ⟨by linarith, ?_⟩
  rw [binetCPlus_def]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS :
      (a : ℝ) * (b : ℝ) < Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2) :=
    mul_lt_sqrt_disc ha hb
  have hdiv :
      ((a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) /
          (2 * Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2)) <
        ((a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) / (2 * ((a : ℝ) * (b : ℝ))) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have hsimp :
      ((a : ℝ) * (b : ℝ) + 2 * (a : ℝ)) / (2 * ((a : ℝ) * (b : ℝ))) =
        1 / 2 + 1 / (b : ℝ) := by
    have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_pos
    have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
    field_simp [ha_ne, hb_ne]
  have h1_le_a : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
  have h_one_div_le : 1 / (b : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
    div_le_div_of_nonneg_right h1_le_a (le_of_lt hb_pos)
  linarith

private theorem altDen_eq_binet_pair {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    (altDen a b k : ℝ) =
        binetCPlus a b * (phiProd a b) ^ k + binetCMinus a b * (phiConj a b) ^ k ∧
      (altDen a b (k + 1) : ℝ) =
        binetCPlus a b * (phiProd a b) ^ (k + 1) + binetCMinus a b * (phiConj a b) ^ (k + 1) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [binetCPlus_add_binetCMinus]
    · rw [altDen_one ha]
      have hS_pos : 0 < Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2) :=
        lt_of_le_of_lt (by positivity) (mul_lt_sqrt_disc ha hb)
      have hS_ne : Real.sqrt (4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2) ≠ 0 :=
        ne_of_gt hS_pos
      rw [pow_one, pow_one, binetCPlus_def, binetCMinus_def, phiProd_def, phiConj_def]
      push_cast
      field_simp [hS_ne]
      ring
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, ?_⟩
    have hrec :
        (altDen a b (k + 2) : ℝ) =
          (2 + (a : ℝ) * (b : ℝ)) * (altDen a b (k + 1) : ℝ) - (altDen a b k : ℝ) := by
      have hnat := altDen_rec ha hb k
      have hcast :
          (altDen a b (k + 2) : ℝ) + (altDen a b k : ℝ) =
            (2 + (a : ℝ) * (b : ℝ)) * (altDen a b (k + 1) : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hrec, ih1, ih0]
    have hP := phiProd_sq a b
    have hC := phiConj_sq a b
    calc
      (2 + (a : ℝ) * (b : ℝ)) *
            (binetCPlus a b * (phiProd a b) ^ (k + 1) +
              binetCMinus a b * (phiConj a b) ^ (k + 1)) -
          (binetCPlus a b * (phiProd a b) ^ k + binetCMinus a b * (phiConj a b) ^ k) =
        binetCPlus a b * (phiProd a b) ^ k * ((2 + (a : ℝ) * (b : ℝ)) * phiProd a b - 1) +
          binetCMinus a b * (phiConj a b) ^ k *
            ((2 + (a : ℝ) * (b : ℝ)) * phiConj a b - 1) := by
        ring
      _ = binetCPlus a b * (phiProd a b) ^ k * (phiProd a b) ^ 2 +
            binetCMinus a b * (phiConj a b) ^ k * (phiConj a b) ^ 2 := by
        rw [← hP, ← hC]
      _ = binetCPlus a b * (phiProd a b) ^ (k + 2) +
            binetCMinus a b * (phiConj a b) ^ (k + 2) := by
        ring

/-- **Exact Binet formula** for the alternating path denominators `altDen a b k` when $a, b \ge 1$:
$D_k = c_+(a, b) (\phi_a \phi_b)^k + c_-(a, b) (\phi_a \phi_b)^{-k}$. -/
theorem altDen_eq_binet {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    (altDen a b k : ℝ) =
      binetCPlus a b * (phiProd a b) ^ k + binetCMinus a b * (phiConj a b) ^ k :=
  (altDen_eq_binet_pair ha hb k).1

/-- Exponential lower bound $(\phi_a \phi_b)^k \le D_k$ for all $a, b \ge 1$ and $k \in \mathbb{N}$.
-/
theorem phiProd_pow_le_altDen {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    (phiProd a b) ^ k ≤ (altDen a b k : ℝ) := by
  rw [altDen_eq_binet ha hb k]
  have hsum : binetCPlus a b = 1 - binetCMinus a b := by
    linarith [binetCPlus_add_binetCMinus a b]
  have hneg : binetCMinus a b < 0 := binetCMinus_neg ha hb
  have hconj : 0 < phiConj a b ∧ phiConj a b < 1 := phiConj_mem_Ioo ha hb
  have hprod : 1 < phiProd a b := one_lt_phiProd ha hb
  have hpow_le : (phiConj a b) ^ k ≤ (phiProd a b) ^ k :=
    pow_le_pow_left₀ (le_of_lt hconj.1) (le_of_lt (lt_trans hconj.2 hprod)) k
  have hmul : binetCMinus a b * (phiProd a b) ^ k ≤ binetCMinus a b * (phiConj a b) ^ k :=
    mul_le_mul_of_nonpos_left hpow_le (le_of_lt hneg)
  rw [hsum, sub_mul, one_mul]
  linarith

/-- Exponential upper bound $D_k \le c_+(a, b) (\phi_a \phi_b)^k$ for all $a, b \ge 1$ and
$k \in \mathbb{N}$. -/
theorem altDen_le_binetCPlus_mul_phiProd_pow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    (altDen a b k : ℝ) ≤ binetCPlus a b * (phiProd a b) ^ k := by
  rw [altDen_eq_binet ha hb k]
  have hneg : binetCMinus a b < 0 := binetCMinus_neg ha hb
  have hconj_pos : 0 < (phiConj a b) ^ k := pow_pos (phiConj_mem_Ioo ha hb).1 k
  have hterm_neg : binetCMinus a b * (phiConj a b) ^ k < 0 :=
    mul_neg_of_neg_of_pos hneg hconj_pos
  linarith

/-- Exponential upper bound $D_k \le (1 + a / b) (\phi_a \phi_b)^k$ for all $a, b \ge 1$ and
$k \in \mathbb{N}$. -/
theorem altDen_le_one_add_div_mul_phiProd_pow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (k : ℕ) :
    (altDen a b k : ℝ) ≤ (1 + (a : ℝ) / (b : ℝ)) * (phiProd a b) ^ k := by
  have h1 := altDen_le_binetCPlus_mul_phiProd_pow ha hb k
  have h2 := (binetCPlus_bounds ha hb).2
  have hpow_pos : 0 ≤ (phiProd a b) ^ k := pow_nonneg (le_of_lt (phiProd_pos ha hb)) k
  exact h1.trans (mul_le_mul_of_nonneg_right (le_of_lt h2) hpow_pos)

/-! ### Section 3.3: Asymptotic Denominator Ratio and Query-Rate Limits -/

/-- Real two-step recurrence expressing $D_{k+1}$ in terms of $d_{2k+1}$ and $D_k$. -/
theorem altDen_succ_real {a b : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    (altDen a b (k + 1) : ℝ) =
      (1 + (b : ℝ) - (b : ℝ) / (a : ℝ)) * (altDenOdd a b k : ℝ) +
        ((b : ℝ) / (a : ℝ)) * (altDen a b k : ℝ) := by
  have h := segDen_two_step_real (altPath a b k) ha b
  rw [← altPath_succ, ← altDen_def, ← altDenOdd_def, ← altDen_def] at h
  rw [h]
  ring

/-- Asymptotic two-step denominator growth ratio $D_{k+1} / D_k \to \phi_a \phi_b$ as
$k \to \infty$ for all $a, b \ge 1$. -/
theorem tendsto_altDen_succ_div_altDen {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Filter.Tendsto (fun k : ℕ ↦ (altDen a b (k + 1) : ℝ) / (altDen a b k : ℝ))
      Filter.atTop (nhds (phiProd a b)) := by
  have hprod_pos : 0 < phiProd a b := phiProd_pos ha hb
  have hprod_ne : phiProd a b ≠ 0 := ne_of_gt hprod_pos
  have hconj : 0 < phiConj a b ∧ phiConj a b < 1 := phiConj_mem_Ioo ha hb
  have hr_nonneg : 0 ≤ phiConj a b / phiProd a b :=
    div_nonneg (le_of_lt hconj.1) (le_of_lt hprod_pos)
  have hr_lt_one : phiConj a b / phiProd a b < 1 := by
    rw [div_lt_one hprod_pos]
    exact hconj.2.trans (one_lt_phiProd ha hb)
  have hr_pow :
      Filter.Tendsto (fun k : ℕ ↦ (phiConj a b / phiProd a b) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  have hc_pos : 0 < binetCPlus a b := lt_trans zero_lt_one (binetCPlus_bounds ha hb).1
  have hnum :
      Filter.Tendsto
        (fun k : ℕ ↦
          binetCPlus a b * phiProd a b +
            binetCMinus a b * phiConj a b * (phiConj a b / phiProd a b) ^ k)
        Filter.atTop (nhds (binetCPlus a b * phiProd a b)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hr_pow)
  have hden :
      Filter.Tendsto
        (fun k : ℕ ↦ binetCPlus a b + binetCMinus a b * (phiConj a b / phiProd a b) ^ k)
        Filter.atTop (nhds (binetCPlus a b)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hr_pow)
  have hdiv :
      Filter.Tendsto
        (fun k : ℕ ↦
          (binetCPlus a b * phiProd a b +
              binetCMinus a b * phiConj a b * (phiConj a b / phiProd a b) ^ k) /
            (binetCPlus a b + binetCMinus a b * (phiConj a b / phiProd a b) ^ k))
        Filter.atTop (nhds (phiProd a b)) := by
    have h := hnum.div hden (ne_of_gt hc_pos)
    rwa [mul_div_cancel_left₀ _ (ne_of_gt hc_pos)] at h
  refine hdiv.congr fun k ↦ ?_
  have hpow_ne : (phiProd a b) ^ k ≠ 0 := pow_ne_zero k hprod_ne
  rw [altDen_eq_binet ha hb (k + 1), altDen_eq_binet ha hb k, div_pow, pow_succ, pow_succ]
  field_simp [hpow_ne]

/-- Asymptotic odd-step denominator ratio $d_{2k+1} / d_{2k} \to \phi_a$ as $k \to \infty$
for all $a, b \ge 1$. -/
theorem tendsto_altDenOdd_div_altDen {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Filter.Tendsto (fun k : ℕ ↦ (altDenOdd a b k : ℝ) / (altDen a b k : ℝ))
      Filter.atTop (nhds (phiA a b)) := by
  have hcoeff_pos : 0 < 1 + (b : ℝ) - (b : ℝ) / (a : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_denom_phiA ha)
  have hcoeff_ne : 1 + (b : ℝ) - (b : ℝ) / (a : ℝ) ≠ 0 := ne_of_gt hcoeff_pos
  have hlim :
      Filter.Tendsto
        (fun k : ℕ ↦
          ((altDen a b (k + 1) : ℝ) / (altDen a b k : ℝ) - (b : ℝ) / (a : ℝ)) /
            (1 + (b : ℝ) - (b : ℝ) / (a : ℝ)))
        Filter.atTop (nhds (phiA a b)) := by
    rw [phiA_eq_of_phiProd]
    exact ((tendsto_altDen_succ_div_altDen ha hb).sub tendsto_const_nhds).div_const _
  refine hlim.congr fun k ↦ ?_
  have hd_ne : (altDen a b k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (segDen_pos (altPath a b k)))
  rw [altDen_succ_real ha k]
  have h1 :
      ((1 + (b : ℝ) - (b : ℝ) / (a : ℝ)) * (altDenOdd a b k : ℝ) +
          ((b : ℝ) / (a : ℝ)) * (altDen a b k : ℝ)) / (altDen a b k : ℝ) -
        (b : ℝ) / (a : ℝ) =
      (1 + (b : ℝ) - (b : ℝ) / (a : ℝ)) * ((altDenOdd a b k : ℝ) / (altDen a b k : ℝ)) := by
    field_simp [hd_ne]
    ring
  rw [h1, mul_div_cancel_left₀ _ hcoeff_ne]

/-- Asymptotic even-step denominator ratio $d_{2k+2} / d_{2k+1} \to \phi_b$ as $k \to \infty$
for all $a, b \ge 1$. -/
theorem tendsto_altDen_succ_div_altDenOdd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Filter.Tendsto (fun k : ℕ ↦ (altDen a b (k + 1) : ℝ) / (altDenOdd a b k : ℝ))
      Filter.atTop (nhds (phiB a b)) := by
  have hphiA_ne : phiA a b ≠ 0 := ne_of_gt (phiA_pos ha hb)
  have hlim :
      Filter.Tendsto
        (fun k : ℕ ↦
          ((altDen a b (k + 1) : ℝ) / (altDen a b k : ℝ)) /
            ((altDenOdd a b k : ℝ) / (altDen a b k : ℝ)))
        Filter.atTop (nhds (phiB a b)) := by
    have h := (tendsto_altDen_succ_div_altDen ha hb).div (tendsto_altDenOdd_div_altDen ha hb)
      hphiA_ne
    rw [← phiA_mul_phiB ha hb, mul_div_cancel_left₀ _ hphiA_ne] at h
    exact h
  refine hlim.congr fun k ↦ ?_
  have hd_ne : (altDen a b k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (segDen_pos (altPath a b k)))
  have hodd_ne : (altDenOdd a b k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (segDen_pos (altPath a b k ++ [a])))
  field_simp [hd_ne, hodd_ne]

/-! ### Section 3.3: Worst-Case Pair $(8, 1)$, Constant $2.4189$, and Global Optimality -/

/-- Asymptotic comparison-to-$\log_2 n$ rate
$\frac{G(a) + G(b)}{\log_2(\phi_a \phi_b)}$ for the alternating path family $(L^a R^b)^k$. -/
noncomputable def altRate (a b : ℕ) : ℝ :=
  ((queryCost a + queryCost b : ℕ) : ℝ) / Real.logb 2 (phiProd a b)

/-- Definitional formula for `altRate`. -/
theorem altRate_def (a b : ℕ) :
    altRate a b = ((queryCost a + queryCost b : ℕ) : ℝ) / Real.logb 2 (phiProd a b) := by
  rfl

/-- Symmetry `altRate a b = altRate b a` under swapping $a$ and $b$. -/
theorem altRate_comm (a b : ℕ) : altRate a b = altRate b a := by
  rw [altRate_def, altRate_def, add_comm (queryCost a), phiProd_comm]

/-- Asymptotic comparison-to-$\log_2 D_k$ rate limit
$\frac{\mathrm{pathQueryCost}((L^a R^b)^k)}{\log_2 D_k} \to \mathrm{altRate}\, a\, b$
as $k \to \infty$ for all $a, b \ge 1$. -/
theorem tendsto_altPathQueryCost_div_logb {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Filter.Tendsto
      (fun k : ℕ ↦ (pathQueryCost (altPath a b k) : ℝ) / Real.logb 2 (altDen a b k : ℝ))
      Filter.atTop (nhds (altRate a b)) := by
  have hprod_gt : 1 < phiProd a b := one_lt_phiProd ha hb
  have hprod_pos : 0 < phiProd a b := lt_trans zero_lt_one hprod_gt
  have hlog_prod_pos : 0 < Real.logb 2 (phiProd a b) := Real.logb_pos (by norm_num) hprod_gt
  have hc_pos : 0 < binetCPlus a b := lt_trans zero_lt_one (binetCPlus_bounds ha hb).1
  have hup_lim :
      Filter.Tendsto
        (fun k : ℕ ↦ Real.logb 2 (binetCPlus a b) / (k : ℝ) + Real.logb 2 (phiProd a b))
        Filter.atTop (nhds (Real.logb 2 (phiProd a b))) := by
    simpa using
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add tendsto_const_nhds
  have hlog_div :
      Filter.Tendsto (fun k : ℕ ↦ Real.logb 2 (altDen a b k : ℝ) / (k : ℝ))
        Filter.atTop (nhds (Real.logb 2 (phiProd a b))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hlog_le : (k : ℝ) * Real.logb 2 (phiProd a b) ≤ Real.logb 2 (altDen a b k : ℝ) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hprod_pos k)
          (phiProd_pow_le_altDen ha hb k)
        rwa [Real.logb_pow] at h
      rw [le_div_iff₀ hk_pos]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hden_pos : (0 : ℝ) < (altDen a b k : ℝ) :=
        Nat.cast_pos.mpr (segDen_pos (altPath a b k))
      have hlog_le :
          Real.logb 2 (altDen a b k : ℝ) ≤
            Real.logb 2 (binetCPlus a b) + (k : ℝ) * Real.logb 2 (phiProd a b) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hden_pos
          (altDen_le_binetCPlus_mul_phiProd_pow ha hb k)
        rw [Real.logb_mul (ne_of_gt hc_pos) (pow_ne_zero k (ne_of_gt hprod_pos)),
          Real.logb_pow] at h
        exact h
      rw [div_le_iff₀ hk_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt hk_pos),
        mul_comm (Real.logb 2 (phiProd a b))]
      exact hlog_le
  have hrate :
      Filter.Tendsto
        (fun k : ℕ ↦
          ((queryCost a + queryCost b : ℕ) : ℝ) /
            (Real.logb 2 (altDen a b k : ℝ) / (k : ℝ)))
        Filter.atTop (nhds (altRate a b)) := by
    rw [altRate_def]
    exact tendsto_const_nhds.div hlog_div (ne_of_gt hlog_prod_pos)
  refine hrate.congr fun k ↦ ?_
  rcases k with _ | k
  · simp [pathQueryCost_nil, altDen_zero]
  · have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [pathQueryCost_altPath]
    push_cast
    field_simp [hk_ne]

/-- Exact worst-case lower-bound constant $\frac{8}{\log_2(5 + 2\sqrt{6})}$ achieved at
$(a, b) = (8, 1)$. -/
noncomputable def lowerBoundConst : ℝ :=
  8 / Real.logb 2 (5 + 2 * Real.sqrt 6)

/-- Definitional formula for `lowerBoundConst`. -/
theorem lowerBoundConst_def :
    lowerBoundConst = 8 / Real.logb 2 (5 + 2 * Real.sqrt 6) := by
  rfl

/-- Decimal lower-bound constant $2.4189 = \frac{24189}{10000}$. -/
noncomputable def lowerBoundApproxConst : ℝ :=
  24189 / 10000

/-- Definitional formula for `lowerBoundApproxConst`. -/
theorem lowerBoundApproxConst_def :
    lowerBoundApproxConst = 24189 / 10000 := by
  rfl

private theorem sqrt_96_eq : Real.sqrt 96 = 4 * Real.sqrt 6 := by
  have h : (96 : ℝ) = 4 ^ 2 * 6 := by norm_num
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- At $(a, b) = (8, 1)$, the two-step growth factor is $\mathrm{phiProd}\, 8\, 1 = 5 + 2\sqrt{6}$.
-/
@[simp, grind =]
theorem phiProd_eight_one : phiProd 8 1 = 5 + 2 * Real.sqrt 6 := by
  rw [phiProd_def]
  have h96 : (4 : ℝ) * (8 : ℕ) * (1 : ℕ) + (8 : ℕ) ^ 2 * (1 : ℕ) ^ 2 = 96 := by norm_num
  rw [h96, sqrt_96_eq]
  push_cast
  ring

/-- At $(a, b) = (1, 8)$, the two-step growth factor is $\mathrm{phiProd}\, 1\, 8 = 5 + 2\sqrt{6}$.
-/
@[simp, grind =]
theorem phiProd_one_eight : phiProd 1 8 = 5 + 2 * Real.sqrt 6 := by
  rw [phiProd_comm, phiProd_eight_one]

/-- At $(a, b) = (8, 1)$, the asymptotic comparison rate equals `lowerBoundConst`. -/
@[simp, grind =]
theorem altRate_eight_one : altRate 8 1 = lowerBoundConst := by
  rw [altRate_def, lowerBoundConst_def, phiProd_eight_one]
  have hcost : queryCost 8 + queryCost 1 = 8 := by rw [queryCost_eight, queryCost_one]
  rw [hcost]
  norm_num

/-- At $(a, b) = (1, 8)$, the asymptotic comparison rate equals `lowerBoundConst`. -/
@[simp, grind =]
theorem altRate_one_eight : altRate 1 8 = lowerBoundConst := by
  rw [altRate_comm, altRate_eight_one]

private theorem two_mul_sqrt_six_lt : 2 * Real.sqrt 6 < 4801 / 980 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num),
    ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4801 / 980)]
  apply Real.sqrt_lt_sqrt (by norm_num)
  norm_num

private theorem five_add_two_sqrt_six_lt_ten : 5 + 2 * Real.sqrt 6 < 10 := by
  have h := two_mul_sqrt_six_lt
  linarith

private theorem one_lt_five_add_two_sqrt_six : 1 < 5 + 2 * Real.sqrt 6 := by
  have h : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem logb_two_five_add_two_sqrt_six_pos :
    0 < Real.logb 2 (5 + 2 * Real.sqrt 6) :=
  Real.logb_pos (by norm_num) one_lt_five_add_two_sqrt_six

/-- Strict numerical inequality $2.4189 < \frac{8}{\log_2(5 + 2\sqrt{6})}$. -/
theorem lowerBoundApproxConst_lt_lowerBoundConst :
    lowerBoundApproxConst < lowerBoundConst := by
  rw [lowerBoundApproxConst_def, lowerBoundConst_def]
  have hlog_pos : 0 < Real.logb 2 (5 + 2 * Real.sqrt 6) :=
    logb_two_five_add_two_sqrt_six_pos
  rw [div_lt_div_iff₀ (by norm_num) hlog_pos]
  have h_base : 5 + 2 * Real.sqrt 6 < (2 : ℝ) ^ (3 : ℕ) * (9701 / 7840 : ℝ) := by
    have h := two_mul_sqrt_six_lt
    linarith
  have h10 : (9701 / 7840 : ℝ) ^ (10 : ℕ) < 4803011 / 570833 := by
    norm_num
  have h56 :
      (4803011 / 570833 : ℝ) ^ (56 : ℕ) * (9701 / 7840 : ℝ) ^ (3 : ℕ) <
        (2 : ℝ) ^ (173 : ℕ) := by
    norm_num
  have hlog_base :
      Real.logb 2 (5 + 2 * Real.sqrt 6) <
        3 + Real.logb 2 (9701 / 7840) := by
    have hlt :=
      Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
        (by linarith [one_lt_five_add_two_sqrt_six]) h_base
    rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hlt
    norm_num at hlt
    linarith
  have hlog10 :
      10 * Real.logb 2 (9701 / 7840) < Real.logb 2 (4803011 / 570833) := by
    have hlt :=
      Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h10
    rwa [Real.logb_pow, Nat.cast_ofNat] at hlt
  have hlog56 :
      56 * Real.logb 2 (4803011 / 570833) + 3 * Real.logb 2 (9701 / 7840) < 173 := by
    have hlt :=
      Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h56
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlt
    norm_num at hlt
    linarith
  linarith

/-- Auxiliary real function $f(p) = \frac{2 + p + \sqrt{4p + p^2}}{2}$ expressing `phiProd a b` as a
function of the product $p = ab$. -/
noncomputable def phiProdOfProd (p : ℝ) : ℝ :=
  (2 + p + Real.sqrt (4 * p + p ^ 2)) / 2

/-- Definitional formula for `phiProdOfProd`. -/
theorem phiProdOfProd_def (p : ℝ) :
    phiProdOfProd p = (2 + p + Real.sqrt (4 * p + p ^ 2)) / 2 := by
  rfl

/-- `phiProd a b` equals `phiProdOfProd ((a : ℝ) * (b : ℝ))`. -/
theorem phiProd_eq_phiProdOfProd (a b : ℕ) :
    phiProd a b = phiProdOfProd ((a : ℝ) * (b : ℝ)) := by
  rw [phiProd_def, phiProdOfProd_def]
  have h : 4 * (a : ℝ) * (b : ℝ) + (a : ℝ) ^ 2 * (b : ℝ) ^ 2 =
      4 * ((a : ℝ) * (b : ℝ)) + ((a : ℝ) * (b : ℝ)) ^ 2 := by
    ring
  rw [h]

/-- `phiProdOfProd` is monotone on $[0, \infty)$. -/
theorem phiProdOfProd_mono {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hle : p₁ ≤ p₂) :
    phiProdOfProd p₁ ≤ phiProdOfProd p₂ := by
  rw [phiProdOfProd_def, phiProdOfProd_def]
  have hsqrt : Real.sqrt (4 * p₁ + p₁ ^ 2) ≤ Real.sqrt (4 * p₂ + p₂ ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  linarith

/-- For every $p > 0$, `1 + p < phiProdOfProd p`. -/
theorem one_add_lt_phiProdOfProd {p : ℝ} (hp : 0 < p) :
    1 + p < phiProdOfProd p := by
  rw [phiProdOfProd_def]
  have h : p < Real.sqrt (4 * p + p ^ 2) := by
    have hlt : p ^ 2 < 4 * p + p ^ 2 := by linarith
    have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg p) hlt
    rwa [Real.sqrt_sq (le_of_lt hp)] at hsqrt
  linarith

private theorem ten_pow_succ_le_sixteen_pow : ∀ K ≥ 5, (10 : ℝ) ^ (K + 1) ≤ (16 : ℝ) ^ K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K _ ih =>
    calc
      (10 : ℝ) ^ (K + 1 + 1) = 10 * (10 : ℝ) ^ (K + 1) := by ring
      _ ≤ 16 * (16 : ℝ) ^ K := by linarith [ih, show (0 : ℝ) ≤ (10 : ℝ) ^ (K + 1) by positivity]
      _ = (16 : ℝ) ^ (K + 1) := by ring

private theorem phiProdOfProd_ge_of_sq_le {p c s : ℝ} (hs0 : 0 ≤ s)
    (hsq : s ^ 2 ≤ 4 * p + p ^ 2) (hc : c ≤ (2 + p + s) / 2) :
    c ≤ phiProdOfProd p := by
  rw [phiProdOfProd_def]
  have hsqrt : s ≤ Real.sqrt (4 * p + p ^ 2) := by
    rw [← Real.sqrt_sq hs0]
    exact Real.sqrt_le_sqrt hsq
  linarith

private theorem pow_five_add_two_sqrt_six_le_phiProdOfProd_pow_four (K : ℕ) :
    (5 + 2 * Real.sqrt 6) ^ (K + 1) ≤ (phiProdOfProd ((2 : ℝ) ^ K)) ^ 4 := by
  have h10 : 5 + 2 * Real.sqrt 6 ≤ 10 := le_of_lt five_add_two_sqrt_six_lt_ten
  have hbase_nonneg : 0 ≤ 5 + 2 * Real.sqrt 6 :=
    le_of_lt (lt_trans zero_lt_one one_lt_five_add_two_sqrt_six)
  rcases lt_or_ge K 5 with hlt | hge
  · interval_cases K
    · have h_rhs : (13 / 5 : ℝ) ≤ phiProdOfProd ((2 : ℝ) ^ 0) :=
        phiProdOfProd_ge_of_sq_le (s := 11 / 5) (by norm_num) (by norm_num) (by norm_num)
      exact (pow_le_pow_left₀ hbase_nonneg h10 1).trans
        ((by norm_num : (10 : ℝ) ^ 1 ≤ (13 / 5 : ℝ) ^ 4).trans
          (pow_le_pow_left₀ (by norm_num) h_rhs 4))
    · have h_rhs : (37 / 10 : ℝ) ≤ phiProdOfProd ((2 : ℝ) ^ 1) :=
        phiProdOfProd_ge_of_sq_le (s := 17 / 5) (by norm_num) (by norm_num) (by norm_num)
      exact (pow_le_pow_left₀ hbase_nonneg h10 2).trans
        ((by norm_num : (10 : ℝ) ^ 2 ≤ (37 / 10 : ℝ) ^ 4).trans
          (pow_le_pow_left₀ (by norm_num) h_rhs 4))
    · have h_rhs : (29 / 5 : ℝ) ≤ phiProdOfProd ((2 : ℝ) ^ 2) :=
        phiProdOfProd_ge_of_sq_le (s := 28 / 5) (by norm_num) (by norm_num) (by norm_num)
      exact (pow_le_pow_left₀ hbase_nonneg h10 3).trans
        ((by norm_num : (10 : ℝ) ^ 3 ≤ (29 / 5 : ℝ) ^ 4).trans
          (pow_le_pow_left₀ (by norm_num) h_rhs 4))
    · have heq : phiProdOfProd ((2 : ℝ) ^ 3) = 5 + 2 * Real.sqrt 6 := by
        rw [phiProdOfProd_def]
        have h96 : (4 : ℝ) * (2 : ℝ) ^ 3 + ((2 : ℝ) ^ 3) ^ 2 = 96 := by norm_num
        rw [h96, sqrt_96_eq]
        ring
      rw [heq]
    · have h_rhs : (179 / 10 : ℝ) ≤ phiProdOfProd ((2 : ℝ) ^ 4) :=
        phiProdOfProd_ge_of_sq_le (s := 89 / 5) (by norm_num) (by norm_num) (by norm_num)
      exact (pow_le_pow_left₀ hbase_nonneg h10 5).trans
        ((by norm_num : (10 : ℝ) ^ 5 ≤ (179 / 10 : ℝ) ^ 4).trans
          (pow_le_pow_left₀ (by norm_num) h_rhs 4))
  · have h_two_pow : (2 : ℝ) ^ K ≤ phiProdOfProd ((2 : ℝ) ^ K) := by
      have h := one_add_lt_phiProdOfProd (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)
      linarith
    calc
      (5 + 2 * Real.sqrt 6) ^ (K + 1) ≤ (10 : ℝ) ^ (K + 1) :=
        pow_le_pow_left₀ hbase_nonneg h10 (K + 1)
      _ ≤ (16 : ℝ) ^ K := ten_pow_succ_le_sixteen_pow K hge
      _ = ((2 : ℝ) ^ K) ^ 4 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul, mul_comm, pow_mul]
      _ ≤ (phiProdOfProd ((2 : ℝ) ^ K)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h_two_pow 4

/-- **Global worst-case optimality of $(a, b) = (8, 1)$**: for every pair of positive integers
$a, b \ge 1$ in $\mathbb{N}$ (not merely $1 \le a, b \le 1000$), the asymptotic comparison rate
$\mathrm{altRate}\, a\, b = \frac{G(a) + G(b)}{\log_2(\phi_a \phi_b)}$ is at most
$\mathrm{lowerBoundConst} = \mathrm{altRate}\, 8\, 1 = \frac{8}{\log_2(5 + 2\sqrt{6})}$. -/
theorem altRate_le_lowerBoundConst {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    altRate a b ≤ lowerBoundConst := by
  rw [altRate_def, lowerBoundConst_def]
  have hlog8_pos : 0 < Real.logb 2 (5 + 2 * Real.sqrt 6) :=
    logb_two_five_add_two_sqrt_six_pos
  have hlog_ab_pos : 0 < Real.logb 2 (phiProd a b) :=
    Real.logb_pos (by norm_num) (one_lt_phiProd ha hb)
  rw [div_le_div_iff₀ hlog_ab_pos hlog8_pos]
  let K : ℕ := Nat.log 2 a + Nat.log 2 b
  have hcost : ((queryCost a + queryCost b : ℕ) : ℝ) = 2 * ((K : ℝ) + 1) := by
    rw [queryCost_def, queryCost_def]
    dsimp [K]
    push_cast
    ring
  have h_pow_le_ab : (2 : ℝ) ^ K ≤ (a : ℝ) * (b : ℝ) := by
    have ha_pow : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 (by omega)
    have hb_pow : 2 ^ Nat.log 2 b ≤ b := Nat.pow_log_le_self 2 (by omega)
    have hmul : 2 ^ K ≤ a * b := by
      dsimp [K]
      rw [pow_add]
      exact Nat.mul_le_mul ha_pow hb_pow
    exact_mod_cast hmul
  have h_phi_mono : phiProdOfProd ((2 : ℝ) ^ K) ≤ phiProd a b := by
    rw [phiProd_eq_phiProdOfProd]
    exact phiProdOfProd_mono (by positivity) h_pow_le_ab
  have h_phi2K_gt_one : 1 < phiProdOfProd ((2 : ℝ) ^ K) := by
    have h := one_add_lt_phiProdOfProd (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)
    linarith [show (0 : ℝ) < (2 : ℝ) ^ K by positivity]
  have h_pow_ineq :
      (5 + 2 * Real.sqrt 6) ^ (K + 1) ≤ (phiProd a b) ^ 4 :=
    (pow_five_add_two_sqrt_six_le_phiProdOfProd_pow_four K).trans
      (pow_le_pow_left₀ (le_of_lt (lt_trans zero_lt_one h_phi2K_gt_one)) h_phi_mono 4)
  have h_log_ineq :
      ((K : ℝ) + 1) * Real.logb 2 (5 + 2 * Real.sqrt 6) ≤
        4 * Real.logb 2 (phiProd a b) := by
    have hlog :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (pow_pos (lt_trans zero_lt_one one_lt_five_add_two_sqrt_six) (K + 1)) h_pow_ineq
    rw [Real.logb_pow, Real.logb_pow] at hlog
    push_cast at hlog
    linarith
  rw [hcost]
  linarith

/-- Explicit Binet upper bound for $(L^8 R^1)^k$:
$\mathrm{altDen}\, 8\, 1\, k \le 2 (5 + 2\sqrt{6})^k$ for all $k \in \mathbb{N}$. -/
theorem altDen_eight_one_le (k : ℕ) :
    (altDen 8 1 k : ℝ) ≤ 2 * (5 + 2 * Real.sqrt 6) ^ k := by
  have h1 := altDen_le_binetCPlus_mul_phiProd_pow (a := 8) (b := 1) (by decide) (by decide) k
  rw [phiProd_eight_one] at h1
  have hc : binetCPlus 8 1 ≤ 2 := by
    rw [binetCPlus_def]
    have h96 : (4 : ℝ) * (8 : ℕ) * (1 : ℕ) + (8 : ℕ) ^ 2 * (1 : ℕ) ^ 2 = 96 := by norm_num
    have h24 : ((8 : ℕ) : ℝ) * (1 : ℕ) + 2 * (8 : ℕ) = 24 := by norm_num
    rw [h96, sqrt_96_eq, h24]
    have hsqrt6 : (2 : ℝ) ≤ Real.sqrt 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt (by norm_num)
    have hdiv : (24 : ℝ) / (2 * (4 * Real.sqrt 6)) ≤ (24 : ℝ) / (2 * (4 * 2)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hpow_nonneg : 0 ≤ (5 + 2 * Real.sqrt 6) ^ k :=
    pow_nonneg (le_of_lt (lt_trans zero_lt_one one_lt_five_add_two_sqrt_six)) k
  exact h1.trans (mul_le_mul_of_nonneg_right hc hpow_nonneg)

/-- Finite-$k$ query lower bound for the worst-case alternating family $(L^8 R^1)^k$: the algorithm
makes $8k$ comparisons to reach denominator $n_k = \mathrm{altDen}\, 8\, 1\, k$, which satisfies
$(5 + 2\sqrt{6})^k \le n_k \le 2 (5 + 2\sqrt{6})^k$,
$\frac{8}{\log_2(5 + 2\sqrt{6})} (\log_2 n_k - 1) \le 8k$, and
$2.4189 (\log_2 n_k - 1) \le 8k$. -/
theorem altPath_eight_one_query_lower_bound (k : ℕ) :
    altPathQueryCost 8 1 k = 8 * k ∧
      (5 + 2 * Real.sqrt 6) ^ k ≤ (altDen 8 1 k : ℝ) ∧
      (altDen 8 1 k : ℝ) ≤ 2 * (5 + 2 * Real.sqrt 6) ^ k ∧
      lowerBoundConst * (Real.logb 2 (altDen 8 1 k : ℝ) - 1) ≤ (altPathQueryCost 8 1 k : ℝ) ∧
      lowerBoundApproxConst * (Real.logb 2 (altDen 8 1 k : ℝ) - 1) ≤
        (altPathQueryCost 8 1 k : ℝ) := by
  have hcost : altPathQueryCost 8 1 k = 8 * k := by
    rw [altPathQueryCost_eq, queryCost_eight, queryCost_one]
    ring
  have hlow : (5 + 2 * Real.sqrt 6) ^ k ≤ (altDen 8 1 k : ℝ) := by
    simpa [phiProd_eight_one] using
      phiProd_pow_le_altDen (a := 8) (b := 1) (by decide) (by decide) k
  have hhigh : (altDen 8 1 k : ℝ) ≤ 2 * (5 + 2 * Real.sqrt 6) ^ k :=
    altDen_eight_one_le k
  have hlog_pos : 0 < Real.logb 2 (5 + 2 * Real.sqrt 6) :=
    logb_two_five_add_two_sqrt_six_pos
  have hlog_high :
      Real.logb 2 (altDen 8 1 k : ℝ) - 1 ≤ (k : ℝ) * Real.logb 2 (5 + 2 * Real.sqrt 6) := by
    have hden_pos : (0 : ℝ) < (altDen 8 1 k : ℝ) :=
      Nat.cast_pos.mpr (segDen_pos (altPath 8 1 k))
    have hpow_pos : (0 : ℝ) < (5 + 2 * Real.sqrt 6) ^ k :=
      pow_pos (lt_trans zero_lt_one one_lt_five_add_two_sqrt_six) k
    have hlog :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hden_pos hhigh
    rw [Real.logb_mul (by norm_num) (ne_of_gt hpow_pos), Real.logb_self_eq_one (by norm_num),
      Real.logb_pow] at hlog
    linarith
  have hbound1 :
      lowerBoundConst * (Real.logb 2 (altDen 8 1 k : ℝ) - 1) ≤ (altPathQueryCost 8 1 k : ℝ) := by
    rw [hcost, lowerBoundConst_def]
    push_cast
    have hmul :=
      mul_le_mul_of_nonneg_left hlog_high
        (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 8) hlog_pos))
    have hcancel :
        (8 / Real.logb 2 (5 + 2 * Real.sqrt 6)) *
            ((k : ℝ) * Real.logb 2 (5 + 2 * Real.sqrt 6)) =
          8 * (k : ℝ) := by
      field_simp [ne_of_gt hlog_pos]
    linarith
  have hbound2 :
      lowerBoundApproxConst * (Real.logb 2 (altDen 8 1 k : ℝ) - 1) ≤
        (altPathQueryCost 8 1 k : ℝ) := by
    rcases k with _ | k
    · simp [altDen_zero, lowerBoundApproxConst_def]
      norm_num
    · have hlog_ge_one : 1 ≤ Real.logb 2 (altDen 8 1 (k + 1) : ℝ) := by
        have h_two_le : (2 : ℝ) ≤ (altDen 8 1 (k + 1) : ℝ) := by
          have h1 : (5 + 2 * Real.sqrt 6) ^ 1 ≤ (5 + 2 * Real.sqrt 6) ^ (k + 1) :=
            pow_le_pow_right₀ (le_of_lt one_lt_five_add_two_sqrt_six) (by omega)
          have h2 : (2 : ℝ) ≤ (5 + 2 * Real.sqrt 6) ^ 1 := by
            rw [pow_one]
            linarith [Real.sqrt_nonneg 6]
          exact (h2.trans h1).trans hlow
        have hlog :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h_two_le
        rwa [Real.logb_self_eq_one (by norm_num)] at hlog
      have h_approx_le : lowerBoundApproxConst ≤ lowerBoundConst :=
        le_of_lt lowerBoundApproxConst_lt_lowerBoundConst
      exact (mul_le_mul_of_nonneg_right h_approx_le (by linarith)).trans hbound1
  exact ⟨hcost, hlow, hhigh, hbound1, hbound2⟩

/-! ### Section 3.3: Oracle Execution Lower Bound for Algorithm 2 -/

/-- Exact oracle execution of standard Algorithm 2 (`runRationalSearch`) on the alternating rational
$\alpha_k = \mathrm{evalCompressedRat}((L^8 R^1)^k)$ for any $k \ge 1$: outputs $\alpha_k$ using
exactly $8k$ comparison queries. -/
theorem runRationalSearch_altPath_eight_one {k segFuel expFuel : ℕ} (hk : 1 ≤ k)
    (hseg : (evalCompressedRat (altPath 8 1 k)).den ≤ segFuel)
    (hexp : (evalCompressedRat (altPath 8 1 k)).den ≤ expFuel) :
    runRationalSearch (ratOracle (evalCompressedRat (altPath 8 1 k))) segFuel expFuel =
      some (evalCompressedRat (altPath 8 1 k), 8 * k) := by
  set xs := altPath 8 1 k
  have hxs : ValidCompressedPath xs := validCompressedPath_altPath (by decide) (by decide) k
  have hne : xs ≠ [] := by
    rcases k with _ | k
    · omega
    · simp [xs]
  have heval_den : (evalCompressedRat xs).den = segDen xs :=
    evalCompressedRat_den (validCompressedPath_iff.mp hxs)
  have hseg' : xs.length ≤ segFuel :=
    (le_of_lt (length_lt_segDen hxs)).trans (heval_den ▸ hseg)
  have hexp' : ∀ x ∈ xs, Nat.log 2 x + 1 ≤ expFuel :=
    fun x hx ↦ (log_add_one_le_segDen hxs x hx).trans (heval_den ▸ hexp)
  have hcost : pathQueryCost xs = 8 * k := by
    simp [xs, queryCost_eight, queryCost_one]
    ring
  simpa [hcost] using runRationalSearch_evalCompressedRat hxs hne hseg' hexp'

/-- Exact oracle execution of early-termination Algorithm 2 (`runRationalSearchEarly`) on the
alternating rational $\alpha_k = \mathrm{evalCompressedRat}((L^8 R^1)^k)$ for any $k \ge 1$:
because $(L^8 R^1)^k$ ends with a unit segment $R^1$, early termination makes the exact same
$8k$ comparison queries. -/
theorem runRationalSearchEarly_altPath_eight_one {k segFuel expFuel : ℕ} (hk : 1 ≤ k)
    (hseg : (evalCompressedRat (altPath 8 1 k)).den ≤ segFuel)
    (hexp : (evalCompressedRat (altPath 8 1 k)).den ≤ expFuel) :
    runRationalSearchEarly (ratOracle (evalCompressedRat (altPath 8 1 k))) segFuel expFuel =
      some (evalCompressedRat (altPath 8 1 k), 8 * k) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  set init := altPath 8 1 k' ++ [8]
  have happ : altPath 8 1 (k' + 1) = init ++ [1] := by
    simp [init]
  have hxs : ValidCompressedPath (init ++ [1]) := by
    rw [← happ]
    exact validCompressedPath_altPath (by decide) (by decide) (k' + 1)
  have hinit : ValidCompressedPath init := by
    rw [validCompressedPath_iff]
    intro x hx
    exact validCompressedPath_iff.mp hxs x (List.mem_append_left [1] hx)
  have heval_den : (evalCompressedRat (init ++ [1])).den = segDen (init ++ [1]) :=
    evalCompressedRat_den (validCompressedPath_iff.mp hxs)
  have hseg' : (init ++ [1]).length ≤ segFuel :=
    (le_of_lt (length_lt_segDen hxs)).trans (heval_den ▸ (happ ▸ hseg))
  have hexp' : ∀ x ∈ init ++ [1], Nat.log 2 x + 1 ≤ expFuel :=
    fun x hx ↦ (log_add_one_le_segDen hxs x hx).trans (heval_den ▸ (happ ▸ hexp))
  have hcost : pathQueryCost (init ++ [1]) = 8 * (k' + 1) := by
    rw [← happ, pathQueryCost_altPath, queryCost_eight, queryCost_one]
    ring
  rw [happ]
  exact hcost ▸ runRationalSearchEarly_evalCompressedRat_last_one hinit hseg' hexp'

/-- For all sufficiently large $k$, the worst-case alternating path $(L^8 R^1)^k$ strictly
exceeds $2.4189 \log_2 D_k$ comparisons without any $-1$ offset. -/
theorem altPath_eight_one_eventually_gt_approx :
    ∀ᶠ k : ℕ in Filter.atTop,
      lowerBoundApproxConst * Real.logb 2 (altDen 8 1 k : ℝ) < (8 * k : ℝ) := by
  have hlim := tendsto_altPathQueryCost_div_logb (a := 8) (b := 1) (by decide) (by decide)
  rw [altRate_eight_one] at hlim
  have hev := hlim.eventually_const_lt lowerBoundApproxConst_lt_lowerBoundConst
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with k hk_lt hk1
  have hcost : (pathQueryCost (altPath 8 1 k) : ℝ) = (8 * k : ℝ) := by
    rw [pathQueryCost_altPath, queryCost_eight, queryCost_one]
    push_cast
    ring
  have hden_ge_two : (2 : ℝ) ≤ (altDen 8 1 k : ℝ) := by
    have hlow :=
      phiProd_pow_le_altDen (a := 8) (b := 1) (by decide) (by decide) k
    rw [phiProd_eight_one] at hlow
    have hpow : (5 + 2 * Real.sqrt 6) ^ 1 ≤ (5 + 2 * Real.sqrt 6) ^ k :=
      pow_le_pow_right₀ (le_of_lt one_lt_five_add_two_sqrt_six) hk1
    have h2 : (2 : ℝ) ≤ (5 + 2 * Real.sqrt 6) ^ 1 := by
      rw [pow_one]
      linarith [Real.sqrt_nonneg 6]
    exact (h2.trans hpow).trans hlow
  have hlog_pos : 0 < Real.logb 2 (altDen 8 1 k : ℝ) := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hden_ge_two
    rw [Real.logb_self_eq_one (by norm_num)] at hlog
    linarith
  rw [hcost, lt_div_iff₀ hlog_pos] at hk_lt
  exact hk_lt

/-- **Asymptotic oracle-execution lower bound (Section 3.3)**: for all sufficiently large $k$,
the rational $\alpha_k = \mathrm{evalCompressedRat}((L^8 R^1)^k) \in (0, 1)$ has denominator
$n_k = \mathrm{altDen}\, 8\, 1\, k$, both standard Algorithm 2 (`runRationalSearch`) and
early-termination Algorithm 2 (`runRationalSearchEarly`) output $\alpha_k$ in exact $8k$
comparison queries whenever $\mathrm{segFuel}, \mathrm{expFuel} \ge n_k$, and
$8k > 2.4189 \log_2 n_k$. -/
theorem exists_altPath_eight_one_lower_bound_oracle :
    ∃ K : ℕ, ∀ k ≥ K,
      let α := evalCompressedRat (altPath 8 1 k)
      0 < α ∧ α < 1 ∧ α.den = altDen 8 1 k ∧
        (∀ {segFuel expFuel : ℕ}, α.den ≤ segFuel → α.den ≤ expFuel →
          runRationalSearch (ratOracle α) segFuel expFuel = some (α, 8 * k) ∧
          runRationalSearchEarly (ratOracle α) segFuel expFuel = some (α, 8 * k)) ∧
        lowerBoundApproxConst * Real.logb 2 (α.den : ℝ) < (8 * k : ℝ) := by
  rcases Filter.eventually_atTop.mp
    (altPath_eight_one_eventually_gt_approx.and (Filter.eventually_ge_atTop 1)) with ⟨K, hK⟩
  refine ⟨K, fun k hk ↦ ?_⟩
  rcases hK k hk with ⟨hgt, hk1⟩
  dsimp only
  have hxs := validCompressedPath_altPath (a := 8) (b := 1) (by decide) (by decide) k
  have hne : altPath 8 1 k ≠ [] := by
    rcases k with _ | k
    · omega
    · simp
  have hmem := evalCompressedRat_mem_Ioo (validCompressedPath_iff.mp hxs) hne
  have hden : (evalCompressedRat (altPath 8 1 k)).den = altDen 8 1 k :=
    evalCompressedRat_den (validCompressedPath_iff.mp hxs)
  refine ⟨hmem.1, hmem.2, hden,
    fun hseg hexp ↦
      ⟨runRationalSearch_altPath_eight_one hk1 hseg hexp,
       runRationalSearchEarly_altPath_eight_one hk1 hseg hexp⟩, ?_⟩
  rw [hden]
  exact hgt

end Papers.arxiv_2512_18036
