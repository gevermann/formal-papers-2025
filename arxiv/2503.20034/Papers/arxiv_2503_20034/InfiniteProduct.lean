module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Shira Tanny, "On the
   (Dis)connection between growth and primitive periodic points", arXiv:2503.20034,
   https://arxiv.org/abs/2503.20034, DOI: https://doi.org/10.1112/blms.70287. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Symmetrized Cornalba–Shiffman Infinite Products and Bivariate Entire Map

This module constructs the dyadic infinite products `Q` and `Q_n`, the rotationally symmetric
polynomials `P_{p, m}`, and the symmetrized Cornalba–Shiffman entire map `G : ℂ² → ℂ²`, and
establishes their holomorphicity, uniform zero-order growth bounds `exp (O (log (‖x‖ + 1)) ^ 2)`,
vanishing on the prescribed symmetric zero sets, rotational equivariance of partial derivatives,
and nondegeneracy of the Jacobian and of the iterated multiplier `(1 + Q'(2^n))^p - 1`.

## Main declarations

- **Dyadic infinite products**:
  `Papers.arxiv_2503_20034.dyadicProd`, `Papers.arxiv_2503_20034.dyadicProdOmit`,
  `Papers.arxiv_2503_20034.multipliable_dyadicProd_factor`,
  `Papers.arxiv_2503_20034.multipliable_dyadicProdOmit_factor`,
  `Papers.arxiv_2503_20034.hasProdUniformlyOn_dyadicProd`,
  `Papers.arxiv_2503_20034.tendstoUniformlyOn_dyadicProd_closedBall`,
  `Papers.arxiv_2503_20034.hasProdUniformlyOn_dyadicProdOmit`,
  `Papers.arxiv_2503_20034.tendstoUniformlyOn_dyadicProdOmit_closedBall`,
  `Papers.arxiv_2503_20034.differentiable_dyadicProd`,
  `Papers.arxiv_2503_20034.differentiable_dyadicProdOmit`,
  `Papers.arxiv_2503_20034.dyadicProd_eq_mul_dyadicProdOmit`,
  `Papers.arxiv_2503_20034.dyadicProd_zero`,
  `Papers.arxiv_2503_20034.dyadicProd_two_pow`,
  `Papers.arxiv_2503_20034.dyadicProdOmit_two_pow_ne_zero`,
  `Papers.arxiv_2503_20034.dyadicProdOmit_two_pow_eq_zero_of_ne`,
  `Papers.arxiv_2503_20034.deriv_dyadicProd_two_pow`,
  `Papers.arxiv_2503_20034.deriv_dyadicProd_two_pow_ne_zero`,
  `Papers.arxiv_2503_20034.dyadicTailConst`,
  `Papers.arxiv_2503_20034.norm_one_add_deriv_dyadicProd_two_pow_ne_one`,
  `Papers.arxiv_2503_20034.one_add_deriv_dyadicProd_two_pow_pow_ne_one`,
  `Papers.arxiv_2503_20034.deriv_iterate_two_dyadicProd_add_id_ne_one_add_deriv`,
  `Papers.arxiv_2503_20034.norm_dyadicProd_le`,
  `Papers.arxiv_2503_20034.norm_dyadicProdOmit_le`.
- **Symmetrized polynomials and enlarged rates**:
  `Papers.arxiv_2503_20034.enlargedRate`, `Papers.arxiv_2503_20034.le_enlargedRate`,
  `Papers.arxiv_2503_20034.one_le_enlargedRate`,
  `Papers.arxiv_2503_20034.strictMono_enlargedRate_mul`,
  `Papers.arxiv_2503_20034.le_enlargedRate_mul`, `Papers.arxiv_2503_20034.symmPoly`,
  `Papers.arxiv_2503_20034.symmPoly_eq_prod_roots`,
  `Papers.arxiv_2503_20034.differentiable_symmPoly`,
  `Papers.arxiv_2503_20034.symmPoly_root`, `Papers.arxiv_2503_20034.symmPoly_rot_invariant`,
  `Papers.arxiv_2503_20034.deriv_symmPoly_rot_equivariant`,
  `Papers.arxiv_2503_20034.deriv_symmPoly_inv_nat_ne_zero`,
  `Papers.arxiv_2503_20034.norm_symmPoly_le`.
- **Symmetrized Cornalba–Shiffman bivariate map**:
  `Papers.arxiv_2503_20034.csFirst`, `Papers.arxiv_2503_20034.csSecond`,
  `Papers.arxiv_2503_20034.csMap`,
  `Papers.arxiv_2503_20034.summable_csFirst_term`, `Papers.arxiv_2503_20034.norm_csFirst_le`,
  `Papers.arxiv_2503_20034.norm_csMap_le`, `Papers.arxiv_2503_20034.norm_csMap_le_forty`,
  `Papers.arxiv_2503_20034.differentiable_csFirst`,
  `Papers.arxiv_2503_20034.differentiable_csMap`,
  `Papers.arxiv_2503_20034.csFirst_two_pow`, `Papers.arxiv_2503_20034.csFirst_root`,
  `Papers.arxiv_2503_20034.csSecond_two_pow`, `Papers.arxiv_2503_20034.csMap_root`,
  `Papers.arxiv_2503_20034.deriv_csFirst_z_two_pow`,
  `Papers.arxiv_2503_20034.deriv_csFirst_z_rot_equivariant`,
  `Papers.arxiv_2503_20034.deriv_csFirst_z_ne_zero`,
  `Papers.arxiv_2503_20034.fderiv_csMap_apply_zero`,
  `Papers.arxiv_2503_20034.fderiv_csMap_apply_one`,
  `Papers.arxiv_2503_20034.fderiv_csMap_root_bijective`.

## Source correspondence

Corresponds to `P-periodic-points.tex`:
- `\label{lem:fancy_CS}`: construction, derivatives, rotational equivariance, and uniform growth
  bound of the symmetrized Cornalba–Shiffman map `G = (g₁, g₂)`.
- Observation 2 in the proof of `\label{thm:PPP_all_rate}`: nondegeneracy of the `w`-multiplier
  `(1 + Q'(2^n))^p - 1 ≠ 0` for all `n ≥ 1` and `p ≥ 1`.

## Formalization Notes

Four minor inaccuracies in `P-periodic-points.tex` are corrected
in the formalization while preserving all main conclusions:
1. In the proof of `\label{lem:fancy_CS}`, the degree of `P_n` is stated as `m_n + p_n`; the
   actual degree is `m_n * p_n`, which is used here via `enlargedRate p m n * p n`.
2. In the derivative formula for `Q` at `w = 2^m`, the sign is `-2^{-m} Q_m(2^m)` rather than
   `+2^{-m} Q_m(2^m)`, and in the partial derivative of `g₁` the factor is `Q_n(2^n)` rather than
   `Q(2^n) = 0`.
3. In the growth bound for `Q_n`, `(k + 1) log (2 |w|) ≤ 2 log^2 |w|` fails for small `|w|`;
   we prove the globally valid uniform bound `exp ((log (‖w‖ + 1))^2 + 3)` for all `w : ℂ`.
4. In Observation 2 of `\label{thm:PPP_all_rate}`, the chain rule along a `p_n`-cycle yields the
   diagonal entry `(1 + Q'(2^n))^{p_n}` (not `1 + Q'(2^n)`), so nondegeneracy requires
   `(1 + Q'(2^n))^{p_n} ≠ 1`, proved here unconditionally via
   `norm_one_add_deriv_dyadicProd_two_pow_ne_one`, and the missing exponent is refuted at
   `n = 1, p = 2` by `deriv_iterate_two_dyadicProd_add_id_ne_one_add_deriv`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2503_20034

/-! ### Dyadic infinite products `Q` and `Q_n` -/

/-- The Cornalba–Shiffman dyadic infinite product `Q(w) = ∏_{j=1}^∞ (1 - w / 2^j)`. -/
noncomputable def dyadicProd (w : ℂ) : ℂ :=
  ∏' j : ℕ, (1 - w / (2 : ℂ) ^ (j + 1))

/-- Defining formula for `dyadicProd`. -/
theorem dyadicProd_def (w : ℂ) :
    dyadicProd w = ∏' j : ℕ, (1 - w / (2 : ℂ) ^ (j + 1)) := by rfl

/-- The dyadic infinite product with the `n`-th factor omitted (for `1 ≤ n`),
`Q_n(w) = ∏_{j ≥ 1, j ≠ n} (1 - w / 2^j)`. When `n = 0`, no factor is omitted. -/
noncomputable def dyadicProdOmit (n : ℕ) (w : ℂ) : ℂ :=
  ∏' j : ℕ, if j + 1 = n then (1 : ℂ) else (1 - w / (2 : ℂ) ^ (j + 1))

/-- Defining formula for `dyadicProdOmit`. -/
theorem dyadicProdOmit_def (n : ℕ) (w : ℂ) :
    dyadicProdOmit n w =
      ∏' j : ℕ, if j + 1 = n then (1 : ℂ) else (1 - w / (2 : ℂ) ^ (j + 1)) := by rfl

@[simp, grind =]
theorem dyadicProdOmit_zero (w : ℂ) : dyadicProdOmit 0 w = dyadicProd w := by
  simp [dyadicProdOmit_def, dyadicProd_def]

@[simp, grind =]
theorem dyadicProd_zero : dyadicProd 0 = 1 := by
  simp [dyadicProd_def]

@[simp, grind =]
theorem dyadicProdOmit_eval_zero (n : ℕ) : dyadicProdOmit n 0 = 1 := by
  simp [dyadicProdOmit_def]

private lemma summable_inv_two_pow_succ : Summable fun j : ℕ ↦ ((2 : ℝ) ^ (j + 1))⁻¹ := by
  have h : (fun j : ℕ ↦ ((2 : ℝ) ^ (j + 1))⁻¹) = fun j ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
    ext j
    rw [pow_succ', mul_inv, one_div, inv_pow]
  rw [h]
  exact summable_geometric_two.mul_left (1 / 2)

private lemma sum_range_half_pow_le_two (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m ≤ 2 :=
  (summable_geometric_two.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)).trans_eq
    tsum_geometric_two

private lemma norm_dyadic_term (w : ℂ) (j : ℕ) :
    ‖-(w / (2 : ℂ) ^ (j + 1))‖ = ‖w‖ * ((2 : ℝ) ^ (j + 1))⁻¹ := by
  rw [norm_neg, norm_div, norm_pow, Complex.norm_ofNat, div_eq_mul_inv]

/-- The factors of `dyadicProdOmit n w` are multipliable for every `n : ℕ` and `w : ℂ`. -/
theorem multipliable_dyadicProdOmit_factor (n : ℕ) (w : ℂ) :
    Multipliable fun j : ℕ ↦ if j + 1 = n then (1 : ℂ) else (1 - w / (2 : ℂ) ^ (j + 1)) := by
  have hrew : (fun j : ℕ ↦ if j + 1 = n then (1 : ℂ) else (1 - w / (2 : ℂ) ^ (j + 1))) =
      fun j ↦ 1 + (if j + 1 = n then (0 : ℂ) else -(w / (2 : ℂ) ^ (j + 1))) := by
    ext j
    split_ifs <;> ring
  rw [hrew]
  refine multipliable_one_add_of_summable <|
    (summable_inv_two_pow_succ.mul_left ‖w‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  split_ifs
  · rw [norm_zero]; positivity
  · exact (norm_dyadic_term w j).le

/-- The factors of `dyadicProd w` are multipliable for every `w : ℂ`. -/
theorem multipliable_dyadicProd_factor (w : ℂ) :
    Multipliable fun j : ℕ ↦ (1 - w / (2 : ℂ) ^ (j + 1)) := by
  simpa using multipliable_dyadicProdOmit_factor 0 w

/-- The infinite product defining `dyadicProdOmit n` converges uniformly on every closed ball
`Metric.closedBall 0 R`. -/
theorem hasProdUniformlyOn_dyadicProdOmit (n : ℕ) (R : ℝ) :
    HasProdUniformlyOn
      (fun (j : ℕ) (w : ℂ) ↦ if j + 1 = n then (1 : ℂ) else (1 - w / (2 : ℂ) ^ (j + 1)))
      (dyadicProdOmit n) (closedBall 0 R) := by
  have hsum : Summable fun j : ℕ ↦ max R 0 * ((2 : ℝ) ^ (j + 1))⁻¹ :=
    summable_inv_two_pow_succ.mul_left (max R 0)
  have h := hsum.hasProdUniformlyOn_nat_one_add
    (f := fun (j : ℕ) (w : ℂ) ↦ if j + 1 = n then (0 : ℂ) else -(w / (2 : ℂ) ^ (j + 1)))
    (isCompact_closedBall (0 : ℂ) R)
    (Eventually.of_forall fun j w hw ↦ by
      split_ifs
      · rw [norm_zero]; positivity
      · rw [norm_dyadic_term]
        exact mul_le_mul_of_nonneg_right
          ((mem_closedBall_zero_iff.mp hw).trans (le_max_left R 0)) (by positivity))
    (fun j ↦ by
      split_ifs
      · exact continuousOn_const
      · fun_prop)
  have hpt : ∀ j w, 1 + (if j + 1 = n then (0 : ℂ) else -(w / (2 : ℂ) ^ (j + 1))) =
      if j + 1 = n then (1 : ℂ) else (1 - w / (2 : ℂ) ^ (j + 1)) := fun j w ↦ by
    split_ifs <;> ring
  have h1 : (fun (j : ℕ) (w : ℂ) ↦
        1 + if j + 1 = n then (0 : ℂ) else -(w / (2 : ℂ) ^ (j + 1))) =
      fun j w ↦ if j + 1 = n then (1 : ℂ) else (1 - w / (2 : ℂ) ^ (j + 1)) :=
    funext fun j ↦ funext (hpt j)
  have h2 : (fun w : ℂ ↦ ∏' j : ℕ,
        (1 + if j + 1 = n then (0 : ℂ) else -(w / (2 : ℂ) ^ (j + 1)))) = dyadicProdOmit n := by
    ext w
    rw [dyadicProdOmit_def]
    exact tprod_congr fun j ↦ hpt j w
  rwa [h1, h2] at h

/-- The infinite product defining `dyadicProd` converges uniformly on every closed ball
`Metric.closedBall 0 R`. -/
theorem hasProdUniformlyOn_dyadicProd (R : ℝ) :
    HasProdUniformlyOn (fun (j : ℕ) (w : ℂ) ↦ 1 - w / (2 : ℂ) ^ (j + 1))
      dyadicProd (closedBall 0 R) := by
  have h := hasProdUniformlyOn_dyadicProdOmit 0 R
  have hfun : dyadicProdOmit 0 = dyadicProd := funext dyadicProdOmit_zero
  simpa [hfun] using h

/-- The finite partial products of `dyadicProd` converge uniformly to `dyadicProd` on every
closed ball `Metric.closedBall 0 R`. -/
theorem tendstoUniformlyOn_dyadicProd_closedBall (R : ℝ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) ↦ ∏ j ∈ Finset.range N, (1 - w / (2 : ℂ) ^ (j + 1)))
      dyadicProd atTop (closedBall 0 R) :=
  (hasProdUniformlyOn_dyadicProd R).tendstoUniformlyOn_finsetRange

/-- The finite partial products of `dyadicProdOmit n` converge uniformly to `dyadicProdOmit n`
on every closed ball `Metric.closedBall 0 R`. -/
theorem tendstoUniformlyOn_dyadicProdOmit_closedBall (n : ℕ) (R : ℝ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) ↦
        ∏ j ∈ Finset.range N, if j + 1 = n then (1 : ℂ) else (1 - w / (2 : ℂ) ^ (j + 1)))
      (dyadicProdOmit n) atTop (closedBall 0 R) :=
  (hasProdUniformlyOn_dyadicProdOmit n R).tendstoUniformlyOn_finsetRange

/-- `dyadicProdOmit n` is an entire holomorphic function on `ℂ` for every `n : ℕ`. -/
theorem differentiable_dyadicProdOmit (n : ℕ) : Differentiable ℂ (dyadicProdOmit n) := by
  intro w
  let R : ℝ := ‖w‖ + 1
  have hU : DifferentiableOn ℂ (dyadicProdOmit n) (ball 0 R) := by
    refine ((tendstoUniformlyOn_dyadicProdOmit_closedBall n R).mono
      ball_subset_closedBall).differentiableOn (Eventually.of_forall fun N ↦ ?_) isOpen_ball
    refine (Differentiable.fun_finsetProd fun j _ ↦ ?_).differentiableOn
    split_ifs
    · exact differentiable_const _
    · fun_prop
  exact hU.differentiableAt (isOpen_ball.mem_nhds (by simp [R]))

/-- `dyadicProd` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_dyadicProd : Differentiable ℂ dyadicProd := by
  have hfun : dyadicProd = dyadicProdOmit 0 := (funext dyadicProdOmit_zero).symm
  rw [hfun]
  exact differentiable_dyadicProdOmit 0

/-- For `1 ≤ n`, factoring out the `n`-th term yields `Q(w) = (1 - w / 2^n) * Q_n(w)`. -/
theorem dyadicProd_eq_mul_dyadicProdOmit {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    dyadicProd w = (1 - w / (2 : ℂ) ^ n) * dyadicProdOmit n w := by
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hupd : Function.update (fun j : ℕ ↦ 1 - w / (2 : ℂ) ^ (j + 1)) (n - 1) 1 =
      fun j ↦ if j + 1 = n then (1 : ℂ) else (1 - w / (2 : ℂ) ^ (j + 1)) := by
    ext j
    by_cases hj : j = n - 1
    · subst hj; simp [h1]
    · have h2 : j + 1 ≠ n := by omega
      simp [hj, h2]
  have hmult : Multipliable
      (Function.update (fun j : ℕ ↦ 1 - w / (2 : ℂ) ^ (j + 1)) (n - 1) 1) :=
    hupd.symm ▸ multipliable_dyadicProdOmit_factor n w
  rw [dyadicProd_def, dyadicProdOmit_def, hmult.tprod_eq_mul_tprod_ite' (n - 1), h1]
  congr 1
  refine tprod_congr fun j ↦ ?_
  by_cases hj : j = n - 1
  · subst hj; simp [h1]
  · have h2 : j + 1 ≠ n := by omega
    simp [hj, h2]

/-- `dyadicProd` vanishes at `2^n` for every `n ≥ 1`. -/
theorem dyadicProd_two_pow {n : ℕ} (hn : 1 ≤ n) : dyadicProd ((2 : ℂ) ^ n) = 0 := by
  rw [dyadicProd_eq_mul_dyadicProdOmit hn, div_self (pow_ne_zero n two_ne_zero), sub_self, zero_mul]

/-- `dyadicProdOmit n` does not vanish at `2^n` for any `n : ℕ`. -/
theorem dyadicProdOmit_two_pow_ne_zero (n : ℕ) :
    dyadicProdOmit n ((2 : ℂ) ^ n) ≠ 0 := by
  rw [dyadicProdOmit_def]
  have hrew : (fun j : ℕ ↦ if j + 1 = n then (1 : ℂ) else 1 - (2 : ℂ) ^ n / (2 : ℂ) ^ (j + 1)) =
      fun j ↦ 1 + (if j + 1 = n then (0 : ℂ) else -((2 : ℂ) ^ n / (2 : ℂ) ^ (j + 1))) := by
    ext j; split_ifs <;> ring
  rw [hrew]
  refine tprod_one_add_ne_zero_of_summable (fun j ↦ ?_) ?_
  · split_ifs with h
    · norm_num
    · rw [← sub_eq_add_neg, sub_ne_zero]
      intro heq
      have hdiv : (2 : ℂ) ^ n = (2 : ℂ) ^ (j + 1) :=
        ((div_eq_iff (pow_ne_zero _ two_ne_zero)).mp heq.symm).trans (one_mul _)
      have hnorm : (2 : ℝ) ^ n = (2 : ℝ) ^ (j + 1) := by
        simpa only [norm_pow, Complex.norm_ofNat] using congr_arg norm hdiv
      exact h ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hnorm).symm
  · refine (summable_inv_two_pow_succ.mul_left ‖(2 : ℂ) ^ n‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    split_ifs
    · rw [norm_zero]; positivity
    · exact (norm_dyadic_term ((2 : ℂ) ^ n) j).le

/-- `dyadicProdOmit n` vanishes at `2^m` whenever `1 ≤ m` and `m ≠ n`. -/
theorem dyadicProdOmit_two_pow_eq_zero_of_ne {m n : ℕ} (hm : 1 ≤ m) (hne : m ≠ n) :
    dyadicProdOmit n ((2 : ℂ) ^ m) = 0 := by
  rw [dyadicProdOmit_def]
  refine tprod_of_exists_eq_zero ⟨m - 1, ?_⟩
  rw [Nat.sub_add_cancel hm, ite_eq_right hne, div_self (pow_ne_zero m two_ne_zero), sub_self]

/-- Exact derivative of `dyadicProd` at `2^n` for `1 ≤ n`. -/
theorem hasDerivAt_dyadicProd_two_pow {n : ℕ} (hn : 1 ≤ n) :
    HasDerivAt dyadicProd (-((2 : ℂ) ^ n)⁻¹ * dyadicProdOmit n ((2 : ℂ) ^ n)) ((2 : ℂ) ^ n) := by
  have hfun : dyadicProd = fun w ↦ (1 - w / (2 : ℂ) ^ n) * dyadicProdOmit n w :=
    funext (dyadicProd_eq_mul_dyadicProdOmit hn)
  rw [hfun]
  have hdiv : HasDerivAt (fun w : ℂ ↦ w / (2 : ℂ) ^ n) (1 / (2 : ℂ) ^ n) ((2 : ℂ) ^ n) :=
    (hasDerivAt_id' ((2 : ℂ) ^ n)).div_const ((2 : ℂ) ^ n)
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w / (2 : ℂ) ^ n) (-((2 : ℂ) ^ n)⁻¹) ((2 : ℂ) ^ n) := by
    simpa only [zero_sub, one_div] using (hasDerivAt_const ((2 : ℂ) ^ n) (1 : ℂ)).fun_sub hdiv
  have hmul := h1.fun_mul (differentiable_dyadicProdOmit n ((2 : ℂ) ^ n)).hasDerivAt
  rwa [div_self (pow_ne_zero n two_ne_zero), sub_self, zero_mul, add_zero] at hmul

/-- Exact formula for `deriv dyadicProd (2^n)` when `1 ≤ n`. -/
theorem deriv_dyadicProd_two_pow {n : ℕ} (hn : 1 ≤ n) :
    deriv dyadicProd ((2 : ℂ) ^ n) = -((2 : ℂ) ^ n)⁻¹ * dyadicProdOmit n ((2 : ℂ) ^ n) :=
  (hasDerivAt_dyadicProd_two_pow hn).deriv

/-- `deriv dyadicProd (2^n) ≠ 0` for every `n ≥ 1`. -/
theorem deriv_dyadicProd_two_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    deriv dyadicProd ((2 : ℂ) ^ n) ≠ 0 := by
  rw [deriv_dyadicProd_two_pow hn]
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero n two_ne_zero)))
    (dyadicProdOmit_two_pow_ne_zero n)

/-! ### Sharpness of the `w`-multiplier `1 + Q'(2^n)` -/

/-- The positive real dyadic tail constant `P_∞ = ∏_{m=1}^∞ (1 - 2^{-m})`. -/
noncomputable def dyadicTailConst : ℝ :=
  ∏' m : ℕ, (1 - ((2 : ℝ) ^ (m + 1))⁻¹)

/-- Defining formula for `dyadicTailConst`. -/
theorem dyadicTailConst_def :
    dyadicTailConst = ∏' m : ℕ, (1 - ((2 : ℝ) ^ (m + 1))⁻¹) := by rfl

private lemma multipliable_dyadicTailConst_shift (k : ℕ) :
    Multipliable fun m : ℕ ↦ (1 - ((2 : ℝ) ^ (m + k + 1))⁻¹) := by
  refine multipliable_one_sub_of_summable ?_
  have h : (fun m : ℕ ↦ ‖((2 : ℝ) ^ (m + k + 1))⁻¹‖) =
      fun m ↦ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (m + 1))⁻¹ := by
    ext m
    rw [Real.norm_of_nonneg (by positivity), show m + k + 1 = k + (m + 1) by omega,
      pow_add, mul_inv]
  rw [h]
  exact summable_inv_two_pow_succ.mul_left _

private lemma dyadicTailConst_eq_three_eighths_mul :
    dyadicTailConst = (3 / 8 : ℝ) * ∏' m : ℕ, (1 - ((2 : ℝ) ^ (m + 2 + 1))⁻¹) := by
  have hsplit := ((multipliable_dyadicTailConst_shift 2).hasProd.prod_range_mul
    (f := fun m : ℕ ↦ 1 - ((2 : ℝ) ^ (m + 1))⁻¹)).tprod_eq
  rw [dyadicTailConst_def, hsplit]
  have hhead : ∏ m ∈ Finset.range 2, (1 - ((2 : ℝ) ^ (m + 1))⁻¹) = 3 / 8 := by
    norm_num [Finset.prod_range_succ]
  rw [hhead]

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x t)
    have ht0 : 0 ≤ ∑ i ∈ t, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    exact (show 1 - (a x + ∑ i ∈ t, a i) ≤ (1 - a x) * (1 - ∑ i ∈ t, a i) by nlinarith).trans
      (mul_le_mul_of_nonneg_left hih (by linarith))

/-- Lower bound `1 / 4 ≤ dyadicTailConst` (in fact `9 / 32 ≤ dyadicTailConst`). -/
theorem one_fourth_le_dyadicTailConst : (1 / 4 : ℝ) ≤ dyadicTailConst := by
  rw [dyadicTailConst_eq_three_eighths_mul]
  have htail : (3 / 4 : ℝ) ≤ ∏' m : ℕ, (1 - ((2 : ℝ) ^ (m + 2 + 1))⁻¹) := by
    refine ge_of_tendsto (multipliable_dyadicTailConst_shift 2).tendsto_prod_tprod_nat
      (Eventually.of_forall fun N ↦ ?_)
    have hweier := one_sub_sum_le_prod_one_sub (Finset.range N)
      (a := fun m : ℕ ↦ ((2 : ℝ) ^ (m + 2 + 1))⁻¹) (fun _ _ ↦ by positivity)
      (fun _ _ ↦ (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num)))
    have hsum_le : ∑ m ∈ Finset.range N, ((2 : ℝ) ^ (m + 2 + 1))⁻¹ ≤ 1 / 4 := by
      have hrew : (fun m : ℕ ↦ ((2 : ℝ) ^ (m + 2 + 1))⁻¹) =
          fun m ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ m := by
        ext m
        rw [show m + 2 + 1 = 3 + m by omega, pow_add, mul_inv, one_div, one_div, inv_pow]
        norm_num
      rw [hrew, ← Finset.mul_sum]
      linarith [sum_range_half_pow_le_two N]
    linarith
  linarith

/-- Upper bound `dyadicTailConst ≤ 3 / 8`. -/
theorem dyadicTailConst_le_three_eighths : dyadicTailConst ≤ (3 / 8 : ℝ) := by
  rw [dyadicTailConst_eq_three_eighths_mul]
  have htail : ∏' m : ℕ, (1 - ((2 : ℝ) ^ (m + 2 + 1))⁻¹) ≤ 1 := by
    refine le_of_tendsto (multipliable_dyadicTailConst_shift 2).tendsto_prod_tprod_nat
      (Eventually.of_forall fun N ↦ Finset.prod_le_one₀ (fun m _ ↦ ?_) (fun m _ ↦ ?_))
    · have : ((2 : ℝ) ^ (m + 2 + 1))⁻¹ ≤ 1 :=
        (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))
      linarith
    · have : 0 ≤ ((2 : ℝ) ^ (m + 2 + 1))⁻¹ := by positivity
      linarith
  linarith

/-- Exact real expression for `deriv dyadicProd (2^n)` when `1 ≤ n`. -/
theorem deriv_dyadicProd_two_pow_eq_ofReal {n : ℕ} (hn : 1 ≤ n) :
    deriv dyadicProd ((2 : ℂ) ^ n) =
      ((((-1 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ *
        (∏ m ∈ Finset.Ico 1 n, ((2 : ℝ) ^ m - 1)) * dyadicTailConst) : ℝ) : ℂ) := by
  rw [deriv_dyadicProd_two_pow hn, dyadicProdOmit_def]
  set f : ℕ → ℂ := fun j ↦
    if j + 1 = n then (1 : ℂ) else (1 - (2 : ℂ) ^ n / (2 : ℂ) ^ (j + 1))
  have htail_eq : (fun m : ℕ ↦ f (m + n)) = fun m : ℕ ↦ ((1 - ((2 : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) := by
    ext m
    have hne : m + n + 1 ≠ n := by omega
    simp only [f, ite_eq_right hne, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    congr 1
    rw [show m + n + 1 = n + (m + 1) by omega, pow_add,
      div_mul_eq_div_div, div_self (pow_ne_zero n two_ne_zero), one_div]
  have htail_hasProd : HasProd (fun m : ℕ ↦ f (m + n)) (dyadicTailConst : ℂ) := by
    rw [htail_eq]
    have h0 : HasProd (fun m : ℕ ↦ 1 - ((2 : ℝ) ^ (m + 1))⁻¹) dyadicTailConst := by
      simpa [dyadicTailConst_def] using (multipliable_dyadicTailConst_shift 0).hasProd
    exact h0.map Complex.ofRealHom Complex.continuous_ofReal
  rw [htail_hasProd.prod_range_mul.tprod_eq]
  have hhead : ∏ j ∈ Finset.range n, f j =
      ((((-1 : ℝ) ^ (n - 1) * ∏ m ∈ Finset.Ico 1 n, ((2 : ℝ) ^ m - 1)) : ℝ) : ℂ) := by
    have hrange : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      rw [← Finset.range_add_one, Nat.sub_add_cancel hn]
    rw [hrange, Finset.prod_insert Finset.notMem_range_self]
    have hlast : f (n - 1) = 1 := by simp [f, Nat.sub_add_cancel hn]
    rw [hlast, one_mul]
    have hfactors : ∏ j ∈ Finset.range (n - 1), f j =
        ∏ j ∈ Finset.range (n - 1), ((-1 : ℂ) * ((2 : ℂ) ^ (n - (j + 1)) - 1)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjlt : j < n - 1 := Finset.mem_range.mp hj
      have hne : j + 1 ≠ n := by omega
      have hpow : (2 : ℂ) ^ n / (2 : ℂ) ^ (j + 1) = (2 : ℂ) ^ (n - (j + 1)) := by
        conv_lhs => rw [show n = (j + 1) + (n - (j + 1)) by omega, pow_add]
        rw [mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]
      simp only [f, ite_eq_right hne, hpow]; ring
    rw [hfactors, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hbij : ∏ j ∈ Finset.range (n - 1), ((2 : ℂ) ^ (n - (j + 1)) - 1) =
        ∏ m ∈ Finset.Ico 1 n, ((2 : ℂ) ^ m - 1) := by
      refine Finset.prod_nbij (fun j ↦ n - (j + 1))
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
        (fun a ha b hb hab ↦ by
          rw [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab; omega)
        (fun m hm ↦ by
          rw [Finset.mem_coe, Finset.mem_Ico] at hm
          exact ⟨n - 1 - m, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]; push_cast; rfl
  rw [hhead]; push_cast
  have hsign : -(((-1 : ℂ) ^ (n - 1))) = (-1 : ℂ) ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    ring
  calc
    -((2 : ℂ) ^ n)⁻¹ *
        ((-1 : ℂ) ^ (n - 1) * (∏ m ∈ Finset.Ico 1 n, ((2 : ℂ) ^ m - 1)) * (dyadicTailConst : ℂ))
      = (-((-1 : ℂ) ^ (n - 1))) * ((2 : ℂ) ^ n)⁻¹ *
          (∏ m ∈ Finset.Ico 1 n, ((2 : ℂ) ^ m - 1)) * (dyadicTailConst : ℂ) := by ring
    _ = (-1 : ℂ) ^ n * ((2 : ℂ) ^ n)⁻¹ *
          (∏ m ∈ Finset.Ico 1 n, ((2 : ℂ) ^ m - 1)) * (dyadicTailConst : ℂ) := by rw [hsign]

private lemma dyadic_coeff_ge_of_five_le :
    ∀ n : ℕ, 5 ≤ n →
      (315 / 32 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ * ∏ m ∈ Finset.Ico 1 n, ((2 : ℝ) ^ m - 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hIco : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
    rw [hIco]; norm_num
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k), pow_succ, mul_inv]
    have h2k : (32 : ℝ) ≤ (2 : ℝ) ^ k :=
      (by norm_num : (32 : ℝ) = (2 : ℝ) ^ 5).le.trans (pow_le_pow_right₀ (by norm_num) hk)
    have hnonneg : 0 ≤ ((2 : ℝ) ^ k)⁻¹ * ∏ m ∈ Finset.Ico 1 k, ((2 : ℝ) ^ m - 1) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun m _ ↦ by
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)])
    calc
      (315 / 32 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ * ∏ m ∈ Finset.Ico 1 k, ((2 : ℝ) ^ m - 1) := ih
      _ ≤ (((2 : ℝ) ^ k - 1) / 2) *
            (((2 : ℝ) ^ k)⁻¹ * ∏ m ∈ Finset.Ico 1 k, ((2 : ℝ) ^ m - 1)) :=
          le_mul_of_one_le_left hnonneg (by linarith)
      _ = ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ)⁻¹ *
            ((∏ m ∈ Finset.Ico 1 k, ((2 : ℝ) ^ m - 1)) * ((2 : ℝ) ^ k - 1)) := by ring

/-- For every `n ≥ 1`, the multiplier `1 + Q'(2^n)` never lies on the unit circle. -/
theorem norm_one_add_deriv_dyadicProd_two_pow_ne_one {n : ℕ} (hn : 1 ≤ n) :
    ‖1 + deriv dyadicProd ((2 : ℂ) ^ n)‖ ≠ 1 := by
  rw [deriv_dyadicProd_two_pow_eq_ofReal hn]
  set r : ℝ := (-1 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ *
    (∏ m ∈ Finset.Ico 1 n, ((2 : ℝ) ^ m - 1)) * dyadicTailConst
  have hnorm : ‖(1 : ℂ) + (r : ℂ)‖ = |1 + r| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hP_lo : (1 / 4 : ℝ) ≤ dyadicTailConst := one_fourth_le_dyadicTailConst
  have hP_hi : dyadicTailConst ≤ 3 / 8 := dyadicTailConst_le_three_eighths
  by_cases h5 : 5 ≤ n
  · have hcoeff := dyadic_coeff_ge_of_five_le n h5
    have habs_r : 2 < |r| := by
      have h1 : |r| = (((2 : ℝ) ^ n)⁻¹ * ∏ m ∈ Finset.Ico 1 n, ((2 : ℝ) ^ m - 1)) *
          dyadicTailConst := by
        simp only [r, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹),
          abs_of_nonneg (by linarith : 0 ≤ dyadicTailConst)]
        rw [abs_of_nonneg (Finset.prod_nonneg fun m _ ↦ by
          linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)])]
      rw [h1]; nlinarith
    refine ne_of_gt ?_
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr] at habs_r; rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_neg hr] at habs_r; rw [abs_of_neg (by linarith)]; linarith
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hr : r = -(1 / 2) * dyadicTailConst := by simp [r]
      rw [hr, abs_of_pos (by linarith)]; linarith
    · have hIco : Finset.Ico 1 2 = {1} := by decide
      have hr : r = (1 / 4) * dyadicTailConst := by
        simp only [r, hIco, Finset.prod_singleton]; norm_num
      rw [hr, abs_of_pos (by linarith)]; linarith
    · have hIco : Finset.Ico 1 3 = {1, 2} := by decide
      have hr : r = -(3 / 8) * dyadicTailConst := by simp only [r, hIco]; norm_num
      rw [hr, abs_of_pos (by linarith)]; linarith
    · have hIco : Finset.Ico 1 4 = {1, 2, 3} := by decide
      have hr : r = (21 / 16) * dyadicTailConst := by simp only [r, hIco]; norm_num
      rw [hr, abs_of_pos (by linarith)]; linarith

/-- For every `n ≥ 1` and every `p ≥ 1`, `(1 + Q'(2^n))^p ≠ 1`. -/
theorem one_add_deriv_dyadicProd_two_pow_pow_ne_one {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (1 + deriv dyadicProd ((2 : ℂ) ^ n)) ^ p ≠ 1 := by
  intro heq
  have hnorm : ‖1 + deriv dyadicProd ((2 : ℂ) ^ n)‖ ^ p = (1 : ℝ) ^ p := by
    simpa only [norm_pow, norm_one, one_pow] using congr_arg norm heq
  exact norm_one_add_deriv_dyadicProd_two_pow_ne_one hn
    ((pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : p ≠ 0)).mp hnorm)

/-- **Counterexample to the missing exponent in the iterated second-coordinate derivative.**
For `f₂(w) = Q(w) + w` at the fixed point `w = 2^1`, the chain rule yields
`deriv (f₂^[2]) 2 = (1 + Q'(2))^2`, which differs from `1 + Q'(2)`. -/
theorem deriv_iterate_two_dyadicProd_add_id_ne_one_add_deriv :
    let f₂ : ℂ → ℂ := fun w ↦ dyadicProd w + w
    deriv (f₂^[2]) ((2 : ℂ) ^ 1) = (1 + deriv dyadicProd ((2 : ℂ) ^ 1)) ^ 2 ∧
      deriv (f₂^[2]) ((2 : ℂ) ^ 1) ≠ 1 + deriv dyadicProd ((2 : ℂ) ^ 1) := by
  intro f₂
  have hf₂_fix : f₂ ((2 : ℂ) ^ 1) = (2 : ℂ) ^ 1 := by
    dsimp only [f₂]
    rw [dyadicProd_two_pow (le_refl 1), zero_add]
  have hhd : HasDerivAt f₂ (1 + deriv dyadicProd ((2 : ℂ) ^ 1)) ((2 : ℂ) ^ 1) := by
    have h1 : HasDerivAt (fun w ↦ dyadicProd w + w)
        (deriv dyadicProd ((2 : ℂ) ^ 1) + 1) ((2 : ℂ) ^ 1) :=
      ((differentiable_dyadicProd ((2 : ℂ) ^ 1)).hasDerivAt).fun_add
        (hasDerivAt_id ((2 : ℂ) ^ 1))
    rwa [add_comm] at h1
  have hhd_at : HasDerivAt f₂ (1 + deriv dyadicProd ((2 : ℂ) ^ 1)) (f₂ ((2 : ℂ) ^ 1)) := by
    rwa [hf₂_fix]
  have hcomp : HasDerivAt (f₂^[2]) ((1 + deriv dyadicProd ((2 : ℂ) ^ 1)) ^ 2) ((2 : ℂ) ^ 1) := by
    have hfun : f₂^[2] = fun w ↦ f₂ (f₂ w) := funext fun _ ↦ rfl
    rw [hfun, sq]
    exact hhd_at.comp ((2 : ℂ) ^ 1) hhd
  have hderiv : deriv (f₂^[2]) ((2 : ℂ) ^ 1) = (1 + deriv dyadicProd ((2 : ℂ) ^ 1)) ^ 2 :=
    hcomp.deriv
  refine ⟨hderiv, ?_⟩
  rw [hderiv]
  intro heq
  have h0 : (1 + deriv dyadicProd ((2 : ℂ) ^ 1)) * deriv dyadicProd ((2 : ℂ) ^ 1) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.1 h0 with h1 | h2
  · rw [deriv_dyadicProd_two_pow_eq_ofReal (le_refl 1)] at h1
    have hre : (1 : ℝ) + -(1 / 2) * dyadicTailConst = 0 := by
      have := congrArg Complex.re h1
      simpa using this
    linarith [dyadicTailConst_le_three_eighths]
  · exact deriv_dyadicProd_two_pow_ne_zero (le_refl 1) h2

/-! ### Uniform zero-order growth bounds for `Q` and `Q_n` -/

private lemma sum_range_sub_mul (k : ℕ) (x L : ℝ) :
    ∑ j ∈ Finset.range k, (x - (j : ℝ) * L) =
      (k : ℝ) * x - (k : ℝ) * ((k : ℝ) - 1) / 2 * L := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma exists_pow_two_le_lt {y : ℝ} (hy : 1 ≤ y) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ y ∧ y < (2 : ℝ) ^ (k + 1) := by
  classical
  have hex : ∃ n : ℕ, y < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt y
    exact ⟨n, hn.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)⟩
  let m := Nat.find hex
  have hm : y < (2 : ℝ) ^ m := Nat.find_spec hex
  have hm0 : 0 < m := by
    by_contra h0
    have hm' : m = 0 := by omega
    rw [hm', pow_zero] at hm; linarith
  exact ⟨m - 1, le_of_not_gt (Nat.find_min hex (by omega)), by rwa [Nat.sub_add_cancel hm0]⟩

private lemma prod_one_add_div_two_pow_le {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + r / (2 : ℝ) ^ (j + 1)) ≤
      Real.exp ((Real.log (r + 1)) ^ 2 + 3) := by
  obtain ⟨k, hk_le, hk_lt⟩ := exists_pow_two_le_lt (show 1 ≤ r + 1 by linarith)
  set x : ℝ := Real.log (r + 1)
  set L : ℝ := Real.log 2
  have hL_gt : (2 / 3 : ℝ) < L := by linarith [Real.log_two_gt_d9]
  have hL_pos : 0 < L := by linarith
  have ht_le : (k : ℝ) * L ≤ x := by
    have := Real.log_le_log (by positivity) hk_le; rwa [Real.log_pow] at this
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range N) (fun j ↦ j < k)]
  have hhead : ∏ j ∈ (Finset.range N).filter (· < k), (1 + r / (2 : ℝ) ^ (j + 1)) ≤
      Real.exp (x ^ 2 + 1 / 4) := by
    calc
      ∏ j ∈ (Finset.range N).filter (· < k), (1 + r / (2 : ℝ) ^ (j + 1))
        ≤ ∏ j ∈ (Finset.range N).filter (· < k), Real.exp (x - (j : ℝ) * L) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
          have hpow_le : (2 : ℝ) ^ (j + 1) ≤ r + 1 :=
            (pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hj).2).trans hk_le
          have h1 : 1 ≤ (r + 1) / (2 : ℝ) ^ (j + 1) := (one_le_div (by positivity)).mpr hpow_le
          have h2 : r / (2 : ℝ) ^ (j + 1) ≤ (r + 1) / (2 : ℝ) ^ (j + 1) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hexp : Real.exp (x - (j : ℝ) * L) = (r + 1) / (2 : ℝ) ^ j := by
            rw [Real.exp_sub, Real.exp_log (by linarith), Real.exp_nat_mul,
              Real.exp_log (by norm_num)]
          rw [hexp]
          calc
            1 + r / (2 : ℝ) ^ (j + 1)
              ≤ (r + 1) / (2 : ℝ) ^ (j + 1) + (r + 1) / (2 : ℝ) ^ (j + 1) := add_le_add h1 h2
            _ = (r + 1) / (2 : ℝ) ^ j := by rw [pow_succ']; ring
      _ = Real.exp (∑ j ∈ (Finset.range N).filter (· < k), (x - (j : ℝ) * L)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ j ∈ Finset.range k, (x - (j : ℝ) * L)) := by
          refine Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) fun j hj _ ↦ ?_)
          have hle : (j : ℝ) * L ≤ (k : ℝ) * L :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hj).le) hL_pos.le
          linarith
      _ ≤ Real.exp (x ^ 2 + 1 / 4) := by
          refine Real.exp_le_exp.mpr ?_
          rw [sum_range_sub_mul]
          set t : ℝ := (k : ℝ) * L
          have hid : (k : ℝ) * x - (k : ℝ) * ((k : ℝ) - 1) / 2 * L =
              (t * x - t ^ 2 / 2) / L + t / 2 := by
            simp only [t]; field_simp [hL_pos.ne']; ring
          rw [hid]
          have hsq : t * x - t ^ 2 / 2 ≤ x ^ 2 / 2 := by nlinarith [sq_nonneg (x - t)]
          have hdiv : (t * x - t ^ 2 / 2) / L ≤ (3 / 4 : ℝ) * x ^ 2 := by
            calc
              (t * x - t ^ 2 / 2) / L ≤ (x ^ 2 / 2) / L :=
                div_le_div_of_nonneg_right hsq hL_pos.le
              _ ≤ (x ^ 2 / 2) / (2 / 3) :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) hL_gt.le
              _ = (3 / 4 : ℝ) * x ^ 2 := by ring
          have hlin : t / 2 ≤ (1 / 4 : ℝ) * x ^ 2 + 1 / 4 := by nlinarith [sq_nonneg (x - 1)]
          linarith
  have htail : ∏ j ∈ (Finset.range N).filter (fun j ↦ ¬ j < k), (1 + r / (2 : ℝ) ^ (j + 1)) ≤
      Real.exp 2 := by
    calc
      ∏ j ∈ (Finset.range N).filter (fun j ↦ ¬ j < k), (1 + r / (2 : ℝ) ^ (j + 1))
        ≤ ∏ j ∈ (Finset.range N).filter (fun j ↦ ¬ j < k), Real.exp (r / (2 : ℝ) ^ (j + 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ by
            rw [add_comm]; exact Real.add_one_le_exp _
      _ = Real.exp (∑ j ∈ (Finset.range N).filter (fun j ↦ ¬ j < k), r / (2 : ℝ) ^ (j + 1)) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp 2 := by
          refine Real.exp_le_exp.mpr ?_
          have hinj : ∑ j ∈ (Finset.range N).filter (fun j ↦ ¬ j < k), r / (2 : ℝ) ^ (j + 1) =
              ∑ m ∈ ((Finset.range N).filter (fun j ↦ ¬ j < k)).image (· - k),
                r / (2 : ℝ) ^ (m + k + 1) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Nat.sub_add_cancel (not_lt.mp (Finset.mem_filter.mp hj).2)]
            · intro a ha b hb hab
              have ha' : k ≤ a := not_lt.mp (Finset.mem_filter.mp ha).2
              have hb' : k ≤ b := not_lt.mp (Finset.mem_filter.mp hb).2
              dsimp only at hab; omega
          have hsum_le : ∑ j ∈ (Finset.range N).filter (fun j ↦ ¬ j < k), r / (2 : ℝ) ^ (j + 1) ≤
              ∑ m ∈ Finset.range N, r / (2 : ℝ) ^ (m + k + 1) := by
            rw [hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            exact Finset.mem_range.mpr (by omega)
          have htail_bound : ∑ m ∈ Finset.range N, r / (2 : ℝ) ^ (m + k + 1) ≤ 2 := by
            have hrew : (fun m : ℕ ↦ r / (2 : ℝ) ^ (m + k + 1)) =
                fun m ↦ (r / (2 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) ^ m := by
              ext m
              rw [show m + k + 1 = (k + 1) + m by omega, pow_add, one_div, inv_pow]; ring
            rw [hrew, ← Finset.mul_sum]
            have hr_div : r / (2 : ℝ) ^ (k + 1) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith)
            calc
              (r / (2 : ℝ) ^ (k + 1)) * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m
                ≤ 1 * 2 := mul_le_mul hr_div (sum_range_half_pow_le_two N)
                  (Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_one
              _ = 2 := one_mul 2
          exact hsum_le.trans htail_bound
  calc
    (∏ j ∈ (Finset.range N).filter (· < k), (1 + r / (2 : ℝ) ^ (j + 1))) *
        (∏ j ∈ (Finset.range N).filter (fun j ↦ ¬ j < k), (1 + r / (2 : ℝ) ^ (j + 1)))
      ≤ Real.exp (x ^ 2 + 1 / 4) * Real.exp 2 :=
        mul_le_mul hhead htail (Finset.prod_nonneg fun _ _ ↦ by positivity) (Real.exp_nonneg _)
    _ = Real.exp (x ^ 2 + 9 / 4) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (x ^ 2 + 3) := Real.exp_le_exp.mpr (by linarith)

/-- Global uniform growth bound for `dyadicProdOmit n`, independent of `n`. -/
theorem norm_dyadicProdOmit_le (n : ℕ) (w : ℂ) :
    ‖dyadicProdOmit n w‖ ≤ Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + 3) := by
  have htend := (multipliable_dyadicProdOmit_factor n w).tendsto_prod_tprod_nat.norm
  rw [← dyadicProdOmit_def] at htend
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_).trans
    (prod_one_add_div_two_pow_le (norm_nonneg w) N)
  split_ifs
  · rw [norm_one]; linarith [show 0 ≤ ‖w‖ / (2 : ℝ) ^ (j + 1) by positivity]
  · calc
      ‖1 - w / (2 : ℂ) ^ (j + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖w / (2 : ℂ) ^ (j + 1)‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ / (2 : ℝ) ^ (j + 1) := by rw [norm_one, norm_div, norm_pow, Complex.norm_ofNat]

/-- Global uniform growth bound for `dyadicProd`. -/
theorem norm_dyadicProd_le (w : ℂ) :
    ‖dyadicProd w‖ ≤ Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + 3) := by
  simpa only [dyadicProdOmit_zero] using norm_dyadicProdOmit_le 0 w

/-! ### Enlarged rate sequence and symmetrized polynomials `P_{p, m}` -/

/-- Enlarged multiplicity sequence ensuring `m n ≤ enlargedRate p m n`, `1 ≤ enlargedRate p m n`,
and strictly increasing polynomial degrees `enlargedRate p m n * p n` whenever `∀ n, 1 ≤ p n`. -/
def enlargedRate (p m : ℕ → ℕ) : ℕ → ℕ
  | 0 => max (m 0) 1
  | n + 1 => max (m (n + 1)) (enlargedRate p m n * p n + 1)

@[simp, grind =]
theorem enlargedRate_zero (p m : ℕ → ℕ) : enlargedRate p m 0 = max (m 0) 1 := by rfl

@[simp, grind =]
theorem enlargedRate_succ (p m : ℕ → ℕ) (n : ℕ) :
    enlargedRate p m (n + 1) = max (m (n + 1)) (enlargedRate p m n * p n + 1) := by rfl

/-- The enlarged rate dominates the target rate pointwise. -/
theorem le_enlargedRate (p m : ℕ → ℕ) (n : ℕ) : m n ≤ enlargedRate p m n := by
  cases n with
  | zero => exact le_max_left _ _
  | succ n => exact le_max_left _ _

/-- The enlarged rate is at least `1` everywhere. -/
theorem one_le_enlargedRate (p m : ℕ → ℕ) (n : ℕ) : 1 ≤ enlargedRate p m n := by
  cases n with
  | zero => exact le_max_right _ _
  | succ n => exact (Nat.le_add_left 1 _).trans (le_max_right _ _)

/-- The polynomial degrees `enlargedRate p m n * p n` are strictly increasing when
`∀ n, 1 ≤ p n`. -/
theorem strictMono_enlargedRate_mul {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) :
    StrictMono fun n ↦ enlargedRate p m n * p n := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  exact lt_of_lt_of_le (Nat.lt_of_succ_le (le_max_right _ _))
    (Nat.le_mul_of_pos_right _ (hp (n + 1)))

/-- Lower bound `n + 1 ≤ enlargedRate p m n * p n` when `∀ n, 1 ≤ p n`. -/
theorem succ_le_enlargedRate_mul {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (n : ℕ) :
    n + 1 ≤ enlargedRate p m n * p n := by
  induction n with
  | zero => exact Nat.mul_le_mul (one_le_enlargedRate p m 0) (hp 0)
  | succ n ih =>
    have hlt : enlargedRate p m n * p n < enlargedRate p m (n + 1) * p (n + 1) :=
      strictMono_enlargedRate_mul (m := m) hp (Nat.lt_succ_self n)
    omega

/-- Lower bound `n ≤ enlargedRate p m n * p n` when `∀ n, 1 ≤ p n`. -/
theorem le_enlargedRate_mul {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (n : ℕ) :
    n ≤ enlargedRate p m n * p n :=
  (Nat.le_succ n).trans (succ_le_enlargedRate_mul hp n)

/-- The rotationally symmetric polynomial `P_{p, m}(z) = ∏_{j=1}^m (z^p - j^{-p})`. -/
noncomputable def symmPoly (p m : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 m, (z ^ p - ((j : ℂ)⁻¹) ^ p)

/-- Defining formula for `symmPoly`. -/
theorem symmPoly_def (p m : ℕ) (z : ℂ) :
    symmPoly p m z = ∏ j ∈ Finset.Icc 1 m, (z ^ p - ((j : ℂ)⁻¹) ^ p) := by rfl

/-- Factored form of `symmPoly` over all roots `e^{2πiℓ/p} / j` when `1 ≤ p`. -/
theorem symmPoly_eq_prod_roots {p : ℕ} (hp : 1 ≤ p) (m : ℕ) (z : ℂ) :
    symmPoly p m z =
      ∏ j ∈ Finset.Icc 1 m, ∏ l ∈ Finset.range p,
        (z - Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ)) := by
  have : NeZero p := ⟨by omega⟩
  rw [symmPoly_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (by omega)
  rw [hζ.pow_sub_pow_eq_prod_sub_mul z ((j : ℂ)⁻¹) (by omega)]
  refine (Finset.prod_nbij (fun l : ℕ ↦ ζ ^ l) (fun l _ ↦ ?_) (fun a ha b hb hab ↦ ?_)
    (fun μ hμ ↦ ?_) (fun l _ ↦ ?_)).symm
  · rw [Polynomial.mem_nthRootsFinset (by omega : 0 < p), ← pow_mul, mul_comm, pow_mul,
      hζ.pow_eq_one, one_pow]
  · exact hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  · rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by omega : 0 < p)] at hμ
    obtain ⟨l, hlt, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact ⟨l, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl⟩
  · congr 1
    rw [div_eq_mul_inv]
    congr 1
    rw [← Complex.exp_nat_mul]
    congr 1
    ring

/-- `symmPoly p m` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_symmPoly (p m : ℕ) : Differentiable ℂ (symmPoly p m) := by
  rw [show symmPoly p m = fun z ↦ ∏ j ∈ Finset.Icc 1 m, (z ^ p - ((j : ℂ)⁻¹) ^ p) from
    funext (symmPoly_def p m)]
  exact Differentiable.fun_finsetProd fun _ _ ↦ by fun_prop

private lemma exp_rot_pow (p l : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) ^ p = 1 := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [← Complex.exp_nat_mul]
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hmul : (p : ℂ) * (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) =
        (l : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hp']
    rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- `symmPoly p m` vanishes at `e^{2πiℓ/p} / j` for all `1 ≤ j ≤ m` and all `ℓ : ℕ`. -/
theorem symmPoly_root {p m j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (l : ℕ) :
    symmPoly p m (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) / (j : ℂ)) = 0 := by
  rw [symmPoly_def]
  refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hj1, hjm⟩) ?_
  rw [div_eq_mul_inv, mul_pow, exp_rot_pow, one_mul, sub_self]

/-- `symmPoly p m` is invariant under rotation by `e^{2πiℓ/p}`. -/
theorem symmPoly_rot_invariant (p m l : ℕ) (z : ℂ) :
    symmPoly p m (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) * z) =
      symmPoly p m z := by
  simp only [symmPoly_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_pow, exp_rot_pow, one_mul]

/-- The derivative of `symmPoly p m` is rotationally equivariant:
`P'_{p, m}(e^{2πiℓ/p} z) = e^{-2πiℓ/p} P'_{p, m}(z)`. -/
theorem deriv_symmPoly_rot_equivariant (p m l : ℕ) (z : ℂ) :
    deriv (symmPoly p m) (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ)) * z) =
      Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ))) *
        deriv (symmPoly p m) z := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p : ℂ))
  have h2 : HasDerivAt (fun w : ℂ ↦ ω * w) ω z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul ω
  have hcomp : HasDerivAt (fun w ↦ symmPoly p m (ω * w))
      (deriv (symmPoly p m) (ω * z) * ω) z :=
    (differentiable_symmPoly p m (ω * z)).hasDerivAt.comp z h2
  rw [show (fun w ↦ symmPoly p m (ω * w)) = symmPoly p m from
    funext (symmPoly_rot_invariant p m l)] at hcomp
  rw [Complex.exp_neg, ← hcomp.deriv.symm, mul_comm _ ω,
    inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

/-- The derivative of `symmPoly p m` does not vanish at `1 / j` for `1 ≤ p` and `1 ≤ j ≤ m`. -/
theorem deriv_symmPoly_inv_nat_ne_zero {p m j : ℕ} (hp : 1 ≤ p) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    deriv (symmPoly p m) ((j : ℂ)⁻¹) ≠ 0 := by
  have hjmem : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hj1, hjm⟩
  have hfun : symmPoly p m = fun z ↦
      (z ^ p - ((j : ℂ)⁻¹) ^ p) *
        ∏ k ∈ (Finset.Icc 1 m).erase j, (z ^ p - ((k : ℂ)⁻¹) ^ p) :=
    funext fun z ↦ by rw [symmPoly_def, ← Finset.mul_prod_erase _ _ hjmem]
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ p - ((j : ℂ)⁻¹) ^ p)
      ((p : ℂ) * ((j : ℂ)⁻¹) ^ (p - 1)) ((j : ℂ)⁻¹) := by
    simpa only [sub_zero] using (hasDerivAt_pow p ((j : ℂ)⁻¹)).sub_const (((j : ℂ)⁻¹) ^ p)
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∏ k ∈ (Finset.Icc 1 m).erase j, (z ^ p - ((k : ℂ)⁻¹) ^ p)) ((j : ℂ)⁻¹) :=
    (Differentiable.fun_finsetProd fun _ _ ↦ by fun_prop) _
  have hmul := h1.fun_mul h2.hasDerivAt
  rw [sub_self, zero_mul, add_zero] at hmul
  rw [hfun, hmul.deriv]
  refine mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))))
    (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  rw [sub_ne_zero]
  intro heq
  have hnorm : ((j : ℝ)⁻¹) ^ p = ((k : ℝ)⁻¹) ^ p := by
    simpa only [norm_pow, norm_inv, Complex.norm_natCast] using congr_arg norm heq
  have hnat : (j : ℝ) = (k : ℝ) := inv_injective <|
    (pow_left_inj₀ (by positivity) (by positivity) (by omega : p ≠ 0)).mp hnorm
  exact hkj (Nat.cast_injective hnat).symm

/-- Polynomial growth bound `‖symmPoly p m z‖ ≤ (‖z‖ + 1) ^ (m * p)`. -/
theorem norm_symmPoly_le (p m : ℕ) (z : ℂ) :
    ‖symmPoly p m z‖ ≤ (‖z‖ + 1) ^ (m * p) := by
  rw [symmPoly_def, norm_prod]
  have hpow_add : ∀ q : ℕ, ‖z‖ ^ (q + 1) + 1 ≤ (‖z‖ + 1) ^ (q + 1) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ ‖z‖ (q + 1), pow_succ (‖z‖ + 1) (q + 1)]
      nlinarith [norm_nonneg z, pow_nonneg (norm_nonneg z) (q + 1)]
  have hfactor : ∀ j ∈ Finset.Icc 1 m, ‖z ^ p - ((j : ℂ)⁻¹) ^ p‖ ≤ (‖z‖ + 1) ^ p := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    cases p with
    | zero => simp
    | succ q =>
      have hinv_le : ‖((j : ℂ)⁻¹) ^ (q + 1)‖ ≤ 1 := by
        rw [norm_pow, norm_inv, Complex.norm_natCast]
        exact pow_le_one₀ (by positivity)
          ((inv_le_one₀ (by positivity : (0 : ℝ) < j)).mpr (by exact_mod_cast hj1))
      calc
        ‖z ^ (q + 1) - ((j : ℂ)⁻¹) ^ (q + 1)‖
          ≤ ‖z ^ (q + 1)‖ + ‖((j : ℂ)⁻¹) ^ (q + 1)‖ := norm_sub_le _ _
        _ ≤ ‖z‖ ^ (q + 1) + 1 := by rw [norm_pow]; linarith
        _ ≤ (‖z‖ + 1) ^ (q + 1) := hpow_add q
  calc
    ∏ j ∈ Finset.Icc 1 m, ‖z ^ p - ((j : ℂ)⁻¹) ^ p‖
      ≤ ∏ _j ∈ Finset.Icc 1 m, (‖z‖ + 1) ^ p :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfactor
    _ = ((‖z‖ + 1) ^ p) ^ (Finset.Icc 1 m).card := Finset.prod_const _
    _ = (‖z‖ + 1) ^ (m * p) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, mul_comm]

/-! ### Symmetrized Cornalba–Shiffman bivariate map `csMap` -/

/-- The first coordinate of the symmetrized Cornalba–Shiffman map,
`g₁(z, w) = ∑_{n=1}^∞ 2^{-(m̃_n p_n)^2} Q_n(w) P_{p_n, m̃_n}(z)`. -/
noncomputable def csFirst (p m : ℕ → ℕ) (z w : ℂ) : ℂ :=
  ∑' n : ℕ, ((2 : ℂ) ^ ((enlargedRate p m (n + 1) * p (n + 1)) ^ 2))⁻¹ *
    dyadicProdOmit (n + 1) w * symmPoly (p (n + 1)) (enlargedRate p m (n + 1)) z

/-- Defining formula for `csFirst`. -/
theorem csFirst_def (p m : ℕ → ℕ) (z w : ℂ) :
    csFirst p m z w =
      ∑' n : ℕ, ((2 : ℂ) ^ ((enlargedRate p m (n + 1) * p (n + 1)) ^ 2))⁻¹ *
        dyadicProdOmit (n + 1) w * symmPoly (p (n + 1)) (enlargedRate p m (n + 1)) z := by rfl

/-- The second coordinate of the symmetrized Cornalba–Shiffman map, `g₂(w) = Q(w)`. -/
noncomputable def csSecond (w : ℂ) : ℂ :=
  dyadicProd w

/-- Defining formula for `csSecond`. -/
theorem csSecond_def (w : ℂ) : csSecond w = dyadicProd w := by rfl

/-- The symmetrized Cornalba–Shiffman entire map `G : ℂ² → ℂ²`,
`G(z, w) = (g₁(z, w), g₂(w))`. -/
noncomputable def csMap (p m : ℕ → ℕ) :
    EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
  fun x ↦ WithLp.toLp 2 ![csFirst p m (x 0) (x 1), csSecond (x 1)]

/-- Defining formula for `csMap`. -/
theorem csMap_def (p m : ℕ → ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    csMap p m x = WithLp.toLp 2 ![csFirst p m (x 0) (x 1), csSecond (x 1)] := by rfl

@[simp, grind =]
theorem csMap_apply_zero (p m : ℕ → ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    csMap p m x 0 = csFirst p m (x 0) (x 1) := by rfl

@[simp, grind =]
theorem csMap_apply_one (p m : ℕ → ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    csMap p m x 1 = csSecond (x 1) := by rfl

private lemma sq_log_add_one_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (Real.log (a + 1)) ^ 2 ≤ (Real.log (b + 1)) ^ 2 :=
  sq_le_sq'
    (by linarith [Real.log_nonneg (show 1 ≤ a + 1 by linarith),
      Real.log_nonneg (show 1 ≤ b + 1 by linarith)])
    (Real.log_le_log (by linarith) (by linarith))

private lemma csFirst_term_norm_le {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (z w : ℂ) (n : ℕ) :
    ‖((2 : ℂ) ^ ((enlargedRate p m (n + 1) * p (n + 1)) ^ 2))⁻¹ *
        dyadicProdOmit (n + 1) w * symmPoly (p (n + 1)) (enlargedRate p m (n + 1)) z‖ ≤
      Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + (Real.log (‖z‖ + 1)) ^ 2 + 3) *
        (1 / 2 : ℝ) ^ n := by
  set d : ℕ := enlargedRate p m (n + 1) * p (n + 1)
  have hd_ge : n + 2 ≤ d := succ_le_enlargedRate_mul hp (n + 1)
  have hL2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hterm :
      ((2 : ℝ) ^ (d ^ 2))⁻¹ * (‖z‖ + 1) ^ d ≤
        Real.exp ((Real.log (‖z‖ + 1)) ^ 2) * (1 / 2 : ℝ) ^ n := by
    set L : ℝ := Real.log (‖z‖ + 1) / Real.log 2
    have hpow_z : (‖z‖ + 1) ^ d = Real.exp ((d : ℝ) * L * Real.log 2) := by
      calc
        (‖z‖ + 1) ^ d = (Real.exp (Real.log (‖z‖ + 1))) ^ d := by
          rw [Real.exp_log (by positivity)]
        _ = Real.exp ((d : ℝ) * Real.log (‖z‖ + 1)) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp ((d : ℝ) * L * Real.log 2) := by
            congr 1; simp only [L]; field_simp [hL2_pos.ne']
    have hpow_2 : ((2 : ℝ) ^ (d ^ 2))⁻¹ = Real.exp (-((d : ℝ) ^ 2 * Real.log 2)) := by
      rw [Real.exp_neg, ← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hpow_half : (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
      rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hpow_z, hpow_2, hpow_half, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : -(d : ℝ) ^ 2 + L * (d : ℝ) ≤ (1 / 2 : ℝ) * L ^ 2 - (1 / 2 : ℝ) * (d : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((d : ℝ) - L)]
    have h1 : (1 / 2 : ℝ) * L ^ 2 * Real.log 2 ≤ (Real.log (‖z‖ + 1)) ^ 2 := by
      rw [show (1 / 2 : ℝ) * L ^ 2 * Real.log 2 = (Real.log (‖z‖ + 1)) ^ 2 / (2 * Real.log 2) by
        simp only [L]; field_simp [hL2_pos.ne']]
      exact div_le_self (sq_nonneg _) (by linarith)
    have h2 : (2 : ℝ) * (n : ℝ) ≤ (d : ℝ) ^ 2 := by
      have hd_cast : (n : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hd_ge
      nlinarith
    have h3 : -((1 / 2 : ℝ) * (d : ℝ) ^ 2 * Real.log 2) ≤ -((n : ℝ) * Real.log 2) := by nlinarith
    calc
      -((d : ℝ) ^ 2 * Real.log 2) + (d : ℝ) * L * Real.log 2
        = (-(d : ℝ) ^ 2 + L * (d : ℝ)) * Real.log 2 := by ring
      _ ≤ ((1 / 2 : ℝ) * L ^ 2 - (1 / 2 : ℝ) * (d : ℝ) ^ 2) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hsq hL2_pos.le
      _ = (1 / 2 : ℝ) * L ^ 2 * Real.log 2 + (-((1 / 2 : ℝ) * (d : ℝ) ^ 2 * Real.log 2)) := by ring
      _ ≤ (Real.log (‖z‖ + 1)) ^ 2 + -((n : ℝ) * Real.log 2) := add_le_add h1 h3
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  calc
    ((2 : ℝ) ^ (d ^ 2))⁻¹ * ‖dyadicProdOmit (n + 1) w‖ *
        ‖symmPoly (p (n + 1)) (enlargedRate p m (n + 1)) z‖
      ≤ ((2 : ℝ) ^ (d ^ 2))⁻¹ * Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + 3) * (‖z‖ + 1) ^ d :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_dyadicProdOmit_le (n + 1) w) (by positivity))
          (norm_symmPoly_le _ _ z) (norm_nonneg _) (by positivity)
    _ = Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + 3) * (((2 : ℝ) ^ (d ^ 2))⁻¹ * (‖z‖ + 1) ^ d) := by
        ring
    _ ≤ Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + 3) *
          (Real.exp ((Real.log (‖z‖ + 1)) ^ 2) * (1 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hterm (Real.exp_nonneg _)
    _ = Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + (Real.log (‖z‖ + 1)) ^ 2 + 3) *
          (1 / 2 : ℝ) ^ n := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The series defining `csFirst p m z w` is summable for all `z, w : ℂ` when `∀ n, 1 ≤ p n`. -/
theorem summable_csFirst_term {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (z w : ℂ) :
    Summable fun n : ℕ ↦
      ((2 : ℂ) ^ ((enlargedRate p m (n + 1) * p (n + 1)) ^ 2))⁻¹ *
        dyadicProdOmit (n + 1) w * symmPoly (p (n + 1)) (enlargedRate p m (n + 1)) z :=
  Summable.of_norm <| (summable_geometric_two.mul_left _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (csFirst_term_norm_le hp z w)

/-- Pointwise growth bound on `csFirst p m z w`, independent of `p` and `m`. -/
theorem norm_csFirst_le {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (z w : ℂ) :
    ‖csFirst p m z w‖ ≤
      Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + (Real.log (‖z‖ + 1)) ^ 2 + 4) := by
  rw [csFirst_def]
  have hsum_norm := (summable_csFirst_term (m := m) hp z w).norm
  have htwo_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    ‖∑' n : ℕ, ((2 : ℂ) ^ ((enlargedRate p m (n + 1) * p (n + 1)) ^ 2))⁻¹ *
        dyadicProdOmit (n + 1) w * symmPoly (p (n + 1)) (enlargedRate p m (n + 1)) z‖
      ≤ ∑' n : ℕ, ‖((2 : ℂ) ^ ((enlargedRate p m (n + 1) * p (n + 1)) ^ 2))⁻¹ *
          dyadicProdOmit (n + 1) w * symmPoly (p (n + 1)) (enlargedRate p m (n + 1)) z‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + (Real.log (‖z‖ + 1)) ^ 2 + 3) *
          (1 / 2 : ℝ) ^ n :=
        hsum_norm.tsum_le_tsum (csFirst_term_norm_le hp z w) (summable_geometric_two.mul_left _)
    _ = Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + (Real.log (‖z‖ + 1)) ^ 2 + 3) * 2 := by
        rw [tsum_mul_left, tsum_geometric_two]
    _ ≤ Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + (Real.log (‖z‖ + 1)) ^ 2 + 3) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left htwo_le (Real.exp_nonneg _)
    _ = Real.exp ((Real.log (‖w‖ + 1)) ^ 2 + (Real.log (‖z‖ + 1)) ^ 2 + 4) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Uniform zero-order growth bound on `csMap p m` with absolute constants independent of `p`
and `m`: `‖csMap p m x‖ ≤ exp (2 * (log (‖x‖ + 1))^2 + 5)`. -/
theorem norm_csMap_le {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖csMap p m x‖ ≤ Real.exp (2 * (Real.log (‖x‖ + 1)) ^ 2 + 5) := by
  have hsq0 := sq_log_add_one_le (norm_nonneg (x 0)) (PiLp.norm_apply_le x 0)
  have hsq1 := sq_log_add_one_le (norm_nonneg (x 1)) (PiLp.norm_apply_le x 1)
  set E : ℝ := Real.exp (2 * (Real.log (‖x‖ + 1)) ^ 2 + 4)
  have hc0 : ‖csMap p m x 0‖ ≤ E := by
    rw [csMap_apply_zero]
    exact (norm_csFirst_le hp (x 0) (x 1)).trans (Real.exp_le_exp.mpr (by linarith))
  have hc1 : ‖csMap p m x 1‖ ≤ E := by
    rw [csMap_apply_one, csSecond_def]
    exact (norm_dyadicProd_le (x 1)).trans
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log (‖x‖ + 1))]))
  have hnorm_sq : ‖csMap p m x‖ ^ 2 ≤ (2 * E) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖csMap p m x 0‖ ^ 2 ≤ E ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (csMap p m x 0)]) hc0
    have h1 : ‖csMap p m x 1‖ ^ 2 ≤ E ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (csMap p m x 1)]) hc1
    nlinarith
  have htwo_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    ‖csMap p m x‖ ≤ 2 * E := by
      nlinarith [norm_nonneg (csMap p m x), Real.exp_pos (2 * (Real.log (‖x‖ + 1)) ^ 2 + 4)]
    _ ≤ Real.exp 1 * E := mul_le_mul_of_nonneg_right htwo_le (Real.exp_nonneg _)
    _ = Real.exp (2 * (Real.log (‖x‖ + 1)) ^ 2 + 5) := by
        simp only [E, ← Real.exp_add]; congr 1; ring

/-- Uniform zero-order growth bound `‖csMap p m x‖ ≤ exp (40 * (log (‖x‖ + 1))^2 + 5)` with
absolute constant `5 > 1` independent of `p` and `m`. -/
theorem norm_csMap_le_forty {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) (x : EuclideanSpace ℂ (Fin 2)) :
    ‖csMap p m x‖ ≤ Real.exp (40 * (Real.log (‖x‖ + 1)) ^ 2 + 5) :=
  (norm_csMap_le hp x).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log (‖x‖ + 1))]))

/-- The first coordinate `(z, w) ↦ csFirst p m z w` is jointly holomorphic on `ℂ²`. -/
theorem differentiable_csFirst {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) :
    Differentiable ℂ (fun x : EuclideanSpace ℂ (Fin 2) ↦ csFirst p m (x 0) (x 1)) := by
  intro x
  let R : ℝ := ‖x‖ + 1
  let f : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ := fun n y ↦
    ((2 : ℂ) ^ ((enlargedRate p m (n + 1) * p (n + 1)) ^ 2))⁻¹ *
      dyadicProdOmit (n + 1) (y 1) * symmPoly (p (n + 1)) (enlargedRate p m (n + 1)) (y 0)
  let M : ℝ := Real.exp (2 * (Real.log (R + 1)) ^ 2 + 3)
  have hbound : ∀ n (y : EuclideanSpace ℂ (Fin 2)), y ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) R →
      ‖f n y‖ ≤ M * (1 / 2 : ℝ) ^ n := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
    have hsq0 := sq_log_add_one_le (norm_nonneg (y 0)) ((PiLp.norm_apply_le y 0).trans hyR)
    have hsq1 := sq_log_add_one_le (norm_nonneg (y 1)) ((PiLp.norm_apply_le y 1).trans hyR)
    refine (csFirst_term_norm_le hp (y 0) (y 1) n).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hunif : TendstoUniformlyOn (fun (s : Finset ℕ) (y : EuclideanSpace ℂ (Fin 2)) ↦
      ∑ n ∈ s, f n y) (fun y ↦ ∑' n, f n y) atTop (ball 0 R) :=
    tendstoUniformlyOn_tsum (summable_geometric_two.mul_left M) hbound
  have hterm_diff : ∀ n, Differentiable ℂ (f n) := fun n ↦
    ((differentiable_const _).mul ((differentiable_dyadicProdOmit (n + 1)).comp
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1).differentiable)).mul
      ((differentiable_symmPoly (p (n + 1)) (enlargedRate p m (n + 1))).comp
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 0).differentiable)
  have hdiffOn :
      DifferentiableOn ℂ (fun y : EuclideanSpace ℂ (Fin 2) ↦ ∑' n, f n y) (ball 0 R) :=
    hunif.differentiableOn
      (Eventually.of_forall fun s ↦
        (Differentiable.fun_sum fun n _ ↦ hterm_diff n).differentiableOn)
      isOpen_ball
  exact hdiffOn.differentiableAt (isOpen_ball.mem_nhds (by simp [R]))

/-- The symmetrized Cornalba–Shiffman map `csMap p m` is entire holomorphic on `ℂ²`. -/
theorem differentiable_csMap {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) :
    Differentiable ℂ (csMap p m) := by
  rw [differentiable_piLp]
  intro i
  fin_cases i
  · exact differentiable_csFirst hp
  · exact differentiable_dyadicProd.comp (PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) 1).differentiable

/-! ### Evaluation and derivatives of `csMap` on the symmetric zero sets `Z_n` -/

/-- On the horizontal slice `w = 2^n` (`1 ≤ n`), the series defining `csFirst` collapses to its
single `n`-th term. -/
theorem csFirst_two_pow (p m : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    csFirst p m z ((2 : ℂ) ^ n) =
      ((2 : ℂ) ^ ((enlargedRate p m n * p n) ^ 2))⁻¹ *
        dyadicProdOmit n ((2 : ℂ) ^ n) *
        symmPoly (p n) (enlargedRate p m n) z := by
  rw [csFirst_def, tsum_eq_single (n - 1)]
  · rw [Nat.sub_add_cancel hn]
  · intro k hk
    rw [dyadicProdOmit_two_pow_eq_zero_of_ne hn (by omega : n ≠ k + 1), mul_zero, zero_mul]

/-- `csFirst` vanishes at every prescribed symmetric zero `(e^{2πiℓ/p_n} / j, 2^n)`. -/
theorem csFirst_root (p m : ℕ → ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjm : j ≤ m n)
    (l : ℕ) :
    csFirst p m
      (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ))
      ((2 : ℂ) ^ n) = 0 := by
  rw [csFirst_two_pow p m hn, symmPoly_root hj1 (hjm.trans (le_enlargedRate p m n)) l, mul_zero]

/-- `csSecond` vanishes at `2^n` for every `n ≥ 1`. -/
theorem csSecond_two_pow {n : ℕ} (hn : 1 ≤ n) : csSecond ((2 : ℂ) ^ n) = 0 :=
  dyadicProd_two_pow hn

/-- `csMap p m` vanishes at every prescribed symmetric zero `(e^{2πiℓ/p_n} / j, 2^n)`. -/
theorem csMap_root (p m : ℕ → ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjm : j ≤ m n) (l : ℕ) :
    csMap p m (WithLp.toLp 2
      ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ),
        (2 : ℂ) ^ n]) = 0 := by
  ext i
  fin_cases i
  · exact csFirst_root p m hn hj1 hjm l
  · exact csSecond_two_pow hn

/-- Exact formula for the `z`-derivative of `csFirst` on the slice `w = 2^n` (`1 ≤ n`). -/
theorem deriv_csFirst_z_two_pow (p m : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    deriv (fun ζ ↦ csFirst p m ζ ((2 : ℂ) ^ n)) z =
      ((2 : ℂ) ^ ((enlargedRate p m n * p n) ^ 2))⁻¹ *
        dyadicProdOmit n ((2 : ℂ) ^ n) *
        deriv (symmPoly (p n) (enlargedRate p m n)) z := by
  have hfun : (fun ζ ↦ csFirst p m ζ ((2 : ℂ) ^ n)) =
      fun ζ ↦ (((2 : ℂ) ^ ((enlargedRate p m n * p n) ^ 2))⁻¹ *
        dyadicProdOmit n ((2 : ℂ) ^ n)) * symmPoly (p n) (enlargedRate p m n) ζ :=
    funext (csFirst_two_pow p m hn)
  rw [hfun, deriv_const_mul _ (differentiable_symmPoly (p n) (enlargedRate p m n) z)]

/-- Rotational equivariance of the `z`-derivative of `csFirst` on the slice `w = 2^n`. -/
theorem deriv_csFirst_z_rot_equivariant (p m : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (l : ℕ) (z : ℂ) :
    deriv (fun ζ ↦ csFirst p m ζ ((2 : ℂ) ^ n))
        (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) * z) =
      Complex.exp (-(2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ))) *
        deriv (fun ζ ↦ csFirst p m ζ ((2 : ℂ) ^ n)) z := by
  rw [deriv_csFirst_z_two_pow p m hn, deriv_csFirst_z_two_pow p m hn,
    deriv_symmPoly_rot_equivariant]
  ring

/-- Nonvanishing of the `z`-derivative of `csFirst` at every prescribed symmetric zero
`(e^{2πiℓ/p_n} / j, 2^n)`. -/
theorem deriv_csFirst_z_ne_zero {p m : ℕ → ℕ} {n j : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p n)
    (hj1 : 1 ≤ j) (hjm : j ≤ m n) (l : ℕ) :
    deriv (fun ζ ↦ csFirst p m ζ ((2 : ℂ) ^ n))
      (Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ)) ≠ 0 := by
  rw [div_eq_mul_inv, deriv_csFirst_z_rot_equivariant p m hn, deriv_csFirst_z_two_pow p m hn]
  exact mul_ne_zero (Complex.exp_ne_zero _) <|
    mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ two_ne_zero))
      (dyadicProdOmit_two_pow_ne_zero n))
      (deriv_symmPoly_inv_nat_ne_zero hp hj1 (hjm.trans (le_enlargedRate p m n)))

private lemma hasDerivAt_toLp_zero (x : EuclideanSpace ℂ (Fin 2)) :
    HasDerivAt (fun z : ℂ ↦ WithLp.toLp 2 ![z, x 1]) (EuclideanSpace.single 0 1) (x 0) := by
  have h : (fun z : ℂ ↦ WithLp.toLp 2 ![z, x 1]) =
      fun z ↦ x + (z - x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
    ext z i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [h]
  simpa only [one_smul] using
    (((hasDerivAt_id' (x 0)).sub_const (x 0)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).const_add x

private lemma hasDerivAt_toLp_one (x : EuclideanSpace ℂ (Fin 2)) :
    HasDerivAt (fun w : ℂ ↦ WithLp.toLp 2 ![x 0, w]) (EuclideanSpace.single 1 1) (x 1) := by
  have h : (fun w : ℂ ↦ WithLp.toLp 2 ![x 0, w]) =
      fun w ↦ x + (w - x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
    ext w i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [h]
  simpa only [one_smul] using
    (((hasDerivAt_id' (x 1)).sub_const (x 1)).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))).const_add x

private lemma euclidean_fin2_decomp (v : EuclideanSpace ℂ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma fderiv_csMap_coord {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    (x v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (fderiv ℂ (csMap p m) x v) i = fderiv ℂ (fun y ↦ csMap p m y i) x v := by
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin 2) ↦ csMap p m y i)
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℂ) i).comp (fderiv ℂ (csMap p m) x)) x :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 (csMap p m x) i).comp x
      (differentiable_csMap hp x).hasFDerivAt
  exact (DFunLike.congr_fun hcomp.fderiv v).symm

/-- Explicit first coordinate of the Fréchet derivative `fderiv ℂ (csMap p m) x v`. -/
theorem fderiv_csMap_apply_zero {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    (x v : EuclideanSpace ℂ (Fin 2)) :
    (fderiv ℂ (csMap p m) x v) 0 =
      deriv (fun z ↦ csFirst p m z (x 1)) (x 0) * v 0 +
        deriv (fun w ↦ csFirst p m (x 0) w) (x 1) * v 1 := by
  have hF : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin 2) ↦ csFirst p m (y 0) (y 1))
      (fderiv ℂ (fun y : EuclideanSpace ℂ (Fin 2) ↦ csFirst p m (y 0) (y 1)) x) x :=
    (differentiable_csFirst hp x).hasFDerivAt
  have hpt : WithLp.toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  have hF' : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin 2) ↦ csFirst p m (y 0) (y 1))
      (fderiv ℂ (fun y : EuclideanSpace ℂ (Fin 2) ↦ csFirst p m (y 0) (y 1)) x)
      (WithLp.toLp 2 ![x 0, x 1]) := by rwa [hpt]
  have he0 : fderiv ℂ (fun y : EuclideanSpace ℂ (Fin 2) ↦ csFirst p m (y 0) (y 1)) x
      (EuclideanSpace.single 0 1) = deriv (fun z ↦ csFirst p m z (x 1)) (x 0) :=
    (hF'.comp_hasDerivAt (x 0) (hasDerivAt_toLp_zero x)).deriv.symm
  have he1 : fderiv ℂ (fun y : EuclideanSpace ℂ (Fin 2) ↦ csFirst p m (y 0) (y 1)) x
      (EuclideanSpace.single 1 1) = deriv (fun w ↦ csFirst p m (x 0) w) (x 1) :=
    (hF'.comp_hasDerivAt (x 1) (hasDerivAt_toLp_one x)).deriv.symm
  rw [fderiv_csMap_coord hp x v 0]
  have h0eq : (fun y : EuclideanSpace ℂ (Fin 2) ↦ csMap p m y 0) =
      fun y ↦ csFirst p m (y 0) (y 1) := funext (csMap_apply_zero p m)
  rw [h0eq]
  conv_lhs => rw [euclidean_fin2_decomp v]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he0, he1]
  ring

/-- Explicit second coordinate of the Fréchet derivative `fderiv ℂ (csMap p m) x v`, showing that
`fderiv ℂ (csMap p m) x` is upper triangular everywhere. -/
theorem fderiv_csMap_apply_one {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    (x v : EuclideanSpace ℂ (Fin 2)) :
    (fderiv ℂ (csMap p m) x v) 1 = deriv dyadicProd (x 1) * v 1 := by
  rw [fderiv_csMap_coord hp x v 1]
  have h1eq : (fun y : EuclideanSpace ℂ (Fin 2) ↦ csMap p m y 1) =
      dyadicProd ∘ (fun y : EuclideanSpace ℂ (Fin 2) ↦ y 1) :=
    funext fun y ↦ by rw [csMap_apply_one, csSecond_def, Function.comp_apply]
  rw [h1eq]
  have h2 := (differentiable_dyadicProd (x 1)).hasDerivAt.comp_hasFDerivAt x
    (PiLp.hasFDerivAt_apply (𝕜 := ℂ) 2 x 1)
  rw [h2.fderiv]
  simp

/-- On the first basis vector `e₀`, `fderiv ℂ (csMap p m) x e₀` has vanishing second coordinate
and first coordinate `∂_z g₁(x)`. -/
theorem fderiv_csMap_single_zero {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    (x : EuclideanSpace ℂ (Fin 2)) :
    fderiv ℂ (csMap p m) x (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 ![deriv (fun z ↦ csFirst p m z (x 1)) (x 0), 0] := by
  ext i
  fin_cases i
  · simp [fderiv_csMap_apply_zero hp, EuclideanSpace.single]
  · simp [fderiv_csMap_apply_one hp, EuclideanSpace.single]

/-- On the second basis vector `e₁`, the second coordinate of `fderiv ℂ (csMap p m) x e₁` is
`Q'(x 1)`. -/
theorem fderiv_csMap_single_one_apply_one {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n)
    (x : EuclideanSpace ℂ (Fin 2)) :
    (fderiv ℂ (csMap p m) x (EuclideanSpace.single 1 1)) 1 = deriv dyadicProd (x 1) := by
  simp [fderiv_csMap_apply_one hp, EuclideanSpace.single]

/-- At every prescribed symmetric zero `x₀ = (e^{2πiℓ/p_n} / j, 2^n)`, the Fréchet derivative
`fderiv ℂ (csMap p m) x₀` is upper triangular with nonzero diagonal entries and is therefore
bijective. -/
theorem fderiv_csMap_root_bijective {p m : ℕ → ℕ} (hp : ∀ n, 1 ≤ p n) {n j : ℕ}
    (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjm : j ≤ m n) (l : ℕ) :
    Function.Bijective (fderiv ℂ (csMap p m) (WithLp.toLp 2
      ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ),
        (2 : ℂ) ^ n])) := by
  set x₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2
    ![Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (p n : ℂ)) / (j : ℂ), (2 : ℂ) ^ n]
  set a : ℂ := deriv (fun z ↦ csFirst p m z (x₀ 1)) (x₀ 0)
  set b : ℂ := deriv (fun w ↦ csFirst p m (x₀ 0) w) (x₀ 1)
  set d : ℂ := deriv dyadicProd (x₀ 1)
  have ha : a ≠ 0 := deriv_csFirst_z_ne_zero hn (hp n) hj1 hjm l
  have hd : d ≠ 0 := deriv_dyadicProd_two_pow_ne_zero hn
  constructor
  · intro u v huv
    have h1 : d * u 1 = d * v 1 := by
      simpa only [fderiv_csMap_apply_one hp, d] using
        congr_arg (fun y : EuclideanSpace ℂ (Fin 2) ↦ y 1) huv
    have hu1 : u 1 = v 1 := mul_left_cancel₀ hd h1
    have h0 : a * u 0 + b * u 1 = a * v 0 + b * v 1 := by
      simpa only [fderiv_csMap_apply_zero hp, a, b] using
        congr_arg (fun y : EuclideanSpace ℂ (Fin 2) ↦ y 0) huv
    have hu0 : u 0 = v 0 := mul_left_cancel₀ ha (by rw [hu1] at h0; exact add_right_cancel h0)
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
  · intro y
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![a⁻¹ * (y 0 - b * (d⁻¹ * y 1)), d⁻¹ * y 1]
    refine ⟨v, ?_⟩
    ext i
    fin_cases i
    · change (fderiv ℂ (csMap p m) x₀ v) 0 = y 0
      rw [fderiv_csMap_apply_zero hp]
      change a * (a⁻¹ * (y 0 - b * (d⁻¹ * y 1))) + b * (d⁻¹ * y 1) = y 0
      rw [mul_inv_cancel_left₀ ha]
      ring
    · change (fderiv ℂ (csMap p m) x₀ v) 1 = y 1
      rw [fderiv_csMap_apply_one hp]
      change d * (d⁻¹ * y 1) = y 1
      exact mul_inv_cancel_left₀ hd (y 1)

end Papers.arxiv_2503_20034

end
