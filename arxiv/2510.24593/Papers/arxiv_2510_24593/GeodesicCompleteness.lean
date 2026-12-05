module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karen Habermann, Emmanuel Hartman,
   "Brownian motion on spaces of discrete regular curves", arXiv:2510.24593,
   https://arxiv.org/abs/2510.24593v1, DOI: https://doi.org/10.1214/26-ECP768. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_24593.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow

/-!
# Edge-Length Growth on Geodesic Balls and Geodesic Completeness

This module formalizes the discrete Sobolev–Poincaré oscillation estimates, exponential edge-length
and ambient diameter bounds on Riemannian geodesic balls, and the geodesic completeness threshold
for spaces of discrete regular curves in Habermann and Hartman, *Brownian motion on spaces of
discrete regular curves* (`arXiv:2510.24593v1`, DOI `10.1214/26-ECP768`). All declarations in this
module are proved under standard Lean axioms.

## Main declarations

- `sobolevWeight_smul_arcLengthDeriv_succ_of_odd`,
  `sobolevWeight_smul_arcLengthDeriv_succ_of_even`,
  `sum_sobolevWeight_smul_arcLengthDeriv_eq_zero`,
  `norm_sub_le_half_sum_norm_sub_cyclicNext`, `norm_arcLengthDeriv_one_le`, and
  `abs_derivWithin_log_edgeLength_le`: weighted discrete derivative identities, cycle two-arc
  oscillation inequality, discrete Sobolev–Poincaré estimate for $m \ge 2$, and logarithmic
  edge-length derivative bound along differentiable curves.
- `abs_log_edgeLength_div_le_on_geodesicBall`, `edgeLength_bounds_on_geodesicBall`, and
  `norm_sub_le_on_geodesicBall`: uniform exponential upper and lower edge-length bounds and
  ambient Euclidean displacement bounds on geodesic balls $B_{g^m}(v_0, r)$ for $m \ge 2$.
- `completeSpace_regularCurveManifold_of_two_le`,
  `not_completeSpace_regularCurveManifold_of_lt_two`, and
  `isGeodesicallyComplete_regularCurveManifold_iff`: metric and geodesic completeness of
  $(\mathbb{R}_*^{d \times n}, g^m)$ for $d \ge 2$ and $n \ge 3$ hold if and only if $m \ge 2$.
- `exists_counterexample_unrooted_keyEstimate`: genuine-carrier counterexample showing that the
  unnormalized display formula with $g_v^m(h, h)$ in place of $\sqrt{g_v^m(h, h)}$ fails for
  homothety curves of small initial speed.

## Source correspondence

Informal source: `main.tex` (`arXiv:2510.24593v1`):

- Theorem 1 (`\label{thm:geocomplete}`, lines 154–156):
  `completeSpace_regularCurveManifold_of_two_le`,
  `not_completeSpace_regularCurveManifold_of_lt_two`,
  `isGeodesicallyComplete_regularCurveManifold_iff`.
- Lemma 6 (`\label{lem:edge_growth}`, lines 229–264) and equation `(1)`
  (`\label{eq:keyestimate}`, lines 245–248): `norm_arcLengthDeriv_one_le`,
  `abs_derivWithin_log_edgeLength_le`, `abs_log_edgeLength_div_le_on_geodesicBall`,
  `edgeLength_bounds_on_geodesicBall`, `norm_sub_le_on_geodesicBall`.

## Formalization Notes

In `arXiv:2510.24593v1` (`main.tex`, lines 245–248), display
equation `(1)` inside the proof of Lemma 6
quotes Cerqueira–Hartman–Klassen–Bauer [5, Proof of Lemma 4.4] for a curve $v : [0, T) \to M$
with $\left.\frac{\mathrm{d}}{\mathrm{d}t} v(t)\right|_{t=0} = h$ as
$\left|\left.\frac{\mathrm{d}}{\mathrm{d}t} \log |e_i(v(t))|\right|_{t=0}\right| \le
2^{-(m-1)} g_v^m(h, h)$, omitting the square root on the quadratic form $g_v^m(h, h)$. Because
the left-hand side is $1$-homogeneous in $h$ whereas $g_v^m(h, h)$ is $2$-homogeneous, the
displayed inequality does not hold for general velocities
(`exists_counterexample_unrooted_keyEstimate`). Replacing $g_v^m(h, h)$ with the Riemannian norm
$\sqrt{g_v^m(h, h)}$ (`abs_derivWithin_log_edgeLength_le`) restores homogeneity and coincides with
$g_v^m(h, h)$ along unit-speed geodesics, so Lemma 6 and all
subsequent results hold verbatim as stated. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_24593

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

/-! ### 1. Discrete Sobolev–Poincaré & Cycle Oscillation Bounds -/

/-- Weighted forward-difference identity for odd-order discrete arc-length derivatives. -/
theorem sobolevWeight_smul_arcLengthDeriv_succ_of_odd {d n k : ℕ} (hk : Odd (k + 1))
    (v : DiscreteRegularCurves d n) (h : CurveAmbient d n) (i : Fin n) :
    sobolevWeight (k + 1) (v : CurveAmbient d n) i •
        arcLengthDeriv (k + 1) (v : CurveAmbient d n) h i =
      arcLengthDeriv k (v : CurveAmbient d n) h (cyclicNext i) -
        arcLengthDeriv k (v : CurveAmbient d n) h i := by
  rw [sobolevWeight_of_odd hk, arcLengthDeriv_succ_of_odd hk,
    smul_inv_smul₀ (edgeLength_pos v i).ne']

/-- Weighted backward-difference identity for even-order discrete arc-length derivatives. -/
theorem sobolevWeight_smul_arcLengthDeriv_succ_of_even {d n k : ℕ} (hk : Even (k + 1))
    (v : DiscreteRegularCurves d n) (h : CurveAmbient d n) (i : Fin n) :
    sobolevWeight (k + 1) (v : CurveAmbient d n) i •
        arcLengthDeriv (k + 1) (v : CurveAmbient d n) h i =
      arcLengthDeriv k (v : CurveAmbient d n) h i -
        arcLengthDeriv k (v : CurveAmbient d n) h (cyclicPrev i) := by
  rw [arcLengthDeriv_succ_of_even hk, ← sobolevWeight_of_even hk,
    smul_inv_smul₀ (sobolevWeight_pos (k + 1) v i).ne']

/-- Every discrete arc-length derivative of order $k \ge 1$ has zero quadrature-weighted sum. -/
theorem sum_sobolevWeight_smul_arcLengthDeriv_eq_zero {d n k : ℕ} (hk : 1 ≤ k)
    (v : DiscreteRegularCurves d n) (h : CurveAmbient d n) :
    (∑ i : Fin n,
        sobolevWeight k (v : CurveAmbient d n) i •
          arcLengthDeriv k (v : CurveAmbient d n) h i) = 0 := by
  rcases k with _ | k
  · omega
  · rcases Nat.even_or_odd (k + 1) with heven | hodd
    · simp_rw [sobolevWeight_smul_arcLengthDeriv_succ_of_even heven v h]
      rw [Finset.sum_sub_distrib, sum_comp_cyclicPrev, sub_self]
    · simp_rw [sobolevWeight_smul_arcLengthDeriv_succ_of_odd hodd v h]
      rw [Finset.sum_sub_distrib, sum_comp_cyclicNext, sub_self]

private def cyclicShift {n : ℕ} (a : Fin n) (r : ℕ) : Fin n :=
  ⟨(a.val + r) % n, Nat.mod_lt _ a.pos⟩

private theorem cyclicShift_zero {n : ℕ} (a : Fin n) : cyclicShift a 0 = a := by
  ext; simp [cyclicShift, Nat.mod_eq_of_lt a.isLt]

private theorem cyclicShift_self {n : ℕ} (a : Fin n) : cyclicShift a n = a := by
  ext; simp [cyclicShift, Nat.mod_eq_of_lt a.isLt]

private theorem cyclicShift_succ {n : ℕ} (a : Fin n) (r : ℕ) :
    cyclicShift a (r + 1) = cyclicNext (cyclicShift a r) := by
  ext
  simp [cyclicShift, val_cyclicNext, Nat.add_assoc, Nat.mod_add_mod]

private theorem cyclicShift_add {n : ℕ} (a : Fin n) (r s : ℕ) :
    cyclicShift a (r + s) = cyclicShift (cyclicShift a r) s := by
  ext
  simp [cyclicShift, ← Nat.add_assoc, Nat.mod_add_mod]

private theorem norm_sub_cyclicShift_le_sum_range {d n : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin n) (m : ℕ) :
    ‖w (cyclicShift a m) - w a‖ ≤
      ∑ r ∈ Finset.range m, ‖w (cyclicNext (cyclicShift a r)) - w (cyclicShift a r)‖ := by
  induction m with
  | zero => simp [cyclicShift_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, cyclicShift_succ]
    calc ‖w (cyclicNext (cyclicShift a m)) - w a‖
        = ‖(w (cyclicShift a m) - w a) +
            (w (cyclicNext (cyclicShift a m)) - w (cyclicShift a m))‖ := by abel_nf
      _ ≤ ‖w (cyclicShift a m) - w a‖ +
            ‖w (cyclicNext (cyclicShift a m)) - w (cyclicShift a m)‖ := norm_add_le _ _
      _ ≤ (∑ r ∈ Finset.range m, ‖w (cyclicNext (cyclicShift a r)) - w (cyclicShift a r)‖) +
            ‖w (cyclicNext (cyclicShift a m)) - w (cyclicShift a m)‖ := by gcongr

/-- Cycle two-arc oscillation bound on `Fin n`: the distance between any two vertex values is at
most half the total cyclic variation around the polygon. -/
theorem norm_sub_le_half_sum_norm_sub_cyclicNext {d n : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    ‖w i - w j‖ ≤ (1 / 2 : ℝ) * ∑ r : Fin n, ‖w (cyclicNext r) - w r‖ := by
  have hn : 0 < n := i.pos
  let m : ℕ := (i.val + n - j.val) % n
  have hmn : m ≤ n := le_of_lt (Nat.mod_lt _ hn)
  have hshift_m : cyclicShift j m = i := by
    ext
    dsimp only [cyclicShift, m]
    rw [Nat.add_mod_mod, show j.val + (i.val + n - j.val) = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hshift_nm : cyclicShift i (n - m) = j := by
    rw [← hshift_m, ← cyclicShift_add, Nat.add_sub_of_le hmn, cyclicShift_self]
  let f : ℕ → ℝ := fun r ↦ ‖w (cyclicNext (cyclicShift j r)) - w (cyclicShift j r)‖
  have harc1 : ‖w i - w j‖ ≤ ∑ r ∈ Finset.range m, f r := by
    simpa [f, hshift_m] using norm_sub_cyclicShift_le_sum_range w j m
  have harc2 : ‖w j - w i‖ ≤ ∑ s ∈ Finset.range (n - m), f (m + s) := by
    have h := norm_sub_cyclicShift_le_sum_range w i (n - m)
    rw [hshift_nm] at h
    refine h.trans_eq (Finset.sum_congr rfl fun s _ ↦ ?_)
    simp [f, cyclicShift_add, hshift_m]
  let e : Fin n ≃ Fin n :=
    { toFun := fun r ↦ cyclicShift j r.val
      invFun := fun x ↦ ⟨(x.val + n - j.val) % n, Nat.mod_lt _ hn⟩
      left_inv := fun r ↦ by
        ext
        dsimp only [cyclicShift]
        by_cases h : j.val + r.val < n
        · rw [Nat.mod_eq_of_lt h, show j.val + r.val + n - j.val = r.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        · have hge : j.val + r.val - n < n := by omega
          have hmod : (j.val + r.val) % n = j.val + r.val - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hge]
          rw [hmod, show j.val + r.val - n + n - j.val = r.val by omega,
            Nat.mod_eq_of_lt r.isLt]
      right_inv := fun x ↦ by
        ext
        dsimp only [cyclicShift]
        rw [Nat.add_mod_mod, show j.val + (x.val + n - j.val) = x.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt] }
  have htot : (∑ r ∈ Finset.range n, f r) = ∑ x : Fin n, ‖w (cyclicNext x) - w x‖ := by
    rw [← Fin.sum_univ_eq_sum_range f]
    exact Equiv.sum_comp e fun x ↦ ‖w (cyclicNext x) - w x‖
  have hsplit : (∑ r ∈ Finset.range m, f r) + (∑ s ∈ Finset.range (n - m), f (m + s)) =
      ∑ r ∈ Finset.range n, f r := by
    rw [← Finset.sum_range_add, Nat.add_sub_of_le hmn]
  have h2 : 2 * ‖w i - w j‖ ≤ ∑ x : Fin n, ‖w (cyclicNext x) - w x‖ := by
    calc 2 * ‖w i - w j‖
        = ‖w i - w j‖ + ‖w j - w i‖ := by rw [norm_sub_rev (w j) (w i)]; ring
      _ ≤ (∑ r ∈ Finset.range m, f r) + ∑ s ∈ Finset.range (n - m), f (m + s) :=
            add_le_add harc1 harc2
      _ = ∑ x : Fin n, ‖w (cyclicNext x) - w x‖ := hsplit.trans htot
  linarith

private theorem norm_arcLengthDeriv_le_half_sum_succ {d n k : ℕ} (hk : 1 ≤ k)
    (v : DiscreteRegularCurves d n) (h : CurveAmbient d n) (i : Fin n) :
    ‖arcLengthDeriv k (v : CurveAmbient d n) h i‖ ≤
      (1 / 2 : ℝ) * ∑ r : Fin n,
        sobolevWeight (k + 1) (v : CurveAmbient d n) r *
          ‖arcLengthDeriv (k + 1) (v : CurveAmbient d n) h r‖ := by
  let vc : CurveAmbient d n := v
  let w : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ arcLengthDeriv k vc h j
  have hL : 0 < curveLength vc := curveLength_pos_of_fin i v
  have hmean : (∑ j : Fin n, sobolevWeight k vc j • w j) = 0 :=
    sum_sobolevWeight_smul_arcLengthDeriv_eq_zero hk v h
  have hid : curveLength vc • w i = ∑ j : Fin n, sobolevWeight k vc j • (w i - w j) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_sobolevWeight, hmean,
      sub_zero]
  have hvar : (∑ r : Fin n, ‖w (cyclicNext r) - w r‖) =
      ∑ r : Fin n, sobolevWeight (k + 1) vc r * ‖arcLengthDeriv (k + 1) vc h r‖ := by
    rcases Nat.even_or_odd (k + 1) with heven | hodd
    · have hstep : ∀ r : Fin n,
          ‖w (cyclicNext r) - w r‖ =
            sobolevWeight (k + 1) vc (cyclicNext r) *
              ‖arcLengthDeriv (k + 1) vc h (cyclicNext r)‖ := fun r ↦ by
        have heq := sobolevWeight_smul_arcLengthDeriv_succ_of_even heven v h (cyclicNext r)
        rw [cyclicPrev_cyclicNext] at heq
        dsimp only [w, vc]
        rw [← heq, norm_smul, Real.norm_of_nonneg (sobolevWeight_nonneg _ _ _)]
      simp_rw [hstep]
      exact sum_comp_cyclicNext fun r ↦ sobolevWeight (k + 1) vc r * ‖arcLengthDeriv (k + 1) vc h r‖
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have heq := sobolevWeight_smul_arcLengthDeriv_succ_of_odd hodd v h r
      dsimp only [w, vc]
      rw [← heq, norm_smul, Real.norm_of_nonneg (sobolevWeight_nonneg _ _ _)]
  have hbound : curveLength vc * ‖w i‖ ≤
      curveLength vc * ((1 / 2 : ℝ) * ∑ r : Fin n,
        sobolevWeight (k + 1) vc r * ‖arcLengthDeriv (k + 1) vc h r‖) := by
    calc curveLength vc * ‖w i‖
        = ‖curveLength vc • w i‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
      _ = ‖∑ j : Fin n, sobolevWeight k vc j • (w i - w j)‖ := by rw [hid]
      _ ≤ ∑ j : Fin n, ‖sobolevWeight k vc j • (w i - w j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, sobolevWeight k vc j * ‖w i - w j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (sobolevWeight_nonneg _ _ _)]
      _ ≤ ∑ j : Fin n, sobolevWeight k vc j *
            ((1 / 2 : ℝ) * ∑ r : Fin n,
              sobolevWeight (k + 1) vc r * ‖arcLengthDeriv (k + 1) vc h r‖) := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
              (sobolevWeight_nonneg _ _ _)
            rw [← hvar]
            exact norm_sub_le_half_sum_norm_sub_cyclicNext w i j
      _ = curveLength vc * ((1 / 2 : ℝ) * ∑ r : Fin n,
            sobolevWeight (k + 1) vc r * ‖arcLengthDeriv (k + 1) vc h r‖) := by
            rw [← Finset.sum_mul, sum_sobolevWeight]
  exact le_of_mul_le_mul_left hbound hL

private theorem norm_arcLengthDeriv_one_le_weighted_sum {d n m : ℕ} (hm : 2 ≤ m)
    (v : DiscreteRegularCurves d n) (h : CurveAmbient d n) (i : Fin n) :
    ‖arcLengthDeriv 1 (v : CurveAmbient d n) h i‖ ≤
      (1 / (2 : ℝ) ^ (m - 1)) * curveLength (v : CurveAmbient d n) ^ (m - 2) *
        ∑ r : Fin n,
          sobolevWeight m (v : CurveAmbient d n) r *
            ‖arcLengthDeriv m (v : CurveAmbient d n) h r‖ := by
  induction m, hm using Nat.le_induction with
  | base =>
    simpa using norm_arcLengthDeriv_le_half_sum_succ le_rfl v h i
  | succ m hm ih =>
    let vc : CurveAmbient d n := v
    let S : ℝ := ∑ s : Fin n, sobolevWeight (m + 1) vc s * ‖arcLengthDeriv (m + 1) vc h s‖
    have hstep : (∑ r : Fin n, sobolevWeight m vc r * ‖arcLengthDeriv m vc h r‖) ≤
        curveLength vc * ((1 / 2 : ℝ) * S) := by
      calc (∑ r : Fin n, sobolevWeight m vc r * ‖arcLengthDeriv m vc h r‖)
          ≤ ∑ r : Fin n, sobolevWeight m vc r * ((1 / 2 : ℝ) * S) := by
              refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_
                (sobolevWeight_nonneg _ _ _)
              exact norm_arcLengthDeriv_le_half_sum_succ (by omega) v h r
        _ = curveLength vc * ((1 / 2 : ℝ) * S) := by rw [← Finset.sum_mul, sum_sobolevWeight]
    have hpow1 : (m + 1) - 1 = (m - 1) + 1 := by omega
    have hpow2 : (m + 1) - 2 = (m - 2) + 1 := by omega
    calc ‖arcLengthDeriv 1 vc h i‖
        ≤ (1 / (2 : ℝ) ^ (m - 1)) * curveLength vc ^ (m - 2) *
            ∑ r : Fin n, sobolevWeight m vc r * ‖arcLengthDeriv m vc h r‖ := ih
      _ ≤ (1 / (2 : ℝ) ^ (m - 1)) * curveLength vc ^ (m - 2) *
            (curveLength vc * ((1 / 2 : ℝ) * S)) := by
          refine mul_le_mul_of_nonneg_left hstep ?_
          exact mul_nonneg (by positivity) (pow_nonneg (curveLength_nonneg vc) _)
      _ = (1 / (2 : ℝ) ^ ((m + 1) - 1)) * curveLength vc ^ ((m + 1) - 2) * S := by
          rw [hpow1, hpow2, pow_succ, pow_succ]
          ring

/-- Discrete Sobolev–Poincaré inequality: for $m \ge 2$, the supremum norm of the first discrete
arc-length derivative $\mathrm{D}_s^1 h$ is bounded by $2^{-(m-1)} \sqrt{g_v^m(h, h)}$. -/
theorem norm_arcLengthDeriv_one_le {d n m : ℕ} (hm : 2 ≤ m)
    (v : DiscreteRegularCurves d n) (h : CurveAmbient d n) (i : Fin n) :
    ‖arcLengthDeriv 1 (v : CurveAmbient d n) h i‖ ≤
      (1 / (2 : ℝ) ^ (m - 1)) *
        Real.sqrt (sobolevForm m (v : CurveAmbient d n) h h) := by
  let vc : CurveAmbient d n := v
  have hL : 0 < curveLength vc := curveLength_pos_of_fin i v
  let S : ℝ := ∑ r : Fin n, sobolevWeight m vc r * ‖arcLengthDeriv m vc h r‖
  have hcs : S ^ 2 ≤ curveLength vc *
      ∑ r : Fin n, sobolevWeight m vc r * ‖arcLengthDeriv m vc h r‖ ^ 2 := by
    have hrewrite : S = ∑ r : Fin n, Real.sqrt (sobolevWeight m vc r) *
        (Real.sqrt (sobolevWeight m vc r) * ‖arcLengthDeriv m vc h r‖) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (sobolevWeight_nonneg _ _ _)]
    rw [hrewrite]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun r ↦ Real.sqrt (sobolevWeight m vc r))
      (fun r ↦ Real.sqrt (sobolevWeight m vc r) * ‖arcLengthDeriv m vc h r‖)).trans_eq ?_
    congr 1
    · simp_rw [Real.sq_sqrt (sobolevWeight_nonneg _ _ _), sum_sobolevWeight]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (sobolevWeight_nonneg _ _ _)]
  have hzpow : curveLength vc ^ (2 * m - 3) =
      (curveLength vc ^ ((3 : ℤ) - 2 * (m : ℤ)))⁻¹ := by
    rw [← zpow_neg, ← zpow_natCast]
    congr 1
    omega
  have hpow_eq :
      (curveLength vc ^ (m - 2)) ^ 2 * curveLength vc = curveLength vc ^ (2 * m - 3) := by
    rw [← pow_mul, ← pow_succ, show (m - 2) * 2 + 1 = 2 * m - 3 by omega]
  have hsq : (curveLength vc ^ (m - 2) * S) ^ 2 ≤ sobolevForm m vc h h := by
    calc (curveLength vc ^ (m - 2) * S) ^ 2
        = (curveLength vc ^ (m - 2)) ^ 2 * S ^ 2 := mul_pow _ _ 2
      _ ≤ (curveLength vc ^ (m - 2)) ^ 2 *
            (curveLength vc * ∑ r : Fin n,
              sobolevWeight m vc r * ‖arcLengthDeriv m vc h r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = curveLength vc ^ (2 * m - 3) *
            ∑ r : Fin n, sobolevWeight m vc r * ‖arcLengthDeriv m vc h r‖ ^ 2 := by
          rw [← mul_assoc, hpow_eq]
      _ = ∑ r : Fin n,
            ‖arcLengthDeriv m vc h r‖ ^ 2 /
              curveLength vc ^ ((3 : ℤ) - 2 * (m : ℤ)) * sobolevWeight m vc r := by
          rw [hzpow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
      _ ≤ sobolevForm m vc h h := by
          rw [sobolevForm_apply]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          have hl2 : 0 ≤ ‖h r‖ ^ 2 / curveLength vc ^ 3 *
              ((edgeLength vc r + edgeLength vc (cyclicPrev r)) / 2) :=
            mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg hL.le 3))
              (by linarith [edgeLength_nonneg vc r, edgeLength_nonneg vc (cyclicPrev r)])
          linarith
  have hsqrt : curveLength vc ^ (m - 2) * S ≤ Real.sqrt (sobolevForm m vc h h) :=
    Real.le_sqrt_of_sq_le hsq
  calc ‖arcLengthDeriv 1 vc h i‖
      ≤ (1 / (2 : ℝ) ^ (m - 1)) * (curveLength vc ^ (m - 2) * S) := by
          simpa [mul_assoc, S, vc] using norm_arcLengthDeriv_one_le_weighted_sum hm v h i
    _ ≤ (1 / (2 : ℝ) ^ (m - 1)) * Real.sqrt (sobolevForm m vc h h) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)

private theorem log_edgeLength_eq_half_log_inner {d n : ℕ} (v : CurveAmbient d n) (i : Fin n) :
    Real.log (edgeLength v i) = Real.log ⟪curveEdge v i, curveEdge v i⟫_ℝ / 2 := by
  rw [edgeLength_apply, real_inner_self_eq_norm_sq, Real.log_pow]
  ring

private theorem hasDerivWithinAt_log_edgeLength {d n : ℕ} {γ : ℝ → CurveAmbient d n} {s : Set ℝ}
    {t : ℝ} {h : CurveAmbient d n} (hγ : HasDerivWithinAt γ h s t)
    (hreg : γ t ∈ discreteRegularCurvesOpens d n) (i : Fin n) :
    HasDerivWithinAt (fun u ↦ Real.log (edgeLength (γ u) i))
      (⟪curveEdge (γ t) i, curveEdge h i⟫_ℝ / edgeLength (γ t) i ^ 2) s t := by
  have hedge : HasDerivWithinAt (fun u ↦ curveEdge (γ u) i) (curveEdge h i) s t := by
    simpa only [Function.comp_def, curveEdgeCLM_apply] using
      (curveEdgeCLM d n i).hasFDerivAt.comp_hasDerivWithinAt t hγ
  have hinner : HasDerivWithinAt (fun u ↦ ⟪curveEdge (γ u) i, curveEdge (γ u) i⟫_ℝ)
      (2 * ⟪curveEdge (γ t) i, curveEdge h i⟫_ℝ) s t := by
    refine (hedge.inner ℝ hedge).congr_deriv ?_
    rw [real_inner_comm (curveEdge h i) (curveEdge (γ t) i), two_mul]
  let v : DiscreteRegularCurves d n :=
    DiscreteRegularCurves.mk (γ t) (mem_discreteRegularCurvesOpens.mp hreg)
  have hv_coe : (v : CurveAmbient d n) = γ t := DiscreteRegularCurves.coe_mk _ _
  have hpos : 0 < edgeLength (γ t) i := hv_coe ▸ edgeLength_pos v i
  have hsq_ne : ⟪curveEdge (γ t) i, curveEdge (γ t) i⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, ← edgeLength_apply]
    exact pow_ne_zero 2 hpos.ne'
  have hlog := ((Real.hasDerivAt_log hsq_ne).comp_hasDerivWithinAt t hinner).div_const 2
  have hlog' := hlog.congr (fun u _ ↦ log_edgeLength_eq_half_log_inner (γ u) i)
    (log_edgeLength_eq_half_log_inner (γ t) i)
  refine hlog'.congr_deriv ?_
  rw [real_inner_self_eq_norm_sq, ← edgeLength_apply]
  ring

/-- Logarithmic edge-length derivative estimate along any differentiable curve on `[0, 1]` taking
values in discrete regular curves. -/
theorem abs_derivWithin_log_edgeLength_le {d n m : ℕ} (hm : 2 ≤ m)
    {γ : ℝ → CurveAmbient d n} (hγ : DifferentiableOn ℝ γ (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ discreteRegularCurvesOpens d n)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |derivWithin (fun u ↦ Real.log (edgeLength (γ u) i)) (Icc 0 1) t| ≤
      (1 / (2 : ℝ) ^ (m - 1)) *
        Real.sqrt (sobolevForm m (γ t)
          (derivWithin γ (Icc 0 1) t) (derivWithin γ (Icc 0 1) t)) := by
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  set h := derivWithin γ (Icc 0 1) t
  have hderiv := hasDerivWithinAt_log_edgeLength ((hγ t ht).hasDerivWithinAt) (hreg t ht) i
  rw [hderiv.derivWithin hud]
  let v : DiscreteRegularCurves d n :=
    DiscreteRegularCurves.mk (γ t) (mem_discreteRegularCurvesOpens.mp (hreg t ht))
  have hv_coe : (v : CurveAmbient d n) = γ t := DiscreteRegularCurves.coe_mk _ _
  have he_pos : 0 < edgeLength (γ t) i := hv_coe ▸ edgeLength_pos v i
  have hD1 : ‖arcLengthDeriv 1 (γ t) h i‖ = ‖curveEdge h i‖ / edgeLength (γ t) i := by
    rw [arcLengthDeriv_of_odd (by decide : Odd 1), arcLengthDeriv_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr he_pos.le), ← curveEdge_apply, inv_mul_eq_div]
  have hcs : |⟪curveEdge (γ t) i, curveEdge h i⟫_ℝ / edgeLength (γ t) i ^ 2| ≤
      ‖arcLengthDeriv 1 (γ t) h i‖ := by
    rw [abs_div, abs_of_pos (pow_pos he_pos 2), hD1]
    calc |⟪curveEdge (γ t) i, curveEdge h i⟫_ℝ| / edgeLength (γ t) i ^ 2
        ≤ (‖curveEdge (γ t) i‖ * ‖curveEdge h i‖) / edgeLength (γ t) i ^ 2 := by
            gcongr; exact abs_real_inner_le_norm _ _
      _ = ‖curveEdge h i‖ / edgeLength (γ t) i := by
            rw [← edgeLength_apply]; field_simp [he_pos.ne']
  have hsob : ‖arcLengthDeriv 1 (γ t) h i‖ ≤
      (1 / (2 : ℝ) ^ (m - 1)) * Real.sqrt (sobolevForm m (γ t) h h) :=
    hv_coe ▸ norm_arcLengthDeriv_one_le hm v h i
  exact hcs.trans hsob

/-! ### 2. Path Speed Identity, Exponential Edge Bounds & Ambient Diameter Control -/

private def ambientCurve {d n m : ℕ} (γ : ℝ → SobolevCurveSpace d n m) (t : ℝ) :
    CurveAmbient d n :=
  ((γ t).ofWithMetric : CurveAmbient d n)

private theorem contDiffOn_ambientCurve {d n m : ℕ} {γ : ℝ → SobolevCurveSpace d n m}
    {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (ambientCurve γ) (Icc a b) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact DiscreteRegularCurves.contMDiff_coe.comp_contMDiffOn
    (TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγ)

private theorem ambientCurve_mem_opens {d n m : ℕ} (γ : ℝ → SobolevCurveSpace d n m) (t : ℝ) :
    ambientCurve γ t ∈ discreteRegularCurvesOpens d n :=
  mem_discreteRegularCurvesOpens.mpr (γ t).ofWithMetric.vertex_ne_next

private def ambientSpeed {d n m : ℕ} (γ : ℝ → SobolevCurveSpace d n m) (a b t : ℝ) : ℝ :=
  Real.sqrt (sobolevForm m (ambientCurve γ t)
    (derivWithin (ambientCurve γ) (Icc a b) t)
    (derivWithin (ambientCurve γ) (Icc a b) t))

private theorem continuousOn_ambientSpeed {d n m : ℕ} {γ : ℝ → SobolevCurveSpace d n m}
    {a b : ℝ} (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) 1 γ (Icc a b)) :
    ContinuousOn (ambientSpeed γ a b) (Icc a b) := by
  have hcd := contDiffOn_ambientCurve hγ
  have hderiv : ContinuousOn (derivWithin (ambientCurve γ) (Icc a b)) (Icc a b) :=
    hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hform : ContinuousOn (fun t ↦ sobolevFormCLM m (ambientCurve γ t)) (Icc a b) := fun t ht ↦
    (contDiffAt_sobolevFormCLM (k := 1) m (v := ambientCurve γ t)
      (γ t).ofWithMetric.vertex_ne_next).continuousAt.comp_continuousWithinAt
      (hcd.continuousOn t ht)
  have hquad : ContinuousOn (fun t ↦
      sobolevForm m (ambientCurve γ t)
        (derivWithin (ambientCurve γ) (Icc a b) t)
        (derivWithin (ambientCurve γ) (Icc a b) t)) (Icc a b) := by
    simp_rw [← sobolevFormCLM_apply]
    exact (hform.clm_apply hderiv).clm_apply hderiv
  exact Real.continuous_sqrt.comp_continuousOn hquad

private theorem norm_mfderivWithin_eq_ambientSpeed {d n m : ℕ}
    {γ : ℝ → SobolevCurveSpace d n m} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) 1 γ (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) γ (Icc a b) t (1 : ℝ)‖ =
      ambientSpeed γ a b t := by
  have hud : UniqueDiffWithinAt ℝ (Icc a b) t := uniqueDiffOn_Icc hab t ht
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) γ (Icc a b) t :=
    (hγ t ht).mdifferentiableWithinAt one_ne_zero
  have hext : extChartAt 𝓘(ℝ, CurveAmbient d n) (γ t) ∘ γ = ambientCurve γ :=
    funext fun s ↦
      (TauCeti.WithMetric.extChartAt_apply (I := 𝓘(ℝ, CurveAmbient d n)) (γ t) (γ s)).trans
        (DiscreteRegularCurves.chartAt_apply (γ t).ofWithMetric (γ s).ofWithMetric)
  have hvel := TauCeti.Manifold.derivWithin_extChartAt_comp_curve hmd hud
  rw [hext, TauCeti.Manifold.curveVelocityWithin_apply] at hvel
  let w := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) γ (Icc a b) t (1 : ℝ)
  have hcast : tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) (γ t) w =
      derivWithin (ambientCurve γ) (Icc a b) t := hvel.symm
  rw [← Real.sqrt_sq (norm_nonneg w), ← real_inner_self_eq_norm_sq,
    sobolevCurveSpace_inner d n m (γ t) w w, hcast]
  rfl

private theorem pathELength_eq_ofReal_integral_ambientSpeed {d n m : ℕ}
    {γ : ℝ → SobolevCurveSpace d n m} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) 1 γ (Icc a b)) :
    pathELength 𝓘(ℝ, CurveAmbient d n) γ a b =
      ENNReal.ofReal (∫ t in a..b, ambientSpeed γ a b t) := by
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
  have hint : IntegrableOn (ambientSpeed γ a b) (Icc a b) volume :=
    (continuousOn_ambientSpeed hab hγ).integrableOn_Icc
  have hnn : 0 ≤ᶠ[ae (volume.restrict (Icc a b))] ambientSpeed γ a b :=
    Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  calc ∫⁻ t in Icc a b,
        ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) γ (Icc a b) t (1 : ℝ)‖ₑ
      = ∫⁻ t in Icc a b, ENNReal.ofReal (ambientSpeed γ a b t) := by
          refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
          rw [← ofReal_norm]
          exact congrArg ENNReal.ofReal (norm_mfderivWithin_eq_ambientSpeed hab hγ ht)
    _ = ENNReal.ofReal (∫ t in a..b, ambientSpeed γ a b t) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
            intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc]

/-- Sharp logarithmic edge-length ratio bound on geodesic balls $B_{g^m}(v_0, r)$ for $m \ge 2$. -/
theorem abs_log_edgeLength_div_le_on_geodesicBall {d n m : ℕ} (hm : 2 ≤ m)
    (v₀ : DiscreteRegularCurves d n) {r : ℝ} (hr : 0 < r)
    {v : DiscreteRegularCurves d n} (hv : v ∈ geodesicBall m v₀ r) (i : Fin n) :
    |Real.log (edgeLength (v : CurveAmbient d n) i /
        edgeLength (v₀ : CurveAmbient d n) i)| ≤
      r / (2 : ℝ) ^ (m - 1) := by
  rw [mem_geodesicBall_iff] at hv
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hv
  have hcd : ContDiffOn ℝ 1 (ambientCurve γ) (Icc 0 1) := contDiffOn_ambientCurve hγ
  have hspeed_cont : ContinuousOn (ambientSpeed γ 0 1) (Icc 0 1) :=
    continuousOn_ambientSpeed zero_lt_one hγ
  have hint_lt : ∫ t in (0 : ℝ)..1, ambientSpeed γ 0 1 t < r := by
    rw [pathELength_eq_ofReal_integral_ambientSpeed zero_lt_one hγ] at hlen
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hlen
  let f : ℝ → ℝ := fun t ↦ Real.log (edgeLength (ambientCurve γ t) i)
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt f (derivWithin f (Icc 0 1) t) (Icc 0 1) t := fun t ht ↦ by
    have hd := hasDerivWithinAt_log_edgeLength
      ((hcd.differentiableOn one_ne_zero t ht).hasDerivWithinAt) (ambientCurve_mem_opens γ t) i
    exact (hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).symm ▸ hd
  have hf_deriv_cont : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) := by
    have heq : EqOn (derivWithin f (Icc 0 1))
        (fun t ↦ ⟪curveEdge (ambientCurve γ t) i,
          curveEdge (derivWithin (ambientCurve γ) (Icc 0 1) t) i⟫_ℝ /
            edgeLength (ambientCurve γ t) i ^ 2) (Icc 0 1) := fun t ht ↦
      (hasDerivWithinAt_log_edgeLength
        ((hcd.differentiableOn one_ne_zero t ht).hasDerivWithinAt)
        (ambientCurve_mem_opens γ t) i).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    refine ContinuousOn.congr ?_ heq
    have hce1 : ContinuousOn (fun t ↦ curveEdge (ambientCurve γ t) i) (Icc 0 1) := by
      simp_rw [← curveEdgeCLM_apply]
      exact (curveEdgeCLM d n i).continuous.comp_continuousOn hcd.continuousOn
    have hce2 : ContinuousOn
        (fun t ↦ curveEdge (derivWithin (ambientCurve γ) (Icc 0 1) t) i) (Icc 0 1) := by
      simp_rw [← curveEdgeCLM_apply]
      exact (curveEdgeCLM d n i).continuous.comp_continuousOn
        (hcd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
    have hel : ContinuousOn (fun t ↦ edgeLength (ambientCurve γ t) i ^ 2) (Icc 0 1) := by
      simp_rw [edgeLength_apply]
      exact hce1.norm.pow 2
    exact (hce1.inner hce2).div hel fun t _ ↦
      pow_ne_zero 2 (edgeLength_pos (γ t).ofWithMetric i).ne'
  have hftc : ∫ t in (0 : ℝ)..1, derivWithin f (Icc 0 1) t = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun t ht ↦ (hf_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hf_deriv_cont.intervalIntegrable_of_Icc zero_le_one)
  have hf0 : ambientCurve γ 0 = (v₀ : CurveAmbient d n) := by
    simp [ambientCurve, hγ0, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have hf1 : ambientCurve γ 1 = (v : CurveAmbient d n) := by
    simp [ambientCurve, hγ1, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have hlog_eq : Real.log (edgeLength (v : CurveAmbient d n) i /
      edgeLength (v₀ : CurveAmbient d n) i) = f 1 - f 0 := by
    rw [Real.log_div (edgeLength_pos v i).ne' (edgeLength_pos v₀ i).ne']
    simp [f, hf0, hf1]
  rw [hlog_eq, ← hftc]
  calc |∫ t in (0 : ℝ)..1, derivWithin f (Icc 0 1) t|
      ≤ ∫ t in (0 : ℝ)..1, |derivWithin f (Icc 0 1) t| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (1 / (2 : ℝ) ^ (m - 1)) * ambientSpeed γ 0 1 t := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hf_deriv_cont.norm.intervalIntegrable_of_Icc zero_le_one)
            ((hspeed_cont.const_mul _).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
          exact abs_derivWithin_log_edgeLength_le hm (hcd.differentiableOn one_ne_zero)
            (fun u _ ↦ ambientCurve_mem_opens γ u) i ht
    _ = (1 / (2 : ℝ) ^ (m - 1)) * ∫ t in (0 : ℝ)..1, ambientSpeed γ 0 1 t :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ (1 / (2 : ℝ) ^ (m - 1)) * r :=
          mul_le_mul_of_nonneg_left hint_lt.le (by positivity)
    _ = r / (2 : ℝ) ^ (m - 1) := one_div_mul_eq_div _ _

/-- Exponential upper and lower edge-length bounds on Riemannian geodesic balls $B_{g^m}(v_0, r)$
for $m \ge 2$. -/
theorem edgeLength_bounds_on_geodesicBall {d n m : ℕ} (hm : 2 ≤ m)
    (v₀ : DiscreteRegularCurves d n) :
    ∃ C₀ > 0, ∃ C₁ > 0, ∀ r > 0, ∀ v ∈ geodesicBall m v₀ r, ∀ i : Fin n,
      C₀ * Real.exp (-r / (2 : ℝ) ^ (m - 1)) ≤ edgeLength (v : CurveAmbient d n) i ∧
        edgeLength (v : CurveAmbient d n) i ≤ C₁ * Real.exp (r / (2 : ℝ) ^ (m - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ i ↦ i.elim0⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let C₀ := Finset.univ.inf' hne fun i ↦ edgeLength (v₀ : CurveAmbient d n) i
    let C₁ := Finset.univ.sup' hne fun i ↦ edgeLength (v₀ : CurveAmbient d n) i
    have hC₀ : 0 < C₀ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ edgeLength_pos v₀ i
    have hC₁ : 0 < C₁ :=
      lt_of_lt_of_le (edgeLength_pos v₀ ⟨0, hn⟩) (Finset.le_sup' _ (Finset.mem_univ _))
    refine ⟨C₀, hC₀, C₁, hC₁, fun r hr v hv i ↦ ?_⟩
    have hlog := abs_log_edgeLength_div_le_on_geodesicBall hm v₀ hr hv i
    rw [abs_le] at hlog
    have hv_pos : 0 < edgeLength (v : CurveAmbient d n) i := edgeLength_pos v i
    have hv₀_pos : 0 < edgeLength (v₀ : CurveAmbient d n) i := edgeLength_pos v₀ i
    have hdiv_pos :
        0 < edgeLength (v : CurveAmbient d n) i / edgeLength (v₀ : CurveAmbient d n) i :=
      div_pos hv_pos hv₀_pos
    have hlo_div : Real.exp (-r / (2 : ℝ) ^ (m - 1)) ≤
        edgeLength (v : CurveAmbient d n) i / edgeLength (v₀ : CurveAmbient d n) i := by
      rw [neg_div, ← Real.exp_log hdiv_pos]
      exact Real.exp_le_exp.mpr hlog.1
    have hhi_div : edgeLength (v : CurveAmbient d n) i / edgeLength (v₀ : CurveAmbient d n) i ≤
        Real.exp (r / (2 : ℝ) ^ (m - 1)) := by
      rw [← Real.exp_log hdiv_pos]
      exact Real.exp_le_exp.mpr hlog.2
    have hC₀_le : C₀ ≤ edgeLength (v₀ : CurveAmbient d n) i :=
      Finset.inf'_le _ (Finset.mem_univ i)
    have hle_C₁ : edgeLength (v₀ : CurveAmbient d n) i ≤ C₁ :=
      Finset.le_sup' (fun j ↦ edgeLength (v₀ : CurveAmbient d n) j) (Finset.mem_univ i)
    constructor
    · calc C₀ * Real.exp (-r / (2 : ℝ) ^ (m - 1))
          ≤ edgeLength (v₀ : CurveAmbient d n) i * Real.exp (-r / (2 : ℝ) ^ (m - 1)) :=
              mul_le_mul_of_nonneg_right hC₀_le (Real.exp_pos _).le
        _ ≤ edgeLength (v : CurveAmbient d n) i := (le_div_iff₀' hv₀_pos).mp hlo_div
    · calc edgeLength (v : CurveAmbient d n) i
          ≤ edgeLength (v₀ : CurveAmbient d n) i * Real.exp (r / (2 : ℝ) ^ (m - 1)) :=
              (div_le_iff₀' hv₀_pos).mp hhi_div
        _ ≤ C₁ * Real.exp (r / (2 : ℝ) ^ (m - 1)) :=
              mul_le_mul_of_nonneg_right hle_C₁ (Real.exp_pos _).le

private theorem exists_norm_le_sqrt_sobolevForm_on_geodesicBall {d n m : ℕ} (hm : 2 ≤ m)
    (v₀ : DiscreteRegularCurves d n) :
    ∃ K₀ > 0, ∃ K₁ > 0, ∀ R > 0, ∀ w ∈ geodesicBall m v₀ R, ∀ h : CurveAmbient d n,
      ‖h‖ ≤ K₀ * Real.exp (K₁ * R) * Real.sqrt (sobolevForm m (w : CurveAmbient d n) h h) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ h ↦ ?_⟩
    have hh : h = 0 := by ext i; exact i.elim0
    rw [hh, norm_zero]
    positivity
  · obtain ⟨C₀, hC₀, C₁, hC₁, hC⟩ := edgeLength_bounds_on_geodesicBall hm v₀
    let α : ℝ := 1 / (2 : ℝ) ^ (m - 1)
    have hα : 0 < α := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let K₀ : ℝ := Real.sqrt (((n : ℝ) * C₁) ^ 3 / C₀)
    let K₁ : ℝ := 2 * α
    have hK₀ : 0 < K₀ := Real.sqrt_pos.mpr (by positivity)
    have hK₁ : 0 < K₁ := by positivity
    refine ⟨K₀, hK₀, K₁, hK₁, fun R hR w hw h ↦ ?_⟩
    let wc : CurveAmbient d n := w
    have hlen_le : curveLength wc ≤ ((n : ℝ) * C₁) * Real.exp (α * R) := by
      calc curveLength wc
          = ∑ i : Fin n, edgeLength wc i := curveLength_apply wc
        _ ≤ ∑ _i : Fin n, C₁ * Real.exp (R / (2 : ℝ) ^ (m - 1)) :=
            Finset.sum_le_sum fun i _ ↦ (hC R hR w hw i).2
        _ = ((n : ℝ) * C₁) * Real.exp (α * R) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [show R / (2 : ℝ) ^ (m - 1) = α * R by dsimp [α]; ring]
            ring
    have hlen_pos : 0 < curveLength wc := curveLength_pos hn w
    have hlen3_le : curveLength wc ^ 3 ≤ ((n : ℝ) * C₁) ^ 3 * Real.exp (3 * α * R) := by
      calc curveLength wc ^ 3
          ≤ (((n : ℝ) * C₁) * Real.exp (α * R)) ^ 3 := pow_le_pow_left₀ hlen_pos.le hlen_le 3
        _ = ((n : ℝ) * C₁) ^ 3 * (Real.exp (α * R)) ^ 3 := mul_pow _ _ 3
        _ = ((n : ℝ) * C₁) ^ 3 * Real.exp (3 * α * R) := by
              rw [← Real.exp_nat_mul]; ring_nf
    have hl2_lower : (C₀ * Real.exp (-α * R)) / (((n : ℝ) * C₁) ^ 3 * Real.exp (3 * α * R)) *
        ‖h‖ ^ 2 ≤ sobolevForm m wc h h := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (sobolevForm_self_ge_l2Term m wc h)
      have hexp_eq : -R / (2 : ℝ) ^ (m - 1) = -α * R := by dsimp [α]; ring
      have he1 : C₀ * Real.exp (-α * R) ≤ edgeLength wc i := by
        rw [← hexp_eq]; exact (hC R hR w hw i).1
      have he2 : C₀ * Real.exp (-α * R) ≤ edgeLength wc (cyclicPrev i) := by
        rw [← hexp_eq]; exact (hC R hR w hw (cyclicPrev i)).1
      have havg : C₀ * Real.exp (-α * R) ≤ (edgeLength wc i + edgeLength wc (cyclicPrev i)) / 2 :=
        by linarith
      have hdiv : ‖h i‖ ^ 2 / (((n : ℝ) * C₁) ^ 3 * Real.exp (3 * α * R)) ≤
          ‖h i‖ ^ 2 / curveLength wc ^ 3 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hlen_pos 3) hlen3_le
      calc (C₀ * Real.exp (-α * R)) / (((n : ℝ) * C₁) ^ 3 * Real.exp (3 * α * R)) * ‖h i‖ ^ 2
          = (‖h i‖ ^ 2 / (((n : ℝ) * C₁) ^ 3 * Real.exp (3 * α * R))) *
              (C₀ * Real.exp (-α * R)) := by ring
        _ ≤ (‖h i‖ ^ 2 / curveLength wc ^ 3) *
              ((edgeLength wc i + edgeLength wc (cyclicPrev i)) / 2) :=
            mul_le_mul hdiv havg (by positivity)
              (div_nonneg (sq_nonneg _) (pow_nonneg hlen_pos.le 3))
    have hexp_prod : Real.exp (4 * α * R) * Real.exp (-α * R) / Real.exp (3 * α * R) = 1 := by
      rw [← Real.exp_add, show 4 * α * R + -α * R = 3 * α * R by ring,
        div_self (Real.exp_pos _).ne']
    have hsq : ‖h‖ ^ 2 ≤ (K₀ * Real.exp (K₁ * R)) ^ 2 * sobolevForm m wc h h := by
      have hK_sq : (K₀ * Real.exp (K₁ * R)) ^ 2 =
          (((n : ℝ) * C₁) ^ 3 / C₀) * Real.exp (4 * α * R) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        dsimp only [K₁]
        ring_nf
      rw [hK_sq]
      have hpos_fac : 0 < (((n : ℝ) * C₁) ^ 3 / C₀) * Real.exp (4 * α * R) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hl2_lower hpos_fac.le
      refine le_trans ?_ hmul
      have hcancel : (((n : ℝ) * C₁) ^ 3 / C₀) * Real.exp (4 * α * R) *
          ((C₀ * Real.exp (-α * R)) / (((n : ℝ) * C₁) ^ 3 * Real.exp (3 * α * R)) * ‖h‖ ^ 2) =
          (Real.exp (4 * α * R) * Real.exp (-α * R) / Real.exp (3 * α * R)) * ‖h‖ ^ 2 := by
        field_simp [hC₀.ne', (pow_pos (mul_pos hn_pos hC₁) 3).ne',
          (Real.exp_pos (3 * α * R)).ne']
      rw [hcancel, hexp_prod, one_mul]
    calc ‖h‖ = Real.sqrt (‖h‖ ^ 2) := (Real.sqrt_sq (norm_nonneg h)).symm
      _ ≤ Real.sqrt ((K₀ * Real.exp (K₁ * R)) ^ 2 * sobolevForm m wc h h) :=
            Real.sqrt_le_sqrt hsq
      _ = K₀ * Real.exp (K₁ * R) * Real.sqrt (sobolevForm m wc h h) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private theorem norm_ambientCurve_sub_le_of_path_in_geodesicBall {d n m : ℕ}
    {v₀ : DiscreteRegularCurves d n} {K₀ K₁ R δ : ℝ} (hK₀ : 0 ≤ K₀) (hR : 0 < R) (hδ : 0 < δ)
    (hK : ∀ w ∈ geodesicBall m v₀ R, ∀ h : CurveAmbient d n,
      ‖h‖ ≤ K₀ * Real.exp (K₁ * R) * Real.sqrt (sobolevForm m (w : CurveAmbient d n) h h))
    {γ : ℝ → SobolevCurveSpace d n m}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) 1 γ (Icc 0 1))
    (hball : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).ofWithMetric ∈ geodesicBall m v₀ R)
    (hlen : pathELength 𝓘(ℝ, CurveAmbient d n) γ 0 1 < ENNReal.ofReal δ) :
    ‖ambientCurve γ 1 - ambientCurve γ 0‖ ≤ K₀ * Real.exp (K₁ * R) * δ := by
  have _ := hR
  have hcd : ContDiffOn ℝ 1 (ambientCurve γ) (Icc 0 1) := contDiffOn_ambientCurve hγ
  have hd_cont : ContinuousOn (derivWithin (ambientCurve γ) (Icc 0 1)) (Icc 0 1) :=
    hcd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hspeed_cont : ContinuousOn (ambientSpeed γ 0 1) (Icc 0 1) :=
    continuousOn_ambientSpeed zero_lt_one hγ
  have hint_lt : ∫ t in (0 : ℝ)..1, ambientSpeed γ 0 1 t < δ := by
    rw [pathELength_eq_ofReal_integral_ambientSpeed zero_lt_one hγ] at hlen
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hlen
  have hftc : ∫ t in (0 : ℝ)..1, derivWithin (ambientCurve γ) (Icc 0 1) t =
      ambientCurve γ 1 - ambientCurve γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      hcd.continuousOn
      (fun t ht ↦ ((hcd.differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hd_cont.intervalIntegrable_of_Icc zero_le_one)
  rw [← hftc]
  calc ‖∫ t in (0 : ℝ)..1, derivWithin (ambientCurve γ) (Icc 0 1) t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖derivWithin (ambientCurve γ) (Icc 0 1) t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, K₀ * Real.exp (K₁ * R) * ambientSpeed γ 0 1 t := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hd_cont.norm.intervalIntegrable_of_Icc zero_le_one)
            ((hspeed_cont.const_mul _).intervalIntegrable_of_Icc zero_le_one) fun t ht ↦ ?_
          exact hK (γ t).ofWithMetric (hball t ht) (derivWithin (ambientCurve γ) (Icc 0 1) t)
    _ = K₀ * Real.exp (K₁ * R) * ∫ t in (0 : ℝ)..1, ambientSpeed γ 0 1 t :=
          intervalIntegral.integral_const_mul _ _
    _ ≤ K₀ * Real.exp (K₁ * R) * δ :=
          mul_le_mul_of_nonneg_left hint_lt.le (mul_nonneg hK₀ (Real.exp_pos _).le)

/-- Ambient Euclidean displacement bound on Riemannian geodesic balls $B_{g^m}(v_0, r)$ for
$m \ge 2$. -/
theorem norm_sub_le_on_geodesicBall {d n m : ℕ} (hm : 2 ≤ m)
    (v₀ : DiscreteRegularCurves d n) :
    ∃ K₀ > 0, ∃ K₁ > 0, ∀ r > 0, ∀ v ∈ geodesicBall m v₀ r,
      ‖(v : CurveAmbient d n) - (v₀ : CurveAmbient d n)‖ ≤ K₀ * r * Real.exp (K₁ * r) := by
  obtain ⟨K₀, hK₀, K₁, hK₁, hK⟩ := exists_norm_le_sqrt_sobolevForm_on_geodesicBall hm v₀
  refine ⟨K₀, hK₀, K₁, hK₁, fun r hr v hv ↦ ?_⟩
  rw [mem_geodesicBall_iff] at hv
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hv
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).ofWithMetric ∈ geodesicBall m v₀ r := fun t ht ↦ by
    rw [mem_geodesicBall_iff, TauCeti.WithMetric.toWithMetric_ofWithMetric, ← hγ0]
    calc riemannianEDist 𝓘(ℝ, CurveAmbient d n) (γ 0) (γ t)
        ≤ pathELength 𝓘(ℝ, CurveAmbient d n) γ 0 t :=
            Manifold.riemannianEDist_le_pathELength
              (hγ.mono (Icc_subset_Icc_right ht.2)) rfl rfl ht.1
      _ ≤ pathELength 𝓘(ℝ, CurveAmbient d n) γ 0 1 := Manifold.pathELength_mono le_rfl ht.2
      _ < ENNReal.ofReal r := hlen
  have hbound :=
    norm_ambientCurve_sub_le_of_path_in_geodesicBall hK₀.le hr hr (hK r hr) hγ hball hlen
  have hf0 : ambientCurve γ 0 = (v₀ : CurveAmbient d n) := by
    simp [ambientCurve, hγ0, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have hf1 : ambientCurve γ 1 = (v : CurveAmbient d n) := by
    simp [ambientCurve, hγ1, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  rw [hf0, hf1] at hbound
  linarith [show K₀ * Real.exp (K₁ * r) * r = K₀ * r * Real.exp (K₁ * r) by ring]

/-! ### 3. Metric and Geodesic Completeness Characterization -/

/-- For $d \ge 2$, $n \ge 3$, and $m \ge 2$, `RegularCurveManifold hd hn m` is a complete metric
space. -/
theorem completeSpace_regularCurveManifold_of_two_le {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n)
    {m : ℕ} (hm : 2 ≤ m) :
    CompleteSpace (RegularCurveManifold hd hn m) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  let v₀ : DiscreteRegularCurves d n := (x 0).toCurve
  obtain ⟨B, hB⟩ := hx.isBounded_range.subset_ball (x 0)
  let R : ℝ := max B 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hx_ball : ∀ k : ℕ, (x k).toCurve ∈ geodesicBall m v₀ R := fun k ↦ by
    have hlt : dist (x k) (x 0) < R :=
      lt_of_lt_of_le (hB ⟨k, rfl⟩) (le_max_left B 1)
    rw [← RegularCurveManifold.ofCurve_toCurve (x k),
      ← RegularCurveManifold.ofCurve_toCurve (x 0)] at hlt
    exact RegularCurveManifold.dist_ofCurve_lt_iff.mp hlt
  obtain ⟨K₀, hK₀, K₁, _, hK⟩ := exists_norm_le_sqrt_sobolevForm_on_geodesicBall hm v₀
  have hR1_pos : 0 < R + 1 := by linarith
  let M : ℝ := K₀ * Real.exp (K₁ * (R + 1))
  have hM_pos : 0 < M := mul_pos hK₀ (Real.exp_pos _)
  have hcauchy_amb : CauchySeq (fun k : ℕ ↦ ((x k).toCurve : CurveAmbient d n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let η : ℝ := min (ε / (2 * M)) 1
    have hη_pos : 0 < η := lt_min (div_pos hε (by positivity)) zero_lt_one
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx η hη_pos
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hpq : dist (x p) (x q) < η := hN p hp q hq
    have hed : riemannianEDist 𝓘(ℝ, CurveAmbient d n) (x p).toSobolev (x q).toSobolev <
        ENNReal.ofReal η := by
      rw [← RegularCurveManifold.edist_eq_riemannianEDist, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr hpq
    obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hed
    have hball_path : ∀ t ∈ Icc (0 : ℝ) 1,
        (γ t).ofWithMetric ∈ geodesicBall m v₀ (R + 1) := fun t ht ↦ by
      rw [mem_geodesicBall_iff, TauCeti.WithMetric.toWithMetric_ofWithMetric]
      have hp_mem : (x p).toCurve ∈ geodesicBall m v₀ R := hx_ball p
      rw [mem_geodesicBall_iff, ← RegularCurveManifold.ofWithMetric_toSobolev (x p),
        TauCeti.WithMetric.toWithMetric_ofWithMetric] at hp_mem
      have hpt : riemannianEDist 𝓘(ℝ, CurveAmbient d n) (x p).toSobolev (γ t) <
          ENNReal.ofReal η := by
        rw [← hγ0]
        exact (Manifold.riemannianEDist_le_pathELength
          (hγ.mono (Icc_subset_Icc_right ht.2)) rfl rfl ht.1).trans_lt
          ((Manifold.pathELength_mono le_rfl ht.2).trans_lt hlen)
      calc riemannianEDist 𝓘(ℝ, CurveAmbient d n)
            (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v₀) (γ t)
          ≤ riemannianEDist 𝓘(ℝ, CurveAmbient d n)
              (TauCeti.WithMetric.toWithMetric (sobolevMetric d n m) v₀) (x p).toSobolev +
              riemannianEDist 𝓘(ℝ, CurveAmbient d n) (x p).toSobolev (γ t) :=
              Manifold.riemannianEDist_triangle
        _ < ENNReal.ofReal R + ENNReal.ofReal η := ENNReal.add_lt_add hp_mem hpt
        _ ≤ ENNReal.ofReal R + ENNReal.ofReal 1 := by
              gcongr; exact min_le_right _ _
        _ = ENNReal.ofReal (R + 1) := (ENNReal.ofReal_add hR_pos.le zero_le_one).symm
    have hsub := norm_ambientCurve_sub_le_of_path_in_geodesicBall hK₀.le hR1_pos hη_pos
      (hK (R + 1) hR1_pos) hγ hball_path hlen
    have hf0 : ambientCurve γ 0 = ((x p).toCurve : CurveAmbient d n) := by
      simp [ambientCurve, hγ0]
    have hf1 : ambientCurve γ 1 = ((x q).toCurve : CurveAmbient d n) := by
      simp [ambientCurve, hγ1]
    rw [hf0, hf1] at hsub
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖((x q).toCurve : CurveAmbient d n) - ((x p).toCurve : CurveAmbient d n)‖
        ≤ M * η := hsub
      _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM_pos.le
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := half_lt_self hε
  obtain ⟨v_lim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy_amb
  obtain ⟨C₀, hC₀, _, _, hC⟩ := edgeLength_bounds_on_geodesicBall hm v₀
  have hv_lim : ∀ i : Fin n, v_lim i ≠ v_lim (cyclicNext i) := fun i heq ↦ by
    have hcont_e : Continuous (fun w : CurveAmbient d n ↦ edgeLength w i) := by
      simp_rw [edgeLength_apply, ← curveEdgeCLM_apply]
      exact (curveEdgeCLM d n i).continuous.norm
    have htend_e : Tendsto (fun k : ℕ ↦ edgeLength ((x k).toCurve : CurveAmbient d n) i)
        atTop (𝓝 (edgeLength v_lim i)) :=
      (hcont_e.tendsto v_lim).comp hlim
    have hge : C₀ * Real.exp (-R / (2 : ℝ) ^ (m - 1)) ≤ edgeLength v_lim i :=
      ge_of_tendsto' htend_e fun k ↦ (hC R hR_pos (x k).toCurve (hx_ball k) i).1
    have hzero : edgeLength v_lim i = 0 := by
      rw [edgeLength_apply, curveEdge_apply, heq, sub_self, norm_zero]
    linarith [mul_pos hC₀ (Real.exp_pos (-R / (2 : ℝ) ^ (m - 1)))]
  let u_lim : DiscreteRegularCurves d n := DiscreteRegularCurves.mk v_lim hv_lim
  have htend_curve : Tendsto (fun k : ℕ ↦ (x k).toCurve) atTop (𝓝 u_lim) := by
    rw [DiscreteRegularCurves.isOpenEmbedding_coe.toIsInducing.tendsto_nhds_iff]
    simpa only [Function.comp_def, DiscreteRegularCurves.coe_mk, u_lim] using hlim
  refine ⟨RegularCurveManifold.ofCurve hd hn m u_lim, ?_⟩
  have htend_of :=
    ((RegularCurveManifold.contMDiff_ofCurve hd hn m (k := 0)).continuous.tendsto u_lim).comp
      htend_curve
  simpa only [Function.comp_def, RegularCurveManifold.ofCurve_toCurve] using htend_of

private def collapseBase {d n : ℕ} (hd : 2 ≤ d) : CurveAmbient d n :=
  WithLp.toLp 2 fun j : Fin n ↦
    if j.val ≤ 1 then 0
    else ((j.val : ℝ) - 1) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

private def collapseDir {d n : ℕ} (hd : 2 ≤ d) : CurveAmbient d n :=
  WithLp.toLp 2 fun j : Fin n ↦
    if j.val = 1 then EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) else 0

private def collapseAmbient {d n : ℕ} (hd : 2 ≤ d) (t : ℝ) : CurveAmbient d n :=
  collapseBase hd + (t ^ 2) • collapseDir hd

private theorem collapseAmbient_apply {d n : ℕ} (hd : 2 ≤ d) (t : ℝ) (j : Fin n) :
    collapseAmbient (n := n) hd t j =
      if j.val = 0 then 0
      else if j.val = 1 then (t ^ 2) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      else ((j.val : ℝ) - 1) • EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) := by
  dsimp only [collapseAmbient, collapseBase, collapseDir]
  simp only [PiLp.add_apply, PiLp.smul_apply]
  split_ifs <;> try omega
  all_goals simp

private theorem norm_single_unit {d : ℕ} (a : Fin d) :
    ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
  simp

private theorem inner_single_zero_one {d : ℕ} (hd : 2 ≤ d) :
    ⟪EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ),
      EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ)⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp

private theorem collapseAmbient_edgeLength_zero {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (t : ℝ) :
    edgeLength (collapseAmbient (n := n) hd t) ⟨0, by omega⟩ = t ^ 2 := by
  have hnext : cyclicNext (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
    ext; simp [val_cyclicNext, Nat.mod_eq_of_lt (show 1 < n by omega)]
  rw [edgeLength_apply, curveEdge_apply, hnext, collapseAmbient_apply, collapseAmbient_apply]
  simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, sub_zero, norm_smul, norm_single_unit,
    mul_one, Real.norm_of_nonneg (sq_nonneg t)]

private theorem collapseAmbient_edgeLength_one {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (t : ℝ) :
    edgeLength (collapseAmbient (n := n) hd t) ⟨1, by omega⟩ = Real.sqrt (1 + t ^ 4) := by
  have hnext : cyclicNext (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by
    ext; simp [val_cyclicNext, Nat.mod_eq_of_lt (show 2 < n by omega)]
  rw [edgeLength_apply, curveEdge_apply, hnext, collapseAmbient_apply, collapseAmbient_apply]
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
    show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_ofNat]
  rw [show ((2 : ℝ) - 1) = 1 by ring, one_smul]
  have hsq : ‖EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℝ) -
      (t ^ 2) • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ ^ 2 = 1 + t ^ 4 := by
    rw [norm_sub_sq_real, norm_single_unit, norm_smul, norm_single_unit, mul_one,
      inner_smul_right, real_inner_comm, inner_single_zero_one hd]
    simp only [Real.norm_of_nonneg (sq_nonneg t), mul_zero]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private theorem collapseAmbient_edgeLength_of_two_le {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n)
    (t : ℝ) {i : Fin n} (hi : 2 ≤ i.val) :
    edgeLength (collapseAmbient (n := n) hd t) i =
      if i.val + 1 < n then 1 else (n : ℝ) - 2 := by
  have _ := hn
  rw [edgeLength_apply, curveEdge_apply]
  by_cases hlt : i.val + 1 < n
  · simp only [hlt, ↓reduceIte]
    have hni0 : (cyclicNext i).val ≠ 0 := by
      rw [val_cyclicNext, Nat.mod_eq_of_lt hlt]; omega
    have hni1 : (cyclicNext i).val ≠ 1 := by
      rw [val_cyclicNext, Nat.mod_eq_of_lt hlt]; omega
    have hval : ((cyclicNext i).val : ℝ) = (i.val : ℝ) + 1 := by
      rw [val_cyclicNext, Nat.mod_eq_of_lt hlt]; exact_mod_cast rfl
    rw [collapseAmbient_apply, collapseAmbient_apply]
    simp only [hni0, hni1, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, ↓reduceIte, hval,
      ← sub_smul, show (i.val : ℝ) + 1 - 1 - ((i.val : ℝ) - 1) = 1 by ring, one_smul,
      norm_single_unit]
  · simp only [hlt, ↓reduceIte]
    have hi_eq : i.val + 1 = n := by omega
    have hni0 : (cyclicNext i).val = 0 := by
      rw [val_cyclicNext, hi_eq, Nat.mod_self]
    have hir : (i.val : ℝ) - 1 = (n : ℝ) - 2 := by
      have : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hi_eq
      linarith
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [collapseAmbient_apply, collapseAmbient_apply]
    simp only [hni0, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, ↓reduceIte, hir, zero_sub,
      norm_neg, norm_smul, norm_single_unit, mul_one, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith)

private theorem collapseAmbient_vertex_ne_next {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    collapseAmbient (n := n) hd t i ≠ collapseAmbient (n := n) hd t (cyclicNext i) := by
  intro heq
  have hzero : edgeLength (collapseAmbient (n := n) hd t) i = 0 := by
    rw [edgeLength_apply, curveEdge_apply, heq, sub_self, norm_zero]
  by_cases hi0 : i.val = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi, collapseAmbient_edgeLength_zero hd hn t] at hzero
    exact (pow_pos ht 2).ne' hzero
  · by_cases hi1 : i.val = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hi, collapseAmbient_edgeLength_one hd hn t] at hzero
      have hpos : 0 < Real.sqrt (1 + t ^ 4) := Real.sqrt_pos.mpr (by positivity)
      exact hpos.ne' hzero
    · rw [collapseAmbient_edgeLength_of_two_le hd hn t (by omega)] at hzero
      split_ifs at hzero
      · norm_num at hzero
      · have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith

private theorem collapseAmbient_curveLength_ge_two {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) (t : ℝ) :
    2 ≤ curveLength (collapseAmbient (n := n) hd t) := by
  let v := collapseAmbient (n := n) hd t
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
  have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le : edgeLength v i₁ + edgeLength v i₂ ≤ curveLength v := by
    rw [curveLength_apply, ← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ edgeLength_nonneg v j
  have he1 : 1 ≤ edgeLength v i₁ := by
    dsimp [v, i₁]
    rw [collapseAmbient_edgeLength_one hd hn t]
    have ht4 : 0 ≤ t ^ 4 := by positivity
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t ^ 4) := Real.sqrt_le_sqrt (by linarith)
  have he2 : 1 ≤ edgeLength v i₂ := by
    dsimp [v, i₂]
    rw [collapseAmbient_edgeLength_of_two_le hd hn t (show 2 ≤ n - 1 by omega)]
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    simp only [hnot, ↓reduceIte]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  linarith

private theorem collapseAmbient_sobolevForm_le {d n m : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n)
    (hm : m < 2) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    sobolevForm m (collapseAmbient (n := n) hd t)
      ((2 * t) • collapseDir (n := n) hd) ((2 * t) • collapseDir (n := n) hd) ≤ 9 := by
  let v := collapseAmbient (n := n) hd t
  let h : CurveAmbient d n := (2 * t) • collapseDir (n := n) hd
  change sobolevForm m v h h ≤ 9
  have hL2 : 2 ≤ curveLength v := collapseAmbient_curveLength_ge_two hd hn t
  have hL_pos : 0 < curveLength v := by linarith
  have hh_apply : ∀ j : Fin n, h j =
      if j.val = 1 then (2 * t) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) else 0 := fun j ↦ by
    dsimp only [h, collapseDir]
    simp only [PiLp.smul_apply]
    split_ifs <;> simp
  have hh_norm : ∀ j : Fin n, ‖h j‖ = if j.val = 1 then 2 * t else 0 := fun j ↦ by
    rw [hh_apply j]
    split_ifs
    · rw [norm_smul, norm_single_unit, mul_one, Real.norm_of_nonneg (by positivity)]
    · exact norm_zero
  have he0_le : edgeLength v ⟨0, by omega⟩ ≤ 1 := by
    dsimp [v]
    rw [collapseAmbient_edgeLength_zero hd hn t]
    nlinarith
  have he1_ge : 1 ≤ edgeLength v ⟨1, by omega⟩ := by
    dsimp [v]
    rw [collapseAmbient_edgeLength_one hd hn t]
    have ht4 : 0 ≤ t ^ 4 := by positivity
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t ^ 4) := Real.sqrt_le_sqrt (by linarith)
  have he1_le : edgeLength v ⟨1, by omega⟩ ≤ 2 := by
    dsimp [v]
    rw [collapseAmbient_edgeLength_one hd hn t]
    have ht4 : t ^ 4 ≤ 1 := pow_le_one₀ ht0.le ht1
    calc Real.sqrt (1 + t ^ 4) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hprev1 : cyclicPrev (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
    ext; rw [val_cyclicPrev, show 1 + n - 1 = n by omega, Nat.mod_self]
  have hl2_bound : (∑ i : Fin n,
      ‖h i‖ ^ 2 / curveLength v ^ 3 *
        ((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)) ≤ 1 := by
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
    · rw [hh_norm, hprev1]
      simp only [↓reduceIte]
      have hnum : (2 * t) ^ 2 ≤ 4 := by nlinarith
      have hden : (8 : ℝ) ≤ curveLength v ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ curveLength v ^ 3 := pow_le_pow_left₀ (by positivity) hL2 3
      have havg : (edgeLength v ⟨1, by omega⟩ + edgeLength v ⟨0, by omega⟩) / 2 ≤ 2 := by linarith
      have hdiv : (2 * t) ^ 2 / curveLength v ^ 3 ≤ 4 / 8 := by
        calc (2 * t) ^ 2 / curveLength v ^ 3 ≤ 4 / curveLength v ^ 3 := by gcongr
          _ ≤ 4 / 8 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      calc (2 * t) ^ 2 / curveLength v ^ 3 *
            ((edgeLength v ⟨1, by omega⟩ + edgeLength v ⟨0, by omega⟩) / 2)
          ≤ (4 / 8) * 2 := mul_le_mul hdiv havg
              (by linarith [edgeLength_nonneg v ⟨1, by omega⟩, edgeLength_nonneg v ⟨0, by omega⟩])
              (by positivity)
        _ = 1 := by norm_num
    · intro i _ hi
      have hi1 : i.val ≠ 1 := fun hv ↦ hi (Fin.ext hv)
      simp [hh_norm, hi1]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl
  · rw [sobolevForm_apply]
    simp_rw [arcLengthDeriv_zero, real_inner_self_eq_norm_sq,
      sobolevWeight_of_even (by decide : Even 0),
      show ((3 : ℤ) - 2 * ((0 : ℕ) : ℤ)) = (3 : ℤ) by norm_num, zpow_ofNat,
      Finset.sum_add_distrib]
    linarith
  · rw [sobolevForm_apply]
    simp_rw [real_inner_self_eq_norm_sq, sobolevWeight_of_odd (by decide : Odd 1),
      show ((3 : ℤ) - 2 * ((1 : ℕ) : ℤ)) = (1 : ℤ) by norm_num, zpow_one, Finset.sum_add_distrib]
    have hD1_sum : (∑ i : Fin n,
        ‖arcLengthDeriv 1 v h i‖ ^ 2 / curveLength v * edgeLength v i) ≤ 4 := by
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      have h01 : i₀ ≠ i₁ := by
        intro heq; have := congrArg Fin.val heq; simp [i₀, i₁] at this
      have hzero_rest : ∀ i : Fin n, i ∉ ({i₀, i₁} : Finset (Fin n)) →
          ‖arcLengthDeriv 1 v h i‖ ^ 2 / curveLength v * edgeLength v i = 0 := fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have _hi0 : i.val ≠ 0 := fun hv ↦ hi.1 (Fin.ext hv)
        have hi1 : i.val ≠ 1 := fun hv ↦ hi.2 (Fin.ext hv)
        have hni1 : (cyclicNext i).val ≠ 1 := by
          rw [val_cyclicNext]
          by_cases hlt : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · rw [show i.val + 1 = n by omega, Nat.mod_self]; decide
        have hhi : h i = 0 := by rw [hh_apply i, ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hi1]
        have hhni : h (cyclicNext i) = 0 := by
          rw [hh_apply (cyclicNext i), ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hni1]
        rw [arcLengthDeriv_of_odd (by decide : Odd 1), arcLengthDeriv_zero, hhi, hhni]
        simp
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin n)))
        (fun i _ hi ↦ hzero_rest i hi), Finset.sum_pair h01]
      have hterm0 : ‖arcLengthDeriv 1 v h i₀‖ ^ 2 / curveLength v * edgeLength v i₀ ≤ 2 := by
        have hnext0 : cyclicNext i₀ = i₁ := by
          ext; simp [i₀, i₁, val_cyclicNext, Nat.mod_eq_of_lt (show 1 < n by omega)]
        have hh0 : h i₀ = 0 := by rw [hh_apply i₀]; simp [i₀]
        have he0 : edgeLength v i₀ = t ^ 2 := collapseAmbient_edgeLength_zero hd hn t
        have he0_pos : 0 < t ^ 2 := pow_pos ht0 2
        rw [arcLengthDeriv_of_odd (by decide : Odd 1), arcLengthDeriv_zero, hnext0, hh0, sub_zero,
          norm_smul, hh_norm i₁]
        simp only [i₁, ↓reduceIte, he0, Real.norm_of_nonneg (inv_nonneg.mpr he0_pos.le)]
        have hsimp : ((t ^ 2)⁻¹ * (2 * t)) ^ 2 / curveLength v * t ^ 2 = 4 / curveLength v := by
          field_simp [ht0.ne', hL_pos.ne']; ring
        rw [hsimp]
        exact (div_le_iff₀ hL_pos).mpr (by linarith)
      have hterm1 : ‖arcLengthDeriv 1 v h i₁‖ ^ 2 / curveLength v * edgeLength v i₁ ≤ 2 := by
        have hnext1 : (cyclicNext i₁).val = 2 := by
          simp [i₁, val_cyclicNext, Nat.mod_eq_of_lt (show 2 < n by omega)]
        have hh2 : h (cyclicNext i₁) = 0 := by
          rw [hh_apply (cyclicNext i₁), ite_eq_right_iff.mpr fun h1 ↦ by omega]
        have he1_pos : 0 < edgeLength v i₁ := by linarith
        rw [arcLengthDeriv_of_odd (by decide : Odd 1), arcLengthDeriv_zero, hh2, zero_sub,
          norm_smul, norm_neg, hh_norm i₁]
        simp only [i₁, ↓reduceIte, Real.norm_of_nonneg (inv_nonneg.mpr he1_pos.le)]
        have hsimp :
            ((edgeLength v ⟨1, by omega⟩)⁻¹ * (2 * t)) ^ 2 / curveLength v *
              edgeLength v ⟨1, by omega⟩ =
            (2 * t) ^ 2 / (curveLength v * edgeLength v ⟨1, by omega⟩) := by
          field_simp [he1_pos.ne', hL_pos.ne']
        rw [hsimp, div_le_iff₀ (mul_pos hL_pos he1_pos)]
        nlinarith
      linarith
    linarith

/-- For $d \ge 2$, $n \ge 3$, and $m < 2$, `RegularCurveManifold hd hn m` is not metric complete. -/
theorem not_completeSpace_regularCurveManifold_of_lt_two {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n)
    {m : ℕ} (hm : m < 2) :
    ¬ CompleteSpace (RegularCurveManifold hd hn m) := by
  intro hcomp
  let γM : ℝ → RegularCurveManifold hd hn m := fun t ↦
    if ht : 0 < t then
      RegularCurveManifold.ofCurve hd hn m
        (DiscreteRegularCurves.mk (collapseAmbient hd t)
          (collapseAmbient_vertex_ne_next hd hn ht))
    else
      RegularCurveManifold.ofCurve hd hn m (regularPolygon hd hn)
  have hcd_amb : ContDiff ℝ ∞ (collapseAmbient (n := n) hd) :=
    contDiff_const.add ((contDiff_id.pow 2).smul contDiff_const)
  have hderiv_amb : ∀ t : ℝ,
      deriv (collapseAmbient (n := n) hd) t = (2 * t) • collapseDir (n := n) hd := fun t ↦
    ((((hasDerivAt_pow 2 t).smul_const (collapseDir (n := n) hd)).const_add
      (collapseBase (n := n) hd)).congr_deriv (by simp)).deriv
  have hev_amb : ∀ {t : ℝ}, 0 < t →
      (fun s ↦ ((γM s).toCurve : CurveAmbient d n)) =ᶠ[𝓝 t] collapseAmbient (n := n) hd :=
    fun {t} ht ↦ by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [γM, hs]
  let ψ : ℝ → DiscreteRegularCurves d n := fun u ↦
    DiscreteRegularCurves.mk (collapseAmbient hd (Real.exp u))
      (collapseAmbient_vertex_ne_next hd hn (Real.exp_pos u))
  have hψ_cmd : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) 1 ψ := by
    rw [← DiscreteRegularCurves.contMDiff_coe_comp_iff, contMDiff_iff_contDiff,
      show DiscreteRegularCurves.coe ∘ ψ =
        fun u ↦ collapseAmbient (n := n) hd (Real.exp u) from
        funext fun u ↦ DiscreteRegularCurves.coe_mk _ _]
    exact (hcd_amb.comp Real.contDiff_exp).of_le (by simp)
  have hcmd : ∀ t ∈ Ioc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) 1 γM t := fun t ht ↦ by
    have hlog_cmd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 Real.log t :=
      (Real.contDiffAt_log.mpr ht.1.ne').contMDiffAt
    have hcomp_cmd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) 1
        (fun s ↦ RegularCurveManifold.ofCurve hd hn m (ψ (Real.log s))) t :=
      ((RegularCurveManifold.contMDiff_ofCurve hd hn m (k := 1) (ψ (Real.log t))).comp t
        ((hψ_cmd (Real.log t)).comp t hlog_cmd))
    refine hcomp_cmd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht.1] with s hs
    simp only [γM, hs, ↓reduceDIte, ψ, Real.exp_log hs]
  have hvel_le : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, CurveAmbient d n) γM t‖ ≤ (3 : ℝ≥0) := fun t ht ↦ by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, CurveAmbient d n) γM t :=
      (hcmd t ht).mdifferentiableAt one_ne_zero
    have hext : extChartAt 𝓘(ℝ, CurveAmbient d n) (γM t) ∘ γM =ᶠ[𝓝 t]
        collapseAmbient (n := n) hd := by
      filter_upwards [hev_amb ht.1] with s hs
      exact (RegularCurveManifold.extChartAt_apply (γM t) (γM s)).trans hs
    have hvel :=
      (TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hmd)).deriv
    rw [hext.deriv_eq, hderiv_amb t] at hvel
    let w := TauCeti.Manifold.curveVelocity 𝓘(ℝ, CurveAmbient d n) γM t
    have hcast : tangentSpaceCastModel 𝓘(ℝ, CurveAmbient d n) (γM t) w =
        (2 * t) • collapseDir (n := n) hd := hvel.symm
    have hcurv : ((γM t).toCurve : CurveAmbient d n) = collapseAmbient (n := n) hd t := by
      simp [γM, ht.1]
    change ‖w‖ ≤ (3 : ℝ)
    rw [← Real.sqrt_sq (norm_nonneg w), ← real_inner_self_eq_norm_sq,
      RegularCurveManifold.inner_def (γM t) w w, hcast, hcurv]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by
      simpa only [show (3 : ℝ) ^ 2 = 9 by norm_num] using
        collapseAmbient_sobolevForm_le hd hn hm ht.1 ht.2⟩
  have hlip : LipschitzOnWith 3 γM (Ioc 0 1) :=
    TauCeti.IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le ordConnected_Ioc hcmd
      hvel_le
  let seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hseq_mem : ∀ k : ℕ, seq k ∈ Ioc (0 : ℝ) 1 := fun k ↦ by
    dsimp [seq]
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by positivity)⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcauchy : CauchySeq (fun k : ℕ ↦ γM (seq k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq_tendsto.cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hd_le := hlip.dist_le_mul (seq p) (hseq_mem p) (seq q) (hseq_mem q)
    have hpq : dist (seq p) (seq q) < ε / 4 := hN p hp q hq
    calc dist (γM (seq p)) (γM (seq q))
        ≤ (3 : ℝ) * dist (seq p) (seq q) := hd_le
      _ < 3 * (ε / 4) := by gcongr
      _ < ε := by linarith
  obtain ⟨y_lim, hylim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htend_toCurve : Tendsto (fun k : ℕ ↦ ((γM (seq k)).toCurve : CurveAmbient d n))
      atTop (𝓝 (y_lim.toCurve : CurveAmbient d n)) :=
    (DiscreteRegularCurves.isOpenEmbedding_coe.continuous.tendsto y_lim.toCurve).comp
      (((RegularCurveManifold.contMDiff_toCurve (k := 0)).continuous.tendsto y_lim).comp hylim)
  have hseq_eq : (fun k : ℕ ↦ ((γM (seq k)).toCurve : CurveAmbient d n)) =
      fun k : ℕ ↦ collapseAmbient (n := n) hd (seq k) := by
    ext k; simp [γM, (hseq_mem k).1]
  rw [hseq_eq] at htend_toCurve
  have htend_zero : Tendsto (fun k : ℕ ↦ collapseAmbient (n := n) hd (seq k))
      atTop (𝓝 (collapseAmbient (n := n) hd 0)) :=
    (hcd_amb.continuous.tendsto 0).comp hseq_tendsto
  have hlim_eq : (y_lim.toCurve : CurveAmbient d n) = collapseAmbient (n := n) hd 0 :=
    tendsto_nhds_unique htend_toCurve htend_zero
  have hnext0 : cyclicNext (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
    ext; simp [val_cyclicNext, Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hv0 : (y_lim.toCurve : CurveAmbient d n) ⟨0, by omega⟩ =
      (y_lim.toCurve : CurveAmbient d n) (cyclicNext ⟨0, by omega⟩) := by
    rw [hlim_eq, hnext0, collapseAmbient_apply, collapseAmbient_apply]
    simp
  exact y_lim.toCurve.vertex_ne_next ⟨0, by omega⟩ hv0

/-- Geodesic completeness threshold for spaces of discrete regular curves: for $d \ge 2$ and
$n \ge 3$, $(\mathbb{R}_*^{d \times n}, g^m)$ is geodesically complete if and only if $m \ge 2$. -/
theorem isGeodesicallyComplete_regularCurveManifold_iff {d n : ℕ}
    (hd : 2 ≤ d) (hn : 3 ≤ n) (m : ℕ) :
    (∀ p : RegularCurveManifold hd hn m,
      TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, CurveAmbient d n)
        (RegularCurveManifold hd hn m) p) ↔ 2 ≤ m := by
  let p₀ : RegularCurveManifold hd hn m :=
    RegularCurveManifold.ofCurve hd hn m (regularPolygon hd hn)
  rw [← TauCeti.Manifold.isGeodesicallyCompleteAt_iff_forall p₀,
    ← TauCeti.Manifold.completeSpace_iff_isGeodesicallyCompleteAt
      (I := 𝓘(ℝ, CurveAmbient d n)) p₀]
  exact ⟨(fun hcomp ↦ by
      by_contra! hlt
      exact not_completeSpace_regularCurveManifold_of_lt_two hd hn hlt hcomp),
    fun hm ↦ completeSpace_regularCurveManifold_of_two_le hd hn hm⟩

/-- Statement-discrepancy witness for display equation `(1)` (`\label{eq:keyestimate}`,
`main.tex`, lines 245–248): for any $d \ge 2$, $n \ge 3$, and
$m \ge 2$, there exists a smooth curve $\gamma : \mathbb{R} \to \mathbb{R}^{d \times n}$ passing
through the regular $n$-gon $v_0 \in \mathbb{R}_*^{d \times n}$ at $t = 0$ with $\gamma(t) \in
\mathbb{R}_*^{d \times n}$ for all $t \in [0, 1)$, initial velocity $h = \gamma'(0)$, and
$\left|\left.\frac{\mathrm{d}}{\mathrm{d}t}\log |e_i(\gamma(t))|\right|_{t=0}\right| >
2^{-(m-1)} g_{v_0}^m(h, h)$ for every edge $i \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem exists_counterexample_unrooted_keyEstimate {d n m : ℕ}
    (hd : 2 ≤ d) (hn : 3 ≤ n) (hm : 2 ≤ m) :
    ∃ (v₀ : DiscreteRegularCurves d n) (γ : ℝ → CurveAmbient d n) (h : CurveAmbient d n),
      ContDiff ℝ ∞ γ ∧
      γ 0 = (v₀ : CurveAmbient d n) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ discreteRegularCurvesOpens d n) ∧
      HasDerivAt γ h 0 ∧
      ∀ i : Fin n, ∃ dlog : ℝ,
        HasDerivAt (fun t ↦ Real.log (edgeLength (γ t) i)) dlog 0 ∧
        (1 / (2 : ℝ) ^ (m - 1)) * sobolevForm m (v₀ : CurveAmbient d n) h h < |dlog| := by
  let v₀ : DiscreteRegularCurves d n := regularPolygon hd hn
  let vc : CurveAmbient d n := v₀
  let q : ℝ := sobolevForm m vc vc vc
  have hq_nonneg : 0 ≤ q := sobolevForm_self_nonneg m vc vc
  let ε : ℝ := 1 / (q + 1)
  have hε_pos : 0 < ε := by positivity
  let γ : ℝ → CurveAmbient d n := fun t ↦ (1 + ε * t) • vc
  let h : CurveAmbient d n := ε • vc
  refine ⟨v₀, γ, h, ?_, by simp [γ, vc], ?_, ?_, fun i ↦ ⟨ε, ?_, ?_⟩⟩
  · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).smul contDiff_const
  · intro t ht
    rw [mem_discreteRegularCurvesOpens]
    intro i heq
    have hc : 1 + ε * t ≠ 0 := by nlinarith [ht.1]
    exact v₀.vertex_ne_next i ((smul_right_injective _ hc) heq)
  · have hlin : HasDerivAt (fun t : ℝ ↦ 1 + ε * t) ε 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε |>.const_add 1
    simpa [γ, h] using hlin.smul_const vc
  · have hlin : HasDerivAt (fun t : ℝ ↦ 1 + ε * t) ε 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε |>.const_add 1
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + ε * t)) ε 0 := by
      simpa using hlin.log (by norm_num : (1 + ε * 0 : ℝ) ≠ 0)
    have hlog_add :
        HasDerivAt (fun t : ℝ ↦ Real.log (1 + ε * t) + Real.log (edgeLength vc i)) ε 0 := by
      simpa using hlog1.add_const (Real.log (edgeLength vc i))
    have hev : (fun t : ℝ ↦ Real.log (1 + ε * t) + Real.log (edgeLength vc i)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ Real.log (edgeLength (γ t) i) := by
      have hopen : IsOpen {t : ℝ | 0 < 1 + ε * t} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id'))
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (by simp)) fun t (ht : 0 < 1 + ε * t) ↦ ?_
      have hedge : edgeLength (γ t) i = (1 + ε * t) * edgeLength vc i := by
        rw [edgeLength_apply, curveEdge_apply, PiLp.smul_apply, PiLp.smul_apply, ← smul_sub,
          norm_smul, Real.norm_of_nonneg ht.le, ← curveEdge_apply, ← edgeLength_apply]
      rw [hedge, Real.log_mul ht.ne' (edgeLength_pos v₀ i).ne']
    exact hlog_add.congr_of_eventuallyEq hev.symm
  · have hform : sobolevForm m vc h h = ε ^ 2 * q := by
      rw [← sobolevFormCLM_apply]
      simp only [h, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        sobolevFormCLM_apply]
      ring
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
      have hm1 : 1 ≤ m - 1 := by omega
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm1
    have hinv_le : 1 / (2 : ℝ) ^ (m - 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hεq : ε * q < 1 := by
      dsimp only [ε]
      rw [one_div_mul_eq_div, div_lt_one (by positivity)]
      linarith
    rw [hform, abs_of_pos hε_pos]
    have h1 : (1 / (2 : ℝ) ^ (m - 1)) * (ε ^ 2 * q) ≤ 1 * (ε ^ 2 * q) :=
      mul_le_mul_of_nonneg_right hinv_le (by positivity)
    have h2 : ε ^ 2 * q = ε * (ε * q) := by ring
    nlinarith

end

end Papers.arxiv_2510_24593
