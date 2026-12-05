module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Johann S. Brauchart, "On the
   lower bounds for the spherical cap discrepancy", arXiv:2502.15984,
   https://arxiv.org/abs/2502.15984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2502_15984.StolarskyBeck

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Geometric Corollaries and Discrepancy of $s$-Dimensional Sets and Curves

Formalizes Section 3 and Section 4 of Dmitriy
Bilyk and Johann S. Brauchart, *On the lower bounds for the spherical cap discrepancy*
(`arXiv:2502.15984`):
1. **Single-term geometric lower bounds**:
   * General single-degree lower bound (`sphericalCapDiscrepancy_sq_ge_single_term`).
   * **Proposition 3** (`\label{prop:m1}`, `sphericalCapDiscrepancy_ge_centroid`): lower bound in
     terms of the Euclidean norm of the center of mass, plus characterization of balanced
     configurations as spherical $1$-designs (`centroid_eq_zero_iff_isSphericalDesign_one`).
   * **Proposition 4** (`\label{prop:m2}`, `sphericalCapDiscrepancy_sq_ge_frame_potential`): lower
     bound in terms of the normalized frame potential.
2. **Discrepancy of sets of arbitrary Hausdorff dimension $s \in [0, d)$ and rectifiable curves**:
   * Series expansion (`\label{eq:discrepancy.formula.021}`, `hausdorffCapDiscrepancy_sq_eq_tsum`).
   * **Theorem 5** (`\label{thm:sdimensional}`, `hausdorffCapDiscrepancy_lower_bound`): lower bound
     $c_{d,s} (\mathcal{H}_s(\mathbf{X}) / a(\mathbf{X}, s))^{-(d+1)/(2(d-s))}$ for lower
     Ahlfors–David regular sets $\mathbf{X} \subseteq \mathbb{S}^d$ with $\mathcal{H}_s(\mathbf{X})
     \ge 1$.
   * Variation bound $\mathcal{H}_1(\Gamma) \le V_0^1(\gamma)$, automatic lower Ahlfors–David
     regularity with $a(\Gamma, 1) \ge 1/2$, and **Corollary 6**
     (`curve_hausdorffCapDiscrepancy_lower_bound`) for rectifiable curves $\Gamma \subseteq
     \mathbb{S}^d$ of length $\ell(\Gamma) \ge 1$.

## Main declarations

* `Papers.arxiv_2502_15984.sphericalCapDiscrepancy_sq_ge_single_term`,
  `Papers.arxiv_2502_15984.sphericalCapDiscrepancy_ge_centroid`,
  `Papers.arxiv_2502_15984.centroid_eq_zero_iff_isSphericalDesign_one`,
  `Papers.arxiv_2502_15984.double_integral_inner_sq`,
  `Papers.arxiv_2502_15984.sphericalCapDiscrepancy_sq_ge_frame_potential`.
* `Papers.arxiv_2502_15984.hausdorffCapDiscrepancy_sq_eq_tsum`,
  `Papers.arxiv_2502_15984.hausdorffCapDiscrepancy_lower_bound`,
  `Papers.arxiv_2502_15984.hausdorffMeasure_one_le_eVariationOn`,
  `Papers.arxiv_2502_15984.isRectifiableCurve_isLowerAhlforsDavidRegular`,
  `Papers.arxiv_2502_15984.curve_hausdorffCapDiscrepancy_lower_bound`.

## Source correspondence

* `Lower_bound_spherical_discrepancy_d_sphere_03.tex` (`arXiv:2502.15984`):
  Section 3 and Section 4 (`\label{sec:dimension}`, Corollary 6).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_15984

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

/-! ### Section 1: Geometric corollaries (centroid and frame potential bounds) -/

/-- Any single degree $m \ge 1$ in the series expansion bounds the squared spherical cap
$\mathbb{L}_2$-discrepancy from below:
$$\left(D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)\right)^2
  \ge \sqrt{2}\,C_d \frac{-(-1/2)_m}{m!}
    \left( \frac{1}{N^2} \sum_{j,k=1}^N \langle \mathbf{x}_j, \mathbf{x}_k \rangle^m
      - \iint_{\mathbb{S}^d \times \mathbb{S}^d} \langle \mathbf{u}, \mathbf{v} \rangle^m
        \, d\sigma_d \, d\sigma_d \right).$$ -/
theorem sphericalCapDiscrepancy_sq_ge_single_term {d N m : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hm : 1 ≤ m) (x : Fin N → SpherePt d) :
    Real.sqrt 2 * stolarskyConst d * binomCoeff 1 m *
        ((1 / (N : ℝ) ^ 2) *
            (∑ j : Fin N, ∑ k : Fin N,
              ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) -
          ∫ u : SpherePt d, ∫ v : SpherePt d,
            ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
              (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m
            ∂uniformSphere d ∂uniformSphere d) ≤
      (sphericalCapDiscrepancy x) ^ 2 := by
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  rw [sphericalCapDiscrepancy_sq_eq_tsum hd hN x, mul_assoc (Real.sqrt 2 * stolarskyConst d)]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.sqrt_nonneg 2) (stolarskyConst_pos (by omega)).le)
  let f : ℕ → ℝ := fun k ↦
    binomCoeff 1 (k + 1) *
      ((1 / (N : ℝ) ^ 2) *
          (∑ j : Fin N, ∑ l : Fin N,
            ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
              (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)) -
        ∫ u : SpherePt d, ∫ v : SpherePt d,
          ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)
          ∂uniformSphere d ∂uniformSphere d)
  have hf_sum : Summable f := by
    refine (summable_binomCoeff_mul_zonalMoment_diff (by omega : 1 ≤ d)
      zero_lt_one (by norm_num) (empiricalSphereMeasure x)).congr fun k ↦ ?_
    dsimp only [f]
    rw [zonalMomentEnergy_empiricalSphereMeasure, zonalMomentEnergy_def]
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    mul_nonneg (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le
      (empirical_inner_pow_sub_integral_nonneg hd hN x (k + 1))
  have hle := hf_sum.le_tsum (m - 1) fun j _ ↦ hf_nn j
  dsimp only [f] at hle
  rwa [show m - 1 + 1 = m by omega] at hle

/-- **Proposition 3**: Center-of-mass lower bound for the spherical cap
$\mathbb{L}_2$-discrepancy. For any $d \ge 2$, $N \ge 2$, and $\mathbf{x}_1, \dots, \mathbf{x}_N
\in \mathbb{S}^d$,
$$D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)
  \ge \sqrt{\frac{C_d}{\sqrt{2}}} \, \left\| \frac{1}{N} \sum_{j=1}^N \mathbf{x}_j \right\|.$$ -/
theorem sphericalCapDiscrepancy_ge_centroid {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (x : Fin N → SpherePt d) :
    Real.sqrt (stolarskyConst d / Real.sqrt 2) *
        ‖(1 / (N : ℝ)) • ∑ j : Fin N, (x j : EuclideanSpace ℝ (Fin (d + 1)))‖ ≤
      sphericalCapDiscrepancy x := by
  have h1 := sphericalCapDiscrepancy_sq_ge_single_term hd (by omega : 1 ≤ N) le_rfl x
  have hb1 : binomCoeff 1 1 = 1 / 2 := by
    rw [binomCoeff_def, pochhammer_one]
    norm_num
  have hcoef : Real.sqrt 2 * stolarskyConst d * (1 / 2 : ℝ) =
      stolarskyConst d / Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hs2]
    rw [sq, Real.mul_self_sqrt two_pos.le]
    ring
  have hnorm_sq : ‖(1 / (N : ℝ)) • ∑ j : Fin N, (x j : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      (1 / (N : ℝ) ^ 2) *
        ∑ j : Fin N, ∑ k : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, sum_inner, inner_sum]
    rw [Finset.sum_comm, ← mul_assoc, one_div_mul_one_div, sq]
  rw [hb1, hcoef, double_integral_inner_pow_odd odd_one, sub_zero] at h1
  simp only [pow_one] at h1
  rw [← hnorm_sq] at h1
  have hC_nn : 0 ≤ stolarskyConst d / Real.sqrt 2 :=
    div_nonneg (stolarskyConst_pos (by omega)).le (Real.sqrt_nonneg 2)
  have hsq := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (sphericalCapDiscrepancy_nonneg x), Real.sqrt_mul hC_nn,
    Real.sqrt_sq (norm_nonneg _)] at hsq

/-- Remark following Proposition 3: for $d \ge 1$ and $N \ge 1$, the centroid
$\frac{1}{N} \sum_{j=1}^N \mathbf{x}_j$ vanishes if and only if $\mathbf{x}_1, \dots, \mathbf{x}_N$
is a spherical $1$-design. -/
theorem centroid_eq_zero_iff_isSphericalDesign_one {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → SpherePt d) :
    (1 / (N : ℝ)) • (∑ j : Fin N, (x j : EuclideanSpace ℝ (Fin (d + 1)))) = 0 ↔
      IsSphericalDesign 1 x := by
  have _ := hd
  have _ := hN
  have hint_coord : ∀ i : Fin (d + 1),
      (∫ u : SpherePt d, (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp i ∂uniformSphere d) = 0 := by
    intro i
    let ei : SpherePt d := ⟨EuclideanSpace.single i 1, by simp⟩
    have hcoord : ∀ u : SpherePt d,
        (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp i =
          ⟪(u : EuclideanSpace ℝ (Fin (d + 1))), (ei : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 1 := by
      intro u
      simp [ei, EuclideanSpace.inner_single_right]
    simp_rw [hcoord]
    exact integral_inner_pow_odd odd_one ei
  constructor
  · intro hzero
    rw [isSphericalDesign_iff]
    intro p hp
    have hp_decomp : p =
        MvPolynomial.C (p.coeff 0) +
          ∑ i : Fin (d + 1),
            MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
      refine MvPolynomial.ext _ _ fun m ↦ ?_
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
        MvPolynomial.coeff_sum]
      by_cases hm0 : m = 0
      · subst hm0
        rw [ite_eq_left rfl]
        have hsum0 : ∑ i : Fin (d + 1),
            (MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i).coeff 0 = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        rw [hsum0, add_zero]
      · rw [ite_eq_right (Ne.symm hm0), zero_add]
        by_cases hms : ∃ i : Fin (d + 1), m = Finsupp.single i 1
        · obtain ⟨i₀, rfl⟩ := hms
          rw [Finset.sum_eq_single i₀]
          · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          · intro j _ hj
            have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i₀ 1 := fun heq ↦
              hj (Finsupp.single_left_injective one_ne_zero heq)
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right hne, mul_zero]
          · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
        · push Not at hms
          have hsum0 : ∑ i : Fin (d + 1),
              (MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i).coeff m = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, ite_eq_right (hms i).symm, mul_zero]
          rw [hsum0]
          by_contra hcoeff_ne
          have hmem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
          have hdeg_le : (m.sum fun _ e ↦ e) ≤ 1 :=
            (MvPolynomial.le_totalDegree hmem).trans hp
          obtain ⟨i₀, hi₀⟩ : ∃ i, m i ≠ 0 := by
            by_contra hall; push Not at hall
            exact hm0 (Finsupp.ext hall)
          have hmi₀_ge : 1 ≤ m i₀ := Nat.one_le_iff_ne_zero.mpr hi₀
          have hsum_eq : (m.sum fun _ e ↦ e) = ∑ i : Fin (d + 1), m i := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          rw [hsum_eq] at hdeg_le
          have hmi₀_le : m i₀ ≤ ∑ i : Fin (d + 1), m i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
          have hmi₀_eq : m i₀ = 1 := le_antisymm (hmi₀_le.trans hdeg_le) hmi₀_ge
          have hother : ∀ j : Fin (d + 1), j ≠ i₀ → m j = 0 := by
            intro j hj
            by_contra hj0
            have hj1 : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hj0
            have hpair : m i₀ + m j ≤ ∑ i : Fin (d + 1), m i := by
              rw [← Finset.sum_pair hj.symm]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ Nat.zero_le _
            omega
          refine hms i₀ (Finsupp.ext fun j ↦ ?_)
          by_cases hj : j = i₀
          · subst hj; simp [hmi₀_eq]
          · simp [hj, hother j hj]
    have heval_lin : ∀ w : EuclideanSpace ℝ (Fin (d + 1)),
        MvPolynomial.eval (fun i ↦ w.ofLp i) p =
          p.coeff 0 +
            ∑ i : Fin (d + 1), p.coeff (Finsupp.single i 1) * w.ofLp i := by
      intro w
      conv_lhs => rw [hp_decomp]
      simp
    simp_rw [heval_lin]
    have hcoord_zero : ∀ i : Fin (d + 1),
        (1 / (N : ℝ)) * (∑ j : Fin N, (x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp i) = 0 := by
      intro i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v.ofLp i) hzero
      simpa [PiLp.smul_apply, PiLp.zero_apply] using hi
    have hlhs : (1 / (N : ℝ)) *
        (∑ j : Fin N,
          (p.coeff 0 +
            ∑ i : Fin (d + 1),
              p.coeff (Finsupp.single i 1) *
                (x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp i)) =
        p.coeff 0 := by
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, ← mul_assoc, one_div_mul_cancel hN_ne, one_mul, Finset.sum_comm,
        Finset.mul_sum]
      have hsum0 : ∑ i : Fin (d + 1),
          (1 / (N : ℝ)) *
            ∑ j : Fin N,
              p.coeff (Finsupp.single i 1) *
                (x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← Finset.mul_sum, mul_left_comm, hcoord_zero i, mul_zero]
      rw [hsum0, add_zero]
    have hrhs : (∫ u : SpherePt d,
        (p.coeff 0 +
          ∑ i : Fin (d + 1),
            p.coeff (Finsupp.single i 1) *
              (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp i)
        ∂uniformSphere d) = p.coeff 0 := by
      have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
          Integrable (fun u : SpherePt d ↦
            p.coeff (Finsupp.single i 1) *
              (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp i) (uniformSphere d) := fun i _ ↦
        (integrable_continuous_sphere
          ((continuous_apply i).comp
            ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))).const_mul _
      have hsum_int : Integrable (fun u : SpherePt d ↦
          ∑ i : Fin (d + 1),
            p.coeff (Finsupp.single i 1) *
              (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp i) (uniformSphere d) :=
        integrable_finsetSum _ hint_term
      rw [integral_add (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul,
        integral_finsetSum _ hint_term]
      simp_rw [integral_const_mul, hint_coord, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hlhs, hrhs]
  · intro hdes
    rw [isSphericalDesign_iff] at hdes
    ext i
    have hi := hdes (MvPolynomial.X i) (by simp)
    simp only [MvPolynomial.eval_X, hint_coord i] at hi
    simpa [PiLp.smul_apply, PiLp.zero_apply] using hi

/-- Second zonal moment identity on $\mathbb{S}^d$ ($d \ge 1$):
$$\int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \langle \mathbf{x}, \mathbf{y} \rangle^2
  \, d\sigma_d(\mathbf{x}) \, d\sigma_d(\mathbf{y}) = \frac{1}{d + 1}.$$ -/
theorem double_integral_inner_sq {d : ℕ} (hd : 1 ≤ d) :
    (∫ x : SpherePt d, ∫ y : SpherePt d,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2
        ∂uniformSphere d ∂uniformSphere d) =
      1 / ((d : ℝ) + 1) := by
  have h := double_integral_inner_pow_even hd 1
  rw [mul_one, pochhammer_one, pochhammer_one] at h
  rw [h]
  field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]

/-- **Proposition 4**: Frame-potential lower bound for the squared spherical
cap $\mathbb{L}_2$-discrepancy. For any $d \ge 2$, $N \ge 2$, and $\mathbf{x}_1, \dots,
\mathbf{x}_N \in \mathbb{S}^d$,
$$\left(D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)\right)^2
  \ge \frac{C_d}{4\sqrt{2}} \left( \frac{1}{N^2} \sum_{j,k=1}^N
    \langle \mathbf{x}_j, \mathbf{x}_k \rangle^2 - \frac{1}{d + 1} \right).$$ -/
theorem sphericalCapDiscrepancy_sq_ge_frame_potential {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (x : Fin N → SpherePt d) :
    (stolarskyConst d / (4 * Real.sqrt 2)) *
        ((1 / (N : ℝ) ^ 2) *
            (∑ j : Fin N, ∑ k : Fin N,
              ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2) -
          1 / ((d : ℝ) + 1)) ≤
      (sphericalCapDiscrepancy x) ^ 2 := by
  have h2 := sphericalCapDiscrepancy_sq_ge_single_term hd (by omega : 1 ≤ N) (by norm_num : 1 ≤ 2) x
  have hb2 : binomCoeff 1 2 = 1 / 8 := by
    rw [binomCoeff_def, show (2 : ℕ) = 1 + 1 by rfl, pochhammer_succ, pochhammer_one]
    norm_num
  have hcoef : Real.sqrt 2 * stolarskyConst d * (1 / 8 : ℝ) =
      stolarskyConst d / (4 * Real.sqrt 2) := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hs2]
    rw [sq, Real.mul_self_sqrt two_pos.le]
    ring
  rwa [hb2, hcoef, double_integral_inner_sq (by omega : 1 ≤ d)] at h2

/-! ### Section 2: Discrepancy of $s$-dimensional Hausdorff sets and rectifiable curves -/

/-- Any subset $\mathbf{X} \subseteq \mathbb{S}^d$ with $s \ge 0$ and $\mathcal{H}_s(\mathbf{X})
\ge 1$ (measured via `μH[s].real X`) has $0 < \mathcal{H}_s(\mathbf{X}) < \infty$ and Hausdorff
dimension $\dim_{\mathrm{H}}(\mathbf{X}) = s$. -/
theorem dimH_eq_of_one_le_hausdorffMeasure_real {d : ℕ} {s : ℝ} (hs0 : 0 ≤ s)
    {X : Set (SpherePt d)} (h1 : 1 ≤ μH[s].real X) :
    0 < μH[s] X ∧ μH[s] X ≠ ⊤ ∧ dimH X = ENNReal.ofReal s := by
  rw [measureReal_def] at h1
  have hne0 : μH[s] X ≠ 0 := fun h0 ↦ by rw [h0, ENNReal.toReal_zero] at h1; linarith
  have hfin : μH[s] X ≠ ⊤ := fun htop ↦ by rw [htop, ENNReal.toReal_top] at h1; linarith
  let snn : ℝ≥0 := ⟨s, hs0⟩
  have hs_coe : (snn : ℝ) = s := rfl
  have hdim : dimH X = (snn : ℝ≥0∞) := by
    refine dimH_of_hausdorffMeasure_ne_zero_ne_top ?_ ?_
    · rwa [hs_coe]
    · rwa [hs_coe]
  refine ⟨pos_iff_ne_zero.mpr hne0, hfin, ?_⟩
  rw [hdim, ENNReal.ofReal_eq_coe_nnreal hs0]
  rfl

/-- **Series representation of squared Hausdorff spherical cap discrepancy**: for $d \ge 2$ and
$\mathbf{X} \subseteq \mathbb{S}^d$ with
$0 < \mathcal{H}_s(\mathbf{X}) < \infty$,
$$\left(D_{\mathbb{L}_2, s}^{\mathrm{C}}(\mathbf{X})\right)^2
  = \sqrt{2}\,C_d \sum_{m=1}^\infty \frac{-(-1/2)_m}{m!}
    \big(I_m(\mu_{\mathbf{X}}) - I_m(\sigma_d)\big).$$ -/
theorem hausdorffCapDiscrepancy_sq_eq_tsum {d : ℕ} (hd : 2 ≤ d) {s : ℝ} {X : Set (SpherePt d)}
    (hpos : 0 < μH[s] X) (hfin : μH[s] X ≠ ⊤) :
    (hausdorffCapDiscrepancy s X) ^ 2 =
      Real.sqrt 2 * stolarskyConst d *
        ∑' k : ℕ, binomCoeff 1 (k + 1) *
          (zonalMomentEnergy (k + 1) (normalizedHausdorffMeasure s X) -
            zonalMomentEnergy (k + 1) (uniformSphere d)) := by
  let _ : IsProbabilityMeasure (normalizedHausdorffMeasure s X) :=
    isProbabilityMeasure_normalizedHausdorffMeasure hpos hfin
  rw [hausdorffCapDiscrepancy_eq_measureCapDiscrepancy]
  exact measureCapDiscrepancy_sq_eq_tsum (by omega : 1 ≤ d) (normalizedHausdorffMeasure s X)

/-- Local ball lower bound on the even zonal moment energy $I_{2r}(\mu_{\mathbf{X}})$ under lower
Ahlfors–David regularity: for $s \ge 0$, $1 \le \mathcal{H}_s(\mathbf{X}) < \infty$, and $r \ge 1$,
$$I_{2r}(\mu_{\mathbf{X}})
  \ge \frac{a(\mathbf{X}, s)}{2 \cdot 2^{s/2} \, \mathcal{H}_s(\mathbf{X})} \, r^{-s/2}.$$ -/
theorem zonalMomentEnergy_even_normalizedHausdorffMeasure_ge {d : ℕ} {s a : ℝ} (hs0 : 0 ≤ s)
    {X : Set (SpherePt d)} (h1 : 1 ≤ μH[s].real X) (hreg : IsLowerAhlforsDavidRegular s a X)
    {r : ℕ} (hr : 1 ≤ r) :
    (a / (2 * (2 : ℝ) ^ (s / 2) * μH[s].real X)) * (1 / (r : ℝ) ^ (s / 2)) ≤
      zonalMomentEnergy (2 * r) (normalizedHausdorffMeasure s X) := by
  obtain ⟨hpos, hfin, -⟩ := dimH_eq_of_one_le_hausdorffMeasure_real hs0 h1
  let μX := normalizedHausdorffMeasure s X
  let _ : IsProbabilityMeasure μX := isProbabilityMeasure_normalizedHausdorffMeasure hpos hfin
  obtain ⟨ha_pos, hreg_real⟩ := (isLowerAhlforsDavidRegular_iff_real hfin).mp hreg
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have h2r_gt_one : 1 < Real.sqrt (2 * (r : ℝ)) := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  set ε : ℝ := 1 / Real.sqrt (2 * (r : ℝ))
  have hε_mem : ε ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [ε]
    exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr h2r_gt_one⟩
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (4 * (r : ℝ))) ^ (2 * r) := by
    have ha_ge : -2 ≤ -(1 / (4 * (r : ℝ))) := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hle1 : 1 / (4 * (r : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have hb := one_add_mul_le_pow ha_ge (2 * r)
    rw [Nat.cast_mul, Nat.cast_ofNat,
      show 1 + (2 * (r : ℝ)) * -(1 / (4 * (r : ℝ))) = 1 / 2 by field_simp [hr_pos.ne']; ring,
      show 1 + -(1 / (4 * (r : ℝ))) = 1 - 1 / (4 * (r : ℝ)) by ring] at hb
    exact hb
  have hball_pt : ∀ (x y : SpherePt d), y ∈ Metric.ball x ε →
      (1 / 2 : ℝ) ≤
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r) := by
    intro x y hy
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hy
    have hsq_lt : ‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
        (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
    have hε_sq : ε ^ 2 = 1 / (2 * (r : ℝ)) := by
      dsimp only [ε]
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [norm_sub_sq_spherePt, hε_sq] at hsq_lt
    have hip_gt : 1 - 1 / (4 * (r : ℝ)) <
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
      have : 2 * ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ > 2 - 1 / (2 * (r : ℝ)) := by linarith
      have hd2 : 1 - 1 / (4 * (r : ℝ)) = (2 - 1 / (2 * (r : ℝ))) / 2 := by
        field_simp [hr_pos.ne']; ring
      linarith
    have hbase_nn : 0 ≤ 1 - 1 / (4 * (r : ℝ)) := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      rw [sub_nonneg]; exact (div_le_one (by positivity)).mpr (by linarith)
    exact hbern.trans (pow_le_pow_left₀ hbase_nn hip_gt.le (2 * r))
  set J : SpherePt d → ℝ := fun x ↦
    ∫ y : SpherePt d,
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r) ∂μX
  have hJ_nn : ∀ x : SpherePt d, 0 ≤ J x := fun x ↦
    integral_nonneg fun y ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) r
  have hJ_cont : Continuous J := by
    simpa only [Measure.restrict_univ, J] using
      continuous_parametric_integral_of_continuous (μ := μX)
        (f := fun x y : SpherePt d ↦
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r))
        (by fun_prop) isCompact_univ
  set c₀ : ℝ := (a / (2 * (2 : ℝ) ^ (s / 2) * μH[s].real X)) * (1 / (r : ℝ) ^ (s / 2))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hJ_ge_on_X : ∀ x ∈ X, c₀ ≤ J x := by
    intro x hx
    have hind_le : ∀ y : SpherePt d,
        (Metric.ball x ε).indicator (fun _ ↦ (1 / 2 : ℝ)) y ≤
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r) := by
      intro y
      by_cases hy : y ∈ Metric.ball x ε
      · rw [Set.indicator_of_mem hy]; exact hball_pt x y hy
      · rw [Set.indicator_of_notMem hy, pow_mul]; exact pow_nonneg (sq_nonneg _) r
    have hint_ind : Integrable ((Metric.ball x ε).indicator (fun _ ↦ (1 / 2 : ℝ))) μX :=
      (integrable_const (1 / 2 : ℝ)).indicator isOpen_ball.measurableSet
    have hint_rhs : Integrable (fun y : SpherePt d ↦
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r)) μX :=
      integrable_continuous_sphere (by fun_prop)
    have hmono := integral_mono hint_ind hint_rhs hind_le
    rw [integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
      mul_comm _ (1 / 2 : ℝ)] at hmono
    have hball_meas : μX.real (Metric.ball x ε) =
        μH[s].real (Metric.ball x ε ∩ X) / μH[s].real X := by
      dsimp only [μX]
      rw [measureReal_def, measureReal_def, measureReal_def, normalizedHausdorffMeasure_def,
        _root_.smul_apply, Measure.restrict_apply isOpen_ball.measurableSet, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
    rw [hball_meas] at hmono
    have hadr := hreg_real x hx ε hε_mem
    have hε_rpow : ε ^ s = 1 / ((2 : ℝ) ^ (s / 2) * (r : ℝ) ^ (s / 2)) := by
      dsimp only [ε]
      rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * s = s / 2 by ring,
        Real.mul_rpow two_pos.le hr_pos.le]
    calc c₀ = (1 / 2 : ℝ) * ((a * ε ^ s) / μH[s].real X) := by
          dsimp only [c₀]
          rw [hε_rpow]
          field_simp [(by linarith : μH[s].real X ≠ 0),
            (Real.rpow_pos_of_pos two_pos (s / 2)).ne',
            (Real.rpow_pos_of_pos hr_pos (s / 2)).ne']
      _ ≤ (1 / 2 : ℝ) * (μH[s].real (Metric.ball x ε ∩ X) / μH[s].real X) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hadr (by linarith)) (by norm_num)
      _ ≤ J x := hmono
  let S : Set (SpherePt d) := {x : SpherePt d | c₀ ≤ J x}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const hJ_cont).measurableSet
  have hX_sub_S : X ⊆ S := fun x hx ↦ hJ_ge_on_X x hx
  have hind_J : ∀ x : SpherePt d, S.indicator (fun _ ↦ c₀) x ≤ J x := by
    intro x
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]; exact hxS
    · rw [Set.indicator_of_notMem hxS]; exact hJ_nn x
  have houter := integral_mono (μ := μX) ((integrable_const c₀).indicator hS_meas)
    (integrable_continuous_sphere hJ_cont) hind_J
  rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul] at houter
  have hμX_S : μX.real S = 1 := by
    dsimp only [μX]
    rw [measureReal_def, normalizedHausdorffMeasure_def, _root_.smul_apply,
      Measure.restrict_apply hS_meas, inter_eq_self_of_subset_right hX_sub_S, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos.ne' hfin, ENNReal.toReal_one]
  rw [hμX_S, one_mul] at houter
  rwa [zonalMomentEnergy_def]

/-- **Theorem 5**: Discrepancy lower bound for lower Ahlfors–David
regular sets of Hausdorff dimension $s \in [0, d)$ on $\mathbb{S}^d$ ($d \ge 2$). There exists a
constant $c_{d,s} > 0$ depending only on $d$ and $s$ such that for every $\mathbf{X} \subseteq
\mathbb{S}^d$ of Hausdorff dimension $s$ with $\mathcal{H}_s(\mathbf{X}) \ge 1$ and lower ADR
constant $a > 0$,
$$D_{\mathbb{L}_2, s}^{\mathrm{C}}(\mathbf{X})
  \ge c_{d,s} \left( \frac{\mathcal{H}_s(\mathbf{X})}{a} \right)^{-\frac{d+1}{2(d-s)}}.$$ -/
theorem hausdorffCapDiscrepancy_lower_bound {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs0 : 0 ≤ s) (hsd : s < (d : ℝ)) :
    ∃ c > 0, ∀ (X : Set (SpherePt d)) {a : ℝ},
      dimH X = ENNReal.ofReal s →
      1 ≤ μH[s].real X →
      IsLowerAhlforsDavidRegular s a X →
        c * (μH[s].real X / a) ^ (-(((d : ℝ) + 1) / (2 * ((d : ℝ) - s)))) ≤
          hausdorffCapDiscrepancy s X := by
  have hds_pos : 0 < (d : ℝ) - s := sub_pos.mpr hsd
  let c_s : ℝ := 1 / (2 * (2 : ℝ) ^ (s / 2))
  have hc_s_pos : 0 < c_s := by dsimp only [c_s]; positivity
  let β_d : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2)
  have hβ_pos : 0 < β_d := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by norm_num))
  let Λ : ℝ := max ((2 : ℝ) ^ (2 * s / ((d : ℝ) - s)))
    ((2 * β_d / c_s) ^ (2 / ((d : ℝ) - s)))
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let K_sq : ℝ := Real.sqrt 2 * stolarskyConst d * (c_s / 2) *
    ((2 : ℝ) ^ (-s / 2) / (16 * Real.sqrt Real.pi)) *
    (1 / (2 * Λ) ^ ((1 + s) / 2))
  have hK_sq_pos : 0 < K_sq := by
    dsimp only [K_sq]
    exact mul_pos
      (mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos)
        (stolarskyConst_pos (by omega))) (by positivity)) (by positivity))
      (by positivity)
  refine ⟨Real.sqrt K_sq, Real.sqrt_pos.mpr hK_sq_pos, ?_⟩
  intro X a _hdim h1 hreg
  obtain ⟨hpos, hfin, -⟩ := dimH_eq_of_one_le_hausdorffMeasure_real hs0 h1
  let μX := normalizedHausdorffMeasure s X
  let _ : IsProbabilityMeasure μX := isProbabilityMeasure_normalizedHausdorffMeasure hpos hfin
  obtain ⟨ha_pos, hreg_real⟩ := (isLowerAhlforsDavidRegular_iff_real hfin).mp hreg
  have hne : X.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x₀, hx₀⟩ := hne
  set Q : ℝ := μH[s].real X / a
  have hQ_pos : 0 < Q := div_pos (by linarith) ha_pos
  have hQ_ge : (2 : ℝ) ^ (-s) ≤ Q := by
    have hb := hreg_real x₀ hx₀ (1 / 2) (by norm_num)
    have hle_tot : μH[s].real (Metric.ball x₀ (1 / 2) ∩ X) ≤ μH[s].real X :=
      measureReal_mono inter_subset_right hfin
    have h2s : (1 / 2 : ℝ) ^ s = (2 : ℝ) ^ (-s) := by
      rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
    rw [h2s] at hb
    dsimp only [Q]
    rw [le_div_iff₀ ha_pos, mul_comm]
    exact hb.trans hle_tot
  set xQ : ℝ := Λ * Q ^ (2 / ((d : ℝ) - s))
  have hxQ_ge_one : 1 ≤ xQ := by
    have h1_le : (2 : ℝ) ^ (2 * s / ((d : ℝ) - s)) *
        ((2 : ℝ) ^ (-s)) ^ (2 / ((d : ℝ) - s)) ≤ xQ := by
      dsimp only [xQ]
      exact mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow (by positivity) hQ_ge (by positivity))
        (by positivity) hΛ_pos.le
    have hcancel : (2 : ℝ) ^ (2 * s / ((d : ℝ) - s)) *
        ((2 : ℝ) ^ (-s)) ^ (2 / ((d : ℝ) - s)) = 1 := by
      rw [← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
        show 2 * s / ((d : ℝ) - s) + -s * (2 / ((d : ℝ) - s)) = 0 by
          field_simp [hds_pos.ne']; ring,
        Real.rpow_zero]
    rwa [hcancel] at h1_le
  set M : ℕ := ⌈xQ⌉₊
  have hM_ge_xQ : xQ ≤ (M : ℝ) := Nat.le_ceil xQ
  have hM1 : 1 ≤ M := by
    have : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one (hxQ_ge_one.trans hM_ge_xQ)
    exact_mod_cast this
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_le_2xQ : (M : ℝ) ≤ 2 * xQ := by
    have hlt := (Nat.ceil_lt_add_one (le_trans zero_le_one hxQ_ge_one)).le
    linarith
  have hM_ds : (2 * β_d / c_s) * Q ≤ (M : ℝ) ^ (((d : ℝ) - s) / 2) := by
    have hxQ_ge : ((2 * β_d / c_s) * Q) ^ (2 / ((d : ℝ) - s)) ≤ xQ := by
      dsimp only [xQ]
      rw [Real.mul_rpow (by positivity) hQ_pos.le]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hpow := Real.rpow_le_rpow (by positivity) (hxQ_ge.trans hM_ge_xQ)
      (by positivity : 0 ≤ ((d : ℝ) - s) / 2)
    rwa [← Real.rpow_mul (by positivity),
      show (2 / ((d : ℝ) - s)) * (((d : ℝ) - s) / 2) = 1 by field_simp [hds_pos.ne'],
      Real.rpow_one] at hpow
  have hterm_ge : ∀ r : ℕ, M ≤ r →
      (c_s / (2 * Q)) * (1 / (r : ℝ) ^ (s / 2)) ≤
        zonalMomentEnergy (2 * r) μX - zonalMomentEnergy (2 * r) (uniformSphere d) := by
    intro r hrM
    have hr1 : 1 ≤ r := hM1.trans hrM
    have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hadr_lb := zonalMomentEnergy_even_normalizedHausdorffMeasure_ge hs0 h1 hreg hr1
    have hadr_rew : (a / (2 * (2 : ℝ) ^ (s / 2) * μH[s].real X)) = c_s / Q := by
      dsimp only [c_s, Q]
      field_simp [ha_pos.ne', (by linarith : μH[s].real X ≠ 0),
        (Real.rpow_pos_of_pos two_pos (s / 2)).ne']
    rw [hadr_rew] at hadr_lb
    have hunif_ub : zonalMomentEnergy (2 * r) (uniformSphere d) ≤
        (c_s / (2 * Q)) * (1 / (r : ℝ) ^ (s / 2)) := by
      rw [zonalMomentEnergy_def, double_integral_inner_pow_even (by omega : 1 ≤ d) r]
      have hp_lt := (pochhammer_half_div_lt (by omega : 1 ≤ d) hr1).le
      have hr_ds_ge : (2 * β_d / c_s) * Q ≤ (r : ℝ) ^ (((d : ℝ) - s) / 2) :=
        hM_ds.trans (Real.rpow_le_rpow hM_pos.le (by exact_mod_cast hrM) (by positivity))
      have hr_split : (r : ℝ) ^ ((d : ℝ) / 2) =
          (r : ℝ) ^ (((d : ℝ) - s) / 2) * (r : ℝ) ^ (s / 2) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      calc pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r
          ≤ β_d * (1 / (r : ℝ) ^ ((d : ℝ) / 2)) := hp_lt
        _ = (β_d / (r : ℝ) ^ (((d : ℝ) - s) / 2)) * (1 / (r : ℝ) ^ (s / 2)) := by
            rw [hr_split]; ring
        _ ≤ (β_d / ((2 * β_d / c_s) * Q)) * (1 / (r : ℝ) ^ (s / 2)) := by
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hβ_pos.le (by positivity) hr_ds_ge) (by positivity)
        _ = (c_s / (2 * Q)) * (1 / (r : ℝ) ^ (s / 2)) := by
            field_simp [hβ_pos.ne', hc_s_pos.ne', hQ_pos.ne']
    change (c_s / Q) * (1 / (r : ℝ) ^ (s / 2)) ≤ zonalMomentEnergy (2 * r) μX at hadr_lb
    have hhalf : (c_s / Q) * (1 / (r : ℝ) ^ (s / 2)) -
        (c_s / (2 * Q)) * (1 / (r : ℝ) ^ (s / 2)) =
        (c_s / (2 * Q)) * (1 / (r : ℝ) ^ (s / 2)) := by
      field_simp [hQ_pos.ne']; ring
    linarith
  let f : ℕ → ℝ := fun k ↦
    binomCoeff 1 (k + 1) *
      (zonalMomentEnergy (k + 1) μX - zonalMomentEnergy (k + 1) (uniformSphere d))
  have hf_sum : Summable f :=
    summable_binomCoeff_mul_zonalMoment_diff (by omega : 1 ≤ d) zero_lt_one (by norm_num) μX
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    mul_nonneg (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le
      (zonalMomentEnergy_sub_uniformSphere_nonneg (by omega : 1 ≤ d) (k + 1) μX)
  let g : ℕ → ℕ := fun k ↦ 2 * (M + k) - 1
  have hg_inj : Function.Injective g := fun u v huv ↦ by dsimp only [g] at huv; omega
  have hblock_le : ∑ k ∈ Finset.range M, f (g k) ≤ ∑' k : ℕ, f k := by
    rw [← Finset.sum_image hg_inj.injOn]
    exact hf_sum.sum_le_tsum _ fun k _ ↦ hf_nn k
  have hterm_block : ∀ k ∈ Finset.range M,
      (c_s / (2 * Q)) * ((2 : ℝ) ^ (-s / 2) / (16 * Real.sqrt Real.pi)) *
        (1 / (M : ℝ) ^ ((3 + s) / 2)) ≤ f (g k) := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    have h2Mk_le : (2 * (M + k) : ℝ) ≤ 4 * (M : ℝ) := by
      have : (k : ℝ) ≤ M := by exact_mod_cast hk_lt.le
      linarith
    have hMk_le : ((M + k : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
      rw [Nat.cast_add]
      have : (k : ℝ) ≤ M := by exact_mod_cast hk_lt.le
      linarith
    dsimp only [f, g]
    rw [show 2 * (M + k) - 1 + 1 = 2 * (M + k) by omega]
    have ha_gt := (binomCoeff_one_gt (m := 2 * (M + k)) (by omega)).le
    have ha_lb : (1 / (16 * Real.sqrt Real.pi)) * (1 / (M : ℝ) ^ ((3 : ℝ) / 2)) ≤
        binomCoeff 1 (2 * (M + k)) := by
      have h4_rpow : (4 * (M : ℝ)) ^ ((3 : ℝ) / 2) = 8 * (M : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) hM_pos.le,
          show (4 : ℝ) ^ ((3 : ℝ) / 2) = ((2 : ℝ) ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) by norm_num,
          ← Real.rpow_mul two_pos.le]
        norm_num
      have hden_le : ((2 * (M + k) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ 8 * (M : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← h4_rpow]
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        push_cast; exact h2Mk_le
      calc (1 / (16 * Real.sqrt Real.pi)) * (1 / (M : ℝ) ^ ((3 : ℝ) / 2))
          = (1 / (2 * Real.sqrt Real.pi)) * (1 / (8 * (M : ℝ) ^ ((3 : ℝ) / 2))) := by ring
        _ ≤ (1 / (2 * Real.sqrt Real.pi)) *
              (1 / ((2 * (M + k) : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (by positivity) hden_le) (by positivity)
        _ = 1 / (2 * Real.sqrt Real.pi * ((2 * (M + k) : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ binomCoeff 1 (2 * (M + k)) := ha_gt
    have hz_lb : (c_s / (2 * Q)) * ((2 : ℝ) ^ (-s / 2) / (M : ℝ) ^ (s / 2)) ≤
        zonalMomentEnergy (2 * (M + k)) μX - zonalMomentEnergy (2 * (M + k)) (uniformSphere d) := by
      refine le_trans ?_ (hterm_ge (M + k) (Nat.le_add_right M k))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hs_rpow : ((M + k : ℕ) : ℝ) ^ (s / 2) ≤ (2 : ℝ) ^ (s / 2) * (M : ℝ) ^ (s / 2) := by
        rw [← Real.mul_rpow two_pos.le hM_pos.le]
        exact Real.rpow_le_rpow (by positivity) hMk_le (by positivity)
      calc (2 : ℝ) ^ (-s / 2) / (M : ℝ) ^ (s / 2)
          = 1 / ((2 : ℝ) ^ (s / 2) * (M : ℝ) ^ (s / 2)) := by
              rw [show -s / 2 = -(s / 2) by ring, Real.rpow_neg two_pos.le]; ring
        _ ≤ 1 / ((M + k : ℕ) : ℝ) ^ (s / 2) :=
            one_div_le_one_div_of_le (by positivity) hs_rpow
    calc (c_s / (2 * Q)) * ((2 : ℝ) ^ (-s / 2) / (16 * Real.sqrt Real.pi)) *
            (1 / (M : ℝ) ^ ((3 + s) / 2))
        = ((1 / (16 * Real.sqrt Real.pi)) * (1 / (M : ℝ) ^ ((3 : ℝ) / 2))) *
            ((c_s / (2 * Q)) * ((2 : ℝ) ^ (-s / 2) / (M : ℝ) ^ (s / 2))) := by
          rw [show (3 + s) / 2 = (3 : ℝ) / 2 + s / 2 by ring, Real.rpow_add hM_pos]
          ring
      _ ≤ binomCoeff 1 (2 * (M + k)) *
            (zonalMomentEnergy (2 * (M + k)) μX -
              zonalMomentEnergy (2 * (M + k)) (uniformSphere d)) :=
          mul_le_mul ha_lb hz_lb (by positivity)
            (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le
  have hsum_block_ge :
      (c_s / (2 * Q)) * ((2 : ℝ) ^ (-s / 2) / (16 * Real.sqrt Real.pi)) *
        (1 / (M : ℝ) ^ ((1 + s) / 2)) ≤ ∑' k : ℕ, f k := by
    have hfin_ge := Finset.sum_le_sum hterm_block
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfin_ge
    have hM_cancel : (M : ℝ) * ((c_s / (2 * Q)) *
        ((2 : ℝ) ^ (-s / 2) / (16 * Real.sqrt Real.pi)) *
        (1 / (M : ℝ) ^ ((3 + s) / 2))) =
        (c_s / (2 * Q)) * ((2 : ℝ) ^ (-s / 2) / (16 * Real.sqrt Real.pi)) *
          (1 / (M : ℝ) ^ ((1 + s) / 2)) := by
      rw [show (3 + s) / 2 = 1 + (1 + s) / 2 by ring, Real.rpow_add hM_pos, Real.rpow_one]
      field_simp [hM_pos.ne']
    rw [hM_cancel] at hfin_ge
    exact hfin_ge.trans hblock_le
  have hM_pow_ub : (M : ℝ) ^ ((1 + s) / 2) ≤
      (2 * Λ) ^ ((1 + s) / 2) * Q ^ ((1 + s) / ((d : ℝ) - s)) := by
    have h1_le := Real.rpow_le_rpow hM_pos.le hM_le_2xQ (by positivity : 0 ≤ (1 + s) / 2)
    have h2xQ : (2 * xQ) ^ ((1 + s) / 2) =
        (2 * Λ) ^ ((1 + s) / 2) * Q ^ ((1 + s) / ((d : ℝ) - s)) := by
      dsimp only [xQ]
      rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ_pos.le,
        show (2 / ((d : ℝ) - s)) * ((1 + s) / 2) = (1 + s) / ((d : ℝ) - s) by ring]
    rwa [h2xQ] at h1_le
  have hsq_lb : K_sq * Q ^ (-(((d : ℝ) + 1) / ((d : ℝ) - s))) ≤
      (hausdorffCapDiscrepancy s X) ^ 2 := by
    rw [hausdorffCapDiscrepancy_sq_eq_tsum hd hpos hfin]
    have hQ_exp : Q ^ (-(((d : ℝ) + 1) / ((d : ℝ) - s))) =
        (1 / Q) * (1 / Q ^ ((1 + s) / ((d : ℝ) - s))) := by
      rw [Real.rpow_neg hQ_pos.le,
        show ((d : ℝ) + 1) / ((d : ℝ) - s) = 1 + (1 + s) / ((d : ℝ) - s) by
          field_simp [hds_pos.ne']; ring,
        Real.rpow_add hQ_pos, Real.rpow_one]
      ring
    calc K_sq * Q ^ (-(((d : ℝ) + 1) / ((d : ℝ) - s)))
        = Real.sqrt 2 * stolarskyConst d *
            ((c_s / (2 * Q)) * ((2 : ℝ) ^ (-s / 2) / (16 * Real.sqrt Real.pi)) *
              (1 / ((2 * Λ) ^ ((1 + s) / 2) * Q ^ ((1 + s) / ((d : ℝ) - s))))) := by
          dsimp only [K_sq]
          rw [hQ_exp]
          ring
      _ ≤ Real.sqrt 2 * stolarskyConst d *
            ((c_s / (2 * Q)) * ((2 : ℝ) ^ (-s / 2) / (16 * Real.sqrt Real.pi)) *
              (1 / (M : ℝ) ^ ((1 + s) / 2))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (by positivity) hM_pow_ub) (by positivity))
            (mul_nonneg (Real.sqrt_nonneg 2) (stolarskyConst_pos (by omega)).le)
      _ ≤ Real.sqrt 2 * stolarskyConst d * ∑' k : ℕ, f k :=
          mul_le_mul_of_nonneg_left hsum_block_ge
            (mul_nonneg (Real.sqrt_nonneg 2) (stolarskyConst_pos (by omega)).le)
  have hsqrt := Real.sqrt_le_sqrt hsq_lb
  rw [Real.sqrt_sq (hausdorffCapDiscrepancy_nonneg s X), Real.sqrt_mul hK_sq_pos.le,
    Real.sqrt_eq_rpow (Q ^ _), ← Real.rpow_mul hQ_pos.le,
    show -(((d : ℝ) + 1) / ((d : ℝ) - s)) * (1 / 2) =
      -(((d : ℝ) + 1) / (2 * ((d : ℝ) - s))) by field_simp [hds_pos.ne']] at hsqrt
  exact hsqrt

/-- The $1$-dimensional Hausdorff measure of a continuous curve $\gamma([0, 1]) \subseteq
\mathbb{S}^d$ is bounded above by its total variation $V_0^1(\gamma)$. -/
theorem hausdorffMeasure_one_le_eVariationOn {d : ℕ} {γ : ℝ → SpherePt d}
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) :
    μH[1] (γ '' Icc (0 : ℝ) 1) ≤ eVariationOn γ (Icc (0 : ℝ) 1) := by
  let t : ∀ n : ℕ, Fin (n + 1) → Set (SpherePt d) := fun n i ↦
    γ '' Icc ((i : ℝ) / ((n + 1 : ℕ) : ℝ)) (((i : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ))
  let r : ℕ → ℝ≥0∞ := fun n ↦ ⨆ i : Fin (n + 1), Metric.ediam (t n i)
  have hunif : UniformContinuousOn γ (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact Eventually.of_forall fun _ ↦ le_top
    lift ε to ℝ≥0 using hε_top
    have hε_real : 0 < (ε : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hε)
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif ((ε : ℝ) / 2) (by linarith)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop N₀] with n hn
    dsimp only [r]
    refine iSup_le fun i ↦ ?_
    have hn1_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsub_sub : Icc ((i : ℝ) / ((n + 1 : ℕ) : ℝ))
        (((i : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ⊆ Icc (0 : ℝ) 1 := by
      intro u hu
      refine ⟨le_trans (by positivity) hu.1, hu.2.trans ?_⟩
      rw [div_le_one hn1_pos]
      exact_mod_cast i.is_lt
    have hε_half : ENNReal.ofReal ((ε : ℝ) / 2) ≤ (ε : ℝ≥0∞) := by
      calc ENNReal.ofReal ((ε : ℝ) / 2)
        _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    refine (Metric.ediam_le fun x hx y hy ↦ ?_).trans hε_half
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have huv_lt : dist u v < δ := by
      rw [Real.dist_eq]
      have hlen : |u - v| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
        have hdiff_i :
            (((i : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ)) - ((i : ℝ) / ((n + 1 : ℕ) : ℝ)) =
              1 / ((n + 1 : ℕ) : ℝ) := by ring
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hdiff_i]
      refine hlen.trans_lt ?_
      rw [div_lt_iff₀ hn1_pos]
      have hN_lt : 1 / δ < ((n + 1 : ℕ) : ℝ) :=
        hN₀.trans_le (by exact_mod_cast (by omega : N₀ ≤ n + 1))
      rwa [div_lt_iff₀ hδ_pos, mul_comm] at hN_lt
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hδ u (hsub_sub hu) v (hsub_sub hv) huv_lt).le
  have ht_diam : ∀ᶠ n in atTop, ∀ i : Fin (n + 1), Metric.ediam (t n i) ≤ r n :=
    Eventually.of_forall fun n i ↦ le_iSup (fun j : Fin (n + 1) ↦ Metric.ediam (t n j)) i
  have hcover : ∀ᶠ n in atTop, γ '' Icc (0 : ℝ) 1 ⊆ ⋃ i : Fin (n + 1), t n i := by
    refine Eventually.of_forall fun n p hp ↦ ?_
    obtain ⟨u, hu, rfl⟩ := hp
    rw [mem_iUnion]
    have hn1_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    by_cases hu1 : u = 1
    · subst hu1
      refine ⟨⟨n, Nat.lt_succ_self n⟩, 1, ⟨?_, ?_⟩, rfl⟩
      · rw [div_le_one hn1_pos]; exact_mod_cast Nat.le_succ n
      · rw [le_div_iff₀ hn1_pos, one_mul, Nat.cast_add, Nat.cast_one]
    · have hu_lt : u < 1 := lt_of_le_of_ne hu.2 hu1
      let k : ℕ := ⌊u * ((n + 1 : ℕ) : ℝ)⌋₊
      have hk_lt : k < n + 1 := by
        dsimp only [k]
        rw [Nat.floor_lt (mul_nonneg hu.1 hn1_pos.le)]
        calc u * ((n + 1 : ℕ) : ℝ) < 1 * ((n + 1 : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_right hu_lt hn1_pos
          _ = ((n + 1 : ℕ) : ℝ) := one_mul _
      refine ⟨⟨k, hk_lt⟩, u, ⟨?_, ?_⟩, rfl⟩
      · rw [div_le_iff₀ hn1_pos]
        exact Nat.floor_le (mul_nonneg hu.1 hn1_pos.le)
      · rw [le_div_iff₀ hn1_pos]
        exact (Nat.lt_floor_add_one _).le
  have hsum_le : ∀ n : ℕ,
      (∑ i : Fin (n + 1), Metric.ediam (t n i) ^ (1 : ℝ)) ≤
        eVariationOn γ (Icc (0 : ℝ) 1) := by
    intro n
    have hn1_pos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    let E : ℕ → ℝ := fun j ↦ (j : ℝ) / ((n + 1 : ℕ) : ℝ)
    have hE_mono : Monotone E := fun a b hab ↦
      div_le_div_of_nonneg_right (by exact_mod_cast hab) hn1_pos.le
    have hE_mem : ∀ j, 0 < j → j < n + 1 → E j ∈ Icc (0 : ℝ) 1 := fun j _ hj ↦
      ⟨by dsimp only [E]; positivity,
       by dsimp only [E]; rw [div_le_one hn1_pos]; exact_mod_cast hj.le⟩
    have hv_sum := eVariationOn.sum γ (s := Icc (0 : ℝ) 1) hE_mono hE_mem
    have hE0 : E 0 = 0 := by simp [E]
    have hEn : E (n + 1) = 1 := by dsimp only [E]; exact div_self hn1_pos.ne'
    rw [hE0, hEn, inter_self] at hv_sum
    rw [← hv_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [ENNReal.rpow_one]
    have hsub : Icc (E i) (E (i + 1)) ⊆ Icc (0 : ℝ) 1 ∩ Icc (E i) (E (i + 1)) := by
      refine subset_inter (fun u hu ↦ ⟨le_trans (by dsimp only [E]; positivity) hu.1,
        hu.2.trans ?_⟩) Subset.rfl
      dsimp only [E]; rw [div_le_one hn1_pos]; exact_mod_cast i.is_lt
    refine Metric.ediam_le fun x hx y hy ↦ ?_
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have hu' : u ∈ Icc (0 : ℝ) 1 ∩ Icc (E i) (E (i + 1)) := hsub (by simpa [E] using hu)
    have hv' : v ∈ Icc (0 : ℝ) 1 ∩ Icc (E i) (E (i + 1)) := hsub (by simpa [E] using hv)
    exact eVariationOn.edist_le γ hu' hv'
  calc μH[1] (γ '' Icc (0 : ℝ) 1)
      ≤ liminf (fun n : ℕ ↦ ∑ i : Fin (n + 1), Metric.ediam (t n i) ^ (1 : ℝ)) atTop :=
        Measure.hausdorffMeasure_le_liminf_sum 1 (γ '' Icc (0 : ℝ) 1) r hr_tendsto t ht_diam hcover
    _ ≤ liminf (fun _n : ℕ ↦ eVariationOn γ (Icc (0 : ℝ) 1)) atTop :=
        liminf_le_liminf (Eventually.of_forall hsum_le)
    _ = eVariationOn γ (Icc (0 : ℝ) 1) := liminf_const _

/-- Every rectifiable curve $\Gamma \subseteq \mathbb{S}^d$ with length $\ell(\Gamma) =
\mathcal{H}_1(\Gamma) \ge 1$ is automatically lower Ahlfors–David regular with exponent $s = 1$
and constant $a(\Gamma, 1) = 1 / 2$ (and in fact satisfies $\mathcal{H}_1(B_\varepsilon(\mathbf{x})
\cap \Gamma) \ge \varepsilon$ for every $\varepsilon \in (0, 1)$). -/
theorem isRectifiableCurve_isLowerAhlforsDavidRegular {d : ℕ} {Γ : Set (SpherePt d)}
    (hΓ : IsRectifiableCurve Γ) (hlen : 1 ≤ curveLength Γ) :
    IsLowerAhlforsDavidRegular 1 (1 / 2) Γ := by
  rw [curveLength_def] at hlen
  obtain ⟨γ, hcont, hvar, rfl⟩ := isRectifiableCurve_iff.mp hΓ
  have hfin : μH[1] (γ '' Icc (0 : ℝ) 1) ≠ ⊤ :=
    ((hausdorffMeasure_one_le_eVariationOn hcont).trans_lt hvar).ne
  rw [isLowerAhlforsDavidRegular_iff]
  refine ⟨by norm_num, fun x hx ε hε ↦ ?_⟩
  rw [Real.rpow_one]
  by_cases hsub : γ '' Icc (0 : ℝ) 1 ⊆ Metric.ball x ε
  · rw [inter_eq_self_of_subset_right hsub, ← ENNReal.ofReal_toReal hfin, ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (by linarith [hε.2])
  · obtain ⟨y, hyΓ, hy_not_ball⟩ := not_subset.mp hsub
    rw [Metric.mem_ball, not_lt] at hy_not_ball
    have hconn : IsConnected ((fun z : SpherePt d ↦ dist z x) '' (γ '' Icc (0 : ℝ) 1)) :=
      (isConnected_Icc zero_le_one).image γ hcont |>.image _
        ((LipschitzWith.dist_left x).continuous.continuousOn)
    have h0_mem : (0 : ℝ) ∈ (fun z : SpherePt d ↦ dist z x) '' (γ '' Icc (0 : ℝ) 1) :=
      ⟨x, hx, dist_self x⟩
    have hy_mem : dist y x ∈ (fun z : SpherePt d ↦ dist z x) '' (γ '' Icc (0 : ℝ) 1) :=
      ⟨y, hyΓ, rfl⟩
    have hIcc_sub := hconn.Icc_subset h0_mem hy_mem
    have hIco_sub : Ico (0 : ℝ) ε ⊆
        (fun z : SpherePt d ↦ dist z x) '' (Metric.ball x ε ∩ (γ '' Icc (0 : ℝ) 1)) := by
      intro t ht
      obtain ⟨z, hzΓ, hdist⟩ := hIcc_sub ⟨ht.1, ht.2.le.trans hy_not_ball⟩
      refine ⟨z, ⟨?_, hzΓ⟩, hdist⟩
      dsimp only at hdist
      rw [Metric.mem_ball, hdist]
      exact ht.2
    have hlip := (LipschitzWith.dist_left x).hausdorffMeasure_image_le zero_le_one
      (Metric.ball x ε ∩ (γ '' Icc (0 : ℝ) 1))
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul, hausdorffMeasure_real] at hlip
    calc ENNReal.ofReal ((1 / 2 : ℝ) * ε)
        ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith [hε.1])
      _ = volume (Ico (0 : ℝ) ε) := by rw [Real.volume_Ico, sub_zero]
      _ ≤ volume ((fun z : SpherePt d ↦ dist z x) ''
            (Metric.ball x ε ∩ (γ '' Icc (0 : ℝ) 1))) := measure_mono hIco_sub
      _ ≤ μH[1] (Metric.ball x ε ∩ (γ '' Icc (0 : ℝ) 1)) := hlip

/-- **Corollary 6** (Section 4): Discrepancy lower bound for rectifiable curves on $\mathbb{S}^d$
($d \ge 2$). There exists a constant $c_{d,1} > 0$ depending only on $d$ such that for every
rectifiable curve $\Gamma \subseteq \mathbb{S}^d$ of length $\ell(\Gamma) \ge 1$,
$$D_{\mathbb{L}_2, 1}^{\mathrm{C}}(\Gamma)
  \ge c_{d,1} \, \big(\ell(\Gamma)\big)^{-\frac{d+1}{2(d-1)}}.$$ -/
theorem curve_hausdorffCapDiscrepancy_lower_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > 0, ∀ Γ : Set (SpherePt d),
      IsRectifiableCurve Γ →
      1 ≤ curveLength Γ →
        c * (curveLength Γ) ^ (-(((d : ℝ) + 1) / (2 * ((d : ℝ) - 1)))) ≤
          hausdorffCapDiscrepancy 1 Γ := by
  have hd_gt_one : (1 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hausdorffCapDiscrepancy_lower_bound hd zero_le_one hd_gt_one
  let factor : ℝ := (2 : ℝ) ^ (-(((d : ℝ) + 1) / (2 * ((d : ℝ) - 1))))
  have hfactor_pos : 0 < factor := Real.rpow_pos_of_pos two_pos _
  refine ⟨c₀ * factor, mul_pos hc₀_pos hfactor_pos, ?_⟩
  intro Γ hΓ hlen
  have h1_real : 1 ≤ μH[1].real Γ := by rwa [← curveLength_def]
  obtain ⟨_, _, hdim⟩ := dimH_eq_of_one_le_hausdorffMeasure_real zero_le_one h1_real
  have hadr := isRectifiableCurve_isLowerAhlforsDavidRegular hΓ hlen
  have hb := hc₀ Γ hdim h1_real hadr
  have hdiv : μH[1].real Γ / (1 / 2 : ℝ) = (curveLength Γ) * 2 := by
    rw [curveLength_def]; ring
  rw [hdiv, Real.mul_rpow (by linarith) two_pos.le] at hb
  calc (c₀ * factor) * (curveLength Γ) ^ (-(((d : ℝ) + 1) / (2 * ((d : ℝ) - 1))))
      = c₀ * ((curveLength Γ) ^ (-(((d : ℝ) + 1) / (2 * ((d : ℝ) - 1)))) * factor) := by ring
    _ ≤ hausdorffCapDiscrepancy 1 Γ := hb

end Papers.arxiv_2502_15984
