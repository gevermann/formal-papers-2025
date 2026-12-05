module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjoerd Dirksen, Felix Krahmer, Patricia
   Römer, Palina Salanevich, "Spectral method for low-dose Poisson and Bernoulli phase
   retrieval", arXiv:2502.13263 (v1), https://arxiv.org/abs/2502.13263. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Errata Witness and Sharp Repair for Section 3 Eq. (6) of `arXiv:2502.13263v1`

In the proof of Lemma `l: poisson_rv_bound` (Section 3, eq. (6), lines 451–460 of
`arXiv:2502.13263v1`), the paper claims that for i.i.d. $a_1, \dots, a_m \sim \mathcal{N}(0, I_n)$
and signal $x \in \mathbb{R}^n$, there exists $\beta > 0$ such that
$$
  \mathbb{P}\!\left(\max_{i \in [m]} |\langle a_i, x \rangle|^2 \ge \|x\|_2^2 \log m\right)
  \le 2 m \exp(-(\beta + 1)\log m) = 2 m^{-\beta}.
$$
Because the sub-Gaussian tail exponent for $|\langle a_i, x \rangle|^2$ is $-t / (2\|x\|_2^2)$
rather than $-c t / \|x\|_2^2$ for an arbitrarily large constant $c > 0$, substituting
$t = \|x\|_2^2 \log m$ only yields $2 m \exp(-\frac{1}{2}\log m) = 2 m^{1/2}$, which diverges as
$m \to \infty$. In fact, for $n = 1$ and $x_0 = e_0$ ($\|x_0\|_2 = 1$), the upper-tail probability
tends to $1$ as $m \to \infty$, refuting the existence of any $\beta > 0$ satisfying the claimed
$2 m^{-\beta}$ bound.

Replacing the threshold $\|x\|_2^2 \log m$ by $2(\beta + 1)\|x\|_2^2 \log m$ yields the sharp
repaired bound $\le 2 m^{-\beta}$ for every $\beta > 0$, $m \ge 1$, and nonzero signal
$x \in \mathbb{R}^n \setminus \{0\}$ (and unconditionally for all $x \in \mathbb{R}^n$ under the
strict threshold inequality, whereas at $x = 0$ the non-strict event holds with probability $1$).

## Main declarations

- `Papers.arxiv_2502_13263.x₀`, `Papers.arxiv_2502_13263.x₀_def`:
  canonical unit signal vector in `EuclideanSpace ℝ (Fin 1)`.
- `Papers.arxiv_2502_13263.errata_intermediate_gaussian_max_tendsto_one`: convergence to $1$
  of the threshold-exceedance probability in eq. (6) for `x₀` as $m \to \infty$.
- `Papers.arxiv_2502_13263.errata_intermediate_gaussian_max_counterexample`: formal refutation of
  the existence of $\beta > 0$ satisfying the eq. (6) upper bound.
- `Papers.arxiv_2502_13263.errata_intermediate_gaussian_max_repaired`: sharp repaired upper
  bound for threshold $2(\beta + 1)\|x\|^2 \log m$ and any nonzero signal $x \ne 0$.
- `Papers.arxiv_2502_13263.errata_intermediate_gaussian_max_repaired_strict`: unconditional
  strict-threshold bound valid for all $x \in \mathbb{R}^n$ including $x = 0$.
- `Papers.arxiv_2502_13263.not_errata_intermediate_gaussian_max_repaired_at_zero`: witness that
  the non-strict inequality fails at $x = 0$ ($n = 1, m = 3, \beta = 1$).

## Source correspondence

- `spectral_method_for_poisson_and_bernoulli_PR.tex`:
  Section 3, Proof of Lemma `\label{l: poisson_rv_bound}`, eq. (6), lines 451–460.

## Formalization Notes

- Section 3, eq. (6) (lines 451–460 of `arXiv:2502.13263v1`): `2 m \exp(-c t / \|x\|_2^2)` with
  arbitrary constant $c > 0$ fails for $c > 1/2$, so $t = \|x\|_2^2 \log m$ does not yield
  $2 m^{-\beta}$ for any $\beta > 0$; repaired by $t = 2(\beta + 1)\|x\|_2^2 \log m$.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2502_13263

/-- Canonical unit signal vector $e_0 \in \mathbb{R}^1$ used to witness eq. (6). -/
noncomputable def x₀ : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 : ℝ)

/-- Defining equation for `Papers.arxiv_2502_13263.x₀`. -/
theorem x₀_def : x₀ = EuclideanSpace.single 0 (1 : ℝ) := by
  rfl

/-- The canonical signal vector `x₀` has Euclidean norm $1$. -/
@[simp]
theorem norm_x₀ : ‖x₀‖ = 1 := by
  rw [x₀_def, EuclideanSpace.norm_eq]
  simp

/-- Inner product against `x₀` extracts coordinate $0$. -/
@[simp]
theorem inner_x₀ (v : EuclideanSpace ℝ (Fin 1)) : ⟪v, x₀⟫ = v 0 := by
  rw [x₀_def, EuclideanSpace.inner_single_right]
  simp

private lemma map_inner_div_norm_stdGaussian {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun v ↦ ⟪v, x⟫ / ‖x‖) =
      gaussianReal 0 1 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    ‖x‖⁻¹ • innerSL ℝ x
  have hL_apply : ∀ v, L v = ⟪v, x⟫ / ‖x‖ := fun v ↦ by
    simp only [L, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm v x]
    ring
  have hnorm_x : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hL_norm : ‖L‖ = 1 := by
    have hinner : ‖innerSL ℝ x‖ = ‖x‖ := by
      have h := (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin n))).norm_map x
      exact h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), hinner]
    exact inv_mul_cancel₀ hnorm_x
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, hL_norm, one_pow] at hmap
  have hfun : (⇑L : EuclideanSpace ℝ (Fin n) → ℝ) = fun v ↦ ⟪v, x⟫ / ‖x‖ := funext hL_apply
  rw [hfun] at hmap
  simpa using hmap

private lemma gaussianReal_zero_one_singleton (y : ℝ) :
    (gaussianReal 0 1).real {y} = 0 := by
  rw [Measure.real, ENNReal.toReal_eq_zero_iff]
  exact Or.inl (gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton)

private lemma gaussianReal_zero_one_Ici (u : ℝ) :
    (gaussianReal 0 1).real (Set.Ici u) = gaussianQ u := by
  rw [gaussianQ_eq_measureReal_Ioi]
  have h1 : (gaussianReal 0 1).real (Set.Ioi u) ≤ (gaussianReal 0 1).real (Set.Ici u) :=
    measureReal_mono Set.Ioi_subset_Ici_self
  have h2 : (gaussianReal 0 1).real (Set.Ici u) ≤ (gaussianReal 0 1).real (Set.Ioi u) := by
    rw [← Set.insert_Ioi, Set.insert_eq]
    calc
      (gaussianReal 0 1).real ({u} ∪ Set.Ioi u)
          ≤ (gaussianReal 0 1).real {u} + (gaussianReal 0 1).real (Set.Ioi u) :=
        measureReal_union_le _ _
      _ = (gaussianReal 0 1).real (Set.Ioi u) := by
        rw [gaussianReal_zero_one_singleton, zero_add]
  exact le_antisymm h2 h1

private lemma gaussianReal_zero_one_Iio (u : ℝ) :
    (gaussianReal 0 1).real (Set.Iio (-u)) = gaussianQ u := by
  have hneg : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hset : Neg.neg ⁻¹' Set.Iio (-u) = Set.Ioi u := by
    ext z
    simp
  rw [gaussianQ_eq_measureReal_Ioi, Measure.real_def, Measure.real_def]
  conv_lhs => rw [← hneg]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iio, hset]

private lemma gaussianReal_zero_one_Iic (u : ℝ) :
    (gaussianReal 0 1).real (Set.Iic (-u)) = gaussianQ u := by
  rw [← gaussianReal_zero_one_Iio]
  have h1 : (gaussianReal 0 1).real (Set.Iio (-u)) ≤ (gaussianReal 0 1).real (Set.Iic (-u)) :=
    measureReal_mono Set.Iio_subset_Iic_self
  have h2 : (gaussianReal 0 1).real (Set.Iic (-u)) ≤ (gaussianReal 0 1).real (Set.Iio (-u)) := by
    rw [← Set.insert_Iio, Set.insert_eq]
    calc
      (gaussianReal 0 1).real ({-u} ∪ Set.Iio (-u))
          ≤ (gaussianReal 0 1).real {-u} + (gaussianReal 0 1).real (Set.Iio (-u)) :=
        measureReal_union_le _ _
      _ = (gaussianReal 0 1).real (Set.Iio (-u)) := by
        rw [gaussianReal_zero_one_singleton, zero_add]
  exact le_antisymm h2 h1

private lemma gaussianReal_zero_one_Ioo {u : ℝ} (hu : 0 < u) :
    (gaussianReal 0 1).real (Set.Ioo (-u) u) = 1 - 2 * gaussianQ u := by
  have hcompl :
      (gaussianReal 0 1).real (Set.Ioo (-u) u) +
        (gaussianReal 0 1).real (Set.Ioo (-u) u)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl measurableSet_Ioo, probReal_univ]
  have hdisj : Disjoint (Set.Iic (-u)) (Set.Ici u) :=
    Set.Iic_disjoint_Ici.2 (not_le.mpr (neg_lt_self hu))
  have hcompl_eq : (Set.Ioo (-u) u)ᶜ = Set.Iic (-u) ∪ Set.Ici u := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_union, Set.mem_Iic, Set.mem_Ici,
      not_and_or, not_lt]
  have hunion :
      (gaussianReal 0 1).real (Set.Ioo (-u) u)ᶜ = 2 * gaussianQ u := by
    rw [hcompl_eq, measureReal_union hdisj measurableSet_Ici,
      gaussianReal_zero_one_Iic, gaussianReal_zero_one_Ici]
    ring
  linarith

private lemma measurableSet_inner_sq_ge {n m : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    MeasurableSet {a : Fin m → EuclideanSpace ℝ (Fin n) | ∃ i : Fin m, t ≤ ⟪a i, x⟫ ^ 2} := by
  have heq :
      {a : Fin m → EuclideanSpace ℝ (Fin n) | ∃ i : Fin m, t ≤ ⟪a i, x⟫ ^ 2} =
        ⋃ i : Fin m, {a : Fin m → EuclideanSpace ℝ (Fin n) | t ≤ ⟪a i, x⟫ ^ 2} := by
    ext a
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ ?_
  exact measurableSet_le measurable_const
    (((continuous_apply i).inner continuous_const).pow 2).measurable

private lemma prob_inner_sq_ge_x₀ (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {a | ∃ i : Fin m, ‖x₀‖ ^ 2 * Real.log m ≤ ⟪a i, x₀⟫ ^ 2} =
      1 - (1 - 2 * gaussianQ (Real.sqrt (Real.log m))) ^ m := by
  by_cases hm2 : m < 2
  · interval_cases m
    · have hempty :
          {a : Fin 0 → EuclideanSpace ℝ (Fin 1) |
              ∃ i : Fin 0, ‖x₀‖ ^ 2 * Real.log (0 : ℕ) ≤ ⟪a i, x₀⟫ ^ 2} = ∅ := by
        ext a
        simp
      rw [hempty, measureReal_empty]
      simp
    · simp only [norm_x₀, one_pow, Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero,
        gaussianQ_zero]
      have huniv :
          {a : Fin 1 → EuclideanSpace ℝ (Fin 1) | ∃ i : Fin 1, (0 : ℝ) ≤ ⟪a i, x₀⟫ ^ 2} =
            Set.univ := by
        ext a
        simp [sq_nonneg]
      rw [huniv, probReal_univ]
      norm_num
  · push Not at hm2
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hlog_pos : 0 < Real.log m := Real.log_pos hm_gt1
    set u : ℝ := Real.sqrt (Real.log m)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hlog_pos
    have hu_sq : u ^ 2 = Real.log m := Real.sq_sqrt hlog_pos.le
    let P : Measure (Fin m → EuclideanSpace ℝ (Fin 1)) :=
      Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin 1))
    let A : Set (Fin m → EuclideanSpace ℝ (Fin 1)) :=
      {a | ∃ i : Fin m, ‖x₀‖ ^ 2 * Real.log m ≤ ⟪a i, x₀⟫ ^ 2}
    have hA_meas : MeasurableSet A := measurableSet_inner_sq_ge x₀ (‖x₀‖ ^ 2 * Real.log m)
    have hcompl_eq :
        Aᶜ = Set.univ.pi (fun _ : Fin m ↦
          {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Ioo (-u) u}) := by
      ext a
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le, norm_x₀, one_pow,
        one_mul, inner_x₀, Set.mem_univ_pi, Set.mem_Ioo]
      refine forall_congr' fun i ↦ ?_
      rw [← hu_sq, sq_lt_sq, abs_lt, abs_of_pos hu_pos]
    have hsingle_meas :
        (stdGaussian (EuclideanSpace ℝ (Fin 1))).real
            {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Ioo (-u) u} =
          1 - 2 * gaussianQ u := by
      have hx₀_ne : x₀ ≠ 0 := by
        intro h
        have := norm_x₀
        rw [h, norm_zero] at this
        norm_num at this
      have hmap := map_inner_div_norm_stdGaussian hx₀_ne
      simp only [norm_x₀, div_one, inner_x₀] at hmap
      have hset_eq :
          (stdGaussian (EuclideanSpace ℝ (Fin 1))).real
              {v : EuclideanSpace ℝ (Fin 1) | v 0 ∈ Set.Ioo (-u) u} =
            ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map
              (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)).real (Set.Ioo (-u) u) := by
        rw [Measure.real_def, Measure.real_def]
        congr 1
        symm
        exact Measure.map_apply (EuclideanSpace.proj 0).continuous.measurable measurableSet_Ioo
      rw [hset_eq, hmap, gaussianReal_zero_one_Ioo hu_pos]
    have hP_compl : P.real Aᶜ = (1 - 2 * gaussianQ u) ^ m := by
      rw [hcompl_eq, Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
      simp_rw [← Measure.real_def, hsingle_meas]
      simp
    have hsum : P.real A + P.real Aᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hA_meas, probReal_univ]
    linarith

private lemma tail_lower_bound_x₀ {m : ℕ} (hm : 2 ≤ m) :
    (2 * (Real.sqrt (2 * Real.pi))⁻¹ / 3) * Real.sqrt (Real.sqrt m) ≤
      (m : ℝ) * (2 * gaussianQ (Real.sqrt (Real.log m))) := by
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_pos : 0 < Real.log m := Real.log_pos hm_gt1
  set u : ℝ := Real.sqrt (Real.log m)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hlog_pos
  have hu_sq : u ^ 2 = Real.log m := Real.sq_sqrt hlog_pos.le
  have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ u
  have hpdf :
      gaussianPDFReal 0 1 u = (Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt m := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, hu_sq]
    have hexp : Real.exp (-(Real.log m / 2)) = (Real.sqrt m)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le, Real.rpow_def_of_pos hm_pos]
      ring_nf
    rw [hexp, div_eq_mul_inv]
  have hrad_le : Real.sqrt (u ^ 2 + 4) ≤ u + 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [hu_pos]
  have hden_pos : 0 < Real.sqrt (u ^ 2 + 4) + u := by positivity
  have hden_le : Real.sqrt (u ^ 2 + 4) + u ≤ 2 * (u + 1) := by linarith
  have hq_lb :
      2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt m * (u + 1)) ≤ 2 * gaussianQ u := by
    have h1 :
        2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt m * (u + 1)) =
          2 * (2 * gaussianPDFReal 0 1 u / (2 * (u + 1))) := by
      rw [hpdf]
      have hsqrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have hu1_ne : u + 1 ≠ 0 := by linarith
      field_simp
    have h2 :
        2 * (2 * gaussianPDFReal 0 1 u / (2 * (u + 1))) ≤
          2 * (2 * gaussianPDFReal 0 1 u / (Real.sqrt (u ^ 2 + 4) + u)) := by
      have hpdf_nonneg : 0 ≤ 2 * gaussianPDFReal 0 1 u :=
        mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 u)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hpdf_nonneg hden_pos hden_le)
        zero_le_two
    linarith [h1, h2, hbirn]
  set s : ℝ := Real.sqrt (Real.sqrt m)
  have hs_ge1 : 1 ≤ s := by
    dsimp only [s]
    rw [Real.one_le_sqrt, Real.one_le_sqrt]
    exact hm_gt1.le
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = Real.sqrt m := Real.sq_sqrt (Real.sqrt_nonneg m)
  have hs_four : s ^ 4 = m := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt m) ^ 2 := by rw [hs_sq]
      _ = m := Real.sq_sqrt hm_pos.le
  have hlog_le : Real.log m ≤ 4 * s := by
    rw [← hs_four, Real.log_pow]
    simp only [Nat.cast_ofNat]
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hu_le : u ≤ 2 * s := by
    dsimp only [u]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hs_le_sq : s ≤ s ^ 2 := by nlinarith
    linarith
  have hu1_le : u + 1 ≤ 3 * s := by linarith
  have hm_eq : (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm_pos.le).symm
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hsqrt_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hu1_ne : u + 1 ≠ 0 := by linarith
  have h_left :
      (2 * (Real.sqrt (2 * Real.pi))⁻¹ / 3) * s =
        (2 * (Real.sqrt (2 * Real.pi))⁻¹) * (s ^ 2 / (3 * s)) := by
    field_simp
  have h_right :
      (2 * (Real.sqrt (2 * Real.pi))⁻¹) * (Real.sqrt m / (u + 1)) =
        (m : ℝ) * (2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt m * (u + 1))) := by
    calc
      (2 * (Real.sqrt (2 * Real.pi))⁻¹) * (Real.sqrt m / (u + 1))
          = (Real.sqrt m * Real.sqrt m) *
              (2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt m * (u + 1))) := by
            field_simp
      _ = (m : ℝ) * (2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt m * (u + 1))) := by
            rw [← hm_eq]
  calc
    (2 * (Real.sqrt (2 * Real.pi))⁻¹ / 3) * s
        = (2 * (Real.sqrt (2 * Real.pi))⁻¹) * (s ^ 2 / (3 * s)) := h_left
    _ ≤ (2 * (Real.sqrt (2 * Real.pi))⁻¹) * (Real.sqrt m / (u + 1)) := by
          rw [hs_sq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg m) (by positivity) hu1_le
    _ = (m : ℝ) * (2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt m * (u + 1))) := h_right
    _ ≤ (m : ℝ) * (2 * gaussianQ u) :=
          mul_le_mul_of_nonneg_left hq_lb hm_pos.le

/-- For `n = 1` and `x₀ = EuclideanSpace.single 0 1`, the threshold-exceedance probability in
Section 3 eq. (6) converges to $1$ as $m \to \infty$. -/
theorem errata_intermediate_gaussian_max_tendsto_one :
    Filter.Tendsto
      (fun m : ℕ ↦
        (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin 1))).real
          {a | ∃ i : Fin m, ‖x₀‖ ^ 2 * Real.log m ≤ ⟪a i, x₀⟫ ^ 2})
      Filter.atTop (nhds 1) := by
  let q : ℕ → ℝ := fun m ↦ 2 * gaussianQ (Real.sqrt (Real.log m))
  let c : ℝ := 2 * (Real.sqrt (2 * Real.pi))⁻¹ / 3
  have hc_pos : 0 < c := by positivity
  have hpow_zero : Tendsto (fun m : ℕ ↦ (1 - q m) ^ m) atTop (𝓝 0) := by
    have hupper : Tendsto (fun m : ℕ ↦ Real.exp (-((m : ℝ) * q m))) atTop (𝓝 0) := by
      rw [Real.tendsto_exp_comp_nhds_zero]
      have hroot : Tendsto (fun m : ℕ ↦ c * Real.sqrt (Real.sqrt m)) atTop atTop :=
        (Tendsto.const_mul_atTop hc_pos
          (Real.tendsto_sqrt_atTop.comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
      have hmq : Tendsto (fun m : ℕ ↦ (m : ℝ) * q m) atTop atTop :=
        tendsto_atTop_mono' atTop
          (eventually_ge_atTop 2 |>.mono fun m hm ↦ tail_lower_bound_x₀ hm) hroot
      exact tendsto_neg_atTop_atBot.comp hmq
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_ge_atTop 2] with m hm
      have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      have hu_pos : 0 < Real.sqrt (Real.log m) := Real.sqrt_pos.mpr (Real.log_pos hm_gt1)
      have hq_lt1 : q m < 1 := by
        dsimp only [q]
        have := strictAnti_gaussianQ hu_pos
        rw [gaussianQ_zero] at this
        linarith
      exact pow_nonneg (by linarith) m
    · filter_upwards [eventually_ge_atTop 2] with m hm
      have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      have hu_pos : 0 < Real.sqrt (Real.log m) := Real.sqrt_pos.mpr (Real.log_pos hm_gt1)
      have hq_lt1 : q m < 1 := by
        dsimp only [q]
        have := strictAnti_gaussianQ hu_pos
        rw [gaussianQ_zero] at this
        linarith
      have h1 : 1 - q m ≤ Real.exp (-q m) := Real.one_sub_le_exp_neg (q m)
      calc
        (1 - q m) ^ m ≤ (Real.exp (-q m)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        _ = Real.exp (-((m : ℝ) * q m)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have hsub : Tendsto (fun m : ℕ ↦ 1 - (1 - q m) ^ m) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hpow_zero
  rw [sub_zero] at hsub
  exact hsub.congr fun m ↦ (prob_inner_sq_ge_x₀ m).symm

/-- Formal counterexample to Section 3 eq. (6) of `arXiv:2502.13263v1` (lines 451–460):
for `n = 1` and `x₀ = EuclideanSpace.single 0 1`, no `β > 0` satisfies
`P(max_{i ∈ [m]} |⟨a_i, x₀⟩|^2 ≥ ‖x₀‖^2 log m) ≤ 2 m^(-β)` for all `m ≥ 1`. -/
theorem errata_intermediate_gaussian_max_counterexample :
    ¬ ∃ β : ℝ, 0 < β ∧ ∀ m : ℕ, 1 ≤ m →
      (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {a | ∃ i : Fin m, ‖x₀‖ ^ 2 * Real.log m ≤ ⟪a i, x₀⟫ ^ 2} ≤ 2 * (m : ℝ) ^ (-β) := by
  rintro ⟨β, hβ, hbound⟩
  have hrhs : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) ^ (-β)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul h
  have hle : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto' errata_intermediate_gaussian_max_tendsto_one hrhs fun m ↦ by
      by_cases hm : 1 ≤ m
      · exact hbound m hm
      · have hm0 : m = 0 := by omega
        subst hm0
        have hempty :
            {a : Fin 0 → EuclideanSpace ℝ (Fin 1) |
                ∃ i : Fin 0, ‖x₀‖ ^ 2 * Real.log (0 : ℕ) ≤ ⟪a i, x₀⟫ ^ 2} = ∅ := by
          ext a
          simp
        rw [hempty, measureReal_empty]
        simp [Real.zero_rpow (by linarith : -β ≠ 0)]
  linarith

/-- Sharp repaired upper bound for Section 3 eq. (6) of `arXiv:2502.13263v1`:
for every `β > 0`, `m ≥ 1`, and nonzero `x : EuclideanSpace ℝ (Fin n)`, replacing the threshold
`‖x‖^2 log m` by `2 * (β + 1) * ‖x‖^2 * Real.log m` yields the `2 * m^(-β)` bound. -/
theorem errata_intermediate_gaussian_max_repaired
    {n m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {a | ∃ i : Fin m, 2 * (β + 1) * ‖x‖ ^ 2 * Real.log m ≤ ⟪a i, x⟫ ^ 2} ≤
      2 * (m : ℝ) ^ (-β) := by
  let P : Measure (Fin m → EuclideanSpace ℝ (Fin n)) :=
    Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact (measureReal_le_one).trans (by norm_num)
  · have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlog_pos : 0 < Real.log m := Real.log_pos hm_gt1
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : ℝ := Real.sqrt (2 * (β + 1) * Real.log m)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
    have hu_sq : u ^ 2 = 2 * (β + 1) * Real.log m := Real.sq_sqrt (by positivity)
    let g : Fin m → (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ := fun i a ↦ ⟪a i, x⟫ / ‖x‖
    have hset :
        {a : Fin m → EuclideanSpace ℝ (Fin n) |
            ∃ i : Fin m, 2 * (β + 1) * ‖x‖ ^ 2 * Real.log m ≤ ⟪a i, x⟫ ^ 2} =
          ⋃ i : Fin m, g i ⁻¹' (Set.Ici u ∪ Set.Iic (-u)) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_union,
        Set.mem_Ici, Set.mem_Iic, g]
      refine exists_congr fun i ↦ ?_
      have h1 :
          2 * (β + 1) * ‖x‖ ^ 2 * Real.log m ≤ ⟪a i, x⟫ ^ 2 ↔
            u ^ 2 ≤ (⟪a i, x⟫ / ‖x‖) ^ 2 := by
        rw [hu_sq, div_pow, le_div_iff₀ (sq_pos_of_pos hnorm_pos)]
        ring_nf
      rw [h1, sq_le_sq, abs_of_pos hu_pos, le_abs']
      exact or_comm
    have hcoord : ∀ i : Fin m,
        P.real (g i ⁻¹' (Set.Ici u ∪ Set.Iic (-u))) ≤ 2 * gaussianQ u := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) i
      have hlaw :
          P.map (g i) = gaussianReal 0 1 := by
        have hcomp :
            g i = (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫ / ‖x‖) ∘ Function.eval i := rfl
        have hmap_comp :
            P.map ((fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫ / ‖x‖) ∘ Function.eval i) =
              (P.map (Function.eval i)).map (fun v ↦ ⟪v, x⟫ / ‖x‖) := by
          symm
          exact Measure.map_map (by fun_prop) (measurable_pi_apply i)
        rw [hcomp, hmap_comp, hmp.map_eq, map_inner_div_norm_stdGaussian hx]
      have hmeas : MeasurableSet (Set.Ici u ∪ Set.Iic (-u)) :=
        measurableSet_Ici.union measurableSet_Iic
      rw [Measure.real_def, ← Measure.map_apply (by fun_prop) hmeas, hlaw, ← Measure.real_def]
      calc
        (gaussianReal 0 1).real (Set.Ici u ∪ Set.Iic (-u))
            ≤ (gaussianReal 0 1).real (Set.Ici u) + (gaussianReal 0 1).real (Set.Iic (-u)) :=
          measureReal_union_le _ _
        _ = 2 * gaussianQ u := by
          rw [gaussianReal_zero_one_Ici, gaussianReal_zero_one_Iic]
          ring
    have hchernoff : 2 * gaussianQ u ≤ (m : ℝ) ^ (-(β + 1)) := by
      have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two hu_pos.le
      have hexp : Real.exp (-u ^ 2 / 2) = (m : ℝ) ^ (-(β + 1)) := by
        rw [hu_sq, Real.rpow_def_of_pos hm_pos]
        ring_nf
      linarith
    have hsum : (∑ _ : Fin m, (m : ℝ) ^ (-(β + 1))) = (m : ℝ) ^ (-β) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        (m : ℝ) * (m : ℝ) ^ (-(β + 1))
            = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(β + 1)) := by rw [Real.rpow_one]
        _ = (m : ℝ) ^ (1 + -(β + 1)) := (Real.rpow_add hm_pos 1 (-(β + 1))).symm
        _ = (m : ℝ) ^ (-β) := by ring_nf
    calc
      P.real {a | ∃ i : Fin m, 2 * (β + 1) * ‖x‖ ^ 2 * Real.log m ≤ ⟪a i, x⟫ ^ 2}
          = P.real (⋃ i : Fin m, g i ⁻¹' (Set.Ici u ∪ Set.Iic (-u))) := by rw [hset]
      _ ≤ ∑ i : Fin m, P.real (g i ⁻¹' (Set.Ici u ∪ Set.Iic (-u))) :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin m, (m : ℝ) ^ (-(β + 1)) :=
        Finset.sum_le_sum fun i _ ↦ (hcoord i).trans hchernoff
      _ = (m : ℝ) ^ (-β) := hsum
      _ ≤ 2 * (m : ℝ) ^ (-β) := by
        have hrpow_nonneg : 0 ≤ (m : ℝ) ^ (-β) := Real.rpow_nonneg hm_pos.le _
        linarith

/-- Unconditional strict-threshold variant of `errata_intermediate_gaussian_max_repaired`,
valid for every `x : EuclideanSpace ℝ (Fin n)` including `x = 0`. -/
theorem errata_intermediate_gaussian_max_repaired_strict
    {n m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin n)) :
    (Measure.pi fun _ : Fin m ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {a | ∃ i : Fin m, 2 * (β + 1) * ‖x‖ ^ 2 * Real.log m < ⟪a i, x⟫ ^ 2} ≤
      2 * (m : ℝ) ^ (-β) := by
  by_cases hx : x = 0
  · subst hx
    have hempty :
        {a : Fin m → EuclideanSpace ℝ (Fin n) |
            ∃ i : Fin m, 2 * (β + 1) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 * Real.log m <
              ⟪a i, 0⟫ ^ 2} = ∅ := by
      ext a
      simp
    rw [hempty, measureReal_empty]
    positivity
  · refine (measureReal_mono (fun a ha ↦ ?_)).trans
      (errata_intermediate_gaussian_max_repaired hm hβ x hx)
    rcases ha with ⟨i, hi⟩
    exact ⟨i, hi.le⟩

/-- Witness showing that the nonzero-signal assumption `x ≠ 0` is sharp in
`errata_intermediate_gaussian_max_repaired`: at `x = 0`, `n = 1`, `m = 3`, `β = 1`,
the non-strict threshold event holds with probability `1 > 2 / 3`. -/
theorem not_errata_intermediate_gaussian_max_repaired_at_zero :
    ¬ ((Measure.pi fun _ : Fin 3 ↦ stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {a | ∃ i : Fin 3,
          2 * ((1 : ℝ) + 1) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 * Real.log 3 ≤
            ⟪a i, (0 : EuclideanSpace ℝ (Fin 1))⟫ ^ 2} ≤
        2 * ((3 : ℕ) : ℝ) ^ (-(1 : ℝ))) := by
  have huniv :
      {a : Fin 3 → EuclideanSpace ℝ (Fin 1) |
          ∃ i : Fin 3,
            2 * ((1 : ℝ) + 1) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 * Real.log 3 ≤
              ⟪a i, (0 : EuclideanSpace ℝ (Fin 1))⟫ ^ 2} = Set.univ := by
    ext a
    simp
  rw [huniv, probReal_univ]
  norm_num

end Papers.arxiv_2502_13263
