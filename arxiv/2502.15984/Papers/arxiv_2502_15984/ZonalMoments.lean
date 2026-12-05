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

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2502_15984.TailAsymptotics

import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Zonal Inner-Product Moments, Positive-Definiteness, and Spherical Designs

Formalizes the zonal moment identities and positive-definiteness lemmas from Section 2 and
Appendix A of Dmitriy Bilyk and Johann S. Brauchart, *On the lower bounds for the spherical cap
discrepancy* (`arXiv:2502.15984`):
1. **Zonal inner-product integrals on $\mathbb{S}^d$**:
   exact vanishing for odd powers, exact Pochhammer ratio $\frac{(1/2)_r}{((d+1)/2)_r}$ for even
   powers $m = 2r$, asymptotic decay $\frac{\Gamma((d+1)/2)}{\Gamma(1/2)} r^{-d/2}$, strict upper
   bound for all $r \ge 1$, and strict monotonicity in $r$.
2. **Positive-definiteness of zonal monomial kernels** (`\label{lem:1st.non.negativity}` and
   `\label{eq:diff}`): $I_m(\nu) - I_m(\sigma_d) \ge 0$ for every Borel probability measure $\nu$
   on $\mathbb{S}^d$ and in particular for every $N$-point configuration, together with vanishing
   on spherical $m$-designs.

## Main declarations

* `Papers.arxiv_2502_15984.zonalMomentEnergy`,
  `Papers.arxiv_2502_15984.integral_inner_pow_odd`,
  `Papers.arxiv_2502_15984.integral_inner_pow_even`,
  `Papers.arxiv_2502_15984.double_integral_inner_pow_odd`,
  `Papers.arxiv_2502_15984.double_integral_inner_pow_even`,
  `Papers.arxiv_2502_15984.tendsto_double_integral_inner_pow_even`,
  `Papers.arxiv_2502_15984.double_integral_inner_pow_even_lt`,
  `Papers.arxiv_2502_15984.pochhammer_half_div_strictAnti`.
* `Papers.arxiv_2502_15984.zonalMomentEnergy_nonneg`,
  `Papers.arxiv_2502_15984.zonalMomentEnergy_sub_uniformSphere_nonneg`,
  `Papers.arxiv_2502_15984.empirical_inner_pow_sub_integral_nonneg`,
  `Papers.arxiv_2502_15984.IsSphericalDesign`,
  `Papers.arxiv_2502_15984.empirical_inner_pow_sub_integral_eq_zero_of_design`.

## Source correspondence

* `Lower_bound_spherical_discrepancy_d_sphere_03.tex` (`arXiv:2502.15984`):
  `\label{lem:1st.non.negativity}`, `\label{eq:diff}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_15984

open MeasureTheory ProbabilityTheory Metric Set Filter TauCeti.Probability
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

/-! ### Section 1: Zonal inner-product integrals and asymptotics -/

theorem finrank_euclid_succ (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 :=
  finrank_euclideanSpace_fin

theorem integrable_continuous_sphere {d : ℕ} {μ : Measure (SpherePt d)}
    [IsFiniteMeasure μ] {f : SpherePt d → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ hM x (mem_univ x))

theorem integrable_continuous_sphere_prod {d : ℕ} {μ ν : Measure (SpherePt d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : SpherePt d × SpherePt d → ℝ}
    (hf : Continuous f) :
    Integrable f (μ.prod ν) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun p ↦ hM p (mem_univ p))

/-- Energy integral $I_m(\mu) = \int_{\mathbb{S}^d} \int_{\mathbb{S}^d}
\langle \mathbf{x}, \mathbf{y} \rangle^m \, d\mu(\mathbf{x}) \, d\mu(\mathbf{y})$ of a Borel
measure $\mu$ on $\mathbb{S}^d$. -/
def zonalMomentEnergy {d : ℕ} (m : ℕ) (μ : Measure (SpherePt d)) : ℝ :=
  ∫ x : SpherePt d, ∫ y : SpherePt d,
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂μ ∂μ

theorem zonalMomentEnergy_def {d : ℕ} (m : ℕ) (μ : Measure (SpherePt d)) :
    zonalMomentEnergy m μ =
      ∫ x : SpherePt d, ∫ y : SpherePt d,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂μ ∂μ := by
  rfl

theorem empirical_integral_eq_sum {d N : ℕ} (x : Fin N → SpherePt d)
    {f : SpherePt d → ℝ} (hf : Continuous f) :
    ∫ u : SpherePt d, f u ∂empiricalSphereMeasure x =
      (1 / (N : ℝ)) * ∑ k : Fin N, f (x k) := by
  rw [empiricalSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, one_div, integral_finsetSum_measure (fun k _ ↦ integrable_dirac (by simp))]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact integral_dirac' f (x k) hf.measurable.stronglyMeasurable

/-- On an empirical $N$-point measure, `zonalMomentEnergy m` equals the normalized double sum
$\frac{1}{N^2} \sum_{j,k=1}^N \langle \mathbf{x}_j, \mathbf{x}_k \rangle^m$. -/
theorem zonalMomentEnergy_empiricalSphereMeasure {d N : ℕ} (x : Fin N → SpherePt d) (m : ℕ) :
    zonalMomentEnergy m (empiricalSphereMeasure x) =
      (1 / (N : ℝ) ^ 2) *
        ∑ j : Fin N, ∑ k : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m := by
  rw [zonalMomentEnergy_def]
  have hinner : ∀ u : SpherePt d,
      ∫ v : SpherePt d,
          ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂empiricalSphereMeasure x =
        (1 / (N : ℝ)) * ∑ k : Fin N,
          ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m := fun u ↦
    empirical_integral_eq_sum x (by fun_prop)
  simp_rw [hinner]
  rw [empirical_integral_eq_sum x (by fun_prop), ← Finset.mul_sum, ← mul_assoc,
    one_div_mul_one_div, sq]

/-- For odd $m$ and every pole $\mathbf{y} \in \mathbb{S}^d$,
$\int_{\mathbb{S}^d} \langle \mathbf{x}, \mathbf{y} \rangle^m \, d\sigma_d(\mathbf{x}) = 0$. -/
theorem integral_inner_pow_odd {d m : ℕ} (hm : Odd m) (y : SpherePt d) :
    (∫ x : SpherePt d,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂uniformSphere d) = 0 := by
  let negIso : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    LinearIsometryEquiv.neg ℝ
  let g : SpherePt d → SpherePt d := Subtype.map negIso fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := negIso.continuous.measurable.subtype_map _
  have hmap : (uniformSphere d).map g = uniformSphere d := by
    rw [uniformSphere_def]
    exact negIso.map_uniformSphereMeasure
  have hf_meas : AEStronglyMeasurable
      (fun x : SpherePt d ↦
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m)
      ((uniformSphere d).map g) := by
    rw [hmap]
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have h := integral_map hg_meas.aemeasurable hf_meas
  rw [hmap] at h
  have hg_val : ∀ x : SpherePt d,
      ⟪(g x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m =
        -(⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) := by
    intro x
    have hgx : (g x : EuclideanSpace ℝ (Fin (d + 1))) = -(x : EuclideanSpace ℝ (Fin (d + 1))) :=
      rfl
    rw [hgx, inner_neg_left, neg_eq_neg_one_mul, mul_pow, hm.neg_one_pow, neg_one_mul]
  simp_rw [hg_val, integral_neg] at h
  linarith

/-- For odd $m$, $\int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \langle \mathbf{x}, \mathbf{y} \rangle^m
\, d\sigma_d(\mathbf{x}) \, d\sigma_d(\mathbf{y}) = 0$. -/
theorem double_integral_inner_pow_odd {d m : ℕ} (hm : Odd m) :
    (∫ x : SpherePt d, ∫ y : SpherePt d,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m
        ∂uniformSphere d ∂uniformSphere d) = 0 := by
  have hin : ∀ x : SpherePt d,
      (∫ y : SpherePt d,
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂uniformSphere d) = 0 := by
    intro x
    rw [integral_congr_ae (ae_of_all _ fun y ↦ by rw [real_inner_comm])]
    exact integral_inner_pow_odd hm x
  simp_rw [hin, integral_zero]

/-- For $d \ge 1$, $r \ge 0$, and every pole $\mathbf{y} \in \mathbb{S}^d$,
$$\int_{\mathbb{S}^d} \langle \mathbf{x}, \mathbf{y} \rangle^{2r} \, d\sigma_d(\mathbf{x})
  = \frac{(1/2)_r}{((d+1)/2)_r}.$$ -/
theorem integral_inner_pow_even {d : ℕ} (hd : 1 ≤ d) (r : ℕ) (y : SpherePt d) :
    (∫ x : SpherePt d,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r) ∂uniformSphere d) =
      pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r := by
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [finrank_euclid_succ]; omega
  have hmap := map_sq_inner_uniformSphereMeasure hfin (y : EuclideanSpace ℝ (Fin (d + 1)))
  rw [finrank_euclid_succ, norm_eq_of_mem_sphere y, one_pow] at hmap
  simp only [one_mul, Measure.map_id', Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hmap
  have hd_half : 0 < (d : ℝ) / 2 := by positivity
  have hmeas_sq : Measurable (fun u : SpherePt d ↦
      ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
        (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2) := by fun_prop
  have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ r)
      ((uniformSphere d).map (fun u : SpherePt d ↦
        ⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
          (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2)) := by
    rw [uniformSphere_def, hmap]
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have hint := integral_map hmeas_sq.aemeasurable hf_meas
  rw [uniformSphere_def, hmap, integral_pow_betaMeasure_eq_prod (by norm_num) hd_half r] at hint
  have hcomm : ∀ x : SpherePt d,
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r) =
      (⟪(y : EuclideanSpace ℝ (Fin (d + 1))),
        (x : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2) ^ r := by
    intro x
    rw [real_inner_comm, ← pow_mul]
  simp_rw [hcomm]
  rw [← uniformSphere_def] at hint
  rw [← hint, Finset.prod_div_distrib]
  have hp : ∀ (a : ℝ) (n : ℕ), ∏ i ∈ Finset.range n, (a + (i : ℝ)) = pochhammer a n := by
    intro a n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, ih, pochhammer_succ, mul_comm]
  rw [hp (1 / 2) r, show (1 / 2 : ℝ) + (d : ℝ) / 2 = ((d : ℝ) + 1) / 2 by ring,
    hp (((d : ℝ) + 1) / 2) r]

/-- For $d \ge 1$ and $m = 2r$,
$$\int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \langle \mathbf{x}, \mathbf{y} \rangle^{2r} \,
  d\sigma_d(\mathbf{x}) \, d\sigma_d(\mathbf{y}) = \frac{(1/2)_r}{((d+1)/2)_r}.$$ -/
theorem double_integral_inner_pow_even {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    (∫ x : SpherePt d, ∫ y : SpherePt d,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r)
        ∂uniformSphere d ∂uniformSphere d) =
      pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r := by
  have hin : ∀ x : SpherePt d,
      (∫ y : SpherePt d,
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r) ∂uniformSphere d) =
        pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r := by
    intro x
    rw [integral_congr_ae (ae_of_all _ fun y ↦ by rw [real_inner_comm])]
    exact integral_inner_pow_even hd r x
  simp_rw [hin, integral_const, probReal_univ, one_smul]

/-- Asymptotic behavior of the even zonal moment integral: for $d \ge 2$ (in fact $d \ge 1$),
$$\frac{(1/2)_r}{((d+1)/2)_r} \sim \frac{\Gamma(\frac{d+1}{2})}{\Gamma(\frac{1}{2})} \,
  \frac{1}{r^{d/2}} \quad \text{as } r \to \infty.$$ -/
theorem tendsto_double_integral_inner_pow_even {d : ℕ} (hd : 1 ≤ d) :
    Tendsto
      (fun r : ℕ ↦
        (∫ x : SpherePt d, ∫ y : SpherePt d,
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r)
            ∂uniformSphere d ∂uniformSphere d) /
          ((Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2)) *
            (1 / (r : ℝ) ^ ((d : ℝ) / 2))))
      atTop (𝓝 1) := by
  have hg := tendsto_gamma_add_div_gamma_add (1 / 2 : ℝ) (((d : ℝ) + 1) / 2)
  refine hg.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [double_integral_inner_pow_even hd r,
    pochhammer_eq_gamma_div_gamma r (fun k _ ↦ by positivity)
      (Real.Gamma_pos_of_pos (by norm_num)).ne',
    pochhammer_eq_gamma_div_gamma r (fun k _ ↦ by positivity)
      (Real.Gamma_pos_of_pos (by positivity)).ne',
    add_comm (1 / 2 : ℝ), add_comm (((d : ℝ) + 1) / 2),
    show (1 / 2 : ℝ) - ((d : ℝ) + 1) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hr_pos.le]
  have hG1 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGd : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGrd : Real.Gamma ((r : ℝ) + ((d : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hrp : (r : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
  field_simp [hG1, hGd, hGrd, hrp]

/-- Strict upper bound for the even zonal moment integral for all $d \ge 2$ (and $d \ge 1$) and
$r \ge 1$:
$$\int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \langle \mathbf{x}, \mathbf{y} \rangle^{2r} \,
  d\sigma_d(\mathbf{x}) \, d\sigma_d(\mathbf{y})
  < \frac{\Gamma(\frac{d+1}{2})}{\Gamma(\frac{1}{2})} \, \frac{1}{r^{d/2}}.$$ -/
theorem double_integral_inner_pow_even_lt {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    (∫ x : SpherePt d, ∫ y : SpherePt d,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * r)
        ∂uniformSphere d ∂uniformSphere d) <
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2)) * (1 / (r : ℝ) ^ ((d : ℝ) / 2)) := by
  rw [double_integral_inner_pow_even hd r]
  exact pochhammer_half_div_lt hd hr

/-- Strict monotonicity of the even zonal moments $\frac{(1/2)_r}{((d+1)/2)_r}$ in
$r \in \mathbb{N}$
for $d \ge 2$. -/
theorem pochhammer_half_div_strictAnti {d : ℕ} (hd : 2 ≤ d) :
    StrictAnti (fun r : ℕ ↦ pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r) := by
  refine strictAnti_nat_of_succ_lt fun r ↦ ?_
  have hp1 : 0 < pochhammer (1 / 2) r := pochhammer_pos (by norm_num) r
  have hp2 : 0 < pochhammer (((d : ℝ) + 1) / 2) r := pochhammer_pos (by positivity) r
  have h_eq : pochhammer (1 / 2) (r + 1) / pochhammer (((d : ℝ) + 1) / 2) (r + 1) =
      (pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r) *
        (((r : ℝ) + 1 / 2) / ((r : ℝ) + ((d : ℝ) + 1) / 2)) := by
    rw [pochhammer_succ, pochhammer_succ]
    field_simp [hp2.ne', (by positivity : ((d : ℝ) + 1) / 2 + (r : ℝ) ≠ 0),
      (by positivity : (r : ℝ) + ((d : ℝ) + 1) / 2 ≠ 0)]
    ring
  rw [h_eq]
  have hlt : ((r : ℝ) + 1 / 2) / ((r : ℝ) + ((d : ℝ) + 1) / 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact mul_lt_of_lt_one_right (div_pos hp1 hp2) hlt

/-! ### Section 2: Positive-definiteness of zonal monomial kernels and spherical designs -/

private lemma inner_pow_eq_sum_prod {n m : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ ^ m =
      ∑ α : Fin m → Fin n, (∏ l : Fin m, x.ofLp (α l)) * (∏ l : Fin m, y.ofLp (α l)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum]
    let e : Fin n × (Fin k → Fin n) ≃ (Fin (k + 1) → Fin n) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun ⟨i, f⟩ ↦ by simp
        right_inv := fun f ↦ Fin.cons_self_tail f }
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

private lemma zonalMomentEnergy_eq_sum_sq {d : ℕ} (m : ℕ) (μ : Measure (SpherePt d))
    [IsFiniteMeasure μ] :
    zonalMomentEnergy m μ =
      ∑ α : Fin m → Fin (d + 1),
        (∫ x : SpherePt d,
          (∏ l : Fin m, (x : EuclideanSpace ℝ (Fin (d + 1))).ofLp (α l)) ∂μ) ^ 2 := by
  let Φ : (Fin m → Fin (d + 1)) → SpherePt d → ℝ :=
    fun α x ↦ ∏ l : Fin m, (x : EuclideanSpace ℝ (Fin (d + 1))).ofLp (α l)
  have hΦ_cont : ∀ α, Continuous (Φ α) := fun α ↦
    continuous_finsetProd _ fun l _ ↦
      (continuous_apply (α l)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  rw [zonalMomentEnergy_def]
  have hinner : ∀ x : SpherePt d,
      ∫ y : SpherePt d,
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
            (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂μ =
        ∑ α : Fin m → Fin (d + 1), Φ α x * ∫ y : SpherePt d, Φ α y ∂μ := by
    intro x
    simp_rw [inner_pow_eq_sum_prod]
    rw [integral_finsetSum _ fun α _ ↦
      (integrable_continuous_sphere (hΦ_cont α)).const_mul _]
    exact Finset.sum_congr rfl fun α _ ↦ integral_const_mul _ _
  simp_rw [hinner]
  rw [integral_finsetSum _ fun α _ ↦
    (integrable_continuous_sphere (hΦ_cont α)).mul_const _]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_mul_const, sq]

/-- For any finite Borel measure $\mu$ on $\mathbb{S}^d$ and $m \ge 0$, the zonal moment energy
$I_m(\mu) = \iint \langle \mathbf{x}, \mathbf{y} \rangle^m \, d\mu(\mathbf{x}) \, d\mu(\mathbf{y})$
is nonnegative. -/
theorem zonalMomentEnergy_nonneg {d : ℕ} (m : ℕ) (μ : Measure (SpherePt d))
    [IsFiniteMeasure μ] :
    0 ≤ zonalMomentEnergy m μ := by
  rw [zonalMomentEnergy_eq_sum_sq m μ]
  exact Finset.sum_nonneg fun α _ ↦ sq_nonneg _

private lemma inner_integral_uniformSphere_eq_zonalMomentEnergy {d : ℕ} (hd : 1 ≤ d)
    (m : ℕ) (y : SpherePt d) :
    (∫ x : SpherePt d,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂uniformSphere d) =
      zonalMomentEnergy m (uniformSphere d) := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | hodd
  · rw [ ← two_mul, integral_inner_pow_even hd r y, zonalMomentEnergy_def,
      double_integral_inner_pow_even hd r ]
  · rw [integral_inner_pow_odd hodd y, zonalMomentEnergy_def,
      double_integral_inner_pow_odd hodd]

/-- General measure-theoretic non-negativity $I_m(\nu) - I_m(\sigma_d) \ge 0$ for every Borel
probability measure $\nu$ on $\mathbb{S}^d$ ($d \ge 1$) and every $m \ge 0$. -/
theorem zonalMomentEnergy_sub_uniformSphere_nonneg {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (ν : Measure (SpherePt d)) [IsProbabilityMeasure ν] :
    0 ≤ zonalMomentEnergy m ν - zonalMomentEnergy m (uniformSphere d) := by
  let Φ : (Fin m → Fin (d + 1)) → SpherePt d → ℝ :=
    fun α x ↦ ∏ l : Fin m, (x : EuclideanSpace ℝ (Fin (d + 1))).ofLp (α l)
  have hΦ_cont : ∀ α, Continuous (Φ α) := fun α ↦
    continuous_finsetProd _ fun l _ ↦
      (continuous_apply (α l)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have hcross : ∑ α : Fin m → Fin (d + 1),
      (∫ x : SpherePt d, Φ α x ∂ν) * (∫ y : SpherePt d, Φ α y ∂uniformSphere d) =
      zonalMomentEnergy m (uniformSphere d) := by
    have h1 : ∑ α : Fin m → Fin (d + 1),
        (∫ x : SpherePt d, Φ α x ∂ν) * (∫ y : SpherePt d, Φ α y ∂uniformSphere d) =
        ∫ y : SpherePt d,
          (∫ x : SpherePt d,
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂uniformSphere d) ∂ν := by
      have hinner : ∀ y : SpherePt d,
          ∫ x : SpherePt d,
              ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
                (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂uniformSphere d =
            ∑ α : Fin m → Fin (d + 1), (∫ x : SpherePt d, Φ α x ∂uniformSphere d) * Φ α y := by
        intro y
        simp_rw [inner_pow_eq_sum_prod]
        rw [integral_finsetSum _ fun α _ ↦
          (integrable_continuous_sphere (hΦ_cont α)).mul_const _]
        exact Finset.sum_congr rfl fun α _ ↦ integral_mul_const _ _
      simp_rw [hinner]
      rw [integral_finsetSum _ fun α _ ↦
        (integrable_continuous_sphere (hΦ_cont α)).const_mul _]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_const_mul, mul_comm]
    rw [h1]
    simp_rw [inner_integral_uniformSphere_eq_zonalMomentEnergy hd m, integral_const,
      probReal_univ, one_smul]
  have hsq_id : zonalMomentEnergy m ν - zonalMomentEnergy m (uniformSphere d) =
      ∑ α : Fin m → Fin (d + 1),
        (∫ x : SpherePt d, Φ α x ∂ν - ∫ x : SpherePt d, Φ α x ∂uniformSphere d) ^ 2 := by
    have hsum_sq : ∑ α : Fin m → Fin (d + 1),
        (∫ x : SpherePt d, Φ α x ∂ν - ∫ x : SpherePt d, Φ α x ∂uniformSphere d) ^ 2 =
        (∑ α, (∫ x, Φ α x ∂ν) ^ 2) -
          2 * (∑ α, (∫ x, Φ α x ∂ν) * (∫ x, Φ α x ∂uniformSphere d)) +
          (∑ α, (∫ x, Φ α x ∂uniformSphere d) ^ 2) := by
      have hexp : ∀ α : Fin m → Fin (d + 1),
          (∫ x : SpherePt d, Φ α x ∂ν - ∫ x : SpherePt d, Φ α x ∂uniformSphere d) ^ 2 =
            (∫ x, Φ α x ∂ν) ^ 2 -
              2 * ((∫ x, Φ α x ∂ν) * (∫ x, Φ α x ∂uniformSphere d)) +
              (∫ x, Φ α x ∂uniformSphere d) ^ 2 := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_sq, ← zonalMomentEnergy_eq_sum_sq m ν,
      ← zonalMomentEnergy_eq_sum_sq m (uniformSphere d), hcross]
    ring
  rw [hsq_id]
  exact Finset.sum_nonneg fun α _ ↦ sq_nonneg _

/-- Real Welch-Sidel'nikov non-negativity bound on $\mathbb{S}^d$: for $d \ge 2$ (and $d \ge 1$),
$N \ge 1$, all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$, and all $m \ge 0$,
$$\frac{1}{N^2} \sum_{j=1}^N \sum_{k=1}^N \langle \mathbf{x}_j, \mathbf{x}_k \rangle^m
  - \int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \langle \mathbf{x}, \mathbf{y} \rangle^m \,
    d\sigma_d(\mathbf{x}) \, d\sigma_d(\mathbf{y}) \ge 0.$$ -/
theorem empirical_inner_pow_sub_integral_nonneg {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → SpherePt d) (m : ℕ) :
    0 ≤ (1 / (N : ℝ) ^ 2) *
          (∑ j : Fin N, ∑ k : Fin N,
            ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
              (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) -
        ∫ u : SpherePt d, ∫ v : SpherePt d,
          ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m
          ∂uniformSphere d ∂uniformSphere d := by
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  have h := zonalMomentEnergy_sub_uniformSphere_nonneg (by omega : 1 ≤ d) m
    (empiricalSphereMeasure x)
  rwa [zonalMomentEnergy_empiricalSphereMeasure, zonalMomentEnergy_def] at h

/-- A configuration $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$ is a spherical $t$-design
if its empirical average integrates every multivariate polynomial on $\mathbb{R}^{d+1}$ of total
degree at most $t$ exactly against $\sigma_d$. -/
def IsSphericalDesign {d N : ℕ} (t : ℕ) (x : Fin N → SpherePt d) : Prop :=
  ∀ p : MvPolynomial (Fin (d + 1)) ℝ, p.totalDegree ≤ t →
    (1 / (N : ℝ)) *
        (∑ j : Fin N,
          MvPolynomial.eval (fun i ↦ (x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp i) p) =
      ∫ u : SpherePt d,
        MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp i) p
        ∂uniformSphere d

theorem isSphericalDesign_iff {d N : ℕ} {t : ℕ} {x : Fin N → SpherePt d} :
    IsSphericalDesign t x ↔
      ∀ p : MvPolynomial (Fin (d + 1)) ℝ, p.totalDegree ≤ t →
        (1 / (N : ℝ)) *
            (∑ j : Fin N,
              MvPolynomial.eval (fun i ↦ (x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp i) p) =
          ∫ u : SpherePt d,
            MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp i) p
            ∂uniformSphere d := by
  rfl

/-- For any spherical $m$-design $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$ ($d \ge 1$,
$N \ge 1$), the $m$-th zonal moment discrepancy vanishes identically. -/
theorem empirical_inner_pow_sub_integral_eq_zero_of_design {d N m : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {x : Fin N → SpherePt d} (hdes : IsSphericalDesign m x) :
    (1 / (N : ℝ) ^ 2) *
        (∑ j : Fin N, ∑ k : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x k : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) -
      (∫ u : SpherePt d, ∫ v : SpherePt d,
        ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
          (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m
        ∂uniformSphere d ∂uniformSphere d) = 0 := by
  have _ := hN
  let P_mono : (Fin m → Fin (d + 1)) → MvPolynomial (Fin (d + 1)) ℝ :=
    fun α ↦ ∏ l : Fin m, MvPolynomial.X (α l)
  have hdeg : ∀ α : Fin m → Fin (d + 1), (P_mono α).totalDegree ≤ m := by
    intro α
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  have heval : ∀ (α : Fin m → Fin (d + 1)) (u : SpherePt d),
      MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp i) (P_mono α) =
        ∏ l : Fin m, (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp (α l) := by
    intro α u
    simp [P_mono]
  have hΦ_eq : ∀ α : Fin m → Fin (d + 1),
      (1 / (N : ℝ)) *
          (∑ j : Fin N, ∏ l : Fin m, (x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp (α l)) =
        ∫ u : SpherePt d,
          (∏ l : Fin m, (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp (α l)) ∂uniformSphere d := by
    intro α
    have h := hdes (P_mono α) (hdeg α)
    simp_rw [heval] at h
    exact h
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  have hdisc := zonalMomentEnergy_eq_sum_sq m (empiricalSphereMeasure x)
  rw [zonalMomentEnergy_empiricalSphereMeasure] at hdisc
  have hΦ_emp : ∀ α : Fin m → Fin (d + 1),
      (∫ u : SpherePt d,
        (∏ l : Fin m, (u : EuclideanSpace ℝ (Fin (d + 1))).ofLp (α l))
        ∂empiricalSphereMeasure x) =
      (1 / (N : ℝ)) *
        ∑ j : Fin N, ∏ l : Fin m, (x j : EuclideanSpace ℝ (Fin (d + 1))).ofLp (α l) :=
    fun α ↦ empirical_integral_eq_sum x (continuous_finsetProd _ fun l _ ↦
      (continuous_apply (α l)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
  simp_rw [hΦ_emp] at hdisc
  have hcont_int := zonalMomentEnergy_eq_sum_sq m (uniformSphere d)
  rw [zonalMomentEnergy_def] at hcont_int
  have _ := hd
  rw [hdisc, hcont_int]
  simp_rw [hΦ_eq, sub_self]

end Papers.arxiv_2502_15984
