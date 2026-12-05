module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, "Generalized Hilbert matrix
   operators acting on weighted sequence spaces", arXiv:2504.19743,
   https://arxiv.org/abs/2504.19743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19743.LpBoundedness

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Test Sequence and Asymptotic Lower Bound (Claim 3.3) for $H_\mu^{\alpha,\beta}$

This module formalizes the test-sequence construction and Claim 3.3 of Section 3.2:

* `testSeqLpReal` / `testSeqLp`: the test sequence
  $a_m(\varepsilon) = (m + 1)_\alpha (m + 1)_\beta^{-1/p}
  (m + \beta + 1)^{-(1/p + \varepsilon)}$ (line 401 of the paper),
  with `weightLp1_mul_norm_testSeqLp_rpow` and `memWeightedSeqLp_testSeqLp`.
* `claim_lower_bound_majorantIntegral` (**Claim 3.3**): uniform-in-$\varepsilon$
  asymptotic lower bound for $[w_2(n)]^{1/p} A_n$.

## Source correspondence

* `GH-25-R-2-sub.tex`:
  - `\label{am}` (equation (3.5)): `testSeqLpReal`, `testSeqLp`.
  - `\label{cla}` (Claim 3.3): `claim_lower_bound_majorantIntegral`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_19743

section LowerBound

/-- Real test sequence $a_m(\varepsilon) = (m + 1)_\alpha (m + 1)_\beta^{-1/p}
(m + \beta + 1)^{-(1/p + \varepsilon)}$ used in Section 3.2 (line 401 of the paper). -/
def testSeqLpReal (α β p eps : ℝ) (m : ℕ) : ℝ :=
  pochhammerReal (m : ℝ) α * pochhammerReal (m : ℝ) β ^ (-(1 / p)) *
    ((m : ℝ) + β + 1) ^ (-(1 / p + eps))

/-- Complex test sequence $a_m(\varepsilon)$ in $\ell_{w_1}^p$. -/
def testSeqLp (α β p eps : ℝ) (m : ℕ) : ℂ :=
  ((testSeqLpReal α β p eps m : ℝ) : ℂ)

/-- Definitional unfolding of `testSeqLp`. -/
theorem testSeqLp_def (α β p eps : ℝ) (m : ℕ) :
    testSeqLp α β p eps m = ((testSeqLpReal α β p eps m : ℝ) : ℂ) :=
  rfl

/-- Strict positivity of `testSeqLpReal α β p eps m`. -/
theorem testSeqLpReal_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (p eps : ℝ) (m : ℕ) :
    0 < testSeqLpReal α β p eps m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact mul_pos (mul_pos (pochhammerReal_pos (by linarith) (by linarith))
    (Real.rpow_pos_of_pos (pochhammerReal_pos (by linarith) (by linarith)) _))
    (Real.rpow_pos_of_pos (by linarith) _)

/-- Exact identity $w_1(m) |a_m(\varepsilon)|^p = (m + \beta + 1)^{-1 - p\varepsilon}$
(line 403 of the paper). -/
theorem weightLp1_mul_norm_testSeqLp_rpow {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hp : 0 < p) (eps : ℝ) (m : ℕ) :
    weightLp1 α β p m * ‖testSeqLp α β p eps m‖ ^ p =
      ((m : ℝ) + β + 1) ^ (-1 - p * eps) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpα : 0 < pochhammerReal (m : ℝ) α := pochhammerReal_pos (by linarith) (by linarith)
  have hpβ : 0 < pochhammerReal (m : ℝ) β := pochhammerReal_pos (by linarith) (by linarith)
  have hnb : 0 < (m : ℝ) + β + 1 := by linarith
  rw [testSeqLp, Complex.norm_real,
    Real.norm_of_nonneg (testSeqLpReal_pos hα hβ p eps m).le, testSeqLpReal,
    Real.mul_rpow (mul_nonneg hpα.le (Real.rpow_nonneg hpβ.le _)) (Real.rpow_nonneg hnb.le _),
    Real.mul_rpow hpα.le (Real.rpow_nonneg hpβ.le _),
    ← Real.rpow_mul hpβ.le, ← Real.rpow_mul hnb.le, weightLp1_def]
  have h2 : pochhammerReal (m : ℝ) β ^ (-(1 / p) * p) = pochhammerReal (m : ℝ) β ^ (-1 : ℝ) := by
    congr 1; field_simp [hp.ne']
  have h3 : -(1 / p + eps) * p = -1 - p * eps := by
    field_simp [hp.ne']; ring
  rw [h2, h3]
  have hcancel1 : pochhammerReal (m : ℝ) α ^ (-p) * pochhammerReal (m : ℝ) α ^ p = 1 := by
    rw [← Real.rpow_add hpα, neg_add_cancel, Real.rpow_zero]
  have hcancel2 : pochhammerReal (m : ℝ) β * pochhammerReal (m : ℝ) β ^ (-1 : ℝ) = 1 := by
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hpβ.ne']
  calc
    pochhammerReal (m : ℝ) α ^ (-p) * pochhammerReal (m : ℝ) β *
        (pochhammerReal (m : ℝ) α ^ p * pochhammerReal (m : ℝ) β ^ (-1 : ℝ) *
          ((m : ℝ) + β + 1) ^ (-1 - p * eps))
      = (pochhammerReal (m : ℝ) α ^ (-p) * pochhammerReal (m : ℝ) α ^ p) *
          (pochhammerReal (m : ℝ) β * pochhammerReal (m : ℝ) β ^ (-1 : ℝ)) *
          ((m : ℝ) + β + 1) ^ (-1 - p * eps) := by ring
    _ = ((m : ℝ) + β + 1) ^ (-1 - p * eps) := by rw [hcancel1, hcancel2, one_mul, one_mul]

/-- Membership of `testSeqLp α β p eps` in $\ell_{w_1}^p$ for $\varepsilon > 0$. -/
theorem memWeightedSeqLp_testSeqLp {α β p eps : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hp : 0 < p) (heps : 0 < eps) :
    MemWeightedSeqLp (weightLp1 α β p) p (testSeqLp α β p eps) := by
  rw [memWeightedSeqLp_def]
  simp_rw [weightLp1_mul_norm_testSeqLp_rpow hα hβ hp eps]
  have hnat : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-1 - p * eps) := by
    have h0 := (Real.summable_nat_rpow_inv (p := 1 + p * eps)).mpr (by linarith [mul_pos hp heps])
    refine (Summable.comp_injective h0 (add_left_injective 1)).congr fun m ↦ ?_
    rw [Function.comp_apply, Nat.cast_add, Nat.cast_one, ← Real.rpow_neg (by positivity)]
    congr 2; ring
  let c : ℝ := min 1 (β + 1)
  have hc : 0 < c := lt_min zero_lt_one (by linarith)
  refine (hnat.mul_left (c ^ (-1 - p * eps))).of_nonneg_of_le
    (fun m ↦ Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) _) fun m ↦ ?_
  have hbase : c * ((m : ℝ) + 1) ≤ (m : ℝ) + β + 1 := by
    have hc1 : c ≤ 1 := min_le_left _ _
    have hc2 : c ≤ β + 1 := min_le_right _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    ((m : ℝ) + β + 1) ^ (-1 - p * eps)
      ≤ (c * ((m : ℝ) + 1)) ^ (-1 - p * eps) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith [mul_pos hp heps])
    _ = c ^ (-1 - p * eps) * ((m : ℝ) + 1) ^ (-1 - p * eps) :=
        Real.mul_rpow hc.le (by positivity)

private lemma integrableOn_exp_neg_mul_rpow {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x) * x ^ (b - 1)) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).continuousOn_mul
        ((continuous_const.mul continuous_id).rexp.continuousOn))
  · have hscale : Tendsto (fun x : ℝ ↦ c * x) atTop atTop :=
      Filter.tendsto_id.const_mul_atTop hc
    have ho : (fun x : ℝ ↦ Real.exp (-c * x) * x ^ (b - 1)) =o[atTop]
        fun x : ℝ ↦ Real.exp (-(c / 2) * x) := by
      have ho0 :=
        ((Real.Gamma_integrand_isLittleO (b - 1)).comp_tendsto hscale).const_mul_left
          (c ^ (-(b - 1)))
      refine ho0.congr' ?_
        (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_apply]; ring_nf)
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [Function.comp_apply]
      rw [Real.mul_rpow hc.le hx.le, mul_left_comm (c ^ (-(b - 1))),
        ← mul_assoc (c ^ (-(b - 1))), ← Real.rpow_add hc, neg_add_cancel,
        Real.rpow_zero, one_mul, neg_mul]
    exact integrable_of_isBigO_exp_neg (half_pos hc)
      (((continuous_const.mul continuous_id).rexp.continuousOn).mul
        (continuousOn_id.rpow_const fun x hx ↦
          Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one hx))))
      ho.isBigO

private lemma lintegral_mul_exp_neg_mul_rpow {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-c * x) * x ^ (b - 1))) =
      ENNReal.ofReal (Real.Gamma b * c ^ (-b)) := by
  have hint := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := b - 1) (b := c)
    zero_lt_one (by linarith) hc
  simp only [Real.rpow_one, sub_add_cancel, div_one, mul_one] at hint
  have hcomm : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (b - 1)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (b - 1) * Real.exp (-c * x) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  have hint_eq : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (b - 1)) =
      Real.Gamma b * c ^ (-b) := by
    rw [hcomm, hint, mul_comm]
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ Real.exp (-c * x) * x ^ (b - 1) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_rpow hb hc) hae, hint_eq]

private lemma majorantSeries_lower_of_rpow_shift {α β b : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβα : -1 < β - α) (hb : 0 < b) {a : ℕ → ℂ} {m₀ : ℕ} {s : ℝ} (hs : 0 < s)
    (ha_low : ∀ m : ℕ, m₀ ≤ m →
      pochhammerReal (m : ℝ) α * ((m : ℝ) + s) ^ (-b) ≤ ‖a m‖)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hE_summ : Summable fun m : ℕ ↦
      genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖) :
    pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
        (((s - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t)) ^ (-b) -
      ∑ m ∈ Finset.range m₀,
        genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
          (pochhammerReal (m : ℝ) α * ((m : ℝ) + s) ^ (-b)) ≤
      majorantSeries α β a n t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hGamma_b : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hsum_all : Summable fun m : ℕ ↦
      genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
        (pochhammerReal (m : ℝ) α * ((m : ℝ) + s) ^ (-b)) := by
    refine ((hasSum_genHilbertKernel_mul_pochhammer_left hα hβ hβα n ht).summable.mul_right
      ((1 - t) ^ n * s ^ (-b))).of_nonneg_of_le (fun m ↦ ?_) fun m ↦ ?_
    · have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
        (mul_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le
          (Real.rpow_nonneg (by linarith) _))
    · have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hpow_le : ((m : ℝ) + s) ^ (-b) ≤ s ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos hs (by linarith) (by linarith)
      have hpα_pos : 0 < pochhammerReal (m : ℝ) α :=
        pochhammerReal_pos (γ := (m : ℝ)) (s := α) (by linarith) (by linarith)
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow_le hpα_pos.le)
        (kernelFactor_nonneg hα hβ hβα m n ht)
      linarith [show genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
        (pochhammerReal (m : ℝ) α * s ^ (-b)) =
        (genHilbertKernel α β m n * t ^ m * pochhammerReal (m : ℝ) α) *
          ((1 - t) ^ n * s ^ (-b)) by ring]
  have h_enn_lower : ENNReal.ofReal
      (pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
        (((s - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t)) ^ (-b)) ≤
      ∑' m : ℕ, ENNReal.ofReal (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
        (pochhammerReal (m : ℝ) α * ((m : ℝ) + s) ^ (-b))) := by
    have hterm_laplace : ∀ m : ℕ,
        ENNReal.ofReal (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
          (pochhammerReal (m : ℝ) α * ((m : ℝ) + s) ^ (-b))) =
        ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (((1 - t) ^ n * (Real.Gamma b)⁻¹) *
            (Real.exp (-s * x) * x ^ (b - 1) *
              (genHilbertKernel α β m n * (t * Real.exp (-x)) ^ m *
                pochhammerReal (m : ℝ) α))) ∂volume := by
      intro m
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [rpow_neg_eq_inv_Gamma_mul_integral (by linarith : 0 < (m : ℝ) + s) hb]
      have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          0 ≤ Real.exp (-((m : ℝ) + s) * x) * x ^ (b - 1) := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact Eventually.of_forall fun x hx ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
      have hfactor_nn : 0 ≤ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
          pochhammerReal (m : ℝ) α * (Real.Gamma b)⁻¹ :=
        mul_nonneg (mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
          (pochhammerReal_pos (by linarith) (by linarith)).le) (inv_nonneg.mpr hGamma_b.le)
      have hrearr : genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
          (pochhammerReal (m : ℝ) α *
            ((Real.Gamma b)⁻¹ *
              ∫ x in Set.Ioi (0 : ℝ), Real.exp (-((m : ℝ) + s) * x) * x ^ (b - 1))) =
          (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
            pochhammerReal (m : ℝ) α * (Real.Gamma b)⁻¹) *
            ∫ x in Set.Ioi (0 : ℝ), Real.exp (-((m : ℝ) + s) * x) * x ^ (b - 1) := by ring
      rw [hrearr, ENNReal.ofReal_mul hfactor_nn,
        ofReal_integral_eq_lintegral_ofReal
          (integrableOn_exp_neg_mul_rpow hb (by linarith)) hae,
        ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [← ENNReal.ofReal_mul hfactor_nn]
      congr 1
      have hexp_split : Real.exp (-((m : ℝ) + s) * x) =
          Real.exp (-s * x) * (Real.exp (-x)) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [hexp_split, mul_pow]
      ring
    simp_rw [hterm_laplace]
    have hmeas : ∀ m : ℕ, AEMeasurable (fun x : ℝ ↦
        ENNReal.ofReal (((1 - t) ^ n * (Real.Gamma b)⁻¹) *
          (Real.exp (-s * x) * x ^ (b - 1) *
            (genHilbertKernel α β m n * (t * Real.exp (-x)) ^ m *
              pochhammerReal (m : ℝ) α)))) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      fun m ↦ (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
    rw [← lintegral_tsum hmeas]
    have h_inner_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
        (∑' m : ℕ, ENNReal.ofReal (((1 - t) ^ n * (Real.Gamma b)⁻¹) *
          (Real.exp (-s * x) * x ^ (b - 1) *
            (genHilbertKernel α β m n * (t * Real.exp (-x)) ^ m *
              pochhammerReal (m : ℝ) α)))) =
        ENNReal.ofReal (pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
          (Real.Gamma b)⁻¹ * Real.exp (-s * x) * x ^ (b - 1) *
          ((1 - t) * (1 - t * Real.exp (-x))⁻¹) ^ ((n : ℝ) + β + 1)) := by
      intro x hx
      have htx_mem : t * Real.exp (-x) ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨mul_pos ht.1 (Real.exp_pos _), ?_⟩
        have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.out])
        nlinarith [ht.1, ht.2]
      have hsum_x := hasSum_genHilbertKernel_mul_pochhammer_left hα hβ hβα n htx_mem
      have hsum_full := (hsum_x.mul_left (Real.exp (-s * x) * x ^ (b - 1))).mul_left
        ((1 - t) ^ n * (Real.Gamma b)⁻¹)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ ?_) hsum_full.summable,
        HasSum.tsum_eq hsum_full]
      · congr 1
        have hden_pos : 0 < 1 - t * Real.exp (-x) := sub_pos.mpr htx_mem.2
        have hpow_split : (1 - t) ^ n * (1 - t * Real.exp (-x)) ^ (-(n : ℝ) - β - 1) =
            (1 - t) ^ (-β - 1) * ((1 - t) * (1 - t * Real.exp (-x))⁻¹) ^ ((n : ℝ) + β + 1) := by
          rw [Real.mul_rpow h1t.le (inv_nonneg.mpr hden_pos.le),
            Real.inv_rpow hden_pos.le, ← Real.rpow_neg hden_pos.le, ← mul_assoc,
            ← Real.rpow_natCast (1 - t) n, ← Real.rpow_add h1t]
          congr 2 <;> ring
        calc
          (1 - t) ^ n * (Real.Gamma b)⁻¹ * (Real.exp (-s * x) * x ^ (b - 1) *
              ((1 - t * Real.exp (-x)) ^ (-(n : ℝ) - β - 1) *
                pochhammerReal ((n : ℝ) + β - α) α))
            = pochhammerReal ((n : ℝ) + β - α) α * (Real.Gamma b)⁻¹ *
                Real.exp (-s * x) * x ^ (b - 1) *
                ((1 - t) ^ n * (1 - t * Real.exp (-x)) ^ (-(n : ℝ) - β - 1)) := by ring
          _ = pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
                (Real.Gamma b)⁻¹ * Real.exp (-s * x) * x ^ (b - 1) *
                ((1 - t) * (1 - t * Real.exp (-x))⁻¹) ^ ((n : ℝ) + β + 1) := by
              rw [hpow_split]; ring
      · have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        exact mul_nonneg (mul_nonneg (pow_nonneg h1t.le n) (inv_nonneg.mpr hGamma_b.le))
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.out.le _))
            (mul_nonneg (mul_nonneg (genHilbertKernel_pos hα hβ hβα m n).le
              (pow_nonneg htx_mem.1.le m)) (pochhammerReal_pos (by linarith) (by linarith)).le))
    rw [setLIntegral_congr_fun measurableSet_Ioi h_inner_eq]
    have hc_pos : 0 < ((s - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t) := by
      have hnum : 0 < (s - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [ht.1, ht.2]
      exact div_pos hnum h1t
    have h_point_le : ∀ x ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
          (Real.Gamma b)⁻¹) *
          (Real.exp (-(((s - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t)) * x) *
            x ^ (b - 1))) ≤
        ENNReal.ofReal (pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
          (Real.Gamma b)⁻¹ * Real.exp (-s * x) * x ^ (b - 1) *
          ((1 - t) * (1 - t * Real.exp (-x))⁻¹) ^ ((n : ℝ) + β + 1)) := by
      intro x hx
      refine ENNReal.ofReal_le_ofReal ?_
      have hlem3 := exp_neg_mul_div_one_sub_le hx.out.le ht.1.le ht.2
      have hpow_le :=
        Real.rpow_le_rpow (Real.exp_pos _).le hlem3 (by linarith : 0 ≤ (n : ℝ) + β + 1)
      rw [← Real.exp_mul] at hpow_le
      have hexp_comb : Real.exp (-(((s - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t)) * x) =
          Real.exp (-s * x) * Real.exp (-t * (1 - t)⁻¹ * x * ((n : ℝ) + β + 1)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [h1t.ne']
        ring
      rw [hexp_comb]
      have hpref2 : 0 ≤ pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
          (Real.Gamma b)⁻¹ * x ^ (b - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le
          (Real.rpow_nonneg h1t.le _)) (inv_nonneg.mpr hGamma_b.le))
          (Real.rpow_nonneg hx.out.le _)
      calc
        pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) * (Real.Gamma b)⁻¹ *
            (Real.exp (-s * x) * Real.exp (-t * (1 - t)⁻¹ * x * ((n : ℝ) + β + 1)) *
              x ^ (b - 1))
          = (pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
              (Real.Gamma b)⁻¹ * x ^ (b - 1)) *
              (Real.exp (-s * x) * Real.exp (-t * (1 - t)⁻¹ * x * ((n : ℝ) + β + 1))) := by ring
        _ ≤ (pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
              (Real.Gamma b)⁻¹ * x ^ (b - 1)) *
              (Real.exp (-s * x) *
                ((1 - t) * (1 - t * Real.exp (-x))⁻¹) ^ ((n : ℝ) + β + 1)) := by gcongr
        _ = pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
              (Real.Gamma b)⁻¹ * Real.exp (-s * x) * x ^ (b - 1) *
              ((1 - t) * (1 - t * Real.exp (-x))⁻¹) ^ ((n : ℝ) + β + 1) := by ring
    refine (setLIntegral_mono' measurableSet_Ioi h_point_le).trans_eq' ?_
    have hpref3 : 0 ≤ pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
        (Real.Gamma b)⁻¹ :=
      mul_nonneg (mul_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le
        (Real.rpow_nonneg h1t.le _)) (inv_nonneg.mpr hGamma_b.le)
    have hmeas_int : Measurable fun x : ℝ ↦ ENNReal.ofReal
        (Real.exp (-(((s - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t)) * x) *
          x ^ (b - 1)) :=
      ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          (measurable_id.pow_const _))
    simp_rw [ENNReal.ofReal_mul hpref3]
    rw [lintegral_const_mul _ hmeas_int,
      lintegral_mul_exp_neg_mul_rpow hb hc_pos, ← ENNReal.ofReal_mul hpref3]
    congr 1
    field_simp [hGamma_b.ne']
  have hreal_lower :
      pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
        (((s - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t)) ^ (-b) ≤
      ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
        (pochhammerReal (m : ℝ) α * ((m : ℝ) + s) ^ (-b)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
        (mul_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le
          (Real.rpow_nonneg (by linarith) _))) hsum_all] at h_enn_lower
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun m ↦ by
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)
        (mul_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le
          (Real.rpow_nonneg (by linarith) _)))).mp h_enn_lower
  have hsplit := hsum_all.sum_add_tsum_nat_add m₀
  have htail_le : (∑' m : ℕ, genHilbertKernel α β (m + m₀) n * t ^ (m + m₀) * (1 - t) ^ n *
      (pochhammerReal ((m + m₀ : ℕ) : ℝ) α * (((m + m₀ : ℕ) : ℝ) + s) ^ (-b))) ≤
      majorantSeries α β a n t := by
    have htail_E := (hE_summ.sum_add_tsum_nat_add m₀).symm
    have hhead_nonneg : 0 ≤ ∑ m ∈ Finset.range m₀,
        genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ :=
      Finset.sum_nonneg fun m _ ↦
        mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)
    have hterm_le : ∀ m : ℕ,
        genHilbertKernel α β (m + m₀) n * t ^ (m + m₀) * (1 - t) ^ n *
          (pochhammerReal ((m + m₀ : ℕ) : ℝ) α * (((m + m₀ : ℕ) : ℝ) + s) ^ (-b)) ≤
        genHilbertKernel α β (m + m₀) n * t ^ (m + m₀) * (1 - t) ^ n * ‖a (m + m₀)‖ :=
      fun m ↦ mul_le_mul_of_nonneg_left
        (ha_low (m + m₀) (Nat.le_add_left m₀ m))
        (kernelFactor_nonneg hα hβ hβα (m + m₀) n ht)
    have h1 := Summable.tsum_le_tsum hterm_le
      ((summable_nat_add_iff m₀).mpr hsum_all) ((summable_nat_add_iff m₀).mpr hE_summ)
    rw [majorantSeries_def, htail_E]
    linarith
  linarith

private lemma weight_testSeq_rel {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    (hp : 0 < p) (eps : ℝ) (n : ℕ) :
    weightLp2 α β p n ^ (1 / p) * pochhammerReal ((n : ℝ) + β - α) α *
        ((n : ℝ) + β + 1) ^ (-((1 / p) * (β + 1) + eps)) =
      (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
        (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p)) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp_nα : 0 < pochhammerReal (n : ℝ) α := pochhammerReal_pos (by linarith) (by linarith)
  have hp_nβ : 0 < pochhammerReal (n : ℝ) β := pochhammerReal_pos (by linarith) (by linarith)
  have hp_nβα : 0 < pochhammerReal ((n : ℝ) + β - α) α :=
    pochhammerReal_pos (by linarith) (by linarith)
  have hnb1 : 0 < (n : ℝ) + β + 1 := by linarith
  have hw1_pow : weightLp1 α β p n ^ (1 / p) =
      (pochhammerReal (n : ℝ) α)⁻¹ * pochhammerReal (n : ℝ) β ^ (1 / p) := by
    rw [weightLp1_def, Real.mul_rpow (Real.rpow_nonneg hp_nα.le _) hp_nβ.le,
      ← Real.rpow_mul hp_nα.le, neg_mul, mul_one_div_cancel hp.ne', Real.rpow_neg_one]
  have hw2_pow : weightLp2 α β p n ^ (1 / p) =
      (pochhammerReal ((n : ℝ) + β - α) α)⁻¹ * pochhammerReal (n : ℝ) β ^ (1 / p) := by
    rw [weightLp2_def, Real.mul_rpow (Real.rpow_nonneg hp_nβα.le _) hp_nβ.le,
      ← Real.rpow_mul hp_nβα.le, neg_mul, mul_one_div_cancel hp.ne', Real.rpow_neg_one]
  have hw1_a : weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n =
      ((n : ℝ) + β + 1) ^ (-(1 / p + eps)) := by
    rw [hw1_pow, testSeqLpReal]
    have hcancel1 : (pochhammerReal (n : ℝ) α)⁻¹ * pochhammerReal (n : ℝ) α = 1 :=
      inv_mul_cancel₀ hp_nα.ne'
    have hcancel2 : pochhammerReal (n : ℝ) β ^ (1 / p) *
        pochhammerReal (n : ℝ) β ^ (-(1 / p)) = 1 := by
      rw [← Real.rpow_add hp_nβ, add_neg_cancel, Real.rpow_zero]
    calc
      (pochhammerReal (n : ℝ) α)⁻¹ * pochhammerReal (n : ℝ) β ^ (1 / p) *
          (pochhammerReal (n : ℝ) α * pochhammerReal (n : ℝ) β ^ (-(1 / p)) *
            ((n : ℝ) + β + 1) ^ (-(1 / p + eps)))
        = ((pochhammerReal (n : ℝ) α)⁻¹ * pochhammerReal (n : ℝ) α) *
            (pochhammerReal (n : ℝ) β ^ (1 / p) * pochhammerReal (n : ℝ) β ^ (-(1 / p))) *
            ((n : ℝ) + β + 1) ^ (-(1 / p + eps)) := by ring
      _ = ((n : ℝ) + β + 1) ^ (-(1 / p + eps)) := by rw [hcancel1, hcancel2, one_mul, one_mul]
  have hb_split : ((n : ℝ) + β + 1) ^ (-((1 / p) * (β + 1) + eps)) =
      ((n : ℝ) + β + 1) ^ (-(1 / p + eps)) * ((n : ℝ) + β + 1) ^ (-β / p) := by
    rw [← Real.rpow_add hnb1]
    congr 1; field_simp [hp.ne']; ring
  calc
    weightLp2 α β p n ^ (1 / p) * pochhammerReal ((n : ℝ) + β - α) α *
        ((n : ℝ) + β + 1) ^ (-((1 / p) * (β + 1) + eps))
      = ((pochhammerReal ((n : ℝ) + β - α) α)⁻¹ * pochhammerReal ((n : ℝ) + β - α) α) *
          pochhammerReal (n : ℝ) β ^ (1 / p) *
          ((n : ℝ) + β + 1) ^ (-((1 / p) * (β + 1) + eps)) := by rw [hw2_pow]; ring
    _ = ((n : ℝ) + β + 1) ^ (-(1 / p + eps)) *
          (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p)) := by
        rw [inv_mul_cancel₀ hp_nβα.ne', one_mul, hb_split]; ring
    _ = (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
          (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p)) := by
        rw [hw1_a]

private lemma claim_lower_bound_pointwise_nonneg {α β p ρ η : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α) (hp : 1 ≤ p)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hη0 : 0 < η) (_hη1 : η < 1 / 2)
    (hβ_nonneg : 0 ≤ β) :
    ∃ N₀ : ℕ, ∀ eps : ℝ, 0 < eps → eps < (1 / p) * (β + 1) →
      ∀ n : ℕ, N₀ ≤ n → ∀ t ∈ Set.Icc η (1 - η),
      (1 - ρ) ^ 2 * (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
        ((1 - t) ^ (-(1 - 1 / p) * (β + 1) + eps) * t ^ (-(1 / p) * (β + 1) - eps)) ≤
        weightLp2 α β p n ^ (1 / p) * majorantSeries α β (testSeqLp α β p eps) n t := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hβ1 : 0 < β + 1 := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlim_poch := tendsto_pochhammerReal_div_rpow hβ p
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_poch ρ hρ0
  set τ : ℝ := (1 - ρ) ^ (-p / (2 * (β + 1))) - 1
  have hτ_pos : 0 < τ := by
    have h1 : 1 < (1 - ρ) ^ (-p / (2 * (β + 1))) := by
      rw [neg_div, Real.rpow_neg h1ρ.le, one_lt_inv₀ (by positivity)]
      exact Real.rpow_lt_one h1ρ.le (by linarith) (by positivity)
    dsimp [τ]; linarith
  set N₃ : ℕ := ⌈(β + 1) / (τ * η)⌉₊ + 1
  refine ⟨max 1 (max N₁ N₃), fun eps heps0 heps1 n hn t ht ↦ ?_⟩
  set b : ℝ := (1 / p) * (β + 1) + eps
  have hb0 : 0 < b := by positivity
  have hb_upper : b < (2 / p) * (β + 1) := by
    have h2p : (1 / p) * (β + 1) + (1 / p) * (β + 1) = (2 / p) * (β + 1) := by ring
    dsimp [b]; linarith
  have hexp_1t : -(1 - 1 / p) * (β + 1) + eps = -(β + 1) + b := by dsimp [b]; ring
  have hexp_t : -(1 / p) * (β + 1) - eps = -b := by dsimp [b]; ring
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_left N₁ N₃).trans (le_max_right 1 _)).trans hn
  have hnN₃ : N₃ ≤ n := ((le_max_right N₁ N₃).trans (le_max_right 1 _)).trans hn
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht_oo.2
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnb_pos : 0 < (n : ℝ) + β := by
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hnb1_pos : 0 < (n : ℝ) + β + 1 := by linarith
  have ha_low : ∀ m : ℕ, 0 ≤ m →
      pochhammerReal (m : ℝ) α * ((m : ℝ) + (β + 1)) ^ (-b) ≤
        ‖testSeqLp α β p eps m‖ := by
    intro m _
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [testSeqLp, Complex.norm_real,
      Real.norm_of_nonneg (testSeqLpReal_pos hα hβ p eps m).le, testSeqLpReal]
    have hpoch_ub := pochhammerReal_le_of_nonneg m hβ_nonneg
    have hpoch_rpow : ((m : ℝ) + β + 1) ^ (-β / p) ≤
        pochhammerReal (m : ℝ) β ^ (-(1 / p)) := by
      rw [neg_div, Real.rpow_neg (by linarith), Real.rpow_neg
        (pochhammerReal_pos (by linarith) (by linarith)).le]
      refine inv_anti₀ (Real.rpow_pos_of_pos
        (pochhammerReal_pos (by linarith) (by linarith)) _) ?_
      have h1 : pochhammerReal (m : ℝ) β ^ (1 / p) ≤ (((m : ℝ) + β + 1) ^ β) ^ (1 / p) :=
        Real.rpow_le_rpow (pochhammerReal_pos (by linarith) (by linarith)).le
          hpoch_ub (by positivity)
      rwa [← Real.rpow_mul (by linarith), mul_one_div] at h1
    have hcomb : ((m : ℝ) + (β + 1)) ^ (-b) =
        ((m : ℝ) + β + 1) ^ (-β / p) * ((m : ℝ) + β + 1) ^ (-(1 / p + eps)) := by
      have harg : (m : ℝ) + (β + 1) = (m : ℝ) + β + 1 := by ring
      rw [harg, ← Real.rpow_add (by linarith)]
      congr 1; dsimp [b]; field_simp [hp0.ne']; ring
    rw [hcomb, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoch_rpow
        (pochhammerReal_pos (by linarith) (by linarith)).le)
      (Real.rpow_nonneg (by linarith) _)
  have ha_mem := memWeightedSeqLp_testSeqLp (p := p) hα hβ hp0 heps0
  have hG := majorantSeries_lower_of_rpow_shift hα hβ hβα hb0 (s := β + 1) hβ1
    ha_low hn1 ht_oo (summable_majorantSeries_and_rpow_le hα hβ hβα hp ha_mem n ht_oo).1
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at hG
  have hnum_eq : ((β + 1 - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t) =
      ((β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1))) *
        (t * ((n : ℝ) + β + 1) * (1 - t)⁻¹) := by
    field_simp [h1t.ne', ht_oo.1.ne', hnb1_pos.ne']
    ring
  have hnum_pos : 0 < β + 1 + (n : ℝ) * t := by
    linarith [hβ1, mul_nonneg hn_nonneg ht_oo.1.le]
  have hratio_le : (β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1)) ≤ 1 + τ := by
    have hceil : (β + 1) / (τ * η) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_of_succ_le hnN₃))
    have hmul1 : β + 1 ≤ τ * η * (n : ℝ) := by
      have h0 := (div_le_iff₀ (mul_pos hτ_pos hη0)).mp hceil
      linarith
    have hmul2 : β + 1 ≤ τ * (t * ((n : ℝ) + β)) := by
      have htη : η ≤ t := ht.1
      have hnb : (n : ℝ) ≤ (n : ℝ) + β := by linarith
      have hstep1 : η * (n : ℝ) ≤ t * ((n : ℝ) + β) :=
        mul_le_mul htη hnb hn_nonneg ht_oo.1.le
      have hstep2 : τ * (η * (n : ℝ)) ≤ τ * (t * ((n : ℝ) + β)) :=
        mul_le_mul_of_nonneg_left hstep1 hτ_pos.le
      linarith [show τ * η * (n : ℝ) = τ * (η * (n : ℝ)) by ring]
    have hdiv_le : (β + 1) / (t * ((n : ℝ) + β)) ≤ τ :=
      (div_le_iff₀ (mul_pos ht_oo.1 hnb_pos)).mpr hmul2
    have hsplit : (β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1)) =
        1 + ((1 - t) * (β + 1)) / (t * ((n : ℝ) + β + 1)) := by
      field_simp [ht_oo.1.ne', hnb1_pos.ne']
      ring
    have hstep : ((1 - t) * (β + 1)) / (t * ((n : ℝ) + β + 1)) ≤
        (β + 1) / (t * ((n : ℝ) + β)) := by
      rw [div_le_div_iff₀ (mul_pos ht_oo.1 hnb1_pos) (mul_pos ht_oo.1 hnb_pos)]
      have h1 : (1 - t) * ((β + 1) * (t * ((n : ℝ) + β))) ≤
          1 * ((β + 1) * (t * ((n : ℝ) + β + 1))) := by
        refine mul_le_mul (by linarith [ht_oo.1])
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith) ht_oo.1.le) hβ1.le)
          (mul_nonneg hβ1.le (mul_nonneg ht_oo.1.le hnb_pos.le)) zero_le_one
      linarith
    linarith
  have hfactor1 : 1 - ρ ≤ ((β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) := by
    have h1 : (1 + τ) ^ (-b) ≤
        ((β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hnum_pos (mul_pos ht_oo.1 hnb1_pos))
        hratio_le (by linarith)
    have h2 : 1 - ρ ≤ (1 + τ) ^ (-b) := by
      have h1τ : 1 + τ = (1 - ρ) ^ (-p / (2 * (β + 1))) := by dsimp [τ]; ring
      rw [h1τ, ← Real.rpow_mul h1ρ.le]
      have hexp_le : -p / (2 * (β + 1)) * (-b) ≤ 1 := by
        have hprod : -p / (2 * (β + 1)) * (-b) = (p / (2 * (β + 1))) * b := by ring
        rw [hprod]
        calc
          (p / (2 * (β + 1))) * b
            ≤ (p / (2 * (β + 1))) * ((2 / p) * (β + 1)) := by gcongr
          _ = 1 := by field_simp [hp0.ne', hβ1.ne']
      calc
        1 - ρ = (1 - ρ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - ρ) ^ (-p / (2 * (β + 1)) * (-b)) :=
            Real.rpow_le_rpow_of_exponent_ge h1ρ (by linarith) hexp_le
    exact h2.trans h1
  have hfactor2 : 1 - ρ ≤
      pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p) := by
    have hd := hN₁ n hnN₁
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hG_expand : (((β + 1 - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t)) ^ (-b) =
      ((n : ℝ) + β + 1) ^ (-b) * ((1 - t) ^ b * t ^ (-b)) *
        ((β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) := by
    rw [hnum_eq,
      Real.mul_rpow (div_nonneg hnum_pos.le (mul_pos ht_oo.1 hnb1_pos).le)
        (mul_nonneg (mul_nonneg ht_oo.1.le hnb1_pos.le) (inv_nonneg.mpr h1t.le)),
      Real.mul_rpow (mul_nonneg ht_oo.1.le hnb1_pos.le) (inv_nonneg.mpr h1t.le),
      Real.mul_rpow ht_oo.1.le hnb1_pos.le,
      Real.inv_rpow h1t.le, ← Real.rpow_neg h1t.le, neg_neg]
    ring
  have hprod_le : (1 - ρ) * (1 - ρ) ≤
      ((β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) *
        (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p)) :=
    mul_le_mul hfactor1 hfactor2 h1ρ.le
      (Real.rpow_nonneg (div_nonneg hnum_pos.le (mul_pos ht_oo.1 hnb1_pos).le) _)
  have hnn1 : 0 ≤ weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n :=
    mul_nonneg (Real.rpow_nonneg (weightLp1_pos hα hβ p n).le _)
      (testSeqLpReal_pos hα hβ p eps n).le
  have hnn2 : 0 ≤ (1 - t) ^ (-(β + 1) + b) * t ^ (-b) :=
    mul_nonneg (Real.rpow_nonneg h1t.le _) (Real.rpow_nonneg ht_oo.1.le _)
  rw [hexp_1t, hexp_t]
  calc
    (1 - ρ) ^ 2 * (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
        ((1 - t) ^ (-(β + 1) + b) * t ^ (-b))
      = ((1 - ρ) * (1 - ρ)) * (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
          ((1 - t) ^ (-(β + 1) + b) * t ^ (-b)) := by ring
    _ ≤ (((β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) *
          (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p))) *
          (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
          ((1 - t) ^ (-(β + 1) + b) * t ^ (-b)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_le hnn1) hnn2
    _ = weightLp2 α β p n ^ (1 / p) *
          (pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
            (((β + 1 - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t)) ^ (-b)) := by
        have h1t_b : (1 - t) ^ (-(β + 1) + b) = (1 - t) ^ (-β - 1) * (1 - t) ^ b := by
          rw [← Real.rpow_add h1t]; congr 1; ring
        calc
          (((β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) *
                (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p))) *
              (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
              ((1 - t) ^ (-(β + 1) + b) * t ^ (-b))
            = ((weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
                  (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p))) *
                (((β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) *
                  ((1 - t) ^ (-(β + 1) + b) * t ^ (-b))) := by ring
          _ = (weightLp2 α β p n ^ (1 / p) * pochhammerReal ((n : ℝ) + β - α) α *
                  ((n : ℝ) + β + 1) ^ (-((1 / p) * (β + 1) + eps))) *
                (((β + 1 + (n : ℝ) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) *
                  ((1 - t) ^ (-(β + 1) + b) * t ^ (-b))) := by
                rw [← weight_testSeq_rel hα hβ hβα hp0 eps n]
          _ = weightLp2 α β p n ^ (1 / p) *
                (pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
                  (((β + 1 - 1) * (1 - t) + 1 + ((n : ℝ) + β) * t) / (1 - t)) ^ (-b)) := by
                rw [hG_expand, h1t_b]; ring
    _ ≤ weightLp2 α β p n ^ (1 / p) * majorantSeries α β (testSeqLp α β p eps) n t :=
        mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg (weightLp2_pos hβ hβα p n).le _)

private lemma claim_lower_bound_pointwise_neg {α β p ρ η : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α) (hp : 1 ≤ p)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hβ_neg : β < 0) :
    ∃ N₀ : ℕ, ∀ eps : ℝ, 0 < eps → eps < (1 / p) * (β + 1) →
      ∀ n : ℕ, N₀ ≤ n → ∀ t ∈ Set.Icc η (1 - η),
      (1 - ρ) ^ 2 * (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
        ((1 - t) ^ (-(1 - 1 / p) * (β + 1) + eps) * t ^ (-(1 / p) * (β + 1) - eps)) ≤
        weightLp2 α β p n ^ (1 / p) * majorantSeries α β (testSeqLp α β p eps) n t := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hβ1 : 0 < β + 1 := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  let ρ' : ℝ := ρ
  have h1ρ' : 0 < 1 - ρ' := h1ρ
  have h1ρ'_lt1 : 1 - ρ' < 1 := by linarith
  have hρ'_pos : 0 < ρ' := hρ0
  have hlim_poch := tendsto_pochhammerReal_div_rpow hβ p
  obtain ⟨N₁', hN₁'⟩ := Metric.tendsto_atTop.mp hlim_poch (1 - (1 - ρ') ^ ((1 : ℝ) / 2))
    (sub_pos.mpr (Real.rpow_lt_one h1ρ'.le h1ρ'_lt1 (by norm_num)))
  set τ' : ℝ := (1 - ρ') ^ (-p / (2 * (β + 1))) - 1
  have hτ'_pos : 0 < τ' := by
    have h1 : 1 < (1 - ρ') ^ (-p / (2 * (β + 1))) := by
      rw [neg_div, Real.rpow_neg h1ρ'.le, one_lt_inv₀ (by positivity)]
      exact Real.rpow_lt_one h1ρ'.le h1ρ'_lt1 (by positivity)
    dsimp [τ']; linarith
  set N₂' : ℕ := ⌈(τ' * η)⁻¹⌉₊ + 2
  have hα_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  set b_max : ℝ := (2 / p) * (β + 1)
  have hb_max_pos : 0 < b_max := by positivity
  have hlim_err : Tendsto (fun n : ℕ ↦
      (1 - η) ^ n * (((n : ℝ) + β + 1) / η) ^ b_max) atTop (𝓝 0) := by
    have h1η_pos : 0 < 1 - η := by linarith
    have h1η_lt1 : 1 - η < 1 := by linarith
    have hlog : Real.log (1 - η) < 0 := Real.log_neg h1η_pos h1η_lt1
    have h1 : Tendsto (fun x : ℝ ↦ x ^ b_max * Real.exp (Real.log (1 - η) * x))
        atTop (𝓝 0) := by
      have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b_max (-Real.log (1 - η))
        (by linarith)
      refine h0.congr fun x ↦ ?_; ring_nf
    have hcomp := (h1.comp tendsto_natCast_atTop_atTop).const_mul ((2 / η) ^ b_max)
    rw [mul_zero] at hcomp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
      (Eventually.of_forall fun n ↦ ?_) ?_
    · have hshift_nn : 0 ≤ ((n : ℝ) + β + 1) / η :=
        div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) hη0.le
      exact mul_nonneg (pow_nonneg h1η_pos.le n) (Real.rpow_nonneg hshift_nn _)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn1
      simp only [Function.comp_apply]
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hshift_nn : 0 ≤ ((n : ℝ) + β + 1) / η :=
        div_nonneg (by linarith) hη0.le
      have hshift_le : ((n : ℝ) + β + 1) / η ≤ (2 / η) * (n : ℝ) := by
        rw [div_le_iff₀ hη0]
        have hmul : (2 / η) * (n : ℝ) * η = 2 * (n : ℝ) := by field_simp [hη0.ne']
        linarith
      have hpow_le : (((n : ℝ) + β + 1) / η) ^ b_max ≤
          (2 / η) ^ b_max * (n : ℝ) ^ b_max := by
        rw [← Real.mul_rpow (by positivity) (by linarith)]
        exact Real.rpow_le_rpow hshift_nn hshift_le hb_max_pos.le
      have hpow_exp : (1 - η) ^ n = Real.exp (Real.log (1 - η) * (n : ℝ)) := by
        rw [← Real.rpow_natCast (1 - η) n, Real.rpow_def_of_pos h1η_pos]
      calc
        (1 - η) ^ n * (((n : ℝ) + β + 1) / η) ^ b_max
          ≤ Real.exp (Real.log (1 - η) * (n : ℝ)) *
              ((2 / η) ^ b_max * (n : ℝ) ^ b_max) := by
            rw [hpow_exp]
            exact mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
        _ = (2 / η) ^ b_max *
              ((n : ℝ) ^ b_max * Real.exp (Real.log (1 - η) * (n : ℝ))) := by ring
  have hgap : 0 < 1 - (1 - ρ) ^ ((1 : ℝ) / 2) :=
    sub_pos.mpr (Real.rpow_lt_one h1ρ.le (by linarith) (by norm_num))
  obtain ⟨N₄, hN₄⟩ := Metric.tendsto_atTop.mp hlim_err (1 - (1 - ρ) ^ ((1 : ℝ) / 2)) hgap
  refine ⟨max 1 (max N₁' (max N₂' N₄)), fun eps heps0 heps1 n hn t ht ↦ ?_⟩
  set b : ℝ := (1 / p) * (β + 1) + eps
  have hb0 : 0 < b := by positivity
  have hb_le_max : b ≤ b_max := by
    have h2p : (1 / p) * (β + 1) + (1 / p) * (β + 1) = (2 / p) * (β + 1) := by ring
    dsimp [b, b_max]; linarith
  have hexp_1t : -(1 - 1 / p) * (β + 1) + eps = -(β + 1) + b := by dsimp [b]; ring
  have hexp_t : -(1 / p) * (β + 1) - eps = -b := by dsimp [b]; ring
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hnN₁' : N₁' ≤ n := ((le_max_left N₁' _).trans (le_max_right 1 _)).trans hn
  have hnN₂' : N₂' ≤ n :=
    ((le_max_left N₂' N₄).trans ((le_max_right N₁' _).trans (le_max_right 1 _))).trans hn
  have hnN₄ : N₄ ≤ n :=
    ((le_max_right N₂' N₄).trans ((le_max_right N₁' _).trans (le_max_right 1 _))).trans hn
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht_oo.2
  have h1η_pos : 0 < 1 - η := by linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnb_pos : 0 < (n : ℝ) + β := by
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hnb1_pos : 0 < (n : ℝ) + β + 1 := by linarith
  have harg_num_pos : 0 < 1 + ((n : ℝ) + β) * t := by linarith [mul_pos hnb_pos ht_oo.1]
  have harg_pos : 0 < (1 + ((n : ℝ) + β) * t) / (1 - t) := div_pos harg_num_pos h1t
  have ha_low : ∀ m : ℕ, 1 ≤ m →
      pochhammerReal (m : ℝ) α * ((m : ℝ) + 1) ^ (-b) ≤
        ‖testSeqLp α β p eps m‖ := by
    intro m hm1
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm1_pos : 0 < (m : ℝ) + 1 := by linarith
    have hmβ1_pos : 0 < (m : ℝ) + β + 1 := by linarith
    have hp_mα : 0 < pochhammerReal (m : ℝ) α :=
      pochhammerReal_pos (γ := (m : ℝ)) (s := α) (by linarith) (by linarith)
    have hp_mβ : 0 < pochhammerReal (m : ℝ) β :=
      pochhammerReal_pos (γ := (m : ℝ)) (s := β) (by linarith) (by linarith)
    rw [testSeqLp, Complex.norm_real,
      Real.norm_of_nonneg (testSeqLpReal_pos hα hβ p eps m).le, testSeqLpReal]
    have hpoch_ub := pochhammerReal_le_of_neg m hβ hβ_neg
    have hpoch_rpow : ((m : ℝ) + 1) ^ (-(β + 1) / p) * ((m : ℝ) + β + 1) ^ (1 / p) ≤
        pochhammerReal (m : ℝ) β ^ (-(1 / p)) := by
      have hquot_pos : 0 < ((m : ℝ) + 1) ^ (β + 1) / ((m : ℝ) + β + 1) :=
        div_pos (Real.rpow_pos_of_pos hm1_pos _) hmβ1_pos
      have h1 : pochhammerReal (m : ℝ) β ^ (1 / p) ≤
          (((m : ℝ) + 1) ^ (β + 1) / ((m : ℝ) + β + 1)) ^ (1 / p) :=
        Real.rpow_le_rpow hp_mβ.le hpoch_ub (by positivity)
      have h2 : (((m : ℝ) + 1) ^ (β + 1) / ((m : ℝ) + β + 1)) ^ (-(1 / p)) ≤
          pochhammerReal (m : ℝ) β ^ (-(1 / p)) := by
        rw [Real.rpow_neg hquot_pos.le, Real.rpow_neg hp_mβ.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hp_mβ _) h1
      have hquot_eq : (((m : ℝ) + 1) ^ (β + 1) / ((m : ℝ) + β + 1)) ^ (-(1 / p)) =
          ((m : ℝ) + 1) ^ (-(β + 1) / p) * ((m : ℝ) + β + 1) ^ (1 / p) := by
        rw [Real.div_rpow (Real.rpow_nonneg hm1_pos.le _) hmβ1_pos.le,
          div_eq_mul_inv, ← Real.rpow_mul hm1_pos.le,
          ← Real.rpow_neg hmβ1_pos.le, neg_neg]
        congr 2; ring
      rwa [hquot_eq] at h2
    have hcomb : ((m : ℝ) + 1) ^ (-b) ≤
        (((m : ℝ) + 1) ^ (-(β + 1) / p) * ((m : ℝ) + β + 1) ^ (1 / p)) *
          ((m : ℝ) + β + 1) ^ (-(1 / p + eps)) := by
      have hshift_le : ((m : ℝ) + 1) ^ (-eps) ≤ ((m : ℝ) + β + 1) ^ (-eps) :=
        Real.rpow_le_rpow_of_nonpos hmβ1_pos (by linarith) (by linarith)
      have hmerge : ((m : ℝ) + β + 1) ^ (1 / p) * ((m : ℝ) + β + 1) ^ (-(1 / p + eps)) =
          ((m : ℝ) + β + 1) ^ (-eps) := by
        rw [← Real.rpow_add hmβ1_pos]
        congr 1; ring
      have hexp_eq : -b = -(β + 1) / p + (-eps) := by
        dsimp [b]; field_simp [hp0.ne']; ring
      calc
        ((m : ℝ) + 1) ^ (-b)
          = ((m : ℝ) + 1) ^ (-(β + 1) / p) * ((m : ℝ) + 1) ^ (-eps) := by
            rw [← Real.rpow_add hm1_pos, hexp_eq]
        _ ≤ ((m : ℝ) + 1) ^ (-(β + 1) / p) * ((m : ℝ) + β + 1) ^ (-eps) :=
            mul_le_mul_of_nonneg_left hshift_le (Real.rpow_nonneg hm1_pos.le _)
        _ = (((m : ℝ) + 1) ^ (-(β + 1) / p) * ((m : ℝ) + β + 1) ^ (1 / p)) *
              ((m : ℝ) + β + 1) ^ (-(1 / p + eps)) := by
            rw [← hmerge]; ring
    have hstep1 := mul_le_mul_of_nonneg_left hcomb hp_mα.le
    have hstep2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpoch_rpow
        (Real.rpow_nonneg hmβ1_pos.le (-(1 / p + eps)))) hp_mα.le
    linarith [show pochhammerReal (m : ℝ) α *
      (pochhammerReal (m : ℝ) β ^ (-(1 / p)) * ((m : ℝ) + β + 1) ^ (-(1 / p + eps))) =
      pochhammerReal (m : ℝ) α * pochhammerReal (m : ℝ) β ^ (-(1 / p)) *
        ((m : ℝ) + β + 1) ^ (-(1 / p + eps)) by ring]
  have ha_mem := memWeightedSeqLp_testSeqLp (p := p) hα hβ hp0 heps0
  have hF := majorantSeries_lower_of_rpow_shift hα hβ hβα hb0 (s := 1) zero_lt_one
    ha_low hn1 ht_oo (summable_majorantSeries_and_rpow_le hα hβ hβα hp ha_mem n ht_oo).1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, pow_zero, mul_one,
    zero_add, Real.one_rpow, sub_self, zero_mul] at hF
  have hpoch0 : pochhammerReal 0 α = Real.Gamma (α + 1) := by
    rw [pochhammerReal_def, zero_add, zero_add, Real.Gamma_one, div_one]
  have hker0 : genHilbertKernel α β 0 n =
      (Real.Gamma (α + 1))⁻¹ * pochhammerReal ((n : ℝ) + β - α) α := by
    rw [genHilbertKernel_def, pochhammerReal_def, Nat.cast_zero, zero_add]
    have harg : (n : ℝ) + β - α + α + 1 = (n : ℝ) + 0 + β + 1 := by ring
    rw [harg]
    field_simp [hα_pos.ne']
  let F_val : ℝ := pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
    ((1 + ((n : ℝ) + β) * t) / (1 - t)) ^ (-b)
  have hF_pos : 0 < F_val :=
    mul_pos (mul_pos (pochhammerReal_pos (by linarith) (by linarith))
      (Real.rpow_pos_of_pos h1t _)) (Real.rpow_pos_of_pos harg_pos _)
  have hE_ge_half : (1 - ρ) ^ ((1 : ℝ) / 2) * F_val ≤
      majorantSeries α β (testSeqLp α β p eps) n t := by
    have hrem_le : pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ n ≤
        (1 - (1 - ρ) ^ ((1 : ℝ) / 2)) * F_val := by
      have h1t_le : 1 - t ≤ 1 - η := by linarith [ht.1]
      have hpow_1t : (1 - t) ^ n ≤ (1 - η) ^ n := pow_le_pow_left₀ h1t.le h1t_le n
      have harg_le : (1 + ((n : ℝ) + β) * t) / (1 - t) ≤ ((n : ℝ) + β + 1) / η := by
        have hnum_le : 1 + ((n : ℝ) + β) * t ≤ (n : ℝ) + β + 1 := by nlinarith [ht.2]
        have hden_ge : η ≤ 1 - t := by linarith [ht.2]
        exact div_le_div₀ hnb1_pos.le hnum_le hη0 hden_ge
      have hbase_ge1 : 1 ≤ ((n : ℝ) + β + 1) / η := by rw [le_div_iff₀ hη0]; linarith
      have hpow_arg : ((1 + ((n : ℝ) + β) * t) / (1 - t)) ^ b ≤
          (((n : ℝ) + β + 1) / η) ^ b_max :=
        (Real.rpow_le_rpow harg_pos.le harg_le hb0.le).trans
          (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hb_le_max)
      have herr_nn : 0 ≤ (1 - η) ^ n * (((n : ℝ) + β + 1) / η) ^ b_max :=
        mul_nonneg (pow_nonneg h1η_pos.le _)
          (Real.rpow_nonneg (div_nonneg hnb1_pos.le hη0.le) _)
      have herr_dist := hN₄ n hnN₄
      rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at herr_dist
      have h1t_split : (1 - t) ^ n =
          (1 - t) ^ (-β - 1) * (1 - t) ^ ((n : ℝ) + β + 1) := by
        rw [← Real.rpow_natCast (1 - t) n, ← Real.rpow_add h1t]; congr 1; ring
      have h1t_rpow_le : (1 - t) ^ ((n : ℝ) + β + 1) ≤ (1 - t) ^ n := by
        rw [← Real.rpow_natCast (1 - t) n]
        exact Real.rpow_le_rpow_of_exponent_ge h1t (by linarith [ht_oo.1]) (by linarith)
      have h_inv_b : (((1 + ((n : ℝ) + β) * t) / (1 - t)) ^ (-b))⁻¹ =
          ((1 + ((n : ℝ) + β) * t) / (1 - t)) ^ b := by
        rw [Real.rpow_neg harg_pos.le, inv_inv]
      have hpref_a : 0 ≤ pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) :=
        mul_nonneg (pochhammerReal_pos (by linarith) (by linarith)).le
          (Real.rpow_nonneg h1t.le _)
      have hstep_b : (1 - η) ^ n * ((1 + ((n : ℝ) + β) * t) / (1 - t)) ^ b ≤
          (1 - η) ^ n * (((n : ℝ) + β + 1) / η) ^ b_max :=
        mul_le_mul_of_nonneg_left hpow_arg (pow_nonneg h1η_pos.le _)
      calc
        pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ n
          = pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) *
              (1 - t) ^ ((n : ℝ) + β + 1) := by
            rw [h1t_split]; ring
        _ ≤ pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ (-β - 1) * (1 - η) ^ n :=
            mul_le_mul_of_nonneg_left (h1t_rpow_le.trans hpow_1t) hpref_a
        _ = F_val * ((1 - η) ^ n * ((1 + ((n : ℝ) + β) * t) / (1 - t)) ^ b) := by
            dsimp [F_val]
            rw [← h_inv_b]
            have hne : ((1 + ((n : ℝ) + β) * t) / (1 - t)) ^ (-b) ≠ 0 :=
              (Real.rpow_pos_of_pos harg_pos _).ne'
            field_simp
        _ ≤ F_val * ((1 - η) ^ n * (((n : ℝ) + β + 1) / η) ^ b_max) :=
            mul_le_mul_of_nonneg_left hstep_b hF_pos.le
        _ ≤ F_val * (1 - (1 - ρ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left herr_dist.le hF_pos.le
        _ = (1 - (1 - ρ) ^ ((1 : ℝ) / 2)) * F_val := mul_comm _ _
    have hker_cancel : genHilbertKernel α β 0 n * (1 - t) ^ n * pochhammerReal 0 α =
        pochhammerReal ((n : ℝ) + β - α) α * (1 - t) ^ n := by
      rw [hpoch0, hker0]
      field_simp [hα_pos.ne']
    rw [hker_cancel] at hF
    change F_val - pochhammerReal ((n : ℝ) + β - α) α *
      (1 - t) ^ n ≤ majorantSeries α β (testSeqLp α β p eps) n t at hF
    linarith
  have hnum_eq : (1 + ((n : ℝ) + β) * t) / (1 - t) =
      ((1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1))) *
        (t * ((n : ℝ) + β + 1) * (1 - t)⁻¹) := by
    field_simp [h1t.ne', ht_oo.1.ne', hnb1_pos.ne']
  have hratio_pos : 0 < (1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1)) :=
    div_pos harg_num_pos (mul_pos ht_oo.1 hnb1_pos)
  have hratio_le : (1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1)) ≤ 1 + τ' := by
    have hmul2 : 1 ≤ τ' * (t * ((n : ℝ) + β)) := by
      have htη : η ≤ t := ht.1
      have hn2' : (Nat.ceil (τ' * η)⁻¹ + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₂'
      have hceil2 : (τ' * η)⁻¹ ≤ (n : ℝ) - 2 := by
        have h1 : (Nat.ceil (τ' * η)⁻¹ : ℝ) ≤ (n : ℝ) - 2 := by linarith
        exact (Nat.le_ceil _).trans h1
      have h1 : 1 ≤ τ' * η * ((n : ℝ) - 2) := by
        have h0 := (inv_le_iff_one_le_mul₀ (mul_pos hτ'_pos hη0)).mp hceil2
        linarith
      have hnb_ge : (n : ℝ) - 2 ≤ (n : ℝ) + β := by linarith
      calc
        (1 : ℝ) ≤ τ' * η * ((n : ℝ) - 2) := h1
        _ ≤ τ' * η * ((n : ℝ) + β) :=
            mul_le_mul_of_nonneg_left hnb_ge (mul_pos hτ'_pos hη0).le
        _ ≤ τ' * t * ((n : ℝ) + β) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htη hτ'_pos.le) hnb_pos.le
        _ = τ' * (t * ((n : ℝ) + β)) := by ring
    have hdiv_le : 1 / (t * ((n : ℝ) + β)) ≤ τ' := by
      rw [div_le_iff₀ (mul_pos ht_oo.1 hnb_pos)]
      linarith [show t * ((n : ℝ) + β) * τ' = τ' * (t * ((n : ℝ) + β)) by ring]
    have hsplit : (1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1)) =
        1 + (1 - t) / (t * ((n : ℝ) + β + 1)) := by
      field_simp [ht_oo.1.ne', hnb1_pos.ne']; ring
    have hstep : (1 - t) / (t * ((n : ℝ) + β + 1)) ≤ 1 / (t * ((n : ℝ) + β)) := by
      rw [div_le_div_iff₀ (mul_pos ht_oo.1 hnb1_pos) (mul_pos ht_oo.1 hnb_pos)]
      have h1t_le1 : 1 - t ≤ 1 := by linarith [ht_oo.1]
      have hden_le : t * ((n : ℝ) + β) ≤ t * ((n : ℝ) + β + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) ht_oo.1.le
      calc
        (1 - t) * (t * ((n : ℝ) + β))
          ≤ 1 * (t * ((n : ℝ) + β)) :=
            mul_le_mul_of_nonneg_right h1t_le1 (mul_pos ht_oo.1 hnb_pos).le
        _ ≤ 1 * (t * ((n : ℝ) + β + 1)) :=
            mul_le_mul_of_nonneg_left hden_le zero_le_one
    linarith
  have hfactor1 : 1 - ρ' ≤ ((1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) := by
    have h1 : (1 + τ') ^ (-b) ≤
        ((1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos hratio_pos hratio_le (by linarith)
    have h2 : 1 - ρ' ≤ (1 + τ') ^ (-b) := by
      have h1τ' : 1 + τ' = (1 - ρ') ^ (-p / (2 * (β + 1))) := by dsimp [τ']; ring
      rw [h1τ', ← Real.rpow_mul h1ρ'.le]
      have hexp_le : -p / (2 * (β + 1)) * (-b) ≤ 1 := by
        have hprod : -p / (2 * (β + 1)) * (-b) = (p / (2 * (β + 1))) * b := by ring
        rw [hprod]
        calc
          (p / (2 * (β + 1))) * b
            ≤ (p / (2 * (β + 1))) * ((2 / p) * (β + 1)) := by gcongr
          _ = 1 := by field_simp [hp0.ne', hβ1.ne']
      calc
        1 - ρ' = (1 - ρ') ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - ρ') ^ (-p / (2 * (β + 1)) * (-b)) :=
            Real.rpow_le_rpow_of_exponent_ge h1ρ' h1ρ'_lt1.le hexp_le
    exact h2.trans h1
  have hfactor2 : (1 - ρ') ^ ((1 : ℝ) / 2) ≤
      pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p) := by
    have hd := hN₁' n hnN₁'
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hrho_pow : (1 - ρ) ^ 2 =
      (1 - ρ) ^ ((1 : ℝ) / 2) * ((1 - ρ') * (1 - ρ') ^ ((1 : ℝ) / 2)) := by
    calc
      (1 - ρ) ^ 2 = (1 - ρ) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ = (1 - ρ) ^ ((1 : ℝ) / 2 + 1 + (1 : ℝ) / 2) := by congr 1; norm_num
      _ = (1 - ρ) ^ ((1 : ℝ) / 2) * ((1 - ρ) ^ (1 : ℝ) * (1 - ρ) ^ ((1 : ℝ) / 2)) := by
          rw [Real.rpow_add h1ρ, Real.rpow_add h1ρ, mul_assoc]
      _ = (1 - ρ) ^ ((1 : ℝ) / 2) * ((1 - ρ') * (1 - ρ') ^ ((1 : ℝ) / 2)) := by
          rw [Real.rpow_one]
  have hF_expand : F_val =
      (pochhammerReal ((n : ℝ) + β - α) α * ((n : ℝ) + β + 1) ^ (-b)) *
        ((1 - t) ^ (-(β + 1) + b) * t ^ (-b)) *
        ((1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) := by
    have h1t_pow : (1 - t) ^ (-β - 1) * (1 - t) ^ b = (1 - t) ^ (-(β + 1) + b) := by
      rw [← Real.rpow_add h1t]; congr 1; ring
    dsimp [F_val]
    rw [hnum_eq,
      Real.mul_rpow hratio_pos.le
        (mul_nonneg (mul_nonneg ht_oo.1.le hnb1_pos.le) (inv_nonneg.mpr h1t.le)),
      Real.mul_rpow (mul_nonneg ht_oo.1.le hnb1_pos.le) (inv_nonneg.mpr h1t.le),
      Real.mul_rpow ht_oo.1.le hnb1_pos.le,
      Real.inv_rpow h1t.le, ← Real.rpow_neg h1t.le, neg_neg]
    linear_combination
      (pochhammerReal ((n : ℝ) + β - α) α * ((n : ℝ) + β + 1) ^ (-b) * t ^ (-b) *
        ((1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b)) * h1t_pow
  have hprod_le : (1 - ρ') * (1 - ρ') ^ ((1 : ℝ) / 2) ≤
      ((1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) *
        (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p)) :=
    mul_le_mul hfactor1 hfactor2 (Real.rpow_nonneg h1ρ'.le _) (Real.rpow_nonneg hratio_pos.le _)
  have hnn1 : 0 ≤ weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n :=
    mul_nonneg (Real.rpow_nonneg (weightLp1_pos hα hβ p n).le _)
      (testSeqLpReal_pos hα hβ p eps n).le
  have hnn2 : 0 ≤ (1 - t) ^ (-(β + 1) + b) * t ^ (-b) :=
    mul_nonneg (Real.rpow_nonneg h1t.le _) (Real.rpow_nonneg ht_oo.1.le _)
  rw [hexp_1t, hexp_t, hrho_pow]
  calc
    (1 - ρ) ^ ((1 : ℝ) / 2) * ((1 - ρ') * (1 - ρ') ^ ((1 : ℝ) / 2)) *
        (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
        ((1 - t) ^ (-(β + 1) + b) * t ^ (-b))
      ≤ (1 - ρ) ^ ((1 : ℝ) / 2) *
          (((1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) *
            (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p))) *
          (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
          ((1 - t) ^ (-(β + 1) + b) * t ^ (-b)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg h1ρ.le _)) hnn1) hnn2
    _ = weightLp2 α β p n ^ (1 / p) * ((1 - ρ) ^ ((1 : ℝ) / 2) * F_val) := by
        calc
          (1 - ρ) ^ ((1 : ℝ) / 2) *
                (((1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) *
                  (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p))) *
              (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
              ((1 - t) ^ (-(β + 1) + b) * t ^ (-b))
            = (1 - ρ) ^ ((1 : ℝ) / 2) *
                ((weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
                  (pochhammerReal (n : ℝ) β ^ (1 / p) * ((n : ℝ) + β + 1) ^ (-β / p))) *
                (((1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) *
                  ((1 - t) ^ (-(β + 1) + b) * t ^ (-b))) := by ring
          _ = (1 - ρ) ^ ((1 : ℝ) / 2) *
                (weightLp2 α β p n ^ (1 / p) * pochhammerReal ((n : ℝ) + β - α) α *
                  ((n : ℝ) + β + 1) ^ (-((1 / p) * (β + 1) + eps))) *
                (((1 + ((n : ℝ) + β) * t) / (t * ((n : ℝ) + β + 1))) ^ (-b) *
                  ((1 - t) ^ (-(β + 1) + b) * t ^ (-b))) := by
                rw [← weight_testSeq_rel hα hβ hβα hp0 eps n]
          _ = weightLp2 α β p n ^ (1 / p) * ((1 - ρ) ^ ((1 : ℝ) / 2) * F_val) := by
                rw [hF_expand]; ring
    _ ≤ weightLp2 α β p n ^ (1 / p) * majorantSeries α β (testSeqLp α β p eps) n t :=
        mul_le_mul_of_nonneg_left hE_ge_half (Real.rpow_nonneg (weightLp2_pos hβ hβα p n).le _)

private lemma setIntegral_majorantSeries_le_majorantIntegral (μ : Measure ℝ)
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α) (a : ℕ → ℂ) (n : ℕ)
    {η : ℝ} (hη0 : 0 < η) (_hη1 : η < 1 / 2)
    (hsumA : Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
      genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ)
    (hE_int : IntegrableOn (majorantSeries α β a n) (Set.Icc η (1 - η)) μ) :
    (∫ t in Set.Icc η (1 - η), majorantSeries α β a n t ∂μ) ≤
      majorantIntegral μ α β a n := by
  have hsub : Set.Icc η (1 - η) ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hae_cc : ∀ᵐ t ∂(μ.restrict (Set.Icc η (1 - η))), 0 ≤ majorantSeries α β a n t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun t ht ↦ majorantSeries_nonneg hα hβ hβα a n (hsub ht)
  have hofReal_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (majorantSeries α β a n t) ≤
        ∑' m : ℕ, ENNReal.ofReal (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖) := by
    intro t ht
    by_cases hs : Summable fun m : ℕ ↦ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖
    · exact le_of_eq (ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)) hs)
    · rw [majorantSeries_def, tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
      exact bot_le
  have hmeas_m : ∀ m : ℕ, Measurable fun t : ℝ ↦
      ENNReal.ofReal (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖) :=
    fun m ↦ ENNReal.measurable_ofReal.comp (by fun_prop)
  have hlint_le : (∫⁻ t in Set.Icc η (1 - η), ENNReal.ofReal (majorantSeries α β a n t) ∂μ) ≤
      ENNReal.ofReal (majorantIntegral μ α β a n) := by
    calc
      (∫⁻ t in Set.Icc η (1 - η), ENNReal.ofReal (majorantSeries α β a n t) ∂μ)
        ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (majorantSeries α β a n t) ∂μ :=
          lintegral_mono_set hsub
      _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            (∑' m : ℕ, ENNReal.ofReal (genHilbertKernel α β m n * t ^ m *
              (1 - t) ^ n * ‖a m‖)) ∂μ :=
          setLIntegral_mono' measurableSet_Ioo hofReal_le
      _ = ∑' m : ℕ, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖) ∂μ :=
          lintegral_tsum fun m ↦ (hmeas_m m).aemeasurable
      _ = ∑' m : ℕ, ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1,
            genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) := by
          refine tsum_congr fun m ↦ ?_
          have hint_m : IntegrableOn
              (fun t : ℝ ↦ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖)
              (Set.Ioo (0 : ℝ) 1) μ :=
            (integrableOn_kernelFactor μ α β m n).mul_const _
          have hae_m : ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)),
              0 ≤ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ := by
            rw [ae_restrict_iff' measurableSet_Ioo]
            exact Eventually.of_forall fun t ht ↦
              mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_m hae_m]
      _ = ENNReal.ofReal (majorantIntegral μ α β a n) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun m ↦ setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
              mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)) hsumA).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hE_int hae_cc] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (majorantIntegral_nonneg hα hβ hβα μ a n)).mp hlint_le

private lemma integrableOn_majorantSeries_Icc (μ : Measure ℝ)
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α) (hp : 1 ≤ p)
    {a : ℕ → ℂ} (ha : MemWeightedSeqLp (weightLp1 α β p) p a) (n : ℕ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    IntegrableOn (majorantSeries α β a n) (Set.Icc η (1 - η)) μ := by
  have hsub : Set.Icc η (1 - η) ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmeas : Measurable (majorantSeries α β a n) := by
    rw [show majorantSeries α β a n =
        fun t : ℝ ↦ ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ from
      funext (majorantSeries_def α β a n)]
    exact Measurable.tsum fun m ↦ by fun_prop
  have h1η_mem : 1 - η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let M : ℝ := majorantSeries α β a n (1 - η) * η ^ (-((n : ℝ)))
  have hfin_cc : IsFiniteMeasure (μ.restrict (Set.Icc η (1 - η))) := by
    refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (μ.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ)⟩
    simp only [Measure.restrict_apply_univ]
    exact measure_mono hsub
  rw [IntegrableOn]
  refine Integrable.of_bound hmeas.aestronglyMeasurable M ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun t ht ↦ ?_
  have ht_oo := hsub ht
  rw [Real.norm_of_nonneg (majorantSeries_nonneg hα hβ hβα a n ht_oo)]
  have hsumm_t := (summable_majorantSeries_and_rpow_le hα hβ hβα hp ha n ht_oo).1
  have hsumm_1η := (summable_majorantSeries_and_rpow_le hα hβ hβα hp ha n h1η_mem).1
  have hterm : ∀ m : ℕ,
      genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ≤
        (genHilbertKernel α β m n * (1 - η) ^ m * (1 - (1 - η)) ^ n * ‖a m‖) *
          η ^ (-((n : ℝ))) := by
    intro m
    have h1 : t ^ m ≤ (1 - η) ^ m := pow_le_pow_left₀ ht_oo.1.le ht.2 m
    have h2 : (1 - t) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ht_oo.2.le) (by linarith [ht_oo.1])
    have h3 : (1 - (1 - η)) ^ n * η ^ (-((n : ℝ))) = 1 := by
      rw [sub_sub_cancel, ← Real.rpow_natCast η n, ← Real.rpow_add hη0,
        add_neg_cancel, Real.rpow_zero]
    calc
      genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖
        ≤ genHilbertKernel α β m n * (1 - η) ^ m * 1 * ‖a m‖ := by
          have hk_nn := (genHilbertKernel_pos hα hβ hβα m n).le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left h1 hk_nn) h2
              (pow_nonneg (sub_nonneg.mpr ht_oo.2.le) n)
              (mul_nonneg hk_nn (pow_nonneg h1η_mem.1.le m))) (norm_nonneg _)
      _ = (genHilbertKernel α β m n * (1 - η) ^ m *
            ((1 - (1 - η)) ^ n * η ^ (-((n : ℝ))))) * ‖a m‖ := by rw [h3]
      _ = (genHilbertKernel α β m n * (1 - η) ^ m * (1 - (1 - η)) ^ n * ‖a m‖) *
            η ^ (-((n : ℝ))) := by ring
  dsimp only [M]
  rw [majorantSeries_def, majorantSeries_def, ← hsumm_1η.tsum_mul_right]
  exact Summable.tsum_le_tsum hterm hsumm_t (hsumm_1η.mul_right _)

/-- **Claim 3.3**: let $1 \le p < \infty$, $\alpha, \beta > -1$,
$\beta - \alpha > -1$, and $\rho, \eta \in (0, 1/2)$. There exists $N_0 = N_0(\rho, \eta) \in
\mathbb{N}$ such that for all $\varepsilon \in (0, \frac{1}{p}(\beta + 1))$ and all $n \ge N_0$
(whenever the series defining $A_n$ converges),
$$[w_2(n)]^{1/p} A_n \ge (1 - \rho)^2 [w_1(n)]^{1/p} a_n
\int_\eta^{1 - \eta} (1 - t)^{-(1 - 1/p)(\beta + 1) + \varepsilon}
t^{-(1/p)(\beta + 1) - \varepsilon} \, d\mu(t).$$ -/
theorem claim_lower_bound_majorantIntegral (μ : Measure ℝ)
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    {α β p : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α) (hp : 1 ≤ p)
    {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ N₀ : ℕ, ∀ eps : ℝ, 0 < eps → eps < (1 / p) * (β + 1) → ∀ n : ℕ, N₀ ≤ n →
      (Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
        genHilbertKernel α β m n * t ^ m * (1 - t) ^ n *
          ‖testSeqLp α β p eps m‖ ∂μ) →
      (1 - ρ) ^ 2 * (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
        (∫ t in Set.Icc η (1 - η),
          (1 - t) ^ (-(1 - 1 / p) * (β + 1) + eps) *
            t ^ (-(1 / p) * (β + 1) - eps) ∂μ) ≤
        weightLp2 α β p n ^ (1 / p) * majorantIntegral μ α β (testSeqLp α β p eps) n := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpointwise : ∃ N₀ : ℕ, ∀ eps : ℝ, 0 < eps → eps < (1 / p) * (β + 1) →
      ∀ n : ℕ, N₀ ≤ n → ∀ t ∈ Set.Icc η (1 - η),
      (1 - ρ) ^ 2 * (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
        ((1 - t) ^ (-(1 - 1 / p) * (β + 1) + eps) * t ^ (-(1 / p) * (β + 1) - eps)) ≤
        weightLp2 α β p n ^ (1 / p) * majorantSeries α β (testSeqLp α β p eps) n t := by
    by_cases hβ_nonneg : 0 ≤ β
    · exact claim_lower_bound_pointwise_nonneg hα hβ hβα hp hρ0 hρ1 hη0 hη1 hβ_nonneg
    · exact claim_lower_bound_pointwise_neg hα hβ hβα hp hρ0 hρ1 hη0 hη1 (not_le.mp hβ_nonneg)
  obtain ⟨N₀, hN₀⟩ := hpointwise
  refine ⟨N₀, fun eps heps0 heps1 n hn hsumA ↦ ?_⟩
  have ha_mem := memWeightedSeqLp_testSeqLp (p := p) hα hβ hp0 heps0
  have hE_int := integrableOn_majorantSeries_Icc μ hα hβ hβα hp ha_mem n hη0 hη1
  have h_lhs_int : IntegrableOn
      (fun t : ℝ ↦ (1 - t) ^ (-(1 - 1 / p) * (β + 1) + eps) *
        t ^ (-(1 / p) * (β + 1) - eps)) (Set.Icc η (1 - η)) μ := by
    have hfin_cc : IsFiniteMeasure (μ.restrict (Set.Icc η (1 - η))) := by
      refine ⟨lt_of_le_of_lt ?_ (measure_lt_top (μ.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ)⟩
      simp only [Measure.restrict_apply_univ]
      exact measure_mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (1 - t) ^ (-(1 - 1 / p) * (β + 1) + eps) *
          t ^ (-(1 / p) * (β + 1) - eps)) (Set.Icc η (1 - η)) := by
      refine ContinuousOn.mul ?_ ?_
      · exact (continuous_const.sub continuous_id).continuousOn.rpow_const fun t ht ↦
          Or.inl (by dsimp at ht ⊢; linarith [ht.2])
      · exact continuous_id.continuousOn.rpow_const fun t ht ↦
          Or.inl (by dsimp at ht ⊢; linarith [ht.1])
    rw [IntegrableOn]
    refine Integrable.of_bound (hcont.aestronglyMeasurable measurableSet_Icc)
      (η ^ (-(β + 1) - 2 * eps)) ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hβ1 : 0 < β + 1 := by linarith
    have ht_pos : 0 < t := by linarith [ht.1]
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    have h1 : (1 - t) ^ (-(1 - 1 / p) * (β + 1) + eps) ≤
        η ^ (-(1 - 1 / p) * (β + 1) - eps) := by
      have hexp1 : -(1 - 1 / p) * (β + 1) - eps ≤ -(1 - 1 / p) * (β + 1) + eps := by linarith
      have hexp2 : -(1 - 1 / p) * (β + 1) - eps ≤ 0 := by
        have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_self zero_le_one hp)
        nlinarith [h1p, hβ1]
      exact (Real.rpow_le_rpow_of_exponent_ge h1t_pos (by linarith [ht.1]) hexp1).trans
        (Real.rpow_le_rpow_of_nonpos hη0 (by linarith [ht.2]) hexp2)
    have h2 : t ^ (-(1 / p) * (β + 1) - eps) ≤ η ^ (-(1 / p) * (β + 1) - eps) := by
      have hexp2 : -(1 / p) * (β + 1) - eps ≤ 0 := by
        have h1p : 0 ≤ 1 / p := one_div_nonneg.mpr hp0.le
        nlinarith [h1p, hβ1]
      exact Real.rpow_le_rpow_of_nonpos hη0 ht.1 hexp2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1t_pos.le _)
      (Real.rpow_nonneg ht_pos.le _))]
    calc
      (1 - t) ^ (-(1 - 1 / p) * (β + 1) + eps) * t ^ (-(1 / p) * (β + 1) - eps)
        ≤ η ^ (-(1 - 1 / p) * (β + 1) - eps) * η ^ (-(1 / p) * (β + 1) - eps) :=
          mul_le_mul h1 h2 (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg hη0.le _)
      _ = η ^ (-(β + 1) - 2 * eps) := by rw [← Real.rpow_add hη0]; congr 1; ring
  have hint_mono :
      (1 - ρ) ^ 2 * (weightLp1 α β p n ^ (1 / p) * testSeqLpReal α β p eps n) *
        (∫ t in Set.Icc η (1 - η),
          (1 - t) ^ (-(1 - 1 / p) * (β + 1) + eps) *
            t ^ (-(1 / p) * (β + 1) - eps) ∂μ) ≤
      weightLp2 α β p n ^ (1 / p) *
        ∫ t in Set.Icc η (1 - η), majorantSeries α β (testSeqLp α β p eps) n t ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono_on (h_lhs_int.const_mul _)
      (hE_int.const_mul _) measurableSet_Icc (hN₀ eps heps0 heps1 n hn)
  exact hint_mono.trans (mul_le_mul_of_nonneg_left
    (setIntegral_majorantSeries_le_majorantIntegral μ hα hβ hβα _ n hη0 hη1 hsumA hE_int)
    (Real.rpow_nonneg (weightLp2_pos hβ hβα p n).le _))

end LowerBound

end Papers.arxiv_2504_19743
