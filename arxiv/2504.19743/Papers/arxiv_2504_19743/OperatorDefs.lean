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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2504_19743.KernelLemmas
public import Papers.arxiv_2504_19743.WeightedSeq

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Generalized Hilbert Matrix Operators and Measure Constants

This module defines the generalized Hilbert matrix operator $H_\mu^{\alpha,\beta}$, its
$\alpha = 0$ specialization $H_\mu^\beta$, Athanasiou's operator $H_\mu$, the classical Hilbert
matrix operator $\mathbf{H}$, the measure finiteness integrals $\mathcal{C}_\mu(\beta, p)$ and
$\mathcal{C}_\mu(\beta, \infty)$, and the nonnegative majorant quantities $E_n(t)$ and $A_n$.

## Main declarations

* `Papers.arxiv_2504_19743.constMeasLp`, `Papers.arxiv_2504_19743.constMeasLpReal`:
  $\mathcal{C}_\mu(\beta, p) =
  \int_{(0,1)} (1 - t)^{-(1 - 1/p)(\beta + 1)} t^{-(1/p)(\beta + 1)} \, d\mu(t)$
  in $\mathbb{R}_{\ge 0}^\infty$ and $\mathbb{R}$.
* `Papers.arxiv_2504_19743.constMeasLInfty`, `Papers.arxiv_2504_19743.constMeasLInftyReal`:
  $\mathcal{C}_\mu(\beta, \infty) = \int_{(0,1)} (1 - t)^{-\beta - 1} \, d\mu(t)$
  in $\mathbb{R}_{\ge 0}^\infty$ and $\mathbb{R}$.
* `Papers.arxiv_2504_19743.genHilbertTerm`, `Papers.arxiv_2504_19743.genHilbertOp`:
  $H_\mu^{\alpha,\beta}(a)(n) =
  \sum_{m=0}^\infty \int_{(0,1)} k_{\alpha,\beta}(m, n) t^m (1 - t)^n a_m \, d\mu(t)$.
* `Papers.arxiv_2504_19743.genHilbertOpBeta`, `Papers.arxiv_2504_19743.athanasiouOp`,
  `Papers.arxiv_2504_19743.classicalHilbertOp`: specializations $H_\mu^\beta$, $H_\mu$, and
  $\mathbf{H}$, with `genHilbertOp_zero_left`, `genHilbertOpBeta_zero`, and
  `athanasiouOp_volume`.
* `Papers.arxiv_2504_19743.majorantSeries`, `Papers.arxiv_2504_19743.majorantIntegral`:
  the majorants $E_n(t)$ and $A_n$ and pointwise norm bound
  `norm_genHilbertOp_le_majorantIntegral`.

## Source correspondence

* `GH-25-R-2-sub.tex`:
  - Section 1 (lines 114, 121–122, 129, 136, 140, 152–155, 163, 171): `classicalHilbertOp`,
    `athanasiouOp`, `genHilbertOp`, `genHilbertOpBeta`, `constMeasLp`, `constMeasLInfty`.
  - Section 3 (lines 308, 380, 387–388): `majorantSeries`, `majorantIntegral`,
    `norm_genHilbertOp_le_majorantIntegral`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2504_19743

/-! ### Measure constants $\mathcal{C}_\mu(\beta, p)$ and $\mathcal{C}_\mu(\beta, \infty)$ -/

section MeasureConstants

/-- Integrand $(1 - t)^{-(1 - 1/p)(\beta + 1)} t^{-(1/p)(\beta + 1)}$ defining
$\mathcal{C}_\mu(\beta, p)$. -/
def constMeasLpIntegrand (β p t : ℝ) : ℝ :=
  (1 - t) ^ (-(1 - 1 / p) * (β + 1)) * t ^ (-(1 / p) * (β + 1))

/-- Definitional unfolding of `constMeasLpIntegrand`. -/
theorem constMeasLpIntegrand_def (β p t : ℝ) :
    constMeasLpIntegrand β p t =
      (1 - t) ^ (-(1 - 1 / p) * (β + 1)) * t ^ (-(1 / p) * (β + 1)) :=
  rfl

/-- Nonnegativity of `constMeasLpIntegrand β p t` on $(0, 1)$. -/
theorem constMeasLpIntegrand_nonneg (β p : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ constMeasLpIntegrand β p t :=
  mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) (Real.rpow_nonneg ht.1.le _)

/-- Strict positivity of `constMeasLpIntegrand β p t` on $(0, 1)$. -/
theorem constMeasLpIntegrand_pos (β p : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < constMeasLpIntegrand β p t :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _) (Real.rpow_pos_of_pos ht.1 _)

/-- Extended-nonnegative integral $\mathcal{C}_\mu(\beta, p) \in [0, \infty]$ for
$1 \le p < \infty$. -/
def constMeasLp (μ : Measure ℝ) (β p : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (constMeasLpIntegrand β p t) ∂μ

/-- Definitional unfolding of `constMeasLp`. -/
theorem constMeasLp_def (μ : Measure ℝ) (β p : ℝ) :
    constMeasLp μ β p =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (constMeasLpIntegrand β p t) ∂μ :=
  rfl

/-- Real Bochner integral value of $\mathcal{C}_\mu(\beta, p)$. -/
def constMeasLpReal (μ : Measure ℝ) (β p : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, constMeasLpIntegrand β p t ∂μ

/-- Definitional unfolding of `constMeasLpReal`. -/
theorem constMeasLpReal_def (μ : Measure ℝ) (β p : ℝ) :
    constMeasLpReal μ β p = ∫ t in Set.Ioo (0 : ℝ) 1, constMeasLpIntegrand β p t ∂μ :=
  rfl

/-- Nonnegativity of `constMeasLpReal`. -/
theorem constMeasLpReal_nonneg (μ : Measure ℝ) (β p : ℝ) :
    0 ≤ constMeasLpReal μ β p :=
  setIntegral_nonneg measurableSet_Ioo fun _ ht ↦ constMeasLpIntegrand_nonneg β p ht

/-- Measurability of `constMeasLpIntegrand β p`. -/
theorem measurable_constMeasLpIntegrand (β p : ℝ) :
    Measurable (constMeasLpIntegrand β p) := by
  unfold constMeasLpIntegrand
  exact ((measurable_const.sub measurable_id).pow_const _).mul (measurable_id.pow_const _)

/-- Finiteness $\mathcal{C}_\mu(\beta, p) < \infty$ is equivalent to integrability of
`constMeasLpIntegrand β p` on $(0, 1)$ with respect to $\mu$. -/
theorem constMeasLp_lt_top_iff_integrable (μ : Measure ℝ) (β p : ℝ) :
    constMeasLp μ β p < ⊤ ↔ IntegrableOn (constMeasLpIntegrand β p) (Set.Ioo (0 : ℝ) 1) μ := by
  have hae : ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖constMeasLpIntegrand β p t‖ₑ = ENNReal.ofReal (constMeasLpIntegrand β p t) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun _ ht ↦
      Real.eNorm_eq_ofReal (constMeasLpIntegrand_nonneg β p ht)
  rw [constMeasLp, IntegrableOn, Integrable, HasFiniteIntegral, lintegral_congr_ae hae]
  exact ⟨fun h ↦ ⟨(measurable_constMeasLpIntegrand β p).aestronglyMeasurable, h⟩, fun h ↦ h.2⟩

/-- When $\mathcal{C}_\mu(\beta, p) < \infty$,
`(constMeasLp μ β p).toReal = constMeasLpReal μ β p`. -/
theorem toReal_constMeasLp {μ : Measure ℝ} {β p : ℝ} (hfin : constMeasLp μ β p < ⊤) :
    (constMeasLp μ β p).toReal = constMeasLpReal μ β p := by
  have hint := (constMeasLp_lt_top_iff_integrable μ β p).mp hfin
  have hae : ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ constMeasLpIntegrand β p t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun _ ht ↦ constMeasLpIntegrand_nonneg β p ht
  rw [constMeasLp, constMeasLpReal,
    ← integral_eq_lintegral_of_nonneg_ae hae hint.aestronglyMeasurable]

/-- Integrand $(1 - t)^{-\beta - 1}$ defining $\mathcal{C}_\mu(\beta, \infty)$. -/
def constMeasLInftyIntegrand (β t : ℝ) : ℝ :=
  (1 - t) ^ (-β - 1)

/-- Definitional unfolding of `constMeasLInftyIntegrand`. -/
theorem constMeasLInftyIntegrand_def (β t : ℝ) :
    constMeasLInftyIntegrand β t = (1 - t) ^ (-β - 1) :=
  rfl

/-- Strict positivity of `constMeasLInftyIntegrand β t` on $(0, 1)$. -/
theorem constMeasLInftyIntegrand_pos (β : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < constMeasLInftyIntegrand β t :=
  Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _

/-- Nonnegativity of `constMeasLInftyIntegrand β t` on $(0, 1)$. -/
theorem constMeasLInftyIntegrand_nonneg (β : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ constMeasLInftyIntegrand β t :=
  (constMeasLInftyIntegrand_pos β ht).le

/-- Extended-nonnegative integral $\mathcal{C}_\mu(\beta, \infty) \in [0, \infty]$. -/
def constMeasLInfty (μ : Measure ℝ) (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (constMeasLInftyIntegrand β t) ∂μ

/-- Real Bochner integral value of $\mathcal{C}_\mu(\beta, \infty)$. -/
def constMeasLInftyReal (μ : Measure ℝ) (β : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, constMeasLInftyIntegrand β t ∂μ

/-- Definitional unfolding of `constMeasLInftyReal`. -/
theorem constMeasLInftyReal_def (μ : Measure ℝ) (β : ℝ) :
    constMeasLInftyReal μ β = ∫ t in Set.Ioo (0 : ℝ) 1, constMeasLInftyIntegrand β t ∂μ :=
  rfl

/-- Nonnegativity of `constMeasLInftyReal`. -/
theorem constMeasLInftyReal_nonneg (μ : Measure ℝ) (β : ℝ) :
    0 ≤ constMeasLInftyReal μ β :=
  setIntegral_nonneg measurableSet_Ioo fun _ ht ↦ constMeasLInftyIntegrand_nonneg β ht

/-- Measurability of `constMeasLInftyIntegrand β`. -/
theorem measurable_constMeasLInftyIntegrand (β : ℝ) :
    Measurable (constMeasLInftyIntegrand β) := by
  unfold constMeasLInftyIntegrand
  exact (measurable_const.sub measurable_id).pow_const _

/-- Finiteness $\mathcal{C}_\mu(\beta, \infty) < \infty$ is equivalent to integrability of
`constMeasLInftyIntegrand β` on $(0, 1)$ with respect to $\mu$. -/
theorem constMeasLInfty_lt_top_iff_integrable (μ : Measure ℝ) (β : ℝ) :
    constMeasLInfty μ β < ⊤ ↔ IntegrableOn (constMeasLInftyIntegrand β) (Set.Ioo (0 : ℝ) 1) μ := by
  have hae : ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)),
      ‖constMeasLInftyIntegrand β t‖ₑ = ENNReal.ofReal (constMeasLInftyIntegrand β t) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun _ ht ↦
      Real.eNorm_eq_ofReal (constMeasLInftyIntegrand_nonneg β ht)
  rw [constMeasLInfty, IntegrableOn, Integrable, HasFiniteIntegral, lintegral_congr_ae hae]
  exact ⟨fun h ↦ ⟨(measurable_constMeasLInftyIntegrand β).aestronglyMeasurable, h⟩, fun h ↦ h.2⟩

/-- When $\mathcal{C}_\mu(\beta, \infty) < \infty$,
`(constMeasLInfty μ β).toReal = constMeasLInftyReal μ β`. -/
theorem toReal_constMeasLInfty {μ : Measure ℝ} {β : ℝ} (hfin : constMeasLInfty μ β < ⊤) :
    (constMeasLInfty μ β).toReal = constMeasLInftyReal μ β := by
  have hint := (constMeasLInfty_lt_top_iff_integrable μ β).mp hfin
  have hae : ∀ᵐ t ∂(μ.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ constMeasLInftyIntegrand β t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun _ ht ↦ constMeasLInftyIntegrand_nonneg β ht
  rw [constMeasLInfty, constMeasLInftyReal,
    ← integral_eq_lintegral_of_nonneg_ae hae hint.aestronglyMeasurable]

end MeasureConstants

/-! ### Generalized Hilbert matrix operators and classical specializations -/

section Operators

/-- Single series summand $\int_{(0,1)} k_{\alpha,\beta}(m, n) t^m (1 - t)^n a_m \, d\mu(t)$ in
the definition of $H_\mu^{\alpha,\beta}(a)(n)$. -/
def genHilbertTerm (μ : Measure ℝ) (α β : ℝ) (a : ℕ → ℂ) (n m : ℕ) : ℂ :=
  ∫ t in Set.Ioo (0 : ℝ) 1,
    ((genHilbertKernel α β m n * t ^ m * (1 - t) ^ n : ℝ) : ℂ) * a m ∂μ

/-- Definitional unfolding of `genHilbertTerm`. -/
theorem genHilbertTerm_def (μ : Measure ℝ) (α β : ℝ) (a : ℕ → ℂ) (n m : ℕ) :
    genHilbertTerm μ α β a n m =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        ((genHilbertKernel α β m n * t ^ m * (1 - t) ^ n : ℝ) : ℂ) * a m ∂μ :=
  rfl

/-- The generalized Hilbert matrix operator
$$H_\mu^{\alpha,\beta}(a)(n) =
\sum_{m=0}^\infty \int_{(0,1)} k_{\alpha,\beta}(m, n) t^m (1 - t)^n a_m \, d\mu(t).$$ -/
def genHilbertOp (μ : Measure ℝ) (α β : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑' m : ℕ, genHilbertTerm μ α β a n m

/-- Specialization $H_\mu^\beta(a)(n) =
\sum_{m=0}^\infty \int_{(0,1)} \binom{n+m+\beta}{m} t^m (1 - t)^n a_m \, d\mu(t)$
at $\alpha = 0$. -/
def genHilbertOpBeta (μ : Measure ℝ) (β : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑' m : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1,
    ((genBinom ((n : ℝ) + (m : ℝ) + β) m * t ^ m * (1 - t) ^ n : ℝ) : ℂ) * a m ∂μ

/-- At $\alpha = 0$, $H_\mu^{0,\beta} = H_\mu^\beta$. -/
theorem genHilbertOp_zero_left (μ : Measure ℝ) {β : ℝ} (hβ : -1 < β) :
    genHilbertOp μ 0 β = genHilbertOpBeta μ β := by
  ext a n
  simp only [genHilbertOp, genHilbertTerm, genHilbertOpBeta, genHilbertKernel_zero_left hβ]

/-- Athanasiou's generalized Hilbert matrix operator
$H_\mu(a)(n) = \sum_{m=0}^\infty \int_{(0,1)} \binom{n+m}{m} t^m (1 - t)^n a_m \, d\mu(t)$. -/
def athanasiouOp (μ : Measure ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑' m : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1,
    (((Nat.choose (n + m) m : ℝ) * t ^ m * (1 - t) ^ n : ℝ) : ℂ) * a m ∂μ

/-- At $\beta = 0$, $H_\mu^0 = H_\mu$. -/
theorem genHilbertOpBeta_zero (μ : Measure ℝ) :
    genHilbertOpBeta μ 0 = athanasiouOp μ := by
  ext a n
  simp only [genHilbertOpBeta, athanasiouOp, add_zero, genBinom_def]
  congr 1 with m
  have hcast : ((n : ℝ) + (m : ℝ)) = ((n + m : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Ring.choose_natCast]

/-- The classical Hilbert matrix operator
$\mathbf{H}(a)(n) = \sum_{m=0}^\infty \frac{a_m}{m + n + 1}$. -/
def classicalHilbertOp (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑' m : ℕ, a m / ((m : ℂ) + (n : ℂ) + 1)

private lemma intervalIntegral_pow_mul_one_sub_pow (n m : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n) =
      ((Nat.choose (n + m) m : ℝ) * ((m : ℝ) + (n : ℝ) + 1))⁻¹ := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.cast_zero, add_zero]
    rw [integral_pow]
    simp
  | succ n ih =>
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (n + 1)
    let u' : ℝ → ℝ := fun t ↦ -((n + 1 : ℝ) * (1 - t) ^ n)
    let v : ℝ → ℝ := fun t ↦ t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t ↦ t ^ m
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hd2 := hd1.pow (n + 1)
      refine hd2.congr_deriv ?_
      dsimp [u']
      push_cast
      ring
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := by
      intro t _
      have hd1 := (hasDerivAt_id t).pow (m + 1)
      have hd2 := hd1.div_const ((m + 1 : ℕ) : ℝ)
      refine hd2.congr_deriv ?_
      dsimp [v']
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp
    have hu' : IntervalIntegrable u' volume 0 1 := by
      have hc : Continuous u' := by dsimp [u']; fun_prop
      exact hc.intervalIntegrable 0 1
    have hv' : IntervalIntegrable v' volume 0 1 := by
      have hc : Continuous v' := by dsimp [v']; fun_prop
      exact hc.intervalIntegrable 0 1
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hcomm : (∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n + 1)) =
        ∫ t in (0 : ℝ)..1, u t * v' t :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp [u, v']; ring
    rw [hcomm, hparts]
    dsimp [u, v, u']
    simp only [sub_self, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero,
      zero_pow (Nat.succ_ne_zero m), zero_div, mul_zero]
    have hpull : (∫ x in (0 : ℝ)..1, -((n + 1 : ℝ) * (1 - x) ^ n) * (x ^ (m + 1) / ↑(m + 1))) =
        -((n + 1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (m + 1) * (1 - x) ^ n := by
      have hfn : (fun x : ℝ ↦ -((n + 1 : ℝ) * (1 - x) ^ n) * (x ^ (m + 1) / ↑(m + 1))) =
          fun x : ℝ ↦ (-((n + 1 : ℝ) / ((m + 1 : ℕ) : ℝ))) * (x ^ (m + 1) * (1 - x) ^ n) := by
        ext x
        ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [hpull, ih (m + 1)]
    have hchoose : ((m + 1 : ℕ) : ℝ) * (Nat.choose (n + (m + 1)) (m + 1) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (Nat.choose (n + 1 + m) m : ℝ) := by
      have hnat : (m + 1) * Nat.choose (n + (m + 1)) (m + 1) =
          (n + 1) * Nat.choose (n + 1 + m) m := by
        have h1 : n + (m + 1) = n + 1 + m := by ring
        rw [h1, mul_comm (m + 1), Nat.choose_succ_right_eq (n + 1 + m) m]
        have h2 : n + 1 + m - m = n + 1 := Nat.add_sub_cancel _ _
        rw [h2, mul_comm]
      exact_mod_cast hnat
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hc1_ne : (Nat.choose (n + (m + 1)) (m + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
    have hc2_ne : (Nat.choose (n + 1 + m) m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
    have hsum_ne : (m : ℝ) + ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hsum_eq : ((m + 1 : ℕ) : ℝ) + (n : ℝ) + 1 = (m : ℝ) + ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast; ring
    have hn1_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hsum_eq, ← hn1_cast]
    field_simp
    nlinarith [hchoose]

private lemma integral_Ioo_pow_mul_one_sub_pow (m n : ℕ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, t ^ m * (1 - t) ^ n) =
      ((Nat.choose (n + m) m : ℝ) * ((m : ℝ) + (n : ℝ) + 1))⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_pow_mul_one_sub_pow n m]

/-- When $\mu$ is Lebesgue measure on $(0, 1)$, Athanasiou's operator $H_\mu$ specializes to the
classical Hilbert matrix operator $\mathbf{H}$ (lines 121–122 of the paper). -/
theorem athanasiouOp_volume : athanasiouOp volume = classicalHilbertOp := by
  ext a n
  simp only [athanasiouOp, classicalHilbertOp]
  congr 1 with m
  have hmul : (fun t : ℝ ↦
      (((Nat.choose (n + m) m : ℝ) * t ^ m * (1 - t) ^ n : ℝ) : ℂ) * a m) =
      fun t : ℝ ↦ (((Nat.choose (n + m) m : ℝ) * (t ^ m * (1 - t) ^ n) : ℝ) : ℂ) * a m := by
    ext t
    congr 2
    ring
  rw [hmul, integral_mul_const, integral_complex_ofReal, integral_const_mul,
    integral_Ioo_pow_mul_one_sub_pow m n]
  have hchoose_ne : ((Nat.choose (n + m) m : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left m n)).ne')
  have hden_ne : ((m : ℂ) + (n : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (by positivity : (m : ℝ) + (n : ℝ) + 1 ≠ 0)
  push_cast
  field_simp
  exact mul_div_cancel_left₀ _ hchoose_ne

/-- Pointwise nonnegativity of the real kernel factor $k_{\alpha,\beta}(m, n) t^m (1 - t)^n$ on
$(0, 1)$. -/
theorem kernelFactor_nonneg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    (m n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n :=
  mul_nonneg (mul_nonneg (genHilbertKernel_pos hα hβ hβα m n).le (pow_nonneg ht.1.le m))
    (pow_nonneg (sub_nonneg.mpr ht.2.le) n)

/-- Integrability of $t \mapsto k_{\alpha,\beta}(m, n) t^m (1 - t)^n$ on $(0, 1)$ for any finite
measure on $(0, 1)$. -/
theorem integrableOn_kernelFactor (μ : Measure ℝ)
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))] (α β : ℝ) (m n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n)
      (Set.Ioo (0 : ℝ) 1) μ := by
  have hcont : Continuous (fun t : ℝ ↦ genHilbertKernel α β m n * t ^ m * (1 - t) ^ n) := by
    fun_prop
  rw [IntegrableOn]
  refine Integrable.of_bound hcont.aestronglyMeasurable |genHilbertKernel α β m n| ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_pos ht.1, abs_of_pos (sub_pos.mpr ht.2)]
  have hp1 : t ^ m ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
  have hp2 : (1 - t) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr ht.2.le) (by linarith [ht.1])
  calc
    |genHilbertKernel α β m n| * t ^ m * (1 - t) ^ n
      ≤ |genHilbertKernel α β m n| * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)) hp2
          (pow_nonneg (sub_nonneg.mpr ht.2.le) n) (mul_nonneg (abs_nonneg _) zero_le_one)
    _ = |genHilbertKernel α β m n| := by ring

/-- Additivity `H_μ^{α,β}(a + b) = H_μ^{α,β}(a) + H_μ^{α,β}(b)` when the series converge. -/
theorem genHilbertOp_add (μ : Measure ℝ) [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))]
    (α β : ℝ) {a b : ℕ → ℂ} (n : ℕ)
    (ha : Summable (genHilbertTerm μ α β a n)) (hb : Summable (genHilbertTerm μ α β b n)) :
    genHilbertOp μ α β (a + b) n = genHilbertOp μ α β a n + genHilbertOp μ α β b n := by
  rw [genHilbertOp, genHilbertOp, genHilbertOp, ← ha.tsum_add hb]
  refine tsum_congr fun m ↦ ?_
  simp only [genHilbertTerm, Pi.add_apply, mul_add]
  have hint : Integrable
      (fun t : ℝ ↦ ((genHilbertKernel α β m n * t ^ m * (1 - t) ^ n : ℝ) : ℂ))
      (μ.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (integrableOn_kernelFactor μ α β m n).ofReal
  exact integral_add (hint.mul_const (a m)) (hint.mul_const (b m))

/-- Homogeneity `H_μ^{α,β}(c • a) = c • H_μ^{α,β}(a)`. -/
theorem genHilbertOp_smul (μ : Measure ℝ) (α β : ℝ) (c : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    genHilbertOp μ α β (c • a) n = c * genHilbertOp μ α β a n := by
  rw [genHilbertOp, genHilbertOp, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  simp only [genHilbertTerm, Pi.smul_apply, smul_eq_mul]
  have hfn : (fun t : ℝ ↦
      ((genHilbertKernel α β m n * t ^ m * (1 - t) ^ n : ℝ) : ℂ) * (c * a m)) =
      fun t : ℝ ↦ c * (((genHilbertKernel α β m n * t ^ m * (1 - t) ^ n : ℝ) : ℂ) * a m) := by
    ext t
    ring
  rw [hfn, integral_const_mul]

/-- The majorant series
$E_n(t) = \sum_{m=0}^\infty k_{\alpha,\beta}(m, n) t^m (1 - t)^n \|a_m\|$
(line 308 of the paper). -/
def majorantSeries (α β : ℝ) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖

/-- Definitional unfolding of `majorantSeries`. -/
theorem majorantSeries_def (α β : ℝ) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    majorantSeries α β a n t =
      ∑' m : ℕ, genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ :=
  rfl

/-- The integrated majorant
$A_n = \sum_{m=0}^\infty \int_{(0,1)} k_{\alpha,\beta}(m, n) t^m (1 - t)^n \|a_m\| \, d\mu(t)$
(line 380 of the paper). -/
def majorantIntegral (μ : Measure ℝ) (α β : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1,
    genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ

/-- Definitional unfolding of `majorantIntegral`. -/
theorem majorantIntegral_def (μ : Measure ℝ) (α β : ℝ) (a : ℕ → ℂ) (n : ℕ) :
    majorantIntegral μ α β a n =
      ∑' m : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1,
        genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ :=
  rfl

/-- Nonnegativity of `majorantSeries`. -/
theorem majorantSeries_nonneg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    (a : ℕ → ℂ) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ majorantSeries α β a n t :=
  tsum_nonneg fun m ↦ mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)

/-- Nonnegativity of `majorantIntegral`. -/
theorem majorantIntegral_nonneg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (hβα : -1 < β - α)
    (μ : Measure ℝ) (a : ℕ → ℂ) (n : ℕ) :
    0 ≤ majorantIntegral μ α β a n :=
  tsum_nonneg fun m ↦ setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
    mul_nonneg (kernelFactor_nonneg hα hβ hβα m n ht) (norm_nonneg _)

/-- Pointwise norm bound `‖H_μ^{α,β}(a)(n)‖ ≤ A_n` (line 388 of the paper). -/
theorem norm_genHilbertOp_le_majorantIntegral {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hβα : -1 < β - α) (μ : Measure ℝ) (a : ℕ → ℂ) (n : ℕ)
    (hsum : Summable fun m : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
      genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ) :
    ‖genHilbertOp μ α β a n‖ ≤ majorantIntegral μ α β a n := by
  have hterm : ∀ m : ℕ, ‖genHilbertTerm μ α β a n m‖ ≤
      ∫ t in Set.Ioo (0 : ℝ) 1,
        genHilbertKernel α β m n * t ^ m * (1 - t) ^ n * ‖a m‖ ∂μ := by
    intro m
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (kernelFactor_nonneg hα hβ hβα m n ht)]
  exact (norm_tsum_le_tsum_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
    (Summable.tsum_le_tsum hterm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hsum)

/-- For a nonnegative real-valued sequence $a_m = (c_m : \mathbb{C})$ ($c_m \ge 0$),
$H_\mu^{\alpha,\beta}(a)(n) = (A_n : \mathbb{C})$. -/
theorem genHilbertOp_ofReal_eq_majorantIntegral (μ : Measure ℝ) (α β : ℝ)
    {c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m) (n : ℕ) :
    genHilbertOp μ α β (fun m ↦ ((c m : ℝ) : ℂ)) n =
      ((majorantIntegral μ α β (fun m ↦ ((c m : ℝ) : ℂ)) n : ℝ) : ℂ) := by
  rw [genHilbertOp, majorantIntegral, Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [genHilbertTerm, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp only [Complex.norm_real, Real.norm_of_nonneg (hc m), Complex.ofReal_mul]

end Operators

end Papers.arxiv_2504_19743
