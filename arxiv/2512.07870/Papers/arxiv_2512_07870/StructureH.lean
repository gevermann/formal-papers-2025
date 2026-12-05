module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Volkov, Oleksandr Volkov, Nataliia
   Voinalovych, "Mixed exponential statistical structures and their approximation operators",
   arXiv:2512.07870, https://arxiv.org/abs/2512.07870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Statistical Structures H (`arXiv:2512.07870`, Section 2bis)

Formalizes the definitions, Laplace-transform construction, and moment recurrences of Section 2bis
("2. Statistical Structures H") of Volkov, Volkov, and Voinalovych (2025):
- differential definition of statistical structure **H** (`StatisticalStructureH`, eq. `(5)`),
- Laplace-transform construction (`LaplaceGeneratorH`, `LaplaceGeneratorH.ode_eq`),
- Lemma 4: initial moment `α₁ = (k + b) / (n - 2 a)` (`initialMomentH_eq`),
- Lemma 5: central-moment recurrence (`centralMomentH_succ`, eq. `(6)`) and variance
  `η₂ = h(α₁) / (n - 3 a)` (`centralMomentH_two`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2512_07870

open scoped Topology

@[expose] public section

/-- Auxiliary statistical structure **H** (`arXiv:2512.07870`, Section 2bis, eq. `(5)` and
Remark): probability densities `h_{n,k}(t)` on `support ⊆ ℝ` with nonnegative covariance
characteristic `h(t)` satisfying `h(t) * h'_{n,k}(t) = (k - n * t) * h_{n,k}(t)` on
`interior support` and vanishing outside `support`. -/
structure StatisticalStructureH where
  /-- Support set `I ⊆ ℝ` outside which `density n k t = 0`. -/
  support : Set ℝ
  interior_nonempty : (interior support).Nonempty
  /-- Minimum valid order parameter `n` for which normalization and moments hold. -/
  minOrder : ℕ
  /-- Admissibility predicate on `(n, k)` ensuring unit total mass of `density n k`. -/
  validIndex : ℕ → ℕ → Prop
  /-- Admissibility predicate on `(n, m)` ensuring existence of the `m`-th moment. -/
  momentAdmissible : ℕ → ℕ → Prop
  /-- Continuous probability density `h_{n,k}(t)` vanishing off `support`. -/
  density : ℕ → ℕ → ℝ → ℝ
  /-- Derivative `h'_{n,k}(t)` on `interior support`. -/
  densityDeriv : ℕ → ℕ → ℝ → ℝ
  /-- Nonnegative covariance characteristic `h(t)` on `support`. -/
  covChar : ℝ → ℝ
  density_eq_zero_of_notMem : ∀ {n k t}, t ∉ support → density n k t = 0
  covChar_nonneg : ∀ {t}, t ∈ support → 0 ≤ covChar t
  density_nonneg : ∀ {n k t}, minOrder ≤ n → 0 ≤ density n k t
  integral_density_eq_one : ∀ {n k}, minOrder ≤ n → validIndex n k → ∫ t, density n k t = 1
  hasDerivAt_density : ∀ {n k t}, minOrder ≤ n → t ∈ interior support →
    HasDerivAt (fun t' ↦ density n k t') (densityDeriv n k t) t
  ode_eq : ∀ {n k t}, minOrder ≤ n → t ∈ interior support →
    covChar t * densityDeriv n k t = ((k : ℝ) - (n : ℝ) * t) * density n k t
  momentAdmissible_one : ∀ {n}, minOrder ≤ n → momentAdmissible n 1
  momentAdmissible_anti : ∀ {n m₁ m₂}, m₁ ≤ m₂ → momentAdmissible n m₂ → momentAdmissible n m₁
  integrable_pow_mul_density : ∀ {n k m}, minOrder ≤ n → validIndex n k → momentAdmissible n m →
    MeasureTheory.Integrable (fun t ↦ t ^ m * density n k t)
  integral_covChar_mul_poly_mul_densityDeriv : ∀ {n k}, minOrder ≤ n → validIndex n k →
    ∀ (Hpoly Q : Polynomial ℝ), (∀ t ∈ support, covChar t = Hpoly.eval t) →
    momentAdmissible n (Q.natDegree + 1) →
    ∫ t in interior support, (Hpoly * Q).eval t * densityDeriv n k t =
      - ∫ t in interior support, (Polynomial.derivative (Hpoly * Q)).eval t * density n k t
  ae_eq_interior : ∀ {n k}, minOrder ≤ n →
    (fun t ↦ density n k t) =ᵐ[MeasureTheory.volume.restrict (interior support)ᶜ] 0

/-- Laplace-transform data generating a statistical structure **H**
(`arXiv:2512.07870`, Section 2bis). -/
structure LaplaceGeneratorH where
  /-- Support interval `I ⊆ ℝ` on which the inverse parameter `s(t)` is defined. -/
  support : Set ℝ
  /-- Density weight `v(τ)` inside the Laplace integral `u(r) = ∫ exp (-r τ) v(τ) dτ`. -/
  weight : ℝ → ℝ
  /-- Derivative `u'(r)` of the Laplace transform evaluated at `r = s(t)`. -/
  laplaceDeriv : ℝ → ℝ
  /-- Inverse-parameter map `s(t)` solving `-u'(s(t)) / u(s(t)) = t`. -/
  invParam : ℝ → ℝ
  /-- Derivative `s'(t)` on `interior support`. -/
  invParamDeriv : ℝ → ℝ
  laplaceTransform_pos : ∀ {t}, t ∈ interior support →
    0 < ∫ τ, Real.exp (-invParam t * τ) * weight τ
  hasDerivAt_laplaceTransform : ∀ {t}, t ∈ interior support →
    HasDerivAt (fun r ↦ ∫ τ, Real.exp (-r * τ) * weight τ)
      (laplaceDeriv (invParam t)) (invParam t)
  hasDerivAt_invParam : ∀ {t}, t ∈ interior support → HasDerivAt invParam (invParamDeriv t) t
  invParamDeriv_ne_zero : ∀ {t}, t ∈ interior support → invParamDeriv t ≠ 0
  inv_relation : ∀ {t}, t ∈ interior support →
    -(laplaceDeriv (invParam t) / ∫ τ, Real.exp (-invParam t * τ) * weight τ) = t

end

public section

/-- Integrating `g(t) * H.density n k t` over `interior H.support` equals its integral over `ℝ`. -/
theorem StatisticalStructureH.setIntegral_interior_mul_density (H : StatisticalStructureH)
    {n k : ℕ} (hn : H.minOrder ≤ n) (g : ℝ → ℝ) :
    ∫ t in interior H.support, g t * H.density n k t = ∫ t, g t * H.density n k t := by
  rw [← MeasureTheory.integral_indicator measurableSet_interior]
  refine MeasureTheory.integral_congr_ae ?_
  have h0 : ∀ᵐ t ∂MeasureTheory.volume.restrict (interior H.support)ᶜ, H.density n k t = 0 :=
    H.ae_eq_interior hn
  rw [MeasureTheory.ae_restrict_iff' measurableSet_interior.compl] at h0
  filter_upwards [h0] with t ht; by_cases hmem : t ∈ interior H.support <;> simp [hmem, ht]

/-- Laplace transform `u(r) = ∫ τ, exp (-r * τ) * weight τ`. -/
noncomputable def LaplaceGeneratorH.laplaceTransform (G : LaplaceGeneratorH) (r : ℝ) : ℝ :=
  ∫ τ, Real.exp (-r * τ) * G.weight τ

/-- Covariance characteristic `h(t) = -1 / s'(t)` induced by a Laplace generator. -/
noncomputable def LaplaceGeneratorH.covChar (G : LaplaceGeneratorH) (t : ℝ) : ℝ :=
  -(1 / G.invParamDeriv t)

/-- Normalizing constant `c_{n,k} = (∫ t in support, exp (-s(t)*k) * u(s(t))^(-n))⁻¹`. -/
noncomputable def LaplaceGeneratorH.normConst (G : LaplaceGeneratorH) (n k : ℕ) : ℝ :=
  (∫ t in G.support,
    Real.exp (-G.invParam t * (k : ℝ)) * ((G.laplaceTransform (G.invParam t)) ^ n)⁻¹)⁻¹

/-- Density `h_{n,k}(t) = c_{n,k} * exp (-s(t)*k) * u(s(t))^(-n)` supported on `G.support`. -/
noncomputable def LaplaceGeneratorH.density (G : LaplaceGeneratorH)
    [DecidablePred (· ∈ G.support)] (n k : ℕ) (t : ℝ) : ℝ :=
  if t ∈ G.support then
    G.normConst n k * Real.exp (-G.invParam t * (k : ℝ)) *
      ((G.laplaceTransform (G.invParam t)) ^ n)⁻¹
  else 0

/-- Derivative `h'_{n,k}(t)` on `interior G.support`. -/
noncomputable def LaplaceGeneratorH.densityDeriv (G : LaplaceGeneratorH)
    [DecidablePred (· ∈ G.support)] (n k : ℕ) (t : ℝ) : ℝ :=
  G.density n k t * (-(k : ℝ) * G.invParamDeriv t - (n : ℝ) * G.invParamDeriv t *
    (G.laplaceDeriv (G.invParam t) / G.laplaceTransform (G.invParam t)))

theorem LaplaceGeneratorH.laplaceTransform_def (G : LaplaceGeneratorH) (r : ℝ) :
    G.laplaceTransform r = ∫ τ, Real.exp (-r * τ) * G.weight τ := by
  rw [LaplaceGeneratorH.laplaceTransform]

theorem LaplaceGeneratorH.covChar_def (G : LaplaceGeneratorH) (t : ℝ) :
    G.covChar t = -(1 / G.invParamDeriv t) := by
  rw [LaplaceGeneratorH.covChar]

theorem LaplaceGeneratorH.normConst_def (G : LaplaceGeneratorH) (n k : ℕ) :
    G.normConst n k = (∫ t in G.support,
      Real.exp (-G.invParam t * (k : ℝ)) * ((G.laplaceTransform (G.invParam t)) ^ n)⁻¹)⁻¹ := by
  rw [LaplaceGeneratorH.normConst]

theorem LaplaceGeneratorH.density_def (G : LaplaceGeneratorH)
    [DecidablePred (· ∈ G.support)] (n k : ℕ) (t : ℝ) :
    G.density n k t = if t ∈ G.support then
      G.normConst n k * Real.exp (-G.invParam t * (k : ℝ)) *
        ((G.laplaceTransform (G.invParam t)) ^ n)⁻¹
    else 0 := by
  rw [LaplaceGeneratorH.density]

theorem LaplaceGeneratorH.densityDeriv_def (G : LaplaceGeneratorH)
    [DecidablePred (· ∈ G.support)] (n k : ℕ) (t : ℝ) :
    G.densityDeriv n k t =
      G.density n k t * (-(k : ℝ) * G.invParamDeriv t - (n : ℝ) * G.invParamDeriv t *
        (G.laplaceDeriv (G.invParam t) / G.laplaceTransform (G.invParam t))) := by
  rw [LaplaceGeneratorH.densityDeriv]

/-- Logarithmic expansion `log h_{n,k}(t) = log c_{n,k} - k * s(t) - n * log u(s(t))`. -/
theorem LaplaceGeneratorH.log_density_eq (G : LaplaceGeneratorH)
    [DecidablePred (· ∈ G.support)] {n k : ℕ} {t : ℝ}
    (ht : t ∈ interior G.support) (hc : 0 < G.normConst n k) :
    Real.log (G.density n k t) = Real.log (G.normConst n k) - (k : ℝ) * G.invParam t -
      (n : ℝ) * Real.log (G.laplaceTransform (G.invParam t)) := by
  have hu : 0 < G.laplaceTransform (G.invParam t) := G.laplaceTransform_pos ht
  rw [LaplaceGeneratorH.density, ite_eq_left_iff.mpr fun h ↦ False.elim (h (interior_subset ht)),
    Real.log_mul (mul_ne_zero hc.ne' (Real.exp_ne_zero _)) (inv_ne_zero (pow_ne_zero n hu.ne')),
    Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_inv, Real.log_pow]; ring

/-- Pointwise differentiability of `G.density n k` on `interior G.support`. -/
theorem LaplaceGeneratorH.hasDerivAt_density (G : LaplaceGeneratorH)
    [DecidablePred (· ∈ G.support)] {n k : ℕ} {t : ℝ} (ht : t ∈ interior G.support) :
    HasDerivAt (fun t' ↦ G.density n k t') (G.densityDeriv n k t) t := by
  have hs := G.hasDerivAt_invParam ht
  have hu_pos : 0 < G.laplaceTransform (G.invParam t) := G.laplaceTransform_pos ht
  have hu := (G.hasDerivAt_laplaceTransform ht).comp t hs
  have hpow : HasDerivAt (fun t' ↦ ((G.laplaceTransform (G.invParam t')) ^ n)⁻¹)
      (-(((n : ℝ) * (G.laplaceTransform (G.invParam t)) ^ (n - 1) *
        (G.laplaceDeriv (G.invParam t) * G.invParamDeriv t)) /
        ((G.laplaceTransform (G.invParam t)) ^ n) ^ 2)) t := by
    refine ((hu.pow n).inv (pow_ne_zero n hu_pos.ne')).congr_deriv ?_
    simp only [Pi.pow_apply, Function.comp_apply]; rw [LaplaceGeneratorH.laplaceTransform]; ring
  refine ((((hs.neg.mul_const (k : ℝ)).exp.const_mul (G.normConst n k)).mul hpow).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · simp only [Pi.neg_apply]; rw [LaplaceGeneratorH.densityDeriv, LaplaceGeneratorH.density,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (interior_subset ht))]
    cases n with
    | zero => ring
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; field_simp [hu_pos.ne']; ring
  · filter_upwards [isOpen_interior.mem_nhds ht] with t' ht'
    simp only [Pi.mul_apply, Pi.neg_apply]; rw [LaplaceGeneratorH.density,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (interior_subset ht'))]

/-- Differential equation `h(t) * h'_{n,k}(t) = (k - n * t) * h_{n,k}(t)`
on `interior G.support`. -/
theorem LaplaceGeneratorH.ode_eq (G : LaplaceGeneratorH)
    [DecidablePred (· ∈ G.support)] {n k : ℕ} {t : ℝ} (ht : t ∈ interior G.support) :
    G.covChar t * G.densityDeriv n k t = ((k : ℝ) - (n : ℝ) * t) * G.density n k t := by
  have hs' := G.invParamDeriv_ne_zero ht; have hinv := G.inv_relation ht
  rw [LaplaceGeneratorH.covChar, LaplaceGeneratorH.densityDeriv,
    LaplaceGeneratorH.laplaceTransform] at *
  have hratio : G.laplaceDeriv (G.invParam t) /
      ∫ τ, Real.exp (-G.invParam t * τ) * G.weight τ = -t := by linarith
  rw [hratio]; field_simp [hs']; ring

/-! ### Lemma 4 & Lemma 5: Initial and Central Moments (`matstud__6_.tex:329-378`, eq. `(6)`) -/

private lemma integrable_sum_range_H {μ : MeasureTheory.Measure ℝ} (m : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ i ≤ m, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun t ↦ ∑ i ∈ Finset.range (m + 1), f i t) μ := by
  induction m with
  | zero => simpa using hf 0 le_rfl
  | succ m ih =>
    refine ((ih fun i hi ↦ hf i (by omega)).add (hf (m + 1) le_rfl)).congr
      (Filter.Eventually.of_forall fun t ↦ ?_); simp [Finset.sum_range_succ]

private lemma integrable_density (H : StatisticalStructureH) {n k : ℕ}
    (hn : H.minOrder ≤ n) (hk : H.validIndex n k) :
    MeasureTheory.Integrable (fun t ↦ H.density n k t) := by
  simpa using H.integrable_pow_mul_density hn hk
    (H.momentAdmissible_anti (Nat.zero_le 1) (H.momentAdmissible_one hn))

private lemma integrable_mul_density (H : StatisticalStructureH) {n k : ℕ}
    (hn : H.minOrder ≤ n) (hk : H.validIndex n k) :
    MeasureTheory.Integrable (fun t ↦ t * H.density n k t) := by
  simpa using H.integrable_pow_mul_density hn hk (H.momentAdmissible_one hn)

/-- Initial moment `α₁ = ∫ t, t * h_{n,k}(t)` of a statistical structure **H**
(`arXiv:2512.07870`, Section 2bis, Lemma 4). -/
noncomputable def initialMomentH (H : StatisticalStructureH) (n k : ℕ) : ℝ :=
  ∫ t, t * H.density n k t

/-- Exact formula `α₁ = (k + b) / (n - 2 * a)` for a statistical structure **H** with quadratic
covariance characteristic `h(t) = a * t ^ 2 + b * t + c`
(`arXiv:2512.07870`, Section 2bis, Lemma 4). -/
theorem initialMomentH_eq (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n k : ℕ} (hn : H.minOrder ≤ n) (hk : H.validIndex n k) (hna : (n : ℝ) - 2 * a ≠ 0) :
    initialMomentH H n k = ((k : ℝ) + b) / ((n : ℝ) - 2 * a) := by
  let Hpoly : Polynomial ℝ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hHcov : ∀ t ∈ H.support, H.covChar t = Hpoly.eval t := fun t ht ↦ by simp [Hpoly, hcov t ht]
  have hibp := H.integral_covChar_mul_poly_mul_densityDeriv hn hk Hpoly 1 hHcov
    (by simpa using H.momentAdmissible_one hn)
  have hL : (∫ t in interior H.support, (Hpoly * 1).eval t * H.densityDeriv n k t) =
      ∫ t, ((k : ℝ) - (n : ℝ) * t) * H.density n k t := by
    rw [← H.setIntegral_interior_mul_density hn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_interior fun t ht ↦ ?_
    simp only [mul_one, ← hHcov t (interior_subset ht)]; exact H.ode_eq hn ht
  have hR : (∫ t in interior H.support,
        (Polynomial.derivative (Hpoly * 1)).eval t * H.density n k t) =
      ∫ t, (2 * a * t + b) * H.density n k t := by
    rw [← H.setIntegral_interior_mul_density hn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_interior fun t _ ↦ ?_
    congr 1; simp [Hpoly]; ring
  rw [hL, hR] at hibp
  have hi0 := integrable_density H hn hk; have hi1 := integrable_mul_density H hn hk
  have hlinL : (∫ t, ((k : ℝ) - (n : ℝ) * t) * H.density n k t) =
      (k : ℝ) - (n : ℝ) * initialMomentH H n k := by
    have hfn : (fun t ↦ ((k : ℝ) - (n : ℝ) * t) * H.density n k t) =
        fun t ↦ (k : ℝ) * H.density n k t - (n : ℝ) * (t * H.density n k t) := by ext t; ring
    rw [hfn, MeasureTheory.integral_sub (hi0.const_mul _) (hi1.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      H.integral_density_eq_one hn hk, mul_one]; rfl
  have hlinR : (∫ t, (2 * a * t + b) * H.density n k t) = 2 * a * initialMomentH H n k + b := by
    have hfn : (fun t ↦ (2 * a * t + b) * H.density n k t) =
        fun t ↦ (2 * a) * (t * H.density n k t) + b * H.density n k t := by ext t; ring
    rw [hfn, MeasureTheory.integral_add (hi1.const_mul _) (hi0.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      H.integral_density_eq_one hn hk, mul_one]; rfl
  rw [hlinL, hlinR] at hibp; field_simp [hna]; linarith

/-- `m`-th central moment `η_m = ∫ t, (t - α₁)^m * h_{n,k}(t)` of a statistical structure **H**
(`arXiv:2512.07870`, Section 2bis, Lemma 5). -/
noncomputable def centralMomentH (H : StatisticalStructureH) (n k m : ℕ) : ℝ :=
  ∫ t, (t - initialMomentH H n k) ^ m * H.density n k t

/-- Zeroth central moment `η_0 = 1` (`arXiv:2512.07870`, Section 2bis, Lemma 5). -/
theorem centralMomentH_zero (H : StatisticalStructureH) {n k : ℕ}
    (hn : H.minOrder ≤ n) (hk : H.validIndex n k) : centralMomentH H n k 0 = 1 := by
  simp [centralMomentH, H.integral_density_eq_one hn hk]

/-- First central moment `η_1 = 0` (`arXiv:2512.07870`, Section 2bis, Lemma 5). -/
theorem centralMomentH_one (H : StatisticalStructureH) {n k : ℕ}
    (hn : H.minOrder ≤ n) (hk : H.validIndex n k) : centralMomentH H n k 1 = 0 := by
  have hfn : (fun t ↦ (t - initialMomentH H n k) ^ 1 * H.density n k t) =
      fun t ↦ t * H.density n k t - initialMomentH H n k * H.density n k t := by ext t; ring
  rw [centralMomentH, hfn,
    MeasureTheory.integral_sub (integrable_mul_density H hn hk)
      ((integrable_density H hn hk).const_mul _),
    MeasureTheory.integral_const_mul, H.integral_density_eq_one hn hk, mul_one, sub_eq_zero]; rfl

private lemma integrable_sub_pow_mul_density (H : StatisticalStructureH) {n k m : ℕ}
    (hn : H.minOrder ≤ n) (hk : H.validIndex n k) (hm : H.momentAdmissible n m) :
    MeasureTheory.Integrable (fun t ↦ (t - initialMomentH H n k) ^ m * H.density n k t) := by
  have hfn : (fun t ↦ (t - initialMomentH H n k) ^ m * H.density n k t) =
      fun t ↦ ∑ j ∈ Finset.range (m + 1),
        ((-initialMomentH H n k) ^ (m - j) * (Nat.choose m j : ℝ)) * (t ^ j * H.density n k t) := by
    ext t; rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn]; exact integrable_sum_range_H m _ fun j hj ↦
    (H.integrable_pow_mul_density hn hk (H.momentAdmissible_anti hj hm)).const_mul _

/-- Central-moment recurrence `(n - (m + 2) a) η_{m+1} = m ((2 a α₁ + b) η_m + h(α₁) η_{m-1})`
for `m ≥ 1` (`arXiv:2512.07870`, Section 2bis, Lemma 5, eq. `(6)`). -/
theorem centralMomentH_succ (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n k m : ℕ} (hn : H.minOrder ≤ n) (hk : H.validIndex n k)
    (hm : H.momentAdmissible n (m + 1)) (hna : (n : ℝ) - 2 * a ≠ 0) :
    ((n : ℝ) - ((m + 2 : ℕ) : ℝ) * a) * centralMomentH H n k (m + 1) =
      (m : ℝ) * ((2 * a * initialMomentH H n k + b) * centralMomentH H n k m +
        (a * initialMomentH H n k ^ 2 + b * initialMomentH H n k + c) *
          centralMomentH H n k (m - 1)) := by
  set α := initialMomentH H n k
  have hα : α = ((k : ℝ) + b) / ((n : ℝ) - 2 * a) := initialMomentH_eq H hcov hn hk hna
  have hbal : (k : ℝ) - (n : ℝ) * α = -(2 * a * α + b) := by rw [hα]; field_simp [hna]; ring
  let Hpoly : Polynomial ℝ :=
    Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  let Q : Polynomial ℝ := (Polynomial.X - Polynomial.C α) ^ m
  have hHcov : ∀ t ∈ H.support, H.covChar t = Hpoly.eval t := fun t ht ↦ by simp [Hpoly, hcov t ht]
  have hQdeg : Q.natDegree + 1 ≤ m + 1 := by
    have : Q.natDegree ≤ m := Polynomial.natDegree_pow_le.trans (by
      have h1 : (Polynomial.X - Polynomial.C α).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left m h1).trans (by omega))
    omega
  have hibp := H.integral_covChar_mul_poly_mul_densityDeriv hn hk Hpoly Q hHcov
    (H.momentAdmissible_anti hQdeg hm)
  have hL : (∫ t in interior H.support, (Hpoly * Q).eval t * H.densityDeriv n k t) =
      ∫ t, (-(n : ℝ) * (t - α) ^ (m + 1) + ((k : ℝ) - (n : ℝ) * α) * (t - α) ^ m) *
        H.density n k t := by
    rw [← H.setIntegral_interior_mul_density hn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_interior fun t ht ↦ ?_
    rw [Polynomial.eval_mul, ← hHcov t (interior_subset ht)]
    calc H.covChar t * Q.eval t * H.densityDeriv n k t =
          Q.eval t * (H.covChar t * H.densityDeriv n k t) := by ring
      _ = Q.eval t * (((k : ℝ) - (n : ℝ) * t) * H.density n k t) := by rw [H.ode_eq hn ht]
      _ = (-(n : ℝ) * (t - α) ^ (m + 1) + ((k : ℝ) - (n : ℝ) * α) * (t - α) ^ m) *
            H.density n k t := by
          simp only [Q, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          rw [pow_succ']; ring
  have hR : (∫ t in interior H.support,
        (Polynomial.derivative (Hpoly * Q)).eval t * H.density n k t) =
      ∫ t, ((2 * a + (m : ℝ) * a) * (t - α) ^ (m + 1) +
        (2 * a * α + b + (m : ℝ) * (2 * a * α + b)) * (t - α) ^ m +
        ((m : ℝ) * (a * α ^ 2 + b * α + c)) * (t - α) ^ (m - 1)) * H.density n k t := by
    rw [← H.setIntegral_interior_mul_density hn]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_interior fun t _ ↦ ?_
    have hderiv : (Polynomial.derivative (Hpoly * Q)).eval t =
        (2 * a * t + b) * (t - α) ^ m +
          (a * t ^ 2 + b * t + c) * ((m : ℝ) * (t - α) ^ (m - 1)) := by
      rw [Polynomial.derivative_mul]
      simp only [Hpoly, Q, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Nat.cast_ofNat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_zero,
        Polynomial.eval_one]; ring
    rw [hderiv]; congr 1
    cases m with
    | zero => simp; ring
    | succ m' =>
      have h1 : (t - α) ^ (m' + 1) = (t - α) * (t - α) ^ m' := pow_succ' _ _
      have h2 : (t - α) ^ (m' + 1 + 1) = (t - α) ^ 2 * (t - α) ^ m' := by ring
      simp only [Nat.succ_sub_one]; linear_combination
  rw [hL, hR] at hibp
  have hi_m1 := integrable_sub_pow_mul_density H hn hk hm
  have hi_m := integrable_sub_pow_mul_density H hn hk (H.momentAdmissible_anti (Nat.le_succ m) hm)
  have hi_m0 := integrable_sub_pow_mul_density H hn hk
    (H.momentAdmissible_anti (by omega : m - 1 ≤ m + 1) hm)
  have hlinL : (∫ t, (-(n : ℝ) * (t - α) ^ (m + 1) + ((k : ℝ) - (n : ℝ) * α) * (t - α) ^ m) *
        H.density n k t) =
      -(n : ℝ) * centralMomentH H n k (m + 1) +
        ((k : ℝ) - (n : ℝ) * α) * centralMomentH H n k m := by
    have hfn : (fun t ↦ (-(n : ℝ) * (t - α) ^ (m + 1) + ((k : ℝ) - (n : ℝ) * α) * (t - α) ^ m) *
        H.density n k t) = fun t ↦ (-(n : ℝ)) * ((t - α) ^ (m + 1) * H.density n k t) +
          ((k : ℝ) - (n : ℝ) * α) * ((t - α) ^ m * H.density n k t) := by ext t; ring
    rw [hfn, MeasureTheory.integral_add (hi_m1.const_mul _) (hi_m.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]; rfl
  have hlinR : (∫ t, ((2 * a + (m : ℝ) * a) * (t - α) ^ (m + 1) +
      (2 * a * α + b + (m : ℝ) * (2 * a * α + b)) * (t - α) ^ m +
      ((m : ℝ) * (a * α ^ 2 + b * α + c)) * (t - α) ^ (m - 1)) * H.density n k t) =
      (2 * a + (m : ℝ) * a) * centralMomentH H n k (m + 1) +
        (2 * a * α + b + (m : ℝ) * (2 * a * α + b)) * centralMomentH H n k m +
        ((m : ℝ) * (a * α ^ 2 + b * α + c)) * centralMomentH H n k (m - 1) := by
    have hfn : (fun t ↦ ((2 * a + (m : ℝ) * a) * (t - α) ^ (m + 1) +
        (2 * a * α + b + (m : ℝ) * (2 * a * α + b)) * (t - α) ^ m +
        ((m : ℝ) * (a * α ^ 2 + b * α + c)) * (t - α) ^ (m - 1)) * H.density n k t) =
        fun t ↦ ((2 * a + (m : ℝ) * a) * ((t - α) ^ (m + 1) * H.density n k t) +
          (2 * a * α + b + (m : ℝ) * (2 * a * α + b)) * ((t - α) ^ m * H.density n k t)) +
          ((m : ℝ) * (a * α ^ 2 + b * α + c)) * ((t - α) ^ (m - 1) * H.density n k t) := by
        ext t; ring
    have h12 := MeasureTheory.integral_add (hi_m1.const_mul (2 * a + (m : ℝ) * a))
      (hi_m.const_mul (2 * a * α + b + (m : ℝ) * (2 * a * α + b)))
    have h123 := MeasureTheory.integral_add ((hi_m1.const_mul (2 * a + (m : ℝ) * a)).add
      (hi_m.const_mul (2 * a * α + b + (m : ℝ) * (2 * a * α + b))))
      (hi_m0.const_mul ((m : ℝ) * (a * α ^ 2 + b * α + c)))
    simp only [Pi.add_apply] at h12 h123
    rw [hfn, h123, h12, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]; rfl
  rw [hlinL, hlinR, hbal] at hibp; push_cast; linear_combination -hibp

/-- Second central moment `η_2 = h(α₁) / (n - 3 a)`
(`arXiv:2512.07870`, Section 2bis, Lemma 5). -/
theorem centralMomentH_two (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n k : ℕ} (hn : H.minOrder ≤ n) (hk : H.validIndex n k)
    (hm : H.momentAdmissible n 2) (hna2 : (n : ℝ) - 2 * a ≠ 0) (hna3 : (n : ℝ) - 3 * a ≠ 0) :
    centralMomentH H n k 2 =
      (a * initialMomentH H n k ^ 2 + b * initialMomentH H n k + c) / ((n : ℝ) - 3 * a) := by
  have hrec := centralMomentH_succ H hcov hn hk hm hna2
  rw [centralMomentH_one H hn hk, centralMomentH_zero H hn hk] at hrec
  norm_num at hrec; rw [eq_div_iff hna3]; linarith

/-- Definitional unfolding of `initialMomentH`. -/
theorem initialMomentH_def (H : StatisticalStructureH) (n k : ℕ) :
    initialMomentH H n k = ∫ t, t * H.density n k t := by
  rw [initialMomentH]

/-- Definitional unfolding of `centralMomentH`. -/
theorem centralMomentH_def (H : StatisticalStructureH) (n k m : ℕ) :
    centralMomentH H n k m = ∫ t, (t - initialMomentH H n k) ^ m * H.density n k t := by
  rw [centralMomentH]

/-- Integrability of `H.density n k` on `ℝ`. -/
theorem StatisticalStructureH.integrable_density (H : StatisticalStructureH) {n k : ℕ}
    (hn : H.minOrder ≤ n) (hk : H.validIndex n k) :
    MeasureTheory.Integrable (fun t ↦ H.density n k t) :=
  Papers.arxiv_2512_07870.integrable_density H hn hk

/-- Integrability of `t * H.density n k t` on `ℝ`. -/
theorem StatisticalStructureH.integrable_mul_density (H : StatisticalStructureH) {n k : ℕ}
    (hn : H.minOrder ≤ n) (hk : H.validIndex n k) :
    MeasureTheory.Integrable (fun t ↦ t * H.density n k t) :=
  Papers.arxiv_2512_07870.integrable_mul_density H hn hk

/-- Integrability of `(t - z) ^ m * H.density n k t` on `ℝ` for any center `z : ℝ`. -/
theorem StatisticalStructureH.integrable_sub_pow_mul_density (H : StatisticalStructureH)
    {n k m : ℕ} (hn : H.minOrder ≤ n) (hk : H.validIndex n k)
    (hm : H.momentAdmissible n m) (z : ℝ) :
    MeasureTheory.Integrable (fun t ↦ (t - z) ^ m * H.density n k t) := by
  have hfn : (fun t ↦ (t - z) ^ m * H.density n k t) =
      fun t ↦ ∑ j ∈ Finset.range (m + 1),
        ((-z) ^ (m - j) * (Nat.choose m j : ℝ)) * (t ^ j * H.density n k t) := by
    ext t; rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfn]; exact integrable_sum_range_H m _ fun j hj ↦
    (H.integrable_pow_mul_density hn hk (H.momentAdmissible_anti hj hm)).const_mul _

/-- Integrability of `P.eval t * H.density n k t` on `ℝ` when `P.natDegree` is moment-admissible. -/
theorem StatisticalStructureH.integrable_poly_mul_density (H : StatisticalStructureH)
    {n k : ℕ} (hn : H.minOrder ≤ n) (hk : H.validIndex n k) (P : Polynomial ℝ)
    (hP : H.momentAdmissible n P.natDegree) :
    MeasureTheory.Integrable (fun t ↦ P.eval t * H.density n k t) := by
  have hfn : (fun t ↦ P.eval t * H.density n k t) =
      fun t ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
        P.coeff i * (t ^ i * H.density n k t) := by
    ext t; rw [P.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfn]; exact integrable_sum_range_H P.natDegree _ fun i hi ↦
    (H.integrable_pow_mul_density hn hk (H.momentAdmissible_anti hi hP)).const_mul _

/-- Lemma 5 verbatim recurrence eq. `(6)` (`matstud__6_.tex:355`) for `1 ≤ m`. -/
theorem centralMomentH_succ_eq6 (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n k m : ℕ} (hn : H.minOrder ≤ n) (hk : H.validIndex n k)
    (hm1 : 1 ≤ m) (hm : H.momentAdmissible n m) (hna2 : (n : ℝ) - 2 * a ≠ 0)
    (hnam : (n : ℝ) - a * ((m : ℝ) + 1) ≠ 0) :
    centralMomentH H n k m =
      (((m : ℝ) * (2 * a * initialMomentH H n k + b) - ((n : ℝ) * initialMomentH H n k - k)) *
        centralMomentH H n k (m - 1) +
        ((m : ℝ) - 1) * (a * initialMomentH H n k ^ 2 + b * initialMomentH H n k + c) *
        centralMomentH H n k (m - 2)) / ((n : ℝ) - a * ((m : ℝ) + 1)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hrec := centralMomentH_succ H hcov hn hk hm hna2
  have hα := initialMomentH_eq H hcov hn hk hna2
  have hbal : (n : ℝ) * initialMomentH H n k - (k : ℝ) = 2 * a * initialMomentH H n k + b := by
    rw [hα]; field_simp [hna2]; ring
  rw [eq_div_iff hnam, mul_comm _ ((n : ℝ) - a * _)]
  simp only [Nat.add_sub_cancel, show m' + 1 - 2 = m' - 1 by omega]
  push_cast
  calc ((n : ℝ) - a * (((m' : ℝ) + 1) + 1)) * centralMomentH H n k (m' + 1)
      = ((n : ℝ) - ((m' + 2 : ℕ) : ℝ) * a) * centralMomentH H n k (m' + 1) := by
          push_cast; ring
    _ = (m' : ℝ) * ((2 * a * initialMomentH H n k + b) * centralMomentH H n k m' +
          (a * initialMomentH H n k ^ 2 + b * initialMomentH H n k + c) *
            centralMomentH H n k (m' - 1)) := by exact_mod_cast hrec
    _ = (((m' : ℝ) + 1) * (2 * a * initialMomentH H n k + b) -
            ((n : ℝ) * initialMomentH H n k - (k : ℝ))) * centralMomentH H n k m' +
          (((m' : ℝ) + 1) - 1) * (a * initialMomentH H n k ^ 2 + b * initialMomentH H n k + c) *
            centralMomentH H n k (m' - 1) := by rw [hbal]; ring

/-- Expanded second central moment `ν₂ = (k + b)(a k + b n - a b) / ((n - 2a)^2 (n - 3a)) +
c / (n - 3a)` (`matstud__6_.tex:376`). -/
theorem centralMomentH_two_expanded (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n k : ℕ} (hn : H.minOrder ≤ n) (hk : H.validIndex n k)
    (hm : H.momentAdmissible n 2) (hna2 : (n : ℝ) - 2 * a ≠ 0) (hna3 : (n : ℝ) - 3 * a ≠ 0) :
    centralMomentH H n k 2 =
      ((k : ℝ) + b) * (a * (k : ℝ) + b * (n : ℝ) - a * b) /
        (((n : ℝ) - 2 * a) ^ 2 * ((n : ℝ) - 3 * a)) + c / ((n : ℝ) - 3 * a) := by
  rw [centralMomentH_two H hcov hn hk hm hna2 hna3, initialMomentH_eq H hcov hn hk hna2]
  field_simp [hna2, hna3]; ring

end

end Papers.arxiv_2512_07870
