module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Li, Le Zhang, "Enhanced dissipation and
   Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross
   section", arXiv:2510.13097 (v1), https://arxiv.org/abs/2510.13097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13097.ShearOperator
public import Papers.arxiv_2510_13097.UnboundedLevelSet

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.Dilation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Enhanced Dissipation, Taylor Dispersion, and Taylor–Couette Sharpness

This module formalizes the one-dimensional pseudospectral resolvent bounds, contraction semigroup
decay estimates, compact-interval product-factor bounds, exterior Taylor–Couette zero-gap
sharpness, and concrete Couette and cubic shear specializations of `arXiv:2510.13097v1` under
standard Lean axioms:

1. Lower bounds on the Gallagher–Gallay–Nier pseudospectral abscissa `Ψ(H_{ν,k})` on unbounded
   one-dimensional cross-sections `ℝ`, `(-∞, L₁)`, and `(L₂, ∞)` with rate `dissipationRate m ν k`,
   together with operator-norm, `L²(Ω)` orbit, and full horizontal Fourier mode decay estimates.
2. Analogous pseudospectral and semigroup decay bounds on bounded intervals `(L₃, L₄)` (`L₃ < L₄`),
   yielding the unified admissible 1D product-factor decay theorem
   `exists_decay_shearSemigroup_factor1D`.
3. Vanishing of the pseudospectral abscissa `Ψ(H_{ν,k}) = 0` for the exterior Taylor–Couette flow
   `v(y) = 1 / y²` on `(1, ∞)` for every `ν > 0` and `k ∈ ℝ`, demonstrating necessity of
   `IsNondegenerateAtInfinity` for a positive pseudospectral gap.
4. Concrete intended-domain specializations on `ℝ` for linear Couette flow `v(y) = y` (`m = 1`,
   high-frequency rate `ν^{1/3} |k|^{2/3}`) and cubic shear flow `v(y) = y³` (`m = 3`,
   high-frequency rate `ν^{3/5} |k|^{2/5}`).

## Main declarations

* `Papers.arxiv_2510_13097.HasNonvanishingDerivUpTo.continuousOn`
* `Papers.arxiv_2510_13097.exists_pseudospectralAbscissa_unbounded1D_ge`
* `Papers.arxiv_2510_13097.exists_decay_shearSemigroup_unbounded1D_opNorm`
* `Papers.arxiv_2510_13097.exists_decay_shearSemigroup_unbounded1D`
* `Papers.arxiv_2510_13097.exists_decay_fullModeShearSemigroup_unbounded1D`
* `Papers.arxiv_2510_13097.exists_pseudospectralAbscissa_Ioo_ge`
* `Papers.arxiv_2510_13097.exists_decay_shearSemigroup_Ioo`
* `Papers.arxiv_2510_13097.exists_pseudospectralAbscissa_factor1D_ge`
* `Papers.arxiv_2510_13097.exists_decay_shearSemigroup_factor1D`
* `Papers.arxiv_2510_13097.pseudospectralAbscissa_taylorCouette_eq_zero`
* `Papers.arxiv_2510_13097.not_exists_pos_pseudospectralAbscissa_taylorCouette`
* `Papers.arxiv_2510_13097.exists_decay_shearSemigroup_couette`
* `Papers.arxiv_2510_13097.exists_decay_shearSemigroup_cubicShearProfile`

## Source correspondence

* `arXiv:2510.13097v1`, Section 1:
  - Proposition 1.4 (`\label{Enhanced dissipation1d}`, `lines 454–602`):
    `exists_pseudospectralAbscissa_unbounded1D_ge`.
  - Theorem 1.1 (`\label{thm:main1}`, `lines 298–326`) and horizontal Fourier mode reduction
    (`\eqref{eq:feq2}`–`\eqref{eq:geq}`):
    `exists_decay_shearSemigroup_unbounded1D_opNorm`, `exists_decay_shearSemigroup_unbounded1D`,
    `exists_decay_fullModeShearSemigroup_unbounded1D`.
  - Exterior Taylor–Couette discussion (`lines 331`, `610–615`):
    `pseudospectralAbscissa_taylorCouette_eq_zero`,
    `not_exists_pos_pseudospectralAbscissa_taylorCouette`.
  - Couette and cubic shear examples (`lines 499`, `301–325`):
    `exists_decay_shearSemigroup_couette`, `exists_decay_shearSemigroup_cubicShearProfile`.
* `arXiv:2510.13097v1`, Section 4 (`lines 2181–2185`):
  - Bounded-interval and unified 1D factor decay:
    `exists_pseudospectralAbscissa_Ioo_ge`, `exists_decay_shearSemigroup_Ioo`,
    `exists_pseudospectralAbscissa_factor1D_ge`, `exists_decay_shearSemigroup_factor1D`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_13097

open Filter MagneticSchrodinger MagneticSchrodinger.ComplexW12 MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Resolvent coercivity, pseudospectral gap, and unbounded 1D decay -/

/-- Continuity of a velocity profile satisfying `HasNonvanishingDerivUpTo`. -/
theorem HasNonvanishingDerivUpTo.continuousOn {m : ℕ} {v : ℝ → ℝ} {s : Set ℝ}
    (hv : HasNonvanishingDerivUpTo m v s) : ContinuousOn v s :=
  ((hasNonvanishingDerivUpTo_iff m v s).mp hv).2.1.continuousOn

private lemma nontrivial_l2_of_nonempty {Ω : Opens ℝ} (hΩ : (Ω : Set ℝ).Nonempty) :
    Nontrivial (Lp ℂ 2 (volume.restrict (Ω : Set ℝ))) := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) hΩ
  refine ⟨⟨toLp (ofRealW1p (w : W1p volume Ω 2)), 0, fun h0 ↦ hw ?_⟩⟩
  have hsq : ‖toLp (ofRealW1p (w : W1p volume Ω 2))‖ ^ 2 = 0 := by
    rw [h0, norm_zero, zero_pow two_ne_zero]
  rw [norm_toLp_sq, re_ofRealW1p, im_ofRealW1p] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by linarith [sq_nonneg ‖W1p.value (0 : W1p volume Ω 2)‖]) (sq_nonneg _)))

private lemma linearPMap_apply_of_eq {X : Type*} [AddCommGroup X] [Module ℂ X]
    {A B : X →ₗ.[ℂ] X} (h : A = B) (v : X) (hv : v ∈ A.domain) :
    A ⟨v, hv⟩ = B ⟨v, h ▸ hv⟩ := by
  subst h; rfl

private lemma le_pseudospectralAbscissa_shearNeumannOperator {Ω : Opens ℝ}
    (hΩ_ne : (Ω : Set ℝ).Nonempty) {ν : ℝ} (hν : 0 < ν) (k : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set ℝ))) {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ (ω : ℝ) (u : (shearNeumannOperator Ω ν k hv).domain),
      c * ‖u.1‖ ≤ ‖shearNeumannOperator Ω ν k hv u - ((ω : ℂ) * Complex.I) • u.1‖) :
    c ≤ (shearNeumannOperator Ω ν k hv).pseudospectralAbscissa := by
  have _ : Nontrivial (Lp ℂ 2 (volume.restrict (Ω : Set ℝ))) := nontrivial_l2_of_nonempty hΩ_ne
  let S := shearSemigroup Ω hν k hv
  have hS := shearSemigroup_isComplexLinear Ω hν k hv
  have hgen := shearSemigroup_complexGenerator Ω hν k hv
  rw [← LinearPMap.pseudospectralAbscissa_neg, ← hgen]
  refine S.le_pseudospectralAbscissa_of_forall_norm_le hS hc fun ω x ↦ ?_
  have hxH : x.1 ∈ (shearNeumannOperator Ω ν k hv).domain := by
    have hx' : x.1 ∈ (-shearNeumannOperator Ω ν k hv).domain := hgen ▸ x.2
    exact hx'
  let u : (shearNeumannOperator Ω ν k hv).domain := ⟨x.1, hxH⟩
  have hAx : S.toStronglyContinuousSemigroup.complexGenerator hS x =
      -shearNeumannOperator Ω ν k hv u := by
    rw [show x = ⟨x.1, x.2⟩ from rfl, linearPMap_apply_of_eq hgen x.1 x.2]; rfl
  have heq : ((ω : ℂ) * Complex.I) • x.1 - S.toStronglyContinuousSemigroup.complexGenerator hS x =
      shearNeumannOperator Ω ν k hv u - (((-ω : ℝ) : ℂ) * Complex.I) • u.1 := by
    rw [hAx, Complex.ofReal_neg, neg_mul, neg_smul]; abel
  rw [heq]; exact hcoer (-ω) u

private lemma rpow_ratio_pow_add_two (m : ℕ) {ν k : ℝ} (hν : 0 < ν) (hk : 0 < |k|) :
    |k| * ((ν / |k|) ^ ((1 : ℝ) / ((m : ℝ) + 2))) ^ (m + 2) = ν := by
  have hden : (m : ℝ) + 2 ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_ofNat,
    one_div_mul_cancel hden, Real.rpow_one, mul_div_cancel₀ ν hk.ne']

private lemma mul_rpow_ratio_pow_eq_dissipationRate (m : ℕ) {ν k : ℝ} (hν : 0 < ν)
    (hνk : ν ≤ |k|) :
    |k| * ((ν / |k|) ^ ((1 : ℝ) / ((m : ℝ) + 2))) ^ m = dissipationRate m ν k := by
  have hk : 0 < |k| := lt_of_lt_of_le hν hνk
  have hden : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hk_split : |k| = |k| ^ ((m : ℝ) / ((m : ℝ) + 2)) * |k| ^ ((2 : ℝ) / ((m : ℝ) + 2)) := by
    rw [← Real.rpow_add hk, show (m : ℝ) / ((m : ℝ) + 2) + 2 / ((m : ℝ) + 2) = 1 by
      field_simp [hden.ne'], Real.rpow_one]
  have hk_ne : |k| ^ ((m : ℝ) / ((m : ℝ) + 2)) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  calc |k| * ((ν / |k|) ^ ((1 : ℝ) / ((m : ℝ) + 2))) ^ m
      = (|k| ^ ((m : ℝ) / ((m : ℝ) + 2)) * |k| ^ ((2 : ℝ) / ((m : ℝ) + 2))) *
          (ν ^ ((m : ℝ) / ((m : ℝ) + 2)) / |k| ^ ((m : ℝ) / ((m : ℝ) + 2))) := by
        rw [← hk_split, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_eq_div, Real.div_rpow hν.le hk.le]
    _ = dissipationRate m ν k := by
        rw [dissipationRate_of_le m hνk]; field_simp [hk_ne]

private lemma setIntegral_compl_add_self_norm_sq {Ω : Opens ℝ}
    (u : Lp ℂ 2 (volume.restrict (Ω : Set ℝ))) {S : Set ℝ} (hSm : MeasurableSet S)
    (hSΩ : S ⊆ (Ω : Set ℝ)) :
    ‖u‖ ^ 2 = (∫ y in (Ω : Set ℝ) \ S, ‖u y‖ ^ 2) + ∫ y in S, ‖u y‖ ^ 2 := by
  have hint : IntegrableOn (fun y ↦ ‖u y‖ ^ 2) (Ω : Set ℝ) volume :=
    (Lp.memLp u).norm.integrable_sq
  have hunion : (∫ y in ((Ω : Set ℝ) \ S) ∪ S, ‖u y‖ ^ 2) =
      (∫ y in (Ω : Set ℝ) \ S, ‖u y‖ ^ 2) + ∫ y in S, ‖u y‖ ^ 2 :=
    setIntegral_union disjoint_sdiff_self_left hSm
      (hint.mono_set sdiff_subset) (hint.mono_set hSΩ)
  rw [sdiff_union_of_subset hSΩ] at hunion
  exact (Lp.integral_norm_sq_eq_norm_sq u).symm.trans hunion

private lemma high_freq_rhs_eq (m : ℕ) {α C_m δ₁ k r : ℝ} (hα : α ≠ 0) (hδ₁ : δ₁ ≠ 0)
    (hk : k ≠ 0) (hr : r ≠ 0) :
    (1 / (k * (δ₁ * r) ^ m) +
      (1 / α) * ((k * r ^ (m + 2)) / (k ^ 2 * (δ₁ * r) ^ (2 * m + 2)) +
        4 * C_m ^ 2 * (δ₁ * r) ^ 2 / (k * r ^ (m + 2)))) * (k * r ^ m) =
    1 / δ₁ ^ m + (1 / α) * (1 / δ₁ ^ (2 * m + 2) + 4 * C_m ^ 2 * δ₁ ^ 2) := by
  rw [mul_pow, mul_pow, mul_pow]
  field_simp [hα, hδ₁, hk, hr]
  have hp1 : r ^ (m + 2) * r ^ m = r ^ (2 * m + 2) := by rw [← pow_add]; congr 1; omega
  have hp2 : r ^ 2 * r ^ m = r ^ (m + 2) := by rw [← pow_add]; congr 1; omega
  linear_combination
    (δ₁ ^ m * 4 * C_m ^ 2 * δ₁ ^ (2 * m + 2) * δ₁ ^ 2 * r ^ (2 * m + 2)) * hp2 -
      (δ₁ ^ m * r ^ (m + 2)) * hp1

private lemma coercive_of_interior_split {m : ℕ} {Ω : Opens ℝ}
    (hΩ_conv : Convex ℝ (Ω : Set ℝ)) {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (closure (Ω : Set ℝ))) {α C_m δ₁ : ℝ}
    (hα : 0 < α) (hCm : 0 < C_m) (hδ₁ : 0 < δ₁)
    (hsplit : ∀ ⦃ν k : ℝ⦄, 0 < ν → k ≠ 0 → ∀ (lam : ℝ) ⦃δ : ℝ⦄, δ ∈ Set.Ioc 0 δ₁ →
      ∀ (u : (shearNeumannOperator Ω ν k hv_cont).domain) {g : ComplexW12 volume Ω},
        toLp g = u.1 →
        α * ‖u.1‖ ^ 2 ≤
          (∫ y in (Ω : Set ℝ) \ thickenedLevelSet (Ω : Set ℝ) v m lam δ, ‖u.1 y‖ ^ 2) +
            2 * C_m * δ * complexGradNorm g * ‖u.1‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃ν k : ℝ⦄, 0 < ν → k ≠ 0 → ∀ (ω : ℝ)
      (u : (shearNeumannOperator Ω ν k hv_cont).domain),
      (C * dissipationRate m ν k) * ‖u.1‖ ≤
        ‖shearNeumannOperator Ω ν k hv_cont u - ((ω : ℂ) * Complex.I) • u.1‖ := by
  let M₀ : ℝ := 1 / δ₁ ^ m + (1 / α) * (1 / δ₁ ^ (2 * m + 2) + 4 * C_m ^ 2 * δ₁ ^ 2)
  have hM₀ : 0 < M₀ := by positivity
  refine ⟨α / (2 * M₀), by positivity, fun ν k hν hk ω u ↦ ?_⟩
  set W := shearNeumannOperator Ω ν k hv_cont u - ((ω : ℂ) * Complex.I) • u.1
  rcases (norm_nonneg u.1).eq_or_lt with hu0 | hu_pos
  · rw [← hu0, mul_zero]; exact norm_nonneg _
  obtain ⟨g, hg⟩ := exists_complexW12_of_mem_shearNeumannOperator_domain u.2
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  let lam : ℝ := ω / k
  have hklam : k * lam = ω := mul_div_cancel₀ ω hk
  have hstep : ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δ₁ →
      (α / 2) * ‖u.1‖ ≤ (1 / (|k| * δ ^ m) +
        (1 / α) * (ν / (|k| ^ 2 * δ ^ (2 * m + 2)) + 4 * C_m ^ 2 * δ ^ 2 / ν)) * ‖W‖ := by
    intro δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have h1 := hsplit hν hk lam hδ u hg
    have h2 := setIntegral_compl_thickenedLevelSet_norm_sq_le hΩ_conv hν hk hv_cont m lam
      hδ_pos u hg
    rw [hklam] at h2
    have hgrad_sqrt : Real.sqrt ν * complexGradNorm g ≤ Real.sqrt ‖W‖ * Real.sqrt ‖u.1‖ := by
      have hs := Real.sqrt_le_sqrt (nu_mul_complexGradNorm_sq_le_shifted hv_cont ω u hg)
      rwa [Real.sqrt_mul hν.le, Real.sqrt_sq (complexGradNorm_nonneg g),
        Real.sqrt_mul (norm_nonneg W)] at hs
    have hsqrt_ν : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
    have h3 : 2 * C_m * δ * complexGradNorm g * ‖u.1‖ ≤
        (2 * C_m * δ / Real.sqrt ν) * (Real.sqrt ‖W‖ * Real.sqrt ‖u.1‖) * ‖u.1‖ := by
      have hcg : complexGradNorm g ≤ (1 / Real.sqrt ν) * (Real.sqrt ‖W‖ * Real.sqrt ‖u.1‖) := by
        rw [one_div_mul_eq_div, le_div_iff₀' hsqrt_ν]; exact hgrad_sqrt
      calc 2 * C_m * δ * complexGradNorm g * ‖u.1‖
          ≤ 2 * C_m * δ * ((1 / Real.sqrt ν) * (Real.sqrt ‖W‖ * Real.sqrt ‖u.1‖)) * ‖u.1‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcg (by positivity)) hu_pos.le
        _ = (2 * C_m * δ / Real.sqrt ν) * (Real.sqrt ‖W‖ * Real.sqrt ‖u.1‖) * ‖u.1‖ := by ring
    let A₁ : ℝ := 1 / (|k| * δ ^ m)
    let p : ℝ := Real.sqrt ν / (|k| * δ ^ (m + 1))
    let q : ℝ := 2 * C_m * δ / Real.sqrt ν
    have hcomb_mul : (α * ‖u.1‖) * ‖u.1‖ ≤
        (A₁ * ‖W‖ + (p + q) * (Real.sqrt ‖W‖ * Real.sqrt ‖u.1‖)) * ‖u.1‖ := by
      have hA₁ : |k|⁻¹ / δ ^ m = A₁ := by dsimp [A₁]; ring
      rw [hA₁] at h2
      linarith [h1.trans (add_le_add h2 h3)]
    have hcomb : α * ‖u.1‖ ≤ A₁ * ‖W‖ + (p + q) * (Real.sqrt ‖W‖ * Real.sqrt ‖u.1‖) :=
      le_of_mul_le_mul_right hcomb_mul hu_pos
    have hyoung : (p + q) * (Real.sqrt ‖W‖ * Real.sqrt ‖u.1‖) ≤
        (α / 2) * ‖u.1‖ + ((p + q) ^ 2 / (2 * α)) * ‖W‖ := by
      have hsq_u : Real.sqrt ‖u.1‖ ^ 2 = ‖u.1‖ := Real.sq_sqrt hu_pos.le
      have hsq_W : Real.sqrt ‖W‖ ^ 2 = ‖W‖ := Real.sq_sqrt (norm_nonneg W)
      refine sub_nonneg.mp ?_
      have hrew : (α / 2) * ‖u.1‖ + ((p + q) ^ 2 / (2 * α)) * ‖W‖ -
          (p + q) * (Real.sqrt ‖W‖ * Real.sqrt ‖u.1‖) =
          (α * Real.sqrt ‖u.1‖ - (p + q) * Real.sqrt ‖W‖) ^ 2 / (2 * α) := by
        rw [sub_sq, mul_pow, mul_pow, hsq_u, hsq_W]
        field_simp [hα.ne']; ring
      rw [hrew]; positivity
    have hpq_sq : (p + q) ^ 2 / (2 * α) ≤
        (1 / α) * (ν / (|k| ^ 2 * δ ^ (2 * m + 2)) + 4 * C_m ^ 2 * δ ^ 2 / ν) := by
      have h2pq : (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by nlinarith [sq_nonneg (p - q)]
      have hp2 : p ^ 2 = ν / (|k| ^ 2 * δ ^ (2 * m + 2)) := by
        dsimp only [p]
        rw [div_pow, Real.sq_sqrt hν.le, mul_pow, ← pow_mul,
          show (m + 1) * 2 = 2 * m + 2 by omega]
      have hq2 : q ^ 2 = 4 * C_m ^ 2 * δ ^ 2 / ν := by
        dsimp only [q]
        rw [div_pow, Real.sq_sqrt hν.le]; ring
      calc (p + q) ^ 2 / (2 * α)
          ≤ (2 * p ^ 2 + 2 * q ^ 2) / (2 * α) := div_le_div_of_nonneg_right h2pq (by positivity)
        _ = (1 / α) * (p ^ 2 + q ^ 2) := by field_simp [hα.ne']
        _ = (1 / α) * (ν / (|k| ^ 2 * δ ^ (2 * m + 2)) + 4 * C_m ^ 2 * δ ^ 2 / ν) := by
            rw [hp2, hq2]
    have hmul_W := mul_le_mul_of_nonneg_right hpq_sq (norm_nonneg W)
    dsimp only [A₁] at hcomb
    linarith
  have hK_bound : ∃ δ ∈ Set.Ioc 0 δ₁,
      (1 / (|k| * δ ^ m) +
        (1 / α) * (ν / (|k| ^ 2 * δ ^ (2 * m + 2)) + 4 * C_m ^ 2 * δ ^ 2 / ν)) *
          dissipationRate m ν k ≤ M₀ := by
    rcases le_or_gt ν |k| with hνk | hkν
    · let r : ℝ := (ν / |k|) ^ ((1 : ℝ) / ((m : ℝ) + 2))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hν hk_pos) _
      have hr_le : r ≤ 1 :=
        Real.rpow_le_one (by positivity) ((div_le_one hk_pos).mpr hνk) (by positivity)
      refine ⟨δ₁ * r, ⟨mul_pos hδ₁ hr_pos, mul_le_of_le_one_right hδ₁.le hr_le⟩, ?_⟩
      have hν_eq : |k| * r ^ (m + 2) = ν := rpow_ratio_pow_add_two m hν hk_pos
      have hlam_eq : |k| * r ^ m = dissipationRate m ν k :=
        mul_rpow_ratio_pow_eq_dissipationRate m hν hνk
      rw [← hlam_eq, ← hν_eq]
      exact (high_freq_rhs_eq m hα.ne' hδ₁.ne' hk_pos.ne' hr_pos.ne').le
    · refine ⟨δ₁, ⟨hδ₁, le_rfl⟩, ?_⟩
      rw [dissipationRate_of_ge m hν hkν.le, ← sq_abs k]
      have hθ : |k| / ν ≤ 1 := (div_le_one hν).mpr hkν.le
      have hθ2 : (|k| / ν) ^ 2 ≤ 1 := by nlinarith [div_nonneg hk_pos.le hν.le]
      have ht1 : (1 / (|k| * δ₁ ^ m)) * (|k| ^ 2 / ν) ≤ 1 / δ₁ ^ m := by
        rw [show (1 / (|k| * δ₁ ^ m)) * (|k| ^ 2 / ν) = (|k| / ν) * (1 / δ₁ ^ m) by
          field_simp [hk_pos.ne', hν.ne', hδ₁.ne']]
        exact mul_le_of_le_one_left (by positivity) hθ
      have ht2 : (ν / (|k| ^ 2 * δ₁ ^ (2 * m + 2))) * (|k| ^ 2 / ν) = 1 / δ₁ ^ (2 * m + 2) := by
        field_simp [hk_pos.ne', hν.ne', hδ₁.ne']
      have ht3 : (4 * C_m ^ 2 * δ₁ ^ 2 / ν) * (|k| ^ 2 / ν) ≤ 4 * C_m ^ 2 * δ₁ ^ 2 := by
        rw [show (4 * C_m ^ 2 * δ₁ ^ 2 / ν) * (|k| ^ 2 / ν) =
          (4 * C_m ^ 2 * δ₁ ^ 2) * (|k| / ν) ^ 2 by field_simp [hν.ne']]
        exact mul_le_of_le_one_right (by positivity) hθ2
      dsimp only [M₀]
      have hdist : (1 / (|k| * δ₁ ^ m) +
          (1 / α) * (ν / (|k| ^ 2 * δ₁ ^ (2 * m + 2)) + 4 * C_m ^ 2 * δ₁ ^ 2 / ν)) *
            (|k| ^ 2 / ν) =
          (1 / (|k| * δ₁ ^ m)) * (|k| ^ 2 / ν) +
            (1 / α) * ((ν / (|k| ^ 2 * δ₁ ^ (2 * m + 2))) * (|k| ^ 2 / ν) +
              (4 * C_m ^ 2 * δ₁ ^ 2 / ν) * (|k| ^ 2 / ν)) := by ring
      rw [hdist, ht2]
      exact add_le_add ht1 (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht3) (by positivity))
  obtain ⟨δ, hδ, hK_le⟩ := hK_bound
  have hlam_pos : 0 < dissipationRate m ν k := dissipationRate_pos m hν hk
  have hmul1 := mul_le_mul_of_nonneg_left (hstep hδ) hlam_pos.le
  have hmul2 : dissipationRate m ν k * ((1 / (|k| * δ ^ m) +
      (1 / α) * (ν / (|k| ^ 2 * δ ^ (2 * m + 2)) + 4 * C_m ^ 2 * δ ^ 2 / ν)) * ‖W‖) ≤
      M₀ * ‖W‖ := by
    rw [← mul_assoc, mul_comm (dissipationRate m ν k)]
    exact mul_le_mul_of_nonneg_right hK_le (norm_nonneg W)
  have hfin := hmul1.trans hmul2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- Lower bound on the pseudospectral abscissa of the one-dimensional Neumann shear operator on
an unbounded cross-section `Ω ∈ {ℝ, (-∞, L₁), (L₂, ∞)}` under `m`-th order non-simultaneous
derivative vanishing and non-degeneracy at infinity. -/
theorem exists_pseudospectralAbscissa_unbounded1D_ge {m : ℕ} {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Ω : Set ℝ)))
    (hinf : IsNondegenerateAtInfinity v Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃ν k : ℝ⦄, 0 < ν → k ≠ 0 →
      C * dissipationRate m ν k ≤
        (shearNeumannOperator Ω ν k hv.continuousOn).pseudospectralAbscissa := by
  obtain ⟨C_m, δ₀, hCm, hδ₀, hvol⟩ := exists_measure_thickenedLevelSet_unbounded_le hΩ hv hinf
  obtain ⟨C, hC, hcoer⟩ := coercive_of_interior_split (m := m) hΩ.convex hv.continuousOn
    one_pos hCm hδ₀.1 fun ν k _ _ lam δ hδ u g hg ↦ by
      let S := thickenedLevelSet (Ω : Set ℝ) v m lam δ
      have hS_open : IsOpen S := by
        rw [show S = _ from thickenedLevelSet_eq_inter_thickening _ _ _ _ _]
        exact Ω.isOpen.inter Metric.isOpen_thickening
      have hS_sub : S ⊆ (Ω : Set ℝ) := by
        rw [show S = _ from thickenedLevelSet_eq_inter_thickening _ _ _ _ _]
        exact Set.inter_subset_left
      have hS_vol : volume S ≤ ENNReal.ofReal (C_m * δ) := hvol δ hδ lam
      have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS_vol
      have hS_real : (volume S).toReal ≤ C_m * δ :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCm.le hδ.1.le) hS_vol
      have hin := setIntegral_norm_toLp_sq_le_of_isUnboundedCrossSection1D hΩ g
        hS_open.measurableSet hS_sub hS_fin
      rw [hg] at hin
      have hcg_nn := complexGradNorm_nonneg g
      have hin' : ∫ y in S, ‖u.1 y‖ ^ 2 ≤ 2 * C_m * δ * complexGradNorm g * ‖u.1‖ := by
        calc ∫ y in S, ‖u.1 y‖ ^ 2
            ≤ 2 * (volume S).toReal * complexGradNorm g * ‖u.1‖ := hin
          _ ≤ 2 * (C_m * δ) * complexGradNorm g * ‖u.1‖ := by gcongr
          _ = 2 * C_m * δ * complexGradNorm g * ‖u.1‖ := by ring
      rw [one_mul, setIntegral_compl_add_self_norm_sq u.1 hS_open.measurableSet hS_sub]
      exact add_le_add le_rfl hin'
  exact ⟨C, hC, fun ν k hν hk ↦ le_pseudospectralAbscissa_shearNeumannOperator hΩ.nonempty hν k
    hv.continuousOn (mul_pos hC (dissipationRate_pos m hν hk)) (hcoer hν hk)⟩

private lemma opNorm_shearSemigroup_le_of_pseudospectralAbscissa_ge {m : ℕ} {Ω : Opens ℝ}
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (closure (Ω : Set ℝ))) {c : ℝ}
    (hψ : ∀ ⦃ν k : ℝ⦄, 0 < ν → k ≠ 0 →
      c * dissipationRate m ν k ≤ (shearNeumannOperator Ω ν k hv_cont).pseudospectralAbscissa)
    {ν k : ℝ} (hν : 0 < ν) (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖(shearSemigroup Ω hν k hv_cont).toStronglyContinuousSemigroup.realOperator t‖ ≤
      Real.exp (Real.pi / 2) * Real.exp (-c * dissipationRate m ν k * t) := by
  refine (norm_shearSemigroup_realOperator_le_exp_pseudospectralAbscissa Ω hν k hv_cont ht).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [hψ hν hk])

/-- Operator-norm enhanced-dissipation and Taylor-dispersion decay estimate for the one-dimensional
Neumann shear semigroup on an unbounded cross-section `Ω ∈ {ℝ, (-∞, L₁), (L₂, ∞)}`. -/
theorem exists_decay_shearSemigroup_unbounded1D_opNorm {m : ℕ} {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Ω : Set ℝ)))
    (hinf : IsNondegenerateAtInfinity v Ω) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 → ∀ ⦃t : ℝ⦄, 0 ≤ t →
        ‖(shearSemigroup Ω hν k hv.continuousOn).toStronglyContinuousSemigroup.realOperator t‖ ≤
          C * Real.exp (-c * dissipationRate m ν k * t) := by
  obtain ⟨c, hc, hψ⟩ := exists_pseudospectralAbscissa_unbounded1D_ge hΩ hv hinf
  exact ⟨Real.exp (Real.pi / 2), c, Real.exp_pos _, hc, fun _ _ hν hk _ ht ↦
    opNorm_shearSemigroup_le_of_pseudospectralAbscissa_ge hv.continuousOn hψ hν hk ht⟩

/-- Quantitative `L²(Ω)` enhanced-dissipation and Taylor-dispersion decay for solutions of the
one-dimensional Neumann shear equation on an unbounded cross-section `Ω ∈ {ℝ, (-∞, L₁), (L₂, ∞)}`
under `m`-th order derivative non-degeneracy and non-degeneracy at infinity. -/
theorem exists_decay_shearSemigroup_unbounded1D {m : ℕ} {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Ω : Set ℝ)))
    (hinf : IsNondegenerateAtInfinity v Ω) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
      ∀ (g₀ : Lp ℂ 2 (volume.restrict (Ω : Set ℝ))) ⦃t : ℝ⦄, 0 ≤ t →
        ‖(shearSemigroup Ω hν k hv.continuousOn).toStronglyContinuousSemigroup.realOperator
            t g₀‖ ≤
          C * Real.exp (-c * dissipationRate m ν k * t) * ‖g₀‖ := by
  obtain ⟨C, c, hC, hc, hop⟩ := exists_decay_shearSemigroup_unbounded1D_opNorm hΩ hv hinf
  refine ⟨C, c, hC, hc, fun ν k hν hk g₀ t ht ↦ ?_⟩
  exact (((shearSemigroup Ω hν k hv.continuousOn
    ).toStronglyContinuousSemigroup.realOperator t).le_opNorm g₀).trans
      (mul_le_mul_of_nonneg_right (hop hν hk ht) (norm_nonneg g₀))

/-- Quantitative `L²(Ω)` decay for the full horizontal Fourier mode advection-diffusion semigroup
`fullModeShearSemigroup` (incorporating stream-wise dissipation `e^{-ν k² t}`) on an unbounded
one-dimensional cross-section `Ω ∈ {ℝ, (-∞, L₁), (L₂, ∞)}`. -/
theorem exists_decay_fullModeShearSemigroup_unbounded1D {m : ℕ} {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Ω : Set ℝ)))
    (hinf : IsNondegenerateAtInfinity v Ω) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
      ∀ (f₀ : Lp ℂ 2 (volume.restrict (Ω : Set ℝ))) ⦃t : ℝ⦄, 0 ≤ t →
        ‖(fullModeShearSemigroup Ω hν k hv.continuousOn).realOperator t f₀‖ ≤
          C * Real.exp (-(ν * k ^ 2 + c * dissipationRate m ν k) * t) * ‖f₀‖ := by
  obtain ⟨C, c, hC, hc, hdec⟩ := exists_decay_shearSemigroup_unbounded1D hΩ hv hinf
  refine ⟨C, c, hC, hc, fun ν k hν hk f₀ t ht ↦ ?_⟩
  rw [fullModeShearSemigroup_realOperator_eq Ω hν k hv.continuousOn ht f₀,
    norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (-ν * k ^ 2 * t) *
        ‖(shearSemigroup Ω hν k hv.continuousOn).toStronglyContinuousSemigroup.realOperator
          t f₀‖
      ≤ Real.exp (-ν * k ^ 2 * t) * (C * Real.exp (-c * dissipationRate m ν k * t) * ‖f₀‖) :=
        mul_le_mul_of_nonneg_left (hdec hν hk f₀ ht) (Real.exp_nonneg _)
    _ = C * Real.exp (-(ν * k ^ 2 + c * dissipationRate m ν k) * t) * ‖f₀‖ := by
        rw [show -(ν * k ^ 2 + c * dissipationRate m ν k) * t =
          (-ν * k ^ 2 * t) + (-c * dissipationRate m ν k * t) by ring, Real.exp_add]
        ring

/-! ### Section 2: Compact-interval `(L₃, L₄)` and unified 1D factor decay -/

/-- Lower bound on the pseudospectral abscissa of the one-dimensional Neumann shear operator on a
bounded open interval `(L₃, L₄)` (`L₃ < L₄`) under `m`-th order non-simultaneous derivative
vanishing on `closure (L₃, L₄)`. -/
theorem exists_pseudospectralAbscissa_Ioo_ge {m : ℕ} {L₃ L₄ : ℝ} (hL : L₃ < L₄) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Set.Ioo L₃ L₄))) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃ν k : ℝ⦄, 0 < ν → k ≠ 0 →
      C * dissipationRate m ν k ≤
        (shearNeumannOperator ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩ ν k
          hv.continuousOn).pseudospectralAbscissa := by
  let Ω : Opens ℝ := ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩
  have hlen : 0 < L₄ - L₃ := sub_pos.mpr hL
  obtain ⟨C_m, δ₀, hCm, hδ₀, hvol⟩ := exists_measure_thickenedLevelSet_Ioo_le hL hv
  let δ₁ : ℝ := min δ₀ ((L₄ - L₃) / (4 * C_m))
  have hδ₁ : 0 < δ₁ := lt_min hδ₀.1 (div_pos hlen (by positivity))
  have hv_cont : ContinuousOn v (closure (Ω : Set ℝ)) := hv.continuousOn
  obtain ⟨C, hC, hcoer⟩ := coercive_of_interior_split (m := m) (Ω := Ω) (convex_Ioo L₃ L₄)
    hv_cont (by norm_num : (0 : ℝ) < 3 / 4) hCm hδ₁ fun ν k _ _ lam δ hδ u g hg ↦ by
      let S := thickenedLevelSet (Ω : Set ℝ) v m lam δ
      have hS_open : IsOpen S := by
        rw [show S = _ from thickenedLevelSet_eq_inter_thickening _ _ _ _ _]
        exact Ω.isOpen.inter Metric.isOpen_thickening
      have hS_sub : S ⊆ Set.Ioo L₃ L₄ := by
        rw [show S = _ from thickenedLevelSet_eq_inter_thickening _ _ _ _ _]
        exact Set.inter_subset_left
      have hδ_le₀ : δ ≤ δ₀ := hδ.2.trans (min_le_left _ _)
      have hδ_le_len : δ ≤ (L₄ - L₃) / (4 * C_m) := hδ.2.trans (min_le_right _ _)
      have hS_vol : volume S ≤ ENNReal.ofReal (C_m * δ) := hvol δ ⟨hδ.1, hδ_le₀⟩ lam
      have hS_real : (volume S).toReal ≤ C_m * δ :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCm.le hδ.1.le) hS_vol
      have hquarter : (volume S).toReal * (1 / (L₄ - L₃)) ≤ 1 / 4 := by
        have hcm_le : C_m * δ ≤ (L₄ - L₃) / 4 := by
          have h1 := mul_le_mul_of_nonneg_left hδ_le_len hCm.le
          rwa [show C_m * ((L₄ - L₃) / (4 * C_m)) = (L₄ - L₃) / 4 by field_simp [hCm.ne']] at h1
        calc (volume S).toReal * (1 / (L₄ - L₃))
            ≤ ((L₄ - L₃) / 4) * (1 / (L₄ - L₃)) :=
              mul_le_mul_of_nonneg_right (hS_real.trans hcm_le) (by positivity)
          _ = 1 / 4 := by field_simp [hlen.ne']
      have hin := setIntegral_norm_toLp_sq_le_Ioo hL g hS_open.measurableSet hS_sub
      rw [hg] at hin
      have hcg_nn := complexGradNorm_nonneg g
      have hin' : ∫ y in S, ‖u.1 y‖ ^ 2 ≤
          (1 / 4) * ‖u.1‖ ^ 2 + 2 * C_m * δ * complexGradNorm g * ‖u.1‖ := by
        have hdist : (volume S).toReal *
            ((1 / (L₄ - L₃)) * ‖u.1‖ ^ 2 + 2 * ‖u.1‖ * complexGradNorm g) =
            ((volume S).toReal * (1 / (L₄ - L₃))) * ‖u.1‖ ^ 2 +
              2 * (volume S).toReal * complexGradNorm g * ‖u.1‖ := by ring
        rw [hdist] at hin
        refine hin.trans (add_le_add (mul_le_mul_of_nonneg_right hquarter (sq_nonneg _)) ?_)
        calc 2 * (volume S).toReal * complexGradNorm g * ‖u.1‖
            ≤ 2 * (C_m * δ) * complexGradNorm g * ‖u.1‖ := by gcongr
          _ = 2 * C_m * δ * complexGradNorm g * ‖u.1‖ := by ring
      have htot := setIntegral_compl_add_self_norm_sq u.1 hS_open.measurableSet hS_sub
      linarith
  exact ⟨C, hC, fun ν k hν hk ↦ le_pseudospectralAbscissa_shearNeumannOperator
    (Set.nonempty_Ioo.mpr hL) hν k hv_cont (mul_pos hC (dissipationRate_pos m hν hk))
    (hcoer hν hk)⟩

/-- Quantitative `L²(L₃, L₄)` enhanced-dissipation and Taylor-dispersion decay for the
one-dimensional Neumann shear semigroup on a bounded open interval `(L₃, L₄)` (`L₃ < L₄`). -/
theorem exists_decay_shearSemigroup_Ioo {m : ℕ} {L₃ L₄ : ℝ} (hL : L₃ < L₄) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Set.Ioo L₃ L₄))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
      ∀ (g₀ : Lp ℂ 2 (volume.restrict (Set.Ioo L₃ L₄))) ⦃t : ℝ⦄, 0 ≤ t →
        ‖(shearSemigroup ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩ hν k
            hv.continuousOn).toStronglyContinuousSemigroup.realOperator t g₀‖ ≤
          C * Real.exp (-c * dissipationRate m ν k * t) * ‖g₀‖ := by
  obtain ⟨c, hc, hψ⟩ := exists_pseudospectralAbscissa_Ioo_ge hL hv
  refine ⟨Real.exp (Real.pi / 2), c, Real.exp_pos _, hc, fun ν k hν hk g₀ t ht ↦ ?_⟩
  have hop := opNorm_shearSemigroup_le_of_pseudospectralAbscissa_ge
    (Ω := ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩) hv.continuousOn hψ hν hk ht
  exact (((shearSemigroup ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩ hν k hv.continuousOn
    ).toStronglyContinuousSemigroup.realOperator t).le_opNorm g₀).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg g₀))

/-- Unified pseudospectral abscissa lower bound on any admissible one-dimensional product factor
`IsCrossSectionFactor1D Ω` (`ℝ`, `(-∞, L₁)`, `(L₂, ∞)`, or `(L₃, L₄)` with `L₃ < L₄`). -/
theorem exists_pseudospectralAbscissa_factor1D_ge {m : ℕ} {Ω : Opens ℝ}
    (hΩ : IsCrossSectionFactor1D Ω) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Ω : Set ℝ)))
    (hinf : IsUnboundedCrossSection1D Ω → IsNondegenerateAtInfinity v Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃ν k : ℝ⦄, 0 < ν → k ≠ 0 →
      C * dissipationRate m ν k ≤
        (shearNeumannOperator Ω ν k hv.continuousOn).pseudospectralAbscissa := by
  rcases (isCrossSectionFactor1D_iff Ω).mp hΩ with hunb | ⟨L₃, L₄, hL, rfl⟩
  · exact exists_pseudospectralAbscissa_unbounded1D_ge (v := v) hunb hv (hinf hunb)
  · exact exists_pseudospectralAbscissa_Ioo_ge (v := v) hL hv

/-- Unified `L²(Ω)` enhanced-dissipation and Taylor-dispersion decay for `shearSemigroup` on any
admissible one-dimensional product factor `IsCrossSectionFactor1D Ω` (`ℝ`, `(-∞, L₁)`, `(L₂, ∞)`,
or `(L₃, L₄)` with `L₃ < L₄`). -/
theorem exists_decay_shearSemigroup_factor1D {m : ℕ} {Ω : Opens ℝ}
    (hΩ : IsCrossSectionFactor1D Ω) {v : ℝ → ℝ}
    (hv : HasNonvanishingDerivUpTo m v (closure (Ω : Set ℝ)))
    (hinf : IsUnboundedCrossSection1D Ω → IsNondegenerateAtInfinity v Ω) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
      ∀ (g₀ : Lp ℂ 2 (volume.restrict (Ω : Set ℝ))) ⦃t : ℝ⦄, 0 ≤ t →
        ‖(shearSemigroup Ω hν k hv.continuousOn).toStronglyContinuousSemigroup.realOperator
            t g₀‖ ≤
          C * Real.exp (-c * dissipationRate m ν k * t) * ‖g₀‖ := by
  rcases (isCrossSectionFactor1D_iff Ω).mp hΩ with hunb | ⟨L₃, L₄, hL, rfl⟩
  · exact exists_decay_shearSemigroup_unbounded1D (v := v) hunb hv (hinf hunb)
  · exact exists_decay_shearSemigroup_Ioo (v := v) hL hv

/-! ### Section 3: Exterior Taylor–Couette zero pseudospectral gap (`Ψ(H_{ν,k}) = 0`) -/

section TaylorCouetteZeroGap

private abbrev testDeriv1D {Ω : Opens ℝ} : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  TestFunction.lineDerivCLM ℝ (1 : ℝ)

private lemma gradient_testFunction_eq_lineDerivCLM {Ω : Opens ℝ} (ψ : 𝓓(Ω, ℝ)) (y : ℝ) :
    ∇ (ψ : ℝ → ℝ) y = (testDeriv1D ψ : ℝ → ℝ) y := by
  have hd : DifferentiableAt ℝ (ψ : ℝ → ℝ) y := ψ.contDiff.differentiable (by simp) y
  rw [TestFunction.lineDerivCLM_apply_of_le le_top, hd.lineDeriv_eq_fderiv, ← toDual_gradient,
    InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, conj_trivial, one_mul]

private lemma setIntegral_value_mul_second_lineDeriv {Ω : Opens ℝ} (w : W1p volume Ω 2)
    (ψ : 𝓓(Ω, ℝ)) :
    ∫ y in (Ω : Set ℝ), W1p.value w y * (testDeriv1D (testDeriv1D ψ) : ℝ → ℝ) y =
      -⟪W1p.gradient w, W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ := by
  let ψ' : 𝓓(Ω, ℝ) := testDeriv1D ψ
  have h1 : (∫ y in (Ω : Set ℝ), W1p.value w y * (testDeriv1D ψ' : ℝ → ℝ) y) =
      ∫ y, lineDeriv ℝ (ψ' : ℝ → ℝ) y (1 : ℝ) • W1p.value w y := by
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y _ ↦ ?_
    rw [TestFunction.lineDerivCLM_apply_of_le le_top, smul_eq_mul, mul_comm]
  have hibp := ((W1p.hasWeakFDerivOn w).hasWeakLineDerivOn
    (1 : ℝ)).integral_lineDeriv_smul_eq_neg_integral_smul ψ'
  rw [h1, hibp, ← setIntegral_smul_eq_integral_smul (Ω := Ω), L2.inner_def,
    W1p.gradient_ofTestFunctionₗ]
  congr 1
  refine integral_congr_ae ((gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ).mono fun y hy ↦ ?_)
  dsimp only
  rw [hy, gradient_testFunction_eq_lineDerivCLM ψ y, innerSL_apply_apply, RCLike.inner_apply,
    RCLike.inner_apply, conj_trivial, smul_eq_mul]
  dsimp only [ψ']; ring

private lemma toLp_ofTestFunction_oneDim_ae {Ω : Opens ℝ} (ψ : 𝓓(Ω, ℝ)) :
    ∀ᵐ y ∂volume.restrict (Ω : Set ℝ), toLp (ofTestFunction volume Ω ψ) y = (ψ y : ℂ) := by
  have h0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  filter_upwards [toLp_apply_ae (ofTestFunction volume Ω ψ),
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) ψ,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set ℝ))] with y hy hψ hz
  rw [hy, rePart_apply, imPart_apply, re_ofTestFunction, im_ofTestFunction, hψ, h0, hz]; simp

private lemma memLp_shear_ofTestFunction {Ω : Opens ℝ} (ν k : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set ℝ))) (ψ : 𝓓(Ω, ℝ)) :
    MemLp (fun y : ℝ ↦
      -(ν : ℂ) * ((testDeriv1D (testDeriv1D ψ) : ℝ → ℝ) y : ℂ) +
        Complex.I * (k : ℂ) * (v y : ℂ) * (ψ y : ℂ)) 2 (volume.restrict (Ω : Set ℝ)) := by
  let ψ'' : 𝓓(Ω, ℝ) := testDeriv1D (testDeriv1D ψ)
  have hm_lap : MemLp (fun y : ℝ ↦ -(ν : ℂ) * (ψ'' y : ℂ)) 2 (volume.restrict (Ω : Set ℝ)) :=
    (Complex.ofRealCLM.comp_memLp' (memLp_testFunction (mu := volume) 2 ψ'')).const_mul (-(ν : ℂ))
  have hK : IsCompact (tsupport (ψ : ℝ → ℝ)) := ψ.hasCompactSupport
  have hK_cl : tsupport (ψ : ℝ → ℝ) ⊆ closure (Ω : Set ℝ) :=
    ψ.tsupport_subset.trans subset_closure
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn
    (continuous_abs.comp_continuousOn (hv.mono hK_cl))).isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hvm : AEStronglyMeasurable (fun y : ℝ ↦ (v y : ℂ) * (ψ y : ℂ))
      (volume.restrict (Ω : Set ℝ)) :=
    ((Complex.continuous_ofReal.comp_continuousOn (hv.mono subset_closure)).aestronglyMeasurable
      Ω.isOpen.measurableSet).mul (Complex.continuous_ofReal.comp ψ.continuous).aestronglyMeasurable
  have hm_v : MemLp (fun y : ℝ ↦ (v y : ℂ) * (ψ y : ℂ)) 2 (volume.restrict (Ω : Set ℝ)) := by
    refine ((memLp_testFunction (mu := volume) 2 ψ).const_smul M).of_le hvm ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y _
    rw [Pi.smul_apply, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hM, Real.norm_eq_abs]
    by_cases hyK : y ∈ tsupport (ψ : ℝ → ℝ)
    · have hc : |(|v y|)| ≤ C := mem_closedBall_zero_iff.mp (hC ⟨y, hyK, rfl⟩)
      rw [abs_abs] at hc
      exact mul_le_mul_of_nonneg_right (hc.trans (le_max_left C 0)) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hyK, abs_zero, mul_zero, mul_zero]
  have hm_drift : MemLp (fun y : ℝ ↦ Complex.I * (k : ℂ) * (v y : ℂ) * (ψ y : ℂ)) 2
      (volume.restrict (Ω : Set ℝ)) := by
    simpa only [mul_assoc] using hm_v.const_mul (Complex.I * (k : ℂ))
  exact hm_lap.add hm_drift

private lemma isShearNeumannPair_ofTestFunction {Ω : Opens ℝ} (ν k : ℝ) {v : ℝ → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set ℝ))) (ψ : 𝓓(Ω, ℝ)) :
    IsShearNeumannPair Ω ν k v (toLp (ofTestFunction volume Ω ψ))
      ((memLp_shear_ofTestFunction ν k hv ψ).toLp _) := by
  let ψ'' : 𝓓(Ω, ℝ) := testDeriv1D (testDeriv1D ψ)
  let g : ComplexW12 volume Ω := ofTestFunction volume Ω ψ
  let f_lap : ℝ → ℂ := fun y ↦ -(ν : ℂ) * (ψ'' y : ℂ)
  let f_drift : ℝ → ℂ := fun y ↦ Complex.I * (k : ℂ) * (v y : ℂ) * (ψ y : ℂ)
  have hm_all := memLp_shear_ofTestFunction ν k hv ψ
  have hm_lap : MemLp f_lap 2 (volume.restrict (Ω : Set ℝ)) :=
    (Complex.ofRealCLM.comp_memLp' (memLp_testFunction (mu := volume) 2 ψ'')).const_mul (-(ν : ℂ))
  have hm_drift : MemLp f_drift 2 (volume.restrict (Ω : Set ℝ)) := by
    have hsub : f_drift = fun y ↦ (f_lap y + f_drift y) - f_lap y := funext fun _ ↦ by ring
    rw [hsub]; exact hm_all.sub hm_lap
  rw [isShearNeumannPair_def]
  refine ⟨g, rfl, fun φ _ ↦ ?_⟩
  have hsplit_inner : ⟪toLp φ, hm_all.toLp _⟫_ℂ =
      (∫ y in (Ω : Set ℝ), starRingEnd ℂ (toLp φ y) * f_lap y) +
        ∫ y in (Ω : Set ℝ), starRingEnd ℂ (toLp φ y) * f_drift y := by
    have hint1 : Integrable (fun y ↦ starRingEnd ℂ (toLp φ y) * f_lap y)
        (volume.restrict (Ω : Set ℝ)) := by
      refine (L2.integrable_inner (toLp φ) (hm_lap.toLp f_lap)).congr ?_
      filter_upwards [hm_lap.coeFn_toLp] with y hy
      change ⟪toLp φ y, _⟫_ℂ = _; rw [hy, RCLike.inner_apply]; ring
    have hint2 : Integrable (fun y ↦ starRingEnd ℂ (toLp φ y) * f_drift y)
        (volume.restrict (Ω : Set ℝ)) := by
      refine (L2.integrable_inner (toLp φ) (hm_drift.toLp f_drift)).congr ?_
      filter_upwards [hm_drift.coeFn_toLp] with y hy
      change ⟪toLp φ y, _⟫_ℂ = _; rw [hy, RCLike.inner_apply]; ring
    rw [L2.inner_def, ← integral_add hint1 hint2]
    refine integral_congr_ae (hm_all.coeFn_toLp.mono fun y hy ↦ ?_)
    change ⟪toLp φ y, _⟫_ℂ = _; rw [hy, RCLike.inner_apply]; dsimp only [f_lap, f_drift]; ring
  have hdr_eq : (∫ y in (Ω : Set ℝ), starRingEnd ℂ (toLp φ y) * f_drift y) =
      Complex.I * (k : ℂ) * ∫ y in (Ω : Set ℝ),
        (v y : ℂ) * (starRingEnd ℂ (toLp φ y) * toLp g y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ((toLp_ofTestFunction_oneDim_ae ψ).mono fun y hy ↦ ?_)
    dsimp only [f_drift, g]; rw [hy]; ring
  have hlap_eq : (∫ y in (Ω : Set ℝ), starRingEnd ℂ (toLp φ y) * f_lap y) =
      (ν : ℂ) * complexGradInner φ g := by
    have hpsi'' : (∫ y in (Ω : Set ℝ), starRingEnd ℂ (toLp φ y) * (ψ'' y : ℂ)) =
        -complexGradInner φ g := by
      have hi_re : Integrable (fun y ↦ W1p.value φ.re y * ψ'' y) (volume.restrict (Ω : Set ℝ)) :=
        (Lp.memLp (W1p.value φ.re)).integrable_mul (memLp_testFunction (mu := volume) 2 ψ'')
      have hi_im : Integrable (fun y ↦ W1p.value φ.im y * ψ'' y) (volume.restrict (Ω : Set ℝ)) :=
        (Lp.memLp (W1p.value φ.im)).integrable_mul (memLp_testFunction (mu := volume) 2 ψ'')
      have hcongr : (∫ y in (Ω : Set ℝ), starRingEnd ℂ (toLp φ y) * (ψ'' y : ℂ)) =
          ((∫ y in (Ω : Set ℝ), W1p.value φ.re y * ψ'' y : ℝ) : ℂ) -
            Complex.I * ((∫ y in (Ω : Set ℝ), W1p.value φ.im y * ψ'' y : ℝ) : ℂ) := by
        have hsub : (∫ y in (Ω : Set ℝ), (((W1p.value φ.re y * ψ'' y : ℝ) : ℂ) -
              Complex.I * ((W1p.value φ.im y * ψ'' y : ℝ) : ℂ))) =
            ((∫ y in (Ω : Set ℝ), W1p.value φ.re y * ψ'' y : ℝ) : ℂ) -
              Complex.I * ((∫ y in (Ω : Set ℝ), W1p.value φ.im y * ψ'' y : ℝ) : ℂ) := by
          have hre_c : (∫ y in (Ω : Set ℝ), ((W1p.value φ.re y * ψ'' y : ℝ) : ℂ)) =
              ((∫ y in (Ω : Set ℝ), W1p.value φ.re y * ψ'' y : ℝ) : ℂ) := integral_ofReal
          have him_c : (∫ y in (Ω : Set ℝ), ((W1p.value φ.im y * ψ'' y : ℝ) : ℂ)) =
              ((∫ y in (Ω : Set ℝ), W1p.value φ.im y * ψ'' y : ℝ) : ℂ) := integral_ofReal
          exact (integral_sub hi_re.ofReal (hi_im.ofReal.const_mul Complex.I)).trans
            (congrArg₂ (· - ·) hre_c ((integral_const_mul Complex.I _).trans
              (congrArg (Complex.I * ·) him_c)))
        rw [← hsub]
        refine integral_congr_ae ((toLp_apply_ae φ).mono fun y hy ↦ ?_)
        dsimp only
        rw [hy, rePart_apply, imPart_apply, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_I, Complex.conj_ofReal]
        push_cast; ring
      have him_g : imGrad g = 0 := by
        rw [imGrad_apply, im_ofTestFunction, ← W1p.gradientL_apply, map_zero]
      rw [hcongr, setIntegral_value_mul_second_lineDeriv φ.re ψ,
        setIntegral_value_mul_second_lineDeriv φ.im ψ]
      apply Complex.ext
      · simp [re_complexGradInner, him_g, g]
      · simp [im_complexGradInner, him_g, g]
    have hpull : (∫ y in (Ω : Set ℝ), starRingEnd ℂ (toLp φ y) * f_lap y) =
        -(ν : ℂ) * ∫ y in (Ω : Set ℝ), starRingEnd ℂ (toLp φ y) * (ψ'' y : ℂ) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [f_lap]; ring)
    rw [hpull, hpsi'', mul_neg, neg_mul, neg_neg]
  rw [hsplit_inner, hlap_eq, hdr_eq]

private def tcBaseBump : ContDiffBump (2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma tsupport_tcBaseBump_subset :
    tsupport (tcBaseBump : ℝ → ℝ) ⊆ Set.Icc (3 / 2 : ℝ) (5 / 2) := by
  rw [tcBaseBump.tsupport_eq]
  intro y hy
  have hd : |y - 2| ≤ (1 / 2 : ℝ) := by
    simpa [tcBaseBump, Real.dist_eq] using mem_closedBall.mp hy
  rw [abs_le] at hd
  exact ⟨by linarith, by linarith⟩

private def tcBaseTest : 𝓓(taylorCouetteDomain, ℝ) :=
  ⟨tcBaseBump, tcBaseBump.contDiff, tcBaseBump.hasCompactSupport, fun y hy ↦ by
    rw [coe_taylorCouetteDomain, mem_Ioi]
    linarith [(tsupport_tcBaseBump_subset hy).1]⟩

private lemma tsupport_lineDerivCLM_subset_closed {Ω : Opens ℝ} {φ : 𝓓(Ω, ℝ)} {K : Set ℝ}
    (hK : IsClosed K) (hsub : tsupport (φ : ℝ → ℝ) ⊆ K) :
    tsupport (testDeriv1D φ : ℝ → ℝ) ⊆ K := by
  refine closure_minimal (fun y hy ↦ ?_) hK
  by_contra hyK
  apply hy
  rw [TestFunction.lineDerivCLM_apply_of_le le_top]
  exact lineDeriv_of_notMem_tsupport (𝕜 := ℝ) (fun hmem ↦ hyK (hsub hmem)) 1

private lemma lineDerivCLM_dilateTestFunction {Ω : Opens ℝ} {R : ℝ} (hR : R ≠ 0)
    (hMaps : MapsTo (fun x : ℝ ↦ R • x) Ω Ω) (φ : 𝓓(Ω, ℝ)) :
    testDeriv1D (dilateTestFunction hR hMaps φ) =
      R⁻¹ • dilateTestFunction hR hMaps (testDeriv1D φ) := by
  ext y
  rw [TestFunction.lineDerivCLM_apply_of_le le_top, lineDeriv_dilateTestFunction,
    FunLike.coe_smul, Pi.smul_apply, dilateTestFunction_apply,
    TestFunction.lineDerivCLM_apply_of_le le_top]

/-- For every viscosity `ν > 0` and horizontal wavenumber `k ∈ ℝ`, the pseudospectral abscissa of
the one-dimensional Neumann shear operator for the exterior Taylor–Couette profile `v(y) = 1 / y²`
on `(1, ∞)` equals zero. -/
theorem pseudospectralAbscissa_taylorCouette_eq_zero {ν : ℝ} (hν : 0 < ν) (k : ℝ) :
    (shearNeumannOperator taylorCouetteDomain ν k
      (hasNonvanishingDerivUpTo_taylorCouetteProfile le_rfl).continuousOn).pseudospectralAbscissa =
      0 := by
  let hv_cont := (hasNonvanishingDerivUpTo_taylorCouetteProfile le_rfl).continuousOn
  let H := shearNeumannOperator taylorCouetteDomain ν k hv_cont
  set Ψ := H.pseudospectralAbscissa
  have hΨ_nn : 0 ≤ Ψ := H.pseudospectralAbscissa_nonneg
  let ψ₀'' : 𝓓(taylorCouetteDomain, ℝ) := testDeriv1D (testDeriv1D tcBaseTest)
  have hsupp₀ : tsupport (tcBaseTest : ℝ → ℝ) ⊆ Set.Icc (3 / 2 : ℝ) (5 / 2) :=
    tsupport_tcBaseBump_subset
  have hsupp₂ : tsupport (ψ₀'' : ℝ → ℝ) ⊆ Set.Icc (3 / 2 : ℝ) (5 / 2) :=
    tsupport_lineDerivCLM_subset_closed isClosed_Icc
      (tsupport_lineDerivCLM_subset_closed isClosed_Icc hsupp₀)
  obtain ⟨C₂, hC₂⟩ := (ψ₀''.hasCompactSupport.image_of_continuousOn
    (continuous_abs.comp ψ₀''.continuous).continuousOn).isBounded.subset_closedBall (0 : ℝ)
  let M₂ : ℝ := max C₂ 0
  have hM₂_nn : 0 ≤ M₂ := le_max_right C₂ 0
  have hψ₀''_le (s : ℝ) : |ψ₀'' s| ≤ M₂ := by
    by_cases hs : s ∈ tsupport (ψ₀'' : ℝ → ℝ)
    · have hc : |(|ψ₀'' s|)| ≤ C₂ := mem_closedBall_zero_iff.mp (hC₂ ⟨s, hs, rfl⟩)
      rw [abs_abs] at hc
      exact hc.trans (le_max_left C₂ 0)
    · rw [image_eq_zero_of_notMem_tsupport hs, abs_zero]; exact hM₂_nn
  let K_num : ℝ := ν * M₂ + |k|
  have hK_nn : 0 ≤ K_num := by positivity
  have hR_bound : ∀ {R : ℝ}, 1 ≤ R → Ψ ^ 2 ≤ 2 * K_num ^ 2 / R ^ 4 := by
    intro R hR
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hMaps : MapsTo (fun x : ℝ ↦ R • x) taylorCouetteDomain taylorCouetteDomain :=
      fun x hx ↦ by
        rw [coe_taylorCouetteDomain, mem_Ioi] at hx ⊢
        dsimp only; rw [smul_eq_mul]; nlinarith
    let ψ_R : 𝓓(taylorCouetteDomain, ℝ) := dilateTestFunction hR_pos.ne' hMaps tcBaseTest
    have hψ_R_d2 : testDeriv1D (testDeriv1D ψ_R) =
        (R⁻¹ * R⁻¹) • dilateTestFunction hR_pos.ne' hMaps ψ₀'' := by
      dsimp only [ψ_R, ψ₀'']
      rw [lineDerivCLM_dilateTestFunction, map_smul, lineDerivCLM_dilateTestFunction, smul_smul]
    have hpair := isShearNeumannPair_ofTestFunction ν k hv_cont ψ_R
    let u_R : Lp ℂ 2 (volume.restrict (taylorCouetteDomain : Set ℝ)) :=
      toLp (ofTestFunction volume taylorCouetteDomain ψ_R)
    let f_R : Lp ℂ 2 (volume.restrict (taylorCouetteDomain : Set ℝ)) :=
      (memLp_shear_ofTestFunction ν k hv_cont ψ_R).toLp _
    let dom_R : H.domain := ⟨u_R, (mem_shearNeumannOperator_domain_iff hv_cont).mpr ⟨f_R, hpair⟩⟩
    have hH_eq : H dom_R = f_R := (shearNeumannOperator_apply_iff hv_cont dom_R f_R).mpr hpair
    have hcoer0 := H.pseudospectralAbscissa_mul_norm_le 0 dom_R
    rw [Complex.ofReal_zero, zero_mul, zero_smul, zero_sub, norm_neg, hH_eq] at hcoer0
    have hcoer_sq : Ψ ^ 2 * ‖u_R‖ ^ 2 ≤ ‖f_R‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hΨ_nn (norm_nonneg _)) hcoer0 2
    let I_in : Set ℝ := Set.Ioo ((7 / 4) * R) ((9 / 4) * R)
    have hI_in_sub : I_in ⊆ (taylorCouetteDomain : Set ℝ) := fun y hy ↦ by
      rw [coe_taylorCouetteDomain, mem_Ioi]; linarith [hy.1]
    have hu_low : R / 2 ≤ ‖u_R‖ ^ 2 := by
      have h1 : ∫ y in I_in, (1 : ℝ) ≤ ∫ y in I_in, ‖u_R y‖ ^ 2 := by
        refine integral_mono_ae
          (integrableOn_const (by dsimp only [I_in]; simp [Real.volume_Ioo]))
          (((Lp.memLp u_R).norm.integrable_sq).mono_measure
            (Measure.restrict_mono_set volume hI_in_sub)) ?_
        filter_upwards [(toLp_ofTestFunction_oneDim_ae ψ_R).filter_mono
          (ae_mono (Measure.restrict_mono_set volume hI_in_sub)),
          ae_restrict_mem measurableSet_Ioo] with y hy hyI
        rw [hy, Complex.norm_real, Real.norm_eq_abs]
        have hs_mem : R⁻¹ • y ∈ closedBall (2 : ℝ) (1 / 4) := by
          rw [mem_closedBall, Real.dist_eq, smul_eq_mul, abs_le]
          exact ⟨by linarith [(le_inv_mul_iff₀ hR_pos).mpr (by linarith [hyI.1] : R * (7 / 4) ≤ y)],
            by linarith [(inv_mul_le_iff₀ hR_pos).mpr (by linarith [hyI.2] : y ≤ R * (9 / 4))]⟩
        have hval1 : ψ_R y = 1 := by
          rw [show ψ_R y = tcBaseBump (R⁻¹ • y) from
            dilateTestFunction_apply hR_pos.ne' hMaps tcBaseTest y]
          simpa [tcBaseBump] using tcBaseBump.one_of_mem_closedBall hs_mem
        rw [hval1]; norm_num
      have hvol_in : ∫ _ in I_in, (1 : ℝ) = R / 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
          show (9 / 4) * R - (7 / 4) * R = R / 2 by ring, ENNReal.toReal_ofReal (by positivity)]
      exact (hvol_in ▸ h1).trans (Lp.setIntegral_norm_sq_le_norm_sq u_R hI_in_sub)
    let I_out : Set ℝ := Set.Icc ((3 / 2) * R) ((5 / 2) * R)
    have hI_out_sub : I_out ⊆ (taylorCouetteDomain : Set ℝ) := fun y hy ↦ by
      rw [coe_taylorCouetteDomain, mem_Ioi]; linarith [hy.1]
    have hf_up : ‖f_R‖ ^ 2 ≤ K_num ^ 2 / R ^ 3 := by
      let B : ℝ := (K_num / R ^ 2) ^ 2
      have hpt : ∀ᵐ y ∂volume.restrict (taylorCouetteDomain : Set ℝ),
          ‖f_R y‖ ^ 2 ≤ Set.indicator I_out (fun _ ↦ B) y := by
        filter_upwards [(memLp_shear_ofTestFunction ν k hv_cont ψ_R).coeFn_toLp] with y hy
        rw [hy]
        by_cases hyO : y ∈ I_out
        · rw [Set.indicator_of_mem hyO]
          have hyR : R ≤ y := by linarith [hyO.1]
          have hy_pos : 0 < y := lt_of_lt_of_le hR_pos hyR
          have hd2_eq : (testDeriv1D (testDeriv1D ψ_R) : ℝ → ℝ) y = ψ₀'' (R⁻¹ • y) / R ^ 2 := by
            rw [hψ_R_d2, FunLike.coe_smul, Pi.smul_apply, dilateTestFunction_apply, smul_eq_mul]
            ring
          have hd2_le : |(testDeriv1D (testDeriv1D ψ_R) : ℝ → ℝ) y| ≤ M₂ / R ^ 2 := by
            rw [hd2_eq, abs_div, abs_of_pos (pow_pos hR_pos 2)]
            exact div_le_div_of_nonneg_right (hψ₀''_le _) (by positivity)
          have hv_le : |taylorCouetteProfile y| ≤ 1 / R ^ 2 := by
            rw [taylorCouetteProfile_apply, abs_of_pos (by positivity)]
            exact div_le_div_of_nonneg_left zero_le_one (pow_pos hR_pos 2)
              (pow_le_pow_left₀ hR_pos.le hyR 2)
          have hψ_le : |ψ_R y| ≤ 1 := by
            rw [show ψ_R y = tcBaseBump (R⁻¹ • y) from
              dilateTestFunction_apply hR_pos.ne' hMaps tcBaseTest y,
              abs_of_nonneg tcBaseBump.nonneg]
            exact tcBaseBump.le_one
          have hnorm_sum : ‖-(ν : ℂ) * ((testDeriv1D (testDeriv1D ψ_R) : ℝ → ℝ) y : ℂ) +
              Complex.I * (k : ℂ) * (taylorCouetteProfile y : ℂ) * (ψ_R y : ℂ)‖ ≤
              K_num / R ^ 2 := by
            refine (norm_add_le _ _).trans ?_
            simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, one_mul,
              Real.norm_eq_abs, abs_of_pos hν]
            calc ν * |(testDeriv1D (testDeriv1D ψ_R) : ℝ → ℝ) y| +
                  |k| * |taylorCouetteProfile y| * |ψ_R y|
                ≤ ν * (M₂ / R ^ 2) + |k| * (1 / R ^ 2) * 1 :=
                  add_le_add (mul_le_mul_of_nonneg_left hd2_le hν.le)
                    (mul_le_mul (mul_le_mul_of_nonneg_left hv_le (abs_nonneg k)) hψ_le
                      (abs_nonneg _) (by positivity))
              _ = K_num / R ^ 2 := by dsimp [K_num]; ring
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
        · rw [Set.indicator_of_notMem hyO]
          have hs_not : R⁻¹ • y ∉ Set.Icc (3 / 2 : ℝ) (5 / 2) := fun hs ↦ hyO <| by
            rw [smul_eq_mul] at hs
            exact ⟨by linarith [(le_inv_mul_iff₀ hR_pos).mp hs.1],
              by linarith [(inv_mul_le_iff₀ hR_pos).mp hs.2]⟩
          have hψ0 : ψ_R y = 0 := by
            rw [show ψ_R y = tcBaseTest (R⁻¹ • y) from
              dilateTestFunction_apply hR_pos.ne' hMaps tcBaseTest y]
            exact image_eq_zero_of_notMem_tsupport (fun hm ↦ hs_not (hsupp₀ hm))
          have hd20 : (testDeriv1D (testDeriv1D ψ_R) : ℝ → ℝ) y = 0 := by
            rw [hψ_R_d2, FunLike.coe_smul, Pi.smul_apply, dilateTestFunction_apply,
              image_eq_zero_of_notMem_tsupport (fun hm ↦ hs_not (hsupp₂ hm)), smul_zero]
          rw [hψ0, hd20]; simp
      have hind_int : Integrable (Set.indicator I_out (fun _ : ℝ ↦ B))
          (volume.restrict (taylorCouetteDomain : Set ℝ)) :=
        (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator
          measurableSet_Icc |>.mono_measure Measure.restrict_le_self
      rw [← Lp.integral_norm_sq_eq_norm_sq f_R]
      calc ∫ y in (taylorCouetteDomain : Set ℝ), ‖f_R y‖ ^ 2
          ≤ ∫ y in (taylorCouetteDomain : Set ℝ), Set.indicator I_out (fun _ ↦ B) y :=
            integral_mono_ae ((Lp.memLp f_R).norm.integrable_sq) hind_int hpt
        _ = ∫ _ in I_out, B := by
            rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hI_out_sub]
        _ = K_num ^ 2 / R ^ 3 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              show (5 / 2) * R - (3 / 2) * R = R by ring, ENNReal.toReal_ofReal hR_pos.le]
            dsimp only [B]; field_simp [hR_pos.ne']
    have hcomb : Ψ ^ 2 * (R / 2) ≤ K_num ^ 2 / R ^ 3 :=
      (mul_le_mul_of_nonneg_left hu_low (sq_nonneg Ψ)).trans (hcoer_sq.trans hf_up)
    rw [le_div_iff₀ (pow_pos hR_pos 4)]
    have hmulR := mul_le_mul_of_nonneg_right hcomb (mul_nonneg zero_le_two (pow_nonneg hR_pos.le 3))
    calc Ψ ^ 2 * R ^ 4
        = (Ψ ^ 2 * (R / 2)) * (2 * R ^ 3) := by ring
      _ ≤ (K_num ^ 2 / R ^ 3) * (2 * R ^ 3) := hmulR
      _ = 2 * K_num ^ 2 := by field_simp [hR_pos.ne']
  by_contra hne
  have hΨ_pos : 0 < Ψ := lt_of_le_of_ne hΨ_nn (Ne.symm hne)
  let R : ℝ := max 1 (2 * K_num ^ 2 / Ψ ^ 2 + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_gt : 2 * K_num ^ 2 / Ψ ^ 2 < R :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hR4 : R ≤ R ^ 4 := le_self_pow₀ hR1 (by decide)
  have hle1 := hR_bound hR1
  have hle2 : 2 * K_num ^ 2 / R ^ 4 ≤ 2 * K_num ^ 2 / R :=
    div_le_div_of_nonneg_left (by positivity) hR_pos hR4
  have hlt : 2 * K_num ^ 2 / R < Ψ ^ 2 :=
    (div_lt_iff₀ hR_pos).mpr ((div_lt_iff₀' (sq_pos_of_pos hΨ_pos)).mp hR_gt)
  linarith

/-- Sharpness of non-degeneracy at infinity: although `taylorCouetteProfile` satisfies
`HasNonvanishingDerivUpTo m` on `closure taylorCouetteDomain` for every `m ≥ 1`, no positive
multiple of `dissipationRate m ν k` lower-bounds its pseudospectral abscissa for `ν > 0` and
`k ≠ 0`. -/
theorem not_exists_pos_pseudospectralAbscissa_taylorCouette {m : ℕ} (hm : 1 ≤ m)
    {ν k : ℝ} (hν : 0 < ν) (hk : k ≠ 0) :
    ¬ ∃ C : ℝ, 0 < C ∧
      C * dissipationRate m ν k ≤
        (shearNeumannOperator taylorCouetteDomain ν k
          (hasNonvanishingDerivUpTo_taylorCouetteProfile hm).continuousOn).pseudospectralAbscissa :=
  fun ⟨C, hC, hle⟩ ↦ by
    rw [pseudospectralAbscissa_taylorCouette_eq_zero hν k] at hle
    linarith [mul_pos hC (dissipationRate_pos m hν hk)]

end TaylorCouetteZeroGap

/-! ### Section 4: Couette (`v(y) = y`) and cubic (`v(y) = y³`) specializations on `ℝ` -/

/-- Explicit high-frequency evaluation of `dissipationRate 1 ν k = ν^{1/3} |k|^{2/3}` (`ν ≤ |k|`)
for linear Couette flow (`m = 1`). -/
theorem dissipationRate_one_of_le {ν k : ℝ} (h : ν ≤ |k|) :
    dissipationRate 1 ν k = ν ^ ((1 : ℝ) / 3) * |k| ^ ((2 : ℝ) / 3) := by
  rw [dissipationRate_of_le 1 h]; norm_num

/-- Explicit high-frequency evaluation of `dissipationRate 3 ν k = ν^{3/5} |k|^{2/5}` (`ν ≤ |k|`)
for cubic shear flow (`m = 3`). -/
theorem dissipationRate_three_of_le {ν k : ℝ} (h : ν ≤ |k|) :
    dissipationRate 3 ν k = ν ^ ((3 : ℝ) / 5) * |k| ^ ((2 : ℝ) / 5) := by
  rw [dissipationRate_of_le 3 h]; norm_num

/-- Concrete specialization of one-dimensional enhanced dissipation and Taylor dispersion to linear
Couette flow `v(y) = y` on `ℝ` (`Ω = ⊤`, critical order `m = 1`), including the explicit
`ν^{1/3} |k|^{2/3}` high-frequency decay bound for `ν ≤ |k|`. -/
theorem exists_decay_shearSemigroup_couette :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
        ∀ (g₀ : Lp ℂ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) ⦃t : ℝ⦄, 0 ≤ t →
          ‖(shearSemigroup ⊤ hν k continuousOn_id).toStronglyContinuousSemigroup.realOperator
              t g₀‖ ≤
            C * Real.exp (-c * dissipationRate 1 ν k * t) * ‖g₀‖) ∧
      (∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), ν ≤ |k| →
        ∀ (g₀ : Lp ℂ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) ⦃t : ℝ⦄, 0 ≤ t →
          ‖(shearSemigroup ⊤ hν k continuousOn_id).toStronglyContinuousSemigroup.realOperator
              t g₀‖ ≤
            C * Real.exp (-c * (ν ^ ((1 : ℝ) / 3) * |k| ^ ((2 : ℝ) / 3)) * t) * ‖g₀‖) := by
  obtain ⟨hΩ, hv, hinf⟩ := couette_profile_satisfies_hypotheses
  obtain ⟨C, c, hC, hc, hdec⟩ := exists_decay_shearSemigroup_unbounded1D hΩ hv hinf
  refine ⟨C, c, hC, hc, hdec, fun ν k hν hνk g₀ t ht ↦ ?_⟩
  have hk : k ≠ 0 := abs_pos.mp (lt_of_lt_of_le hν hνk)
  simpa only [dissipationRate_one_of_le hνk] using hdec hν hk g₀ ht

/-- Concrete specialization of one-dimensional enhanced dissipation and Taylor dispersion to the
cubic shear profile `cubicShearProfile` (`v(y) = y³`) on `ℝ` (`Ω = ⊤`, critical order `m = 3`),
including the explicit `ν^{3/5} |k|^{2/5}` high-frequency decay bound for `ν ≤ |k|`. -/
theorem exists_decay_shearSemigroup_cubicShearProfile :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
        ∀ (g₀ : Lp ℂ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) ⦃t : ℝ⦄, 0 ≤ t →
          ‖(shearSemigroup ⊤ hν k
              hasNonvanishingDerivUpTo_cubicShearProfile.continuousOn
              ).toStronglyContinuousSemigroup.realOperator t g₀‖ ≤
            C * Real.exp (-c * dissipationRate 3 ν k * t) * ‖g₀‖) ∧
      (∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), ν ≤ |k| →
        ∀ (g₀ : Lp ℂ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) ⦃t : ℝ⦄, 0 ≤ t →
          ‖(shearSemigroup ⊤ hν k
              hasNonvanishingDerivUpTo_cubicShearProfile.continuousOn
              ).toStronglyContinuousSemigroup.realOperator t g₀‖ ≤
            C * Real.exp (-c * (ν ^ ((3 : ℝ) / 5) * |k| ^ ((2 : ℝ) / 5)) * t) * ‖g₀‖) := by
  obtain ⟨C, c, hC, hc, hdec⟩ := exists_decay_shearSemigroup_unbounded1D
    IsUnboundedCrossSection1D.top hasNonvanishingDerivUpTo_cubicShearProfile
    isNondegenerateAtInfinity_cubicShearProfile
  refine ⟨C, c, hC, hc, hdec, fun ν k hν hνk g₀ t ht ↦ ?_⟩
  have hk : k ≠ 0 := abs_pos.mp (lt_of_lt_of_le hν hνk)
  simpa only [dissipationRate_three_of_le hνk] using hdec hν hk g₀ ht

end Papers.arxiv_2510_13097
end
