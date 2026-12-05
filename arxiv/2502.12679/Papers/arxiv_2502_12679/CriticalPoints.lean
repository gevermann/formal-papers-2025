module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira,
"The Change of Variable Formula Integrals, do they have equal value?",
arXiv:2502.12679v5, https://arxiv.org/abs/2502.12679.
Original paper copyright (c) 2025 Oswaldo Rio Branco de Oliveira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2502_12679/README.md.
-/

public import Papers.arxiv_2502_12679.PrimitivesInterpolation
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.BoxIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Critical-Point Null-Image Theorems, Lebesgue FTC, Openness, and Primitive Substitution

This module formalizes Section 4 (Theorems used) of Oswaldo Rio Branco de Oliveira,
*The Change of Variable Formula Integrals, do they have equal value?* (`arXiv:2502.12679v5`),
proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_12679.HasERealDerivAt`, `Papers.arxiv_2502_12679.ERealDifferentiableAt`:
  finite or infinite derivatives in $\overline{\mathbb{R}} = [-\infty, +\infty]$, bridged to
  finite derivatives via `hasERealDerivAt_coe_iff` and
  `erealDifferentiableAt_of_differentiableAt`.
* `volume_not_hasDerivAt_zero_eq_zero_of_erealDifferentiableAt_of_image_null`,
  `ae_hasDerivAt_zero_of_erealDifferentiableAt_of_image_null`,
  `ae_deriv_eq_zero_of_erealDifferentiableAt_of_image_null`,
  `ae_deriv_eq_zero_of_differentiableAt_of_image_null`: Serrin and
  Varberg's theorem that if $\varphi : \mathbb{R} \to \mathbb{R}$ has a finite or infinite
  derivative at every point of an arbitrary set $M \subseteq \mathbb{R}$ with
  $m(\varphi(M)) = 0$, then $\varphi' = 0$ almost everywhere on $M$.
* `intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc`,
  `setIntegral_Icc_eq_sub_of_hasDerivWithinAt`: Fundamental Theorem of
  Calculus for the Lebesgue integral when $f$ is differentiable everywhere on $[a, b]$ and $f'$ is
  Lebesgue integrable on $[a, b]$.
* `changeOfVariable_of_hasPrimitiveOn`: elementary Change of Variable
  Theorem for the Riemann integral when $f$ admits a primitive on an interval $I$.
* `exists_offset_apply_eq_add_of_deriv_ne_zero`: local openness with
  quantitative linear offset control $|\kappa| \le (2 / |\varphi'(p)|) |h|$ around an interior
  point $p \in (\alpha, \beta)$ with $\varphi'(p) \neq 0$.
* `volume_image_eq_zero_of_differentiableAt_of_ae_deriv_eq_zero`,
  `volume_image_eq_zero_of_differentiableWithinAt_of_ae_derivWithin_eq_zero`:
  Saks's theorem on critical points for functions differentiable on $T$ (respectively within an
  order-connected interval $I \supseteq T$) whose derivative vanishes almost everywhere on $T$.
* `Papers.arxiv_2502_12679.ae_hasDerivAt_zero_cantorFunction_Icc`,
  `Papers.arxiv_2502_12679.ae_deriv_eq_zero_cantorFunction_Icc`,
  `Papers.arxiv_2502_12679.ae_derivWithin_eq_zero_cantorFunction_Icc`,
  `Papers.arxiv_2502_12679.volume_image_cantorFunction_Icc_eq_one`,
  `Papers.arxiv_2502_12679.exists_continuousOn_Icc_ae_hasDerivAt_zero_volume_image_ne_zero`:
  Cantor–Lebesgue counterexample showing that pointwise differentiability on $T$ cannot be omitted
  from Saks's theorem.

## Source correspondence

`ChangeVariableTotal-ArXiv-V5.tex`:
* Section 4, Lemma 2 (Serrin and Varberg's Theorem, lines 283–285) →
  `HasERealDerivAt`, `ERealDifferentiableAt`,
  `volume_not_hasDerivAt_zero_eq_zero_of_erealDifferentiableAt_of_image_null`,
  `ae_hasDerivAt_zero_of_erealDifferentiableAt_of_image_null`,
  `ae_deriv_eq_zero_of_erealDifferentiableAt_of_image_null`,
  `ae_deriv_eq_zero_of_differentiableAt_of_image_null`
* Section 4, Lemma 3 (Elementary Change of Variable Theorem for the Riemann
  integral, lines 301–321) → `changeOfVariable_of_hasPrimitiveOn`
* Section 4, Lemma 4 (Fundamental Theorem of Calculus for the Lebesgue
  Integral, lines 325–328) → `setIntegral_Icc_eq_sub_of_hasDerivWithinAt`,
  `intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc`
* Section 4, Lemma 5 (An openness Lemma, lines 330–348) →
  `exists_offset_apply_eq_add_of_deriv_ne_zero`
* Section 4, Lemma 6 (Saks's Theorem on Critical Points, lines 352–355) →
  `volume_image_eq_zero_of_differentiableAt_of_ae_deriv_eq_zero`,
  `volume_image_eq_zero_of_differentiableWithinAt_of_ae_derivWithin_eq_zero`
-/

public section

namespace Papers.arxiv_2502_12679

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Section 4, Serrin and Varberg's Theorem (Lemma 2) -/

/-- Extended-real derivative: `φ : ℝ → ℝ` has extended-real derivative `L ∈ EReal = [-∞, +∞]` at
`x` if the difference quotient `(φ y - φ x) / (y - x)` tends to `L` in `EReal` along `𝓝[≠] x`. -/
def HasERealDerivAt (φ : ℝ → ℝ) (L : EReal) (x : ℝ) : Prop :=
  Tendsto (fun y : ℝ ↦ (((φ y - φ x) / (y - x) : ℝ) : EReal)) (𝓝[≠] x) (𝓝 L)

theorem hasERealDerivAt_def (φ : ℝ → ℝ) (L : EReal) (x : ℝ) :
    HasERealDerivAt φ L x =
      Tendsto (fun y : ℝ ↦ (((φ y - φ x) / (y - x) : ℝ) : EReal)) (𝓝[≠] x) (𝓝 L) := (rfl)

/-- A function `φ : ℝ → ℝ` is differentiable in `EReal = [-∞, +∞]` at `x` if it admits a finite or
infinite derivative `L : EReal` at `x`. -/
def ERealDifferentiableAt (φ : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ L : EReal, HasERealDerivAt φ L x

theorem erealDifferentiableAt_def (φ : ℝ → ℝ) (x : ℝ) :
    ERealDifferentiableAt φ x = ∃ L : EReal, HasERealDerivAt φ L x := (rfl)

@[simp, grind =]
theorem erealDifferentiableAt_iff {φ : ℝ → ℝ} {x : ℝ} :
    ERealDifferentiableAt φ x ↔ ∃ L : EReal, HasERealDerivAt φ L x := Iff.rfl

/-- Having finite extended-real derivative `(L : EReal)` at `x` is equivalent to `HasDerivAt φ L x`.
-/
@[simp, grind =]
theorem hasERealDerivAt_coe_iff {φ : ℝ → ℝ} {L : ℝ} {x : ℝ} :
    HasERealDerivAt φ (L : EReal) x ↔ HasDerivAt φ L x := by
  rw [HasERealDerivAt, EReal.tendsto_coe, hasDerivAt_iff_tendsto_slope]
  have hslope : (fun y : ℝ ↦ (φ y - φ x) / (y - x)) = slope φ x :=
    funext fun y ↦ (slope_def_field φ x y).symm
  rw [hslope]

/-- Every finitely differentiable function at `x` is extended-real differentiable at `x`. -/
theorem erealDifferentiableAt_of_differentiableAt {φ : ℝ → ℝ} {x : ℝ}
    (h : DifferentiableAt ℝ φ x) :
    ERealDifferentiableAt φ x :=
  ⟨((deriv φ x : ℝ) : EReal), hasERealDerivAt_coe_iff.mpr h.hasDerivAt⟩

private lemma exists_local_inv_lip_of_hasERealDerivAt_ne_zero {φ : ℝ → ℝ} {L : EReal} {x : ℝ}
    (hL : HasERealDerivAt φ L x) (hne : L ≠ (0 : EReal)) :
    ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧
      ∀ y : ℝ, |y - x| < 1 / (m : ℝ) → |y - x| ≤ (k : ℝ) * |φ y - φ x| := by
  have hex_pos : ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝[≠] x, r ≤ |(φ y - φ x) / (y - x)| := by
    rcases hne.lt_or_gt with hlt | hgt
    · have hr : ∃ r : ℝ, 0 < r ∧ L < ((-r : ℝ) : EReal) := by
        induction L using EReal.rec with
        | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
        | coe a =>
          have ha : a < 0 := by exact_mod_cast hlt
          refine ⟨-a / 2, by linarith, ?_⟩
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
        | top => exact absurd hlt (not_lt_of_gt EReal.zero_lt_top)
      obtain ⟨r, hr_pos, hrL⟩ := hr
      refine ⟨r, hr_pos, ?_⟩
      filter_upwards [hL.eventually (isOpen_Iio.mem_nhds hrL)] with y hy
      have hy' : (φ y - φ x) / (y - x) < -r := EReal.coe_lt_coe_iff.mp hy
      exact le_of_lt (by linarith [neg_le_abs ((φ y - φ x) / (y - x))])
    · have hr : ∃ r : ℝ, 0 < r ∧ (r : EReal) < L := by
        induction L using EReal.rec with
        | bot => exact absurd hgt (not_lt_of_gt (EReal.bot_lt_coe 0))
        | coe a =>
          have ha : 0 < a := by exact_mod_cast hgt
          refine ⟨a / 2, by linarith, ?_⟩
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
        | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top _⟩
      obtain ⟨r, hr_pos, hrL⟩ := hr
      refine ⟨r, hr_pos, ?_⟩
      filter_upwards [hL.eventually (isOpen_Ioi.mem_nhds hrL)] with y hy
      have hy' : r < (φ y - φ x) / (y - x) := EReal.coe_lt_coe_iff.mp hy
      exact hy'.le.trans (le_abs_self _)
  obtain ⟨r, hr_pos, hev⟩ := hex_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / r)
  have hk_pos : (0 : ℝ) < k := lt_trans (one_div_pos.mpr hr_pos) hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hk_pos.ne')
  have hkr : 1 / (k : ℝ) ≤ r := (one_div_le hk_pos hr_pos).mpr hk.le
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm_pos : (0 : ℝ) < m := lt_trans (one_div_pos.mpr hδ_pos) hm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hm_pos.ne')
  have hmδ : 1 / (m : ℝ) ≤ δ := (one_div_le hm_pos hδ_pos).mpr hm.le
  refine ⟨k, m, hk1, hm1, fun y hy ↦ ?_⟩
  by_cases hyx : y = x
  · simp [hyx]
  · have hyd : y ∈ Metric.ball x δ ∩ {x}ᶜ :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hy.trans_le hmδ, hyx⟩
    have hquo : 1 / (k : ℝ) ≤ |φ y - φ x| / |y - x| := by
      rw [← abs_div]
      exact hkr.trans (hδ hyd)
    have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
    rw [div_le_div_iff₀ hk_pos hpos, one_mul] at hquo
    linarith

/-- **Serrin and Varberg's Theorem** (exceptional-set form): if `φ : ℝ → ℝ` has a finite or
infinite derivative (`ERealDifferentiableAt`) at every point of an arbitrary subset `M ⊆ ℝ`
whose image `φ '' M` has Lebesgue measure zero, then `{x ∈ M | ¬ HasDerivAt φ 0 x}` has Lebesgue
measure zero. -/
theorem volume_not_hasDerivAt_zero_eq_zero_of_erealDifferentiableAt_of_image_null
    {φ : ℝ → ℝ} {M : Set ℝ} (hdiff : ∀ x ∈ M, ERealDifferentiableAt φ x)
    (hnull : volume (φ '' M) = 0) :
    volume {x ∈ M | ¬ HasDerivAt φ 0 x} = 0 := by
  let S : ℕ → ℕ → ℤ → Set ℝ := fun k m j ↦
    {x ∈ M | x ∈ Icc ((j : ℝ) / (2 * (m : ℝ))) (((j : ℝ) + 1) / (2 * (m : ℝ))) ∧
      ∀ y : ℝ, |y - x| < 1 / (m : ℝ) → |y - x| ≤ (k : ℝ) * |φ y - φ x|}
  have hcover : {x ∈ M | ¬ HasDerivAt φ 0 x} ⊆
      ⋃ k : ℕ, ⋃ (_ : 1 ≤ k), ⋃ m : ℕ, ⋃ (_ : 1 ≤ m), ⋃ j : ℤ, S k m j := by
    rintro x ⟨hxM, hnot⟩
    obtain ⟨L, hL⟩ := hdiff x hxM
    have hne : L ≠ (0 : EReal) := by
      rintro rfl
      exact hnot (hasERealDerivAt_coe_iff.mp hL)
    obtain ⟨k, m, hk1, hm1, hlip⟩ := exists_local_inv_lip_of_hasERealDerivAt_ne_zero hL hne
    have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    let j : ℤ := ⌊x * (2 * (m : ℝ))⌋
    have hxj : x ∈ Icc ((j : ℝ) / (2 * (m : ℝ))) (((j : ℝ) + 1) / (2 * (m : ℝ))) :=
      ⟨(div_le_iff₀ hm_pos).mpr (Int.floor_le _),
       (le_div_iff₀ hm_pos).mpr (Int.lt_floor_add_one _).le⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk1, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm1,
      mem_iUnion.mpr ⟨j, hxM, hxj, hlip⟩⟩⟩⟩⟩
  have hS_null : ∀ k ≥ 1, ∀ m ≥ 1, ∀ j : ℤ, volume (S k m j) = 0 := by
    intro k _ m hm1 j
    let E := S k m j
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hdist : ∀ x₁ ∈ E, ∀ x₂ ∈ E, |x₂ - x₁| ≤ (k : ℝ) * |φ x₂ - φ x₁| := by
      intro x₁ hx₁ x₂ hx₂
      apply hx₁.2.2 x₂
      have h1 := hx₁.2.1
      have h2 := hx₂.2.1
      have hle : |x₂ - x₁| ≤ 1 / (2 * (m : ℝ)) := by
        rw [abs_le]
        have hlen : ((j : ℝ) + 1) / (2 * (m : ℝ)) - (j : ℝ) / (2 * (m : ℝ)) =
            1 / (2 * (m : ℝ)) := by ring
        exact ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
      have hlt : 1 / (2 * (m : ℝ)) < 1 / (m : ℝ) :=
        one_div_lt_one_div_of_lt hm_pos (by linarith)
      exact hle.trans_lt hlt
    have hinj : InjOn φ E := by
      intro x₁ hx₁ x₂ hx₂ hφeq
      have h0 : |x₂ - x₁| ≤ 0 := by
        simpa [hφeq] using hdist x₁ hx₁ x₂ hx₂
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp h0)).symm
    let g : ℝ → ℝ := Function.invFunOn φ E
    have hleft : LeftInvOn g φ E := hinj.leftInvOn_invFunOn
    have hlip : LipschitzOnWith (k : ℝ≥0) g (φ '' E) := by
      refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
      obtain ⟨x₁, hx₁, rfl⟩ := hu
      obtain ⟨x₂, hx₂, rfl⟩ := hv
      rw [hleft hx₁, hleft hx₂, Real.dist_eq, Real.dist_eq, abs_sub_comm x₁ x₂,
        abs_sub_comm (φ x₁) (φ x₂), NNReal.coe_natCast]
      exact hdist x₁ hx₁ x₂ hx₂
    have hφE_null : volume (φ '' E) = 0 :=
      measure_mono_null (image_mono fun _ hx ↦ hx.1) hnull
    have hg_null : volume (g '' (φ '' E)) = 0 :=
      hlip.addHaar_image_eq_zero volume volume le_rfl hφE_null
    rwa [hinj.invFunOn_image Subset.rfl] at hg_null
  refine measure_mono_null hcover ?_
  refine measure_iUnion_null fun k ↦ measure_iUnion_null fun hk ↦
    measure_iUnion_null fun m ↦ measure_iUnion_null fun hm ↦
      measure_iUnion_null fun j ↦ hS_null k hk m hm j

/-- **Serrin and Varberg's Theorem** (`HasDerivAt` almost-everywhere form): if `φ : ℝ → ℝ` has a
finite or infinite derivative at every point of `M ⊆ ℝ` and `volume (φ '' M) = 0`, then at almost
every `x ∈ M`, `φ` has finite derivative `0`. -/
theorem ae_hasDerivAt_zero_of_erealDifferentiableAt_of_image_null {φ : ℝ → ℝ} {M : Set ℝ}
    (hdiff : ∀ x ∈ M, ERealDifferentiableAt φ x) (hnull : volume (φ '' M) = 0) :
    ∀ᵐ x ∂volume, x ∈ M → HasDerivAt φ 0 x := by
  rw [ae_iff]
  convert volume_not_hasDerivAt_zero_eq_zero_of_erealDifferentiableAt_of_image_null hdiff hnull
    using 2
  ext x
  simp only [mem_ofPred_eq, not_imp]

/-- **Serrin and Varberg's Theorem** (`deriv` form for extended-real differentiable functions): if
`φ : ℝ → ℝ` has a finite or infinite derivative at every point of `M ⊆ ℝ` and
`volume (φ '' M) = 0`, then `deriv φ x = 0` for almost every `x ∈ M`. -/
theorem ae_deriv_eq_zero_of_erealDifferentiableAt_of_image_null {φ : ℝ → ℝ} {M : Set ℝ}
    (hdiff : ∀ x ∈ M, ERealDifferentiableAt φ x) (hnull : volume (φ '' M) = 0) :
    ∀ᵐ x ∂volume, x ∈ M → deriv φ x = 0 :=
  (ae_hasDerivAt_zero_of_erealDifferentiableAt_of_image_null hdiff hnull).mono
    fun _ hx hxM ↦ (hx hxM).deriv

/-- **Serrin and Varberg's Theorem** (finitely differentiable specialization): if `φ : ℝ → ℝ` is
differentiable at every point of `M ⊆ ℝ` and `volume (φ '' M) = 0`, then `deriv φ x = 0` for almost
every `x ∈ M`. -/
theorem ae_deriv_eq_zero_of_differentiableAt_of_image_null {φ : ℝ → ℝ} {M : Set ℝ}
    (hdiff : ∀ x ∈ M, DifferentiableAt ℝ φ x) (hnull : volume (φ '' M) = 0) :
    ∀ᵐ x ∂volume, x ∈ M → deriv φ x = 0 :=
  ae_deriv_eq_zero_of_erealDifferentiableAt_of_image_null
    (fun x hx ↦ erealDifferentiableAt_of_differentiableAt (hdiff x hx)) hnull

/-! ### Section 4, Fundamental Theorem of Calculus for the Lebesgue Integral (Lemma 4) -/

/-- **Fundamental Theorem of Calculus for the Lebesgue Integral** (interval-integral form): if
`a ≤ b`, `f` has within-interval derivative `f' x` at every point `x ∈ [a, b]`, and `f'` is
interval-integrable with respect to Lebesgue measure on `[a, b]`, then
`∫ x in a..b, f' x = f b - f a` without requiring continuity of `f'` or absolute continuity of `f`
assumed a priori. -/
theorem intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hH := TauCeti.BoxIntegral.hasIntegral_Henstock_of_hasDerivWithinAt_off_countable hlt
      countable_empty (fun x hx ↦ (hd x hx).continuousWithinAt) (fun x hx ↦ hd x hx.1)
    exact (hint.hasBoxIntegral hlt BoxIntegral.IntegrationParams.Henstock rfl).unique hH

/-- **Fundamental Theorem of Calculus for the Lebesgue Integral** (set-integral form on `[a, b]`):
if `a ≤ b`, `f` has within-interval derivative `f' x` at every point `x ∈ [a, b]`, and `f'` is
Lebesgue integrable on `[a, b]`, then `∫ x in Icc a b, f' x = f b - f a`. -/
theorem setIntegral_Icc_eq_sub_of_hasDerivWithinAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hint : IntegrableOn f' (Icc a b) volume) :
    ∫ x in Icc a b, f' x = f b - f a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hab hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint)

/-! ### Section 4, Elementary Change of Variable with a Primitive (Lemma 3) -/

/-- **Elementary Change of Variable Theorem for the Riemann Integral** (Lemma 3):
if `f` admits a primitive on an interval `I`, `φ : [α, β] → I` (`α ≤ β`) is continuous on
`[α, β]` and differentiable on `(α, β)`, `f` is Riemann integrable on the closed interval `J` with
endpoints `φ α` and `φ β`, and `(f ∘ φ) * deriv φ` is Riemann integrable on `[α, β]`, then
`∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * deriv φ t`. -/
theorem changeOfVariable_of_hasPrimitiveOn {I : Set ℝ} (hI : I.OrdConnected)
    {f φ : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β) (hprim : HasPrimitiveOn f I)
    (hmap : MapsTo φ (Icc α β) I) (hcont : ContinuousOn φ (Icc α β))
    (hdiff : ∀ t ∈ Ioo α β, DifferentiableAt ℝ φ t)
    (hfJ : IsRiemannIntegrableOn f (min (φ α) (φ β)) (max (φ α) (φ β)))
    (hfφ : IsRiemannIntegrableOn (fun t ↦ f (φ t) * deriv φ t) α β) :
    ∫ x in φ α..φ β, f x = ∫ t in α..β, f (φ t) * deriv φ t := by
  rw [hasPrimitiveOn_iff] at hprim
  obtain ⟨F, hF⟩ := hprim
  have hF_J : ∫ x in φ α..φ β, f x = F (φ β) - F (φ α) := by
    have haI : φ α ∈ I := hmap (left_mem_Icc.mpr hαβ)
    have hbI : φ β ∈ I := hmap (right_mem_Icc.mpr hαβ)
    have hJsub : Icc (min (φ α) (φ β)) (max (φ α) (φ β)) ⊆ I :=
      hI.uIcc_subset haI hbI
    have hF' : IsPrimitiveOn F f (Icc (min (φ α) (φ β)) (max (φ α) (φ β))) := hF.mono hJsub
    have hmin_max :
        ∫ x in min (φ α) (φ β)..max (φ α) (φ β), f x =
          F (max (φ α) (φ β)) - F (min (φ α) (φ β)) :=
      intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc min_le_max (isPrimitiveOn_iff.mp hF')
        (hfJ.intervalIntegrable min_le_max)
    rcases le_total (φ α) (φ β) with hle | hge
    · simpa [min_eq_left hle, max_eq_right hle] using hmin_max
    · rw [intervalIntegral.integral_symm]
      have hmm : ∫ x in φ β..φ α, f x = F (φ α) - F (φ β) := by
        simpa [min_eq_right hge, max_eq_left hge] using hmin_max
      linarith
  rw [hF_J]
  rcases hαβ.eq_or_lt with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun t ↦ f (φ t) * deriv φ t
    have hg_int : IntervalIntegrable g volume α β := hfφ.intervalIntegrable hlt.le
    have hhalf : 0 < (β - α) / 2 := half_pos (sub_pos.mpr hlt)
    have hlim_rhs : Tendsto (fun ε : ℝ ↦ F (φ (β - ε)) - F (φ (α + ε)))
        (𝓝[>] 0) (𝓝 (F (φ β) - F (φ α))) := by
      have hFφ_cont : ContinuousOn (F ∘ φ) (Icc α β) := hF.continuousOn.comp hcont hmap
      have hβ0 : Tendsto (fun ε : ℝ ↦ β - ε) (𝓝 0) (𝓝 β) := by
        simpa using (tendsto_const_nhds (x := β)).sub (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      have hα0 : Tendsto (fun ε : ℝ ↦ α + ε) (𝓝 0) (𝓝 α) := by
        simpa using (tendsto_const_nhds (x := α)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      have hβ_tend : Tendsto (fun ε : ℝ ↦ β - ε) (𝓝[>] 0) (𝓝[Icc α β] β) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hβ0.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
        exact ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩
      have hα_tend : Tendsto (fun ε : ℝ ↦ α + ε) (𝓝[>] 0) (𝓝[Icc α β] α) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hα0.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
        exact ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩
      exact ((hFφ_cont.continuousWithinAt (right_mem_Icc.mpr hlt.le)).tendsto.comp hβ_tend).sub
        ((hFφ_cont.continuousWithinAt (left_mem_Icc.mpr hlt.le)).tendsto.comp hα_tend)
    have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ t in (α + ε)..(β - ε), g t)
        (𝓝[>] 0) (𝓝 (∫ t in α..β, g t)) := by
      have hprim_cont :=
        (intervalIntegral.continuousOn_primitive
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mp hg_int)).congr
            fun _ hy ↦ intervalIntegral.integral_of_le hy.1
      have hβ0 : Tendsto (fun ε : ℝ ↦ β - ε) (𝓝 0) (𝓝 β) := by
        simpa using (tendsto_const_nhds (x := β)).sub (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      have hα0 : Tendsto (fun ε : ℝ ↦ α + ε) (𝓝 0) (𝓝 α) := by
        simpa using (tendsto_const_nhds (x := α)).add (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      have hβ_tend : Tendsto (fun ε : ℝ ↦ β - ε) (𝓝[>] 0) (𝓝[Icc α β] β) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hβ0.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
        exact ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩
      have hα_tend : Tendsto (fun ε : ℝ ↦ α + ε) (𝓝[>] 0) (𝓝[Icc α β] α) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hα0.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
        exact ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩
      have h1 : Tendsto (fun ε : ℝ ↦ ∫ t in α..(β - ε), g t)
          (𝓝[>] 0) (𝓝 (∫ t in α..β, g t)) :=
        (hprim_cont β (right_mem_Icc.mpr hlt.le)).tendsto.comp hβ_tend
      have h2 : Tendsto (fun ε : ℝ ↦ ∫ t in α..(α + ε), g t)
          (𝓝[>] 0) (𝓝 (∫ t in α..α, g t)) :=
        (hprim_cont α (left_mem_Icc.mpr hlt.le)).tendsto.comp hα_tend
      have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ∫ t in (α + ε)..(β - ε), g t =
            (∫ t in α..(β - ε), g t) - (∫ t in α..(α + ε), g t) := by
        filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
        have hα_mem : α + ε ∈ uIcc α β := by
          rw [uIcc_of_le hlt.le]; exact ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩
        have hβ_mem : β - ε ∈ uIcc α β := by
          rw [uIcc_of_le hlt.le]; exact ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hα_mem))
          (hg_int.mono_set (uIcc_subset_uIcc hα_mem hβ_mem))
        linarith
      rw [tendsto_congr' heq]
      simpa using h1.sub h2
    have hev_eq : (fun ε : ℝ ↦ ∫ t in (α + ε)..(β - ε), g t) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ ↦ F (φ (β - ε)) - F (φ (α + ε))) := by
      filter_upwards [Ioo_mem_nhdsGT hhalf] with ε hε
      have hα_mem : α + ε ∈ uIcc α β := by
        rw [uIcc_of_le hlt.le]; exact ⟨by linarith [hε.1], by linarith [hε.1, hε.2]⟩
      have hβ_mem : β - ε ∈ uIcc α β := by
        rw [uIcc_of_le hlt.le]; exact ⟨by linarith [hε.1, hε.2], by linarith [hε.1]⟩
      have hsub_le : α + ε ≤ β - ε := by linarith [hε.1, hε.2]
      have hcomp_deriv := hF.hasDerivAt_comp (hmap.mono Ioo_subset_Icc_self Subset.rfl)
        (fun t ht ↦ (hdiff t ht).hasDerivAt)
      have hd_sub : ∀ t ∈ Icc (α + ε) (β - ε),
          HasDerivWithinAt (F ∘ φ) (g t) (Icc (α + ε) (β - ε)) t :=
        fun t ht ↦
          (hcomp_deriv t ⟨by linarith [hε.1, ht.1], by linarith [hε.1, ht.2]⟩).hasDerivWithinAt
      exact intervalIntegral_eq_sub_of_hasDerivWithinAt_Icc hsub_le hd_sub
        (hg_int.mono_set (uIcc_subset_uIcc hα_mem hβ_mem))
    exact (tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs).symm

/-! ### Section 4, Openness Lemma (Lemma 5) -/

/-- Quantitative local openness around a non-critical interior point: if `φ : ℝ → ℝ` is continuous
on `[α, β]` and differentiable at `p ∈ (α, β)` with `deriv φ p ≠ 0`, then there exists `r > 0` such
that every target perturbation `|h| < r` is realized at some `p + κ ∈ (α, β)` satisfying
`φ (p + κ) = φ p + h` and `|κ| ≤ (2 / |deriv φ p|) * |h|`. -/
theorem exists_offset_apply_eq_add_of_deriv_ne_zero {φ : ℝ → ℝ} {α β p : ℝ}
    (hcont : ContinuousOn φ (Icc α β)) (hp : p ∈ Ioo α β) (hdiff : DifferentiableAt ℝ φ p)
    (hderiv : deriv φ p ≠ 0) :
    ∃ r > 0, ∀ h : ℝ, |h| < r →
      ∃ κ : ℝ, p + κ ∈ Ioo α β ∧ φ (p + κ) = φ p + h ∧ |κ| ≤ (2 / |deriv φ p|) * |h| := by
  set d := deriv φ p
  have hd_abs : 0 < |d| := abs_pos.mpr hderiv
  have hslope : Tendsto (fun κ : ℝ ↦ κ⁻¹ * (φ (p + κ) - φ p)) (𝓝[≠] 0) (𝓝 d) := by
    simpa only [smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hslope.eventually (Metric.ball_mem_nhds d (half_pos hd_abs)))
  have hnear : ∀ κ : ℝ, κ ≠ 0 → |κ| < δ₁ →
      |(φ (p + κ) - φ p) / κ - d| < |d| / 2 := by
    intro κ hκ₀ hκδ
    have hmem : κ ∈ Metric.ball 0 δ₁ ∩ {0}ᶜ :=
      ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hκδ, hκ₀⟩
    simpa only [mem_ofPred_eq, Real.dist_eq, div_eq_inv_mul] using hδ₁ hmem
  let δ : ℝ := min (δ₁ / 2) (min (p - α) (β - p) / 2)
  have hδ_pos : 0 < δ := by
    refine lt_min (half_pos hδ₁_pos) (half_pos (lt_min ?_ ?_))
    · linarith [hp.1]
    · linarith [hp.2]
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hIcc_sub : Icc (p - δ) (p + δ) ⊆ Ioo α β := by
    intro x hx
    have hle : δ ≤ min (p - α) (β - p) / 2 := min_le_right _ _
    have hm1 : min (p - α) (β - p) ≤ p - α := min_le_left _ _
    have hm2 : min (p - α) (β - p) ≤ β - p := min_le_right _ _
    exact ⟨by linarith [hp.1, hx.1], by linarith [hp.2, hx.2]⟩
  have hcont_δ : ContinuousOn φ (Icc (p - δ) (p + δ)) :=
    hcont.mono (hIcc_sub.trans Ioo_subset_Icc_self)
  have hbound : ∀ κ : ℝ, |κ| ≤ δ → |κ| ≤ (2 / |d|) * |φ (p + κ) - φ p| := by
    intro κ hκ
    by_cases hκ₀ : κ = 0
    · simp [hκ₀]
    · have hκ_pos : 0 < |κ| := abs_pos.mpr hκ₀
      have hn := hnear κ hκ₀ (hκ.trans_lt hδ_lt_δ₁)
      have htri : |d| - |(φ (p + κ) - φ p) / κ| ≤ |(φ (p + κ) - φ p) / κ - d| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub d ((φ (p + κ) - φ p) / κ)
      have hquo : |d| / 2 ≤ |φ (p + κ) - φ p| / |κ| := by
        rw [← abs_div]
        linarith
      rw [div_le_div_iff₀ zero_lt_two hκ_pos] at hquo
      rw [div_mul_eq_mul_div, le_div_iff₀ hd_abs]
      linarith
  let r : ℝ := (|d| / 2) * δ
  have hr_pos : 0 < r := mul_pos (half_pos hd_abs) hδ_pos
  refine ⟨r, hr_pos, fun h hh ↦ ?_⟩
  have hpos_δ := hnear δ hδ_pos.ne' (by rwa [abs_of_pos hδ_pos])
  have hneg_δ := hnear (-δ) (neg_ne_zero.mpr hδ_pos.ne')
    (by rwa [abs_neg, abs_of_pos hδ_pos])
  have hp_neg_eq : p + -δ = p - δ := by ring
  rcases lt_or_gt_of_ne hderiv with hd_neg | hd_pos
  · have hd_abs_eq : |d| = -d := abs_of_neg hd_neg
    have hq_pos : (φ (p + δ) - φ p) / δ < d / 2 := by
      have := (abs_lt.mp hpos_δ).2
      linarith
    have hq_neg : (φ (p - δ) - φ p) / (-δ) < d / 2 := by
      rw [← hp_neg_eq]
      have := (abs_lt.mp hneg_δ).2
      linarith
    have hval_right : φ (p + δ) < φ p - r := by
      have hmul : φ (p + δ) - φ p < (d / 2) * δ := (div_lt_iff₀ hδ_pos).mp hq_pos
      have hr_eq : r = -(d / 2) * δ := by simp only [r, hd_abs_eq]; ring
      linarith
    have hval_left : φ p + r < φ (p - δ) := by
      have hneg : -δ < 0 := neg_lt_zero.mpr hδ_pos
      have hmul : (d / 2) * (-δ) < φ (p - δ) - φ p := (div_lt_iff_of_neg hneg).mp hq_neg
      have hr_eq : r = -(d / 2) * δ := by simp only [r, hd_abs_eq]; ring
      linarith
    have hh_mem : φ p + h ∈ Icc (φ (p + δ)) (φ (p - δ)) := by
      rw [abs_lt] at hh
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' (by linarith) hcont_δ hh_mem
    refine ⟨x - p, ?_, ?_, ?_⟩
    · simpa only [add_sub_cancel] using hIcc_sub hx_mem
    · simpa only [add_sub_cancel] using hx_eq
    · have hκ_le : |x - p| ≤ δ := abs_le.mpr ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
      have hb := hbound (x - p) hκ_le
      simpa only [add_sub_cancel, hx_eq, add_sub_cancel_left] using hb
  · have hd_abs_eq : |d| = d := abs_of_pos hd_pos
    have hq_pos : d / 2 < (φ (p + δ) - φ p) / δ := by
      have := (abs_lt.mp hpos_δ).1
      linarith
    have hq_neg : d / 2 < (φ (p - δ) - φ p) / (-δ) := by
      rw [← hp_neg_eq]
      have := (abs_lt.mp hneg_δ).1
      linarith
    have hval_right : φ p + r < φ (p + δ) := by
      have hmul : (d / 2) * δ < φ (p + δ) - φ p := (lt_div_iff₀ hδ_pos).mp hq_pos
      have hr_eq : r = (d / 2) * δ := by simp only [r, hd_abs_eq]
      linarith
    have hval_left : φ (p - δ) < φ p - r := by
      have hneg : -δ < 0 := neg_lt_zero.mpr hδ_pos
      have hmul : φ (p - δ) - φ p < (d / 2) * (-δ) := (lt_div_iff_of_neg hneg).mp hq_neg
      have hr_eq : r = (d / 2) * δ := by simp only [r, hd_abs_eq]
      linarith
    have hh_mem : φ p + h ∈ Icc (φ (p - δ)) (φ (p + δ)) := by
      rw [abs_lt] at hh
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc (by linarith) hcont_δ hh_mem
    refine ⟨x - p, ?_, ?_, ?_⟩
    · simpa only [add_sub_cancel] using hIcc_sub hx_mem
    · simpa only [add_sub_cancel] using hx_eq
    · have hκ_le : |x - p| ≤ δ := abs_le.mpr ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
      have hb := hbound (x - p) hκ_le
      simpa only [add_sub_cancel, hx_eq, add_sub_cancel_left] using hb

/-! ### Section 4, Saks's Theorem on Critical Points and Cantor Counterexample (Lemma 6) -/

private lemma ordConnected_sdiff_interior_countable {I : Set ℝ} (hI : I.OrdConnected) :
    (I \ interior I).Countable := by
  have hmid : ∀ ⦃x y z : ℝ⦄, x ∈ I → z ∈ I → x < y → y < z → y ∈ interior I :=
    fun x y z hx hz hxy hyz ↦ mem_interior.mpr
      ⟨Ioo x z, Ioo_subset_Icc_self.trans (hI.out hx hz), isOpen_Ioo, ⟨hxy, hyz⟩⟩
  rcases (I \ interior I).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]
    exact countable_empty
  · have hleft : ((I \ interior I) ∩ Iio x₀).Subsingleton := by
      intro y₁ hy₁ y₂ hy₂
      rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
      · exact False.elim (hy₂.1.2 (hmid hy₁.1.1 hx₀.1 hlt hy₂.2))
      · rfl
      · exact False.elim (hy₁.1.2 (hmid hy₂.1.1 hx₀.1 hgt hy₁.2))
    have hright : ((I \ interior I) ∩ Ioi x₀).Subsingleton := by
      intro z₁ hz₁ z₂ hz₂
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · exact False.elim (hz₁.1.2 (hmid hx₀.1 hz₂.1.1 hz₁.2 hlt))
      · rfl
      · exact False.elim (hz₂.1.2 (hmid hx₀.1 hz₁.1.1 hz₂.2 hgt))
    have hsub : I \ interior I ⊆
        ((I \ interior I) ∩ Iio x₀) ∪ {x₀} ∪ ((I \ interior I) ∩ Ioi x₀) := by
      intro x hx
      rcases lt_trichotomy x x₀ with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hx, hlt⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hx, hgt⟩
    exact ((hleft.countable.union (countable_singleton x₀)).union hright.countable).mono hsub

/-- **Saks's Theorem on Critical Points** (two-sided differentiability form): if `φ : ℝ → ℝ` is
differentiable at every point of an arbitrary subset `T ⊆ ℝ` and `deriv φ x = 0` for almost every
`x ∈ T`, then the image `φ '' T` has Lebesgue measure zero. -/
theorem volume_image_eq_zero_of_differentiableAt_of_ae_deriv_eq_zero {φ : ℝ → ℝ} {T : Set ℝ}
    (hdiff : ∀ x ∈ T, DifferentiableAt ℝ φ x)
    (hzero : ∀ᵐ x ∂volume, x ∈ T → deriv φ x = 0) :
    volume (φ '' T) = 0 := by
  let T₀ : Set ℝ := {x ∈ T | HasDerivAt φ 0 x}
  let N : Set ℝ := {x ∈ T | ¬ HasDerivAt φ 0 x}
  have hcov : φ '' T ⊆ φ '' T₀ ∪ φ '' N := by
    rintro _ ⟨x, hxT, rfl⟩
    by_cases hx0 : HasDerivAt φ 0 x
    · exact Or.inl ⟨x, ⟨hxT, hx0⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hxT, hx0⟩, rfl⟩
  have hT₀_null : volume (φ '' T₀) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx ↦ hx.2.hasDerivWithinAt.hasFDerivWithinAt)
      (fun _ _ ↦ ContinuousLinearMap.det_toSpanSingleton (0 : ℝ))
  have hN_vol : volume N = 0 := by
    refine measure_mono_null (s := N) (t := {x | ¬ (x ∈ T → deriv φ x = 0)}) (fun x hx himp ↦ ?_)
      (ae_iff.mp hzero)
    exact hx.2 (himp hx.1 ▸ (hdiff x hx.1).hasDerivAt)
  have hN_diff : DifferentiableOn ℝ φ N := fun x hx ↦ (hdiff x hx.1).differentiableWithinAt
  have hN_null : volume (φ '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hN_diff hN_vol
  exact measure_mono_null hcov (measure_union_null hT₀_null hN_null)

/-- **Saks's Theorem on Critical Points** (interval within-set differentiability form): if `I ⊆ ℝ`
is an order-connected set (an interval), `T ⊆ I`, `φ` is differentiable within `I` at every point
of `T`, and `derivWithin φ I x = 0` for almost every `x ∈ T`, then `φ '' T` has Lebesgue measure
zero. -/
theorem volume_image_eq_zero_of_differentiableWithinAt_of_ae_derivWithin_eq_zero {φ : ℝ → ℝ}
    {I T : Set ℝ} (hI : I.OrdConnected) (hT : T ⊆ I)
    (hdiff : ∀ x ∈ T, DifferentiableWithinAt ℝ φ I x)
    (hzero : ∀ᵐ x ∂volume, x ∈ T → derivWithin φ I x = 0) :
    volume (φ '' T) = 0 := by
  have hcov : φ '' T ⊆ φ '' (T ∩ interior I) ∪ φ '' (T \ interior I) := by
    rintro _ ⟨x, hxT, rfl⟩
    by_cases hxI : x ∈ interior I
    · exact Or.inl ⟨x, ⟨hxT, hxI⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hxT, hxI⟩, rfl⟩
  have hint_null : volume (φ '' (T ∩ interior I)) = 0 := by
    refine volume_image_eq_zero_of_differentiableAt_of_ae_deriv_eq_zero
      (fun x hx ↦ (hdiff x hx.1).differentiableAt (mem_interior_iff_mem_nhds.mp hx.2)) ?_
    filter_upwards [hzero] with x hx hxmem
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxmem.2)]
    exact hx hxmem.1
  have hbd_cnt : (φ '' (T \ interior I)).Countable :=
    ((ordConnected_sdiff_interior_countable hI).mono (sdiff_le_sdiff_right hT)).image φ
  exact measure_mono_null hcov (measure_union_null hint_null (hbd_cnt.measure_zero volume))

/-- The Cantor–Lebesgue function has derivative `0` at almost every point of `[0, 1]`. -/
theorem ae_hasDerivAt_zero_cantorFunction_Icc :
    ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 → HasDerivAt TauCeti.cantorFunction 0 x :=
  TauCeti.ae_hasDerivAt_cantorFunction.mono fun _ hx _ ↦ hx

/-- The derivative `deriv TauCeti.cantorFunction` vanishes almost everywhere on `[0, 1]`. -/
theorem ae_deriv_eq_zero_cantorFunction_Icc :
    ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 → deriv TauCeti.cantorFunction x = 0 :=
  ae_hasDerivAt_zero_cantorFunction_Icc.mono fun _ hx hmem ↦ (hx hmem).deriv

/-- The within-interval derivative `derivWithin TauCeti.cantorFunction (Icc 0 1)` vanishes almost
everywhere on `[0, 1]`. -/
theorem ae_derivWithin_eq_zero_cantorFunction_Icc :
    ∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 →
      derivWithin TauCeti.cantorFunction (Icc (0 : ℝ) 1) x = 0 := by
  have hnot0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
  have hnot1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [ae_hasDerivAt_zero_cantorFunction_Icc, hnot0, hnot1] with x hx hx0 hx1 hmem
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 x :=
    Icc_mem_nhds (lt_of_le_of_ne hmem.1 hx0.symm) (lt_of_le_of_ne hmem.2 hx1)
  rw [derivWithin_of_mem_nhds hnhds]
  exact (hx hmem).deriv

/-- The Cantor–Lebesgue function maps `[0, 1]` onto a set of Lebesgue measure `1`. -/
theorem volume_image_cantorFunction_Icc_eq_one :
    volume (TauCeti.cantorFunction '' Icc (0 : ℝ) 1) = 1 := by
  have himg : TauCeti.cantorFunction '' Icc (0 : ℝ) 1 = Icc 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨TauCeti.cantorFunction_nonneg x, TauCeti.cantorFunction_le_one x⟩
    · simpa only [TauCeti.cantorFunction_zero, TauCeti.cantorFunction_one] using
        intermediate_value_Icc (zero_le_one' ℝ) TauCeti.continuous_cantorFunction.continuousOn
  rw [himg, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Counterexample to the unguarded critical-point statement without pointwise differentiability:
there exists a continuous function `φ : ℝ → ℝ` on `[0, 1]` having derivative `0` almost everywhere
on `[0, 1]` whose image `φ '' [0, 1]` has nonzero Lebesgue measure. -/
theorem exists_continuousOn_Icc_ae_hasDerivAt_zero_volume_image_ne_zero :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc (0 : ℝ) 1) ∧
      (∀ᵐ x ∂volume, x ∈ Icc (0 : ℝ) 1 → HasDerivAt φ 0 x) ∧
      volume (φ '' Icc (0 : ℝ) 1) ≠ 0 :=
  ⟨TauCeti.cantorFunction, TauCeti.continuous_cantorFunction.continuousOn,
    ae_hasDerivAt_zero_cantorFunction_Icc,
    by rw [volume_image_cantorFunction_Icc_eq_one]; exact one_ne_zero⟩

end Papers.arxiv_2502_12679
