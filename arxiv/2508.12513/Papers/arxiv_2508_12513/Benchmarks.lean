module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, "Anderson Acceleration For
   Perturbed Newton Methods", arXiv:2508.12513, https://arxiv.org/abs/2508.12513, DOI:
   https://doi.org/10.3934/acse.2025024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12513.Superlinear
public import Papers.arxiv_2508_12513.TwoRegularPNM
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Numerical Benchmark Models: Chandrasekhar H-Equation, Coanda Channel, and AALM Problems

Formalizes Section 5 of Matt Dallas, *Anderson Acceleration For Perturbed Newton Methods*
(`arXiv:2508.12513`) under standard Lean axioms:
1. **Chandrasekhar $H$-equation** (Section 5.1, `subsec:chand`, `eq:ch`, `eq:discretized-ch`).
2. **Coanda channel flow** (Section 5.2, `subsec:coanda`, `eq:coanda-model`) and $\mathbb{Z}_2$
   mirror symmetry about $y = 3.75$.
3. **AALM benchmarks Beh1–Beh4** (Section 5.3, `subsec:aalm`): minima, gradient residuals, and
   `Optimization.IsLocalErrorBoundOn` estimates.

## Source correspondence
- Section 5.1 (`subsec:chand`, lines 411–429): `chandrasekharContResidual`..`isTwoRegularAt_...`.
- Section 5.2 (`subsec:coanda`, lines 499–535):
  `coandaInletSpeed`..`isCoandaSteadyNS_coandaReflect`.
- Section 5.3 (`subsec:aalm`, lines 552–563, Beh1–Beh4): `beh1Map`..`beh4Map_errorBound`.

## Formalization Notes
None in this module.
-/

public section
namespace Papers.arxiv_2508_12513
open Filter Topology PaperLib
open scoped ContDiff Gradient InnerProductSpace

section Section51Chandrasekhar

/-- Continuous Chandrasekhar $H$-equation residual on $[0, 1]$, clamped via `Set.projIcc`. -/
noncomputable def chandrasekharContResidual (ωBar : ℝ) (H : C(Set.Icc (0 : ℝ) 1, ℝ))
    (x : ℝ) : ℝ :=
  H (Set.projIcc 0 1 zero_le_one x) - (1 - (ωBar / 2) *
    ∫ s in (0 : ℝ)..1, (x * H (Set.projIcc 0 1 zero_le_one s)) / (x + s))⁻¹
theorem chandrasekharContResidual_def (ωBar : ℝ) (H : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : ℝ) :
    chandrasekharContResidual ωBar H x = H (Set.projIcc 0 1 zero_le_one x) - (1 - (ωBar / 2) *
      ∫ s in (0 : ℝ)..1, (x * H (Set.projIcc 0 1 zero_le_one s)) / (x + s))⁻¹ := by rfl
@[simp] theorem chandrasekharContResidual_apply_of_mem (ωBar : ℝ)
    (H : C(Set.Icc (0 : ℝ) 1, ℝ)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    chandrasekharContResidual ωBar H x = H ⟨x, hx⟩ - (1 - (ωBar / 2) *
      ∫ s in (0 : ℝ)..1, (x * H (Set.projIcc 0 1 zero_le_one s)) / (x + s))⁻¹ := by
  rw [chandrasekharContResidual_def, Set.projIcc_of_mem zero_le_one hx]
theorem chandrasekharContResidual_zero (ωBar : ℝ) (H : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    chandrasekharContResidual ωBar H 0 = H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ - 1 := by
  rw [chandrasekharContResidual_apply_of_mem ωBar H (Set.left_mem_Icc.mpr zero_le_one)]; simp
@[simp] theorem chandrasekharContResidual_omegaBar_zero (H : C(Set.Icc (0 : ℝ) 1, ℝ))
    (x : ℝ) : chandrasekharContResidual 0 H x = H (Set.projIcc 0 1 zero_le_one x) - 1 := by
  simp [chandrasekharContResidual_def]

/-- Any solution of the continuous Chandrasekhar $H$-equation on $[0, 1]$ satisfies $H(0) = 1$. -/
theorem chandrasekharContResidual_zero_eq_zero {ωBar : ℝ} {H : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hH : chandrasekharContResidual ωBar H 0 = 0) :
    H ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 1 :=
  sub_eq_zero.mp (chandrasekharContResidual_zero ωBar H ▸ hH)

/-- When $\bar{\omega} = 0$, $H \equiv 1$ is the unique root on $[0, 1]$. -/
theorem chandrasekharContResidual_omegaBar_zero_eq_zero_iff (H : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, chandrasekharContResidual 0 H x = 0) ↔
      H = ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1 := by
  refine ⟨fun h ↦ ?_, fun h x hx ↦ by subst h; simp⟩
  ext ⟨x, hx⟩; have hx0 := h x hx
  rwa [chandrasekharContResidual_omegaBar_zero, Set.projIcc_of_mem zero_le_one hx, sub_eq_zero]
    at hx0

/-- Composite midpoint quadrature node $t_j = (2j + 1)/(2N)$ for 0-based `j : Fin N`. -/
noncomputable def chandrasekharNode (N : ℕ) (j : Fin N) : ℝ := (2 * (j : ℝ) + 1) / (2 * (N : ℝ))
theorem chandrasekharNode_def (N : ℕ) (j : Fin N) :
    chandrasekharNode N j = (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) := by rfl
theorem chandrasekharNode_pos {N : ℕ} (j : Fin N) : 0 < chandrasekharNode N j := by
  rw [chandrasekharNode_def]; have : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos; positivity
theorem chandrasekharNode_lt_one {N : ℕ} (j : Fin N) : chandrasekharNode N j < 1 := by
  rw [chandrasekharNode_def]; have hN : (0 : ℝ) < N := Nat.cast_pos.mpr j.pos
  have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  rw [div_lt_one (by positivity)]; linarith
@[simp] theorem chandrasekharNode_one_zero : chandrasekharNode 1 0 = 1 / 2 := by
  norm_num [chandrasekharNode_def]

/-- Discretized Chandrasekhar $H$-equation residual via $N$-point midpoint quadrature. -/
noncomputable def chandrasekharDiscreteMap (N : ℕ) (ωBar : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun j ↦ x j - (1 - (ωBar / (2 * (N : ℝ))) * ∑ i : Fin N,
    (chandrasekharNode N j * x i) / (chandrasekharNode N j + chandrasekharNode N i))⁻¹
theorem chandrasekharDiscreteMap_def (N : ℕ) (ωBar : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    chandrasekharDiscreteMap N ωBar x = WithLp.toLp 2 fun j ↦
      x j - (1 - (ωBar / (2 * (N : ℝ))) * ∑ i : Fin N,
        (chandrasekharNode N j * x i) / (chandrasekharNode N j + chandrasekharNode N i))⁻¹ := by
  rfl
@[simp] theorem chandrasekharDiscreteMap_apply (N : ℕ) (ωBar : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    chandrasekharDiscreteMap N ωBar x j = x j - (1 - (ωBar / (2 * (N : ℝ))) * ∑ i : Fin N,
      (chandrasekharNode N j * x i) / (chandrasekharNode N j + chandrasekharNode N i))⁻¹ := by
  rfl
theorem chandrasekharDiscreteMap_omegaBar_zero (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    chandrasekharDiscreteMap N 0 x = x - WithLp.toLp 2 (fun _ ↦ 1) := by ext j; simp
theorem chandrasekharDiscreteMap_omegaBar_zero_eq_zero_iff (N : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) :
    chandrasekharDiscreteMap N 0 x = 0 ↔ x = WithLp.toLp 2 (fun _ ↦ 1) := by
  rw [chandrasekharDiscreteMap_omegaBar_zero, sub_eq_zero]
theorem fderiv_chandrasekharDiscreteMap_omegaBar_zero (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (chandrasekharDiscreteMap N 0) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
  rw [show chandrasekharDiscreteMap N 0 =
      fun y : EuclideanSpace ℝ (Fin N) ↦ y - WithLp.toLp 2 (fun _ ↦ 1) from
    funext (chandrasekharDiscreteMap_omegaBar_zero N)]
  exact ((hasFDerivAt_id x).sub_const _).fderiv
theorem isInvertible_fderiv_chandrasekharDiscreteMap_omegaBar_zero (N : ℕ) :
    (fderiv ℝ (chandrasekharDiscreteMap N 0) (WithLp.toLp 2 (fun _ ↦ 1))).IsInvertible := by
  rw [fderiv_chandrasekharDiscreteMap_omegaBar_zero]
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (ContinuousLinearMap.id_comp _) (ContinuousLinearMap.id_comp _)

/-- Discrete conservation identity for any root of `chandrasekharDiscreteMap N ωBar` with $N > 0$
and nonvanishing denominators: $(1 - \frac{\bar{\omega}}{2N} \sum_j x_j)^2 = 1 - \bar{\omega}$. -/
theorem chandrasekharDiscreteMap_conservation {N : ℕ} (hN : 0 < N) {ωBar : ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : chandrasekharDiscreteMap N ωBar x = 0)
    (hden : ∀ j : Fin N, 1 - (ωBar / (2 * (N : ℝ))) * ∑ i : Fin N,
      (chandrasekharNode N j * x i) / (chandrasekharNode N j + chandrasekharNode N i) ≠ 0) :
    (1 - (ωBar / (2 * (N : ℝ))) * ∑ j : Fin N, x j) ^ 2 = 1 - ωBar := by
  let t := chandrasekharNode N
  let S := ∑ j : Fin N, ∑ i : Fin N, (t j * x j * x i) / (t j + t i)
  have hrow : ∀ j : Fin N,
      x j - (ωBar / (2 * (N : ℝ))) * ∑ i : Fin N, (t j * x j * x i) / (t j + t i) = 1 := by
    intro j; have hxj : chandrasekharDiscreteMap N ωBar x j = 0 := by rw [hx]; rfl
    have hm := (sub_eq_zero.mp (chandrasekharDiscreteMap_apply N ωBar x j ▸ hxj)) ▸
      inv_mul_cancel₀ (hden j)
    rw [mul_sub, mul_one, mul_left_comm, Finset.mul_sum] at hm
    rwa [Finset.sum_congr rfl fun i _ ↦ (by ring :
      x j * ((t j * x i) / (t j + t i)) = (t j * x j * x i) / (t j + t i))] at hm
  have hsum : (∑ j : Fin N, x j) - (ωBar / (2 * (N : ℝ))) * S = (N : ℝ) := by
    simpa [Finset.sum_sub_distrib, ← Finset.mul_sum] using
      Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hrow j
  have h2S : 2 * S = (∑ j : Fin N, x j) ^ 2 := by
    have hswap : S = ∑ j : Fin N, ∑ i : Fin N, (t i * x j * x i) / (t j + t i) := by
      dsimp only [S]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have ht (j i : Fin N) :
        (t j * x j * x i) / (t j + t i) + (t i * x j * x i) / (t j + t i) = x j * x i := by
      have hp : t j + t i ≠ 0 := (add_pos (chandrasekharNode_pos j) (chandrasekharNode_pos i)).ne'
      field_simp [hp]
    rw [two_mul]; (conv_lhs => rhs; rw [hswap]); dsimp only [S]
    simp_rw [← Finset.sum_add_distrib, ht, ← Finset.sum_mul_sum, ← sq]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hmul := congrArg (fun z ↦ (ωBar / (N : ℝ)) * z) hsum
  rw [show S = (∑ j : Fin N, x j) ^ 2 / 2 by linarith] at hmul
  rw [show (1 - (ωBar / (2 * (N : ℝ))) * ∑ j : Fin N, x j) ^ 2 = 1 - (ωBar / (N : ℝ)) *
      ((∑ j : Fin N, x j) - (ωBar / (2 * (N : ℝ))) * ((∑ j : Fin N, x j) ^ 2 / 2)) from by
    field_simp [hN_ne]; ring, hmul]; field_simp [hN_ne]

/-- At $\bar{\omega} = 1$, every root with nonvanishing denominators satisfies
$\sum_{j=1}^N x_j = 2N$. -/
theorem chandrasekharDiscreteMap_sum_eq_two_mul_of_one {N : ℕ} (hN : 0 < N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : chandrasekharDiscreteMap N 1 x = 0)
    (hden : ∀ j : Fin N, 1 - (1 / (2 * (N : ℝ))) * ∑ i : Fin N,
      (chandrasekharNode N j * x i) / (chandrasekharNode N j + chandrasekharNode N i) ≠ 0) :
    ∑ j : Fin N, x j = 2 * (N : ℝ) := by
  have hcons := chandrasekharDiscreteMap_conservation hN hx hden
  rw [sub_self, sq_eq_zero_iff, sub_eq_zero] at hcons
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp [hN_ne] at hcons; linarith

private lemma chandrasekhar11_formula (x : EuclideanSpace ℝ (Fin 1)) :
    chandrasekharDiscreteMap 1 1 x = (x 0 - (1 - x 0 / 4)⁻¹) • EuclideanSpace.single 0 1 := by
  ext j; fin_cases j; simp [chandrasekharDiscreteMap_apply]; ring_nf
private lemma chandrasekhar11_fderivAt (x : EuclideanSpace ℝ (Fin 1)) (hx : 1 - x 0 / 4 ≠ 0) :
    fderiv ℝ (chandrasekharDiscreteMap 1 1) x =
      ((1 - (1 / 4 : ℝ) * ((1 - x 0 / 4) ^ 2)⁻¹) •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single 0 1) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t / 4) (-1 / 4 : ℝ) (x 0) := by
    convert (hasDerivAt_id' (x 0) |>.div_const 4).const_sub 1 using 1; ring
  have hd : HasDerivAt (fun t : ℝ ↦ t - (1 - t / 4)⁻¹)
      (1 - (1 / 4) * ((1 - x 0 / 4) ^ 2)⁻¹) (x 0) := by
    convert (hasDerivAt_id' (x 0)).sub (hlin.inv hx) using 1; ring
  rw [show chandrasekharDiscreteMap 1 1 =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ ((fun t : ℝ ↦ t - (1 - t / 4)⁻¹) ∘ p0) y •
        EuclideanSpace.single 0 1 from funext chandrasekhar11_formula,
    ((hd.comp_hasFDerivAt x p0.hasFDerivAt).smul_const _).fderiv]
theorem chandrasekharDiscreteMap_one_one_root :
    chandrasekharDiscreteMap 1 1 (WithLp.toLp 2 ![(2 : ℝ)]) = 0 := by
  rw [chandrasekhar11_formula]; norm_num
theorem fderiv_chandrasekharDiscreteMap_one_one_root :
    fderiv ℝ (chandrasekharDiscreteMap 1 1) (WithLp.toLp 2 ![(2 : ℝ)]) = 0 := by
  have h2 : (WithLp.toLp 2 ![(2 : ℝ)]) 0 = 2 := rfl
  rw [chandrasekhar11_fderivAt _ (by rw [h2]; norm_num), h2]; ext u i; fin_cases i; simp; norm_num

/-- At $N = 1$, $\bar{\omega} = 1$, `chandrasekharDiscreteMap 1 1` is $2$-regular at
$x^* = (2)$ along $v^* = e_0$. -/
theorem isTwoRegularAt_chandrasekharDiscreteMap_one_one :
    TwoRegularity.IsTwoRegularAt (chandrasekharDiscreteMap 1 1) (WithLp.toLp 2 ![(2 : ℝ)])
      (EuclideanSpace.single 0 1) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
  have hev : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (1 - (1 / 4 : ℝ) * ((1 - p0 x / 4) ^ 2)⁻¹) • p0.smulRight e0) =ᶠ[𝓝 xStar]
      fderiv ℝ (chandrasekharDiscreteMap 1 1) := by
    filter_upwards [(isOpen_ne.preimage
      (continuous_const.sub (p0.continuous.div_const 4))).mem_nhds
      (by change (1 : ℝ) - 2 / 4 ≠ 0; norm_num)] with x hx
    rw [chandrasekhar11_fderivAt x hx]; ext u i; fin_cases i; simp [p0, e0]
  have hf2 : fderiv ℝ (fderiv ℝ (chandrasekharDiscreteMap 1 1)) xStar =
      ((-1 : ℝ) • p0).smulRight (p0.smulRight e0) := by
    have hl : HasDerivAt (fun u : ℝ ↦ 1 - u / 4) (-1 / 4 : ℝ) 2 := by
      convert (hasDerivAt_id' (2 : ℝ) |>.div_const 4).const_sub 1 using 1; ring
    have hd : HasDerivAt (fun u : ℝ ↦ 1 - (1 / 4 : ℝ) * ((1 - u / 4) ^ 2)⁻¹) (-1 : ℝ) 2 := by
      convert ((hl.pow 2).inv (by norm_num)).const_mul (1 / 4 : ℝ) |>.const_sub 1 using 1
      norm_num
    rw [← hev.fderiv_eq]
    convert ((hd.comp_hasFDerivAt xStar p0.hasFDerivAt).smul_const (p0.smulRight e0)).fderiv
      using 2; ext u v i; fin_cases i; simp [p0, e0]
  rw [TwoRegularity.isTwoRegularAt_iff, fderiv_chandrasekharDiscreteMap_one_one_root]
  have hR : (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)).rangeᗮ = ⊤ := by
    change (0 : _ →ₗ[ℝ] _).rangeᗮ = ⊤; rw [LinearMap.range_zero, Submodule.bot_orthogonal_eq_top]
  rw [show (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) +
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)).rangeᗮ.starProjection ∘L
        fderiv ℝ (fderiv ℝ (chandrasekharDiscreteMap 1 1)) xStar e0 =
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) from by
    ext u i; rw [add_apply, zero_apply, zero_add, ContinuousLinearMap.comp_apply,
      Submodule.starProjection_eq_self_iff.mpr (hR ▸ Submodule.mem_top), hf2]
    fin_cases i; simp [p0, e0]]
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (g := -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
    (by ext u i; fin_cases i; simp) (by ext u i; fin_cases i; simp)

end Section51Chandrasekhar

section Section52CoandaChannel

/-- Parabolic Coanda inlet velocity profile $u_{\mathrm{in}}(x_2) = 20(5 - x_2)(x_2 - 2.5)$. -/
def coandaInletSpeed (x₂ : ℝ) : ℝ := 20 * (5 - x₂) * (x₂ - 2.5)
theorem coandaInletSpeed_def (x₂ : ℝ) : coandaInletSpeed x₂ = 20 * (5 - x₂) * (x₂ - 2.5) := by rfl
@[simp] theorem coandaInletSpeed_left : coandaInletSpeed 2.5 = 0 := by
  norm_num [coandaInletSpeed_def]
@[simp] theorem coandaInletSpeed_right : coandaInletSpeed 5 = 0 := by
  norm_num [coandaInletSpeed_def]
theorem coandaInletSpeed_nonneg {x₂ : ℝ} (hx : x₂ ∈ Set.Icc 2.5 5) : 0 ≤ coandaInletSpeed x₂ := by
  rw [coandaInletSpeed_def]; have := sub_nonneg.mpr hx.2; have := sub_nonneg.mpr hx.1; positivity
theorem coandaInletSpeed_reflect (x₂ : ℝ) : coandaInletSpeed (7.5 - x₂) = coandaInletSpeed x₂ := by
  rw [coandaInletSpeed_def, coandaInletSpeed_def]; ring
theorem coandaInletSpeed_le_midpoint (x₂ : ℝ) : coandaInletSpeed x₂ ≤ coandaInletSpeed 3.75 := by
  rw [coandaInletSpeed_def, coandaInletSpeed_def]; linarith [sq_nonneg (x₂ - 3.75)]

/-- Planar Coanda inlet velocity field $(x_0, x_1) \mapsto (\mathbf{u}_{\mathrm{in}}(x_1), 0)$. -/
noncomputable def coandaInletVelocity : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  TauCeti.PDE.planarShearVelocity coandaInletSpeed
theorem coandaInletVelocity_def :
    coandaInletVelocity = TauCeti.PDE.planarShearVelocity coandaInletSpeed := by rfl
@[simp] theorem coandaInletVelocity_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coandaInletVelocity x 0 = coandaInletSpeed (x 1) :=
  TauCeti.PDE.planarShearVelocity_apply_zero coandaInletSpeed x
@[simp] theorem coandaInletVelocity_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    coandaInletVelocity x 1 = 0 := TauCeti.PDE.planarShearVelocity_apply_one coandaInletSpeed x
theorem isClassicalDivergenceFreeOn_coandaInletVelocity :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Set.univ coandaInletVelocity :=
  TauCeti.PDE.isClassicalDivergenceFreeOn_planarShearVelocity
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul
      (contDiff_id.sub contDiff_const)) Set.univ

/-- Boundary partition and Dirichlet/stress-free conditions for the Coanda channel, with outward
normal $e_0$ on $\Gamma_{\mathrm{out}}$. -/
def IsCoandaBoundaryValue (μ : ℝ) (Ω Γ_in Γ_wall Γ_out : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  Disjoint Γ_in Γ_wall ∧ Disjoint Γ_in Γ_out ∧ Disjoint Γ_wall Γ_out ∧
  Γ_in ∪ Γ_wall ∪ Γ_out = frontier Ω ∧
  (∀ x ∈ Γ_in, u x = coandaInletVelocity x) ∧ (∀ x ∈ Γ_wall, u x = 0) ∧
  (∀ x ∈ Γ_out, -(p x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    μ • (fderiv ℝ u x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = 0)
theorem isCoandaBoundaryValue_iff (μ : ℝ) (Ω Γ_in Γ_wall Γ_out : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsCoandaBoundaryValue μ Ω Γ_in Γ_wall Γ_out u p ↔
      Disjoint Γ_in Γ_wall ∧ Disjoint Γ_in Γ_out ∧ Disjoint Γ_wall Γ_out ∧
      Γ_in ∪ Γ_wall ∪ Γ_out = frontier Ω ∧ (∀ x ∈ Γ_in, u x = coandaInletVelocity x) ∧
      (∀ x ∈ Γ_wall, u x = 0) ∧ (∀ x ∈ Γ_out, -(p x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        μ • (fderiv ℝ u x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = 0) := Iff.rfl

/-- Classical steady incompressible Navier–Stokes boundary value problem on the Coanda channel. -/
def IsCoandaSteadyNS (μ : ℝ) (Ω Γ_in Γ_wall Γ_out : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  TauCeti.PDE.IsClassicalNavierStokesOn μ 0 Set.univ Ω (fun q ↦ u q.2) (fun q ↦ p q.2) ∧
  IsCoandaBoundaryValue μ Ω Γ_in Γ_wall Γ_out u p
theorem isCoandaSteadyNS_iff (μ : ℝ) (Ω Γ_in Γ_wall Γ_out : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsCoandaSteadyNS μ Ω Γ_in Γ_wall Γ_out u p ↔
      TauCeti.PDE.IsClassicalNavierStokesOn μ 0 Set.univ Ω (fun q ↦ u q.2) (fun q ↦ p q.2) ∧
      IsCoandaBoundaryValue μ Ω Γ_in Γ_wall Γ_out u p := Iff.rfl

/-- Linear vertical reflection $(x_0, x_1) \mapsto (x_0, -x_1)$. -/
noncomputable def coandaReflectLin :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0, -(x 1)]; invFun x := !₂[x 0, -(x 1)]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
@[simp] theorem coandaReflectLin_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectLin x 0 = x 0 := by rfl
@[simp] theorem coandaReflectLin_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectLin x 1 = -(x 1) := by rfl
@[simp] theorem coandaReflectLin_symm : coandaReflectLin.symm = coandaReflectLin := by
  ext x i; fin_cases i <;> rfl
@[simp] theorem coandaReflectLin_idem (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectLin (coandaReflectLin x) = x := coandaReflectLin.left_inv x

/-- Mirror reflection $R(x_0, x_1) = (x_0, 7.5 - x_1)$ about $y = 3.75$. -/
noncomputable def coandaReflectPt (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, 7.5 - x 1]
theorem coandaReflectPt_def (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectPt x = !₂[x 0, 7.5 - x 1] := by rfl
@[simp] theorem coandaReflectPt_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectPt x 0 = x 0 := by rfl
@[simp] theorem coandaReflectPt_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectPt x 1 = 7.5 - x 1 := by rfl
@[simp] theorem coandaReflectPt_idem (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectPt (coandaReflectPt x) = x := by ext i; fin_cases i <;> simp
theorem coandaReflectPt_involutive : Function.Involutive coandaReflectPt := coandaReflectPt_idem

private noncomputable def coandaReflectAffine :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  coandaReflectLin.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) !₂[(0 : ℝ), 7.5])
private lemma coandaReflectAffine_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectAffine x = coandaReflectPt x := by
  ext i; fin_cases i <;> simp [coandaReflectAffine, vadd_eq_add, sub_eq_add_neg, add_comm]
private lemma coandaReflectPt_eq_lin_add :
    coandaReflectPt = fun y ↦ coandaReflectLin y + !₂[(0 : ℝ), 7.5] := by
  ext y i; fin_cases i <;> simp [sub_eq_add_neg, add_comm]
theorem isometry_coandaReflectPt : Isometry coandaReflectPt :=
  (funext fun x ↦ (coandaReflectAffine_apply x).symm) ▸ coandaReflectAffine.isometry

/-- Reflected velocity field $R_* u(x) = (u_0(R x), -u_1(R x))$ under $y \mapsto 7.5 - y$. -/
noncomputable def coandaReflectVel (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[u (coandaReflectPt x) 0, -(u (coandaReflectPt x) 1)]
theorem coandaReflectVel_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectVel u x = !₂[u (coandaReflectPt x) 0, -(u (coandaReflectPt x) 1)] := by rfl
@[simp] theorem coandaReflectVel_apply_zero
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectVel u x 0 = u (coandaReflectPt x) 0 := by rfl
@[simp] theorem coandaReflectVel_apply_one
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectVel u x 1 = -(u (coandaReflectPt x) 1) := by rfl
@[simp] theorem coandaReflectVel_involutive : Function.Involutive coandaReflectVel := fun u ↦ by
  ext x i; fin_cases i <;> simp

/-- Reflected pressure field $R_* p(x) = p(R x)$ under $y \mapsto 7.5 - y$. -/
noncomputable def coandaReflectPres (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := p (coandaReflectPt x)
theorem coandaReflectPres_def (p : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    coandaReflectPres p x = p (coandaReflectPt x) := by rfl
@[simp] theorem coandaReflectPres_apply (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : coandaReflectPres p x = p (coandaReflectPt x) := by rfl
@[simp] theorem coandaReflectPres_involutive : Function.Involutive coandaReflectPres := fun p ↦ by
  ext x; simp

theorem fderiv_coandaReflectVel (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (coandaReflectVel u) x =
      coandaReflectLin.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        fderiv ℝ u (coandaReflectPt x) ∘L
        coandaReflectLin.toContinuousLinearEquiv.toContinuousLinearMap := by
  let L := coandaReflectLin.toContinuousLinearEquiv
  rw [show coandaReflectVel u = L ∘ ((fun y ↦ u (y + !₂[(0 : ℝ), 7.5])) ∘ L) from
      funext fun y ↦ by ext i; fin_cases i <;> simp [L, coandaReflectPt_eq_lin_add],
    L.comp_fderiv, L.comp_right_fderiv, fderiv_comp_add_right !₂[(0 : ℝ), 7.5],
    show (L x : EuclideanSpace ℝ (Fin 2)) + !₂[(0 : ℝ), 7.5] = coandaReflectPt x from
      congrFun coandaReflectPt_eq_lin_add.symm x]

theorem coandaReflectVel_coandaInletVelocity :
    coandaReflectVel coandaInletVelocity = coandaInletVelocity := by
  ext x i; fin_cases i <;> simp [coandaInletSpeed_reflect]
theorem pointwiseDiv_coandaReflectVel (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (coandaReflectVel u) x =
      TauCeti.PDE.pointwiseDiv u (coandaReflectPt x) := by
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, fderiv_coandaReflectVel,
    ← LinearMap.trace_conj' (fderiv ℝ u (coandaReflectPt x)).toLinearMap
      coandaReflectLin.toLinearEquiv]
  congr 1
theorem isClassicalDivergenceFreeOn_coandaReflectVel {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsym : ∀ x ∈ Ω, coandaReflectPt x ∈ Ω)
    (hdiv : TauCeti.PDE.IsClassicalDivergenceFreeOn Ω u) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (coandaReflectVel u) := by
  refine ⟨?_, fun x hx ↦ by
    rw [pointwiseDiv_coandaReflectVel]; exact hdiv.pointwiseDiv_eq_zero (hsym x hx)⟩
  rw [show coandaReflectVel u = coandaReflectLin ∘ u ∘ coandaReflectPt from
    funext fun x ↦ by ext i; fin_cases i <;> simp]
  have hR : Differentiable ℝ coandaReflectPt := coandaReflectPt_eq_lin_add ▸
    coandaReflectLin.toContinuousLinearMap.differentiable.add_const _
  exact coandaReflectLin.toContinuousLinearMap.differentiable.differentiableOn.comp
    (hdiv.differentiableOn.comp hR.differentiableOn hsym) (Set.mapsTo_univ _ _)
theorem directionalConvection_coandaReflectVel
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.directionalConvection (coandaReflectVel u) (coandaReflectVel u) x =
      coandaReflectLin (TauCeti.PDE.directionalConvection u u (coandaReflectPt x)) := by
  rw [TauCeti.PDE.directionalConvection_apply, fderiv_coandaReflectVel,
    TauCeti.PDE.directionalConvection_apply, show coandaReflectVel u x =
      coandaReflectLin (u (coandaReflectPt x)) by ext i; fin_cases i <;> simp]
  simp [coandaReflectLin_idem]
theorem laplacian_coandaReflectVel (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (coandaReflectVel u) x =
      coandaReflectLin (Laplacian.laplacian u (coandaReflectPt x)) := by
  let L := coandaReflectLin.toContinuousLinearEquiv
  rw [show coandaReflectVel u = L ∘ (u ∘ coandaReflectAffine) from
      funext fun y ↦ by ext i; fin_cases i <;> simp [L, coandaReflectAffine_apply],
    congrFun (InnerProductSpace.laplacian_CLE_comp_left (l := L)
      (f := u ∘ coandaReflectAffine)) x, Function.comp_apply,
    congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right coandaReflectAffine u) x,
    Function.comp_apply, coandaReflectAffine_apply]; rfl
theorem gradient_coandaReflectPres (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    _root_.gradient (coandaReflectPres p) x =
      coandaReflectLin (_root_.gradient p (coandaReflectPt x)) := by
  rw [show coandaReflectPres p = (fun y ↦ p (y + !₂[(0 : ℝ), 7.5])) ∘ coandaReflectLin from
      funext fun y ↦ by simp [coandaReflectPt_eq_lin_add],
    TauCeti.gradient_comp_linearIsometryEquiv_right coandaReflectLin, coandaReflectLin_symm]
  simp only [_root_.gradient, fderiv_comp_add_right, coandaReflectPt_eq_lin_add]

/-- $\mathbb{Z}_2$-equivariance of `IsCoandaSteadyNS` under reflection $y \mapsto 7.5 - y$. -/
theorem isCoandaSteadyNS_coandaReflect {μ : ℝ}
    {Ω Γ_in Γ_wall Γ_out : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : ∀ x, coandaReflectPt x ∈ Ω ↔ x ∈ Ω) (hIn : ∀ x, coandaReflectPt x ∈ Γ_in ↔ x ∈ Γ_in)
    (hWall : ∀ x, coandaReflectPt x ∈ Γ_wall ↔ x ∈ Γ_wall)
    (hOut : ∀ x, coandaReflectPt x ∈ Γ_out ↔ x ∈ Γ_out)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsCoandaSteadyNS μ Ω Γ_in Γ_wall Γ_out u p) :
    IsCoandaSteadyNS μ Ω Γ_in Γ_wall Γ_out (coandaReflectVel u) (coandaReflectPres p) := by
  rcases hsol with ⟨hns, hdis1, hdis2, hdis3, hfront, hbcIn, hbcWall, hbcOut⟩
  refine ⟨fun t _ ↦ ?_, hdis1, hdis2, hdis3, hfront, ?_, ?_, ?_⟩
  · obtain ⟨hcd, hdiv, hpdiff, hmom⟩ := hns t (Set.mem_univ t)
    have hR : ContDiff ℝ 2 coandaReflectPt := coandaReflectPt_eq_lin_add ▸
      coandaReflectLin.toContinuousLinearMap.contDiff.add contDiff_const
    refine ⟨?_, isClassicalDivergenceFreeOn_coandaReflectVel (fun x hx ↦ (hΩ x).mpr hx) hdiv,
      hpdiff.comp (hR.differentiable (by norm_num)).differentiableOn fun x hx ↦ (hΩ x).mpr hx,
      fun x hx ↦ ⟨by dsimp only; exact differentiableAt_const _, ?_⟩⟩
    · rw [show (fun x ↦ coandaReflectVel u x) = coandaReflectLin ∘ u ∘ coandaReflectPt from
        funext fun x ↦ by ext i; fin_cases i <;> simp]
      exact coandaReflectLin.toContinuousLinearMap.contDiff.comp_contDiffOn
        (hcd.comp hR.contDiffOn fun x hx ↦ (hΩ x).mpr hx)
    · obtain ⟨_, hEq⟩ := hmom (coandaReflectPt x) ((hΩ x).mpr hx); dsimp only at hEq ⊢
      rw [deriv_const, zero_add] at hEq ⊢; rw [Pi.zero_apply] at hEq
      rw [directionalConvection_coandaReflectVel, laplacian_coandaReflectVel,
        gradient_coandaReflectPres, ← map_smul, ← map_sub, ← map_add, hEq, map_zero]; rfl
  · intro x hx; rw [← coandaReflectVel_coandaInletVelocity, coandaReflectVel_def,
      coandaReflectVel_def, hbcIn _ ((hIn x).mpr hx)]
  · intro x hx; rw [coandaReflectVel_def, hbcWall _ ((hWall x).mpr hx)]
    ext i; fin_cases i <;> simp
  · intro x hx; let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he0 : coandaReflectLin e0 = e0 := by ext i; fin_cases i <;> simp [e0]
    rw [show -(coandaReflectPres p x) • e0 + μ • fderiv ℝ (coandaReflectVel u) x e0 =
        coandaReflectLin (-(p (coandaReflectPt x)) • e0 +
          μ • fderiv ℝ u (coandaReflectPt x) e0) by
      rw [coandaReflectPres_apply, fderiv_coandaReflectVel]; simp [he0],
      hbcOut _ ((hOut x).mpr hx), map_zero]

end Section52CoandaChannel

section Section53AALMBenchmarks

private noncomputable abbrev proj2₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
private noncomputable abbrev proj2₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
private lemma norm_sq_euclid2 (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma inner_euclid2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma adjoint_euclid2_eq {f₀ f₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {L₀ L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} {x g : EuclideanSpace ℝ (Fin 2)}
    (hf₀ : HasFDerivAt f₀ L₀ x) (hf₁ : HasFDerivAt f₁ L₁ x)
    (h : ∀ v, f₀ x * L₀ v + f₁ x * L₁ v = g 0 * v 0 + g 1 * v 1) :
    (fderiv ℝ (fun y ↦ !₂[f₀ y, f₁ y]) x).adjoint !₂[f₀ x, f₁ x] = g := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hf : HasFDerivAt (fun y ↦ !₂[f₀ y, f₁ y]) (L₀.smulRight e0 + L₁.smulRight e1) x := by
    convert (hf₀.smul_const e0).add (hf₁.smul_const e1) using 1
    ext y i; fin_cases i <;> simp [e0, e1]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hf.fderiv, inner_euclid2, inner_euclid2]
  simp [e0, e1, h v]
private lemma two_lt_sqrt_five : (2 : ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- First AALM least-squares benchmark map $f(x) = (x_1^2 + x_2^2 - 1, x_1^2 + x_2^2 - 9)^T$. -/
noncomputable def beh1Map (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 ^ 2 + x 1 ^ 2 - 1, x 0 ^ 2 + x 1 ^ 2 - 9]
theorem beh1Map_def (x : EuclideanSpace ℝ (Fin 2)) :
    beh1Map x = !₂[x 0 ^ 2 + x 1 ^ 2 - 1, x 0 ^ 2 + x 1 ^ 2 - 9] := by rfl
@[simp] theorem beh1Map_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    beh1Map x 0 = x 0 ^ 2 + x 1 ^ 2 - 1 := by rfl
@[simp] theorem beh1Map_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    beh1Map x 1 = x 0 ^ 2 + x 1 ^ 2 - 9 := by rfl
/-- Initial iterate $x_0 = (0, \sqrt{5} + 0.03)^T$ for `beh1Map`. -/
noncomputable def beh1Init : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.sqrt 5 + 0.03]
theorem beh1Init_def : beh1Init = !₂[0, Real.sqrt 5 + 0.03] := by rfl
/-- Nonisolated minimizer circle $X_1^* = \{x \in \mathbb{R}^2 \mid \|x\|^2 = 5\}$ for Beh1. -/
def beh1SolSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ^ 2 = 5}
theorem beh1SolSet_def : beh1SolSet = {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 = 5} := by rfl
@[simp] theorem mem_beh1SolSet_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ beh1SolSet ↔ ‖x‖ ^ 2 = 5 :=
  Iff.rfl

theorem beh1Map_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖beh1Map x‖ ^ 2 = 2 * (‖x‖ ^ 2 - 5) ^ 2 + 32 := by
  rw [norm_sq_euclid2, norm_sq_euclid2]; simp only [beh1Map_apply_zero, beh1Map_apply_one]; ring
theorem beh1Map_norm_sq_ge (x : EuclideanSpace ℝ (Fin 2)) : 32 ≤ ‖beh1Map x‖ ^ 2 := by
  rw [beh1Map_norm_sq]; linarith [sq_nonneg (‖x‖ ^ 2 - 5)]
theorem beh1Map_norm_sq_eq_iff (x : EuclideanSpace ℝ (Fin 2)) :
    ‖beh1Map x‖ ^ 2 = 32 ↔ x ∈ beh1SolSet := by
  rw [beh1Map_norm_sq, mem_beh1SolSet_iff]
  exact ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun h ↦ by rw [h]; ring⟩
theorem beh1Map_grad_residual (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ beh1Map x).adjoint (beh1Map x) = (4 * (‖x‖ ^ 2 - 5)) • x := by
  have h0 : HasFDerivAt (fun y ↦ proj2₀ y ^ 2) ((2 * proj2₀ x) • proj2₀) x := by
    simpa [smul_smul] using proj2₀.hasFDerivAt.pow 2
  have h1 : HasFDerivAt (fun y ↦ proj2₁ y ^ 2) ((2 * proj2₁ x) • proj2₁) x := by
    simpa [smul_smul] using proj2₁.hasFDerivAt.pow 2
  refine adjoint_euclid2_eq ((h0.add h1).sub_const 1) ((h0.add h1).sub_const 9) fun v ↦ ?_
  rw [norm_sq_euclid2]; simp [proj2₀, proj2₁]; ring
theorem beh1Map_grad_residual_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ beh1Map x).adjoint (beh1Map x) = 0 ↔ x = 0 ∨ x ∈ beh1SolSet := by
  rw [beh1Map_grad_residual, smul_eq_zero, mul_eq_zero, sub_eq_zero, mem_beh1SolSet_iff]
  norm_num; tauto

private lemma beh1SolSet_nonempty : beh1SolSet.Nonempty := ⟨!₂[Real.sqrt 5, 0], by
  rw [mem_beh1SolSet_iff, norm_sq_euclid2]; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]⟩
private lemma beh1Map_errorBound_of_lower {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hden : 1 / c ≤ 4 * r * (r + Real.sqrt 5)) :
    Optimization.IsLocalErrorBoundOn
      (fun x ↦ (fderiv ℝ beh1Map x).adjoint (beh1Map x)) beh1SolSet {x | r ≤ ‖x‖} c := by
  refine ⟨hc, beh1SolSet_nonempty, fun x (hrx : r ≤ ‖x‖) ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := hr.trans_le hrx; have hsum : 0 < ‖x‖ + Real.sqrt 5 := by positivity
  have hy_mem : ((Real.sqrt 5 / ‖x‖) • x) ∈ beh1SolSet := by
    rw [mem_beh1SolSet_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; field_simp [hx_pos.ne']
  have hdist : dist x ((Real.sqrt 5 / ‖x‖) • x) = |‖x‖ ^ 2 - 5| / (‖x‖ + Real.sqrt 5) := by
    rw [dist_eq_norm, show x - (Real.sqrt 5 / ‖x‖) • x = (1 - Real.sqrt 5 / ‖x‖) • x by module,
      norm_smul, Real.norm_eq_abs, eq_div_iff hsum.ne', mul_assoc,
      ← abs_of_pos (mul_pos hx_pos hsum), ← abs_mul]
    congr 1; field_simp [hx_pos.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  dsimp only; rw [beh1Map_grad_residual, norm_smul, Real.norm_eq_abs, abs_mul]
  refine (Metric.infDist_le_dist_of_mem hy_mem).trans ?_; rw [hdist, div_le_iff₀ hsum]
  have h4' : 1 ≤ c * (4 * ‖x‖ * (‖x‖ + Real.sqrt 5)) := by
    simpa [one_div, mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left
      (hden.trans (by nlinarith : 4 * r * (r + Real.sqrt 5) ≤ 4 * ‖x‖ * (‖x‖ + Real.sqrt 5))) hc.le
  rw [show |(4 : ℝ)| = 4 by norm_num]; nlinarith [abs_nonneg (‖x‖ ^ 2 - 5)]
theorem beh1Map_errorBound_annulus :
    Optimization.IsLocalErrorBoundOn
      (fun x ↦ (fderiv ℝ beh1Map x).adjoint (beh1Map x)) beh1SolSet {x | 1 ≤ ‖x‖} (1 / 12) :=
  beh1Map_errorBound_of_lower (by norm_num) one_pos (by nlinarith [two_lt_sqrt_five])
theorem beh1Map_errorBound_sixteenth :
    Optimization.IsLocalErrorBoundOn
      (fun x ↦ (fderiv ℝ beh1Map x).adjoint (beh1Map x)) beh1SolSet {x | 5 / 4 ≤ ‖x‖} (1 / 16) :=
  beh1Map_errorBound_of_lower (by norm_num) (by norm_num) (by nlinarith [two_lt_sqrt_five])
theorem beh1Map_not_errorBound_sixteenth_at_one :
    ¬ Optimization.IsLocalErrorBoundOn
      (fun x ↦ (fderiv ℝ beh1Map x).adjoint (beh1Map x)) beh1SolSet {x | 1 ≤ ‖x‖} (1 / 16) := by
  intro h; let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hx_norm : ‖x‖ = 1 := by
    nlinarith [norm_nonneg x, (by rw [norm_sq_euclid2]; norm_num [x] : ‖x‖ ^ 2 = 1)]
  have hle := h.infDist_le (by change 1 ≤ ‖x‖; rw [hx_norm])
  rw [beh1Map_grad_residual, hx_norm, norm_smul, hx_norm, Real.norm_eq_abs,
    show |(4 : ℝ) * (1 ^ 2 - 5)| = 16 by norm_num, mul_one] at hle
  have hinf : Real.sqrt 5 - 1 ≤ Metric.infDist x beh1SolSet :=
    (Metric.le_infDist beh1SolSet_nonempty).mpr fun y hy ↦ by
      have hy_norm : ‖y‖ = Real.sqrt 5 :=
        (Real.sqrt_sq (norm_nonneg y)).symm.trans (congrArg Real.sqrt (mem_beh1SolSet_iff.mp hy))
      rw [dist_comm, dist_eq_norm, ← hy_norm, ← hx_norm]; exact norm_sub_norm_le y x
  linarith [two_lt_sqrt_five]

/-- Second AALM least-squares benchmark map
$f(x) = (x_1^3 - x_1 x_2 + 1, x_1^3 + x_1 x_2 + 1)^T$. -/
noncomputable def beh2Map (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 ^ 3 - x 0 * x 1 + 1, x 0 ^ 3 + x 0 * x 1 + 1]
theorem beh2Map_def (x : EuclideanSpace ℝ (Fin 2)) :
    beh2Map x = !₂[x 0 ^ 3 - x 0 * x 1 + 1, x 0 ^ 3 + x 0 * x 1 + 1] := by rfl
@[simp] theorem beh2Map_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    beh2Map x 0 = x 0 ^ 3 - x 0 * x 1 + 1 := by rfl
@[simp] theorem beh2Map_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    beh2Map x 1 = x 0 ^ 3 + x 0 * x 1 + 1 := by rfl
/-- Initial iterate $x_0 = (0.008, 2.0)^T$ for `beh2Map`. -/
noncomputable def beh2Init : EuclideanSpace ℝ (Fin 2) := !₂[0.008, 2]
theorem beh2Init_def : beh2Init = !₂[0.008, 2] := by rfl

theorem beh2Map_root : beh2Map !₂[-1, 0] = 0 := by ext i; fin_cases i <;> norm_num [beh2Map]
theorem beh2Map_norm_sq_axis (x₂ : ℝ) : ‖beh2Map !₂[0, x₂]‖ ^ 2 = 2 := by
  rw [norm_sq_euclid2]; norm_num
theorem beh2Map_grad_residual (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ beh2Map x).adjoint (beh2Map x) =
      !₂[2 * x 0 * (3 * x 0 * (x 0 ^ 3 + 1) + x 1 ^ 2), 2 * x 0 ^ 2 * x 1] := by
  have hc : HasFDerivAt (fun y ↦ proj2₀ y ^ 3) ((3 * proj2₀ x ^ 2) • proj2₀) x := by
    simpa [smul_smul] using proj2₀.hasFDerivAt.pow 3
  have hm : HasFDerivAt (fun y ↦ proj2₀ y * proj2₁ y)
      (proj2₀ x • proj2₁ + proj2₁ x • proj2₀) x :=
    proj2₀.hasFDerivAt.mul proj2₁.hasFDerivAt
  refine adjoint_euclid2_eq ((hc.sub hm).add_const 1) ((hc.add hm).add_const 1) fun v ↦ ?_
  simp [proj2₀, proj2₁]; ring
theorem beh2Map_grad_residual_axis (x₂ : ℝ) :
    (fderiv ℝ beh2Map !₂[0, x₂]).adjoint (beh2Map !₂[0, x₂]) = 0 := by
  rw [beh2Map_grad_residual]; ext i; fin_cases i <;> simp
theorem beh2Map_norm_sq_ge_of_le {y : EuclideanSpace ℝ (Fin 2)} (x₂ : ℝ)
    (hy : 2 * |y 0| ≤ y 1 ^ 2) : ‖beh2Map !₂[0, x₂]‖ ^ 2 ≤ ‖beh2Map y‖ ^ 2 := by
  rw [beh2Map_norm_sq_axis, norm_sq_euclid2]; simp only [beh2Map_apply_zero, beh2Map_apply_one]
  have h1 : 0 ≤ y 0 ^ 4 + 2 * y 0 + y 1 ^ 2 := by
    have := sq_nonneg (y 0 ^ 2); linarith [neg_le_abs (y 0)]
  have hd : (y 0 ^ 3 - y 0 * y 1 + 1) ^ 2 + (y 0 ^ 3 + y 0 * y 1 + 1) ^ 2 - 2 =
      2 * y 0 ^ 2 * (y 0 ^ 4 + 2 * y 0 + y 1 ^ 2) := by ring
  linarith [mul_nonneg (by positivity : 0 ≤ 2 * y 0 ^ 2) h1]
theorem beh2Map_isLocalMin_axis {x₂ : ℝ} (hx₂ : x₂ ≠ 0) :
    IsLocalMin (fun y ↦ ‖beh2Map y‖ ^ 2) !₂[0, x₂] := by
  let δ := min (x₂ ^ 2 / 8) (|x₂| / 2)
  refine Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball !₂[0, x₂] δ,
    Metric.ball_mem_nhds _ (lt_min (by positivity) (by positivity)), fun y hy ↦
      beh2Map_norm_sq_ge_of_le x₂ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hy0 : |y 0| < δ := by simpa using (PiLp.norm_apply_le (y - !₂[0, x₂]) 0).trans_lt hy
  have hy1 : |y 1 - x₂| < δ := by simpa using (PiLp.norm_apply_le (y - !₂[0, x₂]) 1).trans_lt hy
  have ha : |x₂| / 2 ≤ |y 1| := by
    linarith [abs_sub_abs_le_abs_sub x₂ (y 1), abs_sub_comm x₂ (y 1),
      min_le_right (x₂ ^ 2 / 8) (|x₂| / 2)]
  rw [← sq_abs (y 1)]; nlinarith [abs_nonneg x₂, sq_abs x₂, min_le_left (x₂ ^ 2 / 8) (|x₂| / 2)]
theorem beh2Init_mem :
    beh2Init ∈ {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 / 4 ∧ 1 ≤ |x 1|} := by
  change |beh2Init 0| ≤ 1 / 4 ∧ 1 ≤ |beh2Init 1|
  rw [beh2Init_def]; constructor <;> norm_num
theorem beh2Map_errorBound :
    Optimization.IsLocalErrorBoundOn
      (fun x ↦ (fderiv ℝ beh2Map x).adjoint (beh2Map x))
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 / 4 ∧ 1 ≤ |x 1|} 3 := by
  refine ⟨by norm_num, ⟨0, rfl⟩, fun x hx ↦ ?_⟩
  rcases hx with ⟨hx0, hx1⟩
  have hdist : dist x !₂[0, x 1] = |x 0| := by
    have hsq : ‖x - !₂[0, x 1]‖ ^ 2 = |x 0| ^ 2 := by
      rw [norm_sq_euclid2]; simp [sq_abs]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x - !₂[0, x 1]), abs_nonneg (x 0)]
  have hx1_sq : (1 : ℝ) ≤ x 1 ^ 2 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
  have hx0_cube : |x 0 ^ 3 + 1| ≤ 65 / 64 := by
    have h1 : |x 0 ^ 3| ≤ 1 / 64 := by
      rw [abs_pow]; nlinarith [abs_nonneg (x 0), sq_nonneg (|x 0|)]
    calc |x 0 ^ 3 + 1| ≤ |x 0 ^ 3| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ 1 / 64 + 1 := by norm_num at *; linarith
      _ = 65 / 64 := by norm_num
  have hterm : |3 * x 0 * (x 0 ^ 3 + 1)| ≤ 195 / 256 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 0 ^ 3 + 1)]
  have hcoeff : (61 / 256 : ℝ) ≤ 3 * x 0 * (x 0 ^ 3 + 1) + x 1 ^ 2 := by
    linarith [(abs_le.mp hterm).1]
  have hg0 : (1 / 3 : ℝ) * |x 0| ≤ |2 * x 0 * (3 * x 0 * (x 0 ^ 3 + 1) + x 1 ^ 2)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by linarith : 0 ≤ 3 * x 0 * (x 0 ^ 3 + 1) + x 1 ^ 2)]
    nlinarith [abs_nonneg (x 0)]
  have hnorm0 : |2 * x 0 * (3 * x 0 * (x 0 ^ 3 + 1) + x 1 ^ 2)| ≤
      ‖(fderiv ℝ beh2Map x).adjoint (beh2Map x)‖ := by
    rw [beh2Map_grad_residual]
    have h := PiLp.norm_apply_le
      (!₂[2 * x 0 * (3 * x 0 * (x 0 ^ 3 + 1) + x 1 ^ 2), 2 * x 0 ^ 2 * x 1] :
        EuclideanSpace ℝ (Fin 2)) 0
    simpa only [Real.norm_eq_abs, Matrix.cons_val_zero] using h
  refine (Metric.infDist_le_dist_of_mem (rfl : (!₂[0, x 1] : EuclideanSpace ℝ (Fin 2)) ∈
    {y | y 0 = 0})).trans ?_
  rw [hdist]; linarith

/-- Third AALM least-squares benchmark map
$f(x) = ((1/9)\cos x_1 - x_2 \sin x_1, (1/9)\sin x_1 + x_2 \cos x_1)^T$. -/
noncomputable def beh3Map (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 9 : ℝ) * Real.cos (x 0) - x 1 * Real.sin (x 0),
     (1 / 9 : ℝ) * Real.sin (x 0) + x 1 * Real.cos (x 0)]
theorem beh3Map_def (x : EuclideanSpace ℝ (Fin 2)) :
    beh3Map x = !₂[(1 / 9 : ℝ) * Real.cos (x 0) - x 1 * Real.sin (x 0),
       (1 / 9 : ℝ) * Real.sin (x 0) + x 1 * Real.cos (x 0)] := by rfl
@[simp] theorem beh3Map_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    beh3Map x 0 = (1 / 9 : ℝ) * Real.cos (x 0) - x 1 * Real.sin (x 0) := by rfl
@[simp] theorem beh3Map_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    beh3Map x 1 = (1 / 9 : ℝ) * Real.sin (x 0) + x 1 * Real.cos (x 0) := by rfl
/-- Initial iterate $x_0 = (\pi, 0.001)^T$ for `beh3Map`. -/
noncomputable def beh3Init : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi, 0.001]
theorem beh3Init_def : beh3Init = !₂[Real.pi, 0.001] := by rfl
/-- Nonisolated minimizer line $X_3^* = \{x \in \mathbb{R}^2 \mid x_1 = 0\}$ for Beh3. -/
def beh3SolSet : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
theorem beh3SolSet_def : beh3SolSet = {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by rfl
@[simp] theorem mem_beh3SolSet_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ beh3SolSet ↔ x 1 = 0 :=
  Iff.rfl

theorem beh3Map_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖beh3Map x‖ ^ 2 = 1 / 81 + x 1 ^ 2 := by
  rw [norm_sq_euclid2]; simp only [beh3Map_apply_zero, beh3Map_apply_one]
  linear_combination (1 / 81 + x 1 ^ 2) * Real.sin_sq_add_cos_sq (x 0)
theorem beh3Map_norm_sq_ge (x : EuclideanSpace ℝ (Fin 2)) : 1 / 81 ≤ ‖beh3Map x‖ ^ 2 := by
  rw [beh3Map_norm_sq]; linarith [sq_nonneg (x 1)]
theorem beh3Map_norm_sq_eq_iff (x : EuclideanSpace ℝ (Fin 2)) :
    ‖beh3Map x‖ ^ 2 = 1 / 81 ↔ x ∈ beh3SolSet := by
  rw [beh3Map_norm_sq, mem_beh3SolSet_iff]
  exact ⟨fun h ↦ sq_eq_zero_iff.mp (by linarith), fun h ↦ by rw [h]; ring⟩
theorem beh3Map_grad_residual (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ beh3Map x).adjoint (beh3Map x) = x 1 • EuclideanSpace.single 1 1 := by
  have hcos : HasFDerivAt (Real.cos ∘ proj2₀) ((-Real.sin (x 0)) • proj2₀) x :=
    (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x proj2₀.hasFDerivAt
  have hsin : HasFDerivAt (Real.sin ∘ proj2₀) ((Real.cos (x 0)) • proj2₀) x :=
    (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x proj2₀.hasFDerivAt
  refine adjoint_euclid2_eq ((hcos.const_mul (1 / 9 : ℝ)).sub (proj2₁.hasFDerivAt.mul hsin))
    ((hsin.const_mul (1 / 9 : ℝ)).add (proj2₁.hasFDerivAt.mul hcos)) fun v ↦ ?_
  simp [proj2₀, proj2₁]; linear_combination (v 1 * x 1) * Real.sin_sq_add_cos_sq (x 0)
theorem beh3Map_errorBound :
    Optimization.IsLocalErrorBoundOn
      (fun x ↦ (fderiv ℝ beh3Map x).adjoint (beh3Map x)) beh3SolSet Set.univ 1 := by
  refine ⟨one_pos, ⟨0, rfl⟩, fun x _ ↦ ?_⟩
  have hdist : dist x !₂[x 0, 0] = |x 1| := by
    have : ‖x - !₂[x 0, 0]‖ ^ 2 = |x 1| ^ 2 := by rw [norm_sq_euclid2]; simp [sq_abs]
    rw [dist_eq_norm]; nlinarith [norm_nonneg (x - !₂[x 0, 0]), abs_nonneg (x 1)]
  dsimp only; rw [beh3Map_grad_residual, norm_smul, Real.norm_eq_abs,
    show ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 by simp, mul_one, one_mul]
  exact (Metric.infDist_le_dist_of_mem (rfl : !₂[x 0, 0] ∈ beh3SolSet)).trans_eq hdist

/-- Fourth AALM least-squares benchmark map $f(x) = (x_2 - x_1^2 - 1, x_2 + x_1^2 + 1)^T$. -/
noncomputable def beh4Map (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 1 - x 0 ^ 2 - 1, x 1 + x 0 ^ 2 + 1]
theorem beh4Map_def (x : EuclideanSpace ℝ (Fin 2)) :
    beh4Map x = !₂[x 1 - x 0 ^ 2 - 1, x 1 + x 0 ^ 2 + 1] := by rfl
@[simp] theorem beh4Map_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    beh4Map x 0 = x 1 - x 0 ^ 2 - 1 := by rfl
@[simp] theorem beh4Map_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    beh4Map x 1 = x 1 + x 0 ^ 2 + 1 := by rfl
/-- Initial iterate $x_0 = (0.01, 0)^T$ for `beh4Map`. -/
noncomputable def beh4Init : EuclideanSpace ℝ (Fin 2) := !₂[0.01, 0]
theorem beh4Init_def : beh4Init = !₂[0.01, 0] := by rfl

theorem beh4Map_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖beh4Map x‖ ^ 2 = 2 * x 1 ^ 2 + 2 * (x 0 ^ 2 + 1) ^ 2 := by
  rw [norm_sq_euclid2]; simp only [beh4Map_apply_zero, beh4Map_apply_one]; ring
theorem beh4Map_norm_sq_ge (x : EuclideanSpace ℝ (Fin 2)) : 2 ≤ ‖beh4Map x‖ ^ 2 := by
  rw [beh4Map_norm_sq]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
theorem beh4Map_norm_sq_eq_iff (x : EuclideanSpace ℝ (Fin 2)) : ‖beh4Map x‖ ^ 2 = 2 ↔ x = 0 := by
  rw [beh4Map_norm_sq]; refine ⟨fun h ↦ ?_, fun h ↦ by subst h; norm_num⟩
  ext i; fin_cases i <;>
    exact sq_eq_zero_iff.mp (by dsimp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
theorem beh4Map_grad_residual (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ beh4Map x).adjoint (beh4Map x) = !₂[4 * x 0 * (x 0 ^ 2 + 1), 2 * x 1] := by
  have hsq : HasFDerivAt (fun y ↦ proj2₀ y ^ 2) ((2 * proj2₀ x) • proj2₀) x := by
    simpa [smul_smul] using proj2₀.hasFDerivAt.pow 2
  refine adjoint_euclid2_eq ((proj2₁.hasFDerivAt.sub hsq).sub_const 1)
    ((proj2₁.hasFDerivAt.add hsq).add_const 1) fun v ↦ ?_
  simp [proj2₀, proj2₁]; ring
theorem beh4Map_errorBound :
    Optimization.IsLocalErrorBoundOn
      (fun x ↦ (fderiv ℝ beh4Map x).adjoint (beh4Map x)) {0} Set.univ (1 / 2) := by
  refine ⟨by norm_num, ⟨0, rfl⟩, fun x _ ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin 2) := !₂[4 * x 0 * (x 0 ^ 2 + 1), 2 * x 1]
  dsimp only; rw [Metric.infDist_singleton, dist_zero_right, beh4Map_grad_residual]
  have hsq : (2 * ‖x‖) ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [mul_pow, norm_sq_euclid2, norm_sq_euclid2]; simp [g]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 ^ 2)]
  nlinarith [norm_nonneg x, norm_nonneg g]

end Section53AALMBenchmarks
end Papers.arxiv_2508_12513
end
