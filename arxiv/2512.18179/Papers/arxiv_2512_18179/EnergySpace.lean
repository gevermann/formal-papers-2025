module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Bakary Junior Siriki, Adama Coulibaly,
   "Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time
   Delay", arXiv:2512.18179 (v1), https://arxiv.org/abs/2512.18179. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2512_18179.FunctionalSpaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Energy Hilbert Space, Triple Norm Equivalence, and Test-Function Density

Construction of the delayed degenerate Euler–Bernoulli Hilbert state space
$\mathscr{H} = H_{\sigma,0}^2(0, 1) \times L^2(0, 1) \times L^2(0, 1)$ equipped with the
coupled inner product (`eq:20`–`eq:21`), the auxiliary triple norm `||| · |||` and its
equivalence with `‖ · ‖_{2,\sigma}` (`eq:56`, `eq:60a`–`eq:60b`), and `L^2(0, 1)` test-function
density plus `H^1(0, 1)` antiderivative helpers for `arXiv:2512.18179v1`, proved under standard
Lean axioms.

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* `eq:20`–`eq:21` (lines 334–342): `BeamEnergySpace`, `BeamEnergySpace.instInnerProductSpace`,
  `BeamEnergySpace.instCompleteSpace`, `BeamEnergySpace.inner_eq`, `BeamEnergySpace.norm_sq_eq`.
* `eq:56`, `eq:60a`–`eq:60b` (lines 872–878, 905–918): `tripleInner`, `tripleNormSq`,
  `tripleNormSq_le_weighted`, sharp `tripleNormSq_le_norm_sq`, `norm_sq_le_tripleNormSq`, and
  Case-1 disproof `tripleNormSq_eq60a_disproof`.
* Distributional arguments in Prop. 1 and Prop. 4 (lines 620, 984):
  `denseRange_testFunctionLp_Ioo`, `lp_eq_zero_of_forall_integral_testFunction`,
  `lp_eq_of_forall_integral_testFunction`, `exists_w1h1_gradient_eq`, `w1h1Affine`.

## Formalization Notes

* Line 905 of `a2.tex` is exact, whereas `\label{eq:60a}` (line 906) drops the upper axial-force
  bound `q₁` when replacing `‖√q y'‖²` by `‖y‖_{2,\sigma}²`. Theorem
  `tripleNormSq_eq60a_disproof` refutes literal `eq:60a` for `σ(x) = x`, `q(x) = 4`,
  `κ_b = κ_r = 0`, `y(x) = x²`, and `tripleNormSq_le_norm_sq` establishes the sharp `q₁`-corrected
  bound.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

local instance instFactOneLeTwoES : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01ES :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

/-! ### 1. `L²(0, 1)` Density of `𝓓(0, 1)` and `H¹(0, 1)` Antiderivative Helpers -/

/-- The smooth compactly supported test functions `𝓓((0, 1), ℝ)` have dense image in
`L²(0, 1)` under the canonical `testFunctionLp` embedding. -/
theorem denseRange_testFunctionLp_Ioo :
    DenseRange
      (TauCeti.testFunctionLp (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) 2) := by
  have hden := TauCeti.W1p0.denseRange_valueL_two (mu := volume)
    (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
  rw [DenseRange, dense_iff_closure_eq, eq_univ_iff_forall]
  intro f
  have hf : f ∈ closure (Set.range (TauCeti.W1p0.valueL
      (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2))) := by
    rw [hden.closure_range]; exact Set.mem_univ f
  have hsub :
      Set.range (TauCeti.W1p0.valueL (mu := volume)
          (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)) ⊆
        closure (Set.range
          (TauCeti.testFunctionLp (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) 2)) := by
    rintro _ ⟨u, rfl⟩
    rw [TauCeti.W1p0.valueL_apply]
    have hu : (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) ∈
        closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)) := by
      rw [← TauCeti.coe_w1p0Submodule]; exact u.2
    have hcont : Continuous
        (TauCeti.W1p.valueL :
          TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →L[ℝ]
            Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
      ContinuousLinearMap.continuous _
    have himg : TauCeti.W1p.valueL (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) ∈
        closure (TauCeti.W1p.valueL ''
          Set.range (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)) :=
      image_closure_subset_closure_image hcont ⟨_, hu, rfl⟩
    rw [TauCeti.W1p.valueL_apply] at himg
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    rw [TauCeti.W1p.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ]
    exact ⟨φ, rfl⟩
  exact closure_minimal hsub isClosed_closure hf

/-- Fundamental lemma of the calculus of variations in `L²(0, 1)`: an `L²(0, 1)` function
orthogonal to all `φ ∈ 𝓓(0, 1)` vanishes in `L²(0, 1)`. -/
theorem lp_eq_zero_of_forall_integral_testFunction
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf : ∀ φ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ x in Ioo (0 : ℝ) 1, f x * (φ : ℝ → ℝ) x = 0) : f = 0 := by
  let ℓ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] ℝ := innerSL ℝ f
  have hvan : ∀ g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)), ℓ g = 0 := by
    have hEq : Set.EqOn ℓ (0 : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] ℝ)
        (Set.range (TauCeti.testFunctionLp (mu := volume)
          (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) 2)) := by
      rintro _ ⟨φ, rfl⟩
      simp only [ℓ, innerSL_apply_apply, zero_apply, L2.inner_def]
      have hint : ∫ x in Ioo (0 : ℝ) 1,
          ⟪f x, TauCeti.testFunctionLp (mu := volume) 2 φ x⟫_ℝ =
            ∫ x in Ioo (0 : ℝ) 1, f x * (φ : ℝ → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume)
          (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) 2 φ] with x hx
        rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
      exact hint.trans (hf φ)
    intro g
    have hcl := denseRange_testFunctionLp_Ioo.closure_range
    have hg : g ∈ closure (Set.range (TauCeti.testFunctionLp (mu := volume)
        (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) 2)) := by
      rw [hcl]; exact Set.mem_univ g
    exact (isClosed_eq ℓ.continuous continuous_zero).closure_subset_iff.mpr hEq hg
  have hself : ‖f‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hvan f
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)

/-- Uniqueness in `L²(0, 1)` from equal pairings against all `φ ∈ 𝓓(0, 1)`. -/
theorem lp_eq_of_forall_integral_testFunction
    {f g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))}
    (hfg : ∀ φ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ x in Ioo (0 : ℝ) 1, f x * (φ : ℝ → ℝ) x =
        ∫ x in Ioo (0 : ℝ) 1, g x * (φ : ℝ → ℝ) x) : f = g := by
  refine sub_eq_zero.mp (lp_eq_zero_of_forall_integral_testFunction (f - g) fun φ ↦ ?_)
  have hi1 : IntegrableOn (fun x ↦ f x * (φ : ℝ → ℝ) x) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp f).integrable_mul (TauCeti.memLp_testFunction 2 φ)
  have hi2 : IntegrableOn (fun x ↦ g x * (φ : ℝ → ℝ) x) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp g).integrable_mul (TauCeti.memLp_testFunction 2 φ)
  have hsub : ∫ x in Ioo (0 : ℝ) 1, (f - g) x * (φ : ℝ → ℝ) x =
      (∫ x in Ioo (0 : ℝ) 1, f x * (φ : ℝ → ℝ) x) -
        ∫ x in Ioo (0 : ℝ) 1, g x * (φ : ℝ → ℝ) x := by
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  rw [hsub, hfg φ, sub_self]

private lemma exists_w1h1Affine (c₀ c₁ : ℝ) :
    ∃ w : W1H1,
      (∀ t : Icc (0 : ℝ) 1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w t = c₀ + c₁ * t.1) ∧
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ c₀ + c₁ * x) ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ c₁ := by
  let f : ℝ → ℝ := fun x ↦ c₀ + c₁ * x
  have hac : AbsolutelyContinuousOnInterval f 0 1 :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  have hderiv : deriv f = fun _ ↦ c₁ := by
    ext x
    exact ((((hasDerivAt_id' x).const_mul c₁).const_add c₀).congr_deriv (mul_one c₁)).deriv
  have hmem : MemLp (deriv f) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hderiv]; exact memLp_const c₁
  obtain ⟨w, hval, hgrad⟩ := hac.exists_w1p_value_gradient_ae_eq hmem
  let wCont : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ c₀ + c₁ * t.1, continuous_const.add (continuous_const.mul continuous_subtype_val)⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one w = wCont := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hm
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)]; rfl
  refine ⟨w, fun t ↦ congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g t) hrep, hval, ?_⟩
  simpa only [hderiv] using hgrad

/-- Affine function `x ↦ c₀ + c₁ x` embedded in `H¹(0, 1)`. -/
def w1h1Affine (c₀ c₁ : ℝ) : W1H1 := (exists_w1h1Affine c₀ c₁).choose

/-- Continuous representative of `w1h1Affine c₀ c₁` on `[0, 1]`. -/
theorem intervalRepresentativeL_w1h1Affine (c₀ c₁ : ℝ) (t : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (w1h1Affine c₀ c₁) t = c₀ + c₁ * t.1 :=
  (exists_w1h1Affine c₀ c₁).choose_spec.1 t

/-- Left endpoint trace of `w1h1Affine c₀ c₁`. -/
@[simp, grind =] theorem wRep0_w1h1Affine (c₀ c₁ : ℝ) : wRep0 (w1h1Affine c₀ c₁) = c₀ := by
  rw [wRep0_apply, intervalRepresentativeL_w1h1Affine]; norm_num

/-- Right endpoint trace of `w1h1Affine c₀ c₁`. -/
@[simp, grind =] theorem wRep1_w1h1Affine (c₀ c₁ : ℝ) : wRep1 (w1h1Affine c₀ c₁) = c₀ + c₁ := by
  rw [wRep1_apply, intervalRepresentativeL_w1h1Affine]; norm_num

/-- Almost-everywhere value formula for `w1h1Affine c₀ c₁` on `(0, 1)`. -/
theorem value_w1h1Affine_ae (c₀ c₁ : ℝ) :
    TauCeti.W1p.value (w1h1Affine c₀ c₁) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ c₀ + c₁ * x :=
  (exists_w1h1Affine c₀ c₁).choose_spec.2.1

/-- Almost-everywhere gradient formula for `w1h1Affine c₀ c₁` on `(0, 1)`. -/
theorem gradient_w1h1Affine_ae (c₀ c₁ : ℝ) :
    TauCeti.W1p.gradient (w1h1Affine c₀ c₁) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ c₁ :=
  (exists_w1h1Affine c₀ c₁).choose_spec.2.2

/-- Weak gradient of `w1h1Affine c₀ c₁` equals the constant `L²(0, 1)` function `c₁`. -/
@[simp] theorem gradient_w1h1Affine (c₀ c₁ : ℝ) :
    TauCeti.W1p.gradient (w1h1Affine c₀ c₁) =
      Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) c₁ := by
  apply Lp.ext
  exact (gradient_w1h1Affine_ae c₀ c₁).trans
    (Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) c₁).symm

/-- Every `f ∈ L²(0, 1)` admits an `H¹(0, 1)` antiderivative `F` with `W1p.gradient F = f`. -/
theorem exists_w1h1_gradient_eq (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃ F : W1H1, TauCeti.W1p.gradient F = f := by
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp f).integrable one_le_two
  have hf_ii : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf_int
  let g : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, f r
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral' hf_ii left_mem_uIcc
  have hg_deriv : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt g (f x) x := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf_ii] with x hx hm
    exact hx (uIoc_subset_uIcc hm) 0 left_mem_uIcc
  have hmem_grad : MemLp (deriv g) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (Lp.memLp f).ae_eq ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hg_deriv.mono fun x hx hm ↦
      (hx (by rw [uIoc_of_le zero_le_one]; exact ⟨hm.1, hm.2.le⟩)).deriv.symm
  obtain ⟨F, _, hgrad⟩ := hg_ac.exists_w1p_value_gradient_ae_eq hmem_grad
  refine ⟨F, Lp.ext (hgrad.trans ?_)⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact hg_deriv.mono fun x hx hm ↦
    (hx (by rw [uIoc_of_le zero_le_one]; exact ⟨hm.1, hm.2.le⟩)).deriv

/-- Distributional integration by parts for `F ∈ H¹(0, 1)` against `φ'`, where
`φ ∈ 𝓓(0, 1)`: `∫ F φ'' = -∫ F' φ'`. -/
theorem integral_w1h1_value_mul_deriv_deriv_testFunction (F : W1H1)
    (φ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value F x * deriv (deriv (φ : ℝ → ℝ)) x =
      -∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient F x * deriv (φ : ℝ → ℝ) x := by
  let fRep : ℝ → ℝ :=
    fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one F (projIcc 0 1 zero_le_one x)
  have hf_ac : AbsolutelyContinuousOnInterval fRep 0 1 :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one F
  have hdφ_cd : ContDiff ℝ 1 (deriv (φ : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.mp φ.contDiff).2.of_le (by simp)
  have hdφ_ac : AbsolutelyContinuousOnInterval (deriv (φ : ℝ → ℝ)) 0 1 :=
    hdφ_cd.contDiffOn.absolutelyContinuousOnInterval
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hf_ac hdφ_ac (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one F)
    (Filter.Eventually.of_forall fun x _ ↦ (hdφ_cd.differentiable one_ne_zero x).hasDerivAt)
  have hdφ0 : deriv (φ : ℝ → ℝ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ by
      simpa using φ.tsupport_subset ((tsupport_deriv_subset (f := (φ : ℝ → ℝ))) h)
  have hdφ1 : deriv (φ : ℝ → ℝ) 1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ by
      simpa using φ.tsupport_subset ((tsupport_deriv_subset (f := (φ : ℝ → ℝ))) h)
  rw [hdφ0, hdφ1, mul_zero, mul_zero, sub_zero] at hibp
  have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one F
  have hL : ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value F x * deriv (deriv (φ : ℝ → ℝ)) x =
      ∫ x in (0 : ℝ)..1, fRep x * deriv (deriv (φ : ℝ → ℝ)) x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only [fRep]; rw [hx])
  have hR : ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient F x * deriv (φ : ℝ → ℝ) x =
      ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient F x * deriv (φ : ℝ → ℝ) x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hL, hibp, zero_sub, hR]

/-- Distributional integration by parts for `F ∈ H¹(0, 1)` against `φ ∈ 𝓓(0, 1)`:
`∫ F' φ = -∫ F φ'`. -/
theorem integral_w1h1_gradient_mul_testFunction (F : W1H1)
    (φ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient F x * (φ : ℝ → ℝ) x =
      -∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value F x * deriv (φ : ℝ → ℝ) x := by
  let fRep : ℝ → ℝ :=
    fun x ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one F (projIcc 0 1 zero_le_one x)
  have hf_ac : AbsolutelyContinuousOnInterval fRep 0 1 :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one F
  have hφ_cd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_ac : AbsolutelyContinuousOnInterval (φ : ℝ → ℝ) 0 1 :=
    hφ_cd.contDiffOn.absolutelyContinuousOnInterval
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hf_ac hφ_ac (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one F)
    (Filter.Eventually.of_forall fun x _ ↦ (hφ_cd.differentiable one_ne_zero x).hasDerivAt)
  have hφ0 : (φ : ℝ → ℝ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ by simpa using φ.tsupport_subset h
  have hφ1 : (φ : ℝ → ℝ) 1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ by simpa using φ.tsupport_subset h
  rw [hφ0, hφ1, mul_zero, mul_zero, sub_zero] at hibp
  have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one F
  have hL : ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient F x * (φ : ℝ → ℝ) x =
      ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient F x * (φ : ℝ → ℝ) x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hR : ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value F x * deriv (φ : ℝ → ℝ) x =
      ∫ x in (0 : ℝ)..1, fRep x * deriv (φ : ℝ → ℝ) x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only [fRep]; rw [hx])
  linarith

/-! ### 2. Auxiliary Triple Norm `||| · |||` and Equivalence with `‖ · ‖_{2,\sigma}` (`eq:56`) -/

/-- Energy bilinear form on `H_{\sigma,0}^2(0, 1)` inducing `||| · |||` (`eq:56`–`eq:57`):
`∫ σ u'' v'' + ∫ q u' v' + κ_b u(1) v(1) + κ_r u'(1) v'(1)`. -/
def tripleInner {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (_hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ)
    (u v : BeamH2Zero hσ) : ℝ :=
  (∫ x in Ioo (0 : ℝ) 1, u.weightedSecondDerivL x * v.weightedSecondDerivL x) +
    (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * (u.derivL x * v.derivL x)) +
    κ_b * (u.evalOneL * v.evalOneL) + κ_r * (u.derivOneL * v.derivOneL)

/-- Definitional integral formula for `tripleInner`. -/
theorem tripleInner_def {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ) (u v : BeamH2Zero hσ) :
    tripleInner q hq κ_b κ_r u v =
      (∫ x in Ioo (0 : ℝ) 1, u.weightedSecondDerivL x * v.weightedSecondDerivL x) +
        (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * (u.derivL x * v.derivL x)) +
        κ_b * (u.evalOneL * v.evalOneL) + κ_r * (u.derivOneL * v.derivOneL) := by rfl

/-- Hilbert inner-product rewriting of `tripleInner` via `mulSqrtAxialL`. -/
theorem tripleInner_eq_inner {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ)
    (u v : BeamH2Zero hσ) :
    tripleInner q hq κ_b κ_r u v =
      ⟪u.weightedSecondDerivL, v.weightedSecondDerivL⟫_ℝ +
        ⟪mulSqrtAxialL q hq u.derivL, mulSqrtAxialL q hq v.derivL⟫_ℝ +
        κ_b * (u.evalOneL * v.evalOneL) + κ_r * (u.derivOneL * v.derivOneL) := by
  rw [tripleInner_def, L2.inner_def, inner_mulSqrtAxialL q hq]
  have h1 : (∫ x in Ioo (0 : ℝ) 1,
      ⟪u.weightedSecondDerivL x, v.weightedSecondDerivL x⟫_ℝ) =
      ∫ x in Ioo (0 : ℝ) 1, u.weightedSecondDerivL x * v.weightedSecondDerivL x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1]

theorem tripleInner_comm {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ) (u v : BeamH2Zero hσ) :
    tripleInner q hq κ_b κ_r u v = tripleInner q hq κ_b κ_r v u := by
  rw [tripleInner_eq_inner, tripleInner_eq_inner, real_inner_comm u.weightedSecondDerivL,
    real_inner_comm (mulSqrtAxialL q hq u.derivL)]
  ring

@[simp] theorem tripleInner_zero_left {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ)
    (v : BeamH2Zero hσ) : tripleInner q hq κ_b κ_r 0 v = 0 := by
  simp [tripleInner_eq_inner]

@[simp] theorem tripleInner_zero_right {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ)
    (u : BeamH2Zero hσ) : tripleInner q hq κ_b κ_r u 0 = 0 := by
  simp [tripleInner_eq_inner]

theorem tripleInner_add_left {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ) (u₁ u₂ v : BeamH2Zero hσ) :
    tripleInner q hq κ_b κ_r (u₁ + u₂) v =
      tripleInner q hq κ_b κ_r u₁ v + tripleInner q hq κ_b κ_r u₂ v := by
  simp only [tripleInner_eq_inner, map_add, inner_add_left]
  ring

theorem tripleInner_add_right {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ) (u v₁ v₂ : BeamH2Zero hσ) :
    tripleInner q hq κ_b κ_r u (v₁ + v₂) =
      tripleInner q hq κ_b κ_r u v₁ + tripleInner q hq κ_b κ_r u v₂ := by
  simp only [tripleInner_eq_inner, map_add, inner_add_right]
  ring

theorem tripleInner_smul_left {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r c : ℝ) (u v : BeamH2Zero hσ) :
    tripleInner q hq κ_b κ_r (c • u) v = c * tripleInner q hq κ_b κ_r u v := by
  simp only [tripleInner_eq_inner, map_smul, inner_smul_left, conj_trivial]
  ring

theorem tripleInner_smul_right {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r c : ℝ)
    (u v : BeamH2Zero hσ) :
    tripleInner q hq κ_b κ_r u (c • v) = c * tripleInner q hq κ_b κ_r u v := by
  simp only [tripleInner_eq_inner, map_smul, inner_smul_right]
  ring

/-- Auxiliary squared triple norm `||| y |||²` on `H_{\sigma,0}^2(0, 1)` (`eq:56`). -/
def tripleNormSq {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ) (y : BeamH2Zero hσ) : ℝ :=
  tripleInner q hq κ_b κ_r y y

theorem tripleNormSq_eq_tripleInner {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ)
    (y : BeamH2Zero hσ) : tripleNormSq q hq κ_b κ_r y = tripleInner q hq κ_b κ_r y y := by
  rfl

/-- Norm-squared formula for `tripleNormSq` via `‖√σ y''‖² + ‖√q y'‖² + κ_b y(1)² + κ_r y'(1)²`. -/
theorem tripleNormSq_eq {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ) (y : BeamH2Zero hσ) :
    tripleNormSq q hq κ_b κ_r y =
      ‖y.weightedSecondDerivL‖ ^ 2 + ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 +
        κ_b * y.evalOneL ^ 2 + κ_r * y.derivOneL ^ 2 := by
  rw [tripleNormSq_eq_tripleInner, tripleInner_eq_inner, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← sq, ← sq]

/-- Integral formula for `tripleNormSq` (`eq:56`). -/
theorem tripleNormSq_eq_integral {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ)
    (y : BeamH2Zero hσ) :
    tripleNormSq q hq κ_b κ_r y =
      (∫ x in Ioo (0 : ℝ) 1, y.weightedSecondDerivL x ^ 2) +
        (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * y.derivL x ^ 2) +
        κ_b * y.evalOneL ^ 2 + κ_r * y.derivOneL ^ 2 := by
  rw [tripleNormSq_eq, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq y.weightedSecondDerivL,
    norm_mulSqrtAxialL_sq]
  have h1 : (∫ x in Ioo (0 : ℝ) 1, ‖y.weightedSecondDerivL x‖ ^ 2) =
      ∫ x in Ioo (0 : ℝ) 1, y.weightedSecondDerivL x ^ 2 :=
    integral_congr_ae
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [h1]

theorem tripleNormSq_nonneg {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (y : BeamH2Zero hσ) : 0 ≤ tripleNormSq q hq κ_b κ_r y := by
  rw [tripleNormSq_eq]; positivity

@[simp] theorem tripleNormSq_zero {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_b κ_r : ℝ) :
    tripleNormSq q hq κ_b κ_r (0 : BeamH2Zero hσ) = 0 := by
  simp [tripleNormSq_eq]

/-- Exact intermediate bound on line 905 of `a2.tex` for `||| y |||²`. -/
theorem tripleNormSq_le_weighted {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b)
    (hκr : 0 ≤ κ_r) (y : BeamH2Zero hσ) :
    tripleNormSq q hq κ_b κ_r y ≤
      (1 + (κ_b + 2 * κ_r) / q₀) * ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 +
        (1 + 2 * κ_r / (σ 1 * (2 - degeneracyConst σ))) * ‖y.weightedSecondDerivL‖ ^ 2 := by
  have hev := mul_le_mul_of_nonneg_left (BeamH2Zero.evalOneL_sq_le_div_q0 y hq) hκb
  have hd1 := mul_le_mul_of_nonneg_left (BeamH2Zero.derivOneL_sq_le_weighted y hq) hκr
  rw [tripleNormSq_eq]
  have h1 : κ_b * ((1 / q₀) * ‖mulSqrtAxialL q hq y.derivL‖ ^ 2) +
      κ_r * (2 * ((1 / q₀) * ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 +
        ‖y.weightedSecondDerivL‖ ^ 2 / (σ 1 * (2 - degeneracyConst σ)))) =
      ((κ_b + 2 * κ_r) / q₀) * ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 +
        (2 * κ_r / (σ 1 * (2 - degeneracyConst σ))) * ‖y.weightedSecondDerivL‖ ^ 2 := by ring
  linarith

/-- Sharp `q₁`-corrected upper equivalence bound replacing `eq:60a` (`a2.tex:906`) on
`H_{\sigma,0}^2(0, 1)`. -/
theorem tripleNormSq_le_norm_sq {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b)
    (hκr : 0 ≤ κ_r) (y : BeamH2Zero hσ) :
    tripleNormSq q hq κ_b κ_r y ≤
      max (q₁ * (1 + (κ_b + 2 * κ_r) / q₀)) (1 + 2 * κ_r / (σ 1 * (2 - degeneracyConst σ))) *
        ‖y‖ ^ 2 := by
  have hwt := tripleNormSq_le_weighted q hq hκb hκr y
  have hq0 := hq.q₀_pos
  have hc1_nonneg : 0 ≤ 1 + (κ_b + 2 * κ_r) / q₀ := by positivity
  have hq1 := mul_le_mul_of_nonneg_left (norm_mulSqrtAxialL_sq_le_mul_norm_sq q hq y.derivL)
    hc1_nonneg
  have hM1 : (1 + (κ_b + 2 * κ_r) / q₀) * (q₁ * ‖y.derivL‖ ^ 2) ≤
      max (q₁ * (1 + (κ_b + 2 * κ_r) / q₀)) (1 + 2 * κ_r / (σ 1 * (2 - degeneracyConst σ))) *
        ‖y.derivL‖ ^ 2 := by
    rw [show (1 + (κ_b + 2 * κ_r) / q₀) * (q₁ * ‖y.derivL‖ ^ 2) =
        (q₁ * (1 + (κ_b + 2 * κ_r) / q₀)) * ‖y.derivL‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hM2 : (1 + 2 * κ_r / (σ 1 * (2 - degeneracyConst σ))) * ‖y.weightedSecondDerivL‖ ^ 2 ≤
      max (q₁ * (1 + (κ_b + 2 * κ_r) / q₀)) (1 + 2 * κ_r / (σ 1 * (2 - degeneracyConst σ))) *
        ‖y.weightedSecondDerivL‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hM_nonneg : 0 ≤ max (q₁ * (1 + (κ_b + 2 * κ_r) / q₀))
      (1 + 2 * κ_r / (σ 1 * (2 - degeneracyConst σ))) :=
    (show 0 ≤ q₁ * (1 + (κ_b + 2 * κ_r) / q₀) from
      mul_nonneg hq.q₁_pos.le hc1_nonneg).trans (le_max_left _ _)
  have hv := mul_nonneg hM_nonneg (sq_nonneg ‖y.valueL‖)
  have hnorm : ‖y‖ ^ 2 = ‖y.weightedSecondDerivL‖ ^ 2 + ‖y.derivL‖ ^ 2 + ‖y.valueL‖ ^ 2 :=
    DegenerateH2Clamped.norm_sq_eq y
  nlinarith

/-- Lower equivalence bound `‖ y ‖_{2,\sigma}² ≤ max 1 (3 / (2 q₀)) * ||| y |||²`
(`eq:60b`, `a2.tex:916`) on `H_{\sigma,0}^2(0, 1)`. -/
theorem norm_sq_le_tripleNormSq {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b)
    (hκr : 0 ≤ κ_r) (y : BeamH2Zero hσ) :
    ‖y‖ ^ 2 ≤ max 1 (3 / (2 * q₀)) * tripleNormSq q hq κ_b κ_r y := by
  have h1 := DegenerateH2Clamped.norm_sq_le_three_halves_derivL_add_weightedSecondDerivL y
  have h2 := (BeamH2Zero.norm_valueL_sq_le_div_q0 y hq).2
  have h3 : (3 / 2 : ℝ) * ‖y.derivL‖ ^ 2 ≤
      (3 / (2 * q₀)) * ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith [show (3 / 2 : ℝ) * ((1 / q₀) * ‖mulSqrtAxialL q hq y.derivL‖ ^ 2) =
      (3 / (2 * q₀)) * ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 by ring]
  have hM1 : (1 : ℝ) ≤ max 1 (3 / (2 * q₀)) := le_max_left _ _
  have hM2 : 3 / (2 * q₀) ≤ max 1 (3 / (2 * q₀)) := le_max_right _ _
  have hM_nonneg : 0 ≤ max 1 (3 / (2 * q₀)) := zero_le_one.trans hM1
  have h_w : ‖y.weightedSecondDerivL‖ ^ 2 ≤
      max 1 (3 / (2 * q₀)) * ‖y.weightedSecondDerivL‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) hM1
  have h_d : (3 / (2 * q₀)) * ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 ≤
      max 1 (3 / (2 * q₀)) * ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
  have h_b : 0 ≤ max 1 (3 / (2 * q₀)) * (κ_b * y.evalOneL ^ 2) :=
    mul_nonneg hM_nonneg (mul_nonneg hκb (sq_nonneg _))
  have h_r : 0 ≤ max 1 (3 / (2 * q₀)) * (κ_r * y.derivOneL ^ 2) :=
    mul_nonneg hM_nonneg (mul_nonneg hκr (sq_nonneg _))
  rw [tripleNormSq_eq]
  linarith

theorem tripleNormSq_eq_zero_iff {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b)
    (hκr : 0 ≤ κ_r) (y : BeamH2Zero hσ) : tripleNormSq q hq κ_b κ_r y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ tripleNormSq_zero q hq κ_b κ_r⟩
  have hle := norm_sq_le_tripleNormSq q hq hκb hκr y
  rw [h, mul_zero] at hle
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

theorem abs_tripleInner_le {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ} (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r)
    (u v : BeamH2Zero hσ) :
    |tripleInner q hq κ_b κ_r u v| ≤
      Real.sqrt (tripleNormSq q hq κ_b κ_r u) * Real.sqrt (tripleNormSq q hq κ_b κ_r v) := by
  have hquad : ∀ t : ℝ, 0 ≤ tripleNormSq q hq κ_b κ_r (t • u + v) := fun t ↦
    tripleNormSq_nonneg q hq hκb hκr (t • u + v)
  have hexp : ∀ t : ℝ, tripleNormSq q hq κ_b κ_r (t • u + v) =
      tripleNormSq q hq κ_b κ_r u * t ^ 2 + (2 * tripleInner q hq κ_b κ_r u v) * t +
        tripleNormSq q hq κ_b κ_r v := by
    intro t
    simp only [tripleNormSq_eq_tripleInner, tripleInner_add_left, tripleInner_add_right,
      tripleInner_smul_left, tripleInner_smul_right]
    rw [tripleInner_comm q hq κ_b κ_r v u]
    ring
  set A := tripleNormSq q hq κ_b κ_r u
  set B := tripleInner q hq κ_b κ_r u v
  set C := tripleNormSq q hq κ_b κ_r v
  have hA : 0 ≤ A := tripleNormSq_nonneg q hq hκb hκr u
  have hC : 0 ≤ C := tripleNormSq_nonneg q hq hκb hκr v
  have hdisc : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hu0 : u = 0 := (tripleNormSq_eq_zero_iff q hq hκb hκr u).mp hA0.symm
      simp [B, hu0, ← hA0]
    · have h0 := hquad (-B / A)
      rw [hexp (-B / A)] at h0
      have hne := hApos.ne'
      have hid : A * (-B / A) ^ 2 + (2 * B) * (-B / A) + C = (A * C - B ^ 2) / A := by
        field_simp; ring
      rw [hid, div_nonneg_iff] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have hsq : B ^ 2 ≤ (Real.sqrt A * Real.sqrt C) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]; exact hdisc
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- **Case-1 Disproof of literal `eq:60a` (`a2.tex:906`)**: omitting `q₁` from `eq:60a` fails for
`σ(x) = x`, `q(x) = 4`, `κ_b = κ_r = 0`, and `y(x) = x²`
(`|||y|||² - ‖y‖_{2,\sigma}² ≥ (5/2) ‖y'‖² ≥ 5/2 > 0`). -/
theorem tripleNormSq_eq60a_disproof :
    ¬ (∀ {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) (q : W1Inf) {q₀ q₁ q₂ : ℝ}
        (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_b κ_r : ℝ}, 0 ≤ κ_b → 0 ≤ κ_r →
        ∀ y : BeamH2Zero hσ,
          tripleNormSq q hq κ_b κ_r y ≤
            (1 + max ((κ_b + 2 * κ_r) / q₀) (2 * κ_r / (σ 1 * (2 - degeneracyConst σ)))) *
              ‖y‖ ^ 2) := by
  intro hall
  let σ : ℝ → ℝ := degPowerWeight 1 1
  have hsd : IsStronglyDegenerate σ :=
    isStronglyDegenerate_degPowerWeight zero_lt_one le_rfl (by norm_num)
  have hσ : IsDegenerateWeight σ := hsd.isDegenerateWeight
  let q := axialForceConst 4
  have hq : IsAdmissibleAxialForce q 4 4 0 := isAdmissibleAxialForce_axialForceConst (by norm_num)
  let y : BeamH2Zero hσ :=
    DegenerateH2Clamped.ofContDiff hσ (fun x : ℝ ↦ x ^ 2) (contDiff_id.pow 2)
      (by norm_num) (by simp)
  have hest := hall hσ q hq le_rfl le_rfl y
  have hq_sq : ‖mulSqrtAxialL q hq y.derivL‖ ^ 2 = 4 * ‖y.derivL‖ ^ 2 := by
    rw [norm_mulSqrtAxialL_sq, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * y.derivL x ^ 2 =
        ∫ x in Ioo (0 : ℝ) 1, 4 * ‖y.derivL x‖ ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [q]
      rw [qRep_axialForceConst_apply, Real.norm_eq_abs, sq_abs]
    rw [hcongr, MeasureTheory.integral_const_mul]
  have htri : tripleNormSq q hq 0 0 y =
      ‖y.weightedSecondDerivL‖ ^ 2 + 4 * ‖y.derivL‖ ^ 2 := by
    rw [tripleNormSq_eq, hq_sq]; ring
  have hnorm_le : ‖y‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖y.derivL‖ ^ 2 + ‖y.weightedSecondDerivL‖ ^ 2 :=
    DegenerateH2Clamped.norm_sq_le_three_halves_derivL_add_weightedSecondDerivL y
  have hev1 : y.evalOneL = 1 := by
    rw [DegenerateH2Clamped.evalOneL_eq, DegenerateH2Clamped.toDegenerateH2L_ofContDiff,
      DegenerateH2.evalOneL_ofContDiff]
    norm_num
  have hder_lb : (1 : ℝ) ≤ ‖y.derivL‖ ^ 2 := by
    simpa [hev1] using DegenerateH2Clamped.evalOneL_sq_le_norm_derivL_sq y
  rw [htri] at hest
  norm_num at hest
  linarith

/-! ### 3. Energy Hilbert Space `BeamEnergySpace` (`eq:20`–`eq:21`) -/

/-- Delayed degenerate Euler–Bernoulli Hilbert state space
$\mathscr{H} = H_{\sigma,0}^2(0, 1) \times L^2(0, 1) \times L^2(0, 1)$ (`eq:20`). -/
@[ext]
structure BeamEnergySpace {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) (q : W1Inf)
    {q₀ q₁ q₂ : ℝ} (hq : IsAdmissibleAxialForce q q₀ q₁ q₂)
    (κ_b κ_r γ τ : ℝ) (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (hγ : 0 < γ) (hτ : 0 < τ) : Type where
  /-- Clamped degenerate beam displacement `u ∈ H_{\sigma,0}^2(0, 1)`. -/
  u : BeamH2Zero hσ
  /-- Velocity state `v = u_t ∈ L²(0, 1)`. -/
  v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
  /-- Delay transport-history state `w ∈ L²(0, 1)`. -/
  w : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))

namespace BeamEnergySpace

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf} {q₀ q₁ q₂ : ℝ}
  {hq : IsAdmissibleAxialForce q q₀ q₁ q₂} {κ_b κ_r γ τ : ℝ}
  {hκb : 0 ≤ κ_b} {hκr : 0 ≤ κ_r} {hγ : 0 < γ} {hτ : 0 < τ}

local notation "ℋ" => BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ

instance instAddCommGroup : AddCommGroup ℋ :=
  let : Zero ℋ := ⟨⟨0, 0, 0⟩⟩
  let : Add ℋ := ⟨fun x y ↦ ⟨x.u + y.u, x.v + y.v, x.w + y.w⟩⟩
  let : Neg ℋ := ⟨fun x ↦ ⟨-x.u, -x.v, -x.w⟩⟩
  { zero := 0
    add := (· + ·)
    neg := (-·)
    sub := fun x y ↦ ⟨x.u - y.u, x.v - y.v, x.w - y.w⟩
    nsmul := nsmulRec
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    zsmul := zsmulRec
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    add_assoc := fun x y z ↦ by apply BeamEnergySpace.ext <;> exact add_assoc _ _ _
    zero_add := fun x ↦ by apply BeamEnergySpace.ext <;> exact zero_add _
    add_zero := fun x ↦ by apply BeamEnergySpace.ext <;> exact add_zero _
    neg_add_cancel := fun x ↦ by apply BeamEnergySpace.ext <;> exact neg_add_cancel _
    add_comm := fun x y ↦ by apply BeamEnergySpace.ext <;> exact add_comm _ _
    sub_eq_add_neg := fun x y ↦ by apply BeamEnergySpace.ext <;> exact sub_eq_add_neg _ _ }

instance instModule : Module ℝ ℋ where
  smul c x := ⟨c • x.u, c • x.v, c • x.w⟩
  one_smul x := by apply BeamEnergySpace.ext <;> exact one_smul ℝ _
  mul_smul c₁ c₂ x := by apply BeamEnergySpace.ext <;> exact mul_smul c₁ c₂ _
  smul_zero c := by apply BeamEnergySpace.ext <;> exact smul_zero c
  smul_add c x y := by apply BeamEnergySpace.ext <;> exact smul_add c _ _
  add_smul c₁ c₂ x := by apply BeamEnergySpace.ext <;> exact add_smul c₁ c₂ _
  zero_smul x := by apply BeamEnergySpace.ext <;> exact zero_smul ℝ _

@[simp] theorem u_zero : (0 : ℋ).u = 0 := by rfl
@[simp] theorem v_zero : (0 : ℋ).v = 0 := by rfl
@[simp] theorem w_zero : (0 : ℋ).w = 0 := by rfl
@[simp] theorem u_add (x y : ℋ) : (x + y).u = x.u + y.u := by rfl
@[simp] theorem v_add (x y : ℋ) : (x + y).v = x.v + y.v := by rfl
@[simp] theorem w_add (x y : ℋ) : (x + y).w = x.w + y.w := by rfl
@[simp] theorem u_neg (x : ℋ) : (-x).u = -x.u := by rfl
@[simp] theorem v_neg (x : ℋ) : (-x).v = -x.v := by rfl
@[simp] theorem w_neg (x : ℋ) : (-x).w = -x.w := by rfl
@[simp] theorem u_sub (x y : ℋ) : (x - y).u = x.u - y.u := by rfl
@[simp] theorem v_sub (x y : ℋ) : (x - y).v = x.v - y.v := by rfl
@[simp] theorem w_sub (x y : ℋ) : (x - y).w = x.w - y.w := by rfl
@[simp] theorem u_smul (c : ℝ) (x : ℋ) : (c • x).u = c • x.u := by rfl
@[simp] theorem v_smul (c : ℝ) (x : ℋ) : (c • x).v = c • x.v := by rfl
@[simp] theorem w_smul (c : ℝ) (x : ℋ) : (c • x).w = c • x.w := by rfl

/-- Inner product core on `BeamEnergySpace` (`eq:21`). -/
@[expose, instance_reducible] def energyCore : InnerProductSpace.Core ℝ ℋ where
  inner x y := ⟪x.v, y.v⟫_ℝ + tripleInner q hq κ_b κ_r x.u y.u + γ * τ * ⟪x.w, y.w⟫_ℝ
  conj_inner_symm x y := by
    simp only [conj_trivial, real_inner_comm, tripleInner_comm]
  re_inner_nonneg x := by
    refine add_nonneg (add_nonneg real_inner_self_nonneg ?_)
      (mul_nonneg (mul_pos hγ hτ).le real_inner_self_nonneg)
    rw [← tripleNormSq_eq_tripleInner]
    exact tripleNormSq_nonneg q hq hκb hκr x.u
  add_left x y z := by
    simp only [v_add, u_add, w_add, inner_add_left, tripleInner_add_left]
    ring
  smul_left x y c := by
    simp only [v_smul, u_smul, w_smul, conj_trivial, inner_smul_left, tripleInner_smul_left]
    ring
  definite x hx := by
    have hv0 : 0 ≤ ⟪x.v, x.v⟫_ℝ := real_inner_self_nonneg
    have hu0 : 0 ≤ tripleInner q hq κ_b κ_r x.u x.u := tripleNormSq_nonneg q hq hκb hκr x.u
    have hgt : 0 < γ * τ := mul_pos hγ hτ
    have hw0 : 0 ≤ γ * τ * ⟪x.w, x.w⟫_ℝ := mul_nonneg hgt.le real_inner_self_nonneg
    have hv_eq : ⟪x.v, x.v⟫_ℝ = 0 := by linarith
    have hu_eq : tripleNormSq q hq κ_b κ_r x.u = 0 := by
      rw [tripleNormSq_eq_tripleInner]; linarith
    have hw_eq : ⟪x.w, x.w⟫_ℝ = 0 := by nlinarith
    apply BeamEnergySpace.ext
    · exact (tripleNormSq_eq_zero_iff q hq hκb hκr x.u).mp hu_eq
    · rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hv_eq; exact hv_eq
    · rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hw_eq; exact hw_eq

/-- Normed additive commutative group structure on `BeamEnergySpace` induced by the energy
inner product (`eq:21`). -/
instance instNormedAddCommGroup : NormedAddCommGroup ℋ :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ ℋ _ _ _ energyCore

/-- Real Hilbert inner product space structure on `BeamEnergySpace` (`eq:21`). -/
instance instInnerProductSpace : InnerProductSpace ℝ ℋ :=
  InnerProductSpace.ofCore energyCore.toCore

/-- Exact integral formula for the inner product on `BeamEnergySpace` matching `eq:21` verbatim. -/
theorem inner_eq (U₁ U₂ : ℋ) :
    ⟪U₁, U₂⟫_ℝ =
      (∫ x in Ioo (0 : ℝ) 1, U₁.v x * U₂.v x) +
        (∫ x in Ioo (0 : ℝ) 1,
          qRep q (projIcc 0 1 zero_le_one x) * (U₁.u.derivL x * U₂.u.derivL x)) +
        (∫ x in Ioo (0 : ℝ) 1, U₁.u.weightedSecondDerivL x * U₂.u.weightedSecondDerivL x) +
        γ * τ * (∫ s in Ioo (0 : ℝ) 1, U₁.w s * U₂.w s) +
        κ_b * (U₁.u.evalOneL * U₂.u.evalOneL) + κ_r * (U₁.u.derivOneL * U₂.u.derivOneL) := by
  change ⟪U₁.v, U₂.v⟫_ℝ + tripleInner q hq κ_b κ_r U₁.u U₂.u + γ * τ * ⟪U₁.w, U₂.w⟫_ℝ = _
  rw [tripleInner_def, L2.inner_def, L2.inner_def]
  have hv : (∫ x in Ioo (0 : ℝ) 1, ⟪U₁.v x, U₂.v x⟫_ℝ) =
      ∫ x in Ioo (0 : ℝ) 1, U₁.v x * U₂.v x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hw : (∫ s in Ioo (0 : ℝ) 1, ⟪U₁.w s, U₂.w s⟫_ℝ) =
      ∫ s in Ioo (0 : ℝ) 1, U₁.w s * U₂.w s := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hv, hw]; ring

/-- Exact squared-norm formula on `BeamEnergySpace` in terms of `tripleNormSq` and the `L²` norms.
-/
@[simp] theorem norm_sq_eq_tripleNormSq (U : ℋ) :
    ‖U‖ ^ 2 = ‖U.v‖ ^ 2 + tripleNormSq q hq κ_b κ_r U.u + γ * τ * ‖U.w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪U.v, U.v⟫_ℝ + tripleInner q hq κ_b κ_r U.u U.u + γ * τ * ⟪U.w, U.w⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, tripleNormSq_eq_tripleInner]

/-- Expanded squared-norm formula on `BeamEnergySpace` (`2 * E(U)`). -/
theorem norm_sq_eq (U : ℋ) :
    ‖U‖ ^ 2 = ‖U.v‖ ^ 2 + ‖U.u.weightedSecondDerivL‖ ^ 2 +
      ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 + γ * τ * ‖U.w‖ ^ 2 +
      κ_b * U.u.evalOneL ^ 2 + κ_r * U.u.derivOneL ^ 2 := by
  rw [norm_sq_eq_tripleNormSq, tripleNormSq_eq]; ring

/-- Component `H_{\sigma,0}^2(0, 1)` bound `‖U.u‖² ≤ max 1 (3 / (2 q₀)) * ‖U‖²`. -/
theorem norm_u_sq_le (U : ℋ) : ‖U.u‖ ^ 2 ≤ max 1 (3 / (2 * q₀)) * ‖U‖ ^ 2 := by
  have h1 := norm_sq_le_tripleNormSq q hq hκb hκr U.u
  have hM : 0 ≤ max 1 (3 / (2 * q₀)) := zero_le_one.trans (le_max_left _ _)
  have hgt : 0 < γ * τ := mul_pos hγ hτ
  have h2 : tripleNormSq q hq κ_b κ_r U.u ≤ ‖U‖ ^ 2 := by
    rw [norm_sq_eq_tripleNormSq]
    nlinarith [sq_nonneg ‖U.v‖, sq_nonneg ‖U.w‖, hgt]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)

/-- Component `L²(0, 1)` velocity bound `‖U.v‖² ≤ ‖U‖²`. -/
theorem norm_v_sq_le (U : ℋ) : ‖U.v‖ ^ 2 ≤ ‖U‖ ^ 2 := by
  rw [norm_sq_eq_tripleNormSq]
  have hu := tripleNormSq_nonneg q hq hκb hκr U.u
  have hw : 0 ≤ γ * τ * ‖U.w‖ ^ 2 := mul_nonneg (mul_pos hγ hτ).le (sq_nonneg _)
  linarith

/-- Component `L²(0, 1)` transport bound `‖U.w‖² ≤ (γ * τ)⁻¹ * ‖U‖²`. -/
theorem norm_w_sq_le (U : ℋ) : ‖U.w‖ ^ 2 ≤ (γ * τ)⁻¹ * ‖U‖ ^ 2 := by
  have hgt : 0 < γ * τ := mul_pos hγ hτ
  have hu := tripleNormSq_nonneg q hq hκb hκr U.u
  have hv := sq_nonneg ‖U.v‖
  have hle : γ * τ * ‖U.w‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    rw [norm_sq_eq_tripleNormSq]; linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hgt.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hgt.ne', one_mul] at hmul

/-- Continuous linear displacement projection `BeamEnergySpace →L[ℝ] BeamH2Zero hσ`. -/
def uL : ℋ →L[ℝ] BeamH2Zero hσ :=
  LinearMap.mkContinuous
    { toFun := BeamEnergySpace.u
      map_add' := u_add
      map_smul' := u_smul }
    (Real.sqrt (max 1 (3 / (2 * q₀))))
    fun U ↦ by
      change ‖U.u‖ ≤ Real.sqrt (max 1 (3 / (2 * q₀))) * ‖U‖
      rw [← Real.sqrt_sq (norm_nonneg U.u), ← Real.sqrt_sq (norm_nonneg U),
        ← Real.sqrt_mul (zero_le_one.trans (le_max_left _ _))]
      exact Real.sqrt_le_sqrt (by simpa [mul_pow] using norm_u_sq_le U)

@[simp] theorem uL_apply (U : ℋ) : uL U = U.u := by rfl

/-- Continuous linear velocity projection `BeamEnergySpace →L[ℝ] L²(0, 1)`. -/
def vL : ℋ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := BeamEnergySpace.v
      map_add' := v_add
      map_smul' := v_smul }
    1
    fun U ↦ by
      rw [one_mul]
      change ‖U.v‖ ≤ ‖U‖
      rw [← Real.sqrt_sq (norm_nonneg U.v), ← Real.sqrt_sq (norm_nonneg U)]
      exact Real.sqrt_le_sqrt (norm_v_sq_le U)

@[simp] theorem vL_apply (U : ℋ) : vL U = U.v := by rfl

/-- Continuous linear transport-history projection `BeamEnergySpace →L[ℝ] L²(0, 1)`. -/
def wL : ℋ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := BeamEnergySpace.w
      map_add' := w_add
      map_smul' := w_smul }
    (Real.sqrt ((γ * τ)⁻¹))
    fun U ↦ by
      change ‖U.w‖ ≤ Real.sqrt ((γ * τ)⁻¹) * ‖U‖
      rw [← Real.sqrt_sq (norm_nonneg U.w), ← Real.sqrt_sq (norm_nonneg U),
        ← Real.sqrt_mul (inv_nonneg.mpr (mul_pos hγ hτ).le)]
      exact Real.sqrt_le_sqrt (by simpa [mul_pow] using norm_w_sq_le U)

@[simp] theorem wL_apply (U : ℋ) : wL U = U.w := by rfl

/-- Canonical Hilbert product type model for `BeamEnergySpace`. -/
abbrev ProdModel (σ : ℝ → ℝ) (hσ : IsDegenerateWeight σ) : Type :=
  WithLp 2 (BeamH2Zero hσ ×
    WithLp 2 (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ×
      Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))))

/-- Topological and linear equivalence between `BeamEnergySpace` and the canonical Hilbert
product `WithLp 2 (H_{\sigma,0}^2 × WithLp 2 (L² × L²))`. -/
def toProductEquiv : ℋ ≃L[ℝ] ProdModel σ hσ where
  toFun U := WithLp.toLp 2 (U.u, WithLp.toLp 2 (U.v, U.w))
  invFun p := ⟨p.ofLp.1, p.ofLp.2.ofLp.1, p.ofLp.2.ofLp.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  continuous_toFun := by
    have h1 : Continuous (uL : ℋ → _) := uL.continuous
    have h2 : Continuous (vL : ℋ → _) := vL.continuous
    have h3 : Continuous (wL : ℋ → _) := wL.continuous
    have hp2 : Continuous (fun U : ℋ ↦ WithLp.toLp 2 (U.v, U.w)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
        (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))).symm.continuous.comp (h2.prodMk h3)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (BeamH2Zero hσ) _).symm.continuous.comp
      (h1.prodMk hp2)
  continuous_invFun := by
    let invL : ProdModel σ hσ →ₗ[ℝ] ℋ :=
      { toFun := fun p ↦ ⟨p.ofLp.1, p.ofLp.2.ofLp.1, p.ofLp.2.ofLp.2⟩
        map_add' := fun _ _ ↦ by rfl
        map_smul' := fun _ _ ↦ by rfl }
    set Ctop := max (q₁ * (1 + (κ_b + 2 * κ_r) / q₀))
      (1 + 2 * κ_r / (σ 1 * (2 - degeneracyConst σ)))
    set C : ℝ := max 1 (max Ctop (γ * τ))
    have hC1 : 1 ≤ C := le_max_left _ _
    have hC_top : Ctop ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC_gt : γ * τ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hC_nonneg : 0 ≤ C := zero_le_one.trans hC1
    refine (LinearMap.mkContinuous invL (Real.sqrt C) fun p ↦ ?_).continuous
    have hp_sq : ‖invL p‖ ^ 2 ≤ C * ‖p‖ ^ 2 := by
      have htri := tripleNormSq_le_norm_sq q hq hκb hκr p.ofLp.1
      have hp_norm :
          ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + (‖p.ofLp.2.ofLp.1‖ ^ 2 + ‖p.ofLp.2.ofLp.2‖ ^ 2) := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; rfl
      change ‖(⟨p.ofLp.1, p.ofLp.2.ofLp.1, p.ofLp.2.ofLp.2⟩ : ℋ)‖ ^ 2 ≤ C * ‖p‖ ^ 2
      rw [norm_sq_eq_tripleNormSq, hp_norm]
      have h1 : ‖p.ofLp.2.ofLp.1‖ ^ 2 ≤ C * ‖p.ofLp.2.ofLp.1‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hC1
      have h2 : tripleNormSq q hq κ_b κ_r p.ofLp.1 ≤ C * ‖p.ofLp.1‖ ^ 2 :=
        htri.trans (mul_le_mul_of_nonneg_right hC_top (sq_nonneg _))
      have h3 : γ * τ * ‖p.ofLp.2.ofLp.2‖ ^ 2 ≤ C * ‖p.ofLp.2.ofLp.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hC_gt (sq_nonneg _)
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (invL p)), ← Real.sqrt_sq (norm_nonneg p),
      ← Real.sqrt_mul hC_nonneg]
    exact Real.sqrt_le_sqrt (by simpa [mul_pow] using hp_sq)

/-- Completeness of `BeamEnergySpace`, inherited from `BeamH2Zero hσ × L²(0, 1) × L²(0, 1)` via
`toProductEquiv`. -/
instance instCompleteSpace : CompleteSpace ℋ :=
  (UniformEquiv.completeSpace_iff
    { toEquiv := (toProductEquiv : ℋ ≃L[ℝ] ProdModel σ hσ).toEquiv
      uniformContinuous_toFun := toProductEquiv.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun :=
        toProductEquiv.symm.toContinuousLinearMap.uniformContinuous }).mpr
    inferInstance

end BeamEnergySpace

end Papers.arxiv_2512_18179
end
