module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Shi, Bin Wang, Kai Liu, "A novel
   semi-analytical multiple invariants-preserving integrator for conservative PDEs",
   arXiv:2504.01307, https://arxiv.org/abs/2504.01307. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import TauCeti.Analysis.Calculus.PeriodicDeriv

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete Variational Derivatives and Semi-Analytical Energy-Preserving Integrators

This module formalizes the function-space preliminaries, variational derivative calculus,
discrete variational derivatives, and single-invariant semi-analytical discrete variational
derivative (DVD) time-stepping integrators for first-order conservative Hamiltonian partial
differential equations under standard Lean axioms.

We construct the concrete smooth `2l`-periodic profile space `SmoothPeriodic l`, equip it for
`0 < l` with its genuine `L²([-l, l])` inner-product geometry and isometric linear embedding into
`MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioc (-l) l))`, prove skew-adjointness of spatial
differentiation and alternating integration by parts for higher spatial derivatives, establish the
Euler–Lagrange variational derivative formula for first-order integral functionals, formalize
discrete variational derivatives (including the quotient and average-vector-field constructions),
and prove exact step-by-step and multi-step energy conservation for constant and midpoint
state-dependent skew-adjoint DVD integrators.

## Main declarations

* `Papers.arxiv_2504_01307.SmoothPeriodic`: smooth `2l`-periodic real-valued spatial profiles,
  with ring/algebraic operations, spatial differentiation `spatialDeriv` and
  `iteratedSpatialDeriv`, `L²([-l, l])` inner-product geometry (`[Fact (0 < l)]`), and isometric
  embedding `SmoothPeriodic.toLp` into `L²((-l, l])`.
* `Papers.arxiv_2504_01307.IsSkewAdjointOp`: skew-adjointness `⟪J u, v⟫ = -⟪u, J v⟫` on a real
  inner product space, instantiated by `SmoothPeriodic.spatialDeriv`.
* `Papers.arxiv_2504_01307.HasVariationalDeriv`: directional variational derivative relation
  `(d/dε)|_{ε=0} G(u + ε v) = ⟪δG(u), v⟫` and linearity rules.
* `Papers.arxiv_2504_01307.IsHamiltonianSolutionOn`: evolutionary Hamiltonian PDE trajectory
  `∂_t u = J (δG(u))` and continuous conservation `G(u(t)) = G(u(s))` on convex time intervals.
* `Papers.arxiv_2504_01307.firstOrderIntegralFunctional` and
  `Papers.arxiv_2504_01307.eulerLagrangeFirstOrder`: concrete one-dimensional integral
  functional `∫_{-l}^l G(u, u_x) dx` and its Euler–Lagrange variational derivative
  `∂_u G - ∂_x (∂_{u_x} G)`, proved to satisfy `HasVariationalDeriv` and continuous conservation
  `firstOrderIntegralFunctional_eq_on_convex` along smooth Hamiltonian trajectories.
* `Papers.arxiv_2504_01307.IsDiscreteVariationalDeriv` and
  `Papers.arxiv_2504_01307.IsSymmetricDVD`: discrete variational derivative property
  `G(u) - G(v) = ⟪dvd u v, u - v⟫` with diagonal consistency `dvd u u = δG(u)`.
* `Papers.arxiv_2504_01307.zeroOrderDividedDiffDVD`, `Papers.arxiv_2504_01307.IsWeakAVFDVD`,
  `Papers.arxiv_2504_01307.avfDVD`, `Papers.arxiv_2504_01307.avfPeriodicDVD`: quotient /
  divided-difference and Hilbert / smooth-periodic average-vector-field discrete variational
  derivatives, together with verification of `IsDiscreteVariationalDeriv` and `IsSymmetricDVD`.
* `Papers.arxiv_2504_01307.IsDVDStep` and `Papers.arxiv_2504_01307.IsMidpointSkewDVDStep`:
  semi-analytical DVD time-stepping integrators (with quotient and AVF specializations) and exact
  single-step and multi-step conservation of `G`.

## Source correspondence

* Section 2, equations (1)–(7): Hamiltonian PDE
  formulation, Euler–Lagrange variational derivative, continuous energy conservation, discrete
  variational derivative definition, quotient DVD, and AVF DVD verification.
* Section 3, equations (8)–(10) and the midpoint remark on state-dependent skew-adjoint
  operators: semi-analytical
  DVD schemes and exact invariant preservation.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Interval

namespace Papers.arxiv_2504_01307

/-! ### Smooth `2l`-periodic spatial profile space and `L²([-l, l])` geometry -/

/-- The space of infinitely differentiable `2l`-periodic spatial profiles `u : ℝ → ℝ`, realizing
the smooth periodic function space `𝓕([-l, l]) ⊂ L²([-l, l])` with vanishing boundary terms under
integration by parts. -/
@[ext]
structure SmoothPeriodic (l : ℝ) where
  /-- Underlying real-valued spatial profile on `ℝ`. -/
  toFun : ℝ → ℝ
  /-- Infinite smoothness `u ∈ C^∞(ℝ, ℝ)`. -/
  contDiff : ContDiff ℝ ∞ toFun := by fun_prop
  /-- Spatial periodicity `u(x + 2l) = u(x)` for all `x ∈ ℝ`. -/
  periodic : Function.Periodic toFun (2 * l)

namespace SmoothPeriodic

variable {l : ℝ}

/-- Coercion of a smooth `2l`-periodic profile to its underlying function `ℝ → ℝ`. -/
instance instCoeFun : CoeFun (SmoothPeriodic l) (fun _ ↦ ℝ → ℝ) := ⟨SmoothPeriodic.toFun⟩

/-- Coercion of `SmoothPeriodic.mk` to `ℝ → ℝ`. -/
@[simp]
theorem coe_mk (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2 * l)) :
    ((⟨f, hf, hp⟩ : SmoothPeriodic l) : ℝ → ℝ) = f := by rfl

/-- Continuity of a smooth `2l`-periodic profile. -/
theorem continuous (u : SmoothPeriodic l) : Continuous u :=
  u.contDiff.continuous

/-- Differentiability of a smooth `2l`-periodic profile. -/
theorem differentiable (u : SmoothPeriodic l) : Differentiable ℝ u :=
  u.contDiff.differentiable (by simp)

/-- Periodic boundary value identity `u(-l) = u(l)` at the interval endpoints. -/
@[simp, grind =]
theorem apply_neg_eq_apply_pos (u : SmoothPeriodic l) : u (-l) = u l := by
  have h := u.periodic (-l)
  have harg : -l + 2 * l = l := by ring
  rw [harg] at h
  exact h.symm

/-- Constant `2l`-periodic spatial profile with value `c`. -/
def const (l c : ℝ) : SmoothPeriodic l where
  toFun _ := c
  contDiff := contDiff_const
  periodic _ := rfl

/-- Pointwise evaluation of `const l c`. -/
@[simp, grind =] theorem const_apply (l c x : ℝ) : const l c x = c := by rfl

/-- Zero profile on `SmoothPeriodic l`. -/
instance instZero : Zero (SmoothPeriodic l) := ⟨const l 0⟩

/-- Unit constant profile on `SmoothPeriodic l`. -/
instance instOne : One (SmoothPeriodic l) := ⟨const l 1⟩

/-- Pointwise addition of smooth `2l`-periodic profiles. -/
instance instAdd : Add (SmoothPeriodic l) where
  add u v := ⟨fun x ↦ u x + v x, u.contDiff.add v.contDiff, u.periodic.add v.periodic⟩

/-- Pointwise negation of smooth `2l`-periodic profiles. -/
instance instNeg : Neg (SmoothPeriodic l) where
  neg u := ⟨fun x ↦ -u x, u.contDiff.neg, fun x ↦ by simp [u.periodic x]⟩

/-- Pointwise subtraction of smooth `2l`-periodic profiles. -/
instance instSub : Sub (SmoothPeriodic l) where
  sub u v := ⟨fun x ↦ u x - v x, u.contDiff.sub v.contDiff, u.periodic.sub v.periodic⟩

/-- Pointwise multiplication of smooth `2l`-periodic profiles. -/
instance instMul : Mul (SmoothPeriodic l) where
  mul u v := ⟨fun x ↦ u x * v x, u.contDiff.mul v.contDiff, u.periodic.mul v.periodic⟩

/-- Pointwise real scalar multiplication on `SmoothPeriodic l`. -/
instance instSMul : SMul ℝ (SmoothPeriodic l) where
  smul c u := ⟨fun x ↦ c * u x, contDiff_const.mul u.contDiff, fun x ↦ by simp [u.periodic x]⟩

/-- Pointwise natural-number power on `SmoothPeriodic l`. -/
instance instPow : Pow (SmoothPeriodic l) ℕ where
  pow u n := ⟨fun x ↦ u x ^ n, u.contDiff.pow n, fun x ↦ by simp [u.periodic x]⟩

/-- Natural-number cast into `SmoothPeriodic l`. -/
instance instNatCast : NatCast (SmoothPeriodic l) := ⟨fun n ↦ const l n⟩

/-- Integer cast into `SmoothPeriodic l`. -/
instance instIntCast : IntCast (SmoothPeriodic l) := ⟨fun n ↦ const l n⟩

/-- Pointwise evaluation of `0 : SmoothPeriodic l`. -/
@[simp, grind =] theorem zero_apply (x : ℝ) : (0 : SmoothPeriodic l) x = 0 := by rfl

/-- Pointwise evaluation of `1 : SmoothPeriodic l`. -/
@[simp, grind =] theorem one_apply (x : ℝ) : (1 : SmoothPeriodic l) x = 1 := by rfl

/-- Pointwise evaluation of `u + v`. -/
@[simp, grind =]
theorem add_apply (u v : SmoothPeriodic l) (x : ℝ) : (u + v) x = u x + v x := by rfl

/-- Pointwise evaluation of `-u`. -/
@[simp, grind =] theorem neg_apply (u : SmoothPeriodic l) (x : ℝ) : (-u) x = -u x := by rfl

/-- Pointwise evaluation of `u - v`. -/
@[simp, grind =]
theorem sub_apply (u v : SmoothPeriodic l) (x : ℝ) : (u - v) x = u x - v x := by rfl

/-- Pointwise evaluation of `u * v`. -/
@[simp, grind =]
theorem mul_apply (u v : SmoothPeriodic l) (x : ℝ) : (u * v) x = u x * v x := by rfl

/-- Pointwise evaluation of `c • u`. -/
@[simp, grind =]
theorem smul_apply (c : ℝ) (u : SmoothPeriodic l) (x : ℝ) : (c • u) x = c * u x := by rfl

/-- Pointwise evaluation of `u ^ n`. -/
@[simp, grind =]
theorem pow_apply (u : SmoothPeriodic l) (n : ℕ) (x : ℝ) : (u ^ n) x = u x ^ n := by rfl

private theorem toFun_zero : (0 : SmoothPeriodic l).toFun = fun _ ↦ 0 := rfl

/-- Commutative ring structure on `SmoothPeriodic l` under pointwise operations. -/
instance instCommRing : CommRing (SmoothPeriodic l) where
  add_assoc u v w := by ext x; exact add_assoc _ _ _
  zero_add u := by ext x; exact zero_add _
  add_zero u := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by ext x; exact neg_add_cancel _
  add_comm u v := by ext x; exact add_comm _ _
  sub_eq_add_neg u v := by ext x; exact sub_eq_add_neg _ _
  left_distrib u v w := by ext x; exact mul_add _ _ _
  right_distrib u v w := by ext x; exact add_mul _ _ _
  zero_mul u := by ext x; exact zero_mul _
  mul_zero u := by ext x; exact mul_zero _
  mul_assoc u v w := by ext x; exact mul_assoc _ _ _
  one_mul u := by ext x; exact one_mul _
  mul_one u := by ext x; exact mul_one _
  mul_comm u v := by ext x; exact mul_comm _ _
  natCast_zero := by ext x; exact Nat.cast_zero
  natCast_succ n := by ext x; exact Nat.cast_succ n
  intCast_ofNat n := by ext x; exact Int.cast_natCast n
  intCast_negSucc n := by ext x; exact Int.cast_negSucc n
  npow n u := u ^ n
  npow_zero u := by ext x; exact pow_zero _
  npow_succ n u := by ext x; exact pow_succ _ _

/-- Real vector space structure on `SmoothPeriodic l`. -/
instance instModule : Module ℝ (SmoothPeriodic l) where
  one_smul u := by ext x; exact one_mul _
  mul_smul a b u := by ext x; exact mul_assoc _ _ _
  smul_zero a := by ext x; exact mul_zero _
  smul_add a u v := by ext x; exact mul_add _ _ _
  add_smul a b u := by ext x; exact add_mul _ _ _
  zero_smul u := by ext x; exact zero_mul _

/-- Spatial differentiation `∂_x` as a linear endomorphism of `SmoothPeriodic l`. -/
noncomputable def spatialDeriv {l : ℝ} : SmoothPeriodic l →ₗ[ℝ] SmoothPeriodic l where
  toFun u := ⟨deriv u, (contDiff_infty_iff_deriv.mp u.contDiff).2, u.periodic.deriv⟩
  map_add' u v := by ext x; exact deriv_add (u.differentiable x) (v.differentiable x)
  map_smul' c u := by ext x; exact deriv_const_mul c (u.differentiable x)

/-- Unfolding identity for `spatialDeriv`. -/
theorem spatialDeriv_def (u : SmoothPeriodic l) : (spatialDeriv u : ℝ → ℝ) = deriv u := by rfl

/-- Pointwise evaluation of `spatialDeriv`. -/
@[simp, grind =]
theorem spatialDeriv_apply (u : SmoothPeriodic l) (x : ℝ) : spatialDeriv u x = deriv u x := by rfl

/-- Spatial derivative of a constant profile vanishes. -/
@[simp, grind =]
theorem spatialDeriv_const (c : ℝ) : spatialDeriv (const l c) = 0 := by
  ext x; rw [spatialDeriv_def, zero_apply]; exact deriv_const x c

/-- The `m`-th iterated spatial derivative `∂_x^m` as a linear endomorphism of
`SmoothPeriodic l`. -/
noncomputable def iteratedSpatialDeriv {l : ℝ} (m : ℕ) :
    SmoothPeriodic l →ₗ[ℝ] SmoothPeriodic l :=
  spatialDeriv ^ m

/-- Unfolding identity for `iteratedSpatialDeriv`. -/
theorem iteratedSpatialDeriv_def (m : ℕ) :
    iteratedSpatialDeriv (l := l) m = spatialDeriv ^ m := by rfl

/-- Zeroth iterated spatial derivative is the identity map. -/
@[simp, grind =]
theorem iteratedSpatialDeriv_zero : iteratedSpatialDeriv (l := l) 0 = LinearMap.id := by rfl

/-- Successor recurrence for `iteratedSpatialDeriv`. -/
@[simp, grind =]
theorem iteratedSpatialDeriv_succ (m : ℕ) (u : SmoothPeriodic l) :
    iteratedSpatialDeriv (m + 1) u = spatialDeriv (iteratedSpatialDeriv m u) := by
  rw [iteratedSpatialDeriv_def, pow_succ']; rfl

/-- Coercion of `iteratedSpatialDeriv m u` agrees with `iteratedDeriv m u`. -/
theorem coe_iteratedSpatialDeriv (m : ℕ) (u : SmoothPeriodic l) :
    (iteratedSpatialDeriv m u : ℝ → ℝ) = iteratedDeriv m u := by
  induction m with
  | zero => ext x; simp
  | succ m ih => ext x; rw [iteratedSpatialDeriv_succ, spatialDeriv_apply, ih, iteratedDeriv_succ]

/-- Pointwise evaluation of `iteratedSpatialDeriv`. -/
@[simp, grind =]
theorem iteratedSpatialDeriv_apply (m : ℕ) (u : SmoothPeriodic l) (x : ℝ) :
    iteratedSpatialDeriv m u x = iteratedDeriv m u x :=
  congr_fun (coe_iteratedSpatialDeriv m u) x

/-! #### Genuine `L²([-l, l])` inner product and isometric embedding into `Lp` -/

private theorem eq_zero_on_Icc_of_integral_sq_eq_zero {l : ℝ} (hl : 0 < l)
    {f : ℝ → ℝ} (hf : Continuous f) (hint : ∫ x in -l..l, f x ^ 2 = 0) :
    ∀ x ∈ Icc (-l) l, f x = 0 := by
  have hae : (fun x ↦ f x ^ 2) =ᵐ[volume.restrict (Ioc (-l) l)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith)
      (ae_of_all _ fun x ↦ sq_nonneg (f x)) ((hf.pow 2).intervalIntegrable (-l) l)).mp hint
  intro x hx
  by_contra hfx
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const (hf.pow 2)) x (sq_pos_of_ne_zero hfx)
  let a := max (-l) (x - δ / 2)
  let b := min l (x + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨by linarith, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hsubIoc : Ioc a b ⊆ Ioc (-l) l := Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)
  have hae_ab : ∀ᵐ y ∂volume, y ∈ Ioc a b → False := by
    filter_upwards [ae_restrict_iff' measurableSet_Ioc |>.mp hae] with y hy hy_ab
    have hzero : f y ^ 2 = 0 := hy (hsubIoc hy_ab)
    have h1 : x - δ / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy_ab.1
    have h2 : y ≤ x + δ / 2 := le_trans hy_ab.2 (min_le_right _ _)
    have hgt : 0 < f y ^ 2 := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    linarith
  have hmeas_zero : volume (Ioc a b) = 0 :=
    MeasureTheory.measure_eq_zero_iff_ae_notMem.mpr hae_ab
  rw [Real.volume_Ioc] at hmeas_zero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hmeas_zero

private theorem periodic_zero_of_zero_on_Icc {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * l)) (hIcc : ∀ x ∈ Icc (-l) l, f x = 0) (y : ℝ) :
    f y = 0 := by
  have h2l : 0 < 2 * l := by linarith
  let k : ℤ := ⌊(y + l) / (2 * l)⌋
  let z : ℝ := y - k * (2 * l)
  have hz1 : -l ≤ z := by
    have hmul : (k : ℝ) * (2 * l) ≤ y + l := (le_div_iff₀ h2l).mp (Int.floor_le _)
    dsimp [z]; linarith
  have hz2 : z ≤ l := by
    have hmul : y + l < ((k : ℝ) + 1) * (2 * l) := (div_lt_iff₀ h2l).mp (Int.lt_floor_add_one _)
    dsimp [z]; linarith
  rw [← hp.sub_int_mul_eq k]
  exact hIcc z ⟨hz1, hz2⟩

/-- Core real inner-product structure on `SmoothPeriodic l` given by the `L²([-l, l])` integral
`∫ x in -l..l, u x * v x`. -/
@[instance_reducible]
noncomputable def innerProductCore (l : ℝ) [Fact (0 < l)] :
    InnerProductSpace.Core ℝ (SmoothPeriodic l) where
  inner u v := ∫ x in -l..l, u x * v x
  conj_inner_symm u v := by simp only [starRingEnd_apply, star_trivial]; congr 1 with x; ring
  re_inner_nonneg u := by
    have hl : 0 < l := Fact.out
    change 0 ≤ ∫ x in -l..l, u x * u x
    exact intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ mul_self_nonneg (u x)
  add_left u v w := by
    calc
      (∫ x in -l..l, (u + v) x * w x)
          = ∫ x in -l..l, (u x * w x + v x * w x) := by congr 1 with x; simp [add_mul]
      _ = (∫ x in -l..l, u x * w x) + ∫ x in -l..l, v x * w x :=
            intervalIntegral.integral_add ((u.continuous.mul w.continuous).intervalIntegrable _ _)
              ((v.continuous.mul w.continuous).intervalIntegrable _ _)
  smul_left u v c := by
    simp only [starRingEnd_apply, star_trivial, smul_apply]
    calc
      (∫ x in -l..l, c * u x * v x)
          = ∫ x in -l..l, c * (u x * v x) := by congr 1 with x; ring
      _ = c * ∫ x in -l..l, u x * v x := intervalIntegral.integral_const_mul c _
  definite u hu := by
    have hl : 0 < l := Fact.out
    have hsq : ∫ x in -l..l, u x ^ 2 = 0 := by simpa [sq] using hu
    ext y; rw [toFun_zero]
    exact periodic_zero_of_zero_on_Icc hl u.periodic
      (eq_zero_on_Icc_of_integral_sq_eq_zero hl u.continuous hsq) y

/-- `L²([-l, l])` normed additive group structure on `SmoothPeriodic l` when `0 < l`. -/
noncomputable instance instNormedAddCommGroup [Fact (0 < l)] :
    NormedAddCommGroup (SmoothPeriodic l) :=
  (innerProductCore l).toNormedAddCommGroup

/-- `L²([-l, l])` real inner-product space structure on `SmoothPeriodic l` when `0 < l`. -/
noncomputable instance instInnerProductSpace [Fact (0 < l)] :
    InnerProductSpace ℝ (SmoothPeriodic l) :=
  InnerProductSpace.ofCore (innerProductCore l).toCore

/-- `L²([-l, l])` inner product formula on `SmoothPeriodic l`. -/
@[simp, grind =]
theorem inner_apply [Fact (0 < l)] (u v : SmoothPeriodic l) :
    ⟪u, v⟫_ℝ = ∫ x in -l..l, u x * v x := by rfl

/-- Squared `L²([-l, l])` norm identity `‖u‖ ^ 2 = ∫ x in -l..l, u x ^ 2`. -/
theorem norm_sq_eq_integral [Fact (0 < l)] (u : SmoothPeriodic l) :
    ‖u‖ ^ 2 = ∫ x in -l..l, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_apply]; congr 1 with x; ring

/-- Every smooth `2l`-periodic profile belongs to `L²((-l, l])`. -/
theorem memLp_two_restrict_Ioc (u : SmoothPeriodic l) :
    MemLp u 2 (volume.restrict (Ioc (-l) l)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-l) l) u.continuous.continuousOn
  refine MemLp.of_bound u.continuous.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

/-- Isometric linear embedding of `SmoothPeriodic l` into `L²((-l, l])`, realizing the smooth
periodic space `𝓕([-l, l])` literally as a normed inner-product subspace of `L²([-l, l])`. -/
noncomputable def toLp [Fact (0 < l)] :
    SmoothPeriodic l →ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ioc (-l) l)) :=
  LinearMap.isometryOfInner
    { toFun := fun u ↦ (memLp_two_restrict_Ioc u).toLp u
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(memLp_two_restrict_Ioc (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_two_restrict_Ioc u).toLp u) ((memLp_two_restrict_Ioc v).toLp v),
          (memLp_two_restrict_Ioc u).coeFn_toLp,
          (memLp_two_restrict_Ioc v).coeFn_toLp] with x hx1 hx2 hx3 hx4
        rw [hx1, hx2, Pi.add_apply, hx3, hx4, add_apply]
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]; apply Lp.ext
        filter_upwards [(memLp_two_restrict_Ioc (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_restrict_Ioc u).toLp u),
          (memLp_two_restrict_Ioc u).coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, hx2, Pi.smul_apply, hx3, smul_apply, smul_eq_mul] }
    (fun u v ↦ by
      have hl : 0 < l := Fact.out
      rw [L2.inner_def, inner_apply, intervalIntegral.integral_of_le (by linarith)]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_two_restrict_Ioc u).coeFn_toLp,
        (memLp_two_restrict_Ioc v).coeFn_toLp] with x hxu hxv
      simp [hxu, hxv, mul_comm])

/-- Inner-product preservation under `SmoothPeriodic.toLp`. -/
theorem inner_toLp [Fact (0 < l)] (u v : SmoothPeriodic l) : ⟪toLp u, toLp v⟫_ℝ = ⟪u, v⟫_ℝ :=
  toLp.inner_map_map u v

/-- Norm preservation under `SmoothPeriodic.toLp`. -/
theorem norm_toLp [Fact (0 < l)] (u : SmoothPeriodic l) : ‖toLp u‖ = ‖u‖ :=
  toLp.norm_map u

/-- Almost-everywhere agreement of `toLp u` with `u` on `(-l, l]`. -/
theorem coeFn_toLp [Fact (0 < l)] (u : SmoothPeriodic l) :
    (toLp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (-l) l)] u :=
  (memLp_two_restrict_Ioc u).coeFn_toLp

/-- Integration by parts on `SmoothPeriodic l` shows that `spatialDeriv` is skew-adjoint with
respect to the `L²([-l, l])` inner product. -/
theorem inner_spatialDeriv_left [Fact (0 < l)] (u v : SmoothPeriodic l) :
    ⟪spatialDeriv u, v⟫_ℝ = -⟪u, spatialDeriv v⟫_ℝ := by
  rw [inner_apply, inner_apply]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ u.differentiable.differentiableAt.hasDerivAt)
    (fun x _ ↦ v.differentiable.differentiableAt.hasDerivAt)
    ((spatialDeriv u).continuous.intervalIntegrable (-l) l)
    ((spatialDeriv v).continuous.intervalIntegrable (-l) l)
  have hbdry : u l * v l - u (-l) * v (-l) = 0 := by
    rw [u.apply_neg_eq_apply_pos, v.apply_neg_eq_apply_pos, sub_self]
  simp only [spatialDeriv_apply]; linarith

/-- Orthogonality `⟪∂_x u, u⟫ = 0` on `SmoothPeriodic l`. -/
theorem inner_spatialDeriv_self [Fact (0 < l)] (u : SmoothPeriodic l) :
    ⟪spatialDeriv u, u⟫_ℝ = 0 := by
  have h1 := inner_spatialDeriv_left u u; have h2 := real_inner_comm u (spatialDeriv u); linarith

/-- Higher-order periodic integration by parts: moving the `m`-th spatial derivative across the
`L²([-l, l])` inner product introduces the alternating sign `(-1)^m`. -/
theorem inner_iteratedSpatialDeriv_right [Fact (0 < l)] (m : ℕ) (v w : SmoothPeriodic l) :
    ⟪v, iteratedSpatialDeriv m w⟫_ℝ = (-1 : ℝ) ^ m * ⟪iteratedSpatialDeriv m v, w⟫_ℝ := by
  induction m generalizing v w with
  | zero => simp
  | succ m ih =>
    have h1 : ⟪v, iteratedSpatialDeriv (m + 1) w⟫_ℝ =
        -⟪spatialDeriv v, iteratedSpatialDeriv m w⟫_ℝ := by
      rw [iteratedSpatialDeriv_succ, real_inner_comm, inner_spatialDeriv_left, real_inner_comm]
    have hswap : iteratedSpatialDeriv m (spatialDeriv v) = iteratedSpatialDeriv (m + 1) v := by
      clear ih h1 w; induction m with
      | zero => simp
      | succ k ihk => rw [iteratedSpatialDeriv_succ, ihk, ← iteratedSpatialDeriv_succ]
    rw [h1, ih (spatialDeriv v) w, hswap, pow_succ]; ring

end SmoothPeriodic

/-! ### Hamiltonian PDEs, variational derivatives, and Euler–Lagrange calculus -/

section AbstractVariational

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A linear operator `J : F →ₗ[ℝ] F` on a real inner product space is skew-adjoint if
`⟪J u, v⟫ = -⟪u, J v⟫` for all `u, v ∈ F`. -/
def IsSkewAdjointOp (J : F →ₗ[ℝ] F) : Prop :=
  ∀ u v : F, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ

/-- Unfolding identity for `IsSkewAdjointOp`. -/
theorem isSkewAdjointOp_def (J : F →ₗ[ℝ] F) :
    IsSkewAdjointOp J = ∀ u v : F, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ := by rfl

/-- Characterization of `IsSkewAdjointOp`. -/
@[simp, grind =]
theorem isSkewAdjointOp_iff {J : F →ₗ[ℝ] F} :
    IsSkewAdjointOp J ↔ ∀ u v : F, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ := by rfl

/-- Any skew-adjoint operator satisfies `⟪J u, u⟫ = 0`. -/
theorem IsSkewAdjointOp.inner_self_eq_zero {J : F →ₗ[ℝ] F} (hJ : IsSkewAdjointOp J) (u : F) :
    ⟪J u, u⟫_ℝ = 0 := by
  have h1 := hJ u u; have h2 := real_inner_comm u (J u); linarith

/-- Negation preserves skew-adjointness. -/
theorem IsSkewAdjointOp.neg {J : F →ₗ[ℝ] F} (hJ : IsSkewAdjointOp J) :
    IsSkewAdjointOp (-J) := fun u v ↦ by simp [hJ u v]

/-- Real scalar multiples of a skew-adjoint operator remain skew-adjoint. -/
theorem IsSkewAdjointOp.smul {J : F →ₗ[ℝ] F} (hJ : IsSkewAdjointOp J) (c : ℝ) :
    IsSkewAdjointOp (c • J) := fun u v ↦ by
  simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hJ u v]; ring

/-- Spatial differentiation `∂_x` on `SmoothPeriodic l` is a skew-adjoint linear operator. -/
theorem isSkewAdjointOp_spatialDeriv {l : ℝ} [Fact (0 < l)] :
    IsSkewAdjointOp (SmoothPeriodic.spatialDeriv (l := l)) :=
  SmoothPeriodic.inner_spatialDeriv_left

/-- A map `δG : F → F` is a variational derivative of the functional `G : F → ℝ` if for all
`u, v ∈ F`, `(d/dε)|_{ε=0} G(u + ε • v) = ⟪δG u, v⟫`. -/
def HasVariationalDeriv (G : F → ℝ) (δG : F → F) : Prop :=
  ∀ u v : F, HasDerivAt (fun ε : ℝ ↦ G (u + ε • v)) ⟪δG u, v⟫_ℝ 0

/-- Unfolding identity for `HasVariationalDeriv`. -/
theorem hasVariationalDeriv_def (G : F → ℝ) (δG : F → F) :
    HasVariationalDeriv G δG =
      ∀ u v : F, HasDerivAt (fun ε : ℝ ↦ G (u + ε • v)) ⟪δG u, v⟫_ℝ 0 := by rfl

/-- Characterization of `HasVariationalDeriv`. -/
@[simp, grind =]
theorem hasVariationalDeriv_iff {G : F → ℝ} {δG : F → F} :
    HasVariationalDeriv G δG ↔
      ∀ u v : F, HasDerivAt (fun ε : ℝ ↦ G (u + ε • v)) ⟪δG u, v⟫_ℝ 0 := by rfl

/-- Uniqueness of the variational derivative on a real inner product space. -/
theorem HasVariationalDeriv.unique {G : F → ℝ} {δG₁ δG₂ : F → F}
    (h₁ : HasVariationalDeriv G δG₁) (h₂ : HasVariationalDeriv G δG₂) :
    δG₁ = δG₂ :=
  funext fun u ↦ ext_inner_right ℝ fun v ↦ (h₁ u v).unique (h₂ u v)

/-- Every functional whose Fréchet derivative is represented in the inner product by `δG` has `δG`
as its variational derivative. -/
theorem hasVariationalDeriv_of_hasFDerivAt {G : F → ℝ} {δG : F → F}
    (hG : ∀ w : F, HasFDerivAt G (innerSL ℝ (δG w)) w) :
    HasVariationalDeriv G δG := fun u v ↦ by
  have hline : HasDerivAt (fun ε : ℝ ↦ u + ε • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add u
  simpa [Function.comp_def, innerSL_apply_apply] using
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hG u) hline (by simp)

/-- A constant functional has zero variational derivative. -/
theorem HasVariationalDeriv.const (c : ℝ) :
    HasVariationalDeriv (fun _ : F ↦ c) (fun _ ↦ 0) := fun _ _ ↦ by simp [hasDerivAt_const]

/-- Addition rule for variational derivatives. -/
theorem HasVariationalDeriv.add {G₁ G₂ : F → ℝ} {δG₁ δG₂ : F → F}
    (h₁ : HasVariationalDeriv G₁ δG₁) (h₂ : HasVariationalDeriv G₂ δG₂) :
    HasVariationalDeriv (fun u ↦ G₁ u + G₂ u) (fun u ↦ δG₁ u + δG₂ u) := fun u v ↦ by
  rw [inner_add_left]; exact (h₁ u v).add (h₂ u v)

/-- Subtraction rule for variational derivatives. -/
theorem HasVariationalDeriv.sub {G₁ G₂ : F → ℝ} {δG₁ δG₂ : F → F}
    (h₁ : HasVariationalDeriv G₁ δG₁) (h₂ : HasVariationalDeriv G₂ δG₂) :
    HasVariationalDeriv (fun u ↦ G₁ u - G₂ u) (fun u ↦ δG₁ u - δG₂ u) := fun u v ↦ by
  rw [inner_sub_left]; exact (h₁ u v).sub (h₂ u v)

/-- Scalar multiplication rule for variational derivatives. -/
theorem HasVariationalDeriv.smul {G : F → ℝ} {δG : F → F}
    (h : HasVariationalDeriv G δG) (c : ℝ) :
    HasVariationalDeriv (fun u ↦ c * G u) (fun u ↦ c • δG u) := fun u v ↦ by
  rw [real_inner_smul_left]; exact (h u v).const_mul c

/-- A curve `u : ℝ → F` solves the evolutionary Hamiltonian PDE `∂_t u = J (δG(u))` on a time
set `I ⊆ ℝ`. -/
def IsHamiltonianSolutionOn (J : F →ₗ[ℝ] F) (δG : F → F) (u : ℝ → F) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt u (J (δG (u t))) t

/-- Unfolding identity for `IsHamiltonianSolutionOn`. -/
theorem isHamiltonianSolutionOn_def (J : F →ₗ[ℝ] F) (δG : F → F) (u : ℝ → F) (I : Set ℝ) :
    IsHamiltonianSolutionOn J δG u I = ∀ t ∈ I, HasDerivAt u (J (δG (u t))) t := by rfl

/-- Characterization of `IsHamiltonianSolutionOn`. -/
@[simp, grind =]
theorem isHamiltonianSolutionOn_iff {J : F →ₗ[ℝ] F} {δG : F → F} {u : ℝ → F} {I : Set ℝ} :
    IsHamiltonianSolutionOn J δG u I ↔ ∀ t ∈ I, HasDerivAt u (J (δG (u t))) t := by rfl

/-- Instantaneous energy conservation `(d/dt) G(u(t)) = 0` along solutions of `∂_t u = J (δG(u))`
when `J` is skew-adjoint. -/
theorem IsHamiltonianSolutionOn.hasDerivAt_energy_zero
    {J : F →ₗ[ℝ] F} {G : F → ℝ} {δG : F → F} {u : ℝ → F} {I : Set ℝ}
    (hJ : IsSkewAdjointOp J)
    (hG : ∀ w : F, HasFDerivAt G (innerSL ℝ (δG w)) w)
    (hu : IsHamiltonianSolutionOn J δG u I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (G ∘ u) 0 t := by
  have hcomp := (hG (u t)).comp_hasDerivAt t (hu t ht)
  have hzero : innerSL ℝ (δG (u t)) (J (δG (u t))) = 0 := by
    rw [innerSL_apply_apply, real_inner_comm, hJ.inner_self_eq_zero]
  rwa [hzero] at hcomp

/-- Exact energy conservation `G(u(t)) = G(u(s))` on any convex time interval `I` along solutions
of the Hamiltonian evolution equation `∂_t u = J (δG(u))`. -/
theorem IsHamiltonianSolutionOn.energy_eq_on_convex
    {J : F →ₗ[ℝ] F} {G : F → ℝ} {δG : F → F} {u : ℝ → F} {I : Set ℝ}
    (hI : Convex ℝ I) (hJ : IsSkewAdjointOp J)
    (hG : ∀ w : F, HasFDerivAt G (innerSL ℝ (δG w)) w)
    (hu : IsHamiltonianSolutionOn J δG u I)
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    G (u t) = G (u s) := by
  have hderiv : ∀ τ ∈ I, HasDerivWithinAt (G ∘ u) 0 I τ :=
    fun τ hτ ↦ (hu.hasDerivAt_energy_zero hJ hG hτ).hasDerivWithinAt
  have hle : ‖(G ∘ u) t - (G ∘ u) s‖ ≤ 0 * ‖t - s‖ :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (fun _ _ ↦ by simp) hs ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle

end AbstractVariational

/-! ### Concrete `d = 1` first-order integral functional and Euler–Lagrange formula -/

section EulerLagrange

private theorem partial_deriv_fst {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) (a b : ℝ) :
    deriv (fun t ↦ G t b) a = fderiv ℝ (Function.uncurry G) (a, b) (1, 0) := by
  have hc : HasDerivAt (fun t : ℝ ↦ (t, b)) (1, 0) a :=
    HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a b)
  exact ((hG.differentiable (by simp) (a, b)).hasFDerivAt.comp_hasDerivAt a hc).deriv

private theorem partial_deriv_snd {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) (a b : ℝ) :
    deriv (fun t ↦ G a t) b = fderiv ℝ (Function.uncurry G) (a, b) (0, 1) := by
  have hc : HasDerivAt (fun t : ℝ ↦ (a, t)) (0, 1) b :=
    HasDerivAt.prodMk (hasDerivAt_const b a) (hasDerivAt_id b)
  exact ((hG.differentiable (by simp) (a, b)).hasFDerivAt.comp_hasDerivAt b hc).deriv

/-- First-order local integral functional `𝒢[u] = ∫ x in -l..l, G(u(x), u_x(x)) dx` on
`SmoothPeriodic l`. -/
noncomputable def firstOrderIntegralFunctional (l : ℝ) (G : ℝ → ℝ → ℝ)
    (u : SmoothPeriodic l) : ℝ :=
  ∫ x in -l..l, G (u x) (SmoothPeriodic.spatialDeriv u x)

/-- Unfolding identity for `firstOrderIntegralFunctional`. -/
theorem firstOrderIntegralFunctional_def (l : ℝ) (G : ℝ → ℝ → ℝ) (u : SmoothPeriodic l) :
    firstOrderIntegralFunctional l G u =
      ∫ x in -l..l, G (u x) (SmoothPeriodic.spatialDeriv u x) := by rfl

/-- Evaluation identity for `firstOrderIntegralFunctional`. -/
@[simp, grind =]
theorem firstOrderIntegralFunctional_apply (l : ℝ) (G : ℝ → ℝ → ℝ) (u : SmoothPeriodic l) :
    firstOrderIntegralFunctional l G u =
      ∫ x in -l..l, G (u x) (SmoothPeriodic.spatialDeriv u x) := by rfl

/-- Concrete Euler–Lagrange variational derivative `∂_u G(u, u_x) - ∂_x (∂_{u_x} G(u, u_x))` on
`SmoothPeriodic l` for a smooth density `G : ℝ → ℝ → ℝ`. -/
noncomputable def eulerLagrangeFirstOrder (l : ℝ) (G : ℝ → ℝ → ℝ)
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) (u : SmoothPeriodic l) : SmoothPeriodic l where
  toFun x :=
    deriv (fun a ↦ G a (SmoothPeriodic.spatialDeriv u x)) (u x) -
      deriv (fun y ↦ deriv (fun b ↦ G (u y) b) (SmoothPeriodic.spatialDeriv u y)) x
  contDiff := by
    have hG1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun a ↦ G a p.2) p.1) := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun a ↦ G a p.2) p.1) =
          fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry G) p (1, 0) := by
        ext ⟨a, b⟩; exact partial_deriv_fst hG a b
      rw [heq]; exact (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hG2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun b ↦ G p.1 b) p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun b ↦ G p.1 b) p.2) =
          fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry G) p (0, 1) := by
        ext ⟨a, b⟩; exact partial_deriv_snd hG a b
      rw [heq]; exact (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hpair : ContDiff ℝ ∞ (fun x : ℝ ↦ (u x, SmoothPeriodic.spatialDeriv u x)) :=
      u.contDiff.prodMk (SmoothPeriodic.spatialDeriv u).contDiff
    exact (hG1.comp hpair).sub (contDiff_infty_iff_deriv.mp (hG2.comp hpair)).2
  periodic :=
    (Function.Periodic.sub
      (fun x ↦ by simp only [u.periodic x, (SmoothPeriodic.spatialDeriv u).periodic x])
      (Function.Periodic.deriv fun y ↦ by
        simp only [u.periodic y, (SmoothPeriodic.spatialDeriv u).periodic y]))

/-- Pointwise evaluation of `eulerLagrangeFirstOrder`. -/
@[simp, grind =]
theorem eulerLagrangeFirstOrder_apply (l : ℝ) (G : ℝ → ℝ → ℝ)
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) (u : SmoothPeriodic l) (x : ℝ) :
    eulerLagrangeFirstOrder l G hG u x =
      deriv (fun a ↦ G a (SmoothPeriodic.spatialDeriv u x)) (u x) -
        deriv (fun y ↦ deriv (fun b ↦ G (u y) b) (SmoothPeriodic.spatialDeriv u y)) x := by rfl

private theorem hasDerivAt_firstOrderIntegralFunctional_curve {l : ℝ} [Fact (0 < l)]
    {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (Function.uncurry G))
    {γ : ℝ → SmoothPeriodic l} {v : SmoothPeriodic l} {τ : ℝ}
    (hγ_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ γ p.1 p.2))
    (hγ_dt : ∀ x : ℝ, HasDerivAt (fun σ ↦ γ σ x) (v x) τ)
    (hγ_dx_dt : ∀ x : ℝ, HasDerivAt (fun σ ↦ SmoothPeriodic.spatialDeriv (γ σ) x)
      (SmoothPeriodic.spatialDeriv v x) τ) :
    HasDerivAt (fun σ ↦ firstOrderIntegralFunctional l G (γ σ))
      ⟪eulerLagrangeFirstOrder l G hG (γ τ), v⟫_ℝ τ := by
  let F : ℝ → ℝ → ℝ := fun σ x ↦ G (γ σ x) (SmoothPeriodic.spatialDeriv (γ σ) x)
  have hux : ∀ σ x, SmoothPeriodic.spatialDeriv (γ σ) x =
      fderiv ℝ (fun p : ℝ × ℝ ↦ γ p.1 p.2) (σ, x) (0, 1) :=
    fun σ x ↦ partial_deriv_snd (G := fun a b ↦ γ a b) hγ_smooth σ x
  have hF_smooth : ContDiff ℝ ∞ (Function.uncurry F) := by
    have heq : Function.uncurry F = fun p : ℝ × ℝ ↦
        G (γ p.1 p.2) (fderiv ℝ (fun q : ℝ × ℝ ↦ γ q.1 q.2) p (0, 1)) := by
      ext ⟨σ, x⟩; simp [F, hux]
    rw [heq]
    exact hG.comp (hγ_smooth.prodMk
      ((hγ_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))
  have hderiv_int : HasDerivAt (fun σ ↦ ∫ x in -l..l, F σ x)
      ((∫ x in -l..l, fderiv ℝ (fun σ ↦ F σ x) τ) 1) τ :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem
      (hF_smooth.contDiffOn.of_le (by simp))).hasDerivAt
  have heval_clm : (∫ x in -l..l, fderiv ℝ (fun σ ↦ F σ x) τ) 1 =
      ∫ x in -l..l, (fderiv ℝ (fun σ ↦ F σ x) τ) 1 := by
    let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
    have hfderiv_cont : Continuous (fun x : ℝ ↦ fderiv ℝ (fun σ ↦ F σ x) τ) := by
      have hsub : (fun x : ℝ ↦ fderiv ℝ (fun σ ↦ F σ x) τ) =
          (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)) ∘
            (fun x : ℝ ↦ fderiv ℝ (Function.uncurry F) (τ, x) (1, 0)) := by
        funext x; apply ContinuousLinearMap.ext_ring
        simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingletonCLE_apply_apply,
          one_smul]
        exact fderiv_apply_one_eq_deriv.trans (partial_deriv_fst hF_smooth τ x)
      rw [hsub]
      exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp <|
        ((hF_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.comp
          (continuous_const.prodMk continuous_id)
    exact (ev1.intervalIntegral_comp_comm (hfderiv_cont.intervalIntegrable (-l) l)).symm
  rw [heval_clm] at hderiv_int
  let p₁ : ℝ → ℝ := fun x ↦ deriv (fun a ↦ G a (SmoothPeriodic.spatialDeriv (γ τ) x)) (γ τ x)
  let p₂ : ℝ → ℝ := fun x ↦ deriv (fun b ↦ G (γ τ x) b) (SmoothPeriodic.spatialDeriv (γ τ) x)
  have hpt : ∀ x : ℝ, (fderiv ℝ (fun σ ↦ F σ x) τ) 1 =
      p₁ x * v x + p₂ x * SmoothPeriodic.spatialDeriv v x := fun x ↦ by
    let qx : ℝ × ℝ := (γ τ x, SmoothPeriodic.spatialDeriv (γ τ) x)
    have hdG : DifferentiableAt ℝ (Function.uncurry G) qx := hG.differentiable (by simp) qx
    have hF_d := hdG.hasFDerivAt.comp_hasDerivAt τ (HasDerivAt.prodMk (hγ_dt x) (hγ_dx_dt x))
    have hdecomp : (v x, SmoothPeriodic.spatialDeriv v x) =
        v x • ((1 : ℝ), (0 : ℝ)) + SmoothPeriodic.spatialDeriv v x • ((0 : ℝ), (1 : ℝ)) := by
      apply Prod.ext <;> simp
    calc
      (fderiv ℝ (fun σ ↦ F σ x) τ) 1 = deriv (fun σ ↦ F σ x) τ := fderiv_apply_one_eq_deriv
      _ = fderiv ℝ (Function.uncurry G) qx (v x, SmoothPeriodic.spatialDeriv v x) := hF_d.deriv
      _ = v x * fderiv ℝ (Function.uncurry G) qx (1, 0) +
            SmoothPeriodic.spatialDeriv v x * fderiv ℝ (Function.uncurry G) qx (0, 1) := by
          conv_lhs => rw [hdecomp]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      _ = p₁ x * v x + p₂ x * SmoothPeriodic.spatialDeriv v x := by
          simp only [p₁, p₂, qx, partial_deriv_fst hG, partial_deriv_snd hG]; ring
  let hp₂_smooth : SmoothPeriodic l :=
    { toFun := p₂
      contDiff := by
        have heq : p₂ = fun x ↦ fderiv ℝ (Function.uncurry G)
            (γ τ x, SmoothPeriodic.spatialDeriv (γ τ) x) (0, 1) :=
          funext fun _ ↦ partial_deriv_snd hG _ _
        rw [heq]
        exact ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
          ((γ τ).contDiff.prodMk (SmoothPeriodic.spatialDeriv (γ τ)).contDiff)
      periodic := fun x ↦ by
        simp only [p₂, (γ τ).periodic x, (SmoothPeriodic.spatialDeriv (γ τ)).periodic x] }
  have hp₁_cont : Continuous p₁ := by
    have heq : p₁ = fun x ↦ fderiv ℝ (Function.uncurry G)
        (γ τ x, SmoothPeriodic.spatialDeriv (γ τ) x) (1, 0) :=
      funext fun _ ↦ partial_deriv_fst hG _ _
    rw [heq]
    exact (((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
      ((γ τ).contDiff.prodMk (SmoothPeriodic.spatialDeriv (γ τ)).contDiff)).continuous
  have hp₂_coe : (hp₂_smooth : ℝ → ℝ) = p₂ := SmoothPeriodic.coe_mk _ _ _
  have hp₂_cont : Continuous p₂ := hp₂_coe ▸ hp₂_smooth.continuous
  have hdp₂_cont : Continuous (deriv p₂) :=
    hp₂_coe ▸ (SmoothPeriodic.spatialDeriv hp₂_smooth).continuous
  have hibp : ∫ x in -l..l, p₂ x * SmoothPeriodic.spatialDeriv v x =
      -∫ x in -l..l, deriv p₂ x * v x := by
    have h := SmoothPeriodic.inner_spatialDeriv_left hp₂_smooth v
    rw [SmoothPeriodic.inner_apply, SmoothPeriodic.inner_apply] at h
    simp only [SmoothPeriodic.spatialDeriv_apply, hp₂_coe] at h ⊢; linarith
  have hint1 : IntervalIntegrable (fun x ↦ p₁ x * v x) volume (-l) l :=
    (hp₁_cont.mul v.continuous).intervalIntegrable (-l) l
  have hint2 : IntervalIntegrable (fun x ↦ p₂ x * SmoothPeriodic.spatialDeriv v x) volume (-l) l :=
    (hp₂_cont.mul (SmoothPeriodic.spatialDeriv v).continuous).intervalIntegrable (-l) l
  have hint3 : IntervalIntegrable (fun x ↦ deriv p₂ x * v x) volume (-l) l :=
    (hdp₂_cont.mul v.continuous).intervalIntegrable (-l) l
  have hint_eq : (∫ x in -l..l, (fderiv ℝ (fun σ ↦ F σ x) τ) 1) =
      ⟪eulerLagrangeFirstOrder l G hG (γ τ), v⟫_ℝ := by
    calc
      (∫ x in -l..l, (fderiv ℝ (fun σ ↦ F σ x) τ) 1)
          = ∫ x in -l..l, (p₁ x * v x + p₂ x * SmoothPeriodic.spatialDeriv v x) := by
            congr 1 with x; exact hpt x
      _ = (∫ x in -l..l, p₁ x * v x) +
            ∫ x in -l..l, p₂ x * SmoothPeriodic.spatialDeriv v x :=
          intervalIntegral.integral_add hint1 hint2
      _ = (∫ x in -l..l, p₁ x * v x) - ∫ x in -l..l, deriv p₂ x * v x := by rw [hibp]; ring
      _ = ∫ x in -l..l, (p₁ x * v x - deriv p₂ x * v x) :=
          (intervalIntegral.integral_sub hint1 hint3).symm
      _ = ∫ x in -l..l, (p₁ x - deriv p₂ x) * v x := by congr 1 with x; ring
      _ = ⟪eulerLagrangeFirstOrder l G hG (γ τ), v⟫_ℝ := by rw [SmoothPeriodic.inner_apply]; rfl
  rwa [hint_eq] at hderiv_int

/-- Concrete Euler–Lagrange variational derivative theorem on `SmoothPeriodic l`: for any smooth
density `G(u, u_x)`, the functional `𝒢[u] = ∫_{-l}^l G(u, u_x) dx` has variational derivative
`δ𝒢/δu = ∂_u G(u, u_x) - ∂_x (∂_{u_x} G(u, u_x))`. -/
theorem hasVariationalDeriv_firstOrderIntegralFunctional {l : ℝ} [Fact (0 < l)]
    (G : ℝ → ℝ → ℝ) (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    HasVariationalDeriv (firstOrderIntegralFunctional l G)
      (eulerLagrangeFirstOrder l G hG) := fun u v ↦ by
  have hγ_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (u + p.1 • v) p.2) := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ u p.2 + p.1 * v p.2)
    exact (u.contDiff.comp contDiff_snd).add (contDiff_fst.mul (v.contDiff.comp contDiff_snd))
  have hdt : ∀ x : ℝ, HasDerivAt (fun σ : ℝ ↦ (u + σ • v) x) (v x) 0 := fun x ↦ by
    simpa [SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (u x)
  have hdx_dt : ∀ x : ℝ,
      HasDerivAt (fun σ : ℝ ↦ SmoothPeriodic.spatialDeriv (u + σ • v) x)
        (SmoothPeriodic.spatialDeriv v x) 0 := fun x ↦ by
    simpa [map_add, map_smul, SmoothPeriodic.add_apply, SmoothPeriodic.smul_apply] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (SmoothPeriodic.spatialDeriv v x)).const_add
        (SmoothPeriodic.spatialDeriv u x)
  have hd := hasDerivAt_firstOrderIntegralFunctional_curve hG hγ_smooth hdt hdx_dt
  have h0 : u + (0 : ℝ) • v = u := by simp
  rwa [h0] at hd

/-- Continuous energy conservation along smooth `2l`-periodic spacetime solutions `u(t)(x)` of a
first-order Hamiltonian PDE `∂_t u = J (δ𝒢/δu)` on `I`: for any skew-adjoint operator `J` on
`SmoothPeriodic l`, `𝒢[u(t)] = 𝒢[u(s)]` across any convex time interval `I`. -/
theorem firstOrderIntegralFunctional_eq_on_convex {l : ℝ} [Fact (0 < l)]
    {J : SmoothPeriodic l →ₗ[ℝ] SmoothPeriodic l}
    (hJ : IsSkewAdjointOp J)
    {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (Function.uncurry G))
    {u u_t : ℝ → SmoothPeriodic l} {I : Set ℝ} (hI : Convex ℝ I)
    (hu_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ u p.1 p.2))
    (hu_dt : ∀ t ∈ I, ∀ x : ℝ, HasDerivAt (fun τ ↦ u τ x) (u_t t x) t)
    (hpde : ∀ t ∈ I, u_t t = J (eulerLagrangeFirstOrder l G hG (u t)))
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    firstOrderIntegralFunctional l G (u t) = firstOrderIntegralFunctional l G (u s) := by
  let E : ℝ → ℝ := fun τ ↦ firstOrderIntegralFunctional l G (u τ)
  have hderiv_zero : ∀ τ ∈ I, HasDerivWithinAt E 0 I τ := fun τ hτ ↦ by
    let U : ℝ × ℝ → ℝ := fun q ↦ u q.1 q.2
    have hux : ∀ σ x, SmoothPeriodic.spatialDeriv (u σ) x = fderiv ℝ U (σ, x) (0, 1) :=
      fun σ x ↦ partial_deriv_snd (G := fun a b ↦ u a b) hu_smooth σ x
    have hmixed : ∀ x : ℝ,
        HasDerivAt (fun σ ↦ SmoothPeriodic.spatialDeriv (u σ) x)
          (SmoothPeriodic.spatialDeriv (u_t τ) x) τ := fun x ↦ by
      have hut_eq : ∀ y : ℝ, u_t τ y = fderiv ℝ U (τ, y) (1, 0) := fun y ↦
        (hu_dt τ hτ y).deriv.symm.trans (partial_deriv_fst (G := fun a b ↦ u a b) hu_smooth τ y)
      have hsym : deriv (fun σ ↦ fderiv ℝ U (σ, x) (0, 1)) τ =
          deriv (fun y ↦ fderiv ℝ U (τ, y) (1, 0)) x := by
        have hsym2 := hu_smooth.contDiffAt.isSymmSndFDerivAt (x := (τ, x)) (by simp)
        rw [partial_deriv_fst (G := fun σ y ↦ fderiv ℝ U (σ, y) (0, 1))
              ((hu_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) τ x,
            partial_deriv_snd (G := fun σ y ↦ fderiv ℝ U (σ, y) (1, 0))
              ((hu_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) τ x]
        have hfd : DifferentiableAt ℝ (fderiv ℝ U) (τ, x) :=
          (hu_smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (τ, x)
        have hf1 : fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ U p (0, 1)) (τ, x) (1, 0) =
            fderiv ℝ (fderiv ℝ U) (τ, x) (1, 0) (0, 1) :=
          congr_fun (congr_arg DFunLike.coe (((ContinuousLinearMap.apply ℝ ℝ
            ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (τ, x) hfd.hasFDerivAt).fderiv)) (1, 0)
        have hf2 : fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ U p (1, 0)) (τ, x) (0, 1) =
            fderiv ℝ (fderiv ℝ U) (τ, x) (0, 1) (1, 0) :=
          congr_fun (congr_arg DFunLike.coe (((ContinuousLinearMap.apply ℝ ℝ
            ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (τ, x) hfd.hasFDerivAt).fderiv)) (0, 1)
        change fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ U p (0, 1)) (τ, x) (1, 0) =
          fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ U p (1, 0)) (τ, x) (0, 1)
        rw [hf1, hf2]; exact hsym2 (1, 0) (0, 1)
      have hc_σ : ContDiff ℝ ∞ (fun σ ↦ fderiv ℝ U (σ, x) (0, 1)) :=
        ((hu_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
          (contDiff_id.prodMk contDiff_const)
      have hderiv_σ := (hc_σ.differentiable (by simp) τ).hasDerivAt
      rw [hsym, show (fun y ↦ fderiv ℝ U (τ, y) (1, 0)) = u_t τ from
        funext fun y ↦ (hut_eq y).symm, ← SmoothPeriodic.spatialDeriv_apply (u_t τ) x] at hderiv_σ
      have hfun_ux : (fun σ ↦ fderiv ℝ U (σ, x) (0, 1)) =
          fun σ ↦ SmoothPeriodic.spatialDeriv (u σ) x :=
        funext fun σ ↦ (hux σ x).symm
      rwa [hfun_ux] at hderiv_σ
    have hd := hasDerivAt_firstOrderIntegralFunctional_curve hG hu_smooth (hu_dt τ hτ) hmixed
    have hzero : ⟪eulerLagrangeFirstOrder l G hG (u τ), u_t τ⟫_ℝ = 0 := by
      rw [hpde τ hτ, real_inner_comm, hJ.inner_self_eq_zero]
    rw [hzero] at hd; exact hd.hasDerivWithinAt
  have hle : ‖E t - E s‖ ≤ 0 * ‖t - s‖ :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_zero (fun _ _ ↦ by simp) hs ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle

end EulerLagrange

/-! ### Discrete variational derivatives: general theory, quotient DVD, and AVF DVD -/

section DiscreteVariationalDerivative

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A two-point map `dvd : F → F → F` is a discrete variational derivative of the functional
`G : F → ℝ` with variational derivative `δG : F → F` if `G u - G v = ⟪dvd u v, u - v⟫` for all
`u, v ∈ F` and `dvd u u = δG u` on the diagonal. -/
def IsDiscreteVariationalDeriv (G : F → ℝ) (δG : F → F) (dvd : F → F → F) : Prop :=
  (∀ u v : F, G u - G v = ⟪dvd u v, u - v⟫_ℝ) ∧ ∀ u : F, dvd u u = δG u

/-- Unfolding identity for `IsDiscreteVariationalDeriv`. -/
theorem isDiscreteVariationalDeriv_def (G : F → ℝ) (δG : F → F) (dvd : F → F → F) :
    IsDiscreteVariationalDeriv G δG dvd =
      ((∀ u v : F, G u - G v = ⟪dvd u v, u - v⟫_ℝ) ∧ ∀ u : F, dvd u u = δG u) := by rfl

/-- Characterization of `IsDiscreteVariationalDeriv`. -/
@[simp, grind =]
theorem isDiscreteVariationalDeriv_iff {G : F → ℝ} {δG : F → F} {dvd : F → F → F} :
    IsDiscreteVariationalDeriv G δG dvd ↔
      (∀ u v : F, G u - G v = ⟪dvd u v, u - v⟫_ℝ) ∧ ∀ u : F, dvd u u = δG u := by rfl

/-- Equivalence with the `u ≠ v` off-diagonal formulation: when `u = v`, both `G u - G v` and
`⟪dvd u v, u - v⟫` vanish automatically. -/
theorem isDiscreteVariationalDeriv_iff_ne {G : F → ℝ} {δG : F → F} {dvd : F → F → F} :
    IsDiscreteVariationalDeriv G δG dvd ↔
      (∀ u v : F, u ≠ v → G u - G v = ⟪dvd u v, u - v⟫_ℝ) ∧ ∀ u : F, dvd u u = δG u := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun u v _ ↦ h1 u v, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun u v ↦ ?_, h2⟩⟩
  by_cases huv : u = v
  · subst huv; simp
  · exact h1 u v huv

/-- Difference identity `G u - G v = ⟪dvd u v, u - v⟫` for a discrete variational derivative. -/
theorem IsDiscreteVariationalDeriv.sub_eq_inner {G : F → ℝ} {δG : F → F} {dvd : F → F → F}
    (hdvd : IsDiscreteVariationalDeriv G δG dvd) (u v : F) :
    G u - G v = ⟪dvd u v, u - v⟫_ℝ := hdvd.1 u v

/-- Diagonal consistency `dvd u u = δG u` for a discrete variational derivative. -/
theorem IsDiscreteVariationalDeriv.diag_eq {G : F → ℝ} {δG : F → F} {dvd : F → F → F}
    (hdvd : IsDiscreteVariationalDeriv G δG dvd) (u : F) :
    dvd u u = δG u := hdvd.2 u

/-- Sum rule for discrete variational derivatives. -/
theorem IsDiscreteVariationalDeriv.add {G₁ G₂ : F → ℝ} {δG₁ δG₂ : F → F}
    {dvd₁ dvd₂ : F → F → F}
    (h₁ : IsDiscreteVariationalDeriv G₁ δG₁ dvd₁)
    (h₂ : IsDiscreteVariationalDeriv G₂ δG₂ dvd₂) :
    IsDiscreteVariationalDeriv (fun u ↦ G₁ u + G₂ u) (fun u ↦ δG₁ u + δG₂ u)
      (fun u v ↦ dvd₁ u v + dvd₂ u v) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ by simp [h₁.2 u, h₂.2 u]⟩
  rw [inner_add_left, ← h₁.1 u v, ← h₂.1 u v]; ring

/-- Scalar multiplication rule for discrete variational derivatives. -/
theorem IsDiscreteVariationalDeriv.smul {G : F → ℝ} {δG : F → F} {dvd : F → F → F}
    (h : IsDiscreteVariationalDeriv G δG dvd) (c : ℝ) :
    IsDiscreteVariationalDeriv (fun u ↦ c * G u) (fun u ↦ c • δG u)
      (fun u v ↦ c • dvd u v) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ by simp [h.2 u]⟩
  rw [real_inner_smul_left, ← h.1 u v]; ring

/-- Symmetry of a discrete variational derivative: `dvd u v = dvd v u` for all `u, v ∈ F`. -/
def IsSymmetricDVD {F : Type*} (dvd : F → F → F) : Prop :=
  ∀ u v : F, dvd u v = dvd v u

/-- Unfolding identity for `IsSymmetricDVD`. -/
theorem isSymmetricDVD_def {F : Type*} (dvd : F → F → F) :
    IsSymmetricDVD dvd = ∀ u v : F, dvd u v = dvd v u := by rfl

/-- Characterization of `IsSymmetricDVD`. -/
@[simp, grind =]
theorem isSymmetricDVD_iff {F : Type*} {dvd : F → F → F} :
    IsSymmetricDVD dvd ↔ ∀ u v : F, dvd u v = dvd v u := by rfl

/-! #### Quotient / divided-difference discrete variational derivative -/

/-- Pointwise quotient discrete variational derivative identity on `[-l, l]`: whenever `u(x) ≠ v(x)`
across `[-l, l]`, integrating `((dens u x - dens v x) / (u x - v x)) * (u x - v x)` recovers the
functional increment `𝒢[u] - 𝒢[v]`. -/
theorem quotient_dvd_integral_sub_eq {l : ℝ} (dens : SmoothPeriodic l → ℝ → ℝ)
    (u v : SmoothPeriodic l)
    (hu : IntervalIntegrable (dens u) volume (-l) l)
    (hv : IntervalIntegrable (dens v) volume (-l) l)
    (hne : ∀ x ∈ [[(-l : ℝ), l]], u x ≠ v x) :
    ∫ x in -l..l, ((dens u x - dens v x) / (u x - v x)) * (u x - v x) =
      (∫ x in -l..l, dens u x) - ∫ x in -l..l, dens v x := by
  rw [← intervalIntegral.integral_sub hu hv]
  exact intervalIntegral.integral_congr fun x hx ↦
    div_mul_cancel₀ (dens u x - dens v x) (sub_ne_zero.mpr (hne x hx))

/-- Zero-order local integral functional `𝒢[u] = ∫ x in -l..l, g(u(x)) dx` on
`SmoothPeriodic l`. -/
noncomputable def zeroOrderIntegralFunctional (l : ℝ) (g : ℝ → ℝ) (u : SmoothPeriodic l) : ℝ :=
  ∫ x in -l..l, g (u x)

/-- Unfolding identity for `zeroOrderIntegralFunctional`. -/
theorem zeroOrderIntegralFunctional_def (l : ℝ) (g : ℝ → ℝ) (u : SmoothPeriodic l) :
    zeroOrderIntegralFunctional l g u = ∫ x in -l..l, g (u x) := by rfl

/-- Evaluation identity for `zeroOrderIntegralFunctional`. -/
@[simp, grind =]
theorem zeroOrderIntegralFunctional_apply (l : ℝ) (g : ℝ → ℝ) (u : SmoothPeriodic l) :
    zeroOrderIntegralFunctional l g u = ∫ x in -l..l, g (u x) := by rfl

/-- Zero-order variational derivative `x ↦ g'(u(x))` on `SmoothPeriodic l`. -/
noncomputable def zeroOrderVariationalDeriv {l : ℝ} (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (u : SmoothPeriodic l) : SmoothPeriodic l where
  toFun x := deriv g (u x)
  contDiff := (contDiff_infty_iff_deriv.mp hg).2.comp u.contDiff
  periodic x := by simp [u.periodic x]

/-- Pointwise evaluation of `zeroOrderVariationalDeriv`. -/
@[simp, grind =]
theorem zeroOrderVariationalDeriv_apply {l : ℝ} (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (u : SmoothPeriodic l) (x : ℝ) :
    zeroOrderVariationalDeriv g hg u x = deriv g (u x) := by rfl

/-- Directional variational derivative of `zeroOrderIntegralFunctional l g` on `SmoothPeriodic l`:
for any smooth `g : ℝ → ℝ`, `δ(∫_{-l}^l g(u) dx)/δu = g'(u)`. -/
theorem hasVariationalDeriv_zeroOrderIntegralFunctional {l : ℝ} [Fact (0 < l)]
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    HasVariationalDeriv (zeroOrderIntegralFunctional l g) (zeroOrderVariationalDeriv g hg) := by
  have hG : ContDiff ℝ ∞ (Function.uncurry fun a (_ : ℝ) ↦ g a) := hg.comp contDiff_fst
  have hel := hasVariationalDeriv_firstOrderIntegralFunctional (l := l) (fun a _ ↦ g a) hG
  have heq : eulerLagrangeFirstOrder l (fun a _ ↦ g a) hG = zeroOrderVariationalDeriv g hg := by
    ext u x; rw [eulerLagrangeFirstOrder_apply, zeroOrderVariationalDeriv_apply]; simp
  rwa [heq] at hel

/-- Smooth divided-difference realization of the quotient discrete variational derivative
`(g(u) - g(v)) / (u - v)` on `SmoothPeriodic l`, given pointwise by
`∫ ξ in 0..1, g'(ξ u(x) + (1 - ξ) v(x)) dξ`. -/
noncomputable def zeroOrderDividedDiffDVD {l : ℝ} (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (u v : SmoothPeriodic l) : SmoothPeriodic l where
  toFun x := ∫ ξ in (0 : ℝ)..1, deriv g (ξ * u x + (1 - ξ) * v x)
  contDiff :=
    (((contDiff_infty_iff_deriv.mp hg).2.comp <|
      (contDiff_snd.mul (u.contDiff.comp contDiff_fst)).add
        ((contDiff_const.sub contDiff_snd).mul
          (v.contDiff.comp contDiff_fst)))).parametric_intervalIntegral
  periodic x := by simp only [u.periodic x, v.periodic x]

/-- Pointwise evaluation of `zeroOrderDividedDiffDVD`. -/
@[simp, grind =]
theorem zeroOrderDividedDiffDVD_apply {l : ℝ} (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (u v : SmoothPeriodic l) (x : ℝ) :
    zeroOrderDividedDiffDVD g hg u v x =
      ∫ ξ in (0 : ℝ)..1, deriv g (ξ * u x + (1 - ξ) * v x) := by rfl

/-- Fundamental theorem of calculus identity
`g(b) - g(a) = (∫_0^1 g'(ξ b + (1 - ξ) a) dξ) * (b - a)`. -/
private theorem sub_eq_divided_diff_mul_sub {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (b a : ℝ) :
    g b - g a = (∫ ξ in (0 : ℝ)..1, deriv g (ξ * b + (1 - ξ) * a)) * (b - a) := by
  let φ : ℝ → ℝ := fun ξ ↦ g (ξ * b + (1 - ξ) * a)
  have hderiv : ∀ ξ ∈ [[(0 : ℝ), 1]],
      HasDerivAt φ (deriv g (ξ * b + (1 - ξ) * a) * (b - a)) ξ := fun ξ _ ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ * b) (1 * b) ξ := (hasDerivAt_id ξ).mul_const b
    have h2 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * a) ((0 - 1) * a) ξ := by
      simpa using ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ)).mul_const a
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * b + (1 - τ) * a) (b - a) ξ := by
      convert h1.add h2 using 1; ring
    exact ((hg.differentiable (by simp) _).hasDerivAt).comp ξ hlin
  have hint : IntervalIntegrable (fun ξ ↦ deriv g (ξ * b + (1 - ξ) * a) * (b - a)) volume 0 1 :=
    (((contDiff_infty_iff_deriv.mp hg).2.continuous.comp
      (by fun_prop)).mul continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hφ1 : φ 1 = g b := by simp [φ]
  have hφ0 : φ 0 = g a := by simp [φ]
  rw [hφ1, hφ0, intervalIntegral.integral_mul_const] at hftc
  exact hftc.symm

/-- Off-diagonal quotient identity: whenever `u(x) ≠ v(x)`, `zeroOrderDividedDiffDVD g hg u v x`
equals the algebraic difference quotient `(g(u(x)) - g(v(x))) / (u(x) - v(x))`. -/
theorem zeroOrderDividedDiffDVD_eq_div {l : ℝ} (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (u v : SmoothPeriodic l) {x : ℝ} (hx : u x ≠ v x) :
    zeroOrderDividedDiffDVD g hg u v x = (g (u x) - g (v x)) / (u x - v x) := by
  rw [zeroOrderDividedDiffDVD_apply, eq_div_iff (sub_ne_zero.mpr hx)]
  exact (sub_eq_divided_diff_mul_sub hg (u x) (v x)).symm

/-- `zeroOrderDividedDiffDVD` is unconditionally a discrete variational derivative of
`zeroOrderIntegralFunctional l g` on `SmoothPeriodic l`. -/
theorem isDiscreteVariationalDeriv_zeroOrderDividedDiffDVD {l : ℝ} [Fact (0 < l)]
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    IsDiscreteVariationalDeriv (zeroOrderIntegralFunctional l g)
      (zeroOrderVariationalDeriv g hg) (zeroOrderDividedDiffDVD g hg) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [zeroOrderIntegralFunctional_apply, zeroOrderIntegralFunctional_apply,
      SmoothPeriodic.inner_apply]
    have hu : IntervalIntegrable (fun x ↦ g (u x)) volume (-l) l :=
      (hg.continuous.comp u.continuous).intervalIntegrable (-l) l
    have hv : IntervalIntegrable (fun x ↦ g (v x)) volume (-l) l :=
      (hg.continuous.comp v.continuous).intervalIntegrable (-l) l
    rw [← intervalIntegral.integral_sub hu hv]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [SmoothPeriodic.sub_apply, zeroOrderDividedDiffDVD_apply]
    exact sub_eq_divided_diff_mul_sub hg (u x) (v x)
  · ext x
    rw [zeroOrderDividedDiffDVD_apply, zeroOrderVariationalDeriv_apply]
    have hline : ∀ ξ : ℝ, ξ * u x + (1 - ξ) * u x = u x := fun ξ ↦ by ring
    simp [hline]

/-- `zeroOrderDividedDiffDVD` is symmetric in `(u, v)`. -/
theorem isSymmetricDVD_zeroOrderDividedDiffDVD {l : ℝ} (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
    IsSymmetricDVD (zeroOrderDividedDiffDVD (l := l) g hg) := by
  intro u v; ext x
  rw [zeroOrderDividedDiffDVD_apply, zeroOrderDividedDiffDVD_apply]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun ξ : ℝ ↦ deriv g (ξ * u x + (1 - ξ) * v x)) 1
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  exact intervalIntegral.integral_congr fun ξ _ ↦ by congr 1; ring

/-! #### Average-Vector-Field (AVF) discrete variational derivative -/

/-- Weak inner-product characterization of the average-vector-field discrete variational derivative
`δG_AVF(u, v) = ∫_0^1 δG(ξ u + (1 - ξ) v) dξ`, valid on any real inner product space `F` without
requiring norm-completeness. -/
def IsWeakAVFDVD (δG : F → F) (dvd : F → F → F) : Prop :=
  ∀ u v w : F, ⟪dvd u v, w⟫_ℝ = ∫ ξ in (0 : ℝ)..1, ⟪δG (ξ • u + (1 - ξ) • v), w⟫_ℝ

/-- Unfolding identity for `IsWeakAVFDVD`. -/
theorem isWeakAVFDVD_def (δG : F → F) (dvd : F → F → F) :
    IsWeakAVFDVD δG dvd =
      ∀ u v w : F, ⟪dvd u v, w⟫_ℝ = ∫ ξ in (0 : ℝ)..1, ⟪δG (ξ • u + (1 - ξ) • v), w⟫_ℝ := by rfl

/-- Characterization of `IsWeakAVFDVD`. -/
@[simp, grind =]
theorem isWeakAVFDVD_iff {δG : F → F} {dvd : F → F → F} :
    IsWeakAVFDVD δG dvd ↔
      ∀ u v w : F, ⟪dvd u v, w⟫_ℝ = ∫ ξ in (0 : ℝ)..1, ⟪δG (ξ • u + (1 - ξ) • v), w⟫_ℝ := by rfl

/-- Any operator `dvd` satisfying the weak AVF integral identity is unique. -/
theorem IsWeakAVFDVD.unique {δG : F → F} {dvd₁ dvd₂ : F → F → F}
    (h₁ : IsWeakAVFDVD δG dvd₁) (h₂ : IsWeakAVFDVD δG dvd₂) :
    dvd₁ = dvd₂ :=
  funext fun u ↦ funext fun v ↦ ext_inner_right ℝ fun w ↦ by rw [h₁ u v w, h₂ u v w]

/-- Every operator satisfying the weak AVF identity is symmetric in `(u, v)`. -/
theorem IsWeakAVFDVD.isSymmetricDVD {δG : F → F} {dvd : F → F → F}
    (havf : IsWeakAVFDVD δG dvd) :
    IsSymmetricDVD dvd := fun u v ↦ ext_inner_right ℝ fun w ↦ by
  rw [havf u v w, havf v u w]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun ξ : ℝ ↦ ⟪δG (ξ • u + (1 - ξ) • v), w⟫_ℝ) 1
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  have hseg : (1 - ξ) • u + (1 - (1 - ξ)) • v = ξ • v + (1 - ξ) • u := by
    rw [sub_sub_cancel, add_comm]
  rw [hseg]

/-- On any real inner product space `F`, if `G` has directional variational derivative `δG` and
the directional pairings `ξ ↦ ⟪δG(ξ u + (1 - ξ) v), u - v⟫` are continuous on `[0, 1]`, then every
operator satisfying `IsWeakAVFDVD δG dvd` is unconditionally a discrete variational derivative of
`G` without requiring norm-topology Fréchet differentiability of `G`. -/
theorem IsWeakAVFDVD.isDiscreteVariationalDeriv_of_hasVariationalDeriv
    {G : F → ℝ} {δG : F → F} {dvd : F → F → F}
    (havf : IsWeakAVFDVD δG dvd)
    (hvar : HasVariationalDeriv G δG)
    (hcont : ∀ u v : F, Continuous (fun ξ : ℝ ↦ ⟪δG (ξ • u + (1 - ξ) • v), u - v⟫_ℝ)) :
    IsDiscreteVariationalDeriv G δG dvd := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [havf u v (u - v)]
    let φ : ℝ → ℝ := fun ξ ↦ G (ξ • u + (1 - ξ) • v)
    have hderiv : ∀ ξ ∈ [[(0 : ℝ), 1]],
        HasDerivAt φ ⟪δG (ξ • u + (1 - ξ) • v), u - v⟫_ℝ ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun τ : ℝ ↦ τ - ξ) 1 ξ := by
        simpa using (hasDerivAt_id ξ).sub_const ξ
      have hcomp := HasDerivAt.comp_of_eq ξ (hvar (ξ • u + (1 - ξ) • v) (u - v)) hlin
        (sub_self ξ).symm
      have hfun : ((fun ε : ℝ ↦ G ((ξ • u + (1 - ξ) • v) + ε • (u - v))) ∘ fun τ : ℝ ↦ τ - ξ) =
          φ := by funext τ; simp only [Function.comp_apply, φ]; congr 1; module
      rwa [hfun, mul_one] at hcomp
    have hint : IntervalIntegrable (fun ξ : ℝ ↦ ⟪δG (ξ • u + (1 - ξ) • v), u - v⟫_ℝ) volume 0 1 :=
      (hcont u v).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hφ1 : φ 1 = G u := by simp [φ]
    have hφ0 : φ 0 = G v := by simp [φ]
    rw [hφ1, hφ0] at hftc
    exact hftc.symm
  · apply ext_inner_right ℝ; intro w; rw [havf u u w]
    have hconst : ∀ ξ : ℝ, ξ • u + (1 - ξ) • u = u := fun ξ ↦ by
      rw [← add_smul]; ring_nf; exact one_smul ℝ u
    simp [hconst]

/-- Fundamental verification theorem for the AVF discrete variational derivative: on any real inner
product space `F`, if `G` has Fréchet derivative represented by a continuous variational derivative
`δG`, then every `dvd` satisfying `IsWeakAVFDVD δG dvd` is a discrete variational derivative of
`G`. -/
theorem IsWeakAVFDVD.isDiscreteVariationalDeriv {G : F → ℝ} {δG : F → F} {dvd : F → F → F}
    (havf : IsWeakAVFDVD δG dvd)
    (hG : ∀ w : F, HasFDerivAt G (innerSL ℝ (δG w)) w)
    (hcont : Continuous δG) :
    IsDiscreteVariationalDeriv G δG dvd :=
  havf.isDiscreteVariationalDeriv_of_hasVariationalDeriv (hasVariationalDeriv_of_hasFDerivAt hG)
    fun _ _ ↦ (hcont.comp (by fun_prop)).inner continuous_const

/-- Bochner-integral average-vector-field discrete variational derivative
`avfDVD δG u v = ∫ ξ in 0..1, δG(ξ • u + (1 - ξ) • v)` on a normed real inner product space `F`
(satisfying the weak AVF property whenever `F` is complete). -/
noncomputable def avfDVD (δG : F → F) (u v : F) : F :=
  ∫ ξ in (0 : ℝ)..1, δG (ξ • u + (1 - ξ) • v)

/-- Unfolding identity for `avfDVD`. -/
theorem avfDVD_def (δG : F → F) (u v : F) :
    avfDVD δG u v = ∫ ξ in (0 : ℝ)..1, δG (ξ • u + (1 - ξ) • v) := by rfl

/-- Evaluation identity for `avfDVD`. -/
@[simp, grind =]
theorem avfDVD_apply (δG : F → F) (u v : F) :
    avfDVD δG u v = ∫ ξ in (0 : ℝ)..1, δG (ξ • u + (1 - ξ) • v) := by rfl

/-- On a Hilbert space, `avfDVD δG` satisfies `IsWeakAVFDVD δG (avfDVD δG)` whenever `δG` is
continuous. -/
theorem isWeakAVFDVD_avfDVD [CompleteSpace F] {δG : F → F} (hcont : Continuous δG) :
    IsWeakAVFDVD δG (avfDVD δG) := fun u v w ↦ by
  rw [avfDVD_apply]
  have hint : IntervalIntegrable (fun ξ : ℝ ↦ δG (ξ • u + (1 - ξ) • v)) volume 0 1 :=
    (hcont.comp (by fun_prop)).intervalIntegrable 0 1
  have hclm := ((innerSLFlip ℝ w).intervalIntegral_comp_comm hint).symm
  rwa [innerSLFlip_apply_apply] at hclm

/-- `avfDVD δG` is unconditionally symmetric in `(u, v)`. -/
theorem isSymmetricDVD_avfDVD (δG : F → F) :
    IsSymmetricDVD (avfDVD δG) := fun u v ↦ by
  rw [avfDVD_apply, avfDVD_apply]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun ξ : ℝ ↦ δG (ξ • u + (1 - ξ) • v)) 1
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  have hseg : (1 - ξ) • u + (1 - (1 - ξ)) • v = ξ • v + (1 - ξ) • u := by
    rw [sub_sub_cancel, add_comm]
  rw [hseg]

/-- On a Hilbert space, `avfDVD δG` is a discrete variational derivative of `G` whenever `δG` is
continuous and represents the Fréchet derivative of `G`. -/
theorem isDiscreteVariationalDeriv_avfDVD [CompleteSpace F] {G : F → ℝ} {δG : F → F}
    (hG : ∀ w : F, HasFDerivAt G (innerSL ℝ (δG w)) w) (hcont : Continuous δG) :
    IsDiscreteVariationalDeriv G δG (avfDVD δG) :=
  (isWeakAVFDVD_avfDVD hcont).isDiscreteVariationalDeriv hG hcont

/-- Pointwise smooth-periodic AVF discrete variational derivative
`(avfPeriodicDVD δG h u v)(x) = ∫ ξ in 0..1, δG(ξ u + (1 - ξ) v)(x) dξ` on `SmoothPeriodic l`. -/
noncomputable def avfPeriodicDVD {l : ℝ} (δG : SmoothPeriodic l → SmoothPeriodic l)
    (hsmooth : ∀ u v : SmoothPeriodic l,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ δG (p.2 • u + (1 - p.2) • v) p.1))
    (u v : SmoothPeriodic l) : SmoothPeriodic l where
  toFun x := ∫ ξ in (0 : ℝ)..1, δG (ξ • u + (1 - ξ) • v) x
  contDiff := (hsmooth u v).parametric_intervalIntegral
  periodic x := intervalIntegral.integral_congr fun ξ _ ↦ (δG (ξ • u + (1 - ξ) • v)).periodic x

/-- Pointwise evaluation of `avfPeriodicDVD`. -/
@[simp, grind =]
theorem avfPeriodicDVD_apply {l : ℝ} (δG : SmoothPeriodic l → SmoothPeriodic l)
    (hsmooth : ∀ u v : SmoothPeriodic l,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ δG (p.2 • u + (1 - p.2) • v) p.1))
    (u v : SmoothPeriodic l) (x : ℝ) :
    avfPeriodicDVD δG hsmooth u v x = ∫ ξ in (0 : ℝ)..1, δG (ξ • u + (1 - ξ) • v) x := by rfl

/-- By Fubini's theorem on `[-l, l] × [0, 1]`, `avfPeriodicDVD` satisfies `IsWeakAVFDVD` with
respect to the `L²([-l, l])` inner product on `SmoothPeriodic l`. -/
theorem isWeakAVFDVD_avfPeriodicDVD {l : ℝ} [Fact (0 < l)]
    (δG : SmoothPeriodic l → SmoothPeriodic l)
    (hsmooth : ∀ u v : SmoothPeriodic l,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ δG (p.2 • u + (1 - p.2) • v) p.1)) :
    IsWeakAVFDVD δG (avfPeriodicDVD δG hsmooth) := fun u v w ↦ by
  rw [SmoothPeriodic.inner_apply]
  have hcont : Continuous (fun p : ℝ × ℝ ↦ δG (p.2 • u + (1 - p.2) • v) p.1 * w p.1) :=
    (hsmooth u v).continuous.mul (w.continuous.comp continuous_fst)
  have hint : IntegrableOn
      (Function.uncurry fun x ξ : ℝ ↦ δG (ξ • u + (1 - ξ) • v) x * w x)
      (uIoc (-l) l ×ˢ uIoc 0 1) :=
    (hcont.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  calc
    (∫ x in -l..l, avfPeriodicDVD δG hsmooth u v x * w x)
        = ∫ x in -l..l, ∫ ξ in (0 : ℝ)..1, δG (ξ • u + (1 - ξ) • v) x * w x := by
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          rw [avfPeriodicDVD_apply, ← intervalIntegral.integral_mul_const]
    _ = ∫ ξ in (0 : ℝ)..1, ∫ x in -l..l, δG (ξ • u + (1 - ξ) • v) x * w x :=
          MeasureTheory.intervalIntegral_intervalIntegral_swap hint
    _ = ∫ ξ in (0 : ℝ)..1, ⟪δG (ξ • u + (1 - ξ) • v), w⟫_ℝ := by
          simp only [SmoothPeriodic.inner_apply]

/-- `avfPeriodicDVD` is symmetric in `(u, v)`. -/
theorem isSymmetricDVD_avfPeriodicDVD {l : ℝ}
    (δG : SmoothPeriodic l → SmoothPeriodic l)
    (hsmooth : ∀ u v : SmoothPeriodic l,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ δG (p.2 • u + (1 - p.2) • v) p.1)) :
    IsSymmetricDVD (avfPeriodicDVD δG hsmooth) := fun u v ↦ by
  ext x; rw [avfPeriodicDVD_apply, avfPeriodicDVD_apply]
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun ξ : ℝ ↦ δG (ξ • u + (1 - ξ) • v) x) 1
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  have hseg : (1 - ξ) • u + (1 - (1 - ξ)) • v = ξ • v + (1 - ξ) • u := by
    rw [sub_sub_cancel, add_comm]
  rw [hseg]

/-- `avfPeriodicDVD` is unconditionally a discrete variational derivative of `G` on
`SmoothPeriodic l` whenever `δG` is a directional variational derivative of `G` and `(x, ξ) ↦
δG(ξ u + (1 - ξ) v)(x)` is smooth. -/
theorem isDiscreteVariationalDeriv_avfPeriodicDVD {l : ℝ} [Fact (0 < l)]
    {G : SmoothPeriodic l → ℝ} {δG : SmoothPeriodic l → SmoothPeriodic l}
    (hsmooth : ∀ u v : SmoothPeriodic l,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ δG (p.2 • u + (1 - p.2) • v) p.1))
    (hvar : HasVariationalDeriv G δG) :
    IsDiscreteVariationalDeriv G δG (avfPeriodicDVD δG hsmooth) := by
  refine (isWeakAVFDVD_avfPeriodicDVD δG hsmooth).isDiscreteVariationalDeriv_of_hasVariationalDeriv
    hvar fun u v ↦ ?_
  have hjoint : ContDiff ℝ ∞
      (fun q : ℝ × ℝ ↦ δG (q.1 • u + (1 - q.1) • v) q.2 * (u - v) q.2) :=
    ((hsmooth u v).comp (contDiff_snd.prodMk contDiff_fst)).mul
      ((u - v).contDiff.comp contDiff_snd)
  simpa only [SmoothPeriodic.inner_apply] using hjoint.parametric_intervalIntegral.continuous

/-- Concrete AVF discrete variational derivative of `firstOrderIntegralFunctional l G` on
`SmoothPeriodic l` via `eulerLagrangeFirstOrder l G hG`. -/
theorem isDiscreteVariationalDeriv_avfPeriodicDVD_firstOrder {l : ℝ} [Fact (0 < l)]
    (G : ℝ → ℝ → ℝ) (hG : ContDiff ℝ ∞ (Function.uncurry G))
    (hsmooth : ∀ u v : SmoothPeriodic l,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        eulerLagrangeFirstOrder l G hG (p.2 • u + (1 - p.2) • v) p.1)) :
    IsDiscreteVariationalDeriv (firstOrderIntegralFunctional l G)
      (eulerLagrangeFirstOrder l G hG)
      (avfPeriodicDVD (eulerLagrangeFirstOrder l G hG) hsmooth) :=
  isDiscreteVariationalDeriv_avfPeriodicDVD hsmooth
    (hasVariationalDeriv_firstOrderIntegralFunctional G hG)

end DiscreteVariationalDerivative

/-! ### Semi-analytical discrete variational derivative integrators and energy preservation -/

section SemiAnalyticalDVDIntegrator

/-- Single step of the semi-analytical discrete variational derivative integrator
`u^{k+1} - u^k = Δt • J (dvd u^{k+1} u^k)`. -/
def IsDVDStep {F : Type*} [AddCommGroup F] [Module ℝ F]
    (J : F →ₗ[ℝ] F) (dvd : F → F → F) (dt : ℝ) (uCurr uNext : F) : Prop :=
  uNext - uCurr = dt • J (dvd uNext uCurr)

/-- Unfolding identity for `IsDVDStep`. -/
theorem isDVDStep_def {F : Type*} [AddCommGroup F] [Module ℝ F]
    (J : F →ₗ[ℝ] F) (dvd : F → F → F) (dt : ℝ) (uCurr uNext : F) :
    IsDVDStep J dvd dt uCurr uNext = (uNext - uCurr = dt • J (dvd uNext uCurr)) := by rfl

/-- Characterization of `IsDVDStep`. -/
@[simp, grind =]
theorem isDVDStep_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    {J : F →ₗ[ℝ] F} {dvd : F → F → F} {dt : ℝ} {uCurr uNext : F} :
    IsDVDStep J dvd dt uCurr uNext ↔ uNext - uCurr = dt • J (dvd uNext uCurr) := by rfl

/-- Divided-difference form `(u^{k+1} - u^k) / Δt = J (dvd u^{k+1} u^k)` when `Δt ≠ 0`. -/
theorem isDVDStep_iff_inv_smul {F : Type*} [AddCommGroup F] [Module ℝ F]
    {J : F →ₗ[ℝ] F} {dvd : F → F → F} {dt : ℝ}
    (hdt : dt ≠ 0) {uCurr uNext : F} :
    IsDVDStep J dvd dt uCurr uNext ↔ dt⁻¹ • (uNext - uCurr) = J (dvd uNext uCurr) := by
  rw [isDVDStep_iff]
  exact ⟨fun h ↦ by rw [h, inv_smul_smul₀ hdt], fun h ↦ by rw [← h, smul_inv_smul₀ hdt]⟩

/-- Time-reversibility of `IsDVDStep` under negation of `Δt` when `dvd` is symmetric. -/
theorem IsDVDStep.symm_step {F : Type*} [AddCommGroup F] [Module ℝ F]
    {J : F →ₗ[ℝ] F} {dvd : F → F → F} {dt : ℝ} {uCurr uNext : F}
    (hsym : IsSymmetricDVD dvd) (hstep : IsDVDStep J dvd dt uCurr uNext) :
    IsDVDStep J dvd (-dt) uNext uCurr := by
  rw [isDVDStep_iff] at hstep ⊢
  rw [hsym uCurr uNext, neg_smul, ← hstep, neg_sub]

/-- Midpoint discretization `u^{k+1} - u^k = Δt • J((u^{k+1} + u^k)/2) (dvd u^{k+1} u^k)` for a
state-dependent skew-adjoint operator `J : F → (F →ₗ[ℝ] F)`. -/
def IsMidpointSkewDVDStep {F : Type*} [AddCommGroup F] [Module ℝ F]
    (J : F → (F →ₗ[ℝ] F)) (dvd : F → F → F) (dt : ℝ) (uCurr uNext : F) : Prop :=
  uNext - uCurr = dt • J ((1 / 2 : ℝ) • (uNext + uCurr)) (dvd uNext uCurr)

/-- Unfolding identity for `IsMidpointSkewDVDStep`. -/
theorem isMidpointSkewDVDStep_def {F : Type*} [AddCommGroup F] [Module ℝ F]
    (J : F → (F →ₗ[ℝ] F)) (dvd : F → F → F) (dt : ℝ) (uCurr uNext : F) :
    IsMidpointSkewDVDStep J dvd dt uCurr uNext =
      (uNext - uCurr = dt • J ((1 / 2 : ℝ) • (uNext + uCurr)) (dvd uNext uCurr)) := by rfl

/-- Characterization of `IsMidpointSkewDVDStep`. -/
@[simp, grind =]
theorem isMidpointSkewDVDStep_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    {J : F → (F →ₗ[ℝ] F)} {dvd : F → F → F} {dt : ℝ} {uCurr uNext : F} :
    IsMidpointSkewDVDStep J dvd dt uCurr uNext ↔
      uNext - uCurr = dt • J ((1 / 2 : ℝ) • (uNext + uCurr)) (dvd uNext uCurr) := by rfl

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact single-step energy preservation `G(u^{k+1}) = G(u^k)` for the semi-analytical DVD
integrator whenever `J` is skew-adjoint and `dvd` is a discrete variational derivative of `G`. -/
theorem IsDVDStep.energy_eq {J : F →ₗ[ℝ] F} {G : F → ℝ} {δG : F → F} {dvd : F → F → F}
    {dt : ℝ} {uCurr uNext : F}
    (hJ : IsSkewAdjointOp J)
    (hdvd : IsDiscreteVariationalDeriv G δG dvd)
    (hstep : IsDVDStep J dvd dt uCurr uNext) :
    G uNext = G uCurr := by
  have hdiff : G uNext - G uCurr = 0 := by
    rw [hdvd.sub_eq_inner uNext uCurr, isDVDStep_iff.mp hstep, real_inner_smul_right,
      real_inner_comm, hJ.inner_self_eq_zero, mul_zero]
  exact sub_eq_zero.mp hdiff

/-- Exact multi-step energy preservation `G(u^k) = G(u^0)` for all `k : ℕ` along any trajectory of
the semi-analytical DVD integrator. -/
theorem isDVDStep_energy_eq_initial {J : F →ₗ[ℝ] F} {G : F → ℝ} {δG : F → F}
    {dvd : F → F → F} {dt : ℝ} {u : ℕ → F}
    (hJ : IsSkewAdjointOp J)
    (hdvd : IsDiscreteVariationalDeriv G δG dvd)
    (hsteps : ∀ k : ℕ, IsDVDStep J dvd dt (u k) (u (k + 1))) (k : ℕ) :
    G (u k) = G (u 0) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ((hsteps k).energy_eq hJ hdvd).trans ih

/-- Exact energy preservation `G(u^{k+1}) = G(u^k)` for the midpoint-discretized state-dependent
skew-adjoint DVD integrator. -/
theorem IsMidpointSkewDVDStep.energy_eq {J : F → (F →ₗ[ℝ] F)} {G : F → ℝ} {δG : F → F}
    {dvd : F → F → F} {dt : ℝ} {uCurr uNext : F}
    (hJ : ∀ w : F, IsSkewAdjointOp (J w))
    (hdvd : IsDiscreteVariationalDeriv G δG dvd)
    (hstep : IsMidpointSkewDVDStep J dvd dt uCurr uNext) :
    G uNext = G uCurr :=
  IsDVDStep.energy_eq (hJ ((1 / 2 : ℝ) • (uNext + uCurr))) hdvd (isMidpointSkewDVDStep_iff.mp hstep)

/-- Exact multi-step energy preservation `G(u^k) = G(u^0)` for the midpoint-discretized
state-dependent skew-adjoint DVD integrator. -/
theorem isMidpointSkewDVDStep_energy_eq_initial {J : F → (F →ₗ[ℝ] F)} {G : F → ℝ} {δG : F → F}
    {dvd : F → F → F} {dt : ℝ} {u : ℕ → F}
    (hJ : ∀ w : F, IsSkewAdjointOp (J w))
    (hdvd : IsDiscreteVariationalDeriv G δG dvd)
    (hsteps : ∀ k : ℕ, IsMidpointSkewDVDStep J dvd dt (u k) (u (k + 1))) (k : ℕ) :
    G (u k) = G (u 0) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ((hsteps k).energy_eq hJ hdvd).trans ih

/-! #### Concrete specializations: Quotient DVD scheme and AVF DVD scheme -/

/-- Single step of the concrete zero-order quotient / divided-difference DVD integrator on
`SmoothPeriodic l`. -/
def IsQuotientDVDStep {l : ℝ} (J : SmoothPeriodic l →ₗ[ℝ] SmoothPeriodic l)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (dt : ℝ) (uCurr uNext : SmoothPeriodic l) : Prop :=
  IsDVDStep J (zeroOrderDividedDiffDVD g hg) dt uCurr uNext

/-- Characterization of `IsQuotientDVDStep`. -/
@[simp, grind =]
theorem isQuotientDVDStep_iff {l : ℝ} {J : SmoothPeriodic l →ₗ[ℝ] SmoothPeriodic l}
    {g : ℝ → ℝ} {hg : ContDiff ℝ ∞ g} {dt : ℝ} {uCurr uNext : SmoothPeriodic l} :
    IsQuotientDVDStep J g hg dt uCurr uNext ↔
      uNext - uCurr = dt • J (zeroOrderDividedDiffDVD g hg uNext uCurr) := by
  rw [IsQuotientDVDStep, isDVDStep_iff]

/-- Exact energy preservation for the quotient DVD integrator on `SmoothPeriodic l`. -/
theorem IsQuotientDVDStep.energy_eq {l : ℝ} [Fact (0 < l)]
    {J : SmoothPeriodic l →ₗ[ℝ] SmoothPeriodic l}
    {g : ℝ → ℝ} {hg : ContDiff ℝ ∞ g} {dt : ℝ} {uCurr uNext : SmoothPeriodic l}
    (hJ : IsSkewAdjointOp J)
    (hstep : IsQuotientDVDStep J g hg dt uCurr uNext) :
    zeroOrderIntegralFunctional l g uNext = zeroOrderIntegralFunctional l g uCurr :=
  IsDVDStep.energy_eq hJ (isDiscreteVariationalDeriv_zeroOrderDividedDiffDVD g hg)
    (isQuotientDVDStep_iff.mp hstep)

/-- Single step of the Bochner AVF DVD integrator
`u^{k+1} - u^k = Δt • J (∫_0^1 δG(ξ u^{k+1} + (1 - ξ) u^k) dξ)`. -/
def IsAVFDVDStep (J : F →ₗ[ℝ] F) (δG : F → F) (dt : ℝ) (uCurr uNext : F) : Prop :=
  IsDVDStep J (avfDVD δG) dt uCurr uNext

/-- Characterization of `IsAVFDVDStep`. -/
@[simp, grind =]
theorem isAVFDVDStep_iff {J : F →ₗ[ℝ] F} {δG : F → F} {dt : ℝ} {uCurr uNext : F} :
    IsAVFDVDStep J δG dt uCurr uNext ↔ uNext - uCurr = dt • J (avfDVD δG uNext uCurr) := by
  rw [IsAVFDVDStep, isDVDStep_iff]

/-- Exact energy preservation for the Hilbert-space AVF DVD integrator. -/
theorem IsAVFDVDStep.energy_eq [CompleteSpace F] {J : F →ₗ[ℝ] F} {G : F → ℝ} {δG : F → F}
    {dt : ℝ} {uCurr uNext : F}
    (hJ : IsSkewAdjointOp J)
    (hG : ∀ w : F, HasFDerivAt G (innerSL ℝ (δG w)) w)
    (hcont : Continuous δG)
    (hstep : IsAVFDVDStep J δG dt uCurr uNext) :
    G uNext = G uCurr :=
  IsDVDStep.energy_eq hJ (isDiscreteVariationalDeriv_avfDVD hG hcont)
    (isAVFDVDStep_iff.mp hstep)

/-- Exact energy preservation for any smooth-periodic AVF DVD step on `SmoothPeriodic l`. -/
theorem isDVDStep_avfPeriodicDVD_energy_eq {l : ℝ} [Fact (0 < l)]
    {J : SmoothPeriodic l →ₗ[ℝ] SmoothPeriodic l}
    {G : SmoothPeriodic l → ℝ} {δG : SmoothPeriodic l → SmoothPeriodic l}
    (hsmooth : ∀ u v : SmoothPeriodic l,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ δG (p.2 • u + (1 - p.2) • v) p.1))
    {dt : ℝ} {uCurr uNext : SmoothPeriodic l}
    (hJ : IsSkewAdjointOp J)
    (hvar : HasVariationalDeriv G δG)
    (hstep : IsDVDStep J (avfPeriodicDVD δG hsmooth) dt uCurr uNext) :
    G uNext = G uCurr :=
  IsDVDStep.energy_eq hJ (isDiscreteVariationalDeriv_avfPeriodicDVD hsmooth hvar) hstep

end SemiAnalyticalDVDIntegrator

end Papers.arxiv_2504_01307

end
