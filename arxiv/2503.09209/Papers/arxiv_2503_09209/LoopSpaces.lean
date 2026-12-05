module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "Periodic orbits in
   time-dependent planar Stark-Zeeman systems", arXiv:2503.09209v1,
   https://arxiv.org/abs/2503.09209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Loop Spaces and $L^2$ Calculus on the Unit Circle

This module formalizes the loop space foundations for Urs Frauenfelder, *Periodic orbits in
time-dependent planar Stark-Zeeman systems* (`arXiv:2503.09209v1`), under standard Lean axioms.

It constructs the smooth free loop space $\mathfrak{LQ} = C^\infty(S^1, \mathfrak{Q})$ on
`UnitAddCircle = ℝ ⧸ ℤ` and the smooth $1$-antiperiodic twisted loop space
$\mathfrak{L}_-\mathfrak{Z}$, defines the real $L^2$-inner product and norm, proves integration
by parts for circle derivatives, and establishes the fundamental lemmas of the calculus of
variations for both periodic and antiperiodic loops.

## Main declarations

* `Papers.arxiv_2503_09209.UnitAddCircle`: circle $S^1 = \mathbb{R}/\mathbb{Z}$.
* `Papers.arxiv_2503_09209.FreeLoop`: smooth free loops $C^\infty(S^1, U)$ for $U \subseteq
  \mathbb{C}$.
* `Papers.arxiv_2503_09209.TwistedLoop`: smooth $1$-antiperiodic loops $\mathbb{R} \to U$.
* `Papers.arxiv_2503_09209.l2Inner`, `Papers.arxiv_2503_09209.l2Norm`,
  `Papers.arxiv_2503_09209.loopInner`, `Papers.arxiv_2503_09209.loopNorm`: $L^2$-inner
  product and norm on loops.
* `Papers.arxiv_2503_09209.loopDeriv`, `Papers.arxiv_2503_09209.loopSecondDeriv`: first and
  second derivatives on `FreeLoop`.
* `Papers.arxiv_2503_09209.eq_zero_of_forall_loopInner_eq_zero`,
  `Papers.arxiv_2503_09209.eq_zero_of_forall_twisted_l2Inner_eq_zero`: fundamental lemmas of the
  calculus of variations on $S^1$ and on antiperiodic loops.

## Source correspondence

* Section 2 (`\label{stark}`, lines 76, 137–145): `UnitAddCircle`, `FreeLoop`, `l2Inner`, `l2Norm`,
  `loopInner`, `loopNorm`, `loopDeriv`, `loopSecondDeriv`, and
  `eq_zero_of_forall_loopInner_eq_zero`.
* Section 7 (`\label{correspondence}`, lines 544–549): `TwistedLoop` and
  `eq_zero_of_forall_twisted_l2Inner_eq_zero`.

## Formalization Notes

* Section 2 writes $\langle \xi, \eta \rangle = \int_0^1 \mathrm{Re}(i \xi(t) \bar{\eta}(t))\,dt$
  for the $L^2$-inner product on $\mathfrak{L}\mathbb{C}$. With the factor $i$,
  $\mathrm{Re}(i \xi \bar{\xi}) = 0$ identically, contradicting $\|\xi\| = \sqrt{\langle \xi, \xi
  \rangle}$ and the first variation calculation. `l2Inner` uses the Euclidean inner product
  $\int_0^1 \mathrm{Re}(\xi(t) \bar{\eta}(t))\,dt$.
-/

@[expose] public section

open Complex ComplexConjugate Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2503_09209

/-- Positive-period witness `0 < (1 : ℝ)` equipping `UnitAddCircle = AddCircle (1 : ℝ)` with its
smooth manifold structure from `TauCeti.Geometry.Manifold.Instances.AddCircle`. -/
scoped instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Part 1: Circle `S¹ = ℝ/ℤ`, Free and Twisted Loop Spaces, and Loop Calculus -/

/-- The smooth free loop space $\mathfrak{L}U = C^\infty(S^1, U)$ of smooth maps from
`UnitAddCircle = ℝ ⧸ ℤ` into `U ⊆ ℂ`. -/
@[ext]
structure FreeLoop (U : Set ℂ) where
  /-- The underlying map `UnitAddCircle → ℂ`. -/
  toFun : UnitAddCircle → ℂ
  /-- Smoothness of `toFun` as a map of smooth manifolds. -/
  contMDiff_toFun : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ toFun
  /-- Every point of the circle maps into `U`. -/
  mem_target : ∀ t : UnitAddCircle, toFun t ∈ U

instance instCoeFunFreeLoop {U : Set ℂ} : CoeFun (FreeLoop U) (fun _ ↦ UnitAddCircle → ℂ) where
  coe := FreeLoop.toFun

namespace FreeLoop

@[simp]
theorem coe_mk {U : Set ℂ} (f : UnitAddCircle → ℂ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ f)
    (hm : ∀ t, f t ∈ U) : ((⟨f, hf, hm⟩ : FreeLoop U) : UnitAddCircle → ℂ) = f := rfl

@[simp]
theorem mk_apply {U : Set ℂ} (f : UnitAddCircle → ℂ) (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ f)
    (hm : ∀ t, f t ∈ U) (t : UnitAddCircle) : (⟨f, hf, hm⟩ : FreeLoop U) t = f t := rfl

@[simp]
theorem apply_mem {U : Set ℂ} (q : FreeLoop U) (t : UnitAddCircle) : q t ∈ U :=
  q.mem_target t

/-- Continuous underlying map of a smooth free loop. -/
theorem continuous {U : Set ℂ} (q : FreeLoop U) : Continuous q :=
  q.contMDiff_toFun.continuous

/-- The `1`-periodic lift `ℝ → ℂ` of a free loop `q : FreeLoop U`. -/
def periodicLift {U : Set ℂ} (q : FreeLoop U) : ℝ → ℂ :=
  fun t ↦ q t

/-- Defining formula for `FreeLoop.periodicLift`. -/
theorem periodicLift_def {U : Set ℂ} (q : FreeLoop U) :
    q.periodicLift = fun t : ℝ ↦ q t := rfl

@[simp, grind =]
theorem periodicLift_apply {U : Set ℂ} (q : FreeLoop U) (t : ℝ) :
    q.periodicLift t = q (t : UnitAddCircle) := rfl

/-- The `1`-periodic lift of a smooth free loop is `C^∞` on `ℝ`. -/
theorem contDiff_periodicLift {U : Set ℂ} (q : FreeLoop U) :
    ContDiff ℝ ∞ q.periodicLift := by
  rw [← contMDiff_iff_contDiff]
  exact q.contMDiff_toFun.comp (AddCircle.contMDiff_coe (1 : ℝ) ∞)

/-- The periodic lift of a free loop is `1`-periodic. -/
theorem periodic_periodicLift {U : Set ℂ} (q : FreeLoop U) :
    Periodic q.periodicLift 1 := by
  intro t
  simp only [periodicLift_apply, AddCircle.coe_add_period]

/-- Values of `q.periodicLift` lie in `U`. -/
theorem periodicLift_mem {U : Set ℂ} (q : FreeLoop U) (t : ℝ) :
    q.periodicLift t ∈ U :=
  q.mem_target t

/-- Inclusion of free loop spaces along `U ⊆ V`. -/
def map_subset {U V : Set ℂ} (hUV : U ⊆ V) (q : FreeLoop U) : FreeLoop V where
  toFun := q.toFun
  contMDiff_toFun := q.contMDiff_toFun
  mem_target t := hUV (q.mem_target t)

@[simp, grind =]
theorem map_subset_apply {U V : Set ℂ} (hUV : U ⊆ V) (q : FreeLoop U) (t : UnitAddCircle) :
    q.map_subset hUV t = q t := rfl

@[simp, grind =]
theorem periodicLift_map_subset {U V : Set ℂ} (hUV : U ⊆ V) (q : FreeLoop U) :
    (q.map_subset hUV).periodicLift = q.periodicLift := rfl

/-- Construct a `FreeLoop U` by descending a smooth `1`-periodic curve `f : ℝ → ℂ` taking values in
`U`. -/
noncomputable def ofPeriodic {U : Set ℂ} (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hper : Periodic f 1) (hm : ∀ t : ℝ, f t ∈ U) : FreeLoop U where
  toFun := hper.lift
  contMDiff_toFun := by
    have hcomp : hper.lift ∘ ((↑) : ℝ → UnitAddCircle) = f := funext hper.lift_coe
    rw [← (AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞).contMDiff_comp_iff
      QuotientAddGroup.mk_surjective le_rfl, hcomp, contMDiff_iff_contDiff]
    exact hf
  mem_target t := by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact hm s

@[simp]
theorem ofPeriodic_coe {U : Set ℂ} (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hper : Periodic f 1) (hm : ∀ t : ℝ, f t ∈ U) (t : ℝ) :
    ofPeriodic f hf hper hm (t : UnitAddCircle) = f t := rfl

@[simp]
theorem periodicLift_ofPeriodic {U : Set ℂ} (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hper : Periodic f 1) (hm : ∀ t : ℝ, f t ∈ U) :
    (ofPeriodic f hf hper hm).periodicLift = f := rfl

instance instZero : Zero (FreeLoop (univ : Set ℂ)) where
  zero := ⟨0, contMDiff_const, fun _ ↦ mem_univ _⟩

instance instAdd : Add (FreeLoop (univ : Set ℂ)) where
  add ξ η := ⟨fun t ↦ ξ t + η t, ξ.contMDiff_toFun.add η.contMDiff_toFun, fun _ ↦ mem_univ _⟩

instance instNeg : Neg (FreeLoop (univ : Set ℂ)) where
  neg ξ := ⟨fun t ↦ -ξ t, ξ.contMDiff_toFun.neg, fun _ ↦ mem_univ _⟩

instance instSub : Sub (FreeLoop (univ : Set ℂ)) where
  sub ξ η := ⟨fun t ↦ ξ t - η t, ξ.contMDiff_toFun.sub η.contMDiff_toFun, fun _ ↦ mem_univ _⟩

noncomputable instance instSMulComplex : SMul ℂ (FreeLoop (univ : Set ℂ)) where
  smul c ξ := ⟨fun t ↦ c • ξ t,
    (ContinuousLinearMap.lsmul ℝ ℂ c).contDiff.comp_contMDiff ξ.contMDiff_toFun,
    fun _ ↦ mem_univ _⟩

noncomputable instance instSMulReal : SMul ℝ (FreeLoop (univ : Set ℂ)) where
  smul c ξ := ⟨fun t ↦ c • ξ t,
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ) c).contDiff.comp_contMDiff ξ.contMDiff_toFun,
    fun _ ↦ mem_univ _⟩

@[simp, grind =] theorem zero_apply (t : UnitAddCircle) :
    (0 : FreeLoop (univ : Set ℂ)) t = 0 := rfl
@[simp, grind =] theorem add_apply (ξ η : FreeLoop (univ : Set ℂ)) (t : UnitAddCircle) :
    (ξ + η) t = ξ t + η t := rfl
@[simp, grind =] theorem neg_apply (ξ : FreeLoop (univ : Set ℂ)) (t : UnitAddCircle) :
    (-ξ) t = -ξ t := rfl
@[simp, grind =] theorem sub_apply (ξ η : FreeLoop (univ : Set ℂ)) (t : UnitAddCircle) :
    (ξ - η) t = ξ t - η t := rfl
@[simp, grind =] theorem smul_complex_apply (c : ℂ) (ξ : FreeLoop (univ : Set ℂ))
    (t : UnitAddCircle) : (c • ξ) t = c * ξ t := rfl
@[simp, grind =] theorem smul_real_apply (c : ℝ) (ξ : FreeLoop (univ : Set ℂ))
    (t : UnitAddCircle) : (c • ξ) t = c • ξ t := rfl

@[simp, grind =] theorem periodicLift_zero :
    (0 : FreeLoop (univ : Set ℂ)).periodicLift = 0 := rfl
@[simp, grind =] theorem periodicLift_add (ξ η : FreeLoop (univ : Set ℂ)) :
    (ξ + η).periodicLift = ξ.periodicLift + η.periodicLift := rfl
@[simp, grind =] theorem periodicLift_neg (ξ : FreeLoop (univ : Set ℂ)) :
    (-ξ).periodicLift = -ξ.periodicLift := rfl
@[simp, grind =] theorem periodicLift_sub (ξ η : FreeLoop (univ : Set ℂ)) :
    (ξ - η).periodicLift = ξ.periodicLift - η.periodicLift := rfl

noncomputable instance instAddCommGroup : AddCommGroup (FreeLoop (univ : Set ℂ)) where
  add_assoc a b c := by ext t; exact add_assoc _ _ _
  zero_add a := by ext t; exact zero_add _
  add_zero a := by ext t; exact add_zero _
  nsmul n a := (n : ℝ) • a
  nsmul_zero a := by
    ext t
    change ((0 : ℕ) : ℝ) • a t = 0
    simp
  nsmul_succ n a := by
    ext t
    change ((n + 1 : ℕ) : ℝ) • a t = (n : ℝ) • a t + a t
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  zsmul n a := (n : ℝ) • a
  zsmul_zero' a := by
    ext t
    change ((0 : ℤ) : ℝ) • a t = 0
    simp
  zsmul_succ' n a := by
    ext t
    change (((n + 1 : ℕ) : ℤ) : ℝ) • a t = ((n : ℤ) : ℝ) • a t + a t
    push_cast
    rw [add_smul, one_smul]
  zsmul_neg' n a := by
    ext t
    change ((Int.negSucc n : ℤ) : ℝ) • a t = -((((n.succ : ℕ) : ℤ) : ℝ) • a t)
    rw [Int.cast_negSucc, neg_smul]
    push_cast
    rfl
  neg_add_cancel a := by ext t; exact neg_add_cancel _
  add_comm a b := by ext t; exact add_comm _ _

end FreeLoop

/-- The smooth twisted loop space $\mathfrak{L}_- U = \{z \in C^\infty(\mathbb{R}, U) :
z(t + 1) = -z(t)\}$ of smooth `1`-antiperiodic curves in `U ⊆ ℂ`. -/
@[ext]
structure TwistedLoop (U : Set ℂ) where
  /-- The underlying smooth `1`-antiperiodic map `ℝ → ℂ`. -/
  toFun : ℝ → ℂ
  /-- Smoothness of `toFun` on `ℝ`. -/
  contDiff_toFun : ContDiff ℝ ∞ toFun
  /-- Antiperiodicity `toFun (t + 1) = -toFun t`. -/
  antiperiodic : Antiperiodic toFun 1
  /-- Every real time maps into `U`. -/
  mem_target : ∀ t : ℝ, toFun t ∈ U

instance instCoeFunTwistedLoop {U : Set ℂ} : CoeFun (TwistedLoop U) (fun _ ↦ ℝ → ℂ) where
  coe := TwistedLoop.toFun

namespace TwistedLoop

@[simp]
theorem coe_mk {U : Set ℂ} (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (ha : Antiperiodic f 1)
    (hm : ∀ t, f t ∈ U) : ((⟨f, hf, ha, hm⟩ : TwistedLoop U) : ℝ → ℂ) = f := rfl

@[simp]
theorem mk_apply {U : Set ℂ} (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (ha : Antiperiodic f 1)
    (hm : ∀ t, f t ∈ U) (t : ℝ) : (⟨f, hf, ha, hm⟩ : TwistedLoop U) t = f t := rfl

@[simp, grind =]
theorem apply_add_one {U : Set ℂ} (z : TwistedLoop U) (t : ℝ) :
    z (t + 1) = -z t :=
  z.antiperiodic t

@[simp]
theorem apply_mem {U : Set ℂ} (z : TwistedLoop U) (t : ℝ) : z t ∈ U :=
  z.mem_target t

@[grind =]
theorem norm_add_one {U : Set ℂ} (z : TwistedLoop U) (t : ℝ) :
    ‖z (t + 1)‖ = ‖z t‖ := by
  rw [z.apply_add_one, norm_neg]

@[grind =]
theorem sq_add_one {U : Set ℂ} (z : TwistedLoop U) (t : ℝ) :
    (z (t + 1)) ^ 2 = (z t) ^ 2 := by
  rw [z.apply_add_one, neg_sq]

/-- Continuity of a twisted loop. -/
theorem continuous {U : Set ℂ} (z : TwistedLoop U) : Continuous z :=
  z.contDiff_toFun.continuous

/-- Inclusion of twisted loop spaces along `U ⊆ V`. -/
def map_subset {U V : Set ℂ} (hUV : U ⊆ V) (z : TwistedLoop U) : TwistedLoop V where
  toFun := z.toFun
  contDiff_toFun := z.contDiff_toFun
  antiperiodic := z.antiperiodic
  mem_target t := hUV (z.mem_target t)

@[simp, grind =]
theorem map_subset_apply {U V : Set ℂ} (hUV : U ⊆ V) (z : TwistedLoop U) (t : ℝ) :
    z.map_subset hUV t = z t := rfl

end TwistedLoop

/-- The real $L^2([0, 1], \mathbb{C})$ inner product
$\langle \xi, \eta \rangle = \int_0^1 \mathrm{Re}(\xi(t)\,\overline{\eta(t)})\,dt$. -/
noncomputable def l2Inner (ξ η : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (ξ t * conj (η t)).re

/-- Defining formula for `l2Inner`. -/
theorem l2Inner_def (ξ η : ℝ → ℂ) :
    l2Inner ξ η = ∫ t in (0 : ℝ)..1, (ξ t * conj (η t)).re := rfl

/-- The $L^2([0, 1], \mathbb{C})$ norm $\|\xi\| = \sqrt{\langle \xi, \xi \rangle}$. -/
noncomputable def l2Norm (ξ : ℝ → ℂ) : ℝ :=
  √(l2Inner ξ ξ)

/-- Defining formula for `l2Norm`. -/
theorem l2Norm_def (ξ : ℝ → ℂ) : l2Norm ξ = √(l2Inner ξ ξ) := rfl

/-- The $L^2$-inner product on the free loop space $\mathfrak{L}\mathbb{C}$. -/
noncomputable def loopInner (ξ η : FreeLoop (univ : Set ℂ)) : ℝ :=
  l2Inner ξ.periodicLift η.periodicLift

/-- Defining formula for `loopInner`. -/
theorem loopInner_def (ξ η : FreeLoop (univ : Set ℂ)) :
    loopInner ξ η = l2Inner ξ.periodicLift η.periodicLift := rfl

/-- The $L^2$-norm on the free loop space $\mathfrak{L}\mathbb{C}$. -/
noncomputable def loopNorm (ξ : FreeLoop (univ : Set ℂ)) : ℝ :=
  l2Norm ξ.periodicLift

/-- Defining formula for `loopNorm`. -/
theorem loopNorm_def (ξ : FreeLoop (univ : Set ℂ)) :
    loopNorm ξ = l2Norm ξ.periodicLift := rfl

theorem l2Inner_comm (ξ η : ℝ → ℂ) : l2Inner ξ η = l2Inner η ξ := by
  simp only [l2Inner_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h : conj (ξ t * conj (η t)) = η t * conj (ξ t) := by
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [← conj_re (ξ t * conj (η t)), h]

theorem loopInner_comm (ξ η : FreeLoop (univ : Set ℂ)) :
    loopInner ξ η = loopInner η ξ :=
  l2Inner_comm _ _

@[simp, grind =]
theorem l2Inner_zero_left (η : ℝ → ℂ) : l2Inner 0 η = 0 := by
  simp [l2Inner_def]

@[simp, grind =]
theorem l2Inner_zero_right (ξ : ℝ → ℂ) : l2Inner ξ 0 = 0 := by
  simp [l2Inner_def]

@[simp, grind =]
theorem l2Inner_neg_left (ξ η : ℝ → ℂ) : l2Inner (-ξ) η = -l2Inner ξ η := by
  simp only [l2Inner_def, Pi.neg_apply, neg_mul, neg_re, intervalIntegral.integral_neg]

@[simp, grind =]
theorem l2Inner_neg_right (ξ η : ℝ → ℂ) : l2Inner ξ (-η) = -l2Inner ξ η := by
  simp only [l2Inner_def, Pi.neg_apply, map_neg, mul_neg, neg_re, intervalIntegral.integral_neg]

theorem l2Inner_self_eq_integral_norm_sq (ξ : ℝ → ℂ) :
    l2Inner ξ ξ = ∫ t in (0 : ℝ)..1, ‖ξ t‖ ^ 2 := by
  simp only [l2Inner_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [mul_conj, ofReal_re, normSq_eq_norm_sq]

theorem l2Inner_self_nonneg (ξ : ℝ → ℂ) : 0 ≤ l2Inner ξ ξ := by
  rw [l2Inner_self_eq_integral_norm_sq]
  exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _

theorem l2Norm_nonneg (ξ : ℝ → ℂ) : 0 ≤ l2Norm ξ :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem l2Norm_sq (ξ : ℝ → ℂ) : (l2Norm ξ) ^ 2 = l2Inner ξ ξ :=
  Real.sq_sqrt (l2Inner_self_nonneg ξ)

theorem l2Norm_sq_eq_integral (ξ : ℝ → ℂ) :
    (l2Norm ξ) ^ 2 = ∫ t in (0 : ℝ)..1, ‖ξ t‖ ^ 2 := by
  rw [l2Norm_sq, l2Inner_self_eq_integral_norm_sq]

@[simp, grind =]
theorem loopNorm_sq (ξ : FreeLoop (univ : Set ℂ)) :
    (loopNorm ξ) ^ 2 = loopInner ξ ξ :=
  l2Norm_sq ξ.periodicLift

theorem l2Inner_add_left {ξ₁ ξ₂ η : ℝ → ℂ}
    (h₁ : ContinuousOn ξ₁ (Icc 0 1)) (h₂ : ContinuousOn ξ₂ (Icc 0 1))
    (hη : ContinuousOn η (Icc 0 1)) :
    l2Inner (ξ₁ + ξ₂) η = l2Inner ξ₁ η + l2Inner ξ₂ η := by
  have hi1 : IntervalIntegrable (fun t ↦ (ξ₁ t * conj (η t)).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn
      (h₁.mul (Complex.continuous_conj.comp_continuousOn hη))).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t ↦ (ξ₂ t * conj (η t)).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn
      (h₂.mul (Complex.continuous_conj.comp_continuousOn hη))).intervalIntegrable_of_Icc zero_le_one
  simp only [l2Inner_def, Pi.add_apply, add_mul, add_re]
  exact intervalIntegral.integral_add hi1 hi2

theorem loopInner_add_left (ξ₁ ξ₂ η : FreeLoop (univ : Set ℂ)) :
    loopInner (ξ₁ + ξ₂) η = loopInner ξ₁ η + loopInner ξ₂ η :=
  l2Inner_add_left ξ₁.contDiff_periodicLift.continuous.continuousOn
    ξ₂.contDiff_periodicLift.continuous.continuousOn
    η.contDiff_periodicLift.continuous.continuousOn

@[simp, grind =]
theorem loopInner_neg_left (ξ η : FreeLoop (univ : Set ℂ)) :
    loopInner (-ξ) η = -loopInner ξ η :=
  l2Inner_neg_left _ _

@[simp, grind =]
theorem loopInner_zero_left (η : FreeLoop (univ : Set ℂ)) :
    loopInner 0 η = 0 :=
  l2Inner_zero_left _

@[simp, grind =]
theorem loopInner_zero_right (ξ : FreeLoop (univ : Set ℂ)) :
    loopInner ξ 0 = 0 :=
  l2Inner_zero_right _

/-- Derivative of a `1`-periodic curve is `1`-periodic. -/
theorem periodic_deriv_of_periodic {f : ℝ → ℂ} (hper : Periodic f 1) :
    Periodic (deriv f) 1 := by
  intro t
  have hcomp : (fun s : ℝ ↦ f (s + 1)) = f := funext hper
  have hd : deriv (fun s : ℝ ↦ f (s + 1)) t = deriv f (t + 1) :=
    deriv_comp_add_const f 1 t
  rw [← hd, hcomp]

/-- Derivative of a `1`-antiperiodic curve is `1`-antiperiodic. -/
theorem antiperiodic_deriv_of_antiperiodic {f : ℝ → ℂ} (ha : Antiperiodic f 1) :
    Antiperiodic (deriv f) 1 := by
  intro t
  have hcomp : (fun s : ℝ ↦ f (s + 1)) = -f := funext ha
  have hd : deriv (fun s : ℝ ↦ f (s + 1)) t = deriv f (t + 1) :=
    deriv_comp_add_const f 1 t
  rw [← hd, hcomp, deriv.neg]

/-- The velocity loop $\dot{q} \in \mathfrak{L}\mathbb{C}$ of a smooth loop
`q : FreeLoop U`. -/
noncomputable def loopDeriv {U : Set ℂ} (q : FreeLoop U) : FreeLoop (univ : Set ℂ) :=
  FreeLoop.ofPeriodic (deriv q.periodicLift)
    (contDiff_infty_iff_deriv.mp q.contDiff_periodicLift).2
    (periodic_deriv_of_periodic q.periodic_periodicLift)
    (fun _ ↦ mem_univ _)

/-- Defining characterization of `loopDeriv` via its periodic lift. -/
@[simp]
theorem periodicLift_loopDeriv {U : Set ℂ} (q : FreeLoop U) :
    (loopDeriv q).periodicLift = deriv q.periodicLift := rfl

@[simp]
theorem loopDeriv_coe {U : Set ℂ} (q : FreeLoop U) (t : ℝ) :
    loopDeriv q (t : UnitAddCircle) = deriv q.periodicLift t := rfl

/-- At `t : UnitAddCircle`, `loopDeriv q t` coincides with the manifold derivative
`mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) q t (1 : ℝ)` evaluated at the unit tangent vector `1 : ℝ`
(`TangentSpace 𝓘(ℝ) t = ℝ` and `TangentSpace 𝓘(ℝ, ℂ) (q t) = ℂ`). -/
theorem loopDeriv_eq_mfderiv {U : Set ℂ} (q : FreeLoop U) (t : UnitAddCircle) :
    (loopDeriv q t : TangentSpace 𝓘(ℝ, ℂ) (q t)) =
      mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) q t ((1 : ℝ) : TangentSpace 𝓘(ℝ) t) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [loopDeriv_coe, ← AddCircle.mfderiv_comp_coe]
  have hcomp : q ∘ ((↑) : ℝ → UnitAddCircle) = q.periodicLift := rfl
  change (deriv q.periodicLift s : TangentSpace 𝓘(ℝ, ℂ) ((q ∘ ((↑) : ℝ → UnitAddCircle)) s)) =
    mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (q ∘ ((↑) : ℝ → UnitAddCircle)) s ((1 : ℝ) : TangentSpace 𝓘(ℝ) s)
  rw [hcomp, mfderiv_eq_fderiv]
  rfl

/-- The acceleration loop $\ddot{q} \in \mathfrak{L}\mathbb{C}$ of a smooth loop
`q : FreeLoop U`. -/
noncomputable def loopSecondDeriv {U : Set ℂ} (q : FreeLoop U) : FreeLoop (univ : Set ℂ) :=
  loopDeriv (loopDeriv q)

/-- Defining formula for `loopSecondDeriv`. -/
theorem loopSecondDeriv_def {U : Set ℂ} (q : FreeLoop U) :
    loopSecondDeriv q = loopDeriv (loopDeriv q) := rfl

@[simp]
theorem periodicLift_loopSecondDeriv {U : Set ℂ} (q : FreeLoop U) :
    (loopSecondDeriv q).periodicLift = deriv (deriv q.periodicLift) := rfl

@[simp]
theorem loopSecondDeriv_coe {U : Set ℂ} (q : FreeLoop U) (t : ℝ) :
    loopSecondDeriv q (t : UnitAddCircle) = deriv (deriv q.periodicLift) t := rfl

private lemma hasDerivAt_re_mul_conj {ξ η : ℝ → ℂ} {t : ℝ}
    (h1 : HasDerivAt ξ (deriv ξ t) t) (h2 : HasDerivAt η (deriv η t) t) :
    HasDerivAt (fun s ↦ (ξ s * conj (η s)).re)
      ((deriv ξ t * conj (η t)).re + (ξ t * conj (deriv η t)).re) t := by
  have heq : (fun s ↦ (ξ s * conj (η s)).re) = fun s ↦ inner ℝ (η s) (ξ s) := by
    ext s
    simp [Complex.inner]
  have hrhs : (deriv ξ t * conj (η t)).re + (ξ t * conj (deriv η t)).re =
      inner ℝ (η t) (deriv ξ t) + inner ℝ (deriv η t) (ξ t) := by
    simp only [Complex.inner, mul_re, conj_re, conj_im]
  rw [heq, hrhs]
  exact h2.inner ℝ h1

private lemma l2Inner_deriv_left_of_boundary_zero {ξ η : ℝ → ℂ}
    (hξ : ContDiff ℝ 1 ξ) (hη : ContDiff ℝ 1 η)
    (hbd : (ξ 1 * conj (η 1)).re - (ξ 0 * conj (η 0)).re = 0) :
    l2Inner (deriv ξ) η = -l2Inner ξ (deriv η) := by
  have hd_prod : ∀ t : ℝ, HasDerivAt (fun s ↦ (ξ s * conj (η s)).re)
      ((deriv ξ t * conj (η t)).re + (ξ t * conj (deriv η t)).re) t :=
    fun t ↦ hasDerivAt_re_mul_conj (hξ.differentiable one_ne_zero t).hasDerivAt
      (hη.differentiable one_ne_zero t).hasDerivAt
  have hint1 : IntervalIntegrable (fun t ↦ (deriv ξ t * conj (η t)).re) volume 0 1 :=
    (Complex.continuous_re.comp ((hξ.continuous_deriv le_rfl).mul
      (Complex.continuous_conj.comp hη.continuous))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t ↦ (ξ t * conj (deriv η t)).re) volume 0 1 :=
    (Complex.continuous_re.comp (hξ.continuous.mul
      (Complex.continuous_conj.comp (hη.continuous_deriv le_rfl)))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd_prod t) (hint1.add hint2)
  rw [hbd, intervalIntegral.integral_add hint1 hint2] at hftc
  simp only [l2Inner_def]; linarith

/-- Integration by parts for the $L^2$-inner product of `1`-periodic `C¹` functions:
$\langle \xi', \eta \rangle = -\langle \xi, \eta' \rangle$. -/
theorem l2Inner_deriv_left_of_periodic {ξ η : ℝ → ℂ}
    (hξ : ContDiff ℝ 1 ξ) (hη : ContDiff ℝ 1 η)
    (hpξ : Periodic ξ 1) (hpη : Periodic η 1) :
    l2Inner (deriv ξ) η = -l2Inner ξ (deriv η) :=
  l2Inner_deriv_left_of_boundary_zero hξ hη <| by
    have hξ1 : ξ 1 = ξ 0 := by simpa using hpξ 0
    have hη1 : η 1 = η 0 := by simpa using hpη 0
    rw [hξ1, hη1, sub_self]

/-- Integration by parts for the $L^2$-inner product of `1`-antiperiodic `C¹` functions:
$\langle \xi', \eta \rangle = -\langle \xi, \eta' \rangle$. -/
theorem l2Inner_deriv_left_of_antiperiodic {ξ η : ℝ → ℂ}
    (hξ : ContDiff ℝ 1 ξ) (hη : ContDiff ℝ 1 η)
    (haξ : Antiperiodic ξ 1) (haη : Antiperiodic η 1) :
    l2Inner (deriv ξ) η = -l2Inner ξ (deriv η) :=
  l2Inner_deriv_left_of_boundary_zero hξ hη <| by
    have hξ1 : ξ 1 = -ξ 0 := by simpa using haξ 0
    have hη1 : η 1 = -η 0 := by simpa using haη 0
    rw [hξ1, hη1, map_neg, neg_mul_neg, sub_self]

/-- Circle integration by parts:
$\langle \dot{q}, \dot{\xi} \rangle = -\langle \ddot{q}, \xi \rangle$. -/
theorem loopInner_loopDeriv_left {U : Set ℂ} (q : FreeLoop U) (ξ : FreeLoop (univ : Set ℂ)) :
    loopInner (loopDeriv q) (loopDeriv ξ) = -loopInner (loopSecondDeriv q) ξ := by
  rw [loopInner_def, loopInner_def, periodicLift_loopDeriv, periodicLift_loopDeriv,
    periodicLift_loopSecondDeriv, l2Inner_comm,
    l2Inner_deriv_left_of_periodic (ξ.contDiff_periodicLift.of_le (by simp))
      ((contDiff_infty_iff_deriv.mp q.contDiff_periodicLift).2.of_le (by simp))
      ξ.periodic_periodicLift (periodic_deriv_of_periodic q.periodic_periodicLift),
    l2Inner_comm]

private lemma contDiff_tsum_int_shift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ Ioo 0 1) (sgn : ℤ → ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ∑' k : ℤ, sgn k * f (t - k)) := by
  refine contDiff_iff_contDiffAt.mpr fun t₀ ↦ ?_
  let k₀ : ℤ := ⌊t₀⌋
  have hU_mem : Ioo ((k₀ : ℝ) - 1) ((k₀ : ℝ) + 2) ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith [Int.floor_le t₀], by linarith [Int.lt_floor_add_one t₀]⟩
  let S : Finset ℤ := {k₀ - 1, k₀, k₀ + 1}
  have hev : (fun t : ℝ ↦ ∑' k : ℤ, sgn k * f (t - k)) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ ∑ k ∈ S, sgn k * f (t - k) := by
    filter_upwards [hU_mem] with t ht
    refine tsum_eq_sum fun k hk ↦ ?_
    have hf0 : f (t - k) = 0 := by
      by_contra hne
      obtain ⟨h0, h1⟩ := hsupp (subset_tsupport f (Function.mem_support.mpr hne))
      apply hk; simp only [S, Finset.mem_insert, Finset.mem_singleton]
      have h1' : k < k₀ + 2 := by exact_mod_cast (by linarith [ht.2] : (k : ℝ) < (k₀ : ℝ) + 2)
      have h2' : k₀ - 2 < k := by exact_mod_cast (by linarith [ht.1] : (k₀ : ℝ) - 2 < (k : ℝ))
      omega
    simp [hf0]
  exact (ContDiff.sum fun k _ ↦
    contDiff_const.mul (hf.comp (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq
    hev

private lemma exists_bump_re_mul_conj_pos {g : ℝ → ℂ} (hg : Continuous g) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hne : g t₀ ≠ 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioo 0 1 ∧
      0 < ∫ t in (0 : ℝ)..1, (g t * conj ((f t : ℂ) * g t₀)).re := by
  have hpos₀ : 0 < (g t₀ * conj (g t₀)).re := by rw [mul_conj, ofReal_re, normSq_pos]; exact hne
  let V : Set ℝ := Ioo 0 1 ∩ {t : ℝ | 0 < (g t * conj (g t₀)).re}
  have hV_open : IsOpen V := isOpen_Ioo.inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp (hg.mul continuous_const)))
  obtain ⟨f, htsupp, _, hf_smooth, hf_range, hf_t₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hV_open.mem_nhds ⟨ht₀, hpos₀⟩)
  refine ⟨f, hf_smooth, htsupp.trans inter_subset_left, ?_⟩
  have hident : ∀ t : ℝ, (g t * conj ((f t : ℂ) * g t₀)).re = f t * (g t * conj (g t₀)).re := by
    intro t
    have hmul : g t * conj ((f t : ℂ) * g t₀) = (f t : ℂ) * (g t * conj (g t₀)) := by
      rw [map_mul, conj_ofReal]; ring
    rw [hmul, re_ofReal_mul]
  simp_rw [hident]
  refine intervalIntegral.integral_pos zero_lt_one
    ((hf_smooth.continuous.mul
      (Complex.continuous_re.comp (hg.mul continuous_const))).continuousOn) (fun t _ ↦ ?_)
    ⟨t₀, Ioo_subset_Icc_self ht₀, by rw [hf_t₀, one_mul]; exact hpos₀⟩
  by_cases hsupp_t : f t = 0
  · simp [hsupp_t]
  · exact mul_nonneg (hf_range ⟨t, rfl⟩).1
      (htsupp (subset_tsupport f (Function.mem_support.mpr hsupp_t))).2.le

private lemma tsum_int_shift_eq_on_Ioo {f : ℝ → ℝ} (htsupp : tsupport f ⊆ Ioo 0 1)
    (sgn : ℤ → ℝ) (hsgn0 : sgn 0 = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∑' k : ℤ, sgn k * f (t - k)) = f t := by
  rw [tsum_eq_single 0]
  · simp [hsgn0]
  · intro k hk
    have hf0 : f (t - k) = 0 := by
      by_contra hfnz
      obtain ⟨h0, h1⟩ := htsupp (subset_tsupport f (Function.mem_support.mpr hfnz))
      have hk1 : k < 1 := by exact_mod_cast (by linarith [ht.2] : (k : ℝ) < 1)
      have hk2 : -1 < k := by exact_mod_cast (by linarith [ht.1] : (-1 : ℝ) < k)
      exact hk (by omega)
    simp [hf0]

/-- **Fundamental lemma of the calculus of variations on `S¹` (`FreeLoop`)**: if `g : ℝ → ℂ` is
continuous and `1`-periodic and $\langle g, \xi \rangle = 0$ for every smooth loop
$\xi \in \mathfrak{L}\mathbb{C}$, then `g = 0`. -/
theorem eq_zero_of_forall_loopInner_eq_zero {g : ℝ → ℂ} (hg : Continuous g)
    (hper : Periodic g 1)
    (horth : ∀ ξ : FreeLoop (univ : Set ℂ), l2Inner g ξ.periodicLift = 0) :
    g = 0 := by
  suffices hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 by
    have hcl : EqOn g 0 (closure (Ioo (0 : ℝ) 1)) := EqOn.closure hIoo hg continuous_const
    rw [closure_Ioo zero_ne_one] at hcl
    ext t
    have hgt : g (t - ⌊t⌋) = g t := by simpa using hper.sub_zsmul_eq (x := t) ⌊t⌋
    exact hgt ▸ hcl ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  intro t₀ ht₀; by_contra hne
  obtain ⟨f, hf_sm, htsupp, hint_pos⟩ := exists_bump_re_mul_conj_pos hg ht₀ hne
  let φ : ℝ → ℝ := fun t ↦ ∑' k : ℤ, (1 : ℝ) * f (t - k)
  have hφ_sm : ContDiff ℝ ∞ φ := contDiff_tsum_int_shift hf_sm htsupp (fun _ ↦ 1)
  have hφ_per : Periodic φ 1 := fun t ↦ by
    dsimp [φ]; rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ))]
    congr 1; ext k
    have harg : t + 1 - ↑(k + 1) = t - (k : ℝ) := by push_cast; ring
    change 1 * f (t + 1 - ↑(k + 1)) = 1 * f (t - ↑k); rw [harg]
  let ξf : ℝ → ℂ := fun t ↦ (φ t : ℂ) * g t₀
  let ξ : FreeLoop (univ : Set ℂ) := FreeLoop.ofPeriodic ξf
    ((Complex.ofRealCLM.contDiff.comp hφ_sm).mul contDiff_const)
    (fun t ↦ by dsimp [ξf]; rw [hφ_per t]) (fun _ ↦ mem_univ _)
  have hzero : l2Inner g ξf = 0 := horth ξ
  have heq_int : l2Inner g ξf = ∫ t in (0 : ℝ)..1, (g t * conj ((f t : ℂ) * g t₀)).re :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ by
      dsimp [ξf, φ]; rw [tsum_int_shift_eq_on_Ioo htsupp (fun _ ↦ 1) rfl ht]
  linarith

/-- **Fundamental lemma of the calculus of variations on `TwistedLoop`**: if `g : ℝ → ℂ` is
continuous and `1`-antiperiodic and $\langle g, \zeta \rangle = 0$ for every smooth `1`-antiperiodic
loop $\zeta \in \mathfrak{L}_-\mathbb{C}$, then `g = 0`. -/
theorem eq_zero_of_forall_twisted_l2Inner_eq_zero {g : ℝ → ℂ} (hg : Continuous g)
    (ha : Antiperiodic g 1)
    (horth : ∀ ζ : TwistedLoop (univ : Set ℂ), l2Inner g ζ = 0) :
    g = 0 := by
  suffices hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 by
    have hcl : EqOn g 0 (closure (Ioo (0 : ℝ) 1)) := EqOn.closure hIoo hg continuous_const
    rw [closure_Ioo zero_ne_one] at hcl
    have hper2 : Periodic g 2 := by simpa using ha.periodic_two_mul
    have hIcc2 : ∀ t ∈ Icc (0 : ℝ) 2, g t = 0 := fun t ht ↦ by
      by_cases ht1 : t ≤ 1
      · exact hcl ⟨ht.1, ht1⟩
      · have hgt : g t = -g (t - 1) := by have := ha (t - 1); rwa [sub_add_cancel] at this
        have h0 : g (t - 1) = 0 := hcl ⟨by linarith, by linarith [ht.2]⟩
        rw [hgt, h0, neg_zero]
    ext t
    exact (hper2.sub_int_mul_eq ⌊t / 2⌋) ▸ hIcc2 _
      ⟨by linarith [Int.floor_le (t / 2)], by linarith [Int.lt_floor_add_one (t / 2)]⟩
  intro t₀ ht₀; by_contra hne
  obtain ⟨f, hf_sm, htsupp, hint_pos⟩ := exists_bump_re_mul_conj_pos hg ht₀ hne
  let sgn : ℤ → ℝ := fun k ↦ (-1 : ℝ) ^ k
  let φ : ℝ → ℝ := fun t ↦ ∑' k : ℤ, sgn k * f (t - k)
  have hφ_sm : ContDiff ℝ ∞ φ := contDiff_tsum_int_shift hf_sm htsupp sgn
  have hφ_anti : Antiperiodic φ 1 := fun t ↦ by
    dsimp [φ]; rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ)), ← tsum_neg]
    congr 1; ext k
    have hsgn : sgn (k + 1) = -sgn k := by dsimp [sgn]; rw [zpow_add₀ (by norm_num), zpow_one]; ring
    have harg : t + 1 - ↑(k + 1) = t - (k : ℝ) := by push_cast; ring
    change sgn (k + 1) * f (t + 1 - ↑(k + 1)) = -(sgn k * f (t - k))
    rw [hsgn, harg, neg_mul]
  let ζf : ℝ → ℂ := fun t ↦ (φ t : ℂ) * g t₀
  let ζ : TwistedLoop (univ : Set ℂ) := ⟨ζf,
    (Complex.ofRealCLM.contDiff.comp hφ_sm).mul contDiff_const,
    fun t ↦ by dsimp [ζf]; rw [hφ_anti t, ofReal_neg, neg_mul], fun _ ↦ mem_univ _⟩
  have hzero : l2Inner g ζf = 0 := horth ζ
  have heq_int : l2Inner g ζf = ∫ t in (0 : ℝ)..1, (g t * conj ((f t : ℂ) * g t₀)).re :=
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht ↦ by
      dsimp [ζf, φ]; rw [tsum_int_shift_eq_on_Ioo htsupp sgn (by simp [sgn]) ht]
  linarith



end Papers.arxiv_2503_09209
