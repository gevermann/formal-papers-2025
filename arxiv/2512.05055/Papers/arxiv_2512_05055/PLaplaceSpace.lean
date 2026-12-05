module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Basic.ENNReal.Holder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.UniformIntegrable
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 3.1: One-Dimensional Dirichlet Sobolev Space, Sharp Embedding, and $p$-Laplace Duality

This module formalizes the functional-analytic setting of Section 3.1 of Radu Precup and Andrei
Stan, *A Nehari manifold method for nonvariational problems* (`arXiv:2512.05055`), proved under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` Sobolev carriers:
$W_0^{1,p}(0, 1)$ (`TauCeti.D1p0`) with gradient norm $\|u\|_{1,p} = \|u'\|_{L^p(0, 1)}$, its
equivalence with `TauCeti.W1p0`, the continuous representative in $C[0, 1]$, the compact embedding
into $L^p(0, 1)$, the first eigenvalue $\lambda_p$ and sharp constant $c_p$, the compact dual
embedding $L^q(0, 1) \hookrightarrow W_0^{-1,q}(0, 1)$, and the $p$-Laplace duality homeomorphism
$J_p : W_0^{1,p}(0, 1) \simeq_t W_0^{-1,q}(0, 1)$.

## Source correspondence

- `sn-article.tex`, lines 894–915: `unitOpenInterval`,
  `W1p0UnitInterval`, `w1p0UnitIntervalEquivW1p0`, `lpDualEmbedding`, `pLaplaceHomeomorph`,
  `norm_pLaplaceHomeomorph_symm_le`, `pLaplaceHomeomorph_symm_strictMono`.
- `sn-article.tex`, lines 917–938 (`\eqref{sobolev}`,
  `\eqref{continuitate}`) and 1196–1202: `firstEigenvalue1D`, `sobolevConst1D`,
  `exists_eq_firstEigenvalue1D`, `norm_valueLpL_le_sobolevConst1D`, `abs_contRepr_le_norm`,
  `isCompactOperator_valueLpL`, `isCompactOperator_lpDualEmbedding`.

-/

public section
noncomputable section

namespace Papers.arxiv_2512_05055

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### 1. The One-Dimensional Dirichlet Space $W_0^{1,p}(0, 1)$ and Equivalence with `W1p0` -/

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ as an open subset. -/
abbrev unitOpenInterval : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Underlying set of `unitOpenInterval`. -/
lemma coe_unitOpenInterval : (unitOpenInterval : Set ℝ) = Ioo (0 : ℝ) 1 := by rfl

/-- Canonical Banach carrier for $W_0^{1,p}(0, 1)$ with gradient norm $\|u\| = \|u'\|_p$. -/
abbrev W1p0UnitInterval (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :=
  TauCeti.D1p0 (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p)

private instance instIsFiniteMeasureRestrictUnitIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := Real.isFiniteMeasure_restrict_Ioo 0 1

private lemma integral_norm_le_lpNorm_unitIoo {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫ s in Ioo (0 : ℝ) 1, ‖w s‖ ≤ ‖w‖ := by
  have hvol : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
  simpa [hvol] using MeasureTheory.Lp.integral_norm_le_mul_norm w

private lemma continuous_intervalIntegral_unitIoo (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    Continuous (fun w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) ↦
      ∫ s in (0 : ℝ)..1, w s) := by
  let L : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∫ s in Ioo (0 : ℝ) 1, w s
      map_add' := fun w₁ w₂ ↦ (integral_congr_ae (Lp.coeFn_add w₁ w₂)).trans
        (integral_add ((Lp.memLp w₁).integrable Fact.out) ((Lp.memLp w₂).integrable Fact.out))
      map_smul' := fun c w ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c w).mono fun _ hs ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul] at hs; rw [hs]) }
  refine (L.mkContinuous 1 fun w ↦ by
    rw [one_mul]; exact (norm_integral_le_integral_norm _).trans
      (integral_norm_le_lpNorm_unitIoo w)).continuous.congr fun w ↦ ?_
  change ∫ s in Ioo (0 : ℝ) 1, w s = ∫ s in (0 : ℝ)..1, w s
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Every element $u \in W_0^{1,p}(0, 1)$ has zero integral $\int_0^1 u'(s)\,ds = 0$ on $(0, 1)$. -/
theorem intervalIntegral_coe_eq_zero (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p0UnitInterval p) :
    ∫ s in (0 : ℝ)..1, (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) s = 0 := by
  refine (TauCeti.D1p0.denseRange_ofTestFunctionₗ
    (mu := (volume : Measure ℝ)) (Omega := unitOpenInterval) (p := ENNReal.ofReal p)).induction_on
    u (isClosed_eq ((continuous_intervalIntegral_unitIoo p).comp continuous_subtype_val)
      continuous_const) fun φ ↦ ?_
  let uφ := TauCeti.D1p0.ofTestFunctionₗ (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p) φ
  change ∫ s in (0 : ℝ)..1, (uφ : Lp ℝ (ENNReal.ofReal p) (volume.restrict unitOpenInterval)) s = 0
  rw [TauCeti.D1p0.coe_ofTestFunctionₗ, ← TauCeti.W1p.gradient_ofTestFunctionₗ]
  exact TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule zero_le_one
    (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule
      (mu := (volume : Measure ℝ)) (Omega := unitOpenInterval) (p := ENNReal.ofReal p) φ)

private def mkW1pOfLp {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.W1p (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p) :=
  let hw_int : IntegrableOn w (Ioo (0 : ℝ) 1) := (Lp.memLp w).integrable Fact.out
  let hF_lp : MemLp (fun t ↦ ∫ s in (0 : ℝ)..t, w s) (ENNReal.ofReal p)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_iff.mpr (lt_of_le_of_lt (TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm
      Fact.out hw_int (left_mem_Icc.mpr zero_le_one))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top w)))
  TauCeti.W1p.mk (hF_lp.toLp _) w <| (TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ by
    simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hw_int).smul_direction v).congr_ae
    hF_lp.coeFn_toLp.symm

private lemma gradient_mkW1pOfLp {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.W1p.gradient (mkW1pOfLp w) = w := TauCeti.W1p.gradient_mk _ _ _

private lemma value_mkW1pOfLp_ae {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.W1p.value (mkW1pOfLp w) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ ∫ s in (0 : ℝ)..t, w s := by
  dsimp [mkW1pOfLp]; rw [TauCeti.W1p.value_mk]; exact MemLp.coeFn_toLp _

private lemma norm_value_mkW1pOfLp_le {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖TauCeti.W1p.value (mkW1pOfLp w)‖ ≤ ‖w‖ := by
  have he := TauCeti.intervalIntegral.eLpNorm_primitive_le_mul_eLpNorm (p := ENNReal.ofReal p)
    Fact.out ((Lp.memLp w).integrable Fact.out) (left_mem_Icc.mpr zero_le_one)
  rw [show ENNReal.ofReal ((1 : ℝ) - 0) = 1 by norm_num, one_mul] at he
  let v : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    TauCeti.W1p.value (mkW1pOfLp w)
  change ‖v‖ ≤ ‖w‖; rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (value_mkW1pOfLp_ae w)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top w) he

private lemma gradient_mem_d1p0 {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {u : TauCeti.W1p (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p)}
    (hu : u ∈ TauCeti.w1p0Submodule (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p)) :
    TauCeti.W1p.gradient u ∈
      TauCeti.d1p0Submodule (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p) := by
  let sub := TauCeti.d1p0Submodule (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p)
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed
    (sub.isClosed.preimage TauCeti.W1p.gradientL.continuous) (fun φ ↦ by
      change TauCeti.W1p.gradientL _ ∈ sub
      rw [TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradient_ofTestFunctionₗ,
        ← TauCeti.D1p0.coe_ofTestFunctionₗ]
      exact (TauCeti.D1p0.ofTestFunctionₗ _ _ _ φ).2) hu
  change TauCeti.W1p.gradientL u ∈ sub at hmem; rwa [TauCeti.W1p.gradientL_apply] at hmem

/-- Characterization of `d1p0Submodule` on $(0, 1)$ by $\int_0^1 w(s)\,ds = 0$. -/
theorem mem_d1p0Submodule_unitOpenInterval_iff (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) :
    w ∈ TauCeti.d1p0Submodule (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p) ↔
      ∫ s in (0 : ℝ)..1, w s = 0 := by
  refine ⟨fun hw ↦ intervalIntegral_coe_eq_zero p ⟨w, hw⟩, fun h0 ↦ ?_⟩
  have hmem := (TauCeti.W1p.mem_w1p0Submodule_Ioo_iff ENNReal.ofReal_ne_top zero_lt_one
    (mkW1pOfLp w)).mpr ⟨by simpa [gradient_mkW1pOfLp] using value_mkW1pOfLp_ae w,
      by simpa [gradient_mkW1pOfLp] using h0⟩
  simpa [gradient_mkW1pOfLp] using gradient_mem_d1p0 hmem

private lemma eq_of_mem_w1p0_of_grad_eq {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {u v : TauCeti.W1p (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p)}
    (hu : u ∈ TauCeti.w1p0Submodule (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p))
    (hv : v ∈ TauCeti.w1p0Submodule (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p))
    (hg : TauCeti.W1p.gradient u = TauCeti.W1p.gradient v) : u = v :=
  TauCeti.W1p.ext (Lp.ext <|
    (TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule hu).trans
      (hg ▸ (TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule hv).symm)) hg

/-- Canonical continuous linear equivalence between $W_0^{1,p}(0, 1)$ (`TauCeti.D1p0`) and
`TauCeti.W1p0` on $(0, 1)$. -/
def w1p0UnitIntervalEquivW1p0 (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (_hp : 1 < p) :
    W1p0UnitInterval p ≃L[ℝ]
      TauCeti.W1p0 (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p) :=
  let hmem : ∀ u : W1p0UnitInterval p, mkW1pOfLp u.1 ∈
      TauCeti.w1p0Submodule (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p) := fun u ↦
    (TauCeti.W1p.mem_w1p0Submodule_Ioo_iff ENNReal.ofReal_ne_top zero_lt_one _).mpr
      ⟨by simpa [gradient_mkW1pOfLp] using value_mkW1pOfLp_ae u.1,
        by simpa [gradient_mkW1pOfLp] using intervalIntegral_coe_eq_zero p u⟩
  let toW := LinearMap.mkContinuous
    { toFun := fun u : W1p0UnitInterval p ↦ ⟨mkW1pOfLp u.1, hmem u⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext <| eq_of_mem_w1p0_of_grad_eq (hmem (u₁ + u₂))
        (Submodule.add_mem _ (hmem u₁) (hmem u₂)) (by
          change TauCeti.W1p.gradient _ = TauCeti.W1p.gradient (mkW1pOfLp u₁.1 + mkW1pOfLp u₂.1)
          rw [TauCeti.W1p.gradient_add, gradient_mkW1pOfLp, gradient_mkW1pOfLp, gradient_mkW1pOfLp]
          rfl)
      map_smul' := fun c u ↦ Subtype.ext <| eq_of_mem_w1p0_of_grad_eq (hmem (c • u))
        (Submodule.smul_mem _ c (hmem u)) (by
          change TauCeti.W1p.gradient _ = TauCeti.W1p.gradient (c • mkW1pOfLp u.1)
          rw [← TauCeti.W1p.gradientL_apply (c • mkW1pOfLp u.1), map_smul,
            TauCeti.W1p.gradientL_apply, gradient_mkW1pOfLp, gradient_mkW1pOfLp]; rfl) }
    2 fun u ↦ by
      change ‖mkW1pOfLp u.1‖ ≤ 2 * ‖u‖
      have h1 := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (mkW1pOfLp u.1)
      rw [gradient_mkW1pOfLp] at h1; linarith [norm_value_mkW1pOfLp_le u.1, Submodule.norm_coe u]
  let fromW := LinearMap.mkContinuous
    { toFun := fun v : TauCeti.W1p0 (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p) ↦
        (⟨TauCeti.W1p0.gradientL v,
          TauCeti.W1p0.gradientL_apply v ▸ gradient_mem_d1p0 v.2⟩ : W1p0UnitInterval p)
      map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add TauCeti.W1p0.gradientL v₁ v₂)
      map_smul' := fun c v ↦ Subtype.ext (map_smul TauCeti.W1p0.gradientL c v) }
    1 fun v ↦ by
      change ‖TauCeti.W1p0.gradientL v‖ ≤ 1 * ‖v‖
      rw [one_mul, TauCeti.W1p0.gradientL_apply]; exact TauCeti.W1p.norm_gradient_le v.1
  ContinuousLinearEquiv.equivOfInverse toW fromW
    (fun u ↦ Subtype.ext <| (TauCeti.W1p0.gradientL_apply (toW u)).trans (gradient_mkW1pOfLp u.1))
    (fun v ↦ Subtype.ext <| eq_of_mem_w1p0_of_grad_eq (toW (fromW v)).2 v.2 <|
      (gradient_mkW1pOfLp _).trans (TauCeti.W1p0.gradientL_apply v))

/-- The weak gradient of `w1p0UnitIntervalEquivW1p0 p hp u` is the underlying $L^p(0, 1)$ class. -/
@[simp↓, grind =]
theorem gradient_w1p0UnitIntervalEquivW1p0 (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : TauCeti.W1p.gradient (w1p0UnitIntervalEquivW1p0 p hp u).1 =
      (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) := gradient_mkW1pOfLp u.1

/-- The inverse of `w1p0UnitIntervalEquivW1p0 p hp` extracts the weak gradient in $L^p(0, 1)$. -/
@[simp↓, grind =]
theorem coe_w1p0UnitIntervalEquivW1p0_symm (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (v : TauCeti.W1p0 (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p)) :
    (((w1p0UnitIntervalEquivW1p0 p hp).symm v : W1p0UnitInterval p) :
        Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) =
      TauCeti.W1p.gradient v.1 := TauCeti.W1p0.gradientL_apply v

/-! ### 2. Continuous Representative on $[0, 1]$ and $L^p(0, 1)$ Value Embedding -/

/-- Continuous representative operator $W_0^{1,p}(0, 1) \to C([0, 1], \mathbb{R})$. -/
def contRepr (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    W1p0UnitInterval p →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := ENNReal.ofReal p) zero_lt_one).comp
    ((TauCeti.w1p0Submodule (volume : Measure ℝ) unitOpenInterval (ENNReal.ofReal p)).subtypeL.comp
      (w1p0UnitIntervalEquivW1p0 p hp).toContinuousLinearMap)

/-- `contRepr p hp u` agrees with `TauCeti.W1p.intervalRepresentativeL`. -/
theorem contRepr_eq_intervalRepresentativeL (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : contRepr p hp u =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (w1p0UnitIntervalEquivW1p0 p hp u).1 := by rfl

/-- Left Dirichlet boundary condition: the continuous representative vanishes at $0$. -/
@[simp↓, grind =]
theorem contRepr_zero (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : contRepr p hp u 0 = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one
    (w1p0UnitIntervalEquivW1p0 p hp u).2
  rw [TauCeti.W1p.intervalTraceL_apply zero_lt_one (w1p0UnitIntervalEquivW1p0 p hp u).1] at htr
  exact congrArg Prod.fst htr

/-- Right Dirichlet boundary condition: the continuous representative vanishes at $1$. -/
@[simp↓, grind =]
theorem contRepr_one (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : contRepr p hp u 1 = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one
    (w1p0UnitIntervalEquivW1p0 p hp u).2
  rw [TauCeti.W1p.intervalTraceL_apply zero_lt_one (w1p0UnitIntervalEquivW1p0 p hp u).1] at htr
  exact congrArg Prod.snd htr

/-- Integral representation `contRepr p hp u t = ∫ s in 0..t, u'(s) ds` for every $t \in [0, 1]$. -/
theorem contRepr_apply_eq_intervalIntegral (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) (t : Icc (0 : ℝ) 1) : contRepr p hp u t =
      ∫ s in (0 : ℝ)..t.1, (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) s := by
  have h := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
    (w1p0UnitIntervalEquivW1p0 p hp u).1 0 t
  rw [gradient_w1p0UnitIntervalEquivW1p0 p hp u, ← contRepr_eq_intervalRepresentativeL p hp u,
    contRepr_zero, sub_zero] at h; exact h.symm

/-- Almost-everywhere agreement of the `W1p` value with `contRepr p hp u` on $(0, 1)$. -/
theorem value_toW1p0_ae_eq_contRepr (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) :
    TauCeti.W1p.value (w1p0UnitIntervalEquivW1p0 p hp u).1 =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ contRepr p hp u (projIcc 0 1 zero_le_one t) :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one _

/-- At almost every $t \in (0, 1)$, the extended continuous representative has classical derivative
equal to $(u : L^p(0, 1))(t)$. -/
theorem ae_hasDerivAt_contRepr (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) :
    ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt (fun s ↦ contRepr p hp u (projIcc 0 1 zero_le_one s))
      ((u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t) t := by
  have h := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one
    (w1p0UnitIntervalEquivW1p0 p hp u).1
  rw [gradient_w1p0UnitIntervalEquivW1p0 p hp u] at h
  filter_upwards [h] with t ht htIoo
  exact ht (uIoc_of_le (zero_le_one' ℝ) ▸ Ioo_subset_Ioc_self htIoo)

/-- Pointwise Sobolev–Morrey bound $|u(t)| \le \|u\|_{1,p}$ for every $t \in [0, 1]$. -/
theorem abs_contRepr_le_norm (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) (t : Icc (0 : ℝ) 1) : |contRepr p hp u t| ≤ ‖u‖ := by
  let w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := u.1
  rw [contRepr_apply_eq_intervalIntegral, intervalIntegral.integral_of_le t.2.1,
    integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    (setIntegral_mono_set (((Lp.memLp w).integrable Fact.out).norm)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ h ↦ Ioo_subset_Ioo_right t.2.2 h)).trans
    ((integral_norm_le_lpNorm_unitIoo w).trans_eq (Submodule.norm_coe u))

/-- Supremum-norm bound $\|u\|_{C[0, 1]} \le \|u\|_{1,p}$ on $C[0, 1]$. -/
theorem norm_contRepr_le (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : ‖contRepr p hp u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun t ↦ by
    simpa [Real.norm_eq_abs] using abs_contRepr_le_norm p hp u t

/-- Injectivity of `contRepr p hp`. -/
theorem contRepr_injective (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    Function.Injective (contRepr p hp) := fun _ _ huv ↦
  (w1p0UnitIntervalEquivW1p0 p hp).injective <| Subtype.ext <|
    TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one huv

/-- Continuous linear value embedding $W_0^{1,p}(0, 1) \to L^p(0, 1)$. -/
def valueLpL (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    W1p0UnitInterval p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  TauCeti.W1p0.valueL.comp (w1p0UnitIntervalEquivW1p0 p hp).toContinuousLinearMap

/-- Evaluation of `valueLpL p hp` via `TauCeti.W1p.value`. -/
theorem valueLpL_apply (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) :
    valueLpL p hp u = TauCeti.W1p.value (w1p0UnitIntervalEquivW1p0 p hp u).1 :=
  TauCeti.W1p0.valueL_apply _

/-- Compactness of $W_0^{1,p}(0, 1) \hookrightarrow L^p(0, 1)$ (Rellich–Kondrachov). -/
theorem isCompactOperator_valueLpL (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    IsCompactOperator (valueLpL p hp) :=
  (TauCeti.W1p0.isCompactOperator_valueL ENNReal.ofReal_ne_top
    (Metric.isBounded_Ioo 0 1)).comp_clm (w1p0UnitIntervalEquivW1p0 p hp).toContinuousLinearMap

/-- Almost-everywhere agreement of `valueLpL p hp u` with `contRepr p hp u` on $(0, 1)$. -/
theorem valueLpL_ae_eq_contRepr (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : valueLpL p hp u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ contRepr p hp u (projIcc 0 1 zero_le_one t) := by
  rw [valueLpL_apply]; exact value_toW1p0_ae_eq_contRepr p hp u

/-- Elementary $L^p$ Poincaré bound $\|u\|_{L^p(0, 1)} \le \|u\|_{1,p}$ on $(0, 1)$. -/
theorem norm_valueLpL_le_norm (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : ‖valueLpL p hp u‖ ≤ ‖u‖ := by
  rw [valueLpL_apply]; exact (norm_value_mkW1pOfLp_le u.1).trans_eq (Submodule.norm_coe u)

/-- Injectivity of `valueLpL p hp`. -/
theorem valueLpL_injective (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    Function.Injective (valueLpL p hp) := fun _ _ huv ↦
  (w1p0UnitIntervalEquivW1p0 p hp).injective <| Subtype.ext <| TauCeti.W1p.ext_value <| by
    simpa only [valueLpL_apply] using huv

/-- `valueLpL p hp u = 0` if and only if `u = 0`. -/
@[simp↓, grind =]
theorem valueLpL_eq_zero_iff (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {u : W1p0UnitInterval p} : valueLpL p hp u = 0 ↔ u = 0 :=
  ⟨fun h ↦ valueLpL_injective p hp (by simpa using h), fun h ↦ by simp [h]⟩

/-! ### 3. First Eigenvalue $\lambda_p$ and Optimal Sobolev Constant $c_p$ -/

/-- Variational first eigenvalue $\lambda_p = \inf_{u \neq 0} \|u\|_{1,p}^p / \|u\|_p^p$. -/
def firstEigenvalue1D (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) : ℝ :=
  sInf ((fun u : W1p0UnitInterval p ↦ ‖u‖ ^ p / ‖valueLpL p hp u‖ ^ p) '' {u | u ≠ 0})

/-- Sharp embedding constant $c_p = \lambda_p^{-1/p}$ for $W_0^{1,p}(0, 1) \hookrightarrow L^p$. -/
def sobolevConst1D (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) : ℝ :=
  (firstEigenvalue1D p hp) ^ (-(1 / p))

/-- Existence of a nonzero element in $W_0^{1,p}(0, 1)$. -/
theorem exists_ne_zero_w1p0UnitInterval (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ u : W1p0UnitInterval p, u ≠ 0 := by
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := (volume : Measure ℝ))
    (Omega := unitOpenInterval) (p := ENNReal.ofReal p) ⟨1 / 2, by norm_num⟩
  refine ⟨(w1p0UnitIntervalEquivW1p0 p hp).symm w, fun h0 ↦ hw ?_⟩
  have hw0 : w = 0 := (w1p0UnitIntervalEquivW1p0 p hp).symm.injective (by simpa using h0)
  rw [hw0, Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]

private lemma one_mem_lowerBounds_rayleighSet (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    (1 : ℝ) ∈ lowerBounds
      ((fun u : W1p0UnitInterval p ↦ ‖u‖ ^ p / ‖valueLpL p hp u‖ ^ p) '' {u | u ≠ 0}) := by
  rintro _ ⟨u, hu, rfl⟩
  exact (one_le_div (Real.rpow_pos_of_pos (norm_pos_iff.mpr
    (mt (valueLpL_eq_zero_iff p hp).mp hu)) p)).mpr
    (Real.rpow_le_rpow (norm_nonneg _) (norm_valueLpL_le_norm p hp u) (by linarith))

/-- Lower bound $1 \le \lambda_p$ for the first eigenvalue on $(0, 1)$. -/
theorem one_le_firstEigenvalue1D (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    1 ≤ firstEigenvalue1D p hp := by
  obtain ⟨u₀, hu₀⟩ := exists_ne_zero_w1p0UnitInterval p hp
  exact le_csInf ⟨_, ⟨u₀, hu₀, rfl⟩⟩ (one_mem_lowerBounds_rayleighSet p hp)

/-- Strict positivity $0 < \lambda_p$. -/
theorem firstEigenvalue1D_pos (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    0 < firstEigenvalue1D p hp := zero_lt_one.trans_le (one_le_firstEigenvalue1D p hp)

/-- Strict positivity $0 < c_p$. -/
theorem sobolevConst1D_pos (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    0 < sobolevConst1D p hp := Real.rpow_pos_of_pos (firstEigenvalue1D_pos p hp) _

/-- Upper bound $c_p \le 1$. -/
theorem sobolevConst1D_le_one (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    sobolevConst1D p hp ≤ 1 := by
  change (firstEigenvalue1D p hp) ^ (-(1 / p)) ≤ 1
  rw [Real.rpow_neg (firstEigenvalue1D_pos p hp).le]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (one_le_firstEigenvalue1D p hp) (by positivity))

/-- Rayleigh quotient lower bound $\lambda_p \|u\|_{L^p(0, 1)}^p \le \|u\|_{1,p}^p$. -/
theorem firstEigenvalue1D_mul_norm_valueLpL_rpow_le (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (u : W1p0UnitInterval p) :
    firstEigenvalue1D p hp * ‖valueLpL p hp u‖ ^ p ≤ ‖u‖ ^ p := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · exact (le_div_iff₀ (Real.rpow_pos_of_pos
      (norm_pos_iff.mpr (mt (valueLpL_eq_zero_iff p hp).mp hu)) p)).mp
      (csInf_le ⟨1, one_mem_lowerBounds_rayleighSet p hp⟩ ⟨u, hu, rfl⟩)

/-- Sharp Poincaré–Sobolev inequality $\|u\|_{L^p(0, 1)} \le c_p \|u\|_{1,p}$. -/
theorem norm_valueLpL_le_sobolevConst1D (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : ‖valueLpL p hp u‖ ≤ sobolevConst1D p hp * ‖u‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlam : 0 < firstEigenvalue1D p hp := firstEigenvalue1D_pos p hp
  have hdiv : ‖valueLpL p hp u‖ ^ p ≤ (firstEigenvalue1D p hp)⁻¹ * ‖u‖ ^ p := by
    rw [inv_mul_eq_div, le_div_iff₀' hlam]; exact firstEigenvalue1D_mul_norm_valueLpL_rpow_le p hp u
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (inv_nonneg.mpr hlam.le) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le] at hrpow
  exact hrpow

/-- Optimality of $c_p$: any $C \ge 0$ bounding `valueLpL p hp` satisfies $c_p \le C$. -/
theorem sobolevConst1D_le_of_forall_norm_le (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ u : W1p0UnitInterval p, ‖valueLpL p hp u‖ ≤ C * ‖u‖) :
    sobolevConst1D p hp ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨u₀, hu₀⟩ := exists_ne_zero_w1p0UnitInterval p hp
  have hC_pos : 0 < C := pos_of_mul_pos_left
    ((norm_pos_iff.mpr (mt (valueLpL_eq_zero_iff p hp).mp hu₀)).trans_le (h u₀)) (norm_nonneg u₀)
  have hCp_pos : 0 < C ^ p := Real.rpow_pos_of_pos hC_pos p
  have hlam : (C ^ p)⁻¹ ≤ firstEigenvalue1D p hp := by
    refine le_csInf ⟨_, ⟨u₀, hu₀, rfl⟩⟩ ?_; rintro _ ⟨u, hu, rfl⟩
    have hv_pos := Real.rpow_pos_of_pos (norm_pos_iff.mpr (mt (valueLpL_eq_zero_iff p hp).mp hu)) p
    rw [inv_eq_one_div, div_le_div_iff₀ hCp_pos hv_pos, one_mul, mul_comm]
    exact (Real.rpow_le_rpow (norm_nonneg _) (h u) hp0.le).trans_eq
      (Real.mul_rpow hC (norm_nonneg u))
  have h1 : (firstEigenvalue1D p hp) ^ (-(1 / p)) ≤ ((C ^ p)⁻¹) ^ (-(1 / p)) := by
    rw [Real.rpow_neg (firstEigenvalue1D_pos p hp).le, Real.rpow_neg (inv_nonneg.mpr hCp_pos.le)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr hCp_pos) _)
      (Real.rpow_le_rpow (inv_nonneg.mpr hCp_pos.le) hlam (by positivity))
  rw [← Real.rpow_neg hC_pos.le, ← Real.rpow_mul hC_pos.le,
    show -p * -(1 / p) = 1 by field_simp [hp0.ne'], Real.rpow_one] at h1
  exact h1

/-- Attainment of the variational minimum $\lambda_p$ on $W_0^{1,p}(0, 1) \setminus \{0\}$. -/
theorem exists_eq_firstEigenvalue1D (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ u₀ : W1p0UnitInterval p, u₀ ≠ 0 ∧
      ‖u₀‖ ^ p / ‖valueLpL p hp u₀‖ ^ p = firstEigenvalue1D p hp := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let S := (fun u : W1p0UnitInterval p ↦ ‖u‖ ^ p / ‖valueLpL p hp u‖ ^ p) '' {u | u ≠ 0}
  obtain ⟨w₀, hw₀⟩ := exists_ne_zero_w1p0UnitInterval p hp
  have hS_ne : S.Nonempty := ⟨_, ⟨w₀, hw₀, rfl⟩⟩
  have hex_seq : ∀ n : ℕ, ∃ v : W1p0UnitInterval p, v ≠ 0 ∧
      ‖v‖ ^ p / ‖valueLpL p hp v‖ ^ p < firstEigenvalue1D p hp + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨v, hv_ne, rfl⟩, hrv⟩ := exists_lt_of_csInf_lt hS_ne
      (show sInf S < firstEigenvalue1D p hp + 1 / ((n : ℝ) + 1) from
        lt_add_of_pos_right _ (by positivity))
    exact ⟨v, hv_ne, hrv⟩
  choose v hv_ne hv_lt using hex_seq
  let u : ℕ → W1p0UnitInterval p := fun n ↦ (‖valueLpL p hp (v n)‖)⁻¹ • v n
  have hu_val_norm : ∀ n, ‖valueLpL p hp (u n)‖ = 1 := fun n ↦ by
    have hvn := norm_pos_iff.mpr (mt (valueLpL_eq_zero_iff p hp).mp (hv_ne n))
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
  have hu_rpow : ∀ n, ‖u n‖ ^ p < firstEigenvalue1D p hp + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hvn := norm_pos_iff.mpr (mt (valueLpL_eq_zero_iff p hp).mp (hv_ne n))
    refine (?_ : ‖u n‖ ^ p = ‖v n‖ ^ p / ‖valueLpL p hp (v n)‖ ^ p).trans_lt (hv_lt n); dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
      Real.mul_rpow (inv_nonneg.mpr hvn.le) (norm_nonneg _), Real.inv_rpow hvn.le, inv_mul_eq_div]
  have hfrac_le : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ 1 := fun m ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
  have hu_bdd : IsBounded (range u) := isBounded_iff_forall_norm_le.mpr
    ⟨(firstEigenvalue1D p hp + 1) ^ (1 / p), by
      rintro _ ⟨n, rfl⟩
      have hle : ‖u n‖ ^ p ≤ firstEigenvalue1D p hp + 1 :=
        (hu_rpow n).le.trans (by linarith [hfrac_le n])
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle
        (z := 1 / p) (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hr⟩
  obtain ⟨u₀, φ, hφ, hu_weak⟩ := TauCeti.D1p0.exists_subseq_tendsto_toWeakSpace
    ((ENNReal.one_lt_ofReal).mpr hp) ENNReal.ofReal_ne_top hu_bdd
  have hval_tend : Tendsto (fun k ↦ valueLpL p hp (u (φ k))) atTop (𝓝 (valueLpL p hp u₀)) := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hu_weak.isBounded_range_of_toWeakSpace
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨y, ψ, hψ, hy⟩ := (isCompactOperator_valueLpL p hp).exists_subseq_tendsto
      (u := fun m ↦ u (φ (ns m))) (R := R) fun m ↦ hR _ (mem_range_self _)
    exact ⟨ψ, (show y = valueLpL p hp u₀ from
      (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun f ↦ tendsto_nhds_unique
        ((f.continuous.tendsto y).comp hy)
        ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak
          (f.comp (valueLpL p hp))).comp (hns.comp hψ.tendsto_atTop))) ▸ hy⟩
  have hu₀_val_norm : ‖valueLpL p hp u₀‖ = 1 :=
    tendsto_nhds_unique hval_tend.norm (by simp [hu_val_norm])
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_val_norm
  have hupper : Tendsto (fun k ↦ firstEigenvalue1D p hp + 1 / ((φ k : ℝ) + 1)) atTop
      (𝓝 (firstEigenvalue1D p hp)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
  have hu₀_le : ‖u₀‖ ^ p ≤ firstEigenvalue1D p hp :=
    (TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace hp.le hu_weak).trans <| by
      rw [← hupper.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun k ↦ (hu_rpow (φ k)).le)
        (isBoundedUnder_of ⟨0, fun k ↦ Real.rpow_nonneg (norm_nonneg (u (φ k))) p⟩)
        (IsCoboundedUnder.of_frequently_le (a := firstEigenvalue1D p hp + 1)
          (Frequently.of_forall fun k ↦ by linarith [hfrac_le (φ k)]))
  exact ⟨u₀, hu₀_ne, le_antisymm (by simpa [hu₀_val_norm] using hu₀_le)
    (csInf_le ⟨1, one_mem_lowerBounds_rayleighSet p hp⟩ ⟨u₀, hu₀_ne, rfl⟩)⟩

/-! ### 4. Compact Dual Embedding $L^q(0, 1) \hookrightarrow W_0^{-1,q}(0, 1)$ -/

/-- `ENNReal.HolderConjugate` bridge for real conjugate exponents $1 / p + 1 / q = 1$. -/
lemma ennreal_holderConjugate_of_real {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) :
    (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hq
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hq0,
    ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le)
      (inv_nonneg.mpr hp0.le), add_comm, ← one_div, ← one_div, hpq, ENNReal.ofReal_one]

/-- Canonical continuous linear embedding $I : L^q(0, 1) \to W_0^{-1,q}(0, 1)$ induced by the
integral pairing against `valueLpL p hp`. -/
def lpDualEmbedding (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      StrongDual ℝ (W1p0UnitInterval p) :=
  have := ennreal_holderConjugate_of_real hp hq hpq
  (ContinuousLinearMap.precomp ℝ (valueLpL p hp)).comp
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (Ioo (0 : ℝ) 1))
      (ENNReal.ofReal q) (ENNReal.ofReal p))

/-- Integral evaluation of `lpDualEmbedding` against `valueLpL p hp u` on $(0, 1)$. -/
theorem lpDualEmbedding_apply_valueLpL (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1))) (u : W1p0UnitInterval p) :
    lpDualEmbedding p q hp hq hpq h u = ∫ t in Ioo (0 : ℝ) 1, h t * valueLpL p hp u t := by
  have := ennreal_holderConjugate_of_real hp hq hpq
  exact ContinuousLinearMap.lpPairing_mul_eq_integral h (valueLpL p hp u)

/-- Integral evaluation of `lpDualEmbedding` against `contRepr p hp u` on $(0, 1)$. -/
@[simp↓, grind =]
theorem lpDualEmbedding_apply (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1))) (u : W1p0UnitInterval p) :
    lpDualEmbedding p q hp hq hpq h u =
      ∫ t in Ioo (0 : ℝ) 1, h t * contRepr p hp u (projIcc 0 1 zero_le_one t) := by
  rw [lpDualEmbedding_apply_valueLpL]
  exact integral_congr_ae
    ((valueLpL_ae_eq_contRepr p hp u).mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])

/-- Interval-integral evaluation of `lpDualEmbedding` on $0..1$. -/
theorem lpDualEmbedding_apply_intervalIntegral (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1))) (u : W1p0UnitInterval p) :
    lpDualEmbedding p q hp hq hpq h u =
      ∫ t in (0 : ℝ)..1, h t * contRepr p hp u (projIcc 0 1 zero_le_one t) := by
  rw [lpDualEmbedding_apply, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- Compactness of $I : L^q(0, 1) \hookrightarrow W_0^{-1,q}(0, 1)$ by Schauder's theorem. -/
theorem isCompactOperator_lpDualEmbedding (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    IsCompactOperator (lpDualEmbedding p q hp hq hpq) := by
  have := ennreal_holderConjugate_of_real hp hq hpq
  exact (isCompactOperator_valueLpL p hp).precomp.comp_clm _

/-! ### 5. The $p$-Laplace Duality Homeomorphism $J_p$ -/

private def pLaplaceForward (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : StrongDual ℝ (W1p0UnitInterval p) :=
  (TauCeti.PDE.pLaplacePairingL ((ENNReal.one_lt_ofReal).mpr hp) ENNReal.ofReal_ne_top
    (w1p0UnitIntervalEquivW1p0 p hp u).1).comp
    ((TauCeti.w1p0Submodule (volume : Measure ℝ) unitOpenInterval
        (ENNReal.ofReal p)).subtypeL.comp (w1p0UnitIntervalEquivW1p0 p hp).toContinuousLinearMap)

private lemma pLaplaceForward_apply_eq_pairing (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u v : W1p0UnitInterval p) : pLaplaceForward p hp u v =
      TauCeti.PDE.pLaplacePairing (w1p0UnitIntervalEquivW1p0 p hp u).1
        (w1p0UnitIntervalEquivW1p0 p hp v).1 :=
  TauCeti.PDE.pLaplacePairingL_apply ((ENNReal.one_lt_ofReal).mpr hp) ENNReal.ofReal_ne_top _ _

private lemma pLaplaceForward_apply (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u v : W1p0UnitInterval p) : pLaplaceForward p hp u v = ∫ t in Ioo (0 : ℝ) 1,
      |(u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t| ^ (p - 2) *
        (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t *
        (v : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t := by
  rw [pLaplaceForward_apply_eq_pairing, TauCeti.PDE.pLaplacePairing_def,
    gradient_w1p0UnitIntervalEquivW1p0, gradient_w1p0UnitIntervalEquivW1p0,
    ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp [TauCeti.PDE.pLaplaceVec_def, Real.norm_eq_abs, mul_comm, mul_assoc])

private lemma pLaplaceForward_bijective (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    Function.Bijective (pLaplaceForward p hp) := by
  have hp1_enn : 1 < ENNReal.ofReal p := (ENNReal.one_lt_ofReal).mpr hp
  have hpoinc : TauCeti.PDE.SupportsPPoincare (volume : Measure ℝ) unitOpenInterval
      (ENNReal.ofReal p) 1 := TauCeti.PDE.supportsPPoincare_iff.mpr ⟨zero_le_one, fun u hu ↦ by
    have heq : u = mkW1pOfLp (TauCeti.W1p.gradient u) := TauCeti.W1p.ext (Lp.ext <|
      (TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule hu).trans
        (value_mkW1pOfLp_ae _).symm) (gradient_mkW1pOfLp _).symm
    rw [one_mul, heq, gradient_mkW1pOfLp]; exact norm_value_mkW1pOfLp_le _⟩
  refine ⟨fun u₁ u₂ h ↦ ?_, fun ℓ ↦ ?_⟩
  · have hdiff : pLaplaceForward p hp u₁ (u₁ - u₂) - pLaplaceForward p hp u₂ (u₁ - u₂) = 0 := by
      rw [h, sub_self]
    rw [map_sub, map_sub, pLaplaceForward_apply_eq_pairing, pLaplaceForward_apply_eq_pairing,
      pLaplaceForward_apply_eq_pairing, pLaplaceForward_apply_eq_pairing,
      ← TauCeti.PDE.pLaplacePairing_sub_right hp1_enn ENNReal.ofReal_ne_top,
      ← TauCeti.PDE.pLaplacePairing_sub_right hp1_enn ENNReal.ofReal_ne_top] at hdiff
    have hgrad := (TauCeti.PDE.pLaplacePairing_sub_eq_zero_iff hp1_enn ENNReal.ofReal_ne_top).mp
      hdiff
    rw [gradient_w1p0UnitIntervalEquivW1p0, gradient_w1p0UnitIntervalEquivW1p0] at hgrad
    exact Subtype.ext hgrad
  · obtain ⟨w, hw, -⟩ := TauCeti.PDE.existsUnique_isWeakPLaplaceDirichletSol hp1_enn
      ENNReal.ofReal_ne_top hpoinc 0
      (ℓ.comp (w1p0UnitIntervalEquivW1p0 p hp).symm.toContinuousLinearMap)
    have hw_mem : w ∈ TauCeti.w1p0Submodule (volume : Measure ℝ) unitOpenInterval
        (ENNReal.ofReal p) := by have hsub := hw.sub_mem; rwa [sub_zero] at hsub
    refine ⟨(w1p0UnitIntervalEquivW1p0 p hp).symm ⟨w, hw_mem⟩, ContinuousLinearMap.ext fun v ↦ ?_⟩
    rw [pLaplaceForward_apply_eq_pairing, (w1p0UnitIntervalEquivW1p0 p hp).apply_symm_apply]
    simpa using hw.pairing_eq (w1p0UnitIntervalEquivW1p0 p hp v)

private lemma continuous_pLaplaceForward (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    Continuous (pLaplaceForward p hp) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
  have hq0 : 0 < p / (p - 1) := zero_lt_one.trans hq
  have : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨(ENNReal.one_le_ofReal).mpr hq.le⟩
  have := ennreal_holderConjugate_of_real hp hq (by field_simp [hp0.ne', hp1.ne']; ring)
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  have hflux : ∀ w : Lp ℝ (ENNReal.ofReal p) μ₀,
      MemLp (fun t ↦ TauCeti.PDE.pLaplaceVec p (w t)) (ENNReal.ofReal (p / (p - 1))) μ₀ :=
    fun w ↦ by
      have h1 := (TauCeti.PDE.continuous_pLaplaceVec (E := ℝ) hp).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable w)
      rw [← integrable_norm_rpow_iff h1 (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq0.le]
      have hnorm : (fun t ↦ ‖TauCeti.PDE.pLaplaceVec p (w t)‖ ^ (p / (p - 1))) =
          fun t ↦ ‖w t‖ ^ p := by
        ext t; rw [TauCeti.PDE.norm_pLaplaceVec hp, ← Real.rpow_mul (norm_nonneg _),
          mul_div_cancel₀ _ hp1.ne']
      rw [hnorm]; simpa [ENNReal.toReal_ofReal hp0.le] using
        (Lp.memLp w).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  let Φ : Lp ℝ (ENNReal.ofReal p) μ₀ → Lp ℝ (ENNReal.ofReal (p / (p - 1))) μ₀ :=
    fun w ↦ (hflux w).toLp _
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_seqContinuous]; intro w w₀ hw
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, hms, hae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp (hw.comp hns)).exists_seq_tendsto_ae
    refine ⟨ms, (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun k t ↦ TauCeti.PDE.pLaplaceVec p (w (ns (ms k)) t))
      (fun k ↦ hflux (w (ns (ms k)))) _ (hflux w₀)).mpr ?_⟩
    have hui_w := unifIntegrable_of_tendsto_Lp (Fact.out : 1 ≤ ENNReal.ofReal p)
      ENNReal.ofReal_ne_top (fun k ↦ Lp.memLp (w (ns (ms k)))) (Lp.memLp w₀)
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (w ∘ ns ∘ ms) w₀).mp
        ((hw.comp hns).comp hms.tendsto_atTop))
    have hui_flux : UnifIntegrable (fun k t ↦ TauCeti.PDE.pLaplaceVec p (w (ns (ms k)) t))
        (ENNReal.ofReal (p / (p - 1))) μ₀ := by
      rw [unifIntegrable_iff] at hui_w ⊢; intro ε hε
      let ε₁ : ℝ≥0∞ := min 1 ε
      obtain ⟨δ, hδ, hb⟩ := hui_w (ε₁ ^ (1 / (p - 1))) (ENNReal.rpow_pos (lt_min one_pos hε)
        (lt_of_le_of_lt (min_le_left 1 ε) ENNReal.one_lt_top).ne)
      refine ⟨δ, hδ, fun k s hs ↦ ?_⟩
      have heq : eLpNorm (fun t ↦ TauCeti.PDE.pLaplaceVec p (w (ns (ms k)) t))
          (ENNReal.ofReal (p / (p - 1))) (μ₀.restrict s) =
          (eLpNorm (w (ns (ms k))) (ENNReal.ofReal p) (μ₀.restrict s)) ^ (p - 1) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
            ENNReal.ofReal_ne_top ((hflux _).aestronglyMeasurable.restrict),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _).restrict,
          ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul]
        congr 1
        · refine lintegral_congr fun t ↦ ?_
          rw [← ofReal_norm, TauCeti.PDE.norm_pLaplaceVec hp,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq0.le,
            ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp1.ne', ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        · field_simp [hp0.ne', hp1.ne']
      calc eLpNorm (fun t ↦ TauCeti.PDE.pLaplaceVec p (w (ns (ms k)) t))
            (ENNReal.ofReal (p / (p - 1))) (μ₀.restrict s)
          ≤ (ε₁ ^ (1 / (p - 1))) ^ (p - 1) := heq ▸ ENNReal.rpow_le_rpow (hb k s hs) hp1.le
        _ = ε₁ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne', ENNReal.rpow_one]
        _ ≤ ε := min_le_right 1 ε
    exact tendsto_Lp_finite_of_tendsto_ae Fact.out ENNReal.ofReal_ne_top
      (fun k ↦ (hflux _).aestronglyMeasurable) (hflux w₀) hui_flux
      (hae.mono fun t ht ↦ ((TauCeti.PDE.continuous_pLaplaceVec hp).tendsto (w₀ t)).comp ht)
  let Ψ : Lp ℝ (ENNReal.ofReal (p / (p - 1))) μ₀ →L[ℝ] StrongDual ℝ (W1p0UnitInterval p) :=
    (ContinuousLinearMap.precomp ℝ (TauCeti.d1p0Submodule (volume : Measure ℝ)
      unitOpenInterval (ENNReal.ofReal p)).subtypeL).comp
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ₀ (ENNReal.ofReal (p / (p - 1)))
        (ENNReal.ofReal p))
  have hfactor : pLaplaceForward p hp = fun u ↦ Ψ (Φ u.1) := by
    ext u v; rw [pLaplaceForward_apply]
    simp only [Ψ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      Submodule.subtypeL_apply, ContinuousLinearMap.lpPairing_mul_eq_integral]
    exact integral_congr_ae ((hflux u.1).coeFn_toLp.mono fun _ ht ↦ by
      dsimp only [Φ] at ht ⊢; rw [ht, TauCeti.PDE.pLaplaceVec_def, Real.norm_eq_abs, smul_eq_mul])
  rw [hfactor]; exact Ψ.continuous.comp (hΦ_cont.comp continuous_subtype_val)

private lemma norm_pLaplaceForward (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : ‖pLaplaceForward p hp u‖ = ‖u‖ ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (norm_nonneg u) _)
    fun v ↦ ?_) ?_
  · rw [Real.norm_eq_abs, pLaplaceForward_apply_eq_pairing]
    have habs := TauCeti.PDE.abs_pLaplacePairing_le ((ENNReal.one_lt_ofReal).mpr hp)
      ENNReal.ofReal_ne_top (w1p0UnitIntervalEquivW1p0 p hp u).1
      (w1p0UnitIntervalEquivW1p0 p hp v).1
    rwa [ENNReal.toReal_ofReal hp0.le, gradient_w1p0UnitIntervalEquivW1p0,
      gradient_w1p0UnitIntervalEquivW1p0, Submodule.norm_coe, Submodule.norm_coe] at habs
  · rcases eq_or_ne u 0 with rfl | hu
    · rw [norm_zero, Real.zero_rpow hp1.ne']; exact ContinuousLinearMap.opNorm_nonneg _
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hself : pLaplaceForward p hp u u = ‖u‖ ^ p := by
        rw [pLaplaceForward_apply_eq_pairing,
          TauCeti.PDE.pLaplacePairing_self ((ENNReal.one_lt_ofReal).mpr hp) ENNReal.ofReal_ne_top,
          gradient_w1p0UnitIntervalEquivW1p0, ENNReal.toReal_ofReal hp0.le, Submodule.norm_coe]
      have hle := (pLaplaceForward p hp u).le_opNorm u
      rw [Real.norm_eq_abs, hself, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _),
        show ‖u‖ ^ p = ‖u‖ ^ (p - 1) * ‖u‖ by
          rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]] at hle
      exact le_of_mul_le_mul_right hle hu_pos

private lemma tendsto_of_weak_and_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [UniformConvexSpace X] {u : ℕ → X} {x : X}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ X (u k)) atTop (𝓝 (toWeakSpace ℝ X x)))
    (hnorm : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 ‖x‖)) : Tendsto u atTop (𝓝 x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero] at hnorm; exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : ℕ → X := fun k ↦ (‖x‖ / ‖u k‖) • u k
  have hy_diff : Tendsto (fun k ↦ ‖y k - u k‖) atTop (𝓝 0) :=
    (tendsto_congr' <| (hnorm.eventually (Ioi_mem_nhds hx0)).mono fun k hk ↦ by
      have hk0 : 0 < ‖u k‖ := hk
      have hs : y k - u k = (‖x‖ / ‖u k‖ - 1) • u k := by dsimp [y]; rw [sub_smul, one_smul]
      rw [hs, norm_smul, Real.norm_eq_abs, ← abs_of_pos hk0, ← abs_mul, abs_of_pos hk0,
        sub_mul, div_mul_cancel₀ _ hk0.ne', one_mul]).mpr <| by
      simpa using ((tendsto_const_nhds (x := ‖x‖)).sub hnorm).abs
  have hy_add : Tendsto (fun k ↦ toWeakSpace ℝ X (y k + x)) atTop
      (𝓝 (toWeakSpace ℝ X (x + x))) := by
    have h0 := ((toWeakSpaceCLM ℝ X).continuous.tendsto 0).comp
      (tendsto_zero_iff_norm_tendsto_zero.mpr hy_diff)
    have hw : Tendsto (fun k ↦ toWeakSpace ℝ X (y k)) atTop (𝓝 (toWeakSpace ℝ X x)) := by
      simpa only [Function.comp_def, map_zero, toWeakSpaceCLM_eq_toWeakSpace, zero_add,
        ← map_add, sub_add_cancel] using h0.add hweak
    simpa only [map_add] using hw.add tendsto_const_nhds
  have hliminf : 2 * ‖x‖ ≤ liminf (fun k ↦ ‖y k + x‖) atTop := by
    have hl := TauCeti.norm_le_liminf_of_tendsto_toWeakSpace hy_add
    rwa [← two_smul ℝ x, norm_smul, Real.norm_of_nonneg two_pos.le] at hl
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_mul_sub X (half_pos hε) ‖x‖
  have hlow : ∀ᶠ k in atTop, 2 * ‖x‖ - δ < ‖y k + x‖ :=
    eventually_lt_of_lt_liminf (by linarith) (isBoundedUnder_of ⟨0, fun k ↦ norm_nonneg (y k + x)⟩)
  filter_upwards [hnorm.eventually (Ioi_mem_nhds hx0),
    hy_diff.eventually (Iio_mem_nhds (half_pos hε)), hlow] with k hk hsmall hgt
  have hy_norm : ‖y k‖ = ‖x‖ := by
    dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx0.le (le_of_lt hk)),
      div_mul_cancel₀ _ (ne_of_gt hk)]
  have hlt : ‖y k - x‖ < ε / 2 := by
    by_contra hge; linarith [huc hy_norm.le le_rfl (not_lt.mp hge)]
  rw [dist_eq_norm]
  calc ‖u k - x‖ = ‖(y k - x) - (y k - u k)‖ := by abel_nf
    _ ≤ ‖y k - x‖ + ‖y k - u k‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hlt hsmall
    _ = ε := add_halves ε

private lemma continuous_pLaplaceForward_inv (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    Continuous
      (Equiv.ofBijective (pLaplaceForward p hp) (pLaplaceForward_bijective p hp)).symm := by
  let e : W1p0UnitInterval p ≃ (W1p0UnitInterval p →L[ℝ] ℝ) :=
    Equiv.ofBijective (pLaplaceForward p hp) (pLaplaceForward_bijective p hp)
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1_enn : 1 < ENNReal.ofReal p := (ENNReal.one_lt_ofReal).mpr hp
  have : UniformConvexSpace (W1p0UnitInterval p) :=
    TauCeti.D1p0.uniformConvexSpace hp1_enn ENNReal.ofReal_ne_top
  have he_norm : ∀ ℓ : W1p0UnitInterval p →L[ℝ] ℝ, ‖e.symm ℓ‖ = ‖ℓ‖ ^ (1 / (p - 1)) := fun ℓ ↦ by
    have hn := norm_pLaplaceForward p hp (e.symm ℓ)
    have happ : pLaplaceForward p hp (e.symm ℓ) = ℓ := e.apply_symm_apply ℓ
    rw [happ] at hn
    rw [hn, ← Real.rpow_mul (norm_nonneg (e.symm ℓ)), mul_one_div_cancel hp1.ne', Real.rpow_one]
  refine (Metric.continuous_iff (α := W1p0UnitInterval p →L[ℝ] ℝ)
    (β := W1p0UnitInterval p)).mpr fun ℓ₀ ε hε ↦ ?_
  by_contra! hnot
  choose ℓ hℓ_dist hℓ_far using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hℓ : Tendsto ℓ atTop (𝓝 ℓ₀) :=
    (Metric.tendsto_nhds (α := W1p0UnitInterval p →L[ℝ] ℝ)).mpr fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (hℓ_dist n).trans_le ((one_div_le_one_div (by positivity) (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_right hn 1) |>.trans hN.le)
  suffices hconv : Tendsto (fun k ↦ e.symm (ℓ k)) atTop (𝓝 (e.symm ℓ₀)) by
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hconv ε hε).exists; exact hk.not_ge (hℓ_far k)
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hℓ_ns : Tendsto (fun k ↦ ℓ (ns k)) atTop (𝓝 ℓ₀) := hℓ.comp hns
  have hnorm_ns : Tendsto (fun k ↦ ‖e.symm (ℓ (ns k))‖) atTop (𝓝 ‖e.symm ℓ₀‖) := by
    simp_rw [he_norm]
    exact ((Real.continuous_rpow_const (one_div_nonneg.mpr hp1.le)).tendsto ‖ℓ₀‖).comp
      (((@continuous_norm (W1p0UnitInterval p →L[ℝ] ℝ) _).tendsto ℓ₀).comp hℓ_ns)
  have hbdd : IsBounded (range fun k ↦ e.symm (ℓ (ns k))) := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hnorm_ns)
    exact isBounded_iff_forall_norm_le.mpr ⟨B, by
      rintro _ ⟨k, rfl⟩
      have hk : ‖‖e.symm (ℓ (ns k))‖‖ ≤ B := hB _ (mem_range_self k)
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at hk⟩
  obtain ⟨u_lim, φ, hφ, hu_weak⟩ := TauCeti.D1p0.exists_subseq_tendsto_toWeakSpace
    hp1_enn ENNReal.ofReal_ne_top hbdd
  refine ⟨φ, ?_⟩
  suffices hlim_eq : u_lim = e.symm ℓ₀ by
    rw [hlim_eq] at hu_weak
    exact tendsto_of_weak_and_norm (X := W1p0UnitInterval p) hu_weak
      (hnorm_ns.comp hφ.tendsto_atTop)
  apply e.injective; rw [e.apply_symm_apply]; change pLaplaceForward p hp u_lim = ℓ₀; ext v
  have hmono : ∀ w k, 0 ≤ (ℓ (ns (φ k)) - pLaplaceForward p hp w) (e.symm (ℓ (ns (φ k))) - w) :=
    fun w k ↦ by
      let u_k : W1p0UnitInterval p := e.symm (ℓ (ns (φ k)))
      have hk : ℓ (ns (φ k)) = pLaplaceForward p hp u_k := (e.apply_symm_apply _).symm
      change 0 ≤ (ℓ (ns (φ k)) - pLaplaceForward p hp w) (u_k - w)
      rw [hk, sub_apply, pLaplaceForward_apply_eq_pairing, pLaplaceForward_apply_eq_pairing,
        map_sub, Submodule.coe_sub]
      exact TauCeti.PDE.pLaplacePairing_sub_nonneg hp1_enn ENNReal.ofReal_ne_top
        (w1p0UnitIntervalEquivW1p0 p hp u_k).1 (w1p0UnitIntervalEquivW1p0 p hp w).1
  have hminty : ∀ w : W1p0UnitInterval p,
      0 ≤ (ℓ₀ - pLaplaceForward p hp w) (u_lim - w) := fun w ↦ by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have h1 : Tendsto (fun k ↦ (ℓ (ns (φ k)) - ℓ₀) (e.symm (ℓ (ns (φ k))) - w)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ (ℓ (ns (φ k)) - ℓ₀).le_opNorm _) <| by
        have hdiff0 : Tendsto (fun k ↦ ‖ℓ (ns (φ k)) - ℓ₀‖) atTop (𝓝 0) :=
          (@tendsto_iff_norm_sub_tendsto_zero _ (W1p0UnitInterval p →L[ℝ] ℝ) _ _ _ _).mp
            (hℓ_ns.comp hφ.tendsto_atTop)
        exact squeeze_zero
          (fun _ ↦ mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _))
          (fun k ↦ mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
            (add_le_add_left (hB _ (mem_range_self (φ k))) _))
            (ContinuousLinearMap.opNorm_nonneg _))
          (by simpa using hdiff0.mul_const (B + ‖w‖))
    have h2 : Tendsto (fun k ↦ (ℓ₀ - pLaplaceForward p hp w) (e.symm (ℓ (ns (φ k))) - w)) atTop
        (𝓝 ((ℓ₀ - pLaplaceForward p hp w) (u_lim - w))) := by
      have hw := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak
        (ℓ₀ - pLaplaceForward p hp w)
      simpa [map_sub] using hw.sub_const ((ℓ₀ - pLaplaceForward p hp w) w)
    exact ge_of_tendsto (by simpa [sub_apply] using h1.add h2) (Eventually.of_forall (hmono w))
  have hpos_dir : ∀ h : W1p0UnitInterval p, 0 ≤ (ℓ₀ - pLaplaceForward p hp u_lim) h := fun h ↦ by
    have ht0 : Tendsto (fun n : ℕ ↦ u_lim - ((n : ℝ) + 1)⁻¹ • h) atTop (𝓝 u_lim) := by
      simpa using tendsto_const_nhds.sub
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const h).congr fun n ↦ by
          simp [one_div])
    have hcont : Tendsto (fun n : ℕ ↦ (ℓ₀ - pLaplaceForward p hp (u_lim - ((n : ℝ) + 1)⁻¹ • h)) h)
        atTop (𝓝 ((ℓ₀ - pLaplaceForward p hp u_lim) h)) := by
      simpa [sub_apply] using tendsto_const_nhds.sub
        (((ContinuousLinearMap.apply ℝ ℝ h).continuous.tendsto _).comp
          (((continuous_pLaplaceForward p hp).tendsto u_lim).comp ht0))
    refine ge_of_tendsto hcont (Eventually.of_forall fun n ↦ ?_)
    have hm := hminty (u_lim - ((n : ℝ) + 1)⁻¹ • h)
    rw [sub_sub_cancel, map_smul, smul_eq_mul] at hm
    exact nonneg_of_mul_nonneg_right hm (by positivity)
  exact le_antisymm (by simpa using hpos_dir v) (by simpa using hpos_dir (-v))

/-- The $p$-Laplace duality homeomorphism $J_p : W_0^{1,p}(0, 1) \simeq_t W_0^{-1,q}(0, 1)$
satisfying $\langle J_p u, v \rangle = \int_0^1 |u'(t)|^{p - 2} u'(t) v'(t)\,dt$. -/
def pLaplaceHomeomorph (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    W1p0UnitInterval p ≃ₜ StrongDual ℝ (W1p0UnitInterval p) where
  toEquiv := Equiv.ofBijective (pLaplaceForward p hp) (pLaplaceForward_bijective p hp)
  continuous_toFun := continuous_pLaplaceForward p hp
  continuous_invFun := continuous_pLaplaceForward_inv p hp

/-- Integral formula for the $p$-Laplace duality pairing `(pLaplaceHomeomorph p hp u) v`. -/
@[simp↓, grind =]
theorem pLaplaceHomeomorph_apply (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u v : W1p0UnitInterval p) : pLaplaceHomeomorph p hp u v = ∫ t in Ioo (0 : ℝ) 1,
      |(u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t| ^ (p - 2) *
        (u : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t *
        (v : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1))) t :=
  pLaplaceForward_apply p hp u v

/-- Connection of `pLaplaceHomeomorph` with `TauCeti.PDE.pLaplacePairing`. -/
theorem pLaplaceHomeomorph_apply_eq_pLaplacePairing (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (u v : W1p0UnitInterval p) : pLaplaceHomeomorph p hp u v =
      TauCeti.PDE.pLaplacePairing (w1p0UnitIntervalEquivW1p0 p hp u).1
        (w1p0UnitIntervalEquivW1p0 p hp v).1 := pLaplaceForward_apply_eq_pairing p hp u v

/-- Diagonal identity $\langle J_p u, u \rangle = \|u\|_{1,p}^p$. -/
@[grind =]
theorem pLaplaceHomeomorph_self (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : pLaplaceHomeomorph p hp u u = ‖u‖ ^ p := by
  rw [pLaplaceHomeomorph_apply_eq_pLaplacePairing,
    TauCeti.PDE.pLaplacePairing_self ((ENNReal.one_lt_ofReal).mpr hp) ENNReal.ofReal_ne_top,
    gradient_w1p0UnitIntervalEquivW1p0, ENNReal.toReal_ofReal (zero_lt_one.trans hp).le,
    Submodule.norm_coe]

/-- Evaluation at $0$: $J_p(0) = 0$. -/
@[simp↓, grind =]
theorem pLaplaceHomeomorph_zero (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    pLaplaceHomeomorph p hp 0 = 0 := by
  ext v; rw [zero_apply, pLaplaceHomeomorph_apply_eq_pLaplacePairing, map_zero,
    Submodule.coe_zero, TauCeti.PDE.pLaplacePairing_zero_left]

/-- Oddness of $J_p$: $J_p(-u) = -J_p(u)$. -/
@[simp↓, grind =]
theorem pLaplaceHomeomorph_neg (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : pLaplaceHomeomorph p hp (-u) = -pLaplaceHomeomorph p hp u := by
  ext v; rw [neg_apply, pLaplaceHomeomorph_apply_eq_pLaplacePairing,
    pLaplaceHomeomorph_apply_eq_pLaplacePairing, map_neg, Submodule.coe_neg,
    TauCeti.PDE.pLaplacePairing_neg_left]

/-- Normalization identity $\|J_p u\|_{W_0^{-1,q}(0, 1)} = \|u\|_{1,p}^{p - 1}$. -/
@[simp↓, grind =]
theorem norm_pLaplaceHomeomorph (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : W1p0UnitInterval p) : ‖pLaplaceHomeomorph p hp u‖ = ‖u‖ ^ (p - 1) :=
  norm_pLaplaceForward p hp u

/-- Nonnegative homogeneity $J_p(c \cdot u) = c^{p - 1} J_p(u)$ for $c \ge 0$. -/
theorem pLaplaceHomeomorph_smul_of_nonneg (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {c : ℝ} (hc : 0 ≤ c) (u : W1p0UnitInterval p) :
    pLaplaceHomeomorph p hp (c • u) = c ^ (p - 1) • pLaplaceHomeomorph p hp u := by
  ext v
  let w : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := u.1
  let z : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := v.1
  let cw : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) := (c • u).1
  rw [smul_apply, smul_eq_mul, pLaplaceHomeomorph_apply, pLaplaceHomeomorph_apply,
    ← integral_const_mul]
  refine integral_congr_ae ((Lp.coeFn_smul c w).mono fun t ht ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul] at ht ⊢
  have hvec := TauCeti.PDE.pLaplaceVec_smul_of_nonneg (E := ℝ) hp hc (w t)
  simp only [TauCeti.PDE.pLaplaceVec_def, Real.norm_eq_abs, smul_eq_mul] at hvec
  change |cw t| ^ (p - 2) * cw t * z t = c ^ (p - 1) * (|w t| ^ (p - 2) * w t * z t)
  rw [show cw = c • w from rfl, ht, hvec]; ring

/-- Exact norm identity $\|J_p^{-1} \ell\|_{1,p} = \|\ell\|^{1/(p - 1)}$. -/
theorem norm_pLaplaceHomeomorph_symm (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (ℓ : StrongDual ℝ (W1p0UnitInterval p)) :
    ‖(pLaplaceHomeomorph p hp).symm ℓ‖ = ‖ℓ‖ ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnorm := norm_pLaplaceHomeomorph p hp ((pLaplaceHomeomorph p hp).symm ℓ)
  rw [(pLaplaceHomeomorph p hp).apply_symm_apply] at hnorm
  rw [hnorm, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp1.ne', Real.rpow_one]

/-- Boundedness of the inverse $J_p^{-1}$: $\|J_p^{-1} \ell\|_{1,p} \le \|\ell\|^{1/(p - 1)}$. -/
theorem norm_pLaplaceHomeomorph_symm_le (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (ℓ : StrongDual ℝ (W1p0UnitInterval p)) :
    ‖(pLaplaceHomeomorph p hp).symm ℓ‖ ≤ ‖ℓ‖ ^ (1 / (p - 1)) :=
  (norm_pLaplaceHomeomorph_symm p hp ℓ).le

/-- Strict monotonicity of $J_p^{-1}$ on distinct dual functionals $\ell_1 \neq \ell_2$. -/
theorem pLaplaceHomeomorph_symm_strictMono (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {ℓ₁ ℓ₂ : StrongDual ℝ (W1p0UnitInterval p)} (hne : ℓ₁ ≠ ℓ₂) :
    0 < (ℓ₁ - ℓ₂) ((pLaplaceHomeomorph p hp).symm ℓ₁ - (pLaplaceHomeomorph p hp).symm ℓ₂) := by
  have hp1_enn : 1 < ENNReal.ofReal p := (ENNReal.one_lt_ofReal).mpr hp
  let u₁ := (pLaplaceHomeomorph p hp).symm ℓ₁; let u₂ := (pLaplaceHomeomorph p hp).symm ℓ₂
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hne ((pLaplaceHomeomorph p hp).symm.injective.eq_iff.mp h)
  have h1 : ℓ₁ = pLaplaceHomeomorph p hp u₁ := ((pLaplaceHomeomorph p hp).apply_symm_apply ℓ₁).symm
  have h2 : ℓ₂ = pLaplaceHomeomorph p hp u₂ := ((pLaplaceHomeomorph p hp).apply_symm_apply ℓ₂).symm
  change 0 < (ℓ₁ - ℓ₂) (u₁ - u₂)
  rw [h1, h2, sub_apply, pLaplaceHomeomorph_apply_eq_pLaplacePairing,
    pLaplaceHomeomorph_apply_eq_pLaplacePairing, map_sub, Submodule.coe_sub]
  exact lt_of_le_of_ne (TauCeti.PDE.pLaplacePairing_sub_nonneg hp1_enn ENNReal.ofReal_ne_top
    (w1p0UnitIntervalEquivW1p0 p hp u₁).1 (w1p0UnitIntervalEquivW1p0 p hp u₂).1) fun hzero ↦
      hu_ne <| by
        have hgrad := (TauCeti.PDE.pLaplacePairing_sub_eq_zero_iff hp1_enn ENNReal.ofReal_ne_top).mp
          hzero.symm
        rw [gradient_w1p0UnitIntervalEquivW1p0, gradient_w1p0UnitIntervalEquivW1p0] at hgrad
        exact Subtype.ext hgrad

end Papers.arxiv_2512_05055
