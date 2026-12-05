module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Critical point
   localization and multiplicity results in Banach spaces via Nehari manifold technique",
   arXiv:2505.08678, https://arxiv.org/abs/2505.08678, DOI:
   https://doi.org/10.1007/s00030-025-01185-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import Papers.arxiv_2505_08678.DualityMapping
public import Papers.arxiv_2505_08678.OneDimSobolev

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.NormedSpace.Smoothness
import PaperLib.Analysis.Sobolev.SharpStability.VectorTaylor
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional `p`-Laplacian, Smoothness of `D_0^{1,p}(0, 1)`, and `C^1` Dirichlet Energy

This module formalizes Section 2.2 (and the Section 4 Dirichlet energy derivative and duality
identification) of Radu Precup and Andrei Stan, *"Critical point localization and multiplicity
results in Banach spaces via Nehari manifold technique"* (`arXiv:2505.08678`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Comparison, reflection symmetry, and the
energetic Harnack inequality are formalized in `OneDimHarnack`.

## Main declarations

* `Papers.«arxiv-2505.08678».pLaplacianDual`: weak `p`-Laplacian
  `J(u) = -(|u'|^{p-2} u')'` as an operator `D_0^{1,p}(0, 1) → StrongDual ℝ (D_0^{1,p}(0, 1))`.
* `Papers.«arxiv-2505.08678».norm_pLaplacianDual_sub_le_of_le_two`,
  `Papers.«arxiv-2505.08678».norm_pLaplacianDual_sub_le_of_two_le`,
  `Papers.«arxiv-2505.08678».continuous_pLaplacianDual`: Hölder (`1 < p ≤ 2`) and local Lipschitz
  (`2 ≤ p`) continuity of `pLaplacianDual`.
* `Papers.«arxiv-2505.08678».hasFDerivAt_norm_rpow_div_d1p0`,
  `Papers.«arxiv-2505.08678».contDiff_norm_rpow_div_d1p0`: continuous Fréchet differentiability
  (`ContDiff ℝ 1`) of `u ↦ ‖u‖ ^ p.toReal / p.toReal`.
* `Papers.«arxiv-2505.08678».isSmoothNorm_d1p0`,
  `Papers.«arxiv-2505.08678».pLaplacianDual_eq_dualityMapPhi`: norm smoothness of `D_0^{1,p}(0, 1)`
  and identification of `pLaplacianDual` with `dualityMapPhi (· ^ (p.toReal - 1))`.
* `Papers.«arxiv-2505.08678».nonvacuity_oneDimPLaplacian`: concrete witness at `p = 2`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2505.08678`, lines
  229–265, 622–632).

-/

public section

noncomputable section

namespace Papers.arxiv_2505_08678

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped ENNReal Topology

/-! ### Weak 1D `p`-Laplacian, smoothness of `D_0^{1,p}(0, 1)`, and `dualityMapPhi` -/

section PLaplacianOperator

local instance instIsFiniteMeasureUnitIntervalPLap :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private lemma one_lt_toReal {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) : 1 < p.toReal := by
  simpa using ENNReal.toReal_strict_mono hp_top hp

private lemma toReal_pos {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) : 0 < p.toReal :=
  zero_lt_one.trans (one_lt_toReal hp hp_top)

private lemma setIntegral_norm_rpow_eq_norm_rpow {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ∞)
    (f : Lp ℝ r (volume.restrict (unitIntervalOpen : Set ℝ))) :
    ∫ t in Set.Ioo (0 : ℝ) 1, ‖f t‖ ^ r.toReal = ‖f‖ ^ r.toReal :=
  Lp.integral_norm_rpow_eq_norm_rpow hr0 hr_top f

private lemma setIntegral_abs_rpow_eq_norm_rpow {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ∞)
    (f : Lp ℝ r (volume.restrict (unitIntervalOpen : Set ℝ))) :
    ∫ t in Set.Ioo (0 : ℝ) 1, |f t| ^ r.toReal = ‖f‖ ^ r.toReal := by
  simpa only [Real.norm_eq_abs] using setIntegral_norm_rpow_eq_norm_rpow hr0 hr_top f

private lemma eLpNorm_norm_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    eLpNorm (fun t ↦ ‖((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t)‖) p
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) = ENNReal.ofReal ‖u‖ := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  change eLpNorm (fun t ↦ ‖uLp t‖) p (volume.restrict (unitIntervalOpen : Set ℝ)) =
    ENNReal.ofReal ‖u‖
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable uLp),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top uLp).ne,
    ← MeasureTheory.Lp.norm_def uLp, Submodule.norm_coe]

private lemma eLpNorm_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    eLpNorm (fun t ↦ ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t)) p
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) = ENNReal.ofReal ‖u‖ := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  change eLpNorm (uLp : ℝ → ℝ) p (volume.restrict (unitIntervalOpen : Set ℝ)) =
    ENNReal.ofReal ‖u‖
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top uLp).ne,
    ← MeasureTheory.Lp.norm_def uLp, Submodule.norm_coe]

private lemma eq_of_rpow_eq {a b r : ℝ} (hr : r ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ r = b ^ r) : a = b :=
  Real.rpow_left_injOn hr ha hb h

private lemma enorm_integral_mul_le_of_conj {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (u v : ℝ → ℝ) :
    ‖∫ t in Set.Ioo (0 : ℝ) 1, u t * v t‖ₑ ≤
      eLpNorm u p (volume.restrict (Set.Ioo (0 : ℝ) 1)) *
        eLpNorm v q (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  @TauCeti.enorm_integral_mul_le _ _ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ℝ _ _ p q hpq u v

private lemma integrable_mul_of_holderTriple {p q : ℝ≥0∞} {f g : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hg : MemLp g q (volume.restrict (Set.Ioo (0 : ℝ) 1))) (hpq : p.HolderTriple q 1) :
    Integrable (f * g) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  @MemLp.integrable_mul _ _ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ℝ _ p q f g hf hg hpq

private lemma eLpNorm_mul_le_of_triple {r₁ r₂ r₃ : ℝ≥0∞} (ht : r₁.HolderTriple r₂ r₃)
    {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    eLpNorm (fun t ↦ f t * g t) r₃ (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
      ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ *
        eLpNorm f r₁ (volume.restrict (Set.Ioo (0 : ℝ) 1)) *
        eLpNorm g r₂ (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  @MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm ℝ ℝ ℝ ℝ ℝ _
    (volume.restrict (Set.Ioo (0 : ℝ) 1)) r₁ r₂ r₃ ht _ _ _ _ _ _ _
    (ContinuousLinearMap.mul ℝ ℝ) f g hf hg

private lemma conjExponent_spec {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    1 < p.toReal ∧ ENNReal.conjExponent p ≠ 0 ∧ ENNReal.conjExponent p ≠ ∞ ∧
      (ENNReal.conjExponent p).toReal = p.toReal / (p.toReal - 1) := by
  have hp_gt : 1 < p.toReal := one_lt_toReal hp hp_top
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have hq_toReal : q.toReal = p.toReal / (p.toReal - 1) :=
    (ENNReal.HolderConjugate.toReal hp_gt (q := q)).conjugate_eq
  exact ⟨hp_gt, hq0, hq_top, hq_toReal⟩

private lemma memLp_pLaplaceVec_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    MemLp (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal
        ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t))
      (ENNReal.conjExponent p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  obtain ⟨hp_gt, hq0, hq_top, hq_toReal⟩ := conjExponent_spec hp hp_top
  have hmeas : AEStronglyMeasurable
      (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal (uLp t))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (TauCeti.PDE.continuous_pLaplaceVec hp_gt).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable uLp)
  rw [← integrable_norm_rpow_iff hmeas hq0 hq_top]
  have heq : (fun t ↦ ‖TauCeti.PDE.pLaplaceVec p.toReal (uLp t)‖ ^ q.toReal) =
      fun t ↦ ‖uLp t‖ ^ p.toReal := by
    funext t
    rw [TauCeti.PDE.norm_pLaplaceVec hp_gt, ← Real.rpow_mul (norm_nonneg _), hq_toReal,
      mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
  rw [heq]
  exact (Lp.memLp uLp).integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top

private lemma integrable_pLaplaceVec_mul_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    Integrable (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal
        ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) *
      (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_pLaplaceVec_d1p0 hp hp_top u).integrable_mul
    (Lp.memLp (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))))

private lemma abs_integral_pLaplaceVec_mul_d1p0_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖∫ t in Set.Ioo (0 : ℝ) 1,
        TauCeti.PDE.pLaplaceVec p.toReal
          ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) *
          (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t‖ ≤
      ‖u‖ ^ (p.toReal - 1) * ‖v‖ := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  let vLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := v
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  obtain ⟨hp_gt, hq0, hq_top, hq_toReal⟩ := conjExponent_spec hp hp_top
  have hholder := TauCeti.enorm_integral_mul_le (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (p := q) (q := p)
    (u := fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal (uLp t)) (v := fun t ↦ vLp t)
  have hmem := memLp_pLaplaceVec_d1p0 hp hp_top u
  have hJ_norm : ‖hmem.toLp _‖ = ‖u‖ ^ (p.toReal - 1) := by
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hpow : ‖hmem.toLp _‖ ^ q.toReal = (‖u‖ ^ (p.toReal - 1)) ^ q.toReal := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top]
      have heq_int : ∫ t in Set.Ioo (0 : ℝ) 1, ‖(hmem.toLp _ : ℝ → ℝ) t‖ ^ q.toReal =
          ∫ t in Set.Ioo (0 : ℝ) 1, ‖uLp t‖ ^ p.toReal := by
        refine integral_congr_ae ?_
        filter_upwards [hmem.coeFn_toLp] with t ht
        rw [ht, TauCeti.PDE.norm_pLaplaceVec hp_gt, ← Real.rpow_mul (norm_nonneg _), hq_toReal,
          mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
      rw [heq_int, setIntegral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp).ne' hp_top uLp,
        Submodule.norm_coe, ← Real.rpow_mul (norm_nonneg u), hq_toReal,
        mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
    exact eq_of_rpow_eq hq_pos.ne'
      (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) (by positivity) hpow
  have heLp_u : eLpNorm (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal (uLp t)) q
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) = ENNReal.ofReal (‖u‖ ^ (p.toReal - 1)) := by
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne, ← MeasureTheory.Lp.norm_toLp _ hmem,
      hJ_norm]
  have heLp_v : eLpNorm (fun t ↦ vLp t) p (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal ‖v‖ := eLpNorm_d1p0 v
  rw [heLp_u, heLp_v, ← ENNReal.ofReal_mul (by positivity)] at hholder
  exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt eNorm_lt_top) (by positivity)).mp hholder

/-- The one-dimensional weak `p`-Laplacian operator `J(u) = -(|u'|^{p-2} u')'` acting from
`D_0^{1,p}(0, 1)` into its continuous dual `StrongDual ℝ (D_0^{1,p}(0, 1))`, for `1 < p < ∞`. -/
def pLaplacianDual (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    StrongDual ℝ (TauCeti.D1p0 volume unitIntervalOpen p) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ∫ t in Set.Ioo (0 : ℝ) 1,
          TauCeti.PDE.pLaplaceVec p.toReal
            ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) *
            (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t
      map_add' := fun v₁ v₂ ↦ by
        let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
        let v₁Lp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := v₁
        let v₂Lp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := v₂
        have h1 := integrable_pLaplaceVec_mul_d1p0 hp hp_top u v₁
        have h2 := integrable_pLaplaceVec_mul_d1p0 hp hp_top u v₂
        have hadd :
            (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal (uLp t) *
                ((v₁ + v₂ : TauCeti.D1p0 volume unitIntervalOpen p) :
                  Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) =ᵐ[
                volume.restrict (Set.Ioo (0 : ℝ) 1)]
              fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * v₁Lp t +
                TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * v₂Lp t := by
          filter_upwards [Lp.coeFn_add v₁Lp v₂Lp] with t ht
          have hvadd : ((v₁ + v₂ : TauCeti.D1p0 volume unitIntervalOpen p) :
              Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t = v₁Lp t + v₂Lp t := by
            change (v₁Lp + v₂Lp) t = _
            rw [ht, Pi.add_apply]
          rw [hvadd, mul_add]
        rw [integral_congr_ae hadd, integral_add h1 h2]
      map_smul' := fun c v ↦ by
        let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
        let vLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := v
        have hsmul :
            (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal (uLp t) *
                ((c • v : TauCeti.D1p0 volume unitIntervalOpen p) :
                  Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) =ᵐ[
                volume.restrict (Set.Ioo (0 : ℝ) 1)]
              fun t ↦ c * (TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * vLp t) := by
          filter_upwards [Lp.coeFn_smul c vLp] with t ht
          have hvsmul : ((c • v : TauCeti.D1p0 volume unitIntervalOpen p) :
              Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t = c * vLp t := by
            change (c • vLp) t = _
            rw [ht, Pi.smul_apply, smul_eq_mul]
          rw [hvsmul, mul_left_comm]
        rw [integral_congr_ae hsmul, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (‖u‖ ^ (p.toReal - 1)) (abs_integral_pLaplaceVec_mul_d1p0_le hp hp_top u)

/-- Definitional formula for `pLaplacianDual`. -/
theorem pLaplacianDual_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    pLaplacianDual p hp hp_top u v =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        TauCeti.PDE.pLaplaceVec p.toReal
          ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) *
          (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t := by
  rfl

/-- Integral evaluation formula for `pLaplacianDual p hp hp_top u v` on `(0, 1)`. -/
theorem pLaplacianDual_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    pLaplacianDual p hp hp_top u v =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        |(u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t| ^ (p.toReal - 2) *
          (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t *
          (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t := by
  rw [pLaplacianDual_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp only [TauCeti.PDE.pLaplaceVec_def, Real.norm_eq_abs, smul_eq_mul]

/-- Interval-integral formula `pLaplacianDual p hp hp_top u v = ∫_0^1 |u'|^{p-2} u' v'`. -/
theorem pLaplacianDual_apply_eq_intervalIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    pLaplacianDual p hp hp_top u v =
      ∫ t in (0 : ℝ)..1,
        |(u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t| ^ (p.toReal - 2) *
          (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t *
          (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t := by
  rw [pLaplacianDual_apply, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Diagonal pairing identity `pLaplacianDual p hp hp_top u u = ‖u‖ ^ p.toReal`. -/
theorem pLaplacianDual_apply_self {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    pLaplacianDual p hp hp_top u u = ‖u‖ ^ p.toReal := by
  have hp_gt : 1 < p.toReal := one_lt_toReal hp hp_top
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  have hu_norm : ‖u‖ = ‖uLp‖ := (Submodule.norm_coe u).symm
  rw [pLaplacianDual_def, hu_norm,
    ← setIntegral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp).ne' hp_top uLp]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  have hin := TauCeti.PDE.inner_pLaplaceVec_self hp_gt (uLp t)
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs] at hin
  rw [Real.norm_eq_abs, mul_comm]
  exact hin

/-- Operator-norm bound `‖pLaplacianDual p hp hp_top u‖ ≤ ‖u‖ ^ (p.toReal - 1)`. -/
theorem norm_pLaplacianDual_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖pLaplacianDual p hp hp_top u‖ ≤ ‖u‖ ^ (p.toReal - 1) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- `pLaplacianDual` vanishes at `0`. -/
theorem pLaplacianDual_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    pLaplacianDual p hp hp_top 0 = 0 := by
  ext v
  rw [pLaplacianDual_def, zero_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))] with t ht
  have ht0 : ((0 : TauCeti.D1p0 volume unitIntervalOpen p) :
      Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t = 0 := by
    rw [Submodule.coe_zero]
    simpa using ht
  rw [ht0, TauCeti.PDE.pLaplaceVec_zero, zero_mul]
  simp only [Pi.zero_apply]

/-- `pLaplacianDual` is odd: `pLaplacianDual p hp hp_top (-u) = -pLaplacianDual p hp hp_top u`. -/
theorem pLaplacianDual_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    pLaplacianDual p hp hp_top (-u) = -pLaplacianDual p hp hp_top u := by
  ext v
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  have hneg : ((-u : TauCeti.D1p0 volume unitIntervalOpen p) :
      Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] -(uLp : ℝ → ℝ) :=
    Lp.coeFn_neg uLp
  rw [neg_apply, pLaplacianDual_def, pLaplacianDual_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hneg] with t ht
  have htu : ((-u : TauCeti.D1p0 volume unitIntervalOpen p) :
      Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t = -(uLp t) := by
    change (-uLp) t = -(uLp t)
    simpa using ht
  rw [htu, TauCeti.PDE.pLaplaceVec_neg, neg_mul]

end PLaplacianOperator

/-! ### Fréchet differentiability, smoothness of norm, `dualityMapPhi`, and `ContDiff ℝ 1` -/

section ContinuityAndContDiff

local instance instIsFiniteMeasureUnitIntervalDiff :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private lemma rpow_add_le_add_rpow {q x y : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ q ≤ x ^ q + y ^ q := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow hq0.ne']
  · have hx_le : x / (x + y) ≤ (x / (x + y)) ^ q := by
      have h01 : x / (x + y) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      rcases eq_or_lt_of_le (div_nonneg hx hpos.le) with hzx | hpx
      · rw [← hzx, Real.zero_rpow hq0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpx h01 hq1
    have hy_le : y / (x + y) ≤ (y / (x + y)) ^ q := by
      have h01 : y / (x + y) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      rcases eq_or_lt_of_le (div_nonneg hy hpos.le) with hzy | hpy
      · rw [← hzy, Real.zero_rpow hq0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hpy h01 hq1
    have hsum1 : (1 : ℝ) ≤ (x / (x + y)) ^ q + (y / (x + y)) ^ q := by
      have hadd : x / (x + y) + y / (x + y) = 1 := by field_simp [hpos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum1 (Real.rpow_nonneg hpos.le q)
    rw [one_mul, add_mul, Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos q).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos q).ne'] at hmul
    exact hmul

private lemma pLaplaceVec_real_of_nonneg {p x : ℝ} (hp : 1 < p) (hx : 0 ≤ x) :
    TauCeti.PDE.pLaplaceVec p x = x ^ (p - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  · rw [TauCeti.PDE.pLaplaceVec_def, Real.norm_of_nonneg hx, smul_eq_mul,
      ← Real.rpow_add_one hpos.ne']
    congr 1
    ring

private lemma pLaplaceVec_real_of_neg {p x : ℝ} (hp : 1 < p) (hx : x ≤ 0) :
    TauCeti.PDE.pLaplaceVec p x = -((-x) ^ (p - 1)) := by
  have hneg : 0 ≤ -x := neg_nonneg.mpr hx
  calc
    TauCeti.PDE.pLaplaceVec p x = -TauCeti.PDE.pLaplaceVec p (-x) := by
      rw [← TauCeti.PDE.pLaplaceVec_neg, neg_neg]
    _ = -((-x) ^ (p - 1)) := by rw [pLaplaceVec_real_of_nonneg hp hneg]

private lemma abs_pLaplaceVec_sub_le_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (a b : ℝ) :
    |TauCeti.PDE.pLaplaceVec p a - TauCeti.PDE.pLaplaceVec p b| ≤ 2 * |a - b| ^ (p - 1) := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this b a (le_of_not_ge hba)
  have hq0 : 0 < p - 1 := sub_pos.mpr hp1
  have hq1 : p - 1 ≤ 1 := sub_le_iff_le_add.mpr (by linarith)
  rcases le_total 0 b with hb0 | hb0
  · have ha0 : 0 ≤ a := hb0.trans hba
    rw [pLaplaceVec_real_of_nonneg hp1 ha0, pLaplaceVec_real_of_nonneg hp1 hb0]
    have hmono : b ^ (p - 1) ≤ a ^ (p - 1) := Real.rpow_le_rpow hb0 hba hq0.le
    have hsub_add : a ^ (p - 1) ≤ b ^ (p - 1) + (a - b) ^ (p - 1) := by
      have heq : a = b + (a - b) := by ring
      conv_lhs => rw [heq]
      exact rpow_add_le_add_rpow hq0 hq1 hb0 (sub_nonneg.mpr hba)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hba)]
    have hnn : 0 ≤ (a - b) ^ (p - 1) := Real.rpow_nonneg (sub_nonneg.mpr hba) _
    linarith
  · rcases le_total 0 a with ha0 | ha0
    · rw [pLaplaceVec_real_of_nonneg hp1 ha0, pLaplaceVec_real_of_neg hp1 hb0, sub_neg_eq_add]
      have ha_le : a ≤ a - b := by linarith
      have hb_le : -b ≤ a - b := by linarith
      have h1 : a ^ (p - 1) ≤ (a - b) ^ (p - 1) := Real.rpow_le_rpow ha0 ha_le hq0.le
      have h2 : (-b) ^ (p - 1) ≤ (a - b) ^ (p - 1) :=
        Real.rpow_le_rpow (neg_nonneg.mpr hb0) hb_le hq0.le
      rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg ha0 _)
        (Real.rpow_nonneg (neg_nonneg.mpr hb0) _)), abs_of_nonneg (sub_nonneg.mpr hba)]
      linarith
    · rw [pLaplaceVec_real_of_neg hp1 ha0, pLaplaceVec_real_of_neg hp1 hb0]
      have hneg_le : -a ≤ -b := neg_le_neg hba
      have hmono : (-a) ^ (p - 1) ≤ (-b) ^ (p - 1) :=
        Real.rpow_le_rpow (neg_nonneg.mpr ha0) hneg_le hq0.le
      have hsub_add : (-b) ^ (p - 1) ≤ (-a) ^ (p - 1) + (a - b) ^ (p - 1) := by
        have heq : -b = -a + (a - b) := by ring
        conv_lhs => rw [heq]
        exact rpow_add_le_add_rpow hq0 hq1 (neg_nonneg.mpr ha0) (sub_nonneg.mpr hba)
      rw [sub_neg_eq_add, neg_add_eq_sub, abs_of_nonneg (sub_nonneg.mpr hmono),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      have hnn : 0 ≤ (a - b) ^ (p - 1) := Real.rpow_nonneg (sub_nonneg.mpr hba) _
      linarith

private lemma hasDerivAt_pLaplaceVec_real {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ TauCeti.PDE.pLaplaceVec p x) ((p - 1) * |t| ^ (p - 2)) t := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have heq : (fun x : ℝ ↦ TauCeti.PDE.pLaplaceVec 2 x) = id :=
      funext TauCeti.PDE.pLaplaceVec_two
    rw [heq]
    norm_num [Real.rpow_zero]
    exact hasDerivAt_id t
  · rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hpow : HasDerivAt (fun x : ℝ ↦ (-x) ^ (p - 1))
          ((-1) * (p - 1) * (-t) ^ (p - 1 - 1)) t :=
        (hasDerivAt_neg t).rpow_const (Or.inl (neg_pos.mpr ht_neg).ne')
      refine hpow.neg.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
      · filter_upwards [Iio_mem_nhds ht_neg] with x hx
        exact pLaplaceVec_real_of_neg (by linarith) hx.le
      · rw [abs_of_neg ht_neg]
        ring_nf
    · rw [hasDerivAt_iff_tendsto]
      simp only [TauCeti.PDE.pLaplaceVec_zero, abs_zero, Real.zero_rpow (sub_pos.mpr hp2).ne',
        mul_zero, sub_zero, smul_eq_mul]
      have htend : Tendsto (fun x : ℝ ↦ |x| ^ (p - 2)) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (fun x : ℝ ↦ |x| ^ (p - 2)) :=
          continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp2).le
        simpa [Real.zero_rpow (sub_pos.mpr hp2).ne'] using hcont.tendsto 0
      refine squeeze_zero_norm (a := fun x : ℝ ↦ |x| ^ (p - 2)) (fun x ↦ ?_) htend
      rcases eq_or_ne x 0 with rfl | hx
      · simp [Real.zero_rpow (sub_pos.mpr hp2).ne']
      · rw [TauCeti.PDE.pLaplaceVec_def, smul_eq_mul]
        simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_abs,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
        have heq : |x|⁻¹ * (|x| ^ (p - 2) * |x|) = |x| ^ (p - 2) := by
          field_simp [abs_ne_zero.mpr hx]
        rw [heq]
    · have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (p - 1)) ((1 : ℝ) * (p - 1) * t ^ (p - 1 - 1)) t :=
        (hasDerivAt_id t).rpow_const (Or.inl ht_pos.ne')
      refine hpow.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds ht_pos] with x hx
        exact pLaplaceVec_real_of_nonneg (by linarith) hx.le
      · rw [abs_of_pos ht_pos]
        ring_nf

private lemma abs_pLaplaceVec_sub_le_of_two_le {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    |TauCeti.PDE.pLaplaceVec p a - TauCeti.PDE.pLaplaceVec p b| ≤
      (p - 1) * (|a| + |b|) ^ (p - 2) * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b, add_comm |a| |b|]
    exact this b a (le_of_not_ge hba)
  rcases eq_or_lt_of_le hba with rfl | hlt
  · simp
  · obtain ⟨c, ⟨hbc, hca⟩, hc⟩ := exists_hasDerivAt_eq_slope (TauCeti.PDE.pLaplaceVec p)
      (fun t ↦ (p - 1) * |t| ^ (p - 2)) hlt
      (TauCeti.PDE.continuous_pLaplaceVec (by linarith)).continuousOn
      fun t _ ↦ hasDerivAt_pLaplaceVec_real hp t
    have hdiff_pos : 0 < a - b := sub_pos.mpr hlt
    rw [eq_div_iff hdiff_pos.ne'] at hc
    have hc_abs : |c| ≤ |a| + |b| :=
      abs_le.mpr ⟨by linarith [le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b],
        by linarith [le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b]⟩
    have hpow_le : |c| ^ (p - 2) ≤ (|a| + |b|) ^ (p - 2) :=
      Real.rpow_le_rpow (abs_nonneg c) hc_abs (sub_nonneg.mpr hp)
    have hp1_nonneg : 0 ≤ p - 1 := by linarith
    have hab_eq : |TauCeti.PDE.pLaplaceVec p a - TauCeti.PDE.pLaplaceVec p b| =
        (p - 1) * |c| ^ (p - 2) * |a - b| := by
      rw [← hc, abs_mul, abs_of_nonneg (by positivity), abs_of_pos hdiff_pos]
    rw [hab_eq, abs_of_pos hdiff_pos]
    gcongr

private lemma abs_pLaplacianDual_sub_eq_integral {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (u v w : TauCeti.D1p0 volume unitIntervalOpen p) :
    pLaplacianDual p hp hp_top u w - pLaplacianDual p hp hp_top v w =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (TauCeti.PDE.pLaplaceVec p.toReal
            ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) -
          TauCeti.PDE.pLaplaceVec p.toReal
            ((v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t)) *
          (w : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t := by
  rw [pLaplacianDual_def, pLaplacianDual_def,
    ← integral_sub (integrable_pLaplaceVec_mul_d1p0 hp hp_top u w)
      (integrable_pLaplaceVec_mul_d1p0 hp hp_top v w)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  ring

/-- Operator-norm Hölder continuity of `pLaplacianDual` in the subquadratic regime `1 < p ≤ 2`. -/
theorem norm_pLaplacianDual_sub_le_of_le_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (hp2 : p.toReal ≤ 2) (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖pLaplacianDual p hp hp_top u - pLaplacianDual p hp hp_top v‖ ≤
      2 * ‖u - v‖ ^ (p.toReal - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  let vLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := v
  let wLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := w
  let uvLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u - v
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  obtain ⟨hp_gt, hq0, hq_top, hq_toReal⟩ := conjExponent_spec hp hp_top
  let fDiff : ℝ → ℝ := fun t ↦
    TauCeti.PDE.pLaplaceVec p.toReal (uLp t) - TauCeti.PDE.pLaplaceVec p.toReal (vLp t)
  have hf_meas : AEStronglyMeasurable fDiff (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((TauCeti.PDE.continuous_pLaplaceVec hp_gt).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable uLp)).sub
      ((TauCeti.PDE.continuous_pLaplaceVec hp_gt).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable vLp))
  have hpt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖fDiff t‖ ≤ 2 * |uvLp t| ^ (p.toReal - 1) := by
    filter_upwards [Lp.coeFn_sub uLp vLp] with t ht
    have huv : uvLp t = uLp t - vLp t := by
      change (uLp - vLp : Lp ℝ p _) t = uLp t - vLp t
      simpa using ht
    rw [Real.norm_eq_abs, huv]
    exact abs_pLaplaceVec_sub_le_of_le_two hp_gt hp2 (uLp t) (vLp t)
  have hmeas_rhs : AEStronglyMeasurable (fun t ↦ 2 * |uvLp t| ^ (p.toReal - 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦
      Or.inr (sub_pos.mpr hp_gt).le)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable uvLp)
  have hrhs_mem : MemLp (fun t ↦ 2 * |uvLp t| ^ (p.toReal - 1)) q
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [← integrable_norm_rpow_iff hmeas_rhs hq0 hq_top]
    have heq_pow : (fun t ↦ ‖2 * |uvLp t| ^ (p.toReal - 1)‖ ^ q.toReal) =
        fun t ↦ 2 ^ q.toReal * ‖uvLp t‖ ^ p.toReal := by
      funext t
      have hnn : 0 ≤ 2 * |uvLp t| ^ (p.toReal - 1) := by positivity
      rw [Real.norm_of_nonneg hnn, Real.mul_rpow zero_le_two (by positivity),
        ← Real.rpow_mul (abs_nonneg _), hq_toReal,
        mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne', Real.norm_eq_abs]
    rw [heq_pow]
    exact ((Lp.memLp uvLp).integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top).const_mul _
  have hint_rhs : ∫ t in Set.Ioo (0 : ℝ) 1, ‖2 * |uvLp t| ^ (p.toReal - 1)‖ ^ q.toReal =
      (2 * ‖u - v‖ ^ (p.toReal - 1)) ^ q.toReal := by
    have heq_pow : (fun t ↦ ‖2 * |uvLp t| ^ (p.toReal - 1)‖ ^ q.toReal) =
        fun t ↦ 2 ^ q.toReal * ‖uvLp t‖ ^ p.toReal := by
      funext t
      have hnn : 0 ≤ 2 * |uvLp t| ^ (p.toReal - 1) := by positivity
      rw [Real.norm_of_nonneg hnn, Real.mul_rpow zero_le_two (by positivity),
        ← Real.rpow_mul (abs_nonneg _), hq_toReal,
        mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne', Real.norm_eq_abs]
    have huv_norm : ‖uvLp‖ = ‖u - v‖ := Submodule.norm_coe (u - v)
    rw [heq_pow, integral_const_mul,
      setIntegral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp).ne' hp_top uvLp, huv_norm,
      Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (norm_nonneg _), hq_toReal,
      mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
  have hnorm_eq : ‖hrhs_mem.toLp _‖ = 2 * ‖u - v‖ ^ (p.toReal - 1) := by
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have h1 : ‖hrhs_mem.toLp _‖ ^ q.toReal = (2 * ‖u - v‖ ^ (p.toReal - 1)) ^ q.toReal := by
      rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top, ← hint_rhs]
      refine integral_congr_ae ?_
      filter_upwards [hrhs_mem.coeFn_toLp] with t ht
      rw [ht]
    exact eq_of_rpow_eq hq_pos.ne'
      (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) (by positivity) h1
  have heLp_f : eLpNorm fDiff q (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
      ENNReal.ofReal (2 * ‖u - v‖ ^ (p.toReal - 1)) := by
    have hle_rhs : eLpNorm fDiff q (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
        eLpNorm (fun t ↦ 2 * |uvLp t| ^ (p.toReal - 1)) q (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      eLpNorm_mono_ae hf_meas (hpt.mono fun t ht ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
        exact ht)
    have heLp_eq : eLpNorm (fun t ↦ 2 * |uvLp t| ^ (p.toReal - 1)) q
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) = ENNReal.ofReal (2 * ‖u - v‖ ^ (p.toReal - 1)) := by
      rw [← ENNReal.ofReal_toReal hrhs_mem.eLpNorm_lt_top.ne,
        ← MeasureTheory.Lp.norm_toLp _ hrhs_mem, hnorm_eq]
    exact hle_rhs.trans_eq heLp_eq
  have heLp_w : eLpNorm (fun t ↦ wLp t) p (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal ‖w‖ := eLpNorm_d1p0 w
  have hholder := TauCeti.enorm_integral_mul_le (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (p := q) (q := p) (u := fDiff) (v := fun t ↦ wLp t)
  have heLp_bound : ‖∫ t in Set.Ioo (0 : ℝ) 1, fDiff t * wLp t‖ₑ ≤
      ENNReal.ofReal (2 * ‖u - v‖ ^ (p.toReal - 1) * ‖w‖) := by
    refine hholder.trans ?_
    rw [heLp_w, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right heLp_f (by positivity)
  rw [sub_apply, abs_pLaplacianDual_sub_eq_integral]
  exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt eNorm_lt_top) (by positivity)).mp heLp_bound

private lemma enorm_integral_mul_sq_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (hp2 : 2 ≤ p.toReal)
    (a b : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) :
    ‖∫ t in Set.Ioo (0 : ℝ) 1, |a t| ^ (p.toReal - 2) * |b t| ^ 2‖ₑ ≤
      ENNReal.ofReal (‖a‖ ^ (p.toReal - 2) * ‖b‖ ^ 2) := by
  rcases eq_or_lt_of_le hp2 with hp_eq | hp_lt
  · have hsum_eq : ∫ t in Set.Ioo (0 : ℝ) 1, |a t| ^ (p.toReal - 2) * |b t| ^ 2 =
        ‖b‖ ^ 2 := by
      have heq_f : (fun t ↦ |a t| ^ (p.toReal - 2) * |b t| ^ 2) =
          fun t ↦ ‖b t‖ ^ p.toReal := by
        funext t
        rw [← hp_eq, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs]
        norm_cast
      rw [heq_f, setIntegral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp).ne' hp_top b, ← hp_eq]
      norm_cast
    rw [hsum_eq, ← hp_eq, sub_self, Real.rpow_zero, one_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (sq_nonneg _)]
  · let r₁ : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 2))
    let r₂ : ℝ≥0∞ := ENNReal.ofReal (p.toReal / 2)
    have hr₁_gt : 1 < p.toReal / (p.toReal - 2) :=
      (one_lt_div (sub_pos.mpr hp_lt)).mpr (by linarith)
    have hr₁_ne : r₁ ≠ ∞ := ENNReal.ofReal_ne_top
    have hr₂_ne : r₂ ≠ ∞ := ENNReal.ofReal_ne_top
    have hr₁_0 : r₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hr₂_0 : r₂ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hr₁_toReal : r₁.toReal = p.toReal / (p.toReal - 2) :=
      ENNReal.toReal_ofReal (by positivity)
    have hr₂_toReal : r₂.toReal = p.toReal / 2 := ENNReal.toReal_ofReal (by positivity)
    have hconj_real : (p.toReal / (p.toReal - 2)).HolderConjugate (p.toReal / 2) := by
      rw [Real.holderConjugate_iff]
      refine ⟨hr₁_gt, ?_⟩
      field_simp
      ring
    have hr12 : r₁.HolderConjugate r₂ := hconj_real.ennrealOfReal
    have ha_mem : MemLp (fun t ↦ |a t| ^ (p.toReal - 2)) r₁
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hmeas : AEStronglyMeasurable (fun t ↦ |a t| ^ (p.toReal - 2))
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp_lt).le).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable a)
      rw [← integrable_norm_rpow_iff hmeas hr₁_0 hr₁_ne]
      have heq : (fun t ↦ ‖|a t| ^ (p.toReal - 2)‖ ^ r₁.toReal) =
          fun t ↦ ‖a t‖ ^ p.toReal := by
        funext t
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), hr₁_toReal,
          mul_div_cancel₀ _ (sub_pos.mpr hp_lt).ne', Real.norm_eq_abs]
      rw [heq]
      exact (Lp.memLp a).integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top
    have hb_mem : MemLp (fun t ↦ |b t| ^ 2) r₂ (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hmeas : AEStronglyMeasurable (fun t ↦ |b t| ^ 2)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        (continuous_abs.pow 2).comp_aestronglyMeasurable (Lp.aestronglyMeasurable b)
      rw [← integrable_norm_rpow_iff hmeas hr₂_0 hr₂_ne]
      have heq : (fun t ↦ ‖|b t| ^ 2‖ ^ r₂.toReal) = fun t ↦ ‖b t‖ ^ p.toReal := by
        funext t
        rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast |b t| 2,
          ← Real.rpow_mul (abs_nonneg _), hr₂_toReal, Real.norm_eq_abs]
        congr 1
        push_cast
        ring
      rw [heq]
      exact (Lp.memLp b).integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top
    have ha_norm : ‖ha_mem.toLp _‖ = ‖a‖ ^ (p.toReal - 2) := by
      have hr1_pos : 0 < r₁.toReal := ENNReal.toReal_pos hr₁_0 hr₁_ne
      have h1 : ‖ha_mem.toLp _‖ ^ r₁.toReal = (‖a‖ ^ (p.toReal - 2)) ^ r₁.toReal := by
        rw [← Lp.integral_norm_rpow_eq_norm_rpow hr₁_0 hr₁_ne]
        have heq_int : ∫ t in Set.Ioo (0 : ℝ) 1, ‖(ha_mem.toLp _ : ℝ → ℝ) t‖ ^ r₁.toReal =
            ∫ t in Set.Ioo (0 : ℝ) 1, ‖a t‖ ^ p.toReal := by
          refine integral_congr_ae ?_
          filter_upwards [ha_mem.coeFn_toLp] with t ht
          rw [ht, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _), hr₁_toReal,
            mul_div_cancel₀ _ (sub_pos.mpr hp_lt).ne', Real.norm_eq_abs]
        rw [heq_int, setIntegral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp).ne' hp_top a,
          ← Real.rpow_mul (norm_nonneg a), hr₁_toReal, mul_div_cancel₀ _ (sub_pos.mpr hp_lt).ne']
      exact eq_of_rpow_eq hr1_pos.ne'
        (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) (by positivity) h1
    have hb_norm : ‖hb_mem.toLp _‖ = ‖b‖ ^ 2 := by
      have hr2_pos : 0 < r₂.toReal := ENNReal.toReal_pos hr₂_0 hr₂_ne
      have h1 : ‖hb_mem.toLp _‖ ^ r₂.toReal = (‖b‖ ^ 2) ^ r₂.toReal := by
        rw [← Lp.integral_norm_rpow_eq_norm_rpow hr₂_0 hr₂_ne]
        have heq_int : ∫ t in Set.Ioo (0 : ℝ) 1, ‖(hb_mem.toLp _ : ℝ → ℝ) t‖ ^ r₂.toReal =
            ∫ t in Set.Ioo (0 : ℝ) 1, ‖b t‖ ^ p.toReal := by
          refine integral_congr_ae ?_
          filter_upwards [hb_mem.coeFn_toLp] with t ht
          rw [ht, Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast |b t| 2,
            ← Real.rpow_mul (abs_nonneg _), hr₂_toReal, Real.norm_eq_abs]
          congr 1
          push_cast
          ring
        rw [heq_int, setIntegral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp).ne' hp_top b,
          ← Real.rpow_natCast ‖b‖ 2, ← Real.rpow_mul (norm_nonneg b), hr₂_toReal]
        congr 1
        push_cast
        ring
      exact eq_of_rpow_eq hr2_pos.ne'
        (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) (by positivity) h1
    have hholder := enorm_integral_mul_le_of_conj hr12
      (fun t ↦ |a t| ^ (p.toReal - 2)) (fun t ↦ |b t| ^ 2)
    have heLp1 : eLpNorm (fun t ↦ |a t| ^ (p.toReal - 2)) r₁
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) = ENNReal.ofReal (‖a‖ ^ (p.toReal - 2)) := by
      rw [← ENNReal.ofReal_toReal ha_mem.eLpNorm_lt_top.ne, ← MeasureTheory.Lp.norm_toLp _ ha_mem,
        ha_norm]
    have heLp2 : eLpNorm (fun t ↦ |b t| ^ 2) r₂ (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
        ENNReal.ofReal (‖b‖ ^ 2) := by
      rw [← ENNReal.ofReal_toReal hb_mem.eLpNorm_lt_top.ne, ← MeasureTheory.Lp.norm_toLp _ hb_mem,
        hb_norm]
    rwa [heLp1, heLp2, ← ENNReal.ofReal_mul (by positivity)] at hholder

/-- Operator-norm local Lipschitz continuity of `pLaplacianDual` in the superquadratic regime
`2 ≤ p`. -/
theorem norm_pLaplacianDual_sub_le_of_two_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (hp2 : 2 ≤ p.toReal) (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    ‖pLaplacianDual p hp hp_top u - pLaplacianDual p hp hp_top v‖ ≤
      (p.toReal - 1) * (‖u‖ + ‖v‖) ^ (p.toReal - 2) * ‖u - v‖ := by
  have hp_gt : 1 < p.toReal := one_lt_toReal hp hp_top
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  let vLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := v
  let wLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := w
  let uvLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u - v
  have hsum_memLp : MemLp (fun t ↦ ‖uLp t‖ + ‖vLp t‖) p
      (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    (Lp.memLp uLp).norm.add (Lp.memLp vLp).norm
  let sumLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    hsum_memLp.toLp (fun t ↦ ‖uLp t‖ + ‖vLp t‖)
  have hsum_norm : ‖sumLp‖ ≤ ‖u‖ + ‖v‖ := by
    rw [MeasureTheory.Lp.norm_toLp]
    have htri : eLpNorm (fun t ↦ ‖uLp t‖ + ‖vLp t‖) p (volume.restrict (unitIntervalOpen : Set ℝ)) ≤
        eLpNorm (fun t ↦ ‖uLp t‖) p (volume.restrict (unitIntervalOpen : Set ℝ)) +
          eLpNorm (fun t ↦ ‖vLp t‖) p (volume.restrict (unitIntervalOpen : Set ℝ)) :=
      eLpNorm_add_le Fact.out
    have htop1 : eLpNorm (fun t ↦ ‖uLp t‖) p (volume.restrict (unitIntervalOpen : Set ℝ)) ≠ ∞ := by
      rw [eLpNorm_norm _ (Lp.aestronglyMeasurable uLp)]
      exact (Lp.eLpNorm_lt_top uLp).ne
    have htop2 : eLpNorm (fun t ↦ ‖vLp t‖) p (volume.restrict (unitIntervalOpen : Set ℝ)) ≠ ∞ := by
      rw [eLpNorm_norm _ (Lp.aestronglyMeasurable vLp)]
      exact (Lp.eLpNorm_lt_top vLp).ne
    have hmono := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop1, htop2⟩) htri
    rw [ENNReal.toReal_add htop1 htop2, eLpNorm_norm _ (Lp.aestronglyMeasurable uLp),
      eLpNorm_norm _ (Lp.aestronglyMeasurable vLp), ← MeasureTheory.Lp.norm_def uLp,
      ← MeasureTheory.Lp.norm_def vLp] at hmono
    simpa only [uLp, vLp, Submodule.norm_coe] using hmono
  let fDiff : ℝ → ℝ := fun t ↦
    TauCeti.PDE.pLaplaceVec p.toReal (uLp t) - TauCeti.PDE.pLaplaceVec p.toReal (vLp t)
  have hf_meas : AEStronglyMeasurable fDiff (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((TauCeti.PDE.continuous_pLaplaceVec hp_gt).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable uLp)).sub
      ((TauCeti.PDE.continuous_pLaplaceVec hp_gt).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable vLp))
  rw [sub_apply, abs_pLaplacianDual_sub_eq_integral]
  rcases eq_or_lt_of_le hp2 with hp_eq | hp_lt
  · have hbound_pt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖fDiff t * wLp t‖ ≤ ‖uvLp t‖ * ‖wLp t‖ := by
      filter_upwards [Lp.coeFn_sub uLp vLp] with t ht
      have huv : uvLp t = uLp t - vLp t := by
        change (uLp - vLp : Lp ℝ p _) t = uLp t - vLp t
        simpa using ht
      have hvec : |fDiff t| ≤ |uvLp t| := by
        dsimp only [fDiff]
        rw [← hp_eq, TauCeti.PDE.pLaplaceVec_two, TauCeti.PDE.pLaplaceVec_two, huv]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hvec (abs_nonneg _)
    have hp2_enn : p = 2 := by
      have hp_of : ENNReal.ofReal p.toReal = ENNReal.ofReal 2 := congrArg ENNReal.ofReal hp_eq.symm
      rwa [ENNReal.ofReal_toReal hp_top, ENNReal.ofReal_ofNat] at hp_of
    have hp_hc : p.HolderConjugate p := by
      rw [hp2_enn]
      exact ENNReal.HolderConjugate.instTwoTwo
    have hholder : ‖∫ t in Set.Ioo (0 : ℝ) 1, ‖uvLp t‖ * ‖wLp t‖‖ₑ ≤
        ENNReal.ofReal (‖u - v‖ * ‖w‖) := by
      have h := enorm_integral_mul_le_of_conj hp_hc (fun t ↦ ‖uvLp t‖) (fun t ↦ ‖wLp t‖)
      have he1 : eLpNorm (fun t ↦ ‖uvLp t‖) p (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
          ENNReal.ofReal ‖u - v‖ := eLpNorm_norm_d1p0 (u - v)
      have he2 : eLpNorm (fun t ↦ ‖wLp t‖) p (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
          ENNReal.ofReal ‖w‖ := eLpNorm_norm_d1p0 w
      rw [he1, he2, ← ENNReal.ofReal_mul (norm_nonneg _)] at h
      exact h
    have h_int_le : ‖∫ t in Set.Ioo (0 : ℝ) 1, fDiff t * wLp t‖ ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, ‖uvLp t‖ * ‖wLp t‖ := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ ?_ hbound_pt)
      · have hint_sub := (integrable_pLaplaceVec_mul_d1p0 hp hp_top u w).sub
          (integrable_pLaplaceVec_mul_d1p0 hp hp_top v w)
        refine (hint_sub.congr (Eventually.of_forall fun t ↦ ?_)).norm
        dsimp only [fDiff, uLp, vLp, wLp, Pi.sub_apply]
        ring
      · exact integrable_mul_of_holderTriple (Lp.memLp uvLp).norm (Lp.memLp wLp).norm hp_hc
    have hreal : ∫ t in Set.Ioo (0 : ℝ) 1, ‖uvLp t‖ * ‖wLp t‖ ≤ ‖u - v‖ * ‖w‖ := by
      have h1 := (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt eNorm_lt_top)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hholder
      have heq_norm : ‖∫ t in Set.Ioo (0 : ℝ) 1, ‖uvLp t‖ * ‖wLp t‖‖ =
          ∫ t in Set.Ioo (0 : ℝ) 1, ‖uvLp t‖ * ‖wLp t‖ :=
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rwa [toReal_eNorm, heq_norm] at h1
    have hfin := h_int_le.trans hreal
    simp only [fDiff, ← hp_eq, TauCeti.PDE.pLaplaceVec_two] at hfin
    rw [← hp_eq]
    norm_num [Real.rpow_zero]
    exact hfin
  · let q : ℝ≥0∞ := ENNReal.conjExponent p
    have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
    have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
    have hq_toReal : q.toReal = p.toReal / (p.toReal - 1) :=
      (ENNReal.HolderConjugate.toReal hp_gt (q := q)).conjugate_eq
    let r₁ : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 2))
    have hr₁_0 : r₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hr₁_ne : r₁ ≠ ∞ := ENNReal.ofReal_ne_top
    have hr₁_toReal : r₁.toReal = p.toReal / (p.toReal - 2) := ENNReal.toReal_ofReal (by positivity)
    have htriple_real : Real.HolderTriple (p.toReal / (p.toReal - 2)) p.toReal
        (p.toReal / (p.toReal - 1)) := by
      refine ⟨?_, by positivity, toReal_pos hp hp_top⟩
      field_simp
      ring
    have htriple : r₁.HolderTriple p q := by
      have ht := htriple_real.ennrealOfReal
      rwa [ENNReal.ofReal_toReal hp_top, ← hq_toReal, ENNReal.ofReal_toReal hq_top] at ht
    have hpt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖fDiff t‖ ≤ (p.toReal - 1) * |sumLp t| ^ (p.toReal - 2) * |uvLp t| := by
      filter_upwards [Lp.coeFn_sub uLp vLp, hsum_memLp.coeFn_toLp] with t ht1 ht2
      have huv : uvLp t = uLp t - vLp t := by
        change (uLp - vLp : Lp ℝ p _) t = uLp t - vLp t
        simpa using ht1
      have hsum_t : sumLp t = |uLp t| + |vLp t| := by
        have h2 : sumLp t = ‖uLp t‖ + ‖vLp t‖ := ht2
        rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h2
      rw [Real.norm_eq_abs, huv, hsum_t,
        abs_of_nonneg (add_nonneg (abs_nonneg (uLp t)) (abs_nonneg (vLp t)))]
      exact abs_pLaplaceVec_sub_le_of_two_le hp2 (uLp t) (vLp t)
    have hsum_mem : MemLp (fun t ↦ (p.toReal - 1) * |sumLp t| ^ (p.toReal - 2)) r₁
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hmeas : AEStronglyMeasurable (fun t ↦ (p.toReal - 1) * |sumLp t| ^ (p.toReal - 2))
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        (continuous_const.mul (continuous_abs.rpow_const fun _ ↦
          Or.inr (sub_pos.mpr hp_lt).le)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable sumLp)
      rw [← integrable_norm_rpow_iff hmeas hr₁_0 hr₁_ne]
      have heq : (fun t ↦ ‖(p.toReal - 1) * |sumLp t| ^ (p.toReal - 2)‖ ^ r₁.toReal) =
          fun t ↦ (p.toReal - 1) ^ r₁.toReal * ‖sumLp t‖ ^ p.toReal := by
        funext t
        rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (abs_nonneg _), hr₁_toReal,
          mul_div_cancel₀ _ (sub_pos.mpr hp_lt).ne', Real.norm_eq_abs]
      rw [heq]
      exact ((Lp.memLp sumLp).integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top).const_mul _
    have hsum_r1_norm :
        eLpNorm (fun t ↦ (p.toReal - 1) * |sumLp t| ^ (p.toReal - 2)) r₁
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
          ENNReal.ofReal ((p.toReal - 1) * ‖sumLp‖ ^ (p.toReal - 2)) := by
      have hr1_pos : 0 < r₁.toReal := ENNReal.toReal_pos hr₁_0 hr₁_ne
      have hnorm_eq : ‖hsum_mem.toLp _‖ = (p.toReal - 1) * ‖sumLp‖ ^ (p.toReal - 2) := by
        have h1 : ‖hsum_mem.toLp _‖ ^ r₁.toReal =
            ((p.toReal - 1) * ‖sumLp‖ ^ (p.toReal - 2)) ^ r₁.toReal := by
          rw [← Lp.integral_norm_rpow_eq_norm_rpow hr₁_0 hr₁_ne]
          have heq_int : ∫ t in Set.Ioo (0 : ℝ) 1, ‖(hsum_mem.toLp _ : ℝ → ℝ) t‖ ^ r₁.toReal =
              (p.toReal - 1) ^ r₁.toReal * ∫ t in Set.Ioo (0 : ℝ) 1, ‖sumLp t‖ ^ p.toReal := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [hsum_mem.coeFn_toLp] with t ht
            rw [ht, Real.norm_of_nonneg (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (abs_nonneg _), hr₁_toReal,
              mul_div_cancel₀ _ (sub_pos.mpr hp_lt).ne', Real.norm_eq_abs]
          rw [heq_int, setIntegral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp).ne' hp_top sumLp,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
            hr₁_toReal, mul_div_cancel₀ _ (sub_pos.mpr hp_lt).ne']
        exact eq_of_rpow_eq hr1_pos.ne'
          (by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg) (by positivity) h1
      rw [← ENNReal.ofReal_toReal hsum_mem.eLpNorm_lt_top.ne,
        ← MeasureTheory.Lp.norm_toLp _ hsum_mem, hnorm_eq]
    have heLp_prod := eLpNorm_mul_le_of_triple htriple
      hsum_mem.aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable uvLp))
    have hmul_norm : ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    have heLp_uv : eLpNorm (fun t ↦ |uvLp t|) p (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
        ENNReal.ofReal ‖u - v‖ := by
      dsimp only [uvLp]
      simpa only [← Real.norm_eq_abs, ← Submodule.coe_sub] using eLpNorm_norm_d1p0 (u - v)
    have heLp_f : eLpNorm fDiff q (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
        ENNReal.ofReal ((p.toReal - 1) * (‖u‖ + ‖v‖) ^ (p.toReal - 2) * ‖u - v‖) := by
      have hmono : eLpNorm fDiff q (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
          eLpNorm (fun t ↦ (p.toReal - 1) * |sumLp t| ^ (p.toReal - 2) * |uvLp t|) q
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        eLpNorm_mono_ae hf_meas (hpt.mono fun t ht ↦ by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
          exact ht)
      have hB : eLpNorm (fun t ↦ (p.toReal - 1) * |sumLp t| ^ (p.toReal - 2) * |uvLp t|) q
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
          1 * ENNReal.ofReal ((p.toReal - 1) * ‖sumLp‖ ^ (p.toReal - 2)) *
            ENNReal.ofReal ‖u - v‖ := by
        refine heLp_prod.trans ?_
        rw [hsum_r1_norm, heLp_uv]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmul_norm (by positivity)) (by positivity)
      refine hmono.trans (hB.trans ?_)
      rw [one_mul, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hsum_norm
          (sub_pos.mpr hp_lt).le) (by linarith)) (norm_nonneg _))
    have heLp_w : eLpNorm (fun t ↦ wLp t) p (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
        ENNReal.ofReal ‖w‖ := eLpNorm_d1p0 w
    have hholder := TauCeti.enorm_integral_mul_le (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
      (p := q) (q := p) (u := fDiff) (v := fun t ↦ wLp t)
    have hbound : ‖∫ t in Set.Ioo (0 : ℝ) 1, fDiff t * wLp t‖ₑ ≤
        ENNReal.ofReal ((p.toReal - 1) * (‖u‖ + ‖v‖) ^ (p.toReal - 2) * ‖u - v‖ * ‖w‖) := by
      refine hholder.trans ?_
      rw [heLp_w, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_of_nonneg_right heLp_f (by positivity)
    exact (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt eNorm_lt_top) (by positivity)).mp hbound

/-- Continuity of `pLaplacianDual p hp hp_top : D_0^{1,p}(0, 1) → StrongDual ℝ (D_0^{1,p}(0, 1))`
for all `1 < p < ∞`, under standard Lean axioms. -/
theorem continuous_pLaplacianDual {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Continuous (pLaplacianDual p hp hp_top) := by
  have hp_gt : 1 < p.toReal := one_lt_toReal hp hp_top
  rw [continuous_iff_continuousAt]
  intro u
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases le_total p.toReal 2 with hp2 | hp2
  · have hq : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
    let δ : ℝ := (ε / 4) ^ (1 / (p.toReal - 1))
    refine ⟨δ, Real.rpow_pos_of_pos (by positivity) _, fun {v} hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    have hsub : ‖pLaplacianDual p hp hp_top v - pLaplacianDual p hp hp_top u‖ ≤
        2 * ‖v - u‖ ^ (p.toReal - 1) := norm_pLaplacianDual_sub_le_of_le_two hp hp_top hp2 v u
    have hlt : ‖v - u‖ ^ (p.toReal - 1) < ε / 4 := by
      have h1 := Real.rpow_lt_rpow (norm_nonneg _) hv hq
      have h2 : δ ^ (p.toReal - 1) = ε / 4 := by
        dsimp only [δ]
        rw [one_div, Real.rpow_inv_rpow (by positivity) hq.ne']
      linarith
    linarith
  · let M : ℝ := (p.toReal - 1) * (2 * ‖u‖ + 1) ^ (p.toReal - 2) + 1
    have hM : 0 < M := by positivity
    refine ⟨min 1 (ε / (2 * M)), lt_min zero_lt_one (by positivity), fun {v} hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    have hv1 : ‖v - u‖ < 1 := hv.trans_le (min_le_left _ _)
    have hv_eps : ‖v - u‖ < ε / (2 * M) := hv.trans_le (min_le_right _ _)
    have hv_norm : ‖v‖ + ‖u‖ ≤ 2 * ‖u‖ + 1 := by
      have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
        simpa [sub_add_cancel] using norm_add_le (v - u) u
      linarith
    have hsub : ‖pLaplacianDual p hp hp_top v - pLaplacianDual p hp hp_top u‖ ≤
        (p.toReal - 1) * (‖v‖ + ‖u‖) ^ (p.toReal - 2) * ‖v - u‖ :=
      norm_pLaplacianDual_sub_le_of_two_le hp hp_top hp2 v u
    have hpow : (‖v‖ + ‖u‖) ^ (p.toReal - 2) ≤ (2 * ‖u‖ + 1) ^ (p.toReal - 2) :=
      Real.rpow_le_rpow (by positivity) hv_norm (sub_nonneg.mpr hp2)
    have hmul : (p.toReal - 1) * (‖v‖ + ‖u‖) ^ (p.toReal - 2) * ‖v - u‖ ≤ M * ‖v - u‖ := by
      have h1 : (p.toReal - 1) * (‖v‖ + ‖u‖) ^ (p.toReal - 2) ≤ M := by
        calc
          (p.toReal - 1) * (‖v‖ + ‖u‖) ^ (p.toReal - 2)
              ≤ (p.toReal - 1) * (2 * ‖u‖ + 1) ^ (p.toReal - 2) := by gcongr
          _ ≤ M := by linarith
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hlt : M * ‖v - u‖ < ε / 2 := by
      have h1 := mul_lt_mul_of_pos_left hv_eps hM
      have h2 : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM.ne']
      linarith
    linarith

/-- Fréchet derivative witness for the `p`-Dirichlet energy `u ↦ ‖u‖ ^ p.toReal / p.toReal` on
`D_0^{1,p}(0, 1)` (`1 < p < ∞`), under standard Lean axioms. -/
theorem hasFDerivAt_norm_rpow_div_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    HasFDerivAt (fun x : TauCeti.D1p0 volume unitIntervalOpen p ↦ ‖x‖ ^ p.toReal / p.toReal)
      (pLaplacianDual p hp hp_top u) u := by
  have hp_gt : 1 < p.toReal := one_lt_toReal hp hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  have hlower : ∀ h : TauCeti.D1p0 volume unitIntervalOpen p,
      0 ≤ ‖u + h‖ ^ p.toReal / p.toReal - ‖u‖ ^ p.toReal / p.toReal -
        pLaplacianDual p hp hp_top u h := by
    intro h
    let hLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := h
    let uhLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u + h
    have hint_u : Integrable (fun t ↦ |uLp t| ^ p.toReal / p.toReal)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ((Lp.memLp uLp).integrable_norm_rpow hp0 hp_top).div_const p.toReal
    have hint_uh : Integrable (fun t ↦ |uhLp t| ^ p.toReal / p.toReal)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ((Lp.memLp uhLp).integrable_norm_rpow hp0 hp_top).div_const p.toReal
    have hint_p := integrable_pLaplaceVec_mul_d1p0 hp hp_top u h
    have hpt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        |uLp t| ^ p.toReal / p.toReal +
          TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t ≤
          |uhLp t| ^ p.toReal / p.toReal := by
      filter_upwards [Lp.coeFn_add uLp hLp] with t ht
      have huh : uhLp t = uLp t + hLp t := by
        change (uLp + hLp : Lp ℝ p _) t = uLp t + hLp t
        simpa using ht
      have hvec := TauCeti.PDE.rpow_div_add_inner_pLaplaceVec_le hp_gt (uLp t) (uLp t + hLp t)
      simp only [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial, add_sub_cancel_left] at hvec
      rw [← huh, mul_comm (hLp t)] at hvec
      exact hvec
    have hint_up : Integrable (fun t ↦ |uLp t| ^ p.toReal / p.toReal +
        TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hint_u.add hint_p
    have hint_mono := integral_mono_ae hint_up hint_uh hpt
    have hint_add_eq :
        ∫ t in Set.Ioo (0 : ℝ) 1,
            (|uLp t| ^ p.toReal / p.toReal +
              TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t) =
          ‖u‖ ^ p.toReal / p.toReal + pLaplacianDual p hp hp_top u h := by
      rw [integral_add hint_u hint_p, integral_div,
        setIntegral_abs_rpow_eq_norm_rpow hp0 hp_top uLp, Submodule.norm_coe,
        ← pLaplacianDual_def]
    have huh_norm : ‖uhLp‖ = ‖u + h‖ := Submodule.norm_coe (u + h)
    rw [hint_add_eq, integral_div, setIntegral_abs_rpow_eq_norm_rpow hp0 hp_top uhLp, huh_norm]
      at hint_mono
    linarith
  rcases le_total p.toReal 2 with hp2 | hp2
  · let C : ℝ := (3 ^ p.toReal + p.toReal * 2 ^ (p.toReal - 1)) / p.toReal
    have hC : 0 ≤ C := by positivity
    have hupper : ∀ h : TauCeti.D1p0 volume unitIntervalOpen p,
        ‖u + h‖ ^ p.toReal / p.toReal - ‖u‖ ^ p.toReal / p.toReal -
          pLaplacianDual p hp hp_top u h ≤ C * ‖h‖ ^ p.toReal := by
      intro h
      let hLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := h
      let uhLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u + h
      have hint_u : Integrable (fun t ↦ |uLp t| ^ p.toReal / p.toReal)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ((Lp.memLp uLp).integrable_norm_rpow hp0 hp_top).div_const p.toReal
      have hint_h : Integrable (fun t ↦ C * |hLp t| ^ p.toReal)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ((Lp.memLp hLp).integrable_norm_rpow hp0 hp_top).const_mul C
      have hint_uh : Integrable (fun t ↦ |uhLp t| ^ p.toReal / p.toReal)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ((Lp.memLp uhLp).integrable_norm_rpow hp0 hp_top).div_const p.toReal
      have hint_p := integrable_pLaplaceVec_mul_d1p0 hp hp_top u h
      have hpt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
          |uhLp t| ^ p.toReal / p.toReal ≤
            (|uLp t| ^ p.toReal / p.toReal + TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t) +
              C * |hLp t| ^ p.toReal := by
        filter_upwards [Lp.coeFn_add uLp hLp] with t ht
        have huh : uhLp t = uLp t + hLp t := by
          change (uLp + hLp : Lp ℝ p _) t = uLp t + hLp t
          simpa using ht
        have hvec := TauCeti.PDE.norm_add_rpow_le_taylor_subquadratic hp_gt hp2 (uLp t) (hLp t)
        have hdiv := div_le_div_of_nonneg_right hvec hp_pos.le
        simp only [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial] at hdiv
        rw [← huh] at hdiv
        calc
          |uhLp t| ^ p.toReal / p.toReal
              ≤ (|uLp t| ^ p.toReal +
                    p.toReal * (hLp t * TauCeti.PDE.pLaplaceVec p.toReal (uLp t)) +
                  (3 ^ p.toReal + p.toReal * 2 ^ (p.toReal - 1)) * |hLp t| ^ p.toReal) /
                  p.toReal := hdiv
          _ = (|uLp t| ^ p.toReal / p.toReal +
                TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t) + C * |hLp t| ^ p.toReal := by
                dsimp only [C]
                field_simp [hp_pos.ne']
      have hint_up : Integrable (fun t ↦ |uLp t| ^ p.toReal / p.toReal +
          TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        hint_u.add hint_p
      have hint_mono := integral_mono_ae hint_uh (hint_up.add hint_h) hpt
      have hint_rhs :
          ∫ t in Set.Ioo (0 : ℝ) 1,
              ((|uLp t| ^ p.toReal / p.toReal +
                TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t) +
                  C * |hLp t| ^ p.toReal) =
            ‖u‖ ^ p.toReal / p.toReal + pLaplacianDual p hp hp_top u h + C * ‖h‖ ^ p.toReal := by
        rw [integral_add hint_up hint_h, integral_add hint_u hint_p,
          integral_div, integral_const_mul,
          setIntegral_abs_rpow_eq_norm_rpow hp0 hp_top uLp,
          setIntegral_abs_rpow_eq_norm_rpow hp0 hp_top hLp,
          Submodule.norm_coe, Submodule.norm_coe, ← pLaplacianDual_def]
      have huh_norm : ‖uhLp‖ = ‖u + h‖ := Submodule.norm_coe (u + h)
      dsimp only [Pi.add_apply] at hint_mono
      rw [hint_rhs, integral_div, setIntegral_abs_rpow_eq_norm_rpow hp0 hp_top uhLp, huh_norm]
        at hint_mono
      linarith
    have ho : (fun h : TauCeti.D1p0 volume unitIntervalOpen p ↦ C * ‖h‖ ^ p.toReal) =o[𝓝 0]
        (fun h ↦ h) := by
      have ho1 : (fun h : TauCeti.D1p0 volume unitIntervalOpen p ↦ ‖h‖ ^ p.toReal) =o[𝓝 0]
          (fun h ↦ h) := by
        rw [isLittleO_iff]
        intro c hc
        have hsub : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
        filter_upwards [Metric.ball_mem_nhds (0 : TauCeti.D1p0 volume unitIntervalOpen p)
          (Real.rpow_pos_of_pos hc (1 / (p.toReal - 1)))] with h hh
        rw [mem_ball_zero_iff] at hh
        rw [Real.norm_of_nonneg (by positivity)]
        have hle1 : ‖h‖ ^ (p.toReal - 1) ≤ c := by
          have h1 := (Real.rpow_lt_rpow (norm_nonneg h) hh hsub).le
          have h2 : (c ^ (1 / (p.toReal - 1))) ^ (p.toReal - 1) = c := by
            rw [one_div, Real.rpow_inv_rpow hc.le hsub.ne']
          linarith
        calc
          ‖h‖ ^ p.toReal = ‖h‖ ^ (p.toReal - 1) * ‖h‖ := by
            rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
            · simp [← h0, Real.zero_rpow hp_pos.ne']
            · rw [← Real.rpow_add_one hpos.ne' (p.toReal - 1)]
              congr 1
              ring
          _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg h)
      exact ho1.const_mul_left C
    refine (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun h ↦ ?_⟩).trans_isLittleO ho
    rw [one_mul, Real.norm_of_nonneg (hlower h), Real.norm_of_nonneg (by positivity)]
    exact hupper h
  · let C : ℝ := p.toReal * (p.toReal - 1) * 2 ^ (p.toReal - 3) / p.toReal
    have hC : 0 ≤ C := by positivity
    have hupper : ∀ h : TauCeti.D1p0 volume unitIntervalOpen p,
        ‖u + h‖ ^ p.toReal / p.toReal - ‖u‖ ^ p.toReal / p.toReal -
          pLaplacianDual p hp hp_top u h ≤
          C * (‖u‖ ^ (p.toReal - 2) * ‖h‖ ^ 2 + ‖h‖ ^ p.toReal) := by
      intro h
      let hLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := h
      let uhLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u + h
      have hint_u : Integrable (fun t ↦ |uLp t| ^ p.toReal / p.toReal)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ((Lp.memLp uLp).integrable_norm_rpow hp0 hp_top).div_const p.toReal
      have hint_h : Integrable (fun t ↦ |hLp t| ^ p.toReal)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        (Lp.memLp hLp).integrable_norm_rpow hp0 hp_top
      have hint_uh : Integrable (fun t ↦ |uhLp t| ^ p.toReal / p.toReal)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ((Lp.memLp uhLp).integrable_norm_rpow hp0 hp_top).div_const p.toReal
      have hint_mix : Integrable (fun t ↦ |uLp t| ^ (p.toReal - 2) * |hLp t| ^ 2)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
        rcases eq_or_lt_of_le hp2 with hp_eq | hp_lt
        · have heq : (fun t ↦ |uLp t| ^ (p.toReal - 2) * |hLp t| ^ 2) =
              fun t ↦ |hLp t| ^ p.toReal := by
            funext t
            rw [← hp_eq, sub_self, Real.rpow_zero, one_mul]
            norm_cast
          rwa [heq]
        · let r₁ : ℝ≥0∞ := ENNReal.ofReal (p.toReal / (p.toReal - 2))
          let r₂ : ℝ≥0∞ := ENNReal.ofReal (p.toReal / 2)
          have hconj_real : (p.toReal / (p.toReal - 2)).HolderConjugate (p.toReal / 2) := by
            rw [Real.holderConjugate_iff]
            refine ⟨(one_lt_div (sub_pos.mpr hp_lt)).mpr (by linarith), ?_⟩
            field_simp
            ring
          have hr12 : r₁.HolderConjugate r₂ := hconj_real.ennrealOfReal
          have hr₁_0 : r₁ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          have hr₂_0 : r₂ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          have hr₁_toReal : r₁.toReal = p.toReal / (p.toReal - 2) :=
            ENNReal.toReal_ofReal (by positivity)
          have hr₂_toReal : r₂.toReal = p.toReal / 2 := ENNReal.toReal_ofReal (by positivity)
          have ha_mem : MemLp (fun t ↦ |uLp t| ^ (p.toReal - 2)) r₁
              (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
            have hmeas : AEStronglyMeasurable (fun t ↦ |uLp t| ^ (p.toReal - 2))
                (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
              (continuous_abs.rpow_const fun _ ↦
                Or.inr (sub_pos.mpr hp_lt).le).comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable uLp)
            rw [← integrable_norm_rpow_iff hmeas hr₁_0 ENNReal.ofReal_ne_top]
            have heq : (fun t ↦ ‖|uLp t| ^ (p.toReal - 2)‖ ^ r₁.toReal) =
                fun t ↦ ‖uLp t‖ ^ p.toReal := by
              funext t
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
                ← Real.rpow_mul (abs_nonneg _), hr₁_toReal,
                mul_div_cancel₀ _ (sub_pos.mpr hp_lt).ne', Real.norm_eq_abs]
            rw [heq]
            exact (Lp.memLp uLp).integrable_norm_rpow hp0 hp_top
          have hb_mem : MemLp (fun t ↦ |hLp t| ^ 2) r₂ (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
            have hmeas : AEStronglyMeasurable (fun t ↦ |hLp t| ^ 2)
                (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
              (continuous_abs.pow 2).comp_aestronglyMeasurable (Lp.aestronglyMeasurable hLp)
            rw [← integrable_norm_rpow_iff hmeas hr₂_0 ENNReal.ofReal_ne_top]
            have heq : (fun t ↦ ‖|hLp t| ^ 2‖ ^ r₂.toReal) = fun t ↦ ‖hLp t‖ ^ p.toReal := by
              funext t
              rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast |hLp t| 2,
                ← Real.rpow_mul (abs_nonneg _), hr₂_toReal, Real.norm_eq_abs]
              congr 1
              push_cast
              ring
            rw [heq]
            exact (Lp.memLp hLp).integrable_norm_rpow hp0 hp_top
          exact integrable_mul_of_holderTriple ha_mem hb_mem hr12
      have hint_p := integrable_pLaplaceVec_mul_d1p0 hp hp_top u h
      have hpt : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
          |uhLp t| ^ p.toReal / p.toReal ≤
            (|uLp t| ^ p.toReal / p.toReal + TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t) +
              C * (|uLp t| ^ (p.toReal - 2) * |hLp t| ^ 2 + |hLp t| ^ p.toReal) := by
        filter_upwards [Lp.coeFn_add uLp hLp] with t ht
        have huh : uhLp t = uLp t + hLp t := by
          change (uLp + hLp : Lp ℝ p _) t = uLp t + hLp t
          simpa using ht
        have hvec := TauCeti.PDE.norm_add_rpow_le_taylor_superquadratic hp2 (uLp t) (hLp t)
        have hdiv := div_le_div_of_nonneg_right hvec hp_pos.le
        simp only [Real.norm_eq_abs, RCLike.inner_apply, conj_trivial] at hdiv
        rw [← huh] at hdiv
        calc
          |uhLp t| ^ p.toReal / p.toReal
              ≤ (|uLp t| ^ p.toReal +
                    p.toReal * (hLp t * TauCeti.PDE.pLaplaceVec p.toReal (uLp t)) +
                  p.toReal * (p.toReal - 1) * 2 ^ (p.toReal - 3) *
                    (|uLp t| ^ (p.toReal - 2) * |hLp t| ^ 2 + |hLp t| ^ p.toReal)) /
                  p.toReal := hdiv
          _ = (|uLp t| ^ p.toReal / p.toReal +
                TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t) +
                C * (|uLp t| ^ (p.toReal - 2) * |hLp t| ^ 2 + |hLp t| ^ p.toReal) := by
                dsimp only [C]
                field_simp [hp_pos.ne']
      have hint_up : Integrable (fun t ↦ |uLp t| ^ p.toReal / p.toReal +
          TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        hint_u.add hint_p
      have hint_tail : Integrable (fun t ↦ C * (|uLp t| ^ (p.toReal - 2) * |hLp t| ^ 2 +
          |hLp t| ^ p.toReal)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        (hint_mix.add hint_h).const_mul C
      have hint_mono := integral_mono_ae hint_uh (hint_up.add hint_tail) hpt
      have hint_rhs :
          ∫ t in Set.Ioo (0 : ℝ) 1,
              ((|uLp t| ^ p.toReal / p.toReal +
                TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * hLp t) +
                  C * (|uLp t| ^ (p.toReal - 2) * |hLp t| ^ 2 + |hLp t| ^ p.toReal)) =
            ‖u‖ ^ p.toReal / p.toReal + pLaplacianDual p hp hp_top u h +
              C * ((∫ t in Set.Ioo (0 : ℝ) 1, |uLp t| ^ (p.toReal - 2) * |hLp t| ^ 2) +
                ‖h‖ ^ p.toReal) := by
        rw [integral_add hint_up hint_tail,
          integral_add hint_u hint_p, integral_const_mul, integral_add hint_mix hint_h,
          integral_div,
          setIntegral_abs_rpow_eq_norm_rpow hp0 hp_top uLp,
          setIntegral_abs_rpow_eq_norm_rpow hp0 hp_top hLp,
          Submodule.norm_coe, Submodule.norm_coe, ← pLaplacianDual_def]
      have huh_norm : ‖uhLp‖ = ‖u + h‖ := Submodule.norm_coe (u + h)
      dsimp only [Pi.add_apply] at hint_mono
      rw [hint_rhs, integral_div, setIntegral_abs_rpow_eq_norm_rpow hp0 hp_top uhLp, huh_norm]
        at hint_mono
      have hmix_bound : ∫ t in Set.Ioo (0 : ℝ) 1, |uLp t| ^ (p.toReal - 2) * |hLp t| ^ 2 ≤
          ‖u‖ ^ (p.toReal - 2) * ‖h‖ ^ 2 := by
        have h1 := (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt eNorm_lt_top)
          (by positivity)).mp (enorm_integral_mul_sq_rpow_le hp hp_top hp2 uLp hLp)
        rwa [toReal_eNorm, Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity),
          Submodule.norm_coe, Submodule.norm_coe] at h1
      nlinarith [mul_le_mul_of_nonneg_left hmix_bound hC]
    have ho_sq : (fun h : TauCeti.D1p0 volume unitIntervalOpen p ↦ ‖h‖ ^ 2) =o[𝓝 0]
        (fun h ↦ h) := by
      rw [isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds
        (0 : TauCeti.D1p0 volume unitIntervalOpen p) hc] with h hh
      rw [mem_ball_zero_iff] at hh
      rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    have ho_p : (fun h : TauCeti.D1p0 volume unitIntervalOpen p ↦ ‖h‖ ^ p.toReal) =o[𝓝 0]
        (fun h ↦ h) := by
      rw [isLittleO_iff]
      intro c hc
      have hsub : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
      filter_upwards [Metric.ball_mem_nhds (0 : TauCeti.D1p0 volume unitIntervalOpen p)
        (Real.rpow_pos_of_pos hc (1 / (p.toReal - 1)))] with h hh
      rw [mem_ball_zero_iff] at hh
      rw [Real.norm_of_nonneg (by positivity)]
      have hle1 : ‖h‖ ^ (p.toReal - 1) ≤ c := by
        have h1 := (Real.rpow_lt_rpow (norm_nonneg h) hh hsub).le
        have h2 : (c ^ (1 / (p.toReal - 1))) ^ (p.toReal - 1) = c := by
          rw [one_div, Real.rpow_inv_rpow hc.le hsub.ne']
        linarith
      calc
        ‖h‖ ^ p.toReal = ‖h‖ ^ (p.toReal - 1) * ‖h‖ := by
          rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
          · simp [← h0, Real.zero_rpow hp_pos.ne']
          · rw [← Real.rpow_add_one hpos.ne' (p.toReal - 1)]
            congr 1
            ring
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg h)
    have ho : (fun h : TauCeti.D1p0 volume unitIntervalOpen p ↦
        C * (‖u‖ ^ (p.toReal - 2) * ‖h‖ ^ 2 + ‖h‖ ^ p.toReal)) =o[𝓝 0] (fun h ↦ h) :=
      ((ho_sq.const_mul_left _).add ho_p).const_mul_left C
    refine (Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun h ↦ ?_⟩).trans_isLittleO ho
    rw [one_mul, Real.norm_of_nonneg (hlower h), Real.norm_of_nonneg (by positivity)]
    exact hupper h

/-- The `p`-Dirichlet energy functional `u ↦ ‖u‖ ^ p.toReal / p.toReal` is `C^1` on
`D_0^{1,p}(0, 1)` for `1 < p < ∞`, under standard Lean axioms. -/
theorem contDiff_norm_rpow_div_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ContDiff ℝ 1
      (fun u : TauCeti.D1p0 volume unitIntervalOpen p ↦ ‖u‖ ^ p.toReal / p.toReal) :=
  contDiff_one_iff_hasFDerivAt.mpr
    ⟨pLaplacianDual p hp hp_top, continuous_pLaplacianDual hp hp_top,
      hasFDerivAt_norm_rpow_div_d1p0 hp hp_top⟩

/-- Formula `fderiv ℝ (fun x ↦ ‖x‖ ^ p.toReal / p.toReal) u = pLaplacianDual p hp hp_top u`. -/
theorem fderiv_norm_rpow_div_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    fderiv ℝ (fun x : TauCeti.D1p0 volume unitIntervalOpen p ↦ ‖x‖ ^ p.toReal / p.toReal) u =
      pLaplacianDual p hp hp_top u :=
  (hasFDerivAt_norm_rpow_div_d1p0 hp hp_top u).fderiv

/-- Directional derivative of `t ↦ ‖u + t • v‖ ^ p.toReal / p.toReal` at `t = 0` equals
`pLaplacianDual p hp hp_top u v`, under standard Lean axioms. -/
theorem hasDerivAt_norm_rpow_div_add_smul_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    HasDerivAt (fun t : ℝ ↦ ‖u + t • v‖ ^ p.toReal / p.toReal)
      (pLaplacianDual p hp hp_top u v) 0 := by
  have hray : HasDerivAt (fun t : ℝ ↦ u + t • v) ((1 : ℝ) • v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hcomp := (hasFDerivAt_norm_rpow_div_d1p0 hp hp_top (u + (0 : ℝ) • v)).comp_hasDerivAt 0 hray
  simpa only [Function.comp_def, one_smul, zero_smul, add_zero] using hcomp

/-- Away from `0`, the norm on `D_0^{1,p}(0, 1)` is Gâteaux differentiable with directional
derivative `‖u‖ ^ (1 - p.toReal) * pLaplacianDual p hp hp_top u v`. -/
theorem hasDerivAt_norm_add_smul_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} (hu : u ≠ 0)
    (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    HasDerivAt (fun t : ℝ ↦ ‖u + t • v‖)
      (‖u‖ ^ (1 - p.toReal) * pLaplacianDual p hp hp_top u v) 0 := by
  have hp_gt : 1 < p.toReal := one_lt_toReal hp hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hmul : HasDerivAt (fun t : ℝ ↦ ‖u + t • v‖ ^ p.toReal)
      (p.toReal * pLaplacianDual p hp hp_top u v) 0 := by
    have h := (hasDerivAt_norm_rpow_div_add_smul_d1p0 hp hp_top u v).const_mul p.toReal
    simpa [mul_div_cancel₀ _ hp_pos.ne'] using h
  have hupow : ‖u + (0 : ℝ) • v‖ ^ p.toReal ≠ 0 := by
    simpa using (Real.rpow_pos_of_pos hu_pos p.toReal).ne'
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (1 / p.toReal))
      ((1 : ℝ) * (1 / p.toReal) * (‖u + (0 : ℝ) • v‖ ^ p.toReal) ^ (1 / p.toReal - 1))
      (‖u + (0 : ℝ) • v‖ ^ p.toReal) :=
    (hasDerivAt_id (‖u + (0 : ℝ) • v‖ ^ p.toReal)).rpow_const (Or.inl hupow)
  have hcomp := hpow.comp (0 : ℝ) hmul
  have heq : (fun y : ℝ ↦ y ^ (1 / p.toReal)) ∘ (fun t : ℝ ↦ ‖u + t • v‖ ^ p.toReal) =
      fun t : ℝ ↦ ‖u + t • v‖ := by
    funext t
    dsimp only [Function.comp_def]
    rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne']
  have hderiv_eq : (1 : ℝ) * (1 / p.toReal) * (‖u + (0 : ℝ) • v‖ ^ p.toReal) ^ (1 / p.toReal - 1) *
      (p.toReal * pLaplacianDual p hp hp_top u v) =
      ‖u‖ ^ (1 - p.toReal) * pLaplacianDual p hp hp_top u v := by
    simp only [zero_smul, add_zero]
    rw [← Real.rpow_mul hu_pos.le]
    have hexp : p.toReal * (1 / p.toReal - 1) = 1 - p.toReal := by
      field_simp [hp_pos.ne']
    rw [hexp]
    field_simp [hp_pos.ne']
  rw [heq, hderiv_eq] at hcomp
  exact hcomp

/-- For `1 < p < ∞`, `D_0^{1,p}(0, 1)` has a smooth norm (`NormedSpace.IsSmoothNorm`), under
standard Lean axioms. -/
theorem isSmoothNorm_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsSmoothNorm (TauCeti.D1p0 volume unitIntervalOpen p) := by
  rw [NormedSpace.isSmoothNorm_iff]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · intro f₁ hf₁ f₂ hf₂
    rw [TauCeti.dualitySet_zero] at hf₁ hf₂
    exact hf₁.trans hf₂.symm
  · have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [NormedSpace.dualitySet_subsingleton_iff_exists_hasDerivAt hu_norm_pos]
    exact ⟨‖u‖ ^ (1 - p.toReal) • pLaplacianDual p hp hp_top u,
      fun v ↦ hasDerivAt_norm_add_smul_d1p0 hp hp_top hu v⟩

/-- Identification of the weak `p`-Laplacian with the duality mapping `dualityMapPhi`
associated with `φ(t) = t ^ (p.toReal - 1)` on `D_0^{1,p}(0, 1)`, under standard Lean axioms. -/
theorem pLaplacianDual_eq_dualityMapPhi {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    pLaplacianDual p hp hp_top u =
      dualityMapPhi (fun t : ℝ ↦ t ^ (p.toReal - 1))
        (IsNormalizationFn.rpow_sub_one
          (by simpa using ENNReal.toReal_strict_mono hp_top hp)) u := by
  have hsmooth : NormedSpace.IsSmoothNorm (TauCeti.D1p0 volume unitIntervalOpen p) :=
    isSmoothNorm_d1p0 hp hp_top
  let φ : ℝ → ℝ := fun t ↦ t ^ (p.toReal - 1)
  have hφ : IsNormalizationFn φ := IsNormalizationFn.rpow_sub_one (one_lt_toReal hp hp_top)
  have h_sv : ∀ x : TauCeti.D1p0 volume unitIntervalOpen p, (dualitySetPhi φ x).Subsingleton :=
    (isSmoothNorm_iff_forall_dualitySetPhi_subsingleton hφ).mp hsmooth
  refine eq_dualityMapPhi_of_mem_dualitySetPhi hφ (h_sv u) ?_
  rw [mem_dualitySetPhi_iff_norm_le hφ]
  refine ⟨?_, norm_pLaplacianDual_le hp hp_top u⟩
  rw [pLaplacianDual_apply_self hp hp_top u]
  rcases eq_or_ne u 0 with rfl | hu
  · simp [hφ.map_zero, Real.zero_rpow (toReal_pos hp hp_top).ne']
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [← Real.rpow_add_one hpos.ne' (p.toReal - 1)]
    congr 1
    ring

/-- Explicit dual-pairing identity for `dualityMapPhi (· ^ (p.toReal - 1))` on `D_0^{1,p}(0, 1)`. -/
theorem dualityMapPhi_rpow_d1p0_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    dualityMapPhi (fun t : ℝ ↦ t ^ (p.toReal - 1))
        (IsNormalizationFn.rpow_sub_one
          (by simpa using ENNReal.toReal_strict_mono hp_top hp)) u v =
      pLaplacianDual p hp hp_top u v := by
  rw [← pLaplacianDual_eq_dualityMapPhi hp hp_top u]

/-- Applying `pLaplacianDual` to the inverse duality mapping cancels both operators. -/
theorem pLaplacianDual_dualityInvPhi {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (TauCeti.D1p0 volume unitIntervalOpen p)))
    [NormedSpace.IsLocallyUniformlyConvex (TauCeti.D1p0 volume unitIntervalOpen p)]
    (h_sv : ∀ x : TauCeti.D1p0 volume unitIntervalOpen p,
      (dualitySetPhi (fun t : ℝ ↦ t ^ (p.toReal - 1)) x).Subsingleton)
    (ℓ : StrongDual ℝ (TauCeti.D1p0 volume unitIntervalOpen p)) :
    pLaplacianDual p hp hp_top
      (dualityInvPhi (fun t : ℝ ↦ t ^ (p.toReal - 1))
        (IsNormalizationFn.rpow_sub_one
          (by simpa using ENNReal.toReal_strict_mono hp_top hp)) h_refl h_sv ℓ) = ℓ := by
  rw [pLaplacianDual_eq_dualityMapPhi, dualityMapPhi_dualityInvPhi]

/-- Applying the inverse duality mapping to `pLaplacianDual u` recovers `u`. -/
theorem dualityInvPhi_pLaplacianDual {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (h_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
      (TauCeti.D1p0 volume unitIntervalOpen p)))
    [NormedSpace.IsLocallyUniformlyConvex (TauCeti.D1p0 volume unitIntervalOpen p)]
    (h_sv : ∀ x : TauCeti.D1p0 volume unitIntervalOpen p,
      (dualitySetPhi (fun t : ℝ ↦ t ^ (p.toReal - 1)) x).Subsingleton)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    dualityInvPhi (fun t : ℝ ↦ t ^ (p.toReal - 1))
      (IsNormalizationFn.rpow_sub_one
        (by simpa using ENNReal.toReal_strict_mono hp_top hp)) h_refl h_sv
      (pLaplacianDual p hp hp_top u) = u := by
  rw [pLaplacianDual_eq_dualityMapPhi, dualityInvPhi_dualityMapPhi]

end ContinuityAndContDiff

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Joint non-vacuity witness at `p = 2`: exhibits norm smoothness of `D_0^{1,2}(0, 1)`, continuous
`C^1` regularity of the Dirichlet energy, identification of `pLaplacianDual` with `dualityMapPhi`,
and a nonzero element `u ∈ D_0^{1,2}(0, 1)` with `pLaplacianDual 2 ... u u > 0`. -/
theorem nonvacuity_oneDimPLaplacian :
    have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    NormedSpace.IsSmoothNorm (TauCeti.D1p0 volume unitIntervalOpen 2) ∧
      ContDiff ℝ 1
        (fun u : TauCeti.D1p0 volume unitIntervalOpen 2 ↦ ‖u‖ ^ (2 : ℝ≥0∞).toReal /
          (2 : ℝ≥0∞).toReal) ∧
      ∃ u : TauCeti.D1p0 volume unitIntervalOpen 2,
        u ≠ 0 ∧ 0 < pLaplacianDual 2 h12 h2top u u ∧
          pLaplacianDual 2 h12 h2top u =
            dualityMapPhi (fun t : ℝ ↦ t ^ ((2 : ℝ≥0∞).toReal - 1))
              (IsNormalizationFn.rpow_sub_one (by norm_num)) u := by
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨u, hu, _⟩ := exists_d1p0ValueL_ne_zero 2
  refine ⟨isSmoothNorm_d1p0 h12 h2top, contDiff_norm_rpow_div_d1p0 h12 h2top, u, hu, ?_,
    pLaplacianDual_eq_dualityMapPhi h12 h2top u⟩
  rw [pLaplacianDual_apply_self]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _

end NonVacuity

end Papers.arxiv_2505_08678
