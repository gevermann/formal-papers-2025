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
public import Papers.arxiv_2505_08678.OneDimSobolev
public import Papers.arxiv_2505_08678.OneDimPLaplacian
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Positive Part, Comparison, Symmetry, and Energetic Harnack Inequality on `D_0^{1,p}(0, 1)`

This module formalizes the order, comparison, reflection symmetry, and energetic Harnack
properties used in Section 2.2 and Section 4 of Radu Precup and Andrei Stan, *"Critical point
localization and multiplicity results in Banach spaces via Nehari manifold technique"*
(`arXiv:2505.08678`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2505.08678».d1p0PosPart`: truncation `u⁺` in `D_0^{1,p}(0, 1)`.
* `Papers.«arxiv-2505.08678».d1p0RepL_le_of_pLaplacianDual_le`,
  `Papers.«arxiv-2505.08678».d1p0RepL_nonneg_of_pLaplacianDual_eq_cIccToDualD1p0`: weak
  comparison principle and nonnegativity for the 1D `p`-Laplacian.
* `Papers.«arxiv-2505.08678».d1p0Reflect`,
  `Papers.«arxiv-2505.08678».d1p0RepL_reflect_eq_of_pLaplacianDual_eq_cIccToDualD1p0`: midpoint
  reflection `t ↦ 1 - t` on `D_0^{1,p}(0, 1)` and symmetry inheritance from symmetric `C[0, 1]`
  right-hand sides.
* `Papers.«arxiv-2505.08678».lemma_harnack`, `Papers.«arxiv-2505.08678».lemma_harnack_Ioo`:
  energetic Harnack inequality `u(t) ≥ t (1 - 2t)^{1/(p-1)} |u|_{1,p}` for nonnegative,
  midpoint-symmetric functions with `Ju ∈ C([0, 1], ℝ_+)` nondecreasing on `(0, 1/2)`.
* `Papers.«arxiv-2505.08678».tentD1p0`: explicit unit-norm tent function `t ↦ min t (1 - t)` in
  `D_0^{1,p}(0, 1)`.
* `Papers.«arxiv-2505.08678».nonvacuity_oneDimHarnack`: joint non-vacuity witness at `p = 2` via
  `u(t) = t (1 - t) / 2` solving `-u'' = 1`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2505.08678`, lines
  250–265, 697–737), including `\label{Harnack}` and `\eqref{ih}`.

-/

public section

noncomputable section

namespace Papers.arxiv_2505_08678

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Topology

/-! ### Helper lemmas for 1D `pLaplaceVec`, weak comparison, and positive part -/

section ComparisonAndPosPart

local instance instIsFiniteMeasureUnitIntervalHarnack :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private lemma one_lt_toReal_harnack {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) : 1 < p.toReal := by
  simpa using ENNReal.toReal_strict_mono hp_top hp

private lemma pLaplaceVec_real_nonneg_iff {p x : ℝ} :
    0 ≤ TauCeti.PDE.pLaplaceVec p x ↔ 0 ≤ x := by
  rw [TauCeti.PDE.pLaplaceVec_def, smul_eq_mul, Real.norm_eq_abs]
  constructor
  · intro h
    by_contra hx
    rw [not_le] at hx
    have hpow : 0 < |x| ^ (p - 2) := Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) _
    linarith [mul_neg_of_pos_of_neg hpow hx]
  · intro hx
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) hx

private lemma pLaplaceVec_real_pos_iff {p x : ℝ} :
    0 < TauCeti.PDE.pLaplaceVec p x ↔ 0 < x := by
  rw [TauCeti.PDE.pLaplaceVec_def, smul_eq_mul, Real.norm_eq_abs]
  constructor
  · intro h
    by_contra hx
    rw [not_lt] at hx
    have hle : |x| ^ (p - 2) * x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg x) _) hx
    linarith
  · intro hx
    have hpow : 0 < |x| ^ (p - 2) := Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') _
    exact mul_pos hpow hx

private lemma eq_rpow_inv_of_pLaplaceVec_eq {p x y : ℝ} (hp : 1 < p) (hy : 0 ≤ y)
    (h : TauCeti.PDE.pLaplaceVec p x = y) :
    0 ≤ x ∧ x = y ^ (1 / (p - 1)) := by
  have hx : 0 ≤ x := pLaplaceVec_real_nonneg_iff.mp (h.symm ▸ hy)
  refine ⟨hx, ?_⟩
  have hx_pow : x ^ (p - 1) = y := by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simpa [TauCeti.PDE.pLaplaceVec_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] using h
    · have hvec : TauCeti.PDE.pLaplaceVec p x = x ^ (p - 1) := by
        rw [TauCeti.PDE.pLaplaceVec_def, Real.norm_eq_abs, abs_of_pos hpos, smul_eq_mul,
          ← Real.rpow_add_one hpos.ne']
        congr 1
        ring
      rwa [hvec] at h
  rw [← hx_pow, one_div, Real.rpow_rpow_inv hx (sub_pos.mpr hp).ne']

private lemma memLp_pLaplaceVec_harnack {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    MemLp (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal
        ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t))
      (ENNReal.conjExponent p) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  have hp_gt : 1 < p.toReal := one_lt_toReal_harnack hp hp_top
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp).ne
  have hq_toReal : q.toReal = p.toReal / (p.toReal - 1) :=
    (ENNReal.HolderConjugate.toReal hp_gt (q := q)).conjugate_eq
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

private lemma integrable_pLaplaceVec_mul_harnack {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    Integrable (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal
        ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) *
      (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_pLaplaceVec_harnack hp hp_top u).integrable_mul
    (Lp.memLp (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))))

private lemma w1p0PosPart_mem {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    TauCeti.W1p.posPart hp_top
        (((w1p0EquivD1p0 p).symm u : TauCeti.W1p0 volume unitIntervalOpen p) :
          TauCeti.W1p volume unitIntervalOpen p) ∈
      TauCeti.w1p0Submodule volume unitIntervalOpen p := by
  let w : TauCeti.W1p0 volume unitIntervalOpen p := (w1p0EquivD1p0 p).symm u
  let wpos : TauCeti.W1p volume unitIntervalOpen p := TauCeti.W1p.posPart hp_top w.1
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero hp_top zero_lt_one]
  let repPos : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ max (d1p0RepL p u t) 0, (d1p0RepL p u).continuous.max continuous_const⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one wpos = repPos := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.W1p.value_posPart]
    filter_upwards [MeasureTheory.Lp.coeFn_posPart (TauCeti.W1p.value w.1),
      d1p0ValueL_ae_eq_d1p0RepL u] with t ht1 ht2
    have hval : (TauCeti.W1p.value w.1 : ℝ → ℝ) t =
        d1p0RepL p u (Set.projIcc 0 1 zero_le_one t) := by
      rw [← d1p0ValueL_apply u]
      exact ht2
    simpa [repPos, hval] using ht1
  rw [TauCeti.W1p.intervalTraceL_apply, hrep]
  have h0 : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) = 0 := Subtype.ext rfl
  have h1 : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) = 1 := Subtype.ext rfl
  exact Prod.ext
    (by simp only [repPos, ContinuousMap.coe_mk, h0, d1p0RepL_zero, max_self]; rfl)
    (by simp only [repPos, ContinuousMap.coe_mk, h1, d1p0RepL_one, max_self]; rfl)

/-- Positive part `u⁺` in `D_0^{1,p}(0, 1)` (`1 ≤ p < ∞`), constructed via
`TauCeti.W1p.posPart` and verified to have vanishing boundary traces. -/
def d1p0PosPart {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) : TauCeti.D1p0 volume unitIntervalOpen p :=
  w1p0ToD1p0 p ⟨_, w1p0PosPart_mem hp_top u⟩

/-- Underlying `W^{1,p}` element of `(w1p0EquivD1p0 p).symm (d1p0PosPart hp_top u)` equals
`TauCeti.W1p.posPart`. -/
theorem coe_w1p0EquivD1p0_symm_d1p0PosPart {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ((w1p0EquivD1p0 p).symm (d1p0PosPart hp_top u) : TauCeti.W1p volume unitIntervalOpen p) =
      TauCeti.W1p.posPart hp_top
        ((w1p0EquivD1p0 p).symm u : TauCeti.W1p volume unitIntervalOpen p) := by
  have h1 : (w1p0EquivD1p0 p).symm (d1p0PosPart hp_top u) =
      ⟨_, w1p0PosPart_mem hp_top u⟩ := by
    apply (w1p0EquivD1p0 p).injective
    rw [(w1p0EquivD1p0 p).apply_symm_apply, w1p0EquivD1p0_apply]
    rfl
  exact congrArg Subtype.val h1

/-- Pointwise evaluation of the continuous representative of `d1p0PosPart hp_top u`. -/
theorem d1p0RepL_d1p0PosPart {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) (t : Set.Icc (0 : ℝ) 1) :
    d1p0RepL p (d1p0PosPart hp_top u) t = max (d1p0RepL p u t) 0 := by
  let w : TauCeti.W1p0 volume unitIntervalOpen p := (w1p0EquivD1p0 p).symm u
  let repPos : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun s ↦ max (d1p0RepL p u s) 0, (d1p0RepL p u).continuous.max continuous_const⟩
  have hrep : d1p0RepL p (d1p0PosPart hp_top u) = repPos := by
    rw [d1p0RepL_apply, coe_w1p0EquivD1p0_symm_d1p0PosPart,
      TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.W1p.value_posPart]
    filter_upwards [MeasureTheory.Lp.coeFn_posPart (TauCeti.W1p.value w.1),
      d1p0ValueL_ae_eq_d1p0RepL u] with s hs1 hs2
    have hval : (TauCeti.W1p.value w.1 : ℝ → ℝ) s =
        d1p0RepL p u (Set.projIcc 0 1 zero_le_one s) := by
      rw [← d1p0ValueL_apply u]
      exact hs2
    simpa [repPos, hval] using hs1
  exact congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f t) hrep

/-- Nonnegativity of `d1p0RepL p (d1p0PosPart hp_top u)` on `[0, 1]`. -/
theorem d1p0RepL_d1p0PosPart_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ d1p0RepL p (d1p0PosPart hp_top u) t := by
  rw [d1p0RepL_d1p0PosPart]
  exact le_max_right _ _

/-- Weak-gradient characterization of `d1p0PosPart` almost everywhere on `(0, 1)`. -/
theorem d1p0PosPart_gradient_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ((d1p0PosPart hp_top u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
      {t : ℝ | 0 < d1p0RepL p u (Set.projIcc 0 1 zero_le_one t)}.indicator
        ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ) := by
  let w : TauCeti.W1p0 volume unitIntervalOpen p := (w1p0EquivD1p0 p).symm u
  rw [← gradient_w1p0EquivD1p0_symm (d1p0PosPart hp_top u), coe_w1p0EquivD1p0_symm_d1p0PosPart]
  have hgrad := TauCeti.W1p.gradient_posPart_ae hp_top w.1
  filter_upwards [hgrad, d1p0ValueL_ae_eq_d1p0RepL u] with t ht1 ht2
  have hval : (TauCeti.W1p.value w.1 : ℝ → ℝ) t =
      d1p0RepL p u (Set.projIcc 0 1 zero_le_one t) := by
    rw [← d1p0ValueL_apply u]
    exact ht2
  have hgu : (TauCeti.W1p.gradient w.1 : ℝ → ℝ) t =
      ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ) t := by
    rw [gradient_w1p0EquivD1p0_symm u]
  change (TauCeti.W1p.gradient (TauCeti.W1p.posPart hp_top w.1) : ℝ → ℝ) t = _
  rw [ht1]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hval, hgu]

/-- **Weak comparison principle** for the 1D `p`-Laplacian (`[ac, Lemma 1.3]`): if `Ju ≤ Jv`
when tested against every nonnegative element of `D_0^{1,p}(0, 1)`, then `u ≤ v` pointwise on
`[0, 1]`, under standard Lean axioms. -/
theorem d1p0RepL_le_of_pLaplacianDual_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u v : TauCeti.D1p0 volume unitIntervalOpen p}
    (hle : ∀ w : TauCeti.D1p0 volume unitIntervalOpen p,
      (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL p w t) →
        pLaplacianDual p hp hp_top u w ≤ pLaplacianDual p hp hp_top v w) :
    ∀ t : Set.Icc (0 : ℝ) 1, d1p0RepL p u t ≤ d1p0RepL p v t := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_harnack hp hp_top
  let w : TauCeti.D1p0 volume unitIntervalOpen p := d1p0PosPart hp_top (u - v)
  have hw_le : pLaplacianDual p hp hp_top u w - pLaplacianDual p hp hp_top v w ≤ 0 :=
    sub_nonpos.mpr (hle w (d1p0RepL_d1p0PosPart_nonneg hp_top (u - v)))
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  let vLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := v
  let wLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := w
  let uvLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u - v
  let f : ℝ → ℝ := fun t ↦
    (TauCeti.PDE.pLaplaceVec p.toReal (uLp t) - TauCeti.PDE.pLaplaceVec p.toReal (vLp t)) * wLp t
  have hf_int : Integrable f (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h1 := integrable_pLaplaceVec_mul_harnack hp hp_top u w
    have h2 := integrable_pLaplaceVec_mul_harnack hp hp_top v w
    have heq : f = (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * wLp t) -
        (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal (vLp t) * wLp t) := by
      funext t; dsimp only [f, uLp, vLp, wLp]; rw [Pi.sub_apply, sub_mul]
    exact heq ▸ h1.sub h2
  have hf_eq : ∫ t in Set.Ioo (0 : ℝ) 1, f t =
      pLaplacianDual p hp hp_top u w - pLaplacianDual p hp hp_top v w := by
    have h1 := integrable_pLaplaceVec_mul_harnack hp hp_top u w
    have h2 := integrable_pLaplaceVec_mul_harnack hp hp_top v w
    rw [pLaplacianDual_def, pLaplacianDual_def, ← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [f, sub_mul]
    rfl
  have hw_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      wLp t = {s : ℝ | 0 < d1p0RepL p (u - v) (Set.projIcc 0 1 zero_le_one s)}.indicator
        (fun s ↦ uLp s - vLp s) t := by
    filter_upwards [d1p0PosPart_gradient_ae hp_top (u - v), Lp.coeFn_sub uLp vLp] with t hwt huvt
    have hsub_t : uvLp t = uLp t - vLp t := by
      change (uLp - vLp : Lp ℝ p _) t = uLp t - vLp t
      simpa using huvt
    rw [hwt, Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> [exact hsub_t; rfl]
  have hf_nonneg : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ f t := by
    filter_upwards [hw_ae] with t hwt
    dsimp only [f]
    rw [hwt, Set.indicator_apply]
    split_ifs with ht
    · have hin := TauCeti.PDE.inner_pLaplaceVec_sub_nonneg hp_gt (uLp t) (vLp t)
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hin
    · simp
  have hf_int_le : ∫ t in Set.Ioo (0 : ℝ) 1, f t ≤ 0 := hf_eq.symm ▸ hw_le
  have hf_int_zero : ∫ t in Set.Ioo (0 : ℝ) 1, f t = 0 :=
    le_antisymm hf_int_le (integral_nonneg_of_ae hf_nonneg)
  have hf_ae_zero : f =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hf_nonneg hf_int).mp hf_int_zero
  have hwLp_ae_zero : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), wLp t = 0 := by
    filter_upwards [hf_ae_zero, hw_ae] with t hft hwt
    dsimp only [f, Pi.zero_apply] at hft
    rw [hwt, Set.indicator_apply] at hft ⊢
    split_ifs at hft ⊢ with ht
    · have hin_zero : @inner ℝ ℝ _
          (TauCeti.PDE.pLaplaceVec p.toReal (uLp t) - TauCeti.PDE.pLaplaceVec p.toReal (vLp t))
          (uLp t - vLp t) = 0 := by
        simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hft
      rw [(TauCeti.PDE.inner_pLaplaceVec_sub_eq_zero_iff hp_gt).mp hin_zero, sub_self]
    · rfl
  have hnorm_pow : ‖w‖ ^ p.toReal = 0 := by
    rw [norm_rpow_eq_intervalIntegral_d1p0 hp_top w, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hwLp_ae_zero] with t ht
    change |wLp t| ^ p.toReal = 0
    rw [ht, abs_zero, Real.zero_rpow (zero_lt_one.trans hp_gt).ne']
  have hw_zero : w = 0 := by
    have hnorm0 : ‖w‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p.toReal).ne' hnorm_pow
    exact norm_eq_zero.mp hnorm0
  intro t
  have hrep0 : d1p0RepL p w t = 0 := by
    rw [hw_zero, map_zero]
    rfl
  dsimp only [w] at hrep0
  rw [d1p0RepL_d1p0PosPart, map_sub, ContinuousMap.sub_apply] at hrep0
  have hmax : d1p0RepL p u t - d1p0RepL p v t ≤ 0 := (le_max_left _ 0).trans_eq hrep0
  linarith

/-- Nonnegativity principle: if `pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g` with
`0 ≤ g` on `[0, 1]`, then `0 ≤ d1p0RepL p u` everywhere on `[0, 1]`, under standard Lean
axioms. -/
theorem d1p0RepL_nonneg_of_pLaplacianDual_eq_cIccToDualD1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {u : TauCeti.D1p0 volume unitIntervalOpen p}
    {g : C(Set.Icc (0 : ℝ) 1, ℝ)} (hg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (hJu : pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g) :
    ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL p u t := by
  have hzero : ∀ t : Set.Icc (0 : ℝ) 1, d1p0RepL p 0 t ≤ d1p0RepL p u t := by
    refine d1p0RepL_le_of_pLaplacianDual_le hp hp_top fun w hw ↦ ?_
    rw [pLaplacianDual_zero, hJu, zero_apply, cIccToDualD1p0_apply]
    exact setIntegral_nonneg measurableSet_Ioo fun t _ ↦
      mul_nonneg (hg (Set.projIcc 0 1 zero_le_one t)) (hw (Set.projIcc 0 1 zero_le_one t))
  intro t
  simpa using hzero t

end ComparisonAndPosPart

/-! ### Reflection symmetry `t ↦ 1 - t` on `D_0^{1,p}(0, 1)` -/

section ReflectionSymmetry

local instance instIsFiniteMeasureUnitIntervalReflect :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private def negLinearIsoEquiv : ℝ ≃ₗᵢ[ℝ] ℝ where
  toFun := (-·)
  invFun := (-·)
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' c x := by simp
  norm_map' := norm_neg

private def unitIntervalReflectIso : ℝ ≃ᵃⁱ[ℝ] ℝ :=
  AffineIsometryEquiv.mk' (fun t : ℝ ↦ 1 - t) negLinearIsoEquiv 0 fun t ↦ by
    simp [negLinearIsoEquiv]
    ring

@[simp]
private lemma unitIntervalReflectIso_apply (t : ℝ) : unitIntervalReflectIso t = 1 - t :=
  rfl

private lemma unitIntervalReflectIso_symm_linear_apply (x : ℝ) :
    unitIntervalReflectIso.linearIsometryEquiv.symm x = -x :=
  rfl

private lemma unitIntervalOpen_preimage_reflect :
    (unitIntervalOpen : Set ℝ) = unitIntervalReflectIso ⁻¹' (unitIntervalOpen : Set ℝ) := by
  ext t
  simp only [coe_unitIntervalOpen, Set.mem_preimage, Set.mem_Ioo, unitIntervalReflectIso_apply]
  constructor <;> intro h <;> constructor <;> linarith

private lemma measurePreserving_sub_one_Ioo :
    MeasurePreserving (fun t : ℝ ↦ 1 - t)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume :=
    Measure.measurePreserving_sub_left volume (1 : ℝ)
  have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hres := hmp.restrict_preimage (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
  rwa [hpre] at hres

private lemma reflect_projIcc_ae :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      Set.projIcc 0 1 zero_le_one (1 - t) =
        ⟨1 - (Set.projIcc 0 1 zero_le_one t).1,
          sub_nonneg.mpr (Set.projIcc 0 1 zero_le_one t).2.2,
          sub_le_self 1 (Set.projIcc 0 1 zero_le_one t).2.1⟩ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  ext
  simp [Set.projIcc_of_mem zero_le_one h1t, Set.projIcc_of_mem zero_le_one ht_icc]

/-- Midpoint reflection `u ↦ (t ↦ u(1 - t))` as a continuous linear map on `D_0^{1,p}(0, 1)`. -/
def d1p0Reflect (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.D1p0 volume unitIntervalOpen p →L[ℝ] TauCeti.D1p0 volume unitIntervalOpen p :=
  (w1p0ToD1p0 p).comp
    { toLinearMap :=
        (((TauCeti.W1p.compAffineIsometryEquivL (p := p) unitIntervalReflectIso
              unitIntervalOpen_preimage_reflect).toLinearMap.comp
            (TauCeti.w1p0Submodule volume unitIntervalOpen p).toSubmodule.subtypeL.toLinearMap
          ).codRestrict (TauCeti.w1p0Submodule volume unitIntervalOpen p).toSubmodule
          (fun w ↦ TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule
            unitIntervalReflectIso unitIntervalOpen_preimage_reflect w.2)).comp
          (w1p0EquivD1p0 p).symm.toContinuousLinearMap.toLinearMap
      cont :=
        Continuous.subtype_mk
          ((TauCeti.W1p.compAffineIsometryEquivL (p := p) unitIntervalReflectIso
              unitIntervalOpen_preimage_reflect).continuous.comp
            (continuous_subtype_val.comp (w1p0EquivD1p0 p).symm.continuous)) _ }

private lemma w1p0EquivD1p0_symm_d1p0Reflect {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ((w1p0EquivD1p0 p).symm (d1p0Reflect p u) : TauCeti.W1p volume unitIntervalOpen p) =
      TauCeti.W1p.compAffineIsometryEquivL unitIntervalReflectIso unitIntervalOpen_preimage_reflect
        ((w1p0EquivD1p0 p).symm u : TauCeti.W1p volume unitIntervalOpen p) := by
  have heq : d1p0Reflect p u =
      w1p0ToD1p0 p ⟨_, TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule
        unitIntervalReflectIso unitIntervalOpen_preimage_reflect
        ((w1p0EquivD1p0 p).symm u).2⟩ := rfl
  rw [heq, ← w1p0EquivD1p0_apply, (w1p0EquivD1p0 p).symm_apply_apply]

/-- Almost everywhere on `(0, 1)`, the derivative of `d1p0Reflect p u` at `t` equals `-u'(1 - t)`.
-/
theorem d1p0Reflect_coe_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    ((d1p0Reflect p u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ -((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) (1 - t)) := by
  let w : TauCeti.W1p0 volume unitIntervalOpen p := (w1p0EquivD1p0 p).symm u
  let v : TauCeti.W1p0 volume unitIntervalOpen p := (w1p0EquivD1p0 p).symm (d1p0Reflect p u)
  have h1 : (d1p0Reflect p u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) =
      TauCeti.W1p.gradient v.1 := (gradient_w1p0EquivD1p0_symm (d1p0Reflect p u)).symm
  have h2 : v.1 = TauCeti.W1p.compAffineIsometryEquivL unitIntervalReflectIso
      unitIntervalOpen_preimage_reflect w.1 := w1p0EquivD1p0_symm_d1p0Reflect u
  rw [h1, h2]
  have hgrad := TauCeti.W1p.gradient_compAffineIsometryEquivL_ae unitIntervalReflectIso
    unitIntervalOpen_preimage_reflect w.1
  filter_upwards [hgrad] with t ht
  rw [ht, unitIntervalReflectIso_apply, unitIntervalReflectIso_symm_linear_apply,
    gradient_w1p0EquivD1p0_symm u]

/-- Pointwise evaluation of the continuous representative of `d1p0Reflect p u`:
`(d1p0RepL p (d1p0Reflect p u)) t = d1p0RepL p u (1 - t)`. -/
theorem d1p0RepL_d1p0Reflect {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) (t : Set.Icc (0 : ℝ) 1) :
    d1p0RepL p (d1p0Reflect p u) t =
      d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ := by
  let w : TauCeti.W1p0 volume unitIntervalOpen p := (w1p0EquivD1p0 p).symm u
  let v : TauCeti.W1p0 volume unitIntervalOpen p := (w1p0EquivD1p0 p).symm (d1p0Reflect p u)
  let repRefl : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun s ↦ d1p0RepL p u ⟨1 - s.1, sub_nonneg.mpr s.2.2, sub_le_self 1 s.2.1⟩,
      (d1p0RepL p u).continuous.comp
        ((continuous_const.sub continuous_subtype_val).subtype_mk _)⟩
  have hrep : d1p0RepL p (d1p0Reflect p u) = repRefl := by
    rw [d1p0RepL_apply]
    change TauCeti.W1p.intervalRepresentativeL zero_lt_one v.1 = repRefl
    rw [w1p0EquivD1p0_symm_d1p0Reflect u, TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hval := TauCeti.W1p.value_compAffineIsometryEquivL_ae unitIntervalReflectIso
      unitIntervalOpen_preimage_reflect w.1
    have hcomp := measurePreserving_sub_one_Ioo.quasiMeasurePreserving.ae
      (d1p0ValueL_ae_eq_d1p0RepL u)
    filter_upwards [hval, hcomp, reflect_projIcc_ae] with s hs1 hs2 hs3
    have hws : (TauCeti.W1p.value w.1 : ℝ → ℝ) (1 - s) =
        (d1p0ValueL p u : ℝ → ℝ) (1 - s) := by
      rw [d1p0ValueL_apply]
    rw [hs1, unitIntervalReflectIso_apply, hws, hs2, hs3]
    rfl
  exact congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f t) hrep

/-- `d1p0Reflect` is an involution on `D_0^{1,p}(0, 1)`. -/
theorem d1p0Reflect_d1p0Reflect {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p) :
    d1p0Reflect p (d1p0Reflect p u) = u := by
  apply d1p0RepL_injective p
  ext t
  rw [d1p0RepL_d1p0Reflect, d1p0RepL_d1p0Reflect]
  congr 1; ext; simp

/-- Symmetry of the `p`-Laplacian pairing under reflection:
`pLaplacianDual (d1p0Reflect p u) v = pLaplacianDual u (d1p0Reflect p v)`, under standard Lean
axioms. -/
theorem pLaplacianDual_d1p0Reflect {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u v : TauCeti.D1p0 volume unitIntervalOpen p) :
    pLaplacianDual p hp hp_top (d1p0Reflect p u) v =
      pLaplacianDual p hp hp_top u (d1p0Reflect p v) := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  let vLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := v
  let urLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := d1p0Reflect p u
  let vrLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := d1p0Reflect p v
  have hv_ae : (vLp : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ -(vrLp (1 - t)) := by
    have h := d1p0Reflect_coe_ae (d1p0Reflect p v)
    rwa [d1p0Reflect_d1p0Reflect] at h
  have h1 : pLaplacianDual p hp hp_top (d1p0Reflect p u) v =
      ∫ t in (0 : ℝ)..1, TauCeti.PDE.pLaplaceVec p.toReal (uLp (1 - t)) * vrLp (1 - t) := by
    rw [pLaplacianDual_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [d1p0Reflect_coe_ae u, hv_ae] with t hut hvt
    change TauCeti.PDE.pLaplaceVec p.toReal (urLp t) * vLp t =
      TauCeti.PDE.pLaplaceVec p.toReal (uLp (1 - t)) * vrLp (1 - t)
    rw [hut, hvt, TauCeti.PDE.pLaplaceVec_neg, neg_mul_neg]
  have h2 : pLaplacianDual p hp hp_top u (d1p0Reflect p v) =
      ∫ t in (0 : ℝ)..1, TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * vrLp t := by
    rw [pLaplacianDual_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [h1, h2]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ TauCeti.PDE.pLaplaceVec p.toReal (uLp t) * vrLp t) (1 : ℝ) (a := 0) (b := 1)

/-- Symmetry of the `C[0, 1]` dual pairing under reflection when `g(1 - t) = g(t)`. -/
theorem cIccToDualD1p0_d1p0Reflect {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hg_symm : ∀ t : Set.Icc (0 : ℝ) 1,
      g ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = g t)
    (v : TauCeti.D1p0 volume unitIntervalOpen p) :
    cIccToDualD1p0 p g (d1p0Reflect p v) = cIccToDualD1p0 p g v := by
  rw [cIccToDualD1p0_apply_eq_intervalIntegral, cIccToDualD1p0_apply_eq_intervalIntegral]
  let F : ℝ → ℝ := fun t ↦
    g (Set.projIcc 0 1 zero_le_one t) * d1p0RepL p v (Set.projIcc 0 1 zero_le_one t)
  have h1 : ∫ t in (0 : ℝ)..1,
      g (Set.projIcc 0 1 zero_le_one t) *
        d1p0RepL p (d1p0Reflect p v) (Set.projIcc 0 1 zero_le_one t) =
      ∫ t in (0 : ℝ)..1, F (1 - t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [reflect_projIcc_ae] with t ht_proj
    have hsub : (⟨1 - (Set.projIcc 0 1 zero_le_one t).1,
        sub_nonneg.mpr (Set.projIcc 0 1 zero_le_one t).2.2,
        sub_le_self 1 (Set.projIcc 0 1 zero_le_one t).2.1⟩ : Set.Icc (0 : ℝ) 1) =
        Set.projIcc 0 1 zero_le_one (1 - t) := ht_proj.symm
    have hg_eq : g (Set.projIcc 0 1 zero_le_one t) =
        g (Set.projIcc 0 1 zero_le_one (1 - t)) := by
      rw [← hg_symm (Set.projIcc 0 1 zero_le_one t), hsub]
    dsimp only [F]
    rw [d1p0RepL_d1p0Reflect, hsub, ← hg_eq]
  rw [h1]
  simpa [F] using intervalIntegral.integral_comp_sub_left F (1 : ℝ) (a := 0) (b := 1)

/-- If `pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g` with symmetric `g`, then
`d1p0Reflect p u = u`, under standard Lean axioms. -/
theorem d1p0Reflect_eq_of_pLaplacianDual_eq_cIccToDualD1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {u : TauCeti.D1p0 volume unitIntervalOpen p}
    {g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hg_symm : ∀ t : Set.Icc (0 : ℝ) 1,
      g ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = g t)
    (hJu : pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g) :
    d1p0Reflect p u = u := by
  have : UniformConvexSpace (TauCeti.D1p0 volume unitIntervalOpen p) :=
    uniformConvexSpace_d1p0 hp hp_top
  have hdual : pLaplacianDual p hp hp_top (d1p0Reflect p u) = pLaplacianDual p hp hp_top u := by
    ext v
    rw [pLaplacianDual_d1p0Reflect, hJu, cIccToDualD1p0_d1p0Reflect hg_symm]
  have hphi : IsNormalizationFn (fun t : ℝ ↦ t ^ (p.toReal - 1)) :=
    IsNormalizationFn.rpow_sub_one (one_lt_toReal_harnack hp hp_top)
  rw [pLaplacianDual_eq_dualityMapPhi hp hp_top, pLaplacianDual_eq_dualityMapPhi hp hp_top] at hdual
  exact dualityMapPhi_injective hphi hdual

/-- Pointwise symmetry `u(1 - t) = u(t)` when `pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g`
for symmetric `g`, under standard Lean axioms. -/
theorem d1p0RepL_reflect_eq_of_pLaplacianDual_eq_cIccToDualD1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {u : TauCeti.D1p0 volume unitIntervalOpen p}
    {g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hg_symm : ∀ t : Set.Icc (0 : ℝ) 1,
      g ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = g t)
    (hJu : pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g) (t : Set.Icc (0 : ℝ) 1) :
    d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p u t := by
  have href := congrArg (fun x ↦ d1p0RepL p x t)
    (d1p0Reflect_eq_of_pLaplacianDual_eq_cIccToDualD1p0 hp hp_top hg_symm hJu)
  rwa [d1p0RepL_d1p0Reflect] at href

end ReflectionSymmetry

/-! ### Weak ODE, monotonicity on `[0, 1/2]`, and the energetic Harnack inequality -/

section HarnackInequality

local instance instIsFiniteMeasureUnitIntervalHarnackIneq :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private lemma gradient_real_eq_lineDeriv_one (φ : ℝ → ℝ) (t : ℝ) :
    gradient φ t = lineDeriv ℝ φ t 1 := by
  have h : @inner ℝ ℝ _ (gradient φ t) 1 = lineDeriv ℝ φ t 1 := by
    rw [gradient, InnerProductSpace.toDual_symm_apply, TauCeti.lineDeriv_one,
      fderiv_apply_one_eq_deriv]
  simpa using h

/-- If `pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g`, then `pLaplaceVec p ∘ u'` has weak
derivative `-g` on `(0, 1)`, under standard Lean axioms. -/
theorem hasWeakLineDerivOn_pLaplaceVec {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : TauCeti.D1p0 volume unitIntervalOpen p} {g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hJu : pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g) :
    TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
      (fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal
        ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t))
      (fun t ↦ -(g (Set.projIcc 0 1 zero_le_one t))) 1 := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  let F : ℝ → ℝ := fun t ↦ TauCeti.PDE.pLaplaceVec p.toReal (uLp t)
  let G : ℝ → ℝ := fun t ↦ -(g (Set.projIcc 0 1 zero_le_one t))
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  have hF_mem := memLp_pLaplaceVec_harnack hp hp_top u
  have hq_ge : 1 ≤ ENNReal.conjExponent p :=
    (ENNReal.HolderConjugate.conjExponent (Fact.out : 1 ≤ p)).symm.one_le
  have hF_int : IntegrableOn F (unitIntervalOpen : Set ℝ) volume := hF_mem.integrable hq_ge
  have hG_cont : Continuous G := continuous_neg.comp (g.continuous.comp continuous_projIcc)
  have hG_int : IntegrableOn G (Set.Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.mono_set hG_cont.continuousOn.integrableOn_Icc Set.Ioo_subset_Icc_self
  refine ⟨inferInstance, hF_int.locallyIntegrableOn, hG_int.locallyIntegrableOn, fun φ ↦ ?_⟩
  let v : TauCeti.D1p0 volume unitIntervalOpen p :=
    TauCeti.D1p0.ofTestFunctionₗ volume unitIntervalOpen p φ
  have hv_grad : (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 := by
    rw [TauCeti.D1p0.coe_ofTestFunctionₗ]
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := unitIntervalOpen) p φ] with t ht
    rw [ht, gradient_real_eq_lineDeriv_one]
  have hlhs : ∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • F t = pLaplacianDual p hp hp_top u v := by
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (1 : ℝ),
      pLaplacianDual_def]
    refine integral_congr_ae ?_
    filter_upwards [hv_grad] with t ht
    change lineDeriv ℝ (φ : ℝ → ℝ) t 1 * F t =
      F t * (v : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t
    rw [ht, mul_comm]
  have hrhs : -∫ t, (φ : ℝ → ℝ) t • G t = cIccToDualD1p0 p g v := by
    rw [← TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (Ω := unitIntervalOpen) φ,
      cIccToDualD1p0_apply, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hproj : (Set.projIcc 0 1 zero_le_one t).1 = t := by
      simp [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht)]
    have hrep : d1p0RepL p v (Set.projIcc 0 1 zero_le_one t) = φ t := by
      rw [d1p0RepL_ofTestFunctionₗ, hproj]
    dsimp only [G]
    rw [smul_eq_mul, hrep]
    ring
  rw [hlhs, hrhs, hJu]

private lemma false_of_integral_eq_zero_of_ae_pos_Ioo {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hint : IntegrableOn h (Set.Ioo a b) volume)
    (hpos : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), 0 < h t)
    (hzero : ∫ t in a..b, h t = 0) : False := by
  have hint_pos : 0 < ∫ t in Set.Ioo a b, h t := by
    by_contra hle
    rw [not_lt] at hle
    have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), 0 ≤ h t := hpos.mono fun _ ht ↦ ht.le
    have h0 : ∫ t in Set.Ioo a b, h t = 0 := le_antisymm hle (integral_nonneg_of_ae hnn)
    have hae0 : h =ᵐ[volume.restrict (Set.Ioo a b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0
    have hfalse : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), False := by
      filter_upwards [hae0, hpos] with t ht0 htpos
      change h t = 0 at ht0
      linarith
    have hvol0 : volume (Set.Ioo a b) = 0 := by
      simpa [Measure.restrict_apply'] using ae_iff.mp hfalse
    have hvol_pos : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact hvol_pos.ne' hvol0
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le] at hint_pos
  linarith

private lemma ae_pLaplaceVec_eq_integral_half {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {u : TauCeti.D1p0 volume unitIntervalOpen p}
    (hu_symm : ∀ t : Set.Icc (0 : ℝ) 1,
      d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p u t)
    {g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hJu : pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      TauCeti.PDE.pLaplaceVec p.toReal
          ((u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) =
        ∫ s in t..(1 / 2 : ℝ), g (Set.projIcc 0 1 zero_le_one s) := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  have hweak := hasWeakLineDerivOn_pLaplaceVec hp hp_top hJu
  obtain ⟨c, hc⟩ := hweak.exists_ae_eq_add_intervalIntegral (t₀ := (1 / 2 : ℝ)) (by norm_num)
  have hc_eq : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      TauCeti.PDE.pLaplaceVec p.toReal (uLp t) =
        c + ∫ s in (1 / 2 : ℝ)..t, -(g (Set.projIcc 0 1 zero_le_one s)) := hc
  have hG_cont : Continuous (fun s : ℝ ↦ g (Set.projIcc 0 1 zero_le_one s)) :=
    g.continuous.comp continuous_projIcc
  let flux : ℝ → ℝ := fun t ↦ c - ∫ s in (1 / 2 : ℝ)..t, g (Set.projIcc 0 1 zero_le_one s)
  have hflux_cont : Continuous flux := continuous_const.sub
    (intervalIntegral.continuous_primitive (fun a b ↦ hG_cont.intervalIntegrable a b) (1 / 2 : ℝ))
  have hc_zero : c = 0 := by
    by_contra hne
    let σ : ℝ := if c < 0 then -1 else 1
    have hσ_pos : 0 < σ * c := by
      dsimp only [σ]
      split_ifs with hlt
      · linarith
      · have : 0 < c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
        linarith
    have hmid_val : σ * flux (1 / 2) = σ * c := by simp [flux]
    have hmid_pos : 0 < σ * flux (1 / 2) := by rw [hmid_val]; exact hσ_pos
    have hcont_sf : Continuous (fun t ↦ σ * flux t) := continuous_const.mul hflux_cont
    have hnhds := hcont_sf.continuousAt.eventually (Ioi_mem_nhds hmid_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
    let ε : ℝ := min (1 / 4) (δ / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    let a : ℝ := 1 / 2 - ε
    let b : ℝ := 1 / 2 + ε
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hb_lt : b < 1 := by dsimp only [b]; linarith
    have hab : a < b := by dsimp only [a, b]; linarith
    have hu_diff : ∫ s in a..b, σ * uLp s = 0 := by
      let a_icc : Set.Icc (0 : ℝ) 1 := ⟨a, ha_pos.le, by dsimp only [a]; linarith⟩
      let b_icc : Set.Icc (0 : ℝ) 1 := ⟨b, by dsimp only [b]; linarith, hb_lt.le⟩
      have hba : (⟨1 - a_icc.1, sub_nonneg.mpr a_icc.2.2, sub_le_self 1 a_icc.2.1⟩ :
          Set.Icc (0 : ℝ) 1) = b_icc := by ext; dsimp only [a_icc, b_icc, a, b]; ring
      rw [intervalIntegral.integral_const_mul, integral_coe_eq_d1p0RepL_sub u a_icc b_icc,
        ← hu_symm a_icc, hba, sub_self, mul_zero]
    have hsub_oo : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo ha_pos.le hb_lt.le
    have hpos_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), 0 < σ * uLp t := by
      have hres := ae_restrict_of_ae_restrict_of_subset hsub_oo hc_eq
      filter_upwards [hres, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      have hdist : dist t (1 / 2 : ℝ) < δ := by
        rw [Real.dist_eq, abs_lt]
        have hε_le : ε ≤ δ / 2 := min_le_right _ _
        have ha_lt : a < t := hmem.1
        have ht_lt : t < b := hmem.2
        dsimp only [a, b] at ha_lt ht_lt
        constructor <;> linarith
      have hval_pos : 0 < σ * flux t := hδ hdist
      have hvec_eq : TauCeti.PDE.pLaplaceVec p.toReal (uLp t) = flux t := by
        rw [ht, intervalIntegral.integral_neg, ← sub_eq_add_neg]
      have hvec_smul : TauCeti.PDE.pLaplaceVec p.toReal (σ * uLp t) = σ * flux t := by
        dsimp only [σ]
        split_ifs
        · simp [TauCeti.PDE.pLaplaceVec_neg, hvec_eq]
        · simp [hvec_eq]
      exact pLaplaceVec_real_pos_iff.mp (hvec_smul.symm ▸ hval_pos)
    have hint_uLp : IntegrableOn (fun t ↦ σ * uLp t) (Set.Ioo a b) volume :=
      (IntegrableOn.mono_set ((MeasureTheory.Lp.memLp uLp).integrable Fact.out) hsub_oo).const_mul σ
    exact false_of_integral_eq_zero_of_ae_pos_Ioo hab hint_uLp hpos_ae hu_diff
  filter_upwards [hc_eq] with t ht
  rw [ht, hc_zero, zero_add, intervalIntegral.integral_neg, intervalIntegral.integral_symm, neg_neg]

/-- Monotonicity on `[0, 1/2]` of the continuous representative when
`pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g` with `0 ≤ g` and `u` midpoint-symmetric,
under standard Lean axioms. -/
theorem d1p0RepL_monoOn_half_of_pLaplacianDual_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) {u : TauCeti.D1p0 volume unitIntervalOpen p}
    (hu_symm : ∀ t : Set.Icc (0 : ℝ) 1,
      d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p u t)
    {g : C(Set.Icc (0 : ℝ) 1, ℝ)} (hg_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (hJu : pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g)
    {s t : Set.Icc (0 : ℝ) 1} (ht_half : t.1 ≤ 1 / 2) (hst : s ≤ t) :
    d1p0RepL p u s ≤ d1p0RepL p u t := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  have hae := ae_pLaplaceVec_eq_integral_half hp hp_top hu_symm hJu
  have hsub_oo : Set.Ioo s.1 t.1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo s.2.1 (ht_half.trans (by norm_num))
  have hres := ae_restrict_of_ae_restrict_of_subset hsub_oo hae
  have hnonneg_ae : ∀ᵐ r ∂volume.restrict (Set.Ioo s.1 t.1), 0 ≤ uLp r := by
    filter_upwards [hres, ae_restrict_mem measurableSet_Ioo] with r hr hmem
    have hflux_nonneg : 0 ≤ ∫ y in r..(1 / 2 : ℝ), g (Set.projIcc 0 1 zero_le_one y) :=
      intervalIntegral.integral_nonneg (hmem.2.le.trans ht_half) fun y _ ↦ hg_nonneg _
    rw [← hr] at hflux_nonneg
    exact pLaplaceVec_real_nonneg_iff.mp hflux_nonneg
  have hdiff : 0 ≤ d1p0RepL p u t - d1p0RepL p u s := by
    rw [← integral_coe_eq_d1p0RepL_sub u s t, intervalIntegral.integral_of_le hst,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact integral_nonneg_of_ae hnonneg_ae
  linarith

private lemma intervalIntegrable_rpow_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (u : TauCeti.D1p0 volume unitIntervalOpen p)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable
      (fun t ↦ |(u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t| ^ p.toReal)
      volume a b := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  have hint : IntegrableOn (fun t ↦ |uLp t| ^ p.toReal) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [IntegrableOn, ← coe_unitIntervalOpen]
    simpa only [Real.norm_eq_abs] using
      (Lp.memLp uLp).integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact IntegrableOn.mono_set (IntegrableOn.congr_set_ae hint MeasureTheory.Ioo_ae_eq_Ioc.symm)
    (Set.Ioc_subset_Ioc ha hb)

private lemma intervalIntegrable_coe_d1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.D1p0 volume unitIntervalOpen p)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable
      (fun t ↦ (u : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) t) volume a b := by
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  have hint : IntegrableOn (fun t ↦ uLp t) (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp uLp).integrable Fact.out
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact IntegrableOn.mono_set (IntegrableOn.congr_set_ae hint MeasureTheory.Ioo_ae_eq_Ioc.symm)
    (Set.Ioc_subset_Ioc ha hb)

/-- **Energetic Harnack inequality** (`\label{Harnack}`, `\eqref{ih}`): for `1 < p < ∞`, if
`u ∈ D_0^{1,p}(0, 1)` satisfies `u ≥ 0`, `u(1 - t) = u(t)`, and
`pLaplacianDual p u = cIccToDualD1p0 p g` with `g ∈ C([0, 1], ℝ_+)` nondecreasing on `(0, 1/2)`,
then `u(t) ≥ t (1 - 2t)^{1/(p-1)} |u|_{1,p}` for all `t ∈ [0, 1/2]`, under standard Lean axioms. -/
theorem lemma_harnack {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : TauCeti.D1p0 volume unitIntervalOpen p}
    (hu_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL p u t)
    (hu_symm : ∀ t : Set.Icc (0 : ℝ) 1,
      d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p u t)
    {g : C(Set.Icc (0 : ℝ) 1, ℝ)} (hg_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (hg_mono : ∀ s t : Set.Icc (0 : ℝ) 1,
      s.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → t.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → s ≤ t → g s ≤ g t)
    (hJu : pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g) :
    ∀ t : Set.Icc (0 : ℝ) 1, t.1 ≤ 1 / 2 →
      t.1 * (1 - 2 * t.1) ^ (1 / (p.toReal - 1)) * ‖u‖ ≤ d1p0RepL p u t := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_harnack hp hp_top
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  have hpm1_pos : 0 < p.toReal - 1 := sub_pos.mpr hp_gt
  let uLp : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ)) := u
  let hFlux : ℝ → ℝ := fun t ↦ ∫ s in t..(1 / 2 : ℝ), g (Set.projIcc 0 1 zero_le_one s)
  have hG_cont : Continuous (fun s : ℝ ↦ g (Set.projIcc 0 1 zero_le_one s)) :=
    g.continuous.comp continuous_projIcc
  have hae := ae_pLaplaceVec_eq_integral_half hp hp_top hu_symm hJu
  have hFlux_nonneg : ∀ t : ℝ, t ≤ 1 / 2 → 0 ≤ hFlux t := fun t ht ↦
    intervalIntegral.integral_nonneg ht fun y _ ↦ hg_nonneg _
  have hFlux_antitone : ∀ s t : ℝ, s ≤ t → t ≤ 1 / 2 → hFlux t ≤ hFlux s := by
    intro s t hst _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable s t (μ := volume))
      (hG_cont.intervalIntegrable t (1 / 2) (μ := volume))
    have hst_nn : 0 ≤ ∫ r in s..t, g (Set.projIcc 0 1 zero_le_one r) :=
      intervalIntegral.integral_nonneg hst fun y _ ↦ hg_nonneg _
    change (∫ r in s..t, g (Set.projIcc 0 1 zero_le_one r)) + hFlux t = hFlux s at hsplit
    linarith
  have h0_le : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)),
      0 ≤ uLp t ∧ uLp t = (hFlux t) ^ (1 / (p.toReal - 1)) := by
    have hres := ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 1)) hae
    filter_upwards [hres, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact eq_rpow_inv_of_pLaplaceVec_eq hp_gt (hFlux_nonneg t hmem.2.le) ht
  have hrefl_u : d1p0Reflect p u = u := by
    apply d1p0RepL_injective p; ext t; rw [d1p0RepL_d1p0Reflect, hu_symm t]
  have hnorm_half : ‖u‖ ^ p.toReal = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |uLp t| ^ p.toReal := by
    have hint0 := intervalIntegrable_rpow_of_memLp hp hp_top u (a := 0) (b := 1 / 2)
      le_rfl (by norm_num) (by norm_num)
    have hint1 := intervalIntegrable_rpow_of_memLp hp hp_top u (a := 1 / 2) (b := 1)
      (by norm_num) (by norm_num) le_rfl
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint0 hint1
    have hhalf1 : ∫ t in (1 / 2 : ℝ)..1, |uLp t| ^ p.toReal =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |uLp t| ^ p.toReal := by
      have hcoe := d1p0Reflect_coe_ae u
      rw [hrefl_u] at hcoe
      have hres := ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)) hcoe
      have heq_int : ∫ t in (1 / 2 : ℝ)..1, |uLp t| ^ p.toReal =
          ∫ t in (1 / 2 : ℝ)..1, |uLp (1 - t)| ^ p.toReal := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hres] with t ht
        rw [ht, abs_neg]
      rw [heq_int]
      have hc := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ ↦ |uLp s| ^ p.toReal) (1 : ℝ) (a := (1 / 2 : ℝ)) (b := (1 : ℝ))
      norm_num at hc
      exact hc
    rw [norm_rpow_eq_intervalIntegral_d1p0 hp_top u, ← hsplit, hhalf1]; ring
  let H₀ : ℝ := hFlux 0
  have hH₀_nonneg : 0 ≤ H₀ := hFlux_nonneg 0 (by norm_num)
  have hnorm_le_H₀ : ‖u‖ ^ (p.toReal - 1) ≤ H₀ := by
    have hpow_le : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |uLp t| ^ p.toReal ≤
        (1 / 2 : ℝ) * H₀ ^ (p.toReal / (p.toReal - 1)) := by
      rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hmono : ∫ t in Set.Ioo (0 : ℝ) (1 / 2), |uLp t| ^ p.toReal ≤
          ∫ _ in Set.Ioo (0 : ℝ) (1 / 2), H₀ ^ (p.toReal / (p.toReal - 1)) := by
        refine integral_mono_ae ?_ (integrableOn_const (by simp)) ?_
        · exact IntegrableOn.mono_set
            ((Lp.memLp uLp).integrable_norm_rpow (zero_lt_one.trans hp).ne' hp_top)
            (Set.Ioo_subset_Ioo_right (by norm_num))
        · filter_upwards [h0_le, ae_restrict_mem measurableSet_Ioo] with t ⟨hu0, hueq⟩ hmem
          have hFt_nonneg : 0 ≤ hFlux t := hFlux_nonneg t hmem.2.le
          have hFt_le : hFlux t ≤ H₀ := hFlux_antitone 0 t hmem.1.le hmem.2.le
          rw [abs_of_nonneg hu0, hueq, ← Real.rpow_mul hFt_nonneg]
          have hexp : 1 / (p.toReal - 1) * p.toReal = p.toReal / (p.toReal - 1) := by ring
          rw [hexp]
          exact Real.rpow_le_rpow hFt_nonneg hFt_le (by positivity)
      have hconst : ∫ _ in Set.Ioo (0 : ℝ) (1 / 2), H₀ ^ (p.toReal / (p.toReal - 1)) =
          (1 / 2 : ℝ) * H₀ ^ (p.toReal / (p.toReal - 1)) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]; simp
      exact hmono.trans_eq hconst
    have hnorm_p_le : ‖u‖ ^ p.toReal ≤ H₀ ^ (p.toReal / (p.toReal - 1)) := by
      rw [hnorm_half]; linarith
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg u) _) hnorm_p_le
      (by positivity : 0 ≤ (p.toReal - 1) / p.toReal)
    have hlhs : (‖u‖ ^ p.toReal) ^ ((p.toReal - 1) / p.toReal) = ‖u‖ ^ (p.toReal - 1) := by
      rw [← Real.rpow_mul (norm_nonneg u), mul_div_cancel₀ _ hp_pos.ne']
    have hrhs : (H₀ ^ (p.toReal / (p.toReal - 1))) ^ ((p.toReal - 1) / p.toReal) = H₀ := by
      rw [← Real.rpow_mul hH₀_nonneg]
      have hexp : p.toReal / (p.toReal - 1) * ((p.toReal - 1) / p.toReal) = 1 := by
        field_simp [hp_pos.ne', hpm1_pos.ne']
      rw [hexp, Real.rpow_one]
    rwa [hlhs, hrhs] at hrpow
  have hFlux_lower : ∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) (1 / 2) → (1 - 2 * s) * H₀ ≤ hFlux s := by
    intro s hs
    let s_icc : Set.Icc (0 : ℝ) 1 := ⟨s, hs.1.le, hs.2.le.trans (by norm_num)⟩
    have hleft : ∫ r in (0 : ℝ)..s, g (Set.projIcc 0 1 zero_le_one r) ≤ s * g s_icc := by
      rw [intervalIntegral.integral_of_le hs.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hmono : ∫ r in Set.Ioo (0 : ℝ) s, g (Set.projIcc 0 1 zero_le_one r) ≤
          ∫ _ in Set.Ioo (0 : ℝ) s, g s_icc := by
        refine integral_mono_ae ?_ (integrableOn_const (by simp)) ?_
        · exact IntegrableOn.mono_set hG_cont.continuousOn.integrableOn_Icc
            ((Set.Ioo_subset_Ioo_right (hs.2.le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans
              Set.Ioo_subset_Icc_self)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hr_oo : r ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hr.1, hr.2.trans hs.2⟩
          have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans s_icc.2.2⟩
          have hproj : Set.projIcc 0 1 zero_le_one r = ⟨r, hr_icc⟩ := by
            ext; simp [Set.projIcc_of_mem zero_le_one hr_icc]
          rw [hproj]
          exact hg_mono ⟨r, hr_icc⟩ s_icc hr_oo hs hr.2.le
      have hconst : ∫ _ in Set.Ioo (0 : ℝ) s, g s_icc = s * g s_icc := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hs.1.le]
      exact hmono.trans_eq hconst
    have hright : (1 / 2 - s) * g s_icc ≤ hFlux s := by
      dsimp only [hFlux]
      rw [intervalIntegral.integral_of_le hs.2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hmono : ∫ _ in Set.Ioo s (1 / 2), g s_icc ≤
          ∫ r in Set.Ioo s (1 / 2), g (Set.projIcc 0 1 zero_le_one r) := by
        refine integral_mono_ae (integrableOn_const (by simp)) ?_ ?_
        · exact IntegrableOn.mono_set hG_cont.continuousOn.integrableOn_Icc
            ((Set.Ioo_subset_Ioo hs.1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
              Set.Ioo_subset_Icc_self)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
          have hr_oo : r ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hs.1.trans hr.1, hr.2⟩
          have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨(hs.1.trans hr.1).le, hr.2.le.trans (by norm_num)⟩
          have hproj : Set.projIcc 0 1 zero_le_one r = ⟨r, hr_icc⟩ := by
            ext; simp [Set.projIcc_of_mem zero_le_one hr_icc]
          rw [hproj]
          exact hg_mono s_icc ⟨r, hr_icc⟩ hs hr_oo hr.1.le
      have hconst : ∫ _ in Set.Ioo s (1 / 2), g s_icc = (1 / 2 - s) * g s_icc := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2.le)]
      exact hconst.symm.trans_le hmono
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable 0 s (μ := volume))
      (hG_cont.intervalIntegrable s (1 / 2) (μ := volume))
    change (∫ r in (0 : ℝ)..s, g (Set.projIcc 0 1 zero_le_one r)) + hFlux s = H₀ at hsplit
    nlinarith [hs.1, sub_pos.mpr hs.2]
  intro t ht_half
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · have h_lhs : t.1 * (1 - 2 * t.1) ^ (1 / (p.toReal - 1)) * ‖u‖ = 0 := by simp [← ht0]
    rw [h_lhs]; exact hu_nonneg t
  · rcases eq_or_lt_of_le ht_half with ht_half_eq | ht_lt_half
    · have h_lhs : t.1 * (1 - 2 * t.1) ^ (1 / (p.toReal - 1)) * ‖u‖ = 0 := by
        have hzero : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
        rw [ht_half_eq, hzero, Real.zero_rpow (one_div_pos.mpr hpm1_pos).ne', mul_zero, zero_mul]
      rw [h_lhs]; exact hu_nonneg t
    · have ht_12 : 0 ≤ 1 - 2 * t.1 := by linarith
      have hconst_le : ∫ _ in (0 : ℝ)..t.1, (1 - 2 * t.1) ^ (1 / (p.toReal - 1)) * ‖u‖ ≤
          ∫ s in (0 : ℝ)..t.1, uLp s := by
        rw [intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine integral_mono_ae (integrableOn_const (by simp))
          (IntegrableOn.mono_set ((Lp.memLp uLp).integrable Fact.out)
            (Set.Ioo_subset_Ioo_right t.2.2)) ?_
        have hres := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht_half) h0_le
        filter_upwards [hres, ae_restrict_mem measurableSet_Ioo] with s ⟨_, hseq⟩ hs_mem
        have hs_oo : s ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hs_mem.1, hs_mem.2.trans ht_lt_half⟩
        have hlin : (1 - 2 * t.1) * ‖u‖ ^ (p.toReal - 1) ≤ hFlux s := calc
          (1 - 2 * t.1) * ‖u‖ ^ (p.toReal - 1)
              ≤ (1 - 2 * t.1) * H₀ := mul_le_mul_of_nonneg_left hnorm_le_H₀ ht_12
          _ ≤ (1 - 2 * s) * H₀ := mul_le_mul_of_nonneg_right (by linarith [hs_mem.2]) hH₀_nonneg
          _ ≤ hFlux s := hFlux_lower s hs_oo
        have hrpow := Real.rpow_le_rpow (mul_nonneg ht_12 (Real.rpow_nonneg (norm_nonneg u) _))
          hlin (by positivity : 0 ≤ 1 / (p.toReal - 1))
        rw [Real.mul_rpow ht_12 (Real.rpow_nonneg (norm_nonneg u) _),
          ← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hpm1_pos.ne', Real.rpow_one]
          at hrpow
        exact hrpow.trans_eq hseq.symm
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        integral_coe_zero_eq_d1p0RepL u t] at hconst_le
      linarith

/-- **Energetic Harnack inequality on `(0, 1/2)`** (`\label{Harnack}`, `\eqref{ih}`): literal
formulation of Lemma 3.1 from `[lpv]` with nonnegativity and symmetry hypotheses assumed on
`(0, 1/2)`, under standard Lean axioms. -/
theorem lemma_harnack_Ioo {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : TauCeti.D1p0 volume unitIntervalOpen p}
    (hu_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, t.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → 0 ≤ d1p0RepL p u t)
    (hu_symm : ∀ t : Set.Icc (0 : ℝ) 1,
      t.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        d1p0RepL p u t =
          d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩)
    {g : C(Set.Icc (0 : ℝ) 1, ℝ)} (hg_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ g t)
    (hg_mono : ∀ s t : Set.Icc (0 : ℝ) 1,
      s.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → t.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → s ≤ t → g s ≤ g t)
    (hJu : pLaplacianDual p hp hp_top u = cIccToDualD1p0 p g) :
    ∀ t : Set.Icc (0 : ℝ) 1, t.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      t.1 * (1 - 2 * t.1) ^ (1 / (p.toReal - 1)) * ‖u‖ ≤ d1p0RepL p u t := by
  have hu_symm_all : ∀ t : Set.Icc (0 : ℝ) 1,
      d1p0RepL p u ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ = d1p0RepL p u t := by
    intro t
    rcases lt_trichotomy t.1 (1 / 2 : ℝ) with hlt | heq | hgt
    · rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
      · have h0 : t = 0 := Subtype.ext ht0.symm
        have h1 : (⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ :
            Set.Icc (0 : ℝ) 1) = 1 := Subtype.ext (by simp [← ht0])
        rw [h1, h0, d1p0RepL_zero, d1p0RepL_one]
      · exact (hu_symm t ⟨ht_pos, hlt⟩).symm
    · have hhalf : (⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ :
          Set.Icc (0 : ℝ) 1) = t := Subtype.ext (by linarith)
      rw [hhalf]
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt1
      · have h1 : t = 1 := Subtype.ext ht1
        have h0 : (⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ :
            Set.Icc (0 : ℝ) 1) = 0 := Subtype.ext (by simp [ht1])
        rw [h0, h1, d1p0RepL_zero, d1p0RepL_one]
      · let s : Set.Icc (0 : ℝ) 1 := ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩
        have hs_eq := hu_symm s ⟨by linarith, by linarith⟩
        have hback : (⟨1 - s.1, sub_nonneg.mpr s.2.2, sub_le_self 1 s.2.1⟩ :
            Set.Icc (0 : ℝ) 1) = t := by ext; dsimp only [s]; ring
        rwa [hback] at hs_eq
  have hu_nonneg_all : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL p u t := by
    intro t
    rcases lt_trichotomy t.1 (1 / 2 : ℝ) with hlt | heq | hgt
    · rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
      · have h0 : t = 0 := Subtype.ext ht0.symm; rw [h0, d1p0RepL_zero]
      · exact hu_nonneg t ⟨ht_pos, hlt⟩
    · have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 4) ≤ 1 / 4 := fun n ↦
        one_div_le_one_div_of_le (by norm_num) (by linarith : (4 : ℝ) ≤ (n : ℝ) + 4)
      let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
        ⟨1 / 2 - 1 / ((n : ℝ) + 4), by linarith [hle n],
          by have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
             linarith⟩
      have hseq_tend : Tendsto seq atTop (𝓝 t) := by
        rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff, heq]
        have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)).congr
            fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]; ring_nf
        have hfun : Subtype.val ∘ seq = fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4) := rfl
        rw [hfun]
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hdiv
      refine ge_of_tendsto (((d1p0RepL p u).continuous.tendsto t).comp hseq_tend)
        (Eventually.of_forall fun n ↦ hu_nonneg (seq n) ?_)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      dsimp only [seq]
      exact ⟨by linarith [hle n], by linarith⟩
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt1
      · have h1 : t = 1 := Subtype.ext ht1; rw [h1, d1p0RepL_one]
      · rw [← hu_symm_all t]; exact hu_nonneg _ ⟨by linarith, by linarith⟩
  intro t ht
  exact lemma_harnack hp hp_top hu_nonneg_all hu_symm_all hg_nonneg hg_mono hJu t ht.2.le

end HarnackInequality

/-! ### Explicit unit-norm tent function `t ↦ min t (1 - t)` and non-vacuity witness -/

section TentAndNonVacuity

local instance instIsFiniteMeasureUnitIntervalTent :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  isFiniteMeasure_unitIntervalOpen

private lemma intervalRepresentativeL_eq_of_value_eq_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : TauCeti.W1p volume unitIntervalOpen p} {fn : ℝ → ℝ}
    (hmem : MemLp fn p (volume.restrict (unitIntervalOpen : Set ℝ)))
    (hval : TauCeti.W1p.value u = hmem.toLp fn) (g : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hg : ∀ t : Set.Icc (0 : ℝ) 1, g t = fn t.1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one u = g := by
  rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, hval]
  filter_upwards [hmem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2
  rw [ht1, hg, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht2)]

private def tentValFun (t : ℝ) : ℝ := min t (1 - t)

private def tentGradFun (t : ℝ) : ℝ := if t < 1 / 2 then 1 else -1

private lemma memLp_tentValFun (p : ℝ≥0∞) :
    MemLp tentValFun p (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  have hcont : Continuous tentValFun := continuous_id.min (continuous_const.sub continuous_id)
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_trans (by norm_num) (le_min ht.1.le (by linarith [ht.2])),
    (min_le_left t (1 - t)).trans ht.2.le⟩

private lemma memLp_tentGradFun (p : ℝ≥0∞) :
    MemLp tentGradFun p (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  have hmeas : Measurable tentGradFun :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
  dsimp only [tentGradFun]; split_ifs <;> norm_num

private lemma tentValFun_eq_add_intervalIntegral (t : ℝ) :
    tentValFun t = 1 / 2 + ∫ s in (1 / 2 : ℝ)..t, tentGradFun s := by
  rcases le_total t (1 / 2 : ℝ) with ht | ht
  · have hcongr : ∫ s in Set.Ioo t (1 / 2), tentGradFun s =
        ∫ _ in Set.Ioo t (1 / 2), (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [tentGradFun]; split_ifs <;> [rfl; linarith [hs.2]]
    have heq : ∫ s in (1 / 2 : ℝ)..t, tentGradFun s = t - 1 / 2 := by
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, hcongr, setIntegral_const, smul_eq_mul,
        measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
      ring
    rw [heq, tentValFun, min_eq_left (by linarith)]; ring
  · have hcongr : ∫ s in Set.Ioo (1 / 2) t, tentGradFun s =
        ∫ _ in Set.Ioo (1 / 2) t, (-1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [tentGradFun]; split_ifs <;> [linarith [hs.1]; rfl]
    have heq : ∫ s in (1 / 2 : ℝ)..t, tentGradFun s = 1 / 2 - t := by
      rw [intervalIntegral.integral_of_le ht, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        hcongr, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
      ring
    rw [heq, tentValFun, min_eq_right (by linarith)]; ring

private lemma w1p_tent_exists (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ u : TauCeti.W1p volume unitIntervalOpen p,
      TauCeti.W1p.value u = (memLp_tentValFun p).toLp tentValFun ∧
      TauCeti.W1p.gradient u = (memLp_tentGradFun p).toLp tentGradFun := by
  have hline1 : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
      ((memLp_tentValFun p).toLp tentValFun) ((memLp_tentGradFun p).toLp tentGradFun) 1 := by
    have hloc : LocallyIntegrableOn tentGradFun (Set.Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.locallyIntegrableOn ((memLp_tentGradFun p).integrable Fact.out)
    have hweak : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen tentValFun tentGradFun 1 := by
      rw [TauCeti.hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral hloc
        (t₀ := (1 / 2 : ℝ)) (by norm_num)]
      exact ⟨1 / 2, Filter.Eventually.of_forall tentValFun_eq_add_intervalIntegral⟩
    exact (hweak.congr_ae (memLp_tentValFun p).coeFn_toLp.symm).congr_ae_deriv
      (memLp_tentGradFun p).coeFn_toLp.symm
  have hweakf : TauCeti.HasWeakFDerivOn volume unitIntervalOpen
      ((memLp_tentValFun p).toLp tentValFun)
      (fun x ↦ innerSL ℝ (((memLp_tentGradFun p).toLp tentGradFun : ℝ → ℝ) x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hfun : (fun x ↦ innerSL ℝ (((memLp_tentGradFun p).toLp tentGradFun : ℝ → ℝ) x) v) =
        v • ((memLp_tentGradFun p).toLp tentGradFun : ℝ → ℝ) := by
      funext x; simp [Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    simpa [smul_eq_mul] using hline1.smul_direction v
  exact ⟨TauCeti.W1p.mk ((memLp_tentValFun p).toLp tentValFun)
    ((memLp_tentGradFun p).toLp tentGradFun) hweakf,
    TauCeti.W1p.value_mk _ _ hweakf, TauCeti.W1p.gradient_mk _ _ hweakf⟩

private lemma w1p_tent_mem_w1p0 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    (w1p_tent_exists p).choose ∈ TauCeti.w1p0Submodule volume unitIntervalOpen p := by
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero hp_top zero_lt_one]
  let repTent : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ min t.1 (1 - t.1),
      (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val))⟩
  have hrep := intervalRepresentativeL_eq_of_value_eq_toLp (memLp_tentValFun p)
    (w1p_tent_exists p).choose_spec.1 repTent fun _ ↦ rfl
  rw [TauCeti.W1p.intervalTraceL_apply, hrep]
  ext <;> simp [repTent]

/-- Explicit unit-norm tent function `t ↦ min t (1 - t)` in `D_0^{1,p}(0, 1)` for `1 ≤ p < ∞`. -/
def tentD1p0 (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    TauCeti.D1p0 volume unitIntervalOpen p :=
  w1p0ToD1p0 p ⟨(w1p_tent_exists p).choose, w1p_tent_mem_w1p0 p hp_top⟩

/-- Pointwise evaluation of the continuous representative of `tentD1p0`:
`d1p0RepL p (tentD1p0 p hp_top) t = min t (1 - t)`. -/
theorem d1p0RepL_tentD1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (t : Set.Icc (0 : ℝ) 1) :
    d1p0RepL p (tentD1p0 p hp_top) t = min t.1 (1 - t.1) := by
  let w : TauCeti.W1p0 volume unitIntervalOpen p :=
    ⟨(w1p_tent_exists p).choose, w1p_tent_mem_w1p0 p hp_top⟩
  have hsymm : (w1p0EquivD1p0 p).symm (tentD1p0 p hp_top) = w := by
    apply (w1p0EquivD1p0 p).injective
    rw [(w1p0EquivD1p0 p).apply_symm_apply, w1p0EquivD1p0_apply]; rfl
  let repTent : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun s ↦ min s.1 (1 - s.1),
      (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val))⟩
  have hrep : d1p0RepL p (tentD1p0 p hp_top) = repTent := by
    rw [d1p0RepL_apply, hsymm]
    exact intervalRepresentativeL_eq_of_value_eq_toLp (memLp_tentValFun p)
      (w1p_tent_exists p).choose_spec.1 repTent fun _ ↦ rfl
  exact congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f t) hrep

/-- Norm of `tentD1p0 p hp_top` equals `1` for every `1 ≤ p < ∞`. -/
theorem norm_tentD1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ‖tentD1p0 p hp_top‖ = 1 := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero_of_one_le hp_top
  have hgrad_ae : ((tentD1p0 p hp_top : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) :
      ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] tentGradFun := by
    rw [tentD1p0, coe_w1p0ToD1p0, (w1p_tent_exists p).choose_spec.2]
    exact (memLp_tentGradFun p).coeFn_toLp
  have hpow : ‖tentD1p0 p hp_top‖ ^ p.toReal = 1 := by
    rw [norm_rpow_eq_intervalIntegral_d1p0 hp_top (tentD1p0 p hp_top),
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have heq : ∫ t in Set.Ioo (0 : ℝ) 1,
        |((tentD1p0 p hp_top : Lp ℝ p (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ) t| ^
          p.toReal = ∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with t ht
      rw [ht]; dsimp only [tentGradFun]; split_ifs <;> norm_num
    rw [heq, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]
    simp
  exact Real.rpow_left_injOn hp_pos.ne' (norm_nonneg _) zero_le_one (by simpa using hpow)

/-- `tentD1p0 p hp_top` is nonzero. -/
theorem tentD1p0_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    tentD1p0 p hp_top ≠ 0 := by
  intro h0
  have hnorm : ‖tentD1p0 p hp_top‖ = 1 := norm_tentD1p0 hp_top
  rw [h0, norm_zero] at hnorm; norm_num at hnorm

/-- Nonnegativity of `tentD1p0` on `[0, 1]`. -/
theorem d1p0RepL_tentD1p0_nonneg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (t : Set.Icc (0 : ℝ) 1) : 0 ≤ d1p0RepL p (tentD1p0 p hp_top) t := by
  rw [d1p0RepL_tentD1p0]; exact le_min t.2.1 (sub_nonneg.mpr t.2.2)

/-- Midpoint symmetry of `tentD1p0` on `[0, 1]`. -/
theorem d1p0RepL_tentD1p0_reflect {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (t : Set.Icc (0 : ℝ) 1) :
    d1p0RepL p (tentD1p0 p hp_top)
        ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ =
      d1p0RepL p (tentD1p0 p hp_top) t := by
  rw [d1p0RepL_tentD1p0, d1p0RepL_tentD1p0, min_comm]; congr 1; ring

/-- Monotonicity of `tentD1p0` on `[0, 1/2]`. -/
theorem d1p0RepL_tentD1p0_monoOn_half {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {s t : Set.Icc (0 : ℝ) 1} (hs : s.1 ≤ 1 / 2) (ht : t.1 ≤ 1 / 2) (hst : s ≤ t) :
    d1p0RepL p (tentD1p0 p hp_top) s ≤ d1p0RepL p (tentD1p0 p hp_top) t := by
  rw [d1p0RepL_tentD1p0, d1p0RepL_tentD1p0, min_eq_left (by linarith), min_eq_left (by linarith)]
  exact hst

/-- The tent function `tentD1p0` satisfies the energetic Harnack lower bound on `[0, 1/2]` for
every `1 < p < ∞`. -/
theorem d1p0RepL_tentD1p0_harnack {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {t : Set.Icc (0 : ℝ) 1} (ht : t.1 ≤ 1 / 2) :
    t.1 * (1 - 2 * t.1) ^ (1 / (p.toReal - 1)) * ‖tentD1p0 p hp_top‖ ≤
      d1p0RepL p (tentD1p0 p hp_top) t := by
  have hp_gt : 1 < p.toReal := one_lt_toReal_harnack hp hp_top
  rw [norm_tentD1p0, mul_one, d1p0RepL_tentD1p0, min_eq_left (by linarith)]
  have hpow_le : (1 - 2 * t.1) ^ (1 / (p.toReal - 1)) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith [t.2.1]) (by positivity)
  nlinarith [t.2.1]

private def quadValFun (t : ℝ) : ℝ := t * (1 - t) / 2

private def quadGradFun (t : ℝ) : ℝ := 1 / 2 - t

private lemma memLp_quadValFun (p : ℝ≥0∞) :
    MemLp quadValFun p (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  have hcont : Continuous quadValFun :=
    (continuous_id.mul (continuous_const.sub continuous_id)).div_const 2
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [quadValFun]
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma memLp_quadGradFun (p : ℝ≥0∞) :
    MemLp quadGradFun p (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  have hcont : Continuous quadGradFun := continuous_const.sub continuous_id
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [quadGradFun]
  constructor <;> linarith [ht.1, ht.2]

private lemma w1p_quad_exists :
    ∃ u : TauCeti.W1p volume unitIntervalOpen 2,
      TauCeti.W1p.value u = (memLp_quadValFun 2).toLp quadValFun ∧
      TauCeti.W1p.gradient u = (memLp_quadGradFun 2).toLp quadGradFun := by
  have hdiff : ∀ t : ℝ, HasDerivAt quadValFun (quadGradFun t) t := fun t ↦ by
    refine (((hasDerivAt_id t).fun_mul
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))).div_const 2).congr_deriv ?_
    dsimp only [quadGradFun, id_eq]; ring
  have hweak_f : TauCeti.HasWeakFDerivOn volume unitIntervalOpen quadValFun
      (fun x ↦ innerSL ℝ (quadGradFun x)) := by
    have hfderiv_eq : fderiv ℝ quadValFun = fun x ↦ innerSL ℝ (quadGradFun x) := by
      funext x; ext
      rw [(hdiff x).hasFDerivAt.fderiv]
      simp
    have hcont : Continuous (fderiv ℝ quadValFun) := by
      rw [hfderiv_eq]
      exact (innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)
    have hloc : LocallyIntegrableOn (fderiv ℝ quadValFun) (unitIntervalOpen : Set ℝ) volume :=
      IntegrableOn.locallyIntegrableOn
        (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    have hwf := TauCeti.hasWeakFDerivOn_of_differentiableOn hloc
      fun x _ ↦ (hdiff x).differentiableAt
    rwa [hfderiv_eq] at hwf
  have hweak_lp : TauCeti.HasWeakFDerivOn volume unitIntervalOpen
      ((memLp_quadValFun 2).toLp quadValFun)
      (fun x ↦ innerSL ℝ (((memLp_quadGradFun 2).toLp quadGradFun : ℝ → ℝ) x)) := by
    refine (hweak_f.congr_ae (memLp_quadValFun 2).coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [(memLp_quadGradFun 2).coeFn_toLp] with x hx
    rw [hx]
  exact ⟨TauCeti.W1p.mk ((memLp_quadValFun 2).toLp quadValFun)
    ((memLp_quadGradFun 2).toLp quadGradFun) hweak_lp,
    TauCeti.W1p.value_mk _ _ hweak_lp, TauCeti.W1p.gradient_mk _ _ hweak_lp⟩

private lemma w1p_quad_mem_w1p0 :
    w1p_quad_exists.choose ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 := by
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one]
  let repQuad : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ t.1 * (1 - t.1) / 2,
      ((continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)).div_const 2)⟩
  have hrep := intervalRepresentativeL_eq_of_value_eq_toLp (memLp_quadValFun 2)
    w1p_quad_exists.choose_spec.1 repQuad fun _ ↦ rfl
  rw [TauCeti.W1p.intervalTraceL_apply, hrep]
  ext <;> simp [repQuad]

/-- Joint non-vacuity witness at `p = 2`: exhibits the explicit solution `u₀(t) = t(1 - t)/2` to
`-u'' = 1` on `(0, 1)` with `u₀(0) = u₀(1) = 0`, verifying every hypothesis of `lemma_harnack` and
`lemma_harnack_Ioo` (together with `tentD1p0 2 ≠ 0`), under standard Lean axioms. -/
theorem nonvacuity_oneDimHarnack :
    have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1
    ∃ u₀ : TauCeti.D1p0 volume unitIntervalOpen 2,
      u₀ ≠ 0 ∧
      (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL 2 u₀ t) ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        d1p0RepL 2 u₀ ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ =
          d1p0RepL 2 u₀ t) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ g t) ∧
      (∀ s t : Set.Icc (0 : ℝ) 1,
        s.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → t.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → s ≤ t → g s ≤ g t) ∧
      pLaplacianDual 2 h12 h2top u₀ = cIccToDualD1p0 2 g ∧
      (∀ t : Set.Icc (0 : ℝ) 1, t.1 ≤ 1 / 2 →
        t.1 * (1 - 2 * t.1) ^ (1 / ((2 : ℝ≥0∞).toReal - 1)) * ‖u₀‖ ≤ d1p0RepL 2 u₀ t) ∧
      tentD1p0 2 h2top ≠ 0 ∧ ‖tentD1p0 2 h2top‖ = 1 := by
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1
  let w₀ : TauCeti.W1p0 volume unitIntervalOpen 2 := ⟨w1p_quad_exists.choose, w1p_quad_mem_w1p0⟩
  let u₀ : TauCeti.D1p0 volume unitIntervalOpen 2 := w1p0ToD1p0 2 w₀
  have hsymm_w₀ : (w1p0EquivD1p0 2).symm u₀ = w₀ := by
    dsimp only [u₀]; rw [← w1p0EquivD1p0_apply w₀, (w1p0EquivD1p0 2).symm_apply_apply]
  have hrep_u₀ : ∀ t : Set.Icc (0 : ℝ) 1, d1p0RepL 2 u₀ t = t.1 * (1 - t.1) / 2 := by
    let repQuad : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun s ↦ s.1 * (1 - s.1) / 2,
        ((continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val)).div_const 2)⟩
    have heq : d1p0RepL 2 u₀ = repQuad := by
      rw [d1p0RepL_apply, hsymm_w₀]
      exact intervalRepresentativeL_eq_of_value_eq_toLp (memLp_quadValFun 2)
        w1p_quad_exists.choose_spec.1 repQuad fun _ ↦ rfl
    exact fun t ↦ congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f t) heq
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hval := hrep_u₀ ⟨1 / 2, by norm_num, by norm_num⟩
    rw [h0, map_zero, ContinuousMap.zero_apply] at hval; norm_num at hval
  have hJu : pLaplacianDual 2 h12 h2top u₀ = cIccToDualD1p0 2 g := by
    ext v
    have hgrad_ae : ((u₀ : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] quadGradFun := by
      rw [show u₀ = w1p0ToD1p0 2 w₀ from rfl, coe_w1p0ToD1p0, w1p_quad_exists.choose_spec.2]
      exact (memLp_quadGradFun 2).coeFn_toLp
    rw [pLaplacianDual_def, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hlhs : ∫ t in (0 : ℝ)..1, TauCeti.PDE.pLaplaceVec (2 : ℝ≥0∞).toReal
          ((u₀ : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) t) *
          ((v : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) t) =
        ∫ t in (0 : ℝ)..1, quadGradFun t *
          ((v : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) t) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with t ht
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2, TauCeti.PDE.pLaplaceVec_two, ht]
    rw [hlhs]
    have hibp : ∫ t in (0 : ℝ)..1, quadGradFun t *
        ((v : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) t) =
        ∫ t in (0 : ℝ)..1, (1 : ℝ) * d1p0RepL 2 v (Set.projIcc 0 1 zero_le_one t) := by
      let qW : TauCeti.W1p volume unitIntervalOpen 2 :=
        TauCeti.W1p.const (1 / 2) - TauCeti.W1p.intervalCoord
      let wv : TauCeti.W1p volume unitIntervalOpen 2 :=
        ((w1p0EquivD1p0 2).symm v : TauCeti.W1p volume unitIntervalOpen 2)
      have hrep_qW : TauCeti.W1p.intervalRepresentativeL zero_lt_one qW =
          ⟨fun t : Set.Icc (0 : ℝ) 1 ↦ 1 / 2 - t.1,
            continuous_const.sub continuous_subtype_val⟩ := by
        ext t
        simp only [qW, map_sub, ContinuousMap.sub_apply,
          TauCeti.W1p.intervalRepresentativeL_const, ContinuousMap.const_apply,
          TauCeti.W1p.intervalRepresentativeL_intervalCoord, ContinuousMap.coe_mk]
      have hgrad_qW : (TauCeti.W1p.gradient qW : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (-1 : ℝ) := by
        have hsub_lp : TauCeti.W1p.gradient qW =
            TauCeti.W1p.gradient (TauCeti.W1p.const (1 / 2) :
              TauCeti.W1p volume unitIntervalOpen 2) -
            TauCeti.W1p.gradient (TauCeti.W1p.intervalCoord :
              TauCeti.W1p volume unitIntervalOpen 2) := by
          rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
            ← TauCeti.W1p.gradientL_apply, map_sub]
        rw [hsub_lp, TauCeti.W1p.gradient_const, zero_sub]
        filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient (TauCeti.W1p.intervalCoord :
            TauCeti.W1p volume unitIntervalOpen 2)),
          TauCeti.W1p.gradient_intervalCoord (a := 0) (b := 1) (p := 2)] with t ht1 ht2
        change (-TauCeti.W1p.gradient (TauCeti.W1p.intervalCoord :
            TauCeti.W1p volume unitIntervalOpen 2)) t = -1
        rw [ht1, Pi.neg_apply, ht2]
      have htrace_wv : TauCeti.W1p.intervalTraceL zero_lt_one wv = 0 :=
        TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one
          ((w1p0EquivD1p0 2).symm v).2
      have hibp_raw := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
        zero_lt_one qW wv
      have hlhs_eq : ∫ t in (0 : ℝ)..1,
          quadGradFun t * ((v : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) t) =
          ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one qW
            (Set.projIcc 0 1 zero_le_one t) * TauCeti.W1p.gradient wv t := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hproj : (Set.projIcc 0 1 zero_le_one t).1 = t := by
          simp [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht)]
        have hv_grad : (v : Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))) =
            TauCeti.W1p.gradient wv := (gradient_w1p0EquivD1p0_symm v).symm
        rw [hrep_qW, ContinuousMap.coe_mk, hproj, ← hv_grad]; rfl
      have hrhs_eq : -∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient qW t *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one wv (Set.projIcc 0 1 zero_le_one t) =
          ∫ t in (0 : ℝ)..1, (1 : ℝ) * d1p0RepL 2 v (Set.projIcc 0 1 zero_le_one t) := by
        rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hgrad_qW] with t ht
        change -(TauCeti.W1p.gradient qW t * _) = _
        rw [ht, ← d1p0RepL_apply v]; ring
      rw [hlhs_eq, hibp_raw, htrace_wv]; simpa using hrhs_eq
    rw [hibp, cIccToDualD1p0_apply_eq_intervalIntegral]; simp [g]
  have hu_nn : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ d1p0RepL 2 u₀ t := fun t ↦ by
    rw [hrep_u₀ t]; exact div_nonneg (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)) (by norm_num)
  have hu_sy : ∀ t : Set.Icc (0 : ℝ) 1,
      d1p0RepL 2 u₀ ⟨1 - t.1, sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩ =
        d1p0RepL 2 u₀ t := fun t ↦ by rw [hrep_u₀, hrep_u₀]; ring
  have hg_nn : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ g t := fun _ ↦ zero_le_one
  have hg_mn : ∀ s t : Set.Icc (0 : ℝ) 1,
      s.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → t.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) → s ≤ t → g s ≤ g t :=
    fun _ _ _ _ _ ↦ le_rfl
  exact ⟨u₀, hu₀_ne, hu_nn, hu_sy, hg_nn, hg_mn, hJu,
    lemma_harnack h12 h2top hu_nn hu_sy hg_nn hg_mn hJu,
    tentD1p0_ne_zero h2top, norm_tentD1p0 h2top⟩

end TentAndNonVacuity

end Papers.arxiv_2505_08678
