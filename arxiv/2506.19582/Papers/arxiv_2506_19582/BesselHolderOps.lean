module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import PaperLib.Analysis.ParabolicCauchyRegularity.JapaneseBracketHolder
public import Papers.arxiv_2506_19582.BesselConv
public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Topology.MetricSpace.Holder

/-!
# Parabolic Hölder Operators and Zero-Trace Interpolation for Bessel Convolution

Parabolic `1 / 2`-Hölder space machinery on `ℝ² × [t₀, t₁]` needed for the local-in-time fixed
point argument for the 2D Keller–Segel system:

* `expNegBracketHolder`, `expNegBracketSlab`: the exponential Japanese-bracket weight
  `x ↦ exp (-⟨x⟩)` as an element of `TauCeti.HolderSpace (1 / 2)` on `ℝ²` and on any parabolic
  time slab, with norm at most `2`.
* `partialDerivHolderL`: coordinate spatial derivative `u ↦ ∂ᵢ u` as a continuous linear map from
  `TauCeti.ParabolicC2HolderSpace (1 / 2)` into `TauCeti.HolderSpace (1 / 2)`.
* `spatialConvHolderL`: spatial convolution with an `L¹(ℝ²)` kernel on parabolic Hölder functions
  over a time slab, with operator norm at most `∫ ‖K‖`.
* `besselConvHolderL`, `besselGradConvHolderL`: specializations to `B_α` (norm `≤ α⁻¹`) and
  `∂ᵢ B_α` (norm `≤ ∫ ‖∇ B_α‖`).
* `norm_valueL_le_mul_of_trace_zero`,
  `norm_valueHolderL_add_norm_spatialFDerivHolderL_le_of_trace_zero`,
  `exists_delta_norm_valueHolderL_add_norm_spatialFDerivHolderL_le`: short-time parabolic
  interpolation bounds for functions with vanishing initial trace on `t = t₀`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - Section 1.1 (`\label{besselkern}`, `c_t = B_α * n_t`, `∇ c_t = ∇ B_α * n_t`) and Section 2.1
    (local well-posedness and parabolic Hölder contraction setup on `[t₀, t₁]`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter InnerProductSpace MeasureTheory Real Set
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Exponential Japanese-bracket weight in `HolderSpace (1 / 2)` -/

private def expNegBracketFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-TauCeti.PDE.japaneseBracket x)

private lemma expNegBracketFn_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < expNegBracketFn x :=
  Real.exp_pos _

private lemma expNegBracketFn_le_one (x : EuclideanSpace ℝ (Fin 2)) : expNegBracketFn x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (TauCeti.PDE.japaneseBracket_nonneg x))

private lemma continuous_expNegBracketFn : Continuous expNegBracketFn :=
  Real.continuous_exp.comp TauCeti.PDE.continuous_japaneseBracket.neg

private lemma lipschitzWith_expNegBracketFn : LipschitzWith 1 expNegBracketFn := by
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt expNegBracketFn
        (Real.exp (-TauCeti.PDE.japaneseBracket x) •
          (-fderiv ℝ TauCeti.PDE.japaneseBracket x)) x := fun x ↦ by
    have hjb : HasFDerivAt (TauCeti.PDE.japaneseBracket (E := EuclideanSpace ℝ (Fin 2)))
        (fderiv ℝ TauCeti.PDE.japaneseBracket x) x :=
      (TauCeti.PDE.contDiff_japaneseBracket.differentiable (by simp) x).hasFDerivAt
    exact (Real.hasDerivAt_exp (-TauCeti.PDE.japaneseBracket x)).comp_hasFDerivAt x hjb.neg
  refine lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hdiff x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hdiff x).fderiv, norm_smul, norm_neg,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-TauCeti.PDE.japaneseBracket x) * ‖fderiv ℝ TauCeti.PDE.japaneseBracket x‖
      ≤ 1 * 1 := mul_le_mul (expNegBracketFn_le_one x)
          (TauCeti.PDE.norm_fderiv_japaneseBracket_le x) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma holderWith_expNegBracketFn : HolderWith 1 (1 / 2 : ℝ≥0) expNegBracketFn := by
  intro x y
  have hdist_le_one : dist (expNegBracketFn x) (expNegBracketFn y) ≤ 1 := by
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [expNegBracketFn_pos x, expNegBracketFn_pos y,
      expNegBracketFn_le_one x, expNegBracketFn_le_one y]
  have hdist_le_lip : dist (expNegBracketFn x) (expNegBracketFn y) ≤ dist x y := by
    simpa using lipschitzWith_expNegBracketFn.dist_le_mul x y
  have hsq : dist (expNegBracketFn x) (expNegBracketFn y) ^ 2 ≤ dist x y := by
    rw [sq]
    calc dist (expNegBracketFn x) (expNegBracketFn y) *
          dist (expNegBracketFn x) (expNegBracketFn y)
        ≤ 1 * dist x y := mul_le_mul hdist_le_one hdist_le_lip dist_nonneg zero_le_one
      _ = dist x y := one_mul _
  have hsqrt : dist (expNegBracketFn x) (expNegBracketFn y) ≤ dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hsq
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
    ENNReal.coe_one, one_mul]
  exact ENNReal.ofReal_le_ofReal hsqrt

/-- The exponential Japanese-bracket weight `x ↦ exp (-⟨x⟩)` as an element of
`TauCeti.HolderSpace (1 / 2)` on `ℝ²`. -/
def expNegBracketHolder :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ :=
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup expNegBracketFn
      continuous_expNegBracketFn 1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (expNegBracketFn_pos x)]
        exact expNegBracketFn_le_one x)
    (by
      simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
        holderWith_expNegBracketFn.memHolder)

/-- Pointwise evaluation of `expNegBracketHolder` gives `Real.exp (-TauCeti.PDE.japaneseBracket x)`.
-/
@[simp]
theorem expNegBracketHolder_apply (x : EuclideanSpace ℝ (Fin 2)) :
    expNegBracketHolder x = Real.exp (-TauCeti.PDE.japaneseBracket x) := by
  simp [expNegBracketHolder, expNegBracketFn]

/-- Norm bound `‖expNegBracketHolder‖ ≤ 2` in `TauCeti.HolderSpace (1 / 2)`. -/
theorem norm_expNegBracketHolder_le : ‖expNegBracketHolder‖ ≤ 2 := by
  have hM : ∀ x : EuclideanSpace ℝ (Fin 2), ‖expNegBracketHolder x‖ ≤ 1 := fun x ↦ by
    rw [expNegBracketHolder_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (TauCeti.PDE.japaneseBracket_nonneg x))
  have hK : HolderWith (1 : ℝ≥0) (1 / 2 : ℝ≥0) (expNegBracketHolder : _ → ℝ) := by
    simpa only [show (expNegBracketHolder : EuclideanSpace ℝ (Fin 2) → ℝ) = expNegBracketFn from
      funext fun x ↦ expNegBracketHolder_apply x] using holderWith_expNegBracketFn
  have hle := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (M := 1) (K := 1)
    zero_le_one hM hK
  exact hle.trans (by norm_num)

/-- The time-independent exponential Japanese-bracket weight `(x, t) ↦ exp (-⟨x⟩)` on the
parabolic slab `ℝ² × [t₀, t₁]`. -/
def expNegBracketSlab {t₀ t₁ : ℝ} :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ :=
  TauCeti.HolderSpace.compSlabSpaceL expNegBracketHolder

/-- Defining identity of `expNegBracketSlab`. -/
theorem expNegBracketSlab_def {t₀ t₁ : ℝ} :
    expNegBracketSlab (t₀ := t₀) (t₁ := t₁) =
      TauCeti.HolderSpace.compSlabSpaceL expNegBracketHolder := by rfl

/-- Pointwise evaluation of `expNegBracketSlab` evaluates `exp (-⟨p.space⟩)`. -/
@[simp]
theorem expNegBracketSlab_apply {t₀ t₁ : ℝ}
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) :
    expNegBracketSlab p =
      Real.exp (-TauCeti.PDE.japaneseBracket
        (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin 2))).space) := by
  simp [expNegBracketSlab]

/-- Norm bound `‖expNegBracketSlab‖ ≤ 2` on every parabolic slab `ℝ² × [t₀, t₁]`. -/
theorem norm_expNegBracketSlab_le {t₀ t₁ : ℝ} :
    ‖expNegBracketSlab (t₀ := t₀) (t₁ := t₁)‖ ≤ 2 := by
  let L := TauCeti.HolderSpace.compLipschitzL (α := (1 / 2 : ℝ≥0)) (Y := ℝ) _
    (TauCeti.ParabolicSpaceTime.lipschitzWith_slabSpace (E := EuclideanSpace ℝ (Fin 2))
      (a := t₀) (b := t₁))
  have heq : expNegBracketSlab (t₀ := t₀) (t₁ := t₁) = L expNegBracketHolder :=
    TauCeti.HolderSpace.ext fun p ↦ by simp [L]
  rw [heq]
  have h1 := L.le_opNorm expNegBracketHolder
  have h2 := TauCeti.HolderSpace.norm_compLipschitzL_le_one
    (α := (1 / 2 : ℝ≥0)) (Y := ℝ)
    (TauCeti.ParabolicSpaceTime.lipschitzWith_slabSpace (E := EuclideanSpace ℝ (Fin 2))
      (a := t₀) (b := t₁))
  calc ‖L expNegBracketHolder‖
      ≤ ‖L‖ * ‖expNegBracketHolder‖ := h1
    _ ≤ 1 * 2 := mul_le_mul h2 norm_expNegBracketHolder_le (norm_nonneg _) zero_le_one
    _ = 2 := one_mul 2

/-! ### Coordinate spatial derivative on `ParabolicC2HolderSpace (1 / 2)` -/

/-- The `i`-th spatial partial derivative `u ↦ ∂ᵢ u` as a continuous linear map from
`ParabolicC2HolderSpace (1 / 2)` to `HolderSpace (1 / 2)` on the slab `ℝ² × [t₀, t₁]`. -/
def partialDerivHolderL {t₀ t₁ : ℝ} (ht : t₀ < t₁) (i : Fin 2) :
    TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht →L[ℝ]
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ :=
  (TauCeti.HolderSpace.compLeftL
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))).comp
    (TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1))

/-- Defining identity of `partialDerivHolderL`. -/
theorem partialDerivHolderL_def {t₀ t₁ : ℝ} (ht : t₀ < t₁) (i : Fin 2) :
    partialDerivHolderL ht i =
      (TauCeti.HolderSpace.compLeftL
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))).comp
        (TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL
          (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)) := by rfl

/-- Pointwise evaluation of `partialDerivHolderL ht i u` at `p` is the directional derivative
`spatialFDerivL u p (EuclideanSpace.single i 1)`. -/
@[simp]
theorem partialDerivHolderL_apply {t₀ t₁ : ℝ} (ht : t₀ < t₁) (i : Fin 2)
    (u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) :
    partialDerivHolderL ht i u p =
      TauCeti.ParabolicC2HolderSpace.spatialFDerivL u p (EuclideanSpace.single i 1) := by
  simp [partialDerivHolderL]

/-- Operator bound: each coordinate partial derivative has `HolderSpace (1 / 2)` norm bounded by
the full spatial gradient `HolderSpace (1 / 2)` norm. -/
theorem norm_partialDerivHolderL_apply_le {t₀ t₁ : ℝ} (ht : t₀ < t₁) (i : Fin 2)
    (u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht) :
    ‖partialDerivHolderL ht i u‖ ≤
      ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖ := by
  let L : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
    simpa [L, PiLp.norm_single] using φ.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  have hcomp := (TauCeti.HolderSpace.compLeftL (α := (1 / 2 : ℝ≥0))
    (X := TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) L).le_opNorm
    (TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u)
  have hcomp_op := (TauCeti.HolderSpace.norm_compLeftL_le (α := (1 / 2 : ℝ≥0))
    (X := TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) L).trans hL_norm
  change ‖TauCeti.HolderSpace.compLeftL L
    (TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL _ u)‖ ≤ _
  calc ‖TauCeti.HolderSpace.compLeftL L
        (TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL _ u)‖
      ≤ ‖TauCeti.HolderSpace.compLeftL (α := (1 / 2 : ℝ≥0))
          (X := TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) L‖ *
          ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL _ u‖ := hcomp
    _ ≤ 1 * ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL _ u‖ :=
        mul_le_mul_of_nonneg_right hcomp_op (norm_nonneg _)
    _ = ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL _ u‖ := one_mul _

/-! ### Spatial convolution on `HolderSpace (1 / 2)` over a parabolic slab -/

private def slabShift {t₀ t₁ : ℝ} (z : EuclideanSpace ℝ (Fin 2))
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) :
    TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁ :=
  TauCeti.ParabolicSpaceTime.slabMk
    ((p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin 2))).space - z)
    (TauCeti.ParabolicSpaceTime.slabTime p)

private lemma dist_slabShift {t₀ t₁ : ℝ} (z : EuclideanSpace ℝ (Fin 2))
    (p q : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) :
    dist (slabShift z p) (slabShift z q) = dist p q := by
  simp only [slabShift, Subtype.dist_eq, TauCeti.ParabolicSpaceTime.dist_eq,
    TauCeti.ParabolicSpaceTime.space_slabMk, TauCeti.ParabolicSpaceTime.time_slabMk,
    TauCeti.ParabolicSpaceTime.coe_slabTime, dist_sub_right]

private lemma integrable_kernel_mul_slabShift {t₀ t₁ : ℝ}
    {K : EuclideanSpace ℝ (Fin 2) → ℝ} (hK : Integrable K)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) :
    Integrable (fun z ↦ K z * u (slabShift z p)) := by
  have hcont : Continuous (fun z ↦ u (slabShift z p)) :=
    u.continuous.comp (TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
      ((continuous_const.sub continuous_id).prodMk continuous_const))
  refine (hK.norm.mul_const ‖u‖).mono' (hK.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (u.norm_apply_le _) (norm_nonneg _)

private def l1NormNN (K : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ≥0 :=
  ⟨∫ z, ‖K z‖, integral_nonneg fun _ ↦ norm_nonneg _⟩

private lemma coe_l1NormNN (K : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (l1NormNN K : ℝ) = ∫ z, ‖K z‖ := rfl

private lemma spatialConvFn_holderWith {t₀ t₁ : ℝ}
    {K : EuclideanSpace ℝ (Fin 2) → ℝ} (hK : Integrable K)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ) :
    HolderWith (l1NormNN K * nnHolderNorm (1 / 2 : ℝ≥0) (u : _ → ℝ))
      (1 / 2 : ℝ≥0) (fun p ↦ ∫ z, K z * u (slabShift z p)) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
  have hint_p := integrable_kernel_mul_slabShift hK u p
  have hint_q := integrable_kernel_mul_slabShift hK u q
  have hsub : (∫ z, K z * u (slabShift z p)) - ∫ z, K z * u (slabShift z q) =
      ∫ z, K z * (u (slabShift z p) - u (slabShift z q)) := by
    rw [← integral_sub hint_p hint_q]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    ring
  rw [Real.dist_eq, ← Real.norm_eq_abs, hsub]
  have hbound : ∀ z, ‖K z * (u (slabShift z p) - u (slabShift z q))‖ ≤
      (‖K z‖ * (nnHolderNorm (1 / 2 : ℝ≥0) (u : _ → ℝ) : ℝ)) *
        dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := fun z ↦ by
    have hu := u.holderWith.dist_le (slabShift z p) (slabShift z q)
    rw [dist_slabShift, Real.dist_eq, ← Real.norm_eq_abs] at hu
    rw [norm_mul]
    calc ‖K z‖ * ‖u (slabShift z p) - u (slabShift z q)‖
        ≤ ‖K z‖ * ((nnHolderNorm (1 / 2 : ℝ≥0) (u : _ → ℝ) : ℝ) *
            dist p q ^ ((1 / 2 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ = (‖K z‖ * (nnHolderNorm (1 / 2 : ℝ≥0) (u : _ → ℝ) : ℝ)) *
            dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by ring
  calc ‖∫ z, K z * (u (slabShift z p) - u (slabShift z q))‖
      ≤ ∫ z, ‖K z * (u (slabShift z p) - u (slabShift z q))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, (‖K z‖ * (nnHolderNorm (1 / 2 : ℝ≥0) (u : _ → ℝ) : ℝ)) *
          dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) :=
        integral_mono (hint_p.sub hint_q |>.congr (Eventually.of_forall fun z ↦ by
          simp only [Pi.sub_apply, mul_sub])).norm
          ((hK.norm.mul_const _).mul_const _) hbound
    _ = ((l1NormNN K * nnHolderNorm (1 / 2 : ℝ≥0) (u : _ → ℝ) : ℝ≥0) : ℝ) *
          dist p q ^ ((1 / 2 : ℝ≥0) : ℝ) := by
        rw [integral_mul_const, integral_mul_const, NNReal.coe_mul, coe_l1NormNN,
          NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]

private def spatialConvHolderAux {t₀ t₁ : ℝ}
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (hK : Integrable K)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ :=
  let v : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁ → ℝ :=
    fun p ↦ ∫ z, K z * u (slabShift z p)
  have hv_hol := spatialConvFn_holderWith hK u
  have hv_cont : Continuous v := hv_hol.continuous (by norm_num)
  have hv_bd : ∀ p, ‖v p‖ ≤ (∫ z, ‖K z‖) * ‖u.toBoundedContinuousFunction‖ := fun p ↦ by
    calc ‖v p‖
        ≤ ∫ z, ‖K z * u (slabShift z p)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖K z‖ * ‖u.toBoundedContinuousFunction‖ :=
          integral_mono (integrable_kernel_mul_slabShift hK u p).norm
            (hK.norm.mul_const _) fun z ↦ by
              rw [norm_mul, ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
              exact mul_le_mul_of_nonneg_left
                (u.toBoundedContinuousFunction.norm_coe_le_norm _) (norm_nonneg _)
      _ = (∫ z, ‖K z‖) * ‖u.toBoundedContinuousFunction‖ := integral_mul_const _ _
  TauCeti.HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup v hv_cont _ hv_bd)
    (by simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hv_hol.memHolder)

@[simp]
private lemma spatialConvHolderAux_apply {t₀ t₁ : ℝ}
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (hK : Integrable K)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) :
    spatialConvHolderAux K hK u p = ∫ z, K z * u (slabShift z p) := by
  simp [spatialConvHolderAux]

/-- Spatial convolution with an integrable kernel `K : ℝ² → ℝ`, as a continuous linear operator on
the parabolic Hölder space `HolderSpace (1 / 2)` over `ℝ² × [t₀, t₁]`. -/
def spatialConvHolderL {t₀ t₁ : ℝ} (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK : MeasureTheory.Integrable K) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ →L[ℝ]
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ :=
  LinearMap.mkContinuous
    { toFun := spatialConvHolderAux K hK
      map_add' u₁ u₂ := TauCeti.HolderSpace.ext fun p ↦ by
        simp only [spatialConvHolderAux_apply, TauCeti.HolderSpace.add_apply]
        rw [← integral_add (integrable_kernel_mul_slabShift hK u₁ p)
          (integrable_kernel_mul_slabShift hK u₂ p)]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ by ring)
      map_smul' c u := TauCeti.HolderSpace.ext fun p ↦ by
        simp only [spatialConvHolderAux_apply, TauCeti.HolderSpace.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ by ring) }
    (∫ z, ‖K z‖) fun u ↦ by
      have hM : ∀ p, ‖spatialConvHolderAux K hK u p‖ ≤
          (∫ z, ‖K z‖) * ‖u.toBoundedContinuousFunction‖ := fun p ↦ by
        rw [spatialConvHolderAux_apply]
        calc ‖∫ z, K z * u (slabShift z p)‖
            ≤ ∫ z, ‖K z * u (slabShift z p)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ z, ‖K z‖ * ‖u.toBoundedContinuousFunction‖ :=
              integral_mono (integrable_kernel_mul_slabShift hK u p).norm
                (hK.norm.mul_const _) fun z ↦ by
                  rw [norm_mul, ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
                  exact mul_le_mul_of_nonneg_left
                    (u.toBoundedContinuousFunction.norm_coe_le_norm _) (norm_nonneg _)
          _ = (∫ z, ‖K z‖) * ‖u.toBoundedContinuousFunction‖ := integral_mul_const _ _
      have hK_nn : (0 : ℝ) ≤ ∫ z, ‖K z‖ := integral_nonneg fun _ ↦ norm_nonneg _
      have heq : (spatialConvHolderAux K hK u : _ → ℝ) =
          fun p ↦ ∫ z, K z * u (slabShift z p) :=
        funext fun p ↦ spatialConvHolderAux_apply K hK u p
      have hnorm := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith
        (f := spatialConvHolderAux K hK u)
        (M := (∫ z, ‖K z‖) * ‖u.toBoundedContinuousFunction‖)
        (K := l1NormNN K * nnHolderNorm (1 / 2 : ℝ≥0) (u : _ → ℝ))
        (mul_nonneg hK_nn (norm_nonneg _)) hM
        (by simpa only [heq] using spatialConvFn_holderWith hK u)
      refine hnorm.trans ?_
      rw [TauCeti.HolderSpace.norm_def u, NNReal.coe_mul, coe_l1NormNN,
        TauCeti.HolderSpace.coe_toBoundedContinuousFunction]
      linarith

/-- Pointwise evaluation of `spatialConvHolderL K hK u` on a slab point `p`. -/
@[simp]
theorem spatialConvHolderL_apply {t₀ t₁ : ℝ} (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK : MeasureTheory.Integrable K)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) :
    spatialConvHolderL K hK u p =
      ∫ z, K z * u (TauCeti.ParabolicSpaceTime.slabMk
        ((p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin 2))).space - z)
        (TauCeti.ParabolicSpaceTime.slabTime p)) := by
  change spatialConvHolderAux K hK u p = _
  simp [slabShift]

/-- Pointwise evaluation of `spatialConvHolderL K hK u` at `slabMk x t`. -/
theorem spatialConvHolderL_apply_slabMk {t₀ t₁ : ℝ} (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK : MeasureTheory.Integrable K)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : Set.Icc t₀ t₁) :
    spatialConvHolderL K hK u (TauCeti.ParabolicSpaceTime.slabMk x t) =
      ∫ z, K z * u (TauCeti.ParabolicSpaceTime.slabMk (x - z) t) := by
  simp

/-- Operator norm bound `‖spatialConvHolderL K hK‖ ≤ ∫ z, ‖K z‖`. -/
theorem norm_spatialConvHolderL_le {t₀ t₁ : ℝ} (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK : MeasureTheory.Integrable K) :
    ‖spatialConvHolderL (t₀ := t₀) (t₁ := t₁) K hK‖ ≤ ∫ z, ‖K z‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

/-- Norm bound `‖spatialConvHolderL K hK u‖ ≤ (∫ z, ‖K z‖) * ‖u‖`. -/
theorem norm_spatialConvHolderL_apply_le {t₀ t₁ : ℝ} (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK : MeasureTheory.Integrable K)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ) :
    ‖spatialConvHolderL (t₀ := t₀) (t₁ := t₁) K hK u‖ ≤ (∫ z, ‖K z‖) * ‖u‖ :=
  ((spatialConvHolderL (t₀ := t₀) (t₁ := t₁) K hK).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_spatialConvHolderL_le K hK) (norm_nonneg u))

/-! ### Bessel kernel and gradient convolution operators on `HolderSpace (1 / 2)` -/

private lemma integral_norm_besselKernel2D {α : ℝ} (hα : 0 < α) :
    (∫ z, ‖besselKernel2D α z‖) = α⁻¹ := by
  calc (∫ z, ‖besselKernel2D α z‖)
      = ∫ z, besselKernel2D α z :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_of_nonneg (besselKernel2D_nonneg α z)])
    _ = α⁻¹ := integral_besselKernel2D hα

/-- Spatial Bessel convolution `u ↦ B_α * u` on `HolderSpace (1 / 2)` over the slab `ℝ² × [t₀, t₁]`.
-/
def besselConvHolderL {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ →L[ℝ]
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ :=
  spatialConvHolderL (besselKernel2D α) (integrable_besselKernel2D hα)

/-- Defining identity of `besselConvHolderL`. -/
theorem besselConvHolderL_def {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α) :
    besselConvHolderL (t₀ := t₀) (t₁ := t₁) hα =
      spatialConvHolderL (besselKernel2D α) (integrable_besselKernel2D hα) := by rfl

/-- Pointwise evaluation of `besselConvHolderL hα u` at a slab point `p`. -/
theorem besselConvHolderL_apply {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) :
    besselConvHolderL hα u p =
      besselConv α
        (fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y (TauCeti.ParabolicSpaceTime.slabTime p)))
        (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin 2))).space := by
  rw [besselConvHolderL, spatialConvHolderL_apply, besselConv_eq_sub]

/-- Pointwise evaluation of `besselConvHolderL hα u` at `slabMk x t` equals `besselConv`. -/
theorem besselConvHolderL_apply_slabMk {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : Set.Icc t₀ t₁) :
    besselConvHolderL hα u (TauCeti.ParabolicSpaceTime.slabMk x t) =
      besselConv α (fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y t)) x := by
  simpa using besselConvHolderL_apply hα u (TauCeti.ParabolicSpaceTime.slabMk x t)

/-- Norm bound `‖besselConvHolderL hα u‖ ≤ α⁻¹ * ‖u‖`. -/
theorem norm_besselConvHolderL_apply_le {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ) :
    ‖besselConvHolderL (t₀ := t₀) (t₁ := t₁) hα u‖ ≤ α⁻¹ * ‖u‖ := by
  simpa only [besselConvHolderL, integral_norm_besselKernel2D hα] using
    norm_spatialConvHolderL_apply_le (t₀ := t₀) (t₁ := t₁)
      (besselKernel2D α) (integrable_besselKernel2D hα) u

/-- Operator norm bound `‖besselConvHolderL hα‖ ≤ α⁻¹`. -/
theorem norm_besselConvHolderL_le {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α) :
    ‖besselConvHolderL (t₀ := t₀) (t₁ := t₁) hα‖ ≤ α⁻¹ := by
  simpa only [besselConvHolderL, integral_norm_besselKernel2D hα] using
    norm_spatialConvHolderL_le (t₀ := t₀) (t₁ := t₁)
      (besselKernel2D α) (integrable_besselKernel2D hα)

private def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (EuclideanSpace.single i (1 : ℝ))

private lemma coordCLM_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i v = v i := by
  simp [coordCLM, EuclideanSpace.inner_single_left]

private lemma integrable_gradient_besselKernel2D_coord {α : ℝ} (hα : 0 < α) (i : Fin 2) :
    Integrable (fun z ↦ gradient (besselKernel2D α) z i) := by
  simpa only [coordCLM_apply] using
    (coordCLM i).integrable_comp (integrable_gradient_besselKernel2D hα)

private lemma integral_norm_gradient_besselKernel2D_coord_le {α : ℝ} (hα : 0 < α) (i : Fin 2) :
    (∫ z, ‖gradient (besselKernel2D α) z i‖) ≤ ∫ z, ‖gradient (besselKernel2D α) z‖ :=
  integral_mono (integrable_gradient_besselKernel2D_coord hα i).norm
    (integrable_gradient_besselKernel2D hα).norm fun z ↦
      PiLp.norm_apply_le (gradient (besselKernel2D α) z) i

/-- Spatial convolution with the `i`-th partial derivative of the Bessel kernel,
`u ↦ ∂ᵢ B_α * u`, as a continuous linear operator on `HolderSpace (1 / 2)` over `ℝ² × [t₀, t₁]`.
-/
def besselGradConvHolderL {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α) (i : Fin 2) :
    TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ →L[ℝ]
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ :=
  spatialConvHolderL (fun z ↦ gradient (besselKernel2D α) z i)
    (integrable_gradient_besselKernel2D_coord hα i)

/-- Pointwise evaluation of `besselGradConvHolderL hα i u` at a slab point `p` equals the `i`-th
coordinate of `besselGradConv`. -/
theorem besselGradConvHolderL_apply {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α) (i : Fin 2)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ)
    (p : TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) :
    besselGradConvHolderL hα i u p =
      besselGradConv α
        (fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y (TauCeti.ParabolicSpaceTime.slabTime p)))
        (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin 2))).space i := by
  let x := (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin 2))).space
  let t := TauCeti.ParabolicSpaceTime.slabTime p
  have hsub : besselGradConv α (fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y t)) x =
      ∫ z, u (TauCeti.ParabolicSpaceTime.slabMk (x - z) t) •
        gradient (besselKernel2D α) z := by
    rw [besselGradConv_def]
    simpa only [sub_sub_cancel] using
      integral_sub_left_eq_self
        (fun z ↦ u (TauCeti.ParabolicSpaceTime.slabMk (x - z) t) •
          gradient (besselKernel2D α) z) volume x
  have hint : Integrable (fun z ↦ u (TauCeti.ParabolicSpaceTime.slabMk (x - z) t) •
      gradient (besselKernel2D α) z) := by
    have hcont : Continuous (fun z ↦ u (TauCeti.ParabolicSpaceTime.slabMk (x - z) t)) :=
      u.continuous.comp (TauCeti.ParabolicSpaceTime.continuous_slabMk.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const))
    refine ((integrable_gradient_besselKernel2D hα).norm.const_mul ‖u‖).mono'
      (hcont.aestronglyMeasurable.smul
        (integrable_gradient_besselKernel2D hα).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (u.norm_apply_le _) (norm_nonneg _)
  have hcomm := ((coordCLM i).integral_comp_comm hint).symm
  rw [coordCLM_apply, ← hsub] at hcomm
  rw [besselGradConvHolderL, spatialConvHolderL_apply]
  change (∫ z, (gradient (besselKernel2D α) z) i *
    u (TauCeti.ParabolicSpaceTime.slabMk (x - z) t)) = _
  rw [hcomm]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [map_smul, coordCLM_apply, smul_eq_mul, mul_comm]

/-- Pointwise evaluation of `besselGradConvHolderL hα i u` at `slabMk x t` equals the `i`-th
coordinate of `besselGradConv`. -/
theorem besselGradConvHolderL_apply_slabMk {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α) (i : Fin 2)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : Set.Icc t₀ t₁) :
    besselGradConvHolderL hα i u (TauCeti.ParabolicSpaceTime.slabMk x t) =
      besselGradConv α (fun y ↦ u (TauCeti.ParabolicSpaceTime.slabMk y t)) x i := by
  simpa using besselGradConvHolderL_apply hα i u (TauCeti.ParabolicSpaceTime.slabMk x t)

/-- Norm bound `‖besselGradConvHolderL hα i u‖ ≤ (∫ z, ‖∇ B_α(z)‖) * ‖u‖`. -/
theorem norm_besselGradConvHolderL_apply_le {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α) (i : Fin 2)
    (u : TauCeti.HolderSpace (1 / 2 : ℝ≥0)
      (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 2)) t₀ t₁) ℝ) :
    ‖besselGradConvHolderL (t₀ := t₀) (t₁ := t₁) hα i u‖ ≤
      (∫ z, ‖gradient (besselKernel2D α) z‖) * ‖u‖ :=
  (norm_spatialConvHolderL_apply_le (t₀ := t₀) (t₁ := t₁)
    (fun z ↦ gradient (besselKernel2D α) z i)
    (integrable_gradient_besselKernel2D_coord hα i) u).trans
    (mul_le_mul_of_nonneg_right (integral_norm_gradient_besselKernel2D_coord_le hα i)
      (norm_nonneg u))

/-- Operator norm bound `‖besselGradConvHolderL hα i‖ ≤ ∫ z, ‖∇ B_α(z)‖`. -/
theorem norm_besselGradConvHolderL_le {t₀ t₁ : ℝ} {α : ℝ} (hα : 0 < α) (i : Fin 2) :
    ‖besselGradConvHolderL (t₀ := t₀) (t₁ := t₁) hα i‖ ≤
      ∫ z, ‖gradient (besselKernel2D α) z‖ :=
  (norm_spatialConvHolderL_le (t₀ := t₀) (t₁ := t₁)
    (fun z ↦ gradient (besselKernel2D α) z i)
    (integrable_gradient_besselKernel2D_coord hα i)).trans
    (integral_norm_gradient_besselKernel2D_coord_le hα i)

/-! ### Short-time zero-trace parabolic interpolation -/

/-- If `u` vanishes on the initial time slice `t = t₀`, then its supremum norm on `ℝ² × [t₀, t₁]`
is bounded by `(t₁ - t₀) * ‖u‖`. -/
theorem norm_valueL_le_mul_of_trace_zero {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht}
    (hu₀ : ∀ x, u (TauCeti.ParabolicSpaceTime.slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0) :
    ‖TauCeti.ParabolicC2HolderSpace.valueL u‖ ≤ (t₁ - t₀) * ‖u‖ := by
  have hdt : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht.le
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hdt (norm_nonneg u))).2 fun p ↦ ?_
  let x := (p : TauCeti.ParabolicSpaceTime (EuclideanSpace ℝ (Fin 2))).space
  let t := TauCeti.ParabolicSpaceTime.slabTime p
  let g : ℝ → ℝ := TauCeti.ParabolicC2HolderSpace.timeExtension ht.le u x
  let g' : ℝ → ℝ := TauCeti.ParabolicC2HolderSpace.timeExtension ht.le
    (TauCeti.ParabolicC2HolderSpace.timeDerivL u) x
  have hmvt := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g')
    (fun s hs ↦ by
      have hg' : g' s = TauCeti.ParabolicC2HolderSpace.timeDerivL u
          (TauCeti.ParabolicSpaceTime.slabMk x ⟨s, hs⟩) :=
        TauCeti.ParabolicC2HolderSpace.timeExtension_of_mem ht.le _ x ⟨s, hs⟩
      rw [hg']
      exact u.hasTimeDerivWithinAt x ⟨s, hs⟩)
    (fun s _ ↦ (TauCeti.ParabolicC2HolderSpace.norm_timeExtension_holderSpace_le ht.le
      (TauCeti.ParabolicC2HolderSpace.timeDerivL u) s x).trans
      (TauCeti.ParabolicC2HolderSpace.norm_timeDerivL_le u))
    (left_mem_Icc.mpr ht.le) t.2
  have hgt : g t = TauCeti.ParabolicC2HolderSpace.valueL u p := by
    dsimp only [g, x, t]
    rw [TauCeti.ParabolicC2HolderSpace.timeExtension_of_mem,
      TauCeti.ParabolicSpaceTime.slabMk_space_slabTime,
      TauCeti.ParabolicC2HolderSpace.valueL_apply]
  have hg0 : g t₀ = 0 :=
    (TauCeti.ParabolicC2HolderSpace.timeExtension_of_mem ht.le u x
      ⟨t₀, left_mem_Icc.mpr ht.le⟩).trans (hu₀ x)
  have htd : ‖(t : ℝ) - t₀‖ ≤ t₁ - t₀ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.1)]
    exact sub_le_sub_right t.2.2 t₀
  calc ‖TauCeti.ParabolicC2HolderSpace.valueL u p‖
      = ‖g t - g t₀‖ := by rw [hgt, hg0, sub_zero]
    _ ≤ ‖u‖ * ‖(t : ℝ) - t₀‖ := hmvt
    _ ≤ ‖u‖ * (t₁ - t₀) := mul_le_mul_of_nonneg_left htd (norm_nonneg u)
    _ = (t₁ - t₀) * ‖u‖ := mul_comm _ _

/-- For `t₁ - t₀ ≤ 1` and vanishing initial trace on `t = t₀`, the lower-order parabolic
`HolderSpace (1 / 2)` norms satisfy `‖u‖_{1/2,par} + ‖D_x u‖_{1/2,par} ≤ 24 (t₁ - t₀)^(1/4) ‖u‖`.
-/
theorem norm_valueHolderL_add_norm_spatialFDerivHolderL_le_of_trace_zero {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht}
    (hdt : t₁ - t₀ ≤ 1)
    (hu₀ : ∀ x, u (TauCeti.ParabolicSpaceTime.slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0) :
    ‖TauCeti.ParabolicC2HolderSpace.valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖ +
      ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL
        (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖ ≤
      24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * ‖u‖ := by
  set Δ : ℝ := t₁ - t₀
  have hΔ : 0 < Δ := sub_pos.mpr ht
  set ε : ℝ := Δ ^ (1 / 2 : ℝ)
  have hε : 0 < ε := Real.rpow_pos_of_pos hΔ _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one hΔ.le hdt (by norm_num)
  have hinterp := TauCeti.ParabolicC2HolderSpace.norm_valueHolderL_add_norm_spatialFDerivHolderL_le
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u hε hε₁
  have hval := norm_valueL_le_mul_of_trace_zero hu₀
  have hpow1 : ε ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) = Δ ^ (1 / 4 : ℝ) := by
    dsimp only [ε]
    rw [← Real.rpow_mul hΔ.le]
    congr 1
    norm_num
  have hpow2 : ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * Δ = Δ ^ (1 / 4 : ℝ) := by
    dsimp only [ε]
    rw [← Real.rpow_mul hΔ.le]
    conv_rhs => rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * -(1 + ((1 / 2 : ℝ≥0) : ℝ)) + 1 by norm_num]
    rw [Real.rpow_add hΔ, Real.rpow_one]
  calc ‖TauCeti.ParabolicC2HolderSpace.valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖ +
        ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL
          (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖
      ≤ 7 * ε ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) * ‖u‖ +
          17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * ‖TauCeti.ParabolicC2HolderSpace.valueL u‖ :=
        hinterp
    _ ≤ 7 * ε ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)) * ‖u‖ +
          17 * ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * (Δ * ‖u‖) := by
        gcongr
    _ = 7 * (ε ^ (1 - ((1 / 2 : ℝ≥0) : ℝ))) * ‖u‖ +
          17 * (ε ^ (-(1 + ((1 / 2 : ℝ≥0) : ℝ))) * Δ) * ‖u‖ := by ring
    _ = 24 * Δ ^ (1 / 4 : ℝ) * ‖u‖ := by
        rw [hpow1, hpow2]
        ring

/-- For every `η > 0`, there exists `δ ∈ (0, 1]` such that on every slab `[t₀, t₁]` of length
`t₁ - t₀ ≤ δ`, every `u ∈ ParabolicC2HolderSpace (1 / 2)` with zero initial trace at `t₀`
satisfies `‖u‖_{1/2,par} + ‖D_x u‖_{1/2,par} ≤ η * ‖u‖`. -/
theorem exists_delta_norm_valueHolderL_add_norm_spatialFDerivHolderL_le {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ δ →
      ∀ u : TauCeti.ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ ht,
        (∀ x, u (TauCeti.ParabolicSpaceTime.slabMk x ⟨t₀, left_mem_Icc.mpr ht.le⟩) = 0) →
        ‖TauCeti.ParabolicC2HolderSpace.valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖ +
          ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL
            (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖ ≤ η * ‖u‖ := by
  refine ⟨min 1 ((η / 24) ^ 4), ⟨lt_min zero_lt_one (pow_pos (by positivity) 4), min_le_left _ _⟩,
    ?_⟩
  intro t₀ t₁ ht hδ u hu₀
  have hdt1 : t₁ - t₀ ≤ 1 := hδ.trans (min_le_left _ _)
  have hdt2 : t₁ - t₀ ≤ (η / 24) ^ 4 := hδ.trans (min_le_right _ _)
  have hrpow : (t₁ - t₀) ^ (1 / 4 : ℝ) ≤ η / 24 := by
    calc (t₁ - t₀) ^ (1 / 4 : ℝ)
        ≤ ((η / 24) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (sub_nonneg.mpr ht.le) hdt2 (by norm_num)
      _ = η / 24 := by
          rw [← Real.rpow_natCast (η / 24) 4, ← Real.rpow_mul (by positivity)]
          norm_num
  calc ‖TauCeti.ParabolicC2HolderSpace.valueHolderL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖ +
        ‖TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL
          (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) u‖
      ≤ 24 * (t₁ - t₀) ^ (1 / 4 : ℝ) * ‖u‖ :=
        norm_valueHolderL_add_norm_spatialFDerivHolderL_le_of_trace_zero hdt1 hu₀
    _ ≤ 24 * (η / 24) * ‖u‖ := by gcongr
    _ = η * ‖u‖ := by ring

end Papers.arxiv_2506_19582

end
