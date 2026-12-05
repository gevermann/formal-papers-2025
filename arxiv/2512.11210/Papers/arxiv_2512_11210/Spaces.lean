module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2512_11210.FourierWiener
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Spatial Function, Pseudomeasure, and Radon Measure Spaces

This module develops the spatial function and distribution spaces from Sections
`functionSpacesOperatorEstimates` and `convergenceSection` of `arXiv:2512.11210v1` under standard
Lean axioms: `VecWienerSpace`, `WienerC1Space` (with classical partial derivatives `spatialPartial`,
`spatialGrad`, and periodic Fréchet derivative `hasFDerivAt_periodicLift`), `PseudomeasureSpace`
(with isometric $(B_0)^\ast$ duality via `dualPairing` and positive-$\beta$ Wiener synthesis), and
`BoundedRadonMeasure` (with $PM^0$ embedding, weak-$\ast$ convergence `TendstoWeakStarBM`, and
exact $\|\delta_0 - \delta_\varepsilon\|_{PM^0} = 2$ Dirac mass separation).

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2512_11210

/-! ### 1. Vector-Valued Weighted Wiener Space $(B_\beta(\mathbb{T}^d))^d$ -/

/-- The $d$-component vector-valued Wiener space $(B_\beta(\mathbb{T}^d))^d$ with $\ell^1$ norm. -/
abbrev VecWienerSpace (d : ℕ) (β : ℝ) : Type := PiLp 1 fun _ : Fin d ↦ WienerSpace d β

namespace VecWienerSpace
variable {d : ℕ} {β : ℝ}

/-- Construct an element of `VecWienerSpace d β` from its coordinate functions. -/
def ofFn (f : Fin d → WienerSpace d β) : VecWienerSpace d β := WithLp.toLp 1 f

@[simp] theorem ofFn_apply (f : Fin d → WienerSpace d β) (i : Fin d) : ofFn f i = f i := by rfl
theorem norm_eq_sum (v : VecWienerSpace d β) : ‖v‖ = ∑ i : Fin d, ‖v i‖ := PiLp.norm_eq_of_L1 v
theorem norm_apply_le (v : VecWienerSpace d β) (i : Fin d) : ‖v i‖ ≤ ‖v‖ := by
  rw [norm_eq_sum]; exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ i)
end VecWienerSpace

/-! ### 2. First-Derivative Weighted Wiener Algebra $B_{1,\beta}(\mathbb{T}^d)$ -/

/-- The first-derivative weighted Wiener space $B_{1,\beta}(\mathbb{T}^d)$ with weight
$(1 + |k|) e^{\beta |k|}$. -/
structure WienerC1Space (d : ℕ) (β : ℝ) where
  /-- The underlying continuous real-valued function on `Torus d`. -/
  toContinuousMap : C(Torus d, ℝ)
  /-- Summability of the $(1 + |k|) e^{\beta |k|}$-weighted Fourier coefficients. -/
  summable_fourierCoeff : Summable fun k : Fin d → ℤ ↦
    (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff toContinuousMap k‖

namespace WienerC1Space
variable {d : ℕ} {β : ℝ}

instance instFunLike : FunLike (WienerC1Space d β) (Torus d) ℝ where
  coe f := f.toContinuousMap
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

@[ext] theorem ext {f g : WienerC1Space d β} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
@[simp] theorem coe_toContinuousMap (f : WienerC1Space d β) :
    (f.toContinuousMap : Torus d → ℝ) = f := by rfl
@[simp] theorem mk_apply (u : C(Torus d, ℝ))
    (hu : Summable fun k : Fin d → ℤ ↦
      (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff u k‖)
    (x : Torus d) : (⟨u, hu⟩ : WienerC1Space d β) x = u x := by rfl

theorem continuous (f : WienerC1Space d β) : Continuous f := f.toContinuousMap.continuous
theorem integrable (f : WienerC1Space d β) : Integrable f (torusHaar d) :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
theorem summable_weight_mul_fourierCoeff (f : WienerC1Space d β) : Summable fun k : Fin d → ℤ ↦
    (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ :=
  f.summable_fourierCoeff

private def c1Weight (β : ℝ) (k : Fin d → ℤ) : ℝ := (1 + freqNorm k) * Real.exp (β * freqNorm k)
private lemma c1Weight_nonneg (β : ℝ) (k : Fin d → ℤ) : 0 ≤ c1Weight β k :=
  mul_nonneg (by linarith [freqNorm_nonneg k]) (Real.exp_nonneg _)
private lemma c1Weight_pos (β : ℝ) (k : Fin d → ℤ) : 0 < c1Weight β k :=
  mul_pos (by linarith [freqNorm_nonneg k]) (Real.exp_pos _)
private lemma c1Weight_neg (β : ℝ) (k : Fin d → ℤ) : c1Weight β (-k) = c1Weight β k := by
  simp [c1Weight]
private lemma exp_le_c1Weight_raw (β : ℝ) (k : Fin d → ℤ) :
    Real.exp (β * freqNorm k) ≤ (1 + freqNorm k) * Real.exp (β * freqNorm k) := by
  have h1 : (1 : ℝ) ≤ 1 + freqNorm k := le_add_of_nonneg_right (freqNorm_nonneg k)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (β * freqNorm k))
private lemma one_le_c1Weight_raw {β : ℝ} (hβ : 0 ≤ β) (k : Fin d → ℤ) :
    1 ≤ (1 + freqNorm k) * Real.exp (β * freqNorm k) :=
  (Real.one_le_exp (mul_nonneg hβ (freqNorm_nonneg k))).trans (exp_le_c1Weight_raw β k)
private lemma c1Weight_mono {β β' : ℝ} (h : β ≤ β') (k : Fin d → ℤ) :
    (1 + freqNorm k) * Real.exp (β * freqNorm k) ≤
      (1 + freqNorm k) * Real.exp (β' * freqNorm k) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (freqNorm_nonneg k)))
    (by linarith [freqNorm_nonneg k])

theorem summable_exp_mul_fourierCoeff (f : WienerC1Space d β) :
    Summable fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_right (exp_le_c1Weight_raw β k) (norm_nonneg _))
    f.summable_weight_mul_fourierCoeff

theorem summable_norm_fourierCoeff (f : WienerC1Space d β) (hβ : 0 ≤ β) :
    Summable fun k : Fin d → ℤ ↦ ‖torusFourierCoeff f k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
    have h := mul_le_mul_of_nonneg_right (one_le_c1Weight_raw hβ k)
      (norm_nonneg (torusFourierCoeff f k))
    rwa [one_mul] at h) f.summable_weight_mul_fourierCoeff

theorem ext_fourierCoeff {f g : WienerC1Space d β}
    (h : torusFourierCoeff f = torusFourierCoeff g) : f = g := by
  have hC : f.toContinuousMap = g.toContinuousMap := eq_of_torusFourierCoeff_eq h
  ext x; exact DFunLike.congr_fun hC x

instance instZero : Zero (WienerC1Space d β) where zero := ⟨0, by simp [torusFourierCoeff_zero_fn]⟩
@[simp] theorem zero_apply (x : Torus d) : (0 : WienerC1Space d β) x = 0 := by rfl
@[simp] theorem coe_zero : ((0 : WienerC1Space d β) : Torus d → ℝ) = 0 := by rfl

instance instAdd : Add (WienerC1Space d β) where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (c1Weight_nonneg β k) (norm_nonneg _))
      (fun k ↦ ?_) (f.summable_weight_mul_fourierCoeff.add g.summable_weight_mul_fourierCoeff)
    change c1Weight β k * ‖torusFourierCoeff (⇑f + ⇑g) k‖ ≤ _
    rw [torusFourierCoeff_add f.integrable g.integrable k]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (c1Weight_nonneg β k)).trans_eq
      (mul_add _ _ _)⟩
@[simp] theorem add_apply (f g : WienerC1Space d β) (x : Torus d) : (f + g) x = f x + g x := by rfl
@[simp] theorem coe_add (f g : WienerC1Space d β) : (⇑(f + g) : Torus d → ℝ) = ⇑f + ⇑g := by rfl

instance instNeg : Neg (WienerC1Space d β) where
  neg f := ⟨-f.toContinuousMap, by
    refine f.summable_weight_mul_fourierCoeff.congr fun k ↦ ?_
    change c1Weight β k * ‖torusFourierCoeff (⇑f) k‖ = c1Weight β k * ‖torusFourierCoeff (-⇑f) k‖
    rw [torusFourierCoeff_neg, norm_neg]⟩
@[simp] theorem neg_apply (f : WienerC1Space d β) (x : Torus d) : (-f) x = -f x := by rfl
@[simp] theorem coe_neg (f : WienerC1Space d β) : (⇑(-f) : Torus d → ℝ) = -⇑f := by rfl

instance instSub : Sub (WienerC1Space d β) where sub f g := f + -g
@[simp] theorem sub_apply (f g : WienerC1Space d β) (x : Torus d) : (f - g) x = f x - g x :=
  (sub_eq_add_neg (f x) (g x)).symm
@[simp] theorem coe_sub (f g : WienerC1Space d β) : (⇑(f - g) : Torus d → ℝ) = ⇑f - ⇑g := by
  ext x; exact sub_apply f g x

instance instSMulReal : SMul ℝ (WienerC1Space d β) where
  smul c f := ⟨c • f.toContinuousMap, by
    refine (f.summable_weight_mul_fourierCoeff.mul_left |c|).congr fun k ↦ ?_
    change |c| * (c1Weight β k * ‖torusFourierCoeff (⇑f) k‖) =
      c1Weight β k * ‖torusFourierCoeff (c • ⇑f) k‖
    rw [torusFourierCoeff_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring⟩
@[simp] theorem smul_apply (c : ℝ) (f : WienerC1Space d β) (x : Torus d) :
    (c • f) x = c * f x := by rfl
@[simp] theorem coe_smul (c : ℝ) (f : WienerC1Space d β) :
    (⇑(c • f) : Torus d → ℝ) = c • ⇑f := by rfl

instance instSMulNat : SMul ℕ (WienerC1Space d β) where smul n f := (n : ℝ) • f
instance instSMulInt : SMul ℤ (WienerC1Space d β) where smul n f := (n : ℝ) • f
instance instAddCommGroup : AddCommGroup (WienerC1Space d β) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ by ext x; change (n : ℝ) * f x = n • f x; rw [nsmul_eq_mul])
    (fun f n ↦ by ext x; change (n : ℝ) * f x = n • f x; rw [zsmul_eq_mul])
instance instModule : Module ℝ (WienerC1Space d β) :=
  Function.Injective.module ℝ
    { toFun := fun f : WienerC1Space d β ↦ (f : Torus d → ℝ), map_zero' := coe_zero,
      map_add' := coe_add } DFunLike.coe_injective coe_smul

/-- The $B_{1,\beta}$ norm $\sum_{k \in \mathbb{Z}^d} (1 + |k|) e^{\beta |k|} |\hat{f}_k|$. -/
instance instNorm : Norm (WienerC1Space d β) where
  norm f := ∑' k : Fin d → ℤ, (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖

theorem norm_def (f : WienerC1Space d β) : ‖f‖ =
    ∑' k : Fin d → ℤ, (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ := by
  rfl

theorem normedSpaceCore : NormedSpace.Core ℝ (WienerC1Space d β) where
  norm_nonneg _ := tsum_nonneg fun k ↦ mul_nonneg (c1Weight_nonneg β k) (norm_nonneg _)
  norm_smul c f := by
    rw [norm_def, norm_def, Real.norm_eq_abs,
      ← f.summable_weight_mul_fourierCoeff.tsum_mul_left |c|]
    congr 1 with k
    rw [coe_smul, torusFourierCoeff_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def,
      ← f.summable_weight_mul_fourierCoeff.tsum_add g.summable_weight_mul_fourierCoeff]
    refine (f + g).summable_weight_mul_fourierCoeff.tsum_le_tsum (fun k ↦ ?_)
      (f.summable_weight_mul_fourierCoeff.add g.summable_weight_mul_fourierCoeff)
    rw [coe_add, torusFourierCoeff_add f.integrable g.integrable k, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (c1Weight_nonneg β k)
  norm_eq_zero_iff f := by
    refine ⟨fun h0 ↦ ext_fourierCoeff (funext fun k ↦ ?_), fun hf ↦ by subst hf; simp [norm_def]⟩
    have hle : (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ ≤ ‖f‖ :=
      f.summable_weight_mul_fourierCoeff.le_tsum k fun j _ ↦
        mul_nonneg (c1Weight_nonneg β j) (norm_nonneg _)
    rw [h0] at hle
    have heq := le_antisymm hle (mul_nonneg (c1Weight_nonneg β k) (norm_nonneg _))
    rw [coe_zero, torusFourierCoeff_zero_fn]
    exact norm_eq_zero.1 ((mul_eq_zero.1 heq).resolve_left (c1Weight_pos β k).ne')

instance instNormedAddCommGroup : NormedAddCommGroup (WienerC1Space d β) := .ofCore normedSpaceCore
instance instNormedSpace : NormedSpace ℝ (WienerC1Space d β) := .ofCore normedSpaceCore

instance instOne : One (WienerC1Space d β) where
  one := ⟨1, by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := fun h ↦ hk (Finset.mem_singleton.2 h)
    have h1 : (fun x : Torus d ↦ ((1 : C(Torus d, ℝ)) x : ℂ)) = torusFourier 0 := by ext x; simp
    rw [torusFourierCoeff_eq_torusFourierCoeffC, h1, torusFourierCoeffC_torusFourier,
      Pi.single_eq_of_ne hk0, norm_zero, mul_zero]⟩
@[simp] theorem one_apply (x : Torus d) : (1 : WienerC1Space d β) x = 1 := by rfl

theorem torusFourierCoeff_one (k : Fin d → ℤ) :
    torusFourierCoeff ((1 : WienerC1Space d β) : Torus d → ℝ) k =
      (Pi.single 0 1 : (Fin d → ℤ) → ℂ) k := by
  have h1 : (fun x : Torus d ↦ ((1 : WienerC1Space d β) x : ℂ)) = torusFourier 0 := by ext x; simp
  rw [torusFourierCoeff_eq_torusFourierCoeffC, h1, torusFourierCoeffC_torusFourier]
theorem norm_one_eq : ‖(1 : WienerC1Space d β)‖ = 1 := by
  rw [norm_def, tsum_eq_single (0 : Fin d → ℤ)]
  · rw [torusFourierCoeff_one (β := β), Pi.single_eq_same, freqNorm_zero, add_zero, mul_zero,
      Real.exp_zero, norm_one, mul_one, mul_one]
  · intro k hk; rw [torusFourierCoeff_one (β := β), Pi.single_eq_of_ne hk, norm_zero, mul_zero]
instance instNormOneClass : NormOneClass (WienerC1Space d β) where norm_one := norm_one_eq

private lemma summable_norm_c1Mul (f : WienerC1Space d β) :
    Summable fun k : Fin d → ℤ ↦ ‖(c1Weight β k : ℂ) * torusFourierCoeff f k‖ :=
  f.summable_weight_mul_fourierCoeff.congr fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (c1Weight_nonneg β k)]; rfl
private lemma conj_c1Mul (f : WienerC1Space d β) (k : Fin d → ℤ) :
    (c1Weight β (-k) : ℂ) * torusFourierCoeff f (-k) =
      conj ((c1Weight β k : ℂ) * torusFourierCoeff f k) := by
  rw [c1Weight_neg, torusFourierCoeff_neg_freq, map_mul, conj_ofReal]
private def toWienerZeroRaw (f : WienerC1Space d β) : WienerSpace d 0 :=
  ⟨synthesizeRealContinuous (fun k ↦ (c1Weight β k : ℂ) * torusFourierCoeff f k)
      (summable_norm_c1Mul f), by
    rw [torusFourierCoeff_synthesizeRealContinuous (summable_norm_c1Mul f) (conj_c1Mul f)]
    simpa [zero_mul, Real.exp_zero] using summable_norm_c1Mul f⟩
private lemma coeff_toWienerZeroRaw (f : WienerC1Space d β) (k : Fin d → ℤ) :
    torusFourierCoeff (toWienerZeroRaw f) k = (c1Weight β k : ℂ) * torusFourierCoeff f k :=
  congr_fun (torusFourierCoeff_synthesizeRealContinuous (summable_norm_c1Mul f) (conj_c1Mul f)) k
private lemma summable_norm_c1Inv {β : ℝ} (hβ : 0 ≤ β) (g : WienerSpace d 0) :
    Summable fun k : Fin d → ℤ ↦ ‖((c1Weight β k)⁻¹ : ℂ) * torusFourierCoeff g k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (c1Weight_nonneg β k)]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (one_le_c1Weight_raw hβ k))
      (norm_nonneg _)).trans_eq (one_mul _)) (g.summable_norm_fourierCoeff le_rfl)
private lemma conj_c1Inv (β : ℝ) (g : WienerSpace d 0) (k : Fin d → ℤ) :
    ((c1Weight β (-k))⁻¹ : ℂ) * torusFourierCoeff g (-k) =
      conj (((c1Weight β k)⁻¹ : ℂ) * torusFourierCoeff g k) := by
  rw [c1Weight_neg, torusFourierCoeff_neg_freq, map_mul, map_inv₀, conj_ofReal]
private def ofWienerZeroRaw {β : ℝ} (hβ : 0 ≤ β) (g : WienerSpace d 0) : WienerC1Space d β :=
  ⟨synthesizeRealContinuous (fun k ↦ ((c1Weight β k)⁻¹ : ℂ) * torusFourierCoeff g k)
      (summable_norm_c1Inv hβ g), by
    rw [torusFourierCoeff_synthesizeRealContinuous (summable_norm_c1Inv hβ g) (conj_c1Inv β g)]
    refine (g.summable_norm_fourierCoeff le_rfl).congr fun k ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (c1Weight_nonneg β k)]
    change ‖torusFourierCoeff g k‖ = c1Weight β k * ((c1Weight β k)⁻¹ * ‖torusFourierCoeff g k‖)
    rw [← mul_assoc, mul_inv_cancel₀ (c1Weight_pos β k).ne', one_mul]⟩
private lemma coeff_ofWienerZeroRaw {β : ℝ} (hβ : 0 ≤ β) (g : WienerSpace d 0) (k : Fin d → ℤ) :
    torusFourierCoeff (ofWienerZeroRaw hβ g) k = ((c1Weight β k)⁻¹ : ℂ) * torusFourierCoeff g k :=
  congr_fun (torusFourierCoeff_synthesizeRealContinuous
    (summable_norm_c1Inv hβ g) (conj_c1Inv β g)) k
private def toWienerZeroEquiv (hβ : 0 ≤ β) : WienerC1Space d β ≃ₗᵢ[ℝ] WienerSpace d 0 where
  toFun := toWienerZeroRaw
  invFun := ofWienerZeroRaw hβ
  map_add' f g := WienerSpace.ext_fourierCoeff <| funext fun k ↦ by
    change torusFourierCoeff (toWienerZeroRaw (f + g)) k =
      torusFourierCoeff (⇑(toWienerZeroRaw f + toWienerZeroRaw g)) k
    rw [WienerSpace.coe_add, torusFourierCoeff_add (WienerSpace.integrable _)
      (WienerSpace.integrable _) k, coeff_toWienerZeroRaw, coeff_toWienerZeroRaw,
      coeff_toWienerZeroRaw, coe_add, torusFourierCoeff_add f.integrable g.integrable k, mul_add]
  map_smul' r f := WienerSpace.ext_fourierCoeff <| funext fun k ↦ by
    change torusFourierCoeff (toWienerZeroRaw (r • f)) k =
      torusFourierCoeff (⇑(r • toWienerZeroRaw f)) k
    rw [WienerSpace.coe_smul, torusFourierCoeff_smul, coeff_toWienerZeroRaw,
      coeff_toWienerZeroRaw, coe_smul, torusFourierCoeff_smul]; ring
  left_inv f := ext_fourierCoeff <| funext fun k ↦ by
    have hw0 : (c1Weight β k : ℂ) ≠ 0 := by exact_mod_cast (c1Weight_pos β k).ne'
    rw [coeff_ofWienerZeroRaw, coeff_toWienerZeroRaw, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  right_inv g := WienerSpace.ext_fourierCoeff <| funext fun k ↦ by
    have hw0 : (c1Weight β k : ℂ) ≠ 0 := by exact_mod_cast (c1Weight_pos β k).ne'
    rw [coeff_toWienerZeroRaw, coeff_ofWienerZeroRaw, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
  norm_map' f := by
    change ‖toWienerZeroRaw f‖ = ‖f‖; rw [WienerSpace.norm_def, norm_def]; congr 1 with k
    rw [zero_mul, Real.exp_zero, one_mul, coeff_toWienerZeroRaw, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (c1Weight_nonneg β k)]; rfl

/-- Linear isometry equivalence between `WienerC1Space d β` ($\beta \ge 0$) and
`WienerSpace.hermitianL1Subspace d`. -/
def toWeightedLpEquiv (hβ : 0 ≤ β) :
    WienerC1Space d β ≃ₗᵢ[ℝ] WienerSpace.hermitianL1Subspace d :=
  (toWienerZeroEquiv hβ).trans (WienerSpace.toWeightedLpEquiv le_rfl)
theorem completeSpace_of_nonneg (hβ : 0 ≤ β) : CompleteSpace (WienerC1Space d β) :=
  ((toWienerZeroEquiv (d := d) hβ).isometry.isUniformInducing.completeSpace_congr
    (toWienerZeroEquiv (d := d) hβ).surjective).2 inferInstance
instance instCompleteSpaceZero : CompleteSpace (WienerC1Space d 0) := completeSpace_of_nonneg le_rfl
instance instCompleteSpaceOfFact [hβ : Fact (0 ≤ β)] : CompleteSpace (WienerC1Space d β) :=
  completeSpace_of_nonneg hβ.out

private lemma c1Weight_submul {β : ℝ} (hβ : 0 ≤ β) (k j : Fin d → ℤ) :
    c1Weight β k ≤ c1Weight β (k - j) * c1Weight β j := by
  have h1 : 1 + freqNorm k ≤ (1 + freqNorm (k - j)) * (1 + freqNorm j) := by
    nlinarith [freqNorm_le_sub_add k j, mul_nonneg (freqNorm_nonneg (k - j)) (freqNorm_nonneg j)]
  have h2 : Real.exp (β * freqNorm k) ≤
      Real.exp (β * freqNorm (k - j)) * Real.exp (β * freqNorm j) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [freqNorm_le_sub_add k j])
  dsimp only [c1Weight]
  exact (mul_le_mul h1 h2 (Real.exp_nonneg _)
    (mul_nonneg (by linarith [freqNorm_nonneg (k - j)])
      (by linarith [freqNorm_nonneg j]))).trans_eq (by ring)

/-- Pointwise multiplication in $B_{1,\beta}$ for $\beta \ge 0$. -/
def mulOfNonneg (hβ : 0 ≤ β) (f g : WienerC1Space d β) : WienerC1Space d β :=
  ⟨f.toContinuousMap * g.toContinuousMap, by
    have hconv := summable_and_tsum_convolution_le_of_submultiplicative
      (w := c1Weight β) (c1Weight_nonneg β) (c1Weight_submul hβ)
      f.summable_weight_mul_fourierCoeff g.summable_weight_mul_fourierCoeff
    refine hconv.1.congr fun k ↦ ?_
    rw [torusFourierCoeff_mul (f.summable_norm_fourierCoeff hβ)
      (g.summable_norm_fourierCoeff hβ) k]; rfl⟩
@[simp] theorem mulOfNonneg_apply (hβ : 0 ≤ β) (f g : WienerC1Space d β) (x : Torus d) :
    mulOfNonneg hβ f g x = f x * g x := by rfl
theorem norm_mulOfNonneg_le (hβ : 0 ≤ β) (f g : WienerC1Space d β) :
    ‖mulOfNonneg hβ f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hconv := summable_and_tsum_convolution_le_of_submultiplicative
    (w := c1Weight β) (c1Weight_nonneg β) (c1Weight_submul hβ)
    f.summable_weight_mul_fourierCoeff g.summable_weight_mul_fourierCoeff
  rw [norm_def, norm_def, norm_def]; refine le_trans (le_of_eq ?_) hconv.2; congr 1 with k
  change c1Weight β k * ‖torusFourierCoeff (f.toContinuousMap * g.toContinuousMap) k‖ = _
  rw [torusFourierCoeff_mul (f.summable_norm_fourierCoeff hβ)
    (g.summable_norm_fourierCoeff hβ) k]; rfl

instance instMulOfFact [hβ : Fact (0 ≤ β)] : Mul (WienerC1Space d β) where mul := mulOfNonneg hβ.out
@[simp] theorem mul_apply [Fact (0 ≤ β)] (f g : WienerC1Space d β) (x : Torus d) :
    (f * g) x = f x * g x := by rfl
instance instCommRingOfFact [Fact (0 ≤ β)] : CommRing (WienerC1Space d β) where
  mul_assoc a b c := by ext x; exact mul_assoc (a x) (b x) (c x)
  one_mul a := by ext x; exact one_mul (a x)
  mul_one a := by ext x; exact mul_one (a x)
  left_distrib a b c := by ext x; exact mul_add (a x) (b x) (c x)
  right_distrib a b c := by ext x; exact add_mul (a x) (b x) (c x)
  mul_comm a b := by ext x; exact mul_comm (a x) (b x)
  zero_mul a := by ext x; exact zero_mul (a x)
  mul_zero a := by ext x; exact mul_zero (a x)
instance instNormedCommRingOfFact [hβ : Fact (0 ≤ β)] : NormedCommRing (WienerC1Space d β) where
  dist_eq _ _ := dist_eq_norm_neg_add _ _
  norm_mul_le := norm_mulOfNonneg_le hβ.out
instance instAlgebraOfFact [Fact (0 ≤ β)] : Algebra ℝ (WienerC1Space d β) :=
  Algebra.ofModule (fun r f g ↦ by ext x; exact mul_assoc r (f x) (g x))
    (fun r f g ↦ by ext x; exact mul_left_comm (f x) r (g x))
instance instNormedAlgebraOfFact [Fact (0 ≤ β)] : NormedAlgebra ℝ (WienerC1Space d β) where
  norm_smul_le r f := (normedSpaceCore.norm_smul r f).le

/-- Underlying contractive inclusion $B_{1,\beta} \to B_\beta$. -/
def toWienerSpace (f : WienerC1Space d β) : WienerSpace d β :=
  ⟨f.toContinuousMap, f.summable_exp_mul_fourierCoeff⟩
@[simp] theorem toWienerSpace_apply (f : WienerC1Space d β) (x : Torus d) :
    f.toWienerSpace x = f x := by rfl
theorem norm_toWienerSpace_le (f : WienerC1Space d β) : ‖f.toWienerSpace‖ ≤ ‖f‖ :=
  f.toWienerSpace.summable_exp_mul_fourierCoeff.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (exp_le_c1Weight_raw β k) (norm_nonneg _))
    f.summable_weight_mul_fourierCoeff

/-- Contractive continuous linear embedding $B_{1,\beta} \toL[\mathbb{R}] B_\beta$. -/
def toWienerSpaceCLM (d : ℕ) (β : ℝ) : WienerC1Space d β →L[ℝ] WienerSpace d β :=
  LinearMap.mkContinuous
    { toFun := toWienerSpace
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    1 fun f ↦ by simpa using norm_toWienerSpace_le f
@[simp] theorem toWienerSpaceCLM_apply (d : ℕ) (β : ℝ) (f : WienerC1Space d β) (x : Torus d) :
    toWienerSpaceCLM d β f x = f x := by rfl
theorem norm_toWienerSpaceCLM_apply_le (d : ℕ) (β : ℝ) (f : WienerC1Space d β) :
    ‖toWienerSpaceCLM d β f‖ ≤ ‖f‖ := norm_toWienerSpace_le f

/-- Continuous inclusion $B_{1,\beta'} \to B_{1,\beta}$ for $\beta \le \beta'$. -/
def castLE {β β' : ℝ} (h : β ≤ β') (f : WienerC1Space d β') : WienerC1Space d β :=
  ⟨f.toContinuousMap, by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (c1Weight_nonneg β k) (norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (c1Weight_mono h k) (norm_nonneg _))
      f.summable_weight_mul_fourierCoeff⟩
@[simp] theorem castLE_apply {β β' : ℝ} (h : β ≤ β') (f : WienerC1Space d β') (x : Torus d) :
    castLE h f x = f x := by rfl
theorem norm_castLE_le {β β' : ℝ} (h : β ≤ β') (f : WienerC1Space d β') : ‖castLE h f‖ ≤ ‖f‖ :=
  (castLE h f).summable_weight_mul_fourierCoeff.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (c1Weight_mono h k) (norm_nonneg _))
    f.summable_weight_mul_fourierCoeff

/-- Contractive continuous linear inclusion $B_{1,\beta'} \toL[\mathbb{R}] B_{1,\beta}$. -/
def castLECLM {β β' : ℝ} (h : β ≤ β') : WienerC1Space d β' →L[ℝ] WienerC1Space d β :=
  LinearMap.mkContinuous
    { toFun := castLE h
      map_add' := fun f g ↦ by ext x; exact add_apply f g x
      map_smul' := fun r f ↦ by ext x; exact smul_apply r f x }
    1 fun f ↦ by simpa using norm_castLE_le h f
@[simp] theorem castLECLM_apply {β β' : ℝ} (h : β ≤ β') (f : WienerC1Space d β') (x : Torus d) :
    castLECLM h f x = f x := by rfl
end WienerC1Space

/-! ### 3. Classical Spatial Derivatives, Gradient, and Periodic Fréchet Derivative -/

private lemma exp_mul_coord_le_weight {d : ℕ} {β : ℝ} (f : WienerC1Space d β) (j : Fin d)
    (k : Fin d → ℤ) :
    Real.exp (β * freqNorm k) * ‖Complex.I * (k j : ℂ) * torusFourierCoeff f k‖ ≤
      (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  have hk := (abs_coord_le_freqNorm k j).trans (le_add_of_nonneg_left zero_le_one)
  calc Real.exp (β * freqNorm k) * (|(k j : ℝ)| * ‖torusFourierCoeff f k‖)
      = |(k j : ℝ)| * Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ := by ring
    _ ≤ (1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (Real.exp_nonneg _))
          (norm_nonneg _)
private lemma summable_exp_mul_coord_fourierCoeff {d : ℕ} {β : ℝ} (f : WienerC1Space d β)
    (j : Fin d) : Summable fun k : Fin d → ℤ ↦
      Real.exp (β * freqNorm k) * ‖Complex.I * (k j : ℂ) * torusFourierCoeff f k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (exp_mul_coord_le_weight f j) f.summable_weight_mul_fourierCoeff
private lemma summable_norm_coord_fourierCoeff {d : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (f : WienerC1Space d β) (j : Fin d) :
    Summable fun k : Fin d → ℤ ↦ ‖Complex.I * (k j : ℂ) * torusFourierCoeff f k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
    have h := mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg hβ (freqNorm_nonneg k)))
      (norm_nonneg (Complex.I * (k j : ℂ) * torusFourierCoeff f k))
    rwa [one_mul] at h) (summable_exp_mul_coord_fourierCoeff f j)
private lemma conj_coord_fourierCoeff {d : ℕ} {β : ℝ} (f : WienerC1Space d β) (j : Fin d)
    (k : Fin d → ℤ) :
    Complex.I * ((-k) j : ℂ) * torusFourierCoeff f (-k) =
      conj (Complex.I * (k j : ℂ) * torusFourierCoeff f k) := by
  rw [Pi.neg_apply, Int.cast_neg, torusFourierCoeff_neg_freq, map_mul, map_mul,
    Complex.conj_I, map_intCast]; ring
private def spatialPartialRaw {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (j : Fin d)
    (f : WienerC1Space d β) : WienerSpace d β :=
  ⟨synthesizeRealContinuous (fun k ↦ Complex.I * (k j : ℂ) * torusFourierCoeff f k)
      (summable_norm_coord_fourierCoeff hβ f j), by
    rw [torusFourierCoeff_synthesizeRealContinuous (summable_norm_coord_fourierCoeff hβ f j)
      (conj_coord_fourierCoeff f j)]
    exact summable_exp_mul_coord_fourierCoeff f j⟩
private lemma coeff_spatialPartialRaw {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (j : Fin d)
    (f : WienerC1Space d β) (k : Fin d → ℤ) :
    torusFourierCoeff (spatialPartialRaw hβ j f) k =
      Complex.I * (k j : ℂ) * torusFourierCoeff f k :=
  congr_fun (torusFourierCoeff_synthesizeRealContinuous
    (summable_norm_coord_fourierCoeff hβ f j) (conj_coord_fourierCoeff f j)) k
private lemma norm_spatialPartialRaw_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (j : Fin d)
    (f : WienerC1Space d β) : ‖spatialPartialRaw hβ j f‖ ≤ ‖f‖ :=
  (spatialPartialRaw hβ j f).summable_exp_mul_fourierCoeff.tsum_le_tsum
    (fun k ↦ by rw [coeff_spatialPartialRaw]; exact exp_mul_coord_le_weight f j k)
    f.summable_weight_mul_fourierCoeff

/-- The $j$-th spatial partial derivative
$\partial_{x_j} : B_{1,\beta}(\mathbb{T}^d) \toL[\mathbb{R}] B_\beta(\mathbb{T}^d)$ ($\beta \ge 0$).
-/
def spatialPartial {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (j : Fin d) :
    WienerC1Space d β →L[ℝ] WienerSpace d β :=
  LinearMap.mkContinuous
    { toFun := spatialPartialRaw hβ j
      map_add' f g := WienerSpace.ext_fourierCoeff <| funext fun k ↦ by
        change torusFourierCoeff (spatialPartialRaw hβ j (f + g)) k =
          torusFourierCoeff (⇑(spatialPartialRaw hβ j f + spatialPartialRaw hβ j g)) k
        rw [WienerSpace.coe_add,
          torusFourierCoeff_add (WienerSpace.integrable _) (WienerSpace.integrable _) k,
          coeff_spatialPartialRaw, coeff_spatialPartialRaw, coeff_spatialPartialRaw,
          WienerC1Space.coe_add, torusFourierCoeff_add f.integrable g.integrable k, mul_add]
      map_smul' r f := WienerSpace.ext_fourierCoeff <| funext fun k ↦ by
        change torusFourierCoeff (spatialPartialRaw hβ j (r • f)) k =
          torusFourierCoeff (⇑(r • spatialPartialRaw hβ j f)) k
        rw [WienerSpace.coe_smul, torusFourierCoeff_smul, coeff_spatialPartialRaw,
          coeff_spatialPartialRaw, WienerC1Space.coe_smul, torusFourierCoeff_smul]; ring }
    1 fun f ↦ by simpa using norm_spatialPartialRaw_le hβ j f
@[simp] theorem torusFourierCoeff_spatialPartial {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (j : Fin d)
    (f : WienerC1Space d β) (k : Fin d → ℤ) :
    torusFourierCoeff (spatialPartial hβ j f) k = Complex.I * (k j : ℂ) * torusFourierCoeff f k :=
  coeff_spatialPartialRaw hβ j f k
theorem norm_spatialPartial_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (j : Fin d)
    (f : WienerC1Space d β) : ‖spatialPartial hβ j f‖ ≤ ‖f‖ := norm_spatialPartialRaw_le hβ j f

private lemma norm_spatialGrad_raw_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (f : WienerC1Space d β) :
    ‖VecWienerSpace.ofFn fun j ↦ spatialPartial hβ j f‖ ≤ Real.sqrt d * ‖f‖ := by
  rw [VecWienerSpace.norm_eq_sum]
  have hsum_j (j : Fin d) := (spatialPartial hβ j f).summable_exp_mul_fourierCoeff
  calc (∑ j : Fin d, ‖VecWienerSpace.ofFn (fun i ↦ spatialPartial hβ i f) j‖)
      = ∑' k : Fin d → ℤ, ∑ j : Fin d,
          Real.exp (β * freqNorm k) * ‖torusFourierCoeff (spatialPartial hβ j f) k‖ :=
        (Summable.tsum_finsetSum fun j _ ↦ hsum_j j).symm
    _ ≤ ∑' k : Fin d → ℤ, Real.sqrt d *
          ((1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖) := by
        refine (summable_sum fun j _ ↦ hsum_j j).tsum_le_tsum (fun k ↦ ?_)
          (f.summable_weight_mul_fourierCoeff.mul_left (Real.sqrt d))
        have hterm (j : Fin d) :
            Real.exp (β * freqNorm k) * ‖torusFourierCoeff (spatialPartial hβ j f) k‖ =
              |(k j : ℝ)| * (Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖) := by
          rw [torusFourierCoeff_spatialPartial, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_intCast]; ring
        simp_rw [hterm, ← Finset.sum_mul]
        have hcs : ∑ j : Fin d, |(k j : ℝ)| ≤ Real.sqrt d * (1 + freqNorm k) :=
          (sum_abs_coord_le k).trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg d))
        exact (mul_le_mul_of_nonneg_right hcs
          (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    _ = Real.sqrt d * ‖f‖ := by
        rw [f.summable_weight_mul_fourierCoeff.tsum_mul_left, WienerC1Space.norm_def]

/-- The spatial gradient $\nabla : B_{1,\beta}(\mathbb{T}^d) \toL[\mathbb{R}]
(B_\beta(\mathbb{T}^d))^d$ for $\beta \ge 0$. -/
def spatialGrad {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) : WienerC1Space d β →L[ℝ] VecWienerSpace d β :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ VecWienerSpace.ofFn fun j ↦ spatialPartial hβ j f
      map_add' := fun f g ↦ by ext j x; simp
      map_smul' := fun r f ↦ by ext j x; simp }
    (Real.sqrt d) (norm_spatialGrad_raw_le hβ)

@[simp] theorem spatialGrad_apply {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (f : WienerC1Space d β)
    (j : Fin d) : spatialGrad hβ f j = spatialPartial hβ j f := by rfl
theorem norm_spatialGrad_le {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (f : WienerC1Space d β) :
    ‖spatialGrad hβ f‖ ≤ Real.sqrt d * ‖f‖ := norm_spatialGrad_raw_le hβ f

/-- Genuine Fréchet differentiability of the periodic lift of any $f \in B_{1,\beta}(\mathbb{T}^d)$
($\beta \ge 0$) on $\mathbb{R}^d$, with partial derivatives `spatialPartial hβ j f`. -/
theorem hasFDerivAt_periodicLift {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (f : WienerC1Space d β)
    (y : Fin d → ℝ) :
    HasFDerivAt (fun z : Fin d → ℝ ↦ f (fun i ↦ (z i : AddCircle (2 * Real.pi))))
      (∑ j : Fin d, (spatialPartial hβ j f (fun i ↦ (y i : AddCircle (2 * Real.pi)))) •
        ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ) y := by
  let Lc : (Fin d → ℤ) → (Fin d → ℂ) →L[ℂ] ℂ := fun k ↦
    ∑ j : Fin d, (Complex.I * (k j : ℂ)) • ContinuousLinearMap.proj (R := ℂ) j
  let emb : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) := ContinuousLinearMap.pi fun j ↦
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)
  have hLc_emb (k : Fin d → ℤ) (z : Fin d → ℝ) :
      Lc k (emb z) = Complex.I * ∑ j : Fin d, (k j : ℂ) * (z j : ℂ) := by
    simp [Lc, emb, Finset.mul_sum, mul_assoc]
  let Fc : (Fin d → ℤ) → (Fin d → ℂ) → ℂ := fun k w ↦ torusFourierCoeff f k * Complex.exp (Lc k w)
  let g : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun k z ↦ Fc k (emb z)
  let g' : (Fin d → ℤ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℂ := fun k z ↦
    (((torusFourierCoeff f k * Complex.exp (Lc k (emb z))) • Lc k).restrictScalars ℝ).comp emb
  have hg_deriv (k : Fin d → ℤ) (z : Fin d → ℝ) (_ : z ∈ (Set.univ : Set (Fin d → ℝ))) :
      HasFDerivAt (g k) (g' k z) z := by
    have hFc : HasFDerivAt (Fc k)
        ((torusFourierCoeff f k * Complex.exp (Lc k (emb z))) • Lc k) (emb z) := by
      simpa [Fc, smul_smul, mul_assoc] using
        ((Complex.hasDerivAt_exp (Lc k (emb z))).comp_hasFDerivAt (emb z)
          (Lc k).hasFDerivAt).const_mul (torusFourierCoeff f k)
    exact (hFc.restrictScalars ℝ).comp z emb.hasFDerivAt
  have hexp_eq (k : Fin d → ℤ) (z : Fin d → ℝ) :
      Complex.exp (Lc k (emb z)) = torusFourier k (fun i ↦ (z i : AddCircle (2 * Real.pi))) := by
    rw [hLc_emb, torusFourier_coe_apply]
  have hg'_bound (k : Fin d → ℤ) (z : Fin d → ℝ) (_ : z ∈ (Set.univ : Set (Fin d → ℝ))) :
      ‖g' k z‖ ≤ Real.sqrt d *
        ((1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg d)
      (mul_nonneg (mul_nonneg (by linarith [freqNorm_nonneg k]) (Real.exp_nonneg _))
        (norm_nonneg _))) fun v ↦ ?_
    change ‖(torusFourierCoeff f k * Complex.exp (Lc k (emb z))) * Lc k (emb v)‖ ≤ _
    rw [norm_mul, norm_mul, hexp_eq, norm_torusFourier_apply, mul_one, hLc_emb, norm_mul,
      Complex.norm_I, one_mul]
    have h1 : ‖∑ j : Fin d, (k j : ℂ) * (v j : ℂ)‖ ≤ (∑ j : Fin d, |(k j : ℝ)|) * ‖v‖ :=
      (norm_sum_le _ _).trans <| ((Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, Complex.norm_intCast, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)).trans_eq
        (Finset.sum_mul _ _ _).symm)
    have h2 : ∑ j : Fin d, |(k j : ℝ)| ≤
        Real.sqrt d * ((1 + freqNorm k) * Real.exp (β * freqNorm k)) := by
      have hexp1 := Real.one_le_exp (mul_nonneg hβ (freqNorm_nonneg k))
      have hk1 : freqNorm k ≤ (1 + freqNorm k) * Real.exp (β * freqNorm k) :=
        calc freqNorm k ≤ (1 + freqNorm k) * 1 := by linarith
          _ ≤ (1 + freqNorm k) * Real.exp (β * freqNorm k) :=
            mul_le_mul_of_nonneg_left hexp1 (by linarith [freqNorm_nonneg k])
      exact (sum_abs_coord_le k).trans (mul_le_mul_of_nonneg_left hk1 (Real.sqrt_nonneg d))
    calc ‖torusFourierCoeff f k‖ * ‖∑ j : Fin d, (k j : ℂ) * (v j : ℂ)‖
        ≤ ‖torusFourierCoeff f k‖ * ((∑ j : Fin d, |(k j : ℝ)|) * ‖v‖) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ ‖torusFourierCoeff f k‖ *
            ((Real.sqrt d * ((1 + freqNorm k) * Real.exp (β * freqNorm k))) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg v)) (norm_nonneg _)
      _ = Real.sqrt d *
            ((1 + freqNorm k) * Real.exp (β * freqNorm k) * ‖torusFourierCoeff f k‖) * ‖v‖ := by
          ring
  have hg0 : Summable fun k : Fin d → ℤ ↦ g k 0 := by
    have h0 : ∀ k, ‖g k 0‖ = ‖torusFourierCoeff f k‖ := fun k ↦ by
      dsimp only [g, Fc]; rw [norm_mul, hexp_eq, norm_torusFourier_apply, mul_one]
    exact Summable.of_norm (by simpa [h0] using f.summable_norm_fourierCoeff hβ)
  have hsum_u := f.summable_weight_mul_fourierCoeff.mul_left (Real.sqrt d)
  have hfderivR := Complex.reCLM.hasFDerivAt.comp y
    (hasFDerivAt_tsum_of_isPreconnected hsum_u isOpen_univ isPreconnected_univ hg_deriv
      hg'_bound (Set.mem_univ (0 : Fin d → ℝ)) hg0 (Set.mem_univ y))
  have hfun_eq : (Complex.reCLM ∘ fun z : Fin d → ℝ ↦ ∑' k : Fin d → ℤ, g k z) =
      fun z : Fin d → ℝ ↦ f (fun i ↦ (z i : AddCircle (2 * Real.pi))) := by
    ext z; dsimp only [Function.comp_apply, Complex.reCLM_apply, g, Fc]; simp_rw [hexp_eq]
    exact (torusFourier_inversion_re (f := f.toContinuousMap)
      (f.summable_norm_fourierCoeff hβ) _).symm
  have hsum_g' : Summable fun k : Fin d → ℤ ↦ g' k y :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ hg'_bound k y (Set.mem_univ y)) hsum_u
  have hderiv_eq : Complex.reCLM.comp (∑' k : Fin d → ℤ, g' k y) =
      (∑ j : Fin d, (spatialPartial hβ j f (fun i ↦ (y i : AddCircle (2 * Real.pi)))) •
        ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ) := by
    ext v
    let yT : Torus d := fun i ↦ (y i : AddCircle (2 * Real.pi))
    have happ : (∑' k : Fin d → ℤ, g' k y) v = ∑' k : Fin d → ℤ, g' k y v :=
      (ContinuousLinearMap.apply ℝ ℂ v).map_tsum hsum_g'
    change Complex.reCLM ((∑' k : Fin d → ℤ, g' k y) v) = _; rw [happ, Complex.reCLM_apply]
    have hterm_j (j : Fin d) : Summable fun k : Fin d → ℤ ↦
        (v j : ℂ) * (torusFourierCoeff (spatialPartial hβ j f) k * torusFourier k yT) :=
      Summable.of_norm <|
        (((spatialPartial hβ j f).summable_norm_fourierCoeff hβ).mul_left |v j|).congr fun k ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_torusFourier_apply,
            mul_one]
    have hpoint (k : Fin d → ℤ) : g' k y v = ∑ j : Fin d,
        (v j : ℂ) * (torusFourierCoeff (spatialPartial hβ j f) k * torusFourier k yT) := by
      change (torusFourierCoeff f k * Complex.exp (Lc k (emb y))) * Lc k (emb v) = _
      rw [hexp_eq, hLc_emb, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [torusFourierCoeff_spatialPartial]; ring
    simp_rw [hpoint]; rw [Summable.tsum_finsetSum fun j _ ↦ hterm_j j]
    have hsum_eval (j : Fin d) :
        (∑' k : Fin d → ℤ,
          (v j : ℂ) * (torusFourierCoeff (spatialPartial hβ j f) k * torusFourier k yT)) =
          (v j : ℂ) * (spatialPartial hβ j f yT : ℂ) := by
      rw [tsum_mul_left]; congr 1
      exact (torusFourier_inversion (f := (spatialPartial hβ j f).toContinuousMap)
        ((spatialPartial hβ j f).summable_norm_fourierCoeff hβ) yT).symm
    simp_rw [hsum_eval]; rw [Complex.re_sum]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  rwa [hfun_eq, hderiv_eq] at hfderivR

/-! ### 4. Weighted Pseudomeasure Spaces $PM^\beta(\mathbb{T}^d)$ and $B_0$–$PM^0$ Duality -/

/-- The exponentially weighted pseudomeasure space $PM^\beta(\mathbb{T}^d)$, consisting of
Hermitian-symmetric sequences $(m_k)_{k \in \mathbb{Z}^d}$ with
$\sup_k e^{\beta |k|} |m_k| < \infty$. -/
structure PseudomeasureSpace (d : ℕ) (β : ℝ) where
  /-- Formal Fourier coefficients $(m_k)_{k \in \mathbb{Z}^d}$. -/
  coeff : (Fin d → ℤ) → ℂ
  /-- Reality (Hermitian symmetry) condition $m_{-k} = \overline{m_k}$. -/
  conj_coeff : ∀ k : Fin d → ℤ, coeff (-k) = conj (coeff k)
  /-- Uniform boundedness of $e^{\beta |k|} |m_k|$ over $k \in \mathbb{Z}^d$. -/
  bdd_coeff : BddAbove (Set.range fun k : Fin d → ℤ ↦ Real.exp (β * freqNorm k) * ‖coeff k‖)

namespace PseudomeasureSpace
variable {d : ℕ} {β : ℝ}

@[ext] theorem ext {m₁ m₂ : PseudomeasureSpace d β} (h : ∀ k, m₁.coeff k = m₂.coeff k) :
    m₁ = m₂ := by cases m₁; cases m₂; congr 1; exact funext h
theorem coeff_injective : Function.Injective (coeff (d := d) (β := β)) :=
  fun _ _ h ↦ ext (congr_fun h)

instance instZero : Zero (PseudomeasureSpace d β) where
  zero := ⟨0, fun _ ↦ by simp, ⟨0, by rintro _ ⟨k, rfl⟩; simp⟩⟩
@[simp] theorem zero_coeff (k : Fin d → ℤ) : (0 : PseudomeasureSpace d β).coeff k = 0 := by rfl
theorem coeff_zero : (0 : PseudomeasureSpace d β).coeff = 0 := by rfl

instance instAdd : Add (PseudomeasureSpace d β) where
  add m₁ m₂ := ⟨m₁.coeff + m₂.coeff, fun k ↦ by simp [m₁.conj_coeff k, m₂.conj_coeff k], by
    rcases m₁.bdd_coeff with ⟨C₁, hC₁⟩; rcases m₂.bdd_coeff with ⟨C₂, hC₂⟩
    refine ⟨C₁ + C₂, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only [Pi.add_apply]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans
      ((mul_add _ _ _).le.trans (add_le_add (hC₁ ⟨k, rfl⟩) (hC₂ ⟨k, rfl⟩)))⟩
@[simp] theorem add_coeff (m₁ m₂ : PseudomeasureSpace d β) (k : Fin d → ℤ) :
    (m₁ + m₂).coeff k = m₁.coeff k + m₂.coeff k := by rfl
theorem coeff_add (m₁ m₂ : PseudomeasureSpace d β) : (m₁ + m₂).coeff = m₁.coeff + m₂.coeff := by rfl

instance instNeg : Neg (PseudomeasureSpace d β) where
  neg m := ⟨-m.coeff, fun k ↦ by simp [m.conj_coeff k], by
    rcases m.bdd_coeff with ⟨C, hC⟩; refine ⟨C, ?_⟩; rintro _ ⟨k, rfl⟩; simpa using hC ⟨k, rfl⟩⟩
@[simp] theorem neg_coeff (m : PseudomeasureSpace d β) (k : Fin d → ℤ) :
    (-m).coeff k = -m.coeff k := by rfl
theorem coeff_neg (m : PseudomeasureSpace d β) : (-m).coeff = -m.coeff := by rfl

instance instSub : Sub (PseudomeasureSpace d β) where sub m₁ m₂ := m₁ + -m₂
@[simp] theorem sub_coeff (m₁ m₂ : PseudomeasureSpace d β) (k : Fin d → ℤ) :
    (m₁ - m₂).coeff k = m₁.coeff k - m₂.coeff k := (sub_eq_add_neg (m₁.coeff k) (m₂.coeff k)).symm
theorem coeff_sub (m₁ m₂ : PseudomeasureSpace d β) : (m₁ - m₂).coeff = m₁.coeff - m₂.coeff := by
  ext k; exact sub_coeff m₁ m₂ k

instance instSMulReal : SMul ℝ (PseudomeasureSpace d β) where
  smul c m := ⟨c • m.coeff,
    fun k ↦ by
      change (c : ℂ) * m.coeff (-k) = conj ((c : ℂ) * m.coeff k)
      rw [m.conj_coeff k, map_mul, conj_ofReal],
    by
      rcases m.bdd_coeff with ⟨C, hC⟩; refine ⟨|c| * C, ?_⟩; rintro _ ⟨k, rfl⟩
      change Real.exp (β * freqNorm k) * ‖(c : ℂ) * m.coeff k‖ ≤ |c| * C
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc Real.exp (β * freqNorm k) * (|c| * ‖m.coeff k‖)
          = |c| * (Real.exp (β * freqNorm k) * ‖m.coeff k‖) := by ring
        _ ≤ |c| * C := mul_le_mul_of_nonneg_left (hC ⟨k, rfl⟩) (abs_nonneg c)⟩
@[simp] theorem smul_coeff (c : ℝ) (m : PseudomeasureSpace d β) (k : Fin d → ℤ) :
    (c • m).coeff k = (c : ℂ) * m.coeff k := by rfl
theorem coeff_smul (c : ℝ) (m : PseudomeasureSpace d β) : (c • m).coeff = c • m.coeff := by rfl

instance instSMulNat : SMul ℕ (PseudomeasureSpace d β) where smul n m := (n : ℝ) • m
instance instSMulInt : SMul ℤ (PseudomeasureSpace d β) where smul n m := (n : ℝ) • m
instance instAddCommGroup : AddCommGroup (PseudomeasureSpace d β) :=
  coeff_injective.addCommGroup _ coeff_zero coeff_add coeff_neg coeff_sub
    (fun m n ↦ by ext k; change ((n : ℝ) : ℂ) * m.coeff k = n • m.coeff k; simp [nsmul_eq_mul])
    (fun m n ↦ by ext k; change ((n : ℝ) : ℂ) * m.coeff k = n • m.coeff k; simp [zsmul_eq_mul])
instance instModule : Module ℝ (PseudomeasureSpace d β) :=
  Function.Injective.module ℝ
    { toFun := coeff (d := d) (β := β), map_zero' := coeff_zero, map_add' := coeff_add }
    coeff_injective coeff_smul

/-- The weighted pseudomeasure norm
$\|m\|_{PM^\beta} = \sup_{k \in \mathbb{Z}^d} e^{\beta |k|} |m_k|$. -/
instance instNorm : Norm (PseudomeasureSpace d β) where
  norm m := ⨆ k : Fin d → ℤ, Real.exp (β * freqNorm k) * ‖m.coeff k‖

theorem norm_def (m : PseudomeasureSpace d β) :
    ‖m‖ = ⨆ k : Fin d → ℤ, Real.exp (β * freqNorm k) * ‖m.coeff k‖ := by rfl
theorem exp_mul_norm_coeff_le_norm (m : PseudomeasureSpace d β) (k : Fin d → ℤ) :
    Real.exp (β * freqNorm k) * ‖m.coeff k‖ ≤ ‖m‖ := le_ciSup m.bdd_coeff k
theorem norm_le_iff {m : PseudomeasureSpace d β} {C : ℝ} :
    ‖m‖ ≤ C ↔ ∀ k : Fin d → ℤ, Real.exp (β * freqNorm k) * ‖m.coeff k‖ ≤ C :=
  ciSup_le_iff m.bdd_coeff

theorem norm_coeff_le_norm {m : PseudomeasureSpace d β} (hβ : 0 ≤ β) (k : Fin d → ℤ) :
    ‖m.coeff k‖ ≤ ‖m‖ := by
  have h1 : ‖m.coeff k‖ ≤ Real.exp (β * freqNorm k) * ‖m.coeff k‖ := by
    have hexp := Real.one_le_exp (mul_nonneg hβ (freqNorm_nonneg k))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (norm_nonneg (m.coeff k))
  exact h1.trans (exp_mul_norm_coeff_le_norm m k)

theorem normedSpaceCore : NormedSpace.Core ℝ (PseudomeasureSpace d β) where
  norm_nonneg m :=
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans (exp_mul_norm_coeff_le_norm m 0)
  norm_smul c m := by
    rw [norm_def, norm_def, Real.norm_eq_abs, Real.mul_iSup_of_nonneg (abs_nonneg c)]
    congr 1 with k; rw [smul_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
  norm_triangle m₁ m₂ := by
    rw [norm_le_iff]; intro k
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans
      ((mul_add _ _ _).le.trans
        (add_le_add (exp_mul_norm_coeff_le_norm m₁ k) (exp_mul_norm_coeff_le_norm m₂ k)))
  norm_eq_zero_iff m := by
    refine ⟨fun h0 ↦ ext fun k ↦ ?_, fun hm ↦ ?_⟩
    · have hle := exp_mul_norm_coeff_le_norm m k; rw [h0] at hle
      have heq := le_antisymm hle (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      rw [zero_coeff]; exact norm_eq_zero.1 ((mul_eq_zero.1 heq).resolve_left (Real.exp_ne_zero _))
    · subst hm
      exact le_antisymm ((norm_le_iff (C := 0)).2 fun k ↦ by simp)
        ((mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)).trans
          (exp_mul_norm_coeff_le_norm (0 : PseudomeasureSpace d β) 0))

instance instNormedAddCommGroup : NormedAddCommGroup (PseudomeasureSpace d β) :=
  .ofCore normedSpaceCore
instance instNormedSpace : NormedSpace ℝ (PseudomeasureSpace d β) := .ofCore normedSpaceCore

private def hermitianLInftySubspace (d : ℕ) : Submodule ℝ (lp (fun _ : Fin d → ℤ ↦ ℂ) ∞) where
  carrier := {c | ∀ k : Fin d → ℤ, c (-k) = conj (c k)}
  zero_mem' k := by simp
  add_mem' {a b} ha hb k := by simp [ha k, hb k]
  smul_mem' r a ha k := by
    change (r : ℂ) * a (-k) = conj ((r : ℂ) * a k); rw [ha k, map_mul, conj_ofReal]

private lemma isClosed_hermitianLInftySubspace (d : ℕ) :
    IsClosed (hermitianLInftySubspace d : Set (lp (fun _ : Fin d → ℤ ↦ ℂ) ∞)) := by
  have heq : (hermitianLInftySubspace d : Set (lp (fun _ : Fin d → ℤ ↦ ℂ) ∞)) =
      ⋂ k : Fin d → ℤ, {c : lp (fun _ : Fin d → ℤ ↦ ℂ) ∞ | c (-k) = conj (c k)} := by
    ext c; simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
  rw [heq]; exact isClosed_iInter fun k ↦ isClosed_eq
    (lp.evalCLM ℝ (fun _ : Fin d → ℤ ↦ ℂ) ∞ (-k)).continuous
    (Complex.continuous_conj.comp (lp.evalCLM ℝ (fun _ : Fin d → ℤ ↦ ℂ) ∞ k).continuous)

private def toWeightedLInftyEquiv (d : ℕ) (β : ℝ) :
    PseudomeasureSpace d β ≃ₗᵢ[ℝ] hermitianLInftySubspace d where
  toFun m := ⟨⟨fun k ↦ (Real.exp (β * freqNorm k) : ℂ) * m.coeff k, by
      change Memℓp (fun k ↦ (Real.exp (β * freqNorm k) : ℂ) * m.coeff k) ∞
      rw [memℓp_infty_iff]; rcases m.bdd_coeff with ⟨C, hC⟩; refine ⟨C, ?_⟩; rintro _ ⟨k, rfl⟩
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hC ⟨k, rfl⟩⟩, fun k ↦ by
      change (Real.exp (β * freqNorm (-k)) : ℂ) * m.coeff (-k) =
        conj ((Real.exp (β * freqNorm k) : ℂ) * m.coeff k)
      rw [freqNorm_neg, m.conj_coeff k, map_mul, conj_ofReal]⟩
  invFun c := ⟨fun k ↦ (Real.exp (-β * freqNorm k) : ℂ) * c.1 k,
    fun k ↦ by simp only [freqNorm_neg, c.2 k, map_mul, conj_ofReal], by
      rcases (lp.memℓp c.1).bddAbove with ⟨C, hC⟩; refine ⟨C, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc,
        ← Real.exp_add]
      have : β * freqNorm k + -β * freqNorm k = 0 := by ring
      rw [this, Real.exp_zero, one_mul]; exact hC ⟨k, rfl⟩⟩
  map_add' m₁ m₂ := by
    ext k; change (Real.exp (β * freqNorm k) : ℂ) * (m₁.coeff k + m₂.coeff k) = _; rw [mul_add]; rfl
  map_smul' r m := by
    ext k; change (Real.exp (β * freqNorm k) : ℂ) * ((r : ℂ) * m.coeff k) =
      (r : ℂ) * ((Real.exp (β * freqNorm k) : ℂ) * m.coeff k); ring
  left_inv m := by
    ext k; dsimp only; simp only [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have : -β * freqNorm k + β * freqNorm k = 0 := by ring
    rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]
  right_inv c := by
    ext k; dsimp only
    change (Real.exp (β * freqNorm k) : ℂ) * ((Real.exp (-β * freqNorm k) : ℂ) * c.1 k) = c.1 k
    simp only [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have : β * freqNorm k + -β * freqNorm k = 0 := by ring
    rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]
  norm_map' m := by
    change ‖(⟨fun k ↦ (Real.exp (β * freqNorm k) : ℂ) * m.coeff k, _⟩ :
      lp (fun _ : Fin d → ℤ ↦ ℂ) ∞)‖ = ‖m‖
    rw [lp.norm_eq_ciSup, norm_def]; congr 1 with k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

instance instCompleteSpace (d : ℕ) (β : ℝ) : CompleteSpace (PseudomeasureSpace d β) := by
  have : CompleteSpace (hermitianLInftySubspace d) :=
    (isClosed_hermitianLInftySubspace d).completeSpace_coe
  exact ((toWeightedLInftyEquiv d β).isometry.isUniformInducing.completeSpace_congr
    (toWeightedLInftyEquiv d β).surjective).2 inferInstance

private def castLERaw {β β' : ℝ} (h : β ≤ β') (m : PseudomeasureSpace d β') :
    PseudomeasureSpace d β :=
  ⟨m.coeff, m.conj_coeff, by
    rcases m.bdd_coeff with ⟨C, hC⟩; refine ⟨C, ?_⟩; rintro _ ⟨k, rfl⟩
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (freqNorm_nonneg k)))
      (norm_nonneg _)).trans (hC ⟨k, rfl⟩)⟩
private lemma norm_castLERaw_le {β β' : ℝ} (h : β ≤ β') (m : PseudomeasureSpace d β') :
    ‖castLERaw h m‖ ≤ ‖m‖ := norm_le_iff.2 fun k ↦ (mul_le_mul_of_nonneg_right
  (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (freqNorm_nonneg k)))
  (norm_nonneg _)).trans (exp_mul_norm_coeff_le_norm m k)

/-- Contractive continuous linear inclusion $PM^{\beta'} \toL[\mathbb{R}] PM^\beta$. -/
def castLE {β β' : ℝ} (h : β ≤ β') : PseudomeasureSpace d β' →L[ℝ] PseudomeasureSpace d β :=
  LinearMap.mkContinuous
    { toFun := castLERaw h
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    1 fun m ↦ by simpa using norm_castLERaw_le h m
@[simp] theorem castLE_coeff {β β' : ℝ} (h : β ≤ β') (m : PseudomeasureSpace d β')
    (k : Fin d → ℤ) : (castLE h m).coeff k = m.coeff k := by rfl
theorem coeff_castLE {β β' : ℝ} (h : β ≤ β') (m : PseudomeasureSpace d β') :
    (castLE h m).coeff = m.coeff := by rfl
theorem norm_castLE_le {β β' : ℝ} (h : β ≤ β') (m : PseudomeasureSpace d β') :
    ‖castLE h m‖ ≤ ‖m‖ := norm_castLERaw_le h m
end PseudomeasureSpace

/-- Canonical Parseval duality pairing
$\langle f, m \rangle = \mathrm{Re}\sum_{k \in \mathbb{Z}^d} \hat{f}_k m_{-k}$. -/
def dualPairing {d : ℕ} (f : WienerSpace d 0) (m : PseudomeasureSpace d 0) : ℝ :=
  (∑' k : Fin d → ℤ, torusFourierCoeff f k * m.coeff (-k)).re
theorem dualPairing_def {d : ℕ} (f : WienerSpace d 0) (m : PseudomeasureSpace d 0) :
    dualPairing f m = (∑' k : Fin d → ℤ, torusFourierCoeff f k * m.coeff (-k)).re := by rfl

private lemma summable_norm_dualPairing_series {d : ℕ} (f : WienerSpace d 0)
    (m : PseudomeasureSpace d 0) :
    Summable fun k : Fin d → ℤ ↦ ‖torusFourierCoeff f k * m.coeff (-k)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (m.norm_coeff_le_norm le_rfl (-k)) (norm_nonneg _)))
    ((f.summable_norm_fourierCoeff le_rfl).mul_right ‖m‖)

theorem coe_dualPairing {d : ℕ} (f : WienerSpace d 0) (m : PseudomeasureSpace d 0) :
    (dualPairing f m : ℂ) = ∑' k : Fin d → ℤ, torusFourierCoeff f k * m.coeff (-k) := by
  have hS : conj (∑' k : Fin d → ℤ, torusFourierCoeff f k * m.coeff (-k)) =
      ∑' k : Fin d → ℤ, torusFourierCoeff f k * m.coeff (-k) :=
    calc conj (∑' k : Fin d → ℤ, torusFourierCoeff f k * m.coeff (-k))
        = ∑' k : Fin d → ℤ, conj (torusFourierCoeff f k * m.coeff (-k)) :=
          Complex.conjCLE.map_tsum (f := fun k ↦ torusFourierCoeff f k * m.coeff (-k))
      _ = ∑' k : Fin d → ℤ, torusFourierCoeff f (-k) * m.coeff (-(-k)) := by
          congr 1 with k; rw [map_mul, ← torusFourierCoeff_neg_freq, ← m.conj_coeff (-k)]
      _ = ∑' k : Fin d → ℤ, torusFourierCoeff f k * m.coeff (-k) :=
          (Equiv.neg (Fin d → ℤ)).tsum_eq fun k ↦ torusFourierCoeff f k * m.coeff (-k)
  have him := Complex.conj_eq_iff_im.1 hS; rw [dualPairing]
  nth_rw 2 [← Complex.re_add_im (∑' k : Fin d → ℤ, torusFourierCoeff f k * m.coeff (-k))]
  rw [him]; simp

theorem abs_dualPairing_le {d : ℕ} (f : WienerSpace d 0) (m : PseudomeasureSpace d 0) :
    |dualPairing f m| ≤ ‖f‖ * ‖m‖ := by
  have hsum := summable_norm_dualPairing_series f m
  have hf_sum := f.summable_norm_fourierCoeff le_rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, coe_dualPairing]
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum (fun k ↦ ?_)
    (hf_sum.mul_right ‖m‖)).trans ?_)
  · exact (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (m.norm_coeff_le_norm le_rfl (-k)) (norm_nonneg _))
  · rw [hf_sum.tsum_mul_right ‖m‖, WienerSpace.norm_def]; simp [zero_mul, Real.exp_zero]

namespace PseudomeasureSpace
private lemma tsum_two_single {d : ℕ} (k : Fin d → ℤ) (a b : ℂ) (g : (Fin d → ℤ) → ℂ) :
    (∑' m : Fin d → ℤ, (a * (Pi.single k 1 : (Fin d → ℤ) → ℂ) m +
      b * (Pi.single (-k) 1 : (Fin d → ℤ) → ℂ) m) * g m) = a * g k + b * g (-k) := by
  have hs (j : Fin d → ℤ) (z : ℂ) :
      Summable fun m : Fin d → ℤ ↦ z * (Pi.single j 1 : (Fin d → ℤ) → ℂ) m * g m :=
    summable_of_ne_finset_zero (s := {j}) fun m hm ↦ by
      simp [Pi.single_eq_of_ne (fun h ↦ hm (Finset.mem_singleton.2 h))]
  have hcongr : (fun m : Fin d → ℤ ↦ (a * (Pi.single k 1 : (Fin d → ℤ) → ℂ) m +
      b * (Pi.single (-k) 1 : (Fin d → ℤ) → ℂ) m) * g m) =
      fun m ↦ a * (Pi.single k 1 : (Fin d → ℤ) → ℂ) m * g m +
        b * (Pi.single (-k) 1 : (Fin d → ℤ) → ℂ) m * g m := by ext m; ring
  rw [hcongr, (hs k a).tsum_add (hs (-k) b),
    tsum_eq_single k (fun m hm ↦ by simp [Pi.single_eq_of_ne hm]),
    tsum_eq_single (-k) (fun m hm ↦ by simp [Pi.single_eq_of_ne hm]),
    Pi.single_eq_same, Pi.single_eq_same, mul_one, mul_one]
private def trigModeCts {d : ℕ} (k : Fin d → ℤ) (w : ℂ) : C(Torus d, ℝ) :=
  ⟨fun x ↦ (w * torusFourier k x).re,
    Complex.continuous_re.comp (continuous_const.mul (torusFourier k).continuous)⟩
private lemma torusFourierCoeff_trigModeCts {d : ℕ} (k : Fin d → ℤ) (w : ℂ) (n : Fin d → ℤ) :
    torusFourierCoeff (trigModeCts k w) n =
      (w / 2) * (Pi.single k 1 : (Fin d → ℤ) → ℂ) n +
        (conj w / 2) * (Pi.single (-k) 1 : (Fin d → ℤ) → ℂ) n := by
  let seq : (Fin d → ℤ) → ℂ := fun m ↦ (w / 2) * (Pi.single k 1 : (Fin d → ℤ) → ℂ) m +
    (conj w / 2) * (Pi.single (-k) 1 : (Fin d → ℤ) → ℂ) m
  have h1 : Summable fun m : Fin d → ℤ ↦ ‖seq m‖ :=
    summable_of_ne_finset_zero (s := {k, -k}) fun m hm ↦ by
      have hm1 : m ≠ k := fun h ↦ hm (by simp [h])
      have hm2 : m ≠ -k := fun h ↦ hm (by simp [h])
      simp [seq, Pi.single_eq_of_ne hm1, Pi.single_eq_of_ne hm2]
  have hfn : (fun x : Torus d ↦ (trigModeCts k w x : ℂ)) =
      fun x : Torus d ↦ ∑' m : Fin d → ℤ, seq m * torusFourier m x := by
    ext x; dsimp only [seq]; rw [tsum_two_single]
    change (((w * torusFourier k x).re : ℝ) : ℂ) = _
    rw [Complex.re_eq_add_conj, torusFourier_neg, map_mul]; ring
  rw [torusFourierCoeff_eq_torusFourierCoeffC, hfn, torusFourierCoeffC_tsum h1]
private def trigMode {d : ℕ} (k : Fin d → ℤ) (w : ℂ) : WienerSpace d 0 :=
  ⟨trigModeCts k w, summable_of_ne_finset_zero (s := {k, -k}) fun n hn ↦ by
    have hn1 : n ≠ k := fun h ↦ hn (by simp [h])
    have hn2 : n ≠ -k := fun h ↦ hn (by simp [h])
    rw [torusFourierCoeff_trigModeCts, Pi.single_eq_of_ne hn1, Pi.single_eq_of_ne hn2]; simp⟩
private lemma norm_trigMode_le {d : ℕ} (k : Fin d → ℤ) (w : ℂ) : ‖trigMode k w‖ ≤ ‖w‖ := by
  rw [WienerSpace.norm_def]
  have hs (j : Fin d → ℤ) (z : ℂ) :
      Summable fun n : Fin d → ℤ ↦ ‖z * (Pi.single j 1 : (Fin d → ℤ) → ℂ) n‖ :=
    summable_of_ne_finset_zero (s := {j}) fun n hn ↦ by
      simp [Pi.single_eq_of_ne (fun h ↦ hn (Finset.mem_singleton.2 h))]
  refine ((trigMode k w).summable_exp_mul_fourierCoeff.tsum_le_tsum (fun n ↦ ?_)
    ((hs k (w / 2)).add (hs (-k) (conj w / 2)))).trans_eq ?_
  · simp only [zero_mul, Real.exp_zero, one_mul]; exact (norm_add_le _ _).trans_eq'
      (congrArg norm (torusFourierCoeff_trigModeCts k w n)).symm
  · rw [(hs k (w / 2)).tsum_add (hs (-k) (conj w / 2)),
      tsum_eq_single k (fun n hn ↦ by simp [Pi.single_eq_of_ne hn]),
      tsum_eq_single (-k) (fun n hn ↦ by simp [Pi.single_eq_of_ne hn])]
    simp only [Pi.single_eq_same, mul_one, norm_div, Complex.norm_conj, Complex.norm_ofNat]; ring
private lemma trigMode_add {d : ℕ} (k : Fin d → ℤ) (w₁ w₂ : ℂ) :
    trigMode k (w₁ + w₂) = trigMode k w₁ + trigMode k w₂ := by
  ext x; change ((w₁ + w₂) * torusFourier k x).re = _; rw [add_mul, Complex.add_re]; rfl
private lemma trigMode_smul {d : ℕ} (k : Fin d → ℤ) (r : ℝ) (w : ℂ) :
    trigMode k ((r : ℂ) * w) = r • trigMode k w := by
  ext x; change (((r : ℂ) * w) * torusFourier k x).re = r * (w * torusFourier k x).re
  rw [mul_assoc, Complex.re_ofReal_mul]
private lemma trigMode_neg_conj {d : ℕ} (k : Fin d → ℤ) (w : ℂ) :
    trigMode (-k) (conj w) = trigMode k w := by
  ext x; change (conj w * torusFourier (-k) x).re = (w * torusFourier k x).re
  rw [torusFourier_neg, ← map_mul, Complex.conj_re]
private lemma dualPairing_trigMode_neg {d : ℕ} (m : PseudomeasureSpace d 0)
    (k : Fin d → ℤ) (w : ℂ) : dualPairing (trigMode (-k) w) m = (w * m.coeff k).re := by
  rw [dualPairing]
  have hc (n : Fin d → ℤ) : torusFourierCoeff (trigMode (-k) w) n =
      (w / 2) * (Pi.single (-k) 1 : (Fin d → ℤ) → ℂ) n +
        (conj w / 2) * (Pi.single (-(-k)) 1 : (Fin d → ℤ) → ℂ) n :=
    torusFourierCoeff_trigModeCts (-k) w n
  simp_rw [hc]
  rw [tsum_two_single (-k) (w / 2) (conj w / 2) (fun n ↦ m.coeff (-n)), neg_neg, m.conj_coeff k]
  have hre : (w / 2) * m.coeff k + (conj w / 2) * conj (m.coeff k) =
      ((w * m.coeff k).re : ℂ) := by rw [Complex.re_eq_add_conj, map_mul]; ring
  rw [hre, Complex.ofReal_re]
private lemma wiener_eq_tsum_trigMode {d : ℕ} (f : WienerSpace d 0) :
    f = ∑' k : Fin d → ℤ, trigMode k (torusFourierCoeff f k) := by
  have hsum : Summable fun k : Fin d → ℤ ↦ trigMode k (torusFourierCoeff f k) :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_trigMode_le k _) (f.summable_norm_fourierCoeff le_rfl)).of_norm
  ext x
  have hev := ((ContinuousMap.evalCLM ℝ x).comp
    (WienerSpace.toContinuousMapCLM le_rfl)).map_tsum hsum
  simp only [ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
    WienerSpace.toContinuousMapCLM_apply] at hev
  rw [hev]; change f.toContinuousMap x = _
  rw [torusFourier_inversion_re (f := f.toContinuousMap)
    (f.summable_norm_fourierCoeff le_rfl) x]
  exact Complex.reCLM.map_tsum (Summable.of_norm (by
    simpa [norm_mul, norm_torusFourier_apply] using f.summable_norm_fourierCoeff le_rfl))
private def toDualCLM {d : ℕ} (m : PseudomeasureSpace d 0) : StrongDual ℝ (WienerSpace d 0) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ dualPairing f m
      map_add' f₁ f₂ := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_add, coe_dualPairing, coe_dualPairing, coe_dualPairing,
          ← (summable_norm_dualPairing_series f₁ m).of_norm.tsum_add
            (summable_norm_dualPairing_series f₂ m).of_norm]
        congr 1 with k
        rw [WienerSpace.coe_add, torusFourierCoeff_add f₁.integrable f₂.integrable k, add_mul]
      map_smul' r f := by
        apply Complex.ofReal_injective
        rw [RingHom.id_apply, smul_eq_mul, Complex.ofReal_mul, coe_dualPairing, coe_dualPairing,
          ← (summable_norm_dualPairing_series f m).of_norm.tsum_mul_left (r : ℂ)]
        congr 1 with k; rw [WienerSpace.coe_smul, torusFourierCoeff_smul, mul_assoc] }
    ‖m‖ fun f ↦ by rw [Real.norm_eq_abs, mul_comm]; exact abs_dualPairing_le f m
private lemma toDualCLM_apply {d : ℕ} (m : PseudomeasureSpace d 0) (f : WienerSpace d 0) :
    toDualCLM m f = dualPairing f m := rfl
private def dualCoeff {d : ℕ} (L : StrongDual ℝ (WienerSpace d 0)) (k : Fin d → ℤ) : ℂ :=
  (L (trigMode (-k) 1) : ℂ) + Complex.I * (L (trigMode (-k) (-Complex.I)) : ℂ)
private lemma dualCoeff_toDualCLM {d : ℕ} (m : PseudomeasureSpace d 0) (k : Fin d → ℤ) :
    dualCoeff (toDualCLM m) k = m.coeff k := by
  simp only [dualCoeff, toDualCLM_apply, dualPairing_trigMode_neg]; apply Complex.ext <;> simp
private lemma apply_trigMode_eq_re {d : ℕ} (L : StrongDual ℝ (WienerSpace d 0))
    (k : Fin d → ℤ) (w : ℂ) : L (trigMode (-k) w) = (w * dualCoeff L k).re := by
  have hw : w = (w.re : ℂ) * 1 + ((-w.im : ℝ) : ℂ) * (-Complex.I) := by
    apply Complex.ext <;> simp
  have hmode : trigMode (-k) w = w.re • trigMode (-k) 1 + (-w.im) • trigMode (-k) (-Complex.I) := by
    conv_lhs => rw [hw]; rw [trigMode_add, trigMode_smul, trigMode_smul]
  rw [hmode, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [dualCoeff, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]; ring
private lemma norm_dualCoeff_le {d : ℕ} (L : StrongDual ℝ (WienerSpace d 0)) (k : Fin d → ℤ) :
    ‖dualCoeff L k‖ ≤ ‖L‖ := by
  rcases eq_or_ne (dualCoeff L k) 0 with h0 | hne
  · rw [h0, norm_zero]; exact norm_nonneg L
  · have hpos : 0 < ‖dualCoeff L k‖ := norm_pos_iff.2 hne
    have hsq : ‖dualCoeff L k‖ ^ 2 = (conj (dualCoeff L k) * dualCoeff L k).re := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hle : ‖dualCoeff L k‖ ^ 2 ≤ ‖L‖ * ‖dualCoeff L k‖ := by
      rw [hsq, ← apply_trigMode_eq_re L k (conj (dualCoeff L k))]
      calc L (trigMode (-k) (conj (dualCoeff L k)))
          ≤ ‖L (trigMode (-k) (conj (dualCoeff L k)))‖ := Real.le_norm_self _
        _ ≤ ‖L‖ * ‖trigMode (-k) (conj (dualCoeff L k))‖ := L.le_opNorm _
        _ ≤ ‖L‖ * ‖conj (dualCoeff L k)‖ :=
            mul_le_mul_of_nonneg_left (norm_trigMode_le _ _) (norm_nonneg L)
        _ = ‖L‖ * ‖dualCoeff L k‖ := by rw [Complex.norm_conj]
    nlinarith
private lemma dualCoeff_neg {d : ℕ} (L : StrongDual ℝ (WienerSpace d 0)) (k : Fin d → ℤ) :
    dualCoeff L (-k) = conj (dualCoeff L k) := by
  have h1 : trigMode (-(-k)) (1 : ℂ) = trigMode (-k) 1 := by simpa using trigMode_neg_conj (-k) 1
  have hconj : trigMode (-(-k)) (-Complex.I) = trigMode (-k) Complex.I := by
    simpa [Complex.conj_I] using trigMode_neg_conj (-k) Complex.I
  have hneg : trigMode (-k) Complex.I = -trigMode (-k) (-Complex.I) := by
    simpa using trigMode_smul (-k) (-1) (-Complex.I)
  simp only [dualCoeff, h1, hconj.trans hneg, map_neg, Complex.ofReal_neg]
  apply Complex.ext <;> simp
private def ofDualCLM {d : ℕ} (L : StrongDual ℝ (WienerSpace d 0)) : PseudomeasureSpace d 0 :=
  ⟨dualCoeff L, dualCoeff_neg L, ⟨‖L‖, by
    rintro _ ⟨k, rfl⟩; simpa [zero_mul, Real.exp_zero] using norm_dualCoeff_le L k⟩⟩

/-- Linear isometric equivalence $PM^0(\mathbb{T}^d) \simeq (B_0(\mathbb{T}^d))^\ast$ induced by
`dualPairing`. -/
def toWienerDualEquiv (d : ℕ) :
    PseudomeasureSpace d 0 ≃ₗᵢ[ℝ] StrongDual ℝ (WienerSpace d 0) where
  toFun := toDualCLM
  invFun := ofDualCLM
  map_add' m₁ m₂ := by
    ext f; rw [add_apply, toDualCLM_apply, toDualCLM_apply, toDualCLM_apply]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, coe_dualPairing, coe_dualPairing, coe_dualPairing,
      ← (summable_norm_dualPairing_series f m₁).of_norm.tsum_add
        (summable_norm_dualPairing_series f m₂).of_norm]
    congr 1 with k; rw [add_coeff, mul_add]
  map_smul' r m := by
    ext f; rw [RingHom.id_apply, smul_apply, smul_eq_mul, toDualCLM_apply, toDualCLM_apply]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, coe_dualPairing, coe_dualPairing,
      ← (summable_norm_dualPairing_series f m).of_norm.tsum_mul_left (r : ℂ)]
    congr 1 with k; rw [smul_coeff]; ring
  left_inv m := ext (dualCoeff_toDualCLM m)
  right_inv L := by
    ext f; change dualPairing f (ofDualCLM L) = L f
    have hsum_mode : Summable fun k : Fin d → ℤ ↦ trigMode k (torusFourierCoeff f k) :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_trigMode_le k _) (f.summable_norm_fourierCoeff le_rfl)).of_norm
    conv_rhs => rw [wiener_eq_tsum_trigMode f, L.map_tsum hsum_mode]
    rw [dualPairing]
    have hre_tsum : (∑' k : Fin d → ℤ, torusFourierCoeff f k * (ofDualCLM L).coeff (-k)).re =
        ∑' k : Fin d → ℤ, (torusFourierCoeff f k * (ofDualCLM L).coeff (-k)).re :=
      Complex.reCLM.map_tsum (summable_norm_dualPairing_series f (ofDualCLM L)).of_norm
    rw [hre_tsum]; congr 1 with k
    have hk : trigMode k (torusFourierCoeff f k) = trigMode (-(-k)) (torusFourierCoeff f k) := by
      rw [neg_neg]
    rw [hk, apply_trigMode_eq_re L (-k) (torusFourierCoeff f k)]; rfl
  norm_map' m := by
    change ‖toDualCLM m‖ = ‖m‖; apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) fun f ↦ ?_
      rw [toDualCLM_apply, Real.norm_eq_abs, mul_comm]; exact abs_dualPairing_le f m
    · rw [norm_le_iff]; intro k
      simpa only [zero_mul, Real.exp_zero, one_mul, ← dualCoeff_toDualCLM m k] using
        norm_dualCoeff_le (toDualCLM m) k
@[simp] theorem toWienerDualEquiv_apply {d : ℕ} (m : PseudomeasureSpace d 0)
    (f : WienerSpace d 0) : toWienerDualEquiv d m f = dualPairing f m := by rfl

/-! ### 5. Positive-$\beta$ Analytic Synthesis on $PM^\beta(\mathbb{T}^d)$ -/

private lemma norm_coeff_le_mul_exp_neg {d : ℕ} {β : ℝ} (m : PseudomeasureSpace d β)
    (k : Fin d → ℤ) : ‖m.coeff k‖ ≤ ‖m‖ * Real.exp (-β * freqNorm k) := by
  calc ‖m.coeff k‖ = Real.exp (-β * freqNorm k) * (Real.exp (β * freqNorm k) * ‖m.coeff k‖) := by
        rw [← mul_assoc, ← Real.exp_add]
        have : -β * freqNorm k + β * freqNorm k = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-β * freqNorm k) * ‖m‖ :=
        mul_le_mul_of_nonneg_left (m.exp_mul_norm_coeff_le_norm k) (Real.exp_nonneg _)
    _ = ‖m‖ * Real.exp (-β * freqNorm k) := mul_comm _ _
private lemma summable_norm_coeff_of_pos {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : PseudomeasureSpace d β) : Summable fun k : Fin d → ℤ ↦ ‖m.coeff k‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_coeff_le_mul_exp_neg m)
    ((summable_exp_neg_mul_freqNorm hβ).mul_left ‖m‖)
private lemma exp_mul_coeff_le_sub {d : ℕ} {β' β : ℝ} (m : PseudomeasureSpace d β)
    (k : Fin d → ℤ) :
    Real.exp (β' * freqNorm k) * ‖m.coeff k‖ ≤ ‖m‖ * Real.exp (-(β - β') * freqNorm k) :=
  (mul_le_mul_of_nonneg_left (norm_coeff_le_mul_exp_neg m k) (Real.exp_nonneg _)).trans_eq <| by
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- For $0 < \beta$ and $\beta' < \beta$, every pseudomeasure $m \in PM^\beta(\mathbb{T}^d)$
synthesizes a genuine element of $B_{\beta'}(\mathbb{T}^d)$ with Fourier coefficients `m.coeff`. -/
def toWienerSpace {d : ℕ} {β' β : ℝ} (hβ : 0 < β) (hlt : β' < β)
    (m : PseudomeasureSpace d β) : WienerSpace d β' :=
  ⟨synthesizeRealContinuous m.coeff (summable_norm_coeff_of_pos hβ m), by
    rw [torusFourierCoeff_synthesizeRealContinuous (summable_norm_coeff_of_pos hβ m) m.conj_coeff]
    exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (exp_mul_coeff_le_sub m) ((summable_exp_neg_mul_freqNorm (sub_pos.2 hlt)).mul_left ‖m‖)⟩

@[simp] theorem torusFourierCoeff_toWienerSpace {d : ℕ} {β' β : ℝ} (hβ : 0 < β) (hlt : β' < β)
    (m : PseudomeasureSpace d β) : torusFourierCoeff (m.toWienerSpace hβ hlt) = m.coeff :=
  torusFourierCoeff_synthesizeRealContinuous (summable_norm_coeff_of_pos hβ m) m.conj_coeff
theorem norm_toWienerSpace_le {d : ℕ} {β' β : ℝ} (hβ : 0 < β) (hlt : β' < β)
    (m : PseudomeasureSpace d β) :
    ‖m.toWienerSpace hβ hlt‖ ≤ ‖m‖ * ∑' k : Fin d → ℤ, Real.exp (-(β - β') * freqNorm k) := by
  have hexp := summable_exp_neg_mul_freqNorm (d := d) (sub_pos.2 hlt)
  rw [WienerSpace.norm_def, ← hexp.tsum_mul_left ‖m‖]
  exact (m.toWienerSpace hβ hlt).summable_exp_mul_fourierCoeff.tsum_le_tsum
    (fun k ↦ by rw [torusFourierCoeff_toWienerSpace]; exact exp_mul_coeff_le_sub m k)
    (hexp.mul_left ‖m‖)

/-- Continuous function synthesized on `Torus d` from $m \in PM^\beta(\mathbb{T}^d)$ ($\beta > 0$).
-/
def toContinuousMapOfPos {d : ℕ} {β : ℝ} (hβ : 0 < β) (m : PseudomeasureSpace d β) :
    C(Torus d, ℝ) := (m.toWienerSpace hβ hβ).toContinuousMap
@[simp] theorem torusFourierCoeff_toContinuousMapOfPos {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : PseudomeasureSpace d β) : torusFourierCoeff (m.toContinuousMapOfPos hβ) = m.coeff :=
  torusFourierCoeff_toWienerSpace hβ hβ m
theorem norm_toContinuousMapOfPos_le {d : ℕ} {β : ℝ} (hβ : 0 < β) (m : PseudomeasureSpace d β) :
    ‖m.toContinuousMapOfPos hβ‖ ≤ ‖m‖ * ∑' k : Fin d → ℤ, Real.exp (-β * freqNorm k) :=
  (WienerSpace.norm_toContinuousMap_le _ le_rfl).trans
    ((norm_toWienerSpace_le hβ hβ m).trans_eq (by simp))
theorem dualPairing_toContinuousMapOfPos {d : ℕ} {β : ℝ} (hβ : 0 < β) (f : WienerSpace d 0)
    (m : PseudomeasureSpace d β) :
    dualPairing f (PseudomeasureSpace.castLE hβ.le m) =
      ∫ x, f x * m.toContinuousMapOfPos hβ x ∂(torusHaar d) := by
  apply Complex.ofReal_injective; rw [coe_dualPairing]
  have hmul := torusFourierCoeff_mul (f := f.toContinuousMap) (g := m.toContinuousMapOfPos hβ)
    (f.summable_norm_fourierCoeff le_rfl)
    (by simpa [torusFourierCoeff_toContinuousMapOfPos] using summable_norm_coeff_of_pos hβ m) 0
  have hlhs : torusFourierCoeff (f.toContinuousMap * m.toContinuousMapOfPos hβ) 0 =
      ((∫ x, f x * m.toContinuousMapOfPos hβ x ∂(torusHaar d) : ℝ) : ℂ) := by
    rw [torusFourierCoeff_def, neg_zero, torusFourier_zero]
    simp only [ContinuousMap.one_apply, one_mul, ContinuousMap.mul_apply]
    exact integral_complex_ofReal
  rw [hlhs, torusFourierCoeff_toContinuousMapOfPos] at hmul; rw [hmul]
  simpa [zero_sub] using
    (Equiv.neg (Fin d → ℤ)).tsum_eq fun k ↦ torusFourierCoeff f (-k) * m.coeff k
end PseudomeasureSpace

/-! ### 6. Bounded Radon Measures $\mathcal{BM}(\mathbb{T}^d)$ and Dirac Mass Separation -/

/-- The Banach space $\mathcal{BM}(\mathbb{T}^d)$ of bounded regular real Radon measures. -/
abbrev BoundedRadonMeasure (d : ℕ) : Type :=
  MeasureTheory.VectorMeasure.regularSubmodule (Torus d) ℝ
/-- Unit Dirac point mass $\delta_x \in \mathcal{BM}(\mathbb{T}^d)$ at $x \in \mathbb{T}^d$. -/
abbrev diracMeasure {d : ℕ} (x : Torus d) : BoundedRadonMeasure d :=
  MeasureTheory.VectorMeasure.regularSubmodule.dirac x

namespace BoundedRadonMeasure
private def reMode {d : ℕ} (k : Fin d → ℤ) : C(Torus d, ℝ) :=
  ⟨fun x ↦ (torusFourier (-k) x).re, Complex.continuous_re.comp (torusFourier (-k)).continuous⟩
private def imMode {d : ℕ} (k : Fin d → ℤ) : C(Torus d, ℝ) :=
  ⟨fun x ↦ (torusFourier (-k) x).im, Complex.continuous_im.comp (torusFourier (-k)).continuous⟩

/-- The $k$-th Fourier coefficient $\hat{\mu}_k = \int_{\mathbb{T}^d} e^{-i k \cdot x}\,d\mu(x)$. -/
def fourierCoeff {d : ℕ} (μ : BoundedRadonMeasure d) (k : Fin d → ℤ) : ℂ :=
  (MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ μ (reMode k) : ℂ) +
    Complex.I * (MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ μ (imMode k) : ℂ)

private def wienerToCtsCLM (d : ℕ) : WienerSpace d 0 →L[ℝ] C(Torus d, ℝ) :=
  LinearMap.mkContinuous
    { toFun := WienerSpace.toContinuousMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun f ↦ by simpa using WienerSpace.norm_toContinuousMap_le f le_rfl
private def toWienerDual (d : ℕ) : BoundedRadonMeasure d →L[ℝ] StrongDual ℝ (WienerSpace d 0) :=
  (wienerToCtsCLM d).precomp ℝ |>.comp
    (MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ)
private lemma toWienerDual_apply {d : ℕ} (μ : BoundedRadonMeasure d) (f : WienerSpace d 0) :
    toWienerDual d μ f =
      MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ μ f.toContinuousMap := rfl
private lemma dualCoeff_toWienerDual {d : ℕ} (μ : BoundedRadonMeasure d) (k : Fin d → ℤ) :
    PseudomeasureSpace.dualCoeff (toWienerDual d μ) k = fourierCoeff μ k := by
  have hre : (PseudomeasureSpace.trigMode (-k) 1).toContinuousMap = reMode k := by
    ext x; change (1 * torusFourier (-k) x).re = (torusFourier (-k) x).re; rw [one_mul]
  have him : (PseudomeasureSpace.trigMode (-k) (-Complex.I)).toContinuousMap = imMode k := by
    ext x; change (-Complex.I * torusFourier (-k) x).re = (torusFourier (-k) x).im; simp
  simp only [PseudomeasureSpace.dualCoeff, fourierCoeff, toWienerDual_apply, hre, him]
private lemma norm_toWienerDual_le {d : ℕ} (μ : BoundedRadonMeasure d) :
    ‖toWienerDual d μ‖ ≤ ‖μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun f ↦ ?_
  rw [toWienerDual_apply]
  exact ((MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ μ).le_opNorm
    f.toContinuousMap).trans (mul_le_mul
      (MeasureTheory.VectorMeasure.regularSubmodule.norm_toDual_le μ)
      (WienerSpace.norm_toContinuousMap_le f le_rfl) (norm_nonneg _) (norm_nonneg μ))

theorem fourierCoeff_neg {d : ℕ} (μ : BoundedRadonMeasure d) (k : Fin d → ℤ) :
    fourierCoeff μ (-k) = conj (fourierCoeff μ k) := by
  rw [← dualCoeff_toWienerDual, ← dualCoeff_toWienerDual]
  exact PseudomeasureSpace.dualCoeff_neg (toWienerDual d μ) k
theorem norm_fourierCoeff_le {d : ℕ} (μ : BoundedRadonMeasure d) (k : Fin d → ℤ) :
    ‖fourierCoeff μ k‖ ≤ ‖μ‖ := by
  rw [← dualCoeff_toWienerDual]
  exact (PseudomeasureSpace.norm_dualCoeff_le (toWienerDual d μ) k).trans (norm_toWienerDual_le μ)
@[simp] theorem fourierCoeff_dirac {d : ℕ} (x : Torus d) (k : Fin d → ℤ) :
    fourierCoeff (diracMeasure x) k = torusFourier (-k) x := by
  simp only [fourierCoeff, diracMeasure,
    MeasureTheory.VectorMeasure.regularSubmodule.toDual_dirac_apply, reMode, imMode,
    ContinuousMap.coe_mk]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Contractive continuous linear embedding $\mathcal{BM}(\mathbb{T}^d) \toL[\mathbb{R}]
PM^0(\mathbb{T}^d)$. -/
def toPseudomeasure (d : ℕ) : BoundedRadonMeasure d →L[ℝ] PseudomeasureSpace d 0 :=
  (PseudomeasureSpace.toWienerDualEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (toWienerDual d)
@[simp] theorem toPseudomeasure_coeff {d : ℕ} (μ : BoundedRadonMeasure d) (k : Fin d → ℤ) :
    (toPseudomeasure d μ).coeff k = fourierCoeff μ k := dualCoeff_toWienerDual μ k
theorem norm_toPseudomeasure_le {d : ℕ} (μ : BoundedRadonMeasure d) :
    ‖toPseudomeasure d μ‖ ≤ ‖μ‖ := by
  change ‖(PseudomeasureSpace.toWienerDualEquiv d).symm (toWienerDual d μ)‖ ≤ ‖μ‖
  rw [LinearIsometryEquiv.norm_map]; exact norm_toWienerDual_le μ
theorem dualPairing_toPseudomeasure {d : ℕ} (f : WienerSpace d 0) (μ : BoundedRadonMeasure d) :
    dualPairing f (toPseudomeasure d μ) =
      MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ μ f.toContinuousMap := by
  rw [← PseudomeasureSpace.toWienerDualEquiv_apply]
  change PseudomeasureSpace.toWienerDualEquiv d
    ((PseudomeasureSpace.toWienerDualEquiv d).symm (toWienerDual d μ)) f = _
  rw [LinearIsometryEquiv.apply_symm_apply, toWienerDual_apply]

theorem toPseudomeasure_injective (d : ℕ) : Function.Injective (toPseudomeasure d) := by
  intro μ₁ μ₂ h
  have hsub : toPseudomeasure d (μ₁ - μ₂) = 0 := by rw [map_sub, h, sub_self]
  set μ := μ₁ - μ₂
  have hcoeff (k : Fin d → ℤ) : fourierCoeff μ k = 0 := by
    rw [← toPseudomeasure_coeff, hsub, PseudomeasureSpace.zero_coeff]
  set L := MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ μ
  let reMap (ψ : C(Torus d, ℂ)) : C(Torus d, ℝ) :=
    ⟨fun x ↦ (ψ x).re, Complex.continuous_re.comp ψ.continuous⟩
  let imMap (ψ : C(Torus d, ℂ)) : C(Torus d, ℝ) :=
    ⟨fun x ↦ (ψ x).im, Complex.continuous_im.comp ψ.continuous⟩
  let LC : C(Torus d, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun ψ ↦ (L (reMap ψ) : ℂ) + Complex.I * (L (imMap ψ) : ℂ)
      map_add' ψ₁ ψ₂ := by
        have h1 : reMap (ψ₁ + ψ₂) = reMap ψ₁ + reMap ψ₂ := by ext x; rfl
        have h2 : imMap (ψ₁ + ψ₂) = imMap ψ₁ + imMap ψ₂ := by ext x; rfl
        rw [h1, h2, map_add, map_add]; push_cast; ring
      map_smul' c ψ := by
        have h1 : reMap (c • ψ) = c.re • reMap ψ - c.im • imMap ψ := by
          ext x; simp [reMap, imMap, Complex.mul_re]
        have h2 : imMap (c • ψ) = c.im • reMap ψ + c.re • imMap ψ := by
          ext x; simp [reMap, imMap, Complex.mul_im]; ring
        simp only [RingHom.id_apply, h1, h2, map_sub, map_add, map_smul, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
        apply Complex.ext <;> simp; ring }
    (2 * ‖L‖) fun ψ ↦ by
      have hre_n : ‖reMap ψ‖ ≤ ‖ψ‖ := (ContinuousMap.norm_le _ (norm_nonneg ψ)).2 fun x ↦
        (Complex.abs_re_le_norm _).trans (ψ.norm_coe_le_norm x)
      have him_n : ‖imMap ψ‖ ≤ ‖ψ‖ := (ContinuousMap.norm_le _ (norm_nonneg ψ)).2 fun x ↦
        (Complex.abs_im_le_norm _).trans (ψ.norm_coe_le_norm x)
      have h1 := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hre_n (norm_nonneg L))
      have h2 := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left him_n (norm_nonneg L))
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]; linarith
  have hker :
      Submodule.span ℂ (Set.range (torusFourier (d := d))) ≤ LinearMap.ker LC.toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    have hre : reMap (torusFourier k) = reMode (-k) := by ext x; simp [reMap, reMode]
    have him : imMap (torusFourier k) = imMode (-k) := by ext x; simp [imMap, imMode]
    change (L (reMap (torusFourier k)) : ℂ) + Complex.I * (L (imMap (torusFourier k)) : ℂ) = 0
    rw [hre, him]; exact hcoeff (-k)
  have htop : (LinearMap.ker LC.toLinearMap : Set C(Torus d, ℂ)) = Set.univ := by
    have hcl := (isClosed_singleton.preimage LC.continuous).closure_subset_iff.2 hker
    change (Submodule.span ℂ (Set.range (torusFourier (d := d)))).topologicalClosure ≤
      LinearMap.ker LC.toLinearMap at hcl
    rw [span_torusFourier_closure_eq_top] at hcl; exact Set.eq_univ_of_univ_subset hcl
  have hL0 : L = 0 := by
    ext φ
    let φC : C(Torus d, ℂ) := ⟨fun x ↦ (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
    have h0 : LC φC = 0 :=
      show φC ∈ (LinearMap.ker LC.toLinearMap : Set C(Torus d, ℂ)) from htop ▸ Set.mem_univ φC
    have hre_φ : reMap φC = φ := by ext x; simp [reMap, φC]
    have him_φ : imMap φC = 0 := by ext x; simp [imMap, φC]
    have hre0 := congrArg Complex.re h0
    change ((L (reMap φC) : ℂ) + Complex.I * (L (imMap φC) : ℂ)).re = 0 at hre0
    rw [hre_φ, him_φ, map_zero] at hre0; simpa using hre0
  exact sub_eq_zero.1
    (MeasureTheory.VectorMeasure.regularSubmodule.toDual_injective (hL0.trans (map_zero _).symm))

private def ofContinuousDensityRaw (d : ℕ) (g : C(Torus d, ℝ)) : BoundedRadonMeasure d :=
  ⟨(torusHaar d).withDensityᵥ g, by
    rw [MeasureTheory.VectorMeasure.mem_regularSubmodule]
    exact (Measure.variation_withDensityᵥ_absolutelyContinuous (torusHaar d) g).regular⟩
private lemma toDual_ofContinuousDensityRaw {d : ℕ} (g φ : C(Torus d, ℝ)) :
    MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ
      (ofContinuousDensityRaw d g) φ = ∫ x, φ x * g x ∂(torusHaar d) := by
  rw [MeasureTheory.VectorMeasure.regularSubmodule.toDual_apply]
  exact MeasureTheory.VectorMeasure.integral_mul_withDensityᵥ
    (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
private lemma norm_ofContinuousDensityRaw_le {d : ℕ} (g : C(Torus d, ℝ)) :
    ‖ofContinuousDensityRaw d g‖ ≤ ‖g‖ := by
  rw [MeasureTheory.VectorMeasure.regularSubmodule.norm_def, Measure.real]
  have hle1 := Measure.variation_withDensityᵥ_le (torusHaar d) g Set.univ
  have hle2 : ((torusHaar d).withDensity fun x ↦ ‖g x‖ₑ) Set.univ ≤
      ((torusHaar d).withDensity fun _ ↦ ‖g‖ₑ) Set.univ :=
    withDensity_mono
      (Filter.Eventually.of_forall fun x ↦ eNorm_le_iff_norm_le.2 (g.norm_coe_le_norm x)) Set.univ
  have hconst : ((torusHaar d).withDensity fun _ : Torus d ↦ ‖g‖ₑ) Set.univ = ENNReal.ofReal ‖g‖ :=
    by rw [withDensity_const, smul_apply, measure_univ, smul_eq_mul, mul_one, ofReal_norm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle1.trans (hle2.trans_eq hconst))).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg g))

/-- Contractive embedding $C(\mathbb{T}^d, \mathbb{R}) \toL[\mathbb{R}] \mathcal{BM}(\mathbb{T}^d)$
sending $g$ to $g\,dx$ with respect to `torusHaar d`. -/
def ofContinuousDensity (d : ℕ) : C(Torus d, ℝ) →L[ℝ] BoundedRadonMeasure d :=
  LinearMap.mkContinuous
    { toFun := ofContinuousDensityRaw d
      map_add' g₁ g₂ := by
        apply MeasureTheory.VectorMeasure.regularSubmodule.toDual_injective; ext φ
        rw [map_add, add_apply, toDual_ofContinuousDensityRaw, toDual_ofContinuousDensityRaw,
          toDual_ofContinuousDensityRaw]
        have hint (h : C(Torus d, ℝ)) : Integrable (fun x ↦ φ x * h x) (torusHaar d) :=
          (φ.continuous.mul h.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
        simpa [ContinuousMap.add_apply, mul_add] using integral_add (hint g₁) (hint g₂)
      map_smul' r g := by
        apply MeasureTheory.VectorMeasure.regularSubmodule.toDual_injective; ext φ
        rw [RingHom.id_apply, map_smul, smul_apply, smul_eq_mul, toDual_ofContinuousDensityRaw,
          toDual_ofContinuousDensityRaw, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring) }
    1 fun g ↦ by simpa using norm_ofContinuousDensityRaw_le g
theorem toDual_ofContinuousDensity {d : ℕ} (g φ : C(Torus d, ℝ)) :
    MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ
      (ofContinuousDensity d g) φ = ∫ x, φ x * g x ∂(torusHaar d) :=
  toDual_ofContinuousDensityRaw g φ
theorem norm_ofContinuousDensity_le {d : ℕ} (g : C(Torus d, ℝ)) :
    ‖ofContinuousDensity d g‖ ≤ ‖g‖ := norm_ofContinuousDensityRaw_le g
@[simp] theorem fourierCoeff_ofContinuousDensity {d : ℕ} (g : C(Torus d, ℝ)) (k : Fin d → ℤ) :
    fourierCoeff (ofContinuousDensity d g) k = torusFourierCoeff g k := by
  simp only [fourierCoeff, toDual_ofContinuousDensity, reMode, imMode, ContinuousMap.coe_mk]
  have hcr : Continuous (fun x : Torus d ↦ ((torusFourier (-k) x).re * g x : ℝ)) :=
    (Complex.continuous_re.comp (torusFourier (-k)).continuous).mul g.continuous
  have hci : Continuous (fun x : Torus d ↦ ((torusFourier (-k) x).im * g x : ℝ)) :=
    (Complex.continuous_im.comp (torusFourier (-k)).continuous).mul g.continuous
  have hint_re : Integrable (fun x ↦ (((torusFourier (-k) x).re * g x : ℝ) : ℂ)) (torusHaar d) :=
    (hcr.integrable_of_hasCompactSupport (.of_compactSpace _)).ofReal
  have hint_im :
      Integrable (fun x ↦ Complex.I * (((torusFourier (-k) x).im * g x : ℝ) : ℂ)) (torusHaar d) :=
    (hci.integrable_of_hasCompactSupport (.of_compactSpace _)).ofReal.const_mul Complex.I
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add hint_re hint_im, torusFourierCoeff_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); push_cast
  calc ((torusFourier (-k) x).re : ℂ) * (g x : ℂ) +
          Complex.I * (((torusFourier (-k) x).im : ℂ) * (g x : ℂ))
      = (((torusFourier (-k) x).re : ℂ) + (torusFourier (-k) x).im * Complex.I) * (g x : ℂ) := by
        ring
    _ = torusFourier (-k) x * (g x : ℂ) := by rw [Complex.re_add_im]
end BoundedRadonMeasure

/-- For $\beta > 0$, every $m \in PM^\beta(\mathbb{T}^d)$ induces a bounded Radon measure via
`m.toContinuousMapOfPos hβ`. -/
def PseudomeasureSpace.toBoundedRadonMeasure {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : PseudomeasureSpace d β) : BoundedRadonMeasure d :=
  BoundedRadonMeasure.ofContinuousDensity d (m.toContinuousMapOfPos hβ)

@[simp] theorem PseudomeasureSpace.toPseudomeasure_toBoundedRadonMeasure {d : ℕ} {β : ℝ}
    (hβ : 0 < β) (m : PseudomeasureSpace d β) :
    BoundedRadonMeasure.toPseudomeasure d (m.toBoundedRadonMeasure hβ) =
      PseudomeasureSpace.castLE hβ.le m := by
  ext k
  rw [BoundedRadonMeasure.toPseudomeasure_coeff, PseudomeasureSpace.toBoundedRadonMeasure,
    BoundedRadonMeasure.fourierCoeff_ofContinuousDensity,
    PseudomeasureSpace.torusFourierCoeff_toContinuousMapOfPos, PseudomeasureSpace.castLE_coeff]

/-- Weak-$\ast$ convergence in $\mathcal{BM}(\mathbb{T}^d)$ against $C(\mathbb{T}^d, \mathbb{R})$.
-/
def TendstoWeakStarBM {d : ℕ} (μ : ℕ → BoundedRadonMeasure d) (μ₀ : BoundedRadonMeasure d) :
    Prop :=
  Tendsto (fun n ↦ StrongDual.toWeakDual
      (MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ (μ n))) atTop
    (𝓝 (StrongDual.toWeakDual
      (MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ μ₀)))

@[simp] theorem tendstoWeakStarBM_iff {d : ℕ} {μ : ℕ → BoundedRadonMeasure d}
    {μ₀ : BoundedRadonMeasure d} :
    TendstoWeakStarBM μ μ₀ ↔ ∀ φ : C(Torus d, ℝ),
      Tendsto (fun n ↦ MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ (μ n) φ)
        atTop (𝓝 (MeasureTheory.VectorMeasure.regularSubmodule.toDual (Torus d) ℝ μ₀ φ)) :=
  tendsto_iff_forall_eval_tendsto_topDualPairing

theorem TendstoWeakStarBM.tendsto_fourierCoeff {d : ℕ} {μ : ℕ → BoundedRadonMeasure d}
    {μ₀ : BoundedRadonMeasure d} (h : TendstoWeakStarBM μ μ₀) (k : Fin d → ℤ) :
    Tendsto (fun n ↦ BoundedRadonMeasure.fourierCoeff (μ n) k) atTop
      (𝓝 (BoundedRadonMeasure.fourierCoeff μ₀ k)) := by
  rw [tendstoWeakStarBM_iff] at h
  exact ((Complex.continuous_ofReal.tendsto _).comp (h (BoundedRadonMeasure.reMode k))).add
    (((Complex.continuous_ofReal.tendsto _).comp (h (BoundedRadonMeasure.imMode k))).const_mul
      Complex.I)

theorem tendstoWeakStarBM_dirac {d : ℕ} {x : ℕ → Torus d} {x₀ : Torus d}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    TendstoWeakStarBM (fun n ↦ diracMeasure (x n)) (diracMeasure x₀) := by
  rw [tendstoWeakStarBM_iff]; intro φ
  simp only [diracMeasure, MeasureTheory.VectorMeasure.regularSubmodule.toDual_dirac_apply]
  exact (φ.continuous.tendsto x₀).comp hx

/-- Whenever $\varepsilon / (2\pi)$ is irrational,
$\|\delta_0 - \delta_\varepsilon\|_{PM^0} = 2$. -/
theorem norm_dirac_sub_dirac_of_irrational {ε : ℝ} (hε : Irrational (ε / (2 * Real.pi))) :
    ‖BoundedRadonMeasure.toPseudomeasure 1
      (diracMeasure 0 - diracMeasure (fun _ : Fin 1 ↦ (ε : AddCircle (2 * Real.pi))))‖ = 2 := by
  set xε : Torus 1 := fun _ : Fin 1 ↦ (ε : AddCircle (2 * Real.pi))
  set m : PseudomeasureSpace 1 0 :=
    BoundedRadonMeasure.toPseudomeasure 1 (diracMeasure 0 - diracMeasure xε)
  apply le_antisymm
  · refine (BoundedRadonMeasure.norm_toPseudomeasure_le _).trans ((norm_sub_le _ _).trans_eq ?_)
    rw [MeasureTheory.VectorMeasure.regularSubmodule.norm_dirac,
      MeasureTheory.VectorMeasure.regularSubmodule.norm_dirac]; norm_num
  · have hdense : DenseRange (fun n : ℤ ↦ n • (ε : AddCircle (2 * Real.pi))) :=
      AddCircle.denseRange_zsmul_coe_iff.2 hε
    let φ : AddCircle (2 * Real.pi) → ℝ := fun z ↦ ‖(1 : ℂ) - fourier 1 z‖
    have hφ_cont : Continuous φ := (continuous_const.sub (fourier 1).continuous).norm
    let zstar : AddCircle (2 * Real.pi) := (Real.pi : AddCircle (2 * Real.pi))
    have hφ_zstar : φ zstar = 2 := by
      dsimp only [φ, zstar]; rw [fourier_coe_apply]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      have hexp : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑Real.pi / ↑(2 * Real.pi) =
          ↑Real.pi * Complex.I := by push_cast; field_simp [hpi]
      rw [hexp, Complex.exp_pi_mul_I]; norm_num
    by_contra hlt; push Not at hlt
    let δ : ℝ := 2 - ‖m‖
    have hU_open : IsOpen {z | 2 - δ / 2 < φ z} := isOpen_lt continuous_const hφ_cont
    have hzstar_mem : zstar ∈ {z | 2 - δ / 2 < φ z} := by
      change 2 - δ / 2 < φ zstar; rw [hφ_zstar]; dsimp only [δ]; linarith
    obtain ⟨_, hwU, n, rfl⟩ := mem_closure_iff.1 (hdense zstar) _ hU_open hzstar_mem
    have hmode : fourier 1 (n • (ε : AddCircle (2 * Real.pi))) =
        fourier n (ε : AddCircle (2 * Real.pi)) := by
      have hzsmul : n • (ε : AddCircle (2 * Real.pi)) =
          (((n : ℝ) * ε : ℝ) : AddCircle (2 * Real.pi)) := by
        rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      rw [hzsmul, fourier_coe_apply, fourier_coe_apply]; congr 1; push_cast; ring
    let kn : Fin 1 → ℤ := fun _ ↦ -n
    have hcoeff : m.coeff kn = (1 : ℂ) - fourier n (ε : AddCircle (2 * Real.pi)) := by
      have hsub : m = BoundedRadonMeasure.toPseudomeasure 1 (diracMeasure 0) -
          BoundedRadonMeasure.toPseudomeasure 1 (diracMeasure xε) := map_sub _ _ _
      rw [hsub, PseudomeasureSpace.sub_coeff, BoundedRadonMeasure.toPseudomeasure_coeff,
        BoundedRadonMeasure.toPseudomeasure_coeff, BoundedRadonMeasure.fourierCoeff_dirac,
        BoundedRadonMeasure.fourierCoeff_dirac, torusFourier_eval_zero]
      have hneg_kn : -kn = fun _ : Fin 1 ↦ n := by ext i; simp [kn]
      rw [hneg_kn, torusFourier_apply]; simp [xε]
    have hle_m : φ (n • (ε : AddCircle (2 * Real.pi))) ≤ ‖m‖ := by
      dsimp only [φ]; rw [hmode, ← hcoeff]; exact m.norm_coeff_le_norm le_rfl kn
    have hgt : 2 - δ / 2 < φ (n • (ε : AddCircle (2 * Real.pi))) := hwU
    dsimp only [δ] at hgt; linarith

/-- For every nonzero rational $q \in \mathbb{Q} \setminus \{0\}$,
$\|\delta_0 - \delta_q\|_{PM^0} = 2$. -/
theorem norm_dirac_sub_dirac_rat {q : ℚ} (hq : q ≠ 0) :
    ‖BoundedRadonMeasure.toPseudomeasure 1
      (diracMeasure 0 - diracMeasure (fun _ : Fin 1 ↦ ((q : ℝ) : AddCircle (2 * Real.pi))))‖ =
        2 := by
  apply norm_dirac_sub_dirac_of_irrational
  have hirr : Irrational (((q / 2 : ℚ) : ℝ) / Real.pi) :=
    irrational_pi.ratCast_div (div_ne_zero hq two_ne_zero)
  convert hirr using 1; push_cast; ring

end Papers.arxiv_2512_11210
