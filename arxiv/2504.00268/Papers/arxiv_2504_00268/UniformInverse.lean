module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00268.InverseExpansion

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Analytic.Inverse

/-!
# Quantitative Uniform Local Inverse for Polynomial Coordinate Maps

Formalizes the uniform quantitative local inverse theorem (`uniform_localInverse_polyCoordMap`)
and uniform small-ball left-inverse corollary (`uniform_localInverse_left_inv`) for families of
polynomial coordinate maps $\mathcal{H}(X) = \Gamma X + \sum_{k=2}^m \Theta_k \Lambda_k(X)$ with
uniformly bounded coefficients and determinant bounded away from zero, providing uniform
analyticity radius, linear norm bound, $\mathcal{O}(\|Y\|^4)$ value remainder, and
$\mathcal{O}(\|Y\|^3)$ derivative remainder relative to the cubic inverse expansion \eqref{psinvH}
from Section 1.1 of `arXiv:2504.00268`.

## Main declarations

* `Papers.arxiv_2504_00268.uniform_localInverse_polyCoordMap`: uniform analyticity ball
  `Metric.ball 0 r_inv`, right-inverse and chain-rule derivative identities, uniform linear bound,
  uniform quartic value remainder, and uniform cubic derivative remainder for $\mathcal{H}^{-1}$.
* `Papers.arxiv_2504_00268.uniform_localInverse_left_inv`: uniform small-ball left-inverse
  property $\mathcal{H}^{-1}(\mathcal{H}(X)) = X$ on `Metric.ball 0 r_x`.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 1.1 (`\label{psinvH}`), Sections 2–3 (uniform inverse bounds for parameter families):
    `uniform_localInverse_polyCoordMap`, `uniform_localInverse_left_inv`.
-/

public section

open Filter Matrix Topology

namespace Papers.arxiv_2504_00268

/-! ### 1. Degree-Order Value and Derivative Calculus on the Unit Ball -/

private structure HasDegBound (d : ℕ) (C C' : ℝ) (f : (Fin 2 → ℝ) → ℝ) : Prop where
  diff : Differentiable ℝ f
  val : ∀ Y : Fin 2 → ℝ, ‖Y‖ ≤ 1 → |f Y| ≤ C * ‖Y‖ ^ d
  deriv : ∀ Y : Fin 2 → ℝ, ‖Y‖ ≤ 1 → ‖fderiv ℝ f Y‖ ≤ C' * ‖Y‖ ^ (d - 1)

private lemma hasDegBound_zero (d : ℕ) : HasDegBound d 0 0 (fun _ ↦ 0) where
  diff := differentiable_const 0
  val Y _ := by simp
  deriv Y _ := by simp

private lemma HasDegBound.add {d : ℕ} {C₁ C₁' C₂ C₂' : ℝ} {f g : (Fin 2 → ℝ) → ℝ}
    (hf : HasDegBound d C₁ C₁' f) (hg : HasDegBound d C₂ C₂' g) :
    HasDegBound d (C₁ + C₂) (C₁' + C₂') (fun Y ↦ f Y + g Y) where
  diff := hf.diff.add hg.diff
  val Y hY :=
    (abs_add_le (f Y) (g Y)).trans
      ((add_le_add (hf.val Y hY) (hg.val Y hY)).trans_eq (add_mul C₁ C₂ _).symm)
  deriv Y hY := by
    have hfd : fderiv ℝ (fun Z ↦ f Z + g Z) Y = fderiv ℝ f Y + fderiv ℝ g Y :=
      fderiv_add (hf.diff Y) (hg.diff Y)
    rw [hfd]
    exact (norm_add_le _ _).trans
      ((add_le_add (hf.deriv Y hY) (hg.deriv Y hY)).trans_eq (add_mul C₁' C₂' _).symm)

private lemma HasDegBound.congr_fun {d : ℕ} {C C' : ℝ} {f : (Fin 2 → ℝ) → ℝ}
    (hf : HasDegBound d C C' f) (g : (Fin 2 → ℝ) → ℝ) (h : ∀ Y, f Y = g Y) :
    HasDegBound d C C' g := by
  rwa [show g = f from funext fun Y ↦ (h Y).symm]

private lemma hasDegBound_const_mul {d : ℕ} {C C' B : ℝ} (c : ℝ) {f : (Fin 2 → ℝ) → ℝ}
    (hc : |c| ≤ B) (hf : HasDegBound d C C' f) :
    HasDegBound d (B * C) (B * C') (fun Y ↦ c * f Y) where
  diff := hf.diff.const_mul c
  val Y hY := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hc (hf.val Y hY) (abs_nonneg _) (by linarith [abs_nonneg c])
  deriv Y hY := by
    have hfd : fderiv ℝ (fun Z ↦ c * f Z) Y = c • fderiv ℝ f Y :=
      fderiv_const_mul (hf.diff Y) c
    rw [hfd, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hc (hf.deriv Y hY) (norm_nonneg _) (by linarith [abs_nonneg c])

private lemma hasDegBound_mono_deg {d₁ d₂ : ℕ} {C C' : ℝ} {f : (Fin 2 → ℝ) → ℝ}
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hd : d₂ ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hf : HasDegBound d₁ C C' f) : HasDegBound d₂ C C' f where
  diff := hf.diff
  val Y hY := (hf.val Y hY).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg Y) hY hd) hC)
  deriv Y hY := (hf.deriv Y hY).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg Y) hY (by omega)) hC')

private lemma hasDegBound_mul {d₁ d₂ : ℕ} {C₁ C₁' C₂ C₂' : ℝ} {f g : (Fin 2 → ℝ) → ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hf : HasDegBound d₁ C₁ C₁' f) (hg : HasDegBound d₂ C₂ C₂' g) :
    HasDegBound (d₁ + d₂) (C₁ * C₂) (C₁ * C₂' + C₂ * C₁') (fun Y ↦ f Y * g Y) where
  diff := hf.diff.mul hg.diff
  val Y hY := by
    rw [abs_mul]
    exact (mul_le_mul (hf.val Y hY) (hg.val Y hY) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [pow_add]; ring)
  deriv Y hY := by
    have hfd : fderiv ℝ (fun Z ↦ f Z * g Z) Y = f Y • fderiv ℝ g Y + g Y • fderiv ℝ f Y :=
      fderiv_mul (hf.diff Y) (hg.diff Y)
    rw [hfd]
    have h1 : ‖f Y • fderiv ℝ g Y‖ ≤ C₁ * C₂' * ‖Y‖ ^ (d₁ + d₂ - 1) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (hf.val Y hY) (hg.deriv Y hY) (norm_nonneg _) (by positivity)).trans_eq ?_
      have he : d₁ + (d₂ - 1) = d₁ + d₂ - 1 := by omega
      rw [← he, pow_add]; ring
    have h2 : ‖g Y • fderiv ℝ f Y‖ ≤ C₂ * C₁' * ‖Y‖ ^ (d₁ + d₂ - 1) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (hg.val Y hY) (hf.deriv Y hY) (norm_nonneg _) (by positivity)).trans_eq ?_
      have he : d₂ + (d₁ - 1) = d₁ + d₂ - 1 := by omega
      rw [← he, pow_add]; ring
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_mul _ _ _).symm)

private lemma hasDegBound_pow {C C' : ℝ} {f : (Fin 2 → ℝ) → ℝ}
    (hC : 0 ≤ C) (hf : HasDegBound 1 C C' f) :
    ∀ k : ℕ, 1 ≤ k →
      HasDegBound k (C ^ k) ((k : ℝ) * C ^ (k - 1) * C') (fun Y ↦ f Y ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using hf
  | k + 2, _ => by
      have ih := hasDegBound_pow hC hf (k + 1) (by omega)
      have hmul := hasDegBound_mul hC (pow_nonneg hC (k + 1)) le_rfl (by omega) hf ih
      convert hmul using 1
      · omega
      · ring
      · simp only [Nat.add_sub_cancel]; push_cast; ring
      · ext Y; rw [pow_succ']

private lemma hasDegBound_sum {ι : Type*} (s : Finset ι) {d : ℕ} {C C' : ι → ℝ}
    {f : ι → (Fin 2 → ℝ) → ℝ} (h : ∀ i ∈ s, HasDegBound d (C i) (C' i) (f i)) :
    HasDegBound d (∑ i ∈ s, C i) (∑ i ∈ s, C' i) (fun Y ↦ ∑ i ∈ s, f i Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDegBound_zero d
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma hasDegBound_mulVec_coord {d q : ℕ} {B C C' : ℝ} {M : Matrix (Fin 2) (Fin q) ℝ}
    {v : (Fin 2 → ℝ) → Fin q → ℝ} (hM : ∀ i r, |M i r| ≤ B)
    (hv : ∀ r : Fin q, HasDegBound d C C' (fun Y ↦ v Y r)) (i : Fin 2) :
    HasDegBound d ((q : ℝ) * B * C) ((q : ℝ) * B * C') (fun Y ↦ (M.mulVec (v Y)) i) := by
  have hs := hasDegBound_sum Finset.univ fun r _ ↦
    hasDegBound_const_mul (M i r) (hM i r) (hv r)
  convert hs using 1
  · simp [mul_assoc]
  · simp [mul_assoc]
  · ext Y; simp only [mulVec, dotProduct]

private lemma hasDegBound_mulVec_monomialVec {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 0 ≤ B)
    {M : Matrix (Fin 2) (Fin (k + 1)) ℝ} (hM : ∀ i r, |M i r| ≤ B) (i : Fin 2) :
    HasDegBound k ((k + 1 : ℝ) * B) ((k + 1 : ℝ) * B * (2 * (k : ℝ)))
      (fun Y ↦ (M.mulVec (monomialVec k (Y 0) (Y 1))) i) where
  diff := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).differentiable).comp
    ((contDiff_mulVec_monomialVec k M).differentiable (by simp))
  val Y _ := by
    have hnorm := norm_mulVec_le_of_abs_le hB hM (monomialVec k (Y 0) (Y 1))
    calc |(M.mulVec (monomialVec k (Y 0) (Y 1))) i|
        ≤ ‖M.mulVec (monomialVec k (Y 0) (Y 1))‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (M.mulVec (monomialVec k (Y 0) (Y 1))) i
      _ ≤ ((k + 1 : ℕ) : ℝ) * B * ‖monomialVec k (Y 0) (Y 1)‖ := hnorm
      _ ≤ (k + 1 : ℝ) * B * ‖Y‖ ^ k := by
          push_cast; exact mul_le_mul_of_nonneg_left (norm_monomialVec_le k Y) (by positivity)
  deriv Y _ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    let piCLM : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
    have hcomp : HasFDerivAt (fun Z : Fin 2 → ℝ ↦ (M.mulVec (monomialVec (k' + 1) (Z 0) (Z 1))) i)
        ((piCLM.comp (mulVecCLM M)).comp
          (fderiv ℝ (fun p : Fin 2 → ℝ ↦ monomialVec (k' + 1) (p 0) (p 1)) Y)) Y := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, piCLM,
        ContinuousLinearMap.proj_apply, mulVecCLM_apply] using
        (piCLM.comp (mulVecCLM M)).hasFDerivAt.comp Y
          ((contDiff_monomialVec (k' + 1)).differentiable (by simp) Y).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      mulVecCLM_apply, fderiv_monomialVec_apply k' Y w]
    set v := w 0 • (diffMatU (k' + 1)).mulVec (monomialVec k' (Y 0) (Y 1)) +
      w 1 • (diffMatV (k' + 1)).mulVec (monomialVec k' (Y 0) (Y 1))
    change |(M.mulVec v) i| ≤ _
    have h1 : ‖w 0 • (diffMatU (k' + 1)).mulVec (monomialVec k' (Y 0) (Y 1))‖ ≤
        ((k' + 1 : ℕ) : ℝ) * ‖Y‖ ^ k' * ‖w‖ := by
      rw [norm_smul]
      refine (mul_le_mul (norm_le_pi_norm w 0)
        ((norm_diffMatU_mulVec_le (k' + 1) _).trans
          (mul_le_mul_of_nonneg_left (norm_monomialVec_le k' Y) (by positivity)))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    have h2 : ‖w 1 • (diffMatV (k' + 1)).mulVec (monomialVec k' (Y 0) (Y 1))‖ ≤
        ((k' + 1 : ℕ) : ℝ) * ‖Y‖ ^ k' * ‖w‖ := by
      rw [norm_smul]
      refine (mul_le_mul (norm_le_pi_norm w 1)
        ((norm_diffMatV_mulVec_le (k' + 1) _).trans
          (mul_le_mul_of_nonneg_left (norm_monomialVec_le k' Y) (by positivity)))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    have hv : ‖v‖ ≤ 2 * ((k' + 1 : ℕ) : ℝ) * ‖Y‖ ^ k' * ‖w‖ :=
      (norm_add_le _ _).trans (by linarith)
    calc |(M.mulVec v) i|
        ≤ ‖M.mulVec v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (M.mulVec v) i
      _ ≤ ((k' + 1 + 1 : ℕ) : ℝ) * B * ‖v‖ := norm_mulVec_le_of_abs_le hB hM v
      _ ≤ ((k' + 1 + 1 : ℕ) : ℝ) * B * (2 * ((k' + 1 : ℕ) : ℝ) * ‖Y‖ ^ k' * ‖w‖) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = ((k' + 1 : ℕ) + 1 : ℝ) * B * (2 * ((k' + 1 : ℕ) : ℝ)) *
            ‖Y‖ ^ (k' + 1 - 1) * ‖w‖ := by
          simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma norm_fderiv_pi_le_of_coord {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Y : Fin 2 → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : DifferentiableAt ℝ f Y)
    (hc : ∀ i : Fin 2, ‖fderiv ℝ (fun Z ↦ f Z i) Y‖ ≤ B) :
    ‖fderiv ℝ f Y‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun w ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg w))]
  intro i
  let piCLM : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hcomp : fderiv ℝ (fun Z ↦ f Z i) Y = piCLM.comp (fderiv ℝ f Y) :=
    (piCLM.hasFDerivAt.comp Y hf.hasFDerivAt).fderiv
  have heval : fderiv ℝ (fun Z ↦ f Z i) Y w = (fderiv ℝ f Y w) i := by
    rw [hcomp]; rfl
  rw [← heval]
  exact (ContinuousLinearMap.le_opNorm _ w).trans
    (mul_le_mul_of_nonneg_right (hc i) (norm_nonneg w))

/-! ### 2. Modular Degree-4 Residual Bounds for the Cubic Approximate Inverse -/

private lemma hasDegBound_approxInv_R2 {Γ : Matrix (Fin 2) (Fin 2) ℝ}
    {Θ₂ : Matrix (Fin 2) (Fin 3) ℝ} {Θ₃ : Matrix (Fin 2) (Fin 4) ℝ}
    {Cu Cu' Cq Cq' Cw Cw' : ℝ}
    (hCu : 0 ≤ Cu) (hCq : 0 ≤ Cq) (hCw : 0 ≤ Cw) (hCq' : 0 ≤ Cq') (hCw' : 0 ≤ Cw')
    (hu_b : ∀ i : Fin 2, HasDegBound 1 Cu Cu' (fun Y ↦ (Γ⁻¹.mulVec Y) i))
    (hq_b : ∀ i : Fin 2, HasDegBound 2 Cq Cq'
      (fun Y ↦ ((invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1))) i))
    (hw_b : ∀ i : Fin 2, HasDegBound 3 Cw Cw'
      (fun Y ↦ ((invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))) i))
    (r : Fin 3) :
    let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
      Γ⁻¹.mulVec Y + (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
        (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
    HasDegBound 4 (2 * Cu * Cw + Cq ^ 2 + 2 * Cq * Cw + Cw ^ 2)
      (2 * (Cu * Cw' + Cw * Cu') + 2 * Cq * Cq' +
        2 * (Cq * Cw' + Cw * Cq') + 2 * Cw * Cw')
      (fun Y ↦ (monomialVec 2 (Q Y 0) (Q Y 1) -
        ((linMonomialMat 2 Γ⁻¹).mulVec (monomialVec 2 (Y 0) (Y 1)) +
          (quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂)).mulVec (monomialVec 3 (Y 0) (Y 1)))) r) := by
  intro Q
  let u : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦ Γ⁻¹.mulVec Y
  let q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦ (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1))
  let w : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
    (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
  have hpair (a1 a2 b1 b2 c1 c2 : Fin 2) :
      HasDegBound 4 (2 * Cu * Cw + Cq ^ 2 + 2 * Cq * Cw + Cw ^ 2)
        (2 * (Cu * Cw' + Cw * Cu') + 2 * Cq * Cq' +
          2 * (Cq * Cw' + Cw * Cq') + 2 * Cw * Cw')
        (fun Y ↦ u Y a1 * w Y c2 + u Y a2 * w Y c1 + q Y b1 * q Y b2 +
          q Y b1 * w Y c2 + q Y b2 * w Y c1 + w Y c1 * w Y c2) := by
    have ht1 := hasDegBound_mul hCu hCw le_rfl (by decide) (hu_b a1) (hw_b c2)
    have ht2 := hasDegBound_mul hCu hCw le_rfl (by decide) (hu_b a2) (hw_b c1)
    have ht3 := hasDegBound_mul hCq hCq (by decide) (by decide) (hq_b b1) (hq_b b2)
    have ht4 := hasDegBound_mono_deg (d₁ := 5) (d₂ := 4) (by positivity) (by positivity)
      (by decide) (by decide) (hasDegBound_mul hCq hCw (by decide) (by decide) (hq_b b1) (hw_b c2))
    have ht5 := hasDegBound_mono_deg (d₁ := 5) (d₂ := 4) (by positivity) (by positivity)
      (by decide) (by decide) (hasDegBound_mul hCq hCw (by decide) (by decide) (hq_b b2) (hw_b c1))
    have ht6 := hasDegBound_mono_deg (d₁ := 6) (d₂ := 4) (by positivity) (by positivity)
      (by decide) (by decide) (hasDegBound_mul hCw hCw (by decide) (by decide) (hw_b c1) (hw_b c2))
    convert (((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6) using 1 <;> ring
  have hcoord (Y : Fin 2 → ℝ) :
      (monomialVec 2 (Q Y 0) (Q Y 1) -
        ((linMonomialMat 2 Γ⁻¹).mulVec (monomialVec 2 (Y 0) (Y 1)) +
          (quadCrossMat Γ⁻¹ (invCoeff2 Γ Θ₂)).mulVec (monomialVec 3 (Y 0) (Y 1)))) r =
      match r with
      | 0 => u Y 0 * w Y 0 + u Y 0 * w Y 0 + q Y 0 * q Y 0 +
          q Y 0 * w Y 0 + q Y 0 * w Y 0 + w Y 0 * w Y 0
      | 1 => u Y 0 * w Y 1 + u Y 1 * w Y 0 + q Y 0 * q Y 1 +
          q Y 0 * w Y 1 + q Y 1 * w Y 0 + w Y 0 * w Y 1
      | 2 => u Y 1 * w Y 1 + u Y 1 * w Y 1 + q Y 1 * q Y 1 +
          q Y 1 * w Y 1 + q Y 1 * w Y 1 + w Y 1 * w Y 1 := by
    rw [linMonomialMat_mulVec_monomialVec 2 Γ⁻¹ Y,
      quadCrossMat_mulVec_monomialVec Γ⁻¹ (invCoeff2 Γ Θ₂) Y]
    change (monomialVec 2 (u Y 0 + q Y 0 + w Y 0) (u Y 1 + q Y 1 + w Y 1) -
      (monomialVec 2 (u Y 0) (u Y 1) +
        (u Y 0 • (diffMatU 2).mulVec (q Y) + u Y 1 • (diffMatV 2).mulVec (q Y)))) r = _
    fin_cases r <;>
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomialVec_apply,
          mulVec, dotProduct, Fin.sum_univ_two, diffMatU_apply, diffMatV_apply]
        norm_num
        ring
  simp_rw [hcoord]
  fin_cases r <;> [exact hpair 0 0 0 0 0 0; exact hpair 0 1 0 1 0 1; exact hpair 1 1 1 1 1 1]

private lemma hasDegBound_approxInv_R3 {Γ : Matrix (Fin 2) (Fin 2) ℝ}
    {Θ₂ : Matrix (Fin 2) (Fin 3) ℝ} {Θ₃ : Matrix (Fin 2) (Fin 4) ℝ}
    {Cu Cu' Cs Cs' : ℝ}
    (hCu : 0 ≤ Cu) (hCu' : 0 ≤ Cu') (hCs : 0 ≤ Cs) (hCs' : 0 ≤ Cs')
    (hu_b : ∀ i : Fin 2, HasDegBound 1 Cu Cu' (fun Y ↦ (Γ⁻¹.mulVec Y) i))
    (hs_b : ∀ i : Fin 2, HasDegBound 2 Cs Cs'
      (fun Y ↦ ((invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
        (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))) i))
    (r : Fin 4) :
    let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
      Γ⁻¹.mulVec Y + (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
        (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
    HasDegBound 4 (3 * Cu ^ 2 * Cs + 3 * Cu * Cs ^ 2 + Cs ^ 3)
      (3 * (Cu ^ 2 * Cs' + Cs * (2 * Cu * Cu')) +
        3 * (Cu * (2 * Cs * Cs') + Cs ^ 2 * Cu') + 3 * Cs ^ 2 * Cs')
      (fun Y ↦ (monomialVec 3 (Q Y 0) (Q Y 1) -
        (linMonomialMat 3 Γ⁻¹).mulVec (monomialVec 3 (Y 0) (Y 1))) r) := by
  intro Q
  let u : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦ Γ⁻¹.mulVec Y
  let s : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
    (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
      (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
  have hmul_uus (i j k : Fin 2) :
      HasDegBound 4 (Cu ^ 2 * Cs) (Cu ^ 2 * Cs' + Cs * (2 * Cu * Cu'))
        (fun Y ↦ u Y i * u Y j * s Y k) := by
    have huu := hasDegBound_mul hCu hCu le_rfl le_rfl (hu_b i) (hu_b j)
    convert hasDegBound_mul (by positivity) hCs (by decide) (by decide) huu (hs_b k) using 1 <;>
      ring
  have hmul_uss (i j k : Fin 2) :
      HasDegBound 4 (Cu * Cs ^ 2) (Cu * (2 * Cs * Cs') + Cs ^ 2 * Cu')
        (fun Y ↦ u Y i * (s Y j * s Y k)) := by
    have hss := hasDegBound_mul hCs hCs (by decide) (by decide) (hs_b j) (hs_b k)
    have h5 := hasDegBound_mul hCu (by positivity) le_rfl (by decide) (hu_b i) hss
    convert hasDegBound_mono_deg (d₁ := 5) (d₂ := 4) (by positivity) (by positivity)
      (by decide) (by decide) h5 using 1 <;> ring
  have htriple (a1 a2 a3 : Fin 2) :
      HasDegBound 4 (3 * Cu ^ 2 * Cs + 3 * Cu * Cs ^ 2 + Cs ^ 3)
        (3 * (Cu ^ 2 * Cs' + Cs * (2 * Cu * Cu')) +
          3 * (Cu * (2 * Cs * Cs') + Cs ^ 2 * Cu') + 3 * Cs ^ 2 * Cs')
        (fun Y ↦ u Y a1 * u Y a2 * s Y a3 + u Y a1 * s Y a2 * u Y a3 + s Y a1 * u Y a2 * u Y a3 +
          u Y a1 * s Y a2 * s Y a3 + s Y a1 * u Y a2 * s Y a3 + s Y a1 * s Y a2 * u Y a3 +
          s Y a1 * s Y a2 * s Y a3) := by
    have ht1 := hmul_uus a1 a2 a3
    have ht2 := (hmul_uus a1 a3 a2).congr_fun (fun Y ↦ u Y a1 * s Y a2 * u Y a3) fun Y ↦ by ring
    have ht3 := (hmul_uus a2 a3 a1).congr_fun (fun Y ↦ s Y a1 * u Y a2 * u Y a3) fun Y ↦ by ring
    have ht4 := (hmul_uss a1 a2 a3).congr_fun (fun Y ↦ u Y a1 * s Y a2 * s Y a3) fun Y ↦ by ring
    have ht5 := (hmul_uss a2 a1 a3).congr_fun (fun Y ↦ s Y a1 * u Y a2 * s Y a3) fun Y ↦ by ring
    have ht6 := (hmul_uss a3 a1 a2).congr_fun (fun Y ↦ s Y a1 * s Y a2 * u Y a3) fun Y ↦ by ring
    have ht7 : HasDegBound 4 (Cs ^ 3) (3 * Cs ^ 2 * Cs') (fun Y ↦ s Y a1 * s Y a2 * s Y a3) := by
      have hss := hasDegBound_mul hCs hCs (by decide) (by decide) (hs_b a1) (hs_b a2)
      have h6 := hasDegBound_mul (by positivity) hCs (by decide) (by decide) hss (hs_b a3)
      convert hasDegBound_mono_deg (d₁ := 6) (d₂ := 4) (by positivity) (by positivity)
        (by decide) (by decide) h6 using 1 <;> ring
    convert ((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7) using 1 <;> ring
  have hcoord (Y : Fin 2 → ℝ) :
      (monomialVec 3 (Q Y 0) (Q Y 1) -
        (linMonomialMat 3 Γ⁻¹).mulVec (monomialVec 3 (Y 0) (Y 1))) r =
      match r with
      | 0 => u Y 0 * u Y 0 * s Y 0 + u Y 0 * s Y 0 * u Y 0 + s Y 0 * u Y 0 * u Y 0 +
          u Y 0 * s Y 0 * s Y 0 + s Y 0 * u Y 0 * s Y 0 + s Y 0 * s Y 0 * u Y 0 +
          s Y 0 * s Y 0 * s Y 0
      | 1 => u Y 0 * u Y 0 * s Y 1 + u Y 0 * s Y 0 * u Y 1 + s Y 0 * u Y 0 * u Y 1 +
          u Y 0 * s Y 0 * s Y 1 + s Y 0 * u Y 0 * s Y 1 + s Y 0 * s Y 0 * u Y 1 +
          s Y 0 * s Y 0 * s Y 1
      | 2 => u Y 0 * u Y 1 * s Y 1 + u Y 0 * s Y 1 * u Y 1 + s Y 0 * u Y 1 * u Y 1 +
          u Y 0 * s Y 1 * s Y 1 + s Y 0 * u Y 1 * s Y 1 + s Y 0 * s Y 1 * u Y 1 +
          s Y 0 * s Y 1 * s Y 1
      | 3 => u Y 1 * u Y 1 * s Y 1 + u Y 1 * s Y 1 * u Y 1 + s Y 1 * u Y 1 * u Y 1 +
          u Y 1 * s Y 1 * s Y 1 + s Y 1 * u Y 1 * s Y 1 + s Y 1 * s Y 1 * u Y 1 +
          s Y 1 * s Y 1 * s Y 1 := by
    rw [linMonomialMat_mulVec_monomialVec 3 Γ⁻¹ Y]
    have hQ0 : Q Y 0 = u Y 0 + s Y 0 := by simp only [Q, u, s, Pi.add_apply]; ring
    have hQ1 : Q Y 1 = u Y 1 + s Y 1 := by simp only [Q, u, s, Pi.add_apply]; ring
    rw [hQ0, hQ1]
    fin_cases r <;> · simp only [Pi.sub_apply, monomialVec_apply]; ring
  simp_rw [hcoord]
  fin_cases r <;> [exact htriple 0 0 0; exact htriple 0 0 1;
    exact htriple 0 1 1; exact htriple 1 1 1]

private lemma hasDegBound_approxInv_monomial {Q : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {B_Q B_Q' : ℝ}
    (hBQ : 0 ≤ B_Q) (hBQ' : 0 ≤ B_Q')
    (hQ_b : ∀ i : Fin 2, HasDegBound 1 B_Q B_Q' (fun Y ↦ Q Y i))
    {k : ℕ} (hk4 : 4 ≤ k) (r : Fin (k + 1)) :
    HasDegBound 4 (B_Q ^ k) ((k : ℝ) * B_Q ^ (k - 1) * B_Q')
      (fun Y ↦ monomialVec k (Q Y 0) (Q Y 1) r) := by
  have hdeg_k : HasDegBound k (B_Q ^ k) ((k : ℝ) * B_Q ^ (k - 1) * B_Q')
      (fun Y ↦ monomialVec k (Q Y 0) (Q Y 1) r) := by
    by_cases hr0 : r.val = 0
    · convert hasDegBound_pow hBQ (hQ_b 0) k (by omega) using 1
      ext Y; simp [monomialVec_apply, hr0]
    · by_cases hrk : r.val = k
      · convert hasDegBound_pow hBQ (hQ_b 1) k (by omega) using 1
        ext Y; simp [monomialVec_apply, hrk]
      · have ha : 1 ≤ k - r.val := by omega
        have hb : 1 ≤ r.val := by omega
        have h1 := hasDegBound_pow hBQ (hQ_b 0) (k - r.val) ha
        have h2 := hasDegBound_pow hBQ (hQ_b 1) r.val hb
        have hmul := hasDegBound_mul (by positivity) (by positivity) ha hb h1 h2
        have hab : k - r.val + r.val = k := by omega
        have hab1 : k - r.val + (r.val - 1) = k - 1 := by omega
        have hab2 : r.val + (k - r.val - 1) = k - 1 := by omega
        convert hmul using 1
        · exact hab.symm
        · rw [← pow_add, hab]
        · have heq : B_Q ^ (k - r.val) * ((r.val : ℝ) * B_Q ^ (r.val - 1) * B_Q') +
              B_Q ^ r.val * (((k - r.val : ℕ) : ℝ) * B_Q ^ (k - r.val - 1) * B_Q') =
              ((r.val : ℝ) + ((k - r.val : ℕ) : ℝ)) * B_Q ^ (k - 1) * B_Q' := by
            rw [show B_Q ^ (k - r.val) * ((r.val : ℝ) * B_Q ^ (r.val - 1) * B_Q') =
              (r.val : ℝ) * (B_Q ^ (k - r.val) * B_Q ^ (r.val - 1)) * B_Q' by ring,
              show B_Q ^ r.val * (((k - r.val : ℕ) : ℝ) * B_Q ^ (k - r.val - 1) * B_Q') =
              ((k - r.val : ℕ) : ℝ) * (B_Q ^ r.val * B_Q ^ (k - r.val - 1)) * B_Q' by ring,
              ← pow_add, ← pow_add, hab1, hab2]
            ring
          have hcast : (r.val : ℝ) + ((k - r.val : ℕ) : ℝ) = (k : ℝ) := by
            exact_mod_cast (show r.val + (k - r.val) = k by omega)
          rw [heq, hcast]
        · ext Y; rfl
  exact hasDegBound_mono_deg (by positivity) (by positivity) hk4 (by decide) hdeg_k

private lemma approxInv_uniform_degBounds {m : ℕ} {c₀ M_Γ M_Θ : ℝ}
    (hc₀ : 0 < c₀) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ) :
    ∃ B_Q > 0, ∃ B_Q' > 0, ∃ C_4 > 0, ∃ C_3 > 0,
      ∀ (Γ : Matrix (Fin 2) (Fin 2) ℝ) (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ),
        c₀ ≤ |Γ.det| → (∀ i j, |Γ i j| ≤ M_Γ) →
        (∀ k ∈ Finset.Icc 2 m, ∀ i r, |Θ k i r| ≤ M_Θ) →
        let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
        let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
        let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
          Γ⁻¹.mulVec Y + (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
            (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
        (∀ Y : Fin 2 → ℝ, ‖Y‖ ≤ 1 → ‖Q Y‖ ≤ B_Q * ‖Y‖ ∧ ‖fderiv ℝ Q Y‖ ≤ B_Q') ∧
        (∀ Y : Fin 2 → ℝ, ‖Y‖ ≤ 1 →
          ‖polyCoordMap Γ m Θ (Q Y) - Y‖ ≤ C_4 * ‖Y‖ ^ 4 ∧
          ‖fderiv ℝ (fun Z ↦ polyCoordMap Γ m Θ (Q Z) - Z) Y‖ ≤ C_3 * ‖Y‖ ^ 3) := by
  let B_inv : ℝ := M_Γ / c₀
  have hBi : 0 ≤ B_inv := by positivity
  let B₂ : ℝ := 96 * B_inv ^ 3 * M_Θ
  let B₃ : ℝ := 2 * B_inv * (13824 * B_inv ^ 4 * M_Θ ^ 2 + 2304 * B_inv ^ 3 * M_Θ)
  let Cu : ℝ := 2 * B_inv; let Cu' : ℝ := 4 * B_inv
  let Cq : ℝ := 3 * B₂; let Cq' : ℝ := 12 * B₂
  let Cw : ℝ := 4 * B₃; let Cw' : ℝ := 24 * B₃
  let Cs : ℝ := Cq + Cw; let Cs' : ℝ := Cq' + Cw'
  let B_Q : ℝ := Cu + Cs + 1; let B_Q' : ℝ := Cu' + Cs' + 1
  let CR2 : ℝ := 2 * Cu * Cw + Cq ^ 2 + 2 * Cq * Cw + Cw ^ 2
  let CR2' : ℝ := 2 * (Cu * Cw' + Cw * Cu') + 2 * Cq * Cq' +
    2 * (Cq * Cw' + Cw * Cq') + 2 * Cw * Cw'
  let CR3 : ℝ := 3 * Cu ^ 2 * Cs + 3 * Cu * Cs ^ 2 + Cs ^ 3
  let CR3' : ℝ := 3 * (Cu ^ 2 * Cs' + Cs * (2 * Cu * Cu')) +
    3 * (Cu * (2 * Cs * Cs') + Cs ^ 2 * Cu') + 3 * Cs ^ 2 * Cs'
  let C4_tail : ℝ := ∑ k ∈ Finset.Icc 4 m, (k + 1 : ℝ) * M_Θ * B_Q ^ k
  let C3_tail : ℝ := ∑ k ∈ Finset.Icc 4 m, (k + 1 : ℝ) * M_Θ * ((k : ℝ) * B_Q ^ (k - 1) * B_Q')
  let C_4 : ℝ := 3 * M_Θ * CR2 + 4 * M_Θ * CR3 + C4_tail + 1
  let C_3 : ℝ := 3 * M_Θ * CR2' + 4 * M_Θ * CR3' + C3_tail + 1
  refine ⟨B_Q, by positivity, B_Q', by positivity, C_4, by positivity, C_3, by positivity, ?_⟩
  intro Γ Θ hdet hΓM hΘM Θ₂ Θ₃ Q
  have hΓ_ne : Γ.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; linarith
  have hΓi : ∀ i j, |Γ⁻¹ i j| ≤ B_inv := abs_inv_fin_two_le hc₀ hdet hΓM
  have hΘ₂M : ∀ i j, |Θ₂ i j| ≤ M_Θ := fun i j ↦ by
    dsimp only [Θ₂]; split_ifs with h
    · exact hΘM 2 (Finset.mem_Icc.mpr ⟨le_rfl, h⟩) i j
    · simp [hMΘ]
  have hΘ₃M : ∀ i j, |Θ₃ i j| ≤ M_Θ := fun i j ↦ by
    dsimp only [Θ₃]; split_ifs with h
    · exact hΘM 3 (Finset.mem_Icc.mpr ⟨by decide, h⟩) i j
    · simp [hMΘ]
  have hΞ₂ : ∀ i j, |invCoeff2 Γ Θ₂ i j| ≤ B₂ := abs_invCoeff2_le hBi hMΘ hΓi hΘ₂M
  have hΞ₃ : ∀ i j, |invCoeff3 Γ Θ₂ Θ₃ i j| ≤ B₃ := abs_invCoeff3_le hBi hMΘ hΓi hΘ₂M hΘ₃M
  have hu_b : ∀ i : Fin 2, HasDegBound 1 Cu Cu' (fun Y ↦ (Γ⁻¹.mulVec Y) i) := fun i ↦ by
    have h1 := hasDegBound_mulVec_monomialVec (k := 1) le_rfl hBi hΓi i
    have heq : (fun Y : Fin 2 → ℝ ↦ (Γ⁻¹.mulVec Y) i) =
        fun Y ↦ (Γ⁻¹.mulVec (monomialVec 1 (Y 0) (Y 1))) i := by
      ext Y; simp [mulVec, dotProduct, Fin.sum_univ_two, monomialVec_apply]
    rw [heq]; convert h1 using 1 <;> ring
  have hq_b : ∀ i : Fin 2, HasDegBound 2 Cq Cq'
      (fun Y ↦ ((invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1))) i) := fun i ↦ by
    convert hasDegBound_mulVec_monomialVec (k := 2) (by decide) (by positivity) hΞ₂ i using 1 <;>
      ring
  have hw_b : ∀ i : Fin 2, HasDegBound 3 Cw Cw'
      (fun Y ↦ ((invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))) i) := fun i ↦ by
    convert hasDegBound_mulVec_monomialVec (k := 3) (by decide) (by positivity) hΞ₃ i using 1 <;>
      ring
  have hs_b : ∀ i : Fin 2, HasDegBound 2 Cs Cs'
      (fun Y ↦ ((invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
        (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))) i) := fun i ↦
    (hq_b i).add
      (hasDegBound_mono_deg (by positivity) (by positivity) (by decide) (by decide) (hw_b i))
  have hQ_b : ∀ i : Fin 2, HasDegBound 1 B_Q B_Q' (fun Y ↦ Q Y i) := fun i ↦ by
    have h0 := (hu_b i).add
      (hasDegBound_mono_deg (by positivity) (by positivity) (by decide) le_rfl (hs_b i))
    have h0' := h0.congr_fun (fun Y ↦ Q Y i) fun Y ↦ by simp only [Q, Pi.add_apply]; ring
    exact ⟨h0'.diff, fun Y hY ↦ (h0'.val Y hY).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [B_Q]; linarith) (pow_nonneg (norm_nonneg Y) 1)),
      fun Y hY ↦ (h0'.deriv Y hY).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [B_Q']; linarith) (pow_nonneg (norm_nonneg Y) 0))⟩
  have hQ_diff : Differentiable ℝ Q := differentiable_pi.mpr fun i ↦ (hQ_b i).diff
  have hR2_b := hasDegBound_approxInv_R2 (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hu_b hq_b hw_b
  have hR3_b := hasDegBound_approxInv_R3 (by positivity) (by positivity) (by positivity)
    (by positivity) hu_b hs_b
  have hRem_b : ∀ i : Fin 2, HasDegBound 4 C_4 C_3
      (fun Y ↦ (polyCoordMap Γ m Θ (Q Y) - Y) i) := fun i ↦ by
    have hT1_i := hasDegBound_mulVec_coord hΘ₂M hR2_b i
    have hT2_i := hasDegBound_mulVec_coord hΘ₃M hR3_b i
    have hT3_i : HasDegBound 4 C4_tail C3_tail
        (fun Y ↦ (∑ k ∈ Finset.Icc 4 m, (Θ k).mulVec (monomialVec k (Q Y 0) (Q Y 1))) i) := by
      have hterm : ∀ k ∈ Finset.Icc 4 m,
          HasDegBound 4 ((k + 1 : ℝ) * M_Θ * B_Q ^ k)
            ((k + 1 : ℝ) * M_Θ * ((k : ℝ) * B_Q ^ (k - 1) * B_Q'))
            (fun Y ↦ ((Θ k).mulVec (monomialVec k (Q Y 0) (Q Y 1))) i) := fun k hk ↦ by
        have hk_mem : k ∈ Finset.Icc 2 m :=
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩
        simpa only [Nat.cast_add, Nat.cast_one] using
          hasDegBound_mulVec_coord (hΘM k hk_mem)
            (fun r ↦ hasDegBound_approxInv_monomial (by positivity) (by positivity) hQ_b
              (Finset.mem_Icc.mp hk).1 r) i
      simpa only [Finset.sum_apply] using hasDegBound_sum (Finset.Icc 4 m) hterm
    have htot := ((hT1_i.add hT2_i).add hT3_i).congr_fun
      (fun Y ↦ (polyCoordMap Γ m Θ (Q Y) - Y) i) fun Y ↦ by
        rw [polyCoordMap_approxInv_decomp hΓ_ne m Θ Y]; rfl
    have hC4_le : (3 : ℝ) * M_Θ * CR2 + (4 : ℝ) * M_Θ * CR3 + C4_tail ≤ C_4 := by
      dsimp only [C_4]; linarith
    have hC3_le : (3 : ℝ) * M_Θ * CR2' + (4 : ℝ) * M_Θ * CR3' + C3_tail ≤ C_3 := by
      dsimp only [C_3]; linarith
    refine ⟨htot.diff, fun Y hY ↦ (htot.val Y hY).trans ?_,
      fun Y hY ↦ (htot.deriv Y hY).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat] using hC4_le)
        (pow_nonneg (norm_nonneg Y) 4)
    · exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_ofNat] using hC3_le)
        (pow_nonneg (norm_nonneg Y) 3)
  have hRem_diff : Differentiable ℝ (fun Z ↦ polyCoordMap Γ m Θ (Q Z) - Z) :=
    differentiable_pi.mpr fun i ↦ (hRem_b i).diff
  refine ⟨fun Y hY ↦ ⟨?_, ?_⟩, fun Y hY ↦ ⟨?_, ?_⟩⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [Real.norm_eq_abs]; simpa using (hQ_b i).val Y hY
  · exact norm_fderiv_pi_le_of_coord (by positivity) (hQ_diff Y) fun i ↦ by
      simpa using (hQ_b i).deriv Y hY
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i; rw [Real.norm_eq_abs]; exact (hRem_b i).val Y hY
  · exact norm_fderiv_pi_le_of_coord (by positivity) (hRem_diff Y) fun i ↦
      (hRem_b i).deriv Y hY

/-! ### 3. Quantitative Uniform Local Inverse Theorem -/

private lemma polyNonlinearPart_contraction {m : ℕ} {c₀ M_Γ M_Θ : ℝ}
    (hc₀ : 0 < c₀) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ)
    {Γ : Matrix (Fin 2) (Fin 2) ℝ} {Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    (hdet : c₀ ≤ |Γ.det|) (hΓM : ∀ i j, |Γ i j| ≤ M_Γ)
    (hΘM : ∀ k ∈ Finset.Icc 2 m, ∀ i r, |Θ k i r| ≤ M_Θ) :
    let K_inv : ℝ := 2 * (M_Γ / c₀) + 1
    let C_G1 : ℝ := ∑ k ∈ Finset.Ico 1 m, (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ))
    let R_x : ℝ := min (1 / 2) (1 / (4 * K_inv * (C_G1 + 1)))
    (∀ x : Fin 2 → ℝ, ‖Γ⁻¹.mulVec x‖ ≤ K_inv * ‖x‖) ∧
    (K_inv * (C_G1 * R_x) ≤ 1 / 4) ∧
    (∀ X ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x,
      ‖fderiv ℝ (polyNonlinearPart m Θ) X‖ ≤ C_G1 * R_x) ∧
    (∀ X₁ ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x,
      ∀ X₂ ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x,
        ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂)‖ ≤
          (1 / 2 : ℝ) * ‖X₁ - X₂‖) := by
  intro K_inv C_G1 R_x
  have hBi : 0 ≤ M_Γ / c₀ := by positivity
  have hKinv_pos : 0 < K_inv := by positivity
  have hCG1_nn : 0 ≤ C_G1 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hRx_le1 : R_x ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hΓi_norm : ∀ x : Fin 2 → ℝ, ‖Γ⁻¹.mulVec x‖ ≤ K_inv * ‖x‖ := fun x ↦
    (norm_mulVec_le_of_abs_le hBi (abs_inv_fin_two_le hc₀ hdet hΓM) x).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [K_inv]; push_cast; linarith) (norm_nonneg x))
  have hsmall4 : K_inv * (C_G1 * R_x) ≤ 1 / 4 := by
    have hR : R_x ≤ 1 / (4 * K_inv * (C_G1 + 1)) := min_le_right _ _
    calc K_inv * (C_G1 * R_x)
        ≤ K_inv * (C_G1 * (1 / (4 * K_inv * (C_G1 + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hCG1_nn) hKinv_pos.le
      _ = C_G1 / (4 * (C_G1 + 1)) := by field_simp [hKinv_pos.ne']
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hbd : ∀ X ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x,
      ‖fderiv ℝ (polyNonlinearPart m Θ) X‖ ≤ C_G1 * R_x := fun X hX ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    exact (norm_fderiv_polyNonlinearPart_le hMΘ hΘM (hX.trans hRx_le1)).trans
      (mul_le_mul_of_nonneg_left hX hCG1_nn)
  refine ⟨hΓi_norm, hsmall4, hbd, fun X₁ hX₁ X₂ hX₂ ↦ ?_⟩
  have hmvt := (convex_closedBall (0 : Fin 2 → ℝ) R_x).norm_image_sub_le_of_norm_fderiv_le
    (fun X _ ↦ (contDiff_polyNonlinearPart m Θ).differentiable (by simp) X) hbd hX₂ hX₁
  calc ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂)‖
      ≤ K_inv * ‖polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂‖ := hΓi_norm _
    _ ≤ K_inv * ((C_G1 * R_x) * ‖X₁ - X₂‖) := mul_le_mul_of_nonneg_left hmvt hKinv_pos.le
    _ = (K_inv * (C_G1 * R_x)) * ‖X₁ - X₂‖ := by ring
    _ ≤ (1 / 2 : ℝ) * ‖X₁ - X₂‖ :=
        mul_le_mul_of_nonneg_right (hsmall4.trans (by norm_num)) (norm_nonneg _)

/-- Quantitative uniform local inverse theorem for families of polynomial coordinate changes
with uniformly bounded coefficients and determinant bounded away from zero. Yields a uniform
analyticity ball `Metric.ball 0 r_inv`, uniform linear norm bound, and uniform quartic value
and cubic derivative remainder bounds relative to the cubic expansion \eqref{psinvH}. -/
theorem uniform_localInverse_polyCoordMap
    {m : ℕ} {c₀ M_Γ M_Θ : ℝ} (hc₀ : 0 < c₀) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ) :
    ∃ r_inv > 0, ∃ C_inv > 0, ∃ C_rem > 0, ∃ C_drem > 0,
      ∀ (Γ : Matrix (Fin 2) (Fin 2) ℝ)
        (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ),
        c₀ ≤ |Γ.det| →
        (∀ i j, |Γ i j| ≤ M_Γ) →
        (∀ k ∈ Finset.Icc 2 m, ∀ i r, |Θ k i r| ≤ M_Θ) →
        ∃ (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
          Hinv 0 = 0 ∧
          AnalyticOnNhd ℝ Hinv (Metric.ball 0 r_inv) ∧
          (∀ Y ∈ Metric.ball 0 r_inv, polyCoordMap Γ m Θ (Hinv Y) = Y) ∧
          (∀ Y ∈ Metric.ball 0 r_inv,
            (fderiv ℝ (polyCoordMap Γ m Θ) (Hinv Y)).comp (fderiv ℝ Hinv Y) =
              ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) ∧
          (∀ Y ∈ Metric.ball 0 r_inv, ‖Hinv Y‖ ≤ C_inv * ‖Y‖) ∧
          (let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
           let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
           let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
             Γ⁻¹.mulVec Y + (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
               (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
           (∀ Y ∈ Metric.ball 0 r_inv, ‖Hinv Y - Q Y‖ ≤ C_rem * ‖Y‖ ^ 4) ∧
           (∀ Y ∈ Metric.ball 0 r_inv,
             ‖fderiv ℝ (fun Z ↦ Hinv Z - Q Z) Y‖ ≤ C_drem * ‖Y‖ ^ 3)) := by
  classical
  obtain ⟨B_Q, hBQ_pos, B_Q', hBQ'_pos, C_4, hC4_pos, C_3, hC3_pos, happrox⟩ :=
    approxInv_uniform_degBounds (m := m) hc₀ hMΓ hMΘ
  let K_inv : ℝ := 2 * (M_Γ / c₀) + 1
  have hKinv_pos : 0 < K_inv := by positivity
  let C_G1 : ℝ := ∑ k ∈ Finset.Ico 1 m, (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ))
  let C_G2 : ℝ := ∑ k ∈ Finset.Ico 1 m, (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ) * (k : ℝ))
  have hCG1_nn : 0 ≤ C_G1 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCG2_nn : 0 ≤ C_G2 := Finset.sum_nonneg fun _ _ ↦ by positivity
  let R_x : ℝ := min (1 / 2) (1 / (4 * K_inv * (C_G1 + 1)))
  have hRx_pos : 0 < R_x := lt_min (by norm_num) (by positivity)
  have hRx_le1 : R_x ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let r_inv : ℝ := min (min (R_x / (2 * K_inv)) (R_x / (B_Q + 1))) (1 / 2)
  have hr_pos : 0 < r_inv := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hr_le1 : r_inv ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let C_inv : ℝ := 2 * K_inv
  let C_rem : ℝ := 2 * K_inv * C_4 + 1
  let C_drem : ℝ := 2 * K_inv * (C_3 + C_G2 * C_rem * B_Q') + 1
  refine ⟨r_inv, hr_pos, C_inv, by positivity, C_rem, by positivity, C_drem, by positivity, ?_⟩
  intro Γ Θ hdet hΓM hΘM
  have hΓ_ne : Γ.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; linarith
  have hinvΓ : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΓ_ne)
  have hΓinv : Γ * Γ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΓ_ne)
  obtain ⟨hΓi_norm, hsmall4, _, hlip⟩ := polyNonlinearPart_contraction hc₀ hMΓ hMΘ hdet hΓM hΘM
  have hex : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
      ∃ X ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x, polyCoordMap Γ m Θ X = Y := by
    intro Y hY
    rw [Metric.mem_ball, dist_zero_right] at hY
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun X ↦ Γ⁻¹.mulVec (Y - polyNonlinearPart m Θ X)
    have hmaps : Set.MapsTo T (Metric.closedBall 0 R_x) (Metric.closedBall 0 R_x) := by
      intro X hX
      rw [Metric.mem_closedBall, dist_zero_right] at hX ⊢
      have hT : T X = Γ⁻¹.mulVec Y -
          Γ⁻¹.mulVec (polyNonlinearPart m Θ X - polyNonlinearPart m Θ 0) := by
        simp only [T, polyNonlinearPart_zero, sub_zero, mulVec_sub]
      rw [hT]
      have h1 : ‖Γ⁻¹.mulVec Y‖ ≤ R_x / 2 := by
        have hr1 : r_inv ≤ R_x / (2 * K_inv) := (min_le_left _ _).trans (min_le_left _ _)
        calc ‖Γ⁻¹.mulVec Y‖ ≤ K_inv * ‖Y‖ := hΓi_norm Y
          _ ≤ K_inv * (R_x / (2 * K_inv)) :=
              mul_le_mul_of_nonneg_left (hY.le.trans hr1) hKinv_pos.le
          _ = R_x / 2 := by field_simp [hKinv_pos.ne']
      have h2 : ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ X - polyNonlinearPart m Θ 0)‖ ≤ R_x / 2 := by
        have := hlip X (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hX))
          0 (Metric.mem_closedBall_self hRx_pos.le)
        rw [sub_zero] at this; linarith
      exact (norm_sub_le _ _).trans (by linarith)
    have hcontr : ContractingWith (1 / 2 : NNReal)
        (hmaps.restrict T (Metric.closedBall 0 R_x) (Metric.closedBall 0 R_x)) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun X₁ X₂ ↦ ?_⟩
      change dist (T X₁.1) (T X₂.1) ≤ (1 / 2 : ℝ) * dist X₁.1 X₂.1
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : T X₁.1 - T X₂.1 =
          -(Γ⁻¹.mulVec (polyNonlinearPart m Θ X₁.1 - polyNonlinearPart m Θ X₂.1)) := by
        dsimp only [T]; rw [← mulVec_sub, ← mulVec_neg]; congr 1; abel
      rw [hsub, norm_neg]
      exact hlip X₁.1 X₁.2 X₂.1 X₂.2
    obtain ⟨X, hX_mem, hX_fix, _, _⟩ :=
      ContractingWith.exists_fixedPoint' (Metric.isClosed_closedBall (x := (0 : Fin 2 → ℝ))
        (ε := R_x)).isComplete hmaps hcontr (Metric.mem_closedBall_self hRx_pos.le)
        (edist_ne_top _ _)
    refine ⟨X, hX_mem, ?_⟩
    have hmul := congrArg (Γ.mulVec ·) hX_fix
    change Γ.mulVec (Γ⁻¹.mulVec (Y - polyNonlinearPart m Θ X)) = Γ.mulVec X at hmul
    rw [mulVec_mulVec, hΓinv, one_mulVec] at hmul; rw [polyCoordMap_apply, ← hmul]; abel
  let Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
    if hY : Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv then (hex Y hY).choose else 0
  have hHinv_mem : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
      Hinv Y ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x := fun Y hY ↦ by
    dsimp only [Hinv]; split_ifs; exact (hex Y hY).choose_spec.1
  have hHinv_inv : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
      polyCoordMap Γ m Θ (Hinv Y) = Y := fun Y hY ↦ by
    dsimp only [Hinv]; split_ifs; exact (hex Y hY).choose_spec.2
  have hHinv_norm : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv, ‖Hinv Y‖ ≤ C_inv * ‖Y‖ := by
    intro Y hY
    have hΓd : Γ.mulVec (Hinv Y) = Y - polyNonlinearPart m Θ (Hinv Y) := by
      have := hHinv_inv Y hY; rw [polyCoordMap_apply] at this; exact eq_sub_of_add_eq this
    have heq : Hinv Y = Γ⁻¹.mulVec Y -
        Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv Y) - polyNonlinearPart m Θ 0) := by
      calc Hinv Y = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (Hinv Y) := (one_mulVec _).symm
        _ = (Γ⁻¹ * Γ).mulVec (Hinv Y) := by rw [hinvΓ]
        _ = Γ⁻¹.mulVec (Γ.mulVec (Hinv Y)) := (mulVec_mulVec _ _ _).symm
        _ = Γ⁻¹.mulVec (Y - polyNonlinearPart m Θ (Hinv Y)) := by rw [hΓd]
        _ = _ := by rw [polyNonlinearPart_zero, sub_zero, mulVec_sub]
    have h2 := hlip (Hinv Y) (hHinv_mem Y hY) 0 (Metric.mem_closedBall_self hRx_pos.le)
    rw [sub_zero] at h2
    have htri : ‖Hinv Y‖ ≤ K_inv * ‖Y‖ + (1 / 2 : ℝ) * ‖Hinv Y‖ :=
      (congrArg norm heq).le.trans ((norm_sub_le _ _).trans (add_le_add (hΓi_norm Y) h2))
    dsimp only [C_inv]; linarith
  have hHinv0 : Hinv 0 = 0 := by
    have hle := hHinv_norm 0 (Metric.mem_ball_self hr_pos)
    rw [norm_zero, mul_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hDH_lower : ∀ X ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x, ∀ w : Fin 2 → ℝ,
      ‖w‖ ≤ 2 * K_inv * ‖fderiv ℝ (polyCoordMap Γ m Θ) X w‖ := by
    intro X hX w
    rw [Metric.mem_closedBall, dist_zero_right] at hX
    have heq : w = Γ⁻¹.mulVec (fderiv ℝ (polyCoordMap Γ m Θ) X w) -
        Γ⁻¹.mulVec (fderiv ℝ (polyNonlinearPart m Θ) X w) := by
      rw [fderiv_polyCoordMap_apply, mulVec_add, mulVec_mulVec, hinvΓ, one_mulVec]; abel
    have hG_le : ‖Γ⁻¹.mulVec (fderiv ℝ (polyNonlinearPart m Θ) X w)‖ ≤ (1 / 4 : ℝ) * ‖w‖ := by
      have hdG := (norm_fderiv_polyNonlinearPart_le hMΘ hΘM (hX.trans hRx_le1)).trans
        (mul_le_mul_of_nonneg_left hX hCG1_nn)
      calc ‖Γ⁻¹.mulVec (fderiv ℝ (polyNonlinearPart m Θ) X w)‖
          ≤ K_inv * ‖fderiv ℝ (polyNonlinearPart m Θ) X w‖ := hΓi_norm _
        _ ≤ K_inv * (‖fderiv ℝ (polyNonlinearPart m Θ) X‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ w) hKinv_pos.le
        _ ≤ K_inv * ((C_G1 * R_x) * ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdG (norm_nonneg w)) hKinv_pos.le
        _ = (K_inv * (C_G1 * R_x)) * ‖w‖ := by ring
        _ ≤ (1 / 4 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_right hsmall4 (norm_nonneg w)
    have htri : ‖w‖ ≤ K_inv * ‖fderiv ℝ (polyCoordMap Γ m Θ) X w‖ + (1 / 4 : ℝ) * ‖w‖ :=
      (congrArg norm heq).le.trans ((norm_sub_le _ _).trans (add_le_add (hΓi_norm _) hG_le))
    have hnn : 0 ≤ K_inv * ‖fderiv ℝ (polyCoordMap Γ m Θ) X w‖ := by positivity
    linarith
  have hHinv_ana : AnalyticOnNhd ℝ Hinv (Metric.ball 0 r_inv) := by
    intro Y hY
    set X := Hinv Y
    have hX_ball : X ∈ Metric.ball (0 : Fin 2 → ℝ) R_x := by
      have hYnorm : ‖Y‖ < r_inv := by simpa [Metric.mem_ball, dist_zero_right] using hY
      rw [Metric.mem_ball, dist_zero_right]
      have hr1 : r_inv ≤ R_x / (2 * K_inv) := (min_le_left _ _).trans (min_le_left _ _)
      calc ‖X‖ ≤ (2 * K_inv) * ‖Y‖ := hHinv_norm Y hY
        _ < (2 * K_inv) * r_inv := mul_lt_mul_of_pos_left hYnorm (by positivity)
        _ ≤ (2 * K_inv) * (R_x / (2 * K_inv)) := mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = R_x := by field_simp [hKinv_pos.ne']
    have hL_inj : Function.Injective (fderiv ℝ (polyCoordMap Γ m Θ) X).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hle := hDH_lower X (hHinv_mem Y hY) w
      change ‖w‖ ≤ 2 * K_inv * ‖(fderiv ℝ (polyCoordMap Γ m Θ) X).toLinearMap w‖ at hle
      rw [hw, norm_zero, mul_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg w))
    let eL : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
      (LinearEquiv.ofBijective _
        ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
    have heL : fderiv ℝ (polyCoordMap Γ m Θ) X = (eL : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) := by
      ext w i; rfl
    obtain ⟨e, he_coe, hXs, _, _, he_ana_symm⟩ :=
      (analyticAt_polyCoordMap Γ m Θ X).exists_openPartialHomeomorph heL Filter.univ_mem
    have heX : e X = Y := by rw [he_coe]; exact hHinv_inv Y hY
    have hYt : Y ∈ e.target := heX ▸ e.map_source hXs
    have hesymmY : e.symm Y = X := by simpa [heX] using e.left_inv hXs
    have hev_ball : ∀ᶠ Z in 𝓝 Y, e.symm Z ∈ Metric.ball (0 : Fin 2 → ℝ) R_x :=
      (show Tendsto e.symm (𝓝 Y) (𝓝 X) by
        simpa [hesymmY] using (he_ana_symm Y hYt).continuousAt.tendsto).eventually
        (Metric.isOpen_ball.mem_nhds hX_ball)
    have hev_eq : e.symm =ᶠ[𝓝 Y] Hinv := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hY, e.open_target.mem_nhds hYt, hev_ball]
        with Z hZ_ball hZ_tgt hZ_symm
      exact eqOn_of_polyCoordMap_rightInv_small hΓ_ne hlip
        (S := {Z}) (Hinv₁ := e.symm) (Hinv₂ := Hinv)
        (fun W hW ↦ by
          rw [Set.mem_singleton_iff.mp hW]
          exact ⟨by rw [← he_coe]; exact e.right_inv hZ_tgt,
            by rw [Metric.mem_ball, dist_zero_right] at hZ_symm; exact hZ_symm.le⟩)
        (fun W hW ↦ by
          rw [Set.mem_singleton_iff.mp hW]
          have h := hHinv_mem Z hZ_ball; rw [Metric.mem_closedBall, dist_zero_right] at h
          exact ⟨hHinv_inv Z hZ_ball, h⟩) rfl
    exact (he_ana_symm Y hYt).congr hev_eq
  have hHinv_comp : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
      (fderiv ℝ (polyCoordMap Γ m Θ) (Hinv Y)).comp (fderiv ℝ Hinv Y) =
        ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
    intro Y hY
    have hcomp : HasFDerivAt (polyCoordMap Γ m Θ ∘ Hinv)
        ((fderiv ℝ (polyCoordMap Γ m Θ) (Hinv Y)).comp (fderiv ℝ Hinv Y)) Y :=
      ((contDiff_polyCoordMap Γ m Θ).differentiable (by simp) (Hinv Y)).hasFDerivAt.comp Y
        (hHinv_ana Y hY).differentiableAt.hasFDerivAt
    have hev : (polyCoordMap Γ m Θ ∘ Hinv) =ᶠ[𝓝 Y] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hY] with Z hZ; exact hHinv_inv Z hZ
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id Y)
  let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
  let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
  let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
    Γ⁻¹.mulVec Y + (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
      (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
  obtain ⟨hQ_bd, hRem_bd⟩ := happrox Γ Θ hdet hΓM hΘM
  have hQ_mem : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
      Q Y ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x := by
    intro Y hY
    rw [Metric.mem_ball, dist_zero_right] at hY; rw [Metric.mem_closedBall, dist_zero_right]
    have hr2 : r_inv ≤ R_x / (B_Q + 1) := (min_le_left _ _).trans (min_le_right _ _)
    calc ‖Q Y‖ ≤ B_Q * ‖Y‖ := (hQ_bd Y (hY.le.trans hr_le1)).1
      _ ≤ B_Q * (R_x / (B_Q + 1)) := mul_le_mul_of_nonneg_left (hY.le.trans hr2) hBQ_pos.le
      _ ≤ R_x := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hRx_pos]
  have hval_rem : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv, ‖Hinv Y - Q Y‖ ≤ C_rem * ‖Y‖ ^ 4 := by
    intro Y hY
    have hY1 : ‖Y‖ ≤ 1 :=
      le_trans (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hY)) hr_le1
    have hdiff : Hinv Y - Q Y =
        Γ⁻¹.mulVec (Y - polyCoordMap Γ m Θ (Q Y)) -
          Γ⁻¹.mulVec (polyNonlinearPart m Θ (Hinv Y) - polyNonlinearPart m Θ (Q Y)) := by
      have hΓd : Γ.mulVec (Hinv Y - Q Y) =
          (Y - polyCoordMap Γ m Θ (Q Y)) -
            (polyNonlinearPart m Θ (Hinv Y) - polyNonlinearPart m Θ (Q Y)) := by
        have hH : Γ.mulVec (Hinv Y) = Y - polyNonlinearPart m Θ (Hinv Y) := by
          have := hHinv_inv Y hY; rw [polyCoordMap_apply] at this; exact eq_sub_of_add_eq this
        have hQeq : Γ.mulVec (Q Y) = polyCoordMap Γ m Θ (Q Y) - polyNonlinearPart m Θ (Q Y) := by
          rw [polyCoordMap_apply]; abel
        rw [mulVec_sub, hH, hQeq]; abel
      calc Hinv Y - Q Y = (Γ⁻¹ * Γ).mulVec (Hinv Y - Q Y) := by rw [hinvΓ, one_mulVec]
        _ = Γ⁻¹.mulVec (Γ.mulVec (Hinv Y - Q Y)) := (mulVec_mulVec _ _ _).symm
        _ = _ := by rw [hΓd, mulVec_sub]
    have h1 : ‖Γ⁻¹.mulVec (Y - polyCoordMap Γ m Θ (Q Y))‖ ≤ K_inv * (C_4 * ‖Y‖ ^ 4) := by
      refine (hΓi_norm _).trans ?_
      rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hRem_bd Y hY1).1 hKinv_pos.le
    have h2 := hlip (Hinv Y) (hHinv_mem Y hY) (Q Y) (hQ_mem Y hY)
    have htri : ‖Hinv Y - Q Y‖ ≤ K_inv * (C_4 * ‖Y‖ ^ 4) + (1 / 2 : ℝ) * ‖Hinv Y - Q Y‖ :=
      (congrArg norm hdiff).le.trans ((norm_sub_le _ _).trans (add_le_add h1 h2))
    have hle : ‖Hinv Y - Q Y‖ ≤ 2 * K_inv * C_4 * ‖Y‖ ^ 4 := by linarith
    exact hle.trans (mul_le_mul_of_nonneg_right (by dsimp only [C_rem]; linarith)
      (pow_nonneg (norm_nonneg Y) 4))
  have hΓi_diff : Differentiable ℝ (fun Y : Fin 2 → ℝ ↦ Γ⁻¹.mulVec Y) := by
    convert (mulVecCLM Γ⁻¹).differentiable using 1
    exact funext fun Y ↦ (mulVecCLM_apply Γ⁻¹ Y).symm
  have hQ_diff : Differentiable ℝ Q :=
    (hΓi_diff.add ((contDiff_mulVec_monomialVec 2 (invCoeff2 Γ Θ₂)).differentiable (by simp))).add
      ((contDiff_mulVec_monomialVec 3 (invCoeff3 Γ Θ₂ Θ₃)).differentiable (by simp))
  have hd_rem : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
      ‖fderiv ℝ (fun Z ↦ Hinv Z - Q Z) Y‖ ≤ C_drem * ‖Y‖ ^ 3 := by
    intro Y hY
    have hY1 : ‖Y‖ ≤ 1 :=
      le_trans (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hY)) hr_le1
    have hfd_sub : fderiv ℝ (fun Z ↦ Hinv Z - Q Z) Y = fderiv ℝ Hinv Y - fderiv ℝ Q Y :=
      fderiv_sub (hHinv_ana Y hY).differentiableAt (hQ_diff Y)
    have hfd_HQ : fderiv ℝ (fun Z ↦ polyCoordMap Γ m Θ (Q Z) - Z) Y =
        (fderiv ℝ (polyCoordMap Γ m Θ) (Q Y)).comp (fderiv ℝ Q Y) -
          ContinuousLinearMap.id ℝ (Fin 2 → ℝ) :=
      ((((contDiff_polyCoordMap Γ m Θ).differentiable (by simp) (Q Y)).hasFDerivAt.comp Y
        (hQ_diff Y).hasFDerivAt).sub (hasFDerivAt_id Y)).fderiv
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [hfd_sub]
    have hDH_act :
        fderiv ℝ (polyCoordMap Γ m Θ) (Hinv Y) ((fderiv ℝ Hinv Y - fderiv ℝ Q Y) w) =
          -(fderiv ℝ (fun Z ↦ polyCoordMap Γ m Θ (Q Z) - Z) Y w) +
            (fderiv ℝ (polyNonlinearPart m Θ) (Q Y) -
              fderiv ℝ (polyNonlinearPart m Θ) (Hinv Y)) (fderiv ℝ Q Y w) := by
      have h1 : fderiv ℝ (polyCoordMap Γ m Θ) (Hinv Y) (fderiv ℝ Hinv Y w) = w := by
        simpa using congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L w) (hHinv_comp Y hY)
      have h2 : (fderiv ℝ (polyCoordMap Γ m Θ) (Q Y) -
          fderiv ℝ (polyCoordMap Γ m Θ) (Hinv Y)) (fderiv ℝ Q Y w) =
          (fderiv ℝ (polyNonlinearPart m Θ) (Q Y) -
            fderiv ℝ (polyNonlinearPart m Θ) (Hinv Y)) (fderiv ℝ Q Y w) := by
        simp only [sub_apply, fderiv_polyCoordMap_apply]; abel
      rw [sub_apply, map_sub, h1, hfd_HQ, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ← h2, sub_apply]
      abel
    have hlower := hDH_lower (Hinv Y) (hHinv_mem Y hY) ((fderiv ℝ Hinv Y - fderiv ℝ Q Y) w)
    rw [hDH_act] at hlower
    have hnorm1 : ‖-(fderiv ℝ (fun Z ↦ polyCoordMap Γ m Θ (Q Z) - Z) Y w)‖ ≤
        C_3 * ‖Y‖ ^ 3 * ‖w‖ := by
      rw [norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul_of_nonneg_right (hRem_bd Y hY1).2 (norm_nonneg w))
    have hHinv1 : ‖Hinv Y‖ ≤ 1 :=
      le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hHinv_mem Y hY) hRx_le1
    have hQ1 : ‖Q Y‖ ≤ 1 :=
      le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hQ_mem Y hY) hRx_le1
    have hnorm2 :
        ‖(fderiv ℝ (polyNonlinearPart m Θ) (Q Y) -
            fderiv ℝ (polyNonlinearPart m Θ) (Hinv Y)) (fderiv ℝ Q Y w)‖ ≤
          C_G2 * C_rem * B_Q' * ‖Y‖ ^ 3 * ‖w‖ := by
      have hlipG := norm_fderiv_polyNonlinearPart_sub_le hMΘ hΘM hQ1 hHinv1
      have hQ_sub : ‖Q Y - Hinv Y‖ ≤ C_rem * ‖Y‖ ^ 4 := by
        rw [norm_sub_rev]; exact hval_rem Y hY
      have hDQ : ‖fderiv ℝ Q Y w‖ ≤ B_Q' * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans
          (mul_le_mul_of_nonneg_right (hQ_bd Y hY1).2 (norm_nonneg w))
      have hY43 : ‖Y‖ ^ 4 ≤ ‖Y‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg Y) hY1 (by decide)
      calc ‖(fderiv ℝ (polyNonlinearPart m Θ) (Q Y) -
              fderiv ℝ (polyNonlinearPart m Θ) (Hinv Y)) (fderiv ℝ Q Y w)‖
          ≤ ‖fderiv ℝ (polyNonlinearPart m Θ) (Q Y) -
              fderiv ℝ (polyNonlinearPart m Θ) (Hinv Y)‖ * ‖fderiv ℝ Q Y w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C_G2 * (C_rem * ‖Y‖ ^ 4)) * (B_Q' * ‖w‖) :=
            mul_le_mul (hlipG.trans (mul_le_mul_of_nonneg_left hQ_sub hCG2_nn)) hDQ
              (norm_nonneg _) (by positivity)
        _ = C_G2 * C_rem * B_Q' * ‖Y‖ ^ 4 * ‖w‖ := by ring
        _ ≤ C_G2 * C_rem * B_Q' * ‖Y‖ ^ 3 * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hY43 (by positivity)) (norm_nonneg w)
    calc ‖(fderiv ℝ Hinv Y - fderiv ℝ Q Y) w‖
        ≤ 2 * K_inv * (C_3 * ‖Y‖ ^ 3 * ‖w‖ + C_G2 * C_rem * B_Q' * ‖Y‖ ^ 3 * ‖w‖) :=
          hlower.trans (mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)) (by positivity))
      _ = 2 * K_inv * (C_3 + C_G2 * C_rem * B_Q') * ‖Y‖ ^ 3 * ‖w‖ := by ring
      _ ≤ C_drem * ‖Y‖ ^ 3 * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by dsimp only [C_drem]; linarith)
              (pow_nonneg (norm_nonneg Y) 3)) (norm_nonneg w)
  exact ⟨Hinv, hHinv0, hHinv_ana, hHinv_inv, hHinv_comp, hHinv_norm, hval_rem, hd_rem⟩

/-- Uniform small-ball left-inverse corollary: for any bounded family of polynomial coordinate
changes and any small-norm right inverse `Hinv` on `Metric.ball 0 r_inv` (such as the one
produced by `uniform_localInverse_polyCoordMap`), there exists a uniform radius `r_x > 0` such
that `polyCoordMap Γ m Θ X ∈ Metric.ball 0 r_inv` and `Hinv (polyCoordMap Γ m Θ X) = X` for
every `X ∈ Metric.ball 0 r_x`. -/
theorem uniform_localInverse_left_inv
    {m : ℕ} {c₀ M_Γ M_Θ r_inv C_inv : ℝ}
    (hc₀ : 0 < c₀) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ) (hr_inv : 0 < r_inv) (hCinv : 0 ≤ C_inv) :
    ∃ r_x > 0,
      ∀ (Γ : Matrix (Fin 2) (Fin 2) ℝ)
        (Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
        (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
        c₀ ≤ |Γ.det| →
        (∀ i j, |Γ i j| ≤ M_Γ) →
        (∀ k ∈ Finset.Icc 2 m, ∀ i r, |Θ k i r| ≤ M_Θ) →
        (∀ Y ∈ Metric.ball 0 r_inv, polyCoordMap Γ m Θ (Hinv Y) = Y) →
        (∀ Y ∈ Metric.ball 0 r_inv, ‖Hinv Y‖ ≤ C_inv * ‖Y‖) →
        ∀ X ∈ Metric.ball (0 : Fin 2 → ℝ) r_x,
          polyCoordMap Γ m Θ X ∈ Metric.ball 0 r_inv ∧
            Hinv (polyCoordMap Γ m Θ X) = X := by
  let K_inv : ℝ := 2 * (M_Γ / c₀) + 1
  have hKinv_pos : 0 < K_inv := by positivity
  let C_G1 : ℝ := ∑ k ∈ Finset.Ico 1 m, (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ))
  have hCG1_nn : 0 ≤ C_G1 := Finset.sum_nonneg fun _ _ ↦ by positivity
  let R_x : ℝ := min (1 / 2) (1 / (4 * K_inv * (C_G1 + 1)))
  have hRx_pos : 0 < R_x := lt_min (by norm_num) (by positivity)
  have hRx_le1 : R_x ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let L_H : ℝ := 2 * M_Γ + C_G1 + 1
  have hLH_pos : 0 < L_H := by positivity
  let r_x : ℝ := min R_x (min (r_inv / L_H) (R_x / ((C_inv + 1) * L_H)))
  have hrx_pos : 0 < r_x := lt_min hRx_pos (lt_min (by positivity) (by positivity))
  refine ⟨r_x, hrx_pos, ?_⟩
  intro Γ Θ Hinv hdet hΓM hΘM hHinv_inv hHinv_norm X hX
  have hΓ_ne : Γ.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; linarith
  have hXnorm : ‖X‖ < r_x := by simpa [Metric.mem_ball, dist_zero_right] using hX
  have hXR : ‖X‖ ≤ R_x := hXnorm.le.trans (min_le_left _ _)
  obtain ⟨_, _, hGbd, hlip⟩ := polyNonlinearPart_contraction hc₀ hMΓ hMΘ hdet hΓM hΘM
  have hH_norm : ‖polyCoordMap Γ m Θ X‖ ≤ L_H * ‖X‖ := by
    rw [polyCoordMap_apply]
    have h1 : ‖Γ.mulVec X‖ ≤ 2 * M_Γ * ‖X‖ := by
      simpa using norm_mulVec_le_of_abs_le hMΓ hΓM X
    have h2 : ‖polyNonlinearPart m Θ X‖ ≤ C_G1 * ‖X‖ := by
      have hmvt := (convex_closedBall (0 : Fin 2 → ℝ) R_x).norm_image_sub_le_of_norm_fderiv_le
        (fun Z _ ↦ (contDiff_polyNonlinearPart m Θ).differentiable (by simp) Z) hGbd
        (Metric.mem_closedBall_self hRx_pos.le)
        (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hXR))
      rw [polyNonlinearPart_zero, sub_zero, sub_zero] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hRx_le1 hCG1_nn).trans_eq (mul_one _)) (norm_nonneg X))
    exact (norm_add_le _ _).trans (by dsimp only [L_H]; nlinarith [norm_nonneg X])
  have hY_ball : polyCoordMap Γ m Θ X ∈ Metric.ball 0 r_inv := by
    rw [Metric.mem_ball, dist_zero_right]
    have hrx1 : r_x ≤ r_inv / L_H := (min_le_right _ _).trans (min_le_left _ _)
    calc ‖polyCoordMap Γ m Θ X‖
        ≤ L_H * ‖X‖ := hH_norm
      _ < L_H * r_x := mul_lt_mul_of_pos_left hXnorm hLH_pos
      _ ≤ L_H * (r_inv / L_H) := mul_le_mul_of_nonneg_left hrx1 hLH_pos.le
      _ = r_inv := by field_simp [hLH_pos.ne']
  have hHinvY_R : ‖Hinv (polyCoordMap Γ m Θ X)‖ ≤ R_x := by
    have hrx2 : r_x ≤ R_x / ((C_inv + 1) * L_H) := (min_le_right _ _).trans (min_le_right _ _)
    calc ‖Hinv (polyCoordMap Γ m Θ X)‖
        ≤ C_inv * ‖polyCoordMap Γ m Θ X‖ := hHinv_norm _ hY_ball
      _ ≤ (C_inv + 1) * (L_H * ‖X‖) :=
          mul_le_mul (by linarith) hH_norm (norm_nonneg _) (by positivity)
      _ = ((C_inv + 1) * L_H) * ‖X‖ := by ring
      _ ≤ ((C_inv + 1) * L_H) * (R_x / ((C_inv + 1) * L_H)) :=
          mul_le_mul_of_nonneg_left (hXnorm.le.trans hrx2) (by positivity)
      _ = R_x := by field_simp
  refine ⟨hY_ball, ?_⟩
  exact eqOn_of_polyCoordMap_rightInv_small hΓ_ne hlip
    (S := {polyCoordMap Γ m Θ X}) (Hinv₁ := Hinv) (Hinv₂ := fun _ ↦ X)
    (fun W hW ↦ by rw [Set.mem_singleton_iff.mp hW]; exact ⟨hHinv_inv _ hY_ball, hHinvY_R⟩)
    (fun W hW ↦ by rw [Set.mem_singleton_iff.mp hW]; exact ⟨rfl, hXR⟩) rfl

end Papers.arxiv_2504_00268
