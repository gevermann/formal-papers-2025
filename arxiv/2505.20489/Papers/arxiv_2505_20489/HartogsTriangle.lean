module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke D. Edholm, Vikram T. Mathew,
   "Arithmetic properties and zeros of the Bergman kernel on a class of quotient domains",
   arXiv:2505.20489, https://arxiv.org/abs/2505.20489, DOI:
   https://doi.org/10.1007/s00209-026-04059-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanBiholomorphism
public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Defs

import PaperLib.Geometry.BoundedSymmetricDomain.ReinhardtBasis
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Generalized Hartogs Triangles, Monomial Covers, and Biholomorphisms

This module formalizes the generalized Hartogs triangles
$\mathbb{H}_\gamma = \{(z_1, z_2) \in \mathbb{C}^2 : |z_1|^\gamma < |z_2| < 1\}$ for $\gamma > 0$,
their geometric and Reinhardt properties, the $m$-sheeted monomial covering map
$\Phi_{m,n} : \mathbb{D} \times \mathbb{D}^* \to \mathbb{H}_{m/n}$ with cyclic deck transformation
group $\Gamma_{m,n} \cong \mathbb{Z}/m\mathbb{Z}$, and the biholomorphic equivalences
$\mathbb{H}_1 \cong \mathbb{D} \times \mathbb{D}^*$ and
$\mathbb{H}_\gamma \cong \mathbb{H}_{\gamma / (1 - k \gamma)}$ from Luke D. Edholm and
Vikram T. Mathew, *Arithmetic properties and zeros of the Bergman kernel on a class of quotient
domains* (`main.tex`, `arXiv:2505.20489`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2505_20489.hartogsTriangle`: the generalized Hartogs triangle
  $\mathbb{H}_\gamma \subseteq \mathbb{C}^2$, together with openness, boundedness, nonemptiness,
  path-connectedness, connectedness, Reinhardt symmetry, logarithmic profile, log-convexity, and
  axis containment `hartogsTriangle_zero_coord0`.
* `obliquePuncturedDisc`, `obliquePuncturedDisc_subset_hartogsTriangle`,
  `hartogsTriangle_inter_diag_eq_obliquePuncturedDisc`: the oblique punctured disc
  $\Delta^* = \{(s, s) : s \in \mathbb{D}^*\} \subseteq \mathbb{H}_\gamma$ for $\gamma > 1$.
* `productDiskPunctured`, `bergmanKernel_productDiskPunctured`,
  `bergmanKernel_productDiskPunctured_ne_zero`: the punctured bidisc
  $\mathbb{D} \times \mathbb{D}^*$ and its explicit nowhere-vanishing Bergman kernel.
* `monomialCoverMap`, `differentiable_monomialCoverMap`,
  `image_monomialCoverMap_eq_hartogsTriangle`, `det_fderiv_monomialCoverMap`, `deckRoot`,
  `deckAction`, `monomialCoverMap_deckAction`, `isBiholomorphicOn_deckAction`, `deckAction_free`,
  `monomialCoverMap_eq_iff_exists_deckAction`, `deckAction_fiber_bijective`: the $m$-sheeted
  monomial quotient cover $\Phi_{m,n}(z_1, z_2) = (z_1 z_2^n, z_2^m)$ and its cyclic deck group.
* `hartogsOneToProd`, `isBiholomorphicOn_hartogsOneToProd`, `det_fderiv_hartogsOneToProd`,
  `bergmanKernel_hartogsTriangle_one`, `bergmanKernel_hartogsTriangle_one_ne_zero`: classical
  Hartogs triangle biholomorphism $\mathbb{H}_1 \cong \mathbb{D} \times \mathbb{D}^*$ and explicit
  nowhere-vanishing kernel.
* `hartogsShiftMap`, `isBiholomorphicOn_hartogsShiftMap`,
  `isBiholomorphicOn_hartogsTriangle_inv_nat`, `bergmanKernel_hartogsTriangle_inv_nat_ne_zero`,
  `hartogsReduceShift`, `hartogsReduceParam`, `isBiholomorphicOn_hartogsTriangle_reduce`,
  `isBiholomorphicOn_hartogsTriangle_rat_lt_one`: shift biholomorphisms reducing
  $\gamma \in (0, 1)$ to $[1, \infty)$, including $\mathbb{H}_{1/n} \cong \mathbb{H}_1$ and
  rational $\mathbb{H}_{m/n} \cong \mathbb{H}_{m/(n \bmod m)}$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.20489`):

* `\label{E:def=gen-Hartogs}` (`main.tex:221-223`): `hartogsTriangle` and basic domain properties.
* Introduction `(a)` and `main.tex:515-519`: `hartogsOneToProd`,
  `bergmanKernel_hartogsTriangle_one`, `bergmanKernel_hartogsTriangle_one_ne_zero`.
* Reduction from `(0, 1)` to `[1, ∞)` (`main.tex:242-243`): `hartogsShiftMap`,
  `isBiholomorphicOn_hartogsShiftMap`, `isBiholomorphicOn_hartogsTriangle_inv_nat`,
  `bergmanKernel_hartogsTriangle_inv_nat_ne_zero`, `isBiholomorphicOn_hartogsTriangle_reduce`,
  `isBiholomorphicOn_hartogsTriangle_rat_lt_one`.
* Monomial cover and deck group (`main.tex:309-316`): `productDiskPunctured`, `monomialCoverMap`,
  `image_monomialCoverMap_eq_hartogsTriangle`, `det_fderiv_monomialCoverMap`, `deckAction`,
  `deckAction_free`, `monomialCoverMap_eq_iff_exists_deckAction`.
* `\label{E:def-of-deisc-Delta*}` (`main.tex:327-330`, Figure 1): `obliquePuncturedDisc`,
  `obliquePuncturedDisc_subset_hartogsTriangle`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2505_20489

/-! ### Private Jacobian Determinant Helper on `EuclideanSpace ℂ (Fin 2)` -/

private lemma det_toLinearMap_euclideanSpace_fin2
    (L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    LinearMap.det L.toLinearMap =
      L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
        L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  have hb0 : b 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [b, EuclideanSpace.basisFun_apply]
  have hmat (i j : Fin 2) : LinearMap.toMatrix b b L.toLinearMap i j = L (b j) i := by
    simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr]
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [hmat, hb0, hb1]

private lemma hasFDerivAt_toLp_fin2 {f₀ f₁ : EuclideanSpace ℂ (Fin 2) → ℂ}
    {L₀ L₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ} {z : EuclideanSpace ℂ (Fin 2)}
    (h₀ : HasFDerivAt f₀ L₀ z) (h₁ : HasFDerivAt f₁ L₁ z) :
    HasFDerivAt (fun x : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 ![f₀ x, f₁ x])
      ((WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![L₀, L₁])) z := by
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin 2) ↦ ![f₀ x, f₁ x])
      (ContinuousLinearMap.pi ![L₀, L₁]) z := by
    rw [hasFDerivAt_pi]
    exact Fin.forall_fin_two.mpr ⟨h₀, h₁⟩
  exact ((WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm.toContinuousLinearEquiv.hasFDerivAt).comp z hpi

private lemma det_fderiv_toLp_fin2 {f₀ f₁ : EuclideanSpace ℂ (Fin 2) → ℂ}
    {L₀ L₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ} {z : EuclideanSpace ℂ (Fin 2)}
    (h₀ : HasFDerivAt f₀ L₀ z) (h₁ : HasFDerivAt f₁ L₁ z) :
    LinearMap.det
      (fderiv ℂ (fun x : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 ![f₀ x, f₁ x]) z).toLinearMap =
      L₀ (EuclideanSpace.single 0 1) * L₁ (EuclideanSpace.single 1 1) -
        L₀ (EuclideanSpace.single 1 1) * L₁ (EuclideanSpace.single 0 1) := by
  rw [(hasFDerivAt_toLp_fin2 h₀ h₁).fderiv, det_toLinearMap_euclideanSpace_fin2]
  simp

private def coordProj (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  EuclideanSpace.proj i

private lemma coordProj_apply (i : Fin 2) (z : EuclideanSpace ℂ (Fin 2)) :
    coordProj i z = z i := rfl

private lemma hasFDerivAt_coord0 (z : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) (coordProj 0) z :=
  (coordProj 0).hasFDerivAt

private lemma hasFDerivAt_coord1 (z : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) (coordProj 1) z :=
  (coordProj 1).hasFDerivAt

private lemma hasFDerivAt_div_complex {f g : EuclideanSpace ℂ (Fin 2) → ℂ}
    {Lf Lg : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ} {z : EuclideanSpace ℂ (Fin 2)}
    (hf : HasFDerivAt f Lf z) (hg : HasFDerivAt g Lg z) (hgz : g z ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x)
      ((f z • ((ContinuousLinearMap.toSpanSingleton ℂ (-(g z ^ 2)⁻¹)).comp Lg)) +
        ((g z)⁻¹ • Lf)) z := by
  have hinv : HasFDerivAt (fun x ↦ (g x)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(g z ^ 2)⁻¹)).comp Lg) z :=
    (hasFDerivAt_inv hgz).comp z hg
  have hmul : HasFDerivAt (fun x ↦ f x * (g x)⁻¹)
      ((f z • ((ContinuousLinearMap.toSpanSingleton ℂ (-(g z ^ 2)⁻¹)).comp Lg)) +
        ((g z)⁻¹ • Lf)) z := hf.mul hinv
  simpa only [div_eq_mul_inv] using hmul

private lemma continuous_toLp_fin2 {α : Type*} [TopologicalSpace α] {f₀ f₁ : α → ℂ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) :
    Continuous (fun a : α ↦ WithLp.toLp 2 ![f₀ a, f₁ a]) := by
  have hpi : Continuous (fun a : α ↦ ![f₀ a, f₁ a]) := by
    rw [continuous_pi_iff]
    exact Fin.forall_fin_two.mpr ⟨h₀, h₁⟩
  exact (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm.toContinuousLinearEquiv.continuous.comp hpi

/-! ### 1. Generalized Hartogs Triangle -/

/-- The generalized Hartogs triangle
`ℍ_γ = {z ∈ ℂ² | ‖z 0‖ ^ γ < ‖z 1‖ ∧ ‖z 1‖ < 1}` in `EuclideanSpace ℂ (Fin 2)`. -/
def hartogsTriangle (γ : ℝ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {z | ‖z 0‖ ^ γ < ‖z 1‖ ∧ ‖z 1‖ < 1}

/-- Definitional unfolding of `hartogsTriangle`. -/
theorem hartogsTriangle_def (γ : ℝ) :
    hartogsTriangle γ = {z | ‖z 0‖ ^ γ < ‖z 1‖ ∧ ‖z 1‖ < 1} := by rfl

/-- Membership characterization of `hartogsTriangle`. -/
@[simp, grind =] theorem mem_hartogsTriangle_iff {γ : ℝ} {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ hartogsTriangle γ ↔ ‖z 0‖ ^ γ < ‖z 1‖ ∧ ‖z 1‖ < 1 := by rfl

/-- Every point of `hartogsTriangle γ` has strictly positive second coordinate modulus. -/
theorem hartogsTriangle_coord1_norm_pos {γ : ℝ} {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ hartogsTriangle γ) : 0 < ‖z 1‖ :=
  lt_of_le_of_lt (Real.rpow_nonneg (norm_nonneg _) γ) (mem_hartogsTriangle_iff.mp hz).1

/-- Every point of `hartogsTriangle γ` has nonzero second coordinate. -/
theorem hartogsTriangle_coord1_ne_zero {γ : ℝ} {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ hartogsTriangle γ) : z 1 ≠ 0 :=
  norm_pos_iff.mp (hartogsTriangle_coord1_norm_pos hz)

/-- For `γ > 0`, every point of `hartogsTriangle γ` satisfies `‖z 0‖ < 1`. -/
theorem hartogsTriangle_coord0_norm_lt_one {γ : ℝ} (hγ : 0 < γ) {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ hartogsTriangle γ) : ‖z 0‖ < 1 := by
  rw [mem_hartogsTriangle_iff] at hz
  by_contra h
  push Not at h
  have h1 : (1 : ℝ) ≤ ‖z 0‖ ^ γ := Real.one_le_rpow h hγ.le
  linarith [hz.1, hz.2]

/-- For `γ > 0`, `hartogsTriangle γ` is open in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOpen_hartogsTriangle {γ : ℝ} (hγ : 0 < γ) : IsOpen (hartogsTriangle γ) := by
  rw [hartogsTriangle_def]
  have hc0 : Continuous fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z 0‖ ^ γ :=
    ((coordProj 0).continuous.norm).rpow_const fun _ ↦ Or.inr hγ.le
  have hc1 : Continuous fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z 1‖ :=
    (coordProj 1).continuous.norm
  exact (isOpen_lt hc0 hc1).inter (isOpen_lt hc1 continuous_const)

/-- For `γ > 0`, `hartogsTriangle γ` is bounded in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isBounded_hartogsTriangle {γ : ℝ} (hγ : 0 < γ) :
    Bornology.IsBounded (hartogsTriangle γ) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin 2))]
  refine ⟨2, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : ‖z 0‖ < 1 := hartogsTriangle_coord0_norm_lt_one hγ hz
  have h1 : ‖z 1‖ < 1 := (mem_hartogsTriangle_iff.mp hz).2
  have hsq : ‖z‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
  nlinarith [norm_nonneg z]

/-- For `γ > 0`, `hartogsTriangle γ` is nonempty (witnessed by `(0, 1/2)`). -/
theorem nonempty_hartogsTriangle {γ : ℝ} (hγ : 0 < γ) : (hartogsTriangle γ).Nonempty := by
  refine ⟨WithLp.toLp 2 ![0, (1 / 2 : ℂ)], ?_⟩
  rw [mem_hartogsTriangle_iff]
  simp [Real.zero_rpow hγ.ne']
  norm_num

/-- For `γ > 0`, zeroing out the first coordinate preserves membership in `hartogsTriangle γ`. -/
theorem hartogsTriangle_zero_coord0 {γ : ℝ} (hγ : 0 < γ) {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ hartogsTriangle γ) : WithLp.toLp 2 ![0, z 1] ∈ hartogsTriangle γ := by
  rw [mem_hartogsTriangle_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, Real.zero_rpow hγ.ne']
  exact ⟨hartogsTriangle_coord1_norm_pos hz, (mem_hartogsTriangle_iff.mp hz).2⟩

/-- For `γ > 0`, `hartogsTriangle γ` is path-connected. -/
theorem isPathConnected_hartogsTriangle {γ : ℝ} (hγ : 0 < γ) :
    IsPathConnected (hartogsTriangle γ) := by
  let p₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, (1 / 2 : ℂ)]
  have hp₀ : p₀ ∈ hartogsTriangle γ := by
    rw [mem_hartogsTriangle_iff]
    simp [p₀, Real.zero_rpow hγ.ne']
    norm_num
  refine ⟨p₀, hp₀, fun z hz ↦ ?_⟩
  let q₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, z 1]
  let q₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, (‖z 1‖ : ℂ)]
  have hz' := mem_hartogsTriangle_iff.mp hz
  have h1pos : 0 < ‖z 1‖ := hartogsTriangle_coord1_norm_pos hz
  have h1lt : ‖z 1‖ < 1 := hz'.2
  have hj1 : JoinedIn (hartogsTriangle γ) z q₁ := by
    refine ⟨{
      toFun := fun t ↦ WithLp.toLp 2 ![(((1 : ℝ) - (t : ℝ) : ℝ) : ℂ) * z 0, z 1]
      continuous_toFun := continuous_toLp_fin2 (by fun_prop) continuous_const
      source' := PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
      target' := PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [q₁], by simp [q₁]⟩)
    }, fun t ↦ ?_⟩
    rw [mem_hartogsTriangle_iff]
    simp only [Path.coe_mk_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht0 : 0 ≤ (1 : ℝ) - t := sub_nonneg.mpr t.2.2
    have ht1 : (1 : ℝ) - t ≤ 1 := sub_le_self 1 t.2.1
    refine ⟨lt_of_le_of_lt ?_ hz'.1, h1lt⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact Real.rpow_le_rpow (mul_nonneg ht0 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) ht1) hγ.le
  have hj2 : JoinedIn (hartogsTriangle γ) q₁ q₂ := by
    let θ : ℝ := Complex.arg (z 1)
    refine ⟨{
      toFun := fun t ↦ WithLp.toLp 2 ![0, (‖z 1‖ : ℂ) *
        Complex.exp ((((1 : ℝ) - (t : ℝ)) * θ : ℝ) * Complex.I)]
      continuous_toFun := continuous_toLp_fin2 continuous_const (by fun_prop)
      source' := PiLp.ext (Fin.forall_fin_two.mpr
        ⟨by simp [q₁], by simp [q₁, θ, Complex.norm_mul_exp_arg_mul_I]⟩)
      target' := PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [q₂], by simp [q₂]⟩)
    }, fun t ↦ ?_⟩
    rw [mem_hartogsTriangle_iff]
    simp only [Path.coe_mk_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, Real.zero_rpow hγ.ne', norm_mul, Complex.norm_real, Real.norm_of_nonneg h1pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨h1pos, h1lt⟩
  have hj3 : JoinedIn (hartogsTriangle γ) q₂ p₀ := by
    refine ⟨{
      toFun := fun t ↦ WithLp.toLp 2 ![0, (((1 : ℝ) - t) * ‖z 1‖ + t * (1 / 2 : ℝ) : ℝ)]
      continuous_toFun := continuous_toLp_fin2 continuous_const (by fun_prop)
      source' := PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [q₂], by simp [q₂]⟩)
      target' := PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [p₀], by simp [p₀]⟩)
    }, fun t ↦ ?_⟩
    rw [mem_hartogsTriangle_iff]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hpos : 0 < ((1 : ℝ) - t) * ‖z 1‖ + t * (1 / 2 : ℝ) := by
      by_cases h : (t : ℝ) = 0
      · simp [h, h1pos]
      · have htp : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h)
        linarith [mul_nonneg (sub_nonneg.mpr ht1) h1pos.le]
    have hlt1 : ((1 : ℝ) - t) * ‖z 1‖ + t * (1 / 2 : ℝ) < 1 := by
      nlinarith [ht0, ht1, h1lt]
    simp only [Path.coe_mk_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, Real.zero_rpow hγ.ne', Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact ⟨hpos, hlt1⟩
  exact (hj1.trans (hj2.trans hj3)).symm

/-- For `γ > 0`, `hartogsTriangle γ` is connected. -/
theorem isConnected_hartogsTriangle {γ : ℝ} (hγ : 0 < γ) : IsConnected (hartogsTriangle γ) :=
  (isPathConnected_hartogsTriangle hγ).isConnected

/-- For every `γ : ℝ`, `WithLp.ofLp '' hartogsTriangle γ` is a Reinhardt set. -/
theorem isReinhardt_hartogsTriangle (γ : ℝ) :
    Complex.IsReinhardt (WithLp.ofLp '' hartogsTriangle γ) := by
  rw [Complex.isReinhardt_image_ofLp_iff]
  intro z w hz hw
  rw [mem_hartogsTriangle_iff] at hz ⊢
  rw [hw 0, hw 1]
  exact hz

/-- Explicit logarithmic profile of `hartogsTriangle γ`. -/
theorem logProfile_hartogsTriangle (γ : ℝ) :
    Complex.logProfile (WithLp.ofLp '' hartogsTriangle γ) =
      {x : Fin 2 → ℝ | γ * x 0 < x 1 ∧ x 1 < 0} := by
  ext x
  rw [Complex.mem_logProfile_iff, Complex.mem_image_ofLp_iff, mem_hartogsTriangle_iff,
    Set.mem_ofPred_eq]
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_mul, mul_comm (x 0) γ, Real.exp_lt_exp, Real.exp_lt_one_iff]

/-- For every `γ : ℝ`, `hartogsTriangle γ` is logarithmically convex. -/
theorem isLogConvex_hartogsTriangle (γ : ℝ) :
    Complex.IsLogConvex (WithLp.ofLp '' hartogsTriangle γ) := by
  rw [Complex.isLogConvex_iff, logProfile_hartogsTriangle]
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  constructor
  · have h1 : a * (γ * x 0) ≤ a * x 1 := mul_le_mul_of_nonneg_left hx.1.le ha
    have h2 : b * (γ * y 0) ≤ b * y 1 := mul_le_mul_of_nonneg_left hy.1.le hb
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0; subst hb1; simpa using hy.1
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1s : a * (γ * x 0) < a * x 1 := mul_lt_mul_of_pos_left hx.1 hap
      linarith
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0; subst hb1; simpa using hy.2
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [hx.2, hy.2]

/-- The oblique punctured disc `Δ* = {(s, s) | s ∈ 𝔻*}` inside `EuclideanSpace ℂ (Fin 2)`. -/
def obliquePuncturedDisc : Set (EuclideanSpace ℂ (Fin 2)) :=
  {z | z 0 = z 1 ∧ z 0 ∈ Metric.ball (0 : ℂ) 1 \ {0}}

/-- Definitional unfolding of `obliquePuncturedDisc`. -/
theorem obliquePuncturedDisc_def :
    obliquePuncturedDisc = {z | z 0 = z 1 ∧ z 0 ∈ Metric.ball (0 : ℂ) 1 \ {0}} := by rfl

/-- Membership characterization of `obliquePuncturedDisc`. -/
@[simp, grind =] theorem mem_obliquePuncturedDisc_iff {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ obliquePuncturedDisc ↔ z 0 = z 1 ∧ z 0 ∈ Metric.ball (0 : ℂ) 1 \ {0} := by rfl

/-- For `γ > 1`, the oblique punctured disc `Δ*` is contained in `hartogsTriangle γ`. -/
theorem obliquePuncturedDisc_subset_hartogsTriangle {γ : ℝ} (hγ : 1 < γ) :
    obliquePuncturedDisc ⊆ hartogsTriangle γ := by
  intro z hz
  rw [mem_obliquePuncturedDisc_iff] at hz
  rw [mem_hartogsTriangle_iff]
  have hlt1 : ‖z 0‖ < 1 := by simpa [Metric.mem_ball] using hz.2.1
  have hpos : 0 < ‖z 0‖ := norm_pos_iff.mpr (by simpa using hz.2.2)
  rw [← hz.1]
  refine ⟨?_, hlt1⟩
  calc ‖z 0‖ ^ γ < ‖z 0‖ ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt hpos hlt1 hγ
    _ = ‖z 0‖ := Real.rpow_one _

/-- For `γ > 1`, the intersection of `hartogsTriangle γ` with the diagonal `{z 0 = z 1}` equals
`obliquePuncturedDisc`. -/
theorem hartogsTriangle_inter_diag_eq_obliquePuncturedDisc {γ : ℝ} (hγ : 1 < γ) :
    {z ∈ hartogsTriangle γ | z 0 = z 1} = obliquePuncturedDisc := by
  ext z
  refine ⟨fun ⟨hz, heq⟩ ↦ ?_,
    fun hz ↦ ⟨obliquePuncturedDisc_subset_hartogsTriangle hγ hz,
      (mem_obliquePuncturedDisc_iff.mp hz).1⟩⟩
  rw [mem_obliquePuncturedDisc_iff]
  refine ⟨heq, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, heq]; exact (mem_hartogsTriangle_iff.mp hz).2
  · rw [Set.mem_singleton_iff, heq]; exact hartogsTriangle_coord1_ne_zero hz

/-! ### 2. Punctured Bidisc, Monomial Covering Map, and Cyclic Deck Group -/

/-- The punctured bidisc `𝔻 × 𝔻*` inside `EuclideanSpace ℂ (Fin 2)`. -/
def productDiskPunctured : Set (EuclideanSpace ℂ (Fin 2)) :=
  {z | ‖z 0‖ < 1 ∧ 0 < ‖z 1‖ ∧ ‖z 1‖ < 1}

/-- Definitional unfolding of `productDiskPunctured`. -/
theorem productDiskPunctured_def :
    productDiskPunctured = {z | ‖z 0‖ < 1 ∧ 0 < ‖z 1‖ ∧ ‖z 1‖ < 1} := by rfl

/-- Membership characterization of `productDiskPunctured`. -/
@[simp, grind =] theorem mem_productDiskPunctured_iff {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ productDiskPunctured ↔ ‖z 0‖ < 1 ∧ 0 < ‖z 1‖ ∧ ‖z 1‖ < 1 := by rfl

/-- `productDiskPunctured` equals the coordinatewise product of `ball 0 1` and `ball 0 1 \ {0}`. -/
theorem productDiskPunctured_eq_pi :
    productDiskPunctured =
      {z : EuclideanSpace ℂ (Fin 2) |
        ∀ i : Fin 2, z i ∈ ![Metric.ball (0 : ℂ) 1, Metric.ball (0 : ℂ) 1 \ {0}] i} := by
  ext z
  simp only [mem_productDiskPunctured_iff, Set.mem_ofPred_eq, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Metric.mem_ball, dist_zero_right,
    Set.mem_sdiff, Set.mem_singleton_iff, norm_pos_iff]
  tauto

/-- `productDiskPunctured` is open in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOpen_productDiskPunctured : IsOpen productDiskPunctured := by
  rw [productDiskPunctured_def]
  have hc0 : Continuous fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z 0‖ :=
    (coordProj 0).continuous.norm
  have hc1 : Continuous fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z 1‖ :=
    (coordProj 1).continuous.norm
  exact (isOpen_lt hc0 continuous_const).inter
    ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const))

/-- `productDiskPunctured` is bounded in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isBounded_productDiskPunctured : Bornology.IsBounded productDiskPunctured := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin 2))]
  refine ⟨2, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hz' := mem_productDiskPunctured_iff.mp hz
  have hsq : ‖z‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (z 0), norm_nonneg (z 1), hz'.1, hz'.2.2]
  nlinarith [norm_nonneg z]

/-- `productDiskPunctured` is nonempty (witnessed by `(0, 1/2)`). -/
theorem nonempty_productDiskPunctured : productDiskPunctured.Nonempty := by
  refine ⟨WithLp.toLp 2 ![0, (1 / 2 : ℂ)], ?_⟩
  rw [mem_productDiskPunctured_iff]
  simp
  norm_num

/-- `productDiskPunctured` is path-connected. -/
theorem isPathConnected_productDiskPunctured : IsPathConnected productDiskPunctured := by
  let p₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, (1 / 2 : ℂ)]
  have hp₀ : p₀ ∈ productDiskPunctured := by
    rw [mem_productDiskPunctured_iff]
    simp [p₀]
    norm_num
  refine ⟨p₀, hp₀, fun z hz ↦ ?_⟩
  let q₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, z 1]
  let q₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, (‖z 1‖ : ℂ)]
  have hz' := mem_productDiskPunctured_iff.mp hz
  have h1pos : 0 < ‖z 1‖ := hz'.2.1
  have h1lt : ‖z 1‖ < 1 := hz'.2.2
  have hj1 : JoinedIn productDiskPunctured z q₁ := by
    refine ⟨{
      toFun := fun t ↦ WithLp.toLp 2 ![(((1 : ℝ) - (t : ℝ) : ℝ) : ℂ) * z 0, z 1]
      continuous_toFun := continuous_toLp_fin2 (by fun_prop) continuous_const
      source' := PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
      target' := PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [q₁], by simp [q₁]⟩)
    }, fun t ↦ ?_⟩
    rw [mem_productDiskPunctured_iff]
    simp only [Path.coe_mk_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht0 : 0 ≤ (1 : ℝ) - t := sub_nonneg.mpr t.2.2
    have ht1 : (1 : ℝ) - t ≤ 1 := sub_le_self 1 t.2.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact ⟨lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht1) hz'.1, hz'.2⟩
  have hj2 : JoinedIn productDiskPunctured q₁ q₂ := by
    let θ : ℝ := Complex.arg (z 1)
    refine ⟨{
      toFun := fun t ↦ WithLp.toLp 2 ![0, (‖z 1‖ : ℂ) *
        Complex.exp ((((1 : ℝ) - (t : ℝ)) * θ : ℝ) * Complex.I)]
      continuous_toFun := continuous_toLp_fin2 continuous_const (by fun_prop)
      source' := PiLp.ext (Fin.forall_fin_two.mpr
        ⟨by simp [q₁], by simp [q₁, θ, Complex.norm_mul_exp_arg_mul_I]⟩)
      target' := PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [q₂], by simp [q₂]⟩)
    }, fun t ↦ ?_⟩
    rw [mem_productDiskPunctured_iff]
    simp only [Path.coe_mk_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, zero_lt_one, true_and, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h1pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hz'.2
  have hj3 : JoinedIn productDiskPunctured q₂ p₀ := by
    refine ⟨{
      toFun := fun t ↦ WithLp.toLp 2 ![0, (((1 : ℝ) - t) * ‖z 1‖ + t * (1 / 2 : ℝ) : ℝ)]
      continuous_toFun := continuous_toLp_fin2 continuous_const (by fun_prop)
      source' := PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [q₂], by simp [q₂]⟩)
      target' := PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [p₀], by simp [p₀]⟩)
    }, fun t ↦ ?_⟩
    rw [mem_productDiskPunctured_iff]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hpos : 0 < ((1 : ℝ) - t) * ‖z 1‖ + t * (1 / 2 : ℝ) := by
      by_cases h : (t : ℝ) = 0
      · simp [h, h1pos]
      · have htp : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h)
        linarith [mul_nonneg (sub_nonneg.mpr ht1) h1pos.le]
    have hlt1 : ((1 : ℝ) - t) * ‖z 1‖ + t * (1 / 2 : ℝ) < 1 := by
      nlinarith [ht0, ht1, h1lt]
    simp only [Path.coe_mk_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, zero_lt_one, true_and, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact ⟨hpos, hlt1⟩
  exact (hj1.trans (hj2.trans hj3)).symm

/-- `productDiskPunctured` is connected. -/
theorem isConnected_productDiskPunctured : IsConnected productDiskPunctured :=
  isPathConnected_productDiskPunctured.isConnected

/-- Explicit Bergman kernel of the punctured bidisc `𝔻 × 𝔻*`. -/
theorem bergmanKernel_productDiskPunctured {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ productDiskPunctured) (hw : w ∈ productDiskPunctured) :
    Complex.bergmanKernel volume productDiskPunctured z w =
      ((Real.pi : ℂ) ^ 2 * (1 - z 0 * conj (w 0)) ^ 2 * (1 - z 1 * conj (w 1)) ^ 2)⁻¹ := by
  rw [productDiskPunctured_eq_pi]
  have hU : ∀ i : Fin 2, IsOpen (![Metric.ball (0 : ℂ) 1, Metric.ball (0 : ℂ) 1 \ {0}] i) :=
    Fin.forall_fin_two.mpr ⟨Metric.isOpen_ball, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hz' : ∀ i : Fin 2, z i ∈ ![Metric.ball (0 : ℂ) 1, Metric.ball (0 : ℂ) 1 \ {0}] i := by
    rw [productDiskPunctured_eq_pi] at hz; exact hz
  have hw' : ∀ i : Fin 2, w i ∈ ![Metric.ball (0 : ℂ) 1, Metric.ball (0 : ℂ) 1 \ {0}] i := by
    rw [productDiskPunctured_eq_pi] at hw; exact hw
  rw [Complex.bergmanKernel_volume_piLp hU hz' hw', Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Complex.bergmanKernel_unitDisk_eq_inv_pi_mul (hz' 0) (hw' 0),
    Complex.bergmanKernel_puncturedUnitDisk (hz' 1) (hw' 1), ← mul_inv]
  congr 1
  ring

/-- The Bergman kernel of `productDiskPunctured` is nowhere vanishing. -/
theorem bergmanKernel_productDiskPunctured_ne_zero {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ productDiskPunctured) (hw : w ∈ productDiskPunctured) :
    Complex.bergmanKernel volume productDiskPunctured z w ≠ 0 := by
  rw [productDiskPunctured_eq_pi]
  have hU : ∀ i : Fin 2, IsOpen (![Metric.ball (0 : ℂ) 1, Metric.ball (0 : ℂ) 1 \ {0}] i) :=
    Fin.forall_fin_two.mpr ⟨Metric.isOpen_ball, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hz' : ∀ i : Fin 2, z i ∈ ![Metric.ball (0 : ℂ) 1, Metric.ball (0 : ℂ) 1 \ {0}] i := by
    rw [productDiskPunctured_eq_pi] at hz; exact hz
  have hw' : ∀ i : Fin 2, w i ∈ ![Metric.ball (0 : ℂ) 1, Metric.ball (0 : ℂ) 1 \ {0}] i := by
    rw [productDiskPunctured_eq_pi] at hw; exact hw
  rw [Complex.bergmanKernel_volume_piLp hU hz' hw', Fin.prod_univ_two]
  exact mul_ne_zero (Complex.bergmanKernel_unitDisk_ne_zero (hz' 0) (hw' 0))
    (Complex.bergmanKernel_puncturedUnitDisk_ne_zero (hz' 1) (hw' 1))

/-- The monomial covering map `Φ_{m,n}(z₁, z₂) = (z₁ z₂^n, z₂^m)` on `EuclideanSpace ℂ (Fin 2)`. -/
def monomialCoverMap (m n : ℕ) (z : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![z 0 * z 1 ^ n, z 1 ^ m]

/-- Definitional unfolding of `monomialCoverMap`. -/
theorem monomialCoverMap_def (m n : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    monomialCoverMap m n z = WithLp.toLp 2 ![z 0 * z 1 ^ n, z 1 ^ m] := by rfl

/-- First coordinate of `monomialCoverMap`. -/
@[simp, grind =] theorem monomialCoverMap_apply_zero (m n : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    monomialCoverMap m n z 0 = z 0 * z 1 ^ n := by rfl

/-- Second coordinate of `monomialCoverMap`. -/
@[simp, grind =] theorem monomialCoverMap_apply_one (m n : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    monomialCoverMap m n z 1 = z 1 ^ m := by rfl

/-- `monomialCoverMap m n` is entire on `EuclideanSpace ℂ (Fin 2)`. -/
theorem differentiable_monomialCoverMap (m n : ℕ) :
    Differentiable ℂ (monomialCoverMap m n) := by
  intro z
  have h0 := (hasFDerivAt_coord0 z).mul ((hasFDerivAt_coord1 z).pow n)
  have h1 := (hasFDerivAt_coord1 z).pow m
  exact (hasFDerivAt_toLp_fin2 h0 h1).differentiableAt

/-- Complex Jacobian determinant of `monomialCoverMap m n` at `z`:
`det Φ'_{m,n}(z) = m * z₁^(m + n - 1)` for `0 < m`. -/
theorem det_fderiv_monomialCoverMap {m : ℕ} (hm : 0 < m) (n : ℕ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    LinearMap.det (fderiv ℂ (monomialCoverMap m n) z).toLinearMap =
      (m : ℂ) * z 1 ^ (m + n - 1) := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0 * x 1 ^ n) _ z :=
    (hasFDerivAt_coord0 z).mul ((hasFDerivAt_coord1 z).pow n)
  have h1 := (hasFDerivAt_coord1 z).pow m
  have hfun : monomialCoverMap m n = fun x : EuclideanSpace ℂ (Fin 2) ↦
      WithLp.toLp 2 ![x 0 * x 1 ^ n, x 1 ^ m] := funext (monomialCoverMap_def m n)
  rw [hfun, det_fderiv_toLp_fin2 h0 h1]
  trans (z 1 ^ n * ((m : ℂ) * z 1 ^ (m - 1)))
  · simp [coordProj_apply, EuclideanSpace.single]
  · have hexp : n + (m - 1) = m + n - 1 := by omega
    rw [← hexp, pow_add]
    ring

/-- The Jacobian determinant of `monomialCoverMap m n` is nonzero on `productDiskPunctured`. -/
theorem det_fderiv_monomialCoverMap_ne_zero {m : ℕ} (hm : 0 < m) (n : ℕ)
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ productDiskPunctured) :
    LinearMap.det (fderiv ℂ (monomialCoverMap m n) z).toLinearMap ≠ 0 := by
  rw [det_fderiv_monomialCoverMap hm n z]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    (pow_ne_zero _ (norm_pos_iff.mp (mem_productDiskPunctured_iff.mp hz).2.1))

/-- `monomialCoverMap m n` maps `productDiskPunctured` into `hartogsTriangle (m / n)`. -/
theorem mapsTo_monomialCoverMap {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    MapsTo (monomialCoverMap m n) productDiskPunctured (hartogsTriangle ((m : ℝ) / n)) := by
  intro z hz
  rw [mem_productDiskPunctured_iff] at hz
  rw [mem_hartogsTriangle_iff, monomialCoverMap_apply_zero, monomialCoverMap_apply_one]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ : 0 < (m : ℝ) / n := div_pos hm' hn'
  have h1pos : 0 < ‖z 1‖ := hz.2.1
  have h1lt : ‖z 1‖ < 1 := hz.2.2
  constructor
  · rw [norm_mul, norm_pow, norm_pow, Real.mul_rpow (norm_nonneg _) (pow_nonneg h1pos.le n),
      ← Real.rpow_natCast ‖z 1‖ n, ← Real.rpow_mul h1pos.le,
      mul_div_cancel₀ (m : ℝ) hn'.ne', Real.rpow_natCast]
    have h0lt : ‖z 0‖ ^ ((m : ℝ) / n) < 1 := by
      calc ‖z 0‖ ^ ((m : ℝ) / n) < 1 ^ ((m : ℝ) / n) :=
            Real.rpow_lt_rpow (norm_nonneg _) hz.1 hγ
        _ = 1 := Real.one_rpow _
    exact (mul_lt_mul_of_pos_right h0lt (pow_pos h1pos m)).trans_eq (one_mul _)
  · rw [norm_pow]
    exact pow_lt_one₀ h1pos.le h1lt hm.ne'

/-- `monomialCoverMap m n` maps `productDiskPunctured` surjectively onto
`hartogsTriangle (m / n)`. -/
theorem surjOn_monomialCoverMap {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    SurjOn (monomialCoverMap m n) productDiskPunctured (hartogsTriangle ((m : ℝ) / n)) := by
  intro w hw
  have hw' := mem_hartogsTriangle_iff.mp hw
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw1_pos : 0 < ‖w 1‖ := hartogsTriangle_coord1_norm_pos hw
  have hw1_lt : ‖w 1‖ < 1 := hw'.2
  let r : ℝ := ‖w 1‖ ^ ((1 : ℝ) / m)
  let θ : ℝ := Complex.arg (w 1) / m
  let z₁ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hw1_pos _
  have hz₁_norm : ‖z₁‖ = r := by
    simp only [z₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.mp (hz₁_norm.symm ▸ hr_pos)
  have hz₁_pow : z₁ ^ m = w 1 := by
    simp only [z₁, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have hrm : r ^ m = ‖w 1‖ := by
      rw [← Real.rpow_natCast r m, ← Real.rpow_mul hw1_pos.le, one_div_mul_cancel hm'.ne',
        Real.rpow_one]
    have hθm : (m : ℂ) * ((θ : ℂ) * Complex.I) = (Complex.arg (w 1) : ℂ) * Complex.I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_natCast]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp [hmC]
    rw [hrm, hθm, Complex.norm_mul_exp_arg_mul_I]
  let z₀ : ℂ := w 0 / z₁ ^ n
  refine ⟨WithLp.toLp 2 ![z₀, z₁], ?_, ?_⟩
  · rw [mem_productDiskPunctured_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hz₁_norm]
    have hr_lt : r < 1 := by
      calc r < 1 ^ ((1 : ℝ) / m) := Real.rpow_lt_rpow hw1_pos.le hw1_lt (div_pos one_pos hm')
        _ = 1 := Real.one_rpow _
    refine ⟨?_, hr_pos, hr_lt⟩
    rw [norm_div, norm_pow, hz₁_norm, div_lt_one (pow_pos hr_pos n)]
    have hpow : r ^ n = ‖w 1‖ ^ ((n : ℝ) / m) := by
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hw1_pos.le, one_div_mul_eq_div]
    rw [hpow]
    calc ‖w 0‖ = (‖w 0‖ ^ ((m : ℝ) / n)) ^ ((n : ℝ) / m) := by
          rw [← Real.rpow_mul (norm_nonneg _), div_mul_div_cancel₀ hn'.ne',
            div_self hm'.ne', Real.rpow_one]
      _ < ‖w 1‖ ^ ((n : ℝ) / m) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hw'.1 (div_pos hn' hm')
  · refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [monomialCoverMap_apply_zero]
      simpa [z₀] using div_mul_cancel₀ (w 0) (pow_ne_zero n hz₁_ne)
    · rw [monomialCoverMap_apply_one]
      simpa using hz₁_pow

/-- The image of `𝔻 × 𝔻*` under `Φ_{m,n}` is the rational Hartogs triangle `ℍ_{m/n}`. -/
theorem image_monomialCoverMap_eq_hartogsTriangle {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    monomialCoverMap m n '' productDiskPunctured = hartogsTriangle ((m : ℝ) / n) :=
  Subset.antisymm (mapsTo_monomialCoverMap hm hn).image_subset (surjOn_monomialCoverMap hm hn)

/-- The `m`-th root of unity `exp (2πi k / m)` indexed by `k : ZMod m`. -/
def deckRoot (m : ℕ) (k : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ))

/-- Definitional unfolding of `deckRoot`. -/
theorem deckRoot_def (m : ℕ) (k : ZMod m) :
    deckRoot m k = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ)) := by rfl

private lemma deckRoot_eq_exp_ofReal_mul_I (m : ℕ) (k : ZMod m) :
    deckRoot m k = Complex.exp (((2 * Real.pi * (k.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [deckRoot_def]
  congr 1
  push_cast
  ring

/-- Every `deckRoot m k` lies on the unit circle. -/
@[simp] theorem norm_deckRoot (m : ℕ) (k : ZMod m) : ‖deckRoot m k‖ = 1 := by
  rw [deckRoot_eq_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]

/-- Every `deckRoot m k` is nonzero. -/
theorem deckRoot_ne_zero (m : ℕ) (k : ZMod m) : deckRoot m k ≠ 0 :=
  Complex.exp_ne_zero _

/-- `deckRoot m 0 = 1`. -/
@[simp] theorem deckRoot_zero (m : ℕ) : deckRoot m 0 = 1 := by
  rw [deckRoot_def, ZMod.val_zero]
  simp

/-- `deckRoot m` is a group homomorphism from `ZMod m` to `ℂˣ` (for `0 < m`). -/
theorem deckRoot_add {m : ℕ} (hm : 0 < m) (k₁ k₂ : ZMod m) :
    deckRoot m (k₁ + k₂) = deckRoot m k₁ * deckRoot m k₂ := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [deckRoot_def, deckRoot_def, deckRoot_def, ← Complex.exp_add]
  have hmod : ((k₁ + k₂).val : ℕ) + m * ((k₁.val + k₂.val) / m) = k₁.val + k₂.val := by
    rw [ZMod.val_add, Nat.mod_add_div]
  have hq : ((k₁ + k₂).val : ℂ) = (k₁.val : ℂ) + (k₂.val : ℂ) -
      (m : ℂ) * (((k₁.val + k₂.val) / m : ℕ) : ℂ) := by
    have hC : (((k₁ + k₂).val : ℕ) : ℂ) + (m : ℂ) * (((k₁.val + k₂.val) / m : ℕ) : ℂ) =
        (k₁.val : ℂ) + (k₂.val : ℂ) := by exact_mod_cast hmod
    linear_combination hC
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hexp :
      2 * Real.pi * Complex.I * ((k₁ + k₂).val : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * (k₁.val : ℂ) / (m : ℂ) +
        2 * Real.pi * Complex.I * (k₂.val : ℂ) / (m : ℂ) -
        (((k₁.val + k₂.val) / m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hq]; field_simp [hmC]
  rw [hexp, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]

/-- `deckRoot m (-k) = (deckRoot m k)⁻¹` for `0 < m`. -/
theorem deckRoot_neg {m : ℕ} (hm : 0 < m) (k : ZMod m) :
    deckRoot m (-k) = (deckRoot m k)⁻¹ := by
  have h := deckRoot_add hm (-k) k
  rw [neg_add_cancel, deckRoot_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- Every `deckRoot m k` is an `m`-th root of unity (for `0 < m`). -/
theorem deckRoot_pow_eq_one {m : ℕ} (hm : 0 < m) (k : ZMod m) : (deckRoot m k) ^ m = 1 := by
  rw [deckRoot_def, ← Complex.exp_nat_mul]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have heq : (m : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ)) =
      (k.val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hmC]
  rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- `deckRoot m` is injective on `ZMod m` for `0 < m`. -/
theorem deckRoot_injective {m : ℕ} (hm : 0 < m) : Function.Injective (deckRoot m) := by
  have : NeZero m := ⟨hm.ne'⟩
  intro k₁ k₂ h
  have h1 : deckRoot m (k₁ - k₂) = 1 := by
    rw [sub_eq_add_neg, deckRoot_add hm, deckRoot_neg hm, h,
      mul_inv_cancel₀ (deckRoot_ne_zero m k₂)]
  rw [deckRoot_def, Complex.exp_eq_one_iff] at h1
  obtain ⟨r, hr⟩ := h1
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hvalC : (((k₁ - k₂).val : ℕ) : ℂ) = (r : ℂ) * (m : ℂ) := by
    have hmul := congrArg (· * (m : ℂ)) hr
    have hmul' : (2 * Real.pi * Complex.I) * ((k₁ - k₂).val : ℂ) =
        (2 * Real.pi * Complex.I) * ((r : ℂ) * (m : ℂ)) := by
      have : 2 * Real.pi * Complex.I * ((k₁ - k₂).val : ℂ) / (m : ℂ) * (m : ℂ) =
          2 * Real.pi * Complex.I * ((k₁ - k₂).val : ℂ) := div_mul_cancel₀ _ hmC
      rw [this] at hmul
      linear_combination hmul
    exact mul_left_cancel₀ hpi hmul'
  have hvalZ : ((k₁ - k₂).val : ℤ) = r * (m : ℤ) := by exact_mod_cast hvalC
  have hlt : ((k₁ - k₂).val : ℤ) < (m : ℤ) := by exact_mod_cast ZMod.val_lt (k₁ - k₂)
  have hr0 : r = 0 := by nlinarith
  have hval0 : (k₁ - k₂).val = 0 := by
    rw [hr0, zero_mul] at hvalZ
    exact_mod_cast hvalZ
  have hsub0 : k₁ - k₂ = 0 := (ZMod.val_eq_zero _).mp hval0
  exact sub_eq_zero.mp hsub0

/-- Every complex `m`-th root of unity equals `deckRoot m k` for some `k : ZMod m` (for `0 < m`). -/
theorem exists_deckRoot_eq_of_pow_eq_one {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) :
    ∃ k : ZMod m, deckRoot m k = ζ := by
  have : NeZero m := ⟨hm.ne'⟩
  have hnorm : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ m = 1 := by simpa [norm_pow] using congrArg norm hζ
    have hle : ‖ζ‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      linarith [one_lt_pow₀ hgt hm.ne']
    have hge : 1 ≤ ‖ζ‖ := by
      by_contra hlt
      push Not at hlt
      linarith [pow_lt_one₀ (norm_nonneg ζ) hlt hm.ne']
    linarith
  have harg : ζ = Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hexp1 : Complex.exp ((m : ℂ) * ((Complex.arg ζ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, ← harg, hζ]
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨r, hr⟩ := hexp1
  refine ⟨(r : ZMod m), ?_⟩
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg_eq : (Complex.arg ζ : ℂ) * Complex.I =
      (r : ℂ) * (2 * Real.pi * Complex.I) / (m : ℂ) := by
    rw [eq_div_iff hmC]
    linear_combination hr
  have hcong : ((r : ZMod m).val : ℤ) ≡ r [ZMOD (m : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp hcong.symm
  have hqC : (((r : ZMod m).val : ℕ) : ℂ) = (r : ℂ) + (m : ℂ) * (q : ℂ) := by exact_mod_cast hq
  rw [deckRoot_def, harg, harg_eq, hqC]
  have heq : 2 * Real.pi * Complex.I * ((r : ℂ) + (m : ℂ) * (q : ℂ)) / (m : ℂ) =
      (r : ℂ) * (2 * Real.pi * Complex.I) / (m : ℂ) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hmC]
  rw [heq, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- The cyclic deck transformation group action `Γ_{m,n} ≅ ℤ/mℤ` on `EuclideanSpace ℂ (Fin 2)`:
`k · (z₁, z₂) = (ζ^{-n} z₁, ζ z₂)` where `ζ = exp (2πi k / m)`. -/
def deckAction (m n : ℕ) (k : ZMod m) (z : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(deckRoot m k) ^ (-(n : ℤ)) * z 0, deckRoot m k * z 1]

/-- Definitional unfolding of `deckAction`. -/
theorem deckAction_def (m n : ℕ) (k : ZMod m) (z : EuclideanSpace ℂ (Fin 2)) :
    deckAction m n k z =
      WithLp.toLp 2 ![(deckRoot m k) ^ (-(n : ℤ)) * z 0, deckRoot m k * z 1] := by rfl

/-- First coordinate of `deckAction`. -/
@[simp, grind =] theorem deckAction_apply_zero (m n : ℕ) (k : ZMod m)
    (z : EuclideanSpace ℂ (Fin 2)) :
    deckAction m n k z 0 = (deckRoot m k) ^ (-(n : ℤ)) * z 0 := by rfl

/-- Second coordinate of `deckAction`. -/
@[simp, grind =] theorem deckAction_apply_one (m n : ℕ) (k : ZMod m)
    (z : EuclideanSpace ℂ (Fin 2)) :
    deckAction m n k z 1 = deckRoot m k * z 1 := by rfl

/-- The identity element `0 : ZMod m` acts trivially under `deckAction`. -/
@[simp] theorem deckAction_zero (m n : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    deckAction m n 0 z = z :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)

/-- Group action law for `deckAction` (`0 < m`). -/
theorem deckAction_add {m : ℕ} (hm : 0 < m) (n : ℕ) (k₁ k₂ : ZMod m)
    (z : EuclideanSpace ℂ (Fin 2)) :
    deckAction m n (k₁ + k₂) z = deckAction m n k₁ (deckAction m n k₂ z) :=
  PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by simp only [deckAction_apply_zero, deckRoot_add hm, mul_zpow, mul_assoc],
     by simp only [deckAction_apply_one, deckRoot_add hm, mul_assoc]⟩)

/-- Inverse law for `deckAction` (`0 < m`). -/
theorem deckAction_neg_apply {m : ℕ} (hm : 0 < m) (n : ℕ) (k : ZMod m)
    (z : EuclideanSpace ℂ (Fin 2)) :
    deckAction m n (-k) (deckAction m n k z) = z := by
  rw [← deckAction_add hm, neg_add_cancel, deckAction_zero]

/-- `monomialCoverMap m n` is invariant under the deck action `deckAction m n` (for `0 < m`). -/
theorem monomialCoverMap_deckAction {m : ℕ} (hm : 0 < m) (n : ℕ) (k : ZMod m)
    (z : EuclideanSpace ℂ (Fin 2)) :
    monomialCoverMap m n (deckAction m n k z) = monomialCoverMap m n z := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [monomialCoverMap_apply_zero, deckAction_apply_zero, deckAction_apply_one, mul_pow]
    have hζ : deckRoot m k ≠ 0 := deckRoot_ne_zero m k
    have hcan : (deckRoot m k) ^ (-(n : ℤ)) * (deckRoot m k) ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hζ)]
    calc (deckRoot m k) ^ (-(n : ℤ)) * z 0 * ((deckRoot m k) ^ n * z 1 ^ n)
        = ((deckRoot m k) ^ (-(n : ℤ)) * (deckRoot m k) ^ n) * (z 0 * z 1 ^ n) := by ring
      _ = z 0 * z 1 ^ n := by rw [hcan, one_mul]
  · simp only [monomialCoverMap_apply_one, deckAction_apply_one, mul_pow,
      deckRoot_pow_eq_one hm, one_mul]

/-- Each deck transformation `deckAction m n k` is a biholomorphic automorphism of
`productDiskPunctured` (for `0 < m`). -/
theorem isBiholomorphicOn_deckAction {m : ℕ} (hm : 0 < m) (n : ℕ) (k : ZMod m) :
    Complex.IsBiholomorphicOn (deckAction m n k) productDiskPunctured productDiskPunctured := by
  have hdiff (j : ZMod m) : Differentiable ℂ (deckAction m n j) := fun z ↦
    (hasFDerivAt_toLp_fin2
      ((hasFDerivAt_coord0 z).const_mul ((deckRoot m j) ^ (-(n : ℤ))))
      ((hasFDerivAt_coord1 z).const_mul (deckRoot m j))).differentiableAt
  have hmaps (j : ZMod m) :
      MapsTo (deckAction m n j) productDiskPunctured productDiskPunctured := by
    intro z hz
    rw [mem_productDiskPunctured_iff] at hz ⊢
    simp only [deckAction_apply_zero, deckAction_apply_one, norm_mul, norm_zpow, norm_deckRoot,
      one_zpow, one_mul]
    exact hz
  exact Complex.IsBiholomorphicOn.of_inv (hdiff k).differentiableOn (hdiff (-k)).differentiableOn
    (hmaps k) (hmaps (-k))
    (fun z _ ↦ deckAction_neg_apply hm n k z)
    (fun z _ ↦ by rw [← deckAction_add hm, add_neg_cancel, deckAction_zero])

/-- The deck action `deckAction m n` is free on `productDiskPunctured` (for `0 < m`). -/
theorem deckAction_free {m : ℕ} (hm : 0 < m) (n : ℕ) {k : ZMod m}
    {z : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ productDiskPunctured)
    (hfix : deckAction m n k z = z) : k = 0 := by
  have h1 : deckRoot m k * z 1 = z 1 := by
    simpa [deckAction_apply_one] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hfix
  have hz1 : z 1 ≠ 0 := norm_pos_iff.mp (mem_productDiskPunctured_iff.mp hz).2.1
  have hroot : deckRoot m k = deckRoot m 0 := by
    rw [deckRoot_zero]
    exact mul_right_cancel₀ hz1 (h1.trans (one_mul (z 1)).symm)
  exact deckRoot_injective hm hroot

/-- Fiber transitivity: two points of `productDiskPunctured` have the same image under
`monomialCoverMap m n` if and only if they lie in the same `deckAction m n` orbit (for `0 < m`). -/
theorem monomialCoverMap_eq_iff_exists_deckAction {m : ℕ} (hm : 0 < m) (n : ℕ)
    {z w : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ productDiskPunctured)
    (hw : w ∈ productDiskPunctured) :
    monomialCoverMap m n z = monomialCoverMap m n w ↔
      ∃ k : ZMod m, deckAction m n k z = w := by
  constructor
  · intro heq
    have h0 : z 0 * z 1 ^ n = w 0 * w 1 ^ n :=
      congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) heq
    have h1 : z 1 ^ m = w 1 ^ m :=
      congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) heq
    have hz1 : z 1 ≠ 0 := norm_pos_iff.mp (mem_productDiskPunctured_iff.mp hz).2.1
    have hζpow : (w 1 / z 1) ^ m = 1 := by
      rw [div_pow, ← h1, div_self (pow_ne_zero m hz1)]
    obtain ⟨k, hk⟩ := exists_deckRoot_eq_of_pow_eq_one hm hζpow
    refine ⟨k, PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · simp only [deckAction_apply_zero]
      have hw1 : w 1 = deckRoot m k * z 1 := by
        rw [hk, div_mul_cancel₀ _ hz1]
      have h0' : z 0 * z 1 ^ n = (w 0 * (deckRoot m k) ^ n) * z 1 ^ n := by
        rw [h0, hw1, mul_pow]; ring
      have h0'' : z 0 = w 0 * (deckRoot m k) ^ n :=
        mul_right_cancel₀ (pow_ne_zero n hz1) h0'
      have hζ : deckRoot m k ≠ 0 := deckRoot_ne_zero m k
      rw [h0'', zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero n hζ]
    · simp only [deckAction_apply_one, hk, div_mul_cancel₀ _ hz1]
  · rintro ⟨k, rfl⟩
    exact (monomialCoverMap_deckAction hm n k z).symm

/-- Exact `m`-sheetedness: for every `y ∈ hartogsTriangle (m / n)`, fixing a preimage `z₀`, the
deck orbit `k ↦ deckAction m n k z₀` is a bijection from `ZMod m` onto the fiber of
`monomialCoverMap m n` over `y` inside `productDiskPunctured`. -/
theorem deckAction_fiber_bijective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {y : EuclideanSpace ℂ (Fin 2)} (hy : y ∈ hartogsTriangle ((m : ℝ) / n)) :
    ∃ (z₀ : EuclideanSpace ℂ (Fin 2)) (hz₀ : z₀ ∈ productDiskPunctured)
      (hy₀ : monomialCoverMap m n z₀ = y),
      Function.Bijective (fun k : ZMod m ↦
        (⟨deckAction m n k z₀,
          ⟨(Complex.isBiholomorphicOn_iff.mp
            (isBiholomorphicOn_deckAction hm n k)).2.1.mapsTo hz₀,
           by rw [monomialCoverMap_deckAction hm n k z₀, hy₀]⟩⟩ :
          {w : EuclideanSpace ℂ (Fin 2) //
            w ∈ productDiskPunctured ∧ monomialCoverMap m n w = y})) := by
  obtain ⟨z₀, hz₀, hy₀⟩ := surjOn_monomialCoverMap hm hn hy
  refine ⟨z₀, hz₀, hy₀, ?_, ?_⟩
  · intro k₁ k₂ h
    have heq : deckAction m n k₁ z₀ = deckAction m n k₂ z₀ := congrArg Subtype.val h
    have hfix : deckAction m n (k₁ - k₂) z₀ = z₀ := by
      rw [sub_eq_add_neg, add_comm, deckAction_add hm, heq, deckAction_neg_apply hm]
    exact sub_eq_zero.mp (deckAction_free hm n hz₀ hfix)
  · rintro ⟨w, hw, hwy⟩
    have hsame : monomialCoverMap m n z₀ = monomialCoverMap m n w := hy₀.trans hwy.symm
    obtain ⟨k, hk⟩ := (monomialCoverMap_eq_iff_exists_deckAction hm n hz₀ hw).mp hsame
    exact ⟨k, Subtype.ext hk⟩

/-! ### 3. Biholomorphisms Between Generalized Hartogs Triangles -/

/-- The biholomorphism `Φ(z₁, z₂) = (z₁ / z₂, z₂)` from `hartogsTriangle 1` onto
`productDiskPunctured`. -/
def hartogsOneToProd (z : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![z 0 / z 1, z 1]

/-- The inverse biholomorphism `Ψ(w₁, w₂) = (w₁ w₂, w₂)` from `productDiskPunctured` onto
`hartogsTriangle 1`. -/
def prodToHartogsOne (w : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![w 0 * w 1, w 1]

/-- Definitional unfolding of `hartogsOneToProd`. -/
theorem hartogsOneToProd_def (z : EuclideanSpace ℂ (Fin 2)) :
    hartogsOneToProd z = WithLp.toLp 2 ![z 0 / z 1, z 1] := by rfl

/-- Definitional unfolding of `prodToHartogsOne`. -/
theorem prodToHartogsOne_def (w : EuclideanSpace ℂ (Fin 2)) :
    prodToHartogsOne w = WithLp.toLp 2 ![w 0 * w 1, w 1] := by rfl

/-- First coordinate of `hartogsOneToProd`. -/
@[simp, grind =] theorem hartogsOneToProd_apply_zero (z : EuclideanSpace ℂ (Fin 2)) :
    hartogsOneToProd z 0 = z 0 / z 1 := by rfl

/-- Second coordinate of `hartogsOneToProd`. -/
@[simp, grind =] theorem hartogsOneToProd_apply_one (z : EuclideanSpace ℂ (Fin 2)) :
    hartogsOneToProd z 1 = z 1 := by rfl

/-- First coordinate of `prodToHartogsOne`. -/
@[simp, grind =] theorem prodToHartogsOne_apply_zero (w : EuclideanSpace ℂ (Fin 2)) :
    prodToHartogsOne w 0 = w 0 * w 1 := by rfl

/-- Second coordinate of `prodToHartogsOne`. -/
@[simp, grind =] theorem prodToHartogsOne_apply_one (w : EuclideanSpace ℂ (Fin 2)) :
    prodToHartogsOne w 1 = w 1 := by rfl

/-- Complex Jacobian determinant of `hartogsOneToProd` at `z` with `z 1 ≠ 0` is `(z 1)⁻¹`. -/
theorem det_fderiv_hartogsOneToProd {z : EuclideanSpace ℂ (Fin 2)} (hz1 : z 1 ≠ 0) :
    LinearMap.det (fderiv ℂ hartogsOneToProd z).toLinearMap = (z 1)⁻¹ := by
  have h0 := hasFDerivAt_div_complex (hasFDerivAt_coord0 z) (hasFDerivAt_coord1 z) hz1
  have hfun : hartogsOneToProd = fun x : EuclideanSpace ℂ (Fin 2) ↦
      WithLp.toLp 2 ![x 0 / x 1, x 1] := funext hartogsOneToProd_def
  rw [hfun, det_fderiv_toLp_fin2 h0 (hasFDerivAt_coord1 z)]
  simp [coordProj_apply, EuclideanSpace.single]

/-- `hartogsOneToProd` is a biholomorphism from `hartogsTriangle 1` onto `productDiskPunctured`. -/
theorem isBiholomorphicOn_hartogsOneToProd :
    Complex.IsBiholomorphicOn hartogsOneToProd (hartogsTriangle 1) productDiskPunctured := by
  have hf : DifferentiableOn ℂ hartogsOneToProd (hartogsTriangle 1) := fun z hz ↦ by
    have hz1 : z 1 ≠ 0 := hartogsTriangle_coord1_ne_zero hz
    exact (hasFDerivAt_toLp_fin2
      (hasFDerivAt_div_complex (hasFDerivAt_coord0 z) (hasFDerivAt_coord1 z) hz1)
      (hasFDerivAt_coord1 z)).differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℂ prodToHartogsOne productDiskPunctured := fun w _ ↦
    (hasFDerivAt_toLp_fin2
      ((hasFDerivAt_coord0 w).mul (hasFDerivAt_coord1 w))
      (hasFDerivAt_coord1 w)).differentiableAt.differentiableWithinAt
  have hmaps_f : MapsTo hartogsOneToProd (hartogsTriangle 1) productDiskPunctured := by
    intro z hz
    rw [mem_hartogsTriangle_iff, Real.rpow_one] at hz
    rw [mem_productDiskPunctured_iff, hartogsOneToProd_apply_zero, hartogsOneToProd_apply_one,
      norm_div]
    have hpos : 0 < ‖z 1‖ := lt_of_le_of_lt (norm_nonneg _) hz.1
    exact ⟨(div_lt_one hpos).mpr hz.1, hpos, hz.2⟩
  have hmaps_g : MapsTo prodToHartogsOne productDiskPunctured (hartogsTriangle 1) := by
    intro w hw
    rw [mem_productDiskPunctured_iff] at hw
    rw [mem_hartogsTriangle_iff, prodToHartogsOne_apply_zero, prodToHartogsOne_apply_one,
      Real.rpow_one, norm_mul]
    exact ⟨(mul_lt_mul_of_pos_right hw.1 hw.2.1).trans_eq (one_mul _), hw.2.2⟩
  refine Complex.IsBiholomorphicOn.of_inv hf hg hmaps_f hmaps_g ?_ ?_
  · intro z hz
    have hz1 : z 1 ≠ 0 := hartogsTriangle_coord1_ne_zero hz
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [div_mul_cancel₀ _ hz1], by simp⟩)
  · intro w hw
    have hw1 : w 1 ≠ 0 := norm_pos_iff.mp (mem_productDiskPunctured_iff.mp hw).2.1
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [mul_div_cancel_right₀ _ hw1], by simp⟩)

/-- Explicit Bergman kernel of the classical Hartogs triangle `ℍ₁` (`main.tex:518`). -/
theorem bergmanKernel_hartogsTriangle_one {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ hartogsTriangle 1) (hw : w ∈ hartogsTriangle 1) :
    Complex.bergmanKernel volume (hartogsTriangle 1) z w =
      (z 1 * conj (w 1)) /
        ((Real.pi : ℂ) ^ 2 * (1 - z 1 * conj (w 1)) ^ 2 *
          (z 1 * conj (w 1) - z 0 * conj (w 0)) ^ 2) := by
  have hopen1 : IsOpen (hartogsTriangle 1) := isOpen_hartogsTriangle one_pos
  have hbij := (Complex.isBiholomorphicOn_iff.mp isBiholomorphicOn_hartogsOneToProd).2.1
  have hz1 : z 1 ≠ 0 := hartogsTriangle_coord1_ne_zero hz
  have hw1 : w 1 ≠ 0 := hartogsTriangle_coord1_ne_zero hw
  have hcw1 : conj (w 1) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hw1
  rw [Complex.bergmanKernel_eq_of_isBiholomorphicOn hopen1 isOpen_productDiskPunctured
      isBiholomorphicOn_hartogsOneToProd hz hw,
    bergmanKernel_productDiskPunctured (hbij.mapsTo hz) (hbij.mapsTo hw),
    det_fderiv_hartogsOneToProd hz1, det_fderiv_hartogsOneToProd hw1]
  simp only [hartogsOneToProd_apply_zero, hartogsOneToProd_apply_one, map_div₀, map_inv₀]
  have hsub : 1 - z 0 / z 1 * (conj (w 0) / conj (w 1)) =
      (z 1 * conj (w 1) - z 0 * conj (w 0)) / (z 1 * conj (w 1)) := by
    field_simp [hz1, hcw1]
  rw [hsub]
  field_simp [hz1, hcw1]

/-- The Bergman kernel of the classical Hartogs triangle `ℍ₁` is nowhere vanishing. -/
theorem bergmanKernel_hartogsTriangle_one_ne_zero {z w : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ hartogsTriangle 1) (hw : w ∈ hartogsTriangle 1) :
    Complex.bergmanKernel volume (hartogsTriangle 1) z w ≠ 0 :=
  ((Complex.forall_bergmanKernel_ne_zero_iff_of_isBiholomorphicOn
    (isOpen_hartogsTriangle one_pos) isOpen_productDiskPunctured
    isBiholomorphicOn_hartogsOneToProd).mpr
    (fun _ hz' _ hw' ↦ bergmanKernel_productDiskPunctured_ne_zero hz' hw')) z hz w hw

/-- The integer-shift map `(z₁, z₂) ↦ (z₁ / z₂^k, z₂)` implementing the biholomorphism
`ℍ_γ ≅ ℍ_{γ / (1 - k γ)}` for `k * γ < 1`. -/
def hartogsShiftMap (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![z 0 / z 1 ^ k, z 1]

/-- The inverse integer-shift map `(w₁, w₂) ↦ (w₁ w₂^k, w₂)`. -/
def hartogsShiftMapInv (k : ℕ) (w : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![w 0 * w 1 ^ k, w 1]

/-- Definitional unfolding of `hartogsShiftMap`. -/
theorem hartogsShiftMap_def (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    hartogsShiftMap k z = WithLp.toLp 2 ![z 0 / z 1 ^ k, z 1] := by rfl

/-- Definitional unfolding of `hartogsShiftMapInv`. -/
theorem hartogsShiftMapInv_def (k : ℕ) (w : EuclideanSpace ℂ (Fin 2)) :
    hartogsShiftMapInv k w = WithLp.toLp 2 ![w 0 * w 1 ^ k, w 1] := by rfl

/-- First coordinate of `hartogsShiftMap`. -/
@[simp, grind =] theorem hartogsShiftMap_apply_zero (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    hartogsShiftMap k z 0 = z 0 / z 1 ^ k := by rfl

/-- Second coordinate of `hartogsShiftMap`. -/
@[simp, grind =] theorem hartogsShiftMap_apply_one (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    hartogsShiftMap k z 1 = z 1 := by rfl

/-- First coordinate of `hartogsShiftMapInv`. -/
@[simp, grind =] theorem hartogsShiftMapInv_apply_zero (k : ℕ) (w : EuclideanSpace ℂ (Fin 2)) :
    hartogsShiftMapInv k w 0 = w 0 * w 1 ^ k := by rfl

/-- Second coordinate of `hartogsShiftMapInv`. -/
@[simp, grind =] theorem hartogsShiftMapInv_apply_one (k : ℕ) (w : EuclideanSpace ℂ (Fin 2)) :
    hartogsShiftMapInv k w 1 = w 1 := by rfl

/-- Complex Jacobian determinant of `hartogsShiftMap k` at `z` with `z 1 ≠ 0` is `(z 1 ^ k)⁻¹`. -/
theorem det_fderiv_hartogsShiftMap (k : ℕ) {z : EuclideanSpace ℂ (Fin 2)} (hz1 : z 1 ≠ 0) :
    LinearMap.det (fderiv ℂ (hartogsShiftMap k) z).toLinearMap = (z 1 ^ k)⁻¹ := by
  have hzk : z 1 ^ k ≠ 0 := pow_ne_zero k hz1
  have h0 := hasFDerivAt_div_complex (hasFDerivAt_coord0 z) ((hasFDerivAt_coord1 z).pow k) hzk
  have hfun : hartogsShiftMap k = fun x : EuclideanSpace ℂ (Fin 2) ↦
      WithLp.toLp 2 ![x 0 / x 1 ^ k, x 1] := funext (hartogsShiftMap_def k)
  rw [hfun, det_fderiv_toLp_fin2 h0 (hasFDerivAt_coord1 z)]
  simp [coordProj_apply, EuclideanSpace.single]

/-- For `γ : ℝ` and `k : ℕ` with `k * γ < 1`, `hartogsShiftMap k` is a biholomorphism from
`hartogsTriangle γ` onto `hartogsTriangle (γ / (1 - k * γ))`. -/
theorem isBiholomorphicOn_hartogsShiftMap {γ : ℝ} {k : ℕ} (hk : (k : ℝ) * γ < 1) :
    Complex.IsBiholomorphicOn (hartogsShiftMap k)
      (hartogsTriangle γ) (hartogsTriangle (γ / (1 - (k : ℝ) * γ))) := by
  have hden : 0 < 1 - (k : ℝ) * γ := sub_pos.mpr hk
  have hf : DifferentiableOn ℂ (hartogsShiftMap k) (hartogsTriangle γ) := fun z hz ↦ by
    have hz1 : z 1 ≠ 0 := hartogsTriangle_coord1_ne_zero hz
    exact (hasFDerivAt_toLp_fin2
      (hasFDerivAt_div_complex (hasFDerivAt_coord0 z) ((hasFDerivAt_coord1 z).pow k)
        (pow_ne_zero k hz1))
      (hasFDerivAt_coord1 z)).differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℂ (hartogsShiftMapInv k)
      (hartogsTriangle (γ / (1 - (k : ℝ) * γ))) := fun w _ ↦
    (hasFDerivAt_toLp_fin2
      ((hasFDerivAt_coord0 w).mul ((hasFDerivAt_coord1 w).pow k))
      (hasFDerivAt_coord1 w)).differentiableAt.differentiableWithinAt
  have hmaps_f : MapsTo (hartogsShiftMap k)
      (hartogsTriangle γ) (hartogsTriangle (γ / (1 - (k : ℝ) * γ))) := by
    intro z hz
    have h1pos : 0 < ‖z 1‖ := hartogsTriangle_coord1_norm_pos hz
    rw [mem_hartogsTriangle_iff] at hz ⊢
    rw [hartogsShiftMap_apply_zero, hartogsShiftMap_apply_one, norm_div, norm_pow]
    refine ⟨?_, hz.2⟩
    have hdiv_nonneg : 0 ≤ ‖z 0‖ / ‖z 1‖ ^ k := div_nonneg (norm_nonneg _) (pow_nonneg h1pos.le k)
    have hpow_lt : (‖z 0‖ / ‖z 1‖ ^ k) ^ γ < ‖z 1‖ ^ (1 - (k : ℝ) * γ) := by
      rw [Real.div_rpow (norm_nonneg _) (pow_nonneg h1pos.le k), ← Real.rpow_natCast ‖z 1‖ k,
        ← Real.rpow_mul h1pos.le, Real.rpow_sub h1pos, Real.rpow_one]
      exact div_lt_div_of_pos_right hz.1 (Real.rpow_pos_of_pos h1pos _)
    calc (‖z 0‖ / ‖z 1‖ ^ k) ^ (γ / (1 - (k : ℝ) * γ))
        = ((‖z 0‖ / ‖z 1‖ ^ k) ^ γ) ^ (1 / (1 - (k : ℝ) * γ)) := by
          rw [← Real.rpow_mul hdiv_nonneg, mul_one_div]
      _ < (‖z 1‖ ^ (1 - (k : ℝ) * γ)) ^ (1 / (1 - (k : ℝ) * γ)) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hdiv_nonneg _) hpow_lt (one_div_pos.mpr hden)
      _ = ‖z 1‖ := by
          rw [← Real.rpow_mul h1pos.le, mul_one_div_cancel hden.ne', Real.rpow_one]
  have hmaps_g : MapsTo (hartogsShiftMapInv k)
      (hartogsTriangle (γ / (1 - (k : ℝ) * γ))) (hartogsTriangle γ) := by
    intro w hw
    have h1pos : 0 < ‖w 1‖ := hartogsTriangle_coord1_norm_pos hw
    rw [mem_hartogsTriangle_iff] at hw ⊢
    rw [hartogsShiftMapInv_apply_zero, hartogsShiftMapInv_apply_one, norm_mul, norm_pow]
    refine ⟨?_, hw.2⟩
    rw [Real.mul_rpow (norm_nonneg _) (pow_nonneg h1pos.le k), ← Real.rpow_natCast ‖w 1‖ k,
      ← Real.rpow_mul h1pos.le]
    have h0lt : ‖w 0‖ ^ γ < ‖w 1‖ ^ (1 - (k : ℝ) * γ) := by
      calc ‖w 0‖ ^ γ = (‖w 0‖ ^ (γ / (1 - (k : ℝ) * γ))) ^ (1 - (k : ℝ) * γ) := by
            rw [← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ γ hden.ne']
        _ < ‖w 1‖ ^ (1 - (k : ℝ) * γ) :=
            Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hw.1 hden
    calc ‖w 0‖ ^ γ * ‖w 1‖ ^ ((k : ℝ) * γ)
        < ‖w 1‖ ^ (1 - (k : ℝ) * γ) * ‖w 1‖ ^ ((k : ℝ) * γ) :=
          mul_lt_mul_of_pos_right h0lt (Real.rpow_pos_of_pos h1pos _)
      _ = ‖w 1‖ := by
          rw [← Real.rpow_add h1pos, sub_add_cancel, Real.rpow_one]
  refine Complex.IsBiholomorphicOn.of_inv hf hg hmaps_f hmaps_g ?_ ?_
  · intro z hz
    have hzk : z 1 ^ k ≠ 0 := pow_ne_zero k (hartogsTriangle_coord1_ne_zero hz)
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [div_mul_cancel₀ _ hzk], by simp⟩)
  · intro w hw
    have hwk : w 1 ^ k ≠ 0 := pow_ne_zero k (hartogsTriangle_coord1_ne_zero hw)
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [mul_div_cancel_right₀ _ hwk], by simp⟩)

/-- For every positive integer `n`, `hartogsTriangle (1 / n)` is biholomorphic to the classical
Hartogs triangle `hartogsTriangle 1` via `hartogsShiftMap (n - 1)`. -/
theorem isBiholomorphicOn_hartogsTriangle_inv_nat {n : ℕ} (hn : 0 < n) :
    Complex.IsBiholomorphicOn (hartogsShiftMap (n - 1))
      (hartogsTriangle (1 / (n : ℝ))) (hartogsTriangle 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using (Nat.cast_sub (R := ℝ) hn)
  have hk : ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ)) < 1 := by
    rw [hsub, mul_one_div, div_lt_one hn']
    linarith
  have hparam : (1 / (n : ℝ)) / (1 - ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ))) = 1 := by
    rw [hsub]
    field_simp [hn'.ne']
    ring
  have h := isBiholomorphicOn_hartogsShiftMap hk
  rwa [hparam] at h

/-- For every positive integer `n`, the Bergman kernel of `hartogsTriangle (1 / n)` is nowhere
vanishing. -/
theorem bergmanKernel_hartogsTriangle_inv_nat_ne_zero {n : ℕ} (hn : 0 < n)
    {z w : EuclideanSpace ℂ (Fin 2)} (hz : z ∈ hartogsTriangle (1 / (n : ℝ)))
    (hw : w ∈ hartogsTriangle (1 / (n : ℝ))) :
    Complex.bergmanKernel volume (hartogsTriangle (1 / (n : ℝ))) z w ≠ 0 := by
  have hγ : 0 < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  exact ((Complex.forall_bergmanKernel_ne_zero_iff_of_isBiholomorphicOn
    (isOpen_hartogsTriangle hγ) (isOpen_hartogsTriangle one_pos)
    (isBiholomorphicOn_hartogsTriangle_inv_nat hn)).mpr
    (fun _ hz' _ hw' ↦ bergmanKernel_hartogsTriangle_one_ne_zero hz' hw')) z hz w hw

/-- The canonical shift count `⌈1 / γ⌉ - 1` reducing `hartogsTriangle γ` into the range
`[1, ∞)`. -/
def hartogsReduceShift (γ : ℝ) : ℕ := Nat.ceil (1 / γ) - 1

/-- Definitional unfolding of `hartogsReduceShift`. -/
theorem hartogsReduceShift_def (γ : ℝ) :
    hartogsReduceShift γ = Nat.ceil (1 / γ) - 1 := by rfl

/-- The reduced exponent `γ / (1 - (⌈1 / γ⌉ - 1) * γ) ∈ [1, ∞)` equivalent to `γ > 0`. -/
def hartogsReduceParam (γ : ℝ) : ℝ := γ / (1 - (hartogsReduceShift γ : ℝ) * γ)

/-- Definitional unfolding of `hartogsReduceParam`. -/
theorem hartogsReduceParam_def (γ : ℝ) :
    hartogsReduceParam γ = γ / (1 - (hartogsReduceShift γ : ℝ) * γ) := by rfl

/-- For `γ > 0`, `hartogsReduceShift γ + 1 = Nat.ceil (1 / γ)`. -/
theorem hartogsReduceShift_add_one {γ : ℝ} (hγ : 0 < γ) :
    hartogsReduceShift γ + 1 = Nat.ceil (1 / γ) := by
  rw [hartogsReduceShift_def]
  have hpos : 0 < Nat.ceil (1 / γ) := Nat.ceil_pos.mpr (one_div_pos.mpr hγ)
  omega

/-- For `γ > 0`, `(hartogsReduceShift γ : ℝ) * γ < 1`. -/
theorem hartogsReduceShift_mul_lt_one {γ : ℝ} (hγ : 0 < γ) :
    (hartogsReduceShift γ : ℝ) * γ < 1 := by
  have hlt : hartogsReduceShift γ < Nat.ceil (1 / γ) := by
    have := hartogsReduceShift_add_one hγ; omega
  have hlt' : (hartogsReduceShift γ : ℝ) < 1 / γ := Nat.lt_ceil.mp hlt
  exact (lt_div_iff₀ hγ).mp hlt'

/-- For `γ > 0`, `1 ≤ ((hartogsReduceShift γ : ℝ) + 1) * γ`. -/
theorem one_le_hartogsReduceShift_add_one_mul {γ : ℝ} (hγ : 0 < γ) :
    1 ≤ ((hartogsReduceShift γ : ℝ) + 1) * γ := by
  have hle : 1 / γ ≤ (Nat.ceil (1 / γ) : ℝ) := Nat.le_ceil (1 / γ)
  rw [← hartogsReduceShift_add_one hγ, Nat.cast_add, Nat.cast_one] at hle
  exact (div_le_iff₀ hγ).mp hle

/-- For `γ > 0`, the reduced parameter satisfies `1 ≤ hartogsReduceParam γ`. -/
theorem one_le_hartogsReduceParam {γ : ℝ} (hγ : 0 < γ) : 1 ≤ hartogsReduceParam γ := by
  rw [hartogsReduceParam_def]
  have hden : 0 < 1 - (hartogsReduceShift γ : ℝ) * γ :=
    sub_pos.mpr (hartogsReduceShift_mul_lt_one hγ)
  rw [one_le_div hden]
  linarith [one_le_hartogsReduceShift_add_one_mul hγ]

/-- Every generalized Hartogs triangle `hartogsTriangle γ` (`γ > 0`) is biholomorphic to
`hartogsTriangle (hartogsReduceParam γ)` with `hartogsReduceParam γ ≥ 1`. -/
theorem isBiholomorphicOn_hartogsTriangle_reduce {γ : ℝ} (hγ : 0 < γ) :
    Complex.IsBiholomorphicOn (hartogsShiftMap (hartogsReduceShift γ))
      (hartogsTriangle γ) (hartogsTriangle (hartogsReduceParam γ)) := by
  rw [hartogsReduceParam_def]
  exact isBiholomorphicOn_hartogsShiftMap (hartogsReduceShift_mul_lt_one hγ)

/-- For every `γ > 0`, there exists `γ' ≥ 1` such that `hartogsTriangle γ` is biholomorphic
to `hartogsTriangle γ'`. -/
theorem exists_ge_one_isBiholomorphicEquiv_hartogsTriangle {γ : ℝ} (hγ : 0 < γ) :
    ∃ γ' : ℝ, 1 ≤ γ' ∧
      Complex.IsBiholomorphicEquiv (hartogsTriangle γ) (hartogsTriangle γ') :=
  ⟨hartogsReduceParam γ, one_le_hartogsReduceParam hγ,
    (isBiholomorphicOn_hartogsTriangle_reduce hγ).isBiholomorphicEquiv⟩

/-- For rational `γ = m / n < 1` with `2 ≤ m` and `Nat.Coprime m n`, `hartogsShiftMap (n / m)` is
a biholomorphism from `hartogsTriangle (m / n)` onto `hartogsTriangle (m / (n % m))`, where
`0 < n % m < m`, `Nat.Coprime m (n % m)`, and `1 < m / (n % m)`. -/
theorem isBiholomorphicOn_hartogsTriangle_rat_lt_one {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (hcop : Nat.Coprime m n) :
    0 < n % m ∧ n % m < m ∧ Nat.Coprime m (n % m) ∧ 1 < (m : ℝ) / ((n % m : ℕ) : ℝ) ∧
      Complex.IsBiholomorphicOn (hartogsShiftMap (n / m))
        (hartogsTriangle ((m : ℝ) / n)) (hartogsTriangle ((m : ℝ) / ((n % m : ℕ) : ℝ))) := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have hmod_lt : n % m < m := Nat.mod_lt n hm0
  have hmod_pos : 0 < n % m := by
    by_contra h0
    have hrem0 : n % m = 0 := by omega
    have hdvd : m ∣ n := Nat.dvd_of_mod_eq_zero hrem0
    have hg : m ∣ Nat.gcd m n := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hg
    omega
  have hcop_mod : Nat.Coprime m (n % m) := by
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop.gcd_eq_one
  have hr_gt1 : 1 < (m : ℝ) / ((n % m : ℕ) : ℝ) := by
    rw [one_lt_div (Nat.cast_pos.mpr hmod_pos)]
    exact_mod_cast hmod_lt
  have hdiv_eq : (n / m) * m + n % m = n := by
    rw [mul_comm]; exact Nat.div_add_mod n m
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hdiv_eqR : ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hdiv_eq
  have hk : ((n / m : ℕ) : ℝ) * ((m : ℝ) / n) < 1 := by
    rw [← mul_div_assoc, div_lt_one hn']
    have hmp : (0 : ℝ) < ((n % m : ℕ) : ℝ) := Nat.cast_pos.mpr hmod_pos
    linarith
  have hparam : ((m : ℝ) / n) / (1 - ((n / m : ℕ) : ℝ) * ((m : ℝ) / n)) =
      (m : ℝ) / ((n % m : ℕ) : ℝ) := by
    have hmp : ((n % m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmod_pos.ne'
    have hden : 1 - ((n / m : ℕ) : ℝ) * ((m : ℝ) / n) = ((n % m : ℕ) : ℝ) / (n : ℝ) := by
      field_simp [hn'.ne']
      linarith
    rw [hden]
    field_simp [hn'.ne', hmp]
  refine ⟨hmod_pos, hmod_lt, hcop_mod, hr_gt1, ?_⟩
  have h := isBiholomorphicOn_hartogsShiftMap hk
  rwa [hparam] at h

end Papers.arxiv_2505_20489
