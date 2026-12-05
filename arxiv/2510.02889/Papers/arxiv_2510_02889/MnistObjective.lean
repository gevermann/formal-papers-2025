module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02889.Applications
public import Papers.arxiv_2510_02889.DistributedObjective

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Distributed MNIST Logistic Regression Objectives and Gradients

Local and network-average distributed regularized logistic regression objectives (`mnistLocalObj`,
`mnistGlobalObj`) and gradients (`mnistLocalGrad`, `mnistGlobalGrad`) over heterogeneous agent
batch sizes `m : Fin n → ℕ`, with convexity, explicit Fréchet derivatives and gradients, global
Lipschitz gradient bounds, and `lam`-strong convexity in the weight vector.

## Main declarations

* `mnistLocalObj`, `mnistLocalObj_def`, `mnistLocalObj_apply`, `mnistLocalGrad`,
  `mnistLocalGrad_def`, `mnistLocalGrad_apply`, `mnistGlobalObj`, `mnistGlobalObj_def`,
  `mnistGlobalObj_apply`, `mnistGlobalGrad`, `mnistGlobalGrad_def`, `mnistGlobalGrad_apply`.
* `convexOn_mnistLocalObj`, `hasFDerivAt_mnistLocalObj`, `hasGradientAt_mnistLocalObj`,
  `hasLipschitzGrad_mnistLocalObj`, `strongConvexOn_mnistLocalObj_weight`.
* `convexOn_mnistGlobalObj`, `hasFDerivAt_mnistGlobalObj`, `hasGradientAt_mnistGlobalObj`,
  `hasLipschitzGrad_mnistGlobalObj`, `strongConvexOn_mnistGlobalObj_weight`.
-/

namespace Papers.arxiv_2510_02889

@[expose] public section

noncomputable section

open Finset PaperLib.Optimization.FirstOrder Set
open scoped InnerProductSpace

/-! ### 3d. Distributed MNIST logistic regression objectives -/

section MnistObjective

/-- Local MNIST logistic regression objective at agent `i` with batch size `m_i`. -/
def mnistLocalObj {d m_i : ℕ} (feat : Fin m_i → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m_i → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (m_i : ℝ)⁻¹ *
      (∑ j : Fin m_i, Real.log (1 + Real.exp (-(⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))) +
    (lam / 2) * ‖weightPart z‖ ^ 2

/-- Definitional formula for `mnistLocalObj`. -/
theorem mnistLocalObj_def {d m_i : ℕ} (feat : Fin m_i → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m_i → ℝ) (lam : ℝ) :
    mnistLocalObj feat lbl lam = fun z ↦
      (m_i : ℝ)⁻¹ *
          (∑ j : Fin m_i,
            Real.log (1 + Real.exp (-(⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))) +
        (lam / 2) * ‖weightPart z‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `mnistLocalObj`. -/
@[simp, grind =]
theorem mnistLocalObj_apply {d m_i : ℕ} (feat : Fin m_i → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m_i → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    mnistLocalObj feat lbl lam z =
      (m_i : ℝ)⁻¹ *
          (∑ j : Fin m_i,
            Real.log (1 + Real.exp (-(⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))) +
        (lam / 2) * ‖weightPart z‖ ^ 2 :=
  rfl

/-- Gradient field of `mnistLocalObj feat lbl lam` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
def mnistLocalGrad {d m_i : ℕ} (feat : Fin m_i → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m_i → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (m_i : ℝ)⁻¹ •
      (∑ j : Fin m_i,
        (1 + Real.exp ((⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))⁻¹ •
          augVec ((-lbl j) • feat j) (-lbl j)) +
    lam • augVec (weightPart z) 0

/-- Definitional formula for `mnistLocalGrad`. -/
theorem mnistLocalGrad_def {d m_i : ℕ} (feat : Fin m_i → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m_i → ℝ) (lam : ℝ) :
    mnistLocalGrad feat lbl lam = fun z ↦
      (m_i : ℝ)⁻¹ •
          (∑ j : Fin m_i,
            (1 + Real.exp ((⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))⁻¹ •
              augVec ((-lbl j) • feat j) (-lbl j)) +
        lam • augVec (weightPart z) 0 :=
  rfl

/-- Pointwise evaluation of `mnistLocalGrad`. -/
@[simp, grind =]
theorem mnistLocalGrad_apply {d m_i : ℕ} (feat : Fin m_i → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m_i → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    mnistLocalGrad feat lbl lam z =
      (m_i : ℝ)⁻¹ •
          (∑ j : Fin m_i,
            (1 + Real.exp ((⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))⁻¹ •
              augVec ((-lbl j) • feat j) (-lbl j)) +
        lam • augVec (weightPart z) 0 :=
  rfl

/-- Global MNIST distributed classification objective as the network average of `mnistLocalObj`. -/
def mnistGlobalObj {n d : ℕ} (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  avgObj (fun i ↦ mnistLocalObj (feat i) (lbl i) lam) z

/-- Definitional formula for `mnistGlobalObj`. -/
theorem mnistGlobalObj_def {n d : ℕ} (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) (lam : ℝ) :
    mnistGlobalObj m feat lbl lam = avgObj (fun i ↦ mnistLocalObj (feat i) (lbl i) lam) := rfl

/-- Pointwise evaluation of `mnistGlobalObj`. -/
@[simp, grind =]
theorem mnistGlobalObj_apply {n d : ℕ} (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    mnistGlobalObj m feat lbl lam z =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((m i : ℝ)⁻¹ *
          (∑ j : Fin (m i),
            Real.log (1 + Real.exp (-(⟪weightPart z, feat i j⟫_ℝ + biasPart z) * lbl i j))) +
          (lam / 2) * ‖weightPart z‖ ^ 2) :=
  rfl

/-- Gradient field of `mnistGlobalObj` as the network average of `mnistLocalGrad`. -/
def mnistGlobalGrad {n d : ℕ} (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  avgGrad (fun i ↦ mnistLocalGrad (feat i) (lbl i) lam) z

/-- Definitional formula for `mnistGlobalGrad`. -/
theorem mnistGlobalGrad_def {n d : ℕ} (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) (lam : ℝ) :
    mnistGlobalGrad m feat lbl lam = avgGrad (fun i ↦ mnistLocalGrad (feat i) (lbl i) lam) := rfl

/-- Pointwise evaluation of `mnistGlobalGrad`. -/
@[simp, grind =]
theorem mnistGlobalGrad_apply {n d : ℕ} (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    mnistGlobalGrad m feat lbl lam z =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ((m i : ℝ)⁻¹ •
          (∑ j : Fin (m i),
            (1 + Real.exp ((⟪weightPart z, feat i j⟫_ℝ + biasPart z) * lbl i j))⁻¹ •
              augVec ((-lbl i j) • feat i j) (-lbl i j)) +
          lam • augVec (weightPart z) 0) :=
  rfl

/-- `mnistLocalObj feat lbl lam` is convex on `Set.univ` whenever `0 ≤ lam`. -/
theorem convexOn_mnistLocalObj {d m_i : ℕ} (feat : Fin m_i → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m_i → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ univ (mnistLocalObj feat lbl lam) :=
  convexOn_weightedLogRegObj (inv_nonneg.2 (Nat.cast_nonneg m_i)) hlam feat lbl

/-- Explicit Fréchet derivative of `mnistLocalObj`. -/
theorem hasFDerivAt_mnistLocalObj {d m_i : ℕ} (feat : Fin m_i → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m_i → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasFDerivAt (mnistLocalObj feat lbl lam) (innerSL ℝ (mnistLocalGrad feat lbl lam z)) z :=
  hasFDerivAt_weightedLogRegObj (m_i : ℝ)⁻¹ feat lbl lam z

/-- Explicit Hilbert-space gradient of `mnistLocalObj`. -/
theorem hasGradientAt_mnistLocalObj {d m_i : ℕ} (feat : Fin m_i → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m_i → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasGradientAt (mnistLocalObj feat lbl lam) (mnistLocalGrad feat lbl lam z) z :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_mnistLocalObj feat lbl lam z)

/-- Global `L`-smoothness (`HasLipschitzGrad`) of `mnistLocalObj feat lbl lam` for `0 ≤ lam`. -/
theorem hasLipschitzGrad_mnistLocalObj {d m_i : ℕ} (feat : Fin m_i → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m_i → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.HasLipschitzGrad
      ((m_i : ℝ)⁻¹ * ((1 / 4 : ℝ) * ∑ j : Fin m_i, lbl j ^ 2 * (‖feat j‖ ^ 2 + 1)) + lam)
      (mnistLocalObj feat lbl lam) (mnistLocalGrad feat lbl lam) :=
  hasLipschitzGrad_weightedLogRegObj (inv_nonneg.2 (Nat.cast_nonneg m_i)) hlam feat lbl

/-- For any fixed bias `c : ℝ`, `w ↦ mnistLocalObj feat lbl lam (augVec w c)` is `lam`-strongly
convex on `Set.univ`. -/
theorem strongConvexOn_mnistLocalObj_weight {d m_i : ℕ}
    (feat : Fin m_i → EuclideanSpace ℝ (Fin d)) (lbl : Fin m_i → ℝ) (lam c : ℝ) :
    StrongConvexOn univ lam (fun w : EuclideanSpace ℝ (Fin d) ↦
      mnistLocalObj feat lbl lam (augVec w c)) :=
  strongConvexOn_weightedLogRegObj_weight (inv_nonneg.2 (Nat.cast_nonneg m_i)) feat lbl lam c

/-- `mnistGlobalObj m feat lbl lam` is convex on `Set.univ` whenever `0 ≤ lam`. -/
theorem convexOn_mnistGlobalObj {n d : ℕ} (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ univ (mnistGlobalObj m feat lbl lam) :=
  convexOn_avgObj fun i ↦ convexOn_mnistLocalObj (feat i) (lbl i) hlam

/-- Explicit Fréchet derivative of `mnistGlobalObj m feat lbl lam`. -/
theorem hasFDerivAt_mnistGlobalObj {n d : ℕ} (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasFDerivAt (mnistGlobalObj m feat lbl lam)
      (innerSL ℝ (mnistGlobalGrad m feat lbl lam z)) z := by
  have hsum := (HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦
    hasFDerivAt_mnistLocalObj (feat i) (lbl i) lam z).const_smul (n : ℝ)⁻¹
  convert hsum.congr_fderiv ?_ using 1
  · ext x; simp [smul_eq_mul]
  · ext v; simp

/-- Explicit Hilbert-space gradient of `mnistGlobalObj m feat lbl lam`. -/
theorem hasGradientAt_mnistGlobalObj {n d : ℕ} (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasGradientAt (mnistGlobalObj m feat lbl lam) (mnistGlobalGrad m feat lbl lam z) z :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_mnistGlobalObj m feat lbl lam z)

/-- Global `L`-smoothness (`HasLipschitzGrad`) of `mnistGlobalObj m feat lbl lam` whenever
`[NeZero n]`, `0 ≤ lam`, and every local smoothness constant is at most `l`. -/
theorem hasLipschitzGrad_mnistGlobalObj {n d : ℕ} [NeZero n] (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) {lam l : ℝ} (hlam : 0 ≤ lam)
    (hl : ∀ i : Fin n,
      (m i : ℝ)⁻¹ * ((1 / 4 : ℝ) * ∑ j : Fin (m i), lbl i j ^ 2 * (‖feat i j‖ ^ 2 + 1)) +
        lam ≤ l) :
    TauCeti.HasLipschitzGrad l (mnistGlobalObj m feat lbl lam) (mnistGlobalGrad m feat lbl lam) :=
  hasLipschitzGrad_avgObj fun i ↦ (hasLipschitzGrad_mnistLocalObj (feat i) (lbl i) hlam).mono (hl i)

/-- Under `[NeZero n]`, for any fixed bias `c : ℝ`, `w ↦ mnistGlobalObj m feat lbl lam (augVec w c)`
is `lam`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_mnistGlobalObj_weight {n d : ℕ} [NeZero n] (m : Fin n → ℕ)
    (feat : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d))
    (lbl : ∀ i : Fin n, Fin (m i) → ℝ) (lam c : ℝ) :
    StrongConvexOn univ lam (fun w : EuclideanSpace ℝ (Fin d) ↦
      mnistGlobalObj m feat lbl lam (augVec w c)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hsum : StrongConvexOn univ ((n : ℝ) * lam) (fun w : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin n, mnistLocalObj (feat i) (lbl i) lam (augVec w c)) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦
        (∑ i : Fin n, mnistLocalObj (feat i) (lbl i) lam (augVec w c)) -
          (n : ℝ) * lam / 2 * ‖w‖ ^ 2) =
        fun w ↦ ∑ i : Fin n, (mnistLocalObj (feat i) (lbl i) lam (augVec w c) -
          lam / 2 * ‖w‖ ^ 2) := by
      ext w
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [heq]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := strongConvexOn_iff_convex.1
      (strongConvexOn_mnistLocalObj_weight (feat i) (lbl i) lam c)
    simpa [smul_eq_mul] using hi.2 (mem_univ x) (mem_univ y) ha hb hab
  have h : StrongConvexOn univ ((n : ℝ)⁻¹ * ((n : ℝ) * lam))
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, mnistLocalObj (feat i) (lbl i) lam (augVec w c)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hm := mul_le_mul_of_nonneg_left (hsum.2 (mem_univ x) (mem_univ y) ha hb hab)
      (inv_nonneg.2 (Nat.cast_nonneg n))
    simp only [smul_eq_mul] at hm ⊢
    linarith
  have hmul : (n : ℝ)⁻¹ * ((n : ℝ) * lam) = lam := by field_simp [hn]
  rwa [hmul] at h

end MnistObjective

end

end

end Papers.arxiv_2510_02889
