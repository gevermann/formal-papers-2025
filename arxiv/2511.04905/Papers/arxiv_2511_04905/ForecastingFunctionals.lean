module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mykhailo Moklyachuk, "Robust
   Forecasting of Sequences with Periodically Stationary Long Memory Multiplicative Seasonal
   Increments Observed with Noise and Cointegrated Sequences", arXiv:2511.04905,
   https://arxiv.org/abs/2511.04905v1, DOI: https://doi.org/10.19139/soic-2310-5070-1408. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.SpectralRepresentation
public import PaperLib.Statistics.TimeSeries.WoldDecomposition
public import Papers.arxiv_2511_04905.Defs
public import Papers.arxiv_2511_04905.SpectralTheory

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Forecasting Functionals, Matrix Identities, and Spectral Operator Preliminaries

Formalizes the foundational algebraic, matrix-analytic, projection, and Fourier-operator
ingredients of Section 3.1 of Luz and Moklyachuk (`arXiv:2511.04905`, lines 506--857):
functional representations (Lemma 3.1, Corollary 3.1, and error/MSE equivalences
`forecast_error_eq_target_error` and `forecast_mse_eq_target_mse`), matrix commutator and
Schur-complement identities, Hilbert-space orthogonal projection optimality on the observation
subspace $H^{0-}$, vector Fourier series (with unit-modulus helper `norm_exp_I_nat` shared across
forecasting modules) and spectral MSE definitions, and integrability/Fourier-block operator
identities for $\mathbf{P}_{\overline{\mu}}$, $\mathbf{T}_{\overline{\mu}}$, and $\mathbf{Q}$.

## Source correspondence & errata

Corresponds to `ArXiv-Luz-Mokl-Extrapol.tex` (`arXiv:2511.04905`):
Sec. 3.1 (L506--857). Source discrepancies: none.
-/

public section

open ComplexConjugate Filter MeasureTheory Matrix ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2511_04905

/-! ### Section 1: Algebraic Functional Representation (Lemma 3.1 & Corollary 3.1) -/

section FunctionalRepresentation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r T : ℕ}

/-- Finite-horizon forecasting functional $A_N\vec{\xi} = \sum_{k=0}^N (\vec{a}(k))^\top
\vec{\xi}(k)$. -/
def forecastFunctionalFin (N : ℕ) (a : ℕ → Fin T → ℂ) (ξ : ℤ → Fin T → H) : H :=
  ∑ k ∈ Finset.range (N + 1), ∑ p : Fin T, a k p • ξ (k : ℤ) p
/-- Definitional unfolding of `forecastFunctionalFin`. -/
lemma forecastFunctionalFin_def (N : ℕ) (a : ℕ → Fin T → ℂ) (ξ : ℤ → Fin T → H) :
    forecastFunctionalFin N a ξ =
      ∑ k ∈ Finset.range (N + 1), ∑ p : Fin T, a k p • ξ (k : ℤ) p := by rfl

/-- Infinite-horizon forecasting functional $A\vec{\xi} = \sum_{k=0}^\infty (\vec{a}(k))^\top
\vec{\xi}(k)$. -/
noncomputable def forecastFunctional (a : ℕ → Fin T → ℂ) (ξ : ℤ → Fin T → H) : H :=
  ∑' k : ℕ, ∑ p : Fin T, a k p • ξ (k : ℤ) p
/-- Definitional unfolding of `forecastFunctional`. -/
lemma forecastFunctional_def (a : ℕ → Fin T → ℂ) (ξ : ℤ → Fin T → H) :
    forecastFunctional a ξ = ∑' k : ℕ, ∑ p : Fin T, a k p • ξ (k : ℤ) p := by rfl

/-- Finite-horizon increment functional $B_N\chi\vec{\zeta}$. -/
noncomputable def incrementFunctionalFin (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    (ζ : ℤ → Fin T → H) : H :=
  ∑ k ∈ Finset.range (N + 1), ∑ p : Fin T,
    gmCoeffTransformFin d s μ N a k p • gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ζ (k : ℤ) p
/-- Definitional unfolding of `incrementFunctionalFin`. -/
lemma incrementFunctionalFin_def (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    (ζ : ℤ → Fin T → H) :
    incrementFunctionalFin d s μ N a ζ =
      ∑ k ∈ Finset.range (N + 1), ∑ p : Fin T, gmCoeffTransformFin d s μ N a k p •
        gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ζ (k : ℤ) p := by rfl

/-- Infinite-horizon increment functional $B\chi\vec{\zeta}$. -/
noncomputable def incrementFunctional (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (ζ : ℤ → Fin T → H) : H :=
  ∑' k : ℕ, ∑ p : Fin T,
    gmCoeffTransform d s μ a k p • gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ζ (k : ℤ) p
/-- Definitional unfolding of `incrementFunctional`. -/
lemma incrementFunctional_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (ζ : ℤ → Fin T → H) :
    incrementFunctional d s μ a ζ =
      ∑' k : ℕ, ∑ p : Fin T, gmCoeffTransform d s μ a k p •
        gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ζ (k : ℤ) p := by rfl

/-- Finite-horizon initial-value functional $V_N\vec{\zeta}$. -/
noncomputable def initFunctionalFin (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    (ζ : ℤ → Fin T → H) : H :=
  ∑ k ∈ Finset.Icc (-(gmLagDegree d s μ : ℤ)) (-1), ∑ p : Fin T,
    gmInitCoeffFin d s μ N a k p • ζ k p
/-- Definitional unfolding of `initFunctionalFin`. -/
lemma initFunctionalFin_def (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ) (ζ : ℤ → Fin T → H) :
    initFunctionalFin d s μ N a ζ =
      ∑ k ∈ Finset.Icc (-(gmLagDegree d s μ : ℤ)) (-1), ∑ p : Fin T,
        gmInitCoeffFin d s μ N a k p • ζ k p := by rfl

/-- Infinite-horizon initial-value functional $V\vec{\zeta}$. -/
noncomputable def initFunctional (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (ζ : ℤ → Fin T → H) : H :=
  ∑ k ∈ Finset.Icc (-(gmLagDegree d s μ : ℤ)) (-1), ∑ p : Fin T,
    gmInitCoeff d s μ a k p • ζ k p
/-- Definitional unfolding of `initFunctional`. -/
lemma initFunctional_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (ζ : ℤ → Fin T → H) :
    initFunctional d s μ a ζ =
      ∑ k ∈ Finset.Icc (-(gmLagDegree d s μ : ℤ)) (-1), ∑ p : Fin T,
        gmInitCoeff d s μ a k p • ζ k p := by rfl

/-- Finite-horizon target functional $H_N\vec{\xi} = B_N\chi(\vec{\xi}+\vec{\eta}) - A_N\vec{\eta}$.
-/
noncomputable def targetFunctionalFin (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    (ξ η : ℤ → Fin T → H) : H :=
  incrementFunctionalFin d s μ N a (fun m p ↦ ξ m p + η m p) - forecastFunctionalFin N a η
/-- Definitional unfolding of `targetFunctionalFin`. -/
lemma targetFunctionalFin_def (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    (ξ η : ℤ → Fin T → H) :
    targetFunctionalFin d s μ N a ξ η =
      incrementFunctionalFin d s μ N a (fun m p ↦ ξ m p + η m p) -
        forecastFunctionalFin N a η := by rfl

/-- Infinite-horizon target functional $H\vec{\xi} = B\chi(\vec{\xi}+\vec{\eta}) - A\vec{\eta}$. -/
noncomputable def targetFunctional (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ)
    (ξ η : ℤ → Fin T → H) : H :=
  incrementFunctional d s μ a (fun m p ↦ ξ m p + η m p) - forecastFunctional a η
/-- Definitional unfolding of `targetFunctional`. -/
lemma targetFunctional_def (d s μ : Fin r → ℕ) (a : ℕ → Fin T → ℂ) (ξ η : ℤ → Fin T → H) :
    targetFunctional d s μ a ξ η =
      incrementFunctional d s μ a (fun m p ↦ ξ m p + η m p) - forecastFunctional a η := by rfl

/-- `forecastFunctional` of `truncCoeff N a` equals `forecastFunctionalFin N a`. -/
theorem forecastFunctional_truncCoeff (N : ℕ) (a : ℕ → Fin T → ℂ) (ξ : ℤ → Fin T → H) :
    forecastFunctional (truncCoeff N a) ξ = forecastFunctionalFin N a ξ := by
  rw [forecastFunctional_def, forecastFunctionalFin_def, tsum_eq_sum (s := Finset.range (N + 1))]
  · exact Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.mem_range] at hk; simp [show k ≤ N by omega]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    exact Finset.sum_eq_zero fun p _ ↦ by simp [show ¬ k ≤ N by omega]

/-- `incrementFunctional` of `truncCoeff N a` equals `incrementFunctionalFin N a`. -/
theorem incrementFunctional_truncCoeff (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    (ζ : ℤ → Fin T → H) :
    incrementFunctional d s μ (truncCoeff N a) ζ = incrementFunctionalFin d s μ N a ζ := by
  rw [incrementFunctional_def, incrementFunctionalFin_def, tsum_eq_sum (s := Finset.range (N + 1))]
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [gmCoeffTransform_truncCoeff]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [gmCoeffTransform_truncCoeff, gmCoeffTransformFin_def, show N + 1 - k = 0 by omega]; simp

/-- `initFunctional` of `truncCoeff N a` equals `initFunctionalFin N a`. -/
theorem initFunctional_truncCoeff (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    (ζ : ℤ → Fin T → H) :
    initFunctional d s μ (truncCoeff N a) ζ = initFunctionalFin d s μ N a ζ :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [gmInitCoeff_truncCoeff]

/-- `targetFunctional` of `truncCoeff N a` equals `targetFunctionalFin N a`. -/
theorem targetFunctional_truncCoeff (d s μ : Fin r → ℕ) (N : ℕ) (a : ℕ → Fin T → ℂ)
    (ξ η : ℤ → Fin T → H) :
    targetFunctional d s μ (truncCoeff N a) ξ η = targetFunctionalFin d s μ N a ξ η := by
  rw [targetFunctional_def, targetFunctionalFin_def, incrementFunctional_truncCoeff,
    forecastFunctional_truncCoeff]

/-- Convolution inversion on `gmCoeffTransform`:
$\sum_{j=0}^{n(\gamma)} e_\gamma(j)\,(D^{\overline{\mu}}\mathbf{a})_{m+j,p} = a_p(m)$. -/
theorem gmCoeff_convolve_gmCoeffTransform {d s μ : Fin r → ℕ}
    (hpos : ∀ j : Fin r, 0 < μ j * s j) {a : ℕ → Fin T → ℂ}
    (hsum : ∀ l : ℕ, ∀ p : Fin T, Summable fun u : ℕ ↦ (gmInvCoeff d s μ u : ℂ) * a (l + u) p)
    (m : ℕ) (p : Fin T) :
    ∑ j ∈ Finset.range (gmLagDegree d s μ + 1),
        (gmCoeff d s μ j : ℂ) * gmCoeffTransform d s μ a (m + j) p = a m p := by
  let L := gmLagDegree d s μ
  have hterm : ∀ j ∈ Finset.range (L + 1),
      (gmCoeff d s μ j : ℂ) * gmCoeffTransform d s μ a (m + j) p =
        ∑' t : ℕ, if j ≤ t then
          (gmCoeff d s μ j : ℂ) * (gmInvCoeff d s μ (t - j) : ℂ) * a (m + t) p else 0 :=
    fun j _ ↦ by
      rw [gmCoeffTransform_def, ← tsum_mul_left]
      exact (tsum_eq_tsum_of_ne_zero_bij (i := fun u ↦ u.1 + j)
        (fun a b h ↦ Subtype.ext (by dsimp only at h; omega))
        (fun t ht ↦ by
          have hle : j ≤ t := by by_contra hlt; exact ht (by simp [hlt])
          refine ⟨⟨t - j, fun h0 ↦ ht ?_⟩, by dsimp only; omega⟩
          simp only [hle, ↓reduceIte, mul_assoc]
          simpa [show m + j + (t - j) = m + t by omega] using h0)
        (fun u ↦ by
          have hle : j ≤ u.1 + j := Nat.le_add_left j u.1
          simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
          rw [show m + (u.1 + j) = m + j + u.1 by omega, mul_assoc])).symm
  have hsum_t : ∀ j ∈ Finset.range (L + 1),
      Summable (fun t : ℕ ↦ if j ≤ t then
        (gmCoeff d s μ j : ℂ) * (gmInvCoeff d s μ (t - j) : ℂ) * a (m + t) p else 0) :=
    fun j _ ↦ by
      rw [← summable_nat_add_iff j]
      refine ((hsum (m + j) p).mul_left (gmCoeff d s μ j : ℂ)).congr fun u ↦ by
        simp only [Nat.le_add_left j u, ↓reduceIte, Nat.add_sub_cancel]
        rw [show m + (u + j) = m + j + u by omega, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum hsum_t]
  have hinner : ∀ t : ℕ, (∑ j ∈ Finset.range (L + 1), if j ≤ t then
        (gmCoeff d s μ j : ℂ) * (gmInvCoeff d s μ (t - j) : ℂ) * a (m + t) p else 0) =
      if t = 0 then a m p else 0 := fun t ↦ by
    have h1 : (∑ j ∈ Finset.range (L + 1), if j ≤ t then
        (gmCoeff d s μ j : ℂ) * (gmInvCoeff d s μ (t - j) : ℂ) * a (m + t) p else 0) =
        (∑ j ∈ Finset.range (t + 1),
          (gmCoeff d s μ j : ℂ) * (gmInvCoeff d s μ (t - j) : ℂ)) * a (m + t) p := by
      rw [Finset.sum_mul]
      have hmid : ∑ j ∈ Finset.range (L + 1),
          (if j ≤ t then (gmCoeff d s μ j : ℂ) * (gmInvCoeff d s μ (t - j) : ℂ) * a (m + t) p
            else 0) = ∑ j ∈ Finset.range (min L t + 1),
            (gmCoeff d s μ j : ℂ) * (gmInvCoeff d s μ (t - j) : ℂ) * a (m + t) p :=
        (Finset.sum_subset (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
          (fun j hj hnot ↦ by rw [Finset.mem_range] at hj hnot; simp [show ¬ j ≤ t by omega])).symm
          |>.trans (Finset.sum_congr rfl fun j hj ↦ by
            rw [Finset.mem_range] at hj; simp [show j ≤ t by omega])
      rw [hmid]
      exact Finset.sum_subset (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
        fun j hj hnot ↦ by
          rw [Finset.mem_range] at hj hnot; rw [gmCoeff_eq_zero_of_gt d s μ (by omega)]; simp
    rw [h1]
    have hconv := congrArg (Int.cast (R := ℂ)) (sum_gmCoeff_mul_gmInvCoeff (d := d) hpos t)
    simp only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ)), Int.cast_one,
      Int.cast_zero] at hconv
    rw [hconv]; by_cases ht : t = 0 <;> simp [ht]
  simp_rw [hinner]; rw [tsum_eq_single 0 (fun t ht ↦ by simp [ht])]; simp

/-- **Lemma 3.1 (`lema predst A`, algebraic increment split)**:
$B\chi\vec{\zeta} = A\vec{\zeta} + V\vec{\zeta}$ under summability of the lagged increment series.
-/
theorem incrementFunctional_eq_add {d s μ : Fin r → ℕ} (hpos : ∀ j : Fin r, 0 < μ j * s j)
    {a : ℕ → Fin T → ℂ} {ζ : ℤ → Fin T → H}
    (ha_tr : ∀ l : ℕ, ∀ p : Fin T, Summable fun u : ℕ ↦ (gmInvCoeff d s μ u : ℂ) * a (l + u) p)
    (hζ : ∀ j ≤ gmLagDegree d s μ, ∀ p : Fin T,
      Summable fun l : ℕ ↦ gmCoeffTransform d s μ a l p • ζ ((l : ℤ) - (j : ℤ)) p) :
    incrementFunctional d s μ a ζ = forecastFunctional a ζ + initFunctional d s μ a ζ := by
  let L := gmLagDegree d s μ
  have hsum_j : ∀ p : Fin T, ∀ j ∈ Finset.range (L + 1),
      Summable fun l : ℕ ↦
        (gmCoeff d s μ j : ℂ) • (gmCoeffTransform d s μ a l p • ζ ((l : ℤ) - (j : ℤ)) p) :=
    fun p j hj ↦ (hζ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) p).const_smul _
  have hsum_p : ∀ p : Fin T, Summable fun l : ℕ ↦
      gmCoeffTransform d s μ a l p • gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ζ (l : ℤ) p := fun p ↦
    (summable_sum (hsum_j p)).congr fun l ↦ by
      rw [gmVecIncrement_apply, gmIncrement_eq_sum_gmCoeff, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul, mul_comm]
  have hsplit_p : ∀ p : Fin T,
      (∑' l : ℕ, gmCoeffTransform d s μ a l p •
        gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ζ (l : ℤ) p) =
      (∑' m : ℕ, a m p • ζ (m : ℤ) p) +
        ∑ k ∈ Finset.Icc (-(L : ℤ)) (-1), gmInitCoeff d s μ a k p • ζ k p := fun p ↦ by
    have h1 : (∑' l : ℕ, gmCoeffTransform d s μ a l p •
        gmVecIncrement d s (fun j ↦ (μ j : ℤ)) ζ (l : ℤ) p) =
        ∑ j ∈ Finset.range (L + 1), ∑' l : ℕ,
          (gmCoeff d s μ j : ℂ) • (gmCoeffTransform d s μ a l p • ζ ((l : ℤ) - (j : ℤ)) p) := by
      rw [← Summable.tsum_finsetSum (hsum_j p)]
      exact tsum_congr fun l ↦ by
        rw [gmVecIncrement_apply, gmIncrement_eq_sum_gmCoeff, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul, mul_comm]
    rw [h1]
    have hsplit_j : ∀ j ∈ Finset.range (L + 1),
        (∑' l : ℕ, (gmCoeff d s μ j : ℂ) •
          (gmCoeffTransform d s μ a l p • ζ ((l : ℤ) - (j : ℤ)) p)) =
        (∑ l ∈ Finset.range j, (gmCoeff d s μ j : ℂ) •
          (gmCoeffTransform d s μ a l p • ζ ((l : ℤ) - (j : ℤ)) p)) +
        ∑' m : ℕ, (gmCoeff d s μ j : ℂ) •
          (gmCoeffTransform d s μ a (m + j) p • ζ (m : ℤ) p) := fun j hj ↦ by
      rw [← (hsum_j p j hj).sum_add_tsum_nat_add j]; congr 1
      exact tsum_congr fun m ↦ by rw [show ((m + j : ℕ) : ℤ) - (j : ℤ) = (m : ℤ) by omega]
    rw [Finset.sum_congr rfl hsplit_j, Finset.sum_add_distrib, add_comm]; congr 1
    · have hsum_m : ∀ j ∈ Finset.range (L + 1), Summable fun m : ℕ ↦
          (gmCoeff d s μ j : ℂ) • (gmCoeffTransform d s μ a (m + j) p • ζ (m : ℤ) p) :=
        fun j hj ↦ ((summable_nat_add_iff j).mpr (hsum_j p j hj)).congr fun m ↦ by
          rw [show ((m + j : ℕ) : ℤ) - (j : ℤ) = (m : ℤ) by omega]
      rw [← Summable.tsum_finsetSum hsum_m]
      exact tsum_congr fun m ↦ by
        simp_rw [smul_smul, ← Finset.sum_smul]
        rw [gmCoeff_convolve_gmCoeffTransform hpos ha_tr m p]
    · simp_rw [smul_smul]
      have hlhs := Finset.sum_sigma' (Finset.range (L + 1)) Finset.range
        (fun j l ↦ ((gmCoeff d s μ j : ℂ) * gmCoeffTransform d s μ a l p) •
          ζ ((l : ℤ) - (j : ℤ)) p)
      have hrhs : ∑ k ∈ Finset.Icc (-(L : ℤ)) (-1), gmInitCoeff d s μ a k p • ζ k p =
          ∑ x ∈ (Finset.Icc (-(L : ℤ)) (-1)).sigma
            (fun k ↦ Finset.range ((k + (L : ℤ)).toNat + 1)),
            ((gmCoeff d s μ ((x.2 : ℤ) - x.1).toNat : ℂ) *
              gmCoeffTransform d s μ a x.2 p) • ζ x.1 p := by
        simp_rw [gmInitCoeff_def, Finset.sum_smul]; rw [Finset.sum_sigma']
      rw [hlhs, hrhs]
      refine Finset.sum_bij (fun jl _ ↦ ⟨(jl.2 : ℤ) - (jl.1 : ℤ), jl.2⟩) ?_ ?_ ?_ ?_
      · intro jl hjl; rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hjl
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; dsimp only; omega
      · intro a₁ _ a₂ _ heq
        have h1 : (a₁.2 : ℤ) - (a₁.1 : ℤ) = (a₂.2 : ℤ) - (a₂.1 : ℤ) := congrArg Sigma.fst heq
        have h2 : a₁.2 = a₂.2 := by simpa using congrArg Sigma.snd heq
        exact Sigma.ext (by omega) (heq_of_eq h2)
      · intro y hy; rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy
        refine ⟨⟨((y.2 : ℤ) - y.1).toNat, y.2⟩, ?_, Sigma.ext (by dsimp only; omega)
          (heq_of_eq rfl)⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
      · intro jl _; rw [show ((jl.2 : ℤ) - ((jl.2 : ℤ) - (jl.1 : ℤ))).toNat = jl.1 by omega]
  have hsum_ap : ∀ p : Fin T, Summable fun m : ℕ ↦ a m p • ζ (m : ℤ) p := fun p ↦
    (summable_sum (fun j hj ↦ ((summable_nat_add_iff j).mpr (hsum_j p j hj)).congr fun m ↦ by
      rw [show ((m + j : ℕ) : ℤ) - (j : ℤ) = (m : ℤ) by omega, smul_smul])).congr fun m ↦ by
        rw [← Finset.sum_smul, gmCoeff_convolve_gmCoeffTransform hpos ha_tr m p]
  rw [incrementFunctional_def, forecastFunctional_def, initFunctional_def,
    Summable.tsum_finsetSum (fun p _ ↦ hsum_p p), Summable.tsum_finsetSum (fun p _ ↦ hsum_ap p)]
  simp_rw [hsplit_p, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]

/-- **Lemma 3.1 (`lema predst A`)**: $A\vec{\xi} = H\vec{\xi} - V(\vec{\xi}+\vec{\eta})$. -/
theorem forecastFunctional_eq_targetFunctional_sub_initFunctional {d s μ : Fin r → ℕ}
    (hpos : ∀ j : Fin r, 0 < μ j * s j) {a : ℕ → Fin T → ℂ} {ξ η : ℤ → Fin T → H}
    (ha_tr : ∀ l : ℕ, ∀ p : Fin T, Summable fun u : ℕ ↦ (gmInvCoeff d s μ u : ℂ) * a (l + u) p)
    (hξ_sum : Summable fun k : ℕ ↦ ∑ p : Fin T, a k p • ξ (k : ℤ) p)
    (hη_sum : Summable fun k : ℕ ↦ ∑ p : Fin T, a k p • η (k : ℤ) p)
    (hζ : ∀ j ≤ gmLagDegree d s μ, ∀ p : Fin T,
      Summable fun l : ℕ ↦ gmCoeffTransform d s μ a l p •
        (ξ ((l : ℤ) - (j : ℤ)) p + η ((l : ℤ) - (j : ℤ)) p)) :
    forecastFunctional a ξ =
      targetFunctional d s μ a ξ η - initFunctional d s μ a (fun m p ↦ ξ m p + η m p) := by
  have hadd : forecastFunctional a (fun m p ↦ ξ m p + η m p) =
      forecastFunctional a ξ + forecastFunctional a η := by
    rw [forecastFunctional_def, forecastFunctional_def, forecastFunctional_def,
      ← hξ_sum.tsum_add hη_sum]
    exact tsum_congr fun k ↦ by simp_rw [smul_add, Finset.sum_add_distrib]
  rw [targetFunctional_def, incrementFunctional_eq_add hpos ha_tr hζ, hadd]; abel

/-- **Corollary 3.1 (`nas predst A_N`, algebraic increment split)**:
$B_N\chi\vec{\zeta} = A_N\vec{\zeta} + V_N\vec{\zeta}$ for every sequence $\vec{\zeta}$. -/
theorem incrementFunctionalFin_eq_add {d s μ : Fin r → ℕ} (hpos : ∀ j : Fin r, 0 < μ j * s j)
    (N : ℕ) (a : ℕ → Fin T → ℂ) (ζ : ℤ → Fin T → H) :
    incrementFunctionalFin d s μ N a ζ =
      forecastFunctionalFin N a ζ + initFunctionalFin d s μ N a ζ := by
  rw [← incrementFunctional_truncCoeff, ← forecastFunctional_truncCoeff,
    ← initFunctional_truncCoeff]
  refine incrementFunctional_eq_add hpos (fun l p ↦ ?_) (fun j _ p ↦ ?_)
  · refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun u hu ↦ ?_
    rw [Finset.mem_range, not_lt] at hu; simp [show ¬ l + u ≤ N by omega]
  · refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun l hl ↦ ?_
    rw [Finset.mem_range, not_lt] at hl
    rw [gmCoeffTransform_truncCoeff, gmCoeffTransformFin_def, show N + 1 - l = 0 by omega]; simp

/-- **Corollary 3.1 (`nas predst A_N`)**: $A_N\vec{\xi} = H_N\vec{\xi} - V_N(\vec{\xi}+\vec{\eta})$.
-/
theorem forecastFunctionalFin_eq_targetFunctionalFin_sub_initFunctionalFin {d s μ : Fin r → ℕ}
    (hpos : ∀ j : Fin r, 0 < μ j * s j) (N : ℕ) (a : ℕ → Fin T → ℂ) (ξ η : ℤ → Fin T → H) :
    forecastFunctionalFin N a ξ =
      targetFunctionalFin d s μ N a ξ η -
        initFunctionalFin d s μ N a (fun m p ↦ ξ m p + η m p) := by
  have hadd : forecastFunctionalFin N a (fun m p ↦ ξ m p + η m p) =
      forecastFunctionalFin N a ξ + forecastFunctionalFin N a η := by
    simp_rw [forecastFunctionalFin_def, smul_add, Finset.sum_add_distrib]
  rw [targetFunctionalFin_def, incrementFunctionalFin_eq_add hpos N a, hadd]; abel

omit [InnerProductSpace ℂ H] in
/-- **Equivalence (`mainformula`)**: if $A = H - V$, then $A - (\widehat{H} - V) = H - \widehat{H}$.
-/
theorem forecast_error_eq_target_error {A_val H_val V_val H_hat : H}
    (hrep : A_val = H_val - V_val) : A_val - (H_hat - V_val) = H_val - H_hat := by rw [hrep]; abel

omit [InnerProductSpace ℂ H] in
/-- **MSE equivalence (`mainformula2`)**: $\|A - (\widehat{H} - V)\|^2 = \|H - \widehat{H}\|^2$. -/
theorem forecast_mse_eq_target_mse {A_val H_val V_val H_hat : H}
    (hrep : A_val = H_val - V_val) : ‖A_val - (H_hat - V_val)‖ ^ 2 = ‖H_val - H_hat‖ ^ 2 := by
  rw [forecast_error_eq_target_error hrep]

end FunctionalRepresentation

/-! ### Section 2: Matrix Commutator Identities and Spectral Positivity Bounds -/

section MatrixIdentities
variable {r T : ℕ}

/-- Matrix commutator identity $f (f + w g)^{-1} g = g (f + w g)^{-1} f$. -/
theorem matrix_mul_inv_comm (f g : Matrix (Fin T) (Fin T) ℂ) (w : ℂ)
    (hp : IsUnit (f + w • g).det) :
    f * (f + w • g)⁻¹ * g = g * (f + w • g)⁻¹ * f := by
  set p := f + w • g
  have h1 : f * p⁻¹ = 1 - w • (g * p⁻¹) := by
    have hmul := Matrix.mul_nonsing_inv p hp
    dsimp only [p] at hmul; rw [add_mul, Matrix.smul_mul] at hmul; exact eq_sub_of_add_eq hmul
  have h2 : p⁻¹ * f = 1 - w • (p⁻¹ * g) := by
    have hmul := Matrix.nonsing_inv_mul p hp
    dsimp only [p] at hmul; rw [mul_add, Matrix.mul_smul] at hmul; exact eq_sub_of_add_eq hmul
  calc f * p⁻¹ * g = (1 - w • (g * p⁻¹)) * g := by rw [h1]
    _ = g - w • (g * p⁻¹ * g) := by rw [sub_mul, one_mul, Matrix.smul_mul]
    _ = g * (1 - w • (p⁻¹ * g)) := by rw [mul_sub, mul_one, Matrix.mul_smul, Matrix.mul_assoc]
    _ = g * p⁻¹ * f := by rw [← h2, Matrix.mul_assoc]

/-- Weighted sandwich identity
$w (g p^{-1} f p^{-1} g) + f p^{-1} g p^{-1} f = f p^{-1} g$ for $p = f + w g$. -/
theorem matrix_weighted_sandwich_sum (f g : Matrix (Fin T) (Fin T) ℂ) (w : ℂ)
    (hp : IsUnit (f + w • g).det) :
    w • (g * (f + w • g)⁻¹ * f * (f + w • g)⁻¹ * g) +
        f * (f + w • g)⁻¹ * g * (f + w • g)⁻¹ * f =
      f * (f + w • g)⁻¹ * g := by
  set p := f + w • g
  calc w • (g * p⁻¹ * f * p⁻¹ * g) + f * p⁻¹ * g * p⁻¹ * f
      = f * p⁻¹ * g * p⁻¹ * (w • g) + f * p⁻¹ * g * p⁻¹ * f := by
        rw [(matrix_mul_inv_comm f g w hp).symm, Matrix.mul_smul]
    _ = f * p⁻¹ * g * p⁻¹ * p := by rw [← mul_add, add_comm (w • g) f]
    _ = f * p⁻¹ * g := by rw [Matrix.mul_assoc _ p⁻¹ p, Matrix.nonsing_inv_mul p hp, mul_one]

private lemma vec_mulVec_transpose_dot (M : Matrix (Fin T) (Fin T) ℂ) (u v : Fin T → ℂ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Conjugation of a transposed matrix-vector product $\overline{M^\top u} = M^* \overline{u}$. -/
lemma star_mulVec_transpose (M : Matrix (Fin T) (Fin T) ℂ) (u : Fin T → ℂ) :
    star (Mᵀ *ᵥ u) = Mᴴ *ᵥ star u := by
  ext i; simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul']

private lemma conjTranspose_nonsing_inv_of_isHermitian {p : Matrix (Fin T) (Fin T) ℂ}
    (hpH : p.IsHermitian) (hpU : IsUnit p.det) : p⁻¹ᴴ = p⁻¹ := by
  have h1 : p⁻¹ᴴ * p = 1 := by
    have := congrArg Matrix.conjTranspose (Matrix.mul_nonsing_inv p hpU)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hpH.eq] at this
  calc p⁻¹ᴴ = p⁻¹ᴴ * (p * p⁻¹) := by rw [Matrix.mul_nonsing_inv p hpU, mul_one]
    _ = (p⁻¹ᴴ * p) * p⁻¹ := by rw [Matrix.mul_assoc]
    _ = p⁻¹ := by rw [h1, one_mul]

/-- Pointwise quadratic-form MSE simplification underlying Theorem 3.1 (`pohybkaA`). -/
theorem matrix_mse_quad_identity {f g : Matrix (Fin T) (Fin T) ℂ}
    (hf : f.IsHermitian) (hg : g.IsHermitian) {w : ℝ} {χ : ℂ} (hχ : χ ≠ 0)
    (hp : IsUnit (f + (w : ℂ) • g).det) (A C : Fin T → ℂ) :
    let p := f + (w : ℂ) • g; let Aμ := star χ • A
    let u₁ := (g * p⁻¹)ᵀ *ᵥ Aμ + p⁻¹ᵀ *ᵥ C; let u₂ := (f * p⁻¹)ᵀ *ᵥ Aμ - (w : ℂ) • (p⁻¹ᵀ *ᵥ C)
    ((w : ℂ) / ((‖χ‖ ^ 2 : ℝ) : ℂ)) * (u₁ ⬝ᵥ (f *ᵥ star u₁)) +
        (1 / ((‖χ‖ ^ 2 : ℝ) : ℂ)) * (u₂ ⬝ᵥ (g *ᵥ star u₂)) =
      ((w : ℂ) / ((‖χ‖ ^ 2 : ℝ) : ℂ)) * (C ⬝ᵥ (p⁻¹ *ᵥ star C)) +
        A ⬝ᵥ ((f * p⁻¹ * g) *ᵥ star A) := by
  intro p Aμ u₁ u₂
  have hpH : p.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hf.eq, hg.eq]
    simp [p]
  have hpinvH : p⁻¹ᴴ = p⁻¹ := conjTranspose_nonsing_inv_of_isHermitian hpH hp
  have hquad : ∀ (M₁ M₂ Q : Matrix (Fin T) (Fin T) ℂ) (x y : Fin T → ℂ),
      (M₁ᵀ *ᵥ x) ⬝ᵥ (Q *ᵥ star (M₂ᵀ *ᵥ y)) = x ⬝ᵥ ((M₁ * Q * M₂ᴴ) *ᵥ star y) :=
    fun _ _ _ _ _ ↦ by
      rw [star_mulVec_transpose, vec_mulVec_transpose_dot, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
  have hquad1 : u₁ ⬝ᵥ (f *ᵥ star u₁) =
      Aμ ⬝ᵥ ((g * p⁻¹ * f * p⁻¹ * g) *ᵥ star Aμ) + Aμ ⬝ᵥ ((g * p⁻¹ * f * p⁻¹) *ᵥ star C) +
        C ⬝ᵥ ((p⁻¹ * f * p⁻¹ * g) *ᵥ star Aμ) + C ⬝ᵥ ((p⁻¹ * f * p⁻¹) *ᵥ star C) := by
    simp only [u₁, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    rw [hquad (g * p⁻¹) (g * p⁻¹) f, hquad (g * p⁻¹) p⁻¹ f, hquad p⁻¹ (g * p⁻¹) f,
      hquad p⁻¹ p⁻¹ f, Matrix.conjTranspose_mul, hpinvH, hg.eq]
    simp only [Matrix.mul_assoc]; ring
  have hquad2 : u₂ ⬝ᵥ (g *ᵥ star u₂) =
      Aμ ⬝ᵥ ((f * p⁻¹ * g * p⁻¹ * f) *ᵥ star Aμ) -
        (w : ℂ) * (Aμ ⬝ᵥ ((f * p⁻¹ * g * p⁻¹) *ᵥ star C)) -
        (w : ℂ) * (C ⬝ᵥ ((p⁻¹ * g * p⁻¹ * f) *ᵥ star Aμ)) +
        (w : ℂ) * (w : ℂ) * (C ⬝ᵥ ((p⁻¹ * g * p⁻¹) *ᵥ star C)) := by
    simp only [u₂, star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_sub,
      Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    rw [hquad (f * p⁻¹) (f * p⁻¹) g, hquad (f * p⁻¹) p⁻¹ g, hquad p⁻¹ (f * p⁻¹) g,
      hquad p⁻¹ p⁻¹ g, Matrix.conjTranspose_mul, hpinvH, hf.eq]
    simp only [Matrix.mul_assoc]; ring
  have hcomm := matrix_mul_inv_comm f g (w : ℂ) hp
  have hsand := matrix_weighted_sandwich_sum f g (w : ℂ) hp
  have hcross1 : Aμ ⬝ᵥ ((g * p⁻¹ * f * p⁻¹) *ᵥ star C) =
      Aμ ⬝ᵥ ((f * p⁻¹ * g * p⁻¹) *ᵥ star C) := by rw [hcomm]
  have hc2 : p⁻¹ * f * p⁻¹ * g = p⁻¹ * g * p⁻¹ * f := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc f p⁻¹ g, hcomm, Matrix.mul_assoc]
  have hcc : (w : ℂ) • (p⁻¹ * f * p⁻¹) + ((w : ℂ) * (w : ℂ)) • (p⁻¹ * g * p⁻¹) = (w : ℂ) • p⁻¹ :=
    calc (w : ℂ) • (p⁻¹ * f * p⁻¹) + ((w : ℂ) * (w : ℂ)) • (p⁻¹ * g * p⁻¹)
        = (w : ℂ) • (p⁻¹ * (f + (w : ℂ) • g) * p⁻¹) := by
          rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
      _ = (w : ℂ) • p⁻¹ := by rw [Matrix.nonsing_inv_mul p hp, one_mul]
  have hK : ((‖χ‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hχ))
  have hAμ : Aμ ⬝ᵥ ((f * p⁻¹ * g) *ᵥ star Aμ) =
      ((‖χ‖ ^ 2 : ℝ) : ℂ) * (A ⬝ᵥ ((f * p⁻¹ * g) *ᵥ star A)) := by
    simp only [Aμ, star_smul, star_star, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    rw [← mul_assoc, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcomb : (w : ℂ) * (Aμ ⬝ᵥ ((g * p⁻¹ * f * p⁻¹ * g) *ᵥ star Aμ)) +
      Aμ ⬝ᵥ ((f * p⁻¹ * g * p⁻¹ * f) *ᵥ star Aμ) = Aμ ⬝ᵥ ((f * p⁻¹ * g) *ᵥ star Aμ) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, ← dotProduct_add,
      ← Matrix.add_mulVec, hsand]
  have hcombC : (w : ℂ) * (C ⬝ᵥ ((p⁻¹ * f * p⁻¹) *ᵥ star C)) +
      (w : ℂ) * (w : ℂ) * (C ⬝ᵥ ((p⁻¹ * g * p⁻¹) *ᵥ star C)) =
      (w : ℂ) * (C ⬝ᵥ (p⁻¹ *ᵥ star C)) := by
    rw [← smul_eq_mul (w : ℂ), ← smul_eq_mul ((w : ℂ) * (w : ℂ)), ← dotProduct_smul,
      ← dotProduct_smul, ← Matrix.smul_mulVec, ← Matrix.smul_mulVec, ← dotProduct_add,
      ← Matrix.add_mulVec, hcc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hnum : (w : ℂ) * (u₁ ⬝ᵥ (f *ᵥ star u₁)) + u₂ ⬝ᵥ (g *ᵥ star u₂) =
      (w : ℂ) * (C ⬝ᵥ (p⁻¹ *ᵥ star C)) +
        ((‖χ‖ ^ 2 : ℝ) : ℂ) * (A ⬝ᵥ ((f * p⁻¹ * g) *ᵥ star A)) := by
    rw [hquad1, hquad2, hcross1, hc2, ← hAμ]; linear_combination hcomb + hcombC
  rw [div_mul_eq_mul_div, one_div, inv_mul_eq_div, ← add_div, hnum, add_div,
    mul_div_right_comm, mul_div_cancel_left₀ _ hK]

/-- Every entry of a positive semidefinite complex matrix has norm bounded by the real trace. -/
theorem posSemidef_entry_norm_le_trace_re {A : Matrix (Fin T) (Fin T) ℂ} (hA : A.PosSemidef)
    (i j : Fin T) : ‖A i j‖ ≤ (A.trace).re := by
  have hdiag : ∀ k : Fin T, 0 ≤ (A k k).re := fun k ↦ by
    have hq := hA.dotProduct_mulVec_nonneg (Pi.single k 1)
    rw [show star (Pi.single k (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single k 1) = A k k by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]] at hq
    exact (Complex.nonneg_iff.mp hq).1
  have hdiag_le : ∀ k : Fin T, (A k k).re ≤ (A.trace).re := fun k ↦ by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.single_le_sum (fun m _ ↦ hdiag m) (Finset.mem_univ k)
  have hcs : ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
    have hpol : ∀ t : ℝ, 0 ≤ t ^ 2 * (A i i).re - 2 * t * ‖A i j‖ ^ 2 +
        ‖A i j‖ ^ 2 * (A j j).re := fun t ↦ by
      let v : Fin T → ℂ := (t : ℂ) • Pi.single i 1 - star (A i j) • Pi.single j 1
      have hq := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1
      have h1 : ∀ a b : Fin T, star (Pi.single a (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single b 1) = A a b :=
        fun a b ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hji : A j i = star (A i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA.1.eq j) i).symm
      have hnsq : A i j * (starRingEnd ℂ) (A i j) = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hexp : star v ⬝ᵥ (A *ᵥ v) = ((t ^ 2 : ℝ) : ℂ) * A i i -
          ((2 * t * ‖A i j‖ ^ 2 : ℝ) : ℂ) + ((‖A i j‖ ^ 2 : ℝ) : ℂ) * A j j := by
        simp only [v, star_sub, star_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
          dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, hji,
          Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
        rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
        linear_combination -2 * (t : ℂ) * hnsq + A j j * hnsq
      rw [hexp, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.ofReal_re] at hq
      exact hq
    by_cases hii : (A i i).re = 0
    · have h0 : ‖A i j‖ ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < ‖A i j‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        have h1 := hpol ((A j j).re + 1); rw [hii, mul_zero, zero_sub] at h1; nlinarith [hdiag j]
      rw [h0, hii, zero_mul]
    · have hii_pos : 0 < (A i i).re := lt_of_le_of_ne (hdiag i) (Ne.symm hii)
      have hmin := hpol (‖A i j‖ ^ 2 / (A i i).re)
      rw [show (‖A i j‖ ^ 2 / (A i i).re) ^ 2 * (A i i).re -
          2 * (‖A i j‖ ^ 2 / (A i i).re) * ‖A i j‖ ^ 2 + ‖A i j‖ ^ 2 * (A j j).re =
          ‖A i j‖ ^ 2 * ((A i i).re * (A j j).re - ‖A i j‖ ^ 2) / (A i i).re by
        field_simp [hii_pos.ne']; ring] at hmin
      have hmul : 0 ≤ ‖A i j‖ ^ 2 * ((A i i).re * (A j j).re - ‖A i j‖ ^ 2) :=
        (div_nonneg_iff.mp hmin).elim (fun h ↦ h.1) fun h ↦ absurd h.2 (not_le.mpr hii_pos)
      by_cases h0 : A i j = 0
      · rw [h0, norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (hdiag i) (hdiag j)
      · linarith [nonneg_of_mul_nonneg_right hmul (sq_pos_of_pos (norm_pos_iff.mpr h0))]
  have hsq_le : ‖A i j‖ ^ 2 ≤ (A.trace).re ^ 2 := hcs.trans (by
    rw [sq]; exact mul_le_mul (hdiag_le i) (hdiag_le j) (hdiag j) ((hdiag i).trans (hdiag_le i)))
  nlinarith [norm_nonneg (A i j), (hdiag i).trans (hdiag_le i)]

/-- For $f, g \succeq 0$, $w \ge 0$, and $p = f + w g \succ 0$, the Schur-complement matrix
$f p^{-1} g$ is positive semidefinite with $\mathrm{Re}\,\mathrm{Tr}(f p^{-1} g) \le
\mathrm{Re}\,\mathrm{Tr}(g)$. -/
theorem posSemidef_mul_inv_mul {f g : Matrix (Fin T) (Fin T) ℂ} (hf : f.PosSemidef)
    (hg : g.PosSemidef) {w : ℝ} (hw : 0 ≤ w) (hp : (f + (w : ℂ) • g).PosDef) :
    (f * (f + (w : ℂ) • g)⁻¹ * g).PosSemidef ∧
      ((f * (f + (w : ℂ) • g)⁻¹ * g).trace).re ≤ (g.trace).re := by
  set p := f + (w : ℂ) • g
  have hpU : IsUnit p.det := hp.isUnit.map Matrix.detMonoidHom
  have hpinvH : p⁻¹ᴴ = p⁻¹ := conjTranspose_nonsing_inv_of_isHermitian hp.1 hpU
  have h1 : (g * p⁻¹ * f * p⁻¹ * g).PosSemidef := by
    rw [show g * p⁻¹ * f * p⁻¹ * g = (p⁻¹ * g)ᴴ * f * (p⁻¹ * g) by
      rw [Matrix.conjTranspose_mul, hpinvH, hg.1.eq]; simp only [Matrix.mul_assoc]]
    exact hf.conjTranspose_mul_mul_same (p⁻¹ * g)
  have h2 : (f * p⁻¹ * g * p⁻¹ * f).PosSemidef := by
    rw [show f * p⁻¹ * g * p⁻¹ * f = (p⁻¹ * f)ᴴ * g * (p⁻¹ * f) by
      rw [Matrix.conjTranspose_mul, hpinvH, hf.1.eq]; simp only [Matrix.mul_assoc]]
    exact hg.conjTranspose_mul_mul_same (p⁻¹ * f)
  have hpsd : (f * p⁻¹ * g).PosSemidef := by
    rw [← matrix_weighted_sandwich_sum f g (w : ℂ) hpU, Complex.coe_smul]
    exact (h1.smul hw).add h2
  have hdiff : (g - f * p⁻¹ * g).PosSemidef := by
    have hmul := Matrix.mul_nonsing_inv p hpU
    dsimp only [p] at hmul; rw [add_mul, Matrix.smul_mul] at hmul
    rw [show g - f * p⁻¹ * g = (w : ℂ) • (g * p⁻¹ * g) by
      rw [eq_sub_of_add_eq hmul, sub_mul, one_mul, Matrix.smul_mul, sub_sub_cancel],
      Complex.coe_smul]
    have hgpg : (g * p⁻¹ * g).PosSemidef := by
      rw [show g * p⁻¹ * g = (p⁻¹ * g)ᴴ * p * (p⁻¹ * g) by
        rw [Matrix.conjTranspose_mul, hpinvH, hg.1.eq, Matrix.mul_assoc g p⁻¹ p,
          Matrix.nonsing_inv_mul p hpU, mul_one, Matrix.mul_assoc]]
      exact hp.posSemidef.conjTranspose_mul_mul_same (p⁻¹ * g)
    exact hgpg.smul hw
  refine ⟨hpsd, ?_⟩
  have htr_nn : 0 ≤ ((g - f * p⁻¹ * g).trace).re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hq := hdiff.dotProduct_mulVec_nonneg (Pi.single i 1)
    rw [show star (Pi.single i (1 : ℂ)) ⬝ᵥ ((g - f * p⁻¹ * g) *ᵥ Pi.single i 1) =
      (g - f * p⁻¹ * g) i i by simp [dotProduct, Matrix.mulVec, Pi.single_apply]] at hq
    exact (Complex.nonneg_iff.mp hq).1
  rw [Matrix.trace_sub, Complex.sub_re] at htr_nn; linarith

/-- For positive GM orders and steps, $\chi_{\overline{\mu}}^{(d)}(e^{-i\lambda}) \neq 0$ a.e.
on $[-\pi, \pi]$. -/
theorem gmFreqChar_ne_zero_ae {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) :
    ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam ≠ 0 := by
  have hzero : {lam : ℝ | gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam = 0} ⊆
      ⋃ j : Fin r, ⋃ k : ℤ, {2 * Real.pi * (k : ℝ) / ((μ j * s j : ℕ) : ℝ)} := by
    intro lam hlam
    rw [Set.mem_ofPred_eq, gmFreqChar_def, Finset.prod_eq_zero_iff] at hlam
    obtain ⟨j, -, h0j⟩ := hlam
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0j)).symm
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.I_re, mul_zero, mul_one, zero_mul,
      Complex.intCast_re, Complex.intCast_im, add_zero, Complex.re_ofNat, Complex.im_ofNat] at him
    have hms_pos : (0 : ℝ) < ((μ j * s j : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (hμ j) ((isPosGMOrders_iff.mp hpos) j).2)
    refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨-k, Set.mem_singleton_iff.mpr ?_⟩⟩
    push_cast at him ⊢
    exact (eq_div_iff (by exact_mod_cast hms_pos.ne')).mpr (by linarith)
  exact ae_restrict_of_ae (compl_mem_ae_iff.mpr (((Set.countable_iUnion fun _ ↦
    Set.countable_iUnion fun _ ↦ Set.countable_singleton _).mono hzero).measure_zero volume))

end MatrixIdentities

/-! ### Section 3: Observation Subspace Projection and Spectral Characteristics -/

section ProjectionAndSpectralDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r T : ℕ}

/-- Observation subspace $H^{0-}(\xi^{(d)}_{\overline{\mu},\overline{s}} +
\eta^{(d)}_{\overline{\mu},\overline{s}})$ generated by observed noisy GM increments for
$k \le -1$. -/
noncomputable def obsSubspace (d s μ : Fin r → ℕ) (ξ η : ℤ → Fin T → H) : Submodule ℂ H :=
  closedPastSpanTimeSeries
    (gmVecIncrement d s (fun j ↦ (μ j : ℤ)) (fun m p ↦ ξ m p + η m p)) (-1)
/-- Definitional unfolding of `obsSubspace`. -/
lemma obsSubspace_def (d s μ : Fin r → ℕ) (ξ η : ℤ → Fin T → H) :
    obsSubspace d s μ ξ η =
      closedPastSpanTimeSeries
        (gmVecIncrement d s (fun j ↦ (μ j : ℤ)) (fun m p ↦ ξ m p + η m p)) (-1) := by rfl

/-- Completeness of `obsSubspace` inside a complete Hilbert space. -/
instance instCompleteSpaceObsSubspace [CompleteSpace H] (d s μ : Fin r → ℕ)
    (ξ η : ℤ → Fin T → H) : CompleteSpace (obsSubspace d s μ ξ η) :=
  obsSubspace_def d s μ ξ η ▸ instCompleteSpaceClosedPastSpanTimeSeries _ (-1)

/-- Optimal Hilbert-space projection $\widehat{H}\vec{\xi} = P_{H^{0-}}(H\vec{\xi})$. -/
noncomputable def optForecastTarget [CompleteSpace H] (d s μ : Fin r → ℕ)
    (ξ η : ℤ → Fin T → H) (H_target : H) : H :=
  (obsSubspace d s μ ξ η).starProjection H_target
/-- Definitional unfolding of `optForecastTarget`. -/
lemma optForecastTarget_def [CompleteSpace H] (d s μ : Fin r → ℕ) (ξ η : ℤ → Fin T → H)
    (H_target : H) :
    optForecastTarget d s μ ξ η H_target =
      (obsSubspace d s μ ξ η).starProjection H_target := by rfl

/-- Stage (iii), Condition 1: $\widehat{H}\vec{\xi} \in H^{0-}$. -/
theorem optForecastTarget_mem [CompleteSpace H] (d s μ : Fin r → ℕ) (ξ η : ℤ → Fin T → H)
    (H_target : H) : optForecastTarget d s μ ξ η H_target ∈ obsSubspace d s μ ξ η :=
  Submodule.starProjection_apply_mem _ _

/-- Stage (iii), Condition 2: $H\vec{\xi} - \widehat{H}\vec{\xi}$ is orthogonal to every observed
past GM increment at $k \le -1$. -/
theorem optForecastTarget_orth [CompleteSpace H] (d s μ : Fin r → ℕ) (ξ η : ℤ → Fin T → H)
    (H_target : H) {k : ℤ} (hk : k ≤ -1) (l : Fin T) :
    ⟪gmVecIncrement d s (fun j ↦ (μ j : ℤ)) (fun m p ↦ ξ m p + η m p) k l,
      H_target - optForecastTarget d s μ ξ η H_target⟫_ℂ = 0 := by
  have horth : H_target - optForecastTarget d s μ ξ η H_target ∈ (obsSubspace d s μ ξ η)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal H_target
  rw [obsSubspace_def] at horth
  exact (mem_orthogonal_closedPastSpanTimeSeries_iff _ (-1) _).mp horth k hk l

/-- **Hilbert-space projection optimality and uniqueness**: $\widehat{H}\vec{\xi}$ uniquely
minimizes $\|H_{\mathrm{target}} - y\|^2$ over $y \in H^{0-}$. -/
theorem optForecastTarget_unique_minimizer [CompleteSpace H] (d s μ : Fin r → ℕ)
    (ξ η : ℤ → Fin T → H) (H_target : H) :
    (∀ y ∈ obsSubspace d s μ ξ η,
      ‖H_target - optForecastTarget d s μ ξ η H_target‖ ^ 2 +
        ‖optForecastTarget d s μ ξ η H_target - y‖ ^ 2 = ‖H_target - y‖ ^ 2) ∧
    (∀ y ∈ obsSubspace d s μ ξ η,
      ‖H_target - optForecastTarget d s μ ξ η H_target‖ ^ 2 ≤ ‖H_target - y‖ ^ 2 ∧
      (‖H_target - optForecastTarget d s μ ξ η H_target‖ ^ 2 = ‖H_target - y‖ ^ 2 ↔
        y = optForecastTarget d s μ ξ η H_target)) ∧
    (∀ H_hat ∈ obsSubspace d s μ ξ η,
      (∀ k ≤ -1, ∀ l : Fin T,
        ⟪gmVecIncrement d s (fun j ↦ (μ j : ℤ)) (fun m p ↦ ξ m p + η m p) k l,
          H_target - H_hat⟫_ℂ = 0) →
      H_hat = optForecastTarget d s μ ξ η H_target) := by
  have hpyth : ∀ y ∈ obsSubspace d s μ ξ η,
      ‖H_target - optForecastTarget d s μ ξ η H_target‖ ^ 2 +
        ‖optForecastTarget d s μ ξ η H_target - y‖ ^ 2 = ‖H_target - y‖ ^ 2 := fun y hy ↦ by
    have hdiff : optForecastTarget d s μ ξ η H_target - y ∈ obsSubspace d s μ ξ η :=
      Submodule.sub_mem _ (optForecastTarget_mem d s μ ξ η H_target) hy
    have horth : ⟪H_target - optForecastTarget d s μ ξ η H_target,
        optForecastTarget d s μ ξ η H_target - y⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (Submodule.sub_starProjection_mem_orthogonal H_target _ hdiff)
    have hsum : (H_target - optForecastTarget d s μ ξ η H_target) +
        (optForecastTarget d s μ ξ η H_target - y) = H_target - y := by abel
    have hns := @norm_add_sq ℂ _ _ _ _ (H_target - optForecastTarget d s μ ξ η H_target)
      (optForecastTarget d s μ ξ η H_target - y)
    rw [hsum, horth, RCLike.zero_re] at hns; linarith
  refine ⟨hpyth, fun y hy ↦ ⟨by
      have hnn := sq_nonneg ‖optForecastTarget d s μ ξ η H_target - y‖; linarith [hpyth y hy],
    ⟨fun heq ↦ by
      have h0 : ‖optForecastTarget d s μ ξ η H_target - y‖ ^ 2 = 0 := by linarith [hpyth y hy]
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm, fun heq ↦ by rw [heq]⟩⟩,
    fun H_hat hmem horth ↦ ?_⟩
  have hmem_orth : H_target - H_hat ∈ (obsSubspace d s μ ξ η)ᗮ := by
    rw [obsSubspace_def]
    exact (mem_orthogonal_closedPastSpanTimeSeries_iff _ (-1) _).mpr fun k hk l ↦ horth k hk l
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
    fun v hv ↦ inner_eq_zero_symm.mp (hmem_orth v hv)).symm

/-- Unit-modulus identity $\|e^{i k \lambda}\| = 1$ for $k \in \mathbb{Z}$. -/
lemma norm_exp_I_int (k : ℤ) (lam : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (lam : ℂ) = (((k : ℝ) * lam : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Unit-modulus identity $\|e^{i k \lambda}\| = 1$ for $k \in \mathbb{N}$. -/
lemma norm_exp_I_nat (k : ℕ) (lam : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ))‖ = 1 := by
  simpa using norm_exp_I_int (k : ℤ) lam

/-- Unit-modulus identity $\|e^{-i \lambda k}\| = 1$ for $k \in \mathbb{Z}$. -/
lemma norm_exp_neg_I_int (k : ℤ) (lam : ℝ) :
    ‖Complex.exp (-Complex.I * (lam : ℂ) * (k : ℂ))‖ = 1 := by
  rw [show -Complex.I * (lam : ℂ) * (k : ℂ) = Complex.I * ((-k : ℤ) : ℂ) * (lam : ℂ) by
    push_cast; ring]; exact norm_exp_I_int (-k) lam

/-- Fourier orthogonality integral $\frac{1}{2\pi}\int_{-\pi}^{\pi} e^{i n \lambda}\,d\lambda =
\delta_{n,0}$. -/
lemma integral_exp_int_two_pi (n : ℤ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ lam in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * (lam : ℂ)) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [Complex.real_smul, show Real.pi - -Real.pi = 2 * Real.pi by ring]
    field_simp [Real.pi_ne_zero]
  · simp only [hn, ↓reduceIte]
    rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)),
      show Complex.I * (n : ℂ) * Real.pi = Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ) +
        (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div, mul_zero]

/-- Vector-valued analytic Fourier series $\vec{V}(e^{i\lambda}) = \sum_{k=0}^\infty \vec{v}(k)
e^{i k \lambda}$. -/
noncomputable def fourierSeriesVec (v : ℕ → Fin T → ℂ) (lam : ℝ) (p : Fin T) : ℂ :=
  ∑' k : ℕ, v k p * Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ))
/-- Definitional unfolding of `fourierSeriesVec`. -/
lemma fourierSeriesVec_def (v : ℕ → Fin T → ℂ) (lam : ℝ) (p : Fin T) :
    fourierSeriesVec v lam p =
      ∑' k : ℕ, v k p * Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ)) := by rfl
/-- Pointwise evaluation of `fourierSeriesVec`. -/
@[simp] lemma fourierSeriesVec_apply (v : ℕ → Fin T → ℂ) (lam : ℝ) (p : Fin T) :
    fourierSeriesVec v lam p =
      ∑' k : ℕ, v k p * Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ)) := by rfl

/-- Coordinatewise $\ell^1$ summability from vector $\ell^1$ summability. -/
lemma summable_norm_coord_of_summable_norm {v : ℕ → Fin T → ℂ}
    (hv : Summable fun k : ℕ ↦ ‖v k‖) (p : Fin T) : Summable fun k : ℕ ↦ ‖v k p‖ :=
  hv.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ norm_le_pi_norm (v k) p

/-- Every $\ell^1$ vector sequence has a continuous Fourier series `fourierSeriesVec`. -/
theorem continuous_fourierSeriesVec {v : ℕ → Fin T → ℂ} (hv : Summable fun k : ℕ ↦ ‖v k‖) :
    Continuous (fourierSeriesVec v) :=
  continuous_pi fun p ↦ continuous_tsum (by fun_prop) (summable_norm_coord_of_summable_norm hv p)
    fun k lam ↦ by rw [norm_mul, norm_exp_I_nat, mul_one]

/-- Uniform norm bound $\| \vec{V}(e^{i\lambda})_p \| \le \sum_{k=0}^\infty \| \vec{v}(k) \|$. -/
theorem norm_fourierSeriesVec_le {v : ℕ → Fin T → ℂ} (hv : Summable fun k : ℕ ↦ ‖v k‖)
    (lam : ℝ) (p : Fin T) : ‖fourierSeriesVec v lam p‖ ≤ ∑' k : ℕ, ‖v k‖ := by
  have h2 : Summable fun k : ℕ ↦ ‖v k p * Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ))‖ := by
    simpa only [norm_mul, norm_exp_I_nat, mul_one] using summable_norm_coord_of_summable_norm hv p
  exact (norm_tsum_le_tsum_norm h2).trans (h2.tsum_le_tsum (fun k ↦ by
    rw [norm_mul, norm_exp_I_nat, mul_one]; exact norm_le_pi_norm (v k) p) hv)

/-- Filtered-coefficient Fourier series identity
$\vec{A}_{\overline{\mu}}(e^{i\lambda}) = \overline{\chi_{\overline{\mu}}^{(d)}(e^{-i\lambda})}
\vec{A}(e^{i\lambda})$. -/
theorem fourierSeriesVec_gmFilteredCoeff (d s μ : Fin r → ℕ) {a : ℕ → Fin T → ℂ}
    (ha : Summable fun k : ℕ ↦ ‖a k‖) (lam : ℝ) :
    fourierSeriesVec (gmFilteredCoeff d s μ a) lam =
      star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam) • fourierSeriesVec a lam := by
  let L := gmLagDegree d s μ
  ext p; rw [fourierSeriesVec_apply, Pi.smul_apply, smul_eq_mul, fourierSeriesVec_apply,
    gmFreqChar_eq_sum, star_sum, Finset.sum_mul]
  have hcoord := summable_norm_coord_of_summable_norm ha p
  have hsum_j : ∀ j ∈ Finset.range (L + 1),
      Summable fun m : ℕ ↦ if j ≤ m then
        (gmCoeff d s μ j : ℂ) * a (m - j) p * Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ))
        else 0 := fun j _ ↦ by
    rw [← summable_nat_add_iff j]
    refine (hcoord.mul_left ‖(gmCoeff d s μ j : ℂ)‖).of_norm_bounded fun l ↦ by
      simp only [Nat.le_add_left j l, ↓reduceIte, Nat.add_sub_cancel, norm_mul, norm_exp_I_nat,
        mul_one, le_refl]
  have hterm : ∀ j ∈ Finset.range (L + 1),
      star ((gmCoeff d s μ j : ℂ) * Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ))) *
          (∑' l : ℕ, a l p * Complex.exp (Complex.I * (l : ℂ) * (lam : ℂ))) =
        ∑' m : ℕ, if j ≤ m then
          (gmCoeff d s μ j : ℂ) * a (m - j) p * Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ))
          else 0 := fun j _ ↦ by
    rw [← tsum_mul_left, star_mul', RCLike.star_def, map_intCast, ← Complex.exp_conj]
    rw [show Complex.exp ((starRingEnd ℂ) (-Complex.I * (lam : ℂ) * (j : ℂ))) =
        Complex.exp (Complex.I * (j : ℂ) * (lam : ℂ)) by congr 1; simp [Complex.conj_I]; ring]
    exact (tsum_eq_tsum_of_ne_zero_bij (i := fun l ↦ l.1 + j)
      (fun a b h ↦ Subtype.ext (by dsimp only at h; omega))
      (fun m hm ↦ by
        have hle : j ≤ m := by by_contra hlt; exact hm (by simp [hlt])
        refine ⟨⟨m - j, fun h0 ↦ hm ?_⟩, by dsimp only; omega⟩
        simp only [hle, ↓reduceIte]
        have he : Complex.exp (Complex.I * (j : ℂ) * (lam : ℂ)) *
            Complex.exp (Complex.I * ((m - j : ℕ) : ℂ) * (lam : ℂ)) =
            Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          have hcast : ((m - j : ℕ) : ℂ) + (j : ℂ) = (m : ℂ) := by
            exact_mod_cast Nat.sub_add_cancel hle
          linear_combination Complex.I * (lam : ℂ) * hcast
        rw [← he]; linear_combination h0)
      (fun l ↦ by
        simp only [Nat.le_add_left j l.1, ↓reduceIte, Nat.add_sub_cancel,
          show Complex.exp (Complex.I * ((l.1 + j : ℕ) : ℂ) * (lam : ℂ)) =
            Complex.exp (Complex.I * (j : ℂ) * (lam : ℂ)) *
              Complex.exp (Complex.I * (l.1 : ℂ) * (lam : ℂ)) by
            rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring)).symm
  rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum hsum_j]
  refine tsum_congr fun m ↦ ?_
  rw [gmFilteredCoeff_eq_sum_range, Finset.sum_mul]
  have h1 : ∑ l ∈ Finset.range (m + 1),
      (gmCoeff d s μ (m - l) : ℂ) * a l p * Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) =
      ∑ j ∈ Finset.range (m + 1),
        (gmCoeff d s μ j : ℂ) * a (m - j) p * Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) :=
    Finset.sum_bij (fun l _ ↦ m - l) (fun l hl ↦ by rw [Finset.mem_range] at hl ⊢; omega)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_range] at hl₁ hl₂; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; exact ⟨m - j, Finset.mem_range.mpr (by omega),
        by omega⟩)
      (fun l hl ↦ by rw [Finset.mem_range] at hl; rw [show m - (m - l) = l by omega])
  rw [h1]
  have hmid : ∑ j ∈ Finset.range (L + 1), (if j ≤ m then
        (gmCoeff d s μ j : ℂ) * a (m - j) p * Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ))
        else 0) = ∑ j ∈ Finset.range (min L m + 1),
        (gmCoeff d s μ j : ℂ) * a (m - j) p * Complex.exp (Complex.I * (m : ℂ) * (lam : ℂ)) :=
    (Finset.sum_subset (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
      (fun j hj hnot ↦ by
        rw [Finset.mem_range] at hj hnot; simp [show ¬ j ≤ m by omega])).symm.trans
      (Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.mem_range] at hj; simp [show j ≤ m by omega])
  rw [hmid]
  exact (Finset.sum_subset (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
    fun j hj hnot ↦ by
      rw [Finset.mem_range] at hj hnot; rw [gmCoeff_eq_zero_of_gt d s μ (by omega)]; simp).symm

/-- Spectral-domain mean-square error functional $\Delta(f, g; h)$ corresponding to
$\mathbb{E}|H\vec{\xi} - \widehat{H}\vec{\xi}|^2$. -/
noncomputable def spectralMSE (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ) : ℝ :=
  let u_f : ℝ → Fin T → ℂ := fun lam ↦
    gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam - h lam
  let u_g : ℝ → Fin T → ℂ := fun lam ↦ gmBeta d s lam • u_f lam - fourierSeriesVec a lam
  (spectralSesq f u_f u_f + spectralSesq g u_g u_g).re
/-- Definitional unfolding of `spectralMSE`. -/
lemma spectralMSE_def (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (a : ℕ → Fin T → ℂ) (h : ℝ → Fin T → ℂ) :
    spectralMSE d s μ f g a h =
      (spectralSesq f
          (fun lam ↦ gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam - h lam)
          (fun lam ↦ gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam - h lam) +
        spectralSesq g
          (fun lam ↦ gmBeta d s lam •
            (gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam - h lam) -
            fourierSeriesVec a lam)
          (fun lam ↦ gmBeta d s lam •
            (gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam - h lam) -
            fourierSeriesVec a lam)).re := by rfl

/-- Optimal spectral characteristic $\vec{h}_{\overline{\mu}}(\lambda)$ of Theorem 3.1
(`spectr A_e_d`). -/
noncomputable def optSpectralChar (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (a c : ℕ → Fin T → ℂ) (lam : ℝ) : Fin T → ℂ :=
  gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
    (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
      ((g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ *ᵥ
          fourierSeriesVec (gmFilteredCoeff d s μ a) lam +
        (combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam)
/-- Definitional unfolding of `optSpectralChar`. -/
lemma optSpectralChar_def (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (a c : ℕ → Fin T → ℂ) (lam : ℝ) :
    optSpectralChar d s μ f g a c lam =
      gmRatio d s μ lam • fourierSeriesVec (gmCoeffTransform d s μ a) lam -
        (star (gmBeta d s lam) / star (gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam)) •
          ((g lam * (combinedSpectralDensity d s f g lam)⁻¹)ᵀ *ᵥ
              fourierSeriesVec (gmFilteredCoeff d s μ a) lam +
            (combinedSpectralDensity d s f g lam)⁻¹ᵀ *ᵥ fourierSeriesVec c lam) := by rfl

/-- Linear operator equation $D^{\overline{\mu}}\mathbf{a} - \mathbf{T}_{\overline{\mu}}
\mathbf{a}_{\overline{\mu}} = \mathbf{P}_{\overline{\mu}}\mathbf{c}_{\overline{\mu}}$
(`linear equations1`). -/
def IsSpectralOperatorSolution (d s μ : Fin r → ℕ) (f g : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (a c : ℕ → Fin T → ℂ) : Prop :=
  ∀ j : ℕ, gmCoeffTransform d s μ a j -
      ∑' m : ℕ, fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ gmFilteredCoeff d s μ a m =
    ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k
/-- Unfolding characterization of `IsSpectralOperatorSolution`. -/
@[simp] lemma isSpectralOperatorSolution_iff {d s μ : Fin r → ℕ}
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ} {a c : ℕ → Fin T → ℂ} :
    IsSpectralOperatorSolution d s μ f g a c ↔
      ∀ j : ℕ, gmCoeffTransform d s μ a j -
          ∑' m : ℕ, fourierT d s (fun i ↦ (μ i : ℤ)) f g j m *ᵥ gmFilteredCoeff d s μ a m =
        ∑' k : ℕ, fourierP d s (fun i ↦ (μ i : ℤ)) f g j k *ᵥ c k := by rfl

end ProjectionAndSpectralDefs

/-! ### Section 4: Spectral Integrability and Block-Toeplitz Fourier Operator Lemmas -/

section SpectralIntegrabilityAndFourierOps
variable {r T : ℕ}

private lemma aestronglyMeasurable_matrix_det {M : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {ν : Measure ℝ} (hM : ∀ a b : Fin T, AEStronglyMeasurable (fun lam ↦ M lam a b) ν) :
    AEStronglyMeasurable (fun lam ↦ (M lam).det) ν := by
  simp_rw [Matrix.det_apply']
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ _ ↦
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ hM (σ i) i).const_mul _

/-- Entrywise `AEStronglyMeasurable` for the inverse of an entrywise `AEStronglyMeasurable` matrix
function. -/
lemma aestronglyMeasurable_matrix_inv {M : ℝ → Matrix (Fin T) (Fin T) ℂ}
    {ν : Measure ℝ} (hM : ∀ a b : Fin T, AEStronglyMeasurable (fun lam ↦ M lam a b) ν)
    (a b : Fin T) : AEStronglyMeasurable (fun lam ↦ (M lam)⁻¹ a b) ν := by
  have hdet : AEStronglyMeasurable (fun lam ↦ (M lam).det) ν :=
    aestronglyMeasurable_matrix_det hM
  have hadj : AEStronglyMeasurable (fun lam ↦ (M lam).adjugate a b) ν := by
    simp_rw [Matrix.adjugate_apply]
    refine aestronglyMeasurable_matrix_det fun p q ↦ ?_
    by_cases hp : p = b
    · subst hp; simp only [Matrix.updateRow_self]; exact aestronglyMeasurable_const
    · simp only [Matrix.updateRow_ne hp]; exact hM p q
  have hinv_eq : (fun lam ↦ (M lam)⁻¹ a b) = fun lam ↦ (M lam).det⁻¹ * (M lam).adjugate a b := by
    ext lam; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (measurable_inv.comp_aemeasurable hdet.aemeasurable).aestronglyMeasurable.mul hadj

/-- Entrywise `AEStronglyMeasurable` of a signal spectral density $f$ from weighted integrability
with respect to `gmSpectralWeight`. -/
lemma aestronglyMeasurable_of_gmWeight_int {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume) (a b : Fin T) :
    AEStronglyMeasurable (fun lam ↦ f lam a b) (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
  have hwt_m : Measurable (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ)⁻¹) := by
    simp_rw [gmSpectralWeight_def]
    exact measurable_inv.comp (Complex.continuous_ofReal.measurable.comp
      (((continuous_gmFreqChar d s _).norm.pow 2).measurable.div
        ((continuous_gmBeta d s).norm.pow 2).measurable))
  refine (hwt_m.aestronglyMeasurable.mul (hf a b).aestronglyMeasurable).congr ?_
  filter_upwards [gmBeta_ne_zero_ae d s, gmFreqChar_ne_zero_ae hpos hμ] with lam hβ hχ
  have hw : ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) ≠ 0 := by
    rw [gmSpectralWeight_def]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hχ))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)))
  exact inv_mul_cancel_left₀ hw (f lam a b)

/-- Entrywise `AEStronglyMeasurable` of the inverse combined spectral density $p(\lambda)^{-1}$. -/
lemma aestronglyMeasurable_combined_inv {d s μ : Fin r → ℕ} (hpos : IsPosGMOrders d s)
    (hμ : ∀ j : Fin r, 0 < μ j) {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf : ∀ a b : Fin T, IntegrableOn (fun lam ↦
      ((gmSpectralWeight d s (fun j ↦ (μ j : ℤ)) lam : ℝ) : ℂ) * f lam a b)
      (Set.Icc (-Real.pi) Real.pi) volume)
    (hg : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (a b : Fin T) :
    AEStronglyMeasurable (fun lam ↦ (combinedSpectralDensity d s f g lam)⁻¹ a b)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
  refine aestronglyMeasurable_matrix_inv (fun i j ↦ ?_) a b
  simp_rw [combinedSpectralDensity_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hβ_c : Continuous fun lam ↦ ((‖gmBeta d s lam‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_gmBeta d s).norm.pow 2)
  exact (aestronglyMeasurable_of_gmWeight_int hpos hμ hf i j).add
    (hβ_c.aestronglyMeasurable.mul (hg i j).aestronglyMeasurable)

/-- Integrability of $e^{-i\lambda j} (M(\lambda)^\top \vec{V}(e^{i\lambda}))_p$ on
$[-\pi, \pi]$. -/
lemma integrableOn_exp_mulVec {M : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hM : ∀ a b : Fin T, IntegrableOn (fun lam ↦ M lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    {v : ℕ → Fin T → ℂ} (hv : Summable fun k : ℕ ↦ ‖v k‖) (j : ℕ) (p : Fin T) :
    IntegrableOn (fun lam : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
      ((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p) (Set.Icc (-Real.pi) Real.pi) volume := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  refine integrable_finsetSum Finset.univ fun q _ ↦ ?_
  have hcont : Continuous fun lam : ℝ ↦
      Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) * fourierSeriesVec v lam q :=
    (by fun_prop : Continuous fun lam : ℝ ↦
      Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ))).mul
      ((continuous_apply q).comp (continuous_fourierSeriesVec hv))
  refine ((hM q p).bdd_mul (c := ∑' k : ℕ, ‖v k‖) hcont.aestronglyMeasurable
    (Eventually.of_forall fun lam ↦ ?_)).congr (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [norm_mul, show -Complex.I * (lam : ℂ) * (j : ℂ) =
    -Complex.I * (lam : ℂ) * (((j : ℤ) : ℤ) : ℂ) by simp, norm_exp_neg_I_int, one_mul]
  exact norm_fourierSeriesVec_le hv lam q

/-- Integrability of the spectral quadratic form
$\vec{V}(e^{i\lambda})^\top M(\lambda) \overline{\vec{V}(e^{i\lambda})}$ on $[-\pi, \pi]$. -/
lemma integrableOn_fourier_quad {M : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hM : ∀ a b : Fin T, IntegrableOn (fun lam ↦ M lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    {v : ℕ → Fin T → ℂ} (hv : Summable fun k : ℕ ↦ ‖v k‖) :
    IntegrableOn (fun lam ↦ fourierSeriesVec v lam ⬝ᵥ (M lam *ᵥ star (fourierSeriesVec v lam)))
      (Set.Icc (-Real.pi) Real.pi) volume := by
  have heq : (fun lam ↦ fourierSeriesVec v lam ⬝ᵥ (M lam *ᵥ star (fourierSeriesVec v lam))) =
      fun lam ↦ ∑ a : Fin T, ∑ b : Fin T,
        fourierSeriesVec v lam a * star (fourierSeriesVec v lam b) * M lam a b := by
    ext lam; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]; refine integrable_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ (hM a b).bdd_mul (c := (∑' k, ‖v k‖) ^ 2)
      (((continuous_apply a).comp (continuous_fourierSeriesVec hv)).mul
        (continuous_star.comp ((continuous_apply b).comp
          (continuous_fourierSeriesVec hv)))).aestronglyMeasurable
      (Eventually.of_forall fun lam ↦ by
        rw [norm_mul, norm_star, sq]
        exact mul_le_mul (norm_fourierSeriesVec_le hv lam a) (norm_fourierSeriesVec_le hv lam b)
          (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _))

/-- Action of a block-Toeplitz Fourier matrix operator on an $\ell^1$ sequence in the frequency
domain. -/
lemma tsum_matrixFourierCoeff_mulVec {M : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hM : ∀ p q : Fin T, IntegrableOn (fun lam ↦ M lam p q) (Set.Icc (-Real.pi) Real.pi) volume)
    {v : ℕ → Fin T → ℂ} (hv : Summable fun k : ℕ ↦ ‖v k‖) (j : ℕ) (p : Fin T) :
    (∑' k : ℕ, matrixFourierCoeff (fun lam ↦ (M lam)ᵀ) j k *ᵥ v k) p =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
          ((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hM_ioc : ∀ a b : Fin T, Integrable (fun lam ↦ M lam a b)
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun a b ↦ by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hM a b
  have hexp_n : ∀ (k : ℕ) (lam : ℝ),
      ‖Complex.exp (-Complex.I * (lam : ℂ) * ((j : ℂ) - (k : ℂ)))‖ = 1 := fun k lam ↦ by
    rw [show -Complex.I * (lam : ℂ) * ((j : ℂ) - (k : ℂ)) =
      -Complex.I * (lam : ℂ) * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) by push_cast; ring]
    exact norm_exp_neg_I_int ((j : ℤ) - (k : ℤ)) lam
  have hsum_iq : ∀ i q : Fin T, Summable fun k : ℕ ↦
      matrixFourierCoeff (fun lam ↦ (M lam)ᵀ) j k i q * v k q := fun i q ↦ by
    let C := (2 * Real.pi)⁻¹ * ∫ lam in Set.Ioc (-Real.pi) Real.pi, ‖M lam q i‖
    refine ((summable_norm_coord_of_summable_norm hv q).mul_left C).of_norm_bounded fun k ↦ ?_
    rw [matrixFourierCoeff_apply]
    simp_rw [Matrix.transpose_apply]
    rw [intervalIntegral.integral_of_le hpi, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hi : ‖∫ lam in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (-Complex.I * (lam : ℂ) * ((j : ℂ) - (k : ℂ))) * M lam q i‖ ≤
        ∫ lam in Set.Ioc (-Real.pi) Real.pi, ‖M lam q i‖ :=
      (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun lam ↦
        by dsimp only; rw [norm_mul, hexp_n, one_mul]))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (norm_nonneg _)
  have hsum_all : Summable fun k : ℕ ↦ matrixFourierCoeff (fun lam ↦ (M lam)ᵀ) j k *ᵥ v k := by
    refine Pi.summable.mpr fun i ↦ ?_
    simp_rw [Matrix.mulVec, dotProduct]
    exact summable_sum fun q _ ↦ hsum_iq i q
  rw [show (∑' k : ℕ, matrixFourierCoeff (fun lam ↦ (M lam)ᵀ) j k *ᵥ v k) p =
      ∑' k : ℕ, (matrixFourierCoeff (fun lam ↦ (M lam)ᵀ) j k *ᵥ v k) p from
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin T ↦ ℂ) p).map_tsum hsum_all]
  simp_rw [Matrix.mulVec, dotProduct]
  rw [Summable.tsum_finsetSum (fun q _ ↦ hsum_iq p q), intervalIntegral.integral_of_le hpi]
  have hsum_k : ∀ q : Fin T,
      ∑' k : ℕ, matrixFourierCoeff (fun lam ↦ (M lam)ᵀ) j k p q * v k q =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) * M lam q p *
          fourierSeriesVec v lam q := fun q ↦ by
    simp_rw [matrixFourierCoeff_apply, Matrix.transpose_apply, intervalIntegral.integral_of_le hpi,
      mul_assoc ((2 * Real.pi : ℝ) : ℂ)⁻¹, ← integral_mul_const]
    rw [tsum_mul_left]; congr 1
    have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable
        (fun lam : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * ((j : ℂ) - (k : ℂ))) *
          M lam q p * v k q) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun k ↦
      ((Continuous.aestronglyMeasurable (show Continuous fun lam : ℝ ↦
        Complex.exp (-Complex.I * (lam : ℂ) * ((j : ℂ) - (k : ℂ))) by fun_prop)).mul
        (hM_ioc q p).aestronglyMeasurable).mul_const (v k q)
    rw [← MeasureTheory.integral_tsum hmeas_k]
    · refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
      dsimp only
      rw [fourierSeriesVec_apply, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by
        rw [show Complex.exp (-Complex.I * (lam : ℂ) * ((j : ℂ) - (k : ℂ))) =
          Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
            Complex.exp (Complex.I * (k : ℂ) * (lam : ℂ)) by
          rw [← Complex.exp_add]; congr 1; ring]; ring
    · have hbd : ∑' k : ℕ, ∫⁻ lam in Set.Ioc (-Real.pi) Real.pi,
          ‖Complex.exp (-Complex.I * (lam : ℂ) * ((j : ℂ) - (k : ℂ))) * M lam q p * v k q‖ₑ =
          (∑' k : ℕ, ENNReal.ofReal ‖v k q‖) *
            ∫⁻ lam in Set.Ioc (-Real.pi) Real.pi, ‖M lam q p‖ₑ := by
        rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun k ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr fun lam ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul, hexp_n, one_mul,
          ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
      rw [hbd, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        (summable_norm_coord_of_summable_norm hv q)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM_ioc q p).2.ne
  rw [Finset.sum_congr rfl fun q _ ↦ hsum_k q, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun q _ ↦ by
      have hcont : Continuous fun lam : ℝ ↦
          Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) * fourierSeriesVec v lam q :=
        (by fun_prop : Continuous fun lam : ℝ ↦
          Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ))).mul
          ((continuous_apply q).comp (continuous_fourierSeriesVec hv))
      exact ((hM_ioc q p).bdd_mul (c := ∑' k : ℕ, ‖v k‖) hcont.aestronglyMeasurable
        (Eventually.of_forall fun lam ↦ by
          rw [norm_mul, show -Complex.I * (lam : ℂ) * (j : ℂ) =
            -Complex.I * (lam : ℂ) * (((j : ℤ) : ℤ) : ℂ) by simp, norm_exp_neg_I_int, one_mul]
          exact norm_fourierSeriesVec_le hv lam q)).congr (Eventually.of_forall fun _ ↦ by
            dsimp only; ring)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
  simp only [Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fourier inversion recovery of the $j$-th coefficient of `fourierSeriesVec`. -/
lemma fourierSeriesVec_coeff_eq {v : ℕ → Fin T → ℂ} (hv : Summable fun k : ℕ ↦ ‖v k‖)
    (j : ℕ) (p : Fin T) :
    v j p = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) * fourierSeriesVec v lam p := by
  have hf := tsum_matrixFourierCoeff_mulVec (M := fun _ ↦ (1 : Matrix (Fin T) (Fin T) ℂ))
    (fun _ _ ↦ integrableOn_const (by simp)) hv j p
  have hcoeff : ∀ m : ℕ, matrixFourierCoeff (fun _ ↦ (1 : Matrix (Fin T) (Fin T) ℂ)ᵀ) j m =
      if m = j then 1 else 0 := fun m ↦ by
    ext a b; rw [matrixFourierCoeff_apply, Matrix.transpose_one]
    by_cases hab : a = b
    · subst hab; simp only [Matrix.one_apply_eq, mul_one]
      have heq : ∀ ω : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * ((j : ℂ) - (m : ℂ))) =
          Complex.exp (Complex.I * (((m : ℤ) - (j : ℤ) : ℤ) : ℂ) * (ω : ℂ)) := fun ω ↦ by
        congr 1; push_cast; ring
      simp_rw [heq]; rw [integral_exp_int_two_pi ((m : ℤ) - (j : ℤ))]
      by_cases hmj : m = j
      · subst hmj; simp
      · simp [hmj, show (m : ℤ) - (j : ℤ) ≠ 0 by omega]
    · by_cases hmj : m = j <;> simp [hmj, Matrix.one_apply_ne hab]
  simp_rw [hcoeff, Matrix.transpose_one, Matrix.one_mulVec] at hf
  rw [tsum_eq_single j (fun m hm ↦ by simp [hm])] at hf
  simpa only [↓reduceIte, Matrix.one_mulVec] using hf

/-- Parseval-type quadratic form identity for block-Toeplitz Fourier matrix operators. -/
lemma tsum_matrixFourierCoeff_quad {M : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hM : ∀ p q : Fin T, IntegrableOn (fun lam ↦ M lam p q) (Set.Icc (-Real.pi) Real.pi) volume)
    {v : ℕ → Fin T → ℂ} (hv : Summable fun k : ℕ ↦ ‖v k‖) :
    ∑' j : ℕ, (∑' k : ℕ, matrixFourierCoeff (fun lam ↦ (M lam)ᵀ) j k *ᵥ v k) ⬝ᵥ star (v j) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        fourierSeriesVec v lam ⬝ᵥ (M lam *ᵥ star (fourierSeriesVec v lam)) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hMV_int : ∀ p : Fin T, Integrable (fun lam ↦ ((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p)
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun p ↦ by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simpa only [IntegrableOn, Nat.cast_zero, mul_zero, Complex.exp_zero, one_mul] using
      integrableOn_exp_mulVec hM hv 0 p
  have hnorm_neg : ∀ (j : ℕ) (lam : ℝ),
      ‖Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ))‖ = 1 := fun j lam ↦ by
    rw [show -Complex.I * (lam : ℂ) * (j : ℂ) = -Complex.I * (lam : ℂ) * (((j : ℤ) : ℤ) : ℂ) by
      simp]; exact norm_exp_neg_I_int (j : ℤ) lam
  have hsum_j : ∀ p : Fin T, Summable fun j : ℕ ↦
      (∑' k : ℕ, matrixFourierCoeff (fun lam ↦ (M lam)ᵀ) j k *ᵥ v k) p * star (v j p) := fun p ↦ by
    let C := (2 * Real.pi)⁻¹ * ∫ lam in Set.Ioc (-Real.pi) Real.pi,
      ‖((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p‖
    refine ((summable_norm_coord_of_summable_norm hv p).mul_left C).of_norm_bounded fun j ↦ ?_
    rw [tsum_matrixFourierCoeff_mulVec hM hv j p, intervalIntegral.integral_of_le hpi, norm_mul,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_star]
    have hi : ‖∫ lam in Set.Ioc (-Real.pi) Real.pi,
        Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
          ((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p‖ ≤
        ∫ lam in Set.Ioc (-Real.pi) Real.pi, ‖((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p‖ :=
      (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun lam ↦
        by dsimp only; rw [norm_mul, hnorm_neg, one_mul]))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (norm_nonneg _)
  simp_rw [dotProduct, Pi.star_apply]
  rw [Summable.tsum_finsetSum (fun p _ ↦ hsum_j p), intervalIntegral.integral_of_le hpi]
  have hpart : ∀ p : Fin T,
      ∑' j : ℕ, (∑' k : ℕ, matrixFourierCoeff (fun lam ↦ (M lam)ᵀ) j k *ᵥ v k) p * star (v j p) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ lam in Set.Ioc (-Real.pi) Real.pi,
        ((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p * star (fourierSeriesVec v lam p) := fun p ↦ by
    simp_rw [tsum_matrixFourierCoeff_mulVec hM hv _ p, intervalIntegral.integral_of_le hpi,
      mul_assoc ((2 * Real.pi : ℝ) : ℂ)⁻¹, ← integral_mul_const]
    rw [tsum_mul_left]; congr 1
    have hmeas_j : ∀ j : ℕ, AEStronglyMeasurable
        (fun lam : ℝ ↦ Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
          ((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p * star (v j p))
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun j ↦
      ((Continuous.aestronglyMeasurable (show Continuous fun lam : ℝ ↦
        Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) by fun_prop)).mul
        (hMV_int p).aestronglyMeasurable).mul_const (star (v j p))
    rw [← MeasureTheory.integral_tsum hmeas_j]
    · refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
      dsimp only
      rw [fourierSeriesVec_apply, RCLike.star_def, Complex.conj_tsum, ← tsum_mul_left]
      exact tsum_congr fun j ↦ by
        rw [map_mul, ← Complex.exp_conj, show (starRingEnd ℂ) (Complex.I * (j : ℂ) * (lam : ℂ)) =
          -Complex.I * (lam : ℂ) * (j : ℂ) by simp [Complex.conj_I]; ring, ← RCLike.star_def]; ring
    · have hbd : ∑' j : ℕ, ∫⁻ lam in Set.Ioc (-Real.pi) Real.pi,
          ‖Complex.exp (-Complex.I * (lam : ℂ) * (j : ℂ)) *
            ((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p * star (v j p)‖ₑ =
          (∑' j : ℕ, ENNReal.ofReal ‖v j p‖) * ∫⁻ lam in Set.Ioc (-Real.pi) Real.pi,
            ‖((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p‖ₑ := by
        rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun j ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_congr fun lam ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul, hnorm_neg, one_mul, norm_star,
          ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
      rw [hbd, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        (summable_norm_coord_of_summable_norm hv p)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hMV_int p).2.ne
  have hpi_int : ∀ p : Fin T, Integrable (fun lam ↦
      ((M lam)ᵀ *ᵥ fourierSeriesVec v lam) p * star (fourierSeriesVec v lam p))
      (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := fun p ↦
    ((hMV_int p).bdd_mul (c := ∑' k : ℕ, ‖v k‖)
      (continuous_star.comp ((continuous_apply p).comp
        (continuous_fourierSeriesVec hv))).aestronglyMeasurable
      (Eventually.of_forall fun lam ↦ by
        rw [Function.comp_apply, Function.comp_apply, norm_star]
        exact norm_fourierSeriesVec_le hv lam p)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [Finset.sum_congr rfl fun p _ ↦ hpart p, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun p _ ↦ hpi_int p]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
  exact vec_mulVec_transpose_dot (M lam) (fourierSeriesVec v lam) (star (fourierSeriesVec v lam))

/-- Entrywise integrability of the symbol of $\mathbf{P}_{\overline{\mu}}$ under the minimality
condition. -/
lemma integrableOn_fourierP_symbol {d s μ : Fin r → ℕ}
    {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hmin : MinimalityCondition d s (fun j ↦ (μ j : ℤ)) f g)
    (hmeas : ∀ a b : Fin T, AEStronglyMeasurable
      (fun lam ↦ (combinedSpectralDensity d s f g lam)⁻¹ a b)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (a b : Fin T) :
    IntegrableOn (fun lam ↦
      (((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 : ℝ) : ℂ) •
        (combinedSpectralDensity d s f g lam)⁻¹) a b) (Set.Icc (-Real.pi) Real.pi) volume := by
  obtain ⟨hpd, hint⟩ := minimalityConditionDensity_iff.mp (minimalityCondition_iff.mp hmin)
  have hint_on :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [Real.pi_pos])).mp hint
  have hwt_m : AEStronglyMeasurable (fun lam ↦
      ((‖gmBeta d s lam‖ ^ 2 / ‖gmFreqChar d s (fun j ↦ (μ j : ℤ)) lam‖ ^ 2 : ℝ) : ℂ))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    (Complex.continuous_ofReal.measurable.comp
      (((continuous_gmBeta d s).norm.pow 2).measurable.div
        ((continuous_gmFreqChar d s _).norm.pow 2).measurable)).aestronglyMeasurable
  simp_rw [Matrix.smul_apply, smul_eq_mul]
  refine hint_on.mono' (hwt_m.mul (hmeas a b)) (hpd.mono fun lam hlam ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (posSemidef_entry_norm_le_trace_re hlam.inv.posSemidef a b)
    (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Entrywise integrability of the Schur-complement symbol $f p^{-1} g$ of $\mathbf{Q}$. -/
lemma integrableOn_fourierQ_symbol {d s : Fin r → ℕ} {f g : ℝ → Matrix (Fin T) (Fin T) ℂ}
    (hf_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f lam).PosSemidef)
    (hg_psd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (g lam).PosSemidef)
    (hg_int : ∀ a b : Fin T, IntegrableOn (fun lam ↦ g lam a b) (Set.Icc (-Real.pi) Real.pi) volume)
    (hp_pd : ∀ᵐ lam ∂volume.restrict (Set.Icc (-Real.pi) Real.pi),
      (combinedSpectralDensity d s f g lam).PosDef)
    (hf_m : ∀ a b : Fin T, AEStronglyMeasurable (fun lam ↦ f lam a b)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)))
    (hp_m : ∀ a b : Fin T, AEStronglyMeasurable
      (fun lam ↦ (combinedSpectralDensity d s f g lam)⁻¹ a b)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) (a b : Fin T) :
    IntegrableOn (fun lam ↦ (f lam * (combinedSpectralDensity d s f g lam)⁻¹ * g lam) a b)
      (Set.Icc (-Real.pi) Real.pi) volume := by
  have htr_int : IntegrableOn (fun lam ↦ ((g lam).trace).re) (Set.Icc (-Real.pi) Real.pi) volume :=
    by
      simp_rw [Matrix.trace, Complex.re_sum]
      exact integrable_finsetSum Finset.univ fun i _ ↦ Complex.reCLM.integrable_comp (hg_int i i)
  have hmeas : AEStronglyMeasurable
      (fun lam ↦ (f lam * (combinedSpectralDensity d s f g lam)⁻¹ * g lam) a b)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    simp only [Matrix.mul_apply]
    exact Finset.aestronglyMeasurable_fun_sum _ fun x _ ↦
      (Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦ (hf_m a y).mul (hp_m y x)).mul
        (hg_int x b).aestronglyMeasurable
  refine htr_int.mono' hmeas ?_
  filter_upwards [hf_psd, hg_psd, hp_pd] with lam hf hg hp
  rw [combinedSpectralDensity_apply] at hp ⊢
  obtain ⟨hpsd, hle⟩ := posSemidef_mul_inv_mul hf hg (sq_nonneg ‖gmBeta d s lam‖) hp
  exact (posSemidef_entry_norm_le_trace_re hpsd a b).trans hle

end SpectralIntegrabilityAndFourierOps

end Papers.arxiv_2511_04905
