module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.GeneratingMixtures
public import Papers.arxiv_2511_12654.SetDistribution

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Analysis.SpecialFunctions.StirlingGamma

/-!
# Kernel Positivity, Subset-Difference Bounds, and Mode-by-Mode Comparisons

This module establishes the unconditional kernel positivity and Cauchy–Binet subset-difference
estimates, together with the mode-by-mode interior and exterior kernel comparison bounds for
Section 4 (`Ginibre regions`, Parts 1 & 2) of Offer Kopelevitch, *The Ginibre Ensemble
Conditioned on an Overcrowding Event* (`arXiv:2511.12654`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Real Topology

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Cauchy–Binet Gram Positivity, Orthonormality Integrals, and Subset Bounds -/

/-- The `k`-point correlation function of a rank-`k` Gram kernel
`∑ j ∈ U, φ j z * conj (φ j w)` (`#U = k`) equals `Complex.normSq (det A)` for the `k × k`
evaluation matrix `A`. -/
theorem detCorrelation_gram_eq_normSq {ι S : Type*} (U : Finset ι) {k : ℕ} (hU : U.card = k)
    (φ : ι → S → ℂ) (x : Fin k → S) :
    let eU : Fin k ≃ U := (Finset.equivFinOfCardEq hU).symm
    let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a r ↦ φ (eU r).1 (x a)
    detCorrelation (fun z w ↦ ∑ j ∈ U, φ j z * starRingEnd ℂ (φ j w)) x =
      Complex.ofReal (Complex.normSq A.det) := by
  intro eU A
  rw [detCorrelation_def, detKernelMatrix_def]
  have hmat :
      (Matrix.of fun a b : Fin k ↦ ∑ j ∈ U, φ j (x a) * starRingEnd ℂ (φ j (x b))) =
      A * A.conjTranspose := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A]
    rw [← Finset.sum_coe_sort U]
    exact (Fintype.sum_bijective eU eU.bijective _ _ fun r ↦ by rfl).symm
  rw [hmat, Matrix.det_mul, Matrix.det_conjTranspose, ← starRingEnd_apply, Complex.mul_conj]

/-- For `k ≤ N` and any mode subset `W : Finset (Fin N)`, `detCorrelation` of
`subsetRegionKernel N R isOuter W` is real and nonnegative. -/
theorem detCorrelation_subsetRegionKernel_re_nonneg {N k : ℕ} (hk : k ≤ N) (R : ℝ)
    (isOuter : Bool) (W : Finset (Fin N)) (x : Fin k → ℂ) :
    0 ≤ (detCorrelation (subsetRegionKernel N R isOuter W) x).re ∧
      (detCorrelation (subsetRegionKernel N R isOuter W) x).im = 0 := by
  let reg : ℂ → Prop := fun z ↦ if isOuter then R < ‖z‖ else ‖z‖ < R
  let mode : ℕ → ℂ → ℂ := fun j z ↦
    if isOuter then ginibreOuterMode N j R z else ginibreInnerMode N j R z
  have hS : ∀ S : SubsetOfCard N k,
      0 ≤ (detCorrelation (subsetRegionKernel N R isOuter S.1) x).re ∧
        (detCorrelation (subsetRegionKernel N R isOuter S.1) x).im = 0 := by
    intro S
    by_cases hx : ∀ a : Fin k, reg (x a)
    · have hker : detCorrelation (subsetRegionKernel N R isOuter S.1) x =
          detCorrelation
            (fun z w ↦ ∑ j ∈ S.1, mode j.1 z * starRingEnd ℂ (mode j.1 w)) x := by
        rw [detCorrelation_def, detCorrelation_def, detKernelMatrix_def, detKernelMatrix_def]
        congr 1; ext a b
        have hxa := hx a
        have hxb := hx b
        dsimp [reg] at hxa hxb
        cases isOuter <;> simp at hxa hxb <;>
          simp [subsetRegionKernel_eq, mode, hxa, hxb]
      rw [hker, detCorrelation_gram_eq_normSq S.1 S.2 (fun j z ↦ mode j.1 z) x]
      exact ⟨Complex.normSq_nonneg _, Complex.ofReal_im _⟩
    · push Not at hx
      obtain ⟨a₀, ha₀⟩ := hx
      have hdet0 : detCorrelation (subsetRegionKernel N R isOuter S.1) x = 0 := by
        rw [detCorrelation_def, detKernelMatrix_def]
        refine Matrix.det_eq_zero_of_row_eq_zero a₀ fun b ↦ ?_
        dsimp [reg] at ha₀
        cases isOuter <;> simp at ha₀ <;> simp [subsetRegionKernel_eq, ha₀]
      rw [hdet0]
      simp
  by_cases hx : ∀ a : Fin k, reg (x a)
  · have hcb := sum_det_subset_eq_det hk
      (fun a (j : Fin N) ↦ mode j.1 (x a))
      (fun b (j : Fin N) ↦ starRingEnd ℂ (mode j.1 (x b))) W
    have hdetW : detCorrelation (subsetRegionKernel N R isOuter W) x =
        ∑ S : SubsetOfCard N k,
          if S.1 ⊆ W then detCorrelation (subsetRegionKernel N R isOuter S.1) x else 0 := by
      have hW_eq : detCorrelation (subsetRegionKernel N R isOuter W) x =
          (Matrix.of fun a b : Fin k ↦
            ∑ j ∈ W, mode j.1 (x a) * starRingEnd ℂ (mode j.1 (x b))).det := by
        rw [detCorrelation_def, detKernelMatrix_def]
        congr 1; ext a b
        have hxa := hx a
        have hxb := hx b
        dsimp [reg] at hxa hxb
        cases isOuter <;> simp at hxa hxb <;>
          simp [subsetRegionKernel_eq, mode, hxa, hxb]
      rw [hW_eq, ← hcb]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs with hSW
      · rw [detCorrelation_def, detKernelMatrix_def]
        congr 1; ext a b
        have hxa := hx a
        have hxb := hx b
        dsimp [reg] at hxa hxb
        cases isOuter <;> simp at hxa hxb <;>
          simp [subsetRegionKernel_eq, mode, hxa, hxb]
      · rfl
    rw [hdetW, Complex.re_sum, Complex.im_sum]
    refine ⟨Finset.sum_nonneg fun S _ ↦ ?_, Finset.sum_eq_zero fun S _ ↦ ?_⟩
    · split_ifs
      · exact (hS S).1
      · exact le_rfl
    · split_ifs
      · exact (hS S).2
      · exact Complex.zero_im
  · push Not at hx
    obtain ⟨a₀, ha₀⟩ := hx
    have hdet0 : detCorrelation (subsetRegionKernel N R isOuter W) x = 0 := by
      rw [detCorrelation_def, detKernelMatrix_def]
      refine Matrix.det_eq_zero_of_row_eq_zero a₀ fun b ↦ ?_
      dsimp [reg] at ha₀
      cases isOuter <;> simp at ha₀ <;> simp [subsetRegionKernel_eq, ha₀]
    rw [hdet0]
    simp

/-- Norm equals real part for `detCorrelation (subsetRegionKernel N R isOuter W) x` when
`k ≤ N`. -/
theorem norm_detCorrelation_subsetRegionKernel_eq_re {N k : ℕ} (hk : k ≤ N) (R : ℝ)
    (isOuter : Bool) (W : Finset (Fin N)) (x : Fin k → ℂ) :
    ‖detCorrelation (subsetRegionKernel N R isOuter W) x‖ =
      (detCorrelation (subsetRegionKernel N R isOuter W) x).re := by
  have ⟨hre, him⟩ := detCorrelation_subsetRegionKernel_re_nonneg hk R isOuter W x
  have hreal : detCorrelation (subsetRegionKernel N R isOuter W) x =
      Complex.ofReal (detCorrelation (subsetRegionKernel N R isOuter W) x).re :=
    Complex.ext rfl him
  conv_lhs => rw [hreal]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

/-- For a rank-`k` orthonormal mode subset `U : SubsetOfCard N k`, the integral of the `k`-point
correlation function of `subsetRegionKernel N R isOuter U.1` over `ℂ^k` equals `k!`. -/
theorem integral_detCorrelation_subsetRegionKernel_eq_factorial {N k : ℕ} (hN : 0 < N)
    {R : ℝ} (hR : 0 < R) (isOuter : Bool) (U : SubsetOfCard N k) :
    ∫ x : Fin k → ℂ, detCorrelation (subsetRegionKernel N R isOuter U.1) x =
      (k.factorial : ℂ) := by
  classical
  let eU : Fin k ≃ U.1 := (Finset.equivFinOfCardEq U.2).symm
  let reg : ℂ → Prop := fun z ↦ if isOuter then R < ‖z‖ else ‖z‖ < R
  let mode : ℕ → ℂ → ℂ := fun j z ↦
    if isOuter then ginibreOuterMode N j R z else ginibreInnerMode N j R z
  let ψ : Fin k → ℂ → ℂ := fun r z ↦ if reg z then mode (eU r).1.1 z else 0
  have hreg_meas : MeasurableSet {z : ℂ | reg z} := by
    cases isOuter
    · exact measurableSet_lt continuous_norm.measurable measurable_const
    · exact measurableSet_lt measurable_const continuous_norm.measurable
  have hdet_eq : ∀ x : Fin k → ℂ,
      detCorrelation (subsetRegionKernel N R isOuter U.1) x =
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ a : Fin k, ψ (σ a) (x a) * starRingEnd ℂ (ψ (τ a) (x a)) := by
    intro x
    let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a r ↦ ψ r (x a)
    have hmat_det : detCorrelation (subsetRegionKernel N R isOuter U.1) x =
        (A * A.conjTranspose).det := by
      by_cases hx : ∀ a : Fin k, reg (x a)
      · rw [detCorrelation_def, detKernelMatrix_def]
        congr 1; ext a b
        have hxa := hx a
        have hxb := hx b
        dsimp [reg] at hxa hxb
        have hker : subsetRegionKernel N R isOuter U.1 (x a) (x b) =
            ∑ j ∈ U.1, mode j.1 (x a) * starRingEnd ℂ (mode j.1 (x b)) := by
          cases isOuter <;> simp at hxa hxb <;> simp [subsetRegionKernel_eq, mode, hxa, hxb]
        simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A, ψ]
        refine hker.trans ?_
        have ha' : reg (x a) := hx a
        have hb' : reg (x b) := hx b
        simp only [ha', hb', ↓reduceIte]
        rw [← Finset.sum_coe_sort U.1]
        exact (Fintype.sum_bijective eU eU.bijective _ _ fun r ↦ by rfl).symm
      · push Not at hx
        obtain ⟨a₀, ha₀⟩ := hx
        have h1 : detCorrelation (subsetRegionKernel N R isOuter U.1) x = 0 := by
          rw [detCorrelation_def, detKernelMatrix_def]
          refine Matrix.det_eq_zero_of_row_eq_zero a₀ fun b ↦ ?_
          dsimp [reg] at ha₀
          cases isOuter <;> simp at ha₀ <;> simp [subsetRegionKernel_eq, ha₀]
        have h2 : A.det = 0 := by
          refine Matrix.det_eq_zero_of_row_eq_zero a₀ fun r ↦ ?_
          simp [A, ψ, ha₀]
        rw [h1, Matrix.det_mul, h2, zero_mul]
    rw [hmat_det, Matrix.det_mul, Matrix.det_conjTranspose, ← starRingEnd_apply,
      ← Matrix.det_transpose A, Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod,
      Matrix.transpose_apply, Matrix.of_apply, A]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  have hint_pair : ∀ r₁ r₂ : Fin k,
      Integrable (fun z : ℂ ↦ ψ r₁ z * starRingEnd ℂ (ψ r₂ z)) := by
    intro r₁ r₂
    have heq : (fun z : ℂ ↦ ψ r₁ z * starRingEnd ℂ (ψ r₂ z)) =
        {z : ℂ | reg z}.indicator
          (fun z ↦ mode (eU r₁).1.1 z * starRingEnd ℂ (mode (eU r₂).1.1 z)) := by
      ext z
      by_cases hz : reg z
      · simp [ψ, hz]
      · simp [ψ, hz]
    rw [heq]
    refine Integrable.indicator ?_ hreg_meas
    cases isOuter
    · dsimp [mode]
      simp_rw [ginibreInnerMode_eq_smul_ginibreBasis hN _ hR, map_mul, Complex.conj_ofReal]
      have hrew :
          (fun z : ℂ ↦
            (Complex.ofReal (Real.sqrt
              (1 - Real.regularizedUpperGamma ((eU r₁).1.1 + 1) (N * R ^ 2)))⁻¹ *
              ginibreBasis N (eU r₁).1.1 z) *
            (Complex.ofReal (Real.sqrt
              (1 - Real.regularizedUpperGamma ((eU r₂).1.1 + 1) (N * R ^ 2)))⁻¹ *
              starRingEnd ℂ (ginibreBasis N (eU r₂).1.1 z))) =
          fun z : ℂ ↦
            (Complex.ofReal (Real.sqrt
              (1 - Real.regularizedUpperGamma ((eU r₁).1.1 + 1) (N * R ^ 2)))⁻¹ *
              Complex.ofReal (Real.sqrt
              (1 - Real.regularizedUpperGamma ((eU r₂).1.1 + 1) (N * R ^ 2)))⁻¹) *
              (ginibreBasis N (eU r₁).1.1 z * starRingEnd ℂ (ginibreBasis N (eU r₂).1.1 z)) := by
        ext z; ring
      rw [hrew]
      exact (integrable_ginibreBasis_mul_conj hN _ _).const_mul _
    · dsimp [mode]
      simp_rw [ginibreOuterMode_eq_smul_ginibreBasis hN _ hR, map_mul, Complex.conj_ofReal]
      have hrew :
          (fun z : ℂ ↦
            (Complex.ofReal (Real.sqrt
              (Real.regularizedUpperGamma ((eU r₁).1.1 + 1) (N * R ^ 2)))⁻¹ *
              ginibreBasis N (eU r₁).1.1 z) *
            (Complex.ofReal (Real.sqrt
              (Real.regularizedUpperGamma ((eU r₂).1.1 + 1) (N * R ^ 2)))⁻¹ *
              starRingEnd ℂ (ginibreBasis N (eU r₂).1.1 z))) =
          fun z : ℂ ↦
            (Complex.ofReal (Real.sqrt
              (Real.regularizedUpperGamma ((eU r₁).1.1 + 1) (N * R ^ 2)))⁻¹ *
              Complex.ofReal (Real.sqrt
              (Real.regularizedUpperGamma ((eU r₂).1.1 + 1) (N * R ^ 2)))⁻¹) *
              (ginibreBasis N (eU r₁).1.1 z * starRingEnd ℂ (ginibreBasis N (eU r₂).1.1 z)) := by
        ext z; ring
      rw [hrew]
      exact (integrable_ginibreBasis_mul_conj hN _ _).const_mul _
  have hint_prod : ∀ σ τ : Equiv.Perm (Fin k),
      Integrable (fun x : Fin k → ℂ ↦
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ a : Fin k, ψ (σ a) (x a) * starRingEnd ℂ (ψ (τ a) (x a))) := by
    intro σ τ
    refine Integrable.const_mul ?_ _
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (𝕜 := ℂ)
      (μ := fun _ : Fin k ↦ (volume : Measure ℂ)) fun a ↦ hint_pair (σ a) (τ a)
  simp_rw [hdet_eq]
  rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint_prod σ τ]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (∫ x : Fin k → ℂ, ∑ τ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ a : Fin k, ψ (σ a) (x a) * starRingEnd ℂ (ψ (τ a) (x a))) = 1 := by
    intro σ
    rw [integral_finsetSum _ fun τ _ ↦ hint_prod σ τ]
    have hτ : ∀ τ : Equiv.Perm (Fin k),
        (∫ x : Fin k → ℂ,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ a : Fin k, ψ (σ a) (x a) * starRingEnd ℂ (ψ (τ a) (x a))) =
        if σ = τ then 1 else 0 := by
      intro τ
      rw [integral_const_mul,
        integral_fintype_prod_volume_eq_prod
          (fun (a : Fin k) (z : ℂ) ↦ ψ (σ a) z * starRingEnd ℂ (ψ (τ a) z))]
      have hfactor : ∀ a : Fin k,
          (∫ z : ℂ, ψ (σ a) z * starRingEnd ℂ (ψ (τ a) z)) = if σ a = τ a then 1 else 0 := by
        intro a
        have heq : (fun z : ℂ ↦ ψ (σ a) z * starRingEnd ℂ (ψ (τ a) z)) =
            {z : ℂ | reg z}.indicator
              (fun z ↦ mode (eU (σ a)).1.1 z * starRingEnd ℂ (mode (eU (τ a)).1.1 z)) := by
          ext z; by_cases hz : reg z <;> simp [ψ, hz]
        rw [heq, integral_indicator hreg_meas]
        have hortho :
            (∫ z in {z : ℂ | reg z},
              mode (eU (σ a)).1.1 z * starRingEnd ℂ (mode (eU (τ a)).1.1 z)) =
            if (eU (σ a)).1.1 = (eU (τ a)).1.1 then 1 else 0 := by
          cases isOuter
          · exact integral_ginibreInnerMode_mul_conj hN _ _ hR
          · exact integral_ginibreOuterMode_mul_conj hN _ _ hR
        rw [hortho]
        by_cases ha : σ a = τ a
        · simp [ha]
        · have hne : (eU (σ a)).1.1 ≠ (eU (τ a)).1.1 := by
            intro hval
            exact ha (eU.injective (Subtype.ext (Fin.ext hval)))
          simp [ha, hne]
      simp_rw [hfactor]
      by_cases hστ : σ = τ
      · subst hστ
        simp only [↓reduceIte, Finset.prod_const_one, mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      · have hex : ∃ a : Fin k, σ a ≠ τ a := by
          by_contra hall
          push Not at hall
          exact hστ (Equiv.ext hall)
        obtain ⟨a₀, ha₀⟩ := hex
        have hp0 : (∏ a : Fin k, if σ a = τ a then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
        simp [hστ, hp0]
    simp only [hτ, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Inner specialization of `integral_detCorrelation_subsetRegionKernel_eq_factorial`:
for `U : SubsetOfCard N k`, the `k`-point correlation integral of
`ginibreInnerSubsetKernel N R (Finset.univ \ U.1)` equals `k!`. -/
theorem integral_detCorrelation_inner_card_eq_factorial {N k : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (U : SubsetOfCard N k) :
    ∫ x : Fin k → ℂ, detCorrelation (ginibreInnerSubsetKernel N R (Finset.univ \ U.1)) x =
      (k.factorial : ℂ) := by
  rw [← subsetRegionKernel_false_compl, Finset.sdiff_sdiff_eq_self (Finset.subset_univ U.1)]
  exact integral_detCorrelation_subsetRegionKernel_eq_factorial hN hR false U

/-- Outer specialization of `integral_detCorrelation_subsetRegionKernel_eq_factorial`:
for `U : SubsetOfCard N k`, the `k`-point correlation integral of
`ginibreOuterSubsetKernel N R U.1` equals `k!`. -/
theorem integral_detCorrelation_outer_card_eq_factorial {N k : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R)
    (U : SubsetOfCard N k) :
    ∫ x : Fin k → ℂ, detCorrelation (ginibreOuterSubsetKernel N R U.1) x =
      (k.factorial : ℂ) := by
  rw [← subsetRegionKernel_true]
  exact integral_detCorrelation_subsetRegionKernel_eq_factorial hN hR true U

/-- Norm bound `‖detSumExpectation volume (subsetRegionKernel N R isOuter U.1) f‖ ≤ M_f * k!`
for any `U : SubsetOfCard N k` and bounded measurable `f`. -/
theorem norm_detSumExpectation_subsetRegionKernel_card_le {N k : ℕ} (hN : 0 < N)
    {R : ℝ} (hR : 0 < R) (isOuter : Bool) (U : SubsetOfCard N k)
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) {M_f : ℝ} (hf_bound : ∀ x, ‖f x‖ ≤ M_f) :
    ‖detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter U.1) f‖ ≤
      M_f * (k.factorial : ℝ) := by
  have hkN : k ≤ N := U.2 ▸ (Finset.card_le_univ U.1).trans_eq (Fintype.card_fin N)
  have hMf_nn : 0 ≤ M_f := (norm_nonneg (f fun _ ↦ 0)).trans (hf_bound _)
  have hint_det :
      Integrable (fun x : Fin k → ℂ ↦ detCorrelation (subsetRegionKernel N R isOuter U.1) x) := by
    simpa using integrable_f_mul_detCorrelation_subset hN hR isOuter U
      (f := fun _ ↦ (1 : ℂ)) measurable_const ⟨1, fun _ ↦ by simp⟩
  have hint_f :
      Integrable (fun x : Fin k → ℂ ↦
        f x * detCorrelation (subsetRegionKernel N R isOuter U.1) x) :=
    integrable_f_mul_detCorrelation_subset hN hR isOuter U hf_meas ⟨M_f, hf_bound⟩
  have hint_re :
      Integrable (fun x : Fin k → ℂ ↦
        M_f * (detCorrelation (subsetRegionKernel N R isOuter U.1) x).re) :=
    (Complex.reCLM.integrable_comp hint_det).const_mul M_f
  rw [detSumExpectation_def, ← MeasureTheory.volume_pi]
  calc
    ‖∫ x : Fin k → ℂ, f x * detCorrelation (subsetRegionKernel N R isOuter U.1) x‖
        ≤ ∫ x : Fin k → ℂ, ‖f x * detCorrelation (subsetRegionKernel N R isOuter U.1) x‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ x : Fin k → ℂ, M_f * (detCorrelation (subsetRegionKernel N R isOuter U.1) x).re := by
        refine integral_mono hint_f.norm hint_re fun x ↦ ?_
        rw [norm_mul, norm_detCorrelation_subsetRegionKernel_eq_re hkN R isOuter U.1 x]
        exact mul_le_mul_of_nonneg_right (hf_bound x)
          (detCorrelation_subsetRegionKernel_re_nonneg hkN R isOuter U.1 x).1
    _ = M_f * ∫ x : Fin k → ℂ, (detCorrelation (subsetRegionKernel N R isOuter U.1) x).re :=
        integral_const_mul _ _
    _ = M_f * (∫ x : Fin k → ℂ, detCorrelation (subsetRegionKernel N R isOuter U.1) x).re := by
        congr 1
        simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_det
    _ = M_f * (k.factorial : ℝ) := by
        rw [integral_detCorrelation_subsetRegionKernel_eq_factorial hN hR isOuter U,
          Complex.natCast_re]

/-- Uniform bound on `‖detSumExpectation volume (subsetRegionKernel N R isOuter W) f‖` for any
mode subset `W : Finset (Fin N)`. -/
theorem norm_detSumExpectation_subsetRegionKernel_le {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {R : ℝ} (hR : 0 < R) (isOuter : Bool) (W : Finset (Fin N))
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) {M_f : ℝ} (hf_bound : ∀ x, ‖f x‖ ≤ M_f) :
    ‖detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter W) f‖ ≤
      (Nat.choose W.card k : ℝ) * (k.factorial : ℝ) * M_f := by
  have hMf_nn : 0 ≤ M_f := (norm_nonneg (f fun _ ↦ 0)).trans (hf_bound _)
  rw [← sum_subset_detSumExpectation_eq hN hk hR isOuter W hf_meas ⟨M_f, hf_bound⟩]
  have hcard :
      (Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W)).card = Nat.choose W.card k := by
    rw [← Finset.card_powersetCard k W]
    refine Finset.card_bij (fun S _ ↦ S.1)
      (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hS).2, S.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun T hT ↦ ?_)
    have hT' := Finset.mem_powersetCard.mp hT
    exact ⟨⟨T, hT'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'.1⟩, rfl⟩
  calc
    ‖∑ S : SubsetOfCard N k,
        if S.1 ⊆ W then
          detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter S.1) f
        else 0‖
        ≤ ∑ S : SubsetOfCard N k,
            ‖if S.1 ⊆ W then
              detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter S.1) f
            else 0‖ := norm_sum_le _ _
    _ ≤ ∑ S : SubsetOfCard N k, if S.1 ⊆ W then M_f * (k.factorial : ℝ) else 0 := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        split_ifs
        · exact norm_detSumExpectation_subsetRegionKernel_card_le hN hR isOuter S hf_meas hf_bound
        · simp
    _ = ((Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W)).card : ℝ) *
          (M_f * (k.factorial : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose W.card k : ℝ) * (k.factorial : ℝ) * M_f := by
        rw [hcard]; ring

private lemma card_subset_not_mem_inter_le {N k M_sz : ℕ} {W₁ W₂ : Finset (Fin N)}
    (hW₁ : W₁.card = M_sz) :
    (Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W₁ ∧ ¬(S.1 ⊆ W₁ ∩ W₂))).card ≤
      (W₁ \ W₂).card * Nat.choose (M_sz - 1) (k - 1) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hemp : Finset.univ.filter
        (fun S : SubsetOfCard N 0 ↦ S.1 ⊆ W₁ ∧ ¬(S.1 ⊆ W₁ ∩ W₂)) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and, Classical.not_not]
      intro _
      rw [Finset.card_eq_zero.mp S.2]
      exact Finset.empty_subset _
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · let k' := k - 1
    have hk_eq : k = k' + 1 := (Nat.sub_add_cancel hk_pos).symm
    have hcov :
        Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W₁ ∧ ¬(S.1 ⊆ W₁ ∩ W₂)) ⊆
        (W₁ \ W₂).biUnion
          (fun a ↦ Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W₁ ∧ a ∈ S.1)) := by
      intro S hS
      obtain ⟨hSW₁, hSnot⟩ := (Finset.mem_filter.mp hS).2
      rw [Finset.not_subset] at hSnot
      obtain ⟨a, haS, ha_not⟩ := hSnot
      have haW₁ : a ∈ W₁ := hSW₁ haS
      have haW₂ : a ∉ W₂ := fun h ↦ ha_not (Finset.mem_inter.mpr ⟨haW₁, h⟩)
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_sdiff.mpr ⟨haW₁, haW₂⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSW₁, haS⟩⟩
    have hfib : ∀ a ∈ W₁ \ W₂,
        (Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W₁ ∧ a ∈ S.1)).card ≤
          Nat.choose (M_sz - 1) k' := by
      intro a ha
      have haW₁ : a ∈ W₁ := (Finset.mem_sdiff.mp ha).1
      rw [← hW₁, ← Finset.card_erase_of_mem haW₁, ← Finset.card_powersetCard k' (W₁.erase a)]
      refine Finset.card_le_card_of_injOn (fun S ↦ S.1.erase a)
        (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
      · obtain ⟨hSW₁, haS⟩ := (Finset.mem_filter.mp hS).2
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase a hSW₁, ?_⟩
        rw [Finset.card_erase_of_mem haS, S.2]
      · have ha₁ : a ∈ S₁.1 := (Finset.mem_filter.mp hS₁).2.2
        have ha₂ : a ∈ S₂.1 := (Finset.mem_filter.mp hS₂).2.2
        dsimp only at heq
        apply Subtype.ext
        rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
    calc
      (Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W₁ ∧ ¬(S.1 ⊆ W₁ ∩ W₂))).card
          ≤ ((W₁ \ W₂).biUnion (fun a ↦
              Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W₁ ∧ a ∈ S.1))).card :=
            Finset.card_le_card hcov
      _ ≤ ∑ a ∈ W₁ \ W₂,
            (Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W₁ ∧ a ∈ S.1)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ W₁ \ W₂, Nat.choose (M_sz - 1) k' := Finset.sum_le_sum hfib
      _ = (W₁ \ W₂).card * Nat.choose (M_sz - 1) (k - 1) := by
          rw [Finset.sum_const, smul_eq_mul]

/-- Symmetric-difference perturbation bound for `detSumExpectation` under `subsetRegionKernel`
on two subsets `W₁, W₂` of equal cardinality `M_sz` with `#(W₁ \ W₂), #(W₂ \ W₁) ≤ L`. -/
theorem norm_detSumExpectation_subsetRegionKernel_sub_le {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    {R : ℝ} (hR : 0 < R) (isOuter : Bool) {W₁ W₂ : Finset (Fin N)} {M_sz L : ℕ}
    (hW₁ : W₁.card = M_sz) (hW₂ : W₂.card = M_sz)
    (hdiff₁ : (W₁ \ W₂).card ≤ L) (hdiff₂ : (W₂ \ W₁).card ≤ L)
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) {M_f : ℝ} (hf_bound : ∀ x, ‖f x‖ ≤ M_f) :
    ‖detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter W₁) f -
      detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter W₂) f‖ ≤
      2 * (L : ℝ) * (Nat.choose (M_sz - 1) (k - 1) : ℝ) * (k.factorial : ℝ) * M_f := by
  classical
  have hMf_nn : 0 ≤ M_f := (norm_nonneg (f fun _ ↦ 0)).trans (hf_bound _)
  rw [← sum_subset_detSumExpectation_eq hN hk hR isOuter W₁ hf_meas ⟨M_f, hf_bound⟩,
    ← sum_subset_detSumExpectation_eq hN hk hR isOuter W₂ hf_meas ⟨M_f, hf_bound⟩,
    ← Finset.sum_sub_distrib]
  let g : SubsetOfCard N k → ℂ := fun S ↦
    detSumExpectation MeasureTheory.volume (subsetRegionKernel N R isOuter S.1) f
  let F₁ : Finset (SubsetOfCard N k) :=
    Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W₁ ∧ ¬(S.1 ⊆ W₁ ∩ W₂))
  let F₂ : Finset (SubsetOfCard N k) :=
    Finset.univ.filter (fun S : SubsetOfCard N k ↦ S.1 ⊆ W₂ ∧ ¬(S.1 ⊆ W₂ ∩ W₁))
  have hterm : ∀ S : SubsetOfCard N k,
      ‖(if S.1 ⊆ W₁ then g S else 0) - (if S.1 ⊆ W₂ then g S else 0)‖ ≤
        (if S ∈ F₁ then M_f * (k.factorial : ℝ) else 0) +
          (if S ∈ F₂ then M_f * (k.factorial : ℝ) else 0) := by
    intro S
    have hgS := norm_detSumExpectation_subsetRegionKernel_card_le hN hR isOuter S hf_meas hf_bound
    by_cases h1 : S.1 ⊆ W₁ <;> by_cases h2 : S.1 ⊆ W₂
    · simp [h1, h2, F₁, F₂]
    · have h12 : ¬(S.1 ⊆ W₁ ∩ W₂) := fun h ↦ h2 (h.trans Finset.inter_subset_right)
      have h21 : ¬(S.1 ⊆ W₂ ∩ W₁) := fun h ↦ h2 (h.trans Finset.inter_subset_left)
      simp only [h1, h2, ↓reduceIte, sub_zero, F₁, F₂, Finset.mem_filter, Finset.mem_univ,
        true_and, h12, not_false_eq_true, and_self, false_and]
      linarith
    · have h12 : ¬(S.1 ⊆ W₁ ∩ W₂) := fun h ↦ h1 (h.trans Finset.inter_subset_left)
      have h21 : ¬(S.1 ⊆ W₂ ∩ W₁) := fun h ↦ h1 (h.trans Finset.inter_subset_right)
      simp only [h1, h2, ↓reduceIte, zero_sub, norm_neg, F₁, F₂, Finset.mem_filter,
        Finset.mem_univ, true_and, h21, not_false_eq_true, and_self, false_and, zero_add]
      exact hgS
    · simp only [h1, h2, ↓reduceIte, sub_self, norm_zero, F₁, F₂, Finset.mem_filter,
        Finset.mem_univ, true_and, false_and, add_zero, le_refl]
  have hF₁ : F₁.card ≤ L * Nat.choose (M_sz - 1) (k - 1) :=
    (card_subset_not_mem_inter_le hW₁).trans (Nat.mul_le_mul_right _ hdiff₁)
  have hF₂ : F₂.card ≤ L * Nat.choose (M_sz - 1) (k - 1) :=
    (card_subset_not_mem_inter_le hW₂).trans (Nat.mul_le_mul_right _ hdiff₂)
  have hF₁' : (F₁.card : ℝ) ≤ (L : ℝ) * (Nat.choose (M_sz - 1) (k - 1) : ℝ) := by
    exact_mod_cast hF₁
  have hF₂' : (F₂.card : ℝ) ≤ (L : ℝ) * (Nat.choose (M_sz - 1) (k - 1) : ℝ) := by
    exact_mod_cast hF₂
  calc
    ‖∑ S : SubsetOfCard N k, ((if S.1 ⊆ W₁ then g S else 0) - (if S.1 ⊆ W₂ then g S else 0))‖
        ≤ ∑ S : SubsetOfCard N k,
            ‖(if S.1 ⊆ W₁ then g S else 0) - (if S.1 ⊆ W₂ then g S else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ S : SubsetOfCard N k,
          ((if S ∈ F₁ then M_f * (k.factorial : ℝ) else 0) +
            (if S ∈ F₂ then M_f * (k.factorial : ℝ) else 0)) :=
        Finset.sum_le_sum fun S _ ↦ hterm S
    _ = ((F₁.card : ℝ) + (F₂.card : ℝ)) * (M_f * (k.factorial : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring
    _ ≤ ((L : ℝ) * (Nat.choose (M_sz - 1) (k - 1) : ℝ) +
          (L : ℝ) * (Nat.choose (M_sz - 1) (k - 1) : ℝ)) * (M_f * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (add_le_add hF₁' hF₂') (by positivity)
    _ = 2 * (L : ℝ) * (Nat.choose (M_sz - 1) (k - 1) : ℝ) * (k.factorial : ℝ) * M_f := by
        ring

/-- For any `v ∈ typicalPartitionSet N m M`, the set differences between
`S = (subsetToPartitionVec hm).symm v` and `J₀ = groundSubset hm` (and between their complements)
have cardinality at most `∑ j, v.1 j ≤ M * log N`. -/
theorem card_sdiff_typical_le {N m : ℕ} (hm : m ≤ N) {M : ℝ}
    {v : PartitionVec N m} (hv : v ∈ typicalPartitionSet N m M) :
    let S := (subsetToPartitionVec hm).symm v
    let J₀ := groundSubset hm
    ((S.1 \ J₀.1).card ≤ ∑ j : Fin m, v.1 j) ∧
    ((J₀.1 \ S.1).card ≤ ∑ j : Fin m, v.1 j) ∧
    (((Finset.univ \ S.1) \ (Finset.univ \ J₀.1)).card ≤ ∑ j : Fin m, v.1 j) ∧
    (((Finset.univ \ J₀.1) \ (Finset.univ \ S.1)).card ≤ ∑ j : Fin m, v.1 j) ∧
    ((∑ j : Fin m, v.1 j : ℝ) ≤ M * Real.log (N : ℝ)) := by
  intro S J₀
  have hS_sub : S.1 \ J₀.1 ⊆
      (Finset.univ.filter (fun j : Fin m ↦ 1 ≤ v.1 j)).image (partitionVecEmb hm v) := by
    intro x hx
    obtain ⟨hxS, hxJ₀⟩ := Finset.mem_sdiff.mp hx
    dsimp [S] at hxS
    rw [subsetToPartitionVec_symm_apply_val] at hxS
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxS
    have hlt : (partitionVecEmb hm v j).1 < N - m := by
      by_contra hge
      push Not at hge
      apply hxJ₀
      dsimp [J₀]
      rw [groundSubset_val_eq_filter]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    rw [partitionVecEmb_apply_val] at hlt
    have hvj : 1 ≤ v.1 j := by omega
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩, rfl⟩
  have hS_le : (S.1 \ J₀.1).card ≤ ∑ j : Fin m, v.1 j := by
    calc
      (S.1 \ J₀.1).card ≤
          ((Finset.univ.filter (fun j : Fin m ↦ 1 ≤ v.1 j)).image (partitionVecEmb hm v)).card :=
        Finset.card_le_card hS_sub
      _ ≤ (Finset.univ.filter (fun j : Fin m ↦ 1 ≤ v.1 j)).card := Finset.card_image_le
      _ = ∑ _j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ v.1 j), 1 := by simp
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 1 ≤ v.1 j), v.1 j :=
          Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j : Fin m, v.1 j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  have hcard_eq : (J₀.1 \ S.1).card = (S.1 \ J₀.1).card := by
    have h1 : (S.1 \ J₀.1).card + (S.1 ∩ J₀.1).card = m :=
      (Finset.card_sdiff_add_card_inter S.1 J₀.1).trans S.2
    have h2 : (J₀.1 \ S.1).card + (S.1 ∩ J₀.1).card = m := by
      rw [Finset.inter_comm S.1 J₀.1]
      exact (Finset.card_sdiff_add_card_inter J₀.1 S.1).trans J₀.2
    omega
  have hcompl1 : (Finset.univ \ S.1) \ (Finset.univ \ J₀.1) = J₀.1 \ S.1 := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hcompl2 : (Finset.univ \ J₀.1) \ (Finset.univ \ S.1) = S.1 \ J₀.1 := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  exact ⟨hS_le, hcard_eq ▸ hS_le, hcompl1 ▸ hcard_eq ▸ hS_le, hcompl2 ▸ hS_le,
    mem_typicalPartitionSet_iff.mp hv⟩

/-! ### 2. Mode Bounds and Kernel Comparisons -/

/-- Exact mode-sum identity for `scaledGinibreKernel`: for `0 < N` and `m < N`,
`scaledGinibreKernel (N - m) √((N - m)/N) z w` equals the truncated Ginibre kernel
`∑ j < N - m, ψ_{N, j}(z) conj (ψ_{N, j}(w))`. -/
theorem scaledGinibreKernel_eq_sum_ginibreBasis {N m : ℕ} (hN : 0 < N) (hm : m < N) (z w : ℂ) :
    scaledGinibreKernel (N - m) (Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ))) z w =
      ∑ j ∈ Finset.range (N - m),
        ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w) := by
  let M : ℕ := N - m
  have hM : 0 < M := Nat.sub_pos_of_lt hm
  have hM_real : ((M : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hm.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let α : ℝ := Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ))
  have hα_sq : α ^ 2 = (M : ℝ) / (N : ℝ) := by
    dsimp [α]; rw [← hM_real, Real.sq_sqrt (by positivity)]
  have hα_pos : 0 < α := by
    dsimp [α]; rw [← hM_real]; exact Real.sqrt_pos.mpr (by positivity)
  have hα_inv_sq : (α⁻¹) ^ 2 = (N : ℝ) / (M : ℝ) := by
    rw [inv_pow, hα_sq, inv_div]
  rw [scaledGinibreKernel_def, ginibreKernel_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ginibreBasis_def, map_mul, map_pow, Complex.conj_ofReal]
  have hexp_z :
      Complex.exp (-((M : ℝ) / 2 : ℝ) *
          ((Complex.normSq (Complex.ofReal α⁻¹) * Complex.normSq z : ℝ) : ℂ)) =
      Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)) := by
    rw [Complex.normSq_ofReal, ← sq, hα_inv_sq]
    congr 1
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul]
    congr 1
    field_simp [hM_pos.ne']
  have hexp_w :
      Complex.exp (-((M : ℝ) / 2 : ℝ) *
          ((Complex.normSq (Complex.ofReal α⁻¹) * Complex.normSq w : ℝ) : ℂ)) =
      Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq w : ℂ)) := by
    rw [Complex.normSq_ofReal, ← sq, hα_inv_sq]
    congr 1
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul]
    congr 1
    field_simp [hM_pos.ne']
  dsimp only [M, α] at hexp_z hexp_w
  rw [hexp_z, hexp_w, mul_pow, mul_pow, ← Complex.ofReal_pow]
  have hcoeff_eq :
      (α ^ 2)⁻¹ * (Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
          (α⁻¹) ^ j * (Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
          (α⁻¹) ^ j)) =
      Real.sqrt ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
        Real.sqrt ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) := by
    have hsqM :
        Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
          Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) =
        (M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ)) :=
      Real.mul_self_sqrt (by positivity)
    have hsqN :
        Real.sqrt ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
          Real.sqrt ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) =
        (N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ)) :=
      Real.mul_self_sqrt (by positivity)
    have hpow_α : (α ^ 2)⁻¹ * ((α⁻¹) ^ j * (α⁻¹) ^ j) = ((N : ℝ) / (M : ℝ)) ^ (j + 1) := by
      rw [← mul_pow, ← sq, hα_inv_sq, hα_sq, inv_div, pow_succ']
    calc
      (α ^ 2)⁻¹ * (Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
          (α⁻¹) ^ j * (Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
          (α⁻¹) ^ j))
          = ((α ^ 2)⁻¹ * ((α⁻¹) ^ j * (α⁻¹) ^ j)) *
              (Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) *
                Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ)))) := by ring
      _ = ((N : ℝ) / (M : ℝ)) ^ (j + 1) *
            ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) := by rw [hpow_α, hsqM]
      _ = (N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ)) := by
            rw [div_pow]; field_simp [hM_pos.ne']
      _ = _ := hsqN.symm
  calc
    Complex.ofReal (α ^ 2)⁻¹ *
        ((Complex.ofReal (Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ)))) *
            (Complex.ofReal (α⁻¹ ^ j) * z ^ j) *
            Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ))) *
          (Complex.ofReal (Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ)))) *
            (Complex.ofReal (α⁻¹ ^ j) * starRingEnd ℂ w ^ j) *
            starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq w : ℂ)))))
        = Complex.ofReal ((α ^ 2)⁻¹ *
            (Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) * (α⁻¹) ^ j *
            (Real.sqrt ((M : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))) * (α⁻¹) ^ j))) *
            (z ^ j * starRingEnd ℂ w ^ j *
              Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)) *
              starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq w : ℂ)))) := by
          push_cast; ring
    _ = (Complex.ofReal (Real.sqrt ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ)))) *
            Complex.ofReal (Real.sqrt ((N : ℝ) ^ (j + 1) / (Real.pi * (j.factorial : ℝ))))) *
            (z ^ j * starRingEnd ℂ w ^ j *
              Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)) *
              starRingEnd ℂ (Complex.exp (-((N : ℝ) / 2 : ℝ) * (Complex.normSq w : ℂ)))) := by
          rw [congrArg Complex.ofReal hcoeff_eq, Complex.ofReal_mul]
    _ = _ := by ring

/-- Exact formula for `‖ginibreBasis N j z‖ ^ 2`. -/
theorem norm_sq_ginibreBasis {N : ℕ} (j : ℕ) (z : ℂ) :
    ‖ginibreBasis N j z‖ ^ 2 =
      ((N : ℝ) / Real.pi) *
        ((((N : ℝ) * ‖z‖ ^ 2) ^ j / (j.factorial : ℝ)) * Real.exp (-(N : ℝ) * ‖z‖ ^ 2)) := by
  rw [ginibreBasis_def, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, Complex.norm_exp, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have hre : (-((N : ℝ) / 2 : ℝ) * (Complex.normSq z : ℂ)).re = -(N : ℝ) / 2 * ‖z‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      mul_zero, sub_zero]
    ring
  rw [hre, show (2 : ℕ) * (-(N : ℝ) / 2 * ‖z‖ ^ 2) = -(N : ℝ) * ‖z‖ ^ 2 by push_cast; ring,
    pow_succ', mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
  ring

/-- Uniform pointwise bound `‖ginibreBasis N j z‖ ≤ √(N / π)` for all `z : ℂ`. -/
theorem norm_ginibreBasis_le (N j : ℕ) (z : ℂ) :
    ‖ginibreBasis N j z‖ ≤ Real.sqrt ((N : ℝ) / Real.pi) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sq_ginibreBasis]
  have hx : 0 ≤ (N : ℝ) * ‖z‖ ^ 2 := by positivity
  have hpow := Real.pow_div_factorial_le_exp ((N : ℝ) * ‖z‖ ^ 2) hx j
  calc
    ((N : ℝ) / Real.pi) *
        ((((N : ℝ) * ‖z‖ ^ 2) ^ j / (j.factorial : ℝ)) * Real.exp (-(N : ℝ) * ‖z‖ ^ 2))
        ≤ ((N : ℝ) / Real.pi) *
            (Real.exp ((N : ℝ) * ‖z‖ ^ 2) * Real.exp (-(N : ℝ) * ‖z‖ ^ 2)) := by
          gcongr
    _ = (N : ℝ) / Real.pi := by
        rw [← Real.exp_add, show (N : ℝ) * ‖z‖ ^ 2 + -(N : ℝ) * ‖z‖ ^ 2 = 0 by ring, Real.exp_zero,
          mul_one]

/-- Uniform bound `∑ j ∈ S, ‖ginibreBasis N j z‖ ^ 2 ≤ N / π` for any `S ⊆ {0, ..., N - 1}`. -/
theorem sum_norm_sq_ginibreBasis_le {N : ℕ} (S : Finset (Fin N)) (z : ℂ) :
    ∑ j ∈ S, ‖ginibreBasis N j.1 z‖ ^ 2 ≤ (N : ℝ) / Real.pi := by
  have hfull :
      (∑ j ∈ S, ‖ginibreBasis N j.1 z‖ ^ 2) ≤ ∑ j : Fin N, ‖ginibreBasis N j.1 z‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
  have hrange :
      (∑ j : Fin N, ‖ginibreBasis N j.1 z‖ ^ 2) =
      ∑ j ∈ Finset.range N, ‖ginibreBasis N j z‖ ^ 2 :=
    Fin.sum_univ_eq_sum_range (fun j ↦ ‖ginibreBasis N j z‖ ^ 2) N
  refine hfull.trans (hrange.symm ▸ ?_)
  simp_rw [norm_sq_ginibreBasis, ← Finset.mul_sum, ← Finset.sum_mul]
  have hx : 0 ≤ (N : ℝ) * ‖z‖ ^ 2 := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx N
  calc
    (N : ℝ) / Real.pi * ((∑ x ∈ Finset.range N, ((N : ℝ) * ‖z‖ ^ 2) ^ x / (x.factorial : ℝ)) *
        Real.exp (-(N : ℝ) * ‖z‖ ^ 2))
        ≤ (N : ℝ) / Real.pi * (Real.exp ((N : ℝ) * ‖z‖ ^ 2) * Real.exp (-(N : ℝ) * ‖z‖ ^ 2)) := by
          gcongr
    _ = (N : ℝ) / Real.pi := by
        rw [← Real.exp_add, show (N : ℝ) * ‖z‖ ^ 2 + -(N : ℝ) * ‖z‖ ^ 2 = 0 by ring, Real.exp_zero,
          mul_one]

/-- Cauchy–Schwarz bound for any subset sum of `ginibreBasis` outer products:
`‖∑ j ∈ S, ψ_{N, j}(z) conj (ψ_{N, j}(w))‖ ≤ N / π`. -/
theorem norm_sum_ginibreBasis_mul_conj_le {N : ℕ} (S : Finset (Fin N)) (z w : ℂ) :
    ‖∑ j ∈ S, ginibreBasis N j.1 z * starRingEnd ℂ (ginibreBasis N j.1 w)‖ ≤
      (N : ℝ) / Real.pi := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun j ↦ ‖ginibreBasis N j.1 z‖) (fun j ↦ ‖ginibreBasis N j.1 w‖)
  have hprod_le :
      (∑ j ∈ S, ‖ginibreBasis N j.1 z‖ ^ 2) * (∑ j ∈ S, ‖ginibreBasis N j.1 w‖ ^ 2) ≤
      ((N : ℝ) / Real.pi) ^ 2 := by
    rw [sq]
    exact mul_le_mul (sum_norm_sq_ginibreBasis_le S z) (sum_norm_sq_ginibreBasis_le S w)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hsum_le :
      ∑ j ∈ S, ‖ginibreBasis N j.1 z‖ * ‖ginibreBasis N j.1 w‖ ≤ (N : ℝ) / Real.pi :=
    (Real.le_sqrt_of_sq_le (hcs.trans hprod_le)).trans_eq
      (Real.sqrt_sq (div_nonneg (Nat.cast_nonneg N) Real.pi_nonneg))
  calc
    ‖∑ j ∈ S, ginibreBasis N j.1 z * starRingEnd ℂ (ginibreBasis N j.1 w)‖
        ≤ ∑ j ∈ S, ‖ginibreBasis N j.1 z * starRingEnd ℂ (ginibreBasis N j.1 w)‖ :=
          norm_sum_le _ _
    _ = ∑ j ∈ S, ‖ginibreBasis N j.1 z‖ * ‖ginibreBasis N j.1 w‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, starRingEnd_apply, norm_star]
    _ ≤ (N : ℝ) / Real.pi := hsum_le

/-- Uniform bound `‖ginibreKernel N z w‖ ≤ N / π` on `ℂ × ℂ`. -/
theorem norm_ginibreKernel_le (N : ℕ) (z w : ℂ) :
    ‖ginibreKernel N z w‖ ≤ (N : ℝ) / Real.pi := by
  rw [ginibreKernel_def, ← Fin.sum_univ_eq_sum_range]
  exact norm_sum_ginibreBasis_mul_conj_le Finset.univ z w

/-- Uniform bound `‖scaledGinibreKernel (N - m) √((N - m)/N) z w‖ ≤ N / π` on `ℂ × ℂ`. -/
theorem norm_scaledGinibreKernel_le {N m : ℕ} (hN : 0 < N) (hm : m < N) (z w : ℂ) :
    ‖scaledGinibreKernel (N - m) (Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ))) z w‖ ≤
      (N : ℝ) / Real.pi := by
  rw [scaledGinibreKernel_eq_sum_ginibreBasis hN hm,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))
      (N - m)]
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.1 < N - m)
  have hS :
      (∑ j : Fin (N - m), ginibreBasis N j.1 z * starRingEnd ℂ (ginibreBasis N j.1 w)) =
      ∑ j ∈ S, ginibreBasis N j.1 z * starRingEnd ℂ (ginibreBasis N j.1 w) := by
    refine Finset.sum_nbij (fun j : Fin (N - m) ↦ ⟨j.1, by omega⟩)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hS]
  exact norm_sum_ginibreBasis_mul_conj_le S z w

private lemma regularizedUpperGamma_mono_nat {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {z : ℝ}
    (hz : 0 < z) :
    Real.regularizedUpperGamma a z ≤ Real.regularizedUpperGamma b z := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact ih.trans (incomplete_gamma_monotone (ha.trans hm) hz).le

/-- Exponential upper-tail bound for `Q(j + 1, N R^2)` across all modes
`j ≤ N - N_c + Nat.floor (M * log N)` when `0 < R < 1` and `1 - R^2 < c < 1`. -/
theorem regularizedUpperGamma_inner_decay {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A > 0, ∃ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ j ≤ N - overcrowdingCount c N + Nat.floor (M * Real.log (N : ℝ)),
        Real.regularizedUpperGamma ((j + 1 : ℕ) : ℝ) ((N : ℝ) * R ^ 2) ≤ A * Real.exp (-ε * N) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hc_pos : 0 < c := by nlinarith
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR0
  let mid : ℝ := (1 - c + R ^ 2) / 2
  have hmid_gt : 1 - c < mid := by dsimp [mid]; linarith
  have hmid_lt : mid < R ^ 2 := by dsimp [mid]; linarith
  have hmid_pos : 0 < mid := h1c.trans hmid_gt
  let δ : ℝ := R ^ 2 / mid - 1
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hmid_pos).mpr hmid_lt)
  let Λ : ℝ := R ^ 2 / (1 - c)
  have hΛ : 1 + δ ≤ Λ := by
    dsimp [δ, Λ]
    rw [add_sub_cancel]
    exact div_le_div_of_nonneg_left hR2.le h1c hmid_gt.le
  obtain ⟨C₁, hC₁, A₀, hA₀, hasymp⟩ := incomplete_gamma_upper_asymp_Icc hδ hΛ
  let ψ₀ : ℝ := (1 + δ) - 1 - Real.log (1 + δ)
  have hψ₀ : 0 < ψ₀ := by
    have hlog_ne : Real.log (1 + δ) ≠ 0 :=
      Real.log_ne_zero.mpr ⟨by linarith, by linarith, by linarith⟩
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log (by linarith)] at hlt
    dsimp [ψ₀]; linarith
  let ε : ℝ := (1 - c) * ψ₀
  have hε : 0 < ε := mul_pos h1c hψ₀
  let A : ℝ := (1 + C₁ * (1 + 1 / δ ^ 2)) / (Real.sqrt (2 * Real.pi) * δ)
  have hA : 0 < A := by positivity
  let gap : ℝ := mid - (1 - c)
  have hgap : 0 < gap := sub_pos.mpr hmid_gt
  let N_lin : ℕ := Nat.ceil (A₀ / (1 - c) + 4 / gap + 2) + 2
  let N_log : ℕ := Nat.ceil ((4 * M / gap) ^ 2 + 2) + 2
  refine ⟨A, hA, ε, hε, max N_lin N_log, fun N hN j hj ↦ ?_⟩
  have hN_lin : N_lin ≤ N := (le_max_left _ _).trans hN
  have hN_log : N_log ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by dsimp [N_lin] at hN_lin; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNR2_pos : 0 < (N : ℝ) * R ^ 2 := mul_pos hN_pos hR2
  let m : ℕ := overcrowdingCount c N
  let J_top : ℕ := N - m + Nat.floor (M * Real.log (N : ℝ)) + 1
  have hm_le : m ≤ N := overcrowdingCount_le_of_le_one hc1.le N
  have hmono :
      Real.regularizedUpperGamma ((j + 1 : ℕ) : ℝ) ((N : ℝ) * R ^ 2) ≤
      Real.regularizedUpperGamma (J_top : ℝ) ((N : ℝ) * R ^ 2) :=
    regularizedUpperGamma_mono_nat (by omega) (by omega) hNR2_pos
  have hm_floor_le : (m : ℝ) ≤ c * (N : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.floor_le (by positivity)
  have hm_floor_gt : c * (N : ℝ) - 1 < (m : ℝ) := by
    dsimp [m]; rw [overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
  have hJ_ge_1c : (1 - c) * (N : ℝ) ≤ (J_top : ℝ) := by
    have hcast :
        (J_top : ℝ) = ((N - m : ℕ) : ℝ) + (Nat.floor (M * Real.log (N : ℝ)) : ℝ) + 1 := by
      dsimp [J_top]; push_cast; ring
    rw [hcast, Nat.cast_sub hm_le]
    have hfl : 0 ≤ (Nat.floor (M * Real.log (N : ℝ)) : ℝ) := Nat.cast_nonneg _
    linarith
  have hJ_le_mid : (J_top : ℝ) ≤ mid * (N : ℝ) := by
    have hlog_sqrt : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
      have h2 : Real.log (Real.sqrt (N : ℝ)) = (1 / 2) * Real.log (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hN_pos]
      linarith [Real.sqrt_pos.mpr hN_pos]
    have hN_log_ge : (4 * M / gap) ^ 2 ≤ (N : ℝ) := by
      have h1 : (4 * M / gap) ^ 2 ≤ (Nat.ceil ((4 * M / gap) ^ 2 + 2) : ℝ) :=
        (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans (Nat.le_ceil _)
      have h2 : (Nat.ceil ((4 * M / gap) ^ 2 + 2) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by dsimp [N_log] at hN_log; omega :
          Nat.ceil ((4 * M / gap) ^ 2 + 2) ≤ N)
      exact h1.trans h2
    have hsqrt_ge : 4 * M / gap ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hN_log_ge
    have hMlog_le : M * Real.log (N : ℝ) ≤ (gap / 2) * (N : ℝ) := by
      calc M * Real.log (N : ℝ) ≤ M * (2 * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_sqrt hM
        _ = (gap / 2) * (4 * M / gap) * Real.sqrt (N : ℝ) := by field_simp [hgap.ne']; ring
        _ ≤ (gap / 2) * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by gcongr
        _ = (gap / 2) * (N : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hN_pos.le]
    have hN_lin_ge : 4 / gap ≤ (N : ℝ) := by
      have h1 : 4 / gap ≤ (Nat.ceil (A₀ / (1 - c) + 4 / gap + 2) : ℝ) :=
        ((le_add_of_nonneg_left (by positivity : 0 ≤ A₀ / (1 - c))).trans
          (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))).trans (Nat.le_ceil _)
      have h2 : (Nat.ceil (A₀ / (1 - c) + 4 / gap + 2) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by dsimp [N_lin] at hN_lin; omega :
          Nat.ceil (A₀ / (1 - c) + 4 / gap + 2) ≤ N)
      exact h1.trans h2
    have hcast :
        (J_top : ℝ) = ((N - m : ℕ) : ℝ) + (Nat.floor (M * Real.log (N : ℝ)) : ℝ) + 1 := by
      dsimp [J_top]; push_cast; ring
    have hfl_le : (Nat.floor (M * Real.log (N : ℝ)) : ℝ) ≤ M * Real.log (N : ℝ) := by
      by_cases h0 : 0 ≤ M * Real.log (N : ℝ)
      · exact Nat.floor_le h0
      · rw [Nat.floor_of_nonpos (le_of_not_ge h0)]
        push Not at h0
        have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
        nlinarith
    rw [hcast, Nat.cast_sub hm_le]
    have h4 : (2 : ℝ) ≤ (gap / 2) * (N : ℝ) := by
      have := ((div_le_iff₀ hgap).mp hN_lin_ge).trans_eq (mul_comm _ _)
      linarith
    have hmid_eq : mid * (N : ℝ) = (1 - c) * (N : ℝ) + gap * (N : ℝ) := by dsimp [gap]; ring
    linarith
  have hJ_A₀ : A₀ ≤ (J_top : ℝ) := by
    have h1 : A₀ / (1 - c) ≤ (N : ℝ) := by
      have ha : A₀ / (1 - c) ≤ (Nat.ceil (A₀ / (1 - c) + 4 / gap + 2) : ℝ) :=
        ((le_add_of_nonneg_right (by positivity : 0 ≤ 4 / gap)).trans
          (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))).trans (Nat.le_ceil _)
      have hb : (Nat.ceil (A₀ / (1 - c) + 4 / gap + 2) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by dsimp [N_lin] at hN_lin; omega :
          Nat.ceil (A₀ / (1 - c) + 4 / gap + 2) ≤ N)
      exact ha.trans hb
    exact ((div_le_iff₀ h1c).mp h1).trans (by linarith)
  have hJ_pos : (0 : ℝ) < (J_top : ℝ) := zero_lt_one.trans_le (hA₀.trans hJ_A₀)
  let lam : ℝ := (N : ℝ) * R ^ 2 / (J_top : ℝ)
  have hlam : lam ∈ Icc (1 + δ) Λ := by
    constructor
    · dsimp [lam, δ]
      rw [add_sub_cancel, div_le_div_iff₀ hmid_pos hJ_pos]
      calc R ^ 2 * (J_top : ℝ) ≤ R ^ 2 * (mid * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hJ_le_mid hR2.le
        _ = (N : ℝ) * R ^ 2 * mid := by ring
    · dsimp [lam, Λ]
      rw [div_le_div_iff₀ hJ_pos h1c]
      calc (N : ℝ) * R ^ 2 * (1 - c) = R ^ 2 * ((1 - c) * (N : ℝ)) := by ring
        _ ≤ R ^ 2 * (J_top : ℝ) := mul_le_mul_of_nonneg_left hJ_ge_1c hR2.le
  have hQ_bd := hasymp hJ_A₀ hlam
  rw [show lam * (J_top : ℝ) = (N : ℝ) * R ^ 2 from div_mul_cancel₀ _ hJ_pos.ne'] at hQ_bd
  have hlam_sub : δ ≤ lam - 1 := by linarith [hlam.1]
  have hlam1_nn : 0 ≤ lam - 1 := by linarith
  have hJ_ge_one : 1 ≤ (J_top : ℝ) := hA₀.trans hJ_A₀
  have hsqrt_J : 1 ≤ Real.sqrt (J_top : ℝ) := Real.one_le_sqrt.mpr hJ_ge_one
  have h_err : 1 / (J_top : ℝ) + 1 / ((J_top : ℝ) * (lam - 1) ^ 2) ≤ 1 + 1 / δ ^ 2 := by
    have h1 : 1 / (J_top : ℝ) ≤ 1 := (div_le_one hJ_pos).mpr hJ_ge_one
    have h2 : δ ^ 2 ≤ (J_top : ℝ) * (lam - 1) ^ 2 := by
      calc δ ^ 2 = 1 * δ ^ 2 := (one_mul _).symm
        _ ≤ (J_top : ℝ) * (lam - 1) ^ 2 := by gcongr
    have h3 : 1 / ((J_top : ℝ) * (lam - 1) ^ 2) ≤ 1 / δ ^ 2 :=
      one_div_le_one_div_of_le (by positivity) h2
    linarith
  have hψ_mono : ψ₀ ≤ lam - 1 - Real.log lam := by
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hlam_pos : 0 < lam := by linarith [hlam.1]
    have hlog : Real.log lam - Real.log (1 + δ) ≤ (lam - (1 + δ)) / (1 + δ) := by
      rw [← Real.log_div hlam_pos.ne' h1δ_pos.ne']
      have hlin : lam / (1 + δ) - 1 = (lam - (1 + δ)) / (1 + δ) := by
        field_simp [h1δ_pos.ne']
      linarith [Real.log_le_sub_one_of_pos (div_pos hlam_pos h1δ_pos)]
    have hdiv_le : (lam - (1 + δ)) / (1 + δ) ≤ lam - (1 + δ) :=
      div_le_self (by linarith [hlam.1]) (by linarith)
    dsimp [ψ₀]; linarith
  have hexp_le : Real.exp (-(J_top : ℝ) * (lam - 1 - Real.log lam)) ≤ Real.exp (-ε * N) := by
    apply Real.exp_le_exp.mpr
    have hmul : ε * (N : ℝ) ≤ (J_top : ℝ) * (lam - 1 - Real.log lam) := by
      calc ε * (N : ℝ) = ((1 - c) * (N : ℝ)) * ψ₀ := by dsimp [ε]; ring
        _ ≤ (J_top : ℝ) * (lam - 1 - Real.log lam) :=
            mul_le_mul hJ_ge_1c hψ_mono hψ₀.le (by positivity)
    linarith
  have hM_le :
      Real.exp (-(J_top : ℝ) * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt (J_top : ℝ)) ≤
      Real.exp (-ε * N) / (Real.sqrt (2 * Real.pi) * δ) := by
    refine div_le_div₀ (Real.exp_nonneg _) hexp_le (by positivity) ?_
    calc Real.sqrt (2 * Real.pi) * δ = Real.sqrt (2 * Real.pi) * δ * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt (J_top : ℝ) := by gcongr
  have hQ_le := (abs_le.mp hQ_bd).2
  let M_a : ℝ := Real.exp (-(J_top : ℝ) * (lam - 1 - Real.log lam)) /
    (Real.sqrt (2 * Real.pi) * (lam - 1) * Real.sqrt (J_top : ℝ))
  have hM_a_nn : 0 ≤ M_a := by dsimp [M_a]; positivity
  calc
    Real.regularizedUpperGamma ((j + 1 : ℕ) : ℝ) ((N : ℝ) * R ^ 2)
        ≤ Real.regularizedUpperGamma (J_top : ℝ) ((N : ℝ) * R ^ 2) := hmono
    _ ≤ M_a * (1 + C₁ * (1 / (J_top : ℝ) + 1 / ((J_top : ℝ) * (lam - 1) ^ 2))) := by
        dsimp [M_a]; linarith
    _ ≤ M_a * (1 + C₁ * (1 + 1 / δ ^ 2)) := by gcongr
    _ ≤ (Real.exp (-ε * N) / (Real.sqrt (2 * Real.pi) * δ)) * (1 + C₁ * (1 + 1 / δ ^ 2)) := by
        gcongr
    _ = A * Real.exp (-ε * N) := by dsimp [A]; ring

/-- Polynomial-times-exponential absorption bound:
`N^m exp(-η N) ≤ (m! / (η/2)^m) exp(-(η/2) N)` for `η > 0`. -/
theorem pow_mul_exp_neg_le_factorial_mul_exp_half {η : ℝ} (hη : 0 < η) (m N : ℕ) :
    (N : ℝ) ^ m * Real.exp (-η * (N : ℝ)) ≤
      ((m.factorial : ℝ) / (η / 2) ^ m) * Real.exp (-(η / 2) * (N : ℝ)) := by
  have hx : 0 ≤ (η / 2) * (N : ℝ) := by positivity
  have h1 := Real.pow_div_factorial_le_exp ((η / 2) * (N : ℝ)) hx m
  have h2 : ((η / 2) * (N : ℝ)) ^ m * Real.exp (-(η / 2) * (N : ℝ)) ≤ (m.factorial : ℝ) := by
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hexp1 : Real.exp ((η / 2) * (N : ℝ)) * Real.exp (-(η / 2) * (N : ℝ)) = 1 := by
      rw [← Real.exp_add, show (η / 2) * (N : ℝ) + -(η / 2) * (N : ℝ) = 0 by ring, Real.exp_zero]
    calc ((η / 2) * (N : ℝ)) ^ m * Real.exp (-(η / 2) * (N : ℝ))
        ≤ Real.exp ((η / 2) * (N : ℝ)) * (m.factorial : ℝ) * Real.exp (-(η / 2) * (N : ℝ)) := by
          gcongr; exact (div_le_iff₀ hfac).mp h1
      _ = (m.factorial : ℝ) *
            (Real.exp ((η / 2) * (N : ℝ)) * Real.exp (-(η / 2) * (N : ℝ))) := by ring
      _ = (m.factorial : ℝ) := by rw [hexp1, mul_one]
  rw [mul_pow] at h2
  have hpos : 0 < (η / 2) ^ m := by positivity
  have h3 : (N : ℝ) ^ m * Real.exp (-(η / 2) * (N : ℝ)) ≤ (m.factorial : ℝ) / (η / 2) ^ m := by
    rw [le_div_iff₀ hpos]; linarith
  calc (N : ℝ) ^ m * Real.exp (-η * (N : ℝ))
      = ((N : ℝ) ^ m * Real.exp (-(η / 2) * (N : ℝ))) * Real.exp (-(η / 2) * (N : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ ((m.factorial : ℝ) / (η / 2) ^ m) * Real.exp (-(η / 2) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)

/-- Mode-by-mode kernel comparison inside the disk `D(0, R)`:
for `0 < R < 1`, `1 - R^2 < c < 1`, on `{|z|, |w| < R}` the difference between
`ginibreInnerSubsetKernel N R (groundSubset hm).1 z w` and
`scaledGinibreKernel (N - N_c) √((N - N_c)/N) z w` decays exponentially in `N`. -/
theorem innerSubsetKernel_ground_sub_scaled_le {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c < 1) :
    ∃ C > 0, ∃ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (hm : overcrowdingCount c N ≤ N),
      ∀ z w : ℂ, ‖z‖ < R → ‖w‖ < R →
        ‖ginibreInnerSubsetKernel N R (groundSubset hm).1 z w -
          scaledGinibreKernel (N - overcrowdingCount c N)
            (Real.sqrt (((N : ℝ) - (overcrowdingCount c N : ℝ)) / (N : ℝ))) z w‖ ≤
          C * Real.exp (-ε * (N : ℝ)) := by
  obtain ⟨A, hA, ε₀, hε₀, N₁, hdecay⟩ :=
    regularizedUpperGamma_inner_decay hR0 hR1 hc0 hc1 0 le_rfl
  let N_c1 : ℕ := Nat.ceil (1 / (1 - c)) + 1
  let N_q : ℕ := Nat.ceil (Real.log (2 * A) / ε₀) + 1
  have hε_half : 0 < ε₀ / 2 := half_pos hε₀
  let C : ℝ := 2 * A / Real.pi * (1 / (ε₀ / 2))
  refine ⟨C, by positivity, ε₀ / 2, hε_half, max N₁ (max N_c1 N_q), fun N hN hm z w hz hw ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNc1 : N_c1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNq : N_q ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN0 : 0 < N := by dsimp [N_c1] at hNc1; omega
  have hm_lt : overcrowdingCount c N < N := by
    have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have h1 : 1 / (1 - c) ≤ (N : ℝ) := by
      have hceil : 1 / (1 - c) ≤ (Nat.ceil (1 / (1 - c)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (1 / (1 - c)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by dsimp [N_c1] at hNc1; omega : Nat.ceil (1 / (1 - c)) ≤ N)
      exact hceil.trans hle
    have hge : 1 ≤ (1 - c) * (N : ℝ) := (div_le_iff₀ h1c).mp h1 |>.trans_eq (mul_comm _ _)
    have hfl : (overcrowdingCount c N : ℝ) ≤ c * (N : ℝ) := by
      rw [overcrowdingCount_def]; exact Nat.floor_le (by
        have hc_pos : 0 < c := by nlinarith
        positivity)
    have hlt : (overcrowdingCount c N : ℝ) < (N : ℝ) := by linarith
    exact Nat.cast_lt.mp hlt
  rw [ginibreInnerSubsetKernel_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hz, hw⟩ h),
    scaledGinibreKernel_eq_sum_ginibreBasis hN0 hm_lt]
  let S_in : Finset (Fin N) := Finset.univ \ (groundSubset hm).1
  have hS_in : ∀ j : Fin N, j ∈ S_in ↔ j.1 < N - overcrowdingCount c N := by
    intro j
    simp only [S_in, Finset.mem_sdiff, Finset.mem_univ, true_and, groundSubset_val_eq_filter,
      Finset.mem_filter, not_le]
  have hsum_in :
      (∑ j ∈ S_in, ginibreInnerMode N j.1 R z * starRingEnd ℂ (ginibreInnerMode N j.1 R w)) =
      ∑ j ∈ Finset.range (N - overcrowdingCount c N),
        ginibreInnerMode N j R z * starRingEnd ℂ (ginibreInnerMode N j R w) := by
    refine (Finset.sum_nbij (fun j : Fin N ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr ((hS_in j).mp hj))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
        (hS_in _).mpr (Finset.mem_range.mp hj), rfl⟩)
      (fun _ _ ↦ rfl))
  rw [hsum_in, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range (N - overcrowdingCount c N),
      ‖ginibreInnerMode N j R z * starRingEnd ℂ (ginibreInnerMode N j R w) -
        ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)‖ ≤
      2 * A * Real.exp (-ε₀ * (N : ℝ)) * (‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖) := by
    intro j hj
    have hj_lt : j < N - overcrowdingCount c N := Finset.mem_range.mp hj
    have hQ_le : Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) ≤
        A * Real.exp (-ε₀ * (N : ℝ)) := by
      have h0 := hdecay N hN1 j (by simp only [zero_mul, Nat.floor_zero, add_zero]; omega)
      exact_mod_cast h0
    have hQ_half : Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) ≤ 1 / 2 := by
      refine hQ_le.trans ?_
      have hlog : Real.log (2 * A) ≤ ε₀ * (N : ℝ) := by
        have h1 : Real.log (2 * A) / ε₀ ≤ (N : ℝ) := by
          have hc : Real.log (2 * A) / ε₀ ≤ (Nat.ceil (Real.log (2 * A) / ε₀) : ℝ) := Nat.le_ceil _
          have hn : (Nat.ceil (Real.log (2 * A) / ε₀) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (by dsimp [N_q] at hNq; omega : Nat.ceil (Real.log (2 * A) / ε₀) ≤ N)
          exact hc.trans hn
        exact ((div_le_iff₀ hε₀).mp h1).trans_eq (mul_comm _ _)
      have h2A_le : 2 * A ≤ Real.exp (ε₀ * (N : ℝ)) := by
        by_cases h2A : 0 < 2 * A
        · rw [← Real.log_le_iff_le_exp h2A]; exact hlog
        · linarith [Real.exp_pos (ε₀ * (N : ℝ))]
      have hexp_pos : Real.exp (ε₀ * (N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have hexp_neg : Real.exp (-ε₀ * (N : ℝ)) = (Real.exp (ε₀ * (N : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp_neg]
      calc A * (Real.exp (ε₀ * (N : ℝ)))⁻¹
          = (1 / 2) * (2 * A) * (Real.exp (ε₀ * (N : ℝ)))⁻¹ := by ring
        _ ≤ (1 / 2) * Real.exp (ε₀ * (N : ℝ)) * (Real.exp (ε₀ * (N : ℝ)))⁻¹ := by gcongr
        _ = 1 / 2 := by rw [mul_assoc, mul_inv_cancel₀ hexp_pos, mul_one]
    have h1Q_pos : 0 < 1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) := by
      linarith
    have heq_term :
        ginibreInnerMode N j R z * starRingEnd ℂ (ginibreInnerMode N j R w) -
          ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w) =
        Complex.ofReal (Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) /
          (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))) *
          (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)) := by
      rw [ginibreInnerMode_eq_smul_ginibreBasis hN0 j hR0,
        ginibreInnerMode_eq_smul_ginibreBasis hN0 j hR0, map_mul, Complex.conj_ofReal]
      have hsq :
          Complex.ofReal (Real.sqrt
              (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)))⁻¹ *
            Complex.ofReal (Real.sqrt
              (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)))⁻¹ =
          Complex.ofReal
            (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h1Q_pos.le]
      have hsub1 :
          (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2))⁻¹ - 1 =
          Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) /
            (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)) := by
        field_simp [h1Q_pos.ne']; ring
      have hmain :
          (Complex.ofReal (Real.sqrt
              (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)))⁻¹ *
              ginibreBasis N j z) *
            (Complex.ofReal (Real.sqrt
              (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)))⁻¹ *
              starRingEnd ℂ (ginibreBasis N j w)) -
            ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w) =
          (Complex.ofReal (Real.sqrt
              (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)))⁻¹ *
            Complex.ofReal (Real.sqrt
              (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)))⁻¹ - 1) *
            (ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)) := by ring
      rw [hmain, hsq, ← Complex.ofReal_one, ← Complex.ofReal_sub, hsub1]
    rw [heq_term, norm_mul, norm_mul, starRingEnd_apply, norm_star, Complex.norm_real]
    have hQ_nn : 0 ≤ Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) :=
      Real.regularizedUpperGamma_nonneg _ _
    rw [Real.norm_of_nonneg (div_nonneg hQ_nn h1Q_pos.le)]
    have hratio_le :
        Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) /
          (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)) ≤
        2 * A * Real.exp (-ε₀ * (N : ℝ)) := by
      have h1 :
          Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) /
            (1 - Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2)) ≤
          Real.regularizedUpperGamma ((j : ℝ) + 1) ((N : ℝ) * R ^ 2) / (1 / 2) :=
        div_le_div_of_nonneg_left hQ_nn (by norm_num) (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_right hratio_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum_cs :
      ∑ j ∈ Finset.range (N - overcrowdingCount c N),
        ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖ ≤ (N : ℝ) / Real.pi := by
    let S_sub : Finset (Fin N) :=
      Finset.univ.filter (fun j : Fin N ↦ j.1 < N - overcrowdingCount c N)
    have hS_sub :
        (∑ j ∈ Finset.range (N - overcrowdingCount c N),
          ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖) =
        ∑ j ∈ S_sub, ‖ginibreBasis N j.1 z‖ * ‖ginibreBasis N j.1 w‖ := by
      symm
      refine Finset.sum_nbij (fun j : Fin N ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hS_sub]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_sub
      (fun j ↦ ‖ginibreBasis N j.1 z‖) (fun j ↦ ‖ginibreBasis N j.1 w‖)
    have hprod_le :
        (∑ j ∈ S_sub, ‖ginibreBasis N j.1 z‖ ^ 2) *
          (∑ j ∈ S_sub, ‖ginibreBasis N j.1 w‖ ^ 2) ≤ ((N : ℝ) / Real.pi) ^ 2 := by
      rw [sq]
      exact mul_le_mul (sum_norm_sq_ginibreBasis_le S_sub z) (sum_norm_sq_ginibreBasis_le S_sub w)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    exact (Real.le_sqrt_of_sq_le (hcs.trans hprod_le)).trans_eq
      (Real.sqrt_sq (div_nonneg (Nat.cast_nonneg N) Real.pi_nonneg))
  have hpow := pow_mul_exp_neg_le_factorial_mul_exp_half hε₀ 1 N
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpow
  calc
    ‖∑ j ∈ Finset.range (N - overcrowdingCount c N),
        (ginibreInnerMode N j R z * starRingEnd ℂ (ginibreInnerMode N j R w) -
          ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w))‖
        ≤ ∑ j ∈ Finset.range (N - overcrowdingCount c N),
            ‖ginibreInnerMode N j R z * starRingEnd ℂ (ginibreInnerMode N j R w) -
              ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (N - overcrowdingCount c N),
          2 * A * Real.exp (-ε₀ * (N : ℝ)) * (‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖) :=
        Finset.sum_le_sum hterm
    _ = 2 * A * Real.exp (-ε₀ * (N : ℝ)) *
          ∑ j ∈ Finset.range (N - overcrowdingCount c N),
            ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * A * Real.exp (-ε₀ * (N : ℝ)) * ((N : ℝ) / Real.pi) :=
        mul_le_mul_of_nonneg_left hsum_cs (by positivity)
    _ = (2 * A / Real.pi) * ((N : ℝ) * Real.exp (-ε₀ * (N : ℝ))) := by ring
    _ ≤ (2 * A / Real.pi) * ((1 / (ε₀ / 2)) * Real.exp (-(ε₀ / 2) * (N : ℝ))) := by gcongr
    _ = C * Real.exp (-(ε₀ / 2) * (N : ℝ)) := by dsimp [C]; ring

/-- Exponential decay of the missing low-mode tail `∑ j < N - N_c, ψ_j(z) conj(ψ_j(w))` in the
exterior region `{|z|, |w| > R + ε}` for `0 < R`, `1 - R^2 < c ≤ 1`, and `0 < ε`. -/
theorem outer_low_modes_decay {R c ε : ℝ} (hR0 : 0 < R)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (hε : 0 < ε) :
    ∃ η₁ > 0, ∀ {N : ℕ}, 0 < N → ∀ z w : ℂ, R + ε < ‖z‖ → R + ε < ‖w‖ →
      ‖∑ j ∈ Finset.range (N - overcrowdingCount c N),
          ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)‖ ≤
        ((N : ℝ) / Real.pi) * Real.exp (-η₁ * (N : ℝ)) := by
  have hRε_pos : 0 < R + ε := by linarith
  have hR2_lt_Rε2 : R ^ 2 < (R + ε) ^ 2 := by nlinarith
  let c₀ : ℝ := R ^ 2
  have hc₀_pos : 0 < c₀ := sq_pos_of_pos hR0
  have hc₀_lt : c₀ < (R + ε) ^ 2 := hR2_lt_Rε2
  let u : ℝ := (R + ε) ^ 2 / c₀
  have hu_gt : 1 < u := (one_lt_div hc₀_pos).mpr hc₀_lt
  let ψ : ℝ := u - 1 - Real.log u
  have hψ_pos : 0 < ψ := by
    have hlog_ne : Real.log u ≠ 0 := Real.log_ne_zero.mpr ⟨by linarith, hu_gt.ne', by linarith⟩
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log (by linarith)] at hlt
    dsimp [ψ]; linarith
  refine ⟨c₀ * ψ, mul_pos hc₀_pos hψ_pos, fun {N} hN z w hz hw ↦ ?_⟩
  rcases hc1.eq_or_lt with rfl | hc_lt
  · have hmN : overcrowdingCount 1 N = N := by
      rw [overcrowdingCount_def, one_mul, Nat.floor_natCast]
    rw [hmN, Nat.sub_self, Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let m : ℕ := overcrowdingCount c N
    have hlow_sum : ∀ x : ℂ, R + ε < ‖x‖ →
        ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j x‖ ^ 2 ≤
          ((N : ℝ) / Real.pi) * Real.exp (-(c₀ * ψ) * (N : ℝ)) := by
      intro x hx
      have hterm_le : ∀ j ∈ Finset.range (N - m),
          ‖ginibreBasis N j x‖ ^ 2 ≤
            ((N : ℝ) / Real.pi) * Real.exp (-((N : ℝ) * (R + ε) ^ 2)) *
              Real.exp ((N : ℝ) * c₀ * Real.log u) *
              ((((N : ℝ) * c₀) ^ j / (j.factorial : ℝ))) := by
        intro j hj
        have hj_lt : j < N - m := Finset.mem_range.mp hj
        have hj_real : (j : ℝ) < (1 - c) * (N : ℝ) := by
          have hm_gt : c * (N : ℝ) - 1 < (m : ℝ) := by
            dsimp [m]; rw [overcrowdingCount_def]; exact Nat.sub_one_lt_floor _
          have hm_le : m ≤ N := overcrowdingCount_le_of_le_one hc_lt.le N
          have hj_le_Nm : j + 1 ≤ N - m := hj_lt
          have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((N - m : ℕ) : ℝ) := Nat.cast_le.mpr hj_le_Nm
          rw [Nat.cast_sub hm_le] at hcast
          push_cast at hcast
          linarith
        have hj_c₀ : (j : ℝ) ≤ (N : ℝ) * c₀ := by
          have h1 : (1 - c) * (N : ℝ) ≤ c₀ * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (by dsimp [c₀]; linarith) hN_pos.le
          linarith
        have hj_Rε : (j : ℝ) ≤ (N : ℝ) * (R + ε) ^ 2 :=
          hj_c₀.trans (mul_le_mul_of_nonneg_left hc₀_lt.le hN_pos.le)
        have hmono_x :
            ((N : ℝ) * ‖x‖ ^ 2) ^ j * Real.exp (-((N : ℝ) * ‖x‖ ^ 2)) ≤
            ((N : ℝ) * (R + ε) ^ 2) ^ j * Real.exp (-((N : ℝ) * (R + ε) ^ 2)) := by
          have ha : 0 < (N : ℝ) * (R + ε) ^ 2 := by positivity
          have hab : (N : ℝ) * (R + ε) ^ 2 ≤ (N : ℝ) * ‖x‖ ^ 2 := by gcongr
          have hb : 0 < (N : ℝ) * ‖x‖ ^ 2 := ha.trans_le hab
          have h1 : ((N : ℝ) * ‖x‖ ^ 2) / ((N : ℝ) * (R + ε) ^ 2) ≤
              Real.exp ((((N : ℝ) * ‖x‖ ^ 2) - ((N : ℝ) * (R + ε) ^ 2)) /
                ((N : ℝ) * (R + ε) ^ 2)) := by
            rw [show ((N : ℝ) * ‖x‖ ^ 2) / ((N : ℝ) * (R + ε) ^ 2) =
                1 + (((N : ℝ) * ‖x‖ ^ 2) - ((N : ℝ) * (R + ε) ^ 2)) /
                  ((N : ℝ) * (R + ε) ^ 2) by field_simp [ha.ne']; ring, add_comm]
            exact Real.add_one_le_exp _
          have h2 :
              (((N : ℝ) * ‖x‖ ^ 2) / ((N : ℝ) * (R + ε) ^ 2)) ^ j ≤
              Real.exp ((j : ℝ) * ((((N : ℝ) * ‖x‖ ^ 2) - ((N : ℝ) * (R + ε) ^ 2)) /
                ((N : ℝ) * (R + ε) ^ 2))) := by
            calc (((N : ℝ) * ‖x‖ ^ 2) / ((N : ℝ) * (R + ε) ^ 2)) ^ j
                ≤ (Real.exp ((((N : ℝ) * ‖x‖ ^ 2) - ((N : ℝ) * (R + ε) ^ 2)) /
                    ((N : ℝ) * (R + ε) ^ 2))) ^ j :=
                  pow_le_pow_left₀ (div_nonneg hb.le ha.le) h1 j
              _ = Real.exp ((j : ℝ) * ((((N : ℝ) * ‖x‖ ^ 2) - ((N : ℝ) * (R + ε) ^ 2)) /
                    ((N : ℝ) * (R + ε) ^ 2))) := by rw [← Real.exp_nat_mul]
          have h3 :
              (j : ℝ) * ((((N : ℝ) * ‖x‖ ^ 2) - ((N : ℝ) * (R + ε) ^ 2)) /
                ((N : ℝ) * (R + ε) ^ 2)) ≤
              ((N : ℝ) * ‖x‖ ^ 2) - ((N : ℝ) * (R + ε) ^ 2) := by
            rw [mul_div_assoc', div_le_iff₀ ha]
            exact (mul_le_mul_of_nonneg_right hj_Rε (sub_nonneg.mpr hab)).trans_eq (mul_comm _ _)
          have h4 :
              ((N : ℝ) * ‖x‖ ^ 2) ^ j ≤
              ((N : ℝ) * (R + ε) ^ 2) ^ j *
                Real.exp (((N : ℝ) * ‖x‖ ^ 2) - ((N : ℝ) * (R + ε) ^ 2)) := by
            have h23 := h2.trans (Real.exp_le_exp.mpr h3)
            rw [div_pow] at h23
            exact (div_le_iff₀ (pow_pos ha j)).mp h23 |>.trans_eq (mul_comm _ _)
          calc ((N : ℝ) * ‖x‖ ^ 2) ^ j * Real.exp (-((N : ℝ) * ‖x‖ ^ 2))
              ≤ (((N : ℝ) * (R + ε) ^ 2) ^ j *
                  Real.exp (((N : ℝ) * ‖x‖ ^ 2) - ((N : ℝ) * (R + ε) ^ 2))) *
                  Real.exp (-((N : ℝ) * ‖x‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
            _ = ((N : ℝ) * (R + ε) ^ 2) ^ j * Real.exp (-((N : ℝ) * (R + ε) ^ 2)) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have hu_pow : u ^ j ≤ Real.exp ((N : ℝ) * c₀ * Real.log u) := by
          have hlog_u : 0 ≤ Real.log u := (Real.log_pos hu_gt).le
          rw [← Real.rpow_natCast u j, Real.rpow_def_of_pos (zero_lt_one.trans hu_gt),
            Real.exp_le_exp]
          calc Real.log u * (j : ℝ) ≤ Real.log u * ((N : ℝ) * c₀) :=
                mul_le_mul_of_nonneg_left hj_c₀ hlog_u
            _ = (N : ℝ) * c₀ * Real.log u := by ring
        have hRε_split : ((N : ℝ) * (R + ε) ^ 2) ^ j = u ^ j * ((N : ℝ) * c₀) ^ j := by
          rw [← mul_pow]; congr 1; dsimp [u]; field_simp [hc₀_pos.ne']
        rw [norm_sq_ginibreBasis, show -(N : ℝ) * ‖x‖ ^ 2 = -((N : ℝ) * ‖x‖ ^ 2) by ring]
        calc
          ((N : ℝ) / Real.pi) *
              ((((N : ℝ) * ‖x‖ ^ 2) ^ j / (j.factorial : ℝ)) * Real.exp (-((N : ℝ) * ‖x‖ ^ 2)))
              = ((N : ℝ) / Real.pi) / (j.factorial : ℝ) *
                  (((N : ℝ) * ‖x‖ ^ 2) ^ j * Real.exp (-((N : ℝ) * ‖x‖ ^ 2))) := by ring
          _ ≤ ((N : ℝ) / Real.pi) / (j.factorial : ℝ) *
                (((N : ℝ) * (R + ε) ^ 2) ^ j * Real.exp (-((N : ℝ) * (R + ε) ^ 2))) := by
              gcongr
          _ = ((N : ℝ) / Real.pi) * Real.exp (-((N : ℝ) * (R + ε) ^ 2)) * u ^ j *
                (((N : ℝ) * c₀) ^ j / (j.factorial : ℝ)) := by
              rw [hRε_split]; ring
          _ ≤ ((N : ℝ) / Real.pi) * Real.exp (-((N : ℝ) * (R + ε) ^ 2)) *
                Real.exp ((N : ℝ) * c₀ * Real.log u) *
                (((N : ℝ) * c₀) ^ j / (j.factorial : ℝ)) := by
              gcongr
      calc
        ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j x‖ ^ 2
            ≤ ∑ j ∈ Finset.range (N - m),
                ((N : ℝ) / Real.pi) * Real.exp (-((N : ℝ) * (R + ε) ^ 2)) *
                  Real.exp ((N : ℝ) * c₀ * Real.log u) *
                  (((N : ℝ) * c₀) ^ j / (j.factorial : ℝ)) :=
              Finset.sum_le_sum hterm_le
        _ = ((N : ℝ) / Real.pi) * Real.exp (-((N : ℝ) * (R + ε) ^ 2)) *
              Real.exp ((N : ℝ) * c₀ * Real.log u) *
              ∑ j ∈ Finset.range (N - m), ((N : ℝ) * c₀) ^ j / (j.factorial : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((N : ℝ) / Real.pi) * Real.exp (-((N : ℝ) * (R + ε) ^ 2)) *
              Real.exp ((N : ℝ) * c₀ * Real.log u) * Real.exp ((N : ℝ) * c₀) := by
            gcongr
            exact Real.sum_le_exp_of_nonneg (by positivity) (N - m)
        _ = ((N : ℝ) / Real.pi) * Real.exp (-(c₀ * ψ) * (N : ℝ)) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
            congr 2
            dsimp [ψ, u]
            have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
            field_simp [hc₀_ne]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N - m))
      (fun j ↦ ‖ginibreBasis N j z‖) (fun j ↦ ‖ginibreBasis N j w‖)
    have hprod_le :
        (∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ ^ 2) *
          (∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j w‖ ^ 2) ≤
        (((N : ℝ) / Real.pi) * Real.exp (-(c₀ * ψ) * (N : ℝ))) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hlow_sum z hz) (hlow_sum w hw)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    have hsq_sum :
        ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖ =
        Real.sqrt ((∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖) ^ 2) :=
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm
    calc
      ‖∑ j ∈ Finset.range (N - m), ginibreBasis N j z * starRingEnd ℂ (ginibreBasis N j w)‖
          ≤ ∑ j ∈ Finset.range (N - m), ‖ginibreBasis N j z‖ * ‖ginibreBasis N j w‖ := by
            refine (norm_sum_le _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, starRingEnd_apply, norm_star]
      _ ≤ ((N : ℝ) / Real.pi) * Real.exp (-(c₀ * ψ) * (N : ℝ)) := by
          rw [← Real.sqrt_sq (by positivity :
            0 ≤ ((N : ℝ) / Real.pi) * Real.exp (-(c₀ * ψ) * (N : ℝ))), hsq_sum]
          exact Real.sqrt_le_sqrt (hcs.trans hprod_le)

/-- Stirling-based polynomial lower bound `Q(⌊N R^2⌋ + 1, N R^2) ≥ e^{-2} / √(2 π N)` for
`0 < R ≤ 1` and `1 ≤ N R^2`. -/
theorem regularizedUpperGamma_floor_ge {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {N : ℕ}
    (hNR2 : 1 ≤ (N : ℝ) * R ^ 2) :
    Real.exp (-2) / (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)) ≤
      Real.regularizedUpperGamma ((Nat.floor ((N : ℝ) * R ^ 2) + 1 : ℕ) : ℝ)
        ((N : ℝ) * R ^ 2) := by
  let n₀ : ℕ := Nat.floor ((N : ℝ) * R ^ 2)
  have hn₀_ge1 : 1 ≤ n₀ := Nat.le_floor (by simpa using hNR2)
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_ge1
  have hn₀_le : (n₀ : ℝ) ≤ (N : ℝ) * R ^ 2 := Nat.floor_le (by positivity)
  have hlt_n₀ : (N : ℝ) * R ^ 2 < (n₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN_gt
    · norm_num at hNR2
    · exact Nat.cast_pos.mpr hN_gt
  have hNR2_pos : 0 < (N : ℝ) * R ^ 2 := mul_pos hN_pos (sq_pos_of_pos hR)
  have hseries := series_rep_of_incomplete (n := n₀ + 1) (by omega) hNR2_pos
  have hterm :
      Real.exp (-((N : ℝ) * R ^ 2)) * (((N : ℝ) * R ^ 2) ^ n₀ / (n₀.factorial : ℝ)) ≤
      Real.regularizedUpperGamma ((n₀ + 1 : ℕ) : ℝ) ((N : ℝ) * R ^ 2) := by
    rw [hseries]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    exact Finset.single_le_sum
      (f := fun k ↦ ((N : ℝ) * R ^ 2) ^ k / (k.factorial : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n₀))
  have hstirl :
      (n₀.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi) * (n₀ : ℝ) ^ n₀ * Real.sqrt (n₀ : ℝ) *
        Real.exp (-(n₀ : ℝ)) * Real.exp 1 := by
    have hgam := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hn₀_pos
    have hfac : (n₀.factorial : ℝ) = (n₀ : ℝ) * Real.Gamma (n₀ : ℝ) := by
      rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn₀_pos.ne']
    have hrpow : (n₀ : ℝ) ^ ((n₀ : ℝ) - 1 / 2) * (n₀ : ℝ) = (n₀ : ℝ) ^ n₀ * Real.sqrt (n₀ : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n₀ : ℝ) n₀, ← Real.rpow_add hn₀_pos]
      conv_lhs => arg 2; rw [← Real.rpow_one (n₀ : ℝ)]
      rw [← Real.rpow_add hn₀_pos]
      congr 1; ring
    have hexp_12 : Real.exp (1 / (12 * (n₀ : ℝ))) ≤ Real.exp 1 := by
      have hn₀_one : (1 : ℝ) ≤ (n₀ : ℝ) := Nat.one_le_cast.mpr hn₀_ge1
      apply Real.exp_le_exp.mpr
      rw [div_le_one (by positivity)]; linarith
    rw [hfac]
    calc (n₀ : ℝ) * Real.Gamma (n₀ : ℝ)
        ≤ (n₀ : ℝ) * (Real.sqrt (2 * Real.pi) * (n₀ : ℝ) ^ ((n₀ : ℝ) - 1 / 2) *
            Real.exp (-(n₀ : ℝ)) * Real.exp (1 / (12 * (n₀ : ℝ)))) := by gcongr
      _ = Real.sqrt (2 * Real.pi) * ((n₀ : ℝ) ^ ((n₀ : ℝ) - 1 / 2) * (n₀ : ℝ)) *
            Real.exp (-(n₀ : ℝ)) * Real.exp (1 / (12 * (n₀ : ℝ))) := by ring
      _ = Real.sqrt (2 * Real.pi) * (n₀ : ℝ) ^ n₀ * Real.sqrt (n₀ : ℝ) *
            Real.exp (-(n₀ : ℝ)) * Real.exp (1 / (12 * (n₀ : ℝ))) := by rw [hrpow]; ring
      _ ≤ Real.sqrt (2 * Real.pi) * (n₀ : ℝ) ^ n₀ * Real.sqrt (n₀ : ℝ) *
            Real.exp (-(n₀ : ℝ)) * Real.exp 1 := by gcongr
  have hn₀_pow : (n₀ : ℝ) ^ n₀ ≤ ((N : ℝ) * R ^ 2) ^ n₀ :=
    pow_le_pow_left₀ hn₀_pos.le hn₀_le n₀
  have hexp_ge : Real.exp (-(n₀ : ℝ)) * Real.exp (-1) ≤ Real.exp (-((N : ℝ) * R ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  have hsqrt_n₀_le : Real.sqrt (n₀ : ℝ) ≤ Real.sqrt (N : ℝ) := by
    apply Real.sqrt_le_sqrt
    calc (n₀ : ℝ) ≤ (N : ℝ) * R ^ 2 := hn₀_le
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hN_pos.le
      _ = (N : ℝ) := mul_one _
  have hstirl_N : (n₀.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) * ((N : ℝ) * R ^ 2) ^ n₀ *
        Real.exp (-(n₀ : ℝ)) * Real.exp 1 := by
    calc (n₀.factorial : ℝ)
        ≤ Real.sqrt (2 * Real.pi) * (n₀ : ℝ) ^ n₀ * Real.sqrt (n₀ : ℝ) *
            Real.exp (-(n₀ : ℝ)) * Real.exp 1 := hstirl
      _ ≤ Real.sqrt (2 * Real.pi) * ((N : ℝ) * R ^ 2) ^ n₀ * Real.sqrt (N : ℝ) *
            Real.exp (-(n₀ : ℝ)) * Real.exp 1 := by gcongr
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) * ((N : ℝ) * R ^ 2) ^ n₀ *
            Real.exp (-(n₀ : ℝ)) * Real.exp 1 := by ring
  have hfac_pos : (0 : ℝ) < (n₀.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n₀)
  have hden_pos : 0 < Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) := by positivity
  have hdiv :
      Real.exp (-1) * Real.exp (n₀ : ℝ) / (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)) ≤
      ((N : ℝ) * R ^ 2) ^ n₀ / (n₀.factorial : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hfac_pos]
    calc Real.exp (-1) * Real.exp (n₀ : ℝ) * (n₀.factorial : ℝ)
        ≤ Real.exp (-1) * Real.exp (n₀ : ℝ) *
            (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) * ((N : ℝ) * R ^ 2) ^ n₀ *
              Real.exp (-(n₀ : ℝ)) * Real.exp 1) := by gcongr
      _ = ((N : ℝ) * R ^ 2) ^ n₀ * (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)) *
            ((Real.exp (-1) * Real.exp 1) * (Real.exp (n₀ : ℝ) * Real.exp (-(n₀ : ℝ)))) := by ring
      _ = ((N : ℝ) * R ^ 2) ^ n₀ * (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            norm_num
  calc Real.exp (-2) / (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ))
      = (Real.exp (-(n₀ : ℝ)) * Real.exp (-1)) *
          (Real.exp (-1) * Real.exp (n₀ : ℝ) / (Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ))) := by
          have hexp2 : Real.exp (-2 : ℝ) =
              (Real.exp (-(n₀ : ℝ)) * Real.exp (-1)) * (Real.exp (-1) * Real.exp (n₀ : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          rw [hexp2]; ring
    _ ≤ Real.exp (-((N : ℝ) * R ^ 2)) * (((N : ℝ) * R ^ 2) ^ n₀ / (n₀.factorial : ℝ)) := by
          gcongr
    _ ≤ Real.regularizedUpperGamma ((n₀ + 1 : ℕ) : ℝ) ((N : ℝ) * R ^ 2) := hterm

end

end Papers.arxiv_2511_12654
