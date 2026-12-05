module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Pascal Schröter, "Learning
   and Leveraging Anisotropy Parameters in ANOVA Approximation", arXiv:2511.00251,
   https://arxiv.org/abs/2511.00251, DOI: https://doi.org/10.1007/s00041-026-10256-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00251.Defs
public import PaperLib.Probability.Concentration.MatrixChernoff

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Realify

/-!
# Subspace Projection Error Bounds and Noise Coefficient Concentration (`arXiv:2511.00251`)

This module formalizes Section 3 (Part 1) of Felix Bartel and Pascal Schröter, *Learning and
Leveraging Anisotropy Parameters in ANOVA Approximation* (`arXiv:2511.00251`):

1. **Orthogonal Subspace Projection Error Bounds (Lemma `lemma:v1v2`)**:
   - `hilbert_orthogonal_split_error_bounds`: in any complete complex inner product space `E`, if
     `V₁, V₂ : Submodule ℂ E` are orthogonal closed subspaces and `g = g₁ + g₂` with `g₁ ∈ V₁`
     and `g₂ ∈ V₂`, then `‖g₂‖ - ‖f - g‖ ≤ ‖f - V₁.starProjection f‖ ≤ ‖g₂‖ + ‖f - g‖`.
   - `torus_fourier_split_error_bounds` and `torus_fourier_split_error_bounds_of_mem`:
     specialization to `L2Torus d` for nested frequency index sets `I' ⊆ I`.
2. **Deterministic Rayleigh–Ritz Inverse & Noise Variance Bounds**:
   - `gram_inv_diag_bounds`: under the two-sided Loewner conditioning
     `(n / 2) • 1 ≤ Lᴴ * L ≤ (3 * n / 2) • 1`, `Lᴴ * L` is invertible and each diagonal entry of
     `(Lᴴ * L)⁻¹` has real part in `[2 / (3 * n), 2 / n]`.
   - `noise_fourier_coeff_expected_sq_eq`: for zero-mean uncorrelated complex noise `ε` of
     variance `σ ^ 2`, `𝔼_ε[|(lsqrAnovaCoeffs L ε)_k|^2] = σ ^ 2 * Re(((Lᴴ * L)⁻¹)_{k,k})`.
   - `noise_fourier_coeff_expected_sq_conditioned`: combines the two bounds to obtain
     `2 * σ ^ 2 / (3 * n) ≤ 𝔼_ε[|(lsqrAnovaCoeffs L ε)_k|^2] ≤ 2 * σ ^ 2 / n`.
3. **High-Probability Fourier Design Conditioning & Noise Variance Concentration**:
   - `fourier_gram_matrix_loewner_high_prob`: via realification (`Matrix.realify`) and Matrix
     Chernoff trace MGF bounds (`Matrix.integral_trace_exp_smul_sum_le_upper` and
     `Matrix.integral_trace_exp_smul_sum_le_lower`), accounting for the `2`-fold realification
     eigenvalue multiplicity, for `n ≥ 10 |I| (log |I| + t)` i.i.d. uniform points on `Torus d`,
     the Gram matrix `(fourierDesignMatrix X I)ᴴ * fourierDesignMatrix X I` lies in
     `[(n / 2) • 1, (3 * n / 2) • 1]` with probability at least `1 - 2 * exp (-t)`.
   - `noise_fourier_coeff_expected_sq_high_prob`: deduces the noise Fourier coefficient variance
     bounds on the same high-probability event.

## Main declarations

* `Papers.arxiv_2511_00251.hilbert_orthogonal_split_error_bounds`
* `Papers.arxiv_2511_00251.torus_fourier_split_error_bounds`
* `Papers.arxiv_2511_00251.torus_fourier_split_error_bounds_of_mem`
* `Papers.arxiv_2511_00251.gram_inv_diag_bounds`
* `Papers.arxiv_2511_00251.noise_fourier_coeff_expected_sq_eq`
* `Papers.arxiv_2511_00251.noise_fourier_coeff_expected_sq_conditioned`
* `Papers.arxiv_2511_00251.fourier_gram_matrix_loewner_high_prob`
* `Papers.arxiv_2511_00251.noise_fourier_coeff_expected_sq_high_prob`

## Source correspondence

* `main.tex`, Section 3:
  - Lemma `\label{lemma:v1v2}` (lines 1615–1639): `hilbert_orthogonal_split_error_bounds`,
    `torus_fourier_split_error_bounds`, `torus_fourier_split_error_bounds_of_mem`.
  - Unnumbered Lemma (lines 1658–1708): `gram_inv_diag_bounds`,
    `noise_fourier_coeff_expected_sq_eq`, `noise_fourier_coeff_expected_sq_conditioned`,
    `fourier_gram_matrix_loewner_high_prob`, `noise_fourier_coeff_expected_sq_high_prob`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Submodule
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2511_00251

/-- Local normalized Haar measure on `UnitAddCircle`, matching `AddCircleMulti` and `Defs`. -/
local instance : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- Local normalized Haar product probability measure on `Torus d`. -/
local instance instIsProbabilityMeasureTorusNoise (d : ℕ) :
    IsProbabilityMeasure (volume : Measure (Torus d)) := by
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  exact Measure.pi.instIsProbabilityMeasure _

/-! ### 1. Orthogonal Subspace Projection Error Bounds (`lemma:v1v2`) -/

section SubspaceProjectionError

/-- **Lemma `lemma:v1v2` (Hilbert-space form)**: in any complex inner product space `E`,
if `V₁, V₂ : Submodule ℂ E` are orthogonal subspaces admitting orthogonal projections and
`g = g₁ + g₂` with `g₁ ∈ V₁` and `g₂ ∈ V₂`, then
`‖g₂‖ - ‖f - g‖ ≤ ‖f - V₁.starProjection f‖ ≤ ‖g₂‖ + ‖f - g‖`. -/
theorem hilbert_orthogonal_split_error_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V₁ V₂ : Submodule ℂ E)
    [V₁.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]
    (horth : ∀ u ∈ V₁, ∀ v ∈ V₂, inner ℂ u v = 0)
    {f g g₁ g₂ : E} (hg : g = g₁ + g₂) (hg₁ : g₁ ∈ V₁) (hg₂ : g₂ ∈ V₂) :
    ‖g₂‖ - ‖f - g‖ ≤ ‖f - V₁.starProjection f‖ ∧
      ‖f - V₁.starProjection f‖ ≤ ‖g₂‖ + ‖f - g‖ := by
  constructor
  · have hg₁_orth : g₁ ∈ V₂ᗮ := by
      rw [Submodule.mem_orthogonal']
      exact fun v hv => horth g₁ hg₁ v hv
    have hproj_g₁ : V₂.starProjection g₁ = 0 :=
      V₂.eq_starProjection_of_mem_orthogonal (V₂.zero_mem) (by simpa using hg₁_orth)
    have hproj_g₂ : V₂.starProjection g₂ = g₂ :=
      V₂.starProjection_eq_self_iff.mpr hg₂
    have hproj_g : V₂.starProjection g = g₂ := by
      rw [hg, map_add, hproj_g₁, hproj_g₂, zero_add]
    have h1 : ‖g₂ - V₂.starProjection f‖ ≤ ‖f - g‖ := by
      rw [← hproj_g, ← map_sub]
      exact (V₂.norm_starProjection_apply_le (g - f)).trans_eq (norm_sub_rev g f)
    have hinner : inner ℂ (f - V₁.starProjection f - V₂.starProjection f)
        (V₂.starProjection f) = 0 := by
      have hrearr : f - V₁.starProjection f - V₂.starProjection f =
          (f - V₂.starProjection f) - V₁.starProjection f := by abel
      rw [hrearr, inner_sub_left,
        V₂.starProjection_inner_eq_zero f _ (V₂.starProjection_apply_mem f),
        horth _ (V₁.starProjection_apply_mem f) _ (V₂.starProjection_apply_mem f),
        sub_zero]
    have hpyth : ‖f - V₁.starProjection f‖ ^ 2 =
        ‖f - V₁.starProjection f - V₂.starProjection f‖ ^ 2 + ‖V₂.starProjection f‖ ^ 2 := by
      have hsplit : f - V₁.starProjection f =
          (f - V₁.starProjection f - V₂.starProjection f) + V₂.starProjection f := by
        abel
      calc ‖f - V₁.starProjection f‖ ^ 2
          = ‖(f - V₁.starProjection f - V₂.starProjection f) + V₂.starProjection f‖ ^ 2 := by
            rw [← hsplit]
        _ = ‖f - V₁.starProjection f - V₂.starProjection f‖ ^ 2 + ‖V₂.starProjection f‖ ^ 2 := by
            simpa only [sq] using
              norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
                (f - V₁.starProjection f - V₂.starProjection f) (V₂.starProjection f) hinner
    have h2 : ‖V₂.starProjection f‖ ≤ ‖f - V₁.starProjection f‖ := by
      have hsq : ‖V₂.starProjection f‖ ^ 2 ≤ ‖f - V₁.starProjection f‖ ^ 2 := by
        linarith [sq_nonneg ‖f - V₁.starProjection f - V₂.starProjection f‖]
      nlinarith [norm_nonneg (V₂.starProjection f), norm_nonneg (f - V₁.starProjection f)]
    have htri : ‖g₂‖ ≤ ‖g₂ - V₂.starProjection f‖ + ‖V₂.starProjection f‖ := by
      simpa using norm_add_le (g₂ - V₂.starProjection f) (V₂.starProjection f)
    linarith
  · have hmin : ‖f - V₁.starProjection f‖ ≤ ‖f - g₁‖ := by
      rw [V₁.starProjection_minimal f]
      exact ciInf_le ⟨0, fun _ ⟨x, hx⟩ => hx ▸ norm_nonneg _⟩ (⟨g₁, hg₁⟩ : V₁)
    have hfg₁ : f - g₁ = (f - g) + g₂ := by
      rw [hg]; abel
    have htri : ‖f - g₁‖ ≤ ‖g₂‖ + ‖f - g‖ := by
      rw [hfg₁, add_comm]
      exact norm_add_le g₂ (f - g)
    exact hmin.trans htri

private def leftOrthSubmodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : E) : Submodule ℂ E where
  carrier := {z : E | inner ℂ z w = 0}
  zero_mem' := inner_zero_left w
  add_mem' {a b} ha hb := by
    change inner ℂ (a + b) w = 0
    rw [inner_add_left, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change inner ℂ (c • a) w = 0
    rw [inner_smul_left, ha, mul_zero]

private def rightOrthSubmodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : E) : Submodule ℂ E where
  carrier := {w : E | inner ℂ u w = 0}
  zero_mem' := inner_zero_right u
  add_mem' {a b} ha hb := by
    change inner ℂ u (a + b) = 0
    rw [inner_add_right, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change inner ℂ u (c • a) = 0
    rw [inner_smul_right, ha, mul_zero]

private lemma fourierSubspace_mono {d : ℕ} {A B : Set (Fin d → ℤ)} (hAB : A ⊆ B) :
    fourierSubspace (d := d) A ≤ fourierSubspace (d := d) B := by
  rw [fourierSubspace_def, fourierSubspace_def]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono (Set.image_mono hAB))

private lemma fourierSubspace_orthogonal_of_disjoint {d : ℕ} {A B : Set (Fin d → ℤ)}
    (hdisj : Disjoint A B) :
    ∀ u ∈ fourierSubspace (d := d) A, ∀ v ∈ fourierSubspace (d := d) B, inner ℂ u v = 0 := by
  have hgen : ∀ k₁ ∈ A, ∀ k₂ ∈ B,
      inner ℂ (UnitAddTorus.mFourierLp (d := Fin d) 2 k₁)
        (UnitAddTorus.mFourierLp (d := Fin d) 2 k₂) = 0 := by
    intro k₁ hk₁ k₂ hk₂
    have hne : k₁ ≠ k₂ := fun h => Set.disjoint_left.mp hdisj hk₁ (h ▸ hk₂)
    rw [orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier,
      ite_eq_right_iff.mpr fun h => absurd h hne]
  have hspan : ∀ u ∈ Submodule.span ℂ
      ((fun k : Fin d → ℤ => UnitAddTorus.mFourierLp (d := Fin d) 2 k) '' A),
      ∀ v ∈ Submodule.span ℂ
        ((fun k : Fin d → ℤ => UnitAddTorus.mFourierLp (d := Fin d) 2 k) '' B),
      inner ℂ u v = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k₁, hk₁, rfl⟩
      intro v hv
      induction hv using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨k₂, hk₂, rfl⟩
        exact hgen k₁ hk₁ k₂ hk₂
      | zero => simp
      | add x y _ _ ihx ihy => rw [inner_add_right, ihx, ihy, add_zero]
      | smul a x _ ihx => rw [inner_smul_right, ihx, mul_zero]
    | zero => intro _ _; simp
    | add x y _ _ ihx ihy =>
      intro v hv
      rw [inner_add_left, ihx v hv, ihy v hv, add_zero]
    | smul a x _ ihx =>
      intro v hv
      rw [inner_smul_left, ihx v hv, mul_zero]
  intro u hu v hv
  rw [fourierSubspace_def] at hu hv
  have hleft : ∀ w ∈ Submodule.span ℂ
      ((fun k : Fin d → ℤ => UnitAddTorus.mFourierLp (d := Fin d) 2 k) '' B),
      inner ℂ u w = 0 := by
    intro w hw
    have hclosed : IsClosed ((leftOrthSubmodule w : Submodule ℂ (L2Torus d)) : Set (L2Torus d)) :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact Submodule.topologicalClosure_minimal (t := leftOrthSubmodule w) _
      (fun z hz => hspan z hz w hw) hclosed hu
  have hclosed_right :
      IsClosed ((rightOrthSubmodule u : Submodule ℂ (L2Torus d)) : Set (L2Torus d)) :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  exact Submodule.topologicalClosure_minimal (t := rightOrthSubmodule u) _
    hleft hclosed_right hv

private lemma fourierProj_eq_add_diff {d : ℕ} {I' I : Set (Fin d → ℤ)} (hI : I' ⊆ I)
    (h : L2Torus d) :
    fourierProj I h = fourierProj I' h + fourierProj (I \ I') h := by
  rw [fourierProj_def, fourierProj_def, fourierProj_def]
  refine (fourierSubspace I).eq_starProjection_of_mem_orthogonal ?_ ?_
  · exact (fourierSubspace I).add_mem
      (fourierSubspace_mono hI ((fourierSubspace I').starProjection_apply_mem h))
      (fourierSubspace_mono Set.sdiff_subset
        ((fourierSubspace (I \ I')).starProjection_apply_mem h))
  · rw [Submodule.mem_orthogonal']
    intro w hw
    rw [fourierSubspace_def] at hw
    let r := h - ((fourierSubspace I').starProjection h +
      (fourierSubspace (I \ I')).starProjection h)
    have hclosed :
        IsClosed ((rightOrthSubmodule r : Submodule ℂ (L2Torus d)) : Set (L2Torus d)) :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    refine Submodule.topologicalClosure_minimal (t := rightOrthSubmodule r) _ ?_ hclosed hw
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, hk, rfl⟩
      by_cases hk' : k ∈ I'
      · have hmem1 : UnitAddTorus.mFourierLp (d := Fin d) 2 k ∈ fourierSubspace I' := by
          rw [fourierSubspace_def]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hk', rfl⟩)
        have horth2 : inner ℂ ((fourierSubspace (I \ I')).starProjection h)
            (UnitAddTorus.mFourierLp (d := Fin d) 2 k) = 0 :=
          fourierSubspace_orthogonal_of_disjoint disjoint_sdiff_self_left _
            ((fourierSubspace (I \ I')).starProjection_apply_mem h) _ hmem1
        have heq : r = (h - (fourierSubspace I').starProjection h) -
            (fourierSubspace (I \ I')).starProjection h := by
          dsimp only [r]; abel
        change inner ℂ r (UnitAddTorus.mFourierLp (d := Fin d) 2 k) = 0
        rw [heq, inner_sub_left,
          (fourierSubspace I').starProjection_inner_eq_zero h _ hmem1, horth2, sub_zero]
      · have hkdiff : k ∈ I \ I' := ⟨hk, hk'⟩
        have hmem2 : UnitAddTorus.mFourierLp (d := Fin d) 2 k ∈ fourierSubspace (I \ I') := by
          rw [fourierSubspace_def]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hkdiff, rfl⟩)
        have horth1 : inner ℂ ((fourierSubspace I').starProjection h)
            (UnitAddTorus.mFourierLp (d := Fin d) 2 k) = 0 :=
          fourierSubspace_orthogonal_of_disjoint disjoint_sdiff_self_right _
            ((fourierSubspace I').starProjection_apply_mem h) _ hmem2
        have heq : r = (h - (fourierSubspace (I \ I')).starProjection h) -
            (fourierSubspace I').starProjection h := by
          dsimp only [r]; abel
        change inner ℂ r (UnitAddTorus.mFourierLp (d := Fin d) 2 k) = 0
        rw [heq, inner_sub_left,
          (fourierSubspace (I \ I')).starProjection_inner_eq_zero h _ hmem2, horth1, sub_zero]
    | zero => simp
    | add x y _ _ ihx ihy =>
      change inner ℂ r (x + y) = 0
      rw [inner_add_right, ihx, ihy, add_zero]
    | smul a x _ ihx =>
      change inner ℂ r (a • x) = 0
      rw [inner_smul_right, ihx, mul_zero]

/-- **Lemma `lemma:v1v2` (`L²(𝕋ᵈ)` specialization)**: for nested frequency sets `I' ⊆ I` and any
`f, g : L2Torus d`, the orthogonal projection error `‖f - fourierProj I' f‖` is sandwiched by
`‖fourierProj (I \ I') (fourierProj I g)‖ ± ‖f - fourierProj I g‖`. -/
theorem torus_fourier_split_error_bounds {d : ℕ} {I' I : Set (Fin d → ℤ)} (hI : I' ⊆ I)
    (f g : L2Torus d) :
    ‖fourierProj (I \ I') (fourierProj I g)‖ - ‖f - fourierProj I g‖ ≤
        ‖f - fourierProj I' f‖ ∧
      ‖f - fourierProj I' f‖ ≤
        ‖fourierProj (I \ I') (fourierProj I g)‖ + ‖f - fourierProj I g‖ := by
  have hsplit : fourierProj I g =
      fourierProj I' (fourierProj I g) + fourierProj (I \ I') (fourierProj I g) := by
    have h1 := fourierProj_eq_add_diff hI (fourierProj I g)
    have hidem : fourierProj I (fourierProj I g) = fourierProj I g := by
      rw [fourierProj_def]
      exact (fourierSubspace I).starProjection_eq_self_iff.mpr
        ((fourierSubspace I).starProjection_apply_mem g)
    rwa [hidem] at h1
  have hg₁ : fourierProj I' (fourierProj I g) ∈ fourierSubspace I' := by
    rw [fourierProj_def]
    exact (fourierSubspace I').starProjection_apply_mem _
  have hg₂ : fourierProj (I \ I') (fourierProj I g) ∈ fourierSubspace (I \ I') := by
    rw [fourierProj_def]
    exact (fourierSubspace (I \ I')).starProjection_apply_mem _
  simpa only [fourierProj_def] using
    hilbert_orthogonal_split_error_bounds (fourierSubspace I') (fourierSubspace (I \ I'))
      (fourierSubspace_orthogonal_of_disjoint disjoint_sdiff_self_right) hsplit hg₁ hg₂

/-- Corollary of `torus_fourier_split_error_bounds` when `g ∈ fourierSubspace I`. -/
theorem torus_fourier_split_error_bounds_of_mem {d : ℕ} {I' I : Set (Fin d → ℤ)} (hI : I' ⊆ I)
    {f g : L2Torus d} (hg : g ∈ fourierSubspace I) :
    ‖fourierProj (I \ I') g‖ - ‖f - g‖ ≤ ‖f - fourierProj I' f‖ ∧
      ‖f - fourierProj I' f‖ ≤ ‖fourierProj (I \ I') g‖ + ‖f - g‖ := by
  have hproj : fourierProj I g = g := by
    rw [fourierProj_def]
    exact (fourierSubspace I).starProjection_eq_self_iff.mpr hg
  simpa only [hproj] using torus_fourier_split_error_bounds hI f g

end SubspaceProjectionError

/-! ### 2. Deterministic Rayleigh–Ritz Inverse & Noise Variance Bounds -/

section DeterministicGramAndNoise

private lemma integrable_finset_sum_complex {ι Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} (s : Finset ι) {f : ι → Ω' → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {ι Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} (s : Finset ι) {f : ι → Ω' → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂ν = ∑ i ∈ s, ∫ ω, f i ω ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s'))
      (integrable_finset_sum_complex s' fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma posDef_real_smul_one {I : Type*} [Finite I] [DecidableEq I] {c : ℝ}
    (hc : 0 < c) : ((c • (1 : Matrix I I ℂ))).PosDef := by
  let _ : Fintype I := Fintype.ofFinite I
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul]
    have hpos : 0 < (star z ⬝ᵥ z).re := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_pos' (fun i _ => ?_) ?_
      · rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
        refine ⟨i, mem_univ i, ?_⟩
        rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_pos.mpr hi
    have him : 0 = ((c : ℂ) * (star z ⬝ᵥ z)).im := by
      simp [dotProduct, Pi.star_apply, mul_comm, Complex.mul_conj]
    have hre : 0 < ((c : ℂ) * (star z ⬝ᵥ z)).re := by
      simp [Complex.mul_re, mul_pos hc hpos]
    refine lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨hre.le, him⟩) ?_
    intro heq
    have hre0 := congrArg Complex.re heq
    rw [Complex.zero_re] at hre0
    linarith

private lemma inv_real_smul_one {I : Type*} [Fintype I] [DecidableEq I] {c : ℝ}
    (hc : c ≠ 0) : ((c • (1 : Matrix I I ℂ)))⁻¹ = (c⁻¹ : ℝ) • (1 : Matrix I I ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, mul_one]

private lemma star_single_dot_mulVec_single {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (k : I) :
    star (Pi.single k (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single k 1) = A k k := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- **Rayleigh–Ritz diagonal inverse bounds**: if `(n / 2) • 1 ≤ Lᴴ * L ≤ (3 * n / 2) • 1` with
`0 < n`, then `Lᴴ * L` is invertible and `2 / (3 * n) ≤ Re(((Lᴴ * L)⁻¹)_{k,k}) ≤ 2 / n`. -/
theorem gram_inv_diag_bounds {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix (Fin n) I ℂ) (hn : 0 < n)
    (hlo : (n / 2 : ℝ) • (1 : Matrix I I ℂ) ≤ Lᴴ * L)
    (hhi : Lᴴ * L ≤ (3 * n / 2 : ℝ) • (1 : Matrix I I ℂ)) :
    IsUnit (Lᴴ * L).det ∧
      ∀ k : I, 2 / (3 * n : ℝ) ≤ ((Lᴴ * L)⁻¹ k k).re ∧
        ((Lᴴ * L)⁻¹ k k).re ≤ 2 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc1 : (0 : ℝ) < (n / 2 : ℝ) := by positivity
  have hA_posDef : ((n / 2 : ℝ) • (1 : Matrix I I ℂ)).PosDef := posDef_real_smul_one hc1
  have hG_posDef : (Lᴴ * L).PosDef := by
    simpa only [add_sub_cancel] using hA_posDef.add_posSemidef (Matrix.le_iff.mp hlo)
  refine ⟨(Matrix.isUnit_iff_isUnit_det (Lᴴ * L)).mp hG_posDef.isUnit, fun k => ?_⟩
  have hinv_le : (Lᴴ * L)⁻¹ ≤ ((n / 2 : ℝ) • (1 : Matrix I I ℂ))⁻¹ :=
    hA_posDef.inv_le_inv hlo
  have hle_inv : ((3 * n / 2 : ℝ) • (1 : Matrix I I ℂ))⁻¹ ≤ (Lᴴ * L)⁻¹ :=
    hG_posDef.inv_le_inv hhi
  rw [inv_real_smul_one hc1.ne'] at hinv_le
  rw [inv_real_smul_one (by positivity : (3 * n / 2 : ℝ) ≠ 0)] at hle_inv
  have hq_lo := (Matrix.le_iff.mp hle_inv).dotProduct_mulVec_nonneg (Pi.single k 1)
  have hq_hi := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg (Pi.single k 1)
  have hre_lo : 0 ≤ (star (Pi.single k (1 : ℂ)) ⬝ᵥ
      (((Lᴴ * L)⁻¹ - ((3 * n / 2 : ℝ))⁻¹ • (1 : Matrix I I ℂ)) *ᵥ Pi.single k 1)).re :=
    (Complex.nonneg_iff.mp hq_lo).1
  have hre_hi : 0 ≤ (star (Pi.single k (1 : ℂ)) ⬝ᵥ
      ((((n / 2 : ℝ))⁻¹ • (1 : Matrix I I ℂ) - (Lᴴ * L)⁻¹) *ᵥ Pi.single k 1)).re :=
    (Complex.nonneg_iff.mp hq_hi).1
  rw [star_single_dot_mulVec_single, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re, sub_nonneg] at hre_lo
  rw [star_single_dot_mulVec_single, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re, sub_nonneg] at hre_hi
  have h1 : ((3 * (n : ℝ) / 2))⁻¹ = 2 / (3 * (n : ℝ)) := by field_simp [hnpos.ne']
  have h2 : (((n : ℝ) / 2))⁻¹ = 2 / (n : ℝ) := by field_simp [hnpos.ne']
  rw [h1] at hre_lo
  rw [h2] at hre_hi
  exact ⟨hre_lo, hre_hi⟩

/-- **Noise Fourier coefficient expected squared magnitude**: for zero-mean uncorrelated
complex noise `ε` of variance `σ ^ 2` and invertible Hermitian Gram matrix `Lᴴ * L`,
`∫ ω, ‖lsqrAnovaCoeffs L (fun i => ε i ω) k‖ ^ 2 ∂ν = σ ^ 2 * ((Lᴴ * L)⁻¹ k k).re`. -/
theorem noise_fourier_coeff_expected_sq_eq {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    (L : Matrix (Fin n) I ℂ) (hL_herm : (Lᴴ * L).IsHermitian)
    (hL_det : IsUnit (Lᴴ * L).det) {ε : Fin n → Ω' → ℂ} {σ : ℝ}
    (_hε_int : ∀ i, Integrable (ε i) ν)
    (hε_cov_int : ∀ i j, Integrable (fun ω => ε i ω * star (ε j ω)) ν)
    (hε_cov : ∀ i j, ∫ ω, ε i ω * star (ε j ω) ∂ν = if i = j then (σ ^ 2 : ℂ) else 0)
    (k : I) :
    ∫ ω, ‖lsqrAnovaCoeffs L (fun i => ε i ω) k‖ ^ 2 ∂ν =
      σ ^ 2 * ((Lᴴ * L)⁻¹ k k).re := by
  set M : Matrix I (Fin n) ℂ := (Lᴴ * L)⁻¹ * Lᴴ
  have hcoeff (ω : Ω') : lsqrAnovaCoeffs L (fun i => ε i ω) k = ∑ i : Fin n, M k i * ε i ω := by
    rw [lsqrAnovaCoeffs_def]
    simp only [M, Matrix.mulVec, Matrix.mul_apply, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnorm_sq (ω : Ω') :
      ‖lsqrAnovaCoeffs L (fun i => ε i ω) k‖ ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n, (M k i * star (M k j)) * (ε i ω * star (ε j ω))).re := by
    rw [hcoeff ω, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum (starRingEnd ℂ)]
    simp only [map_mul, ← Complex.star_def, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have hint_term (i j : Fin n) :
      Integrable (fun ω => (M k i * star (M k j)) * (ε i ω * star (ε j ω))) ν :=
    (hε_cov_int i j).const_mul _
  have hint_inner (i : Fin n) :
      Integrable (fun ω => ∑ j : Fin n, (M k i * star (M k j)) * (ε i ω * star (ε j ω))) ν :=
    integrable_finset_sum_complex univ fun j _ => hint_term i j
  have hint_outer :
      Integrable (fun ω => ∑ i : Fin n, ∑ j : Fin n,
        (M k i * star (M k j)) * (ε i ω * star (ε j ω))) ν :=
    integrable_finset_sum_complex univ fun i _ => hint_inner i
  have hre_comm :
      (∫ ω, (∑ i : Fin n, ∑ j : Fin n,
        (M k i * star (M k j)) * (ε i ω * star (ε j ω))) ∂ν).re =
      ∫ ω, (∑ i : Fin n, ∑ j : Fin n,
        (M k i * star (M k j)) * (ε i ω * star (ε j ω))).re ∂ν := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint_outer).symm
  calc ∫ ω, ‖lsqrAnovaCoeffs L (fun i => ε i ω) k‖ ^ 2 ∂ν
      = ∫ ω, (∑ i : Fin n, ∑ j : Fin n,
          (M k i * star (M k j)) * (ε i ω * star (ε j ω))).re ∂ν := by
        simp_rw [hnorm_sq]
    _ = (∫ ω, (∑ i : Fin n, ∑ j : Fin n,
          (M k i * star (M k j)) * (ε i ω * star (ε j ω))) ∂ν).re := hre_comm.symm
    _ = (∑ i : Fin n, ∑ j : Fin n,
          (M k i * star (M k j)) * ∫ ω, ε i ω * star (ε j ω) ∂ν).re := by
        congr 1
        rw [integral_finset_sum_complex univ fun i _ => hint_inner i]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum_complex univ fun j _ => hint_term i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
    _ = (∑ i : Fin n, (M k i * star (M k i)) * (σ ^ 2 : ℂ)).re := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [hε_cov i]
        simp [mul_ite]
    _ = σ ^ 2 * ((M * Mᴴ) k k).re := by
        have hsum : ∑ i : Fin n, (M k i * star (M k i)) * (σ ^ 2 : ℂ) =
            (σ ^ 2 : ℂ) * (M * Mᴴ) k k := by
          rw [← Finset.sum_mul, mul_comm, Matrix.mul_apply]
          simp [Matrix.conjTranspose_apply]
        rw [hsum, ← Complex.ofReal_pow]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    _ = σ ^ 2 * ((Lᴴ * L)⁻¹ k k).re := by
        have hMH : Mᴴ = L * (Lᴴ * L)⁻¹ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_nonsing_inv, hL_herm.eq]
        have hMMH : M * Mᴴ = (Lᴴ * L)⁻¹ := by
          calc M * Mᴴ
              = ((Lᴴ * L)⁻¹ * Lᴴ) * (L * (Lᴴ * L)⁻¹) := by rw [hMH]
            _ = (Lᴴ * L)⁻¹ * ((Lᴴ * L) * (Lᴴ * L)⁻¹) := by simp only [Matrix.mul_assoc]
            _ = (Lᴴ * L)⁻¹ * 1 := by rw [Matrix.mul_nonsing_inv _ hL_det]
            _ = (Lᴴ * L)⁻¹ := Matrix.mul_one _
        rw [hMMH]

/-- **Conditioned noise Fourier coefficient expected squared magnitude**: combines
`gram_inv_diag_bounds` and `noise_fourier_coeff_expected_sq_eq`. -/
theorem noise_fourier_coeff_expected_sq_conditioned {n : ℕ} {I : Type*} [Fintype I]
    [DecidableEq I] {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    (L : Matrix (Fin n) I ℂ) (hn : 0 < n)
    (hlo : (n / 2 : ℝ) • (1 : Matrix I I ℂ) ≤ Lᴴ * L)
    (hhi : Lᴴ * L ≤ (3 * n / 2 : ℝ) • (1 : Matrix I I ℂ))
    {ε : Fin n → Ω' → ℂ} {σ : ℝ}
    (hε_int : ∀ i, Integrable (ε i) ν)
    (hε_cov_int : ∀ i j, Integrable (fun ω => ε i ω * star (ε j ω)) ν)
    (hε_cov : ∀ i j, ∫ ω, ε i ω * star (ε j ω) ∂ν = if i = j then (σ ^ 2 : ℂ) else 0)
    (k : I) :
    2 * σ ^ 2 / (3 * n : ℝ) ≤
        ∫ ω, ‖lsqrAnovaCoeffs L (fun i => ε i ω) k‖ ^ 2 ∂ν ∧
      ∫ ω, ‖lsqrAnovaCoeffs L (fun i => ε i ω) k‖ ^ 2 ∂ν ≤
        2 * σ ^ 2 / (n : ℝ) := by
  obtain ⟨hdet, hdiag⟩ := gram_inv_diag_bounds L hn hlo hhi
  have heq := noise_fourier_coeff_expected_sq_eq L
    (Matrix.isHermitian_conjTranspose_mul_self L) hdet hε_int hε_cov_int hε_cov k
  obtain ⟨hk_lo, hk_hi⟩ := hdiag k
  have hσ : 0 ≤ σ ^ 2 := sq_nonneg σ
  rw [heq]
  constructor
  · calc 2 * σ ^ 2 / (3 * n : ℝ)
        = σ ^ 2 * (2 / (3 * n : ℝ)) := by ring
      _ ≤ σ ^ 2 * ((Lᴴ * L)⁻¹ k k).re := mul_le_mul_of_nonneg_left hk_lo hσ
  · calc σ ^ 2 * ((Lᴴ * L)⁻¹ k k).re
        ≤ σ ^ 2 * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hk_hi hσ
      _ = 2 * σ ^ 2 / (n : ℝ) := by ring

end DeterministicGramAndNoise

/-! ### 3. High-Probability Trigonometric Design Conditioning & Noise Variance -/

section HighProbabilityDesign

private lemma posSemidef_realify_iff {I : Type*} [Finite I] {M : Matrix I I ℂ} :
    M.realify.PosSemidef ↔ M.PosSemidef := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  constructor
  · intro hR
    have hHerm : M.IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.realify_inj, Matrix.realify_conjTranspose]
      exact Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z => ?_
    have hquad := hR.dotProduct_mulVec_nonneg
      (Sum.elim (fun i => RCLike.re (z i)) (fun i => RCLike.im (z i)))
    rw [star_trivial, Matrix.dotProduct_realify_mulVec] at hquad
    have him : 0 = (star z ⬝ᵥ M *ᵥ z).im := by
      have hstar : star (star z ⬝ᵥ M *ᵥ z) = star z ⬝ᵥ M *ᵥ z := by
        simpa [Matrix.dotProduct_mulVec] using hHerm.star_dotProduct_mulVec_comm z z
      have hconj := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at hconj
      linarith
    exact Complex.nonneg_iff.mpr ⟨hquad, him⟩
  · intro hM
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hM.1.isSymm_realify) fun w => ?_
    let z : I → ℂ := fun i => ⟨w (Sum.inl i), w (Sum.inr i)⟩
    have hw : w = Sum.elim (fun i => RCLike.re (z i)) (fun i => RCLike.im (z i)) := by
      ext (i | i) <;> simp [z]
    rw [hw, star_trivial, Matrix.dotProduct_realify_mulVec]
    exact (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg z)).1

private lemma realify_loewner_iff {I : Type*} [Finite I] {A B : Matrix I I ℂ} :
    A.realify ≤ B.realify ↔ A ≤ B := by
  let _ : Fintype I := Fintype.ofFinite I
  rw [Matrix.le_iff, Matrix.le_iff, sub_eq_add_neg, sub_eq_add_neg,
    ← Matrix.realify_neg, ← Matrix.realify_add, posSemidef_realify_iff]

private lemma one_tenth_le_chernoffUpperRate_half :
    (1 / 10 : ℝ) ≤ Matrix.chernoffUpperRate (1 / 2) := by
  rw [Matrix.chernoffUpperRate_def]
  have hexp : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
    have hb := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    rw [abs_le] at hb
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_ofNat] at hb
    norm_num at hb
    linarith
  have hlog : (2 / 5 : ℝ) ≤ Real.log (3 / 2) :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
  have h1 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
  rw [h1]
  linarith

private def fourierRankOneMatrix {d : ℕ} (I : Finset (Fin d → ℤ)) (x : Torus d) :
    Matrix I I ℂ :=
  Matrix.of fun k₁ k₂ => star (UnitAddTorus.mFourier k₁.1 x) * UnitAddTorus.mFourier k₂.1 x

private lemma fourierRankOneMatrix_apply {d : ℕ} (I : Finset (Fin d → ℤ)) (x : Torus d)
    (k₁ k₂ : I) :
    fourierRankOneMatrix I x k₁ k₂ =
      star (UnitAddTorus.mFourier k₁.1 x) * UnitAddTorus.mFourier k₂.1 x := by
  rw [fourierRankOneMatrix, Matrix.of_apply]

private lemma continuous_fourierRankOneMatrix {d : ℕ} (I : Finset (Fin d → ℤ)) :
    Continuous (fourierRankOneMatrix (d := d) I) := by
  refine continuous_matrix fun k₁ k₂ => ?_
  simp_rw [fourierRankOneMatrix_apply]
  exact ((UnitAddTorus.mFourier k₁.1).continuous.star).mul (UnitAddTorus.mFourier k₂.1).continuous

private lemma continuous_realify_fourierRankOneMatrix {d : ℕ} (I : Finset (Fin d → ℤ)) :
    Continuous (fun x : Torus d => (fourierRankOneMatrix I x).realify) := by
  refine continuous_matrix fun p q => ?_
  have hcont := continuous_fourierRankOneMatrix (d := d) I
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
      Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, RCLike.re_to_complex,
      RCLike.im_to_complex]
  · exact Complex.continuous_re.comp ((continuous_apply j).comp ((continuous_apply i).comp hcont))
  · exact (Complex.continuous_im.comp
      ((continuous_apply j).comp ((continuous_apply i).comp hcont))).neg
  · exact Complex.continuous_im.comp ((continuous_apply j).comp ((continuous_apply i).comp hcont))
  · exact Complex.continuous_re.comp ((continuous_apply j).comp ((continuous_apply i).comp hcont))

private lemma mFourier_norm_eq_one {d : ℕ} (k : Fin d → ℤ) (x : Torus d) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  apply le_antisymm
  · exact ((UnitAddTorus.mFourier k).norm_coe_le_norm x).trans_eq
      (UnitAddTorus.mFourier_norm (n := k))
  · have hmul : UnitAddTorus.mFourier (-k) x * UnitAddTorus.mFourier k x = 1 := by
      rw [← UnitAddTorus.mFourier_add, neg_add_cancel, UnitAddTorus.mFourier_zero,
        ContinuousMap.one_apply]
    have hnorm := congrArg norm hmul
    rw [norm_mul, norm_one, UnitAddTorus.mFourier_neg, Complex.norm_conj] at hnorm
    nlinarith [norm_nonneg (UnitAddTorus.mFourier k x)]

private lemma fourierRankOneMatrix_posSemidef {d : ℕ} (I : Finset (Fin d → ℤ)) (x : Torus d) :
    (fourierRankOneMatrix I x).PosSemidef := by
  have hHerm : (fourierRankOneMatrix I x).IsHermitian := by
    ext k₁ k₂
    simp [Matrix.conjTranspose_apply, fourierRankOneMatrix_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z => ?_
  let s : ℂ := ∑ k : I, UnitAddTorus.mFourier k.1 x * z k
  have hquad : star z ⬝ᵥ (fourierRankOneMatrix I x *ᵥ z) = star s * s := by
    simp only [s, dotProduct, Matrix.mulVec, fourierRankOneMatrix_apply, star_sum, star_mul,
      Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  rw [hquad]
  exact star_mul_self_nonneg s

private lemma realify_fourierRankOneMatrix_norm_le {d : ℕ} {I : Finset (Fin d → ℤ)}
    (hI : I.Nonempty) (x : Torus d) :
    ‖(fourierRankOneMatrix I x).realify‖ ≤ (I.card : ℝ) := by
  have hpsd : (fourierRankOneMatrix I x).realify.PosSemidef :=
    posSemidef_realify_iff.mpr (fourierRankOneMatrix_posSemidef I x)
  have hsymm : (fourierRankOneMatrix I x).realify.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  have hle_complex : fourierRankOneMatrix I x ≤ (I.card : ℝ) • (1 : Matrix I I ℂ) := by
    rw [Matrix.le_iff]
    have hHerm : ((I.card : ℝ) • (1 : Matrix I I ℂ) - fourierRankOneMatrix I x).IsHermitian := by
      refine Matrix.IsHermitian.sub ?_ (fourierRankOneMatrix_posSemidef I x).1
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z => ?_
    have him : 0 = (star z ⬝ᵥ
        (((I.card : ℝ) • (1 : Matrix I I ℂ) - fourierRankOneMatrix I x) *ᵥ z)).im := by
      have hstar := hHerm.star_dotProduct_mulVec_comm z z
      have hconj := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at hconj
      linarith
    refine Complex.nonneg_iff.mpr ⟨?_, him⟩
    let s : ℂ := ∑ k : I, UnitAddTorus.mFourier k.1 x * z k
    have hquad1 : (star z ⬝ᵥ (((I.card : ℝ) • (1 : Matrix I I ℂ)) *ᵥ z)).re =
        (I.card : ℝ) * ∑ k : I, ‖z k‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply,
        Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [apply_ite Complex.re, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hquad2 : (star z ⬝ᵥ (fourierRankOneMatrix I x *ᵥ z)).re = ‖s‖ ^ 2 := by
      have hq : star z ⬝ᵥ (fourierRankOneMatrix I x *ᵥ z) = star s * s := by
        simp only [s, dotProduct, Matrix.mulVec, fourierRankOneMatrix_apply, star_sum, star_mul,
          Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
        ring
      rw [hq, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hcs : ‖s‖ ^ 2 ≤ (I.card : ℝ) * ∑ k : I, ‖z k‖ ^ 2 := by
      have htri : ‖s‖ ≤ ∑ k : I, ‖z k‖ := by
        calc ‖s‖
            ≤ ∑ k : I, ‖UnitAddTorus.mFourier k.1 x * z k‖ := norm_sum_le _ _
          _ = ∑ k : I, ‖z k‖ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_mul, mFourier_norm_eq_one, one_mul]
      have hsq1 : ‖s‖ ^ 2 ≤ (∑ k : I, ‖z k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg s) htri 2
      have hsq2 : (∑ k : I, ‖z k‖) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ k : I, ‖z k‖ ^ 2 := by
        simpa using (Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1 : ℝ))
          (fun k => ‖z k‖))
      simpa only [Fintype.card_coe] using hsq1.trans hsq2
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hquad1, hquad2, sub_nonneg]
    exact hcs
  have hle_real : (fourierRankOneMatrix I x).realify ≤
      (I.card : ℝ) • (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ) := by
    rw [← Matrix.realify_one (𝕜 := ℂ), ← Matrix.realify_smul (𝕜 := ℂ), realify_loewner_iff]
    exact hle_complex
  have : Nonempty (I ⊕ I) := ⟨Sum.inl ⟨hI.choose, hI.choose_spec⟩⟩
  rw [hsymm.norm_le_iff_lambdaMax_le]
  refine ⟨(hsymm.lambdaMax_le_iff_le_smul_one _).mpr hle_real, ?_⟩
  rw [Matrix.lambdaMax_neg_eq_neg_lambdaMin]
  linarith [hpsd.lambdaMin_nonneg]

private lemma integral_realify_fourierRankOneMatrix {d : ℕ} (I : Finset (Fin d → ℤ)) :
    ∫ x : Torus d, (fourierRankOneMatrix I x).realify = 1 := by
  have hcontA : Continuous (fourierRankOneMatrix (d := d) I) :=
    continuous_fourierRankOneMatrix I
  have hintA : Integrable (fourierRankOneMatrix (d := d) I) volume :=
    hcontA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L_real : Matrix I I ℂ →L[ℝ] Matrix (I ⊕ I) (I ⊕ I) ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.realifyLinearMap I I ℂ)
  have hcomm : ∫ x : Torus d, (fourierRankOneMatrix I x).realify =
      (∫ x : Torus d, fourierRankOneMatrix I x).realify := by
    simpa [L_real] using L_real.integral_comp_comm hintA
  have hint_eq : ∫ x : Torus d, fourierRankOneMatrix I x = (1 : Matrix I I ℂ) := by
    ext k₁ k₂
    let L_entry : Matrix I I ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun M => M k₁ k₂
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hentry : (∫ x : Torus d, fourierRankOneMatrix I x) k₁ k₂ =
        ∫ x : Torus d, star (UnitAddTorus.mFourier k₁.1 x) * UnitAddTorus.mFourier k₂.1 x := by
      have h := (L_entry.integral_comp_comm hintA).symm
      change (∫ x : Torus d, fourierRankOneMatrix I x) k₁ k₂ =
        ∫ x : Torus d, (fourierRankOneMatrix I x) k₁ k₂ at h
      simpa only [fourierRankOneMatrix_apply] using h
    rw [hentry, Matrix.one_apply]
    have horth :
        ∫ x : UnitAddTorus (Fin d),
          UnitAddTorus.mFourier k₂.1 x * star (UnitAddTorus.mFourier k₁.1 x) =
        if k₁.1 = k₂.1 then 1 else 0 := by
      have h0 := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin d)) k₁.1 k₂.1
      rw [ContinuousMap.inner_toLp] at h0
      simpa only [Complex.star_def, eq_comm] using h0
    simp only [Complex.star_def, mul_comm] at horth ⊢
    convert horth using 1
    by_cases hkk : k₁ = k₂
    · subst hkk; simp
    · simp [ite_eq_right_iff.mpr fun h => absurd h hkk]
  rw [hcomm, hint_eq, Matrix.realify_one]

private lemma gram_eq_sum_fourierRankOneMatrix {d n : ℕ} (I : Finset (Fin d → ℤ))
    (X : Fin n → Torus d) :
    (fourierDesignMatrix X I)ᴴ * fourierDesignMatrix X I =
      ∑ i : Fin n, fourierRankOneMatrix I (X i) := by
  ext k₁ k₂
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
    fourierDesignMatrix_apply, fourierRankOneMatrix_apply]

private def realifyEigVec1 {I : Type*} (v : I → ℂ) : I ⊕ I → ℝ :=
  Sum.elim (fun i => (v i).re) (fun i => (v i).im)

private def realifyEigVec2 {I : Type*} (v : I → ℂ) : I ⊕ I → ℝ :=
  Sum.elim (fun i => -(v i).im) (fun i => (v i).re)

private lemma realifyEigVec2_eq {I : Type*} (v : I → ℂ) :
    realifyEigVec2 v = realifyEigVec1 (Complex.I • v) := by
  ext (i | i) <;> simp [realifyEigVec1, realifyEigVec2]

private lemma realify_mulVec_realifyEigVec1 {I : Type*} [Fintype I]
    (G : Matrix I I ℂ) (v : I → ℂ) (lam : ℝ) (hGv : G *ᵥ v = (lam : ℂ) • v) :
    G.realify *ᵥ realifyEigVec1 v = lam • realifyEigVec1 v := by
  ext (i | i)
  · have hi := congrArg Complex.re (congrFun hGv i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realifyEigVec1,
      Sum.elim_inl, Sum.elim_inr, Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
      RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_sum, Complex.mul_re,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      at hi ⊢
    rw [← Finset.sum_add_distrib]
    convert hi using 2 with j
    ring
  · have hi := congrArg Complex.im (congrFun hGv i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, realifyEigVec1,
      Sum.elim_inl, Sum.elim_inr, Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
      RCLike.re_to_complex, RCLike.im_to_complex, Complex.im_sum, Complex.mul_im,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      at hi ⊢
    rw [← Finset.sum_add_distrib]
    convert hi using 2 with j
    ring

private lemma realify_mulVec_realifyEigVec2 {I : Type*} [Fintype I]
    (G : Matrix I I ℂ) (v : I → ℂ) (lam : ℝ) (hGv : G *ᵥ v = (lam : ℂ) • v) :
    G.realify *ᵥ realifyEigVec2 v = lam • realifyEigVec2 v := by
  rw [realifyEigVec2_eq]
  refine realify_mulVec_realifyEigVec1 G (Complex.I • v) lam ?_
  rw [Matrix.mulVec_smul, hGv, smul_comm]

private lemma realifyEigVec_orthonormal {I : Type*} [Fintype I]
    {v : I → ℂ} (hv : star v ⬝ᵥ v = 1) :
    realifyEigVec1 v ⬝ᵥ realifyEigVec1 v = 1 ∧
      realifyEigVec2 v ⬝ᵥ realifyEigVec2 v = 1 ∧
      realifyEigVec1 v ⬝ᵥ realifyEigVec2 v = 0 := by
  have hnorm : ∑ i : I, ((v i).re ^ 2 + (v i).im ^ 2) = 1 := by
    have hre := congrArg Complex.re hv
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.one_re] at hre
    convert hre using 2 with i
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [dotProduct, Fintype.sum_sum_type, realifyEigVec1, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    convert hnorm using 2 with i
    ring
  · simp only [dotProduct, Fintype.sum_sum_type, realifyEigVec2, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    convert hnorm using 2 with i
    ring
  · simp only [dotProduct, Fintype.sum_sum_type, realifyEigVec1, realifyEigVec2,
      Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by ring

private lemma two_orthonormal_bessel {m : Type*} [Fintype m]
    {w₁ w₂ : m → ℝ} (hw₁ : w₁ ⬝ᵥ w₁ = 1) (hw₂ : w₂ ⬝ᵥ w₂ = 1) (horth : w₁ ⬝ᵥ w₂ = 0)
    (u : m → ℝ) :
    (w₁ ⬝ᵥ u) ^ 2 + (w₂ ⬝ᵥ u) ^ 2 ≤ u ⬝ᵥ u := by
  set a : ℝ := w₁ ⬝ᵥ u
  set b : ℝ := w₂ ⬝ᵥ u
  set r : m → ℝ := fun j => u j - a * w₁ j - b * w₂ j
  have hr_nonneg : 0 ≤ r ⬝ᵥ r :=
    Finset.sum_nonneg fun j _ => mul_self_nonneg (r j)
  have hexpand : r ⬝ᵥ r = u ⬝ᵥ u - a ^ 2 - b ^ 2 := by
    have hsum :
        ∑ j : m, r j * r j =
          (∑ j : m, u j * u j) - 2 * a * (∑ j : m, w₁ j * u j) -
            2 * b * (∑ j : m, w₂ j * u j) +
            a ^ 2 * (∑ j : m, w₁ j * w₁ j) +
            b ^ 2 * (∑ j : m, w₂ j * w₂ j) +
            2 * a * b * (∑ j : m, w₁ j * w₂ j) := by
      simp only [r, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    change ∑ j : m, r j * r j =
      (∑ j : m, u j * u j) - (∑ j : m, w₁ j * u j) ^ 2 - (∑ j : m, w₂ j * u j) ^ 2
    have hw1' : ∑ j : m, w₁ j * w₁ j = 1 := hw₁
    have hw2' : ∑ j : m, w₂ j * w₂ j = 1 := hw₂
    have horth' : ∑ j : m, w₁ j * w₂ j = 0 := horth
    rw [hsum, hw1', hw2', horth']
    simp only [a, b, dotProduct]
    ring
  linarith

private lemma posSemidef_two_orthonormal_trace_ge {m : Type*} [Fintype m]
    {E : Matrix m m ℝ} (hE : E.PosSemidef)
    {w₁ w₂ : m → ℝ} (hw₁ : w₁ ⬝ᵥ w₁ = 1) (hw₂ : w₂ ⬝ᵥ w₂ = 1) (horth : w₁ ⬝ᵥ w₂ = 0) :
    w₁ ⬝ᵥ (E *ᵥ w₁) + w₂ ⬝ᵥ (E *ᵥ w₂) ≤ E.trace := by
  classical
  set B : Matrix m m ℝ := CFC.sqrt E
  have hBB : B * Bᵀ = E := hE.sqrt_mul_transpose_sqrt
  have hquad : ∀ w : m → ℝ, w ⬝ᵥ (E *ᵥ w) = ∑ i : m, (w ⬝ᵥ Bᵀ i) ^ 2 := by
    intro w
    rw [← hBB]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul, sq]
    have hswap : ∀ f : m → m → m → ℝ,
        (∑ j : m, ∑ i : m, ∑ k : m, f j i k) = ∑ k : m, ∑ j : m, ∑ i : m, f j i k := by
      intro f
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hquad w₁, hquad w₂, ← Finset.sum_add_distrib]
  have htrace : E.trace = ∑ i : m, (Bᵀ i) ⬝ᵥ (Bᵀ i) := by
    rw [← hBB]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    rw [Finset.sum_comm]
  rw [htrace]
  exact Finset.sum_le_sum fun i _ => two_orthonormal_bessel hw₁ hw₂ horth (Bᵀ i)

private lemma exp_mulVec_of_mulVec_eq {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (w : m → ℝ) (lam : ℝ) (hAw : A *ᵥ w = lam • w) :
    NormedSpace.exp A *ᵥ w = Real.exp lam • w := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix m m ℝ) := .restrictScalars ℚ ℝ (Matrix m m ℝ)
  have hpow : ∀ k : ℕ, (A ^ k) *ᵥ w = (lam ^ k) • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAw, smul_smul, ← pow_succ]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsumm : Summable fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  let L : Matrix m m ℝ →L[ℝ] (m → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M => M *ᵥ w
      map_add' := fun M N => Matrix.add_mulVec M N w
      map_smul' := fun r M => Matrix.smul_mulVec r M w }
  have hL : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • A ^ k) *ᵥ w =
      ∑' k : ℕ, L ((k.factorial : ℝ)⁻¹ • A ^ k) := L.map_tsum hsumm
  rw [hL]
  have hterm : (fun k : ℕ => L ((k.factorial : ℝ)⁻¹ • A ^ k)) =
      fun k : ℕ => ((k.factorial : ℝ)⁻¹ * lam ^ k) • w := by
    ext k
    have hk : L ((k.factorial : ℝ)⁻¹ • A ^ k) = ((k.factorial : ℝ)⁻¹ • A ^ k) *ᵥ w := rfl
    rw [hk, Matrix.smul_mulVec, hpow k, smul_smul]
  rw [hterm]
  let S : ℝ →L[ℝ] (m → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w
  have hsummR : Summable fun k : ℕ => (k.factorial : ℝ)⁻¹ * lam ^ k := by
    simpa [smul_eq_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℝ) lam)
  have hS : ∑' k : ℕ, S ((k.factorial : ℝ)⁻¹ * lam ^ k) =
      S (∑' k : ℕ, (k.factorial : ℝ)⁻¹ * lam ^ k) := (S.map_tsum hsummR).symm
  have hS_apply : ∀ r : ℝ, S r = r • w := fun r => by
    simp [S, ContinuousLinearMap.smulRight_apply]
  simp_rw [← hS_apply]
  rw [hS, hS_apply]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  simp [smul_eq_mul]

private lemma posSemidef_exp_of_isHermitian {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).PosSemidef := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  have hcfc : cfc Real.exp A = NormedSpace.exp A :=
    CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint
  rw [← hcfc]
  simpa using Matrix.le_iff.mp
    (cfc_nonneg (f := Real.exp) (a := A) fun x _ => (Real.exp_pos x).le)

private lemma norm_exp_le_of_isHermitian_mc {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {r : ℝ} (hAr : ‖A‖ ≤ r) :
    ‖NormedSpace.exp A‖ ≤ Real.exp r := by
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal
  have hcfc : cfc Real.exp A = NormedSpace.exp A :=
    CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint
  rw [← hcfc]
  refine norm_cfc_le (Real.exp_nonneg r) fun x hx => ?_
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  have hi : |hA.eigenvalues i| ≤ ‖A‖ := by
    rw [hA.l2_opNorm_eq_norm_eigenvalues]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i
  exact hi.trans hAr

private lemma two_mul_exp_le_trace_exp_realify_of_eigenpair {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} (hH : H.IsHermitian) {v : I → ℂ} (hv : star v ⬝ᵥ v = 1)
    {lam : ℝ} (hHv : H *ᵥ v = (lam : ℂ) • v) (θ : ℝ) :
    2 * Real.exp (θ * lam) ≤ (NormedSpace.exp (θ • H.realify)).trace := by
  have hθH : (θ • H.realify).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, hH.isSymm_realify.eq]
  have hE_psd : (NormedSpace.exp (θ • H.realify)).PosSemidef :=
    posSemidef_exp_of_isHermitian hθH
  obtain ⟨hw1, hw2, horth⟩ := realifyEigVec_orthonormal hv
  have heig1 : (θ • H.realify) *ᵥ realifyEigVec1 v = (θ * lam) • realifyEigVec1 v := by
    rw [Matrix.smul_mulVec, realify_mulVec_realifyEigVec1 H v lam hHv, smul_smul]
  have heig2 : (θ • H.realify) *ᵥ realifyEigVec2 v = (θ * lam) • realifyEigVec2 v := by
    rw [Matrix.smul_mulVec, realify_mulVec_realifyEigVec2 H v lam hHv, smul_smul]
  have hexp1 := exp_mulVec_of_mulVec_eq (θ • H.realify) (realifyEigVec1 v) (θ * lam) heig1
  have hexp2 := exp_mulVec_of_mulVec_eq (θ • H.realify) (realifyEigVec2 v) (θ * lam) heig2
  have htr := posSemidef_two_orthonormal_trace_ge hE_psd hw1 hw2 horth
  rw [hexp1, hexp2, dotProduct_smul, dotProduct_smul, hw1, hw2] at htr
  simp only [smul_eq_mul] at htr
  linarith

private lemma two_mul_exp_le_trace_exp_realify_of_not_le_smul_one
    {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} (hH : H.IsHermitian) {u : ℝ} (hnot : ¬ (H ≤ u • (1 : Matrix I I ℂ)))
    {θ : ℝ} (hθ : 0 ≤ θ) :
    2 * Real.exp (θ * u) ≤ (NormedSpace.exp (θ • H.realify)).trace := by
  let M : Matrix I I ℂ := u • (1 : Matrix I I ℂ) - H
  have hM : M.IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hH
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  have hM_not_psd : ¬ M.PosSemidef := fun hpsd => hnot (Matrix.le_iff.mpr hpsd)
  rw [hM.posSemidef_iff_eigenvalues_nonneg] at hM_not_psd
  have hex : ∃ i₀ : I, hM.eigenvalues i₀ < 0 := by
    by_contra hall
    push Not at hall
    exact hM_not_psd hall
  obtain ⟨i₀, hi₀⟩ := hex
  set v : I → ℂ := ⇑(hM.eigenvectorBasis i₀)
  have hv_norm : ‖hM.eigenvectorBasis i₀‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i₀
  have hv : star v ⬝ᵥ v = 1 := by
    have hsq : ∑ j : I, ‖v j‖ ^ 2 = 1 := by
      have h1 : ‖hM.eigenvectorBasis i₀‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at h1
    rw [dotProduct]
    simp only [Pi.star_apply]
    have hterm : ∀ j : I, star (v j) * v j = ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, hsq, Complex.ofReal_one]
  have hMv : M *ᵥ v = (hM.eigenvalues i₀ : ℂ) • v := hM.mulVec_eigenvectorBasis i₀
  have hHv : H *ᵥ v = ((u - hM.eigenvalues i₀ : ℝ) : ℂ) • v := by
    have hsub : (u • (1 : Matrix I I ℂ)) *ᵥ v - H *ᵥ v = (hM.eigenvalues i₀ : ℂ) • v := by
      simpa [M, Matrix.sub_mulVec] using hMv
    have hone : (u • (1 : Matrix I I ℂ)) *ᵥ v = (u : ℂ) • v := by
      ext j
      simp [Matrix.smul_mulVec, Complex.real_smul]
    rw [hone] at hsub
    ext j
    have hj := congrFun hsub j
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.ofReal_sub] at hj ⊢
    linear_combination -hj
  have hlam : u ≤ u - hM.eigenvalues i₀ := by linarith
  have hmono : 2 * Real.exp (θ * u) ≤ 2 * Real.exp (θ * (u - hM.eigenvalues i₀)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlam hθ))
      (by norm_num)
  exact hmono.trans (two_mul_exp_le_trace_exp_realify_of_eigenpair hH hv hHv θ)

private lemma two_mul_exp_le_trace_exp_realify_of_not_smul_one_le
    {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℂ} (hH : H.IsHermitian) {u : ℝ} (hnot : ¬ (u • (1 : Matrix I I ℂ) ≤ H))
    {θ : ℝ} (hθ : θ ≤ 0) :
    2 * Real.exp (θ * u) ≤ (NormedSpace.exp (θ • H.realify)).trace := by
  let M : Matrix I I ℂ := H - u • (1 : Matrix I I ℂ)
  have hM : M.IsHermitian := by
    refine Matrix.IsHermitian.sub hH ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  have hM_not_psd : ¬ M.PosSemidef := fun hpsd => hnot (Matrix.le_iff.mpr hpsd)
  rw [hM.posSemidef_iff_eigenvalues_nonneg] at hM_not_psd
  have hex : ∃ i₀ : I, hM.eigenvalues i₀ < 0 := by
    by_contra hall
    push Not at hall
    exact hM_not_psd hall
  obtain ⟨i₀, hi₀⟩ := hex
  set v : I → ℂ := ⇑(hM.eigenvectorBasis i₀)
  have hv_norm : ‖hM.eigenvectorBasis i₀‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i₀
  have hv : star v ⬝ᵥ v = 1 := by
    have hsq : ∑ j : I, ‖v j‖ ^ 2 = 1 := by
      have h1 : ‖hM.eigenvectorBasis i₀‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at h1
    rw [dotProduct]
    simp only [Pi.star_apply]
    have hterm : ∀ j : I, star (v j) * v j = ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, hsq, Complex.ofReal_one]
  have hMv : M *ᵥ v = (hM.eigenvalues i₀ : ℂ) • v := hM.mulVec_eigenvectorBasis i₀
  have hHv : H *ᵥ v = ((u + hM.eigenvalues i₀ : ℝ) : ℂ) • v := by
    have hsub : H *ᵥ v - (u • (1 : Matrix I I ℂ)) *ᵥ v = (hM.eigenvalues i₀ : ℂ) • v := by
      simpa [M, Matrix.sub_mulVec] using hMv
    have hone : (u • (1 : Matrix I I ℂ)) *ᵥ v = (u : ℂ) • v := by
      ext j
      simp [Matrix.smul_mulVec, Complex.real_smul]
    rw [hone] at hsub
    ext j
    have hj := congrFun hsub j
    simp only [Pi.sub_apply, Pi.smul_apply, Complex.ofReal_add] at hj ⊢
    linear_combination hj
  have hlam : u + hM.eigenvalues i₀ ≤ u := by linarith
  have hmono : 2 * Real.exp (θ * u) ≤ 2 * Real.exp (θ * (u + hM.eigenvalues i₀)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlam hθ))
      (by norm_num)
  exact hmono.trans (two_mul_exp_le_trace_exp_realify_of_eigenpair hH hv hHv θ)

/-- **High-probability trigonometric design matrix conditioning** (`main.tex:1414, 1658-1668`):
for nonempty `I`, `t > 0`, `n ≥ 10 |I| (log |I| + t)`, and i.i.d. uniform sample points
`X_1, …, X_n` on `Torus d`, the Gram matrix `G = Lᴴ L` satisfies
`(n / 2) • 1 ≤ G ≤ (3 * n / 2) • 1` with probability at least `1 - 2 * exp (-t)`. -/
theorem fourier_gram_matrix_loewner_high_prob {d n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Finset (Fin d → ℤ)} (hI : I.Nonempty) {t : ℝ} (ht : 0 < t)
    (hn : 10 * (I.card : ℝ) * (Real.log I.card + t) ≤ (n : ℝ))
    {X : Fin n → Ω → Torus d} (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_unif : ∀ i, Measure.map (X i) μ = volume) :
    1 - 2 * Real.exp (-t) ≤
      μ.real {ω |
        let G := (fourierDesignMatrix (fun i => X i ω) I)ᴴ *
          fourierDesignMatrix (fun i => X i ω) I
        (n / 2 : ℝ) • (1 : Matrix I I ℂ) ≤ G ∧ G ≤ (3 * n / 2 : ℝ) • (1 : Matrix I I ℂ)} := by
  have hne_II : Nonempty (I ⊕ I) := ⟨Sum.inl ⟨hI.choose, hI.choose_spec⟩⟩
  have hcard_ge_one : (1 : ℝ) ≤ (I.card : ℝ) := Nat.one_le_cast.mpr hI.card_pos
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hlog_nonneg : 0 ≤ Real.log I.card := Real.log_nonneg hcard_ge_one
  have hnpos_real : (0 : ℝ) < (n : ℝ) := by
    have : 0 < 10 * (I.card : ℝ) * (Real.log I.card + t) := by positivity
    linarith
  let φ : Torus d → Matrix (I ⊕ I) (I ⊕ I) ℝ :=
    fun x => (fourierRankOneMatrix I x).realify
  have hφ_cont : Continuous φ := continuous_realify_fourierRankOneMatrix I
  let Z : Fin n → Ω → Matrix (I ⊕ I) (I ⊕ I) ℝ := fun i ω => φ (X i ω)
  have hZ_ind : ProbabilityTheory.iIndepFun Z μ :=
    hX_ind.comp (fun _ => φ) (fun _ => hφ_cont.measurable)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i =>
    (hφ_cont.measurable.comp (hX_meas i)).aemeasurable
  have hZ_psd : ∀ i, ∀ᵐ ω ∂μ, (Z i ω).PosSemidef := fun _ =>
    Filter.Eventually.of_forall fun _ =>
      posSemidef_realify_iff.mpr (fourierRankOneMatrix_posSemidef I _)
  have hZ_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ (I.card : ℝ) := fun _ =>
    Filter.Eventually.of_forall fun _ => realify_fourierRankOneMatrix_norm_le hI _
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 1 := by
    intro i
    have hmap : ∫ ω, φ (X i ω) ∂μ = ∫ x : Torus d, φ x ∂(Measure.map (X i) μ) :=
      (MeasureTheory.integral_map (hX_meas i).aemeasurable
        (f := φ) hφ_cont.aestronglyMeasurable).symm
    rw [hmap, hX_unif i]
    exact integral_realify_fourierRankOneMatrix I
  let G : Ω → Matrix I I ℂ := fun ω =>
    (fourierDesignMatrix (fun i => X i ω) I)ᴴ * fourierDesignMatrix (fun i => X i ω) I
  have hG_herm : ∀ ω, (G ω).IsHermitian := fun ω =>
    Matrix.isHermitian_conjTranspose_mul_self (fourierDesignMatrix (fun i => X i ω) I)
  have hsumZ : ∀ ω, ∑ i : Fin n, Z i ω = (G ω).realify := by
    intro ω
    have hG_sum : G ω = ∑ i : Fin n, fourierRankOneMatrix I (X i ω) :=
      gram_eq_sum_fourierRankOneMatrix I (fun i => X i ω)
    rw [hG_sum]
    induction (univ : Finset (Fin n)) using Finset.induction with
    | empty => simp [Matrix.realify_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.realify_add, ih]
  have hE_mean : ∑ i : Fin n, ∫ ω, Z i ω ∂μ = (n : ℝ) • (1 : Matrix (I ⊕ I) (I ⊕ I) ℝ) := by
    simp [hZ_mean, Nat.cast_smul_eq_nsmul]
  have hE_max : (∑ i : Fin n, ∫ ω, Z i ω ∂μ).lambdaMax ≤ (n : ℝ) := by
    rw [hE_mean, Matrix.IsSymm.lambdaMax_smul Matrix.isSymm_one hnpos_real.le,
      Matrix.lambdaMax_one, mul_one]
  have hE_min : (n : ℝ) ≤ (∑ i : Fin n, ∫ ω, Z i ω ∂μ).lambdaMin := by
    rw [hE_mean, Matrix.IsSymm.lambdaMin_smul Matrix.isSymm_one hnpos_real.le,
      Matrix.lambdaMin_one, mul_one]
  have hcard_sum : (Fintype.card (I ⊕ I) : ℝ) = 2 * (I.card : ℝ) := by
    simp [Fintype.card_sum, two_mul]
  have hexp_tail :
      (I.card : ℝ) * Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ)) ≤
        Real.exp (-t) := by
    have hrate := one_tenth_le_chernoffUpperRate_half
    have harg_le : Real.log (I.card : ℝ) + t ≤
        (n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ) := by
      have h1 : Real.log (I.card : ℝ) + t ≤ (n : ℝ) * (1 / 10 : ℝ) / (I.card : ℝ) := by
        rw [le_div_iff₀ hcard_pos]
        linarith
      have h2 : (n : ℝ) * (1 / 10 : ℝ) / (I.card : ℝ) ≤
          (n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate hnpos_real.le) hcard_pos.le
      exact h1.trans h2
    have hneg_le : -(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ) ≤
        -(Real.log (I.card : ℝ) + t) := by
      have hrew : -(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ) =
          -((n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ)) := by ring
      rw [hrew]
      linarith
    have hexp1 : Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ)) ≤
        (I.card : ℝ)⁻¹ * Real.exp (-t) := by
      calc Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ))
          ≤ Real.exp (-(Real.log (I.card : ℝ) + t)) := Real.exp_le_exp.mpr hneg_le
        _ = Real.exp (-Real.log (I.card : ℝ)) * Real.exp (-t) := by
            rw [neg_add, Real.exp_add]
        _ = (I.card : ℝ)⁻¹ * Real.exp (-t) := by
            rw [Real.exp_neg, Real.exp_log hcard_pos]
    calc (I.card : ℝ) * Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ))
        ≤ (I.card : ℝ) * ((I.card : ℝ)⁻¹ * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_left hexp1 hcard_pos.le
      _ = ((I.card : ℝ) * (I.card : ℝ)⁻¹) * Real.exp (-t) := by ring
      _ = Real.exp (-t) := by rw [mul_inv_cancel₀ hcard_pos.ne', one_mul]
  have hsumZ_herm : ∀ θ : ℝ, ∀ ω, (θ • ∑ i : Fin n, Z i ω).IsHermitian := by
    intro θ ω
    rw [hsumZ ω, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, (hG_herm ω).isSymm_realify.eq]
  have htrace_nonneg : ∀ θ : ℝ, ∀ ω,
      0 ≤ (NormedSpace.exp (θ • ∑ i : Fin n, Z i ω)).trace := fun θ ω =>
    (posSemidef_exp_of_isHermitian (hsumZ_herm θ ω)).trace_nonneg
  have htrace_int : ∀ θ : ℝ,
      Integrable (fun ω => (NormedSpace.exp (θ • ∑ i : Fin n, Z i ω)).trace) μ := by
    intro θ
    let _ : NormedAlgebra ℝ (Matrix (I ⊕ I) (I ⊕ I) ℝ) := Matrix.l2OpNormedAlgebraReal
    let _ : NormedAlgebra ℚ (Matrix (I ⊕ I) (I ⊕ I) ℝ) :=
      .restrictScalars ℚ ℝ (Matrix (I ⊕ I) (I ⊕ I) ℝ)
    let trL : Matrix (I ⊕ I) (I ⊕ I) ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (I ⊕ I) ℝ ℝ)
    have hcont : Continuous (fun M : Matrix (I ⊕ I) (I ⊕ I) ℝ =>
        (NormedSpace.exp (θ • M)).trace) :=
      trL.continuous.comp (NormedSpace.exp_continuous.comp (continuous_const_smul θ))
    have hsum_meas : AEMeasurable (fun ω => ∑ i : Fin n, Z i ω) μ := by
      induction (univ : Finset (Fin n)) using Finset.induction with
      | empty => exact aemeasurable_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hZ_meas a).add ih
    have hbdd : ∀ᵐ ω ∂μ,
        ‖(NormedSpace.exp (θ • ∑ i : Fin n, Z i ω)).trace‖ ≤
          (Fintype.card (I ⊕ I) : ℝ) *
            Real.exp (|θ| * ((n : ℝ) * (I.card : ℝ))) := by
      filter_upwards with ω
      have hsum_norm : ‖∑ i : Fin n, Z i ω‖ ≤ (n : ℝ) * (I.card : ℝ) := by
        calc ‖∑ i : Fin n, Z i ω‖
            ≤ ∑ i : Fin n, ‖Z i ω‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin n, (I.card : ℝ) :=
              Finset.sum_le_sum fun i _ => realify_fourierRankOneMatrix_norm_le hI (X i ω)
          _ = (n : ℝ) * (I.card : ℝ) := by simp
      have hA_norm : ‖θ • ∑ i : Fin n, Z i ω‖ ≤ |θ| * ((n : ℝ) * (I.card : ℝ)) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hsum_norm (abs_nonneg θ)
      have hexp_norm : ‖NormedSpace.exp (θ • ∑ i : Fin n, Z i ω)‖ ≤
          Real.exp (|θ| * ((n : ℝ) * (I.card : ℝ))) :=
        norm_exp_le_of_isHermitian_mc (hsumZ_herm θ ω) hA_norm
      exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
        (mul_le_mul_of_nonneg_left hexp_norm (Nat.cast_nonneg _))
    exact Integrable.of_bound (hcont.measurable.comp_aemeasurable hsum_meas).aestronglyMeasurable
      _ hbdd
  let E_up : Set Ω := {ω | ¬ (G ω ≤ (3 * n / 2 : ℝ) • (1 : Matrix I I ℂ))}
  let E_lo : Set Ω := {ω | ¬ ((n / 2 : ℝ) • (1 : Matrix I I ℂ) ≤ G ω)}
  have hE_up : μ.real E_up ≤ Real.exp (-t) := by
    let θ : ℝ := Real.log (1 + (1 / 2 : ℝ)) / (I.card : ℝ)
    have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg (by norm_num)) hcard_pos.le
    let c : ℝ := 2 * Real.exp (θ * ((1 + (1 / 2 : ℝ)) * (n : ℝ)))
    have hc_pos : 0 < c := by positivity
    have hsub : E_up ⊆ {ω | c ≤ (NormedSpace.exp (θ • ∑ i : Fin n, Z i ω)).trace} := by
      intro ω hω
      change ¬ (G ω ≤ (3 * n / 2 : ℝ) • (1 : Matrix I I ℂ)) at hω
      have hnot : ¬ (G ω ≤ ((1 + (1 / 2 : ℝ)) * (n : ℝ)) • (1 : Matrix I I ℂ)) := by
        have hrew : (1 + (1 / 2 : ℝ)) * (n : ℝ) = (3 * n / 2 : ℝ) := by ring
        rwa [hrew]
      change c ≤ (NormedSpace.exp (θ • ∑ i : Fin n, Z i ω)).trace
      rw [hsumZ ω]
      exact two_mul_exp_le_trace_exp_realify_of_not_le_smul_one (hG_herm ω) hnot hθ
    have hmarkov : c * μ.real E_up ≤
        ∫ ω, (NormedSpace.exp (θ • ∑ i : Fin n, Z i ω)).trace ∂μ :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans
        (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (htrace_nonneg θ))
          (htrace_int θ) c)
    have hmgf := Matrix.integral_trace_exp_smul_sum_le_upper hZ_ind hZ_meas
      (fun i _ => hZ_psd i) hcard_pos (fun i _ => hZ_bdd i) hE_max hθ
    have hmul : c * μ.real E_up ≤
        (Fintype.card (I ⊕ I) : ℝ) *
          Real.exp (((Real.exp (θ * (I.card : ℝ)) - 1) / (I.card : ℝ)) * (n : ℝ)) :=
      hmarkov.trans hmgf
    have hdiv : μ.real E_up ≤
        ((Fintype.card (I ⊕ I) : ℝ) *
          Real.exp (((Real.exp (θ * (I.card : ℝ)) - 1) / (I.card : ℝ)) * (n : ℝ))) / c :=
      (le_div_iff₀' hc_pos).mpr hmul
    have heq_rate :
        ((Fintype.card (I ⊕ I) : ℝ) *
          Real.exp (((Real.exp (θ * (I.card : ℝ)) - 1) / (I.card : ℝ)) * (n : ℝ))) / c =
        (I.card : ℝ) * Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ)) := by
      have hθR : θ * (I.card : ℝ) = Real.log (1 + (1 / 2 : ℝ)) := div_mul_cancel₀ _ hcard_pos.ne'
      simp only [c, hcard_sum]
      rw [hθR, Real.exp_log (by norm_num : (0 : ℝ) < 1 + 1 / 2), Matrix.chernoffUpperRate_def]
      have h2cancel : (2 * (I.card : ℝ) *
          Real.exp ((1 + 1 / 2 - 1) / (I.card : ℝ) * (n : ℝ))) /
          (2 * Real.exp (θ * ((1 + 1 / 2) * (n : ℝ)))) =
          (I.card : ℝ) *
            (Real.exp ((1 + 1 / 2 - 1) / (I.card : ℝ) * (n : ℝ)) /
              Real.exp (θ * ((1 + 1 / 2) * (n : ℝ)))) := by ring
      rw [h2cancel, ← Real.exp_sub]
      congr 2
      have hθt : θ * ((1 + 1 / 2) * (n : ℝ)) =
          ((n : ℝ) / (I.card : ℝ)) * ((1 + 1 / 2) * Real.log (1 + 1 / 2)) := by
        simp only [θ]; ring
      rw [hθt]
      ring
    exact (hdiv.trans_eq heq_rate).trans hexp_tail
  have hE_lo : μ.real E_lo ≤ Real.exp (-t) := by
    let θ : ℝ := Real.log (1 - (1 / 2 : ℝ)) / (I.card : ℝ)
    have hθ : θ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by norm_num) (by norm_num)) hcard_pos.le
    let c : ℝ := 2 * Real.exp (θ * ((1 - (1 / 2 : ℝ)) * (n : ℝ)))
    have hc_pos : 0 < c := by positivity
    have hsub : E_lo ⊆ {ω | c ≤ (NormedSpace.exp (θ • ∑ i : Fin n, Z i ω)).trace} := by
      intro ω hω
      change ¬ ((n / 2 : ℝ) • (1 : Matrix I I ℂ) ≤ G ω) at hω
      have hnot : ¬ (((1 - (1 / 2 : ℝ)) * (n : ℝ)) • (1 : Matrix I I ℂ) ≤ G ω) := by
        have hrew : (1 - (1 / 2 : ℝ)) * (n : ℝ) = (n / 2 : ℝ) := by ring
        rwa [hrew]
      change c ≤ (NormedSpace.exp (θ • ∑ i : Fin n, Z i ω)).trace
      rw [hsumZ ω]
      exact two_mul_exp_le_trace_exp_realify_of_not_smul_one_le (hG_herm ω) hnot hθ
    have hmarkov : c * μ.real E_lo ≤
        ∫ ω, (NormedSpace.exp (θ • ∑ i : Fin n, Z i ω)).trace ∂μ :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le).trans
        (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (htrace_nonneg θ))
          (htrace_int θ) c)
    have hmgf := Matrix.integral_trace_exp_smul_sum_le_lower hZ_ind hZ_meas
      (fun i _ => hZ_psd i) hcard_pos (fun i _ => hZ_bdd i) hE_min hθ
    have hmul : c * μ.real E_lo ≤
        (Fintype.card (I ⊕ I) : ℝ) *
          Real.exp (((Real.exp (θ * (I.card : ℝ)) - 1) / (I.card : ℝ)) * (n : ℝ)) :=
      hmarkov.trans hmgf
    have hdiv : μ.real E_lo ≤
        ((Fintype.card (I ⊕ I) : ℝ) *
          Real.exp (((Real.exp (θ * (I.card : ℝ)) - 1) / (I.card : ℝ)) * (n : ℝ))) / c :=
      (le_div_iff₀' hc_pos).mpr hmul
    have heq_rate :
        ((Fintype.card (I ⊕ I) : ℝ) *
          Real.exp (((Real.exp (θ * (I.card : ℝ)) - 1) / (I.card : ℝ)) * (n : ℝ))) / c =
        (I.card : ℝ) * Real.exp (-(n : ℝ) * Matrix.chernoffLowerRate (1 / 2) / (I.card : ℝ)) := by
      have hθR : θ * (I.card : ℝ) = Real.log (1 - (1 / 2 : ℝ)) := div_mul_cancel₀ _ hcard_pos.ne'
      simp only [c, hcard_sum]
      rw [hθR, Real.exp_log (by norm_num : (0 : ℝ) < 1 - 1 / 2), Matrix.chernoffLowerRate_def]
      have h2cancel : (2 * (I.card : ℝ) *
          Real.exp ((1 - 1 / 2 - 1) / (I.card : ℝ) * (n : ℝ))) /
          (2 * Real.exp (θ * ((1 - 1 / 2) * (n : ℝ)))) =
          (I.card : ℝ) *
            (Real.exp ((1 - 1 / 2 - 1) / (I.card : ℝ) * (n : ℝ)) /
              Real.exp (θ * ((1 - 1 / 2) * (n : ℝ)))) := by ring
      rw [h2cancel, ← Real.exp_sub]
      congr 2
      have hθt : θ * ((1 - 1 / 2) * (n : ℝ)) =
          ((n : ℝ) / (I.card : ℝ)) * ((1 - 1 / 2) * Real.log (1 - 1 / 2)) := by
        simp only [θ]; ring
      rw [hθt]
      ring
    have hlow_to_up :
        (I.card : ℝ) * Real.exp (-(n : ℝ) * Matrix.chernoffLowerRate (1 / 2) / (I.card : ℝ)) ≤
        (I.card : ℝ) * Real.exp (-(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcard_pos.le
      have hrate_le := Matrix.chernoffUpperRate_le_chernoffLowerRate
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have hmul_le : (n : ℝ) * Matrix.chernoffUpperRate (1 / 2) ≤
          (n : ℝ) * Matrix.chernoffLowerRate (1 / 2) :=
        mul_le_mul_of_nonneg_left hrate_le hnpos_real.le
      have hdiv_le : (n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ) ≤
          (n : ℝ) * Matrix.chernoffLowerRate (1 / 2) / (I.card : ℝ) :=
        div_le_div_of_nonneg_right hmul_le hcard_pos.le
      have hrew1 : -(n : ℝ) * Matrix.chernoffLowerRate (1 / 2) / (I.card : ℝ) =
          -((n : ℝ) * Matrix.chernoffLowerRate (1 / 2) / (I.card : ℝ)) := by ring
      have hrew2 : -(n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ) =
          -((n : ℝ) * Matrix.chernoffUpperRate (1 / 2) / (I.card : ℝ)) := by ring
      rw [hrew1, hrew2]
      linarith
    exact ((hdiv.trans_eq heq_rate).trans hlow_to_up).trans hexp_tail
  let G_good : Set Ω := {ω |
    let G := (fourierDesignMatrix (fun i => X i ω) I)ᴴ *
      fourierDesignMatrix (fun i => X i ω) I
    (n / 2 : ℝ) • (1 : Matrix I I ℂ) ≤ G ∧ G ≤ (3 * n / 2 : ℝ) • (1 : Matrix I I ℂ)}
  have huniv : (Set.univ : Set Ω) ⊆ G_good ∪ (E_lo ∪ E_up) := by
    intro ω _
    by_cases hlo : (n / 2 : ℝ) • (1 : Matrix I I ℂ) ≤ G ω
    · by_cases hhi : G ω ≤ (3 * n / 2 : ℝ) • (1 : Matrix I I ℂ)
      · exact Or.inl ⟨hlo, hhi⟩
      · exact Or.inr (Or.inr hhi)
    · exact Or.inr (Or.inl hlo)
  have hcover : (1 : ℝ) ≤ μ.real G_good + μ.real (E_lo ∪ E_up) := by
    calc (1 : ℝ) = μ.real (Set.univ : Set Ω) := probReal_univ.symm
      _ ≤ μ.real (G_good ∪ (E_lo ∪ E_up)) := measureReal_mono huniv
      _ ≤ μ.real G_good + μ.real (E_lo ∪ E_up) := measureReal_union_le _ _
  have hunion_le : μ.real (E_lo ∪ E_up) ≤ μ.real E_lo + μ.real E_up :=
    measureReal_union_le E_lo E_up
  change 1 - 2 * Real.exp (-t) ≤ μ.real G_good
  linarith

/-- **High-probability noise Fourier coefficient variance bound** (`main.tex:1658-1668`): for
nonempty `I`, `t > 0`, `n ≥ 10 |I| (log |I| + t)`, i.i.d. uniform sample points `X_1, …, X_n` on
`Torus d`, and zero-mean uncorrelated complex noise `ε` of variance `σ ^ 2`, with probability at
least `1 - 2 * exp (-t)` in `X`,
`2 * σ ^ 2 / (3 * n) ≤ 𝔼_ε[|(lsqrAnovaCoeffs (fourierDesignMatrix X I) ε)_k|^2] ≤ 2 * σ ^ 2 / n`. -/
theorem noise_fourier_coeff_expected_sq_high_prob {d n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {I : Finset (Fin d → ℤ)} (hI : I.Nonempty) {t : ℝ} (ht : 0 < t)
    (hn : 10 * (I.card : ℝ) * (Real.log I.card + t) ≤ (n : ℝ))
    {X : Fin n → Ω → Torus d} (hX_ind : ProbabilityTheory.iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_unif : ∀ i, Measure.map (X i) μ = volume)
    {ε : Fin n → Ω' → ℂ} {σ : ℝ}
    (hε_int : ∀ i, Integrable (ε i) ν)
    (hε_cov_int : ∀ i j, Integrable (fun ω' => ε i ω' * star (ε j ω')) ν)
    (hε_cov : ∀ i j, ∫ ω', ε i ω' * star (ε j ω') ∂ν = if i = j then (σ ^ 2 : ℂ) else 0)
    (k : I) :
    1 - 2 * Real.exp (-t) ≤
      μ.real {ω |
        let L := fourierDesignMatrix (fun i => X i ω) I
        2 * σ ^ 2 / (3 * n : ℝ) ≤
            ∫ ω', ‖lsqrAnovaCoeffs L (fun i => ε i ω') k‖ ^ 2 ∂ν ∧
          ∫ ω', ‖lsqrAnovaCoeffs L (fun i => ε i ω') k‖ ^ 2 ∂ν ≤
            2 * σ ^ 2 / (n : ℝ)} := by
  have hcard_ge_one : (1 : ℝ) ≤ (I.card : ℝ) := Nat.one_le_cast.mpr hI.card_pos
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hlog_nonneg : 0 ≤ Real.log I.card := Real.log_nonneg hcard_ge_one
  have hnpos_real : (0 : ℝ) < (n : ℝ) := by
    have : 0 < 10 * (I.card : ℝ) * (Real.log I.card + t) := by positivity
    linarith
  have hn_pos : 0 < n := Nat.cast_pos.mp hnpos_real
  have hgram := fourier_gram_matrix_loewner_high_prob hI ht hn hX_ind hX_meas hX_unif
  have hsub : {ω |
        let G := (fourierDesignMatrix (fun i => X i ω) I)ᴴ *
          fourierDesignMatrix (fun i => X i ω) I
        (n / 2 : ℝ) • (1 : Matrix I I ℂ) ≤ G ∧ G ≤ (3 * n / 2 : ℝ) • (1 : Matrix I I ℂ)} ⊆
      {ω |
        let L := fourierDesignMatrix (fun i => X i ω) I
        2 * σ ^ 2 / (3 * n : ℝ) ≤
            ∫ ω', ‖lsqrAnovaCoeffs L (fun i => ε i ω') k‖ ^ 2 ∂ν ∧
          ∫ ω', ‖lsqrAnovaCoeffs L (fun i => ε i ω') k‖ ^ 2 ∂ν ≤
            2 * σ ^ 2 / (n : ℝ)} := by
    intro ω ⟨hlo, hhi⟩
    exact noise_fourier_coeff_expected_sq_conditioned
      (fourierDesignMatrix (fun i => X i ω) I) hn_pos hlo hhi hε_int hε_cov_int hε_cov k
  exact hgram.trans (measureReal_mono hsub)

end HighProbabilityDesign

end Papers.arxiv_2511_00251
