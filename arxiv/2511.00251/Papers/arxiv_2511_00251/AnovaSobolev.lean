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
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Pi

/-!
# ANOVA Decomposition and Anisotropic Sobolev Bounds (`arXiv:2511.00251`, Section 2)

This module formalizes Section 2 of Felix Bartel and Pascal Schröter, *Learning and Leveraging
Anisotropy Parameters in ANOVA Approximation* (`arXiv:2511.00251`):

* Orthogonal Fourier projection identities on `L2Torus d` (`mFourierCoeff_fourierProj`,
  `norm_sq_fourierProj`, `inner_fourierProj_eq_zero_of_disjoint`,
  `fourierProj_union_of_disjoint`, `norm_sq_sub_fourierProj`).
* Disjointness of ANOVA frequency boxes (`freqSupport_eq_of_mem_anovaBoxFreqSet`,
  `disjoint_anovaBoxFreqSet`), `L²(𝕋ᵈ)` ANOVA orthogonality and completeness
  (`sum_anovaTermL2`, `inner_anovaTermL2_eq_zero`), and the recursive integral projection formula
  on trigonometric monomials (`anovaTerm_mFourier`).
* Optimality of the normal-equation least-squares solution (`lsqrResidualSq_le_of_isUnit`) and
  Lemma `anovaerror` (`anova_error_splitting`), splitting the squared `L²` approximation error
  across ANOVA components.
* Lemma `lemma:Fouriercharacter` (`mem_anisotropicSobolevWeak_iff_fourier`), mixed weak
  derivative regularity (`exists_mixed_weak_deriv_of_anisotropicSobolevWeak`), Lemma
  `boxprojection` (`box_projection_sup_error`), and the anisotropic truncation error bound
  `\eqref{eq:behavior}` (`anova_truncation_error_le`).

## Main declarations

* `Papers.arxiv_2511_00251.mFourierCoeff_fourierProj`
* `Papers.arxiv_2511_00251.norm_sq_fourierProj`
* `Papers.arxiv_2511_00251.inner_fourierProj_eq_zero_of_disjoint`
* `Papers.arxiv_2511_00251.fourierProj_union_of_disjoint`
* `Papers.arxiv_2511_00251.norm_sq_sub_fourierProj`
* `Papers.arxiv_2511_00251.freqSupport_eq_of_mem_anovaBoxFreqSet`
* `Papers.arxiv_2511_00251.disjoint_anovaBoxFreqSet`
* `Papers.arxiv_2511_00251.sum_anovaTermL2`
* `Papers.arxiv_2511_00251.inner_anovaTermL2_eq_zero`
* `Papers.arxiv_2511_00251.anovaTerm_mFourier`
* `Papers.arxiv_2511_00251.lsqrResidualSq_le_of_isUnit`
* `Papers.arxiv_2511_00251.anova_error_splitting`
* `Papers.arxiv_2511_00251.mem_anisotropicSobolevWeak_iff_fourier`
* `Papers.arxiv_2511_00251.HasWeakMixedDeriv`
* `Papers.arxiv_2511_00251.exists_mixed_weak_deriv_of_anisotropicSobolevWeak`
* `Papers.arxiv_2511_00251.box_projection_sup_error`
* `Papers.arxiv_2511_00251.anova_truncation_error_le`

## Source correspondence

* `main.tex`, Section 2.1:
  - ANOVA decomposition and Fourier support characterization: `sum_anovaTermL2`,
    `inner_anovaTermL2_eq_zero`, `anovaTerm_mFourier`.
  - Normal equations `\eqref{eq:lsqr}`: `lsqrResidualSq_le_of_isUnit`.
  - Lemma `\label{anovaerror}`: `anova_error_splitting`.
* `main.tex`, Section 2.2:
  - Lemma `\label{lemma:Fouriercharacter}`: `mem_anisotropicSobolevWeak_iff_fourier`.
  - Mixed derivative remark (line 1483): `HasWeakMixedDeriv`,
    `exists_mixed_weak_deriv_of_anisotropicSobolevWeak`.
  - Lemma `\label{boxprojection}`: `box_projection_sup_error`.
* `main.tex`, Section 3 (`\eqref{eq:behavior}`, lines 1585–1590):
  - Anisotropic ANOVA truncation error bound: `anova_truncation_error_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Submodule
open scoped Matrix

namespace Papers.arxiv_2511_00251

/-- Local normalized Haar measure on `UnitAddCircle`, matching `AddCircleMulti`. -/
local instance instMeasureSpaceUnitAddCircleAnova : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- Local probability measure instance on `UnitAddCircle`. -/
local instance instIsProbabilityMeasureUnitAddCircleAnova :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### 1. Orthogonal Fourier Projections on `L²(𝕋ᵈ)` -/

private lemma mFourierCoeff_eq_inner {d : ℕ} (f : L2Torus d) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f k =
      inner ℂ (UnitAddTorus.mFourierLp (d := Fin d) 2 k) f := by
  rw [← UnitAddTorus.mFourierBasis_repr f k, HilbertBasis.repr_apply_apply,
    UnitAddTorus.coe_mFourierBasis]

private lemma mFourierCoeff_sub {d : ℕ} (f g : L2Torus d) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (f - g) k =
      UnitAddTorus.mFourierCoeff f k - UnitAddTorus.mFourierCoeff g k := by
  rw [mFourierCoeff_eq_inner, inner_sub_right, ← mFourierCoeff_eq_inner,
    ← mFourierCoeff_eq_inner]

private lemma mFourierCoeff_inj {d : ℕ} {f g : L2Torus d}
    (h : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k) :
    f = g := by
  apply UnitAddTorus.mFourierBasis.repr.injective
  ext k
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
  exact h k

private lemma summable_finset_sum' {α ι : Type*} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Summable (f i)) :
    Summable fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma mFourierLp_mem_fourierSubspace {d : ℕ} {I : Set (Fin d → ℤ)} {k : Fin d → ℤ}
    (hk : k ∈ I) :
    UnitAddTorus.mFourierLp (d := Fin d) 2 k ∈ fourierSubspace I := by
  rw [fourierSubspace_def]
  exact subset_closure (Submodule.subset_span ⟨k, hk, rfl⟩)

private lemma mFourierLp_mem_orthogonal_fourierSubspace {d : ℕ} {I : Set (Fin d → ℤ)}
    {k : Fin d → ℤ} (hk : k ∉ I) :
    UnitAddTorus.mFourierLp (d := Fin d) 2 k ∈ (fourierSubspace I)ᗮ := by
  rw [fourierSubspace_def, Submodule.mem_orthogonal]
  intro u hu
  have hclosed :
      IsClosed {v : L2Torus d | inner ℂ v (UnitAddTorus.mFourierLp (d := Fin d) 2 k) = 0} :=
    isClosed_eq (Continuous.inner continuous_id continuous_const) continuous_const
  refine closure_minimal (fun v hv => ?_) hclosed hu
  change inner ℂ v (UnitAddTorus.mFourierLp (d := Fin d) 2 k) = 0
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    exact UnitAddTorus.orthonormal_mFourier.2 hjk
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- The `k`-th Fourier coefficient of `fourierProj I f` equals `f̂_k` on `I` and `0` outside `I`. -/
theorem mFourierCoeff_fourierProj {d : ℕ} (I : Set (Fin d → ℤ)) (f : L2Torus d)
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fourierProj I f) k =
      I.indicator (UnitAddTorus.mFourierCoeff f) k := by
  rw [fourierProj_def, mFourierCoeff_eq_inner, ← Submodule.inner_starProjection_left_eq_right]
  by_cases hk : k ∈ I
  · rw [Set.indicator_of_mem hk,
      Submodule.starProjection_eq_self_iff.mpr (mFourierLp_mem_fourierSubspace hk),
      ← mFourierCoeff_eq_inner]
  · rw [Set.indicator_of_notMem hk,
      ((fourierSubspace I).starProjection_apply_eq_zero_iff).mpr
        (mFourierLp_mem_orthogonal_fourierSubspace hk), inner_zero_left]

private lemma norm_sq_eq_tsum_mFourierCoeff {d : ℕ} (f : L2Torus d) :
    ‖f‖ ^ 2 = ∑' k : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
  have hsum := RCLike.hasSum_re ℂ (UnitAddTorus.mFourierBasis.hasSum_inner_mul_inner f f)
  have hterm :
      (fun k : Fin d → ℤ =>
        RCLike.re (inner ℂ f (UnitAddTorus.mFourierBasis k) *
          inner ℂ (UnitAddTorus.mFourierBasis k) f)) =
        fun k : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
    ext k
    rw [UnitAddTorus.coe_mFourierBasis, ← inner_conj_symm, ← mFourierCoeff_eq_inner,
      RCLike.conj_mul]
    norm_cast
  rw [hterm, inner_self_eq_norm_sq] at hsum
  exact hsum.tsum_eq.symm

private lemma inner_eq_tsum_mFourierCoeff {d : ℕ} (f g : L2Torus d) :
    inner ℂ f g =
      ∑' k : Fin d → ℤ,
        starRingEnd ℂ (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff g k := by
  rw [← UnitAddTorus.mFourierBasis.tsum_inner_mul_inner f g]
  refine tsum_congr fun k => ?_
  rw [UnitAddTorus.coe_mFourierBasis, ← inner_conj_symm, ← mFourierCoeff_eq_inner,
    ← mFourierCoeff_eq_inner]

/-- Parseval identity for `fourierProj I f`. -/
theorem norm_sq_fourierProj {d : ℕ} (I : Set (Fin d → ℤ)) (f : L2Torus d) :
    ‖fourierProj I f‖ ^ 2 =
      ∑' k : Fin d → ℤ, I.indicator (fun k => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) k := by
  rw [norm_sq_eq_tsum_mFourierCoeff]
  refine tsum_congr fun k => ?_
  rw [mFourierCoeff_fourierProj]
  by_cases hk : k ∈ I <;> simp [hk]

/-- Projections onto disjoint frequency sets `I` and `J` are orthogonal in `L²(𝕋ᵈ)`. -/
theorem inner_fourierProj_eq_zero_of_disjoint {d : ℕ} {I J : Set (Fin d → ℤ)}
    (hIJ : Disjoint I J) (f g : L2Torus d) :
    inner ℂ (fourierProj I f) (fourierProj J g) = 0 := by
  rw [inner_eq_tsum_mFourierCoeff]
  have hzero :
      (fun k : Fin d → ℤ =>
        starRingEnd ℂ (UnitAddTorus.mFourierCoeff (fourierProj I f) k) *
          UnitAddTorus.mFourierCoeff (fourierProj J g) k) =
        fun _ => 0 := by
    ext k
    rw [mFourierCoeff_fourierProj, mFourierCoeff_fourierProj]
    by_cases hkI : k ∈ I <;> by_cases hkJ : k ∈ J
    · exact absurd hkJ (Set.disjoint_left.mp hIJ hkI)
    · simp [hkI, hkJ]
    · simp [hkI, hkJ]
    · simp [hkI, hkJ]
  rw [hzero, tsum_zero]

/-- Projections onto disjoint frequency sets add up to the projection onto their union. -/
theorem fourierProj_union_of_disjoint {d : ℕ} {I J : Set (Fin d → ℤ)}
    (hIJ : Disjoint I J) (f : L2Torus d) :
    fourierProj (I ∪ J) f = fourierProj I f + fourierProj J f := by
  apply mFourierCoeff_inj
  intro k
  rw [mFourierCoeff_eq_inner (fourierProj I f + fourierProj J f) k, inner_add_right,
    ← mFourierCoeff_eq_inner, ← mFourierCoeff_eq_inner, mFourierCoeff_fourierProj,
    mFourierCoeff_fourierProj, mFourierCoeff_fourierProj]
  by_cases hkI : k ∈ I <;> by_cases hkJ : k ∈ J
  · exact absurd hkJ (Set.disjoint_left.mp hIJ hkI)
  · simp [hkI, hkJ]
  · simp [hkI, hkJ]
  · simp [hkI, hkJ]

/-- Parseval identity for the projection tail `f - fourierProj I f`. -/
theorem norm_sq_sub_fourierProj {d : ℕ} (I : Set (Fin d → ℤ)) (f : L2Torus d) :
    ‖f - fourierProj I f‖ ^ 2 =
      ∑' k : Fin d → ℤ, Iᶜ.indicator (fun k => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) k := by
  rw [norm_sq_eq_tsum_mFourierCoeff]
  refine tsum_congr fun k => ?_
  rw [mFourierCoeff_sub, mFourierCoeff_fourierProj]
  by_cases hk : k ∈ I <;> simp [hk]

/-! ### 2. ANOVA Frequency Boxes, ANOVA Decomposition, and Error Splitting (Section 2.1) -/

/-- Every frequency `k ∈ anovaBoxFreqSet m` has coordinate support equal to
`bandwidthSupport m`. -/
theorem freqSupport_eq_of_mem_anovaBoxFreqSet {d : ℕ} {m : Fin d → ℕ} {k : Fin d → ℤ}
    (hk : k ∈ anovaBoxFreqSet m) :
    freqSupport k = bandwidthSupport m := by
  ext j
  simp only [mem_freqSupport_iff, mem_bandwidthSupport_iff]
  have hj := mem_anovaAxisInterval_iff.mp (mem_anovaBoxFreqSet_iff.mp hk j)
  constructor
  · intro hkj
    rcases hj with ⟨_, hk0⟩ | ⟨hm0, _⟩
    · exact absurd hk0 hkj
    · exact hm0
  · intro hmj
    rcases hj with ⟨hm0, _⟩ | ⟨_, hkj, _⟩
    · exact absurd hm0 hmj
    · exact hkj

/-- Distinct ANOVA subsets with matching bandwidth supports yield disjoint frequency boxes. -/
theorem disjoint_anovaBoxFreqSet {d : ℕ} {m : Finset (Fin d) → Fin d → ℕ}
    {u v : Finset (Fin d)} (hu : bandwidthSupport (m u) = u) (hv : bandwidthSupport (m v) = v)
    (huv : u ≠ v) :
    Disjoint (anovaBoxFreqSet (m u)) (anovaBoxFreqSet (m v)) := by
  refine Finset.disjoint_left.mpr fun k hku hkv => huv ?_
  rw [← hu, ← freqSupport_eq_of_mem_anovaBoxFreqSet hku, freqSupport_eq_of_mem_anovaBoxFreqSet hkv,
    hv]

private lemma mFourierCoeff_anovaTermL2 {d : ℕ} (u : Finset (Fin d)) (f : L2Torus d)
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (anovaTermL2 u f) k =
      if freqSupport k = u then UnitAddTorus.mFourierCoeff f k else 0 := by
  rw [anovaTermL2_def, mFourierCoeff_fourierProj]
  by_cases hk : freqSupport k = u <;> simp [hk]

/-- Completeness of the ANOVA decomposition `f = ∑_{𝔲 ⊆ [d]} f_𝔲` in `L²(𝕋ᵈ)`. -/
theorem sum_anovaTermL2 {d : ℕ} (f : L2Torus d) :
    ∑ u : Finset (Fin d), anovaTermL2 u f = f := by
  apply mFourierCoeff_inj
  intro k
  rw [mFourierCoeff_eq_inner, inner_sum]
  simp_rw [← mFourierCoeff_eq_inner, mFourierCoeff_anovaTermL2]
  simp

/-- Pairwise orthogonality `⟪f_𝔲, g_𝔳⟫ = 0` for distinct ANOVA subsets `𝔲 ≠ 𝔳`. -/
theorem inner_anovaTermL2_eq_zero {d : ℕ} {u v : Finset (Fin d)} (huv : u ≠ v)
    (f g : L2Torus d) :
    inner ℂ (anovaTermL2 u f) (anovaTermL2 v g) = 0 := by
  rw [anovaTermL2_def, anovaTermL2_def]
  refine inner_fourierProj_eq_zero_of_disjoint ?_ f g
  exact Set.disjoint_left.mpr fun k hku hkv => huv (hku.symm.trans hkv)

private lemma integralProj_mFourier {d : ℕ} (u : Finset (Fin d)) (k : Fin d → ℤ)
    (x : Torus d) :
    integralProj u (UnitAddTorus.mFourier k) x =
      if freqSupport k ⊆ u then UnitAddTorus.mFourier k x else 0 := by
  rw [integralProj_def]
  have hfun :
      (fun y : Torus d => UnitAddTorus.mFourier k (mergeTorusCoords u x y)) =
        fun y : Torus d => ∏ j : Fin d, fourier (k j) (if j ∈ u then x j else y j) := by
    ext y
    simp [UnitAddTorus.mFourier]
  rw [hfun]
  change (∫ y : (j : Fin d) → UnitAddCircle,
      ∏ j : Fin d, fourier (k j) (if j ∈ u then x j else y j)) = _
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun j (t : UnitAddCircle) => fourier (k j) (if j ∈ u then x j else t))]
  split_ifs with hsub
  · simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hju : j ∈ u
    · simp [hju, integral_const]
    · have hkj : k j = 0 := by
        by_contra hne
        exact hju (hsub (mem_freqSupport_iff.mpr hne))
      simp [hju, hkj, integral_const]
  · rw [Finset.not_subset] at hsub
    rcases hsub with ⟨j, hjk, hju⟩
    refine Finset.prod_eq_zero (mem_univ j) ?_
    have hkj : k j ≠ 0 := mem_freqSupport_iff.mp hjk
    have horth := (orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))) 0 (k j)
    have hne0 : (0 : ℤ) ≠ k j := Ne.symm hkj
    simp only [hne0, ite_false, ContinuousMap.inner_toLp, fourier_zero, map_one,
      mul_one] at horth
    have hmeas :
        (∫ t : UnitAddCircle, fourier (k j) t) =
          ∫ t : AddCircle (1 : ℝ), fourier (k j) t ∂AddCircle.haarAddCircle := rfl
    simp only [hju, ↓reduceIte, hmeas]
    exact horth

/-- Action of the recursive integral ANOVA operator `anovaTerm` on trigonometric monomials:
`f_𝔲 = exp(2πi ⟨k, ·⟩)` if `supp k = 𝔲`, and `0` otherwise. -/
theorem anovaTerm_mFourier {d : ℕ} (u : Finset (Fin d)) (k : Fin d → ℤ) (x : Torus d) :
    anovaTerm u (UnitAddTorus.mFourier k) x =
      if freqSupport k = u then UnitAddTorus.mFourier k x else 0 := by
  induction hn : u.card using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    rw [anovaTerm_eq_sub_ssubset, integralProj_mFourier]
    have hsum :
        ∑ v ∈ u.powerset.erase u, anovaTerm v (UnitAddTorus.mFourier k) x =
          if freqSupport k ∈ u.powerset.erase u then UnitAddTorus.mFourier k x else 0 := by
      have hcongr :
          ∑ v ∈ u.powerset.erase u, anovaTerm v (UnitAddTorus.mFourier k) x =
            ∑ v ∈ u.powerset.erase u,
              if freqSupport k = v then UnitAddTorus.mFourier k x else 0 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hv
        have hlt : v.card < n := by
          rw [← hn]
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩)
        exact ih v.card hlt v rfl
      rw [hcongr]
      simp [Finset.sum_ite_eq]
    rw [hsum]
    simp only [Finset.mem_erase, Finset.mem_powerset]
    by_cases hsub : freqSupport k ⊆ u <;> by_cases heq : freqSupport k = u <;> simp [hsub, heq]

/-- Normal-equation optimality of `lsqrAnovaCoeffs L y` whenever `Lᴴ * L` is invertible. -/
theorem lsqrResidualSq_le_of_isUnit {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix (Fin n) I ℂ) (hdet : IsUnit (Lᴴ * L).det) (y : Fin n → ℂ) (c : I → ℂ) :
    lsqrResidualSq L y (lsqrAnovaCoeffs L y) ≤ lsqrResidualSq L y c := by
  let c₀ := lsqrAnovaCoeffs L y
  let r₀ : Fin n → ℂ := (L *ᵥ c₀) - y
  let w : Fin n → ℂ := L *ᵥ (c - c₀)
  have hnorm : (Lᴴ * L) *ᵥ c₀ = Lᴴ *ᵥ y := by
    dsimp [c₀]
    rw [lsqrAnovaCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have horth : ∑ i : Fin n, r₀ i * starRingEnd ℂ (w i) = 0 := by
    have hterm :
        ∀ i : Fin n,
          r₀ i * starRingEnd ℂ (w i) =
            ∑ k : I, star ((c - c₀) k) * (star (L i k) * r₀ i) := by
      intro i
      simp only [w, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum,
        starRingEnd_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum]
    have hk : (∑ i : Fin n, star (L i k) * r₀ i) = 0 := by
      have hentry : ((Lᴴ * L) *ᵥ c₀ - Lᴴ *ᵥ y) k = 0 := by rw [hnorm, sub_self, Pi.zero_apply]
      have hlhs : ((Lᴴ * L) *ᵥ c₀ - Lᴴ *ᵥ y) k = ∑ i : Fin n, star (L i k) * r₀ i := by
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, r₀,
          mul_sub, Finset.sum_sub_distrib]
        congr 1
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
          mul_assoc]
        rw [Finset.sum_comm]
      exact hlhs.symm.trans hentry
    rw [hk, mul_zero]
  have hsplit :
      lsqrResidualSq L y c = lsqrResidualSq L y c₀ + ∑ i : Fin n, ‖w i‖ ^ 2 := by
    rw [lsqrResidualSq_def, lsqrResidualSq_def]
    have hre : ∑ i : Fin n, 2 * (r₀ i * starRingEnd ℂ (w i)).re = 0 := by
      rw [← Finset.mul_sum, ← Complex.re_sum, horth, Complex.zero_re, mul_zero]
    have hsum :
        ∑ i : Fin n, ‖(L *ᵥ c) i - y i‖ ^ 2 =
          ∑ i : Fin n, (‖r₀ i‖ ^ 2 + ‖w i‖ ^ 2 + 2 * (r₀ i * starRingEnd ℂ (w i)).re) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdecomp : (L *ᵥ c) i - y i = r₀ i + w i := by
        simp [r₀, w, Matrix.mulVec_sub]
      rw [hdecomp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    simp only [Finset.sum_add_distrib, r₀, Pi.sub_apply] at hsum hre
    rw [hsum, hre, add_zero]
  rw [hsplit]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma mFourierCoeff_trigPolyOfCoeffsL2 {d : ℕ} (I : Finset (Fin d → ℤ)) (c : I → ℂ)
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (trigPolyOfCoeffsL2 I c) k =
      if hk : k ∈ I then c ⟨k, hk⟩ else 0 := by
  rw [trigPolyOfCoeffsL2_def, mFourierCoeff_eq_inner, inner_sum]
  simp_rw [inner_smul_right]
  have horth :
      ∀ j : I,
        c j * inner ℂ (UnitAddTorus.mFourierLp (d := Fin d) 2 k)
          (UnitAddTorus.mFourierLp (d := Fin d) 2 j.1) =
          if j.1 = k then c j else 0 := by
    intro j
    by_cases hjk : j.1 = k
    · subst hjk
      simp [UnitAddTorus.orthonormal_mFourier.1 j.1]
    · have hkj : k ≠ j.1 := Ne.symm hjk
      simp [hjk, UnitAddTorus.orthonormal_mFourier.2 hkj]
  simp_rw [horth]
  by_cases hk : k ∈ I
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hne
      have hjk : j.1 ≠ k := fun h => hne (Subtype.ext h)
      simp [hjk]
    · intro hnot
      exact absurd (mem_univ _) hnot
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    intro j _
    have hjk : j.1 ≠ k := fun h => hk (h ▸ j.2)
    simp [hjk]

private lemma mFourierCoeff_lsqrAnovaApproxL2_eq_zero_of_not_mem {d n : ℕ}
    (X : Fin n → Torus d) (I : Finset (Fin d → ℤ)) (y : Fin n → ℂ) {k : Fin d → ℤ}
    (hk : k ∉ I) :
    UnitAddTorus.mFourierCoeff (lsqrAnovaApproxL2 X I y) k = 0 := by
  rw [lsqrAnovaApproxL2_def, mFourierCoeff_trigPolyOfCoeffsL2]
  simp [hk]

/-- Lemma `anovaerror` (`main.tex:1430-1435`): the squared `L²(𝕋ᵈ)` error of the least-squares
ANOVA estimator splits orthogonally across active ANOVA subsets `𝔲 ∈ U` and inactive subsets
`𝔲 ∈ 𝒫([d]) \ U`. -/
theorem anova_error_splitting {d n : ℕ} (U : Finset (Finset (Fin d)))
    (m : Finset (Fin d) → Fin d → ℕ) (hm : ∀ u ∈ U, bandwidthSupport (m u) = u)
    (X : Fin n → Torus d) (y : Fin n → ℂ) (f : L2Torus d) :
    ‖lsqrAnovaApproxL2 X (anovaFreqUnion U m) y - f‖ ^ 2 =
      (∑ u ∈ U,
        ‖fourierProj (anovaBoxFreqSet (m u) : Set (Fin d → ℤ))
            (lsqrAnovaApproxL2 X (anovaFreqUnion U m) y) - anovaTermL2 u f‖ ^ 2) +
        ∑ u ∈ univ \ U, ‖anovaTermL2 u f‖ ^ 2 := by
  let g := lsqrAnovaApproxL2 X (anovaFreqUnion U m) y
  have htermU :
      ∀ u ∈ U,
        ‖fourierProj (anovaBoxFreqSet (m u) : Set (Fin d → ℤ)) g - anovaTermL2 u f‖ ^ 2 =
          ∑' k : Fin d → ℤ,
            if freqSupport k = u then
              ‖UnitAddTorus.mFourierCoeff g k - UnitAddTorus.mFourierCoeff f k‖ ^ 2
            else
              0 := by
    intro u hu
    rw [norm_sq_eq_tsum_mFourierCoeff]
    refine tsum_congr fun k => ?_
    rw [mFourierCoeff_sub, mFourierCoeff_fourierProj, mFourierCoeff_anovaTermL2]
    by_cases hku : freqSupport k = u
    · by_cases hkbox : k ∈ (anovaBoxFreqSet (m u) : Set (Fin d → ℤ))
      · simp [hku, hkbox]
      · have hnotunion : k ∉ anovaFreqUnion U m := by
          rw [mem_anovaFreqUnion_iff]
          rintro ⟨v, hv, hkv⟩
          have hvu : v = u := by
            rw [← hm v hv, ← freqSupport_eq_of_mem_anovaBoxFreqSet hkv, hku]
          exact hkbox (Finset.mem_coe.mpr (hvu ▸ hkv))
        have hgk : UnitAddTorus.mFourierCoeff g k = 0 :=
          mFourierCoeff_lsqrAnovaApproxL2_eq_zero_of_not_mem X (anovaFreqUnion U m) y hnotunion
        simp [hku, hkbox, hgk]
    · have hkbox : k ∉ (anovaBoxFreqSet (m u) : Set (Fin d → ℤ)) := by
        rw [Finset.mem_coe]
        exact fun hkbox => hku ((freqSupport_eq_of_mem_anovaBoxFreqSet hkbox).trans (hm u hu))
      simp [hku, hkbox]
  have htermCompl :
      ∀ u ∈ univ \ U,
        ‖anovaTermL2 u f‖ ^ 2 =
          ∑' k : Fin d → ℤ,
            if freqSupport k = u then
              ‖UnitAddTorus.mFourierCoeff g k - UnitAddTorus.mFourierCoeff f k‖ ^ 2
            else
              0 := by
    intro u hu
    have hu_not : u ∉ U := (Finset.mem_sdiff.mp hu).2
    rw [norm_sq_eq_tsum_mFourierCoeff]
    refine tsum_congr fun k => ?_
    rw [mFourierCoeff_anovaTermL2]
    split_ifs with hku
    · have hnotunion : k ∉ anovaFreqUnion U m := by
        rw [mem_anovaFreqUnion_iff]
        rintro ⟨v, hv, hkv⟩
        have hvu : v = u := by
          rw [← hm v hv, ← freqSupport_eq_of_mem_anovaBoxFreqSet hkv, hku]
        exact hu_not (hvu ▸ hv)
      have hgk : UnitAddTorus.mFourierCoeff g k = 0 :=
        mFourierCoeff_lsqrAnovaApproxL2_eq_zero_of_not_mem X (anovaFreqUnion U m) y hnotunion
      simp [hgk]
    · simp
  have hsumm :
      ∀ u : Finset (Fin d),
        Summable fun k : Fin d → ℤ =>
          if freqSupport k = u then
            ‖UnitAddTorus.mFourierCoeff g k - UnitAddTorus.mFourierCoeff f k‖ ^ 2
          else
            0 := by
    intro u
    have hgf :
        Summable fun k : Fin d → ℤ =>
          ‖UnitAddTorus.mFourierCoeff g k - UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
      simp_rw [← mFourierCoeff_sub]
      simpa using (UnitAddTorus.hasSum_sq_mFourierCoeff (g - f)).summable
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_) hgf
    split_ifs
    · exact le_rfl
    · positivity
  have hsumU :
      (∑ u ∈ U,
        ‖fourierProj (anovaBoxFreqSet (m u) : Set (Fin d → ℤ)) g - anovaTermL2 u f‖ ^ 2) =
        ∑' k : Fin d → ℤ,
          ∑ u ∈ U,
            if freqSupport k = u then
              ‖UnitAddTorus.mFourierCoeff g k - UnitAddTorus.mFourierCoeff f k‖ ^ 2
            else
              0 := by
    rw [Finset.sum_congr rfl htermU, ← Summable.tsum_finsetSum (fun u _ => hsumm u)]
  have hsumCompl :
      (∑ u ∈ univ \ U, ‖anovaTermL2 u f‖ ^ 2) =
        ∑' k : Fin d → ℤ,
          ∑ u ∈ univ \ U,
            if freqSupport k = u then
              ‖UnitAddTorus.mFourierCoeff g k - UnitAddTorus.mFourierCoeff f k‖ ^ 2
            else
              0 := by
    rw [Finset.sum_congr rfl htermCompl, ← Summable.tsum_finsetSum (fun u _ => hsumm u)]
  change ‖g - f‖ ^ 2 = _
  rw [hsumU, hsumCompl,
    ← Summable.tsum_add (summable_finset_sum' U fun u _ => hsumm u)
      (summable_finset_sum' (univ \ U) fun u _ => hsumm u),
    norm_sq_eq_tsum_mFourierCoeff]
  refine tsum_congr fun k => ?_
  rw [mFourierCoeff_sub, ← Finset.sum_union (Finset.disjoint_sdiff),
    Finset.union_sdiff_of_subset (Finset.subset_univ U)]
  simp

/-! ### 3. Anisotropic Sobolev Spaces `H^{s_1, …, s_d}` (Section 2.2) -/

private lemma integral_sum_univ {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] (f : ι → α → ℂ) (hf : ∀ i : ι, Integrable (f i) μ) :
    (∫ x : α, ∑ i : ι, f i x ∂μ) = ∑ i : ι, ∫ x : α, f i x ∂μ := by
  classical
  have hint : ∀ s : Finset ι, Integrable (fun x : α => ∑ i ∈ s, f i x) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i).add ih
  have haux :
      ∀ s : Finset ι,
        (∫ x : α, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x : α, f i x ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [MeasureTheory.integral_add (hf i) (hint s), ih]
  exact haux univ

private lemma integrable_l2_mul_mFourier {d : ℕ} (g : L2Torus d) (k : Fin d → ℤ) :
    Integrable (fun x : Torus d => g x * UnitAddTorus.mFourier k x) volume := by
  have hcomm :
      (fun x : Torus d => g x * UnitAddTorus.mFourier k x) =
        fun x : Torus d => UnitAddTorus.mFourier k x * g x := by
    ext x
    ring
  rw [hcomm]
  refine ((Lp.memLp g).integrable one_le_two).bdd_mul (c := 1)
    (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp [UnitAddTorus.mFourier, Circle.norm_coe]

private lemma hasWeakAxisDeriv_iff_mFourierCoeff {d : ℕ} (j : Fin d) (r : ℕ)
    (f g : L2Torus d) :
    HasWeakAxisDeriv j r f g ↔
      ∀ k : Fin d → ℤ,
        UnitAddTorus.mFourierCoeff g k =
          (2 * Real.pi * Complex.I * (k j : ℂ)) ^ r * UnitAddTorus.mFourierCoeff f k := by
  rw [hasWeakAxisDeriv_def]
  constructor
  · intro h k
    have h1 := h {-k} (fun _ => 1)
    simp only [trigPolyOfCoeffs_def, Finset.univ_unique, Finset.default_singleton,
      Finset.sum_singleton, one_mul, mul_one, Pi.neg_apply, Int.cast_neg] at h1
    have hleft :
        (∫ x : Torus d, g x * UnitAddTorus.mFourier (-k) x) = UnitAddTorus.mFourierCoeff g k := by
      rw [UnitAddTorus.mFourierCoeff]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    have hright :
        (∫ x : Torus d,
          f x * ((2 * Real.pi * Complex.I * -(k j : ℂ)) ^ r * UnitAddTorus.mFourier (-k) x)) =
          (2 * Real.pi * Complex.I * -(k j : ℂ)) ^ r * UnitAddTorus.mFourierCoeff f k := by
      have hmul :
          (fun x : Torus d =>
            f x * ((2 * Real.pi * Complex.I * -(k j : ℂ)) ^ r * UnitAddTorus.mFourier (-k) x)) =
            fun x : Torus d =>
              (2 * Real.pi * Complex.I * -(k j : ℂ)) ^ r *
                (UnitAddTorus.mFourier (-k) x • f x) := by
        ext x
        rw [smul_eq_mul]
        ring
      rw [hmul, integral_const_mul, UnitAddTorus.mFourierCoeff]
    rw [hleft, hright, ← mul_assoc] at h1
    have hneg :
        (-1 : ℂ) ^ r * (2 * Real.pi * Complex.I * -(k j : ℂ)) ^ r =
          (2 * Real.pi * Complex.I * (k j : ℂ)) ^ r := by
      have hfactor :
          2 * Real.pi * Complex.I * -(k j : ℂ) =
            (-1 : ℂ) * (2 * Real.pi * Complex.I * (k j : ℂ)) := by ring
      rw [hfactor, mul_pow, ← mul_assoc, ← mul_pow]
      norm_num
    rw [hneg] at h1
    exact h1
  · intro h I c
    have hcoeff :
        ∀ m : Fin d → ℤ,
          (∫ x : Torus d, g x * UnitAddTorus.mFourier m x) =
            (-1 : ℂ) ^ r *
              ∫ x : Torus d,
                f x * ((2 * Real.pi * Complex.I * (m j : ℂ)) ^ r * UnitAddTorus.mFourier m x) := by
      intro m
      have hm1 : (∫ x : Torus d, g x * UnitAddTorus.mFourier m x) =
          UnitAddTorus.mFourierCoeff (g : Torus d → ℂ) (-m) := by
        rw [UnitAddTorus.mFourierCoeff, neg_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [smul_eq_mul, mul_comm]
      have hm2 :
          (∫ x : Torus d,
            f x * ((2 * Real.pi * Complex.I * (m j : ℂ)) ^ r * UnitAddTorus.mFourier m x)) =
            (2 * Real.pi * Complex.I * (m j : ℂ)) ^ r *
              UnitAddTorus.mFourierCoeff (f : Torus d → ℂ) (-m) := by
        have hmul :
            (fun x : Torus d =>
              f x * ((2 * Real.pi * Complex.I * (m j : ℂ)) ^ r * UnitAddTorus.mFourier m x)) =
              fun x : Torus d =>
                (2 * Real.pi * Complex.I * (m j : ℂ)) ^ r *
                  (UnitAddTorus.mFourier m x • (f : Torus d → ℂ) x) := by
          ext x
          rw [smul_eq_mul]
          ring
        rw [hmul, integral_const_mul, UnitAddTorus.mFourierCoeff, neg_neg]
      rw [hm1, hm2, h (-m), Pi.neg_apply, Int.cast_neg, ← mul_assoc]
      have hfactor :
          2 * Real.pi * Complex.I * -(m j : ℂ) =
            (-1 : ℂ) * (2 * Real.pi * Complex.I * (m j : ℂ)) := by ring
      rw [hfactor, mul_pow]
    have hintg :
        (∫ x : Torus d, g x * trigPolyOfCoeffs I c x) =
          ∑ k : I, c k * ∫ x : Torus d, g x * UnitAddTorus.mFourier k.1 x := by
      have hfun :
          (fun x : Torus d => g x * trigPolyOfCoeffs I c x) =
            fun x : Torus d => ∑ k : I, c k * (g x * UnitAddTorus.mFourier k.1 x) := by
        ext x
        simp only [trigPolyOfCoeffs_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfun, integral_sum_univ]
      · simp_rw [integral_const_mul]
      · intro k
        exact (integrable_l2_mul_mFourier g k.1).const_mul (c k)
    have hintf :
        (∫ x : Torus d,
          f x *
            trigPolyOfCoeffs I
              (fun k => ((2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ r) * c k) x) =
          ∑ k : I,
            c k *
              ∫ x : Torus d,
                f x *
                  ((2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ r * UnitAddTorus.mFourier k.1 x) := by
      have hfun :
          (fun x : Torus d =>
            f x *
              trigPolyOfCoeffs I
                (fun k => ((2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ r) * c k) x) =
            fun x : Torus d =>
              ∑ k : I,
                (c k * (2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ r) *
                  (f x * UnitAddTorus.mFourier k.1 x) := by
        ext x
        simp only [trigPolyOfCoeffs_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfun, integral_sum_univ]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hmul :
            (fun x : Torus d =>
              f x *
                ((2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ r * UnitAddTorus.mFourier k.1 x)) =
              fun x : Torus d =>
                (2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ r *
                  (f x * UnitAddTorus.mFourier k.1 x) := by
          ext x
          ring
        rw [hmul, integral_const_mul, integral_const_mul]
        ring
      · intro k
        exact (integrable_l2_mul_mFourier f k.1).const_mul _
    rw [hintg, hintf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoeff k.1]
    ring

private lemma norm_sq_twoPiIMul_pow (m : ℤ) (r : ℕ) (z : ℂ) :
    ‖(2 * Real.pi * Complex.I * (m : ℂ)) ^ r * z‖ ^ 2 =
      (2 * Real.pi) ^ (2 * r) * ((|m| : ℝ) ^ (2 * (r : ℝ))) * ‖z‖ ^ 2 := by
  rw [norm_mul, norm_pow, mul_pow, ← pow_mul]
  have hbase : ‖(2 * Real.pi * Complex.I * (m : ℂ))‖ = 2 * Real.pi * |(m : ℝ)| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_intCast]
  rw [hbase, mul_pow, mul_comm r 2,
    ← Real.rpow_natCast (|(m : ℝ)|) (2 * r), Nat.cast_mul, Nat.cast_ofNat]

private lemma exists_l2_of_summable_norm_sq {d : ℕ} {a : (Fin d → ℤ) → ℂ}
    (ha : Summable fun k => ‖a k‖ ^ 2) :
    ∃ g : L2Torus d, ∀ k, UnitAddTorus.mFourierCoeff g k = a k := by
  have hmem : Memℓp a 2 := memℓp_gen (by simpa using ha)
  refine ⟨UnitAddTorus.mFourierBasis.repr.symm ⟨a, hmem⟩, fun k => ?_⟩
  rw [← UnitAddTorus.mFourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]

/-- Lemma `lemma:Fouriercharacter` (`main.tex:1458-1464`): for integer smoothness orders
`s : Fin d → ℕ`, weak partial derivative regularity `InAnisotropicSobolevWeak s f` is equivalent
to weighted Fourier square-summability `InAnisotropicSobolevFourier (fun j => (s j : ℝ)) f`. -/
theorem mem_anisotropicSobolevWeak_iff_fourier {d : ℕ} (s : Fin d → ℕ) (f : L2Torus d) :
    InAnisotropicSobolevWeak s f ↔ InAnisotropicSobolevFourier (fun j => (s j : ℝ)) f := by
  rw [inAnisotropicSobolevWeak_def, inAnisotropicSobolevFourier_def]
  constructor
  · intro hf
    have hf_l2 : Summable fun k : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
      simpa using (UnitAddTorus.hasSum_sq_mFourierCoeff f).summable
    have haxis :
        ∀ j : Fin d,
          Summable fun k : Fin d → ℤ =>
            (|k j| : ℝ) ^ (2 * (s j : ℝ)) * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
      intro j
      obtain ⟨g, hg⟩ := hf j
      have hcoeff := (hasWeakAxisDeriv_iff_mFourierCoeff j (s j) f g).mp hg
      have hg_l2 : Summable fun k : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff g k‖ ^ 2 := by
        simpa using (UnitAddTorus.hasSum_sq_mFourierCoeff g).summable
      have hc_pos : 0 < (2 * Real.pi) ^ (2 * s j) := by positivity
      have hscaled :
          Summable fun k : Fin d → ℤ =>
            ((2 * Real.pi) ^ (2 * s j))⁻¹ *
              ((2 * Real.pi) ^ (2 * s j) *
                ((|k j| : ℝ) ^ (2 * (s j : ℝ)) * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2)) := by
        refine (hg_l2.congr fun k => ?_).mul_left _
        rw [hcoeff k, norm_sq_twoPiIMul_pow, mul_assoc]
      refine hscaled.congr fun k => ?_
      field_simp [hc_pos.ne']
    have hdom :
        Summable fun k : Fin d → ℤ =>
          (1 + ∑ j : Fin d, (|k j| : ℝ) ^ (2 * (s j : ℝ))) *
            ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
      simp_rw [add_mul, one_mul, Finset.sum_mul]
      exact hf_l2.add (summable_finset_sum' univ fun j _ => haxis j)
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (anisotropicWeight_pos _ k).le (sq_nonneg _)) (fun k => ?_) hdom
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsum_nonneg :
        0 ≤ ∑ j : Fin d, |(k j : ℝ)| ^ (2 * (s j : ℝ)) :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg (k j : ℝ)) _
    rw [anisotropicWeight_def]
    split_ifs with hd
    · refine max_le (by linarith) ?_
      refine Finset.sup'_le _ _ fun j _ => ?_
      have hle :
          |(k j : ℝ)| ^ (2 * (s j : ℝ)) ≤
            ∑ i : Fin d, |(k i : ℝ)| ^ (2 * (s i : ℝ)) :=
        Finset.single_le_sum (f := fun i : Fin d => |(k i : ℝ)| ^ (2 * (s i : ℝ)))
          (fun i _ => Real.rpow_nonneg (abs_nonneg (k i : ℝ)) _) (mem_univ j)
      linarith
    · linarith
  · intro hf j
    have ha :
        Summable fun k : Fin d → ℤ =>
          ‖(2 * Real.pi * Complex.I * (k j : ℂ)) ^ (s j) *
            UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
      simp_rw [norm_sq_twoPiIMul_pow, mul_assoc]
      refine (hf.mul_left ((2 * Real.pi) ^ (2 * s j))).of_nonneg_of_le
        (fun _ => by positivity) (fun k => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (rpow_le_anisotropicWeight (fun i => (s i : ℝ)) k j) (sq_nonneg _)
    obtain ⟨g, hg⟩ := exists_l2_of_summable_norm_sq ha
    exact ⟨g, (hasWeakAxisDeriv_iff_mFourierCoeff j (s j) f g).mpr hg⟩

/-- Mixed weak partial derivative `∂^{|α|} f / (∂x₁^{α₁} ⋯ ∂x_d^{α_d}) = g` in `L²(𝕋ᵈ)` tested
against trigonometric polynomials (`main.tex`, Section 2.2 remark, line 1483). -/
def HasWeakMixedDeriv {d : ℕ} (α : Fin d → ℕ) (f g : L2Torus d) : Prop :=
  ∀ (I : Finset (Fin d → ℤ)) (c : I → ℂ),
    ∫ x : Torus d, g x * trigPolyOfCoeffs I c x =
      (-1 : ℂ) ^ (∑ j : Fin d, α j) *
        ∫ x : Torus d,
          f x *
            trigPolyOfCoeffs I
              (fun k =>
                (∏ j : Fin d, (2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ α j) * c k) x

private lemma hasWeakMixedDeriv_of_mFourierCoeff {d : ℕ} (α : Fin d → ℕ) (f g : L2Torus d)
    (h :
      ∀ k : Fin d → ℤ,
        UnitAddTorus.mFourierCoeff g k =
          (∏ j : Fin d, (2 * Real.pi * Complex.I * (k j : ℂ)) ^ α j) *
            UnitAddTorus.mFourierCoeff f k) :
    HasWeakMixedDeriv α f g := by
  intro I c
  have hcoeff :
      ∀ m : Fin d → ℤ,
        (∫ x : Torus d, g x * UnitAddTorus.mFourier m x) =
          (-1 : ℂ) ^ (∑ j : Fin d, α j) *
            ∫ x : Torus d,
              f x *
                ((∏ j : Fin d, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ α j) *
                  UnitAddTorus.mFourier m x) := by
    intro m
    have hm1 : (∫ x : Torus d, g x * UnitAddTorus.mFourier m x) =
        UnitAddTorus.mFourierCoeff (g : Torus d → ℂ) (-m) := by
      rw [UnitAddTorus.mFourierCoeff, neg_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    have hm2 :
        (∫ x : Torus d,
          f x *
            ((∏ j : Fin d, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ α j) *
              UnitAddTorus.mFourier m x)) =
          (∏ j : Fin d, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ α j) *
            UnitAddTorus.mFourierCoeff (f : Torus d → ℂ) (-m) := by
      have hmul :
          (fun x : Torus d =>
            f x *
              ((∏ j : Fin d, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ α j) *
                UnitAddTorus.mFourier m x)) =
            fun x : Torus d =>
              (∏ j : Fin d, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ α j) *
                (UnitAddTorus.mFourier m x • (f : Torus d → ℂ) x) := by
        ext x
        rw [smul_eq_mul]
        ring
      rw [hmul, integral_const_mul, UnitAddTorus.mFourierCoeff, neg_neg]
    rw [hm1, hm2, h (-m), ← mul_assoc]
    have hneg :
        (-1 : ℂ) ^ (∑ j : Fin d, α j) *
          (∏ j : Fin d, (2 * Real.pi * Complex.I * (m j : ℂ)) ^ α j) =
          ∏ j : Fin d, (2 * Real.pi * Complex.I * ((-m) j : ℂ)) ^ α j := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hfactor :
          2 * Real.pi * Complex.I * ((-m) j : ℂ) =
            (-1 : ℂ) * (2 * Real.pi * Complex.I * (m j : ℂ)) := by
        simp only [Pi.neg_apply, Int.cast_neg]
        ring
      rw [← mul_pow, ← hfactor]
    rw [hneg]
  have hintg :
      (∫ x : Torus d, g x * trigPolyOfCoeffs I c x) =
        ∑ k : I, c k * ∫ x : Torus d, g x * UnitAddTorus.mFourier k.1 x := by
    have hfun :
        (fun x : Torus d => g x * trigPolyOfCoeffs I c x) =
          fun x : Torus d => ∑ k : I, c k * (g x * UnitAddTorus.mFourier k.1 x) := by
      ext x
      simp only [trigPolyOfCoeffs_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfun, integral_sum_univ]
    · simp_rw [integral_const_mul]
    · intro k
      exact (integrable_l2_mul_mFourier g k.1).const_mul (c k)
  have hintf :
      (∫ x : Torus d,
        f x *
          trigPolyOfCoeffs I
            (fun k =>
              (∏ j : Fin d, (2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ α j) * c k) x) =
        ∑ k : I,
          c k *
            ∫ x : Torus d,
              f x *
                ((∏ j : Fin d, (2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ α j) *
                  UnitAddTorus.mFourier k.1 x) := by
    have hfun :
        (fun x : Torus d =>
          f x *
            trigPolyOfCoeffs I
              (fun k =>
                (∏ j : Fin d, (2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ α j) * c k) x) =
          fun x : Torus d =>
            ∑ k : I,
              (c k * ∏ j : Fin d, (2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ α j) *
                (f x * UnitAddTorus.mFourier k.1 x) := by
      ext x
      simp only [trigPolyOfCoeffs_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfun, integral_sum_univ]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hmul :
          (fun x : Torus d =>
            f x *
              ((∏ j : Fin d, (2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ α j) *
                UnitAddTorus.mFourier k.1 x)) =
            fun x : Torus d =>
              (∏ j : Fin d, (2 * Real.pi * Complex.I * (k.1 j : ℂ)) ^ α j) *
                (f x * UnitAddTorus.mFourier k.1 x) := by
        ext x
        ring
      rw [hmul, integral_const_mul, integral_const_mul]
      ring
    · intro k
      exact (integrable_l2_mul_mFourier f k.1).const_mul _
  rw [hintg, hintf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcoeff k.1]
  ring

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf0 j (Finset.mem_insert_of_mem hj))
        (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj => hf0 j (Finset.mem_insert_of_mem hj))
      (le_trans (hf0 i (Finset.mem_insert_self i s)) (hfg i (Finset.mem_insert_self i s)))

private lemma prod_rpow_le_anisotropicWeight {d : ℕ} {s α : Fin d → ℕ}
    (hs : ∀ j : Fin d, 0 < s j) (hα : ∑ j : Fin d, (α j : ℝ) / (s j : ℝ) ≤ 1)
    (k : Fin d → ℤ) :
    (∏ j : Fin d, (|k j| : ℝ) ^ (2 * (α j : ℝ))) ≤
      anisotropicWeight (fun j => (s j : ℝ)) k := by
  let W := anisotropicWeight (fun j => (s j : ℝ)) k
  have hW_one : 1 ≤ W := one_le_anisotropicWeight _ k
  have hW_pos : 0 < W := anisotropicWeight_pos _ k
  by_cases hzero : ∃ j : Fin d, α j ≠ 0 ∧ k j = 0
  · rcases hzero with ⟨j₀, hα0, hk0⟩
    have hprod0 : (∏ j : Fin d, (|k j| : ℝ) ^ (2 * (α j : ℝ))) = 0 := by
      refine Finset.prod_eq_zero (mem_univ j₀) ?_
      have hexp : 2 * (α j₀ : ℝ) ≠ 0 := by positivity
      simp [hk0, Real.zero_rpow hexp]
    rw [hprod0]
    exact hW_pos.le
  · push Not at hzero
    have hfactor :
        ∀ j : Fin d,
          |(k j : ℝ)| ^ (2 * (α j : ℝ)) ≤ W ^ ((α j : ℝ) / (s j : ℝ)) := by
      intro j
      have habs_nn : (0 : ℝ) ≤ |(k j : ℝ)| := abs_nonneg (k j : ℝ)
      by_cases hαj : α j = 0
      · simp [hαj]
      · have hsj : (0 : ℝ) < (s j : ℝ) := Nat.cast_pos.mpr (hs j)
        have hbase :
            |(k j : ℝ)| ^ (2 * (α j : ℝ)) =
              (|(k j : ℝ)| ^ (2 * (s j : ℝ))) ^ ((α j : ℝ) / (s j : ℝ)) := by
          rw [← Real.rpow_mul habs_nn]
          congr 1
          field_simp [hsj.ne']
        rw [hbase]
        exact Real.rpow_le_rpow (Real.rpow_nonneg habs_nn _)
          (rpow_le_anisotropicWeight (fun i => (s i : ℝ)) k j) (by positivity)
    calc
      (∏ j : Fin d, (|k j| : ℝ) ^ (2 * (α j : ℝ))) =
          ∏ j : Fin d, |(k j : ℝ)| ^ (2 * (α j : ℝ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Int.cast_abs]
      _ ≤ ∏ j : Fin d, W ^ ((α j : ℝ) / (s j : ℝ)) :=
        finset_prod_le_prod_nonneg univ
          (fun j _ => Real.rpow_nonneg (abs_nonneg (k j : ℝ)) _)
          (fun j _ => hfactor j)
      _ = W ^ (∑ j : Fin d, (α j : ℝ) / (s j : ℝ)) :=
        (Real.rpow_sum_of_pos hW_pos _ _).symm
      _ ≤ W ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hW_one hα
      _ = W := Real.rpow_one W

/-- Mixed derivative remark (`main.tex`, Section 2.2, line 1483): if `f ∈ H^{s_1, …, s_d}` with
`s_j > 0`, then `f` admits an `L²(𝕋ᵈ)` mixed weak derivative of order `α` whenever
`∑_{j=1}^d α_j / s_j ≤ 1`. -/
theorem exists_mixed_weak_deriv_of_anisotropicSobolevWeak {d : ℕ} {s α : Fin d → ℕ}
    (hs : ∀ j : Fin d, 0 < s j)
    (hα : ∑ j : Fin d, (α j : ℝ) / (s j : ℝ) ≤ 1)
    {f : L2Torus d} (hf : InAnisotropicSobolevWeak s f) :
    ∃ g : L2Torus d, HasWeakMixedDeriv α f g := by
  have hf_fourier := (mem_anisotropicSobolevWeak_iff_fourier s f).mp hf
  rw [inAnisotropicSobolevFourier_def] at hf_fourier
  let C : ℝ := ∏ j : Fin d, (2 * Real.pi) ^ (2 * α j)
  have hC : 0 < C := Finset.prod_pos fun _ _ => by positivity
  have ha :
      Summable fun k : Fin d → ℤ =>
        ‖(∏ j : Fin d, (2 * Real.pi * Complex.I * (k j : ℂ)) ^ α j) *
          UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
    have hnorm :
        ∀ k : Fin d → ℤ,
          ‖(∏ j : Fin d, (2 * Real.pi * Complex.I * (k j : ℂ)) ^ α j) *
            UnitAddTorus.mFourierCoeff f k‖ ^ 2 =
            C * ((∏ j : Fin d, (|k j| : ℝ) ^ (2 * (α j : ℝ))) *
              ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) := by
      intro k
      rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
      have hprod :
          (∏ j : Fin d, ‖(2 * Real.pi * Complex.I * (k j : ℂ)) ^ α j‖ ^ 2) =
            C * ∏ j : Fin d, (|k j| : ℝ) ^ (2 * (α j : ℝ)) := by
        dsimp [C]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 := norm_sq_twoPiIMul_pow (k j) (α j) 1
        simpa using h1
      rw [hprod, mul_assoc]
    simp_rw [hnorm]
    refine (hf_fourier.mul_left C).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (prod_rpow_le_anisotropicWeight hs hα k) (sq_nonneg _)) hC.le
  obtain ⟨g, hg⟩ := exists_l2_of_summable_norm_sq ha
  exact ⟨g, hasWeakMixedDeriv_of_mFourierCoeff α f g hg⟩

private lemma half_nat_cast_of_even {m : ℕ} (hm : Even m) :
    ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
  rcases hm with ⟨q, rfl⟩
  have hq : (q + q) / 2 = q := by omega
  rw [hq]
  push_cast
  ring

/-- Lemma `boxprojection` (`main.tex:1492-1503`): worst-case squared `L²(𝕋ᵈ)` error of projecting
functions in the unit ball of `H^{s_1, …, s_d}` onto the frequency box `ℐ_m`. -/
theorem box_projection_sup_error {d : ℕ} [NeZero d] (m : Fin d → ℕ)
    (hm : ∀ j : Fin d, 0 < m j ∧ Even (m j)) (s : Fin d → ℝ) (hs : ∀ j : Fin d, 0 < s j) :
    sSup { r : ℝ | ∃ f : L2Torus d,
      InAnisotropicSobolevFourier s f ∧ anisotropicSobolevNormSq s f ≤ 1 ∧
        r = ‖f - fourierProj (boxFreqSet m : Set (Fin d → ℤ)) f‖ ^ 2 } =
      univ.sup' univ_nonempty fun j => ((m j : ℝ) / 2) ^ (-2 * s j) := by
  let S := { r : ℝ | ∃ f : L2Torus d,
    InAnisotropicSobolevFourier s f ∧ anisotropicSobolevNormSq s f ≤ 1 ∧
      r = ‖f - fourierProj (boxFreqSet m : Set (Fin d → ℤ)) f‖ ^ 2 }
  let M := univ.sup' univ_nonempty fun j => ((m j : ℝ) / 2) ^ (-2 * s j)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨j₀⟩ := (inferInstance : Nonempty (Fin d))
    exact le_trans (Real.rpow_nonneg (by positivity) _)
      (Finset.le_sup' (fun j => ((m j : ℝ) / 2) ^ (-2 * s j)) (mem_univ j₀))
  have hS_nonempty : S.Nonempty := by
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · rw [inAnisotropicSobolevFourier_def]
      have hzero :
          (fun k : Fin d → ℤ =>
            anisotropicWeight s k * ‖UnitAddTorus.mFourierCoeff (0 : L2Torus d) k‖ ^ 2) =
            fun _ => 0 := by
        ext k
        rw [mFourierCoeff_eq_inner, inner_zero_right]
        simp
      rw [hzero]
      exact summable_zero
    · rw [anisotropicSobolevNormSq_def]
      have hzero :
          (fun k : Fin d → ℤ =>
            anisotropicWeight s k * ‖UnitAddTorus.mFourierCoeff (0 : L2Torus d) k‖ ^ 2) =
            fun _ => 0 := by
        ext k
        rw [mFourierCoeff_eq_inner, inner_zero_right]
        simp
      rw [hzero, tsum_zero]
      exact zero_le_one
    · simp
  have hupper : ∀ r ∈ S, r ≤ M := by
    rintro r ⟨f, hfs, hfnorm, rfl⟩
    rw [norm_sq_sub_fourierProj]
    rw [inAnisotropicSobolevFourier_def] at hfs
    rw [anisotropicSobolevNormSq_def] at hfnorm
    have hterm :
        ∀ k : Fin d → ℤ,
          (boxFreqSet m : Set (Fin d → ℤ))ᶜ.indicator
              (fun k => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) k ≤
            M * (anisotropicWeight s k * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) := by
      intro k
      by_cases hk : k ∈ (boxFreqSet m : Set (Fin d → ℤ))
      · simp only [Set.mem_compl_iff, hk, not_true_eq_false, not_false_eq_true,
          Set.indicator_of_notMem]
        exact mul_nonneg hM_nonneg
          (mul_nonneg (anisotropicWeight_pos s k).le (sq_nonneg _))
      · have hk' : k ∈ (boxFreqSet m : Set (Fin d → ℤ))ᶜ := hk
        rw [Set.indicator_of_mem hk']
        rw [Finset.mem_coe, mem_boxFreqSet_iff] at hk
        push Not at hk
        rcases hk with ⟨j, hj⟩
        have habs : ((m j / 2 : ℕ) : ℤ) ≤ |k j| := by
          by_cases hlt : -((m j / 2 : ℕ) : ℤ) ≤ k j
          · exact le_trans (hj hlt) (le_abs_self (k j))
          · exact le_trans (by omega) (neg_le_abs (k j))
        have habs_real : (m j : ℝ) / 2 ≤ |(k j : ℝ)| := by
          rw [← half_nat_cast_of_even (hm j).2]
          have habs' : (((m j / 2 : ℕ) : ℤ) : ℝ) ≤ ((|k j| : ℤ) : ℝ) :=
            Int.cast_le.mpr habs
          rwa [Int.cast_natCast, Int.cast_abs] at habs'
        have hhalf_pos : 0 < (m j : ℝ) / 2 := by
          have := (hm j).1
          positivity
        have hsj_pos : 0 < 2 * s j := mul_pos two_pos (hs j)
        have hrpow_le : ((m j : ℝ) / 2) ^ (2 * s j) ≤ anisotropicWeight s k :=
          le_trans (Real.rpow_le_rpow hhalf_pos.le habs_real hsj_pos.le)
            (rpow_le_anisotropicWeight s k j)
        have hMj : ((m j : ℝ) / 2) ^ (-2 * s j) ≤ M :=
          Finset.le_sup' (fun i => ((m i : ℝ) / 2) ^ (-2 * s i)) (mem_univ j)
        have h1 : 1 ≤ M * anisotropicWeight s k := by
          have hinv :
              ((m j : ℝ) / 2) ^ (-2 * s j) * ((m j : ℝ) / 2) ^ (2 * s j) = 1 := by
            rw [← Real.rpow_add hhalf_pos]
            simp
          calc
            (1 : ℝ) = ((m j : ℝ) / 2) ^ (-2 * s j) * ((m j : ℝ) / 2) ^ (2 * s j) := hinv.symm
            _ ≤ M * anisotropicWeight s k :=
              mul_le_mul hMj hrpow_le (Real.rpow_nonneg hhalf_pos.le _) hM_nonneg
        calc
          ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 =
              1 * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := (one_mul _).symm
          _ ≤ (M * anisotropicWeight s k) * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = M * (anisotropicWeight s k * ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) := mul_assoc _ _ _
    refine le_trans (Summable.tsum_le_tsum hterm
      ((hfs.mul_left M).of_nonneg_of_le
        (fun k => Set.indicator_nonneg (fun _ _ => sq_nonneg _) k) hterm)
      (hfs.mul_left M)) ?_
    rw [tsum_mul_left]
    exact le_trans (mul_le_mul_of_nonneg_left hfnorm hM_nonneg) (mul_one M).le
  have hS_bddAbove : BddAbove S := ⟨M, hupper⟩
  apply le_antisymm (csSup_le hS_nonempty hupper)
  refine Finset.sup'_le _ _ fun j₀ _ => ?_
  let q : ℕ := m j₀ / 2
  have hq_pos : 0 < q := by
    have hmj := (hm j₀).1
    rcases (hm j₀).2 with ⟨t, ht⟩
    omega
  have hq_real : (q : ℝ) = (m j₀ : ℝ) / 2 := half_nat_cast_of_even (hm j₀).2
  have hhalf_ge_one : 1 ≤ (m j₀ : ℝ) / 2 := by
    rw [← hq_real]
    exact_mod_cast hq_pos
  have hhalf_pos : 0 < (m j₀ : ℝ) / 2 := lt_of_lt_of_le zero_lt_one hhalf_ge_one
  let ell : Fin d → ℤ := Pi.single j₀ (q : ℤ)
  have hell_not_mem : ell ∉ boxFreqSet m := by
    rw [mem_boxFreqSet_iff]
    push Not
    exact ⟨j₀, fun _ => by simp [ell, q]⟩
  have hweight_ell : anisotropicWeight s ell = ((m j₀ : ℝ) / 2) ^ (2 * s j₀) := by
    have hd : 0 < d := Fin.pos j₀
    have habs_j₀ : |(ell j₀ : ℝ)| = (m j₀ : ℝ) / 2 := by simp [ell, hq_real, abs_of_pos hhalf_pos]
    have hsup :
        (univ.sup' univ_nonempty fun j => |(ell j : ℝ)| ^ (2 * s j)) =
          ((m j₀ : ℝ) / 2) ^ (2 * s j₀) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j _ => ?_
        by_cases hj : j = j₀
        · subst hj
          rw [habs_j₀]
        · have h0 : ell j = 0 := Pi.single_eq_of_ne hj _
          have hsj_pos : 0 < 2 * s j := mul_pos two_pos (hs j)
          simp only [h0, Int.cast_zero, abs_zero, Real.zero_rpow hsj_pos.ne']
          positivity
      · have hj₀ := Finset.le_sup' (fun j => |(ell j : ℝ)| ^ (2 * s j)) (mem_univ j₀)
        rwa [habs_j₀] at hj₀
    rw [anisotropicWeight_def]
    simp only [hd, ↓reduceDIte]
    have hsup' :
        (univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
          fun j => (|ell j| : ℝ) ^ (2 * s j)) = ((m j₀ : ℝ) / 2) ^ (2 * s j₀) := by
      convert hsup using 2
    rw [hsup', max_eq_right (Real.one_le_rpow hhalf_ge_one (mul_pos two_pos (hs j₀)).le)]
  let c₀ : ℂ := (((m j₀ : ℝ) / 2) ^ (-s j₀) : ℝ)
  let g : L2Torus d := c₀ • UnitAddTorus.mFourierLp (d := Fin d) 2 ell
  have hg_coeff :
      ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff g k = if k = ell then c₀ else 0 := by
    intro k
    rw [mFourierCoeff_eq_inner, inner_smul_right, ← mFourierCoeff_eq_inner, mFourierCoeff_eq_inner]
    by_cases hk : k = ell
    · rw [hk]
      simp [UnitAddTorus.orthonormal_mFourier.1 ell]
    · simp [hk, UnitAddTorus.orthonormal_mFourier.2 hk]
  have hc₀_sq : ‖c₀‖ ^ 2 = ((m j₀ : ℝ) / 2) ^ (-2 * s j₀) := by
    dsimp [c₀]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hhalf_pos.le _),
      ← Real.rpow_natCast, ← Real.rpow_mul hhalf_pos.le]
    congr 1
    ring
  have hg_mem : ((m j₀ : ℝ) / 2) ^ (-2 * s j₀) ∈ S := by
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [inAnisotropicSobolevFourier_def]
      refine summable_of_ne_finset_zero (s := {ell}) fun k hk => ?_
      have hne : k ≠ ell := by simpa using hk
      simp [hg_coeff k, hne]
    · rw [anisotropicSobolevNormSq_def]
      have hsum :
          (∑' k : Fin d → ℤ, anisotropicWeight s k * ‖UnitAddTorus.mFourierCoeff g k‖ ^ 2) =
            anisotropicWeight s ell * ‖UnitAddTorus.mFourierCoeff g ell‖ ^ 2 :=
        tsum_eq_single ell fun k hk => by simp [hg_coeff k, hk]
      have hexp0 : 2 * s j₀ + -2 * s j₀ = 0 := by ring
      rw [hsum, hg_coeff ell]
      simp only [↓reduceIte, hweight_ell, hc₀_sq, ← Real.rpow_add hhalf_pos, hexp0,
        Real.rpow_zero, le_rfl]
    · rw [norm_sq_sub_fourierProj]
      have hsum :
          (∑' k : Fin d → ℤ,
            (boxFreqSet m : Set (Fin d → ℤ))ᶜ.indicator
              (fun k => ‖UnitAddTorus.mFourierCoeff g k‖ ^ 2) k) =
            (boxFreqSet m : Set (Fin d → ℤ))ᶜ.indicator
              (fun k => ‖UnitAddTorus.mFourierCoeff g k‖ ^ 2) ell :=
        tsum_eq_single ell fun k hk => by simp [hg_coeff k, hk]
      have hell_not_mem' : ell ∈ (boxFreqSet m : Set (Fin d → ℤ))ᶜ := by simpa using hell_not_mem
      rw [hsum, Set.indicator_of_mem hell_not_mem', hg_coeff ell]
      simp only [↓reduceIte, hc₀_sq]
  exact le_csSup hS_bddAbove hg_mem

/-- Corollary `\eqref{eq:behavior}` (`main.tex:1585-1590`): upper bound on the squared `L²(𝕋ᵈ)`
ANOVA truncation error `‖f - P_ℐ f‖_{L₂}^2` when each active ANOVA term `f_𝔲` (`𝔲 ∈ U`) lies
in `H^{s_𝔲}` and has even bandwidths `m_{𝔲, j}` for `j ∈ 𝔲`. -/
theorem anova_truncation_error_le {d : ℕ} (U : Finset (Finset (Fin d)))
    (m : Finset (Fin d) → Fin d → ℕ)
    (hm_supp : ∀ u ∈ U, bandwidthSupport (m u) = u)
    (hm_even : ∀ u ∈ U, ∀ j ∈ u, Even (m u j))
    (s : Finset (Fin d) → Fin d → ℝ)
    (hs_pos : ∀ u ∈ U, ∀ j ∈ u, 0 < s u j)
    (f : L2Torus d)
    (hf_sob : ∀ u ∈ U, InAnisotropicSobolevFourier (s u) (anovaTermL2 u f)) :
    ‖f - fourierProj (anovaFreqUnion U m : Set (Fin d → ℤ)) f‖ ^ 2 ≤
      (∑ u ∈ U.attach,
        if hu : u.1.Nonempty then
          (u.1.sup' hu fun j => ((m u.1 j : ℝ) / 2) ^ (-2 * s u.1 j)) *
            anisotropicSobolevNormSq (s u.1) (anovaTermL2 u.1 f)
        else 0) +
        ∑ u ∈ univ \ U, ‖anovaTermL2 u f‖ ^ 2 := by
  have htermU :
      ∀ u ∈ U,
        ‖anovaTermL2 u f -
          fourierProj (anovaBoxFreqSet (m u) : Set (Fin d → ℤ)) (anovaTermL2 u f)‖ ^ 2 =
          ∑' k : Fin d → ℤ,
            if freqSupport k = u then
              (anovaFreqUnion U m : Set (Fin d → ℤ))ᶜ.indicator
                (fun k => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) k
            else 0 := by
    intro u hu
    rw [norm_sq_sub_fourierProj]
    refine tsum_congr fun k => ?_
    simp only [Set.indicator_apply]
    rw [mFourierCoeff_anovaTermL2]
    by_cases hku : freqSupport k = u
    · by_cases hkbox : k ∈ (anovaBoxFreqSet (m u) : Set (Fin d → ℤ))
      · have hkunion : k ∈ (anovaFreqUnion U m : Set (Fin d → ℤ)) :=
          Finset.mem_coe.mpr (mem_anovaFreqUnion_iff.mpr ⟨u, hu, Finset.mem_coe.mp hkbox⟩)
        simp [hku, hkbox, hkunion]
      · have hkunion : k ∉ (anovaFreqUnion U m : Set (Fin d → ℤ)) := by
          rw [Finset.mem_coe, mem_anovaFreqUnion_iff]
          rintro ⟨v, hv, hkv⟩
          have hvu : v = u := by
            rw [← hm_supp v hv, ← freqSupport_eq_of_mem_anovaBoxFreqSet hkv, hku]
          exact hkbox (Finset.mem_coe.mpr (hvu ▸ hkv))
        simp [hku, hkbox, hkunion]
    · simp [hku]
  have htermCompl :
      ∀ u ∈ univ \ U,
        ‖anovaTermL2 u f‖ ^ 2 =
          ∑' k : Fin d → ℤ,
            if freqSupport k = u then
              (anovaFreqUnion U m : Set (Fin d → ℤ))ᶜ.indicator
                (fun k => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) k
            else 0 := by
    intro u hu
    have hu_not : u ∉ U := (Finset.mem_sdiff.mp hu).2
    rw [norm_sq_eq_tsum_mFourierCoeff]
    refine tsum_congr fun k => ?_
    rw [mFourierCoeff_anovaTermL2]
    by_cases hku : freqSupport k = u
    · have hkunion : k ∉ (anovaFreqUnion U m : Set (Fin d → ℤ)) := by
        rw [Finset.mem_coe, mem_anovaFreqUnion_iff]
        rintro ⟨v, hv, hkv⟩
        have hvu : v = u := by
          rw [← hm_supp v hv, ← freqSupport_eq_of_mem_anovaBoxFreqSet hkv, hku]
        exact hu_not (hvu ▸ hv)
      simp [hku, hkunion]
    · simp [hku]
  have hsumm :
      ∀ u : Finset (Fin d),
        Summable fun k : Fin d → ℤ =>
          if freqSupport k = u then
            (anovaFreqUnion U m : Set (Fin d → ℤ))ᶜ.indicator
              (fun k => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2) k
          else 0 := by
    intro u
    have hfl2 : Summable fun k : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 := by
      simpa using (UnitAddTorus.hasSum_sq_mFourierCoeff f).summable
    refine Summable.of_nonneg_of_le
      (fun k => by
        split_ifs
        · exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) k
        · exact le_rfl)
      (fun k => ?_) hfl2
    split_ifs
    · by_cases hk : k ∈ (anovaFreqUnion U m : Set (Fin d → ℤ))ᶜ <;> simp [hk]
    · exact sq_nonneg _
  have hsplit :
      ‖f - fourierProj (anovaFreqUnion U m : Set (Fin d → ℤ)) f‖ ^ 2 =
        (∑ u ∈ U,
          ‖anovaTermL2 u f -
            fourierProj (anovaBoxFreqSet (m u) : Set (Fin d → ℤ)) (anovaTermL2 u f)‖ ^ 2) +
          ∑ u ∈ univ \ U, ‖anovaTermL2 u f‖ ^ 2 := by
    rw [Finset.sum_congr rfl htermU, Finset.sum_congr rfl htermCompl,
      ← Summable.tsum_finsetSum (fun u _ => hsumm u),
      ← Summable.tsum_finsetSum (fun u _ => hsumm u),
      ← Summable.tsum_add (summable_finset_sum' U fun u _ => hsumm u)
        (summable_finset_sum' (univ \ U) fun u _ => hsumm u),
      norm_sq_sub_fourierProj]
    refine tsum_congr fun k => ?_
    rw [← Finset.sum_union (Finset.disjoint_sdiff),
      Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    simp only [Set.indicator_apply]
    simp
  rw [hsplit]
  refine add_le_add_left ?_ _
  rw [← Finset.sum_attach U]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : u.1.Nonempty
  · simp only [hu, ↓reduceDIte]
    let M := u.1.sup' hu fun j => ((m u.1 j : ℝ) / 2) ^ (-2 * s u.1 j)
    have hM_nonneg : 0 ≤ M := by
      rcases hu with ⟨j₀, hj₀⟩
      exact le_trans (Real.rpow_nonneg (by positivity) _)
        (Finset.le_sup' (fun j => ((m u.1 j : ℝ) / 2) ^ (-2 * s u.1 j)) hj₀)
    have hfs := (inAnisotropicSobolevFourier_def (s u.1) (anovaTermL2 u.1 f)).mp (hf_sob u.1 u.2)
    rw [norm_sq_sub_fourierProj, anisotropicSobolevNormSq_def]
    have hterm :
        ∀ k : Fin d → ℤ,
          (anovaBoxFreqSet (m u.1) : Set (Fin d → ℤ))ᶜ.indicator
              (fun k => ‖UnitAddTorus.mFourierCoeff (anovaTermL2 u.1 f) k‖ ^ 2) k ≤
            M * (anisotropicWeight (s u.1) k *
              ‖UnitAddTorus.mFourierCoeff (anovaTermL2 u.1 f) k‖ ^ 2) := by
      intro k
      by_cases hk : k ∈ (anovaBoxFreqSet (m u.1) : Set (Fin d → ℤ))
      · simp only [Set.mem_compl_iff, hk, not_true_eq_false, not_false_eq_true,
          Set.indicator_of_notMem]
        exact mul_nonneg hM_nonneg
          (mul_nonneg (anisotropicWeight_pos (s u.1) k).le (sq_nonneg _))
      · have hk' : k ∈ (anovaBoxFreqSet (m u.1) : Set (Fin d → ℤ))ᶜ := hk
        rw [Set.indicator_of_mem hk']
        by_cases hku : freqSupport k = u.1
        · rw [Finset.mem_coe, mem_anovaBoxFreqSet_iff] at hk
          push Not at hk
          rcases hk with ⟨j, hj⟩
          have hju : j ∈ u.1 := by
            rw [← hku, mem_freqSupport_iff]
            intro hk0
            have hmj0 : m u.1 j = 0 := by
              by_contra hmj_ne
              have hj' : j ∈ u.1 := by
                rw [← hm_supp u.1 u.2, mem_bandwidthSupport_iff]
                exact hmj_ne
              exact mem_freqSupport_iff.mp (hku.symm ▸ hj') hk0
            exact hj (mem_anovaAxisInterval_iff.mpr (Or.inl ⟨hmj0, hk0⟩))
          have hmj_ne : m u.1 j ≠ 0 := by
            rw [← mem_bandwidthSupport_iff, hm_supp u.1 u.2]
            exact hju
          have hkj_ne : k j ≠ 0 := mem_freqSupport_iff.mp (hku.symm ▸ hju)
          have hnot_axis :
              -((m u.1 j / 2 : ℕ) : ℤ) ≤ k j → ((m u.1 j / 2 : ℕ) : ℤ) ≤ k j := by
            intro hle
            by_contra hlt
            push Not at hlt
            exact hj (mem_anovaAxisInterval_iff.mpr (Or.inr ⟨hmj_ne, hkj_ne, hle, hlt⟩))
          have habs : ((m u.1 j / 2 : ℕ) : ℤ) ≤ |k j| := by
            by_cases hlt : -((m u.1 j / 2 : ℕ) : ℤ) ≤ k j
            · exact le_trans (hnot_axis hlt) (le_abs_self (k j))
            · exact le_trans (by omega) (neg_le_abs (k j))
          have habs_real : (m u.1 j : ℝ) / 2 ≤ |(k j : ℝ)| := by
            rw [← half_nat_cast_of_even (hm_even u.1 u.2 j hju)]
            have habs' : (((m u.1 j / 2 : ℕ) : ℤ) : ℝ) ≤ ((|k j| : ℤ) : ℝ) :=
              Int.cast_le.mpr habs
            rwa [Int.cast_natCast, Int.cast_abs] at habs'
          have hhalf_pos : 0 < (m u.1 j : ℝ) / 2 := by
            have := Nat.pos_of_ne_zero hmj_ne
            positivity
          have hsj_pos : 0 < 2 * s u.1 j := mul_pos two_pos (hs_pos u.1 u.2 j hju)
          have hrpow_le : ((m u.1 j : ℝ) / 2) ^ (2 * s u.1 j) ≤ anisotropicWeight (s u.1) k :=
            le_trans (Real.rpow_le_rpow hhalf_pos.le habs_real hsj_pos.le)
              (rpow_le_anisotropicWeight (s u.1) k j)
          have hMj : ((m u.1 j : ℝ) / 2) ^ (-2 * s u.1 j) ≤ M :=
            Finset.le_sup' (fun i => ((m u.1 i : ℝ) / 2) ^ (-2 * s u.1 i)) hju
          have h1 : 1 ≤ M * anisotropicWeight (s u.1) k := by
            have hinv :
                ((m u.1 j : ℝ) / 2) ^ (-2 * s u.1 j) *
                  ((m u.1 j : ℝ) / 2) ^ (2 * s u.1 j) = 1 := by
              rw [← Real.rpow_add hhalf_pos]
              simp
            calc
              (1 : ℝ) =
                  ((m u.1 j : ℝ) / 2) ^ (-2 * s u.1 j) *
                    ((m u.1 j : ℝ) / 2) ^ (2 * s u.1 j) := hinv.symm
              _ ≤ M * anisotropicWeight (s u.1) k :=
                mul_le_mul hMj hrpow_le (Real.rpow_nonneg hhalf_pos.le _) hM_nonneg
          calc
            ‖UnitAddTorus.mFourierCoeff (anovaTermL2 u.1 f) k‖ ^ 2 =
                1 * ‖UnitAddTorus.mFourierCoeff (anovaTermL2 u.1 f) k‖ ^ 2 := (one_mul _).symm
            _ ≤ (M * anisotropicWeight (s u.1) k) *
                  ‖UnitAddTorus.mFourierCoeff (anovaTermL2 u.1 f) k‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ = M * (anisotropicWeight (s u.1) k *
                  ‖UnitAddTorus.mFourierCoeff (anovaTermL2 u.1 f) k‖ ^ 2) := mul_assoc _ _ _
        · rw [mFourierCoeff_anovaTermL2]
          simp [hku]
    refine le_trans (Summable.tsum_le_tsum hterm
      ((hfs.mul_left M).of_nonneg_of_le
        (fun k => Set.indicator_nonneg (fun _ _ => sq_nonneg _) k) hterm)
      (hfs.mul_left M)) ?_
    rw [tsum_mul_left]
  · simp only [hu, ↓reduceDIte]
    have hemp : u.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
    have hm0 : m u.1 = 0 := by
      ext j
      by_contra hne
      have hj : j ∈ u.1 := by
        rw [← hm_supp u.1 u.2, mem_bandwidthSupport_iff]
        exact hne
      simp [hemp] at hj
    have hbox0 : anovaBoxFreqSet (m u.1) = {0} := by
      ext k
      simp only [mem_anovaBoxFreqSet_iff, hm0, Pi.zero_apply, mem_anovaAxisInterval_iff,
        true_and, ne_eq, not_true_eq_false, false_and, or_false, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h j => congrFun h j⟩
    have hproj :
        fourierProj (anovaBoxFreqSet (m u.1) : Set (Fin d → ℤ)) (anovaTermL2 u.1 f) =
          anovaTermL2 u.1 f := by
      apply mFourierCoeff_inj
      intro k
      rw [mFourierCoeff_fourierProj, mFourierCoeff_anovaTermL2, hbox0]
      simp only [Finset.coe_singleton, hemp]
      have hk0 : k = 0 ↔ freqSupport k = ∅ := by
        constructor
        · rintro rfl
          ext j
          simp
        · intro h
          ext j
          simpa using Finset.ext_iff.mp h j
      by_cases h : k = 0
      · subst h
        simp [mFourierCoeff_anovaTermL2]
      · simp [h, mt hk0.mpr h]
    rw [hproj, sub_self, norm_zero, sq, zero_mul]

end Papers.arxiv_2511_00251
