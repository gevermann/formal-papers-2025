module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Sengonul, "Tauberian Properties of
   Riesz Means for Sequences of Uncertain Variables", arXiv:2509.03756,
   https://arxiv.org/abs/2509.03756. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_03756/README.md.
-/

public import Papers.arxiv_2509_03756.MatrixInclusions
public import Mathlib.Algebra.Module.Submodule.Defs

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Linear Isomorphisms and Tail / Uniqueness Theorems for Riesz Means

This module formalizes the remaining Section 4 theorems of `arXiv:2509.03756`
(*Tauberian Properties of Riesz Means for Sequences of Uncertain Variables*, Mehmet Şengönül):

1. **Theorem 4.4**: Explicit two-sided inverse between Riesz means and original
   sequences (`rieszTransform_shift_rieszInverse`, `rieszInverse_rieszTransform_shift`) and
   bundled `ℝ`-linear isomorphisms `rieszConvASLinearEquiv` (`f_R ≃ₗ[ℝ] f`),
   `rieszConvMeasureLinearEquiv` (`m_R ≃ₗ[ℝ] m`), `rieszConvMeanLinearEquiv` (`e_R ≃ₗ[ℝ] e`),
   and their arbitrary-limit counterparts `rieszConvASGeneralLinearEquiv`,
   `rieszConvMeasureGeneralLinearEquiv`, and `rieszConvMeanGeneralLinearEquiv`.
2. **Proposition 4.2**: `rieszConvAS_iff_rieszConvTildeAS` (`f_R ↔ \tilde{m}`).
3. **Theorem 4.5**: `rieszConvUnifAS_iff_rieszConvTildeUnifAS`
   (`u_R ↔ \tilde{u}_R`).
4. **Theorem 4.6 (Section 4, lines 656–671)**:
   `rieszConvMeasure_iff_forall_subseq_exists_rieszConvUnifAS`.
5. **Theorem 4.7 (Section 4, lines 676–684)**: Almost sure limit uniqueness
   `rieszConvMeasure_limit_unique` (for `m_R`), `rieszConvOrliczDistP_imp_rieszConvMeasure`
   (`d_R^{φ, r} ⊆ m_R`), and `rieszConvOrliczDistP_limit_unique` (for `d_R^{φ, r}`).

## Source correspondence

- `Riesz_uncertain_variables.tex` (Section 4, lines 583–684)

## Formalization Notes

None (Theorem 4.1 `\label{tauber}` and the unbounded `m ⊆ m_A` / `m ⊆ m_R` claims are disproved
and repaired in `ErrataCounterexamples.lean` and `MatrixInclusions.lean`).
-/

public section

open Filter Set MeasureTheory PaperLib
open scoped Topology

namespace Papers.arxiv_2509_03756

/-! ### Theorem 4.4: Linear Isomorphisms `f_R ≃ₗ[ℝ] f`, `m_R ≃ₗ[ℝ] m`, `e_R ≃ₗ[ℝ] e`
-/

section Theorem44

variable {Γ : Type*}

/-- Left-inverse identity: applying `rieszInverse p` to the shifted Riesz transform
`n ↦ rieszTransform p ξs (n + 1)` recovers `ξs` whenever `0 < p k` for all `k`. -/
theorem rieszInverse_rieszTransform_shift {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (ξs : ℕ → Γ → ℝ) (k : ℕ) (γ : Γ) :
    rieszInverse p (fun n γ' ↦ rieszTransform p ξs (n + 1) γ') k γ = ξs k γ := by
  cases k with
  | zero =>
    rw [rieszInverse_zero, rieszTransform_eq_inv_mul_sum]
    simp [rieszPartialSum_def, (hp 0).ne']
  | succ k =>
    rw [rieszInverse_succ, rieszTransform_eq_inv_mul_sum, rieszTransform_eq_inv_mul_sum]
    have hP1 : rieszPartialSum p (k + 1) ≠ 0 := (rieszPartialSum_pos hp (Nat.succ_pos k)).ne'
    have hP2 : rieszPartialSum p (k + 2) ≠ 0 := (rieszPartialSum_pos hp (Nat.succ_pos (k + 1))).ne'
    rw [mul_inv_cancel_left₀ hP2, mul_inv_cancel_left₀ hP1, Finset.sum_range_succ,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (hp (k + 1)).ne']

/-- Right-inverse identity: applying the shifted Riesz transform `n ↦ rieszTransform p _ (n + 1)`
to `rieszInverse p ηs` recovers `ηs` whenever `0 < p k` for all `k`. -/
theorem rieszTransform_shift_rieszInverse {p : ℕ → ℝ} (hp : ∀ k, 0 < p k)
    (ηs : ℕ → Γ → ℝ) (n : ℕ) (γ : Γ) :
    rieszTransform p (rieszInverse p ηs) (n + 1) γ = ηs n γ := by
  rw [rieszTransform_eq_inv_mul_sum]
  have h_sum : ∑ k ∈ Finset.range (n + 1), p k * rieszInverse p ηs k γ =
      rieszPartialSum p (n + 1) * ηs n γ := by
    induction n with
    | zero =>
      simp [rieszPartialSum_def]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, rieszInverse_succ,
        mul_div_cancel₀ _ (hp (n + 1)).ne']
      ring
  rw [h_sum, inv_mul_cancel_left₀ (rieszPartialSum_pos hp (Nat.succ_pos n)).ne']

private lemma rieszTransform_add (p : ℕ → ℝ) (ξs ζs : ℕ → Γ → ℝ) (n : ℕ) (γ : Γ) :
    rieszTransform p (ξs + ζs) n γ = rieszTransform p ξs n γ + rieszTransform p ζs n γ := by
  simp [rieszTransform_def, Filter.rieszMean_def, mul_add, Finset.sum_add_distrib]

private lemma rieszTransform_smul (p : ℕ → ℝ) (c : ℝ) (ξs : ℕ → Γ → ℝ) (n : ℕ) (γ : Γ) :
    rieszTransform p (c • ξs) n γ = c * rieszTransform p ξs n γ := by
  simp only [rieszTransform_eq_inv_mul_sum, Pi.smul_apply, smul_eq_mul]
  have h_comm : ∑ k ∈ Finset.range n, p k * (c * ξs k γ) =
      c * ∑ k ∈ Finset.range n, p k * ξs k γ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h_comm]
  ring

private lemma rieszTransform_zero_seq (p : ℕ → ℝ) (n : ℕ) (γ : Γ) :
    rieszTransform p 0 n γ = 0 := by
  simp [rieszTransform_def, Filter.rieszMean_def]

private lemma convAS_zero_iff_shift [MeasurableSpace Γ] {M : Set Γ → ℝ} {ηs : ℕ → Γ → ℝ} :
    ConvAS M ηs 0 ↔ ConvAS M (fun n ↦ ηs (n + 1)) 0 :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ (tendsto_add_atTop_iff_nat 1).symm

private lemma convMeasure_zero_iff_shift {M : Set Γ → ℝ} {ηs : ℕ → Γ → ℝ} :
    ConvMeasure M ηs 0 ↔ ConvMeasure M (fun n ↦ ηs (n + 1)) 0 :=
  forall₂_congr fun _ _ ↦ (tendsto_add_atTop_iff_nat 1).symm

private lemma convMean_zero_iff_shift {M : Set Γ → ℝ} {ηs : ℕ → Γ → ℝ} :
    ConvMean M ηs 0 ↔ ConvMean M (fun n ↦ ηs (n + 1)) 0 :=
  (tendsto_add_atTop_iff_nat 1).symm

/-- The `ℝ`-submodule `f` of sequences of uncertain variables converging almost surely to `0`. -/
def convASSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M) :
    Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ηs | ConvAS M ηs 0}
  zero_mem' := ⟨univ, MeasurableSet.univ, hM.measure_univ, fun _ _ ↦ tendsto_const_nhds⟩
  add_mem' {a b} ha hb := by
    obtain ⟨Λ₁, hΛ₁_m, hΛ₁_one, hΛ₁_lim⟩ := ha
    obtain ⟨Λ₂, hΛ₂_m, hΛ₂_one, hΛ₂_lim⟩ := hb
    refine ⟨Λ₁ ∩ Λ₂, hΛ₁_m.inter hΛ₂_m, ?_, fun γ hγ ↦ ?_⟩
    · have h_compl : (Λ₁ ∩ Λ₂)ᶜ = Λ₁ᶜ ∪ Λ₂ᶜ := compl_inter Λ₁ Λ₂
      have h_le : M (Λ₁ ∩ Λ₂)ᶜ ≤ M Λ₁ᶜ + M Λ₂ᶜ := by
        rw [h_compl]
        exact hM.measure_union_le hΛ₁_m.compl hΛ₂_m.compl
      rw [hM.measure_compl hΛ₁_m, hM.measure_compl hΛ₂_m, hΛ₁_one, hΛ₂_one] at h_le
      have h_nonneg := hM.nonneg (hΛ₁_m.inter hΛ₂_m).compl
      have h_zero : M (Λ₁ ∩ Λ₂)ᶜ = 0 := by linarith
      exact (hM.measure_eq_one_iff_compl_eq_zero (hΛ₁_m.inter hΛ₂_m)).mpr h_zero
    · simpa using (hΛ₁_lim γ hγ.1).add (hΛ₂_lim γ hγ.2)
  smul_mem' c {a} ha := by
    obtain ⟨Λ, hΛ_m, hΛ_one, hΛ_lim⟩ := ha
    refine ⟨Λ, hΛ_m, hΛ_one, fun γ hγ ↦ ?_⟩
    simpa using (hΛ_lim γ hγ).const_smul c

/-- The `ℝ`-submodule `f_R` of sequences of uncertain variables whose Riesz means converge
almost surely to `0`. -/
def rieszConvASSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) : Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ξs | RieszConvAS M p ξs 0}
  zero_mem' := ⟨univ, MeasurableSet.univ, hM.measure_univ, fun _ _ ↦ by
    simp [rieszTransform_zero_seq]⟩
  add_mem' {a b} ha hb := by
    have hmem : rieszTransform p a + rieszTransform p b ∈ convASSubmodule hM :=
      (convASSubmodule hM).add_mem ha hb
    change ConvAS M (rieszTransform p (a + b)) 0
    have h_eq : rieszTransform p (a + b) = rieszTransform p a + rieszTransform p b := by
      ext n γ; exact rieszTransform_add p a b n γ
    rw [h_eq]
    exact hmem
  smul_mem' c {a} ha := by
    have hmem : c • rieszTransform p a ∈ convASSubmodule hM :=
      (convASSubmodule hM).smul_mem c ha
    change ConvAS M (rieszTransform p (c • a)) 0
    have h_eq : rieszTransform p (c • a) = c • rieszTransform p a := by
      ext n γ; exact rieszTransform_smul p c a n γ
    rw [h_eq]
    exact hmem

/-- **Theorem 4.4 (`\label{iso}`, `f_R ≃ₗ[ℝ] f`)**: For any positive Riesz weight sequence `p`,
the shifted Riesz transform induces an `ℝ`-linear isomorphism between `f_R` and `f`. -/
noncomputable def rieszConvASLinearEquiv [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    rieszConvASSubmodule hM p ≃ₗ[ℝ] convASSubmodule hM where
  toFun ξs := ⟨fun n γ ↦ rieszTransform p ξs.1 (n + 1) γ, convAS_zero_iff_shift.mp ξs.2⟩
  invFun ηs := ⟨rieszInverse p ηs.1, by
    change ConvAS M (rieszTransform p (rieszInverse p ηs.1)) 0
    rw [convAS_zero_iff_shift]
    have h_eq : (fun n ↦ rieszTransform p (rieszInverse p ηs.1) (n + 1)) = ηs.1 := by
      ext n γ
      exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
    rw [h_eq]
    exact ηs.2⟩
  left_inv ξs := by
    ext n γ
    exact rieszInverse_rieszTransform_shift hp ξs.1 n γ
  right_inv ηs := by
    ext n γ
    exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
  map_add' ξs ζs := by
    ext n γ
    exact rieszTransform_add p ξs.1 ζs.1 (n + 1) γ
  map_smul' c ξs := by
    ext n γ
    exact rieszTransform_smul p c ξs.1 (n + 1) γ

/-- The `ℝ`-submodule `m` of measurable sequences of uncertain variables converging in measure
to `0`. -/
def convMeasureSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M) :
    Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ηs | (∀ n, Measurable (ηs n)) ∧ ConvMeasure M ηs 0}
  zero_mem' := by
    refine ⟨fun _ ↦ measurable_const, fun ε hε ↦ ?_⟩
    have h_empty : ∀ n : ℕ, {γ : Γ | ε ≤ |(0 : ℕ → Γ → ℝ) n γ - (0 : Γ → ℝ) γ|} = ∅ := by
      intro n; ext γ; simp [not_le.mpr hε]
    simp only [h_empty, hM.measure_empty, tendsto_const_nhds]
  add_mem' {a b} ha hb := by
    refine ⟨fun n ↦ (ha.1 n).add (hb.1 n), fun ε hε ↦ ?_⟩
    have hε2 : 0 < ε / 2 := half_pos hε
    have h_sub : ∀ n : ℕ,
        {γ | ε ≤ |(a + b) n γ - (0 : Γ → ℝ) γ|} ⊆
          {γ | ε / 2 ≤ |a n γ - (0 : Γ → ℝ) γ|} ∪
            {γ | ε / 2 ≤ |b n γ - (0 : Γ → ℝ) γ|} := by
      intro n γ hγ
      simp only [Pi.add_apply, Pi.zero_apply, sub_zero, mem_ofPred_eq, mem_union] at hγ ⊢
      by_contra h_not
      push Not at h_not
      linarith [abs_add_le (a n γ) (b n γ)]
    have h_le : ∀ n : ℕ,
        M {γ | ε ≤ |(a + b) n γ - (0 : Γ → ℝ) γ|} ≤
          M {γ | ε / 2 ≤ |a n γ - (0 : Γ → ℝ) γ|} +
            M {γ | ε / 2 ≤ |b n γ - (0 : Γ → ℝ) γ|} := by
      intro n
      have hm_sum : MeasurableSet {γ | ε ≤ |(a + b) n γ - (0 : Γ → ℝ) γ|} :=
        measurableSet_le measurable_const (((ha.1 n).add (hb.1 n)).sub measurable_const).norm
      have hm_a : MeasurableSet {γ | ε / 2 ≤ |a n γ - (0 : Γ → ℝ) γ|} :=
        measurableSet_le measurable_const ((ha.1 n).sub measurable_const).norm
      have hm_b : MeasurableSet {γ | ε / 2 ≤ |b n γ - (0 : Γ → ℝ) γ|} :=
        measurableSet_le measurable_const ((hb.1 n).sub measurable_const).norm
      exact (hM.mono hm_sum (hm_a.union hm_b) (h_sub n)).trans (hM.measure_union_le hm_a hm_b)
    have h_lim : Tendsto (fun n ↦ M {γ | ε / 2 ≤ |a n γ - (0 : Γ → ℝ) γ|} +
        M {γ | ε / 2 ≤ |b n γ - (0 : Γ → ℝ) γ|}) atTop (𝓝 0) := by
      simpa using (ha.2 (ε / 2) hε2).add (hb.2 (ε / 2) hε2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim
      (fun n ↦ hM.nonneg (measurableSet_le measurable_const
        (((ha.1 n).add (hb.1 n)).sub measurable_const).norm))
      h_le
  smul_mem' c {a} ha := by
    refine ⟨fun n ↦ measurable_const.mul (ha.1 n), fun ε hε ↦ ?_⟩
    by_cases hc : c = 0
    · have h_empty : ∀ n : ℕ, {γ : Γ | ε ≤ |(c • a) n γ - (0 : Γ → ℝ) γ|} = ∅ := by
        intro n; ext γ; simp [hc, not_le.mpr hε]
      simp only [h_empty, hM.measure_empty, tendsto_const_nhds]
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      have h_eq : ∀ n : ℕ,
          {γ | ε ≤ |(c • a) n γ - (0 : Γ → ℝ) γ|} =
            {γ | ε / |c| ≤ |a n γ - (0 : Γ → ℝ) γ|} := by
        intro n; ext γ
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, mem_ofPred_eq, abs_mul]
        exact (div_le_iff₀' hc_pos).symm
      simp only [h_eq]
      exact ha.2 (ε / |c|) (div_pos hε hc_pos)

/-- The `ℝ`-submodule `m_R` of measurable sequences of uncertain variables whose Riesz means
converge in measure to `0`. -/
def rieszConvMeasureSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) : Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ξs | (∀ n, Measurable (ξs n)) ∧ RieszConvMeasure M p ξs 0}
  zero_mem' := by
    refine ⟨fun _ ↦ measurable_const, fun ε hε ↦ ?_⟩
    have h_empty : ∀ n : ℕ, {γ : Γ | ε ≤ |rieszTransform p 0 n γ - (0 : Γ → ℝ) γ|} = ∅ := by
      intro n; ext γ; simp [rieszTransform_zero_seq, not_le.mpr hε]
    simp only [h_empty, hM.measure_empty, tendsto_const_nhds]
  add_mem' {a b} ha hb := by
    refine ⟨fun n ↦ (ha.1 n).add (hb.1 n), ?_⟩
    have hmem := (convMeasureSubmodule hM).add_mem
      (x := rieszTransform p a) (y := rieszTransform p b)
      ⟨measurable_rieszTransform p ha.1, ha.2⟩ ⟨measurable_rieszTransform p hb.1, hb.2⟩
    intro ε hε
    have h_eq : ∀ n : ℕ,
        {γ | ε ≤ |rieszTransform p (a + b) n γ - (0 : Γ → ℝ) γ|} =
          {γ | ε ≤ |(rieszTransform p a + rieszTransform p b) n γ - (0 : Γ → ℝ) γ|} := by
      intro n; ext γ
      simp only [Pi.add_apply, rieszTransform_add, mem_ofPred_eq]
    simp only [h_eq]
    exact hmem.2 ε hε
  smul_mem' c {a} ha := by
    refine ⟨fun n ↦ measurable_const.mul (ha.1 n), ?_⟩
    have hmem := (convMeasureSubmodule hM).smul_mem c
      (x := rieszTransform p a) ⟨measurable_rieszTransform p ha.1, ha.2⟩
    intro ε hε
    have h_eq : ∀ n : ℕ,
        {γ | ε ≤ |rieszTransform p (c • a) n γ - (0 : Γ → ℝ) γ|} =
          {γ | ε ≤ |(c • rieszTransform p a) n γ - (0 : Γ → ℝ) γ|} := by
      intro n; ext γ
      simp only [Pi.smul_apply, smul_eq_mul, rieszTransform_smul, mem_ofPred_eq]
    simp only [h_eq]
    exact hmem.2 ε hε

/-- **Theorem 4.4 (`\label{iso}`, `m_R ≃ₗ[ℝ] m`)**: For any positive Riesz weight sequence `p`,
the shifted Riesz transform induces an `ℝ`-linear isomorphism between `m_R` and `m`. -/
noncomputable def rieszConvMeasureLinearEquiv [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    rieszConvMeasureSubmodule hM p ≃ₗ[ℝ] convMeasureSubmodule hM where
  toFun ξs := ⟨fun n γ ↦ rieszTransform p ξs.1 (n + 1) γ,
    fun n ↦ measurable_rieszTransform p ξs.2.1 (n + 1), convMeasure_zero_iff_shift.mp ξs.2.2⟩
  invFun ηs := ⟨rieszInverse p ηs.1, measurable_rieszInverse p ηs.2.1, by
    change ConvMeasure M (rieszTransform p (rieszInverse p ηs.1)) 0
    rw [convMeasure_zero_iff_shift]
    have h_eq : (fun n ↦ rieszTransform p (rieszInverse p ηs.1) (n + 1)) = ηs.1 := by
      ext n γ
      exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
    rw [h_eq]
    exact ηs.2.2⟩
  left_inv ξs := by
    ext n γ
    exact rieszInverse_rieszTransform_shift hp ξs.1 n γ
  right_inv ηs := by
    ext n γ
    exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
  map_add' ξs ζs := by
    ext n γ
    exact rieszTransform_add p ξs.1 ζs.1 (n + 1) γ
  map_smul' c ξs := by
    ext n γ
    exact rieszTransform_smul p c ξs.1 (n + 1) γ

private lemma integral_Ioi_comp_mul_pos (g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), g (a * r) = a⁻¹ * ∫ r in Ioi (0 : ℝ), g r := by
  simpa using MeasureTheory.integral_comp_mul_left_Ioi g 0 ha

private lemma integrableOn_Ioi_comp_mul_pos {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ)))
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ g (a * r)) (Ioi (0 : ℝ)) := by
  rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g 0 ha]
  simpa using hg

private lemma expectedValue_abs_smul [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) (f : Γ → ℝ) (c : ℝ) :
    expectedValue M (fun γ ↦ |c * f γ|) = |c| * expectedValue M (fun γ ↦ |f γ|) := by
  by_cases hc : c = 0
  · subst hc
    have h_zero : (fun γ : Γ ↦ |(0 : ℝ) * f γ|) = (0 : Γ → ℝ) := by ext; simp
    rw [expectedValue_def, h_zero, abs_zero, zero_mul]
    exact choquetIntegral_zero hM.isMonotoneCapacity
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have h_inv_pos : 0 < |c|⁻¹ := inv_pos.mpr hc_pos
    simp only [expectedValue_def,
      choquetIntegral_eq_integral_of_nonneg (fun _ ↦ abs_nonneg _)]
    have h_eq_set : ∀ r : ℝ, {γ | r ≤ |c * f γ|} = {γ | |c|⁻¹ * r ≤ |f γ|} := by
      intro r; ext γ
      simp only [mem_ofPred_eq, abs_mul]
      rw [inv_mul_le_iff₀ hc_pos]
    have h_fn_eq : (fun r : ℝ ↦ M {γ | r ≤ |c * f γ|}) =
        fun r : ℝ ↦ M {γ | |c|⁻¹ * r ≤ |f γ|} := funext fun r ↦ congrArg M (h_eq_set r)
    rw [h_fn_eq, integral_Ioi_comp_mul_pos (fun r : ℝ ↦ M {γ | r ≤ |f γ|}) h_inv_pos, inv_inv]

/-- An uncertain variable `f : Γ → ℝ` has finite `L¹`-type Choquet expectation with respect to `M`
if `f` is measurable and `r ↦ M {γ | r ≤ |f γ|}` is integrable on `(0, ∞)`. -/
def HasFiniteAbsExpectation [MeasurableSpace Γ] (M : Set Γ → ℝ) (f : Γ → ℝ) : Prop :=
  Measurable f ∧ IntegrableOn (fun r : ℝ ↦ M {γ | r ≤ |f γ|}) (Ioi 0)

private lemma hasFiniteAbsExpectation_zero [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) : HasFiniteAbsExpectation M (0 : Γ → ℝ) := by
  refine ⟨measurable_const, ?_⟩
  have h_eq : EqOn (fun r : ℝ ↦ M {γ | r ≤ |(0 : Γ → ℝ) γ|}) (0 : ℝ → ℝ) (Ioi 0) := by
    intro r hr
    have h_empty : {γ : Γ | r ≤ |(0 : Γ → ℝ) γ|} = ∅ := by
      ext γ; simp [not_le.mpr (mem_Ioi.mp hr)]
    dsimp only
    rw [h_empty, hM.measure_empty]
    rfl
  exact (integrableOn_zero (μ := volume) (s := Ioi 0)).congr_fun h_eq.symm measurableSet_Ioi

private lemma hasFiniteAbsExpectation_add [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {f g : Γ → ℝ}
    (hf : HasFiniteAbsExpectation M f) (hg : HasFiniteAbsExpectation M g) :
    HasFiniteAbsExpectation M (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have h_scale_f : IntegrableOn (fun r : ℝ ↦ M {γ | r / 2 ≤ |f γ|}) (Ioi 0) := by
    simpa [div_eq_inv_mul] using integrableOn_Ioi_comp_mul_pos hf.2 (by norm_num : (0 : ℝ) < 1 / 2)
  have h_scale_g : IntegrableOn (fun r : ℝ ↦ M {γ | r / 2 ≤ |g γ|}) (Ioi 0) := by
    simpa [div_eq_inv_mul] using integrableOn_Ioi_comp_mul_pos hg.2 (by norm_num : (0 : ℝ) < 1 / 2)
  refine Integrable.mono' (h_scale_f.add h_scale_g) ?_ ?_
  · refine (Antitone.measurable fun s t hst ↦ ?_).aestronglyMeasurable
    exact hM.mono (measurableSet_le measurable_const (hf.1.add hg.1).norm)
      (measurableSet_le measurable_const (hf.1.add hg.1).norm) fun γ hγ ↦ hst.trans hγ
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    have hm1 : MeasurableSet {γ | r ≤ |f γ + g γ|} :=
      measurableSet_le measurable_const (hf.1.add hg.1).norm
    have hm2 : MeasurableSet {γ | r / 2 ≤ |f γ|} :=
      measurableSet_le measurable_const hf.1.norm
    have hm3 : MeasurableSet {γ | r / 2 ≤ |g γ|} :=
      measurableSet_le measurable_const hg.1.norm
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (hM.nonneg hm1)]
    refine (hM.mono hm1 (hm2.union hm3) fun γ hγ ↦ ?_).trans (hM.measure_union_le hm2 hm3)
    simp only [mem_ofPred_eq, mem_union] at hγ ⊢
    by_contra h_not
    push Not at h_not
    linarith [abs_add_le (f γ) (g γ)]

private lemma hasFiniteAbsExpectation_smul [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {f : Γ → ℝ} (hf : HasFiniteAbsExpectation M f) (c : ℝ) :
    HasFiniteAbsExpectation M (c • f) := by
  refine ⟨measurable_const.mul hf.1, ?_⟩
  by_cases hc : c = 0
  · subst hc
    simpa using hasFiniteAbsExpectation_zero hM |>.2
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have h_inv_pos : 0 < |c|⁻¹ := inv_pos.mpr hc_pos
    have h_fn_eq : (fun r : ℝ ↦ M {γ | r ≤ |(c • f) γ|}) =
        fun r : ℝ ↦ M {γ | |c|⁻¹ * r ≤ |f γ|} := by
      ext r; congr 1; ext γ
      simp only [Pi.smul_apply, smul_eq_mul, mem_ofPred_eq, abs_mul]
      rw [inv_mul_le_iff₀ hc_pos]
    rw [h_fn_eq]
    exact integrableOn_Ioi_comp_mul_pos hf.2 h_inv_pos

private lemma hasFiniteAbsExpectation_rieszTransform [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) (p : ℕ → ℝ) {ξs : ℕ → Γ → ℝ}
    (hξs : ∀ k, HasFiniteAbsExpectation M (ξs k)) (n : ℕ) :
    HasFiniteAbsExpectation M (rieszTransform p ξs n) := by
  have h_sum : ∀ m : ℕ,
      HasFiniteAbsExpectation M (fun γ ↦ ∑ k ∈ Finset.range m, p k * ξs k γ) := by
    intro m
    induction m with
    | zero =>
      exact hasFiniteAbsExpectation_zero hM
    | succ m ih =>
      have h_eq : (fun γ ↦ ∑ k ∈ Finset.range (m + 1), p k * ξs k γ) =
          (fun γ ↦ ∑ k ∈ Finset.range m, p k * ξs k γ) + (p m • ξs m) := by
        ext γ; simp [Finset.sum_range_succ]
      rw [h_eq]
      exact hasFiniteAbsExpectation_add hM ih (hasFiniteAbsExpectation_smul hM (hξs m) (p m))
  have h_eq : rieszTransform p ξs n =
      (rieszPartialSum p n)⁻¹ • (fun γ ↦ ∑ k ∈ Finset.range n, p k * ξs k γ) := by
    ext γ; exact rieszTransform_eq_inv_mul_sum p ξs n γ
  rw [h_eq]
  exact hasFiniteAbsExpectation_smul hM (h_sum n) _

private lemma hasFiniteAbsExpectation_rieszInverse [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) (p : ℕ → ℝ) {ηs : ℕ → Γ → ℝ}
    (hηs : ∀ k, HasFiniteAbsExpectation M (ηs k)) (k : ℕ) :
    HasFiniteAbsExpectation M (rieszInverse p ηs k) := by
  cases k with
  | zero => exact hηs 0
  | succ k =>
    have h_eq : rieszInverse p ηs (k + 1) =
        (p (k + 1))⁻¹ •
          ((rieszPartialSum p (k + 2) • ηs (k + 1)) +
            ((-rieszPartialSum p (k + 1)) • ηs k)) := by
      ext γ
      rw [rieszInverse_succ, div_eq_inv_mul]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [h_eq]
    exact hasFiniteAbsExpectation_smul hM
      (hasFiniteAbsExpectation_add hM
        (hasFiniteAbsExpectation_smul hM (hηs (k + 1)) _)
        (hasFiniteAbsExpectation_smul hM (hηs k) _)) _

/-- The `ℝ`-submodule `e` of integrable sequences of uncertain variables converging in mean
to `0`. -/
def convMeanSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M) :
    Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ηs | (∀ n, HasFiniteAbsExpectation M (ηs n)) ∧ ConvMean M ηs 0}
  zero_mem' := by
    refine ⟨fun _ ↦ hasFiniteAbsExpectation_zero hM, ?_⟩
    have h_zero : ∀ n : ℕ, (fun γ : Γ ↦ |(0 : ℕ → Γ → ℝ) n γ - (0 : Γ → ℝ) γ|) = (0 : Γ → ℝ) := by
      intro n; ext γ; simp
    simp only [convMean_iff, h_zero, expectedValue_def,
      choquetIntegral_zero hM.isMonotoneCapacity, tendsto_const_nhds]
  add_mem' {a b} ha hb := by
    refine ⟨fun n ↦ hasFiniteAbsExpectation_add hM (ha.1 n) (hb.1 n), ?_⟩
    rw [convMean_iff, Metric.tendsto_atTop]
    intro ε hε
    have hε4 : 0 < ε / 4 := by linarith
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ha.2) (ε / 4) hε4
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hb.2) (ε / 4) hε4
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have ha_n := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
    have hb_n := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
    have ha_nonneg : 0 ≤ expectedValue M (fun γ ↦ |a n γ - (0 : Γ → ℝ) γ|) :=
      choquetIntegral_nonneg hM.isMonotoneCapacity ((ha.1 n).1.sub measurable_const).norm
        (fun _ ↦ abs_nonneg _)
    have hb_nonneg : 0 ≤ expectedValue M (fun γ ↦ |b n γ - (0 : Γ → ℝ) γ|) :=
      choquetIntegral_nonneg hM.isMonotoneCapacity ((hb.1 n).1.sub measurable_const).norm
        (fun _ ↦ abs_nonneg _)
    have hab_nonneg : 0 ≤ expectedValue M (fun γ ↦ |(a + b) n γ - (0 : Γ → ℝ) γ|) :=
      choquetIntegral_nonneg hM.isMonotoneCapacity
        (((ha.1 n).1.add (hb.1 n).1).sub measurable_const).norm (fun _ ↦ abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ha_nonneg] at ha_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb_nonneg] at hb_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hab_nonneg]
    have h_sum_le : expectedValue M (fun γ ↦ |(a + b) n γ - (0 : Γ → ℝ) γ|) ≤
        2 * expectedValue M (fun γ ↦ |a n γ - (0 : Γ → ℝ) γ|) +
          2 * expectedValue M (fun γ ↦ |b n γ - (0 : Γ → ℝ) γ|) := by
      simp only [expectedValue_def,
        choquetIntegral_eq_integral_of_nonneg (fun _ ↦ abs_nonneg _), Pi.add_apply, Pi.zero_apply,
        sub_zero]
      have h_scale_a : IntegrableOn (fun r : ℝ ↦ M {γ | r / 2 ≤ |a n γ|}) (Ioi 0) := by
        simpa [div_eq_inv_mul] using
          integrableOn_Ioi_comp_mul_pos (ha.1 n).2 (by norm_num : (0 : ℝ) < 1 / 2)
      have h_scale_b : IntegrableOn (fun r : ℝ ↦ M {γ | r / 2 ≤ |b n γ|}) (Ioi 0) := by
        simpa [div_eq_inv_mul] using
          integrableOn_Ioi_comp_mul_pos (hb.1 n).2 (by norm_num : (0 : ℝ) < 1 / 2)
      have h_ptwise : ∀ r ∈ Ioi (0 : ℝ),
          M {γ | r ≤ |a n γ + b n γ|} ≤
            M {γ | r / 2 ≤ |a n γ|} + M {γ | r / 2 ≤ |b n γ|} := by
        intro r _
        have hm1 : MeasurableSet {γ | r ≤ |a n γ + b n γ|} :=
          measurableSet_le measurable_const ((ha.1 n).1.add (hb.1 n).1).norm
        have hm2 : MeasurableSet {γ | r / 2 ≤ |a n γ|} :=
          measurableSet_le measurable_const (ha.1 n).1.norm
        have hm3 : MeasurableSet {γ | r / 2 ≤ |b n γ|} :=
          measurableSet_le measurable_const (hb.1 n).1.norm
        refine (hM.mono hm1 (hm2.union hm3) fun γ hγ ↦ ?_).trans (hM.measure_union_le hm2 hm3)
        simp only [mem_ofPred_eq, mem_union] at hγ ⊢
        by_contra h_not
        push Not at h_not
        linarith [abs_add_le (a n γ) (b n γ)]
      have h_int_le :
          ∫ r in Ioi (0 : ℝ), M {γ | r ≤ |a n γ + b n γ|} ≤
            ∫ r in Ioi (0 : ℝ), (M {γ | r / 2 ≤ |a n γ|} + M {γ | r / 2 ≤ |b n γ|}) := by
        refine setIntegral_mono_on ?_ (h_scale_a.add h_scale_b) measurableSet_Ioi h_ptwise
        refine Integrable.mono' (h_scale_a.add h_scale_b) ?_ ?_
        · refine (Antitone.measurable fun s t hst ↦ ?_).aestronglyMeasurable
          exact hM.mono (measurableSet_le measurable_const ((ha.1 n).1.add (hb.1 n).1).norm)
            (measurableSet_le measurable_const ((ha.1 n).1.add (hb.1 n).1).norm)
            fun γ hγ ↦ hst.trans hγ
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          have hnn : 0 ≤ M {γ | r ≤ |a n γ + b n γ|} :=
            hM.nonneg (measurableSet_le measurable_const ((ha.1 n).1.add (hb.1 n).1).norm)
          simpa [Real.norm_of_nonneg hnn] using h_ptwise r hr
      rw [integral_add h_scale_a h_scale_b] at h_int_le
      have h_chg_a : ∫ r in Ioi (0 : ℝ), M {γ | r / 2 ≤ |a n γ|} =
          2 * ∫ r in Ioi (0 : ℝ), M {γ | r ≤ |a n γ|} := by
        have h_eq_fn : (fun r : ℝ ↦ M {γ | r / 2 ≤ |a n γ|}) =
            fun r : ℝ ↦ M {γ | ((1 / 2 : ℝ) * r) ≤ |a n γ|} := by
          ext r; congr 1; ext γ; ring_nf
        rw [h_eq_fn, integral_Ioi_comp_mul_pos (fun r : ℝ ↦ M {γ | r ≤ |a n γ|}) (by norm_num)]
        norm_num
      have h_chg_b : ∫ r in Ioi (0 : ℝ), M {γ | r / 2 ≤ |b n γ|} =
          2 * ∫ r in Ioi (0 : ℝ), M {γ | r ≤ |b n γ|} := by
        have h_eq_fn : (fun r : ℝ ↦ M {γ | r / 2 ≤ |b n γ|}) =
            fun r : ℝ ↦ M {γ | ((1 / 2 : ℝ) * r) ≤ |b n γ|} := by
          ext r; congr 1; ext γ; ring_nf
        rw [h_eq_fn, integral_Ioi_comp_mul_pos (fun r : ℝ ↦ M {γ | r ≤ |b n γ|}) (by norm_num)]
        norm_num
      linarith
    linarith
  smul_mem' c {a} ha := by
    refine ⟨fun n ↦ hasFiniteAbsExpectation_smul hM (ha.1 n) c, ?_⟩
    have h_eq : ∀ n : ℕ,
        expectedValue M (fun γ ↦ |(c • a) n γ - (0 : Γ → ℝ) γ|) =
          |c| * expectedValue M (fun γ ↦ |a n γ - (0 : Γ → ℝ) γ|) := by
      intro n
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero] using
        expectedValue_abs_smul hM (a n) c
    simp only [convMean_iff, h_eq]
    simpa using ha.2.const_mul |c|

/-- The `ℝ`-submodule `e_R` of integrable sequences of uncertain variables whose Riesz means
converge in mean to `0`. -/
def rieszConvMeanSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) : Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ξs | (∀ n, HasFiniteAbsExpectation M (ξs n)) ∧ RieszConvMean M p ξs 0}
  zero_mem' := by
    refine ⟨fun _ ↦ hasFiniteAbsExpectation_zero hM, ?_⟩
    have h_zero : ∀ n : ℕ,
        (fun γ : Γ ↦ |rieszTransform p 0 n γ - (0 : Γ → ℝ) γ|) = (0 : Γ → ℝ) := by
      intro n; ext γ; simp [rieszTransform_zero_seq]
    simp only [rieszConvMean_iff, convMean_iff, h_zero, expectedValue_def,
      choquetIntegral_zero hM.isMonotoneCapacity, tendsto_const_nhds]
  add_mem' {a b} ha hb := by
    refine ⟨fun n ↦ hasFiniteAbsExpectation_add hM (ha.1 n) (hb.1 n), ?_⟩
    have hmem := (convMeanSubmodule hM).add_mem
      (x := rieszTransform p a) (y := rieszTransform p b)
      ⟨hasFiniteAbsExpectation_rieszTransform hM p ha.1, ha.2⟩
      ⟨hasFiniteAbsExpectation_rieszTransform hM p hb.1, hb.2⟩
    have h_eq : ∀ n : ℕ,
        expectedValue M (fun γ ↦ |rieszTransform p (a + b) n γ - (0 : Γ → ℝ) γ|) =
          expectedValue M (fun γ ↦
            |(rieszTransform p a + rieszTransform p b) n γ - (0 : Γ → ℝ) γ|) := by
      intro n; congr 1; ext γ; simp [rieszTransform_add]
    simp only [rieszConvMean_iff, convMean_iff, h_eq]
    exact hmem.2
  smul_mem' c {a} ha := by
    refine ⟨fun n ↦ hasFiniteAbsExpectation_smul hM (ha.1 n) c, ?_⟩
    have hmem := (convMeanSubmodule hM).smul_mem c
      (x := rieszTransform p a) ⟨hasFiniteAbsExpectation_rieszTransform hM p ha.1, ha.2⟩
    have h_eq : ∀ n : ℕ,
        expectedValue M (fun γ ↦ |rieszTransform p (c • a) n γ - (0 : Γ → ℝ) γ|) =
          expectedValue M (fun γ ↦ |(c • rieszTransform p a) n γ - (0 : Γ → ℝ) γ|) := by
      intro n; congr 1; ext γ; simp [rieszTransform_smul]
    simp only [rieszConvMean_iff, convMean_iff, h_eq]
    exact hmem.2

/-- **Theorem 4.4 (`\label{iso}`, `e_R ≃ₗ[ℝ] e`)**: For any positive Riesz weight sequence `p`,
the shifted Riesz transform induces an `ℝ`-linear isomorphism between `e_R` and `e`. -/
noncomputable def rieszConvMeanLinearEquiv [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    rieszConvMeanSubmodule hM p ≃ₗ[ℝ] convMeanSubmodule hM where
  toFun ξs := ⟨fun n γ ↦ rieszTransform p ξs.1 (n + 1) γ,
    fun n ↦ hasFiniteAbsExpectation_rieszTransform hM p ξs.2.1 (n + 1),
    convMean_zero_iff_shift.mp ξs.2.2⟩
  invFun ηs := ⟨rieszInverse p ηs.1, hasFiniteAbsExpectation_rieszInverse hM p ηs.2.1, by
    change ConvMean M (rieszTransform p (rieszInverse p ηs.1)) 0
    rw [convMean_zero_iff_shift]
    have h_eq : (fun n ↦ rieszTransform p (rieszInverse p ηs.1) (n + 1)) = ηs.1 := by
      ext n γ
      exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
    rw [h_eq]
    exact ηs.2.2⟩
  left_inv ξs := by
    ext n γ
    exact rieszInverse_rieszTransform_shift hp ξs.1 n γ
  right_inv ηs := by
    ext n γ
    exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
  map_add' ξs ζs := by
    ext n γ
    exact rieszTransform_add p ξs.1 ζs.1 (n + 1) γ
  map_smul' c ξs := by
    ext n γ
    exact rieszTransform_smul p c ξs.1 (n + 1) γ

private lemma convAS_iff_shift [MeasurableSpace Γ] {M : Set Γ → ℝ} {ηs : ℕ → Γ → ℝ}
    {ξ : Γ → ℝ} :
    ConvAS M ηs ξ ↔ ConvAS M (fun n ↦ ηs (n + 1)) ξ :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ (tendsto_add_atTop_iff_nat 1).symm

private lemma convMeasure_iff_shift {M : Set Γ → ℝ} {ηs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    ConvMeasure M ηs ξ ↔ ConvMeasure M (fun n ↦ ηs (n + 1)) ξ :=
  forall₂_congr fun _ _ ↦ (tendsto_add_atTop_iff_nat 1).symm

private lemma convMean_iff_shift {M : Set Γ → ℝ} {ηs : ℕ → Γ → ℝ} {ξ : Γ → ℝ} :
    ConvMean M ηs ξ ↔ ConvMean M (fun n ↦ ηs (n + 1)) ξ :=
  (tendsto_add_atTop_iff_nat 1).symm

private lemma expectedValue_abs_add_le [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {f g : Γ → ℝ}
    (hf : HasFiniteAbsExpectation M f) (hg : HasFiniteAbsExpectation M g) :
    expectedValue M (fun γ ↦ |f γ + g γ|) ≤
      2 * expectedValue M (fun γ ↦ |f γ|) + 2 * expectedValue M (fun γ ↦ |g γ|) := by
  simp only [expectedValue_def, choquetIntegral_eq_integral_of_nonneg (fun _ ↦ abs_nonneg _)]
  have h_scale_f : IntegrableOn (fun r : ℝ ↦ M {γ | r / 2 ≤ |f γ|}) (Ioi 0) := by
    simpa [div_eq_inv_mul] using
      integrableOn_Ioi_comp_mul_pos hf.2 (by norm_num : (0 : ℝ) < 1 / 2)
  have h_scale_g : IntegrableOn (fun r : ℝ ↦ M {γ | r / 2 ≤ |g γ|}) (Ioi 0) := by
    simpa [div_eq_inv_mul] using
      integrableOn_Ioi_comp_mul_pos hg.2 (by norm_num : (0 : ℝ) < 1 / 2)
  have h_ptwise : ∀ r ∈ Ioi (0 : ℝ),
      M {γ | r ≤ |f γ + g γ|} ≤ M {γ | r / 2 ≤ |f γ|} + M {γ | r / 2 ≤ |g γ|} := by
    intro r _
    have hm1 : MeasurableSet {γ | r ≤ |f γ + g γ|} :=
      measurableSet_le measurable_const (hf.1.add hg.1).norm
    have hm2 : MeasurableSet {γ | r / 2 ≤ |f γ|} := measurableSet_le measurable_const hf.1.norm
    have hm3 : MeasurableSet {γ | r / 2 ≤ |g γ|} := measurableSet_le measurable_const hg.1.norm
    refine (hM.mono hm1 (hm2.union hm3) fun γ hγ ↦ ?_).trans (hM.measure_union_le hm2 hm3)
    simp only [mem_ofPred_eq, mem_union] at hγ ⊢
    by_contra h_not
    push Not at h_not
    linarith [abs_add_le (f γ) (g γ)]
  have h_int_le :
      ∫ r in Ioi (0 : ℝ), M {γ | r ≤ |f γ + g γ|} ≤
        ∫ r in Ioi (0 : ℝ), (M {γ | r / 2 ≤ |f γ|} + M {γ | r / 2 ≤ |g γ|}) := by
    refine setIntegral_mono_on ?_ (h_scale_f.add h_scale_g) measurableSet_Ioi h_ptwise
    refine Integrable.mono' (h_scale_f.add h_scale_g) ?_ ?_
    · refine (Antitone.measurable fun s t hst ↦ ?_).aestronglyMeasurable
      exact hM.mono (measurableSet_le measurable_const (hf.1.add hg.1).norm)
        (measurableSet_le measurable_const (hf.1.add hg.1).norm) fun γ hγ ↦ hst.trans hγ
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hnn : 0 ≤ M {γ | r ≤ |f γ + g γ|} :=
        hM.nonneg (measurableSet_le measurable_const (hf.1.add hg.1).norm)
      simpa [Real.norm_of_nonneg hnn] using h_ptwise r hr
  rw [integral_add h_scale_f h_scale_g] at h_int_le
  have h_chg_f : ∫ r in Ioi (0 : ℝ), M {γ | r / 2 ≤ |f γ|} =
      2 * ∫ r in Ioi (0 : ℝ), M {γ | r ≤ |f γ|} := by
    have h_eq_fn : (fun r : ℝ ↦ M {γ | r / 2 ≤ |f γ|}) =
        fun r : ℝ ↦ M {γ | ((1 / 2 : ℝ) * r) ≤ |f γ|} := by
      ext r; congr 1; ext γ; ring_nf
    rw [h_eq_fn, integral_Ioi_comp_mul_pos (fun r : ℝ ↦ M {γ | r ≤ |f γ|}) (by norm_num)]
    norm_num
  have h_chg_g : ∫ r in Ioi (0 : ℝ), M {γ | r / 2 ≤ |g γ|} =
      2 * ∫ r in Ioi (0 : ℝ), M {γ | r ≤ |g γ|} := by
    have h_eq_fn : (fun r : ℝ ↦ M {γ | r / 2 ≤ |g γ|}) =
        fun r : ℝ ↦ M {γ | ((1 / 2 : ℝ) * r) ≤ |g γ|} := by
      ext r; congr 1; ext γ; ring_nf
    rw [h_eq_fn, integral_Ioi_comp_mul_pos (fun r : ℝ ↦ M {γ | r ≤ |g γ|}) (by norm_num)]
    norm_num
  linarith

/-- The `ℝ`-submodule of sequences of uncertain variables converging almost surely to some
limit `ξ`. -/
def convASGeneralSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M) :
    Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ηs | ∃ ξ : Γ → ℝ, ConvAS M ηs ξ}
  zero_mem' := ⟨0, (convASSubmodule hM).zero_mem⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ξ₁, Λ₁, hΛ₁_m, hΛ₁_one, hΛ₁_lim⟩ := ha
    obtain ⟨ξ₂, Λ₂, hΛ₂_m, hΛ₂_one, hΛ₂_lim⟩ := hb
    obtain ⟨Λ, hΛ_m, hΛ_one, _⟩ :=
      (convASSubmodule hM).add_mem (x := fun n γ ↦ a n γ - ξ₁ γ) (y := fun n γ ↦ b n γ - ξ₂ γ)
        ⟨Λ₁, hΛ₁_m, hΛ₁_one, fun γ hγ ↦ by simpa [sub_self] using (hΛ₁_lim γ hγ).sub_const (ξ₁ γ)⟩
        ⟨Λ₂, hΛ₂_m, hΛ₂_one, fun γ hγ ↦ by simpa [sub_self] using (hΛ₂_lim γ hγ).sub_const (ξ₂ γ)⟩
    refine ⟨ξ₁ + ξ₂, Λ₁ ∩ Λ₂, hΛ₁_m.inter hΛ₂_m, ?_, fun γ hγ ↦ ?_⟩
    · have h_compl : (Λ₁ ∩ Λ₂)ᶜ = Λ₁ᶜ ∪ Λ₂ᶜ := compl_inter Λ₁ Λ₂
      have h_le : M (Λ₁ ∩ Λ₂)ᶜ ≤ M Λ₁ᶜ + M Λ₂ᶜ := by
        rw [h_compl]
        exact hM.measure_union_le hΛ₁_m.compl hΛ₂_m.compl
      rw [hM.measure_compl hΛ₁_m, hM.measure_compl hΛ₂_m, hΛ₁_one, hΛ₂_one] at h_le
      have h_zero : M (Λ₁ ∩ Λ₂)ᶜ = 0 := by linarith [hM.nonneg (hΛ₁_m.inter hΛ₂_m).compl]
      exact (hM.measure_eq_one_iff_compl_eq_zero (hΛ₁_m.inter hΛ₂_m)).mpr h_zero
    · exact (hΛ₁_lim γ hγ.1).add (hΛ₂_lim γ hγ.2)
  smul_mem' c {a} ha := by
    obtain ⟨ξ, Λ, hΛ_m, hΛ_one, hΛ_lim⟩ := ha
    exact ⟨c • ξ, Λ, hΛ_m, hΛ_one, fun γ hγ ↦ (hΛ_lim γ hγ).const_smul c⟩

/-- The `ℝ`-submodule of sequences of uncertain variables whose Riesz means converge almost
surely to some limit `ξ`. -/
def rieszConvASGeneralSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) (p : ℕ → ℝ) : Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ξs | ∃ ξ : Γ → ℝ, RieszConvAS M p ξs ξ}
  zero_mem' := ⟨0, (rieszConvASSubmodule hM p).zero_mem⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ξ₁, ha₁⟩ := ha
    obtain ⟨ξ₂, hb₂⟩ := hb
    have ha' : rieszTransform p a ∈ convASGeneralSubmodule hM := ⟨ξ₁, ha₁⟩
    have hb' : rieszTransform p b ∈ convASGeneralSubmodule hM := ⟨ξ₂, hb₂⟩
    obtain ⟨ξ, hξ⟩ := (convASGeneralSubmodule hM).add_mem ha' hb'
    refine ⟨ξ, ?_⟩
    change ConvAS M (rieszTransform p (a + b)) ξ
    have h_eq : rieszTransform p (a + b) = rieszTransform p a + rieszTransform p b := by
      ext n γ; exact rieszTransform_add p a b n γ
    rw [h_eq]
    exact hξ
  smul_mem' c {a} ha := by
    obtain ⟨ξ, ha₁⟩ := ha
    have ha' : rieszTransform p a ∈ convASGeneralSubmodule hM := ⟨ξ, ha₁⟩
    obtain ⟨ξ', hξ'⟩ := (convASGeneralSubmodule hM).smul_mem c ha'
    refine ⟨ξ', ?_⟩
    change ConvAS M (rieszTransform p (c • a)) ξ'
    have h_eq : rieszTransform p (c • a) = c • rieszTransform p a := by
      ext n γ; exact rieszTransform_smul p c a n γ
    rw [h_eq]
    exact hξ'

/-- **Theorem 4.4 (`\label{iso}`, general-limit `f_R ≃ₗ[ℝ] f`)**: For any positive Riesz weight
sequence `p`, the shifted Riesz transform induces an `ℝ`-linear isomorphism between the spaces of
all Riesz-almost-surely convergent sequences and almost-surely convergent sequences. -/
noncomputable def rieszConvASGeneralLinearEquiv [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    rieszConvASGeneralSubmodule hM p ≃ₗ[ℝ] convASGeneralSubmodule hM where
  toFun ξs := ⟨fun n γ ↦ rieszTransform p ξs.1 (n + 1) γ, by
    obtain ⟨ξ, hξ⟩ := ξs.2
    exact ⟨ξ, convAS_iff_shift.mp hξ⟩⟩
  invFun ηs := ⟨rieszInverse p ηs.1, by
    obtain ⟨ξ, hξ⟩ := ηs.2
    refine ⟨ξ, ?_⟩
    change ConvAS M (rieszTransform p (rieszInverse p ηs.1)) ξ
    rw [convAS_iff_shift]
    have h_eq : (fun n ↦ rieszTransform p (rieszInverse p ηs.1) (n + 1)) = ηs.1 := by
      ext n γ; exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
    rw [h_eq]
    exact hξ⟩
  left_inv ξs := by ext n γ; exact rieszInverse_rieszTransform_shift hp ξs.1 n γ
  right_inv ηs := by ext n γ; exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
  map_add' ξs ζs := by ext n γ; exact rieszTransform_add p ξs.1 ζs.1 (n + 1) γ
  map_smul' c ξs := by ext n γ; exact rieszTransform_smul p c ξs.1 (n + 1) γ

/-- The `ℝ`-submodule of measurable sequences of uncertain variables converging in measure to
some measurable limit `ξ`. -/
def convMeasureGeneralSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) : Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ηs | (∀ n, Measurable (ηs n)) ∧ ∃ ξ : Γ → ℝ, Measurable ξ ∧ ConvMeasure M ηs ξ}
  zero_mem' := ⟨fun _ ↦ measurable_const, 0, measurable_const, (convMeasureSubmodule hM).zero_mem.2⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ha_m, ξ₁, hξ₁_m, ha_c⟩ := ha
    obtain ⟨hb_m, ξ₂, hξ₂_m, hb_c⟩ := hb
    have h_shift := (convMeasureSubmodule hM).add_mem
      (x := fun n γ ↦ a n γ - ξ₁ γ) (y := fun n γ ↦ b n γ - ξ₂ γ)
      ⟨fun n ↦ (ha_m n).sub hξ₁_m, fun ε hε ↦ by simpa using ha_c ε hε⟩
      ⟨fun n ↦ (hb_m n).sub hξ₂_m, fun ε hε ↦ by simpa using hb_c ε hε⟩
    refine ⟨fun n ↦ (ha_m n).add (hb_m n), ξ₁ + ξ₂, hξ₁_m.add hξ₂_m, fun ε hε ↦ ?_⟩
    have h_eq : ∀ n : ℕ,
        {γ | ε ≤ |(a + b) n γ - (ξ₁ + ξ₂) γ|} =
          {γ | ε ≤ |((fun m γ' ↦ a m γ' - ξ₁ γ') + (fun m γ' ↦ b m γ' - ξ₂ γ')) n γ -
            (0 : Γ → ℝ) γ|} := by
      intro n; ext γ
      simp only [Pi.add_apply, Pi.zero_apply, sub_zero, mem_ofPred_eq]
      have h_r : a n γ + b n γ - (ξ₁ γ + ξ₂ γ) = a n γ - ξ₁ γ + (b n γ - ξ₂ γ) := by ring
      rw [h_r]
    simp only [h_eq]
    exact h_shift.2 ε hε
  smul_mem' c {a} ha := by
    obtain ⟨ha_m, ξ, hξ_m, ha_c⟩ := ha
    have h_shift := (convMeasureSubmodule hM).smul_mem c
      (x := fun n γ ↦ a n γ - ξ γ)
      ⟨fun n ↦ (ha_m n).sub hξ_m, fun ε hε ↦ by simpa using ha_c ε hε⟩
    refine ⟨fun n ↦ measurable_const.mul (ha_m n), c • ξ, measurable_const.mul hξ_m, fun ε hε ↦ ?_⟩
    have h_eq : ∀ n : ℕ,
        {γ | ε ≤ |(c • a) n γ - (c • ξ) γ|} =
          {γ | ε ≤ |(c • fun m γ' ↦ a m γ' - ξ γ') n γ - (0 : Γ → ℝ) γ|} := by
      intro n; ext γ
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, mem_ofPred_eq]
      have h_r : c * a n γ - c * ξ γ = c * (a n γ - ξ γ) := by ring
      rw [h_r]
    simp only [h_eq]
    exact h_shift.2 ε hε

/-- The `ℝ`-submodule of measurable sequences of uncertain variables whose Riesz means converge in
measure to some measurable limit `ξ`. -/
def rieszConvMeasureGeneralSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) (p : ℕ → ℝ) : Submodule ℝ (ℕ → Γ → ℝ) where
  carrier :=
    {ξs | (∀ n, Measurable (ξs n)) ∧ ∃ ξ : Γ → ℝ, Measurable ξ ∧ RieszConvMeasure M p ξs ξ}
  zero_mem' := ⟨fun _ ↦ measurable_const, 0, measurable_const,
    (rieszConvMeasureSubmodule hM p).zero_mem.2⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ha_m, ξ₁, hξ₁_m, ha_c⟩ := ha
    obtain ⟨hb_m, ξ₂, hξ₂_m, hb_c⟩ := hb
    obtain ⟨_, ξ, hξ_m, hξ_c⟩ := (convMeasureGeneralSubmodule hM).add_mem
      (x := rieszTransform p a) (y := rieszTransform p b)
      ⟨measurable_rieszTransform p ha_m, ξ₁, hξ₁_m, ha_c⟩
      ⟨measurable_rieszTransform p hb_m, ξ₂, hξ₂_m, hb_c⟩
    refine ⟨fun n ↦ (ha_m n).add (hb_m n), ξ, hξ_m, fun ε hε ↦ ?_⟩
    have h_eq : ∀ n : ℕ,
        {γ | ε ≤ |rieszTransform p (a + b) n γ - ξ γ|} =
          {γ | ε ≤ |(rieszTransform p a + rieszTransform p b) n γ - ξ γ|} := by
      intro n; ext γ; simp only [Pi.add_apply, rieszTransform_add, mem_ofPred_eq]
    simp only [h_eq]
    exact hξ_c ε hε
  smul_mem' c {a} ha := by
    obtain ⟨ha_m, ξ, hξ_m, ha_c⟩ := ha
    obtain ⟨_, ξ', hξ'_m, hξ'_c⟩ := (convMeasureGeneralSubmodule hM).smul_mem c
      (x := rieszTransform p a) ⟨measurable_rieszTransform p ha_m, ξ, hξ_m, ha_c⟩
    refine ⟨fun n ↦ measurable_const.mul (ha_m n), ξ', hξ'_m, fun ε hε ↦ ?_⟩
    have h_eq : ∀ n : ℕ,
        {γ | ε ≤ |rieszTransform p (c • a) n γ - ξ' γ|} =
          {γ | ε ≤ |(c • rieszTransform p a) n γ - ξ' γ|} := by
      intro n; ext γ; simp only [Pi.smul_apply, smul_eq_mul, rieszTransform_smul, mem_ofPred_eq]
    simp only [h_eq]
    exact hξ'_c ε hε

/-- **Theorem 4.4 (`\label{iso}`, general-limit `m_R ≃ₗ[ℝ] m`)**: For any positive Riesz weight
sequence `p`, the shifted Riesz transform induces an `ℝ`-linear isomorphism between the spaces of
all Riesz-in-measure convergent sequences and in-measure convergent sequences. -/
noncomputable def rieszConvMeasureGeneralLinearEquiv [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    rieszConvMeasureGeneralSubmodule hM p ≃ₗ[ℝ] convMeasureGeneralSubmodule hM where
  toFun ξs := ⟨fun n γ ↦ rieszTransform p ξs.1 (n + 1) γ,
    fun n ↦ measurable_rieszTransform p ξs.2.1 (n + 1), by
      obtain ⟨ξ, hξ_m, hξ_c⟩ := ξs.2.2
      exact ⟨ξ, hξ_m, convMeasure_iff_shift.mp hξ_c⟩⟩
  invFun ηs := ⟨rieszInverse p ηs.1, measurable_rieszInverse p ηs.2.1, by
    obtain ⟨ξ, hξ_m, hξ_c⟩ := ηs.2.2
    refine ⟨ξ, hξ_m, ?_⟩
    change ConvMeasure M (rieszTransform p (rieszInverse p ηs.1)) ξ
    rw [convMeasure_iff_shift]
    have h_eq : (fun n ↦ rieszTransform p (rieszInverse p ηs.1) (n + 1)) = ηs.1 := by
      ext n γ; exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
    rw [h_eq]
    exact hξ_c⟩
  left_inv ξs := by ext n γ; exact rieszInverse_rieszTransform_shift hp ξs.1 n γ
  right_inv ηs := by ext n γ; exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
  map_add' ξs ζs := by ext n γ; exact rieszTransform_add p ξs.1 ζs.1 (n + 1) γ
  map_smul' c ξs := by ext n γ; exact rieszTransform_smul p c ξs.1 (n + 1) γ

private lemma hasFiniteAbsExpectation_sub [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {f g : Γ → ℝ}
    (hf : HasFiniteAbsExpectation M f) (hg : HasFiniteAbsExpectation M g) :
    HasFiniteAbsExpectation M (f - g) := by
  rw [sub_eq_add_neg]
  exact hasFiniteAbsExpectation_add hM hf
    (by simpa [neg_one_smul] using hasFiniteAbsExpectation_smul hM hg (-1))

/-- The `ℝ`-submodule of integrable sequences of uncertain variables converging in mean to some
integrable limit `ξ`. -/
def convMeanGeneralSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M) :
    Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ηs | (∀ n, HasFiniteAbsExpectation M (ηs n)) ∧
    ∃ ξ : Γ → ℝ, HasFiniteAbsExpectation M ξ ∧ ConvMean M ηs ξ}
  zero_mem' := ⟨fun _ ↦ hasFiniteAbsExpectation_zero hM, 0, hasFiniteAbsExpectation_zero hM,
    (convMeanSubmodule hM).zero_mem.2⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ha_int, ξ₁, hξ₁_int, ha_c⟩ := ha
    obtain ⟨hb_int, ξ₂, hξ₂_int, hb_c⟩ := hb
    refine ⟨fun n ↦ hasFiniteAbsExpectation_add hM (ha_int n) (hb_int n),
      ξ₁ + ξ₂, hasFiniteAbsExpectation_add hM hξ₁_int hξ₂_int, ?_⟩
    rw [convMean_iff, Metric.tendsto_atTop]
    intro ε hε
    have hε4 : 0 < ε / 4 := by linarith
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ha_c) (ε / 4) hε4
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hb_c) (ε / 4) hε4
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have ha_n := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
    have hb_n := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
    have ha_nn : 0 ≤ expectedValue M (fun γ ↦ |a n γ - ξ₁ γ|) :=
      choquetIntegral_nonneg hM.isMonotoneCapacity ((ha_int n).1.sub hξ₁_int.1).norm
        (fun _ ↦ abs_nonneg _)
    have hb_nn : 0 ≤ expectedValue M (fun γ ↦ |b n γ - ξ₂ γ|) :=
      choquetIntegral_nonneg hM.isMonotoneCapacity ((hb_int n).1.sub hξ₂_int.1).norm
        (fun _ ↦ abs_nonneg _)
    have hab_nn : 0 ≤ expectedValue M (fun γ ↦ |(a + b) n γ - (ξ₁ + ξ₂) γ|) :=
      choquetIntegral_nonneg hM.isMonotoneCapacity
        (((ha_int n).1.add (hb_int n).1).sub (hξ₁_int.1.add hξ₂_int.1)).norm
        (fun _ ↦ abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ha_nn] at ha_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb_nn] at hb_n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hab_nn]
    have h_eq_fn : (fun γ : Γ ↦ |(a + b) n γ - (ξ₁ + ξ₂) γ|) =
        fun γ : Γ ↦ |(a n γ - ξ₁ γ) + (b n γ - ξ₂ γ)| := by
      ext γ; simp only [Pi.add_apply]; congr 1; ring
    rw [h_eq_fn]
    have h_bound := expectedValue_abs_add_le hM
      (hasFiniteAbsExpectation_sub hM (ha_int n) hξ₁_int)
      (hasFiniteAbsExpectation_sub hM (hb_int n) hξ₂_int)
    simp only [Pi.sub_apply] at h_bound
    linarith
  smul_mem' c {a} ha := by
    obtain ⟨ha_int, ξ, hξ_int, ha_c⟩ := ha
    refine ⟨fun n ↦ hasFiniteAbsExpectation_smul hM (ha_int n) c,
      c • ξ, hasFiniteAbsExpectation_smul hM hξ_int c, ?_⟩
    have h_eq : ∀ n : ℕ,
        expectedValue M (fun γ ↦ |(c • a) n γ - (c • ξ) γ|) =
          |c| * expectedValue M (fun γ ↦ |a n γ - ξ γ|) := by
      intro n
      have h_fn : (fun γ : Γ ↦ |(c • a) n γ - (c • ξ) γ|) =
          fun γ : Γ ↦ |c * (a n γ - ξ γ)| := by
        ext γ; simp only [Pi.smul_apply, smul_eq_mul]; congr 1; ring
      rw [h_fn]
      exact expectedValue_abs_smul hM (fun γ ↦ a n γ - ξ γ) c
    simp only [convMean_iff, h_eq]
    simpa using ha_c.const_mul |c|

/-- The `ℝ`-submodule of integrable sequences of uncertain variables whose Riesz means converge in
mean to some integrable limit `ξ`. -/
def rieszConvMeanGeneralSubmodule [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) (p : ℕ → ℝ) : Submodule ℝ (ℕ → Γ → ℝ) where
  carrier := {ξs | (∀ n, HasFiniteAbsExpectation M (ξs n)) ∧
    ∃ ξ : Γ → ℝ, HasFiniteAbsExpectation M ξ ∧ RieszConvMean M p ξs ξ}
  zero_mem' := ⟨fun _ ↦ hasFiniteAbsExpectation_zero hM, 0, hasFiniteAbsExpectation_zero hM,
    (rieszConvMeanSubmodule hM p).zero_mem.2⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ha_int, ξ₁, hξ₁_int, ha_c⟩ := ha
    obtain ⟨hb_int, ξ₂, hξ₂_int, hb_c⟩ := hb
    obtain ⟨_, ξ, hξ_int, hξ_c⟩ := (convMeanGeneralSubmodule hM).add_mem
      (x := rieszTransform p a) (y := rieszTransform p b)
      ⟨hasFiniteAbsExpectation_rieszTransform hM p ha_int, ξ₁, hξ₁_int, ha_c⟩
      ⟨hasFiniteAbsExpectation_rieszTransform hM p hb_int, ξ₂, hξ₂_int, hb_c⟩
    refine ⟨fun n ↦ hasFiniteAbsExpectation_add hM (ha_int n) (hb_int n), ξ, hξ_int, ?_⟩
    have h_eq : ∀ n : ℕ,
        expectedValue M (fun γ ↦ |rieszTransform p (a + b) n γ - ξ γ|) =
          expectedValue M (fun γ ↦ |(rieszTransform p a + rieszTransform p b) n γ - ξ γ|) := by
      intro n; congr 1; ext γ; simp [rieszTransform_add]
    simp only [rieszConvMean_iff, convMean_iff, h_eq]
    exact hξ_c
  smul_mem' c {a} ha := by
    obtain ⟨ha_int, ξ, hξ_int, ha_c⟩ := ha
    obtain ⟨_, ξ', hξ'_int, hξ'_c⟩ := (convMeanGeneralSubmodule hM).smul_mem c
      (x := rieszTransform p a)
      ⟨hasFiniteAbsExpectation_rieszTransform hM p ha_int, ξ, hξ_int, ha_c⟩
    refine ⟨fun n ↦ hasFiniteAbsExpectation_smul hM (ha_int n) c, ξ', hξ'_int, ?_⟩
    have h_eq : ∀ n : ℕ,
        expectedValue M (fun γ ↦ |rieszTransform p (c • a) n γ - ξ' γ|) =
          expectedValue M (fun γ ↦ |(c • rieszTransform p a) n γ - ξ' γ|) := by
      intro n; congr 1; ext γ; simp [rieszTransform_smul]
    simp only [rieszConvMean_iff, convMean_iff, h_eq]
    exact hξ'_c

/-- **Theorem 4.4 (`\label{iso}`, general-limit `e_R ≃ₗ[ℝ] e`)**: For any positive Riesz weight
sequence `p`, the shifted Riesz transform induces an `ℝ`-linear isomorphism between the spaces of
all Riesz-in-mean convergent sequences and in-mean convergent sequences. -/
noncomputable def rieszConvMeanGeneralLinearEquiv [MeasurableSpace Γ] {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {p : ℕ → ℝ} (hp : ∀ k, 0 < p k) :
    rieszConvMeanGeneralSubmodule hM p ≃ₗ[ℝ] convMeanGeneralSubmodule hM where
  toFun ξs := ⟨fun n γ ↦ rieszTransform p ξs.1 (n + 1) γ,
    fun n ↦ hasFiniteAbsExpectation_rieszTransform hM p ξs.2.1 (n + 1), by
      obtain ⟨ξ, hξ_int, hξ_c⟩ := ξs.2.2
      exact ⟨ξ, hξ_int, convMean_iff_shift.mp hξ_c⟩⟩
  invFun ηs := ⟨rieszInverse p ηs.1, hasFiniteAbsExpectation_rieszInverse hM p ηs.2.1, by
    obtain ⟨ξ, hξ_int, hξ_c⟩ := ηs.2.2
    refine ⟨ξ, hξ_int, ?_⟩
    change ConvMean M (rieszTransform p (rieszInverse p ηs.1)) ξ
    rw [convMean_iff_shift]
    have h_eq : (fun n ↦ rieszTransform p (rieszInverse p ηs.1) (n + 1)) = ηs.1 := by
      ext n γ; exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
    rw [h_eq]
    exact hξ_c⟩
  left_inv ξs := by ext n γ; exact rieszInverse_rieszTransform_shift hp ξs.1 n γ
  right_inv ηs := by ext n γ; exact rieszTransform_shift_rieszInverse hp ηs.1 n γ
  map_add' ξs ζs := by ext n γ; exact rieszTransform_add p ξs.1 ζs.1 (n + 1) γ
  map_smul' c ξs := by ext n γ; exact rieszTransform_smul p c ξs.1 (n + 1) γ

end Theorem44

/-! ### Proposition 4.2 and Theorems 4.5–4.7 -/

section Theorems45To47

variable {Γ : Type*} [MeasurableSpace Γ]

/-- **Proposition 4.2 (`\label{pro1}`, `f_R ↔ \tilde{m}`)**: A measurable sequence `(ξ_n)` of
uncertain variables belongs to `f_R` if and only if for every `ε > 0`, the infinitely-often
deviation event `⋂ m, ⋃ n ≥ m, {γ | ε ≤ |ν_n(γ) - ξ(γ)|}` has `M`-measure `0`. -/
theorem rieszConvAS_iff_rieszConvTildeAS {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k))
    {ξ : Γ → ℝ} (hξ : Measurable ξ) :
    RieszConvAS M p ξs ξ ↔ RieszConvTildeAS M p ξs ξ := by
  let ν : ℕ → Γ → ℝ := rieszTransform p ξs
  have hν_meas : ∀ n, Measurable (ν n) := measurable_rieszTransform p hξs
  constructor
  · intro ⟨Λ, hΛ_meas, hΛ_one, hΛ_lim⟩ ε hε
    let B : Set Γ := ⋂ m : ℕ, ⋃ n ≥ m, {γ | ε ≤ |ν n γ - ξ γ|}
    have hB_meas : MeasurableSet B := MeasurableSet.iInter fun m ↦
      MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_le measurable_const ((hν_meas n).sub hξ).norm
    have hB_sub : B ⊆ Λᶜ := by
      intro γ hγ hγΛ
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hΛ_lim γ hγΛ)) ε hε
      rw [mem_iInter] at hγ
      obtain ⟨n, hnN, hgn⟩ := by simpa using hγ N
      have hdist := hN n hnN
      rw [Real.dist_eq] at hdist
      exact not_lt_of_ge hgn hdist
    have hΛc_zero : M Λᶜ = 0 := (hM.measure_eq_one_iff_compl_eq_zero hΛ_meas).mp hΛ_one
    exact le_antisymm ((hM.mono hB_meas hΛ_meas.compl hB_sub).trans hΛc_zero.le)
      (hM.nonneg hB_meas)
  · intro htilde
    let B : ℕ → Set Γ := fun k ↦
      ⋂ m : ℕ, ⋃ n ≥ m, {γ | (1 / (k + 1 : ℝ)) ≤ |ν n γ - ξ γ|}
    have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_le measurable_const ((hν_meas n).sub hξ).norm
    have hB_zero : ∀ k, M (B k) = 0 := fun k ↦ htilde (1 / (k + 1 : ℝ)) (by positivity)
    have hB_sum : Summable (fun k ↦ M (B k)) := by
      simp [hB_zero, summable_zero]
    let N : Set Γ := ⋃ k : ℕ, B k
    have hN_meas : MeasurableSet N := MeasurableSet.iUnion hB_meas
    have hN_zero : M N = 0 := by
      have h_le := hM.measure_iUnion_le B hB_meas hB_sum
      simp only [hB_zero, tsum_zero] at h_le
      exact le_antisymm h_le (hM.nonneg hN_meas)
    refine ⟨Nᶜ, hN_meas.compl, ?_, fun γ hγ ↦ ?_⟩
    · exact (hM.measure_eq_one_iff_compl_eq_zero hN_meas.compl).mpr (by simpa using hN_zero)
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      have hγ_not_BK : γ ∉ B K := fun hmem ↦ hγ (mem_iUnion.mpr ⟨K, hmem⟩)
      simp only [B, mem_iInter, mem_iUnion, exists_prop, not_forall, not_exists, not_and,
        mem_ofPred_eq, not_le] at hγ_not_BK
      obtain ⟨M₀, hM₀⟩ := hγ_not_BK
      refine ⟨M₀, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 : |ν n γ - ξ γ| < 1 / ((K : ℝ) + 1) := hM₀ n hn
      have h2 : 1 / ((K : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hK' : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
        linarith
      exact h1.trans h2

/-- **Theorem 4.5 (`\label{teo1}`, `u_R ↔ \tilde{u}_R`)**: A measurable sequence `(ξ_n)` of
uncertain variables is Riesz-type uniformly almost surely convergent (`u_R`) if and only if
for every `ε > 0`, `M (⋃ n ≥ m, {γ | ε ≤ |ν_n(γ) - ξ(γ)|}) → 0` as `m → ∞` (`\tilde{u}_R`). -/
theorem rieszConvUnifAS_iff_rieszConvTildeUnifAS {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k))
    {ξ : Γ → ℝ} (hξ : Measurable ξ) :
    RieszConvUnifAS M p ξs ξ ↔ RieszConvTildeUnifAS M p ξs ξ := by
  let ν : ℕ → Γ → ℝ := rieszTransform p ξs
  have hν_meas : ∀ n, Measurable (ν n) := measurable_rieszTransform p hξs
  constructor
  · intro ⟨E, hE_meas, hE_lim, hE_unif⟩ ε hε
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hE_lim) δ hδ
    have hEK : M (E K) < δ := by
      have h1 := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg (hE_meas K))] at h1
      exact h1
    obtain ⟨N, hN⟩ := hE_unif K ε hε
    refine ⟨N, fun m hm ↦ ?_⟩
    let U : Set Γ := ⋃ n ≥ m, {γ | ε ≤ |ν n γ - ξ γ|}
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_le measurable_const ((hν_meas n).sub hξ).norm
    have hU_sub : U ⊆ E K := by
      intro γ hγ
      simp only [U, mem_iUnion, exists_prop, mem_ofPred_eq] at hγ
      obtain ⟨n, hnm, hgn⟩ := hγ
      by_contra hγ_not
      exact not_lt_of_ge hgn (hN n (hm.trans hnm) γ hγ_not)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg hU_meas)]
    exact (hM.mono hU_meas (hE_meas K) hU_sub).trans_lt hEK
  · intro htilde
    have h_pick : ∀ k j : ℕ, ∃ m : ℕ,
        M (⋃ n ≥ m, {γ | (1 / (j + 1 : ℝ)) ≤ |ν n γ - ξ γ|}) ≤
          (1 / (k + 1 : ℝ)) * (1 / 2 : ℝ) ^ (j + 1) := by
      intro k j
      have hε : (0 : ℝ) < 1 / (j + 1 : ℝ) := by positivity
      have hδ : (0 : ℝ) < (1 / (k + 1 : ℝ)) * (1 / 2 : ℝ) ^ (j + 1) := by positivity
      obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp (htilde (1 / (j + 1 : ℝ)) hε)) _ hδ
      refine ⟨m, ?_⟩
      have h1 := hm m le_rfl
      have hmeas : MeasurableSet (⋃ n ≥ m, {γ | (1 / (j + 1 : ℝ)) ≤ |ν n γ - ξ γ|}) :=
        MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
          measurableSet_le measurable_const ((hν_meas n).sub hξ).norm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg hmeas)] at h1
      exact h1.le
    choose m hm using h_pick
    let E : ℕ → Set Γ := fun k ↦
      ⋃ j : ℕ, ⋃ n ≥ m k j, {γ | (1 / (j + 1 : ℝ)) ≤ |ν n γ - ξ γ|}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
      MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_le measurable_const ((hν_meas n).sub hξ).norm
    have h_geom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) :=
      (summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hE_le : ∀ k : ℕ, M (E k) ≤ 1 / (k + 1 : ℝ) := by
      intro k
      have h_sum_bound : Summable (fun j : ℕ ↦ (1 / (k + 1 : ℝ)) * (1 / 2 : ℝ) ^ (j + 1)) :=
        h_geom.mul_left _
      have h_le1 := hM.measure_iUnion_le_of_le
        (fun j ↦ ⋃ n ≥ m k j, {γ | (1 / (j + 1 : ℝ)) ≤ |ν n γ - ξ γ|})
        (fun j ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
          measurableSet_le measurable_const ((hν_meas n).sub hξ).norm)
        h_sum_bound (fun j ↦ hm k j)
      have h_tsum_half : (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1)) = 1 := by
        have h0 := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        have h_split := (summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).sum_add_tsum_nat_add 1
        simp only [Finset.sum_range_one, pow_zero] at h_split
        linarith
      rw [tsum_mul_left, h_tsum_half, mul_one] at h_le1
      exact h_le1
    have h_inv_tendsto : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hE_tendsto : Tendsto (fun k ↦ M (E k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv_tendsto
        (fun k ↦ hM.nonneg (hE_meas k)) hE_le
    refine ⟨E, hE_meas, hE_tendsto, fun k ε hε ↦ ?_⟩
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
    refine ⟨m k J, fun n hn γ hγ ↦ ?_⟩
    have hγ_not : γ ∉ ⋃ n' ≥ m k J, {γ' | (1 / (J + 1 : ℝ)) ≤ |ν n' γ' - ξ γ'|} :=
      fun hmem ↦ hγ (mem_iUnion.mpr ⟨J, hmem⟩)
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq, not_exists, not_and, not_le] at hγ_not
    have h1 : |ν n γ - ξ γ| < 1 / ((J : ℝ) + 1) := hγ_not n hn
    have h2 : 1 / ((J : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hJ' : 1 < (J : ℝ) * ε := (div_lt_iff₀ hε).mp hJ
      linarith
    exact h1.trans h2

/-- **Theorem 4.6 (Section 4, lines 656–671)**: A measurable sequence `(ξ_n)` is Riesz-type
convergent in measure to `ξ` if and only if for every subsequence `(ξ_{φ(n)})`, there exists a
further subsequence `(ξ_{φ(ψ(k))})` whose Riesz means converge uniformly almost surely to `ξ`. -/
theorem rieszConvMeasure_iff_forall_subseq_exists_rieszConvUnifAS {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) (p : ℕ → ℝ) {ξs : ℕ → Γ → ℝ}
    (hξs : ∀ k, Measurable (ξs k)) {ξ : Γ → ℝ} (hξ : Measurable ξ) :
    RieszConvMeasure M p ξs ξ ↔
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ConvUnifAS M (fun k ↦ rieszTransform p ξs (φ (ψ k))) ξ :=
  convMeasure_iff_forall_subseq_exists_convUnifAS hM (measurable_rieszTransform p hξs) hξ

/-- **Theorem 4.7 (first part, uniqueness in `m_R`)**: If `(ξ_n)` is Riesz-type convergent in
measure to both `ξ` and `η`, then `M {γ | ξ γ = η γ} = 1`. -/
theorem rieszConvMeasure_limit_unique {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k))
    {ξ η : Γ → ℝ} (hξ : Measurable ξ) (hη : Measurable η)
    (hconvξ : RieszConvMeasure M p ξs ξ) (hconvη : RieszConvMeasure M p ξs η) :
    M {γ | ξ γ = η γ} = 1 := by
  let ν : ℕ → Γ → ℝ := rieszTransform p ξs
  have hν_meas : ∀ n, Measurable (ν n) := measurable_rieszTransform p hξs
  have h_eps_zero : ∀ ε : ℝ, 0 < ε → M {γ | ε ≤ |ξ γ - η γ|} = 0 := by
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have h_sub : ∀ n : ℕ,
        {γ | ε ≤ |ξ γ - η γ|} ⊆
          {γ | ε / 2 ≤ |ν n γ - ξ γ|} ∪ {γ | ε / 2 ≤ |ν n γ - η γ|} := by
      intro n γ hγ
      simp only [mem_ofPred_eq, mem_union] at hγ ⊢
      by_contra h_not
      push Not at h_not
      have h_tri : |ξ γ - η γ| ≤ |ν n γ - ξ γ| + |ν n γ - η γ| := by
        calc |ξ γ - η γ| = |(ν n γ - η γ) - (ν n γ - ξ γ)| := by ring_nf
          _ ≤ |ν n γ - η γ| + |ν n γ - ξ γ| := abs_sub _ _
          _ = |ν n γ - ξ γ| + |ν n γ - η γ| := add_comm _ _
      linarith
    have h_le : ∀ n : ℕ,
        M {γ | ε ≤ |ξ γ - η γ|} ≤
          M {γ | ε / 2 ≤ |ν n γ - ξ γ|} + M {γ | ε / 2 ≤ |ν n γ - η γ|} := by
      intro n
      have hm1 : MeasurableSet {γ | ε ≤ |ξ γ - η γ|} :=
        measurableSet_le measurable_const (hξ.sub hη).norm
      have hm2 : MeasurableSet {γ | ε / 2 ≤ |ν n γ - ξ γ|} :=
        measurableSet_le measurable_const ((hν_meas n).sub hξ).norm
      have hm3 : MeasurableSet {γ | ε / 2 ≤ |ν n γ - η γ|} :=
        measurableSet_le measurable_const ((hν_meas n).sub hη).norm
      exact (hM.mono hm1 (hm2.union hm3) (h_sub n)).trans (hM.measure_union_le hm2 hm3)
    have h_lim : Tendsto (fun n ↦ M {γ | ε / 2 ≤ |ν n γ - ξ γ|} +
        M {γ | ε / 2 ≤ |ν n γ - η γ|}) atTop (𝓝 0) := by
      simpa using (hconvξ (ε / 2) hε2).add (hconvη (ε / 2) hε2)
    have hm1 : MeasurableSet {γ | ε ≤ |ξ γ - η γ|} :=
      measurableSet_le measurable_const (hξ.sub hη).norm
    exact le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds h_lim (Eventually.of_forall h_le))
      (hM.nonneg hm1)
  let B : ℕ → Set Γ := fun k ↦ {γ | (1 / (k + 1 : ℝ)) ≤ |ξ γ - η γ|}
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
    measurableSet_le measurable_const (hξ.sub hη).norm
  have hB_zero : ∀ k, M (B k) = 0 := fun k ↦ h_eps_zero (1 / (k + 1 : ℝ)) (by positivity)
  have h_compl_eq : {γ | ξ γ = η γ}ᶜ = ⋃ k : ℕ, B k := by
    ext γ
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, B]
    constructor
    · intro hne
      have hpos : 0 < |ξ γ - η γ| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / |ξ γ - η γ|)
      refine ⟨k, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hk' : 1 < (k : ℝ) * |ξ γ - η γ| := (div_lt_iff₀ hpos).mp hk
      linarith
    · rintro ⟨k, hk⟩ heq
      rw [heq, sub_self, abs_zero] at hk
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have h_eq_meas : MeasurableSet {γ | ξ γ = η γ} := measurableSet_eq_fun hξ hη
  have h_compl_zero : M {γ | ξ γ = η γ}ᶜ = 0 := by
    rw [h_compl_eq]
    have h_le := hM.measure_iUnion_le B hB_meas (by simp [hB_zero, summable_zero])
    simp only [hB_zero, tsum_zero] at h_le
    exact le_antisymm h_le (hM.nonneg (MeasurableSet.iUnion hB_meas))
  exact (hM.measure_eq_one_iff_compl_eq_zero h_eq_meas).mpr h_compl_zero

/-- **Theorem 4.7 (bridge `d_R^{φ, r} ⊆ m_R`)**: Riesz convergence in Orlicz–`r` distance
(`1 ≤ r`) implies Riesz-type convergence in measure. -/
theorem rieszConvOrliczDistP_imp_rieszConvMeasure {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) (φ : MusielakOrliczSeq.OrliczFun) {r : ℝ} (hr : 1 ≤ r)
    {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hInt : ∀ n, IntegrableOn
      (fun t : ℝ ↦ M {γ | t ≤ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)}) (Ioi 0))
    (hdist : RieszConvOrliczDistP M p φ r ξs ξ) :
    RieszConvMeasure M p ξs ξ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h_exp_tendsto :
      Tendsto (fun n ↦ expectedValue M (fun γ ↦ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)))
        atTop (𝓝 0) := by
    have h_rpow := hdist.rpow_const (p := r) (Or.inr hr_pos.le)
    rw [Real.zero_rpow hr_pos.ne'] at h_rpow
    have h_eq : (fun n ↦
        ((expectedValue M (fun γ ↦ φ (|rieszTransform p ξs n γ - ξ γ| ^ r))) ^ (1 / r)) ^ r) =
        fun n ↦ expectedValue M (fun γ ↦ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)) := by
      ext n
      have h_nonneg :
          0 ≤ expectedValue M (fun γ ↦ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)) := by
        refine choquetIntegral_nonneg hM.isMonotoneCapacity ?_
          (fun γ ↦ φ.nonneg (Real.rpow_nonneg (abs_nonneg _) _))
        have hφ_cont : Continuous (fun x : ℝ ↦ φ (|x| ^ r)) :=
          φ.continuousOn.comp_continuous (continuous_abs.rpow_const (fun _ ↦ Or.inr hr_pos.le))
            (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        exact hφ_cont.measurable.comp ((measurable_rieszTransform p hξs n).sub hξ)
      rw [← Real.rpow_mul h_nonneg, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    rwa [h_eq] at h_rpow
  intro ε hε
  have hεr_pos : 0 < ε ^ r := Real.rpow_pos_of_pos hε r
  have h_bound : ∀ n : ℕ,
      M {γ | ε ≤ |rieszTransform p ξs n γ - ξ γ|} ≤
        expectedValue M (fun γ ↦ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)) / φ (ε ^ r) := by
    intro n
    have hφ_cont : Continuous (fun x : ℝ ↦ φ (|x| ^ r)) :=
      φ.continuousOn.comp_continuous (continuous_abs.rpow_const (fun _ ↦ Or.inr hr_pos.le))
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hY_meas : Measurable (fun γ ↦ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)) :=
      hφ_cont.measurable.comp ((measurable_rieszTransform p hξs n).sub hξ)
    have h_markov := hM.mul_measure_le_choquetIntegral hY_meas
      (fun γ ↦ φ.nonneg (Real.rpow_nonneg (abs_nonneg _) _)) (hInt n) (t := φ (ε ^ r))
      (φ.pos_of_pos hεr_pos)
    have h_sub : {γ | ε ≤ |rieszTransform p ξs n γ - ξ γ|} ⊆
        {γ | φ (ε ^ r) ≤ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)} := by
      intro γ hγ
      exact φ.monotoneOn hεr_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_le_rpow hε.le hγ hr_pos.le)
    have h_mono : M {γ | ε ≤ |rieszTransform p ξs n γ - ξ γ|} ≤
        M {γ | φ (ε ^ r) ≤ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)} :=
      hM.mono (measurableSet_le measurable_const ((measurable_rieszTransform p hξs n).sub hξ).norm)
        (measurableSet_le measurable_const hY_meas) h_sub
    have h_mul : φ (ε ^ r) * M {γ | ε ≤ |rieszTransform p ξs n γ - ξ γ|} ≤
        expectedValue M (fun γ ↦ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)) :=
      (mul_le_mul_of_nonneg_left h_mono (φ.pos_of_pos hεr_pos).le).trans h_markov
    exact (le_div_iff₀' (φ.pos_of_pos hεr_pos)).mpr h_mul
  have h_div_tendsto :
      Tendsto (fun n ↦
        expectedValue M (fun γ ↦ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)) / φ (ε ^ r))
        atTop (𝓝 0) := by
    simpa [zero_div] using h_exp_tendsto.div_const (φ (ε ^ r))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_div_tendsto
    (fun n ↦ hM.nonneg (measurableSet_le measurable_const
      ((measurable_rieszTransform p hξs n).sub hξ).norm))
    h_bound

/-- **Theorem 4.7 (second part, uniqueness in `d_R^{φ, r}`)**: If `(ξ_n)` converges to both
`ξ` and `η` in Orlicz–`r` distance (`1 ≤ r`), then `M {γ | ξ γ = η γ} = 1`. -/
theorem rieszConvOrliczDistP_limit_unique {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (p : ℕ → ℝ) (φ : MusielakOrliczSeq.OrliczFun) {r : ℝ} (hr : 1 ≤ r)
    {ξs : ℕ → Γ → ℝ} (hξs : ∀ k, Measurable (ξs k))
    {ξ η : Γ → ℝ} (hξ : Measurable ξ) (hη : Measurable η)
    (hIntξ : ∀ n, IntegrableOn
      (fun t : ℝ ↦ M {γ | t ≤ φ (|rieszTransform p ξs n γ - ξ γ| ^ r)}) (Ioi 0))
    (hIntη : ∀ n, IntegrableOn
      (fun t : ℝ ↦ M {γ | t ≤ φ (|rieszTransform p ξs n γ - η γ| ^ r)}) (Ioi 0))
    (hdistξ : RieszConvOrliczDistP M p φ r ξs ξ)
    (hdistη : RieszConvOrliczDistP M p φ r ξs η) :
    M {γ | ξ γ = η γ} = 1 :=
  rieszConvMeasure_limit_unique hM p hξs hξ hη
    (rieszConvOrliczDistP_imp_rieszConvMeasure hM p φ hr hξs hξ hIntξ hdistξ)
    (rieszConvOrliczDistP_imp_rieszConvMeasure hM p φ hr hξs hη hIntη hdistη)

end Theorems45To47

end Papers.arxiv_2509_03756
