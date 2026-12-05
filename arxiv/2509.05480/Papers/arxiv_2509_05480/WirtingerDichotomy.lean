module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Chavan, "Rigidity of Kobayashi
   isometries of a class of 2-dimensional Lempert manifolds", arXiv:2509.05480,
   https://arxiv.org/abs/2509.05480, DOI: https://doi.org/10.1007/s00013-026-02259-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05480.WirtingerJacobian

import PaperLib.Analysis.SeveralComplexVariables.Rado
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Radó–Wirtinger Holomorphic/Antiholomorphic Dichotomy on Complex Domains

This module formalizes under standard Lean axioms the scalar and vector-valued `C¹`
Radó–Wirtinger holomorphic/antiholomorphic dichotomy and identity principle on preconnected open
complex domains from `arXiv:2509.05480`:

1. **Scalar `C¹` Radó–Wirtinger dichotomy**: If `f : E → ℂ` is `C¹` over `ℝ` on a preconnected
   open subset `D` of a finite-dimensional complex normed space `E`, and at each `p ∈ D` either
   `∂f(p) = 0` or `∂̄f(p) = 0`, then either `f` is `ℂ`-differentiable on `D` or `conj ∘ f` is
   `ℂ`-differentiable on `D` (equivalently `IsAntiholomorphicOn f D` on coordinate domains).
2. **Vector-valued `C¹` Radó–Wirtinger dichotomy**: Lifting the scalar dichotomy via complex
   dual functionals yields the Wirtinger, Jacobian-matrix, and Fréchet-linearity dichotomies for
   `f : E → F` into an arbitrary complex normed space `F`, together with the antiholomorphic
   identity principle `conjWirtingerDeriv_eq_zero_of_wirtingerDeriv_eq_zero_of_isOpen`.

## Main declarations

Inside `namespace Papers.arxiv_2509_05480`:

* `conjWirtingerDeriv_or_wirtingerDeriv_eq_zero_of_contDiffOn_scalar`,
  `differentiableOn_or_differentiableOn_conj_of_contDiffOn`,
  `differentiableOn_or_isAntiholomorphicOn_of_coord_wirtinger_eq_zero`:
  scalar `C¹` Wirtinger dichotomy on preconnected open domains.
* `conjWirtingerDeriv_or_wirtingerDeriv_eq_zero_of_contDiffOn`,
  `differentiableOn_or_isAntiholomorphicOn_of_contDiffOn`,
  `conjWirtingerDeriv_eq_zero_of_wirtingerDeriv_eq_zero_of_isOpen`,
  `differentiableOn_or_isAntiholomorphicOn_of_jacobianMatrix_eq_zero`,
  `differentiableOn_or_isAntiholomorphicOn_of_fderiv_linear_or_antilinear`:
  vector-valued `C¹` Wirtinger dichotomy and antiholomorphic identity principle.

## Source correspondence

In `main.tex` (`arXiv:2509.05480`):

* Section 3 (`\label{lemma:C}`, lines 302–317):
  `conjWirtingerDeriv_or_wirtingerDeriv_eq_zero_of_contDiffOn_scalar`,
  `differentiableOn_or_differentiableOn_conj_of_contDiffOn`,
  `differentiableOn_or_isAntiholomorphicOn_of_coord_wirtinger_eq_zero`.
* Section 3 (`\label{lemma:C^n}`, lines 283 and 319–331):
  `conjWirtingerDeriv_or_wirtingerDeriv_eq_zero_of_contDiffOn`,
  `differentiableOn_or_isAntiholomorphicOn_of_contDiffOn`,
  `conjWirtingerDeriv_eq_zero_of_wirtingerDeriv_eq_zero_of_isOpen`,
  `differentiableOn_or_isAntiholomorphicOn_of_jacobianMatrix_eq_zero`,
  `differentiableOn_or_isAntiholomorphicOn_of_fderiv_linear_or_antilinear`.

## Formalization Notes

None.
-/

public section

open Complex Filter Metric Set
open scoped ComplexConjugate ContDiff Topology

namespace Papers.arxiv_2509_05480

/-! ### Conjugation Wirtinger identities and Radó bootstrap -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Conjugating a scalar function swaps its holomorphic and conjugate Wirtinger derivatives (up
to complex conjugation of values). -/
private lemma wirtingerDeriv_conj_comp_apply (f : E → ℂ) (p v : E) :
    TauCeti.wirtingerDeriv (conj ∘ f) p v = conj (TauCeti.conjWirtingerDeriv f p v) := by
  have hfderiv : fderiv ℝ (conj ∘ f) p = conjCLE.toContinuousLinearMap.comp (fderiv ℝ f p) :=
    conjCLE.comp_fderiv
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hfderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    smul_eq_mul, map_add, map_mul, map_inv₀, map_ofNat, conj_I, neg_mul]
  ring

private lemma conjWirtingerDeriv_conj_comp_apply (f : E → ℂ) (p v : E) :
    TauCeti.conjWirtingerDeriv (conj ∘ f) p v = conj (TauCeti.wirtingerDeriv f p v) := by
  have hfderiv : fderiv ℝ (conj ∘ f) p = conjCLE.toContinuousLinearMap.comp (fderiv ℝ f p) :=
    conjCLE.comp_fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hfderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    smul_eq_mul, map_mul, map_inv₀, map_ofNat, map_sub, conj_I, neg_mul, sub_neg_eq_add]

private lemma wirtingerDeriv_conj_comp_eq_zero_iff (f : E → ℂ) (p : E) :
    TauCeti.wirtingerDeriv (conj ∘ f) p = 0 ↔ TauCeti.conjWirtingerDeriv f p = 0 := by
  simp [ContinuousLinearMap.ext_iff, wirtingerDeriv_conj_comp_apply]

private lemma conjWirtingerDeriv_conj_comp_eq_zero_iff (f : E → ℂ) (p : E) :
    TauCeti.conjWirtingerDeriv (conj ∘ f) p = 0 ↔ TauCeti.wirtingerDeriv f p = 0 := by
  simp [ContinuousLinearMap.ext_iff, conjWirtingerDeriv_conj_comp_apply]

variable [FiniteDimensional ℂ E]

/-- Key Radó bootstrap: if `f : E → ℂ` is `C¹` on an open set `D ⊆ E` and at each `p ∈ D`
either `∂f(p) = 0` or `∂̄f(p) = 0`, then `p ↦ TauCeti.wirtingerDeriv f p` is continuous on `D`
and `ℂ`-differentiable on `{p ∈ D | TauCeti.wirtingerDeriv f p ≠ 0}`. -/
private lemma continuousOn_and_differentiableOn_ne_zero_wirtingerDeriv
    {D : Set E} (hD : IsOpen D) {f : E → ℂ} (hf : ContDiffOn ℝ 1 f D)
    (hdich : ∀ p ∈ D, TauCeti.wirtingerDeriv f p = 0 ∨ TauCeti.conjWirtingerDeriv f p = 0) :
    ContinuousOn (fun p ↦ TauCeti.wirtingerDeriv f p) D ∧
      DifferentiableOn ℂ (fun p ↦ TauCeti.wirtingerDeriv f p)
        {p ∈ D | TauCeti.wirtingerDeriv f p ≠ 0} := by
  let h : E → (E →L[ℂ] ℂ) := fun p ↦ TauCeti.wirtingerDeriv f p
  have hfderiv_cont : ContinuousOn (fderiv ℝ f) D := fun p hp ↦
    ((hf.contDiffAt (hD.mem_nhds hp)).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h D := by
    have heq : h = ContinuousLinearMap.complexLinearPart ∘ fderiv ℝ f :=
      funext fun p ↦ TauCeti.wirtingerDeriv_eq_complexLinearPart f p
    rw [heq]
    exact ContinuousLinearMap.continuous_complexLinearPart.comp_continuousOn hfderiv_cont
  refine ⟨hh_cont, ?_⟩
  set U : Set E := {p ∈ D | h p ≠ 0}
  have hU_open : IsOpen U := hh_cont.isOpen_inter_preimage hD isOpen_compl_singleton
  have hf_holo_U : DifferentiableOn ℂ f U := by
    intro p hp
    have hfR : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hD.mem_nhds hp.1)).differentiableAt one_ne_zero
    have hcw : TauCeti.conjWirtingerDeriv f p = 0 :=
      (hdich p hp.1).resolve_left hp.2
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hfR).mpr
      hcw).differentiableWithinAt
  have hf_smooth_U : ContDiffOn ℂ ∞ f U := hf_holo_U.contDiffOn_of_finiteDimensional hU_open
  have hdf_holo_U : DifferentiableOn ℂ (fderiv ℂ f) U :=
    (hf_smooth_U.fderiv_of_isOpen hU_open (m := 1) (by simp)).differentiableOn one_ne_zero
  refine hdf_holo_U.congr fun p hp ↦ ?_
  exact (hf_holo_U.differentiableAt (hU_open.mem_nhds hp)).wirtingerDeriv_eq_fderiv

end Helpers

/-! ### Scalar `C¹` Radó–Wirtinger dichotomy -/

section ScalarDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Coordinate-free scalar `C¹` Radó–Wirtinger dichotomy** (Wirtinger-derivative form): on a
preconnected open subset `D` of a finite-dimensional complex normed space `E`, if `f : E → ℂ`
is `C¹` over `ℝ` and at each `p ∈ D` either `∂f(p) = 0` or `∂̄f(p) = 0`, then either `∂̄f = 0`
identically on `D` or `∂f = 0` identically on `D`. -/
theorem conjWirtingerDeriv_or_wirtingerDeriv_eq_zero_of_contDiffOn_scalar
    {D : Set E} (hD : IsOpen D) (hconn : IsPreconnected D) {f : E → ℂ}
    (hf : ContDiffOn ℝ 1 f D)
    (hdich : ∀ p ∈ D, TauCeti.wirtingerDeriv f p = 0 ∨ TauCeti.conjWirtingerDeriv f p = 0) :
    (∀ p ∈ D, TauCeti.conjWirtingerDeriv f p = 0) ∨
      (∀ p ∈ D, TauCeti.wirtingerDeriv f p = 0) := by
  let h₁ : E → (E →L[ℂ] ℂ) := fun p ↦ TauCeti.wirtingerDeriv f p
  let g : E → ℂ := conj ∘ f
  let h₂ : E → (E →L[ℂ] ℂ) := fun p ↦ TauCeti.wirtingerDeriv g p
  have hg_smooth : ContDiffOn ℝ 1 g D := conjCLE.contDiff.comp_contDiffOn hf
  have hg_dich : ∀ p ∈ D,
      TauCeti.wirtingerDeriv g p = 0 ∨ TauCeti.conjWirtingerDeriv g p = 0 := by
    intro p hp
    rw [wirtingerDeriv_conj_comp_eq_zero_iff, conjWirtingerDeriv_conj_comp_eq_zero_iff]
    exact (hdich p hp).symm
  obtain ⟨hh₁_cont, _⟩ :=
    continuousOn_and_differentiableOn_ne_zero_wirtingerDeriv hD hf hdich
  obtain ⟨hh₂_cont, hh₂_holo⟩ :=
    continuousOn_and_differentiableOn_ne_zero_wirtingerDeriv hD hg_smooth hg_dich
  by_cases hex : ∃ p₀ ∈ D, h₁ p₀ ≠ 0
  · left
    obtain ⟨p₀, hp₀, hp₀_ne⟩ := hex
    set V : Set E := {p ∈ D | h₁ p ≠ 0}
    have hV_open : IsOpen V := hh₁_cont.isOpen_inter_preimage hD isOpen_compl_singleton
    have hzero_V : Set.EqOn h₂ 0 V := fun p hp ↦
      (wirtingerDeriv_conj_comp_eq_zero_iff f p).mpr ((hdich p hp.1).resolve_left hp.2)
    have hzero_D : Set.EqOn h₂ 0 D :=
      Complex.eqOn_zero_of_continuousOn_of_differentiableOn_ne_zero hD hconn hh₂_cont hh₂_holo
        hV_open ⟨p₀, hp₀, hp₀_ne⟩ (fun _ hz ↦ hz.1) hzero_V
    exact fun p hp ↦ (wirtingerDeriv_conj_comp_eq_zero_iff f p).mp (hzero_D hp)
  · right
    push Not at hex
    exact hex

/-- **Coordinate-free scalar `C¹` Radó–Wirtinger dichotomy**: on a preconnected open subset `D`
of a finite-dimensional complex normed space `E`, if `f : E → ℂ` is `C¹` over `ℝ` and at each
`p ∈ D` either `∂f(p) = 0` or `∂̄f(p) = 0`, then either `f` is `ℂ`-differentiable on `D` or
`conj ∘ f` is `ℂ`-differentiable on `D`. -/
theorem differentiableOn_or_differentiableOn_conj_of_contDiffOn
    {D : Set E} (hD : IsOpen D) (hconn : IsPreconnected D) {f : E → ℂ}
    (hf : ContDiffOn ℝ 1 f D)
    (hdich : ∀ p ∈ D, TauCeti.wirtingerDeriv f p = 0 ∨ TauCeti.conjWirtingerDeriv f p = 0) :
    DifferentiableOn ℂ f D ∨ DifferentiableOn ℂ (conj ∘ f) D := by
  rcases conjWirtingerDeriv_or_wirtingerDeriv_eq_zero_of_contDiffOn_scalar hD hconn hf hdich with
    hcw | hw
  · left
    intro p hp
    have hfR : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hfR).mpr
      (hcw p hp)).differentiableWithinAt
  · right
    rw [← isAntiholomorphicOn_iff_differentiableOn_conj hD,
      isAntiholomorphicOn_iff_wirtingerDeriv_eq_zero hD]
    exact fun p hp ↦
      ⟨(hf.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero, hw p hp⟩

/-- **Scalar `C¹` Wirtinger dichotomy on coordinate domains**: if `D ⊆ (Fin n → ℂ)` is open
and preconnected, `f : (Fin n → ℂ) → ℂ` is `C¹` on `D`, and at every `p ∈ D` either all
coordinate partials `∂f/∂z_k (p)` vanish or all conjugate partials `∂f/∂\bar z_k (p)` vanish,
then `f` is either holomorphic or antiholomorphic on `D`. -/
theorem differentiableOn_or_isAntiholomorphicOn_of_coord_wirtinger_eq_zero
    {n : ℕ} {D : Set (Fin n → ℂ)} (hD : IsOpen D) (hconn : IsPreconnected D)
    {f : (Fin n → ℂ) → ℂ} (hf : ContDiffOn ℝ 1 f D)
    (hdich : ∀ p ∈ D,
      (∀ k : Fin n, TauCeti.wirtingerDeriv f p (Pi.single k 1) = 0) ∨
        (∀ k : Fin n, TauCeti.conjWirtingerDeriv f p (Pi.single k 1) = 0)) :
    DifferentiableOn ℂ f D ∨ IsAntiholomorphicOn f D := by
  rw [isAntiholomorphicOn_iff_differentiableOn_conj hD]
  refine differentiableOn_or_differentiableOn_conj_of_contDiffOn hD hconn hf fun p hp ↦ ?_
  rw [clm_pi_eq_zero_iff, cslm_pi_eq_zero_iff]
  exact hdich p hp

end ScalarDichotomy

/-! ### Vector-valued `C¹` Wirtinger dichotomy and antiholomorphic identity principle -/

section VectorDichotomy

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Vector-valued `C¹` Radó–Wirtinger dichotomy** (Wirtinger-derivative form): on a
preconnected open subset `D` of a finite-dimensional complex normed space `E`, if `f : E → F`
into a complex normed space `F` is `C¹` over `ℝ` and at each `p ∈ D` either `∂f(p) = 0` or
`∂̄f(p) = 0`, then either `∂̄f = 0` everywhere on `D` or `∂f = 0` everywhere on `D`. -/
theorem conjWirtingerDeriv_or_wirtingerDeriv_eq_zero_of_contDiffOn
    {D : Set E} (hD : IsOpen D) (hconn : IsPreconnected D) {f : E → F}
    (hf : ContDiffOn ℝ 1 f D)
    (hdich : ∀ p ∈ D, TauCeti.wirtingerDeriv f p = 0 ∨ TauCeti.conjWirtingerDeriv f p = 0) :
    (∀ p ∈ D, TauCeti.conjWirtingerDeriv f p = 0) ∨
      (∀ p ∈ D, TauCeti.wirtingerDeriv f p = 0) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨p₁, hp₁, hp₁_ne⟩, ⟨p₂, hp₂, hp₂_ne⟩⟩ := hnot
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : E, TauCeti.conjWirtingerDeriv f p₁ v₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp₁_ne (ContinuousLinearMap.ext hall)
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : E, TauCeti.wirtingerDeriv f p₂ v₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp₂_ne (ContinuousLinearMap.ext hall)
  obtain ⟨φ₁, _, hφ₁_eq⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hv₁)
  obtain ⟨φ₂, _, hφ₂_eq⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hv₂)
  have hφ₁_ne : φ₁ (TauCeti.conjWirtingerDeriv f p₁ v₁) ≠ 0 := by
    rw [hφ₁_eq]
    exact ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv₁)
  have hφ₂_ne : φ₂ (TauCeti.wirtingerDeriv f p₂ v₂) ≠ 0 := by
    rw [hφ₂_eq]
    exact ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv₂)
  have hcomp_dich (φ : F →L[ℂ] ℂ) :
      ContDiffOn ℝ 1 (fun z ↦ φ (f z)) D ∧
        ∀ p ∈ D, TauCeti.wirtingerDeriv (fun z ↦ φ (f z)) p = 0 ∨
          TauCeti.conjWirtingerDeriv (fun z ↦ φ (f z)) p = 0 := by
    refine ⟨(φ.restrictScalars ℝ).contDiff.comp_contDiffOn hf, fun p hp ↦ ?_⟩
    have hfR : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
    rw [wirtingerDeriv_clm_comp φ hfR, conjWirtingerDeriv_clm_comp φ hfR]
    exact (hdich p hp).imp (fun h0 ↦ by simp [h0]) (fun h0 ↦ by simp [h0])
  let g₁ : E → ℂ := conj ∘ fun z ↦ φ₁ (f z)
  have hg₁_smooth : ContDiffOn ℝ 1 g₁ D :=
    conjCLE.contDiff.comp_contDiffOn (hcomp_dich φ₁).1
  have hg₁_dich : ∀ p ∈ D,
      TauCeti.wirtingerDeriv g₁ p = 0 ∨ TauCeti.conjWirtingerDeriv g₁ p = 0 := by
    intro p hp
    rw [wirtingerDeriv_conj_comp_eq_zero_iff, conjWirtingerDeriv_conj_comp_eq_zero_iff]
    exact ((hcomp_dich φ₁).2 p hp).symm
  obtain ⟨hh₁_cont, hh₁_holo⟩ :=
    continuousOn_and_differentiableOn_ne_zero_wirtingerDeriv hD hg₁_smooth hg₁_dich
  obtain ⟨hh₂_cont, _⟩ :=
    continuousOn_and_differentiableOn_ne_zero_wirtingerDeriv hD (hcomp_dich φ₂).1
      (hcomp_dich φ₂).2
  let h₁ : E → (E →L[ℂ] ℂ) := fun p ↦ TauCeti.wirtingerDeriv g₁ p
  let h₂ : E → (E →L[ℂ] ℂ) := fun p ↦ TauCeti.wirtingerDeriv (fun z ↦ φ₂ (f z)) p
  have hh₁_p₁ : h₁ p₁ ≠ 0 := by
    intro h0
    have hfR₁ : DifferentiableAt ℝ f p₁ :=
      (hf.contDiffAt (hD.mem_nhds hp₁)).differentiableAt one_ne_zero
    have hcw0 : TauCeti.conjWirtingerDeriv (fun z ↦ φ₁ (f z)) p₁ = 0 :=
      (wirtingerDeriv_conj_comp_eq_zero_iff _ p₁).mp h0
    rw [conjWirtingerDeriv_clm_comp φ₁ hfR₁] at hcw0
    exact hφ₁_ne (DFunLike.congr_fun hcw0 v₁)
  have hh₂_p₂ : h₂ p₂ ≠ 0 := by
    intro h0
    have hfR₂ : DifferentiableAt ℝ f p₂ :=
      (hf.contDiffAt (hD.mem_nhds hp₂)).differentiableAt one_ne_zero
    have hw0 : TauCeti.wirtingerDeriv (fun z ↦ φ₂ (f z)) p₂ = 0 := h0
    rw [wirtingerDeriv_clm_comp φ₂ hfR₂] at hw0
    exact hφ₂_ne (DFunLike.congr_fun hw0 v₂)
  set V₂ : Set E := {p ∈ D | h₂ p ≠ 0}
  have hV₂_open : IsOpen V₂ := hh₂_cont.isOpen_inter_preimage hD isOpen_compl_singleton
  have hnot_zero : ¬ Set.EqOn h₁ 0 V₂ := fun hzero ↦
    hh₁_p₁ (Complex.eqOn_zero_of_continuousOn_of_differentiableOn_ne_zero hD hconn hh₁_cont
      hh₁_holo hV₂_open ⟨p₂, hp₂, hh₂_p₂⟩ (fun _ hz ↦ hz.1) hzero hp₁)
  obtain ⟨q, hqV₂, hq_h₁⟩ : ∃ q ∈ V₂, h₁ q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot_zero hall
  have hfRq : DifferentiableAt ℝ f q :=
    (hf.contDiffAt (hD.mem_nhds hqV₂.1)).differentiableAt one_ne_zero
  have hq_w : TauCeti.wirtingerDeriv f q ≠ 0 := by
    intro h0
    exact hqV₂.2 (by simp [h₂, wirtingerDeriv_clm_comp φ₂ hfRq, h0])
  have hq_cw : TauCeti.conjWirtingerDeriv f q ≠ 0 := by
    intro h0
    apply hq_h₁
    change TauCeti.wirtingerDeriv g₁ q = 0
    rw [wirtingerDeriv_conj_comp_eq_zero_iff, conjWirtingerDeriv_clm_comp φ₁ hfRq, h0]
    simp
  exact (hdich q hqV₂.1).elim hq_w hq_cw

/-- **Vector-valued `C¹` Radó–Wirtinger dichotomy**: on a preconnected open subset `D` of a
finite-dimensional complex normed space `E`, if `f : E → F` into a complex normed space `F` is
`C¹` over `ℝ` and at each `p ∈ D` either `∂f(p) = 0` or `∂̄f(p) = 0`, then `f` is either
holomorphic on `D` (`DifferentiableOn ℂ f D`) or antiholomorphic on `D`
(`IsAntiholomorphicOn f D`). -/
theorem differentiableOn_or_isAntiholomorphicOn_of_contDiffOn
    {D : Set E} (hD : IsOpen D) (hconn : IsPreconnected D) {f : E → F}
    (hf : ContDiffOn ℝ 1 f D)
    (hdich : ∀ p ∈ D, TauCeti.wirtingerDeriv f p = 0 ∨ TauCeti.conjWirtingerDeriv f p = 0) :
    DifferentiableOn ℂ f D ∨ IsAntiholomorphicOn f D := by
  rcases conjWirtingerDeriv_or_wirtingerDeriv_eq_zero_of_contDiffOn hD hconn hf hdich with
    hcw | hw
  · left
    intro p hp
    have hfR : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hfR).mpr
      (hcw p hp)).differentiableWithinAt
  · right
    rw [isAntiholomorphicOn_iff_wirtingerDeriv_eq_zero hD]
    exact fun p hp ↦
      ⟨(hf.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero, hw p hp⟩

/-- Identity principle for antiholomorphic `C¹` maps: if `D ⊆ E` is open and preconnected,
`f : E → F` is `C¹` on `D` with `∂f = 0` everywhere on `D`, and `∂̄f = 0` on a nonempty open
subset `V ⊆ D`, then `∂̄f = 0` everywhere on `D`. -/
theorem conjWirtingerDeriv_eq_zero_of_wirtingerDeriv_eq_zero_of_isOpen
    {D V : Set E} (hD : IsOpen D) (hconn : IsPreconnected D) {f : E → F}
    (hf : ContDiffOn ℝ 1 f D) (hw : ∀ p ∈ D, TauCeti.wirtingerDeriv f p = 0)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVD : V ⊆ D)
    (hcwV : ∀ p ∈ V, TauCeti.conjWirtingerDeriv f p = 0) :
    ∀ p ∈ D, TauCeti.conjWirtingerDeriv f p = 0 := by
  intro p₀ hp₀
  by_contra hne
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, TauCeti.conjWirtingerDeriv f p₀ v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ContinuousLinearMap.ext hall)
  obtain ⟨φ, _, hφ_eq⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hv₀)
  have hφ_ne : φ (TauCeti.conjWirtingerDeriv f p₀ v₀) ≠ 0 := by
    rw [hφ_eq]
    exact ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv₀)
  let g : E → ℂ := conj ∘ fun z ↦ φ (f z)
  have hg_smooth : ContDiffOn ℝ 1 g D :=
    conjCLE.contDiff.comp_contDiffOn ((φ.restrictScalars ℝ).contDiff.comp_contDiffOn hf)
  have hg_dich : ∀ p ∈ D,
      TauCeti.wirtingerDeriv g p = 0 ∨ TauCeti.conjWirtingerDeriv g p = 0 := by
    intro p hp
    right
    have hfR : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
    rw [conjWirtingerDeriv_conj_comp_eq_zero_iff, wirtingerDeriv_clm_comp φ hfR, hw p hp]
    simp
  obtain ⟨hh_cont, hh_holo⟩ :=
    continuousOn_and_differentiableOn_ne_zero_wirtingerDeriv hD hg_smooth hg_dich
  have hzero_V : Set.EqOn (fun p ↦ TauCeti.wirtingerDeriv g p) 0 V := by
    intro p hp
    have hfR : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hD.mem_nhds (hVD hp))).differentiableAt one_ne_zero
    exact (wirtingerDeriv_conj_comp_eq_zero_iff _ p).mpr
      (by simp [conjWirtingerDeriv_clm_comp φ hfR, hcwV p hp])
  have hzero_D := Complex.eqOn_zero_of_continuousOn_of_differentiableOn_ne_zero hD hconn hh_cont
    hh_holo hV hVne hVD hzero_V hp₀
  have hfR₀ : DifferentiableAt ℝ f p₀ :=
    (hf.contDiffAt (hD.mem_nhds hp₀)).differentiableAt one_ne_zero
  have hcw₀ : TauCeti.conjWirtingerDeriv (fun z ↦ φ (f z)) p₀ = 0 :=
    (wirtingerDeriv_conj_comp_eq_zero_iff _ p₀).mp hzero_D
  rw [conjWirtingerDeriv_clm_comp φ hfR₀] at hcw₀
  exact hφ_ne (DFunLike.congr_fun hcw₀ v₀)

end NormedSpace

/-- **Vector-valued `C¹` Wirtinger dichotomy on coordinate domains** (Jacobian-matrix form):
if `D ⊆ (Fin n → ℂ)` is open and preconnected, `f : (Fin n → ℂ) → (Fin m → ℂ)` is `C¹` on
`D`, and at every `p ∈ D` either `holomorphicJacobianMatrix f p = 0` or
`antiholomorphicJacobianMatrix f p = 0`, then `f` is either holomorphic or antiholomorphic on
`D`. -/
theorem differentiableOn_or_isAntiholomorphicOn_of_jacobianMatrix_eq_zero
    {n m : ℕ} {D : Set (Fin n → ℂ)} (hD : IsOpen D) (hconn : IsPreconnected D)
    {f : (Fin n → ℂ) → (Fin m → ℂ)} (hf : ContDiffOn ℝ 1 f D)
    (hdich : ∀ p ∈ D,
      holomorphicJacobianMatrix f p = 0 ∨ antiholomorphicJacobianMatrix f p = 0) :
    DifferentiableOn ℂ f D ∨ IsAntiholomorphicOn f D := by
  refine differentiableOn_or_isAntiholomorphicOn_of_contDiffOn hD hconn hf fun p hp ↦ ?_
  have hfR : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hD.mem_nhds hp)).differentiableAt one_ne_zero
  exact (hdich p hp).imp
    (holomorphicJacobianMatrix_eq_zero_iff_wirtingerDeriv_eq_zero hfR).mp
    (antiholomorphicJacobianMatrix_eq_zero_iff_conjWirtingerDeriv_eq_zero hfR).mp

/-- **Vector-valued `C¹` Wirtinger dichotomy on coordinate domains** (Fréchet-derivative form):
if `D ⊆ (Fin n → ℂ)` is open and preconnected, `f : (Fin n → ℂ) → (Fin m → ℂ)` is `C¹` on
`D`, and at every `p ∈ D` the real Fréchet derivative `fderiv ℝ f p` is either `ℂ`-linear or
conjugate-`ℂ`-linear, then `f` is either holomorphic or antiholomorphic on `D`. -/
theorem differentiableOn_or_isAntiholomorphicOn_of_fderiv_linear_or_antilinear
    {n m : ℕ} {D : Set (Fin n → ℂ)} (hD : IsOpen D) (hconn : IsPreconnected D)
    {f : (Fin n → ℂ) → (Fin m → ℂ)} (hf : ContDiffOn ℝ 1 f D)
    (hdich : ∀ p ∈ D,
      (∀ (c : ℂ) (v : Fin n → ℂ), fderiv ℝ f p (c • v) = c • fderiv ℝ f p v) ∨
        (∀ (c : ℂ) (v : Fin n → ℂ), fderiv ℝ f p (c • v) = conj c • fderiv ℝ f p v)) :
    DifferentiableOn ℂ f D ∨ IsAntiholomorphicOn f D := by
  refine differentiableOn_or_isAntiholomorphicOn_of_contDiffOn hD hconn hf fun p hp ↦ ?_
  exact ((hdich p hp).imp
    (conjWirtingerDeriv_eq_zero_iff_fderiv_smul f p).mpr
    (wirtingerDeriv_eq_zero_iff_fderiv_conj_smul f p).mpr).symm

end VectorDichotomy

end Papers.arxiv_2509_05480
