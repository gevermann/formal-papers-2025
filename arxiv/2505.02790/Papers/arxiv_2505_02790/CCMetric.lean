module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02790.CurveCalculus

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Carnot–Carathéodory Length Splitting and Extended Metric Spaces

This module establishes the metric and length-calculus properties of `c11EDist` and `c0EDist` for
`arXiv:2505.02790` under standard Lean axioms:

1. Distance-length bounds (`c11EDist_le_c11Length`, `c0EDist_le_c0Length`) and characterization
   and uniqueness of the pointwise minimal-norm horizontal control `minNormControlAt`.
2. Constant, subinterval, splitting, concatenation, and reversal lemmas for `c11Length` and
   `c0Length` and their admissibility predicates.
3. `PseudoEMetricSpace` wrappers `WithC11CC` and `WithC0CC`, diameter identifications
   (`c11Diam_eq_ediam`, `c0Diam_eq_ediam`), and `diam(B(q, r)) ≤ 2 r` bounds.

## Main declarations

- `Papers.arxiv_2505_02790.minNormControlAt_spec`,
  `Papers.arxiv_2505_02790.eq_minNormControlAt_of_norm_le`.
- `Papers.arxiv_2505_02790.c11Length_curveConcat`,
  `Papers.arxiv_2505_02790.c11Length_curveReverse`,
  `Papers.arxiv_2505_02790.c0Length_curveConcat`,
  `Papers.arxiv_2505_02790.c0Length_curveReverse`.
- `Papers.arxiv_2505_02790.WithC11CC`, `Papers.arxiv_2505_02790.WithC0CC`,
  `Papers.arxiv_2505_02790.c11Diam_c11Ball_le`, `Papers.arxiv_2505_02790.c0Diam_c0Ball_le`.
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Module Set TauCeti
open TauCeti.Manifold
open scoped ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace Papers.arxiv_2505_02790

/-! ### 1. Distance-Length Bounds and Minimal-Norm Control API -/

section DistanceAndControlAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The `C^{1,1}` Carnot–Carathéodory distance is bounded above by the length of any
`C^{1,1}`-admissible curve joining `p` and `q`. -/
theorem c11EDist_le_c11Length {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} {γ : ℝ → M} {a b : ℝ} {p q : M}
    (h : IsC11AdmissibleCurveJoining I Δ γ a b p q) :
    c11EDist I Δ g p q ≤ c11Length I Δ g γ a b := by
  rw [c11EDist_def]
  exact iInf_le_of_le a <| iInf_le_of_le b <| iInf_le_of_le γ <| iInf_le _ h

/-- A lower bound on the length of all `C^{1,1}`-admissible curves joining `p` and `q` is a lower
bound on `c11EDist I Δ g p q`. -/
theorem le_c11EDist_of_forall_le {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} {p q : M} {r : ℝ≥0∞}
    (h : ∀ a b γ, IsC11AdmissibleCurveJoining I Δ γ a b p q → r ≤ c11Length I Δ g γ a b) :
    r ≤ c11EDist I Δ g p q := by
  rw [c11EDist_def]
  exact le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun γ ↦ le_iInf (h a b γ)

/-- The `C^0` Carnot–Carathéodory distance is bounded above by the length of any `C^0`-admissible
curve joining `p` and `q`. -/
theorem c0EDist_le_c0Length {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ : ℝ → M} {a b : ℝ} {p q : M}
    (h : IsC0AdmissibleCurveJoining I X γ a b p q) :
    c0EDist I X p q ≤ c0Length I X γ a b := by
  rw [c0EDist_def]
  exact iInf_le_of_le a <| iInf_le_of_le b <| iInf_le_of_le γ <| iInf_le _ h

/-- A lower bound on the length of all `C^0`-admissible curves joining `p` and `q` is a lower bound
on `c0EDist I X p q`. -/
theorem le_c0EDist_of_forall_le {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {p q : M} {r : ℝ≥0∞}
    (h : ∀ a b γ, IsC0AdmissibleCurveJoining I X γ a b p q → r ≤ c0Length I X γ a b) :
    r ≤ c0EDist I X p q := by
  rw [c0EDist_def]
  exact le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun γ ↦ le_iInf (h a b γ)

/-- Pointwise specification of `minNormControlAt`: when `v ∈ c0Dist I X p`,
`minNormControlAt I X p v` realizes `v` and has minimal Euclidean norm among all controls realizing
`v`. -/
theorem minNormControlAt_spec {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p)
    {p : M} {v : TangentSpace I p} (hv : v ∈ c0Dist I X p) :
    controlEval I X p (minNormControlAt I X p v) = v ∧
      ∀ u : EuclideanSpace ℝ (Fin m), controlEval I X p u = v →
        ‖minNormControlAt I X p v‖ ≤ ‖u‖ := by
  let A := controlEval I X p
  let K := LinearMap.ker A
  let u₁ : EuclideanSpace ℝ (Fin m) :=
    (range_controlEval X p ▸ hv : v ∈ LinearMap.range A).choose
  have hu₁ : A u₁ = v := (range_controlEval X p ▸ hv : v ∈ LinearMap.range A).choose_spec
  have hdef : minNormControlAt I X p v = Kᗮ.starProjection u₁ := minNormControlAt_of_mem X hv
  have hker : A (K.starProjection u₁) = 0 :=
    LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K u₁)
  have heval : A (minNormControlAt I X p v) = v := by
    rw [hdef]
    have hadd := congrArg A (Submodule.starProjection_add_starProjection_orthogonal (K := K) u₁)
    rw [map_add, hker, zero_add] at hadd
    exact hadd.trans hu₁
  refine ⟨heval, fun u hu ↦ ?_⟩
  have hdiff_ker : u - minNormControlAt I X p v ∈ K := by
    rw [LinearMap.mem_ker, map_sub, hu, heval, sub_self]
  have horth : minNormControlAt I X p v ∈ Kᗮ := hdef ▸ Submodule.starProjection_apply_mem Kᗮ u₁
  have hinner : inner ℝ (minNormControlAt I X p v) (u - minNormControlAt I X p v) = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal hdiff_ker horth
  have hpyth : ‖u‖ ^ 2 = ‖minNormControlAt I X p v‖ ^ 2 + ‖u - minNormControlAt I X p v‖ ^ 2 := by
    conv_lhs => rw [show u = minNormControlAt I X p v + (u - minNormControlAt I X p v) by abel]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real hinner
  nlinarith [sq_nonneg ‖u - minNormControlAt I X p v‖,
    norm_nonneg (minNormControlAt I X p v), norm_nonneg u]

/-- Uniqueness of the minimal-norm horizontal control realizing `v`. -/
theorem eq_minNormControlAt_of_norm_le {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p)
    {p : M} {v : TangentSpace I p} {u : EuclideanSpace ℝ (Fin m)}
    (hu : controlEval I X p u = v) (hle : ‖u‖ ≤ ‖minNormControlAt I X p v‖) :
    u = minNormControlAt I X p v := by
  have hv : v ∈ c0Dist I X p := by rw [← range_controlEval X p]; exact ⟨u, hu⟩
  let K := LinearMap.ker (controlEval I X p)
  have hspec := minNormControlAt_spec X hv
  have hdiff_ker : u - minNormControlAt I X p v ∈ K := by
    rw [LinearMap.mem_ker, map_sub, hu, hspec.1, sub_self]
  have horth : minNormControlAt I X p v ∈ Kᗮ :=
    minNormControlAt_of_mem X hv ▸ Submodule.starProjection_apply_mem Kᗮ _
  have hinner : inner ℝ (minNormControlAt I X p v) (u - minNormControlAt I X p v) = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal hdiff_ker horth
  have hpyth : ‖u‖ ^ 2 = ‖minNormControlAt I X p v‖ ^ 2 + ‖u - minNormControlAt I X p v‖ ^ 2 := by
    conv_lhs => rw [show u = minNormControlAt I X p v + (u - minNormControlAt I X p v) by abel]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real hinner
  have hnorm_eq : ‖u‖ = ‖minNormControlAt I X p v‖ := le_antisymm hle (hspec.2 u hu)
  rw [hnorm_eq] at hpyth
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- The minimal-norm control realizing the zero tangent vector is `0`. -/
@[simp]
theorem minNormControlAt_zero {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p) (p : M) :
    minNormControlAt I X p 0 = 0 :=
  (eq_minNormControlAt_of_norm_le X (map_zero _) (by simp)).symm

/-- Negating the target tangent vector negates the minimal-norm control. -/
theorem minNormControlAt_neg {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p)
    (p : M) (v : TangentSpace I p) :
    minNormControlAt I X p (-v) = -minNormControlAt I X p v := by
  by_cases hv : v ∈ c0Dist I X p
  · have hnv : -v ∈ c0Dist I X p := Submodule.neg_mem _ hv
    have hspec := minNormControlAt_spec X hv
    have hspec_neg := minNormControlAt_spec X hnv
    have hle : ‖-minNormControlAt I X p v‖ ≤ ‖minNormControlAt I X p (-v)‖ := by
      rw [norm_neg]
      calc ‖minNormControlAt I X p v‖
          ≤ ‖-minNormControlAt I X p (-v)‖ :=
            hspec.2 _ (by rw [map_neg, hspec_neg.1, neg_neg])
        _ = ‖minNormControlAt I X p (-v)‖ := norm_neg _
    exact (eq_minNormControlAt_of_norm_le X (by rw [map_neg, hspec.1]) hle).symm
  · have hnv : -v ∉ c0Dist I X p := fun h ↦ hv (by simpa using Submodule.neg_mem _ h)
    rw [minNormControlAt_of_not_mem X hv, minNormControlAt_of_not_mem X hnv, neg_zero]

/-- Negating a tangent vector preserves its extended sub-Riemannian norm. -/
theorem subRiemENorm_neg {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} (p : M) (v : TangentSpace I p) :
    subRiemENorm Δ g p (-v) = subRiemENorm Δ g p v := by
  classical
  by_cases hv : v ∈ Δ p
  · have hnv : -v ∈ Δ p := Submodule.neg_mem _ hv
    rw [subRiemENorm_of_mem hv, subRiemENorm_of_mem hnv, subRiemNorm_apply, subRiemNorm_apply]
    have hneg : (⟨-v, hnv⟩ : Δ p) = -⟨v, hv⟩ := rfl
    rw [hneg, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  · have hnv : -v ∉ Δ p := fun h ↦ hv (by simpa using Submodule.neg_mem _ h)
    rw [subRiemENorm_def, subRiemENorm_def]
    simp [hv, hnv]

end DistanceAndControlAPI

/-! ### 2. Length Splitting, Concatenation, and Reversal -/

section LengthOperations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Constant curves are `C^{1,1}`-admissible. -/
theorem isC11AdmissibleCurveOn_const (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (p : M) {a b : ℝ} (hab : a ≤ b) :
    IsC11AdmissibleCurveOn I Δ (fun _ ↦ p) a b where
  absCont := isAbsContCurveOn_const p hab
  ae_horizontal := Filter.Eventually.of_forall fun _ ↦
    ⟨mdifferentiableAt_const, by rw [curveVelocity_const (I := I) p]; exact Submodule.zero_mem _⟩

/-- Constant curves have zero `C^{1,1}` length. -/
theorem c11Length_const (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p : M) (a b : ℝ) :
    c11Length I Δ g (fun _ ↦ p) a b = 0 := by
  rw [c11Length_def]
  simp_rw [curveVelocity_const (I := I) p, subRiemENorm_zero]
  simp

/-- Constant curves are `C^0`-admissible. -/
theorem isC0AdmissibleCurveOn_const {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p)
    (p : M) {a b : ℝ} (hab : a ≤ b) :
    IsC0AdmissibleCurveOn I X (fun _ ↦ p) a b where
  absCont := isAbsContCurveOn_const p hab
  exists_control := ⟨fun _ ↦ 0, measurable_const, Filter.Eventually.of_forall fun _ ↦
    ⟨mdifferentiableAt_const, by rw [curveVelocity_const (I := I) p, map_zero]⟩⟩

/-- Constant curves have zero `C^0` length. -/
theorem c0Length_const {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p) (p : M) (a b : ℝ) :
    c0Length I X (fun _ ↦ p) a b = 0 := by
  rw [c0Length_def]
  simp [c0MinControl_def, curveVelocity_const (I := I) p]

/-- Restricting a `C^{1,1}`-admissible curve to a subinterval preserves admissibility. -/
theorem IsC11AdmissibleCurveOn.mono {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {γ : ℝ → M} {a b c d : ℝ} (hγ : IsC11AdmissibleCurveOn I Δ γ a b)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    IsC11AdmissibleCurveOn I Δ γ c d :=
  ⟨hγ.absCont.mono hcd hsub, ae_restrict_of_ae_restrict_of_subset hsub hγ.ae_horizontal⟩

/-- Restricting a `C^0`-admissible curve to a subinterval preserves admissibility. -/
theorem IsC0AdmissibleCurveOn.mono {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ : ℝ → M} {a b c d : ℝ} (hγ : IsC0AdmissibleCurveOn I X γ a b)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    IsC0AdmissibleCurveOn I X γ c d := by
  obtain ⟨h, hmeas, hae⟩ := hγ.exists_control
  exact ⟨hγ.absCont.mono hcd hsub, h, hmeas, ae_restrict_of_ae_restrict_of_subset hsub hae⟩

/-- Splitting a Lebesgue integral over `Icc a b` at `t ∈ Icc a b`. -/
private theorem setLIntegral_Icc_split (f : ℝ → ℝ≥0∞) {a b t : ℝ} (ht : t ∈ Icc a b) :
    ∫⁻ x in Icc a b, f x = (∫⁻ x in Icc a t, f x) + ∫⁻ x in Icc t b, f x := by
  rw [← Icc_union_Icc_eq_Icc ht.1 ht.2]
  have hdisj : AEDisjoint volume (Icc a t) (Icc t b) := by
    have hinter : Icc a t ∩ Icc t b = {t} := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1.2 h2.1,
        fun h ↦ by subst h; exact ⟨⟨ht.1, le_rfl⟩, ⟨le_rfl, ht.2⟩⟩⟩
    rw [AEDisjoint, hinter, Real.volume_singleton]
  rw [Measure.restrict_union₀ hdisj measurableSet_Icc.nullMeasurableSet, lintegral_add_measure]

/-- Splitting `c11Length` at an interior point `t ∈ Icc a b`. -/
theorem c11Length_split {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} {γ : ℝ → M} {a b t : ℝ} (ht : t ∈ Icc a b) :
    c11Length I Δ g γ a b = c11Length I Δ g γ a t + c11Length I Δ g γ t b := by
  rw [c11Length_def, c11Length_def, c11Length_def]
  exact setLIntegral_Icc_split _ ht

/-- Splitting `c0Length` at an interior point `t ∈ Icc a b`. -/
theorem c0Length_split {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ : ℝ → M} {a b t : ℝ} (ht : t ∈ Icc a b) :
    c0Length I X γ a b = c0Length I X γ a t + c0Length I X γ t b := by
  rw [c0Length_def, c0Length_def, c0Length_def]
  exact setLIntegral_Icc_split _ ht

/-- Helper for `setLIntegral` over shifted intervals `Ioo 0 (b - a)` vs `Icc a b`. -/
private theorem setLIntegral_Ioo_shift_left (f : ℝ → ℝ≥0∞) {a b : ℝ} :
    ∫⁻ t in Ioo 0 (b - a), f (a + t) = ∫⁻ s in Icc a b, f s := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a))]
  have hmp : MeasurePreserving (fun t : ℝ ↦ a + t) volume volume := measurePreserving_add_left _ a
  have hpre : (fun t : ℝ ↦ a + t) ⁻¹' Ioo a b = Ioo 0 (b - a) := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre]
  exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft a) f (Ioo a b)

/-- Helper for `setLIntegral` over right-shifted intervals `Ioo L₁ (L₁ + (b - a))` vs `Icc a b`. -/
private theorem setLIntegral_Ioo_shift_right (f : ℝ → ℝ≥0∞) (L₁ : ℝ) {a b : ℝ} :
    ∫⁻ t in Ioo L₁ (L₁ + (b - a)), f (a + (t - L₁)) = ∫⁻ s in Icc a b, f s := by
  have hEq : (fun t ↦ f (a + (t - L₁))) = (fun t ↦ f ((a - L₁) + t)) := by funext t; congr 1; ring
  rw [hEq, ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := a))]
  have hmp : MeasurePreserving (fun t : ℝ ↦ (a - L₁) + t) volume volume :=
    measurePreserving_add_left _ (a - L₁)
  have hpre : (fun t : ℝ ↦ (a - L₁) + t) ⁻¹' Ioo a b = Ioo L₁ (L₁ + (b - a)) := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre]
  exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft (a - L₁)) f (Ioo a b)

/-- Helper for `setLIntegral` under reflection `t ↦ a + b - t` on `Icc a b`. -/
private theorem setLIntegral_Icc_reflect (f : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ t in Icc a b, f (a + b - t) = ∫⁻ s in Icc a b, f s := by
  have hmp := volume_measurePreserving_sub_left (a + b)
  have hpre : (fun t : ℝ ↦ a + b - t) ⁻¹' Icc a b = Icc a b := by
    ext t
    simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  conv_lhs => rw [← hpre]
  exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subLeft (a + b)) f (Icc a b)

/-- Concatenation of two `C^{1,1}`-admissible curves is `C^{1,1}`-admissible. -/
theorem IsC11AdmissibleCurveOn.concat {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsC11AdmissibleCurveOn I Δ γ₁ a₁ b₁) (h₂ : IsC11AdmissibleCurveOn I Δ γ₂ a₂ b₂)
    (hjoin : γ₁ b₁ = γ₂ a₂) :
    IsC11AdmissibleCurveOn I Δ (curveConcat γ₁ a₁ b₁ γ₂ a₂) 0 ((b₁ - a₁) + (b₂ - a₂)) := by
  refine ⟨h₁.absCont.concat h₂.absCont hjoin, ?_⟩
  rw [← Icc_union_Icc_eq_Icc (sub_nonneg.mpr h₁.absCont.le) (by linarith [h₂.absCont.le]),
    ae_restrict_union_iff, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_shift_left h₁.ae_horizontal] with t ht h1
    obtain ⟨hmd, hvel⟩ := curveConcat_mdiff_velocity_left I (γ₂ := γ₂) (a₂ := a₂) ht.2 h1.1
    exact ⟨hmd, by rw [curveConcat_of_le ht.2.le]; simpa [hvel] using h1.2⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_shift_right (L₁ := b₁ - a₁) h₂.ae_horizontal] with t ht h2
    obtain ⟨hmd, hvel⟩ := curveConcat_mdiff_velocity_right I (γ₁ := γ₁) ht.1 h2.1
    exact ⟨hmd, by rw [curveConcat_of_gt ht.1]; simpa [hvel] using h2.2⟩

/-- Exact additivity of `c11Length` under `curveConcat` for `C^{1,1}`-admissible curves. -/
theorem c11Length_curveConcat {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsC11AdmissibleCurveOn I Δ γ₁ a₁ b₁) (h₂ : IsC11AdmissibleCurveOn I Δ γ₂ a₂ b₂) :
    c11Length I Δ g (curveConcat γ₁ a₁ b₁ γ₂ a₂) 0 ((b₁ - a₁) + (b₂ - a₂)) =
      c11Length I Δ g γ₁ a₁ b₁ + c11Length I Δ g γ₂ a₂ b₂ := by
  rw [c11Length_split (t := b₁ - a₁) ⟨sub_nonneg.mpr h₁.absCont.le, by linarith [h₂.absCont.le]⟩,
    c11Length_def, c11Length_def, c11Length_def, c11Length_def]
  congr 1
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ← setLIntegral_Ioo_shift_left (a := a₁) (b := b₁)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_shift_left h₁.ae_horizontal] with t ht h1
    have hvel := (curveConcat_mdiff_velocity_left I (γ₂ := γ₂) (a₂ := a₂) ht.2 h1.1).2
    rw [curveConcat_of_le ht.2.le]; simp [hvel]
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ← setLIntegral_Ioo_shift_right (L₁ := b₁ - a₁) (a := a₂) (b := b₂)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_shift_right (L₁ := b₁ - a₁) h₂.ae_horizontal] with t ht h2
    have hvel := (curveConcat_mdiff_velocity_right I (γ₁ := γ₁) ht.1 h2.1).2
    rw [curveConcat_of_gt ht.1]; simp [hvel]

/-- Concatenation of two `C^0`-admissible curves is `C^0`-admissible. -/
theorem IsC0AdmissibleCurveOn.concat {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsC0AdmissibleCurveOn I X γ₁ a₁ b₁) (h₂ : IsC0AdmissibleCurveOn I X γ₂ a₂ b₂)
    (hjoin : γ₁ b₁ = γ₂ a₂) :
    IsC0AdmissibleCurveOn I X (curveConcat γ₁ a₁ b₁ γ₂ a₂) 0 ((b₁ - a₁) + (b₂ - a₂)) := by
  obtain ⟨u₁, hu₁_meas, hu₁_ae⟩ := h₁.exists_control
  obtain ⟨u₂, hu₂_meas, hu₂_ae⟩ := h₂.exists_control
  refine ⟨h₁.absCont.concat h₂.absCont hjoin,
    fun t ↦ if t ≤ b₁ - a₁ then u₁ (a₁ + t) else u₂ (a₂ + (t - (b₁ - a₁))),
    Measurable.ite measurableSet_Iic
      (hu₁_meas.comp (measurable_const.add measurable_id))
      (hu₂_meas.comp (measurable_const.add (measurable_id.sub measurable_const))), ?_⟩
  rw [← Icc_union_Icc_eq_Icc (sub_nonneg.mpr h₁.absCont.le) (by linarith [h₂.absCont.le]),
    ae_restrict_union_iff, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_shift_left hu₁_ae] with t ht h1
    obtain ⟨hmd, hvel⟩ := curveConcat_mdiff_velocity_left I (γ₂ := γ₂) (a₂ := a₂) ht.2 h1.1
    refine ⟨hmd, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ht.2.le).elim), curveConcat_of_le ht.2.le]
    simpa [hvel] using h1.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_shift_right (L₁ := b₁ - a₁) hu₂_ae] with t ht h2
    obtain ⟨hmd, hvel⟩ := curveConcat_mdiff_velocity_right I (γ₁ := γ₁) ht.1 h2.1
    refine ⟨hmd, ?_⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt ht.1 h).elim), curveConcat_of_gt ht.1]
    simpa [hvel] using h2.2

/-- Exact additivity of `c0Length` under `curveConcat` for `C^0`-admissible curves. -/
theorem c0Length_curveConcat {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ₁ γ₂ : ℝ → M} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsC0AdmissibleCurveOn I X γ₁ a₁ b₁) (h₂ : IsC0AdmissibleCurveOn I X γ₂ a₂ b₂) :
    c0Length I X (curveConcat γ₁ a₁ b₁ γ₂ a₂) 0 ((b₁ - a₁) + (b₂ - a₂)) =
      c0Length I X γ₁ a₁ b₁ + c0Length I X γ₂ a₂ b₂ := by
  obtain ⟨_, _, hu₁_ae⟩ := h₁.exists_control
  obtain ⟨_, _, hu₂_ae⟩ := h₂.exists_control
  rw [c0Length_split (t := b₁ - a₁) ⟨sub_nonneg.mpr h₁.absCont.le, by linarith [h₂.absCont.le]⟩,
    c0Length_def, c0Length_def, c0Length_def, c0Length_def]
  congr 1
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ← setLIntegral_Ioo_shift_left (a := a₁) (b := b₁)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_shift_left hu₁_ae] with t ht h1
    have hvel := (curveConcat_mdiff_velocity_left I (γ₂ := γ₂) (a₂ := a₂) ht.2 h1.1).2
    rw [c0MinControl_def, c0MinControl_def, curveConcat_of_le ht.2.le]; simp [hvel]
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ← setLIntegral_Ioo_shift_right (L₁ := b₁ - a₁) (a := a₂) (b := b₂)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_shift_right (L₁ := b₁ - a₁) hu₂_ae] with t ht h2
    have hvel := (curveConcat_mdiff_velocity_right I (γ₁ := γ₁) ht.1 h2.1).2
    rw [c0MinControl_def, c0MinControl_def, curveConcat_of_gt ht.1]; simp [hvel]

/-- Reversal of a `C^{1,1}`-admissible curve is `C^{1,1}`-admissible. -/
theorem IsC11AdmissibleCurveOn.reverse {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {γ : ℝ → M} {a b : ℝ} (hγ : IsC11AdmissibleCurveOn I Δ γ a b) :
    IsC11AdmissibleCurveOn I Δ (curveReverse γ a b) a b := by
  refine ⟨hγ.absCont.reverse, ?_⟩
  filter_upwards [ae_reflect_Icc hγ.ae_horizontal] with t ht
  obtain ⟨hmd, hvel⟩ := curveReverse_mdiff_velocity I ht.1
  exact ⟨hmd, by rw [hvel, curveReverse_apply]; exact Submodule.neg_mem _ ht.2⟩

/-- `c11Length` is invariant under curve reversal. -/
theorem c11Length_curveReverse {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsC11AdmissibleCurveOn I Δ γ a b) :
    c11Length I Δ g (curveReverse γ a b) a b = c11Length I Δ g γ a b := by
  rw [c11Length_def, c11Length_def,
    ← setLIntegral_Icc_reflect (fun s ↦ subRiemENorm Δ g (γ s) (curveVelocity I γ s)) a b]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_reflect_Icc hγ.ae_horizontal] with t ht
  rw [curveReverse_apply, (curveReverse_mdiff_velocity I ht.1).2, subRiemENorm_neg]

/-- Reversal of a `C^0`-admissible curve is `C^0`-admissible. -/
theorem IsC0AdmissibleCurveOn.reverse {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ : ℝ → M} {a b : ℝ} (hγ : IsC0AdmissibleCurveOn I X γ a b) :
    IsC0AdmissibleCurveOn I X (curveReverse γ a b) a b := by
  obtain ⟨h, hmeas, hae⟩ := hγ.exists_control
  refine ⟨hγ.absCont.reverse, fun t ↦ -h (a + b - t),
    (hmeas.comp (measurable_const.sub measurable_id)).neg, ?_⟩
  filter_upwards [ae_reflect_Icc hae] with t ht
  obtain ⟨hmd, hvel⟩ := curveReverse_mdiff_velocity I ht.1
  exact ⟨hmd, by rw [hvel, curveReverse_apply, map_neg, ht.2]⟩

/-- `c0Length` is invariant under curve reversal. -/
theorem c0Length_curveReverse {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    {γ : ℝ → M} {a b : ℝ} (hγ : IsC0AdmissibleCurveOn I X γ a b) :
    c0Length I X (curveReverse γ a b) a b = c0Length I X γ a b := by
  obtain ⟨_, _, hae⟩ := hγ.exists_control
  rw [c0Length_def, c0Length_def,
    ← setLIntegral_Icc_reflect (fun s ↦ ‖c0MinControl I X γ s‖ₑ) a b]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_reflect_Icc hae] with t ht
  rw [c0MinControl_def, c0MinControl_def, curveReverse_apply,
    (curveReverse_mdiff_velocity I ht.1).2, minNormControlAt_neg, eNorm_neg]

end LengthOperations

/-! ### 3. `PseudoEMetricSpace` Structures & Diameter `≤ 2r` Bounds -/

section PseudoEMetricSpaces

/-- Type wrapper equipping `M` with the `C^{1,1}` Carnot–Carathéodory extended distance
`c11EDist I Δ g`. -/
@[ext]
structure WithC11CC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) where
  /-- Underlying point of `M`. -/
  ofCC : M

/-- Type wrapper equipping `M` with the `C^0` Carnot–Carathéodory extended distance
`c0EDist I X`. -/
@[ext]
structure WithC0CC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p) where
  /-- Underlying point of `M`. -/
  ofCC : M

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Canonical map `M → WithC11CC I M Δ g`. -/
def WithC11CC.toCC {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} (p : M) : WithC11CC I M Δ g := ⟨p⟩

@[simp, grind =]
theorem WithC11CC.ofCC_toCC {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} (p : M) :
    (WithC11CC.toCC (I := I) (Δ := Δ) (g := g) p).ofCC = p := by rfl

@[simp, grind =]
theorem WithC11CC.toCC_ofCC {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} (x : WithC11CC I M Δ g) :
    WithC11CC.toCC x.ofCC = x := by rfl

/-- `c11EDist` vanishes on the diagonal. -/
@[simp]
theorem c11EDist_self (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p : M) :
    c11EDist I Δ g p p = 0 := by
  refine le_antisymm ?_ bot_le
  calc c11EDist I Δ g p p
      ≤ c11Length I Δ g (fun _ ↦ p) 0 0 := c11EDist_le_c11Length
        (isC11AdmissibleCurveJoining_iff.mpr ⟨isC11AdmissibleCurveOn_const Δ p le_rfl, rfl, rfl⟩)
    _ = 0 := c11Length_const Δ g p 0 0

/-- Symmetry of `c11EDist`. -/
theorem c11EDist_comm (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p q : M) :
    c11EDist I Δ g p q = c11EDist I Δ g q p := by
  have hle : ∀ x y : M, c11EDist I Δ g x y ≤ c11EDist I Δ g y x := fun x y ↦
    le_c11EDist_of_forall_le fun a b γ h ↦ by
      obtain ⟨hγ, ha, hb⟩ := isC11AdmissibleCurveJoining_iff.mp h
      calc c11EDist I Δ g x y
          ≤ c11Length I Δ g (curveReverse γ a b) a b :=
            c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr
              ⟨hγ.reverse, by rw [curveReverse_left, hb], by rw [curveReverse_right, ha]⟩)
        _ = c11Length I Δ g γ a b := c11Length_curveReverse hγ
  exact le_antisymm (hle p q) (hle q p)

/-- Triangle inequality for `c11EDist`. -/
theorem c11EDist_triangle (Δ : (p : M) → Submodule ℝ (TangentSpace I p))
    (g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ) (p q r : M) :
    c11EDist I Δ g p r ≤ c11EDist I Δ g p q + c11EDist I Δ g q r := by
  rw [← tsub_le_iff_right]
  refine le_c11EDist_of_forall_le fun a₁ b₁ γ₁ h1 ↦ ?_
  obtain ⟨h₁, ha₁, hb₁⟩ := isC11AdmissibleCurveJoining_iff.mp h1
  rw [tsub_le_iff_right, ← tsub_le_iff_left]
  refine le_c11EDist_of_forall_le fun a₂ b₂ γ₂ h2 ↦ ?_
  obtain ⟨h₂, ha₂, hb₂⟩ := isC11AdmissibleCurveJoining_iff.mp h2
  rw [tsub_le_iff_left]
  have hjoin : γ₁ b₁ = γ₂ a₂ := hb₁.trans ha₂.symm
  calc c11EDist I Δ g p r
      ≤ c11Length I Δ g (curveConcat γ₁ a₁ b₁ γ₂ a₂) 0 ((b₁ - a₁) + (b₂ - a₂)) :=
        c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr
          ⟨h₁.concat h₂ hjoin, (curveConcat_zero h₁.absCont.le).trans ha₁,
            (curveConcat_end h₂.absCont.le hjoin).trans hb₂⟩)
    _ = c11Length I Δ g γ₁ a₁ b₁ + c11Length I Δ g γ₂ a₂ b₂ := c11Length_curveConcat h₁ h₂

/-- `PseudoEMetricSpace` structure on `WithC11CC I M Δ g`. -/
instance instPseudoEMetricSpaceWithC11CC {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} :
    PseudoEMetricSpace (WithC11CC I M Δ g) where
  edist x y := c11EDist I Δ g x.ofCC y.ofCC
  edist_self x := c11EDist_self Δ g x.ofCC
  edist_comm x y := c11EDist_comm Δ g x.ofCC y.ofCC
  edist_triangle x y z := c11EDist_triangle Δ g x.ofCC y.ofCC z.ofCC

/-- Identification of `c11Diam` with `Metric.ediam` on `WithC11CC`. -/
theorem c11Diam_eq_ediam {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} (S : Set M) :
    c11Diam I Δ g S = Metric.ediam ((WithC11CC.toCC (I := I) (Δ := Δ) (g := g)) '' S) := by
  refine le_antisymm ?_ ?_
  · rw [c11Diam_def]
    refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
    exact Metric.edist_le_ediam_of_mem
      (mem_image_of_mem (WithC11CC.toCC (I := I) (Δ := Δ) (g := g)) hx)
      (mem_image_of_mem (WithC11CC.toCC (I := I) (Δ := Δ) (g := g)) hy)
  · rw [Metric.ediam_le_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [c11Diam_def]
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-- Diameter upper bound `diam(B(q, r)) ≤ 2 r` for `C^{1,1}` Carnot–Carathéodory balls. -/
theorem c11Diam_c11Ball_le {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} (q : M) (r : ℝ) :
    c11Diam I Δ g (c11Ball I Δ g q r) ≤ 2 * ENNReal.ofReal r := by
  rw [c11Diam_def]
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
  rw [mem_c11Ball] at hx hy
  calc c11EDist I Δ g x y
      ≤ c11EDist I Δ g x q + c11EDist I Δ g q y := c11EDist_triangle Δ g x q y
    _ = c11EDist I Δ g q x + c11EDist I Δ g q y := by rw [c11EDist_comm Δ g x q]
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hx.le hy.le
    _ = 2 * ENNReal.ofReal r := (two_mul _).symm

/-- Canonical map `M → WithC0CC I M X`. -/
def WithC0CC.toCC {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p} (p : M) :
    WithC0CC I M X := ⟨p⟩

@[simp, grind =]
theorem WithC0CC.ofCC_toCC {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p} (p : M) :
    (WithC0CC.toCC (I := I) (X := X) p).ofCC = p := by rfl

@[simp, grind =]
theorem WithC0CC.toCC_ofCC {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    (x : WithC0CC I M X) : WithC0CC.toCC x.ofCC = x := by rfl

/-- `c0EDist` vanishes on the diagonal. -/
@[simp]
theorem c0EDist_self {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p) (p : M) :
    c0EDist I X p p = 0 := by
  refine le_antisymm ?_ bot_le
  calc c0EDist I X p p
      ≤ c0Length I X (fun _ ↦ p) 0 0 := c0EDist_le_c0Length
        (isC0AdmissibleCurveJoining_iff.mpr ⟨isC0AdmissibleCurveOn_const X p le_rfl, rfl, rfl⟩)
    _ = 0 := c0Length_const X p 0 0

/-- Symmetry of `c0EDist`. -/
theorem c0EDist_comm {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p) (p q : M) :
    c0EDist I X p q = c0EDist I X q p := by
  have hle : ∀ x y : M, c0EDist I X x y ≤ c0EDist I X y x := fun x y ↦
    le_c0EDist_of_forall_le fun a b γ h ↦ by
      obtain ⟨hγ, ha, hb⟩ := isC0AdmissibleCurveJoining_iff.mp h
      calc c0EDist I X x y
          ≤ c0Length I X (curveReverse γ a b) a b :=
            c0EDist_le_c0Length (isC0AdmissibleCurveJoining_iff.mpr
              ⟨hγ.reverse, by rw [curveReverse_left, hb], by rw [curveReverse_right, ha]⟩)
        _ = c0Length I X γ a b := c0Length_curveReverse hγ
  exact le_antisymm (hle p q) (hle q p)

/-- Triangle inequality for `c0EDist`. -/
theorem c0EDist_triangle {m : ℕ} (X : Fin m → (p : M) → TangentSpace I p) (p q r : M) :
    c0EDist I X p r ≤ c0EDist I X p q + c0EDist I X q r := by
  rw [← tsub_le_iff_right]
  refine le_c0EDist_of_forall_le fun a₁ b₁ γ₁ h1 ↦ ?_
  obtain ⟨h₁, ha₁, hb₁⟩ := isC0AdmissibleCurveJoining_iff.mp h1
  rw [tsub_le_iff_right, ← tsub_le_iff_left]
  refine le_c0EDist_of_forall_le fun a₂ b₂ γ₂ h2 ↦ ?_
  obtain ⟨h₂, ha₂, hb₂⟩ := isC0AdmissibleCurveJoining_iff.mp h2
  rw [tsub_le_iff_left]
  have hjoin : γ₁ b₁ = γ₂ a₂ := hb₁.trans ha₂.symm
  calc c0EDist I X p r
      ≤ c0Length I X (curveConcat γ₁ a₁ b₁ γ₂ a₂) 0 ((b₁ - a₁) + (b₂ - a₂)) :=
        c0EDist_le_c0Length (isC0AdmissibleCurveJoining_iff.mpr
          ⟨h₁.concat h₂ hjoin, (curveConcat_zero h₁.absCont.le).trans ha₁,
            (curveConcat_end h₂.absCont.le hjoin).trans hb₂⟩)
    _ = c0Length I X γ₁ a₁ b₁ + c0Length I X γ₂ a₂ b₂ := c0Length_curveConcat h₁ h₂

/-- `PseudoEMetricSpace` structure on `WithC0CC I M X`. -/
instance instPseudoEMetricSpaceWithC0CC {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p} :
    PseudoEMetricSpace (WithC0CC I M X) where
  edist x y := c0EDist I X x.ofCC y.ofCC
  edist_self x := c0EDist_self X x.ofCC
  edist_comm x y := c0EDist_comm X x.ofCC y.ofCC
  edist_triangle x y z := c0EDist_triangle X x.ofCC y.ofCC z.ofCC

/-- Identification of `c0Diam` with `Metric.ediam` on `WithC0CC`. -/
theorem c0Diam_eq_ediam {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p} (S : Set M) :
    c0Diam I X S = Metric.ediam ((WithC0CC.toCC (I := I) (X := X)) '' S) := by
  refine le_antisymm ?_ ?_
  · rw [c0Diam_def]
    refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
    exact Metric.edist_le_ediam_of_mem
      (mem_image_of_mem (WithC0CC.toCC (I := I) (X := X)) hx)
      (mem_image_of_mem (WithC0CC.toCC (I := I) (X := X)) hy)
  · rw [Metric.ediam_le_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [c0Diam_def]
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-- Diameter upper bound `diam(B(q, r)) ≤ 2 r` for `C^0` Carnot–Carathéodory balls. -/
theorem c0Diam_c0Ball_le {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p} (q : M) (r : ℝ) :
    c0Diam I X (c0Ball I X q r) ≤ 2 * ENNReal.ofReal r := by
  rw [c0Diam_def]
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
  rw [mem_c0Ball] at hx hy
  calc c0EDist I X x y
      ≤ c0EDist I X x q + c0EDist I X q y := c0EDist_triangle X x q y
    _ = c0EDist I X q x + c0EDist I X q y := by rw [c0EDist_comm X x q]
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hx.le hy.le
    _ = 2 * ENNReal.ofReal r := (two_mul _).symm

end PseudoEMetricSpaces

end Papers.arxiv_2505_02790
