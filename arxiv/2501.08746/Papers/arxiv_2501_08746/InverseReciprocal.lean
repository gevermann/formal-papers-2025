module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.CalculusHelpers
public import Papers.arxiv_2501_08746.DirichletColeHopf
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2501_08746.ReciprocalTransform

/-!
# Inverse Reciprocal Transformation `(P_3) → (P_2)` (`arXiv:2501.08746`, Section 2.1)

This module formalizes Theorem 2.8 (`\label{defu}`, `\label{defz}`, `main.tex:363-413`) of
`arXiv:2501.08746` under standard Lean axioms, deriving interior derivative and integral
regularity directly:

* **Canonical implicit inverse (`inverseReciprocalFieldU`)**: defined via IVT and strict
  monotonicity (`inverseReciprocalFieldU_mem_Icc`,
  `inverseReciprocalCoordZ_inverseReciprocalFieldU`, `inverseReciprocalFieldU_zero`,
  `inverseReciprocalFieldU_boundaryS`, `inverseReciprocalBoundaryS_pos`).
* **Theorem 2.8 (`theorem_2_8_reciprocal_to_P2`, `inverseReciprocal_P3_to_P2_core`)**: derives
  `C^{2,1}` regularity via `hasStrictFDerivAt_triangular_inv`, verifies
  `inverse_reciprocal_pde_P2_1`, `inverse_reciprocal_stefan_P2_2`,
  `inverse_reciprocal_boundary_P2_3`, and `inverse_reciprocal_integral_P2_4`, and instantiates
  `exists_problemP3_to_problemP2_solution`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real intervalIntegral
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

/-! ### Private Analytical Helpers -/

private theorem partialSpace_neg (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialSpace (fun ξ τ ↦ -f ξ τ) x t = -partialSpace f x t := by
  rw [partialSpace_apply, partialSpace_apply]; exact deriv.neg

private theorem continuousOn_Icc_of_Ioc_of_tendsto {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf_oc : ContinuousOn f (Ioc 0 t)) (hf_0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    ContinuousOn f (Icc 0 t) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · have hset : Icc (0 : ℝ) t = insert 0 (Ioc 0 t) := Set.ext fun y ↦
      ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm fun h ↦ ⟨h, h2⟩,
       by rintro (rfl | ⟨h1, h2⟩); exacts [⟨le_rfl, ht.le⟩, ⟨h1.le, h2⟩]⟩
    rw [hset, continuousWithinAt_insert_self]
    exact hf_0.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
  · exact (hf_oc x ⟨hx_pos, hx.2⟩).mono_left <| nhdsWithin_le_iff.mpr <|
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hx_pos, fun _ hy ↦ ⟨hy.1, hy.2.2⟩⟩

private theorem continuousAt_of_eq_integral_Ioi {X f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hint : ∀ T, 0 < T → IntervalIntegrable f volume 0 T ∧
      ∀ τ, 0 < τ → X τ = ∫ ξ in (0 : ℝ)..τ, f ξ) :
    ContinuousAt X t := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' (hint (t + 1) (by linarith)).1
    (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] at hcont
  exact (hcont.continuousAt (Icc_mem_nhds ht (lt_add_one t))).congr
    (Filter.Eventually.mono (IsOpen.eventually_mem isOpen_Ioo ⟨ht, lt_add_one t⟩) fun τ hτ ↦
      ((hint (t + 1) (by linarith)).2 τ hτ.1).symm)

private theorem continuousWithinAt_zero_of_eq_integral {X f : ℝ → ℝ} (hX0 : X 0 = 0)
    (hint : IntervalIntegrable f volume 0 1)
    (heq_pos : ∀ τ, 0 < τ → X τ = ∫ ξ in (0 : ℝ)..τ, f ξ) :
    ContinuousWithinAt X (Ici 0) 0 := by
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint
    (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  rw [uIcc_of_le zero_le_one] at hcont
  have hle : 𝓝[Ici (0 : ℝ)] 0 ≤ 𝓝[Icc (0 : ℝ) 1] 0 := nhdsWithin_le_iff.mpr
    (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩)
  refine ((hcont 0 ⟨le_rfl, zero_le_one⟩).congr (fun τ hτ ↦ ?_)
    (by rw [hX0]; symm; exact intervalIntegral.integral_same)).mono_left hle
  rcases eq_or_lt_of_le hτ.1 with rfl | hpos
  · rw [hX0]; symm; exact intervalIntegral.integral_same
  · exact heq_pos τ hpos

/-! ### Theorem 2.8: Inverse Reciprocal Transformation `(P_3) → (P_2)` (`main.tex:363-413`) -/

/-- Inverse reciprocal field `u(z, t)` defined implicitly by `z = ∫_{X₀(t)}^{u(z, t)} Ψ(ξ, t) dξ`
in (9)–(10) (`\label{defu}`, `\label{defz}`, `main.tex:365-368`). -/
def inverseReciprocalFieldU (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) (z t : ℝ) : ℝ :=
  Classical.epsilon (fun x ↦ (∀ ξ ∈ uIcc (X₀ t) x, 0 < Ψ ξ t) ∧
    ContinuousOn (fun ξ ↦ Ψ ξ t) (uIcc (X₀ t) x) ∧ inverseReciprocalCoordZ Ψ X₀ x t = z ∧
    (X₀ t ≤ X₁ t → z = inverseReciprocalBoundaryS Ψ X₀ X₁ t →
      (∀ ξ ∈ Icc (X₀ t) (X₁ t), 0 < Ψ ξ t) →
      ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc (X₀ t) (X₁ t)) → x = X₁ t))

theorem inverseReciprocalFieldU_def (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) :
    inverseReciprocalFieldU Ψ X₀ X₁ = fun z t ↦ Classical.epsilon (fun x ↦
      (∀ ξ ∈ uIcc (X₀ t) x, 0 < Ψ ξ t) ∧ ContinuousOn (fun ξ ↦ Ψ ξ t) (uIcc (X₀ t) x) ∧
      inverseReciprocalCoordZ Ψ X₀ x t = z ∧ (X₀ t ≤ X₁ t →
        z = inverseReciprocalBoundaryS Ψ X₀ X₁ t →
        (∀ ξ ∈ Icc (X₀ t) (X₁ t), 0 < Ψ ξ t) →
        ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc (X₀ t) (X₁ t)) → x = X₁ t)) := by rfl

theorem inverseReciprocalFieldU_apply (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ) (z t : ℝ) :
    inverseReciprocalFieldU Ψ X₀ X₁ z t = Classical.epsilon (fun x ↦
      (∀ ξ ∈ uIcc (X₀ t) x, 0 < Ψ ξ t) ∧ ContinuousOn (fun ξ ↦ Ψ ξ t) (uIcc (X₀ t) x) ∧
      inverseReciprocalCoordZ Ψ X₀ x t = z ∧ (X₀ t ≤ X₁ t →
        z = inverseReciprocalBoundaryS Ψ X₀ X₁ t →
        (∀ ξ ∈ Icc (X₀ t) (X₁ t), 0 < Ψ ξ t) →
        ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc (X₀ t) (X₁ t)) → x = X₁ t)) := by rfl

private theorem integral_pos_of_pos_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_pos : ∀ ξ ∈ Icc a b, 0 < f ξ) :
    0 < ∫ ξ in a..b, f ξ :=
  intervalIntegral.integral_pos hab hf_cont
    (fun ξ hξ ↦ (hf_pos ξ (Ioc_subset_Icc_self hξ)).le)
    ⟨a, left_mem_Icc.mpr hab.le, hf_pos a (left_mem_Icc.mpr hab.le)⟩

private theorem unique_inverseReciprocalCoordZ {Ψ : ℝ → ℝ → ℝ} {X₀ : ℝ → ℝ} {t x₁ x₂ : ℝ}
    (h1_pos : ∀ ξ ∈ uIcc (X₀ t) x₁, 0 < Ψ ξ t)
    (h1_cont : ContinuousOn (fun ξ ↦ Ψ ξ t) (uIcc (X₀ t) x₁))
    (h2_pos : ∀ ξ ∈ uIcc (X₀ t) x₂, 0 < Ψ ξ t)
    (h2_cont : ContinuousOn (fun ξ ↦ Ψ ξ t) (uIcc (X₀ t) x₂))
    (heq : inverseReciprocalCoordZ Ψ X₀ x₁ t = inverseReciprocalCoordZ Ψ X₀ x₂ t) : x₁ = x₂ := by
  have hint_pos : ∀ {a b : ℝ}, a < b → (∀ ξ ∈ uIcc a b, 0 < Ψ ξ t) →
      ContinuousOn (fun ξ ↦ Ψ ξ t) (uIcc a b) → 0 < ∫ ξ in a..b, Ψ ξ t := fun hab hp hc ↦ by
    rw [uIcc_of_le hab.le] at hp hc; exact integral_pos_of_pos_on_Icc hab hc hp
  have hlt_imp : ∀ {y₁ y₂ : ℝ}, y₁ < y₂ →
      (∀ ξ ∈ uIcc (X₀ t) y₁, 0 < Ψ ξ t) → ContinuousOn (fun ξ ↦ Ψ ξ t) (uIcc (X₀ t) y₁) →
      (∀ ξ ∈ uIcc (X₀ t) y₂, 0 < Ψ ξ t) → ContinuousOn (fun ξ ↦ Ψ ξ t) (uIcc (X₀ t) y₂) →
      inverseReciprocalCoordZ Ψ X₀ y₁ t < inverseReciprocalCoordZ Ψ X₀ y₂ t :=
    fun {y₁ y₂} hlt hp1 hc1 hp2 hc2 ↦ by
      rw [inverseReciprocalCoordZ_apply, inverseReciprocalCoordZ_apply]
      rcases le_or_gt y₂ (X₀ t) with hy₂ | hy₂
      · have hsub := uIcc_subset_uIcc right_mem_uIcc (mem_uIcc.mpr (Or.inr ⟨hlt.le, hy₂⟩))
        have hpos := hint_pos hlt (fun ξ hξ ↦ hp1 ξ (hsub hξ)) (hc1.mono hsub)
        linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          hc1.intervalIntegrable (hc1.mono hsub).intervalIntegrable]
      · rcases le_or_gt (X₀ t) y₁ with hy₁ | hy₁
        · have hsub := uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hy₁, hlt.le⟩)) right_mem_uIcc
          have hpos := hint_pos hlt (fun ξ hξ ↦ hp2 ξ (hsub hξ)) (hc2.mono hsub)
          linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hc2.mono (uIcc_subset_uIcc left_mem_uIcc
              (mem_uIcc.mpr (Or.inl ⟨hy₁, hlt.le⟩)))).intervalIntegrable
            (hc2.mono hsub).intervalIntegrable]
        · have h_neg : ∫ ξ in (X₀ t)..y₁, Ψ ξ t < 0 := by
            rw [intervalIntegral.integral_symm y₁ (X₀ t)]
            have hsub := (uIcc_comm (a := y₁) (b := X₀ t)).subset
            exact neg_lt_zero.mpr (hint_pos hy₁ (fun ξ hξ ↦ hp1 ξ (hsub hξ)) (hc1.mono hsub))
          exact lt_trans h_neg (hint_pos hy₂ hp2 hc2)
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact absurd heq (hlt_imp hlt h1_pos h1_cont h2_pos h2_cont).ne
  · rfl
  · exact absurd heq.symm (hlt_imp hgt h2_pos h2_cont h1_pos h1_cont).ne

private theorem strictMonoOn_inverseReciprocalCoordZ {Ψ : ℝ → ℝ → ℝ} {X₀ : ℝ → ℝ} {t a b : ℝ}
    (ha : a ≤ X₀ t) (hb : X₀ t ≤ b) (hΨ_cont : ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc a b))
    (hΨ_pos : ∀ ξ ∈ Icc a b, 0 < Ψ ξ t) :
    StrictMonoOn (fun x ↦ inverseReciprocalCoordZ Ψ X₀ x t) (Icc a b) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
  have hsub : Icc x₁ x₂ ⊆ Icc a b := Icc_subset_Icc hx₁.1 hx₂.2
  have h1 := (hΨ_cont.mono (uIcc_subset_Icc ⟨ha, hb⟩ hx₁)).intervalIntegrable (μ := volume)
  have h2 := (hΨ_cont.mono ((uIcc_of_le hlt.le).subset.trans hsub)).intervalIntegrable (μ := volume)
  have hpos := integral_pos_of_pos_on_Icc hlt (hΨ_cont.mono hsub) fun ξ hξ ↦ hΨ_pos ξ (hsub hξ)
  dsimp only; rw [inverseReciprocalCoordZ_apply, inverseReciprocalCoordZ_apply]
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

private theorem inverseReciprocalFieldU_spec_Icc {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} {t a b z : ℝ}
    (ha : a ≤ X₀ t) (hb : X₀ t ≤ b)
    (hΨ_cont : ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc a b)) (hΨ_pos : ∀ ξ ∈ Icc a b, 0 < Ψ ξ t)
    (hz : z ∈ Icc (inverseReciprocalCoordZ Ψ X₀ a t) (inverseReciprocalCoordZ Ψ X₀ b t)) :
    inverseReciprocalFieldU Ψ X₀ X₁ z t ∈ Icc a b ∧
    inverseReciprocalCoordZ Ψ X₀ (inverseReciprocalFieldU Ψ X₀ X₁ z t) t = z := by
  have hab : a ≤ b := le_trans ha hb
  have hφ_cont : ContinuousOn (fun x ↦ inverseReciprocalCoordZ Ψ X₀ x t) (Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (hΨ_cont.mono (uIcc_of_le hab).subset).intervalIntegrable
      (by rw [uIcc_of_le hab]; exact ⟨ha, hb⟩)
    rw [uIcc_of_le hab] at h1
    exact h1.congr fun x _ ↦ inverseReciprocalCoordZ_apply Ψ X₀ x t
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hab hφ_cont hz
  have hx_sub : uIcc (X₀ t) x ⊆ Icc a b := uIcc_subset_Icc ⟨ha, hb⟩ hx_mem
  have h_ex : ∃ y, (∀ ξ ∈ uIcc (X₀ t) y, 0 < Ψ ξ t) ∧
      ContinuousOn (fun ξ ↦ Ψ ξ t) (uIcc (X₀ t) y) ∧ inverseReciprocalCoordZ Ψ X₀ y t = z ∧
      (X₀ t ≤ X₁ t → z = inverseReciprocalBoundaryS Ψ X₀ X₁ t →
        (∀ ξ ∈ Icc (X₀ t) (X₁ t), 0 < Ψ ξ t) →
        ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc (X₀ t) (X₁ t)) → y = X₁ t) := by
    refine ⟨x, fun ξ hξ ↦ hΨ_pos ξ (hx_sub hξ), hΨ_cont.mono hx_sub, hx_eq,
      fun hX hzs hpos' hcont' ↦ ?_⟩
    rw [inverseReciprocalBoundaryS_apply, ← inverseReciprocalCoordZ_apply Ψ X₀ (X₁ t) t] at hzs
    exact unique_inverseReciprocalCoordZ (fun ξ hξ ↦ hΨ_pos ξ (hx_sub hξ)) (hΨ_cont.mono hx_sub)
      (fun ξ hξ ↦ hpos' ξ ((uIcc_of_le hX).subset hξ)) (hcont'.mono (uIcc_of_le hX).subset)
      (hx_eq.trans hzs)
  obtain ⟨hu_pos, hu_cont, hu_eq, _⟩ := Classical.epsilon_spec h_ex
  have h_uniq : inverseReciprocalFieldU Ψ X₀ X₁ z t = x := by
    rw [inverseReciprocalFieldU_apply]
    exact unique_inverseReciprocalCoordZ hu_pos hu_cont
      (fun ξ hξ ↦ hΨ_pos ξ (hx_sub hξ)) (hΨ_cont.mono hx_sub) (hu_eq.trans hx_eq.symm)
  rw [h_uniq]; exact ⟨hx_mem, hx_eq⟩

/-- Positivity of `s(t) = ∫_{X₀(t)}^{X₁(t)} Ψ(ξ, t) dξ` when `X₀(t) < X₁(t)` and `Ψ > 0`. -/
theorem inverseReciprocalBoundaryS_pos {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} {t : ℝ}
    (hX : X₀ t < X₁ t) (hΨ_cont : ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc (X₀ t) (X₁ t)))
    (hΨ_pos : ∀ ξ ∈ Icc (X₀ t) (X₁ t), 0 < Ψ ξ t) :
    0 < inverseReciprocalBoundaryS Ψ X₀ X₁ t := by
  rw [inverseReciprocalBoundaryS_apply]; exact integral_pos_of_pos_on_Icc hX hΨ_cont hΨ_pos

/-- `u(z, t) ∈ [X₀(t), X₁(t)]` for `0 ≤ z ≤ s(t)` when `X₀(t) ≤ X₁(t)` and `Ψ > 0`. -/
theorem inverseReciprocalFieldU_mem_Icc {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} {z t : ℝ}
    (hX : X₀ t ≤ X₁ t) (hΨ_cont : ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc (X₀ t) (X₁ t)))
    (hΨ_pos : ∀ ξ ∈ Icc (X₀ t) (X₁ t), 0 < Ψ ξ t)
    (hz0 : 0 ≤ z) (hzs : z ≤ inverseReciprocalBoundaryS Ψ X₀ X₁ t) :
    inverseReciprocalFieldU Ψ X₀ X₁ z t ∈ Icc (X₀ t) (X₁ t) :=
  (inverseReciprocalFieldU_spec_Icc le_rfl hX hΨ_cont hΨ_pos
    ⟨by simpa [inverseReciprocalCoordZ_apply] using hz0,
      by simpa [inverseReciprocalCoordZ_apply, inverseReciprocalBoundaryS_apply] using hzs⟩).1

/-- Defining integral relation `∫_{X₀(t)}^{u(z, t)} Ψ(ξ, t) dξ = z` for `0 ≤ z ≤ s(t)`. -/
theorem inverseReciprocalCoordZ_inverseReciprocalFieldU {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ}
    {z t : ℝ} (hX : X₀ t ≤ X₁ t) (hΨ_cont : ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc (X₀ t) (X₁ t)))
    (hΨ_pos : ∀ ξ ∈ Icc (X₀ t) (X₁ t), 0 < Ψ ξ t)
    (hz0 : 0 ≤ z) (hzs : z ≤ inverseReciprocalBoundaryS Ψ X₀ X₁ t) :
    inverseReciprocalCoordZ Ψ X₀ (inverseReciprocalFieldU Ψ X₀ X₁ z t) t = z :=
  (inverseReciprocalFieldU_spec_Icc le_rfl hX hΨ_cont hΨ_pos
    ⟨by simpa [inverseReciprocalCoordZ_apply] using hz0,
      by simpa [inverseReciprocalCoordZ_apply, inverseReciprocalBoundaryS_apply] using hzs⟩).2

/-- Left boundary value `u(0, t) = X₀(t)` when `X₀(t) ≤ X₁(t)` and `Ψ > 0`. -/
theorem inverseReciprocalFieldU_zero {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} {t : ℝ}
    (hX : X₀ t ≤ X₁ t) (hΨ_cont : ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc (X₀ t) (X₁ t)))
    (hΨ_pos : ∀ ξ ∈ Icc (X₀ t) (X₁ t), 0 < Ψ ξ t) :
    inverseReciprocalFieldU Ψ X₀ X₁ 0 t = X₀ t := by
  have hs_nn : 0 ≤ inverseReciprocalBoundaryS Ψ X₀ X₁ t := by
    rw [inverseReciprocalBoundaryS_apply]
    exact intervalIntegral.integral_nonneg hX fun ξ hξ ↦ (hΨ_pos ξ hξ).le
  have hm := inverseReciprocalFieldU_mem_Icc hX hΨ_cont hΨ_pos le_rfl hs_nn
  have hsub := uIcc_subset_Icc ⟨le_rfl, hX⟩ hm
  exact unique_inverseReciprocalCoordZ (x₂ := X₀ t)
    (fun ξ hξ ↦ hΨ_pos ξ (hsub hξ)) (hΨ_cont.mono hsub)
    (fun ξ hξ ↦ by rw [uIcc_self] at hξ; rw [hξ]; exact hΨ_pos _ ⟨le_rfl, hX⟩)
    (by rw [uIcc_self]; exact continuousOn_singleton (fun ξ ↦ Ψ ξ t) (X₀ t))
    (by simpa [inverseReciprocalCoordZ_apply] using
      inverseReciprocalCoordZ_inverseReciprocalFieldU hX hΨ_cont hΨ_pos le_rfl hs_nn)

/-- Right boundary value `u(s(t), t) = X₁(t)` when `X₀(t) ≤ X₁(t)` and `Ψ > 0`. -/
theorem inverseReciprocalFieldU_boundaryS {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} {t : ℝ}
    (hX : X₀ t ≤ X₁ t) (hΨ_cont : ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc (X₀ t) (X₁ t)))
    (hΨ_pos : ∀ ξ ∈ Icc (X₀ t) (X₁ t), 0 < Ψ ξ t) :
    inverseReciprocalFieldU Ψ X₀ X₁ (inverseReciprocalBoundaryS Ψ X₀ X₁ t) t = X₁ t := by
  have hs_nn : 0 ≤ inverseReciprocalBoundaryS Ψ X₀ X₁ t := by
    rw [inverseReciprocalBoundaryS_apply]
    exact intervalIntegral.integral_nonneg hX fun ξ hξ ↦ (hΨ_pos ξ hξ).le
  have hm := inverseReciprocalFieldU_mem_Icc hX hΨ_cont hΨ_pos hs_nn le_rfl
  have hsub := uIcc_subset_Icc ⟨le_rfl, hX⟩ hm
  exact unique_inverseReciprocalCoordZ (fun ξ hξ ↦ hΨ_pos ξ (hsub hξ)) (hΨ_cont.mono hsub)
    (fun ξ hξ ↦ hΨ_pos ξ ((uIcc_of_le hX).subset hξ)) (hΨ_cont.mono (uIcc_of_le hX).subset)
    (by simpa [inverseReciprocalCoordZ_apply, inverseReciprocalBoundaryS_apply] using
      inverseReciprocalCoordZ_inverseReciprocalFieldU hX hΨ_cont hΨ_pos hs_nn le_rfl)

private theorem continuousAt_intervalIntegral_box {f : ℝ → ℝ → ℝ} {X₀ : ℝ → ℝ}
    {a b t₁ t₂ x₀ t : ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc t₁ t₂))
    (hX0 : ContinuousAt X₀ t) (ht₁ : 0 < t₁) (ht : t ∈ Ioo t₁ t₂)
    (hX0_mem : X₀ t ∈ Ioo a b) (hx₀_mem : x₀ ∈ Ioo a b) :
    ContinuousAt (fun q : ℝ × ℝ ↦ ∫ ξ in X₀ q.2..q.1, f ξ q.2) (x₀, t) := by
  have hab : a ≤ b := (hX0_mem.1.trans hX0_mem.2).le
  have ht₁₂ : t₁ ≤ t₂ := (ht.1.trans ht.2).le
  let g : ℝ → ℝ → ℝ := fun ξ τ ↦ f (max a (min ξ b)) (max t₁ (min τ t₂))
  have hg_cont : ContinuousOn (Function.uncurry g)
      {q : ℝ × ℝ | 0 < q.2 ∧ a ≤ q.1 ∧ q.1 ≤ b} := by
    refine hf.comp ((continuousOn_const.sup (continuousOn_fst.inf continuousOn_const)).prodMk
      (continuousOn_const.sup (continuousOn_snd.inf continuousOn_const))) fun q _ ↦ ?_
    exact ⟨⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩,
      ⟨le_max_left _ _, max_le ht₁₂ (min_le_right _ _)⟩⟩
  have hG := continuousOn_intervalIntegral_moving_endpoints (a := fun _ ↦ a) (b := fun _ ↦ b)
    continuousOn_const continuousOn_const (fun _ _ ↦ hab) hg_cont
  let W : Set (ℝ × ℝ × ℝ) :=
    {q : ℝ × ℝ × ℝ | 0 < q.2.2 ∧ a < q.1 ∧ q.1 < b ∧ a < q.2.1 ∧ q.2.1 < b}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const continuous_snd.snd).inter
      ((isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd.fst).inter
            (isOpen_lt continuous_snd.fst continuous_const))))
  have hG_at' : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ ∫ ξ in q.1..q.2.1, g ξ q.2.2) (X₀ t, x₀, t) :=
    hG.continuousAt (Filter.mem_of_superset
      (IsOpen.mem_nhds hW_open ⟨ht₁.trans ht.1, hX0_mem.1, hX0_mem.2, hx₀_mem.1, hx₀_mem.2⟩)
      fun _ hq ↦ ⟨hq.1, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.1.le, hq.2.2.2.2.le⟩)
  have hX0_snd : ContinuousAt (fun q : ℝ × ℝ ↦ X₀ q.2) (x₀, t) := hX0.comp continuousAt_snd
  have hcomp : ContinuousAt (fun q : ℝ × ℝ ↦ ∫ ξ in X₀ q.2..q.1, g ξ q.2) (x₀, t) := by
    simpa [Function.comp_def] using
      hG_at'.comp_of_eq (hX0_snd.prodMk (continuousAt_fst.prodMk continuousAt_snd)) rfl
  refine hcomp.congr ?_
  filter_upwards [continuousAt_fst.eventually (Icc_mem_nhds hx₀_mem.1 hx₀_mem.2),
    continuousAt_snd.eventually (Icc_mem_nhds ht.1 ht.2),
    hX0_snd.eventually (Icc_mem_nhds hX0_mem.1 hX0_mem.2)] with q hq1 hq2 hXq2
  refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  have hξ_mem := uIcc_subset_Icc hXq2 hq1 hξ
  simp only [g, min_eq_left hξ_mem.2, max_eq_right hξ_mem.1, min_eq_left hq2.2, max_eq_right hq2.1]

private theorem hasStrictFDerivAt_inverseReciprocalCoordZ_box
    {Ψ : ℝ → ℝ → ℝ} {X₀ : ℝ → ℝ} {U : Set (ℝ × ℝ)} {a b t₁ t₂ x₀ t₀ : ℝ}
    (hU_open : IsOpen U) (hK_sub : Icc a b ×ˢ Icc t₁ t₂ ⊆ U)
    (hΨ_U : ContinuousOn (Function.uncurry Ψ) U)
    (hΨt_U : ContinuousOn (Function.uncurry (partialTime Ψ)) U)
    (hΨt_diff : ∀ q ∈ U, DifferentiableAt ℝ (fun τ ↦ Ψ q.1 τ) q.2)
    (ht₁ : 0 < t₁) (ht₀ : t₀ ∈ Ioo t₁ t₂) (hx₀ : x₀ ∈ Ioo a b)
    (hX0_mem : ∀ τ ∈ Ioo t₁ t₂, X₀ τ ∈ Ioo a b)
    (hX0_diff : ∀ τ ∈ Ioo t₁ t₂, DifferentiableAt ℝ X₀ τ)
    (hX0_deriv_cont : ContinuousAt (deriv X₀) t₀) :
    HasStrictFDerivAt (Function.uncurry (inverseReciprocalCoordZ Ψ X₀))
      ((Ψ x₀ t₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-Ψ (X₀ t₀) t₀ * deriv X₀ t₀ + ∫ ξ in X₀ t₀..x₀, partialTime Ψ ξ t₀) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, t₀) := by
  let g : ℝ → ℝ := fun τ ↦ ∫ ξ in X₀ τ..x₀, Ψ ξ τ
  let g' : ℝ → ℝ := fun τ ↦ -Ψ (X₀ τ) τ * deriv X₀ τ + ∫ ξ in X₀ τ..x₀, partialTime Ψ ξ τ
  have hg_deriv : ∀ᶠ τ in 𝓝 t₀, HasDerivAt g (g' τ) τ :=
    Filter.Eventually.mono (IsOpen.eventually_mem isOpen_Ioo ht₀) fun τ hτ ↦
      (hasDerivAt_intervalIntegral_moving hU_open
        (fun ⟨ξ, τ'⟩ ⟨hξ, hτ'⟩ ↦ hK_sub ⟨uIcc_subset_Icc (Ioo_subset_Icc_self (hX0_mem τ hτ))
          (Ioo_subset_Icc_self hx₀) hξ, mem_singleton_iff.mp hτ' ▸ Ioo_subset_Icc_self hτ⟩)
        (hX0_diff τ hτ).hasDerivAt (hasDerivAt_const τ x₀) hΨ_U hΨt_U
        fun q hq ↦ hasDerivAt_partialTime (hΨt_diff q hq)).congr_deriv (by dsimp only [g']; ring)
  have hX0_cont : ContinuousAt X₀ t₀ := (hX0_diff t₀ ht₀).continuousAt
  have hK_x0 : (X₀ t₀, t₀) ∈ Icc a b ×ˢ Icc t₁ t₂ :=
    ⟨Ioo_subset_Icc_self (hX0_mem t₀ ht₀), Ioo_subset_Icc_self ht₀⟩
  have hK₀ : (x₀, t₀) ∈ Icc a b ×ˢ Icc t₁ t₂ :=
    ⟨Ioo_subset_Icc_self hx₀, Ioo_subset_Icc_self ht₀⟩
  have hg'_cont : ContinuousAt g' t₀ :=
    (((hΨ_U.continuousAt (IsOpen.mem_nhds hU_open (hK_sub hK_x0))).comp_of_eq
      (hX0_cont.prodMk continuousAt_id) rfl).neg.mul hX0_deriv_cont).add
      ((continuousAt_intervalIntegral_box (hΨt_U.mono hK_sub) hX0_cont ht₁ ht₀
        (hX0_mem t₀ ht₀) hx₀).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl)
  have hg_strict := (hasStrictDerivAt_of_hasDerivAt_of_continuousAt hg_deriv
    hg'_cont).comp_hasStrictFDerivAt (x₀, t₀)
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x₀, t₀)))
  let h : ℝ × ℝ → ℝ := fun q ↦ ∫ ξ in x₀..q.1, Ψ ξ q.2
  have hh_strict : HasStrictFDerivAt h ((Ψ x₀ t₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, t₀) := by
    rw [HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨M', hM'_bnd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hΨt_U.mono hK_sub)
    set M'' : ℝ := max M' 0 + 1; have hM''_pos : 0 < M'' := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
      (hΨ_U.continuousAt (IsOpen.mem_nhds hU_open (hK_sub hK₀))) (ε / 2) (half_pos hε)
    set r_box : ℝ := min (min (x₀ - a) (b - x₀)) (min (t₀ - t₁) (t₂ - t₀))
    have hr_pos : 0 < r_box := lt_min (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
      (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    set δ : ℝ := min (min δ₁ (ε / (2 * M''))) r_box
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos (by positivity)) hr_pos
    rw [nhds_prod_eq]
    filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds (x₀, t₀) hδ_pos)
      (Metric.ball_mem_nhds (x₀, t₀) hδ_pos)] with ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩
    have hmem_box : ∀ q ∈ Metric.ball (x₀, t₀) δ, q.1 ∈ Icc a b ∧ q.2 ∈ Icc t₁ t₂ := fun q hq ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq
      have hqx : |q.1 - x₀| < r_box :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hq) (min_le_right _ _)
      have hqt : |q.2 - t₀| < r_box :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hq) (min_le_right _ _)
      rw [abs_sub_lt_iff] at hqx hqt
      have hrx1 : r_box ≤ x₀ - a := le_trans (min_le_left _ _) (min_le_left _ _)
      have hrx2 : r_box ≤ b - x₀ := le_trans (min_le_left _ _) (min_le_right _ _)
      have hrt1 : r_box ≤ t₀ - t₁ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hrt2 : r_box ≤ t₂ - t₀ := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨hq₁_x, hq₁_t⟩ := hmem_box q₁ hq₁; obtain ⟨hq₂_x, hq₂_t⟩ := hmem_box q₂ hq₂
    have hx₀_Icc : x₀ ∈ Icc a b := Ioo_subset_Icc_self hx₀
    have hint1 : IntervalIntegrable (fun ξ ↦ Ψ ξ q₁.2) volume x₀ q₂.1 :=
      (hΨ_U.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
        hK_sub ⟨uIcc_subset_Icc hx₀_Icc hq₂_x hξ, hq₁_t⟩).intervalIntegrable
    have hint2 : IntervalIntegrable (fun ξ ↦ Ψ ξ q₁.2) volume q₂.1 q₁.1 :=
      (hΨ_U.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
        hK_sub ⟨uIcc_subset_Icc hq₂_x hq₁_x hξ, hq₁_t⟩).intervalIntegrable
    have hint3 : IntervalIntegrable (fun ξ ↦ Ψ ξ q₂.2) volume x₀ q₂.1 :=
      (hΨ_U.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
        hK_sub ⟨uIcc_subset_Icc hx₀_Icc hq₂_x hξ, hq₂_t⟩).intervalIntegrable
    have hsplit : h q₁ - h q₂ - (Ψ x₀ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (q₁ - q₂) =
        (∫ ξ in q₂.1..q₁.1, (Ψ ξ q₁.2 - Ψ x₀ t₀)) + ∫ ξ in x₀..q₂.1, (Ψ ξ q₁.2 - Ψ ξ q₂.2) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hsub1 := intervalIntegral.integral_sub hint2 (intervalIntegrable_const (c := Ψ x₀ t₀))
      have hsub2 := intervalIntegral.integral_sub hint1 hint3
      simp only [h, smul_apply, ContinuousLinearMap.coe_fst',
        Prod.fst_sub, smul_eq_mul, intervalIntegral.integral_const] at hadj hsub1 hsub2 ⊢; linarith
    have hb1 : ‖∫ ξ in q₂.1..q₁.1, (Ψ ξ q₁.2 - Ψ x₀ t₀)‖ ≤ (ε / 2) * |q₁.1 - q₂.1| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ le_of_lt ?_
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq₁ hq₂
      have hq₁d : max |q₁.1 - x₀| |q₁.2 - t₀| < δ₁ :=
        lt_of_lt_of_le hq₁ (le_trans (min_le_left _ _) (min_le_left _ _))
      have hq₂d : |q₂.1 - x₀| < δ₁ :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hq₂)
          (le_trans (min_le_left _ _) (min_le_left _ _))
      have hξ_x : |ξ - x₀| < δ₁ := by
        have h1 : |ξ - x₀| ≤ max |q₂.1 - x₀| |q₁.1 - x₀| := by
          rcases mem_uIcc.mp (uIoc_subset_uIcc hξ) with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;>
            rw [abs_le] <;> constructor <;>
            linarith [neg_le_abs (q₂.1 - x₀), le_abs_self (q₂.1 - x₀),
              neg_le_abs (q₁.1 - x₀), le_abs_self (q₁.1 - x₀),
              le_max_left |q₂.1 - x₀| |q₁.1 - x₀|, le_max_right |q₂.1 - x₀| |q₁.1 - x₀|]
        exact lt_of_le_of_lt h1 (max_lt hq₂d (lt_of_le_of_lt (le_max_left _ _) hq₁d))
      simpa [Real.dist_eq] using hδ₁ (show dist (ξ, q₁.2) (x₀, t₀) < δ₁ from
        max_lt hξ_x (lt_of_le_of_lt (le_max_right _ _) hq₁d))
    have hb2 : ‖∫ ξ in x₀..q₂.1, (Ψ ξ q₁.2 - Ψ ξ q₂.2)‖ ≤
        (M'' * |q₁.2 - q₂.2|) * |q₂.1 - x₀| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ by
        have hξ_mem := uIcc_subset_Icc hx₀_Icc hq₂_x (uIoc_subset_uIcc hξ)
        simpa [Real.norm_eq_abs] using (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_deriv_le
          (𝕜 := ℝ) (f := fun τ ↦ Ψ ξ τ)
          (fun τ hτ ↦ hΨt_diff (ξ, τ) (hK_sub ⟨hξ_mem, hτ⟩))
          (fun τ hτ ↦ by
            rw [← partialTime_apply]
            exact le_trans (hM'_bnd (ξ, τ) ⟨hξ_mem, hτ⟩) (by linarith [le_max_left M' 0]))
          hq₂_t hq₁_t
    have hq2x_lt : |q₂.1 - x₀| < ε / (2 * M'') := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] at hq₂
      exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hq₂)
        (le_trans (min_le_left _ _) (min_le_right _ _))
    have h1_le : |q₁.1 - q₂.1| ≤ ‖q₁ - q₂‖ := by
      simp [Real.norm_eq_abs, Prod.norm_def]
    have h2_le : |q₁.2 - q₂.2| ≤ ‖q₁ - q₂‖ := by
      simp [Real.norm_eq_abs, Prod.norm_def]
    rw [hsplit]
    calc ‖(∫ ξ in q₂.1..q₁.1, (Ψ ξ q₁.2 - Ψ x₀ t₀)) + ∫ ξ in x₀..q₂.1, (Ψ ξ q₁.2 - Ψ ξ q₂.2)‖
        ≤ ‖∫ ξ in q₂.1..q₁.1, (Ψ ξ q₁.2 - Ψ x₀ t₀)‖ +
            ‖∫ ξ in x₀..q₂.1, (Ψ ξ q₁.2 - Ψ ξ q₂.2)‖ := norm_add_le _ _
      _ ≤ (ε / 2) * |q₁.1 - q₂.1| + (M'' * |q₁.2 - q₂.2|) * |q₂.1 - x₀| := add_le_add hb1 hb2
      _ ≤ (ε / 2) * ‖q₁ - q₂‖ + (M'' * ‖q₁ - q₂‖) * (ε / (2 * M'')) := by gcongr
      _ = ε * ‖q₁ - q₂‖ := by field_simp [hM''_pos.ne']; ring
  refine (hh_strict.add hg_strict).congr_of_eventuallyEq ?_
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (IsOpen.mem_nhds isOpen_Ioo hx₀)
    (IsOpen.mem_nhds isOpen_Ioo ht₀)] with q ⟨hq1, hq2⟩
  have h1 : IntervalIntegrable (fun ξ ↦ Ψ ξ q.2) volume (X₀ q.2) x₀ :=
    (hΨ_U.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
      hK_sub ⟨uIcc_subset_Icc (Ioo_subset_Icc_self (hX0_mem q.2 hq2)) (Ioo_subset_Icc_self hx₀) hξ,
        Ioo_subset_Icc_self hq2⟩).intervalIntegrable
  have h2 : IntervalIntegrable (fun ξ ↦ Ψ ξ q.2) volume x₀ q.1 :=
    (hΨ_U.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
      hK_sub ⟨uIcc_subset_Icc (Ioo_subset_Icc_self hx₀) (Ioo_subset_Icc_self hq1) hξ,
        Ioo_subset_Icc_self hq2⟩).intervalIntegrable
  change h q + g q.2 = Function.uncurry (inverseReciprocalCoordZ Ψ X₀) q
  dsimp only [h, g, Function.uncurry]
  rw [inverseReciprocalCoordZ_apply]
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

private theorem inverseReciprocal_local_box_props {Ψ : ℝ → ℝ → ℝ} {X₀ X₁ : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hX_lt : ∀ t, 0 < t → X₀ t < X₁ t)
    (hX0_diff : ∀ t, 0 < t → DifferentiableAt ℝ X₀ t)
    (hX0_deriv_cont : ∀ t, 0 < t → ContinuousAt (deriv X₀) t)
    (hX1_cont : ContinuousAt X₁ t₀)
    (hs_cont : ContinuousAt (inverseReciprocalBoundaryS Ψ X₀ X₁) t₀)
    (hΨ_pos_slice : ∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → 0 < Ψ x t)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_sub : Icc (X₀ t₀) (X₁ t₀) ×ˢ {t₀} ⊆ U)
    (hΨ_U : ContinuousOn (Function.uncurry Ψ) U)
    (hΨt_U : ContinuousOn (Function.uncurry (partialTime Ψ)) U)
    (hΨ_diff_U : ∀ q ∈ U,
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ q.2) q.1 ∧ DifferentiableAt ℝ (fun τ ↦ Ψ q.1 τ) q.2) :
    ∃ (V : Set (ℝ × ℝ)), IsOpen V ∧ (Icc 0 (inverseReciprocalBoundaryS Ψ X₀ X₁ t₀) ×ˢ {t₀}) ⊆ V ∧
      ContinuousOn (Function.uncurry (inverseReciprocalFieldU Ψ X₀ X₁)) V ∧
      ContinuousOn (Function.uncurry (partialTime (inverseReciprocalFieldU Ψ X₀ X₁))) V ∧
      (∀ q ∈ V, 0 < q.2 ∧ Ψ (inverseReciprocalFieldU Ψ X₀ X₁ q.1 q.2) q.2 ≠ 0 ∧
        HasDerivAt (fun ξ ↦ inverseReciprocalFieldU Ψ X₀ X₁ ξ q.2)
          (1 / Ψ (inverseReciprocalFieldU Ψ X₀ X₁ q.1 q.2) q.2) q.1 ∧
        HasDerivAt (fun τ ↦ inverseReciprocalFieldU Ψ X₀ X₁ q.1 τ)
          (-(1 / Ψ (inverseReciprocalFieldU Ψ X₀ X₁ q.1 q.2) q.2) *
            (-Ψ (X₀ q.2) q.2 * deriv X₀ q.2 +
              ∫ ξ in X₀ q.2..inverseReciprocalFieldU Ψ X₀ X₁ q.1 q.2,
                partialTime Ψ ξ q.2)) q.2) := by
  let s := inverseReciprocalBoundaryS Ψ X₀ X₁
  let u := inverseReciprocalFieldU Ψ X₀ X₁; let φ := inverseReciprocalCoordZ Ψ X₀
  let U_pos : Set (ℝ × ℝ) := U ∩ (Function.uncurry Ψ) ⁻¹' Ioi 0
  have hU_pos_open : IsOpen U_pos := isOpen_iff_mem_nhds.mpr fun q hq ↦
    Filter.inter_mem (IsOpen.mem_nhds hU_open hq.1)
      ((hΨ_U.continuousAt (IsOpen.mem_nhds hU_open hq.1)).preimage_mem_nhds
        (IsOpen.mem_nhds isOpen_Ioi hq.2))
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    ((isCompact_Icc (a := X₀ t₀) (b := X₁ t₀)).prod
      (isCompact_singleton (x := t₀))).exists_thickening_subset_open hU_pos_open
    (fun p ⟨hx, ht⟩ ↦ by
      rw [mem_singleton_iff] at ht
      exact ⟨hU_sub ⟨hx, ht⟩, show 0 < Ψ p.1 p.2 from
        ht ▸ hΨ_pos_slice p.1 t₀ ht₀ hx.1 hx.2⟩)
  set a : ℝ := X₀ t₀ - r / 2; set b : ℝ := X₁ t₀ + r / 2
  have ha_lt : a < X₀ t₀ := by dsimp only [a]; linarith
  have hb_gt : X₁ t₀ < b := by dsimp only [b]; linarith
  have hX0_cont : ContinuousAt X₀ t₀ := (hX0_diff t₀ ht₀).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_gt_nhds ht₀).and ((hX0_cont.eventually (Ioi_mem_nhds ha_lt)).and
      (((hX1_cont.sub hX0_cont).eventually (Ioi_mem_nhds (sub_pos.mpr (hX_lt t₀ ht₀)))).and
        (hX1_cont.eventually (Iio_mem_nhds hb_gt)))))
  set δ : ℝ := min (δ₀ / 2) (min (r / 2) (t₀ / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (lt_min (half_pos hr_pos) (half_pos ht₀))
  have ht₁_pos : 0 < t₀ - δ := by
    dsimp only [δ]; linarith [min_le_right (δ₀ / 2) (min (r / 2) (t₀ / 2)),
      min_le_right (r / 2) (t₀ / 2)]
  have hbox_sub : Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ) ⊆ U_pos := fun ⟨x, τ⟩ ⟨hx, hτ⟩ ↦ by
    apply hr_sub; rw [Metric.mem_thickening_iff]
    set x' : ℝ := max (X₀ t₀) (min x (X₁ t₀))
    refine ⟨(x', t₀), ⟨⟨le_max_left _ _, max_le (hX_lt t₀ ht₀).le (min_le_right _ _)⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hx_dist : |x - x'| ≤ r / 2 := by
      dsimp only [x']; dsimp only [a, b] at hx
      rcases le_total x (X₀ t₀) with hlo | hlo
      · rw [min_eq_left (le_trans hlo (hX_lt t₀ ht₀).le), max_eq_left hlo,
          abs_of_nonpos (sub_nonpos.mpr hlo)]; linarith [hx.1]
      · rcases le_total x (X₁ t₀) with hhi | hhi
        · rw [min_eq_left hhi, max_eq_right hlo, sub_self, abs_zero]; linarith
        · rw [min_eq_right hhi, max_eq_right (hX_lt t₀ ht₀).le,
            abs_of_nonneg (sub_nonneg.mpr hhi)]; linarith [hx.2]
    exact max_lt (lt_of_le_of_lt hx_dist (half_lt_self hr_pos))
      (lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        (lt_of_le_of_lt (min_le_right _ _)
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))))
  have hK_U : Icc a b ×ˢ Icc (t₀ - δ) (t₀ + δ) ⊆ U := fun _ hp ↦ (hbox_sub hp).1
  have hτ_prop : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), 0 < τ ∧ a < X₀ τ ∧ X₀ τ < X₁ τ ∧ X₁ τ < b :=
    fun τ hτ ↦ by
      have hdist : dist τ t₀ < δ₀ := by
        rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hτ.1],
          by linarith [hτ.2]⟩)
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
      have h := hδ₀ hdist
      exact ⟨h.1, h.2.1, sub_pos.mp h.2.2.1, h.2.2.2⟩
  have hΨ_sub : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ),
      ContinuousOn (fun ξ ↦ Ψ ξ τ) (Icc a b) ∧ ∀ ξ ∈ Icc a b, 0 < Ψ ξ τ := fun τ hτ ↦
    ⟨hΨ_U.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ hK_U ⟨hξ, hτ⟩,
      fun ξ hξ ↦ by
        have hmem : (ξ, τ) ∈ U_pos := hbox_sub ⟨hξ, hτ⟩
        exact hmem.2⟩
  set a' : ℝ := (a + X₀ t₀) / 2; set b' : ℝ := (X₁ t₀ + b) / 2
  have ha'_mem : a' ∈ Ioo a b := by
    dsimp only [a']; constructor <;> linarith [ha_lt, hb_gt, hX_lt t₀ ht₀]
  have hb'_mem : b' ∈ Ioo a b := by
    dsimp only [b']; constructor <;> linarith [ha_lt, hb_gt, hX_lt t₀ ht₀]
  have hmono_t₀ := strictMonoOn_inverseReciprocalCoordZ ha_lt.le ((hX_lt t₀ ht₀).trans hb_gt).le
    (hΨ_sub t₀ ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩).1
    (hΨ_sub t₀ ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩).2
  have hφ_a'_lt : φ a' t₀ < 0 := by
    have h0 : (0 : ℝ) = φ (X₀ t₀) t₀ := by simp [φ, inverseReciprocalCoordZ_apply]
    rw [h0]
    exact hmono_t₀ (Ioo_subset_Icc_self ha'_mem) ⟨ha_lt.le,
      ((hX_lt t₀ ht₀).trans hb_gt).le⟩ (by dsimp only [a']; linarith [ha_lt])
  have hs_lt_b' : s t₀ < φ b' t₀ := by
    have h1 : s t₀ = φ (X₁ t₀) t₀ := by
      simp only [s, φ, inverseReciprocalBoundaryS_apply, inverseReciprocalCoordZ_apply]
    rw [h1]
    exact hmono_t₀ ⟨(ha_lt.trans (hX_lt t₀ ht₀)).le,
      hb_gt.le⟩ (Ioo_subset_Icc_self hb'_mem) (by dsimp only [b']; linarith [hb_gt])
  set z_lo : ℝ := φ a' t₀ / 2; set z_hi : ℝ := (s t₀ + φ b' t₀) / 2
  have hφ_cont_box : ∀ {x_fix : ℝ}, x_fix ∈ Ioo a b → ContinuousAt (fun τ ↦ φ x_fix τ) t₀ :=
    fun hx_fix ↦ by
      have hc := (continuousAt_intervalIntegral_box (hΨ_U.mono hK_U) hX0_cont ht₁_pos
        ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
        ⟨ha_lt, (hX_lt t₀ ht₀).trans hb_gt⟩ hx_fix).comp
        (continuousAt_const.prodMk continuousAt_id)
      simpa only [Function.comp_def, ← inverseReciprocalCoordZ_apply] using hc
  have ht₀_Ioo : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith [hδ_pos], by linarith [hδ_pos]⟩
  obtain ⟨δ₁_raw, hδ₁_raw_pos, hδ₁_raw⟩ := Metric.eventually_nhds_iff.mp
    ((isOpen_Ioo.eventually_mem ht₀_Ioo).and
      (((hφ_cont_box ha'_mem).eventually (Iio_mem_nhds (by dsimp only [z_lo]; linarith [hφ_a'_lt] :
          φ a' t₀ < z_lo))).and
        ((hs_cont.eventually (Iio_mem_nhds (by dsimp only [z_hi]; linarith [hs_lt_b'] :
            s t₀ < z_hi))).and
          ((hφ_cont_box hb'_mem).eventually (Ioi_mem_nhds
            (by dsimp only [z_hi]; linarith [hs_lt_b'] : z_hi < φ b' t₀))))))
  set δ₁ : ℝ := min δ (δ₁_raw / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (half_pos hδ₁_raw_pos)
  let V : Set (ℝ × ℝ) := Ioo z_lo z_hi ×ˢ Ioo (t₀ - δ₁) (t₀ + δ₁)
  have hV_open : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hV_tau : ∀ {τ}, τ ∈ Ioo (t₀ - δ₁) (t₀ + δ₁) →
      τ ∈ Ioo (t₀ - δ) (t₀ + δ) ∧ 0 < τ ∧ a < X₀ τ ∧ X₀ τ < X₁ τ ∧ X₁ τ < b ∧
      φ a' τ < z_lo ∧ s τ < z_hi ∧ z_hi < φ b' τ := fun {τ} hτ ↦ by
    have hδ₁_le : δ₁ ≤ δ₁_raw / 2 := min_le_right _ _
    have h := hδ₁_raw (y := τ) (by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hτ.2, hδ₁_le, hδ₁_raw_pos], by linarith [hτ.1, hδ₁_le, hδ₁_raw_pos]⟩)
    have ht_prop := hτ_prop τ (Ioo_subset_Icc_self h.1)
    exact ⟨h.1, ht_prop.1, ht_prop.2.1, ht_prop.2.2.1, ht_prop.2.2.2, h.2.1, h.2.2.1, h.2.2.2⟩
  have hu_box : ∀ q ∈ V, u q.1 q.2 ∈ Ioo a b ∧ φ (u q.1 q.2) q.2 = q.1 := by
    rintro ⟨z, τ⟩ hq
    have hz : z ∈ Ioo z_lo z_hi := hq.1
    have hτ : τ ∈ Ioo (t₀ - δ₁) (t₀ + δ₁) := hq.2
    have hτp := hV_tau hτ; have hτ_Icc := Ioo_subset_Icc_self hτp.1
    have hmono := strictMonoOn_inverseReciprocalCoordZ hτp.2.2.1.le
      (hτp.2.2.2.1.le.trans hτp.2.2.2.2.1.le) (hΨ_sub τ hτ_Icc).1 (hΨ_sub τ hτ_Icc).2
    have hfa : φ a τ < z := by
      have h1 := hmono
        (left_mem_Icc.mpr (hτp.2.2.1.le.trans (hτp.2.2.2.1.le.trans hτp.2.2.2.2.1.le)))
        (Ioo_subset_Icc_self ha'_mem) ha'_mem.1
      linarith [hτp.2.2.2.2.2.1, hz.1]
    have hfb : z < φ b τ := by
      have h1 := hmono (Ioo_subset_Icc_self hb'_mem)
        (right_mem_Icc.mpr ((hτp.2.2.1.trans hτp.2.2.2.1).le.trans hτp.2.2.2.2.1.le)) hb'_mem.2
      linarith [hτp.2.2.2.2.2.2.2, hz.2]
    have hspec := inverseReciprocalFieldU_spec_Icc (Ψ := Ψ) (X₀ := X₀) (X₁ := X₁)
      hτp.2.2.1.le (hτp.2.2.2.1.le.trans hτp.2.2.2.2.1.le) (hΨ_sub τ hτ_Icc).1 (hΨ_sub τ hτ_Icc).2
      ⟨hfa.le, hfb.le⟩
    change u z τ ∈ Icc a b ∧ φ (u z τ) τ = z at hspec
    refine ⟨⟨lt_of_le_of_ne hspec.1.1 (fun h ↦ by rw [← hspec.2, ← h] at hfa; exact hfa.ne rfl),
      lt_of_le_of_ne hspec.1.2 (fun h ↦ by rw [← hspec.2, h] at hfb; exact hfb.ne rfl)⟩, hspec.2⟩
  have hu_cont : ∀ q ∈ V, ContinuousAt (Function.uncurry u) q := by
    rintro ⟨z, τ⟩ hq
    have hτp := hV_tau (show τ ∈ Ioo (t₀ - δ₁) (t₀ + δ₁) from hq.2)
    obtain ⟨hx_mem, hx_eq⟩ := hu_box (z, τ) hq
    dsimp only at hx_mem hx_eq
    rw [Metric.continuousAt_iff]; intro ε hε
    set ε' : ℝ := min (ε / 2) (min (u z τ - a) (b - u z τ) / 2)
    have hε'_pos : 0 < ε' :=
      lt_min (half_pos hε) (half_pos (lt_min (sub_pos.mpr hx_mem.1) (sub_pos.mpr hx_mem.2)))
    set x_lo := u z τ - ε'; set x_hi := u z τ + ε'
    have hx_lo_mem : x_lo ∈ Ioo a b :=
      ⟨by dsimp only [x_lo, ε']; linarith [min_le_right (ε / 2) (min (u z τ - a) (b - u z τ) / 2),
        min_le_left (u z τ - a) (b - u z τ)],
      by dsimp only [x_lo]; linarith [hx_mem.2, hε'_pos]⟩
    have hx_hi_mem : x_hi ∈ Ioo a b :=
      ⟨by dsimp only [x_hi]; linarith [hx_mem.1, hε'_pos],
      by dsimp only [x_hi, ε']; linarith [min_le_right (ε / 2) (min (u z τ - a) (b - u z τ) / 2),
        min_le_right (u z τ - a) (b - u z τ)]⟩
    have hτ_Icc := Ioo_subset_Icc_self hτp.1
    have hmono := strictMonoOn_inverseReciprocalCoordZ hτp.2.2.1.le
      (hτp.2.2.2.1.le.trans hτp.2.2.2.2.1.le) (hΨ_sub τ hτ_Icc).1 (hΨ_sub τ hτ_Icc).2
    have hφ_lo_lt : φ x_lo τ < z := by
      rw [← hx_eq]; exact hmono (Ioo_subset_Icc_self hx_lo_mem) (Ioo_subset_Icc_self hx_mem)
        (by dsimp only [x_lo]; linarith [hε'_pos])
    have hφ_hi_gt : z < φ x_hi τ := by
      rw [← hx_eq]; exact hmono (Ioo_subset_Icc_self hx_mem) (Ioo_subset_Icc_self hx_hi_mem)
        (by dsimp only [x_hi]; linarith [hε'_pos])
    have hφ_at : ∀ x_f ∈ Ioo a b, ContinuousAt (fun τ' ↦ φ x_f τ') τ := fun x_f hx_f ↦ by
      have hc := (continuousAt_intervalIntegral_box (hΨ_U.mono hK_U)
        (hX0_diff τ hτp.2.1).continuousAt ht₁_pos hτp.1
        ⟨hτp.2.2.1, hτp.2.2.2.1.trans hτp.2.2.2.2.1⟩ hx_f).comp_of_eq
        (continuousAt_const.prodMk continuousAt_id) rfl
      simpa only [φ, Function.comp_def, id_eq, ← inverseReciprocalCoordZ_apply] using hc
    obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp ((hV_open.eventually_mem hq).and
      ((((continuousAt_fst.sub ((hφ_at x_lo hx_lo_mem).comp continuousAt_snd)).eventually
        (Ioi_mem_nhds (sub_pos.mpr hφ_lo_lt))).mono fun _ h ↦ sub_pos.mp h).and
      (((((hφ_at x_hi hx_hi_mem).comp continuousAt_snd).sub continuousAt_fst).eventually
        (Ioi_mem_nhds (sub_pos.mpr hφ_hi_gt))).mono fun _ h ↦ sub_pos.mp h)))
    refine ⟨η, hη_pos, fun {q'} hq' ↦ ?_⟩
    rcases hη hq' with ⟨hq'V, hlo, hhi⟩
    have hτ'p := hV_tau hq'V.2; obtain ⟨hx'_mem, hx'_eq⟩ := hu_box q' hq'V
    have hmono' := strictMonoOn_inverseReciprocalCoordZ hτ'p.2.2.1.le
      (hτ'p.2.2.2.1.le.trans hτ'p.2.2.2.2.1.le) (hΨ_sub q'.2 (Ioo_subset_Icc_self hτ'p.1)).1
      (hΨ_sub q'.2 (Ioo_subset_Icc_self hτ'p.1)).2
    rw [← hx'_eq] at hlo hhi
    have hx_lo_lt : x_lo < u q'.1 q'.2 := by
      by_contra hle; exact absurd (hmono'.monotoneOn (Ioo_subset_Icc_self hx'_mem)
        (Ioo_subset_Icc_self hx_lo_mem) (not_lt.mp hle)) (not_le.mpr hlo)
    have hx_hi_gt : u q'.1 q'.2 < x_hi := by
      by_contra hle; exact absurd (hmono'.monotoneOn (Ioo_subset_Icc_self hx_hi_mem)
        (Ioo_subset_Icc_self hx'_mem) (not_lt.mp hle)) (not_le.mpr hhi)
    change |u q'.1 q'.2 - u z τ| < ε
    rw [abs_sub_lt_iff]
    dsimp only [x_lo, x_hi, ε'] at hx_lo_lt hx_hi_gt
    exact ⟨by linarith [min_le_left (ε / 2) (min (u z τ - a) (b - u z τ) / 2)],
      by linarith [min_le_left (ε / 2) (min (u z τ - a) (b - u z τ) / 2)]⟩
  have h_deriv_V : ∀ q ∈ V, 0 < q.2 ∧ Ψ (u q.1 q.2) q.2 ≠ 0 ∧
      HasDerivAt (fun ξ ↦ u ξ q.2) (1 / Ψ (u q.1 q.2) q.2) q.1 ∧
      HasDerivAt (fun τ ↦ u q.1 τ)
        (-(1 / Ψ (u q.1 q.2) q.2) * (-Ψ (X₀ q.2) q.2 * deriv X₀ q.2 +
          ∫ ξ in X₀ q.2..u q.1 q.2, partialTime Ψ ξ q.2)) q.2 := by
    rintro ⟨z, τ⟩ hq
    have hτp := hV_tau (show τ ∈ Ioo (t₀ - δ₁) (t₀ + δ₁) from hq.2)
    obtain ⟨hx_mem, hx_eq⟩ := hu_box (z, τ) hq
    dsimp only at hx_mem hx_eq
    have hx_eq' : inverseReciprocalCoordZ Ψ X₀ (u z τ) τ = z := hx_eq
    have hΨ_ne : Ψ (u z τ) τ ≠ 0 := ((hΨ_sub τ (Ioo_subset_Icc_self hτp.1)).2 _
      (Ioo_subset_Icc_self hx_mem)).ne'
    have hφ_strict := hasStrictFDerivAt_inverseReciprocalCoordZ_box hU_open hK_U hΨ_U hΨt_U
      (fun p hp ↦ (hΨ_diff_U p hp).2) ht₁_pos hτp.1 hx_mem
      (fun τ' hτ' ↦ ⟨(hτ_prop τ' (Ioo_subset_Icc_self hτ')).2.1,
        (hτ_prop τ' (Ioo_subset_Icc_self hτ')).2.2.1.trans
          (hτ_prop τ' (Ioo_subset_Icc_self hτ')).2.2.2⟩)
      (fun τ' hτ' ↦ hX0_diff τ' (hτ_prop τ' (Ioo_subset_Icc_self hτ')).1) (hX0_deriv_cont τ hτp.2.1)
    have hinv_ev : ∀ᶠ q' : ℝ × ℝ in 𝓝 (φ (u z τ) τ, τ), φ (u q'.1 q'.2) q'.2 = q'.1 := by
      rw [hx_eq]; exact (hV_open.eventually_mem hq).mono fun q' hq' ↦ (hu_box q' hq').2
    have hu_at : ContinuousAt (Function.uncurry u) (φ (u z τ) τ, τ) := by
      rw [hx_eq]; exact hu_cont (z, τ) hq
    have hsp := hasDerivAt_triangular_inv_space hφ_strict (φ_z := Ψ (u z τ) τ)
      (φ_t := -(Ψ (X₀ τ) τ * deriv X₀ τ) + ∫ ξ in X₀ τ..u z τ, partialTime Ψ ξ τ)
      (by simp) (by simp) hΨ_ne (by rw [hx_eq']) hu_at hinv_ev
    have htm := hasDerivAt_triangular_inv_time hφ_strict (φ_z := Ψ (u z τ) τ)
      (φ_t := -(Ψ (X₀ τ) τ * deriv X₀ τ) + ∫ ξ in X₀ τ..u z τ, partialTime Ψ ξ τ)
      (by simp) (by simp) hΨ_ne (by rw [hx_eq']) hu_at hinv_ev
    rw [hx_eq'] at hsp htm
    exact ⟨hτp.2.1, hΨ_ne, hsp, htm.congr_deriv (by ring)⟩
  refine ⟨V, hV_open, fun ⟨z, τ⟩ hq ↦ ?_,
    fun q hq ↦ (hu_cont q hq).continuousWithinAt, ?_, h_deriv_V⟩
  · have hz : z ∈ Icc 0 (s t₀) := hq.1
    have hτ : τ = t₀ := mem_singleton_iff.mp hq.2
    rw [hτ]
    have hzl : z_lo = φ a' t₀ / 2 := rfl
    have hzh : z_hi = (s t₀ + φ b' t₀) / 2 := rfl
    exact ⟨⟨by linarith [hzl, hφ_a'_lt, hz.1], by linarith [hzh, hs_lt_b', hz.2]⟩,
      ⟨by linarith [hδ₁_pos], by linarith [hδ₁_pos]⟩⟩
  intro q hq; have hτp := hV_tau hq.2; obtain ⟨hx_mem, _⟩ := hu_box q hq
  have hΨ_at1 : ContinuousAt (fun p : ℝ × ℝ ↦ Ψ (u p.1 p.2) p.2) q :=
    (hΨ_U.continuousAt (x := (u q.1 q.2, q.2)) (hU_open.mem_nhds
      (hK_U ⟨Ioo_subset_Icc_self hx_mem, Ioo_subset_Icc_self hτp.1⟩))).comp_of_eq
      ((hu_cont q hq).prodMk continuousAt_snd) rfl
  have hΨ_at0 : ContinuousAt (fun p : ℝ × ℝ ↦ Ψ (X₀ p.2) p.2) q :=
    (hΨ_U.continuousAt (x := (X₀ q.2, q.2)) (hU_open.mem_nhds (hK_U ⟨⟨hτp.2.2.1.le,
      (hτp.2.2.2.1.trans hτp.2.2.2.2.1).le⟩, Ioo_subset_Icc_self hτp.1⟩))).comp_of_eq
      (((hX0_diff q.2 hτp.2.1).continuousAt.comp continuousAt_snd).prodMk continuousAt_snd) rfl
  have hint_at : ContinuousAt (fun p : ℝ × ℝ ↦ ∫ ξ in X₀ p.2..u p.1 p.2, partialTime Ψ ξ p.2) q :=
    (continuousAt_intervalIntegral_box (hΨt_U.mono hK_U)
      (hX0_diff q.2 hτp.2.1).continuousAt ht₁_pos hτp.1
      ⟨hτp.2.2.1, hτp.2.2.2.1.trans hτp.2.2.2.2.1⟩ hx_mem).comp_of_eq
      ((hu_cont q hq).prodMk continuousAt_snd) rfl
  refine (((continuousAt_const (y := (1 : ℝ))).div hΨ_at1 (h_deriv_V q hq).2.1).neg.mul
    ((hΨ_at0.neg.mul ((hX0_deriv_cont q.2 hτp.2.1).comp continuousAt_snd)).add
      hint_at)).continuousWithinAt.congr (fun p hp ↦ ?_) ?_
  · rw [Function.uncurry_apply_pair, partialTime_apply, (h_deriv_V p hp).2.2.2.deriv]
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, Pi.add_apply, Function.comp_apply]
  · rw [Function.uncurry_apply_pair, partialTime_apply, (h_deriv_V q hq).2.2.2.deriv]
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.div_apply, Pi.add_apply, Function.comp_apply]

/-- Step 1 of Theorem 2.8 (`main.tex:371-383`): Burgers' equation (3a) for `u`. -/
theorem inverse_reciprocal_pde_P2_1 (σ : ℝ) (Ψ : ℝ → ℝ → ℝ) (X₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ)
    (z t : ℝ) (hΨ0_ne : Ψ (X₀ t) t ≠ 0)
    (huz : partialSpace u z t = 1 / Ψ (u z t) t)
    (huzz : partialSpace2 u z t = -partialSpace Ψ (u z t) t / (Ψ (u z t) t) ^ 3)
    (hut_implicit : partialTime u z t =
      -(1 / Ψ (u z t) t) * (-Ψ (X₀ t) t * deriv X₀ t + ∫ ξ in X₀ t..u z t, partialTime Ψ ξ t))
    (hint_Ψt : (∫ ξ in X₀ t..u z t, partialTime Ψ ξ t) =
      (partialSpace Ψ (u z t) t / (Ψ (u z t) t) ^ 2 + σ * u z t) -
        (partialSpace Ψ (X₀ t) t / (Ψ (X₀ t) t) ^ 2 + σ * X₀ t))
    (hX0_deriv : deriv X₀ t =
      -partialSpace Ψ (X₀ t) t / (Ψ (X₀ t) t) ^ 3 - σ * X₀ t / Ψ (X₀ t) t) :
    partialTime u z t = partialSpace2 u z t - σ * u z t * partialSpace u z t := by
  rw [hut_implicit, hint_Ψt, hX0_deriv, huz, huzz]
  have hcancel : -Ψ (X₀ t) t * (-partialSpace Ψ (X₀ t) t / (Ψ (X₀ t) t) ^ 3 -
      σ * X₀ t / Ψ (X₀ t) t) = partialSpace Ψ (X₀ t) t / (Ψ (X₀ t) t) ^ 2 + σ * X₀ t := by
    field_simp [hΨ0_ne]; ring
  rw [hcancel]; ring

/-- Step 2 of Theorem 2.8 (`main.tex:386-391`): Stefan condition (3b) for `(u, s)`. -/
theorem inverse_reciprocal_stefan_P2_2 (σ : ℝ) (L w_m : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ)
    (hσ : σ ≠ 0) (hL_ne : L t ≠ 0) (hwm_ne : w_m t ≠ 0)
    (hΨ0_ne : Ψ (X₀ t) t ≠ 0) (hΨ1_ne : Ψ (X₁ t) t ≠ 0) (hus : u (s t) t = X₁ t)
    (hds_leibniz : deriv s t = Ψ (X₁ t) t * deriv X₁ t - Ψ (X₀ t) t * deriv X₀ t +
      ∫ ξ in X₀ t..X₁ t, partialTime Ψ ξ t)
    (hint_Ψt : (∫ ξ in X₀ t..X₁ t, partialTime Ψ ξ t) =
      (partialSpace Ψ (X₁ t) t / (Ψ (X₁ t) t) ^ 2 + σ * X₁ t) -
        (partialSpace Ψ (X₀ t) t / (Ψ (X₀ t) t) ^ 2 + σ * X₀ t))
    (hX0_deriv : deriv X₀ t =
      -partialSpace Ψ (X₀ t) t / (Ψ (X₀ t) t) ^ 3 - σ * X₀ t / Ψ (X₀ t) t)
    (hX1_deriv : deriv X₁ t = (σ * X₁ t / Ψ (X₁ t) t) * (w_m t / (2 * L t) - 1) -
      partialSpace Ψ (X₁ t) t / (Ψ (X₁ t) t) ^ 3) :
    u (s t) t = (2 / σ) * (L t / w_m t) * deriv s t := by
  have h0 : -Ψ (X₀ t) t * deriv X₀ t = partialSpace Ψ (X₀ t) t / (Ψ (X₀ t) t) ^ 2 + σ * X₀ t := by
    rw [hX0_deriv]; field_simp [hΨ0_ne]; ring
  have h1 : Ψ (X₁ t) t * deriv X₁ t = σ * X₁ t * (w_m t / (2 * L t) - 1) -
      partialSpace Ψ (X₁ t) t / (Ψ (X₁ t) t) ^ 2 := by
    rw [hX1_deriv]; field_simp [hΨ1_ne]
  have hds : deriv s t = (σ * w_m t / (2 * L t)) * X₁ t := by
    calc deriv s t = Ψ (X₁ t) t * deriv X₁ t + (-Ψ (X₀ t) t * deriv X₀ t) +
          ∫ ξ in X₀ t..X₁ t, partialTime Ψ ξ t := by linarith [hds_leibniz]
      _ = (σ * w_m t / (2 * L t)) * X₁ t := by rw [h1, h0, hint_Ψt]; ring
  rw [hus, hds]; field_simp [hσ, hL_ne, hwm_ne]

/-- Step 3 of Theorem 2.8 (`main.tex:393-395`): boundary condition (3c) under non-vanishing
`σ`, `L t`, `w_m t`, and `Ψ (X₁ t) t`. -/
theorem inverse_reciprocal_boundary_P2_3 (σ : ℝ) (L w_m : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ)
    (X₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ)
    (hσ : σ ≠ 0) (hL : L t ≠ 0) (hwm : w_m t ≠ 0) (hΨ1 : Ψ (X₁ t) t ≠ 0)
    (h8c : Ψ (X₁ t) t = (-(2 / σ) * (deriv w_m t / w_m t) +
      (σ * (X₁ t) ^ 2 / 2) * (1 - w_m t / L t))⁻¹)
    (hus : u (s t) t = X₁ t) (huz_s : partialSpace u (s t) t = 1 / Ψ (X₁ t) t) :
    partialSpace u (s t) t = -(2 / σ) * (deriv w_m t / w_m t) +
      (σ / 2) * (u (s t) t) ^ 2 * (1 - w_m t / L t) := by
  have hD : -(2 / σ) * (deriv w_m t / w_m t) +
      (σ * (X₁ t) ^ 2 / 2) * (1 - w_m t / L t) ≠ 0 :=
    fun h0 ↦ hΨ1 (by rw [h8c, h0, inv_zero])
  have hmul : Ψ (X₁ t) t * (-(2 / σ) * (deriv w_m t / w_m t) +
      (σ * (X₁ t) ^ 2 / 2) * (1 - w_m t / L t)) = 1 := by
    rw [h8c, inv_mul_cancel₀ hD]
  rw [huz_s, hus, div_eq_iff hΨ1]
  have hring : (-(2 / σ) * (deriv w_m t / w_m t) +
      (σ / 2) * (X₁ t) ^ 2 * (1 - w_m t / L t)) * Ψ (X₁ t) t =
      Ψ (X₁ t) t * (-(2 / σ) * (deriv w_m t / w_m t) +
        (σ * (X₁ t) ^ 2 / 2) * (1 - w_m t / L t)) := by
    field_simp [hσ, hL, hwm]
  rw [hring, hmul]

/-- Step 4 of Theorem 2.8 (`main.tex:397-411`): integral condition (3d). -/
theorem inverse_reciprocal_integral_P2_4 (σ : ℝ) (L v w_m : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ)
    (X₀ X₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (s : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (hσ : σ ≠ 0)
    (hadm : IsAdmissibleStefanCoeffs L v w_m) (hwm0 : 0 < w_m 0)
    (hp3 : IsProblemP3Solution σ L v w_m Ψ X₀ X₁)
    (hs_nonneg : ∀ τ, 0 < τ → 0 ≤ s τ) (hu0 : ∀ τ, 0 < τ → u 0 τ = X₀ τ)
    (huz : ∀ z τ, 0 < τ → 0 ≤ z → z ≤ s τ → partialSpace u z τ = 1 / Ψ (u z τ) τ)
    (hlogV : (σ / 2) * (∫ ξ in (0 : ℝ)..(s t), u ξ t) = Real.log (w_m 0 / w_m t) +
      ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (u 0 τ) ^ 2 - (σ / 2) * partialSpace u 0 τ)) :
    (∫ ξ in (0 : ℝ)..(s t), u ξ t) = (2 / σ) * Real.log (v t / w_m t) := by
  rcases isProblemP3Core_iff.mp (isProblemP3Solution_iff.mp hp3) with ⟨_, _, _, _, _, _, _, hp3_4,
    _⟩
  have hint_eq : (∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (u 0 τ) ^ 2 - (σ / 2) * partialSpace u 0 τ)) =
      ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le ht.le] at hτ
      rw [huz 0 τ hτ.1 le_rfl (hs_nonneg τ hτ.1), hu0 τ hτ.1])
  rw [hint_eq, (hp3_4 t ht).2] at hlogV
  have hlog_sum : Real.log (w_m 0 / w_m t) + Real.log (v t / w_m 0) = Real.log (v t / w_m t) := by
    rw [Real.log_div hwm0.ne' (hadm.wm_pos ht).ne', Real.log_div (hadm.v_pos ht).ne' hwm0.ne',
      Real.log_div (hadm.v_pos ht).ne' (hadm.wm_pos ht).ne']; ring
  rw [hlog_sum] at hlogV
  calc (∫ ξ in (0 : ℝ)..(s t), u ξ t) = (2 / σ) * ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), u ξ t) := by
        field_simp [hσ]
    _ = (2 / σ) * Real.log (v t / w_m t) := by rw [hlogV]

/-- Shared core of Theorem 2.8: proves domain positivity, differentiability of `s`, classical
`C^{2,1}` regularity of `u = inverseReciprocalFieldU Ψ X₀ X₁`, Burgers' PDE (3a), Stefan condition
(3b), boundary condition (3c), `log V` identity, and `s(0) = 0`. -/
theorem inverseReciprocal_P3_to_P2_core (σ : ℝ) (L w_m : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ)
    (hσ : σ ≠ 0) (hwm0 : 0 < w_m 0) (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0)
    (hL_pos : ∀ t, 0 < t → 0 < L t) (hL_cont : ContinuousOn L (Ioi 0))
    (hwm_pos : ∀ t, 0 < t → 0 < w_m t) (hwm_diff : ∀ t, 0 < t → DifferentiableAt ℝ w_m t)
    (hX_lt : ∀ t, 0 < t → X₀ t < X₁ t)
    (hΨ_reg : IsClassicalReciprocalRegOn Ψ (reciprocalDomain X₀ X₁))
    (h8a : ∀ x t, 0 < t → X₀ t < x → x < X₁ t →
      partialTime Ψ x t = partialSpace2 (fun ξ τ ↦ -(Ψ ξ τ)⁻¹) x t + σ)
    (h8b : ∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦ (σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3) volume 0 t ∧
      X₁ t = ∫ τ in (0 : ℝ)..t, ((σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
        partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3))
    (h8c : ∀ t, 0 < t → Ψ (X₁ t) t = (-(2 / σ) * (deriv w_m t / w_m t) +
      (σ * (X₁ t) ^ 2 / 2) * (1 - w_m t / L t))⁻¹)
    (h8d_int : ∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦ (σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))
        volume 0 t)
    (h8e : ∀ t, 0 < t →
      IntervalIntegrable (fun τ ↦ -partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
        σ * X₀ τ / Ψ (X₀ τ) τ) volume 0 t ∧
      X₀ t = ∫ τ in (0 : ℝ)..t, (-partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 -
        σ * X₀ τ / Ψ (X₀ τ) τ))
    (hX0_zero : X₀ 0 = 0) (hX1_zero : X₁ 0 = 0)
    (hΨ_pos : ∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → 0 < Ψ x t)
    (hΨ_open : ∀ t, 0 < t → ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Icc (X₀ t) (X₁ t) ×ˢ {t}) ⊆ U ∧
      ContinuousOn (Function.uncurry Ψ) U ∧ ContinuousOn (Function.uncurry (partialSpace Ψ)) U ∧
      ContinuousOn (Function.uncurry (partialTime Ψ)) U ∧
      ∀ q ∈ U, DifferentiableAt ℝ (fun ξ ↦ Ψ ξ q.2) q.1 ∧ DifferentiableAt ℝ (fun τ ↦ Ψ q.1 τ) q.2)
    (hΨ_bound0 : ∃ δ C, 0 < δ ∧ ∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc (X₀ τ) (X₁ τ) → ‖Ψ ξ τ‖ ≤ C) :
    let u := inverseReciprocalFieldU Ψ X₀ X₁
    let s := inverseReciprocalBoundaryS Ψ X₀ X₁
    (∀ t, 0 < t → 0 < s t) ∧
    (∀ t, 0 < t → DifferentiableAt ℝ s t) ∧
    IsClassicalHeatRegOn u (movingDomain s) ∧
    (∀ z t, 0 < t → 0 < z → z < s t →
      partialTime u z t = partialSpace2 u z t - σ * u z t * partialSpace u z t) ∧
    (∀ t, 0 < t → u (s t) t = (2 / σ) * (L t / w_m t) * deriv s t) ∧
    (∀ t, 0 < t → DifferentiableAt ℝ (fun ξ ↦ u ξ t) (s t) ∧
      partialSpace u (s t) t = -(2 / σ) * (deriv w_m t / w_m t) +
        (σ / 2) * (u (s t) t) ^ 2 * (1 - w_m t / L t)) ∧
    (∀ t, 0 < t → u 0 t = X₀ t ∧ u (s t) t = X₁ t) ∧
    (∀ z t, 0 < t → 0 ≤ z → z ≤ s t → partialSpace u z t = 1 / Ψ (u z t) t) ∧
    (∀ t, 0 < t → IntervalIntegrable (fun ξ ↦ u ξ t) volume 0 (s t) ∧
      (σ / 2) * (∫ ξ in (0 : ℝ)..(s t), u ξ t) = Real.log (w_m 0 / w_m t) +
        ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (u 0 τ) ^ 2 - (σ / 2) * partialSpace u 0 τ)) ∧
    s 0 = 0 := by
  intro u s
  let f₀ : ℝ → ℝ := fun τ ↦ -partialSpace Ψ (X₀ τ) τ / (Ψ (X₀ τ) τ) ^ 3 - σ * X₀ τ / Ψ (X₀ τ) τ
  let f₁ : ℝ → ℝ := fun τ ↦ (σ * X₁ τ / Ψ (X₁ τ) τ) * (w_m τ / (2 * L τ) - 1) -
    partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3
  have hX0_cont_Ioi : ∀ t, 0 < t → ContinuousAt X₀ t := fun t ht ↦
    continuousAt_of_eq_integral_Ioi ht fun T hT ↦ ⟨(h8e T hT).1, fun τ hτ ↦ (h8e τ hτ).2⟩
  have hX1_cont_Ioi : ∀ t, 0 < t → ContinuousAt X₁ t := fun t ht ↦
    continuousAt_of_eq_integral_Ioi ht fun T hT ↦ ⟨(h8b T hT).1, fun τ hτ ↦ (h8b τ hτ).2⟩
  have hX0_cont0 : ContinuousWithinAt X₀ (Ici 0) 0 :=
    continuousWithinAt_zero_of_eq_integral hX0_zero (h8e 1 zero_lt_one).1 fun τ hτ ↦ (h8e τ hτ).2
  have hX1_cont0 : ContinuousWithinAt X₁ (Ici 0) 0 :=
    continuousWithinAt_zero_of_eq_integral hX1_zero (h8b 1 zero_lt_one).1 fun τ hτ ↦ (h8b τ hτ).2
  have hΨ_bdry_cont : ∀ t, 0 < t →
      ContinuousAt (fun τ ↦ Ψ (X₀ τ) τ) t ∧ ContinuousAt (fun τ ↦ partialSpace Ψ (X₀ τ) τ) t ∧
      ContinuousAt (fun τ ↦ Ψ (X₁ τ) τ) t ∧ ContinuousAt (fun τ ↦ partialSpace Ψ (X₁ τ) τ) t := by
    intro t ht; obtain ⟨U, hU_open, hU_sub, hΨ_U, hΨx_U, _, _⟩ := hΨ_open t ht
    have h0 : (X₀ t, t) ∈ U := hU_sub ⟨⟨le_rfl, (hX_lt t ht).le⟩, rfl⟩
    have h1 : (X₁ t, t) ∈ U := hU_sub ⟨⟨(hX_lt t ht).le, le_rfl⟩, rfl⟩
    exact ⟨(hΨ_U.continuousAt (hU_open.mem_nhds h0)).comp_of_eq
        ((hX0_cont_Ioi t ht).prodMk continuousAt_id) rfl,
      (hΨx_U.continuousAt (hU_open.mem_nhds h0)).comp_of_eq
        ((hX0_cont_Ioi t ht).prodMk continuousAt_id) rfl,
      (hΨ_U.continuousAt (hU_open.mem_nhds h1)).comp_of_eq
        ((hX1_cont_Ioi t ht).prodMk continuousAt_id) rfl,
      (hΨx_U.continuousAt (hU_open.mem_nhds h1)).comp_of_eq
        ((hX1_cont_Ioi t ht).prodMk continuousAt_id) rfl⟩
  have hX0_deriv : ∀ t, 0 < t → HasDerivAt X₀ (f₀ t) t ∧ ContinuousAt (deriv X₀) t := by
    intro t ht
    have hf0_at : ∀ τ, 0 < τ → ContinuousAt f₀ τ := fun τ hτ ↦ by
      rcases hΨ_bdry_cont τ hτ with ⟨hΨτ, hΨxτ, _, _⟩
      have hne := (hΨ_pos (X₀ τ) τ hτ le_rfl (hX_lt τ hτ).le).ne'
      exact (hΨxτ.neg.div (hΨτ.pow 3) (pow_ne_zero 3 hne)).sub
        ((continuousAt_const.mul (hX0_cont_Ioi τ hτ)).div hΨτ hne)
    have h_has : ∀ τ, 0 < τ → HasDerivAt X₀ (f₀ τ) τ := fun τ hτ ↦
      ((intervalIntegral.integral_hasStrictDerivAt_right (h8e τ hτ).1
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hf0_at τ hτ)
        (hf0_at τ hτ)).hasDerivAt).congr_of_eventuallyEq
        ((isOpen_Ioi.eventually_mem hτ).mono fun τ' hτ' ↦ (h8e τ' hτ').2)
    have h_deriv_ev : deriv X₀ =ᶠ[𝓝 t] f₀ :=
      (isOpen_Ioi.eventually_mem ht).mono fun τ hτ ↦ (h_has τ hτ).deriv
    exact ⟨h_has t ht, (hf0_at t ht).congr h_deriv_ev.symm⟩
  have hX1_hasDeriv : ∀ t, 0 < t → HasDerivAt X₁ (f₁ t) t := fun t ht ↦ by
    have hf1_at : ∀ τ, 0 < τ → ContinuousAt f₁ τ := fun τ hτ ↦ by
      rcases hΨ_bdry_cont τ hτ with ⟨_, _, hΨ1, hΨx1⟩
      have hΨ1_ne := (hΨ_pos (X₁ τ) τ hτ (hX_lt τ hτ).le le_rfl).ne'
      exact ((((continuousAt_const.mul (hX1_cont_Ioi τ hτ)).div hΨ1 hΨ1_ne).mul
        (((hwm_diff τ hτ).continuousAt.div
          (continuousAt_const.mul (hL_cont.continuousAt (isOpen_Ioi.mem_nhds hτ)))
          (mul_ne_zero two_ne_zero (hL_pos τ hτ).ne')).sub continuousAt_const)).sub
        (hΨx1.div (hΨ1.pow 3) (pow_ne_zero 3 hΨ1_ne)))
    exact ((intervalIntegral.integral_hasStrictDerivAt_right (h8b t ht).1
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hf1_at t ht)
      (hf1_at t ht)).hasDerivAt).congr_of_eventuallyEq
      ((isOpen_Ioi.eventually_mem ht).mono fun τ hτ ↦ (h8b τ hτ).2)
  have hΨ_Icc : ∀ t, 0 < t → ContinuousOn (fun ξ ↦ Ψ ξ t) (Icc (X₀ t) (X₁ t)) ∧
      ∀ ξ ∈ Icc (X₀ t) (X₁ t), 0 < Ψ ξ t := fun t ht ↦ by
    obtain ⟨U, _, hU_sub, hΨ_U, _, _, _⟩ := hΨ_open t ht
    exact ⟨hΨ_U.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ hU_sub ⟨hξ, rfl⟩,
      fun ξ hξ ↦ hΨ_pos ξ t ht hξ.1 hξ.2⟩
  have hs_pos : ∀ t, 0 < t → 0 < s t := fun t ht ↦
    inverseReciprocalBoundaryS_pos (hX_lt t ht) (hΨ_Icc t ht).1 (hΨ_Icc t ht).2
  have hs_hasDeriv : ∀ t, 0 < t → HasDerivAt s
      (Ψ (X₁ t) t * deriv X₁ t - Ψ (X₀ t) t * deriv X₀ t +
        ∫ ξ in X₀ t..X₁ t, partialTime Ψ ξ t) t := fun t ht ↦ by
    obtain ⟨U, hU_open, hU_sub, hΨ_U, _, hΨt_U, hΨ_diff_U⟩ := hΨ_open t ht
    have hsub : uIcc (X₀ t) (X₁ t) ×ˢ {t} ⊆ U := by rw [uIcc_of_le (hX_lt t ht).le]; exact hU_sub
    have hd0 := (hX0_deriv t ht).1; have hd1 := hX1_hasDeriv t ht
    rw [← hd0.deriv] at hd0; rw [← hd1.deriv] at hd1
    rw [show s = fun τ ↦ ∫ ξ in X₀ τ..X₁ τ, Ψ ξ τ from inverseReciprocalBoundaryS_def Ψ X₀ X₁]
    exact hasDerivAt_intervalIntegral_moving hU_open hsub hd0 hd1 hΨ_U hΨt_U
      fun q hq ↦ hasDerivAt_partialTime (hΨ_diff_U q hq).2
  have hs_diff : ∀ t, 0 < t → DifferentiableAt ℝ s t :=
    fun t ht ↦ (hs_hasDeriv t ht).differentiableAt
  have hV_at : ∀ t₀, 0 < t₀ → ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (Icc 0 (s t₀) ×ˢ {t₀}) ⊆ V ∧
      ContinuousOn (Function.uncurry u) V ∧ ContinuousOn (Function.uncurry (partialTime u)) V ∧
      (∀ q ∈ V, 0 < q.2 ∧ Ψ (u q.1 q.2) q.2 ≠ 0 ∧
        HasDerivAt (fun ξ ↦ u ξ q.2) (1 / Ψ (u q.1 q.2) q.2) q.1 ∧
        HasDerivAt (fun τ ↦ u q.1 τ)
          (-(1 / Ψ (u q.1 q.2) q.2) * (-Ψ (X₀ q.2) q.2 * deriv X₀ q.2 +
            ∫ ξ in X₀ q.2..u q.1 q.2, partialTime Ψ ξ q.2)) q.2) := fun t₀ ht₀ ↦ by
    obtain ⟨U, hU_open, hU_sub, hΨ_U, _, hΨt_U, hΨ_diff_U⟩ := hΨ_open t₀ ht₀
    exact inverseReciprocal_local_box_props ht₀ hX_lt
      (fun τ hτ ↦ (hX0_deriv τ hτ).1.differentiableAt)
      (fun τ hτ ↦ (hX0_deriv τ hτ).2) (hX1_cont_Ioi t₀ ht₀) (hs_diff t₀ ht₀).continuousAt
      hΨ_pos hU_open hU_sub hΨ_U hΨt_U hΨ_diff_U
  have hu_bdry : ∀ t, 0 < t → u 0 t = X₀ t ∧ u (s t) t = X₁ t := fun t ht ↦
    ⟨inverseReciprocalFieldU_zero (hX_lt t ht).le (hΨ_Icc t ht).1 (hΨ_Icc t ht).2,
      inverseReciprocalFieldU_boundaryS (hX_lt t ht).le (hΨ_Icc t ht).1 (hΨ_Icc t ht).2⟩
  have hu_space_Icc : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t →
      HasDerivAt (fun ξ ↦ u ξ t) (1 / Ψ (u z t) t) z := fun z t ht hz0 hzs ↦ by
    obtain ⟨V, _, hV_sub, _, _, hV_d⟩ := hV_at t ht
    exact (hV_d (z, t) (hV_sub ⟨⟨hz0, hzs⟩, rfl⟩)).2.2.1
  have huz : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → partialSpace u z t = 1 / Ψ (u z t) t :=
    fun z t ht hz0 hzs ↦ by rw [partialSpace_apply, (hu_space_Icc z t ht hz0 hzs).deriv]
  have hu_mem_oo : ∀ p ∈ movingDomain s, u p.1 p.2 ∈ Ioo (X₀ p.2) (X₁ p.2) := fun p hp ↦ by
    have hpM := mem_movingDomain_iff.mp hp
    have hm := inverseReciprocalFieldU_mem_Icc (hX_lt p.2 hpM.1).le (hΨ_Icc p.2 hpM.1).1
      (hΨ_Icc p.2 hpM.1).2 hpM.2.1.le hpM.2.2.le
    have heq := inverseReciprocalCoordZ_inverseReciprocalFieldU (hX_lt p.2 hpM.1).le
      (hΨ_Icc p.2 hpM.1).1 (hΨ_Icc p.2 hpM.1).2 hpM.2.1.le hpM.2.2.le
    refine ⟨lt_of_le_of_ne hm.1 (fun h ↦ ?_), lt_of_le_of_ne hm.2 (fun h ↦ ?_)⟩
    · dsimp only [u] at h
      rw [← h, inverseReciprocalCoordZ_apply, intervalIntegral.integral_same] at heq
      linarith [hpM.2.1]
    · dsimp only [u] at h
      rw [h, inverseReciprocalCoordZ_apply, ← inverseReciprocalBoundaryS_apply Ψ X₀ X₁ p.2] at heq
      linarith [hpM.2.2]
  have hu_space2_D : ∀ p ∈ movingDomain s,
      DifferentiableAt ℝ (fun ξ ↦ partialSpace u ξ p.2) p.1 ∧
      partialSpace2 u p.1 p.2 = -partialSpace Ψ (u p.1 p.2) p.2 / (Ψ (u p.1 p.2) p.2) ^ 3 := by
    intro ⟨z, t⟩ hp; have hpM := mem_movingDomain_iff.mp hp; dsimp only at hpM
    obtain ⟨U, _, hU_sub, _, _, _, hΨ_diff_U⟩ := hΨ_open t hpM.1
    have hu_oo := hu_mem_oo (z, t) hp; dsimp only at hu_oo
    have hΨ_ne := (hΨ_pos (u z t) t hpM.1 hu_oo.1.le hu_oo.2.le).ne'
    have hΨ_dx : HasDerivAt (fun η ↦ Ψ η t) (partialSpace Ψ (u z t) t) (u z t) := by
      rw [partialSpace_apply]
      exact (hΨ_diff_U (u z t, t) (hU_sub ⟨Ioo_subset_Icc_self hu_oo, rfl⟩)).1.hasDerivAt
    have hc := (hΨ_dx.comp z (hu_space_Icc z t hpM.1 hpM.2.1.le hpM.2.2.le)).inv
      (by simpa using hΨ_ne)
    have h_comp : HasDerivAt (fun ξ ↦ (Ψ (u ξ t) t)⁻¹)
        (-partialSpace Ψ (u z t) t / (Ψ (u z t) t) ^ 3) z := by
      refine hc.congr_deriv ?_
      dsimp only [Function.comp_apply]; field_simp [hΨ_ne]
    have hev : (fun ξ ↦ (Ψ (u ξ t) t)⁻¹) =ᶠ[𝓝 z] fun ξ ↦ partialSpace u ξ t :=
      (isOpen_Ioo.eventually_mem ⟨hpM.2.1, hpM.2.2⟩).mono fun ξ hξ ↦ by
        dsimp only
        rw [huz ξ t hpM.1 hξ.1.le hξ.2.le, one_div]
    have h_fin := h_comp.congr_of_eventuallyEq hev.symm
    refine ⟨h_fin.differentiableAt, ?_⟩
    rw [partialSpace2_apply, show deriv (fun ξ ↦ u ξ t) = fun ξ ↦ partialSpace u ξ t from
      funext fun ξ ↦ (partialSpace_apply u ξ t).symm, h_fin.deriv]
  have hu_time_D : ∀ p ∈ movingDomain s, DifferentiableAt ℝ (fun τ ↦ u p.1 τ) p.2 ∧
      partialTime u p.1 p.2 = -(1 / Ψ (u p.1 p.2) p.2) *
        (-Ψ (X₀ p.2) p.2 * deriv X₀ p.2 + ∫ ξ in X₀ p.2..u p.1 p.2, partialTime Ψ ξ p.2) := by
    intro ⟨z, t⟩ hp; have hpM := mem_movingDomain_iff.mp hp
    obtain ⟨V, _, hV_sub, _, _, hV_d⟩ := hV_at t hpM.1
    have hd := (hV_d (z, t) (hV_sub ⟨⟨hpM.2.1.le, hpM.2.2.le⟩, rfl⟩)).2.2.2
    exact ⟨hd.differentiableAt, by rw [partialTime_apply, hd.deriv]⟩
  have hu_at_V : ∀ q, q ∈ closedMovingSlice s →
      ContinuousAt (Function.uncurry u) q ∧
      ContinuousAt (fun p : ℝ × ℝ ↦ Ψ (u p.1 p.2) p.2) q := fun ⟨z, t⟩ hq ↦ by
    have hqM := mem_closedMovingSlice_iff.mp hq
    obtain ⟨V, hV_open, hV_sub, hu_V, _, _⟩ := hV_at t hqM.1
    obtain ⟨U, hU_open, hU_sub, hΨ_U, _, _, _⟩ := hΨ_open t hqM.1
    have hu_c : ContinuousAt (Function.uncurry u) (z, t) :=
      hu_V.continuousAt (hV_open.mem_nhds (hV_sub ⟨⟨hqM.2.1, hqM.2.2⟩, rfl⟩))
    have hu_mem := inverseReciprocalFieldU_mem_Icc (hX_lt t hqM.1).le (hΨ_Icc t hqM.1).1
      (hΨ_Icc t hqM.1).2 hqM.2.1 hqM.2.2
    exact ⟨hu_c, (hΨ_U.continuousAt (x := (u z t, t))
      (hU_open.mem_nhds (hU_sub ⟨hu_mem, rfl⟩))).comp_of_eq (hu_c.prodMk continuousAt_snd) rfl⟩
  have hu_reg : IsClassicalHeatRegOn u (movingDomain s) := by
    refine isClassicalHeatRegOn_iff.mpr ⟨fun p hp ↦
      (hu_at_V p (mem_closedMovingSlice_iff.mpr ⟨(mem_movingDomain_iff.mp hp).1,
        (mem_movingDomain_iff.mp hp).2.1.le,
          (mem_movingDomain_iff.mp hp).2.2.le⟩)).1.continuousWithinAt,
      ?_, ?_, ?_, fun p hp ↦ ⟨(hu_space_Icc p.1 p.2 (mem_movingDomain_iff.mp hp).1
        (mem_movingDomain_iff.mp hp).2.1.le (mem_movingDomain_iff.mp hp).2.2.le).differentiableAt,
        (hu_time_D p hp).1, (hu_space2_D p hp).1⟩⟩
    · intro p hp; have hpM := mem_movingDomain_iff.mp hp
      have h1 := (hu_at_V p (mem_closedMovingSlice_iff.mpr ⟨hpM.1, hpM.2.1.le, hpM.2.2.le⟩)).2
      have hne := (hΨ_pos (u p.1 p.2) p.2 hpM.1 (hu_mem_oo p hp).1.le (hu_mem_oo p hp).2.le).ne'
      exact ((continuousAt_const (y := (1 : ℝ))).div h1 hne).continuousWithinAt.congr
        (fun q hq ↦ by
          have hqM := mem_movingDomain_iff.mp hq
          exact huz q.1 q.2 hqM.1 hqM.2.1.le hqM.2.2.le)
        (huz p.1 p.2 hpM.1 hpM.2.1.le hpM.2.2.le)
    · intro p hp; have hpM := mem_movingDomain_iff.mp hp
      obtain ⟨V, hV_open, hV_sub, _, hut_V, _⟩ := hV_at p.2 hpM.1
      exact (hut_V.continuousAt (hV_open.mem_nhds (hV_sub ⟨⟨hpM.2.1.le, hpM.2.2.le⟩,
        rfl⟩))).continuousWithinAt
    · intro p hp; have hpM := mem_movingDomain_iff.mp hp
      obtain ⟨U, hU_open, hU_sub, _, hΨx_U, _, _⟩ := hΨ_open p.2 hpM.1
      have h1 := (hu_at_V p (mem_closedMovingSlice_iff.mpr ⟨hpM.1, hpM.2.1.le, hpM.2.2.le⟩)).1
      have h2 := (hu_at_V p (mem_closedMovingSlice_iff.mpr ⟨hpM.1, hpM.2.1.le, hpM.2.2.le⟩)).2
      have hΨx_c : ContinuousAt (fun p : ℝ × ℝ ↦ partialSpace Ψ (u p.1 p.2) p.2) p :=
        (hΨx_U.continuousAt (x := (u p.1 p.2, p.2)) (hU_open.mem_nhds
          (hU_sub ⟨Ioo_subset_Icc_self (hu_mem_oo p hp), rfl⟩))).comp_of_eq
          (h1.prodMk continuousAt_snd) rfl
      have hne := (hΨ_pos (u p.1 p.2) p.2 hpM.1 (hu_mem_oo p hp).1.le (hu_mem_oo p hp).2.le).ne'
      exact ((hΨx_c.neg.div (h2.pow 3) (pow_ne_zero 3 hne))).continuousWithinAt.congr
        (fun q hq ↦ (hu_space2_D q hq).2) (hu_space2_D p hp).2
  have hint_Ψt_Icc : ∀ a' b' t, 0 < t → X₀ t ≤ a' → a' < b' → b' ≤ X₁ t →
      (∫ ξ in a'..b', partialTime Ψ ξ t) =
        (partialSpace Ψ b' t / (Ψ b' t) ^ 2 + σ * b') -
          (partialSpace Ψ a' t / (Ψ a' t) ^ 2 + σ * a') := by
    intro a' b' t ht ha' hab hb'
    obtain ⟨U, _, hU_sub, hΨ_U, hΨx_U, hΨt_U, hΨ_diff_U⟩ := hΨ_open t ht
    have hsub : Icc a' b' ⊆ Icc (X₀ t) (X₁ t) := Icc_subset_Icc ha' hb'
    have hF_cont : ContinuousOn (fun ξ ↦ partialSpace Ψ ξ t / (Ψ ξ t) ^ 2 + σ * ξ) (Icc a' b') :=
      ((hΨx_U.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ hU_sub ⟨hsub hξ, rfl⟩).div
        ((hΨ_U.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦ hU_sub ⟨hsub hξ,
          rfl⟩).pow 2)
        fun ξ hξ ↦ pow_ne_zero 2 (hΨ_pos ξ t ht (hsub hξ).1 (hsub hξ).2).ne').add
        (continuousOn_const.mul continuousOn_id)
    have hF_deriv : ∀ ξ ∈ Ioo a' b',
        HasDerivAt (fun η ↦ partialSpace Ψ η t / (Ψ η t) ^ 2 + σ * η) (partialTime Ψ ξ t) ξ := by
      intro ξ hξ
      have hξ_oo : ξ ∈ Ioo (X₀ t) (X₁ t) := ⟨lt_of_le_of_lt ha' hξ.1, lt_of_lt_of_le hξ.2 hb'⟩
      have hp_reg := (isClassicalReciprocalRegOn_iff.mp hΨ_reg).2.2.2.2 (ξ, t)
        (mem_reciprocalDomain_iff.mpr ⟨ht, hξ_oo.1, hξ_oo.2⟩)
      have hev : (fun η ↦ -partialSpace (fun η' τ ↦ (Ψ η' τ)⁻¹) η t) =ᶠ[𝓝 ξ]
          fun η ↦ partialSpace Ψ η t / (Ψ η t) ^ 2 :=
        (isOpen_Ioo.eventually_mem hξ_oo).mono fun η hη ↦ by
          have hd := (hΨ_diff_U (η, t) (hU_sub ⟨Ioo_subset_Icc_self hη, rfl⟩)).1
          have hne := (hΨ_pos η t ht hη.1.le hη.2.le).ne'
          dsimp only
          rw [← partialSpace_neg, partialSpace_neg_inv Ψ η t hd hne]
      have h1 : HasDerivAt (fun η ↦ partialSpace Ψ η t / (Ψ η t) ^ 2)
          (partialSpace2 (fun η' τ ↦ -(Ψ η' τ)⁻¹) ξ t) ξ := by
        have h_inv_d := hp_reg.2.2.2.neg
        rw [partialSpace2_apply]
        have hfn : deriv (fun η ↦ -(Ψ η t)⁻¹) =
            fun η ↦ -partialSpace (fun η' τ ↦ (Ψ η' τ)⁻¹) η t :=
          funext fun η ↦ by rw [partialSpace_apply]; exact deriv.neg
        rw [hfn]
        exact h_inv_d.hasDerivAt.congr_of_eventuallyEq hev.symm
      exact (h1.add (by simpa using (hasDerivAt_id ξ).const_mul σ)).congr_deriv
        (h8a ξ t ht hξ_oo.1 hξ_oo.2).symm
    have hint : IntervalIntegrable (fun ξ ↦ partialTime Ψ ξ t) volume a' b' :=
      ((hΨt_U.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦
        hU_sub ⟨hsub hξ, rfl⟩).mono (uIcc_of_le hab.le ▸ subset_rfl)).intervalIntegrable
    exact integral_eq_sub_of_hasDerivAt_Ioo hab hF_cont hF_deriv hint
  have h3a : ∀ z t, 0 < t → 0 < z → z < s t →
      partialTime u z t = partialSpace2 u z t - σ * u z t * partialSpace u z t :=
        fun z t ht hz0 hzs ↦ by
    have hp : (z, t) ∈ movingDomain s := mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩
    have hu_oo := hu_mem_oo (z, t) hp
    exact inverse_reciprocal_pde_P2_1 σ Ψ X₀ u z t
      (hΨ_pos (X₀ t) t ht le_rfl (hX_lt t ht).le).ne' (huz z t ht hz0.le hzs.le)
      (hu_space2_D (z, t) hp).2 (hu_time_D (z, t) hp).2
      (hint_Ψt_Icc (X₀ t) (u z t) t ht le_rfl hu_oo.1 hu_oo.2.le)
      (by rw [(hX0_deriv t ht).1.deriv])
  have h3b : ∀ t, 0 < t → u (s t) t = (2 / σ) * (L t / w_m t) * deriv s t := fun t ht ↦
    inverse_reciprocal_stefan_P2_2 σ L w_m Ψ X₀ X₁ u s t hσ (hL_pos t ht).ne'
      (hwm_pos t ht).ne' (hΨ_pos (X₀ t) t ht le_rfl (hX_lt t ht).le).ne'
      (hΨ_pos (X₁ t) t ht (hX_lt t ht).le le_rfl).ne' (hu_bdry t ht).2
      (hs_hasDeriv t ht).deriv (hint_Ψt_Icc (X₀ t) (X₁ t) t ht le_rfl (hX_lt t ht) le_rfl)
      (by rw [(hX0_deriv t ht).1.deriv]) (by rw [(hX1_hasDeriv t ht).deriv])
  have h3c : ∀ t, 0 < t → DifferentiableAt ℝ (fun ξ ↦ u ξ t) (s t) ∧
      partialSpace u (s t) t = -(2 / σ) * (deriv w_m t / w_m t) +
        (σ / 2) * (u (s t) t) ^ 2 * (1 - w_m t / L t) := fun t ht ↦
    ⟨(hu_space_Icc (s t) t ht (hs_pos t ht).le le_rfl).differentiableAt,
      inverse_reciprocal_boundary_P2_3 σ L w_m Ψ X₁ u s t hσ (hL_pos t ht).ne'
        (hwm_pos t ht).ne' (hΨ_pos (X₁ t) t ht (hX_lt t ht).le le_rfl).ne'
        (h8c t ht) (hu_bdry t ht).2
        (by rw [huz (s t) t ht (hs_pos t ht).le le_rfl, (hu_bdry t ht).2])⟩
  have hint_logV : ∀ t, 0 < t → IntervalIntegrable (fun ξ ↦ u ξ t) volume 0 (s t) ∧
      (σ / 2) * (∫ ξ in (0 : ℝ)..(s t), u ξ t) = Real.log (w_m 0 / w_m t) +
        ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (u 0 τ) ^ 2 - (σ / 2) * partialSpace u 0 τ) := by
    intro t ht
    have hu_slice : ContinuousOn (Function.uncurry u) (closedMovingSlice s) := fun p hp ↦
      (hu_at_V p hp).1.continuousWithinAt
    have hint_u : IntervalIntegrable (fun ξ ↦ u ξ t) volume 0 (s t) :=
      (hu_slice.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦
        mem_closedMovingSlice_iff.mpr ⟨ht, (uIcc_of_le (hs_pos t ht).le ▸ hξ).1,
          (uIcc_of_le (hs_pos t ht).le ▸ hξ).2⟩).intervalIntegrable
    let fd : ℝ → ℝ := fun τ ↦ (σ ^ 2 / 4) * (u 0 τ) ^ 2 - (σ / 2) * partialSpace u 0 τ
    have hfd_eq : ∀ τ, 0 < τ → fd τ = (σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ) :=
      fun τ hτ ↦ by dsimp only [fd]; rw [huz 0 τ hτ le_rfl (hs_pos τ hτ).le, (hu_bdry τ hτ).1]
    have hfd_int : IntervalIntegrable fd volume 0 t :=
      (h8d_int t ht).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun τ hτ ↦ (hfd_eq τ (uIoc_of_le ht.le ▸ hτ).1).symm))
    let G : ℝ → ℝ := fun τ ↦ (σ / 2) * (∫ ξ in (0 : ℝ)..(s τ), u ξ τ) + Real.log (w_m τ)
    have hs0 : s 0 = 0 := by simp [s, inverseReciprocalBoundaryS_apply, hX0_zero, hX1_zero]
    have hG0 : G 0 = Real.log (w_m 0) := by simp [G, hs0]
    have hG_Icc : ContinuousOn G (Icc 0 t) := by
      refine continuousOn_Icc_of_Ioc_of_tendsto ht (((continuousOn_const.mul
        (continuousOn_intervalIntegral_moving_total continuousOn_const
          (fun τ hτ ↦ (hs_diff τ hτ).continuousAt.continuousWithinAt)
          (fun τ hτ ↦ (hs_pos τ hτ).le)
          (hu_slice.mono fun _ hq ↦ mem_closedMovingSlice_iff.mpr hq))).add
        ((show ContinuousOn w_m (Ioi 0) from fun τ hτ ↦
          (hwm_diff τ hτ).continuousAt.continuousWithinAt).log
          fun τ hτ ↦ (hwm_pos τ hτ).ne')).mono Ioc_subset_Ioi_self) ?_
      rcases hΨ_bound0 with ⟨δ₀, C₀, hδ₀, hΨb⟩
      have hX0_t0 : Tendsto X₀ (𝓝[>] 0) (𝓝 0) := by
        simpa [hX0_zero] using hX0_cont0.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      have hX1_t0 : Tendsto X₁ (𝓝[>] 0) (𝓝 0) := by
        simpa [hX1_zero] using hX1_cont0.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      obtain ⟨δ₁, hδ₁, hX_b⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hX0_t0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).and
          (hX1_t0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)))
      set δ' := min δ₀ δ₁; have hδ'_pos : 0 < δ' := lt_min hδ₀ hδ₁
      have hs_t0 : Tendsto s (𝓝[>] 0) (𝓝 0) := by
        have h_bnd : ∀ᶠ τ in 𝓝[>] 0, ‖s τ‖ ≤ max C₀ 0 * |X₁ τ - X₀ τ| := by
          filter_upwards [Ioo_mem_nhdsGT hδ₀] with τ hτ
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := X₀ τ) (b := X₁ τ)
            (f := fun ξ ↦ Ψ ξ τ) (C := max C₀ 0) fun ξ hξ ↦
              le_trans (hΨb ξ τ hτ.1 hτ.2 (uIoc_subset_uIcc hξ)) (le_max_left _ _)
          simpa [s, inverseReciprocalBoundaryS_apply] using hle
        have hupper : Tendsto (fun τ ↦ max C₀ 0 * |X₁ τ - X₀ τ|) (𝓝[>] 0) (𝓝 0) := by
          simpa using (continuous_abs.continuousAt.tendsto.comp (hX1_t0.sub hX0_t0)).const_mul
            (max C₀ 0)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) h_bnd
      have hu_b : ∀ ξ τ, 0 < τ → τ < δ' → ξ ∈ uIcc 0 (s τ) → ‖u ξ τ‖ ≤ 1 := fun ξ τ hτ0 hτδ hξ ↦ by
        have hball_mem : τ ∈ Metric.ball 0 δ₁ := by
          simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hτ0] using
            lt_of_lt_of_le hτδ (min_le_right _ _)
        have hball := hX_b ⟨hball_mem, hτ0⟩
        have hm := inverseReciprocalFieldU_mem_Icc (hX_lt τ hτ0).le (hΨ_Icc τ hτ0).1
          (hΨ_Icc τ hτ0).2 ((uIcc_of_le (hs_pos τ hτ0).le).subset hξ).1
          ((uIcc_of_le (hs_pos τ hτ0).le).subset hξ).2
        rw [Real.norm_eq_abs, abs_le]
        change dist (X₀ τ) 0 < 1 ∧ dist (X₁ τ) 0 < 1 at hball
        rw [Real.dist_eq, sub_zero] at hball
        have hb1 := abs_lt.mp hball.1
        have hb2 := abs_lt.mp hball.2
        exact ⟨by linarith [hb1.1, hm.1], by linarith [hb2.2, hm.2]⟩
      rw [hG0]; simpa using (tendsto_const_nhds.mul
        (tendsto_intervalIntegral_zero_of_endpoint_tendsto_zero hs_t0 hδ'_pos hu_b)).add
        ((Real.continuousAt_log hwm0.ne').tendsto.comp
          (hwm_cont0.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)))
    have hG_deriv : ∀ τ ∈ Ioo (0 : ℝ) t, HasDerivAt G (fd τ) τ := fun τ hτ ↦ by
      obtain ⟨V, hV_open, hV_sub, hu_V, hut_V, hV_d⟩ := hV_at τ hτ.1
      have h_leib : HasDerivAt (fun τ' ↦ ∫ ξ in (0 : ℝ)..(s τ'), u ξ τ')
          (u (s τ) τ * deriv s τ + ∫ ξ in (0 : ℝ)..(s τ), partialTime u ξ τ) τ :=
        (hasDerivAt_intervalIntegral_moving_right hV_open
          (fun q hq ↦ hV_sub ⟨uIcc_subset_Icc ⟨le_rfl, (hs_pos τ hτ.1).le⟩
            ⟨(hs_pos τ hτ.1).le, le_rfl⟩ hq.1, hq.2⟩)
          (hs_diff τ hτ.1).hasDerivAt hu_V hut_V fun q hq ↦
            hasDerivAt_partialTime (hV_d q hq).2.2.2.differentiableAt).congr_deriv (by ring)
      have hint_ut : IntervalIntegrable (fun ξ ↦ partialTime u ξ τ) volume 0 (s τ) :=
        (hut_V.comp (continuous_id.prodMk continuous_const).continuousOn fun ξ hξ ↦
          hV_sub ⟨uIcc_subset_Icc ⟨le_rfl, (hs_pos τ hτ.1).le⟩
            ⟨(hs_pos τ hτ.1).le, le_rfl⟩ hξ, rfl⟩).intervalIntegrable
      have huz_cont : ContinuousOn (fun η ↦ partialSpace u η τ) (Icc 0 (s τ)) := by
        have h1 : ContinuousOn (fun η ↦ 1 / Ψ (u η τ) τ) (Icc 0 (s τ)) := fun η hη ↦ by
          have hcomp : ContinuousAt (fun ξ ↦ Ψ (u ξ τ) τ) η :=
            (hu_at_V (η, τ) (mem_closedMovingSlice_iff.mpr ⟨hτ.1, hη.1, hη.2⟩)).2.comp_of_eq
              (continuousAt_id.prodMk continuousAt_const) rfl
          exact ((continuousAt_const (y := (1 : ℝ))).div hcomp
            (hV_d (η, τ) (hV_sub ⟨hη, rfl⟩)).2.1).continuousWithinAt
        exact h1.congr fun η hη ↦ huz η τ hτ.1 hη.1 hη.2
      have h_aux22 := burgers_integral_identity_aux22_Ioo σ u s 0 τ (hs_pos τ hτ.1)
        (hu_slice.comp (continuousOn_id.prodMk continuousOn_const) fun ξ hξ ↦
          mem_closedMovingSlice_iff.mpr ⟨hτ.1, hξ.1, hξ.2⟩)
        huz_cont
        (fun ξ hξ ↦ h3a ξ τ hτ.1 hξ.1 hξ.2)
        (fun ξ hξ ↦ (hu_space_Icc ξ τ hτ.1 hξ.1.le hξ.2.le).differentiableAt)
        (fun ξ hξ ↦ (hu_space2_D (ξ, τ) (mem_movingDomain_iff.mpr ⟨hτ.1, hξ.1, hξ.2⟩)).1)
        hint_ut
      have h_alg : (σ / 2) * (u (s τ) τ * deriv s τ + ∫ ξ in (0 : ℝ)..(s τ), partialTime u ξ τ) +
          deriv w_m τ / w_m τ = fd τ := by
        have hds : deriv s τ = (σ / 2) * u (s τ) τ * (w_m τ / L τ) := by
          have hb := h3b τ hτ.1
          field_simp [hσ, (hL_pos τ hτ.1).ne', (hwm_pos τ hτ.1).ne'] at hb ⊢; linarith
        rw [h_aux22, hds, (h3c τ hτ.1).2]
        dsimp only [fd]
        field_simp [hσ, (hL_pos τ hτ.1).ne', (hwm_pos τ hτ.1).ne']; ring
      exact ((h_leib.const_mul (σ / 2)).add
        ((hwm_diff τ hτ.1).hasDerivAt.log (hwm_pos τ hτ.1).ne')).congr_deriv h_alg
    have h_ftc := integral_eq_sub_of_hasDerivAt_Ioo ht hG_Icc hG_deriv hfd_int
    rw [hG0] at h_ftc; dsimp only [G] at h_ftc
    exact ⟨hint_u, by linarith [Real.log_div hwm0.ne' (hwm_pos t ht).ne', h_ftc]⟩
  exact ⟨hs_pos, hs_diff, hu_reg, h3a, h3b, h3c, hu_bdry, huz, hint_logV,
    by simp [s, inverseReciprocalBoundaryS_apply, hX0_zero, hX1_zero]⟩

/-- **Theorem 2.8** (`\label{defu}`, `\label{defz}`, `main.tex:363-413`): maps any solution
`(Ψ, X₀, X₁)` of `(P_3)` satisfying positivity and local neighborhood regularity to a full
8-conjunct solution `(u, s)` of `(P_2)`. -/
theorem theorem_2_8_reciprocal_to_P2 (σ : ℝ) (L v w_m : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ)
    (hσ : σ ≠ 0) (hadm : IsAdmissibleStefanCoeffs L v w_m)
    (hwm0 : 0 < w_m 0) (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0)
    (hp3 : IsProblemP3Solution σ L v w_m Ψ X₀ X₁)
    (hX0_zero : X₀ 0 = 0) (hX1_zero : X₁ 0 = 0)
    (hΨ_pos : ∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → 0 < Ψ x t)
    (hΨ_open : ∀ t, 0 < t → ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Icc (X₀ t) (X₁ t) ×ˢ {t}) ⊆ U ∧
      ContinuousOn (Function.uncurry Ψ) U ∧ ContinuousOn (Function.uncurry (partialSpace Ψ)) U ∧
      ContinuousOn (Function.uncurry (partialTime Ψ)) U ∧
      ∀ q ∈ U, DifferentiableAt ℝ (fun ξ ↦ Ψ ξ q.2) q.1 ∧ DifferentiableAt ℝ (fun τ ↦ Ψ q.1 τ) q.2)
    (hΨ_bound0 : ∃ δ C, 0 < δ ∧ ∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc (X₀ τ) (X₁ τ) → ‖Ψ ξ τ‖ ≤ C) :
    IsProblemP2Solution σ L v w_m (inverseReciprocalFieldU Ψ X₀ X₁)
      (inverseReciprocalBoundaryS Ψ X₀ X₁) := by
  rcases isProblemP3Core_iff.mp (isProblemP3Solution_iff.mp hp3) with
    ⟨hX_lt, _, hΨ_reg, _, h8a, h8b, h8c, h8d, h8e⟩
  have h8b' : ∀ t, 0 < t → _ ∧ X₁ t = _ := fun t ht ↦
    ⟨(h8b t ht).1, by simpa [zero_add] using (h8b t ht).2⟩
  have h8e' : ∀ t, 0 < t → _ ∧ X₀ t = _ := fun t ht ↦
    ⟨(h8e t ht).1, by simpa [zero_add] using (h8e t ht).2⟩
  rcases inverseReciprocal_P3_to_P2_core σ L w_m Ψ X₀ X₁ hσ hwm0 hwm_cont0
    (fun t ht ↦ hadm.L_pos ht) hadm.continuousOn_L (fun t ht ↦ hadm.wm_pos ht)
    (fun t ht ↦ hadm.differentiableAt_wm ht) hX_lt hΨ_reg h8a h8b' h8c
    (fun t ht ↦ (h8d t ht).1) h8e' hX0_zero hX1_zero hΨ_pos hΨ_open hΨ_bound0 with
    ⟨hs_pos, hs_diff, hu_reg, h3a, h3b, h3c, hu_bdry, huz, hlogV, hs0⟩
  rw [isProblemP2Solution_iff]
  refine ⟨hs_pos, hs_diff, hu_reg, h3a, h3b, h3c, fun t ht ↦ ⟨(hlogV t ht).1, ?_⟩, hs0⟩
  exact inverse_reciprocal_integral_P2_4 σ L v w_m Ψ X₀ X₁ _ _ t ht hσ hadm hwm0 hp3
    (fun τ hτ ↦ (hs_pos τ hτ).le) (fun τ hτ ↦ (hu_bdry τ hτ).1) huz (hlogV t ht).2

/-- Concrete non-vacuity witness for `theorem_2_8_reciprocal_to_P2` using the `((1/2) x^2 + 1)⁻¹`
model from `theorem_2_6_printed_P3_4_hypotheses_inhabited`. -/
theorem exists_problemP3_to_problemP2_solution :
    ∃ (σ : ℝ) (L v w_m : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X₀ X₁ : ℝ → ℝ),
      IsAdmissibleStefanCoeffs L v w_m ∧ 0 < w_m 0 ∧
      IsProblemP3Solution σ L v w_m Ψ X₀ X₁ ∧
      IsProblemP2Solution σ L v w_m (inverseReciprocalFieldU Ψ X₀ X₁)
        (inverseReciprocalBoundaryS Ψ X₀ X₁) := by
  obtain ⟨hadm, hwm0, hp3⟩ := isProblemP3Solution_quadInv_model
  let w_m : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2) * t - (1 / 2) * Real.log ((1 / 2) * t ^ 2 + 1))
  let Ψ : ℝ → ℝ → ℝ := fun x _t ↦ ((1 / 2) * x ^ 2 + 1)⁻¹
  have hq_pos : ∀ x : ℝ, 0 < (1 / 2) * x ^ 2 + 1 := fun x ↦ by positivity
  have hq_ne : ∀ x : ℝ, (1 / 2) * x ^ 2 + 1 ≠ 0 := fun x ↦ (hq_pos x).ne'
  have hq_d : ∀ x : ℝ, HasDerivAt (fun ξ : ℝ ↦ (1 / 2) * ξ ^ 2 + 1) x x := fun x ↦ by
    convert (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).add (hasDerivAt_const x (1 : ℝ))) using 1
    ring
  have hwm_cont : Continuous w_m := by fun_prop
  have hΨ_cont : Continuous (Function.uncurry Ψ) :=
    Continuous.inv₀ (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 / 2) * p.1 ^ 2 + 1)
      fun p ↦ hq_ne p.1
  have hΨx_cont : Continuous (Function.uncurry (partialSpace Ψ)) := by
    have hfn : Function.uncurry (partialSpace Ψ) =
        fun p : ℝ × ℝ ↦ -p.1 / ((1 / 2) * p.1 ^ 2 + 1) ^ 2 :=
      funext fun p ↦ by
        dsimp only [Function.uncurry]; rw [partialSpace_apply]
        exact ((hq_d p.1).inv (hq_ne p.1)).deriv
    rw [hfn]
    exact Continuous.div (by fun_prop : Continuous fun p : ℝ × ℝ ↦ -p.1)
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((1 / 2) * p.1 ^ 2 + 1) ^ 2)
      fun p ↦ pow_ne_zero 2 (hq_ne p.1)
  have hΨt_cont : Continuous (Function.uncurry (partialTime Ψ)) := by
    have hfn : Function.uncurry (partialTime Ψ) = fun _ : ℝ × ℝ ↦ (0 : ℝ) :=
      funext fun p ↦ by
        dsimp only [Function.uncurry]; rw [partialTime_apply]; exact deriv_const p.2 _
    rw [hfn]
    exact continuous_const
  refine ⟨1, _, _, _, _, _, _, hadm, hwm0, hp3, theorem_2_8_reciprocal_to_P2 1 _ _ _ Ψ _ _
    one_ne_zero hadm hwm0 hwm_cont.continuousWithinAt hp3 rfl rfl
    (fun x _ _ _ _ ↦ inv_pos.mpr (hq_pos x))
    (fun _ _ ↦ ⟨univ, isOpen_univ, subset_univ _, Continuous.continuousOn hΨ_cont,
      Continuous.continuousOn hΨx_cont, Continuous.continuousOn hΨt_cont,
      fun p _ ↦ ⟨((hq_d p.1).inv (hq_ne p.1)).differentiableAt, differentiableAt_const _⟩⟩)
    ⟨1, 1, zero_lt_one, fun ξ _ _ _ _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hq_pos ξ)), inv_le_one_iff₀]
      right; have : 0 ≤ (1 / 2 : ℝ) * ξ ^ 2 := by positivity
      linarith⟩⟩

end Papers.arxiv_2501_08746
