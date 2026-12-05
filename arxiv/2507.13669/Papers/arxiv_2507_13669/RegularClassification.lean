module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Rafael López, "A Note on Helicoidal Singular Minimal
Surfaces", arXiv:2507.13669 (2025-07-18), https://arxiv.org/abs/2507.13669v1.
Original paper copyright (c) 2025 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2507_13669/README.md. -/

public import Papers.arxiv_2507_13669.Classification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regular-Curve Classification of Helicoidal Singular Minimal Surfaces

General non-unit-speed $C^2$ regular profile curve corollaries (`0 < x'² + z'²`) for Proposition
2.1 and Theorem 1.1, proved via local arc-length reparametrization:

1. **Vertical-axis rigidity**:
   `Papers.arxiv_2507_13669.pitch_eq_zero_of_isSingularMinimalOn_zAxis_of_regular`.
2. **Full classification**:
   `Papers.arxiv_2507_13669.helicoidal_classification_of_isSingularMinimalOn_of_regular`.

## Main declarations

- `Papers.arxiv_2507_13669.pitch_eq_zero_of_isSingularMinimalOn_zAxis_of_regular`.
- `Papers.arxiv_2507_13669.helicoidal_classification_of_isSingularMinimalOn_of_regular`.

## Source correspondence

Corresponds to Proposition 2.1 (`\label{pr1}`, lines 163–189) and Theorem 1.1 (`\label{t1}`,
lines 102–104 and 191–235) of
`helicoidal-singular-for-arxiv.tex`, extended from unit-speed
profile curves (`x'² + z'² = 1`) to arbitrary $C^2$ regular planar profile curves (`0 < x'² + z'²`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_13669

open Function Matrix MeasureTheory ParametricSurface Set WithLp
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Local arc-length reparametrization helpers -/

section ReparamHelpers

private lemma exists_unitSpeed_local_reparam {x z : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I)
    (hreg : ∀ s ∈ I, 0 < deriv x s ^ 2 + deriv z s ^ 2) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ δ > 0, ∃ τ : ℝ → ℝ,
      τ 0 = s₀ ∧ ContDiffOn ℝ 2 τ (Ioo (-δ) δ) ∧ MapsTo τ (Ioo (-δ) δ) I ∧
      (∀ u ∈ Ioo (-δ) δ, 0 < deriv τ u) ∧
      (∀ u ∈ Ioo (-δ) δ, deriv (x ∘ τ) u ^ 2 + deriv (z ∘ τ) u ^ 2 = 1) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI s₀ hs₀
  let B := Metric.ball s₀ r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hdx1 : ContDiffOn ℝ 1 (deriv x) B := (hx.mono hball).deriv_of_isOpen hB_open (by norm_num)
  have hdz1 : ContDiffOn ℝ 1 (deriv z) B := (hz.mono hball).deriv_of_isOpen hB_open (by norm_num)
  let g : ℝ → ℝ := fun u ↦ √(deriv x u ^ 2 + deriv z u ^ 2)
  have hg1 : ContDiffOn ℝ 1 g B :=
    ((hdx1.pow 2).add (hdz1.pow 2)).sqrt fun u hu ↦ (hreg u (hball hu)).ne'
  let L : ℝ → ℝ := fun u ↦ ∫ t in s₀..u, g t
  have hL_deriv : ∀ u ∈ B, HasDerivAt L (g u) u := fun u hu ↦ by
    have huicc : uIcc s₀ u ⊆ B :=
      (convex_ball s₀ r).isPreconnected.ordConnected.uIcc_subset (Metric.mem_ball_self hr) hu
    have hg_cont : ContinuousOn g B := hg1.continuousOn
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono huicc).intervalIntegrable)
      (hg_cont.stronglyMeasurableAtFilter hB_open u hu)
      (hg_cont.continuousAt (hB_open.mem_nhds hu))
  have hL_cont2 : ContDiffOn ℝ 2 L B := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hB_open]
    refine ⟨fun u hu ↦ (hL_deriv u hu).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    exact hg1.congr fun u hu ↦ (hL_deriv u hu).deriv
  have hL_at : ContDiffAt ℝ 2 L s₀ :=
    hL_cont2.contDiffAt (hB_open.mem_nhds (Metric.mem_ball_self hr))
  have hL'_at : HasDerivAt L (g s₀) s₀ := hL_deriv s₀ (Metric.mem_ball_self hr)
  have hg0_pos : 0 < g s₀ := Real.sqrt_pos.mpr (hreg s₀ hs₀)
  have hL_fderiv : HasFDerivAt L
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (g s₀) hg0_pos.ne') : ℝ →L[ℝ] ℝ) s₀ :=
    hL'_at.hasFDerivAt_equiv hg0_pos.ne'
  let τ : ℝ → ℝ := hL_at.localInverse hL_fderiv (by norm_num)
  have hLs₀ : L s₀ = 0 := by simp [L]
  have hτ_0 : τ 0 = s₀ := by
    simpa [hLs₀] using hL_at.localInverse_apply_image hL_fderiv (by norm_num)
  have hτ_at : ContDiffAt ℝ 2 τ 0 := by
    simpa [hLs₀] using hL_at.to_localInverse hL_fderiv (by norm_num)
  have hL_strictF := hL_at.hasStrictFDerivAt hL_fderiv (by norm_num)
  have hev_rinv : ∀ᶠ u in 𝓝 0, L (τ u) = u := by
    simpa [τ, ContDiffAt.localInverse, hLs₀] using hL_strictF.eventually_right_inverse
  have hev_mem : ∀ᶠ u in 𝓝 0, τ u ∈ B :=
    hτ_at.continuousAt.eventually (hB_open.mem_nhds (by rw [hτ_0]; exact Metric.mem_ball_self hr))
  have hev_c2 : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ 2 τ u := hτ_at.eventually (by simp)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.mp (hev_rinv.and (hev_mem.and hev_c2))
  have hIoo_eq : Ioo (-δ) δ = Metric.ball (0 : ℝ) δ := by
    ext u
    simp [Metric.mem_ball, abs_lt]
  refine ⟨δ, hδ, τ, hτ_0, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [hIoo_eq] at hu
    exact (hδ_prop hu).2.2.contDiffWithinAt
  · intro u hu
    rw [hIoo_eq] at hu
    exact hball (hδ_prop hu).2.1
  · intro u hu
    rw [hIoo_eq] at hu
    have hτu := (hδ_prop hu).2.2.differentiableAt (by norm_num) |>.hasDerivAt
    have hcomp := (hL_deriv (τ u) (hδ_prop hu).2.1).comp u hτu
    have hev_id : (fun y ↦ L (τ y)) =ᶠ[𝓝 u] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with y hy
      exact (hδ_prop hy).1
    have hprod : g (τ u) * deriv τ u = 1 :=
      hcomp.unique ((hasDerivAt_id u).congr_of_eventuallyEq hev_id)
    have hg_pos : 0 < g (τ u) := Real.sqrt_pos.mpr (hreg (τ u) (hball (hδ_prop hu).2.1))
    nlinarith
  · intro u hu
    rw [hIoo_eq] at hu
    have hτu_d := ((hδ_prop hu).2.2.differentiableAt (by norm_num)).hasDerivAt
    have hxu := (hx.contDiffAt (hI.mem_nhds (hball (hδ_prop hu).2.1))).differentiableAt
      (by norm_num) |>.hasDerivAt
    have hzu := (hz.contDiffAt (hI.mem_nhds (hball (hδ_prop hu).2.1))).differentiableAt
      (by norm_num) |>.hasDerivAt
    have hcomp := (hL_deriv (τ u) (hδ_prop hu).2.1).comp u hτu_d
    have hev_id : (fun y ↦ L (τ y)) =ᶠ[𝓝 u] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with y hy
      exact (hδ_prop hy).1
    have hprod : g (τ u) * deriv τ u = 1 :=
      hcomp.unique ((hasDerivAt_id u).congr_of_eventuallyEq hev_id)
    have hg_sq : g (τ u) ^ 2 = deriv x (τ u) ^ 2 + deriv z (τ u) ^ 2 :=
      Real.sq_sqrt (hreg (τ u) (hball (hδ_prop hu).2.1)).le
    rw [(hxu.comp u hτu_d).deriv, (hzu.comp u hτu_d).deriv]
    calc
      (deriv x (τ u) * deriv τ u) ^ 2 + (deriv z (τ u) * deriv τ u) ^ 2
          = (deriv x (τ u) ^ 2 + deriv z (τ u) ^ 2) * deriv τ u ^ 2 := by ring
      _ = (g (τ u) * deriv τ u) ^ 2 := by rw [← hg_sq]; ring
      _ = 1 := by rw [hprod, one_pow]

private lemma isSingularMinimalOn_comp_localReparam {x z τ : ℝ → ℝ} {I Ir : Set ℝ}
    {h α : ℝ} {v : ℝ³} (hI : IsOpen I) (hIr : IsOpen Ir)
    (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I)
    (hτ_c2 : ContDiffOn ℝ 2 τ Ir) (hτ_maps : MapsTo τ Ir I)
    (hτ_pos : ∀ u ∈ Ir, 0 < deriv τ u)
    (hsm : IsSingularMinimalOn (helicoidalParam x z h) α v
      {p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace v}) :
    IsSingularMinimalOn (helicoidalParam (x ∘ τ) (z ∘ τ) h) α v
      {q : ℝ² | q 0 ∈ Ir ∧ helicoidalParam (x ∘ τ) (z ∘ τ) h q ∈ halfSpace v} := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ² := EuclideanSpace.single 0 1
  let e1 : ℝ² := EuclideanSpace.single 1 1
  let φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![τ (q 0), q 1]
  have hφ_sum : φ = fun r : ℝ² ↦ τ (P0 r) • e0 + P1 r • e1 := by
    funext r; ext k; fin_cases k <;> simp [φ, P0, P1, e0, e1]
  let Ur : Set ℝ² := {q : ℝ² | q 0 ∈ Ir ∧ helicoidalParam (x ∘ τ) (z ∘ τ) h q ∈ halfSpace v}
  let U : Set ℝ² := {p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace v}
  have hcomp_eq : helicoidalParam (x ∘ τ) (z ∘ τ) h = helicoidalParam x z h ∘ φ := by
    funext q; ext k; fin_cases k <;> simp [φ]
  have hmaps : MapsTo φ Ur U := fun q ⟨hqI, hqH⟩ ↦ by
    refine ⟨by simpa [φ] using hτ_maps hqI, ?_⟩
    have : helicoidalParam x z h (φ q) = helicoidalParam (x ∘ τ) (z ∘ τ) h q :=
      (congrFun hcomp_eq q).symm
    rwa [this]
  have hσ_c2 : ∀ q ∈ Ur, ContDiffAt ℝ 2 (helicoidalParam x z h) (φ q) := fun q ⟨hqI, _⟩ ↦ by
    have hτq := hτ_maps hqI
    have hq0 : (φ q) 0 = τ (q 0) := rfl
    exact contDiffAt_helicoidalParam (hq0 ▸ hx.contDiffAt (hI.mem_nhds hτq))
      (hq0 ▸ hz.contDiffAt (hI.mem_nhds hτq))
  have hφ_c2 : ∀ q ∈ Ur, ContDiffAt ℝ 2 φ q := fun q ⟨hqI, _⟩ ↦ by
    rw [hφ_sum]
    have hτq := (hτ_c2.contDiffAt (hIr.mem_nhds hqI)).comp q ((P0.contDiff (n := 2)).contDiffAt)
    exact (hτq.smul contDiffAt_const).add ((P1.contDiff (n := 2)).contDiffAt.smul contDiffAt_const)
  have hdet : ∀ q ∈ Ur, (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ q)).det ≠ 0 := fun q ⟨hqI, _⟩ ↦ by
    have hτd := (hτ_c2.contDiffAt (hIr.mem_nhds hqI)).differentiableAt (by norm_num) |>.hasDerivAt
    have hτ0 : HasFDerivAt (fun r : ℝ² ↦ τ (P0 r)) (deriv τ (q 0) • P0) q :=
      hτd.comp_hasFDerivAt q (P0.hasFDerivAt (x := q))
    have hφd : HasFDerivAt φ ((deriv τ (q 0) • P0).smulRight e0 + P1.smulRight e1) q := by
      rw [hφ_sum]
      exact (hτ0.smul_const e0).add ((P1.hasFDerivAt (x := q)).smul_const e1)
    rw [hφd.fderiv, Matrix.det_fin_two]
    simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, P0, P1, e0, e1,
      EuclideanSpace.single] using (hτ_pos (q 0) hqI).ne'
  have hres : IsSingularMinimalOn (helicoidalParam x z h ∘ φ) α v Ur :=
    hsm.comp_reparam hmaps hσ_c2 hφ_c2 hdet
  dsimp only [Ur] at hres
  rw [← hcomp_eq] at hres
  exact hres

end ReparamHelpers

/-! ### General regular-curve corollaries for Proposition 2.1 and Theorem 1.1 -/

section RegularCorollaries

/-- **Vertical-axis rigidity (general regular-curve corollary).** Holds for any `C²` regular
planar profile curve `(x, 0, z)` (`0 < x'² + z'²`, not necessarily unit-speed). -/
theorem pitch_eq_zero_of_isSingularMinimalOn_zAxis_of_regular {x z : ℝ → ℝ} {I : Set ℝ} {h α : ℝ}
    (hI : IsOpen I) (hIne : I.Nonempty) (hx : ContDiffOn ℝ 2 x I) (hz : ContDiffOn ℝ 2 z I)
    (hreg : ∀ s ∈ I, 0 < deriv x s ^ 2 + deriv z s ^ 2) (hα : α ≠ 0)
    (hsm : IsSingularMinimalOn (helicoidalParam x z h) α (EuclideanSpace.single 2 1)
      {p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace (EuclideanSpace.single 2 1)}) :
    h = 0 := by
  obtain ⟨s₀, hs₀⟩ := hIne
  obtain ⟨δ, hδ, τ, _, hτ_c2, hτ_maps, hτ_pos, hus_τ⟩ :=
    exists_unitSpeed_local_reparam hI hx hz hreg hs₀
  have hsm_τ := isSingularMinimalOn_comp_localReparam hI isOpen_Ioo hx hz hτ_c2 hτ_maps hτ_pos hsm
  exact pitch_eq_zero_of_isSingularMinimalOn_zAxis isOpen_Ioo ⟨0, by linarith, by linarith⟩
    (hx.comp hτ_c2 hτ_maps) (hz.comp hτ_c2 hτ_maps) hus_τ hα hsm_τ

/-- **Classification of helicoidal singular minimal surfaces (general regular-curve corollary).**
Extends the classification to any `C²` regular planar profile curve `(x, 0, z)`
(`0 < x'² + z'²`, not necessarily unit-speed), without assuming `‖v‖ = 1`: the twist axis lies in
`{p | ⟪p, v⟫ = 0}`, `α = -1`, `x` is a nonzero constant `x₀`, `z' ≠ 0`, and the surface lies on
the circular cylinder `p 0 ^ 2 + p 1 ^ 2 = x₀ ^ 2`. -/
theorem helicoidal_classification_of_isSingularMinimalOn_of_regular {x z : ℝ → ℝ} {I : Set ℝ}
    {h α : ℝ} {v : ℝ³} (hI : IsOpen I) (hIc : IsPreconnected I) (hx : ContDiffOn ℝ 2 x I)
    (hz : ContDiffOn ℝ 2 z I) (hreg : ∀ s ∈ I, 0 < deriv x s ^ 2 + deriv z s ^ 2)
    (hh : h ≠ 0) (hα : α ≠ 0)
    (hUne : ({p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace v} : Set ℝ²).Nonempty)
    (hsm : IsSingularMinimalOn (helicoidalParam x z h) α v
      {p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace v}) :
    v 2 = 0 ∧ zAxis ⊆ {p : ℝ³ | ⟪p, v⟫ = 0} ∧ α = -1 ∧
      ∃ x₀ ≠ 0,
        (∀ s ∈ I, x s = x₀) ∧
        (∀ s ∈ I, deriv z s ≠ 0) ∧
        ∀ p : ℝ², p 0 ∈ I →
          helicoidalParam x z h p 0 ^ 2 + helicoidalParam x z h p 1 ^ 2 = x₀ ^ 2 := by
  let U : Set ℝ² := {p : ℝ² | p 0 ∈ I ∧ helicoidalParam x z h p ∈ halfSpace v}
  have hv_ne : v ≠ 0 := by
    obtain ⟨p₀, hp₀⟩ := hUne
    intro hv0
    have hh0 := hp₀.2
    rw [mem_halfSpace_iff, hv0, inner_zero_right] at hh0
    exact lt_irrefl 0 hh0
  have local_at : ∀ s1 ∈ I, ∀ t1 : ℝ, toLp 2 ![s1, t1] ∈ U →
      v 2 = 0 ∧ α = -1 ∧ x s1 ≠ 0 ∧ ∃ δ' > 0, ∀ s ∈ Ioo (s1 - δ') (s1 + δ'),
        s ∈ I ∧ x s = x s1 := by
    intro s1 hs1 t1 hmem1
    obtain ⟨δ, hδ, τ, hτ0, hτ_c2, hτ_maps, hτ_pos, hus_τ⟩ :=
      exists_unitSpeed_local_reparam hI hx hz hreg hs1
    let Ir := Ioo (-δ) δ
    let xr := x ∘ τ
    let zr := z ∘ τ
    let Ur : Set ℝ² := {q : ℝ² | q 0 ∈ Ir ∧ helicoidalParam xr zr h q ∈ halfSpace v}
    have hsm_τ := isSingularMinimalOn_comp_localReparam hI isOpen_Ioo hx hz hτ_c2 hτ_maps hτ_pos hsm
    have hUr_ne : Ur.Nonempty := by
      refine ⟨toLp 2 ![0, t1], by simp [Ir, hδ], ?_⟩
      have heq : helicoidalParam xr zr h (toLp 2 ![0, t1]) =
          helicoidalParam x z h (toLp 2 ![s1, t1]) := by
        ext k; fin_cases k <;> simp [xr, zr, hτ0]
      rw [heq]
      exact hmem1.2
    obtain ⟨hv2, _, hα_eq, x₀, hx₀_ne, hxr_const, _, _⟩ :=
      helicoidal_classification_of_isSingularMinimalOn isOpen_Ioo isPreconnected_Ioo
        (hx.comp hτ_c2 hτ_maps) (hz.comp hτ_c2 hτ_maps) hus_τ hh hα hUr_ne hsm_τ
    have hx₀_eq : x s1 = x₀ := by
      rw [← hτ0]
      exact hxr_const 0 ⟨by linarith, by linarith⟩
    have hτ_open : ∀ᶠ s in 𝓝 s1, ∃ u ∈ Ir, τ u = s := by
      have h0_mem : (0 : ℝ) ∈ Ir := ⟨by linarith, by linarith⟩
      have hτ_at0 := hτ_c2.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)
      have hτ_fderiv : HasStrictFDerivAt τ
          (ContinuousLinearEquiv.unitsEquivAut ℝ
            (Units.mk0 (deriv τ 0) (hτ_pos 0 h0_mem).ne') : ℝ →L[ℝ] ℝ) 0 :=
        hτ_at0.hasStrictFDerivAt
          ((hτ_at0.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt_equiv
            (hτ_pos 0 h0_mem).ne') (by norm_num)
      have hmap : Filter.map τ (𝓝 0) = 𝓝 s1 := by
        rw [← hτ0]
        exact hτ_fderiv.map_nhds_eq_of_equiv
      have hev : ∀ᶠ u in 𝓝 0, u ∈ Ir := isOpen_Ioo.mem_nhds h0_mem
      rw [← hmap, Filter.eventually_map]
      exact hev.mono fun u hu ↦ ⟨u, hu, rfl⟩
    obtain ⟨δ', hδ', hδ'_prop⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hI.mem_nhds hs1) hτ_open)
    refine ⟨hv2, hα_eq, hx₀_eq.symm ▸ hx₀_ne, δ', hδ', fun s hs ↦ ?_⟩
    have hs_ball : s ∈ Metric.ball s1 δ' := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hsI, u, hu, rfl⟩ := hδ'_prop hs_ball
    exact ⟨hsI, (hxr_const u hu).trans hx₀_eq.symm⟩
  obtain ⟨p₀, hp₀⟩ := hUne
  have hp₀' : toLp 2 ![p₀ 0, p₀ 1] ∈ U := by
    have : toLp 2 ![p₀ 0, p₀ 1] = p₀ := by ext k; fin_cases k <;> rfl
    rwa [this]
  obtain ⟨hv2, hα_eq, hx₀_ne, _⟩ := local_at (p₀ 0) hp₀.1 (p₀ 1) hp₀'
  let x₀ := x (p₀ 0)
  let A : Set ℝ := {s ∈ I | x s = x₀}
  let B : Set ℝ := {s ∈ I | x s ≠ x₀}
  have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun s ⟨hsI, hsne⟩ ↦
    Filter.inter_mem (hI.mem_nhds hsI)
      ((hx.contDiffAt (hI.mem_nhds hsI)).continuousAt.eventually_ne hsne)
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun s ⟨hsI, hseq⟩ ↦ by
    have hxs_ne : x s ≠ 0 := by rw [hseq]; exact hx₀_ne
    obtain ⟨t_s, ht_s⟩ := exists_angle_mem_halfSpace_of_orth hv2 hv_ne hxs_ne
    obtain ⟨_, _, _, δ', hδ', hloc⟩ := local_at s hsI t_s ⟨by simpa using hsI, ht_s⟩
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) fun u hu ↦
      ⟨(hloc u hu).1, (hloc u hu).2.trans hseq⟩
  have hcov : I ⊆ A ∪ B := fun s hsI ↦ by
    by_cases h : x s = x₀
    · exact Or.inl ⟨hsI, h⟩
    · exact Or.inr ⟨hsI, h⟩
  have hIB_empty : ¬ (I ∩ B).Nonempty := fun hIB ↦ by
    obtain ⟨s, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ :=
      hIc A B hA_open hB_open hcov ⟨p₀ 0, hp₀.1, hp₀.1, rfl⟩ hIB
    exact h2 h1
  have hx_all : ∀ s ∈ I, x s = x₀ := fun s hsI ↦ by
    by_contra hne
    exact hIB_empty ⟨s, hsI, hsI, hne⟩
  have hdx_all : ∀ s ∈ I, deriv x s = 0 := fun s hsI ↦
    (hasDerivAt_const s x₀).congr_of_eventuallyEq
      (Filter.Eventually.mono (hI.mem_nhds hsI) hx_all) |>.deriv
  have hdz_all : ∀ s ∈ I, deriv z s ≠ 0 := fun s hsI h0 ↦ by
    have hr := hreg s hsI
    rw [hdx_all s hsI, h0] at hr
    norm_num at hr
  refine ⟨hv2, (zAxis_subset_orthogonal_iff v).mpr hv2, hα_eq, x₀, hx₀_ne, hx_all, hdz_all,
    fun p hp ↦ ?_⟩
  rw [helicoidalParam_apply_zero, helicoidalParam_apply_one, hx_all (p 0) hp]
  linear_combination (x₀ ^ 2) * Real.cos_sq_add_sin_sq (p 1)

end RegularCorollaries

end

end Papers.arxiv_2507_13669
