module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenia Slepova, Ivan Etoku Oiye, Martin B.
   van Gijzen, "Multi-stage PDE-based image processing techniques for noisy MRI scans",
   arXiv:2509.02342, https://arxiv.org/abs/2509.02342v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2509_02342.Diffusion
public import Papers.arxiv_2509_02342.Variational

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.Gradient

/-!
# Smooth 2D Counterexamples for the Printed Variational Model

This companion module to `Papers.arxiv_2509_02342.Variational` formalizes self-contained 2D
counterexamples on `piSquare2D = (0, π) × (0, π)` in `EuclideanSpace ℝ (Fin 2)` demonstrating both
discrepancies in Section 3.2 of `slepova_jcam.tex`
(`arXiv:2509.02342v1`, lines 392–401), including an unconditional global `C¹` minimizer
counterexample at the exact generalized elastic net parameters `d_p = 3 / 2 ∈ (0, 2)`,
`K = 1 / 10 > 0`, and `η = 10 ^ 4 > 0` from Appendix A (, lines 1048 and 1050),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_02342.piSquare2D`, `Papers.arxiv_2509_02342.piSquare2DNormal`: bounded
  open square `(0, π) × (0, π)` and outward normal vector field on `frontier piSquare2D`.
* `Papers.arxiv_2509_02342.errata2Profile`, `Papers.arxiv_2509_02342.errata2Data`,
  `Papers.arxiv_2509_02342.satisfiesNeumannBC_errata2Profile`,
  `Papers.arxiv_2509_02342.isMinOn_printedVariationalEnergy_errata2Profile`,
  `Papers.arxiv_2509_02342.errata2_eulerLagrange_sq_ne_zero`,
  `Papers.arxiv_2509_02342.errata2_eulerLagrange_unsq_ne_zero`: separable cosine counterexample
  on `piSquare2D` at `(π / 4, π / 2)`.
* `Papers.arxiv_2509_02342.cubicCosProfile`, `Papers.arxiv_2509_02342.cubicCosDivExt`,
  `Papers.arxiv_2509_02342.cubicCosPrintedData`,
  `Papers.arxiv_2509_02342.cubicCosCorrectedData`,
  `Papers.arxiv_2509_02342.satisfiesNeumannBC_cubicCosProfile`: smooth profile
  `u*(x₁, x₂) = cos x₁ - (1 / 3) cos³ x₁`, Neumann boundary condition, and continuous source data.
* `Papers.arxiv_2509_02342.isMinOn_printedVariationalEnergy_cubicCosProfile`,
  `Papers.arxiv_2509_02342.isMinOn_variationalEnergy_cubicCosProfile`: global `C¹` minimality of
  `cubicCosProfile` with `(10 ^ 4 / 2) ∫_Ω (v - u*)²` coercivity gap for both functionals.
* `Papers.arxiv_2509_02342.cubicCos_eulerLagrange_sq_ne_zero`,
  `Papers.arxiv_2509_02342.cubicCos_eulerLagrange_printed_ne_zero`,
  `Papers.arxiv_2509_02342.satisfiesStationaryNordstrom_cubicCosProfile`,
  `Papers.arxiv_2509_02342.cubicCos_corrected_eulerLagrange_printed_ne_zero`: simultaneous
  refutation of both `R'(‖∇u‖²)` and printed `R'(‖∇u‖)` Euler–Lagrange equations at
  `errata2SixthPoint = (π / 6, π / 2)` on `cubicCosProfile`, plus global stationary Nordström
  satisfaction and printed-equation failure on `cubicCosCorrectedData`.

## Formalization Notes

* In `slepova_jcam.tex` (`arXiv:2509.02342v1`), Section 3.2
  (lines 392–401), Eq. omits `1 / 2` before `∫_Ω R(‖∇u‖²) dx`, and
  Eq. writes `R'(‖∇u‖)` instead of `R'(‖∇u‖²)`. Both
  `cubicCos_eulerLagrange_sq_ne_zero` and `cubicCos_eulerLagrange_printed_ne_zero` establish
  concrete failures on the global `C¹` minimizer `cubicCosProfile` over `(0, π) × (0, π)` with
  `d_p = 3 / 2 ∈ (0, 2)`, `K = 1 / 10 > 0`, `η = 10 ^ 4 > 0`, continuous data, homogeneous Neumann
  boundary conditions, and `‖∇u*‖ > 0` on `(0, π) × (0, π)`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2509_02342

section Errata2Counterexample

/-- Bounded open two-dimensional square `(0, π) × (0, π)` in `EuclideanSpace ℝ (Fin 2)`. -/
def piSquare2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 ∈ Ioo 0 Real.pi ∧ x.ofLp 1 ∈ Ioo 0 Real.pi}

@[simp, grind =]
theorem mem_piSquare2D_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ piSquare2D ↔ x.ofLp 0 ∈ Ioo 0 Real.pi ∧ x.ofLp 1 ∈ Ioo 0 Real.pi := Iff.rfl

/-- `piSquare2D` is nonempty, open, and bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem piSquare2D_nonempty_isOpen_isBounded :
    piSquare2D.Nonempty ∧ IsOpen piSquare2D ∧ Bornology.IsBounded piSquare2D := by
  refine ⟨⟨WithLp.toLp 2 ![Real.pi / 2, Real.pi / 2], ?_⟩, ?_, ?_⟩
  · constructor <;>
      · change Real.pi / 2 ∈ Ioo 0 Real.pi
        constructor <;> linarith [Real.pi_pos]
  · exact (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  · have hcomp : IsCompact {x : EuclideanSpace ℝ (Fin 2) |
        ∀ i : Fin 2, x.ofLp i ∈ Icc 0 Real.pi} := by
      have hpi : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) Real.pi) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      convert hpi.image (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm.continuous using 1
      ext x
      simp only [mem_ofPred_eq, mem_univ_pi, mem_image]
      exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩
    exact hcomp.isBounded.subset fun x hx i ↦ by
      fin_cases i
      · exact Ioo_subset_Icc_self hx.1
      · exact Ioo_subset_Icc_self hx.2

/-- Smooth separable cosine profile `u*(x₁, x₂) = cos x₁ + cos x₂` on `EuclideanSpace ℝ (Fin 2)`.
-/
noncomputable def errata2Profile (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1)

@[simp, grind =]
theorem errata2Profile_apply (x : EuclideanSpace ℝ (Fin 2)) :
    errata2Profile x = Real.cos (x.ofLp 0) + Real.cos (x.ofLp 1) := rfl

/-- Matching smooth source data `u₀ = 3 u*` on `EuclideanSpace ℝ (Fin 2)` for `η = 1` and
`R(s) = s` (`elasticNetRegularizer 2 0`). -/
noncomputable def errata2Data (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 * errata2Profile x

@[simp, grind =]
theorem errata2Data_apply (x : EuclideanSpace ℝ (Fin 2)) :
    errata2Data x = 3 * errata2Profile x := rfl

/-- `errata2Profile` and `errata2Data` are globally `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_errata2Profile_and_data :
    ContDiff ℝ ∞ errata2Profile ∧ ContDiff ℝ ∞ errata2Data := by
  have hc0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x.ofLp 0)) :=
    Real.contDiff_cos.comp (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2)))
  have hc1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x.ofLp 1)) :=
    Real.contDiff_cos.comp (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2)))
  exact ⟨hc0.add hc1, contDiff_const.mul (hc0.add hc1)⟩

private lemma hasFDerivAt_coord_cos (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y.ofLp i))
      ((-Real.sin (x.ofLp i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h1 : HasDerivAt Real.cos (-Real.sin (x.ofLp i)) (x.ofLp i) :=
    Real.hasDerivAt_cos (x.ofLp i)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := PiLp.hasFDerivAt_apply 2 x i
  exact h1.comp_hasFDerivAt x h2

private lemma hasFDerivAt_coord_sin (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y.ofLp i))
      (Real.cos (x.ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h1 : HasDerivAt Real.sin (Real.cos (x.ofLp i)) (x.ofLp i) :=
    Real.hasDerivAt_sin (x.ofLp i)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := PiLp.hasFDerivAt_apply 2 x i
  exact h1.comp_hasFDerivAt x h2

private lemma hasFDerivAt_coord_neg_sin (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (y.ofLp i))
      ((-Real.cos (x.ofLp i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hneg : HasDerivAt (fun r : ℝ ↦ -Real.sin r) (-Real.cos (x.ofLp i)) (x.ofLp i) :=
    (Real.hasDerivAt_sin (x.ofLp i)).neg
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := PiLp.hasFDerivAt_apply 2 x i
  exact HasDerivAt.comp_hasFDerivAt (h₂ := fun r ↦ -Real.sin r) x hneg hp

private lemma hasFDerivAt_coord_sin_sq (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y.ofLp i) ^ 2)
      ((2 * Real.sin (x.ofLp i) * Real.cos (x.ofLp i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  convert (hasFDerivAt_coord_sin x i).pow 2 using 1
  rw [smul_smul]; ring_nf

/-- Exact gradient formula `∇ errata2Profile (x₁, x₂) = (-sin x₁, -sin x₂)` everywhere on `ℝ²`. -/
theorem gradient_errata2Profile (x : EuclideanSpace ℝ (Fin 2)) :
    gradient errata2Profile x = WithLp.toLp 2 ![-Real.sin (x.ofLp 0), -Real.sin (x.ofLp 1)] := by
  let g : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![-Real.sin (x.ofLp 0), -Real.sin (x.ofLp 1)]
  have hgrad : HasGradientAt errata2Profile g x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum : HasFDerivAt errata2Profile
        ((-Real.sin (x.ofLp 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (-Real.sin (x.ofLp 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
      (hasFDerivAt_coord_cos x 0).add (hasFDerivAt_coord_cos x 1)
    convert hsum using 1
    ext v
    rw [InnerProductSpace.toDual_apply_apply, add_apply,
      smul_apply, smul_apply, EuclideanSpace.coe_proj, EuclideanSpace.coe_proj,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp [g, mul_comm]
  exact hgrad.gradient

/-- Squared gradient norm formula `‖∇ errata2Profile x‖² = sin² x₁ + sin² x₂`, which is strictly
positive at every interior point `x ∈ piSquare2D`. -/
theorem norm_gradient_errata2Profile_sq_and_pos :
    (∀ x, ‖gradient errata2Profile x‖ ^ 2 =
      Real.sin (x.ofLp 0) ^ 2 + Real.sin (x.ofLp 1) ^ 2) ∧
      ∀ x ∈ piSquare2D, 0 < ‖gradient errata2Profile x‖ := by
  have hsq : ∀ x, ‖gradient errata2Profile x‖ ^ 2 =
      Real.sin (x.ofLp 0) ^ 2 + Real.sin (x.ofLp 1) ^ 2 := fun x ↦ by
    rw [gradient_errata2Profile, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  refine ⟨hsq, fun x hx ↦ ?_⟩
  have hs0 : 0 < Real.sin (x.ofLp 0) := Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
  have hs1 : 0 < Real.sin (x.ofLp 1) := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  have hpos_sq : 0 < ‖gradient errata2Profile x‖ ^ 2 := by rw [hsq]; positivity
  exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos_sq

/-- Outward normal vector field on the boundary of `(0, π) × (0, π)` (equal to `(-1, 0)` on the
left edge, `(1, 0)` on the right edge, `(0, -1)` on the bottom edge, `(0, 1)` on the top edge, and
`0` at the four corners). -/
noncomputable def piSquare2DNormal (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![if x.ofLp 0 = 0 ∧ x.ofLp 1 ∈ Ioo 0 Real.pi then -1
      else if x.ofLp 0 = Real.pi ∧ x.ofLp 1 ∈ Ioo 0 Real.pi then 1 else 0,
      if x.ofLp 1 = 0 ∧ x.ofLp 0 ∈ Ioo 0 Real.pi then -1
      else if x.ofLp 1 = Real.pi ∧ x.ofLp 0 ∈ Ioo 0 Real.pi then 1 else 0]

/-- `errata2Profile` satisfies the homogeneous Neumann boundary condition `⟨∇u*, n⟩ = 0` at every
point of `frontier piSquare2D` (for any horizon `T`). -/
theorem satisfiesNeumannBC_errata2Profile (T : ℝ) :
    SatisfiesNeumannBC piSquare2D T piSquare2DNormal (fun x _ ↦ errata2Profile x) := by
  rw [satisfiesNeumannBC_iff]
  intro x _ _ _
  refine ⟨(contDiff_errata2Profile_and_data.1.differentiable (by simp)) x, ?_⟩
  rw [gradient_errata2Profile, piSquare2DNormal, PiLp.inner_apply, Fin.sum_univ_two]
  dsimp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [RCLike.inner_apply, conj_trivial]
  have hc0 :
      (if x.ofLp 0 = 0 ∧ x.ofLp 1 ∈ Ioo 0 Real.pi then (-1 : ℝ)
        else if x.ofLp 0 = Real.pi ∧ x.ofLp 1 ∈ Ioo 0 Real.pi then 1 else 0) *
        (-Real.sin (x.ofLp 0)) = 0 := by
    split_ifs with h1 h2
    · simp [h1.1]
    · simp [h2.1]
    · simp
  have hc1 :
      (if x.ofLp 1 = 0 ∧ x.ofLp 0 ∈ Ioo 0 Real.pi then (-1 : ℝ)
        else if x.ofLp 1 = Real.pi ∧ x.ofLp 0 ∈ Ioo 0 Real.pi then 1 else 0) *
        (-Real.sin (x.ofLp 1)) = 0 := by
    split_ifs with h1 h2
    · simp [h1.1]
    · simp [h2.1]
    · simp
  linarith

private lemma setIntegral_piSquare2D_eq_iterated (g : ℝ × ℝ → ℝ)
    (hg : ContinuousOn g (Icc 0 Real.pi ×ˢ Icc 0 Real.pi)) :
    (∫ x in piSquare2D, g (x.ofLp 0, x.ofLp 1)) =
      ∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, g (s, t) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hpre : e ⁻¹' (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) = piSquare2D := by ext x; rfl
  have h1 : (∫ x in piSquare2D, g (x.ofLp 0, x.ofLp 1)) =
      ∫ z in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, g z := by
    rw [← hpre]
    exact he_mp.setIntegral_preimage_emb e.measurableEmbedding g (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi)
  have hg_int : IntegrableOn g (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [h1, Measure.volume_eq_prod, setIntegral_prod g hg_int,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

private lemma hasDerivAt_pair_toLp_fst (s t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (WithLp.toLp 2 ![r, t] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 0 1) s := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hf0 : HasFDerivAt (fun r : ℝ ↦ r) (ContinuousLinearMap.id ℝ ℝ) s := hasFDerivAt_id s
  have hf1 : HasFDerivAt (fun _ : ℝ ↦ t) (0 : ℝ →L[ℝ] ℝ) s := hasFDerivAt_const t s
  have hpi : HasFDerivAt (fun r : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then r else t)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then ContinuousLinearMap.id ℝ ℝ else (0 : ℝ →L[ℝ] ℝ)) s := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact hf0
    · exact hf1
  have hcomp := (PiLp.hasFDerivAt_toLp 2 (fun i : Fin 2 ↦ if i = 0 then s else t)).comp s hpi
  have hfun : (WithLp.toLp 2 ∘ fun r : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then r else t) =
      fun r : ℝ ↦ (WithLp.toLp 2 ![r, t] : EuclideanSpace ℝ (Fin 2)) := by
    ext r i; fin_cases i <;> rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma hasDerivAt_pair_toLp_snd (s t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (WithLp.toLp 2 ![s, r] : EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace.single 1 1) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hf0 : HasFDerivAt (fun _ : ℝ ↦ s) (0 : ℝ →L[ℝ] ℝ) t := hasFDerivAt_const s t
  have hf1 : HasFDerivAt (fun r : ℝ ↦ r) (ContinuousLinearMap.id ℝ ℝ) t := hasFDerivAt_id t
  have hpi : HasFDerivAt (fun r : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then s else r)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (0 : ℝ →L[ℝ] ℝ) else ContinuousLinearMap.id ℝ ℝ) t := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact hf0
    · exact hf1
  have hcomp := (PiLp.hasFDerivAt_toLp 2 (fun i : Fin 2 ↦ if i = 0 then s else t)).comp t hpi
  have hfun : (WithLp.toLp 2 ∘ fun r : ℝ ↦ fun i : Fin 2 ↦ if i = 0 then s else r) =
      fun r : ℝ ↦ (WithLp.toLp 2 ![s, r] : EuclideanSpace ℝ (Fin 2)) := by
    ext r i; fin_cases i <;> rfl
  rw [hfun] at hcomp
  convert hcomp using 1
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

private lemma setIntegral_grad_errata2Profile_inner {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ContDiff ℝ 1 w) :
    (∫ x in piSquare2D, ⟪gradient errata2Profile x, gradient w x⟫_ℝ) =
      ∫ x in piSquare2D, errata2Profile x * w x := by
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![z.1, z.2]
  have hφ_c1 : ContDiff ℝ 1 φ := by
    rw [contDiff_piLp]
    intro i; fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  let G : ℝ × ℝ → ℝ := fun z ↦
    -Real.sin z.1 * (gradient w (φ z)).ofLp 0 + -Real.sin z.2 * (gradient w (φ z)).ofLp 1
  have hgrad_cont : Continuous (gradient w) := hw.continuous_gradient (by simp)
  have hG_cont : Continuous G := by
    have hc0 : Continuous fun z : ℝ × ℝ ↦ (gradient w (φ z)).ofLp 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (hgrad_cont.comp hφ_c1.continuous)
    have hc1 : Continuous fun z : ℝ × ℝ ↦ (gradient w (φ z)).ofLp 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (hgrad_cont.comp hφ_c1.continuous)
    exact ((Real.continuous_sin.neg.comp continuous_fst).mul hc0).add
      ((Real.continuous_sin.neg.comp continuous_snd).mul hc1)
  have hlhs_eq : (∫ x in piSquare2D, ⟪gradient errata2Profile x, gradient w x⟫_ℝ) =
      ∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, G (s, t) := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ⟪gradient errata2Profile x, gradient w x⟫_ℝ) = fun x ↦ G (x.ofLp 0, x.ofLp 1) := by
      ext x
      have hxφ : φ (x.ofLp 0, x.ofLp 1) = x := by ext i; fin_cases i <;> rfl
      rw [gradient_errata2Profile, PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [G]
      rw [hxφ]
      simp [mul_comm]
    rw [hcongr]
    exact setIntegral_piSquare2D_eq_iterated G hG_cont.continuousOn
  let H : ℝ × ℝ → ℝ := fun z ↦ (Real.cos z.1 + Real.cos z.2) * w (φ z)
  have hH_cont : Continuous H :=
    ((Real.continuous_cos.comp continuous_fst).add
      (Real.continuous_cos.comp continuous_snd)).mul (hw.continuous.comp hφ_c1.continuous)
  have hrhs_eq : (∫ x in piSquare2D, errata2Profile x * w x) =
      ∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, H (s, t) := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦ errata2Profile x * w x) =
        fun x ↦ H (x.ofLp 0, x.ofLp 1) := by
      ext x
      have hxφ : φ (x.ofLp 0, x.ofLp 1) = x := by ext i; fin_cases i <;> rfl
      dsimp only [H, errata2Profile_apply]
      rw [hxφ]
    rw [hcongr]
    exact setIntegral_piSquare2D_eq_iterated H hH_cont.continuousOn
  have hibp1 : ∀ t : ℝ,
      ∫ s in (0 : ℝ)..Real.pi, (-Real.sin s) * (gradient w (φ (s, t))).ofLp 0 =
        ∫ s in (0 : ℝ)..Real.pi, Real.cos s * w (φ (s, t)) := by
    intro t
    have hslice : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ w (φ (r, t)))
        ((gradient w (φ (s, t))).ofLp 0) s := fun s ↦ by
      have hw_diff : HasGradientAt w (gradient w (φ (s, t))) (φ (s, t)) :=
        ((hw.differentiable (by simp)) (φ (s, t))).hasGradientAt
      have hcomp := hw_diff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pair_toLp_fst s t)
      change HasDerivAt (fun r : ℝ ↦ w (φ (r, t))) _ s at hcomp
      convert hcomp using 1
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp
    have hcont_d : Continuous (fun s : ℝ ↦ (gradient w (φ (s, t))).ofLp 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (hgrad_cont.comp (hφ_c1.continuous.comp (continuous_id.prodMk continuous_const)))
    have hbdry := intervalIntegral.integral_deriv_mul_eq_sub
      (u := fun s ↦ Real.sin s) (u' := fun s ↦ Real.cos s)
      (v := fun s ↦ w (φ (s, t))) (v' := fun s ↦ (gradient w (φ (s, t))).ofLp 0)
      (fun s _ ↦ Real.hasDerivAt_sin s) (fun s _ ↦ hslice s)
      (Real.continuous_cos.intervalIntegrable 0 Real.pi)
      (hcont_d.intervalIntegrable 0 Real.pi)
    simp only [Real.sin_pi, Real.sin_zero, zero_mul, sub_zero] at hbdry
    have hmul : ∫ s in (0 : ℝ)..Real.pi, Real.cos s * w (φ (s, t)) +
        Real.sin s * (gradient w (φ (s, t))).ofLp 0 =
        (∫ s in (0 : ℝ)..Real.pi, Real.cos s * w (φ (s, t))) +
          ∫ s in (0 : ℝ)..Real.pi, Real.sin s * (gradient w (φ (s, t))).ofLp 0 :=
      intervalIntegral.integral_add
        ((Real.continuous_cos.mul (hw.continuous.comp
          (hφ_c1.continuous.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable
            0 Real.pi)
        ((Real.continuous_sin.mul hcont_d).intervalIntegrable 0 Real.pi)
    have hneg : ∫ s in (0 : ℝ)..Real.pi, (-Real.sin s) * (gradient w (φ (s, t))).ofLp 0 =
        -(∫ s in (0 : ℝ)..Real.pi, Real.sin s * (gradient w (φ (s, t))).ofLp 0) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    linarith [hbdry, hmul, hneg]
  have hibp2 : ∀ s : ℝ,
      ∫ t in (0 : ℝ)..Real.pi, (-Real.sin t) * (gradient w (φ (s, t))).ofLp 1 =
        ∫ t in (0 : ℝ)..Real.pi, Real.cos t * w (φ (s, t)) := by
    intro s
    have hslice : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ w (φ (s, r)))
        ((gradient w (φ (s, t))).ofLp 1) t := fun t ↦ by
      have hw_diff : HasGradientAt w (gradient w (φ (s, t))) (φ (s, t)) :=
        ((hw.differentiable (by simp)) (φ (s, t))).hasGradientAt
      have hcomp := hw_diff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pair_toLp_snd s t)
      change HasDerivAt (fun r : ℝ ↦ w (φ (s, r))) _ t at hcomp
      convert hcomp using 1
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp
    have hcont_d : Continuous (fun t : ℝ ↦ (gradient w (φ (s, t))).ofLp 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (hgrad_cont.comp (hφ_c1.continuous.comp (continuous_const.prodMk continuous_id)))
    have hbdry := intervalIntegral.integral_deriv_mul_eq_sub
      (u := fun t ↦ Real.sin t) (u' := fun t ↦ Real.cos t)
      (v := fun t ↦ w (φ (s, t))) (v' := fun t ↦ (gradient w (φ (s, t))).ofLp 1)
      (fun t _ ↦ Real.hasDerivAt_sin t) (fun t _ ↦ hslice t)
      (Real.continuous_cos.intervalIntegrable 0 Real.pi)
      (hcont_d.intervalIntegrable 0 Real.pi)
    simp only [Real.sin_pi, Real.sin_zero, zero_mul, sub_zero] at hbdry
    have hmul : ∫ t in (0 : ℝ)..Real.pi, Real.cos t * w (φ (s, t)) +
        Real.sin t * (gradient w (φ (s, t))).ofLp 1 =
        (∫ t in (0 : ℝ)..Real.pi, Real.cos t * w (φ (s, t))) +
          ∫ t in (0 : ℝ)..Real.pi, Real.sin t * (gradient w (φ (s, t))).ofLp 1 :=
      intervalIntegral.integral_add
        ((Real.continuous_cos.mul (hw.continuous.comp
          (hφ_c1.continuous.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable
            0 Real.pi)
        ((Real.continuous_sin.mul hcont_d).intervalIntegrable 0 Real.pi)
    have hneg : ∫ t in (0 : ℝ)..Real.pi, (-Real.sin t) * (gradient w (φ (s, t))).ofLp 1 =
        -(∫ t in (0 : ℝ)..Real.pi, Real.sin t * (gradient w (φ (s, t))).ofLp 1) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    linarith [hbdry, hmul, hneg]
  let g1 : ℝ × ℝ → ℝ := fun z ↦ (-Real.sin z.1) * (gradient w (φ z)).ofLp 0
  let g2 : ℝ × ℝ → ℝ := fun z ↦ (-Real.sin z.2) * (gradient w (φ z)).ofLp 1
  let h1 : ℝ × ℝ → ℝ := fun z ↦ Real.cos z.1 * w (φ z)
  let h2 : ℝ × ℝ → ℝ := fun z ↦ Real.cos z.2 * w (φ z)
  have hg1_cont : Continuous g1 := (Real.continuous_sin.neg.comp continuous_fst).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (hgrad_cont.comp hφ_c1.continuous))
  have hg2_cont : Continuous g2 := (Real.continuous_sin.neg.comp continuous_snd).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (hgrad_cont.comp hφ_c1.continuous))
  have hh1_cont : Continuous h1 :=
    (Real.continuous_cos.comp continuous_fst).mul (hw.continuous.comp hφ_c1.continuous)
  have hh2_cont : Continuous h2 :=
    (Real.continuous_cos.comp continuous_snd).mul (hw.continuous.comp hφ_c1.continuous)
  have hprod_int : ∀ F : ℝ × ℝ → ℝ, Continuous F →
      IntegrableOn F (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := fun F hF ↦ by
    rw [← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hiter_eq : ∀ F : ℝ × ℝ → ℝ,
      IntegrableOn F (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) →
      (∫ z in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, F z ∂volume.prod volume) =
        ∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, F (s, t) := fun F hF ↦ by
    rw [setIntegral_prod F hF, intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  have hG_add : (∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, G (s, t)) =
      (∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, g1 (s, t)) +
        ∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, g2 (s, t) := by
    have hint1 := hprod_int g1 hg1_cont
    have hint2 := hprod_int g2 hg2_cont
    have hF1 :
        (∫ z in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, (fun z ↦ g1 z + g2 z) z ∂volume.prod volume) =
          (∫ z in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, g1 z ∂volume.prod volume) +
            ∫ z in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, g2 z ∂volume.prod volume := by
      change (∫ z in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, (g1 + g2) z ∂volume.prod volume) = _
      exact integral_add hint1 hint2
    have hG_eq : G = fun z ↦ g1 z + g2 z := rfl
    rw [← hG_eq, hiter_eq G (hG_eq ▸ hint1.add hint2), hiter_eq g1 hint1,
      hiter_eq g2 hint2] at hF1
    exact hF1
  have hH_add : (∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, H (s, t)) =
      (∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, h1 (s, t)) +
        ∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, h2 (s, t) := by
    have hint1 := hprod_int h1 hh1_cont
    have hint2 := hprod_int h2 hh2_cont
    have hF2 :
        (∫ z in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, (fun z ↦ h1 z + h2 z) z ∂volume.prod volume) =
          (∫ z in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, h1 z ∂volume.prod volume) +
            ∫ z in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, h2 z ∂volume.prod volume := by
      change (∫ z in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, (h1 + h2) z ∂volume.prod volume) = _
      exact integral_add hint1 hint2
    have hH_eq : (fun z ↦ h1 z + h2 z) = H := by ext z; dsimp only [H, h1, h2]; ring
    rw [hH_eq, hiter_eq H (hH_eq ▸ hint1.add hint2), hiter_eq h1 hint1,
      hiter_eq h2 hint2] at hF2
    exact hF2
  have hswap1 : ∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, g1 (s, t) =
      ∫ t in (0 : ℝ)..Real.pi, ∫ s in (0 : ℝ)..Real.pi, g1 (s, t) :=
    intervalIntegral_intervalIntegral_swap
      ((hg1_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have hswap2 : ∫ s in (0 : ℝ)..Real.pi, ∫ t in (0 : ℝ)..Real.pi, h1 (s, t) =
      ∫ t in (0 : ℝ)..Real.pi, ∫ s in (0 : ℝ)..Real.pi, h1 (s, t) :=
    intervalIntegral_intervalIntegral_swap
      ((hh1_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  rw [hlhs_eq, hrhs_eq, hG_add, hH_add, hswap1, hswap2]
  congr 1
  · exact intervalIntegral.integral_congr fun t _ ↦ hibp1 t
  · exact intervalIntegral.integral_congr fun s _ ↦ hibp2 s

/-- `errata2Profile` minimizes `printedVariationalEnergy piSquare2D 1 errata2Data
(elasticNetRegularizer 2 0)` over the class `{v | ContDiff ℝ 1 v}` (strictly up to equality on
`piSquare2D`), with exact quadratic energy gap
`(1 / 2) ∫_Ω (v - u*)² + ∫_Ω ‖∇(v - u*)‖²`. -/
theorem isMinOn_printedVariationalEnergy_errata2Profile :
    IsMinOn
      (printedVariationalEnergy piSquare2D 1 errata2Data (elasticNetRegularizer 2 0))
      {v : EuclideanSpace ℝ (Fin 2) → ℝ | ContDiff ℝ 1 v} errata2Profile ∧
    ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 v →
      printedVariationalEnergy piSquare2D 1 errata2Data (elasticNetRegularizer 2 0) v -
        printedVariationalEnergy piSquare2D 1 errata2Data (elasticNetRegularizer 2 0)
          errata2Profile =
      (1 / 2) * (∫ x in piSquare2D, (v x - errata2Profile x) ^ 2) +
        ∫ x in piSquare2D, ‖gradient v x - gradient errata2Profile x‖ ^ 2 := by
  have hR_id : ∀ s : ℝ, 0 ≤ s → elasticNetRegularizer 2 0 s = s := fun s _ ↦ by
    rw [elasticNetRegularizer_apply]
    norm_num [Real.rpow_one]
  have hK_comp : IsCompact {x : EuclideanSpace ℝ (Fin 2) |
      ∀ i : Fin 2, x.ofLp i ∈ Icc 0 Real.pi} := by
    have hpi : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) Real.pi) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    convert hpi.image (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm.continuous using 1
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi, mem_image]
    exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩
  have hsub_K : piSquare2D ⊆ {x : EuclideanSpace ℝ (Fin 2) |
      ∀ i : Fin 2, x.ofLp i ∈ Icc 0 Real.pi} := fun x hx i ↦ by
    fin_cases i
    · exact Ioo_subset_Icc_self hx.1
    · exact Ioo_subset_Icc_self hx.2
  have hint_of_cont : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous f →
      IntegrableOn f piSquare2D := fun f hf ↦
    (hf.continuousOn.integrableOn_compact hK_comp).mono_set hsub_K
  have hgap : ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 v →
      printedVariationalEnergy piSquare2D 1 errata2Data (elasticNetRegularizer 2 0) v -
        printedVariationalEnergy piSquare2D 1 errata2Data (elasticNetRegularizer 2 0)
          errata2Profile =
      (1 / 2) * (∫ x in piSquare2D, (v x - errata2Profile x) ^ 2) +
        ∫ x in piSquare2D, ‖gradient v x - gradient errata2Profile x‖ ^ 2 := by
    intro v hv
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := v - errata2Profile
    have hw_c1 : ContDiff ℝ 1 w := hv.sub (contDiff_errata2Profile_and_data.1.of_le (by simp))
    have hgrad_w : ∀ x, gradient v x - gradient errata2Profile x = gradient w x := fun x ↦ by
      have hv_d := (hv.differentiable (by simp)) x
      have hu_d := (contDiff_errata2Profile_and_data.1.differentiable (by simp)) x
      exact (TauCeti.gradient_sub hv_d hu_d).symm
    have hibp := setIntegral_grad_errata2Profile_inner hw_c1
    simp only [printedVariationalEnergy_apply, hR_id _ (sq_nonneg _)]
    have hfid_diff :
        (∫ x in piSquare2D, (errata2Data x - v x) ^ 2) -
          (∫ x in piSquare2D, (errata2Data x - errata2Profile x) ^ 2) =
        (∫ x in piSquare2D, w x ^ 2) - 4 * ∫ x in piSquare2D, errata2Profile x * w x := by
      have hi1 := hint_of_cont (fun x ↦ (errata2Data x - v x) ^ 2)
        ((contDiff_errata2Profile_and_data.2.continuous.sub hv.continuous).pow 2)
      have hi2 := hint_of_cont (fun x ↦ (errata2Data x - errata2Profile x) ^ 2)
        ((contDiff_errata2Profile_and_data.2.continuous.sub
          contDiff_errata2Profile_and_data.1.continuous).pow 2)
      have hiw := hint_of_cont (fun x ↦ w x ^ 2) (hw_c1.continuous.pow 2)
      have hiuw := hint_of_cont (fun x ↦ errata2Profile x * w x)
        (contDiff_errata2Profile_and_data.1.continuous.mul hw_c1.continuous)
      rw [← integral_sub hi1 hi2]
      have hpt : (fun x ↦ (errata2Data x - v x) ^ 2 - (errata2Data x - errata2Profile x) ^ 2) =
          fun x ↦ w x ^ 2 - 4 * (errata2Profile x * w x) := by
        ext x; dsimp only [errata2Data_apply, w, Pi.sub_apply]; ring
      rw [hpt, integral_sub hiw (hiuw.const_mul 4), integral_const_mul]
    have hreg_diff :
        (∫ x in piSquare2D, ‖gradient v x‖ ^ 2) -
          (∫ x in piSquare2D, ‖gradient errata2Profile x‖ ^ 2) =
        (∫ x in piSquare2D, ‖gradient w x‖ ^ 2) +
          2 * ∫ x in piSquare2D, ⟪gradient errata2Profile x, gradient w x⟫_ℝ := by
      have hi1 := hint_of_cont (fun x ↦ ‖gradient v x‖ ^ 2)
        ((hv.continuous_gradient (by simp)).norm.pow 2)
      have hi2 := hint_of_cont (fun x ↦ ‖gradient errata2Profile x‖ ^ 2)
        ((contDiff_errata2Profile_and_data.1.continuous_gradient (by simp)).norm.pow 2)
      have hiw := hint_of_cont (fun x ↦ ‖gradient w x‖ ^ 2)
        ((hw_c1.continuous_gradient (by simp)).norm.pow 2)
      have hiuw := hint_of_cont (fun x ↦ ⟪gradient errata2Profile x, gradient w x⟫_ℝ)
        ((contDiff_errata2Profile_and_data.1.continuous_gradient (by simp)).inner
          (hw_c1.continuous_gradient (by simp)))
      rw [← integral_sub hi1 hi2]
      have hpt : (fun x ↦ ‖gradient v x‖ ^ 2 - ‖gradient errata2Profile x‖ ^ 2) =
          fun x ↦ ‖gradient w x‖ ^ 2 + 2 * ⟪gradient errata2Profile x, gradient w x⟫_ℝ := by
        ext x
        have hv_eq : gradient v x = gradient errata2Profile x + gradient w x := by
          rw [← hgrad_w x, add_sub_cancel]
        rw [hv_eq, norm_add_sq_real]; ring
      rw [hpt, integral_add hiw (hiuw.const_mul 2), integral_const_mul]
    have hw_rew : (fun x ↦ (v x - errata2Profile x) ^ 2) = fun x ↦ w x ^ 2 := rfl
    have hgw_rew : (fun x ↦ ‖gradient v x - gradient errata2Profile x‖ ^ 2) =
        fun x ↦ ‖gradient w x‖ ^ 2 := by ext x; rw [hgrad_w x]
    rw [hw_rew, hgw_rew]
    linarith [hfid_diff, hreg_diff, hibp]
  refine ⟨fun v hv ↦ ?_, hgap⟩
  change printedVariationalEnergy piSquare2D 1 errata2Data (elasticNetRegularizer 2 0)
      errata2Profile ≤
    printedVariationalEnergy piSquare2D 1 errata2Data (elasticNetRegularizer 2 0) v
  have hg := hgap v hv
  have h1 : 0 ≤ ∫ x in piSquare2D, (v x - errata2Profile x) ^ 2 :=
    setIntegral_nonneg piSquare2D_nonempty_isOpen_isBounded.2.1.measurableSet fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x in piSquare2D, ‖gradient v x - gradient errata2Profile x‖ ^ 2 :=
    setIntegral_nonneg piSquare2D_nonempty_isOpen_isBounded.2.1.measurableSet fun _ _ ↦ sq_nonneg _
  linarith

/-- Test point `x* = (π / 4, π / 2)` inside the open square `piSquare2D`. -/
noncomputable def errata2Point : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.pi / 4, Real.pi / 2]

/-- `errata2Point` belongs to `piSquare2D`. -/
theorem errata2Point_mem_piSquare2D : errata2Point ∈ piSquare2D := by
  rw [mem_piSquare2D_iff, errata2Point]
  constructor
  · change Real.pi / 4 ∈ Ioo 0 Real.pi
    constructor <;> linarith [Real.pi_pos]
  · change Real.pi / 2 ∈ Ioo 0 Real.pi
    constructor <;> linarith [Real.pi_pos]

private lemma spatialDiv_errata2Profile_eq (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (gradient errata2Profile) x = -errata2Profile x := by
  have hfderiv0 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (gradient errata2Profile y).ofLp 0)
        ((-Real.cos (x.ofLp 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (gradient errata2Profile y).ofLp 0) =
        fun y ↦ -Real.sin (y.ofLp 0) := by ext y; rw [gradient_errata2Profile]; rfl
    rw [h1]
    exact hasFDerivAt_coord_neg_sin x 0
  have hfderiv1 :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (gradient errata2Profile y).ofLp 1)
        ((-Real.cos (x.ofLp 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (gradient errata2Profile y).ofLp 1) =
        fun y ↦ -Real.sin (y.ofLp 1) := by ext y; rw [gradient_errata2Profile]; rfl
    rw [h1]
    exact hasFDerivAt_coord_neg_sin x 1
  have hdiff : DifferentiableAt ℝ (gradient errata2Profile) x := by
    rw [differentiableAt_piLp]
    intro i; fin_cases i
    · exact hfderiv0.differentiableAt
    · exact hfderiv1.differentiableAt
  have hcoord0 :=
    (PiLp.hasFDerivAt_apply 2 (gradient errata2Profile x) 0).comp x hdiff.hasFDerivAt
  have hcoord1 :=
    (PiLp.hasFDerivAt_apply 2 (gradient errata2Profile x) 1).comp x hdiff.hasFDerivAt
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (gradient errata2Profile y).ofLp 0)
      ((PiLp.proj 2 (fun _ ↦ ℝ) 0).comp (fderiv ℝ (gradient errata2Profile) x)) x at hcoord0
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (gradient errata2Profile y).ofLp 1)
      ((PiLp.proj 2 (fun _ ↦ ℝ) 1).comp (fderiv ℝ (gradient errata2Profile) x)) x at hcoord1
  have hq0 := hcoord0.unique hfderiv0
  have hq1 := hcoord1.unique hfderiv1
  rw [spatialDiv_fin2]
  have he0 := DFunLike.congr_fun hq0 (EuclideanSpace.single 0 1)
  have he1 := DFunLike.congr_fun hq1 (EuclideanSpace.single 1 1)
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_apply, smul_eq_mul] at he0 he1
  rw [he0, he1]
  simp [errata2Profile_apply]
  ring

/-- Factor-of-2 failure at `errata2Point ∈ piSquare2D`: even when `R'` is evaluated at the squared
gradient norm `‖∇u‖²`, the unscaled Euler–Lagrange expression
`∇ · (R'(‖∇u*‖²) ∇u*) + η (u₀ - u*)` equals `√2 / 2 ≠ 0` at `u* = errata2Profile` (the strict
global minimizer of `printedVariationalEnergy` with `R = elasticNetRegularizer 2 0` and `η = 1`).
-/
theorem errata2_eulerLagrange_sq_ne_zero :
    spatialDiv (anisotropicFlux
        (fun g ↦ deriv (elasticNetRegularizer 2 0) (g ^ 2)) errata2Profile) errata2Point +
      1 * (errata2Data errata2Point - errata2Profile errata2Point) ≠ 0 := by
  have hderiv_one : ∀ s > 0, deriv (elasticNetRegularizer 2 0) s = 1 := fun s hs ↦ by
    rw [deriv_elasticNetRegularizer 2 0 hs]; norm_num
  have hpos_nhds : ∀ᶠ y in 𝓝 errata2Point, 0 < ‖gradient errata2Profile y‖ ^ 2 := by
    filter_upwards [piSquare2D_nonempty_isOpen_isBounded.2.1.mem_nhds
      errata2Point_mem_piSquare2D] with y hy
    exact sq_pos_of_pos (norm_gradient_errata2Profile_sq_and_pos.2 y hy)
  have hflux_ev : anisotropicFlux
      (fun g ↦ deriv (elasticNetRegularizer 2 0) (g ^ 2)) errata2Profile =ᶠ[𝓝 errata2Point]
      gradient errata2Profile := by
    filter_upwards [hpos_nhds] with y hy
    rw [anisotropicFlux_apply, hderiv_one _ hy, one_smul]
  have hdiv_eq :
      spatialDiv (anisotropicFlux
        (fun g ↦ deriv (elasticNetRegularizer 2 0) (g ^ 2)) errata2Profile) errata2Point =
      spatialDiv (gradient errata2Profile) errata2Point := by
    rw [spatialDiv_apply, spatialDiv_apply, hflux_ev.fderiv_eq]
  rw [hdiv_eq, spatialDiv_errata2Profile_eq, errata2Data_apply, errata2Profile_apply, errata2Point]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_four, Real.cos_pi_div_two]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  change -(Real.sqrt 2 / 2 + 0) + 1 * (3 * (Real.sqrt 2 / 2 + 0) - (Real.sqrt 2 / 2 + 0)) ≠ 0
  linarith

/-- Literally printed `R'(‖∇u‖)` failure on `piSquare2D`: for `R = elasticNetRegularizer (3 / 2) 0`
(`d_p = 3 / 2 ∈ (0, 2)`, `K = 0`) and `u* = errata2Profile`, let `u₀` be the exact source data for
which `u*` solves the factor-corrected Euler–Lagrange equation
`∇ · (R'(‖∇u*‖²) ∇u*) + (u₀ - u*) = 0` on `piSquare2D`; then the literally printed residual
`∇ · (R'(‖∇u*‖) ∇u*) + (u₀ - u*)` is strictly nonzero at `errata2Point = (π / 4, π / 2)`. -/
theorem errata2_eulerLagrange_unsq_ne_zero :
    let R := elasticNetRegularizer (3 / 2) 0
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      errata2Profile x - spatialDiv (anisotropicFlux (fun g ↦ deriv R (g ^ 2)) errata2Profile) x
    spatialDiv (anisotropicFlux (fun g ↦ deriv R g) errata2Profile) errata2Point +
      1 * (u₀ errata2Point - errata2Profile errata2Point) ≠ 0 := by
  intro R u₀
  have hsin_pos : ∀ᶠ y in 𝓝 errata2Point,
      0 < Real.sin (y.ofLp 0) ^ 2 + Real.sin (y.ofLp 1) ^ 2 := by
    filter_upwards [piSquare2D_nonempty_isOpen_isBounded.2.1.mem_nhds
      errata2Point_mem_piSquare2D] with y hy
    rw [← norm_gradient_errata2Profile_sq_and_pos.1 y]
    exact sq_pos_of_pos (norm_gradient_errata2Profile_sq_and_pos.2 y hy)
  have hexp_R : ∀ s > 0, deriv R s = (3 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ)) := fun s hs ↦ by
    dsimp only [R]
    rw [deriv_elasticNetRegularizer (3 / 2) 0 hs, add_zero, one_div,
      Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    norm_num
  let S : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ Real.sin (y.ofLp 0) ^ 2 + Real.sin (y.ofLp 1) ^ 2
  have hS_pt : S errata2Point = 3 / 2 := by
    dsimp only [S, errata2Point]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi_div_four, Real.sin_pi_div_two]
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hdiv_power : ∀ α : ℝ,
      spatialDiv (fun y ↦ ((3 / 4 : ℝ) * (S y) ^ α) • gradient errata2Profile y) errata2Point =
        -(3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (α - 1) * ((3 / 2 : ℝ) + α) * (Real.sqrt 2 / 2) := by
    intro α
    let Fα : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ ((3 / 4 : ℝ) * (S y) ^ α) • gradient errata2Profile y
    have hS0 : HasFDerivAt S
        ((2 * Real.sin (errata2Point.ofLp 0) * Real.cos (errata2Point.ofLp 0)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (2 * Real.sin (errata2Point.ofLp 1) * Real.cos (errata2Point.ofLp 1)) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) errata2Point :=
      (hasFDerivAt_coord_sin_sq errata2Point 0).add (hasFDerivAt_coord_sin_sq errata2Point 1)
    have hS_pos : 0 < S errata2Point := by rw [hS_pt]; norm_num
    have hcoef_fd : HasFDerivAt (fun y ↦ (3 / 4 : ℝ) * (S y) ^ α)
        (((3 / 4 : ℝ) * (α * (S errata2Point) ^ (α - 1))) •
          ((2 * Real.sin (errata2Point.ofLp 0) * Real.cos (errata2Point.ofLp 0)) •
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (2 * Real.sin (errata2Point.ofLp 1) * Real.cos (errata2Point.ofLp 1)) •
              EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) errata2Point := by
      have hrp := (Real.hasDerivAt_rpow_const (x := S errata2Point) (p := α)
        (Or.inl hS_pos.ne')).const_mul (3 / 4 : ℝ)
      exact hrp.comp_hasFDerivAt errata2Point hS0
    have hf0 : HasFDerivAt (fun y ↦ (Fα y).ofLp 0)
        ((((3 / 4 : ℝ) * (α * (S errata2Point) ^ (α - 1))) *
            (2 * Real.sin (errata2Point.ofLp 0) * Real.cos (errata2Point.ofLp 0)) *
            (-Real.sin (errata2Point.ofLp 0)) +
          ((3 / 4 : ℝ) * (S errata2Point) ^ α) * (-Real.cos (errata2Point.ofLp 0))) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (((3 / 4 : ℝ) * (α * (S errata2Point) ^ (α - 1))) *
            (2 * Real.sin (errata2Point.ofLp 1) * Real.cos (errata2Point.ofLp 1)) *
            (-Real.sin (errata2Point.ofLp 0))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) errata2Point := by
      have h1 : (fun y ↦ (Fα y).ofLp 0) =
          fun y ↦ ((3 / 4 : ℝ) * (S y) ^ α) * (-Real.sin (y.ofLp 0)) := by
        ext y; simp [Fα, gradient_errata2Profile]
      rw [h1]
      convert hcoef_fd.mul (hasFDerivAt_coord_neg_sin errata2Point 0) using 1
      ext v
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      ring
    have hf1 : HasFDerivAt (fun y ↦ (Fα y).ofLp 1)
        ((((3 / 4 : ℝ) * (α * (S errata2Point) ^ (α - 1))) *
            (2 * Real.sin (errata2Point.ofLp 0) * Real.cos (errata2Point.ofLp 0)) *
            (-Real.sin (errata2Point.ofLp 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (((3 / 4 : ℝ) * (α * (S errata2Point) ^ (α - 1))) *
            (2 * Real.sin (errata2Point.ofLp 1) * Real.cos (errata2Point.ofLp 1)) *
            (-Real.sin (errata2Point.ofLp 1)) +
          ((3 / 4 : ℝ) * (S errata2Point) ^ α) * (-Real.cos (errata2Point.ofLp 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) errata2Point := by
      have h1 : (fun y ↦ (Fα y).ofLp 1) =
          fun y ↦ ((3 / 4 : ℝ) * (S y) ^ α) * (-Real.sin (y.ofLp 1)) := by
        ext y; simp [Fα, gradient_errata2Profile]
      rw [h1]
      convert hcoef_fd.mul (hasFDerivAt_coord_neg_sin errata2Point 1) using 1
      ext v
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      ring
    have hdiff : DifferentiableAt ℝ Fα errata2Point := by
      rw [differentiableAt_piLp]
      intro i; fin_cases i
      · exact hf0.differentiableAt
      · exact hf1.differentiableAt
    have hcoord0 := (PiLp.hasFDerivAt_apply 2 (Fα errata2Point) 0).comp errata2Point
      hdiff.hasFDerivAt
    have hcoord1 := (PiLp.hasFDerivAt_apply 2 (Fα errata2Point) 1).comp errata2Point
      hdiff.hasFDerivAt
    change HasFDerivAt (fun y ↦ (Fα y).ofLp 0)
        ((PiLp.proj 2 (fun _ ↦ ℝ) 0).comp (fderiv ℝ Fα errata2Point)) errata2Point at hcoord0
    change HasFDerivAt (fun y ↦ (Fα y).ofLp 1)
        ((PiLp.proj 2 (fun _ ↦ ℝ) 1).comp (fderiv ℝ Fα errata2Point)) errata2Point at hcoord1
    have hq0 := hcoord0.unique hf0
    have hq1 := hcoord1.unique hf1
    change spatialDiv Fα errata2Point = _
    rw [spatialDiv_fin2]
    have he0 := DFunLike.congr_fun hq0 (EuclideanSpace.single 0 1)
    have he1 := DFunLike.congr_fun hq1 (EuclideanSpace.single 1 1)
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, add_apply, smul_apply,
      smul_eq_mul] at he0 he1
    rw [he0, he1, hS_pt]
    simp only [errata2Point, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hpow_split : (3 / 2 : ℝ) ^ α = (3 / 2 : ℝ) ^ (α - 1) * (3 / 2 : ℝ) := by
      rw [← Real.rpow_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      ring_nf
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hs0_0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    have hs0_1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = 0 := by
      simp [EuclideanSpace.single]
    have hs1_0 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0 := by
      simp [EuclideanSpace.single]
    have hs1_1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1 := by
      simp [EuclideanSpace.single]
    rw [hs0_0, hs0_1, hs1_0, hs1_1, hpow_split]
    linear_combination -(3 / 16 : ℝ) * α * (3 / 2 : ℝ) ^ (α - 1) * Real.sqrt 2 * hsq2
  have hflux_sq : anisotropicFlux (fun g ↦ deriv R (g ^ 2)) errata2Profile =ᶠ[𝓝 errata2Point]
      fun y ↦ ((3 / 4 : ℝ) * (S y) ^ (-(1 / 4 : ℝ))) • gradient errata2Profile y := by
    filter_upwards [hsin_pos] with y hy
    have hnorm_sq : ‖gradient errata2Profile y‖ ^ 2 = S y :=
      norm_gradient_errata2Profile_sq_and_pos.1 y
    rw [anisotropicFlux_apply, hnorm_sq, hexp_R (S y) hy]
  have hflux_unsq : anisotropicFlux (fun g ↦ deriv R g) errata2Profile =ᶠ[𝓝 errata2Point]
      fun y ↦ ((3 / 4 : ℝ) * (S y) ^ (-(1 / 8 : ℝ))) • gradient errata2Profile y := by
    filter_upwards [hsin_pos] with y hy
    have hnorm : ‖gradient errata2Profile y‖ = (S y) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sin (y.ofLp 0) ^ 2 + Real.sin (y.ofLp 1) ^ 2 =
          ‖gradient errata2Profile y‖ ^ 2 :=
        (norm_gradient_errata2Profile_sq_and_pos.1 y).symm
      change ‖gradient errata2Profile y‖ =
        Real.sqrt (Real.sin (y.ofLp 0) ^ 2 + Real.sin (y.ofLp 1) ^ 2)
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    have hpos_n : 0 < ‖gradient errata2Profile y‖ := by
      rw [hnorm]; exact Real.rpow_pos_of_pos hy _
    rw [anisotropicFlux_apply, hexp_R _ hpos_n, hnorm, ← Real.rpow_mul hy.le]
    have hexp_eq : (1 / 2 : ℝ) * -(1 / 4 : ℝ) = -(1 / 8 : ℝ) := by norm_num
    rw [hexp_eq]
  have hdiv_sq : spatialDiv (anisotropicFlux (fun g ↦ deriv R (g ^ 2)) errata2Profile)
      errata2Point = -(3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (-(1 / 4 : ℝ) - 1) *
        ((3 / 2 : ℝ) + -(1 / 4 : ℝ)) * (Real.sqrt 2 / 2) := by
    rw [spatialDiv_apply, hflux_sq.fderiv_eq, ← spatialDiv_apply, hdiv_power]
  have hdiv_unsq : spatialDiv (anisotropicFlux (fun g ↦ deriv R g) errata2Profile)
      errata2Point = -(3 / 4 : ℝ) * (3 / 2 : ℝ) ^ (-(1 / 8 : ℝ) - 1) *
        ((3 / 2 : ℝ) + -(1 / 8 : ℝ)) * (Real.sqrt 2 / 2) := by
    rw [spatialDiv_apply, hflux_unsq.fderiv_eq, ← spatialDiv_apply, hdiv_power]
  dsimp only [u₀]
  rw [one_mul, sub_sub_cancel_left, hdiv_unsq, hdiv_sq]
  have hlt1 : (3 / 2 : ℝ) ^ (-(5 / 4 : ℝ)) < (3 / 2 : ℝ) ^ (-(9 / 8 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hpos1 : 0 < (3 / 2 : ℝ) ^ (-(5 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hexp1 : (-(1 / 4 : ℝ) - 1) = -(5 / 4 : ℝ) := by norm_num
  have hexp2 : (-(1 / 8 : ℝ) - 1) = -(9 / 8 : ℝ) := by norm_num
  have hc1 : (3 / 2 : ℝ) + -(1 / 4 : ℝ) = 5 / 4 := by norm_num
  have hc2 : (3 / 2 : ℝ) + -(1 / 8 : ℝ) = 11 / 8 := by norm_num
  rw [hexp1, hexp2, hc1, hc2]
  intro heq
  nlinarith

end Errata2Counterexample

/-! ### Global `C¹` Minimizer Counterexample at `d_p = 3 / 2`, `K = 1 / 10`, `η = 10 ^ 4` -/

section CubicCosCounterexample

/-- Smooth one-variable cosine-cubic profile `u*(x₁, x₂) = cos x₁ - (1 / 3) cos³ x₁` on `ℝ²`. -/
noncomputable def cubicCosProfile (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (x.ofLp 0) - (1 / 3) * Real.cos (x.ofLp 0) ^ 3

@[simp, grind =]
theorem cubicCosProfile_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cubicCosProfile x = Real.cos (x.ofLp 0) - (1 / 3) * Real.cos (x.ofLp 0) ^ 3 := rfl

/-- `cubicCosProfile` is analytic (`ContDiff ℝ ⊤`) everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_cubicCosProfile : ContDiff ℝ ⊤ cubicCosProfile := by
  have hc0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x.ofLp 0)) :=
    Real.contDiff_cos.comp (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2)))
  exact hc0.sub (contDiff_const.mul (hc0.pow 3))

/-- Exact gradient formula `∇ cubicCosProfile (x₁, x₂) = (-sin³ x₁, 0)` everywhere on `ℝ²`. -/
theorem gradient_cubicCosProfile (x : EuclideanSpace ℝ (Fin 2)) :
    gradient cubicCosProfile x = WithLp.toLp 2 ![-Real.sin (x.ofLp 0) ^ 3, 0] := by
  have h1d : HasDerivAt (fun r : ℝ ↦ Real.cos r - (1 / 3 : ℝ) * Real.cos r ^ 3)
      (-Real.sin (x.ofLp 0) ^ 3) (x.ofLp 0) := by
    have hc := Real.hasDerivAt_cos (x.ofLp 0)
    convert hc.sub ((hc.pow 3).const_mul (1 / 3 : ℝ)) using 1
    push_cast; linear_combination -Real.sin (x.ofLp 0) * Real.sin_sq_add_cos_sq (x.ofLp 0)
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := PiLp.hasFDerivAt_apply 2 x 0
  have hfd : HasFDerivAt cubicCosProfile
      ((-Real.sin (x.ofLp 0) ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    HasDerivAt.comp_hasFDerivAt
      (h₂ := fun r : ℝ ↦ Real.cos r - (1 / 3 : ℝ) * Real.cos r ^ 3) x h1d hp
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]; convert hfd using 1; ext v
  rw [InnerProductSpace.toDual_apply_apply, smul_apply, EuclideanSpace.coe_proj,
    PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- `cubicCosProfile` satisfies the homogeneous Neumann boundary condition `⟨∇u*, n⟩ = 0` at every
point of `frontier piSquare2D` (for any horizon `T`). -/
theorem satisfiesNeumannBC_cubicCosProfile (T : ℝ) :
    SatisfiesNeumannBC piSquare2D T piSquare2DNormal (fun x _ ↦ cubicCosProfile x) := by
  rw [satisfiesNeumannBC_iff]; intro x _ _ _
  refine ⟨(contDiff_cubicCosProfile.differentiable (by simp)) x, ?_⟩
  rw [gradient_cubicCosProfile, piSquare2DNormal, PiLp.inner_apply, Fin.sum_univ_two]
  dsimp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [RCLike.inner_apply, conj_trivial, mul_zero, add_zero]
  split_ifs with h1 h2 <;> simp_all

private lemma norm_gradient_cubicCosProfile_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient cubicCosProfile x‖ ^ 2 = (Real.sin (x.ofLp 0) ^ 3) ^ 2 := by
  rw [gradient_cubicCosProfile, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- At every interior point `x ∈ piSquare2D`, `‖∇ cubicCosProfile x‖ = sin³(x₁) > 0`. -/
theorem norm_gradient_cubicCosProfile_and_pos :
    (∀ x ∈ piSquare2D, ‖gradient cubicCosProfile x‖ = Real.sin (x.ofLp 0) ^ 3) ∧
      ∀ x ∈ piSquare2D, 0 < ‖gradient cubicCosProfile x‖ := by
  have hnorm : ∀ x ∈ piSquare2D, ‖gradient cubicCosProfile x‖ = Real.sin (x.ofLp 0) ^ 3 :=
    fun x hx ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_gradient_cubicCosProfile_sq,
        Real.sqrt_sq (pow_pos (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2) 3).le]
  exact ⟨hnorm, fun x hx ↦ hnorm x hx ▸ pow_pos (Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2) 3⟩

private noncomputable def cubicCosPsiDeriv1D (s : ℝ) : ℝ :=
  -(9 / 8 : ℝ) * Real.sqrt (max 0 (Real.sin s)) * Real.cos s -
    (3 / 10 : ℝ) * Real.sin s ^ 2 * Real.cos s

private lemma continuous_cubicCosPsiDeriv1D : Continuous cubicCosPsiDeriv1D :=
  ((continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max Real.continuous_sin))).mul
    Real.continuous_cos).sub ((continuous_const.mul (Real.continuous_sin.pow 2)).mul
      Real.continuous_cos)

/-- Globally continuous extension to `ℝ²` of `∇ · (R'(‖∇u*‖²) ∇u*)` for `u* = cubicCosProfile` and
`R = elasticNetRegularizer (3 / 2) (1 / 10)`. -/
noncomputable def cubicCosDivExt (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(9 / 8) * Real.sqrt (max 0 (Real.sin (x.ofLp 0))) * Real.cos (x.ofLp 0) -
    (3 / 10) * Real.sin (x.ofLp 0) ^ 2 * Real.cos (x.ofLp 0)

@[simp, grind =]
theorem cubicCosDivExt_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cubicCosDivExt x = -(9 / 8) * Real.sqrt (max 0 (Real.sin (x.ofLp 0))) * Real.cos (x.ofLp 0) -
      (3 / 10) * Real.sin (x.ofLp 0) ^ 2 * Real.cos (x.ofLp 0) := rfl

/-- `cubicCosDivExt` is continuous on all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_cubicCosDivExt : Continuous cubicCosDivExt :=
  continuous_cubicCosPsiDeriv1D.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

private noncomputable def cubicCosSinFlux (β : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(3 / 4 : ℝ) * Real.sin (y.ofLp 0) ^ β - (1 / 10 : ℝ) * Real.sin (y.ofLp 0) ^ 3, 0]

private lemma differentiableAt_and_spatialDiv_cubicCosSinFlux (β : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ piSquare2D) :
    DifferentiableAt ℝ (cubicCosSinFlux β) x ∧
      spatialDiv (cubicCosSinFlux β) x =
        -(3 / 4 : ℝ) * β * Real.sin (x.ofLp 0) ^ (β - 1) * Real.cos (x.ofLp 0) -
          (3 / 10 : ℝ) * Real.sin (x.ofLp 0) ^ 2 * Real.cos (x.ofLp 0) := by
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
  have hrp := (hasFDerivAt_coord_sin x 0).rpow_const (p := β) (Or.inl hsin_pos.ne')
  have hcb := (hasFDerivAt_coord_sin x 0).pow 3
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (cubicCosSinFlux β y).ofLp 0)
      ((-(3 / 4 : ℝ) * β * Real.sin (x.ofLp 0) ^ (β - 1) * Real.cos (x.ofLp 0) -
          (3 / 10 : ℝ) * Real.sin (x.ofLp 0) ^ 2 * Real.cos (x.ofLp 0)) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      -(3 / 4 : ℝ) * Real.sin (y.ofLp 0) ^ β - (1 / 10 : ℝ) * Real.sin (y.ofLp 0) ^ 3) _ x
    convert (hrp.const_mul (-(3 / 4 : ℝ))).sub (hcb.const_mul (1 / 10 : ℝ)) using 1
    ext v; simp only [sub_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, nsmul_eq_mul]
    push_cast; ring
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (cubicCosSinFlux β y).ofLp 1)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := hasFDerivAt_const (0 : ℝ) x
  have hdiff : DifferentiableAt ℝ (cubicCosSinFlux β) x :=
    (differentiableAt_piLp 2).2 fun i ↦ by fin_cases i; exacts [hf0.differentiableAt,
      hf1.differentiableAt]
  refine ⟨hdiff, ?_⟩
  have hcoord0 := (PiLp.hasFDerivAt_apply 2 (cubicCosSinFlux β x) 0).comp x hdiff.hasFDerivAt
  have hcoord1 := (PiLp.hasFDerivAt_apply 2 (cubicCosSinFlux β x) 1).comp x hdiff.hasFDerivAt
  change HasFDerivAt (fun y ↦ (cubicCosSinFlux β y).ofLp 0)
      ((PiLp.proj 2 (fun _ ↦ ℝ) 0).comp (fderiv ℝ (cubicCosSinFlux β) x)) x at hcoord0
  change HasFDerivAt (fun y ↦ (cubicCosSinFlux β y).ofLp 1)
      ((PiLp.proj 2 (fun _ ↦ ℝ) 1).comp (fderiv ℝ (cubicCosSinFlux β) x)) x at hcoord1
  have he0 := DFunLike.congr_fun (hcoord0.unique hf0) (EuclideanSpace.single 0 1)
  have he1 := DFunLike.congr_fun (hcoord1.unique hf1) (EuclideanSpace.single 1 1)
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_apply, smul_eq_mul,
    zero_apply] at he0 he1
  rw [spatialDiv_fin2, he0, he1]; simp [EuclideanSpace.single]

private lemma smul_gradient_cubicCosProfile_eq_sinFlux {y : EuclideanSpace ℝ (Fin 2)}
    (hsin : 0 < Real.sin (y.ofLp 0)) (α β : ℝ) (hαβ : α + 3 = β) :
    ((3 / 4 : ℝ) * Real.sin (y.ofLp 0) ^ α + (1 / 10 : ℝ)) • gradient cubicCosProfile y =
      cubicCosSinFlux β y := by
  have hprod : Real.sin (y.ofLp 0) ^ α * Real.sin (y.ofLp 0) ^ 3 = Real.sin (y.ofLp 0) ^ β := by
    rw [← Real.rpow_natCast (Real.sin (y.ofLp 0)) 3, ← Real.rpow_add hsin, ← hαβ]; push_cast; rfl
  rw [gradient_cubicCosProfile]; ext i; fin_cases i
  · change ((3 / 4 : ℝ) * Real.sin (y.ofLp 0) ^ α + (1 / 10 : ℝ)) * (-Real.sin (y.ofLp 0) ^ 3) =
      -(3 / 4 : ℝ) * Real.sin (y.ofLp 0) ^ β - (1 / 10 : ℝ) * Real.sin (y.ofLp 0) ^ 3
    linear_combination -(3 / 4 : ℝ) * hprod
  · simp [cubicCosSinFlux]

private lemma flux_sq_cubicCosProfile_eq_on {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ piSquare2D) :
    anisotropicFlux (fun g ↦ deriv (elasticNetRegularizer (3 / 2) (1 / 10)) (g ^ 2))
        cubicCosProfile y = cubicCosSinFlux (3 / 2) y ∧
    anisotropicFlux (elasticNetDiffusivity (3 / 2) (1 / 10)) cubicCosProfile y =
      cubicCosSinFlux (3 / 2) y := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hy.1.1 hy.1.2
  have hg_pos := norm_gradient_cubicCosProfile_and_pos.2 y hy
  have hc_eval : elasticNetDiffusivity (3 / 2) (1 / 10) ‖gradient cubicCosProfile y‖ =
      (3 / 4 : ℝ) * Real.sin (y.ofLp 0) ^ (-(3 / 2 : ℝ)) + (1 / 10 : ℝ) := by
    rw [elasticNetDiffusivity_eq_rpow (3 / 2) (1 / 10) hg_pos,
      norm_gradient_cubicCosProfile_and_pos.1 y hy, ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul hsin.le]; norm_num
  have hvec : elasticNetDiffusivity (3 / 2) (1 / 10) ‖gradient cubicCosProfile y‖ •
      gradient cubicCosProfile y = cubicCosSinFlux (3 / 2) y :=
    hc_eval ▸ smul_gradient_cubicCosProfile_eq_sinFlux hsin _ _ (by norm_num)
  exact ⟨by rw [anisotropicFlux_apply, deriv_elasticNetRegularizer_sq _ _ hg_pos, hvec],
    by rw [anisotropicFlux_apply, hvec]⟩

/-- On `piSquare2D`, the spatial divergence of the `R'(‖∇u*‖²) ∇u*` flux for `u* = cubicCosProfile`
and `R = elasticNetRegularizer (3 / 2) (1 / 10)` coincides with `cubicCosDivExt`. -/
theorem spatialDiv_flux_sq_cubicCosProfile_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ piSquare2D) :
    spatialDiv (anisotropicFlux (fun g ↦ deriv (elasticNetRegularizer (3 / 2) (1 / 10)) (g ^ 2))
      cubicCosProfile) x = cubicCosDivExt x := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
  have hev : anisotropicFlux (fun g ↦ deriv (elasticNetRegularizer (3 / 2) (1 / 10)) (g ^ 2))
      cubicCosProfile =ᶠ[𝓝 x] cubicCosSinFlux (3 / 2) := by
    filter_upwards [piSquare2D_nonempty_isOpen_isBounded.2.1.mem_nhds hx] with y hy
    exact (flux_sq_cubicCosProfile_eq_on hy).1
  rw [spatialDiv_apply, hev.fderiv_eq, ← spatialDiv_apply,
    (differentiableAt_and_spatialDiv_cubicCosSinFlux (3 / 2) hx).2, cubicCosDivExt_apply,
    max_eq_right hsin.le, Real.sqrt_eq_rpow]; norm_num

/-- Globally continuous source data `u₀` for which `cubicCosProfile` is the global `C¹` minimizer
of `printedVariationalEnergy` with `η = 10 ^ 4` and `R = elasticNetRegularizer (3 / 2) (1 / 10)`. -/
noncomputable def cubicCosPrintedData (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cubicCosProfile x - (2 / (10 ^ 4 : ℝ)) * cubicCosDivExt x

@[simp, grind =]
theorem cubicCosPrintedData_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cubicCosPrintedData x = cubicCosProfile x - (2 / (10 ^ 4 : ℝ)) * cubicCosDivExt x := rfl

/-- `cubicCosPrintedData` is continuous on all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_cubicCosPrintedData : Continuous cubicCosPrintedData :=
  contDiff_cubicCosProfile.continuous.sub (continuous_const.mul continuous_cubicCosDivExt)

/-- Globally continuous source data `u₀` for which `cubicCosProfile` globally minimizes
`variationalEnergy` and solves `SatisfiesStationaryNordstrom` (`η = 10 ^ 4`, `d_p = 3 / 2`,
`K = 1 / 10`). -/
noncomputable def cubicCosCorrectedData (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  cubicCosProfile x - (1 / (10 ^ 4 : ℝ)) * cubicCosDivExt x

@[simp, grind =]
theorem cubicCosCorrectedData_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cubicCosCorrectedData x = cubicCosProfile x - (1 / (10 ^ 4 : ℝ)) * cubicCosDivExt x := rfl

/-- `cubicCosCorrectedData` is continuous on all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_cubicCosCorrectedData : Continuous cubicCosCorrectedData :=
  contDiff_cubicCosProfile.continuous.sub (continuous_const.mul continuous_cubicCosDivExt)

private lemma pow_rpow_eq_pow {u : ℝ} (hu : 0 ≤ u) (m k : ℕ) (r : ℝ) (hmr : (m : ℝ) * r = (k : ℝ)) :
    (u ^ m) ^ r = u ^ k := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu, hmr, Real.rpow_natCast]

private lemma elasticNetRegularizer_three_halves_subgradient
    {σ : ℝ} (hσ : 0 ≤ σ) (g : EuclideanSpace ℝ (Fin 2)) :
    2 * (-(3 / 4 : ℝ) * σ ^ (3 / 2 : ℝ) - (1 / 10 : ℝ) * σ ^ 3) * (g.ofLp 0 - (-σ ^ 3)) ≤
      elasticNetRegularizer (3 / 2) (1 / 10) (‖g‖ ^ 2) -
        elasticNetRegularizer (3 / 2) (1 / 10) ((σ ^ 3) ^ 2) := by
  let a : ℝ := g.ofLp 0; let p : ℝ := Real.sqrt |a|; let q : ℝ := Real.sqrt σ
  have hp : 0 ≤ p := Real.sqrt_nonneg |a|; have hq : 0 ≤ q := Real.sqrt_nonneg σ
  have hp2 : p ^ 2 = |a| := Real.sq_sqrt (abs_nonneg a); have hq2 : q ^ 2 = σ := Real.sq_sqrt hσ
  have ha2 : a ^ 2 = p ^ 4 := by rw [← sq_abs a, ← hp2]; ring
  have hσ3 : σ ^ 3 = q ^ 6 := by rw [← hq2]; ring
  have hσ6 : (σ ^ 3) ^ 2 = q ^ 12 := by rw [hσ3]; ring
  have ha2_le : a ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith [sq_nonneg (g.ofLp 1)]
  have hrpow_le : p ^ 3 ≤ (‖g‖ ^ 2) ^ ((3 / 2 : ℝ) / 2) :=
    (ha2 ▸ pow_rpow_eq_pow hp 4 3 ((3 / 2 : ℝ) / 2) (by norm_num)) ▸
      Real.rpow_le_rpow (sq_nonneg a) ha2_le (by norm_num)
  have hq_rpow : ((σ ^ 3) ^ 2) ^ ((3 / 2 : ℝ) / 2) = q ^ 9 :=
    hσ6 ▸ pow_rpow_eq_pow hq 12 9 ((3 / 2 : ℝ) / 2) (by norm_num)
  have hσ_rpow : σ ^ (3 / 2 : ℝ) = q ^ 3 := hq2 ▸ pow_rpow_eq_pow hq 2 3 (3 / 2 : ℝ) (by norm_num)
  have hcubic_id : p ^ 3 - q ^ 9 =
      (p - q ^ 3) ^ 2 * (p + q ^ 3 / 2) + (3 / 2 : ℝ) * q ^ 3 * (p ^ 2 - q ^ 6) := by ring
  have hcubic_nn : 0 ≤ (p - q ^ 3) ^ 2 * (p + q ^ 3 / 2) := by positivity
  have hneg_le : -a ≤ p ^ 2 := hp2.symm ▸ neg_le_abs a
  have hq3_nn : 0 ≤ q ^ 3 := pow_nonneg hq 3; have hquad_nn : 0 ≤ (a + σ ^ 3) ^ 2 := sq_nonneg _
  rw [elasticNetRegularizer_apply, elasticNetRegularizer_apply]
  change 2 * (-(3 / 4 : ℝ) * σ ^ (3 / 2 : ℝ) - (1 / 10 : ℝ) * σ ^ 3) * (a - (-σ ^ 3)) ≤ _
  rw [hq_rpow, hσ_rpow]; rw [hσ3] at hquad_nn ⊢; nlinarith

private noncomputable def cubicCosPsi1D (s : ℝ) : ℝ :=
  -(3 / 4 : ℝ) * (max 0 (Real.sin s)) ^ (3 / 2 : ℝ) - (1 / 10 : ℝ) * Real.sin s ^ 3

private lemma continuous_cubicCosPsi1D : Continuous cubicCosPsi1D :=
  (continuous_const.mul ((continuous_const.max Real.continuous_sin).rpow_const
    fun _ ↦ Or.inr (by norm_num))).sub (continuous_const.mul (Real.continuous_sin.pow 3))

private lemma hasDerivAt_cubicCosPsi1D_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) :
    HasDerivAt cubicCosPsi1D (cubicCosPsiDeriv1D s) s := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hev : cubicCosPsi1D =ᶠ[𝓝 s]
      fun y ↦ -(3 / 4 : ℝ) * Real.sin y ^ (3 / 2 : ℝ) - (1 / 10 : ℝ) * Real.sin y ^ 3 := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
    dsimp only [cubicCosPsi1D]; rw [max_eq_right (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).le]
  have hd1 := ((Real.hasDerivAt_sin s).rpow_const (p := (3 / 2 : ℝ))
    (Or.inl hsin.ne')).const_mul (-(3 / 4 : ℝ))
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert hd1.sub (((Real.hasDerivAt_sin s).pow 3).const_mul (1 / 10 : ℝ)) using 1
  dsimp only [cubicCosPsiDeriv1D]
  rw [max_eq_right hsin.le, Real.sqrt_eq_rpow, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  push_cast; ring

private lemma setIntegral_cubicCosPsi_grad_eq {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ContDiff ℝ 1 w) :
    (∫ x in piSquare2D, cubicCosPsi1D (x.ofLp 0) * (gradient w x).ofLp 0) =
      -(∫ x in piSquare2D, cubicCosDivExt x * w x) := by
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 ![z.1, z.2]
  have hφ_c1 : ContDiff ℝ 1 φ :=
    (contDiff_piLp 2).2 fun i ↦ by fin_cases i; exacts [contDiff_fst, contDiff_snd]
  have hxφ : ∀ x : EuclideanSpace ℝ (Fin 2), φ (x.ofLp 0, x.ofLp 1) = x := fun x ↦ by
    ext i; fin_cases i <;> rfl
  have hgrad_cont := hw.continuous_gradient (by simp)
  let G : ℝ × ℝ → ℝ := fun z ↦ cubicCosPsi1D z.1 * (gradient w (φ z)).ofLp 0
  let H : ℝ × ℝ → ℝ := fun z ↦ cubicCosPsiDeriv1D z.1 * w (φ z)
  have hG_cont : Continuous G := (continuous_cubicCosPsi1D.comp continuous_fst).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (hgrad_cont.comp hφ_c1.continuous))
  have hH_cont : Continuous H :=
    (continuous_cubicCosPsiDeriv1D.comp continuous_fst).mul (hw.continuous.comp hφ_c1.continuous)
  have hiter_swap : ∀ F : ℝ × ℝ → ℝ, Continuous F → (∫ x in piSquare2D, F (x.ofLp 0, x.ofLp 1)) =
      ∫ t in (0 : ℝ)..Real.pi, ∫ s in (0 : ℝ)..Real.pi, F (s, t) := fun F hF ↦
    (setIntegral_piSquare2D_eq_iterated F hF.continuousOn).trans <|
      intervalIntegral_intervalIntegral_swap
        ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have hlhs : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      cubicCosPsi1D (x.ofLp 0) * (gradient w x).ofLp 0) = fun x ↦ G (x.ofLp 0, x.ofLp 1) := by
    ext x; dsimp only [G]; rw [hxφ x]
  have hrhs : (fun x : EuclideanSpace ℝ (Fin 2) ↦ cubicCosDivExt x * w x) =
      fun x ↦ H (x.ofLp 0, x.ofLp 1) := by
    ext x; dsimp only [H, cubicCosPsiDeriv1D, cubicCosDivExt_apply]; rw [hxφ x]
  rw [hlhs, hrhs, hiter_swap G hG_cont, hiter_swap H hH_cont, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hslice : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ w (φ (r, t)))
      ((gradient w (φ (s, t))).ofLp 0) s := fun s ↦ by
    have hcomp := (((hw.differentiable (by simp)) (φ (s, t))).hasGradientAt).hasFDerivAt
      |>.comp_hasDerivAt s (hasDerivAt_pair_toLp_fst s t)
    change HasDerivAt (fun r : ℝ ↦ w (φ (r, t))) _ s at hcomp; convert hcomp using 1
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp
  have hcont_p : Continuous (fun s : ℝ ↦ φ (s, t)) :=
    hφ_c1.continuous.comp (continuous_id.prodMk continuous_const)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := cubicCosPsi1D) (u' := cubicCosPsiDeriv1D)
    (v := fun s ↦ w (φ (s, t))) (v' := fun s ↦ (gradient w (φ (s, t))).ofLp 0)
    continuous_cubicCosPsi1D.continuousOn (hw.continuous.comp hcont_p).continuousOn
    (fun s hs ↦ hasDerivAt_cubicCosPsi1D_of_mem_Ioo
      (by rwa [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hs))
    (fun s _ ↦ hslice s) (continuous_cubicCosPsiDeriv1D.intervalIntegrable 0 Real.pi)
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (hgrad_cont.comp hcont_p)).intervalIntegrable 0 Real.pi)
  have he0 : cubicCosPsi1D 0 = 0 := by simp [cubicCosPsi1D, Real.zero_rpow]
  have hep : cubicCosPsi1D Real.pi = 0 := by simp [cubicCosPsi1D, Real.zero_rpow]
  simp only [he0, hep, zero_mul, sub_zero, zero_sub] at hparts; exact hparts

private lemma integrableOn_piSquare2D_of_continuous (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : Continuous f) : IntegrableOn f piSquare2D :=
  (hf.continuousOn.integrableOn_compact
    piSquare2D_nonempty_isOpen_isBounded.2.2.isCompact_closure).mono_set subset_closure

private lemma setIntegral_elasticNet_cubicCosProfile_sub_ge
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiff ℝ 1 v) :
    -2 * (∫ x in piSquare2D, cubicCosDivExt x * (v x - cubicCosProfile x)) ≤
      (∫ x in piSquare2D, elasticNetRegularizer (3 / 2) (1 / 10) (‖gradient v x‖ ^ 2)) -
        ∫ x in piSquare2D,
          elasticNetRegularizer (3 / 2) (1 / 10) (‖gradient cubicCosProfile x‖ ^ 2) := by
  let R := elasticNetRegularizer (3 / 2) (1 / 10)
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := v - cubicCosProfile
  have hu_c1 : ContDiff ℝ 1 cubicCosProfile := contDiff_cubicCosProfile.of_le le_top
  have hw_c1 : ContDiff ℝ 1 w := hv.sub hu_c1
  have hR_cont : Continuous R :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).add (continuous_const.mul continuous_id)
  have hRv_cont : Continuous (fun x ↦ R (‖gradient v x‖ ^ 2)) :=
    hR_cont.comp ((hv.continuous_gradient (by simp)).norm.pow 2)
  have hRu_cont : Continuous (fun x ↦ R (‖gradient cubicCosProfile x‖ ^ 2)) :=
    hR_cont.comp ((hu_c1.continuous_gradient (by simp)).norm.pow 2)
  have hint_Rv := integrableOn_piSquare2D_of_continuous _ hRv_cont
  have hint_Ru := integrableOn_piSquare2D_of_continuous _ hRu_cont
  have hint_diff := integrableOn_piSquare2D_of_continuous
    (fun x ↦ R (‖gradient v x‖ ^ 2) - R (‖gradient cubicCosProfile x‖ ^ 2)) (hRv_cont.sub hRu_cont)
  have hint_psi := integrableOn_piSquare2D_of_continuous
    (fun x ↦ 2 * (cubicCosPsi1D (x.ofLp 0) * (gradient w x).ofLp 0))
    (continuous_const.mul <|
      (continuous_cubicCosPsi1D.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (hw_c1.continuous_gradient (by simp))))
  have hpt : ∀ x ∈ piSquare2D, 2 * (cubicCosPsi1D (x.ofLp 0) * (gradient w x).ofLp 0) ≤
      R (‖gradient v x‖ ^ 2) - R (‖gradient cubicCosProfile x‖ ^ 2) := fun x hx ↦ by
    have hsin := Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
    have hgw : (gradient w x).ofLp 0 = (gradient v x).ofLp 0 - (-Real.sin (x.ofLp 0) ^ 3) := by
      change (gradient (v - cubicCosProfile) x).ofLp 0 = _
      rw [TauCeti.gradient_sub ((hv.differentiable (by simp)) x)
        ((contDiff_cubicCosProfile.differentiable (by simp)) x), gradient_cubicCosProfile]; rfl
    have hpsi : cubicCosPsi1D (x.ofLp 0) =
        -(3 / 4 : ℝ) * Real.sin (x.ofLp 0) ^ (3 / 2 : ℝ) - (1 / 10 : ℝ) * Real.sin (x.ofLp 0) ^ 3 :=
      by dsimp only [cubicCosPsi1D]; rw [max_eq_right hsin.le]
    rw [hpsi, hgw, ← mul_assoc]; dsimp only [R]; rw [norm_gradient_cubicCosProfile_sq x]
    exact elasticNetRegularizer_three_halves_subgradient hsin.le (gradient v x)
  have hmono := setIntegral_mono_on hint_psi hint_diff
    piSquare2D_nonempty_isOpen_isBounded.2.1.measurableSet hpt
  rw [integral_const_mul, setIntegral_cubicCosPsi_grad_eq hw_c1,
    integral_sub hint_Rv hint_Ru] at hmono
  dsimp only [R, w, Pi.sub_apply] at hmono; linarith

private lemma setIntegral_cubicCos_fidelity_sub {u₀ v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (α : ℝ) (hu₀ : Continuous u₀)
    (hu₀_eq : ∀ x, u₀ x = cubicCosProfile x - (α / (10 ^ 4 : ℝ)) * cubicCosDivExt x)
    (hv : ContDiff ℝ 1 v) :
    (∫ x in piSquare2D, (u₀ x - v x) ^ 2) - (∫ x in piSquare2D, (u₀ x - cubicCosProfile x) ^ 2) =
      (∫ x in piSquare2D, (v x - cubicCosProfile x) ^ 2) +
        (2 * α / (10 ^ 4 : ℝ)) *
          ∫ x in piSquare2D, cubicCosDivExt x * (v x - cubicCosProfile x) := by
  have hi1 := integrableOn_piSquare2D_of_continuous (fun x ↦ (u₀ x - v x) ^ 2)
    ((hu₀.sub hv.continuous).pow 2)
  have hi2 := integrableOn_piSquare2D_of_continuous (fun x ↦ (u₀ x - cubicCosProfile x) ^ 2)
    ((hu₀.sub contDiff_cubicCosProfile.continuous).pow 2)
  have hiw := integrableOn_piSquare2D_of_continuous (fun x ↦ (v x - cubicCosProfile x) ^ 2)
    ((hv.continuous.sub contDiff_cubicCosProfile.continuous).pow 2)
  have hidw := integrableOn_piSquare2D_of_continuous
    (fun x ↦ cubicCosDivExt x * (v x - cubicCosProfile x))
    (continuous_cubicCosDivExt.mul (hv.continuous.sub contDiff_cubicCosProfile.continuous))
  have hpt : (fun x ↦ (u₀ x - v x) ^ 2 - (u₀ x - cubicCosProfile x) ^ 2) = fun x ↦
      (v x - cubicCosProfile x) ^ 2 +
        (2 * α / (10 ^ 4 : ℝ)) * (cubicCosDivExt x * (v x - cubicCosProfile x)) := by
    ext x; rw [hu₀_eq x]; ring
  rw [← integral_sub hi1 hi2, hpt, integral_add hiw (hidw.const_mul _), integral_const_mul]

/-- `cubicCosProfile` globally minimizes `printedVariationalEnergy` over `{v | ContDiff ℝ 1 v}` at
`η = 10 ^ 4`, `d_p = 3 / 2`, `K = 1 / 10`, with coercivity gap `((10 ^ 4) / 2) ∫_Ω (v - u*)²`. -/
theorem isMinOn_printedVariationalEnergy_cubicCosProfile :
    IsMinOn (printedVariationalEnergy piSquare2D (10 ^ 4) cubicCosPrintedData
        (elasticNetRegularizer (3 / 2) (1 / 10)))
      {v : EuclideanSpace ℝ (Fin 2) → ℝ | ContDiff ℝ 1 v} cubicCosProfile ∧
    ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 v →
      ((10 ^ 4 : ℝ) / 2) * (∫ x in piSquare2D, (v x - cubicCosProfile x) ^ 2) ≤
        printedVariationalEnergy piSquare2D (10 ^ 4) cubicCosPrintedData
          (elasticNetRegularizer (3 / 2) (1 / 10)) v -
        printedVariationalEnergy piSquare2D (10 ^ 4) cubicCosPrintedData
          (elasticNetRegularizer (3 / 2) (1 / 10)) cubicCosProfile := by
  refine (and_comm.trans (and_iff_left_of_imp fun hgap v hv ↦ ?_)).mpr fun v hv ↦ ?_
  · change printedVariationalEnergy _ _ _ _ cubicCosProfile ≤ printedVariationalEnergy _ _ _ _ v
    have hnn : 0 ≤ ∫ x in piSquare2D, (v x - cubicCosProfile x) ^ 2 :=
      setIntegral_nonneg piSquare2D_nonempty_isOpen_isBounded.2.1.measurableSet fun _ _ ↦
        sq_nonneg _
    linarith [hgap v hv]
  · have hfid := setIntegral_cubicCos_fidelity_sub 2 continuous_cubicCosPrintedData
      cubicCosPrintedData_apply hv
    have hreg := setIntegral_elasticNet_cubicCosProfile_sub_ge hv
    simp only [printedVariationalEnergy_apply]; linarith

/-- `cubicCosProfile` globally minimizes `variationalEnergy` over `{v | ContDiff ℝ 1 v}` at
`η = 10 ^ 4`, `d_p = 3 / 2`, `K = 1 / 10`, with coercivity gap `((10 ^ 4) / 2) ∫_Ω (v - u*)²`. -/
theorem isMinOn_variationalEnergy_cubicCosProfile :
    IsMinOn (variationalEnergy piSquare2D (10 ^ 4) cubicCosCorrectedData
        (elasticNetRegularizer (3 / 2) (1 / 10)))
      {v : EuclideanSpace ℝ (Fin 2) → ℝ | ContDiff ℝ 1 v} cubicCosProfile ∧
    ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 v →
      ((10 ^ 4 : ℝ) / 2) * (∫ x in piSquare2D, (v x - cubicCosProfile x) ^ 2) ≤
        variationalEnergy piSquare2D (10 ^ 4) cubicCosCorrectedData
          (elasticNetRegularizer (3 / 2) (1 / 10)) v -
        variationalEnergy piSquare2D (10 ^ 4) cubicCosCorrectedData
          (elasticNetRegularizer (3 / 2) (1 / 10)) cubicCosProfile := by
  refine (and_comm.trans (and_iff_left_of_imp fun hgap v hv ↦ ?_)).mpr fun v hv ↦ ?_
  · change variationalEnergy _ _ _ _ cubicCosProfile ≤ variationalEnergy _ _ _ _ v
    have hnn : 0 ≤ ∫ x in piSquare2D, (v x - cubicCosProfile x) ^ 2 :=
      setIntegral_nonneg piSquare2D_nonempty_isOpen_isBounded.2.1.measurableSet fun _ _ ↦
        sq_nonneg _
    linarith [hgap v hv]
  · have hfid := setIntegral_cubicCos_fidelity_sub 1 continuous_cubicCosCorrectedData
      cubicCosCorrectedData_apply hv
    have hreg := setIntegral_elasticNet_cubicCosProfile_sub_ge hv
    simp only [variationalEnergy_apply]; linarith

/-- Interior test point `x* = (π / 6, π / 2)` inside the open square `piSquare2D`. -/
noncomputable def errata2SixthPoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.pi / 6, Real.pi / 2]

/-- `errata2SixthPoint` belongs to `piSquare2D`. -/
theorem errata2SixthPoint_mem_piSquare2D : errata2SixthPoint ∈ piSquare2D := by
  rw [mem_piSquare2D_iff, errata2SixthPoint]
  exact ⟨⟨by change 0 < Real.pi / 6; linarith [Real.pi_pos],
    by change Real.pi / 6 < Real.pi; linarith [Real.pi_pos]⟩,
    ⟨by change 0 < Real.pi / 2; linarith [Real.pi_pos],
    by change Real.pi / 2 < Real.pi; linarith [Real.pi_pos]⟩⟩

private lemma cubicCosDivExt_errata2SixthPoint :
    cubicCosDivExt errata2SixthPoint =
      (-(9 / 8 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) - 3 / 40) * (Real.sqrt 3 / 2) := by
  rw [cubicCosDivExt_apply, errata2SixthPoint]
  simp only [Matrix.cons_val_zero, Real.sin_pi_div_six, Real.cos_pi_div_six]
  rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_eq_rpow]; ring

private lemma spatialDiv_flux_unsq_cubicCosProfile_errata2SixthPoint :
    spatialDiv (anisotropicFlux (fun g ↦ deriv (elasticNetRegularizer (3 / 2) (1 / 10)) g)
      cubicCosProfile) errata2SixthPoint =
      (-(27 / 16 : ℝ) * (1 / 2 : ℝ) ^ (5 / 4 : ℝ) - 3 / 40) * (Real.sqrt 3 / 2) := by
  have hev : anisotropicFlux (fun g ↦ deriv (elasticNetRegularizer (3 / 2) (1 / 10)) g)
      cubicCosProfile =ᶠ[𝓝 errata2SixthPoint] cubicCosSinFlux (9 / 4) := by
    filter_upwards [piSquare2D_nonempty_isOpen_isBounded.2.1.mem_nhds
      errata2SixthPoint_mem_piSquare2D] with y hy
    have hsin := Real.sin_pos_of_pos_of_lt_pi hy.1.1 hy.1.2
    have hg_pos := norm_gradient_cubicCosProfile_and_pos.2 y hy
    have hc : deriv (elasticNetRegularizer (3 / 2) (1 / 10)) ‖gradient cubicCosProfile y‖ =
        (3 / 4 : ℝ) * Real.sin (y.ofLp 0) ^ (-(3 / 4 : ℝ)) + (1 / 10 : ℝ) := by
      rw [deriv_elasticNetRegularizer (3 / 2) (1 / 10) hg_pos,
        norm_gradient_cubicCosProfile_and_pos.1 y hy, one_div,
        Real.inv_rpow (pow_nonneg hsin.le 3), ← Real.rpow_neg (pow_nonneg hsin.le 3),
        ← Real.rpow_natCast _ 3, ← Real.rpow_mul hsin.le]; norm_num
    rw [anisotropicFlux_apply, hc]
    exact smul_gradient_cubicCosProfile_eq_sinFlux hsin _ _ (by norm_num)
  rw [spatialDiv_apply, hev.fderiv_eq, ← spatialDiv_apply,
    (differentiableAt_and_spatialDiv_cubicCosSinFlux (9 / 4) errata2SixthPoint_mem_piSquare2D).2,
    errata2SixthPoint]
  simp only [Matrix.cons_val_zero, Real.sin_pi_div_six, Real.cos_pi_div_six]; norm_num; ring

private lemma half_rpow_five_fourths_lt :
    (27 / 16 : ℝ) * (1 / 2 : ℝ) ^ (5 / 4 : ℝ) < (9 / 8 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
  have hsplit : (1 / 2 : ℝ) ^ (5 / 4 : ℝ) =
      (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  have hthree_fourths : (1 / 2 : ℝ) ^ (3 / 4 : ℝ) < 2 / 3 := by
    by_contra hle; push Not at hle
    have hpow4 := pow_le_pow_left₀ (by norm_num) hle 4
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (3 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hpow4
    norm_num at hpow4
  have hpos : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [hsplit]; nlinarith

/-- Missing-`1 / 2`-prefactor failure at `errata2SixthPoint = (π / 6, π / 2)` for the global `C¹`
minimizer `cubicCosProfile` of `printedVariationalEnergy` (`d_p = 3 / 2`, `K = 1 / 10`,
`η = 10 ^ 4`): the `R'(‖∇u‖²)` Euler–Lagrange residual is nonzero. -/
theorem cubicCos_eulerLagrange_sq_ne_zero :
    spatialDiv (anisotropicFlux (fun g ↦ deriv (elasticNetRegularizer (3 / 2) (1 / 10)) (g ^ 2))
        cubicCosProfile) errata2SixthPoint +
      (10 ^ 4 : ℝ) *
        (cubicCosPrintedData errata2SixthPoint - cubicCosProfile errata2SixthPoint) ≠ 0 := by
  rw [spatialDiv_flux_sq_cubicCosProfile_eq errata2SixthPoint_mem_piSquare2D,
    cubicCosPrintedData_apply, sub_sub_cancel_left, cubicCosDivExt_errata2SixthPoint]
  have hhalf : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  intro heq; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- Literally printed `R'(‖∇u‖)` Euler–Lagrange failure at `errata2SixthPoint = (π / 6, π / 2)` on
the global `C¹` minimizer `cubicCosProfile` of `printedVariationalEnergy` (`d_p = 3 / 2`,
`K = 1 / 10`, `η = 10 ^ 4`). -/
theorem cubicCos_eulerLagrange_printed_ne_zero :
    spatialDiv (anisotropicFlux (fun g ↦ deriv (elasticNetRegularizer (3 / 2) (1 / 10)) g)
        cubicCosProfile) errata2SixthPoint +
      (10 ^ 4 : ℝ) *
        (cubicCosPrintedData errata2SixthPoint - cubicCosProfile errata2SixthPoint) ≠ 0 := by
  rw [spatialDiv_flux_unsq_cubicCosProfile_errata2SixthPoint, cubicCosPrintedData_apply,
    sub_sub_cancel_left, cubicCosDivExt_errata2SixthPoint]
  have hhalf : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  intro heq; nlinarith [half_rpow_five_fourths_lt, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- On `cubicCosCorrectedData`, `cubicCosProfile` solves `SatisfiesStationaryNordstrom` throughout
`piSquare2D` with `c = elasticNetDiffusivity (3 / 2) (1 / 10)` and `η = 10 ^ 4`. -/
theorem satisfiesStationaryNordstrom_cubicCosProfile :
    SatisfiesStationaryNordstrom piSquare2D (elasticNetDiffusivity (3 / 2) (1 / 10))
      (10 ^ 4) cubicCosCorrectedData cubicCosProfile := by
  rw [satisfiesStationaryNordstrom_iff]; intro x hx
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
  have hev : anisotropicFlux (elasticNetDiffusivity (3 / 2) (1 / 10)) cubicCosProfile =ᶠ[𝓝 x]
      cubicCosSinFlux (3 / 2) := by
    filter_upwards [piSquare2D_nonempty_isOpen_isBounded.2.1.mem_nhds hx] with y hy
    exact (flux_sq_cubicCosProfile_eq_on hy).2
  obtain ⟨hdiff_sin, hdiv_sin⟩ := differentiableAt_and_spatialDiv_cubicCosSinFlux (3 / 2) hx
  refine ⟨(contDiff_cubicCosProfile.differentiable (by simp)) x,
    (hdiff_sin.hasFDerivAt.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
  rw [spatialDiv_apply, hev.fderiv_eq, ← spatialDiv_apply, hdiv_sin,
    cubicCosCorrectedData_apply, cubicCosDivExt_apply, max_eq_right hsin.le, Real.sqrt_eq_rpow]
  norm_num; ring

/-- On `cubicCosCorrectedData` (where `cubicCosProfile` globally minimizes `variationalEnergy` and
solves `SatisfiesStationaryNordstrom` on `piSquare2D`), the printed `R'(‖∇u‖)` Euler–Lagrange
equation still fails at `errata2SixthPoint = (π / 6, π / 2)`. -/
theorem cubicCos_corrected_eulerLagrange_printed_ne_zero :
    spatialDiv (anisotropicFlux (fun g ↦ deriv (elasticNetRegularizer (3 / 2) (1 / 10)) g)
        cubicCosProfile) errata2SixthPoint +
      (10 ^ 4 : ℝ) *
        (cubicCosCorrectedData errata2SixthPoint - cubicCosProfile errata2SixthPoint) ≠ 0 := by
  rw [spatialDiv_flux_unsq_cubicCosProfile_errata2SixthPoint, cubicCosCorrectedData_apply,
    sub_sub_cancel_left, cubicCosDivExt_errata2SixthPoint]
  intro heq; nlinarith [half_rpow_five_fourths_lt, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

end CubicCosCounterexample

end Papers.arxiv_2509_02342
