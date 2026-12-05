module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14678.CarnotPreliminaries
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $C^1_H$ Curves, Uniform $C^1_H$ Metric, Pliability, and Whitney Extension Property

This module formalizes Section 2.2 of Gareth Speight and Scott Zimmerman, *Directional Pliability,
Whitney Extension, and Lusin Approximation for Curves in Carnot Groups* (`arXiv:2505.14678v1`),
under standard Lean axioms: $C^1_H$ curves and the equivalence between coordinate $C^1$ regularity
and continuous Pansu differentiability, the uniform $C^1_H([a, b], G)$ metric space, pliable
curves, pliable vectors, pliable Carnot groups, and the directional $C^1_H$ Whitney extension
property.

## Main declarations

- `Papers.«arxiv-2505.14678».IsC1Horizontal`,
  `Papers.«arxiv-2505.14678».isC1Horizontal_iff_exists_continuous_pansuDeriv`: equivalence between
  coordinate $C^1$ horizontal curves and curves with continuous Pansu derivative.
- `Papers.«arxiv-2505.14678».C1HorizontalCurve`: space $C^1_H([a, b], G)$ equipped with the uniform
  $C^1_H$ metric `sup d(γ_1, γ_2) ⊔ sup ‖γ_1' - γ_2'‖`, group operations (`mulLeft`, `dilation`,
  `rescaleFromUnit`), and horizontal lines (`horizontalLineCurve`).
- `Papers.«arxiv-2505.14678».IsPliableCurve`, `Papers.«arxiv-2505.14678».IsPliableVector`,
  `Papers.«arxiv-2505.14678».IsPliableGroup`,
  `Papers.«arxiv-2505.14678».isPliableVector_iff_forall_pos`: pliability definitions and concrete
  quantitative perturbation characterization.
- `Papers.«arxiv-2505.14678».whitneyRemainder`,
  `Papers.«arxiv-2505.14678».HasC1HWhitneyExtensionOn`: directional $C^1_H$ Whitney extension
  property.

## Source correspondence

- `main.tex` (`arXiv:2505.14678v1`), Section 2.2 (lines 373--540):
  - `IsC1Horizontal`, `isC1Horizontal_iff_exists_continuous_pansuDeriv`.
  - `\label{pliability}`: `C1HorizontalCurve`, `IsPliableCurve`, `IsPliableVector`,
    `IsPliableGroup`, `isPliableVector_iff_forall_pos`.
  - Whitney remainder and directional $C^1_H$ Whitney extension property:
    `whitneyRemainder`, `HasC1HWhitneyExtensionOn`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_14678

/-! ### 4. $C^1_H$ Curves, Uniform $C^1_H$ Metric, and Pliability (`\label{pliability}`) -/

section C1HorizontalAndPliability

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- A curve `γ : ℝ → G` is **$C^1_H$** on a domain `I ⊆ ℝ` if `coords ∘ γ` is `C^1` on `I` and at
every `t ∈ I`, there exists a horizontal velocity `v ∈ 𝔤_1` whose left-translated coordinate
differential matches `derivWithin (coords ∘ γ) I t`. -/
@[expose]
def IsC1Horizontal (I : Set ℝ) (γ : ℝ → G) : Prop :=
  ContDiffOn ℝ 1 (HomogeneousGroup.coords ∘ γ) I ∧
  ∀ t ∈ I, ∃ v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)),
    HasDerivWithinAt (HomogeneousGroup.coords ∘ γ)
      (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t)) v) I t

/-- Definitional unfolding of `IsC1Horizontal`. -/
theorem isC1Horizontal_def (I : Set ℝ) (γ : ℝ → G) :
    IsC1Horizontal I γ ↔
      ContDiffOn ℝ 1 (HomogeneousGroup.coords ∘ γ) I ∧
      ∀ t ∈ I, ∃ v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)),
        HasDerivWithinAt (HomogeneousGroup.coords ∘ γ)
          (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t)) v) I t :=
  Iff.rfl

private theorem leftTransDiff_mulCoords_left (g : G)
    (u : Fin (HomogeneousGroup.dim G) → ℝ)
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    fderiv ℝ (fun w ↦ HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.coords g) w) u
      (CarnotGroup.leftTransDiff (G := G) u v) =
      CarnotGroup.leftTransDiff (G := G)
        (HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.coords g) u) v := by
  let L_g : (Fin (HomogeneousGroup.dim G) → ℝ) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun w ↦ HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.coords g) w
  have hLg_smooth : ContDiff ℝ ⊤ L_g :=
    HomogeneousGroup.contDiff_mulCoords.comp (contDiff_const.prodMk contDiff_id)
  let φ₁ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun w ↦ HomogeneousGroup.mulCoords (G := G) u
      (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w))
  have hφ₁ : HasFDerivAt φ₁ (CarnotGroup.leftTransDiff (G := G) u) 0 :=
    ((HomogeneousGroup.contDiff_mulCoords.comp
      (contDiff_const.prodMk CarnotGroup.contDiff_coords_horizontalEmbed)).differentiable
        (by simp) 0).hasFDerivAt
  have hL_diff : HasFDerivAt L_g (fderiv ℝ L_g u) (φ₁ 0) := by
    have h0 : φ₁ 0 = u := by simp [φ₁, HomogeneousGroup.mulCoords_def]
    rw [h0]; exact (hLg_smooth.differentiable (by simp) u).hasFDerivAt
  have hcomp : L_g ∘ φ₁ = fun w ↦ HomogeneousGroup.mulCoords (G := G) (L_g u)
      (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w)) := by
    ext w i
    simp only [L_g, φ₁, Function.comp_apply, HomogeneousGroup.mulCoords_def,
      Homeomorph.symm_apply_apply, mul_assoc]
  have hf := (hL_diff.comp 0 hφ₁).fderiv
  rw [hcomp] at hf
  exact (DFunLike.congr_fun hf v).symm

private theorem dilationCLM_leftTransDiff {r : ℝ} (hr : 0 < r)
    (u : Fin (HomogeneousGroup.dim G) → ℝ)
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    HomogeneousGroup.dilationCLM (G := G) r (CarnotGroup.leftTransDiff (G := G) u v) =
      CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.dilationCLM (G := G) r u) (r • v) := by
  let φ₁ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun w ↦ HomogeneousGroup.mulCoords (G := G) u
      (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w))
  have hφ₁ : HasFDerivAt φ₁ (CarnotGroup.leftTransDiff (G := G) u) 0 :=
    ((HomogeneousGroup.contDiff_mulCoords.comp
      (contDiff_const.prodMk CarnotGroup.contDiff_coords_horizontalEmbed)).differentiable
        (by simp) 0).hasFDerivAt
  have hlhs := ((HomogeneousGroup.dilationCLM (G := G) r).hasFDerivAt.comp 0 hφ₁).fderiv
  let scaleH : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) →L[ℝ]
      EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) := r • ContinuousLinearMap.id ℝ _
  let φ₂ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun w ↦ HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.dilationCLM (G := G) r u)
      (HomogeneousGroup.coords (CarnotGroup.horizontalEmbed w))
  have hφ₂ : HasFDerivAt φ₂
    (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.dilationCLM (G := G) r u))
    (scaleH 0) := by
    rw [map_zero]
    exact ((HomogeneousGroup.contDiff_mulCoords.comp
      (contDiff_const.prodMk CarnotGroup.contDiff_coords_horizontalEmbed)).differentiable
        (by simp) 0).hasFDerivAt
  have hrhs := (hφ₂.comp 0 scaleH.hasFDerivAt).fderiv
  have hcomp_eq : (HomogeneousGroup.dilationCLM (G := G) r) ∘ φ₁ = φ₂ ∘ scaleH := by
    ext w i
    simp only [φ₁, φ₂, scaleH, Function.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    rw [CarnotGroup.horizontalEmbed_smul hr.le, ← HomogeneousGroup.dilationCLM_coords,
      HomogeneousGroup.mulCoords_def, HomogeneousGroup.mulCoords_def,
      HomogeneousGroup.coords_symm_dilationCLM, HomogeneousGroup.coords_symm_dilationCLM,
      ← HomogeneousGroup.dilation_mul hr, HomogeneousGroup.dilationCLM_coords]
  rw [hcomp_eq] at hlhs
  simpa [scaleH] using DFunLike.congr_fun (hlhs.symm.trans hrhs) v

/-- **Equivalence in the definition of $C^1_H$ curves**: on any convex domain `I ⊆ ℝ` with
nonempty interior (i.e. any nontrivial interval), `γ : ℝ → G` is $C^1_H$ on `I` if and only if
there exists a continuous map `V : ℝ → EuclideanSpace ℝ (Fin (horDim G))` on `I` such that `γ` has
curve Pansu derivative `V t` within `I` at every `t ∈ I`. -/
theorem isC1Horizontal_iff_exists_continuous_pansuDeriv {I : Set ℝ}
    (hconv : Convex ℝ I) (hint : (interior I).Nonempty) (γ : ℝ → G) :
    IsC1Horizontal I γ ↔
      ∃ V : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)),
        ContinuousOn V I ∧ ∀ t ∈ I, HasCurvePansuDerivWithinAt γ (V t) I t := by
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_convex hconv hint
  constructor
  · rintro ⟨hcd, hhor⟩
    let V : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) := fun t ↦
      leftTransRetract (G := G) (HomogeneousGroup.coords (γ t))
        (derivWithin (HomogeneousGroup.coords ∘ γ) I t)
    have hV_spec : ∀ t ∈ I, HasDerivWithinAt (HomogeneousGroup.coords ∘ γ)
        (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t)) (V t)) I t := by
      intro t ht
      obtain ⟨v, hv⟩ := hhor t ht
      have hdw : derivWithin (HomogeneousGroup.coords ∘ γ) I t =
          CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t)) v :=
        hv.derivWithin (huniq t ht)
      have hVt : V t = v := by dsimp [V]; rw [hdw, leftTransRetract_leftTransDiff]
      rwa [hVt]
    have hV_cont : ContinuousOn V I :=
      ContinuousOn.clm_apply
        ((contDiff_leftTransRetract (G := G)).continuous.comp_continuousOn hcd.continuousOn)
        ((contDiffOn_one_iff_derivWithin huniq).mp hcd |>.2)
    refine ⟨V, hV_cont, fun t₀ ht₀ ↦ ?_⟩
    rw [hasCurvePansuDerivWithinAt_def]
    let R_ball : ℝ := ‖V t₀‖ + 2
    obtain ⟨M_c, hM_c⟩ := ((isCompact_closedBall (1 : G) R_ball).image
      HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
    let M_box : ℝ := max M_c 1 + 1
    obtain ⟨R_G, hR_G⟩ := ((isCompact_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M_box).image
      HomogeneousGroup.coords.symm.continuous).isBounded.subset_closedBall (1 : G)
    obtain ⟨K_D, hLip_D⟩ := (CarnotGroup.contDiff_leftTransDiff (G := G)).contDiffOn
      |>.exists_lipschitzOnWith (by simp) (convex_closedBall 0 M_box) (isCompact_closedBall 0 M_box)
    obtain ⟨C_bb, hC_bb, hbb⟩ := CarnotGroup.exists_ballBox_holder_on_closedBall (G := G) R_G
    have hs_pos : (0 : ℝ) < CarnotGroup.step G := by exact_mod_cast CarnotGroup.step_pos (G := G)
    let B_lip : ℝ := ((K_D : ℝ) + 1) * (‖V t₀‖ + 1)
    have hB_pos : 0 < B_lip := by positivity
    let D_max : ℝ := ‖CarnotGroup.leftTransDiff (G := G) 0‖ + (K_D : ℝ) * M_box + 1
    have hD_norm : ∀ u ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M_box,
        ‖CarnotGroup.leftTransDiff (G := G) u‖ ≤ D_max := fun u hu ↦ by
      have hd := hLip_D.dist_le_mul u hu 0 (mem_closedBall_self (by positivity))
      rw [dist_eq_norm, dist_zero_right] at hd
      have h1 : ‖CarnotGroup.leftTransDiff (G := G) u‖ ≤
          ‖CarnotGroup.leftTransDiff (G := G) 0‖ +
            ‖CarnotGroup.leftTransDiff (G := G) u - CarnotGroup.leftTransDiff (G := G) 0‖ := by
        simpa using norm_add_le (CarnotGroup.leftTransDiff (G := G) 0)
          (CarnotGroup.leftTransDiff (G := G) u - CarnotGroup.leftTransDiff (G := G) 0)
      have hu_le : ‖u‖ ≤ M_box := by rwa [mem_closedBall, dist_zero_right] at hu
      dsimp [D_max]
      linarith [mul_le_mul_of_nonneg_left hu_le K_D.coe_nonneg]
    rw [Metric.tendsto_nhds]
    intro ε hε
    let G_mult : ℝ := D_max / B_lip * (Real.exp B_lip - 1) + 1
    have hG_pos : 0 < G_mult := by
      have hexp : 1 ≤ Real.exp B_lip := Real.one_le_exp hB_pos.le
      have hD_pos : 0 ≤ D_max := by dsimp [D_max]; positivity
      have hdiv : 0 ≤ D_max / B_lip * (Real.exp B_lip - 1) :=
        mul_nonneg (div_nonneg hD_pos hB_pos.le) (sub_nonneg.mpr hexp)
      linarith
    let η : ℝ := min 1 (min (1 / (2 * G_mult))
      (((ε / (2 * C_bb)) ^ (CarnotGroup.step G : ℝ)) / G_mult))
    have hη_pos : 0 < η := by
      refine lt_min zero_lt_one (lt_min (by positivity) ?_)
      exact div_pos (Real.rpow_pos_of_pos (by positivity) _) hG_pos
    obtain ⟨δ, hδ_pos, hδ_V⟩ := Metric.continuousWithinAt_iff.mp (hV_cont t₀ ht₀) η hη_pos
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ_pos)] with t ⟨htI, ht_ne⟩ ht_ball
    let h := t - t₀
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr ht_ne
    have hh_abs_pos : 0 < |h| := abs_pos.mpr hh_ne
    let sgn : ℝ := h / |h|
    have hsgn_abs : |sgn| = 1 := by
      dsimp [sgn]; rw [abs_div, abs_abs, div_self hh_abs_pos.ne']
    have hsgn_mul : |h|⁻¹ * h = sgn := by dsimp [sgn]; ring
    let β : ℝ → G := fun s ↦
      HomogeneousGroup.dilation |h|⁻¹ ((γ t₀)⁻¹ * γ (t₀ + s * h))
    let α : ℝ → G := fun s ↦
      CarnotGroup.horizontalEmbed ((s * sgn) • V t₀)
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, t₀ + s * h ∈ I := fun s hs ↦ by
      have heq : t₀ + s * h = (1 - s) * t₀ + s * t := by dsimp [h]; ring
      rw [heq]; exact hconv ht₀ htI (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hV_close : ∀ s ∈ Icc (0 : ℝ) 1, ‖V (t₀ + s * h) - V t₀‖ < η := fun s hs ↦ by
      refine hδ_V (hseg s hs) ?_
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
      have ht_lt : |h| < δ := by rwa [Metric.mem_ball, Real.dist_eq] at ht_ball
      calc s * |h| ≤ 1 * |h| := mul_le_mul_of_nonneg_right hs.2 hh_abs_pos.le
        _ < δ := by simpa using ht_lt
    have hβ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (HomogeneousGroup.coords ∘ β)
          (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s))
            (sgn • V (t₀ + s * h))) (Icc 0 1) s := by
      intro s hs
      let line_s : ℝ → ℝ := fun u ↦ t₀ + u * h
      have hline_maps : MapsTo line_s (Icc 0 1) I := fun u hu ↦ hseg u hu
      have hline_d : HasDerivWithinAt line_s h (Icc 0 1) s := by
        have h1 := ((hasDerivWithinAt_id s (Icc 0 1)).mul_const h).const_add t₀
        rw [one_mul] at h1
        exact h1
      have hγ_line : HasDerivWithinAt ((HomogeneousGroup.coords ∘ γ) ∘ line_s)
          (h • CarnotGroup.leftTransDiff (G := G)
            (HomogeneousGroup.coords (γ (line_s s))) (V (line_s s))) (Icc 0 1) s :=
        (hV_spec (line_s s) (hseg s hs)).scomp s hline_d hline_maps
      let L_inv : (Fin (HomogeneousGroup.dim G) → ℝ) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
        fun w ↦ HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.coords (γ t₀)⁻¹) w
      have hL_inv_s : ContDiff ℝ ⊤ L_inv :=
        HomogeneousGroup.contDiff_mulCoords.comp (contDiff_const.prodMk contDiff_id)
      have hrel_d := ((HomogeneousGroup.dilationCLM (G := G) |h|⁻¹).hasFDerivAt.comp _
        ((hL_inv_s.differentiable (by simp) _).hasFDerivAt)).comp_hasDerivWithinAt s hγ_line
      have hfun_eq : ((HomogeneousGroup.dilationCLM (G := G) |h|⁻¹ ∘ L_inv) ∘
          (HomogeneousGroup.coords ∘ γ) ∘ line_s) = HomogeneousGroup.coords ∘ β := by
        ext u i; simp [β, L_inv, line_s, HomogeneousGroup.mulCoords_coords]
      rw [hfun_eq] at hrel_d
      have hderiv_eq :
          (HomogeneousGroup.dilationCLM (G := G) |h|⁻¹ ∘SL
            fderiv ℝ L_inv (((HomogeneousGroup.coords ∘ γ) ∘ line_s) s))
            (h • (CarnotGroup.leftTransDiff (G := G)
              (HomogeneousGroup.coords (γ (line_s s)))) (V (line_s s))) =
          CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s))
            (sgn • V (t₀ + s * h)) := by
        dsimp only [Function.comp_apply, L_inv, line_s, β]
        rw [ContinuousLinearMap.comp_apply, map_smul, map_smul,
          leftTransDiff_mulCoords_left (γ t₀)⁻¹, HomogeneousGroup.mulCoords_coords,
          dilationCLM_leftTransDiff (inv_pos.mpr hh_abs_pos),
          HomogeneousGroup.dilationCLM_coords, ← map_smul, smul_smul, mul_comm h |h|⁻¹, hsgn_mul]
      rwa [hderiv_eq] at hrel_d
    have hα_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (HomogeneousGroup.coords ∘ α)
          (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (α s))
            (sgn • V t₀)) (Icc 0 1) s := by
      intro s _
      have hray : ∀ u : ℝ,
          HasCurvePansuDerivWithinAt (fun τ : ℝ ↦ CarnotGroup.horizontalEmbed ((τ * sgn) • V t₀))
            (sgn • V t₀) Set.univ u := fun u ↦ by
        rw [hasCurvePansuDerivWithinAt_def]
        have hz : (fun τ : ℝ ↦
            dist ((CarnotGroup.horizontalEmbed ((u * sgn) • V t₀))⁻¹ *
              CarnotGroup.horizontalEmbed ((τ * sgn) • V t₀))
              (CarnotGroup.horizontalEmbed ((τ - u) • (sgn • V t₀))) / |τ - u|) = fun _ ↦ 0 := by
          ext τ
          have h1 : τ * sgn = u * sgn + (τ - u) * sgn := by ring
          rw [h1, CarnotGroup.horizontalEmbed_add_smul, inv_mul_cancel_left, ← smul_smul,
            dist_self, zero_div]
        rw [hz]; exact tendsto_const_nhds
      exact ((hray s).hasDerivWithinAt_coords).mono (subset_univ _)
    have hα_R : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ closedBall (1 : G) R_ball := fun s hs ↦ by
      rw [mem_closedBall, CarnotGroup.dist_one_right, CarnotGroup.homNorm_horizontalEmbed,
        norm_smul, Real.norm_eq_abs, abs_mul, hsgn_abs, mul_one, abs_of_nonneg hs.1]
      dsimp [R_ball]; nlinarith [hs.2, norm_nonneg (V t₀)]
    have hα_box : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖HomogeneousGroup.coords (α s)‖ ≤ max M_c 1 := fun s hs ↦ by
      have hm := hM_c ⟨α s, hα_R s hs, rfl⟩
      rw [mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left M_c 1)
    let Δ : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) :=
      fun s ↦ HomogeneousGroup.coords (β s) - HomogeneousGroup.coords (α s)
    have hΔ_0 : Δ 0 = 0 := by
      dsimp [Δ, β, α]
      rw [zero_mul, add_zero, inv_mul_cancel, HomogeneousGroup.dilation_apply_one,
        zero_mul, zero_smul, CarnotGroup.horizontalEmbed_zero, sub_self]
    have hΔ_cont : ContinuousOn Δ (Icc 0 1) :=
      (DifferentiableOn.continuousOn fun s hs ↦ (hβ_deriv s hs).differentiableWithinAt).sub
        (DifferentiableOn.continuousOn fun s hs ↦ (hα_deriv s hs).differentiableWithinAt)
    have hgronwall_on_sub : ∀ T ∈ Icc (0 : ℝ) 1,
        (∀ s ∈ Icc (0 : ℝ) T, ‖Δ s‖ ≤ 1) →
        ‖Δ T‖ ≤ G_mult * η := by
      intro T hT hΔ_le1
      rcases hT.1.eq_or_lt with rfl | hT_pos
      · rw [hΔ_0, norm_zero]; positivity
      · have hβ_box : ∀ s ∈ Icc (0 : ℝ) T,
            HomogeneousGroup.coords (β s) ∈ closedBall 0 M_box := fun s hs ↦ by
          rw [mem_closedBall, dist_zero_right]
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hT.2⟩
          have h1 : ‖HomogeneousGroup.coords (β s)‖ ≤
              ‖HomogeneousGroup.coords (α s)‖ + ‖Δ s‖ := by
            dsimp [Δ]
            simpa using norm_add_le (HomogeneousGroup.coords (α s))
              (HomogeneousGroup.coords (β s) - HomogeneousGroup.coords (α s))
          dsimp [M_box]; linarith [hα_box s hs01, hΔ_le1 s hs]
        have hΔ_rderiv : ∀ s ∈ Ico (0 : ℝ) T,
            HasDerivWithinAt Δ
              (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s))
                (sgn • V (t₀ + s * h)) -
              CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (α s))
                (sgn • V t₀)) (Ici s) s := fun s hs ↦ by
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hT.2⟩
          have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[≥] s :=
            Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2.trans_le hT.2⟩
          exact ((hβ_deriv s hs01).sub (hα_deriv s hs01)).mono_of_mem_nhdsWithin hmem
        have hΔ_ode : ∀ s ∈ Ico (0 : ℝ) T,
            ‖CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s))
                (sgn • V (t₀ + s * h)) -
              CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (α s))
                (sgn • V t₀)‖ ≤ B_lip * ‖Δ s‖ + D_max * η := fun s hs ↦ by
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hT.2⟩
          have hs0T : s ∈ Icc (0 : ℝ) T := Ico_subset_Icc_self hs
          let term1 := CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s))
            (sgn • V (t₀ + s * h) - sgn • V t₀)
          let term2 := (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s)) -
            CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (α s))) (sgn • V t₀)
          have hsplit : CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s))
              (sgn • V (t₀ + s * h)) -
            CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (α s)) (sgn • V t₀) =
              term1 + term2 := by
            dsimp [term1, term2]; rw [map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
          rw [hsplit]
          have ht1 : ‖term1‖ ≤ D_max * η := by
            dsimp [term1]
            rw [← smul_sub]
            calc ‖CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s))
                  (sgn • (V (t₀ + s * h) - V t₀))‖
              _ ≤ ‖CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s))‖ *
                    ‖sgn • (V (t₀ + s * h) - V t₀)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ D_max * η := by
                  rw [norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul]
                  exact mul_le_mul (hD_norm _ (hβ_box s hs0T)) (hV_close s hs01).le
                    (norm_nonneg _) (by dsimp [D_max]; positivity)
          have ht2 : ‖term2‖ ≤ B_lip * ‖Δ s‖ := by
            dsimp [term2]
            have hα_in : HomogeneousGroup.coords (α s) ∈ closedBall 0 M_box := by
              rw [mem_closedBall, dist_zero_right]; dsimp [M_box]; linarith [hα_box s hs01]
            have hd := hLip_D.dist_le_mul _ (hβ_box s hs0T) _ hα_in
            rw [dist_eq_norm, dist_eq_norm] at hd
            calc ‖(CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s)) -
                  CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (α s)))
                  (sgn • V t₀)‖
              _ ≤ ‖CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (β s)) -
                    CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (α s))‖ *
                    ‖sgn • V t₀‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ ((K_D : ℝ) * ‖Δ s‖) * ‖V t₀‖ := by
                  rw [norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul]
                  exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
              _ ≤ B_lip * ‖Δ s‖ := by
                  dsimp [B_lip]; nlinarith [norm_nonneg (Δ s), norm_nonneg (V t₀), K_D.coe_nonneg]
          linarith [norm_add_le term1 term2]
        have hgw := norm_le_gronwallBound_of_norm_deriv_right_le
          (hΔ_cont.mono (Icc_subset_Icc_right hT.2)) hΔ_rderiv
          (by rw [hΔ_0, norm_zero]) hΔ_ode T (right_mem_Icc.mpr hT.1)
        rw [sub_zero, gronwallBound_of_K_ne_0 hB_pos.ne'] at hgw
        simp only [zero_add, zero_mul] at hgw
        have hexp_le : Real.exp (B_lip * T) ≤ Real.exp B_lip :=
          Real.exp_le_exp.mpr (mul_le_of_le_one_right hB_pos.le hT.2)
        have hD_nn : 0 ≤ D_max * η / B_lip := by
          have : 0 ≤ D_max := by dsimp [D_max]; positivity
          positivity
        calc ‖Δ T‖ ≤ D_max * η / B_lip * (Real.exp (B_lip * T) - 1) := hgw
          _ ≤ D_max * η / B_lip * (Real.exp B_lip - 1) :=
              mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_le 1) hD_nn
          _ ≤ G_mult * η := by
              dsimp [G_mult]
              have : D_max * η / B_lip * (Real.exp B_lip - 1) =
                  (D_max / B_lip * (Real.exp B_lip - 1)) * η := by ring
              linarith [hη_pos]
    have hΔ_all_le1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖Δ s‖ ≤ 1 := by
      by_contra hbad
      push Not at hbad
      obtain ⟨s₁, hs₁, hgt1⟩ := hbad
      let K_bad : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun s ↦ ‖Δ s‖) ⁻¹' Ici 1
      have hK_closed : IsClosed K_bad :=
        hΔ_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hK_ne : K_bad.Nonempty := ⟨s₁, hs₁, hgt1.le⟩
      let T₀ := sInf K_bad
      have hT₀_mem : T₀ ∈ K_bad := hK_closed.csInf_mem hK_ne ⟨0, fun _ hx ↦ hx.1.1⟩
      have hle1_before : ∀ s ∈ Icc (0 : ℝ) T₀, ‖Δ s‖ ≤ 1 := by
        intro s hs
        rcases hs.2.eq_or_lt with rfl | hslt
        · by_contra hgt_T₀
          push Not at hgt_T₀
          have hT₀_pos : 0 < T₀ := by
            by_contra hle0
            have h0 : T₀ = 0 := le_antisymm (not_lt.mp hle0) hT₀_mem.1.1
            have hT0_ge1 : 1 ≤ ‖Δ T₀‖ := hT₀_mem.2
            rw [h0, hΔ_0, norm_zero] at hT0_ge1
            linarith
          obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousWithinAt_iff.mp
            (hΔ_cont.norm T₀ hT₀_mem.1) (‖Δ T₀‖ - 1) (sub_pos.mpr hgt_T₀)
          let s' := max (T₀ / 2) (T₀ - δ_c / 2)
          have hs'_Icc : s' ∈ Icc (0 : ℝ) 1 :=
            ⟨le_trans (by positivity) (le_max_left _ _),
             (max_le (by linarith [hT₀_mem.1.2]) (by linarith [hT₀_mem.1.2])).trans
               le_rfl⟩
          have hs'_lt : s' < T₀ := max_lt (half_lt_self hT₀_pos) (by linarith)
          have hs'_dist : dist s' T₀ < δ_c := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt), neg_sub]
            have : T₀ - δ_c / 2 ≤ s' := le_max_right _ _
            linarith
          have hc_val := hδ_c hs'_Icc hs'_dist
          rw [Real.dist_eq] at hc_val
          have hge1 : 1 ≤ ‖Δ s'‖ := by linarith [(abs_lt.mp hc_val).1]
          have hle_inf : T₀ ≤ s' := csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨hs'_Icc, hge1⟩
          linarith
        · by_contra hgt_s
          push Not at hgt_s
          have hle_inf : T₀ ≤ s :=
            csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨⟨hs.1, hslt.le.trans hT₀_mem.1.2⟩, hgt_s.le⟩
          linarith
      have hgw_T₀ := hgronwall_on_sub T₀ hT₀_mem.1 hle1_before
      have hη_half : G_mult * η ≤ 1 / 2 := by
        have hle : η ≤ 1 / (2 * G_mult) := (min_le_right _ _).trans (min_le_left _ _)
        calc G_mult * η ≤ G_mult * (1 / (2 * G_mult)) := mul_le_mul_of_nonneg_left hle hG_pos.le
          _ = 1 / 2 := by field_simp [hG_pos.ne']
      have hT0_ge1 : 1 ≤ ‖Δ T₀‖ := hT₀_mem.2
      linarith
    have hΔ1_le : ‖Δ 1‖ ≤ G_mult * η :=
      hgronwall_on_sub 1 ⟨zero_le_one, le_rfl⟩ hΔ_all_le1
    have hβ1_R : β 1 ∈ closedBall (1 : G) R_G := by
      have hβ1_box : HomogeneousGroup.coords (β 1) ∈ closedBall 0 M_box := by
        rw [mem_closedBall, dist_zero_right]
        have h1 : ‖HomogeneousGroup.coords (β 1)‖ ≤
            ‖HomogeneousGroup.coords (α 1)‖ + ‖Δ 1‖ := by
          dsimp [Δ]
          simpa using norm_add_le (HomogeneousGroup.coords (α 1))
            (HomogeneousGroup.coords (β 1) - HomogeneousGroup.coords (α 1))
        dsimp [M_box]; linarith [hα_box 1 ⟨zero_le_one, le_rfl⟩, hΔ_all_le1 1 ⟨zero_le_one, le_rfl⟩]
      have hm := hR_G ⟨HomogeneousGroup.coords (β 1), hβ1_box, rfl⟩
      simpa using hm
    have hα1_R : α 1 ∈ closedBall (1 : G) R_G := by
      have hα1_box : HomogeneousGroup.coords (α 1) ∈ closedBall 0 M_box := by
        rw [mem_closedBall, dist_zero_right]; dsimp [M_box]
        linarith [hα_box 1 ⟨zero_le_one, le_rfl⟩]
      have hm := hR_G ⟨HomogeneousGroup.coords (α 1), hα1_box, rfl⟩
      simpa using hm
    have hbb1 := hbb (β 1) hβ1_R (α 1) hα1_R
    have hquot_eq : dist ((γ t₀)⁻¹ * γ t) (CarnotGroup.horizontalEmbed ((t - t₀) • V t₀)) /
        |t - t₀| = dist (β 1) (α 1) := by
      have hβ1_eq : β 1 = HomogeneousGroup.dilation |h|⁻¹ ((γ t₀)⁻¹ * γ t) := by
        dsimp [β, h]; rw [one_mul, add_sub_cancel]
      have hα1_eq : α 1 = HomogeneousGroup.dilation |h|⁻¹
          (CarnotGroup.horizontalEmbed (h • V t₀)) := by
        dsimp [α]
        rw [one_mul, ← CarnotGroup.horizontalEmbed_smul (inv_pos.mpr hh_abs_pos).le,
          smul_smul, hsgn_mul]
      rw [hβ1_eq, hα1_eq, CarnotGroup.dist_dilation (inv_pos.mpr hh_abs_pos).le, div_eq_inv_mul]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg (abs_nonneg _)), hquot_eq]
    have hη_eps : G_mult * η ≤ (ε / (2 * C_bb)) ^ (CarnotGroup.step G : ℝ) := by
      have hle : η ≤ ((ε / (2 * C_bb)) ^ (CarnotGroup.step G : ℝ)) / G_mult :=
        (min_le_right _ _).trans (min_le_right _ _)
      calc G_mult * η ≤ G_mult * (((ε / (2 * C_bb)) ^ (CarnotGroup.step G : ℝ)) / G_mult) :=
            mul_le_mul_of_nonneg_left hle hG_pos.le
        _ = (ε / (2 * C_bb)) ^ (CarnotGroup.step G : ℝ) := mul_div_cancel₀ _ hG_pos.ne'
    calc dist (β 1) (α 1)
      _ ≤ C_bb * ‖Δ 1‖ ^ (1 / (CarnotGroup.step G : ℝ)) := hbb1
      _ ≤ C_bb * (G_mult * η) ^ (1 / (CarnotGroup.step G : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hΔ1_le (one_div_pos.mpr hs_pos).le) hC_bb.le
      _ ≤ C_bb *
            (((ε / (2 * C_bb)) ^ (CarnotGroup.step G : ℝ)) ^ (1 / (CarnotGroup.step G : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hη_eps (one_div_pos.mpr hs_pos).le) hC_bb.le
      _ = ε / 2 := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hs_pos.ne', Real.rpow_one]
          field_simp [hC_bb.ne']
      _ < ε := half_lt_self hε
  · rintro ⟨V, hV_cont, hPansu⟩
    have hderiv : ∀ t ∈ I, HasDerivWithinAt (HomogeneousGroup.coords ∘ γ)
        (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t)) (V t)) I t :=
      fun t ht ↦ (hPansu t ht).hasDerivWithinAt_coords
    have hdiff_on : DifferentiableOn ℝ (HomogeneousGroup.coords ∘ γ) I :=
      fun t ht ↦ (hderiv t ht).differentiableWithinAt
    have hcont_c : ContinuousOn (HomogeneousGroup.coords ∘ γ) I := hdiff_on.continuousOn
    have hcont_d : ContinuousOn (derivWithin (HomogeneousGroup.coords ∘ γ) I) I := by
      have heq : EqOn (derivWithin (HomogeneousGroup.coords ∘ γ) I)
          (fun t ↦ CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (γ t)) (V t)) I :=
        fun t ht ↦ (hderiv t ht).derivWithin (huniq t ht)
      exact ContinuousOn.congr
        (ContinuousOn.clm_apply
          ((CarnotGroup.contDiff_leftTransDiff (G := G)).continuous.comp_continuousOn hcont_c)
          hV_cont)
        heq
    exact ⟨(contDiffOn_one_iff_derivWithin huniq).mpr ⟨hdiff_on, hcont_d⟩,
      fun t ht ↦ ⟨V t, hderiv t ht⟩⟩

end C1HorizontalAndPliability

section C1HorizontalCurveDef

/-- Bundled space $C^1_H([a, b], G)$ of $C^1_H$ curves on a compact interval `[a, b]` (`a ≤ b`),
equipped with continuous horizontal velocity `deriv : C(Icc a b, EuclideanSpace ℝ (Fin (horDim G)))`
and the uniform $C^1_H$ metric
`d(γ₁, γ₂) = max(sup_{t ∈ [a, b]} d(γ₁(t), γ₂(t)), sup_{t ∈ [a, b]} ‖γ₂'(t) - γ₁'(t)‖)`. -/
structure C1HorizontalCurve (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (a b : ℝ) where
  /-- Underlying continuous curve on `[a, b]`. -/
  toContinuousMap : C(Icc a b, G)
  /-- Continuous horizontal Pansu velocity `γ' : [a, b] → 𝔤_1`. -/
  deriv : C(Icc a b, EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))
  /-- At every `t ∈ [a, b]` (when `a < b`), the curve extended by endpoint clamping has curve Pansu
  derivative `deriv ⟨t, ht⟩` within `[a, b]`. -/
  hasPansuDeriv' : ∀ hab : a < b, ∀ (t : Icc a b),
    HasCurvePansuDerivWithinAt
      (fun s ↦ toContinuousMap ⟨max a (min b s),
        ⟨le_max_left a _, max_le hab.le (min_le_left b s)⟩⟩)
      (deriv t) (Icc a b) t.1

namespace C1HorizontalCurve

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] {a b : ℝ}

/-- Isometric embedding of `C1HorizontalCurve G a b` into the product of compact-domain continuous
map spaces `C(Icc a b, G) × C(Icc a b, EuclideanSpace ℝ (Fin (horDim G)))`, inducing the exact
metric `max (sup_{t ∈ [a,b]} d(γ₁ t, γ₂ t)) (sup_{t ∈ [a,b]} ‖γ₂' t - γ₁' t‖)`. -/
def toProdContinuousMap (γ : C1HorizontalCurve G a b) :
    C(Icc a b, G) × C(Icc a b, EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :=
  (γ.toContinuousMap, γ.deriv)

theorem injective_toProdContinuousMap :
    Function.Injective (toProdContinuousMap (G := G) (a := a) (b := b)) := by
  rintro ⟨c₁, d₁, _⟩ ⟨c₂, d₂, _⟩ h
  injection h with hc hd
  subst hc hd; rfl

@[ext]
theorem ext {γ₁ γ₂ : C1HorizontalCurve G a b}
    (hc : ∀ t : Icc a b, γ₁.toContinuousMap t = γ₂.toContinuousMap t)
    (hd : ∀ t : Icc a b, γ₁.deriv t = γ₂.deriv t) : γ₁ = γ₂ :=
  injective_toProdContinuousMap (Prod.ext (ContinuousMap.ext hc) (ContinuousMap.ext hd))

/-- Uniform $C^1_H$ metric on `C1HorizontalCurve G a b`:
`dist γ₁ γ₂ = max (dist γ₁.toContinuousMap γ₂.toContinuousMap) (dist γ₁.deriv γ₂.deriv)`. -/
noncomputable instance instMetricSpace : MetricSpace (C1HorizontalCurve G a b) :=
  MetricSpace.induced toProdContinuousMap injective_toProdContinuousMap inferInstance

/-- Explicit formula for the $C^1_H$ distance:
`dist γ₁ γ₂ = max (sup_{t ∈ [a, b]} dist (γ₁ t) (γ₂ t)) (sup_{t ∈ [a, b]} ‖γ₂' t - γ₁' t‖)`. -/
theorem dist_eq_max_iSup (hab : a ≤ b) (γ₁ γ₂ : C1HorizontalCurve G a b) :
    dist γ₁ γ₂ =
      max (⨆ t : Icc a b, dist (γ₁.toContinuousMap t) (γ₂.toContinuousMap t))
        (⨆ t : Icc a b, ‖γ₂.deriv t - γ₁.deriv t‖) := by
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  change max (dist γ₁.toContinuousMap γ₂.toContinuousMap) (dist γ₁.deriv γ₂.deriv) = _
  rw [ContinuousMap.dist_eq_iSup, ContinuousMap.dist_eq_iSup]
  congr 2; ext t
  rw [dist_comm, dist_eq_norm]

/-- Endpoint evaluation `(γ(t), γ'(t)) ∈ G × 𝔤_1` at a point `t : Icc a b`. -/
@[expose]
def jetAt (γ : C1HorizontalCurve G a b) (t : Icc a b) :
    G × EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
  (γ.toContinuousMap t, γ.deriv t)

@[simp]
theorem jetAt_apply (γ : C1HorizontalCurve G a b) (t : Icc a b) :
    γ.jetAt t = (γ.toContinuousMap t, γ.deriv t) := rfl

/-- Left-translation `g • γ` of a $C^1_H$ curve `γ` by `g : G`, preserving horizontal velocity. -/
noncomputable def mulLeft (g : G) (γ : C1HorizontalCurve G a b) : C1HorizontalCurve G a b where
  toContinuousMap := ⟨fun t ↦ g * γ.toContinuousMap t,
    continuous_const.mul γ.toContinuousMap.continuous⟩
  deriv := γ.deriv
  hasPansuDeriv' hab t := by
    have h0 := γ.hasPansuDeriv' hab t
    rw [hasCurvePansuDerivWithinAt_def] at h0 ⊢
    refine h0.congr fun s ↦ ?_
    dsimp only [ContinuousMap.coe_mk]
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

@[simp]
theorem mulLeft_toContinuousMap_apply (g : G) (γ : C1HorizontalCurve G a b) (t : Icc a b) :
    (γ.mulLeft g).toContinuousMap t = g * γ.toContinuousMap t := by
  unfold mulLeft; rfl

@[simp]
theorem mulLeft_deriv_apply (g : G) (γ : C1HorizontalCurve G a b) (t : Icc a b) :
    (γ.mulLeft g).deriv t = γ.deriv t := by
  unfold mulLeft; rfl

/-- Left-translation by `g : G` is an isometry of `C^1_H([a, b], G)`. -/
theorem isometry_mulLeft (g : G) : Isometry (mulLeft g : C1HorizontalCurve G a b → _) := by
  refine Isometry.of_dist_eq fun γ₁ γ₂ ↦ ?_
  change max (dist (γ₁.mulLeft g).toContinuousMap (γ₂.mulLeft g).toContinuousMap)
      (dist (γ₁.mulLeft g).deriv (γ₂.mulLeft g).deriv) =
    max (dist γ₁.toContinuousMap γ₂.toContinuousMap) (dist γ₁.deriv γ₂.deriv)
  have hd : (γ₁.mulLeft g).deriv = γ₁.deriv := by ext t; simp
  have hd2 : (γ₂.mulLeft g).deriv = γ₂.deriv := by ext t; simp
  rw [hd, hd2]
  congr 1
  rw [ContinuousMap.dist_eq_iSup, ContinuousMap.dist_eq_iSup]
  congr 1; ext t
  simp [CarnotGroup.dist_mul_left]

/-- Canonical horizontal line curve `t ↦ exp(t V)` in `C^1_H([a, b], G)` for a horizontal vector
`V : EuclideanSpace ℝ (Fin (horDim G))`. -/
noncomputable def horizontalLineCurve (a b : ℝ)
    (V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) : C1HorizontalCurve G a b where
  toContinuousMap := ⟨fun t ↦ CarnotGroup.horizontalEmbed (t.1 • V),
    CarnotGroup.continuous_horizontalEmbed.comp (continuous_subtype_val.smul continuous_const)⟩
  deriv := ContinuousMap.const (Icc a b) V
  hasPansuDeriv' _ t := by
    rw [hasCurvePansuDerivWithinAt_def]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s ⟨hs, _⟩
    have hclamp : max a (min b s) = s := by
      rw [min_eq_right hs.2, max_eq_right hs.1]
    have ht_clamp : max a (min b t.1) = t.1 := by
      rw [min_eq_right t.2.2, max_eq_right t.2.1]
    dsimp only [ContinuousMap.coe_mk, ContinuousMap.const_apply]
    rw [hclamp, ht_clamp]
    have hemb : CarnotGroup.horizontalEmbed (s • V) =
        CarnotGroup.horizontalEmbed (t.1 • V) *
          CarnotGroup.horizontalEmbed ((s - t.1) • V) := by
      have hadd : s = t.1 + (s - t.1) := by ring
      conv_lhs => rw [hadd, CarnotGroup.horizontalEmbed_add_smul]
    rw [hemb, inv_mul_cancel_left, dist_self, zero_div]

@[simp]
theorem horizontalLineCurve_apply (a b : ℝ)
    (V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (t : Icc a b) :
    (horizontalLineCurve a b V).toContinuousMap t = CarnotGroup.horizontalEmbed (t.1 • V) := by
  unfold horizontalLineCurve; rfl

@[simp]
theorem horizontalLineCurve_deriv (a b : ℝ)
    (V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (t : Icc a b) :
    (horizontalLineCurve a b V).deriv t = V := by
  unfold horizontalLineCurve; rfl

end C1HorizontalCurve

section Pliability

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- A curve `γ ∈ C^1_H([a, b], G)` (`a < b`) is **pliable** if for every neighborhood `𝒱` of `γ` in
`C^1_H([a, b], G)`, the endpoint jet set `{(β(b), β'(b)) | β ∈ 𝒱, (β(a), β'(a)) = (γ(a), γ'(a))}`
is a neighborhood of `(γ(b), γ'(b))` in `G × 𝔤_1`. -/
@[expose]
def IsPliableCurve {a b : ℝ} (hab : a < b) (γ : C1HorizontalCurve G a b) : Prop :=
  let ta : Icc a b := ⟨a, ⟨le_rfl, hab.le⟩⟩
  let tb : Icc a b := ⟨b, ⟨hab.le, le_rfl⟩⟩
  ∀ 𝒱 ∈ 𝓝 γ,
    (fun β : C1HorizontalCurve G a b ↦ β.jetAt tb) ''
      {β ∈ 𝒱 | β.jetAt ta = γ.jetAt ta} ∈ 𝓝 (γ.jetAt tb)

/-- Definitional unfolding of `IsPliableCurve`. -/
theorem isPliableCurve_def {a b : ℝ} (hab : a < b) (γ : C1HorizontalCurve G a b) :
    IsPliableCurve hab γ ↔
      ∀ 𝒱 ∈ 𝓝 γ,
        (fun β : C1HorizontalCurve G a b ↦ β.jetAt ⟨b, ⟨hab.le, le_rfl⟩⟩) ''
          {β ∈ 𝒱 | β.jetAt ⟨a, ⟨le_rfl, hab.le⟩⟩ = γ.jetAt ⟨a, ⟨le_rfl, hab.le⟩⟩} ∈
          𝓝 (γ.jetAt ⟨b, ⟨hab.le, le_rfl⟩⟩) :=
  Iff.rfl

/-- A horizontal vector `V ∈ 𝔤_1` is **pliable** if the horizontal line curve `t ↦ exp(t V)` on
`[0, 1]` is pliable. -/
@[expose]
def IsPliableVector (V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) : Prop :=
  IsPliableCurve zero_lt_one (C1HorizontalCurve.horizontalLineCurve (G := G) 0 1 V)

/-- Definitional unfolding of `IsPliableVector`. -/
theorem isPliableVector_def (V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    IsPliableVector V ↔
      IsPliableCurve zero_lt_one (C1HorizontalCurve.horizontalLineCurve (G := G) 0 1 V) :=
  Iff.rfl

variable (G) in
/-- A Carnot group `G` is **pliable** if all horizontal vectors `V ∈ 𝔤_1` are pliable. -/
@[expose]
def IsPliableGroup : Prop :=
  ∀ V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)), IsPliableVector (G := G) V

/-- Definitional unfolding of `IsPliableGroup`. -/
theorem isPliableGroup_def :
    IsPliableGroup G ↔
      ∀ V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)), IsPliableVector (G := G) V :=
  Iff.rfl

/-- Pliability of `γ` is preserved under left-translation `g • γ`. -/
theorem IsPliableCurve.mulLeft {a b : ℝ} {hab : a < b} {γ : C1HorizontalCurve G a b}
    (hγ : IsPliableCurve hab γ) (g : G) :
    IsPliableCurve hab (γ.mulLeft g) := by
  let ta : Icc a b := ⟨a, ⟨le_rfl, hab.le⟩⟩
  let tb : Icc a b := ⟨b, ⟨hab.le, le_rfl⟩⟩
  intro 𝒱 h𝒱
  have hpre : (C1HorizontalCurve.mulLeft g) ⁻¹' 𝒱 ∈ 𝓝 γ :=
    (C1HorizontalCurve.isometry_mulLeft g).continuous.continuousAt.preimage_mem_nhds h𝒱
  have himg := hγ _ hpre
  let Φ : G × EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) ≃ₜ
      G × EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
    (Homeomorph.mulLeft g).prodCongr (Homeomorph.refl _)
  have hΦ_nhds : Φ '' ((fun β : C1HorizontalCurve G a b ↦ β.jetAt tb) ''
      {β ∈ (C1HorizontalCurve.mulLeft g) ⁻¹' 𝒱 | β.jetAt ta = γ.jetAt ta}) ∈
      𝓝 ((γ.mulLeft g).jetAt tb) := by
    have hjet : Φ (γ.jetAt tb) = (γ.mulLeft g).jetAt tb :=
      Prod.ext (by simp [Φ]) (by simp [Φ])
    rw [← hjet]
    exact (Φ.isOpenMap.image_mem_nhds himg)
  refine Filter.mem_of_superset hΦ_nhds ?_
  rintro _ ⟨_, ⟨β, ⟨hβ𝒱, hβa⟩, rfl⟩, rfl⟩
  refine ⟨β.mulLeft g, ⟨hβ𝒱, ?_⟩, ?_⟩
  · injection hβa with h1 h2
    refine Prod.ext ?_ ?_
    · simp only [C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.mulLeft_toContinuousMap_apply]
      exact congrArg (g * ·) h1
    · simp only [C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.mulLeft_deriv_apply]
      exact h2
  · exact Prod.ext (by simp [Φ, tb]) (by simp [Φ, tb])

/-- Positive rescaling/dilation invariance of vector pliability: for any `r > 0`, `V` is pliable if
and only if `r • V` is pliable. -/
theorem isPliableVector_smul_iff {r : ℝ} (hr : 0 < r)
    (V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    IsPliableVector (G := G) (r • V) ↔ IsPliableVector (G := G) V := by
  have hscale : ∀ {c : ℝ}, 0 < c → ∀ {W : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))},
      IsPliableVector (G := G) W → IsPliableVector (G := G) (c • W) := by
    intro c hc W hW 𝒱 h𝒱
    let t0 : Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let t1 : Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    let dilCurve : C1HorizontalCurve G 0 1 → C1HorizontalCurve G 0 1 := fun β ↦
      { toContinuousMap := ⟨fun t ↦ HomogeneousGroup.dilation c (β.toContinuousMap t),
          (HomogeneousGroup.continuous_dilation c).comp β.toContinuousMap.continuous⟩
        deriv := ⟨fun t ↦ c • β.deriv t, Continuous.const_smul β.deriv.continuous c⟩
        hasPansuDeriv' := fun hab t ↦ by
          have h0 := β.hasPansuDeriv' hab t
          rw [hasCurvePansuDerivWithinAt_def] at h0 ⊢
          have hmul := h0.const_mul c
          rw [mul_zero] at hmul
          refine hmul.congr fun s ↦ ?_
          dsimp only [ContinuousMap.coe_mk]
          rw [← HomogeneousGroup.dilation_inv hc, ← HomogeneousGroup.dilation_mul hc,
            ← smul_comm, CarnotGroup.horizontalEmbed_smul hc.le,
            CarnotGroup.dist_dilation hc.le, mul_div_assoc] }
    have hdil_line : dilCurve (C1HorizontalCurve.horizontalLineCurve 0 1 W) =
        C1HorizontalCurve.horizontalLineCurve 0 1 (c • W) := by
      ext t
      · dsimp [dilCurve]
        rw [C1HorizontalCurve.horizontalLineCurve_apply,
          C1HorizontalCurve.horizontalLineCurve_apply, smul_comm,
          CarnotGroup.horizontalEmbed_smul hc.le]
      · dsimp [dilCurve]; simp
    have hdil_cont : Continuous dilCurve := by
      rw [Metric.continuous_iff]
      intro β₁ ε hε
      refine ⟨ε / (c + 1), div_pos hε (by positivity), fun β₂ hβ₂ ↦ ?_⟩
      have hd_eq := C1HorizontalCurve.dist_eq_max_iSup zero_le_one (dilCurve β₂) (dilCurve β₁)
      change max (dist β₂.toContinuousMap β₁.toContinuousMap) (dist β₂.deriv β₁.deriv) <
        ε / (c + 1) at hβ₂
      have hc1 : ⨆ t : Icc (0 : ℝ) 1,
          dist ((dilCurve β₂).toContinuousMap t) ((dilCurve β₁).toContinuousMap t) < ε := by
        have hle : ⨆ t : Icc (0 : ℝ) 1,
            dist ((dilCurve β₂).toContinuousMap t) ((dilCurve β₁).toContinuousMap t) ≤
            c * (ε / (c + 1)) := by
          have : Nonempty (Icc (0 : ℝ) 1) := ⟨t0⟩
          refine ciSup_le fun t ↦ ?_
          dsimp [dilCurve]
          rw [CarnotGroup.dist_dilation hc.le]
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          exact (ContinuousMap.dist_apply_le_dist t).trans ((le_max_left _ _).trans hβ₂.le)
        have hlt : c * (ε / (c + 1)) < ε := by
          calc c * (ε / (c + 1)) = (c / (c + 1)) * ε := by ring
            _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε
            _ = ε := one_mul ε
        exact hle.trans_lt hlt
      have hc2 : ⨆ t : Icc (0 : ℝ) 1, ‖(dilCurve β₁).deriv t - (dilCurve β₂).deriv t‖ < ε := by
        have hle : ⨆ t : Icc (0 : ℝ) 1, ‖(dilCurve β₁).deriv t - (dilCurve β₂).deriv t‖ ≤
            c * (ε / (c + 1)) := by
          have : Nonempty (Icc (0 : ℝ) 1) := ⟨t0⟩
          refine ciSup_le fun t ↦ ?_
          dsimp [dilCurve]
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          rw [← dist_eq_norm, dist_comm]
          exact (ContinuousMap.dist_apply_le_dist t).trans ((le_max_right _ _).trans hβ₂.le)
        have hlt : c * (ε / (c + 1)) < ε := by
          calc c * (ε / (c + 1)) = (c / (c + 1)) * ε := by ring
            _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) hε
            _ = ε := one_mul ε
        exact hle.trans_lt hlt
      rw [hd_eq]; exact max_lt hc1 hc2
    have hpre : dilCurve ⁻¹' 𝒱 ∈ 𝓝 (C1HorizontalCurve.horizontalLineCurve 0 1 W) := by
      have hmem : 𝒱 ∈ 𝓝 (dilCurve (C1HorizontalCurve.horizontalLineCurve 0 1 W)) := by
        rwa [hdil_line]
      exact hdil_cont.continuousAt.preimage_mem_nhds hmem
    have himg := hW _ hpre
    let Ψ : G × EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) ≃ₜ
        G × EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
      (HomogeneousGroup.dilationHomeomorph c hc).prodCongr
        (Homeomorph.smulOfNeZero c hc.ne')
    have hΨ_jet : Ψ ((C1HorizontalCurve.horizontalLineCurve 0 1 W).jetAt t1) =
        (C1HorizontalCurve.horizontalLineCurve 0 1 (c • W)).jetAt t1 := by
      refine Prod.ext ?_ ?_
      · simp [Ψ, t1, CarnotGroup.horizontalEmbed_smul hc.le]
      · simp [Ψ, t1]
    have hΨ_nhds : Ψ '' ((fun β : C1HorizontalCurve G 0 1 ↦ β.jetAt t1) ''
        {β ∈ dilCurve ⁻¹' 𝒱 |
          β.jetAt t0 = (C1HorizontalCurve.horizontalLineCurve 0 1 W).jetAt t0}) ∈
        𝓝 ((C1HorizontalCurve.horizontalLineCurve 0 1 (c • W)).jetAt t1) := by
      rw [← hΨ_jet]
      exact Ψ.isOpenMap.image_mem_nhds himg
    refine Filter.mem_of_superset hΨ_nhds ?_
    rintro _ ⟨_, ⟨β, ⟨hβ𝒱, hβ0⟩, rfl⟩, rfl⟩
    refine ⟨dilCurve β, ⟨hβ𝒱, ?_⟩, ?_⟩
    · injection hβ0 with h1 h2
      refine Prod.ext ?_ ?_
      · dsimp [dilCurve, C1HorizontalCurve.jetAt]
        have h1' : β.toContinuousMap t0 = 1 := by
          rw [h1]; simp [t0]
        change HomogeneousGroup.dilation c (β.toContinuousMap t0) =
          (C1HorizontalCurve.horizontalLineCurve 0 1 (c • W)).toContinuousMap t0
        rw [h1', HomogeneousGroup.dilation_apply_one]
        simp [t0]
      · dsimp [dilCurve, C1HorizontalCurve.jetAt]
        have h2' : β.deriv t0 = W := by
          rw [h2]; simp [t0]
        change c • β.deriv t0 = (C1HorizontalCurve.horizontalLineCurve 0 1 (c • W)).deriv t0
        rw [h2']
        simp
    · exact Prod.ext (by simp [Ψ, dilCurve, t1]) (by simp [Ψ, dilCurve, t1])
  exact ⟨fun h ↦ by simpa [inv_smul_smul₀ hr.ne'] using hscale (inv_pos.mpr hr) h, hscale hr⟩

end Pliability

namespace C1HorizontalCurve

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Positive Carnot dilation `t ↦ δ_r(γ(t))` of a $C^1_H([a, b], G)$ curve, scaling the horizontal
velocity by `r`. -/
noncomputable def dilation {r : ℝ} (hr : 0 < r) {a b : ℝ} (γ : C1HorizontalCurve G a b) :
    C1HorizontalCurve G a b where
  toContinuousMap :=
    ⟨fun t ↦ HomogeneousGroup.dilation r (γ.toContinuousMap t),
      (HomogeneousGroup.continuous_dilation r).comp γ.toContinuousMap.continuous⟩
  deriv := ⟨fun t ↦ r • γ.deriv t, Continuous.const_smul γ.deriv.continuous r⟩
  hasPansuDeriv' hab t := by
    have hpd := γ.hasPansuDeriv' hab t
    rw [hasCurvePansuDerivWithinAt_def] at hpd ⊢
    have hmul := hpd.const_mul r
    rw [mul_zero] at hmul
    refine hmul.congr fun s ↦ ?_
    dsimp only [ContinuousMap.coe_mk]
    rw [← HomogeneousGroup.dilation_inv hr, ← HomogeneousGroup.dilation_mul hr,
      ← smul_comm, CarnotGroup.horizontalEmbed_smul hr.le,
      CarnotGroup.dist_dilation hr.le, mul_div_assoc]

/-- Affine reparametrization of a $C^1_H([0, 1], G)$ curve `γ` onto `[a, b]` (`a < b`):
`t ↦ δ_{b - a}(γ((t - a) / (b - a)))`, which preserves the horizontal velocity
`s ↦ γ.deriv ((s - a) / (b - a))` without extra scaling factors! -/
noncomputable def rescaleFromUnit {a b : ℝ} (hab : a < b) (γ : C1HorizontalCurve G 0 1) :
    C1HorizontalCurve G a b :=
  let φ : Icc a b → Icc (0 : ℝ) 1 := fun t ↦
    ⟨(t.1 - a) / (b - a),
      ⟨div_nonneg (sub_nonneg.mpr t.2.1) (sub_pos.mpr hab).le,
       (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right t.2.2 a)⟩⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div_const _) _
  { toContinuousMap :=
      ⟨fun t ↦ HomogeneousGroup.dilation (b - a) (γ.toContinuousMap (φ t)),
        (HomogeneousGroup.continuous_dilation (b - a)).comp
          (γ.toContinuousMap.continuous.comp hφ_cont)⟩
    deriv := ⟨fun t ↦ γ.deriv (φ t), γ.deriv.continuous.comp hφ_cont⟩
    hasPansuDeriv' _ t := by
      have hlen : 0 < b - a := sub_pos.mpr hab
      have hpd := γ.hasPansuDeriv' zero_lt_one (φ t)
      rw [hasCurvePansuDerivWithinAt_def] at hpd ⊢
      let α : ℝ → ℝ := fun s ↦ (s - a) / (b - a)
      have hα_cont : ContinuousWithinAt α (Icc a b) t.1 :=
        ((continuous_id.sub continuous_const).div_const _).continuousWithinAt
      have hα_maps : Set.MapsTo α (Icc a b \ {t.1}) (Icc (0 : ℝ) 1 \ {(φ t).1}) := by
        rintro s ⟨hs, hne⟩
        refine ⟨⟨div_nonneg (sub_nonneg.mpr hs.1) hlen.le,
          (div_le_one hlen).mpr (sub_le_sub_right hs.2 a)⟩, ?_⟩
        intro heq
        rw [Set.mem_singleton_iff] at heq hne
        dsimp [α, φ] at heq
        have := (div_left_inj₀ hlen.ne').mp heq
        exact hne (by linarith)
      have hα_tendsto : Filter.Tendsto α (𝓝[Icc a b \ {t.1}] t.1)
          (𝓝[Icc (0 : ℝ) 1 \ {(φ t).1}] (φ t).1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within α
          (hα_cont.mono sdiff_subset)
          (by filter_upwards [self_mem_nhdsWithin] with s hs using hα_maps hs)
      refine (hpd.comp hα_tendsto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hclamp_s : (⟨max a (min b s),
          ⟨le_max_left a _, max_le hab.le (min_le_left b s)⟩⟩ : Icc a b) = ⟨s, hs.1⟩ := by
        ext; dsimp; rw [min_eq_right hs.1.2, max_eq_right hs.1.1]
      have hclamp_t : (⟨max a (min b t.1),
          ⟨le_max_left a _, max_le hab.le (min_le_left b t.1)⟩⟩ : Icc a b) = t := by
        ext; dsimp; rw [min_eq_right t.2.2, max_eq_right t.2.1]
      have hclamp_α : (⟨max 0 (min 1 (α s)),
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (α s))⟩⟩ : Icc (0 : ℝ) 1) =
          φ ⟨s, hs.1⟩ := by
        have hαs := (hα_maps hs).1
        ext; dsimp; rw [min_eq_right hαs.2, max_eq_right hαs.1]
      have hclamp_φt : (⟨max 0 (min 1 (φ t).1),
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (φ t).1)⟩⟩ : Icc (0 : ℝ) 1) =
          φ t := by
        ext; dsimp; rw [min_eq_right (φ t).2.2, max_eq_right (φ t).2.1]
      dsimp only [Function.comp_apply, ContinuousMap.coe_mk]
      rw [hclamp_s, hclamp_t, hclamp_α, hclamp_φt]
      have hdiff_α : α s - (φ t).1 = (s - t.1) / (b - a) := by dsimp [α, φ]; ring
      rw [hdiff_α, abs_div, abs_of_pos hlen, ← HomogeneousGroup.dilation_inv hlen,
        ← HomogeneousGroup.dilation_mul hlen]
      have hsmul : (b - a) • (((s - t.1) / (b - a)) • γ.deriv (φ t)) =
          (s - t.1) • γ.deriv (φ t) := by
        rw [smul_smul, mul_div_cancel₀ _ hlen.ne']
      conv_rhs => rw [← hsmul, CarnotGroup.horizontalEmbed_smul hlen.le,
        CarnotGroup.dist_dilation hlen.le]
      field_simp [hlen.ne'] }

@[simp]
theorem rescaleFromUnit_left {a b : ℝ} (hab : a < b) (γ : C1HorizontalCurve G 0 1) :
    (γ.rescaleFromUnit hab).toContinuousMap ⟨a, ⟨le_rfl, hab.le⟩⟩ =
      HomogeneousGroup.dilation (b - a) (γ.toContinuousMap ⟨0, ⟨le_rfl, zero_le_one⟩⟩) := by
  unfold rescaleFromUnit
  dsimp only [ContinuousMap.coe_mk]
  congr 1; congr 1; ext; simp

@[simp]
theorem rescaleFromUnit_right {a b : ℝ} (hab : a < b) (γ : C1HorizontalCurve G 0 1) :
    (γ.rescaleFromUnit hab).toContinuousMap ⟨b, ⟨hab.le, le_rfl⟩⟩ =
      HomogeneousGroup.dilation (b - a) (γ.toContinuousMap ⟨1, ⟨zero_le_one, le_rfl⟩⟩) := by
  have hlen : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  unfold rescaleFromUnit
  dsimp only [ContinuousMap.coe_mk]
  congr 1; congr 1; ext; dsimp; exact div_self hlen

@[simp]
theorem rescaleFromUnit_deriv_left {a b : ℝ} (hab : a < b) (γ : C1HorizontalCurve G 0 1) :
    (γ.rescaleFromUnit hab).deriv ⟨a, ⟨le_rfl, hab.le⟩⟩ =
      γ.deriv ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
  unfold rescaleFromUnit
  dsimp only [ContinuousMap.coe_mk]
  congr 1; ext; simp

@[simp]
theorem rescaleFromUnit_deriv_right {a b : ℝ} (hab : a < b) (γ : C1HorizontalCurve G 0 1) :
    (γ.rescaleFromUnit hab).deriv ⟨b, ⟨hab.le, le_rfl⟩⟩ =
      γ.deriv ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
  have hlen : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  unfold rescaleFromUnit
  dsimp only [ContinuousMap.coe_mk]
  congr 1; ext; dsimp; exact div_self hlen

end C1HorizontalCurve

end C1HorizontalCurveDef

/-! ### 5. Directional $C^1_H$ Whitney Extension Property and Curve Operations -/

section WhitneyExtension

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Uniform Pansu difference-quotient modulus `r_{K, η}` on a compact set `K ⊆ ℝ` for a candidate
curve `γ : ℝ → G` and horizontal velocity field `X : ℝ → 𝔤_1`, valued in `ℝ≥0∞` so unbounded
difference quotients evaluate to `⊤`:
`r_{K, η} = sup { d(γ(t), γ(τ) exp((t - τ) X(τ))) / |τ - t| | τ, t ∈ K, 0 < |τ - t| < η }`. -/
@[expose]
noncomputable def whitneyRemainder (K : Set ℝ) (γ : ℝ → G)
    (X : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (η : ℝ) : ℝ≥0∞ :=
  ⨆ (τ : ℝ) (_ : τ ∈ K) (t : ℝ) (_ : t ∈ K) (_ : 0 < |τ - t| ∧ |τ - t| < η),
    ENNReal.ofReal (dist (γ t) (γ τ * CarnotGroup.horizontalEmbed ((t - τ) • X τ)) / |τ - t|)

/-- Definitional unfolding of `whitneyRemainder`. -/
theorem whitneyRemainder_def (K : Set ℝ) (γ : ℝ → G)
    (X : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (η : ℝ) :
    whitneyRemainder K γ X η =
      ⨆ (τ : ℝ) (_ : τ ∈ K) (t : ℝ) (_ : t ∈ K) (_ : 0 < |τ - t| ∧ |τ - t| < η),
        ENNReal.ofReal
          (dist (γ t) (γ τ * CarnotGroup.horizontalEmbed ((t - τ) • X τ)) / |τ - t|) :=
  rfl

variable (G) in
/-- A Carnot group `G` has the **$C^1_H$ Whitney extension property on `𝔙 ⊆ 𝔤_1`** if for every
compact set `K ⊆ ℝ`, every map `γ : ℝ → G` continuous on `K`, and every map
`X : ℝ → EuclideanSpace ℝ (Fin (horDim G))` continuous on `K` with `X(K) ⊆ 𝔙`, if
`whitneyRemainder K γ X η → 0` as `η → 0⁺`, then there exists a global $C^1_H$ curve `Γ : ℝ → G`
with continuous Pansu derivative `V : ℝ → 𝔤_1` on `ℝ` such that `Γ|_K = γ|_K` and `V|_K = X|_K`. -/
@[expose]
def HasC1HWhitneyExtensionOn
    (𝔙 : Set (EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))) : Prop :=
  ∀ (K : Set ℝ), IsCompact K →
    ∀ (γ : ℝ → G), ContinuousOn γ K →
    ∀ (X : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
      ContinuousOn X K → MapsTo X K 𝔙 →
      Tendsto (whitneyRemainder K γ X) (𝓝[>] 0) (𝓝 0) →
      ∃ (Γ : ℝ → G) (V : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
        Continuous V ∧ (∀ t : ℝ, HasCurvePansuDerivWithinAt Γ (V t) Set.univ t) ∧
        EqOn Γ γ K ∧ EqOn V X K

/-- Definitional unfolding of `HasC1HWhitneyExtensionOn`. -/
theorem hasC1HWhitneyExtensionOn_def
    (𝔙 : Set (EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))) :
    HasC1HWhitneyExtensionOn G 𝔙 ↔
      ∀ (K : Set ℝ), IsCompact K →
        ∀ (γ : ℝ → G), ContinuousOn γ K →
        ∀ (X : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
          ContinuousOn X K → MapsTo X K 𝔙 →
          Tendsto (whitneyRemainder K γ X) (𝓝[>] 0) (𝓝 0) →
          ∃ (Γ : ℝ → G) (V : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
            Continuous V ∧ (∀ t : ℝ, HasCurvePansuDerivWithinAt Γ (V t) Set.univ t) ∧
            EqOn Γ γ K ∧ EqOn V X K :=
  Iff.rfl

/-- Antitone monotonicity of `HasC1HWhitneyExtensionOn` in the direction set `𝔙`. -/
theorem HasC1HWhitneyExtensionOn.mono
    {𝔙₁ 𝔙₂ : Set (EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))}
    (hsub : 𝔙₁ ⊆ 𝔙₂) (hW : HasC1HWhitneyExtensionOn G 𝔙₂) :
    HasC1HWhitneyExtensionOn G 𝔙₁ :=
  fun K hK γ hγ X hX hmaps hrem ↦ hW K hK γ hγ X hX (hmaps.mono_right hsub) hrem

/-- Curve-endpoint predicate: `γ : C^1_H([a, b], G)` is a curve **from `(x, X)` to `(y, Y)`**
(`γ(a) = x`, `γ'(a) = X`, `γ(b) = y`, `γ'(b) = Y`). -/
@[expose]
def IsCurveFromTo {a b : ℝ} (hab : a ≤ b) (γ : C1HorizontalCurve G a b)
    (x : G) (X : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))
    (y : G) (Y : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) : Prop :=
  γ.jetAt ⟨a, ⟨le_rfl, hab⟩⟩ = (x, X) ∧ γ.jetAt ⟨b, ⟨hab, le_rfl⟩⟩ = (y, Y)

/-- Definitional unfolding of `IsCurveFromTo`. -/
theorem isCurveFromTo_def {a b : ℝ} (hab : a ≤ b) (γ : C1HorizontalCurve G a b)
    (x : G) (X : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))
    (y : G) (Y : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    IsCurveFromTo hab γ x X y Y ↔
      γ.jetAt ⟨a, ⟨le_rfl, hab⟩⟩ = (x, X) ∧ γ.jetAt ⟨b, ⟨hab, le_rfl⟩⟩ = (y, Y) :=
  Iff.rfl

/-- Quantitative `ε-η` characterization of pliability of a horizontal vector `Y ∈ 𝔤_1`: `Y` is
pliable if and only if for every `ε > 0` there exists `η > 0` such that whenever `Z ∈ 𝔤_1` and
`z ∈ G` satisfy `‖Z - Y‖ < η` and `dist z (exp Y) < η`, there exists `γ ∈ C^1_H([0, 1], G)` from
`(1, Y)` to `(z, Z)` with `sup_{t ∈ [0, 1]} ‖γ'(t) - Y‖ < ε`. -/
theorem isPliableVector_iff_forall_pos
    (Y : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    IsPliableVector (G := G) Y ↔
      ∀ ε > 0, ∃ η > 0,
        ∀ (z : G) (Z : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
          ‖Z - Y‖ < η → dist z (CarnotGroup.horizontalEmbed Y) < η →
          ∃ γ : C1HorizontalCurve G 0 1,
            IsCurveFromTo zero_le_one γ (1 : G) Y z Z ∧
            ∀ t : Icc (0 : ℝ) 1, ‖γ.deriv t - Y‖ < ε := by
  let γ₀ := C1HorizontalCurve.horizontalLineCurve (G := G) 0 1 Y
  let t0 : Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let t1 : Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hjet0 : γ₀.jetAt t0 = ((1 : G), Y) := by
    ext <;> simp [γ₀, t0, C1HorizontalCurve.jetAt]
  have hjet1 : γ₀.jetAt t1 = (CarnotGroup.horizontalEmbed Y, Y) := by
    ext <;> simp [γ₀, t1, C1HorizontalCurve.jetAt]
  constructor
  · intro hY ε hε
    let 𝒱 : Set (C1HorizontalCurve G 0 1) := Metric.ball γ₀ ε
    have h𝒱 : 𝒱 ∈ 𝓝 γ₀ := Metric.ball_mem_nhds γ₀ hε
    have himg := hY 𝒱 h𝒱
    rw [hjet1, Metric.mem_nhds_iff] at himg
    obtain ⟨η, hη, hball⟩ := himg
    refine ⟨η, hη, fun z Z hZ hz ↦ ?_⟩
    have hmem : (z, Z) ∈ Metric.ball (CarnotGroup.horizontalEmbed Y, Y) η := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hz, by rwa [dist_eq_norm]⟩
    obtain ⟨β, ⟨hβ𝒱, hβ0⟩, hβ1⟩ := hball hmem
    refine ⟨β, ⟨hβ0.trans hjet0, hβ1⟩, fun t ↦ ?_⟩
    have hdist_β : dist β γ₀ < ε := Metric.mem_ball.mp hβ𝒱
    have hd_deriv : dist β.deriv γ₀.deriv < ε :=
      (le_max_right (dist β.toContinuousMap γ₀.toContinuousMap) _).trans_lt hdist_β
    have ht := (ContinuousMap.dist_apply_le_dist t).trans_lt hd_deriv
    rwa [dist_eq_norm, C1HorizontalCurve.horizontalLineCurve_deriv] at ht
  · intro hforall 𝒱 h𝒱
    rw [Metric.mem_nhds_iff] at h𝒱
    obtain ⟨ε, hε, hball𝒱⟩ := h𝒱
    have hγ₀_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : Icc (0 : ℝ) 1,
        ‖HomogeneousGroup.coords (γ₀.toContinuousMap t)‖ ≤ M := by
      have hcont : Continuous fun t : Icc (0 : ℝ) 1 ↦
          ‖HomogeneousGroup.coords (γ₀.toContinuousMap t)‖ :=
        (HomogeneousGroup.coords.continuous.comp γ₀.toContinuousMap.continuous).norm
      have : Nonempty (Icc (0 : ℝ) 1) := ⟨t0⟩
      obtain ⟨tm, -, htm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
      exact ⟨max ‖HomogeneousGroup.coords (γ₀.toContinuousMap tm)‖ 0, le_max_right _ _,
        fun t ↦ (htm (Set.mem_univ t)).trans (le_max_left _ _)⟩
    obtain ⟨M₀, _, hM₀⟩ := hγ₀_bdd
    let M₁ : ℝ := M₀ + 1
    have hcb_compact : IsCompact (closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M₁) :=
      isCompact_closedBall 0 M₁
    have hcb_ne : (closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M₁).Nonempty :=
      ⟨0, mem_closedBall_self (by positivity)⟩
    obtain ⟨u_d, _, hu_d_max⟩ := hcb_compact.exists_isMaxOn hcb_ne
      (CarnotGroup.contDiff_leftTransDiff (G := G)).continuous.norm.continuousOn
    let D_max : ℝ := max ‖CarnotGroup.leftTransDiff (G := G) u_d‖ 1
    have hD_norm : ∀ u ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M₁,
        ‖CarnotGroup.leftTransDiff (G := G) u‖ ≤ D_max := fun _ hu ↦
      (hu_d_max hu).trans (le_max_left _ _)
    obtain ⟨K_D, hLip_D⟩ :=
      (CarnotGroup.contDiff_leftTransDiff (G := G)).contDiffOn.exists_lipschitzOnWith
        (by simp) (convex_closedBall 0 M₁) hcb_compact
    let B_lip : ℝ := (K_D : ℝ) * ‖Y‖ + 1
    have hB_pos : 0 < B_lip := by dsimp [B_lip]; positivity
    let G_mult : ℝ := (D_max / B_lip) * (Real.exp B_lip - 1)
    have hG_pos : 0 < G_mult := by
      have hD_pos : 0 < D_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hexp_gt : 0 < Real.exp B_lip - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hB_pos)
      exact mul_pos (div_pos hD_pos hB_pos) hexp_gt
    have hcoords_uc : UniformContinuousOn HomogeneousGroup.coords.symm
        (closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M₁) :=
      hcb_compact.uniformContinuousOn_of_continuous
        HomogeneousGroup.coords.symm.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hcoords_uc
    obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := hcoords_uc (ε / 2) (half_pos hε)
    let δ : ℝ := min (ε / 2) (min (1 / (2 * G_mult)) (δ_uc / (2 * G_mult)))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact lt_min (half_pos hε) (lt_min (by positivity) (by positivity))
    obtain ⟨η, hη, hbuild⟩ := hforall δ hδ_pos
    change (fun β : C1HorizontalCurve G 0 1 ↦ β.jetAt t1) ''
      {β ∈ 𝒱 | β.jetAt t0 = γ₀.jetAt t0} ∈ 𝓝 (γ₀.jetAt t1)
    rw [hjet1]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (CarnotGroup.horizontalEmbed Y, Y) hη) ?_
    rintro ⟨z, Z⟩ hmem
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hmem
    obtain ⟨γ, hγ_ft, hγ_d⟩ := hbuild z Z (by simpa [dist_eq_norm] using hmem.2) hmem.1
    refine ⟨γ, ⟨?_, ?_⟩, ?_⟩
    · refine hball𝒱 ?_
      rw [Metric.mem_ball]
      have hdist_deriv : dist γ.deriv γ₀.deriv < ε := by
        have : Nonempty (Icc (0 : ℝ) 1) := ⟨t0⟩
        rw [ContinuousMap.dist_eq_iSup]
        refine (ciSup_le fun t ↦ ?_).trans_lt (half_lt_self hε)
        rw [dist_eq_norm, C1HorizontalCurve.horizontalLineCurve_deriv]
        exact (hγ_d t).le.trans (min_le_left _ _)
      let cl (s : ℝ) : Icc (0 : ℝ) 1 :=
        ⟨max 0 (min 1 s), ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩⟩
      have hcl_eq : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1), cl s = ⟨s, hs⟩ := fun {s} hs ↦ by
        ext; dsimp [cl]; rw [min_eq_right hs.2, max_eq_right hs.1]
      let u_γ : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) :=
        HomogeneousGroup.coords ∘ fun s ↦ γ.toContinuousMap (cl s)
      let u_0 : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) :=
        HomogeneousGroup.coords ∘ fun s ↦ γ₀.toContinuousMap (cl s)
      have hγ_coords_deriv : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
          HasDerivWithinAt u_γ
            (CarnotGroup.leftTransDiff (G := G) (u_γ t) (γ.deriv (cl t)))
            (Icc 0 1) t := fun t ht ↦ by
        have hd := (γ.hasPansuDeriv' zero_lt_one ⟨t, ht⟩).hasDerivWithinAt_coords
        change HasDerivWithinAt u_γ
          (CarnotGroup.leftTransDiff (G := G)
            (HomogeneousGroup.coords (γ.toContinuousMap (cl t))) (γ.deriv ⟨t, ht⟩))
          (Icc 0 1) t at hd
        rwa [← hcl_eq ht] at hd
      have hγ₀_coords_deriv : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
          HasDerivWithinAt u_0
            (CarnotGroup.leftTransDiff (G := G) (u_0 t) Y) (Icc 0 1) t :=
        fun t ht ↦ by
          have hd := (γ₀.hasPansuDeriv' zero_lt_one ⟨t, ht⟩).hasDerivWithinAt_coords
          change HasDerivWithinAt u_0
            (CarnotGroup.leftTransDiff (G := G)
              (HomogeneousGroup.coords (γ₀.toContinuousMap (cl t))) (γ₀.deriv ⟨t, ht⟩))
            (Icc 0 1) t at hd
          rwa [C1HorizontalCurve.horizontalLineCurve_deriv] at hd
      let Δ : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) := fun s ↦ u_γ s - u_0 s
      have hΔ_0 : Δ 0 = 0 := by
        dsimp [Δ, u_γ, u_0]
        have hclamp0 : cl 0 = t0 := by ext; dsimp [cl, t0]; norm_num
        rw [hclamp0]
        have hγ0 : γ.toContinuousMap t0 = 1 := congrArg Prod.fst hγ_ft.1
        have h00 : γ₀.toContinuousMap t0 = 1 := by simp [γ₀, t0]
        rw [hγ0, h00, sub_self]
      have hclamp_cont : Continuous cl :=
        Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
      have hΔ_cont : ContinuousOn Δ (Icc 0 1) :=
        ((HomogeneousGroup.coords.continuous.comp
            (γ.toContinuousMap.continuous.comp hclamp_cont)).sub
          (HomogeneousGroup.coords.continuous.comp
            (γ₀.toContinuousMap.continuous.comp hclamp_cont))).continuousOn
      have hgronwall : ∀ T ∈ Icc (0 : ℝ) 1,
          (∀ s ∈ Icc (0 : ℝ) T, ‖Δ s‖ ≤ 1) → ‖Δ T‖ ≤ G_mult * δ := by
        intro T hT hΔ_le1
        rcases hT.1.eq_or_lt with rfl | hT_pos
        · rw [hΔ_0, norm_zero]; positivity
        · let Δ' : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) := fun s ↦
            CarnotGroup.leftTransDiff (G := G) (u_γ s) (γ.deriv (cl s)) -
              CarnotGroup.leftTransDiff (G := G) (u_0 s) Y
          have hΔ_rderiv : ∀ s ∈ Ico (0 : ℝ) T,
              HasDerivWithinAt Δ (Δ' s) (Ici s) s := fun s hs ↦ by
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hT.2⟩
            have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[≥] s :=
              Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2.trans_le hT.2⟩
            exact ((hγ_coords_deriv s hs01).sub (hγ₀_coords_deriv s hs01)).mono_of_mem_nhdsWithin
              hmem
          have hΔ_ode : ∀ s ∈ Ico (0 : ℝ) T,
              ‖Δ' s‖ ≤ B_lip * ‖Δ s‖ + D_max * δ := fun s hs ↦ by
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hT.2⟩
            have hc : cl s = ⟨s, hs01⟩ := hcl_eq hs01
            have hu0_mem : u_0 s ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M₁ := by
              rw [mem_closedBall, dist_zero_right]
              dsimp [u_0]; rw [hc]; linarith [hM₀ ⟨s, hs01⟩]
            have huγ_mem : u_γ s ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M₁ := by
              rw [mem_closedBall, dist_zero_right]
              have hle : ‖u_γ s‖ ≤ ‖u_0 s‖ + ‖Δ s‖ := by
                dsimp [Δ]; simpa using norm_add_le (u_0 s) (u_γ s - u_0 s)
              have hu0_norm : ‖u_0 s‖ ≤ M₀ := by
                dsimp [u_0]; rw [hc]; exact hM₀ ⟨s, hs01⟩
              dsimp [M₁]; linarith [hΔ_le1 s (Ico_subset_Icc_self hs)]
            let term1 := CarnotGroup.leftTransDiff (G := G) (u_γ s)
              (γ.deriv (cl s) - Y)
            let term2 := (CarnotGroup.leftTransDiff (G := G) (u_γ s) -
              CarnotGroup.leftTransDiff (G := G) (u_0 s)) Y
            have hsplit : Δ' s = term1 + term2 := by
              dsimp [Δ', term1, term2]; rw [map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
            rw [hsplit]
            have ht1 : ‖term1‖ ≤ D_max * δ := by
              calc ‖term1‖ ≤ ‖CarnotGroup.leftTransDiff (G := G) (u_γ s)‖ *
                    ‖γ.deriv (cl s) - Y‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ D_max * δ := mul_le_mul (hD_norm _ huγ_mem) (hγ_d (cl s)).le
                    (norm_nonneg _) (by dsimp [D_max]; positivity)
            have ht2 : ‖term2‖ ≤ B_lip * ‖Δ s‖ := by
              have hd := hLip_D.dist_le_mul _ huγ_mem _ hu0_mem
              rw [dist_eq_norm, dist_eq_norm] at hd
              calc ‖term2‖ ≤ ‖CarnotGroup.leftTransDiff (G := G) (u_γ s) -
                    CarnotGroup.leftTransDiff (G := G) (u_0 s)‖ * ‖Y‖ :=
                  ContinuousLinearMap.le_opNorm _ _
                _ ≤ ((K_D : ℝ) * ‖Δ s‖) * ‖Y‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
                _ ≤ B_lip * ‖Δ s‖ := by
                    dsimp [B_lip]; nlinarith [norm_nonneg (Δ s), norm_nonneg Y, K_D.coe_nonneg]
            linarith [norm_add_le term1 term2]
          have hgw := norm_le_gronwallBound_of_norm_deriv_right_le
            (hΔ_cont.mono (Icc_subset_Icc_right hT.2)) hΔ_rderiv
            (by rw [hΔ_0, norm_zero]) hΔ_ode T (right_mem_Icc.mpr hT.1)
          rw [sub_zero, gronwallBound_of_K_ne_0 hB_pos.ne'] at hgw
          simp only [zero_add, zero_mul] at hgw
          have hexp_le : Real.exp (B_lip * T) ≤ Real.exp B_lip :=
            Real.exp_le_exp.mpr (mul_le_of_le_one_right hB_pos.le hT.2)
          have hD_nn : 0 ≤ D_max * δ / B_lip := by
            have : 0 ≤ D_max := by dsimp [D_max]; positivity
            positivity
          calc ‖Δ T‖ ≤ D_max * δ / B_lip * (Real.exp (B_lip * T) - 1) := hgw
            _ ≤ D_max * δ / B_lip * (Real.exp B_lip - 1) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_le 1) hD_nn
            _ = G_mult * δ := by dsimp [G_mult]; ring
      have hΔ_le1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖Δ s‖ ≤ 1 := by
        by_contra hbad
        push Not at hbad
        obtain ⟨s₁, hs₁, hgt1⟩ := hbad
        let K_bad : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun s ↦ ‖Δ s‖) ⁻¹' Ici 1
        have hK_closed : IsClosed K_bad :=
          hΔ_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        have hK_ne : K_bad.Nonempty := ⟨s₁, hs₁, hgt1.le⟩
        let T₀ := sInf K_bad
        have hT₀_mem : T₀ ∈ K_bad := hK_closed.csInf_mem hK_ne ⟨0, fun _ hx ↦ hx.1.1⟩
        have hle1_before : ∀ s ∈ Icc (0 : ℝ) T₀, ‖Δ s‖ ≤ 1 := by
          intro s hs
          rcases hs.2.eq_or_lt with rfl | hslt
          · by_contra hgt_T₀
            push Not at hgt_T₀
            have hT₀_pos : 0 < T₀ := by
              by_contra hle0
              have h0 : T₀ = 0 := le_antisymm (not_lt.mp hle0) hT₀_mem.1.1
              have hT0_ge1 : 1 ≤ ‖Δ T₀‖ := hT₀_mem.2
              rw [h0, hΔ_0, norm_zero] at hT0_ge1
              linarith
            obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousWithinAt_iff.mp
              (hΔ_cont.norm T₀ hT₀_mem.1) (‖Δ T₀‖ - 1) (sub_pos.mpr hgt_T₀)
            let s' := max (T₀ / 2) (T₀ - δ_c / 2)
            have hs'_Icc : s' ∈ Icc (0 : ℝ) 1 :=
              ⟨le_trans (by positivity) (le_max_left _ _),
               (max_le (by linarith [hT₀_mem.1.2]) (by linarith [hT₀_mem.1.2])).trans le_rfl⟩
            have hs'_lt : s' < T₀ := max_lt (half_lt_self hT₀_pos) (by linarith)
            have hs'_dist : dist s' T₀ < δ_c := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt), neg_sub]
              have : T₀ - δ_c / 2 ≤ s' := le_max_right _ _
              linarith
            have hc_val := hδ_c hs'_Icc hs'_dist
            rw [Real.dist_eq] at hc_val
            have hge1 : 1 ≤ ‖Δ s'‖ := by linarith [(abs_lt.mp hc_val).1]
            have hle_inf : T₀ ≤ s' := csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨hs'_Icc, hge1⟩
            linarith
          · by_contra hgt_s
            push Not at hgt_s
            have hle_inf : T₀ ≤ s :=
              csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨⟨hs.1, hslt.le.trans hT₀_mem.1.2⟩, hgt_s.le⟩
            linarith
        have hgw_T₀ := hgronwall T₀ hT₀_mem.1 hle1_before
        have hδ_half : G_mult * δ ≤ 1 / 2 := by
          have hle : δ ≤ 1 / (2 * G_mult) := (min_le_right _ _).trans (min_le_left _ _)
          calc G_mult * δ ≤ G_mult * (1 / (2 * G_mult)) := mul_le_mul_of_nonneg_left hle hG_pos.le
            _ = 1 / 2 := by field_simp [hG_pos.ne']
        have hT0_ge1 : 1 ≤ ‖Δ T₀‖ := hT₀_mem.2
        linarith
      have hdist_curve : dist γ.toContinuousMap γ₀.toContinuousMap < ε := by
        have : Nonempty (Icc (0 : ℝ) 1) := ⟨t0⟩
        rw [ContinuousMap.dist_eq_iSup]
        refine lt_of_le_of_lt (ciSup_le fun t ↦ ?_) (half_lt_self hε)
        have hgw_t := hgronwall t.1 t.2 (fun s hs ↦ hΔ_le1 s ⟨hs.1, hs.2.trans t.2.2⟩)
        have hc_t : cl t.1 = t := hcl_eq t.2
        have hu0_mem : u_0 t.1 ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M₁ := by
          rw [mem_closedBall, dist_zero_right]
          dsimp [u_0]; rw [hc_t]; linarith [hM₀ t]
        have huγ_mem : u_γ t.1 ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M₁ := by
          rw [mem_closedBall, dist_zero_right]
          have hle : ‖u_γ t.1‖ ≤ ‖u_0 t.1‖ + ‖Δ t.1‖ := by
            dsimp [Δ]; simpa using norm_add_le (u_0 t.1) (u_γ t.1 - u_0 t.1)
          have hu0_norm : ‖u_0 t.1‖ ≤ M₀ := by dsimp [u_0]; rw [hc_t]; exact hM₀ t
          dsimp [M₁]; linarith [hΔ_le1 t.1 t.2]
        have hδ_uc_lt : G_mult * δ < δ_uc := by
          have hle : δ ≤ δ_uc / (2 * G_mult) := (min_le_right _ _).trans (min_le_right _ _)
          calc G_mult * δ
            _ ≤ G_mult * (δ_uc / (2 * G_mult)) := mul_le_mul_of_nonneg_left hle hG_pos.le
            _ = δ_uc / 2 := by field_simp [hG_pos.ne']
            _ < δ_uc := half_lt_self hδ_uc_pos
        have hdist_u : dist (u_γ t.1) (u_0 t.1) < δ_uc := by
          rw [dist_eq_norm]
          exact hgw_t.trans_lt hδ_uc_lt
        have huc := (hδ_uc (u_γ t.1) huγ_mem (u_0 t.1) hu0_mem hdist_u).le
        simpa [u_γ, u_0, hc_t] using huc
      exact max_lt hdist_curve hdist_deriv
    · exact hγ_ft.1.trans hjet0.symm
    · exact hγ_ft.2

end WhitneyExtension

end Papers.arxiv_2505_14678
