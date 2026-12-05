module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import Papers.arxiv_2503_06811.FourierKernel
public import Papers.arxiv_2503_06811.SobolevSpaces

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Carathéodory Reaction Nonlinearity, Bochner Space-Time Slicing, and Nonlocal Reaction

This module formalizes the Carathéodory reaction nonlinearity (Assumption 1.2), the isometric
Bochner–Fubini equivalence between `L²((0, T]; L²(ℝ))` and `L²(ℝ × (0, T])`, and the nonlocal
spatial and space-time convolution-reaction operator `∫_ℝ G(x - y) F(u(y, t), y) dy` for Efendiev
and Vougalter (`arXiv:2503.06811`, Sections 1–2).

## Main declarations

* `Papers.«arxiv-2503.06811».ReactionAssumptions`: Carathéodory measurability, linear growth bound
  (`|F(u, x)| ≤ k |u| + h(x)`), and uniform Lipschitz continuity
  (`|F(u₁, x) - F(u₂, x)| ≤ l |u₁ - u₂|`).
* `Papers.«arxiv-2503.06811».reactionSuperpositionLp`,
  `Papers.«arxiv-2503.06811».norm_reactionSuperposition_le`,
  `Papers.«arxiv-2503.06811».norm_reactionSuperposition_sub_le`: spatial `L²(ℝ)` Nemytskii
  estimates (`\label{lubs}`, `\label{lipl2}`).
* `Papers.«arxiv-2503.06811».bochnerSpaceTimeEquiv`: canonical `ℝ`-linear isometric equivalence
  `L²((0, T]; L²(ℝ)) ≃ₗᵢ[ℝ] L²(ℝ × (0, T])` together with slice evaluation and integral laws.
* `Papers.«arxiv-2503.06811».realFourierLp`: `ℝ`-linear isometric spatial Fourier transform
  `L²(ℝ; ℝ) →ₗᵢ[ℝ] L²(ℝ; ℂ)` and its Hermitian symmetry.
* `Papers.«arxiv-2503.06811».nonlocalReactionLp`,
  `Papers.«arxiv-2503.06811».nonlocalReactionSpaceTime`: spatial and space-time nonlocal
  convolution-reaction operators together with `L²` growth/Lipschitz bounds and Fourier multiplier
  representation (`\label{hf}`).

## Source correspondence

* `main.tex`:
  * Assumption 1.2, `\label{lub}`, `\label{lip}`: `ReactionAssumptions`
  * `\label{lubs}`: `reactionSuperposition_memLp`, `norm_reactionSuperposition_le`
  * `\label{lipl2}`: `norm_reactionSuperposition_sub_le`
  * `\label{h}`, `\label{hf}`, `\label{ghfvhpt}`: `nonlocalReactionLp`,
    `realFourierLp_nonlocalReactionLp_ae`, `nonlocalReactionSpaceTime`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2503_06811

attribute [local instance] MeasureTheory.Lp.simpleFunc.module
  MeasureTheory.Lp.simpleFunc.normedSpace

/-! ### Section 1: Carathéodory reaction nonlinearity (Assumption 1.2) -/

/-- Assumption 1.2 of `arXiv:2503.06811` (`\label{lub}`, `\label{lip}`): `F : ℝ → ℝ → ℝ` satisfies
the Carathéodory measurability condition (`x ↦ F u x` is Lebesgue a.e. strongly measurable for each
`u ∈ ℝ`), the linear growth bound `|F u x| ≤ k * |u| + h x` with `k > 0` and `0 ≤ h ∈ L²(ℝ)`, and
uniform Lipschitz continuity `|F u₁ x - F u₂ x| ≤ l * |u₁ - u₂|` with `l > 0`. -/
structure ReactionAssumptions (F : ℝ → ℝ → ℝ) (k l : ℝ) (h : ℝ → ℝ) : Prop where
  /-- Positivity of the linear growth constant `k > 0`. -/
  k_pos : 0 < k
  /-- Positivity of the Lipschitz constant `l > 0`. -/
  l_pos : 0 < l
  /-- Pointwise nonnegativity of `h : ℝ → ℝ`. -/
  h_nonneg : ∀ x : ℝ, 0 ≤ h x
  /-- Square-integrability `h ∈ L²(ℝ)`. -/
  h_memLp : MemLp h 2 (volume : Measure ℝ)
  /-- Carathéodory measurability in the spatial variable for every state `u ∈ ℝ`. -/
  caratheodory_meas : ∀ u : ℝ, AEStronglyMeasurable (fun x : ℝ ↦ F u x) (volume : Measure ℝ)
  /-- Linear growth bound `|F u x| ≤ k * |u| + h x` (`\label{lub}`). -/
  growth_bound : ∀ u x : ℝ, |F u x| ≤ k * |u| + h x
  /-- Uniform Lipschitz bound `|F u₁ x - F u₂ x| ≤ l * |u₁ - u₂|` (`\label{lip}`). -/
  lipschitz_bound : ∀ u₁ u₂ x : ℝ, |F u₁ x - F u₂ x| ≤ l * |u₁ - u₂|

/-- Carathéodory superposition measurability: if `x ↦ F u x` is Lebesgue a.e. strongly measurable
for every `u ∈ ℝ` and `u ↦ F u x` is uniformly Lipschitz, then `a ↦ F (v a) (xMap a)` is `μ`-a.e.
strongly measurable whenever `v` is `μ`-a.e. strongly measurable and `xMap` is quasi-measure
preserving. -/
theorem aestronglyMeasurable_caratheodory {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℝ → ℝ → ℝ}
    (hmeas : ∀ u : ℝ, AEStronglyMeasurable (fun x : ℝ ↦ F u x) volume)
    (hlip : ∃ l : ℝ, 0 ≤ l ∧ ∀ u₁ u₂ x : ℝ, |F u₁ x - F u₂ x| ≤ l * |u₁ - u₂|)
    {v : α → ℝ} (hv : AEStronglyMeasurable v μ)
    {xMap : α → ℝ} (hx : QuasiMeasurePreserving xMap μ volume) :
    AEStronglyMeasurable (fun a : α ↦ F (v a) (xMap a)) μ := by
  obtain ⟨l, hl0, hlipF⟩ := hlip
  have hsm := hv.stronglyMeasurable_mk
  let s : ℕ → SimpleFunc α ℝ := SimpleFunc.approxOn (hv.mk v) hsm.measurable Set.univ 0 trivial
  have hs_meas : ∀ n : ℕ, AEStronglyMeasurable (fun a : α ↦ F (s n a) (xMap a)) μ := by
    intro n
    have hsum : (fun a : α ↦ F (s n a) (xMap a)) =
        fun a : α ↦ ∑ c ∈ (s n).range,
          ((s n) ⁻¹' {c}).indicator (fun b ↦ F c (xMap b)) a := by
      funext a
      rw [Finset.sum_eq_single (s n a)]
      · simp
      · intro c _ hc
        have hnot : a ∉ (s n) ⁻¹' {c} := fun hmem ↦ hc (Set.mem_singleton_iff.mp hmem).symm
        simp [hnot]
      · intro hnot
        exact False.elim (hnot (SimpleFunc.mem_range_self (s n) a))
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum (s n).range fun c _ ↦ ?_
    exact ((hmeas c).comp_quasiMeasurePreserving hx).indicator ((s n).measurableSet_fiber c)
  have hs_lim : ∀ a : α, Tendsto (fun n : ℕ ↦ F (s n a) (xMap a)) atTop
      (𝓝 (F (hv.mk v a) (xMap a))) := by
    intro a
    have hconv : Tendsto (fun n : ℕ ↦ s n a) atTop (𝓝 (hv.mk v a)) :=
      SimpleFunc.tendsto_approxOn hsm.measurable trivial (by simp)
    rw [Metric.tendsto_atTop] at hconv ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hconv (ε / (l + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    calc |F (s n a) (xMap a) - F (hv.mk v a) (xMap a)|
        ≤ l * |s n a - hv.mk v a| := hlipF _ _ _
      _ ≤ (l + 1) * |s n a - hv.mk v a| := by
          nlinarith [abs_nonneg (s n a - hv.mk v a)]
      _ < (l + 1) * (ε / (l + 1)) := by
          have hlt : |s n a - hv.mk v a| < ε / (l + 1) := by
            simpa [Real.dist_eq] using hN n hn
          exact mul_lt_mul_of_pos_left hlt (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hmk : AEStronglyMeasurable (fun a : α ↦ F (hv.mk v a) (xMap a)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hs_meas (.of_forall hs_lim)
  refine hmk.congr ?_
  filter_upwards [hv.ae_eq_mk] with a ha
  rw [ha]

/-- Spatial `L²(ℝ)` membership for the Nemytskii reaction operator `x ↦ F (v x) x`. -/
theorem reactionSuperposition_memLp {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ}
    (hF : ReactionAssumptions F k l h) {v : ℝ → ℝ} (hv : MemLp v 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ F (v x) x) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ F (v x) x) (volume : Measure ℝ) :=
    aestronglyMeasurable_caratheodory hF.caratheodory_meas ⟨l, hF.l_pos.le, hF.lipschitz_bound⟩
      hv.aestronglyMeasurable (QuasiMeasurePreserving.id volume)
  have hdom : MemLp (fun x : ℝ ↦ k * ‖v x‖ + h x) 2 (volume : Measure ℝ) :=
    (hv.norm.const_mul k).add hF.h_memLp
  refine hdom.mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hF.growth_bound (v x) x

/-- Spatial `L²(ℝ)` Nemytskii operator mapping `v ∈ L²(ℝ)` to `[x ↦ F (v x) x] ∈ L²(ℝ)`. -/
def reactionSuperpositionLp {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ}
    (hF : ReactionAssumptions F k l h) (v : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  (reactionSuperposition_memLp hF (MeasureTheory.Lp.memLp v)).toLp (fun x ↦ F (v x) x)

/-- Almost-everywhere evaluation formula for `reactionSuperpositionLp`. -/
theorem coeFn_reactionSuperpositionLp {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ}
    (hF : ReactionAssumptions F k l h) (v : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    (reactionSuperpositionLp hF v : ℝ → ℝ) =ᵐ[volume] fun x ↦ F (v x) x :=
  (reactionSuperposition_memLp hF (MeasureTheory.Lp.memLp v)).coeFn_toLp

/-- Spatial `L²(ℝ)` linear growth estimate (`\label{lubs}`):
`‖F(v(·), ·)‖_{L²(ℝ)} ≤ k ‖v‖_{L²(ℝ)} + ‖h‖_{L²(ℝ)}`. -/
theorem norm_reactionSuperposition_le {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ}
    (hF : ReactionAssumptions F k l h) (v : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ‖reactionSuperpositionLp hF v‖ ≤ k * ‖v‖ + ‖hF.h_memLp.toLp h‖ := by
  have hv := MeasureTheory.Lp.memLp v
  let vAbs : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) := hv.norm.toLp (fun x ↦ ‖v x‖)
  let dom : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) := k • vAbs + hF.h_memLp.toLp h
  have hvAbs_norm : ‖vAbs‖ = ‖v‖ := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def,
      eLpNorm_congr_ae hv.norm.coeFn_toLp, eLpNorm_norm (⇑v) hv.aestronglyMeasurable]
  have hle : ‖reactionSuperpositionLp hF v‖ ≤ ‖dom‖ := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
    refine ENNReal.toReal_mono (MeasureTheory.Lp.eLpNorm_ne_top dom) ?_
    refine eLpNorm_mono_ae (MeasureTheory.Lp.aestronglyMeasurable _) ?_
    filter_upwards [coeFn_reactionSuperpositionLp hF v,
      MeasureTheory.Lp.coeFn_add (k • vAbs) (hF.h_memLp.toLp h),
      MeasureTheory.Lp.coeFn_smul k vAbs,
      hv.norm.coeFn_toLp, hF.h_memLp.coeFn_toLp] with x hx1 hx2 hx3 hx4 hx5
    rw [hx1, Real.norm_eq_abs]
    have hdom_x : dom x = k * |v x| + h x := by
      change (k • vAbs + hF.h_memLp.toLp h) x = _
      rw [hx2, Pi.add_apply, hx3, Pi.smul_apply, smul_eq_mul, hx4, hx5, Real.norm_eq_abs]
    have hnn : 0 ≤ dom x := by
      rw [hdom_x]
      exact add_nonneg (mul_nonneg hF.k_pos.le (abs_nonneg _)) (hF.h_nonneg x)
    rw [Real.norm_of_nonneg hnn, hdom_x]
    exact hF.growth_bound (v x) x
  calc ‖reactionSuperpositionLp hF v‖
      ≤ ‖dom‖ := hle
    _ ≤ ‖k • vAbs‖ + ‖hF.h_memLp.toLp h‖ := norm_add_le _ _
    _ = k * ‖v‖ + ‖hF.h_memLp.toLp h‖ := by
        rw [norm_smul, Real.norm_of_nonneg hF.k_pos.le, hvAbs_norm]

/-- Spatial `L²(ℝ)` Lipschitz difference estimate (`\label{lipl2}`):
`‖F(v₁(·), ·) - F(v₂(·), ·)‖_{L²(ℝ)} ≤ l ‖v₁ - v₂‖_{L²(ℝ)}`. -/
theorem norm_reactionSuperposition_sub_le {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ}
    (hF : ReactionAssumptions F k l h)
    (v₁ v₂ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ‖reactionSuperpositionLp hF v₁ - reactionSuperpositionLp hF v₂‖ ≤ l * ‖v₁ - v₂‖ := by
  let diff := reactionSuperpositionLp hF v₁ - reactionSuperpositionLp hF v₂
  have hdv := MeasureTheory.Lp.memLp (v₁ - v₂)
  let dvAbs : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) := hdv.norm.toLp (fun x ↦ ‖(v₁ - v₂) x‖)
  let bound : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) := l • dvAbs
  have hdvAbs_norm : ‖dvAbs‖ = ‖v₁ - v₂‖ := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def,
      eLpNorm_congr_ae hdv.norm.coeFn_toLp, eLpNorm_norm (⇑(v₁ - v₂)) hdv.aestronglyMeasurable]
  have hle : ‖diff‖ ≤ ‖bound‖ := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
    refine ENNReal.toReal_mono (MeasureTheory.Lp.eLpNorm_ne_top bound) ?_
    refine eLpNorm_mono_ae (MeasureTheory.Lp.aestronglyMeasurable _) ?_
    filter_upwards [MeasureTheory.Lp.coeFn_sub (reactionSuperpositionLp hF v₁)
        (reactionSuperpositionLp hF v₂),
      coeFn_reactionSuperpositionLp hF v₁, coeFn_reactionSuperpositionLp hF v₂,
      MeasureTheory.Lp.coeFn_smul l dvAbs,
      hdv.norm.coeFn_toLp,
      MeasureTheory.Lp.coeFn_sub v₁ v₂] with x hsub h1 h2 hbs hbn hsubv
    have hdiff_x : diff x = F (v₁ x) x - F (v₂ x) x := by
      change (reactionSuperpositionLp hF v₁ - reactionSuperpositionLp hF v₂) x = _
      rw [hsub, Pi.sub_apply, h1, h2]
    have hbound_x : bound x = l * |v₁ x - v₂ x| := by
      change (l • dvAbs) x = _
      rw [hbs, Pi.smul_apply, smul_eq_mul, hbn, hsubv, Pi.sub_apply, Real.norm_eq_abs]
    have hnn : 0 ≤ bound x := by
      rw [hbound_x]
      exact mul_nonneg hF.l_pos.le (abs_nonneg _)
    rw [hdiff_x, Real.norm_eq_abs, Real.norm_of_nonneg hnn, hbound_x]
    exact hF.lipschitz_bound (v₁ x) (v₂ x) x
  calc ‖diff‖ ≤ ‖bound‖ := hle
    _ = l * ‖v₁ - v₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg hF.l_pos.le, hdvAbs_norm]

/-! ### Section 2: Isometric equivalence `L²((0, T]; L²(ℝ)) ≃ₗᵢ[ℝ] L²(ℝ × (0, T])` -/

/-- Restricted Lebesgue time measure on `(0, T]`. -/
abbrev timeMeasure (T : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioc 0 T)

/-- Equality between `timeMeasure T` on `(0, T]` and restriction to the open interval `(0, T)`. -/
theorem timeMeasure_eq_restrict_Ioo (T : ℝ) :
    timeMeasure T = (volume : Measure ℝ).restrict (Set.Ioo 0 T) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

private instance instIsFiniteMeasureTimeMeasure (T : ℝ) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by simp [timeMeasure, Real.volume_Ioc]⟩

/-- Ambient Bochner space `L²((0, T]; L²(ℝ; ℝ))`. -/
abbrev BochnerTimeL2 (T : ℝ) : Type :=
  MeasureTheory.Lp (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) 2 (timeMeasure T)

/-- Ambient complex Bochner frequency space `L²((0, T]; L²(ℝ; ℂ))`. -/
abbrev BochnerFreqL2 (T : ℝ) : Type :=
  MeasureTheory.Lp (MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) 2 (timeMeasure T)

private lemma indicatorRect_memLp (T : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (c : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (fun z : ℝ × ℝ ↦ B.indicator (fun _ ↦ c z.1) z.2) 2 (spaceTimeMeasure T) := by
  have h1 : MemLp (fun x : ℝ ↦ c x) 2 (volume : Measure ℝ) := MeasureTheory.Lp.memLp c
  have h2 : MemLp (B.indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 (timeMeasure T) :=
    memLp_indicator_const 2 hB.nullMeasurableSet (1 : ℝ) (.inr (measure_ne_top _ _))
  have hprod : MemLp (fun z : ℝ × ℝ ↦ c z.1 * B.indicator (fun _ : ℝ ↦ (1 : ℝ)) z.2) 2
      (spaceTimeMeasure T) := by
    rw [spaceTimeMeasure_def]
    exact h1.mul_prod h2
  refine hprod.congr_norm ?_ (.of_forall fun z ↦ ?_)
  · have hm1 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ c z.1) (spaceTimeMeasure T) := by
      rw [spaceTimeMeasure_def]; exact h1.aestronglyMeasurable.comp_fst
    have hm2 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ B.indicator (fun _ : ℝ ↦ (1 : ℝ)) z.2)
        (spaceTimeMeasure T) := by
      rw [spaceTimeMeasure_def]; exact h2.aestronglyMeasurable.comp_snd
    exact (hm1.mul hm2).congr (.of_forall fun z ↦ by
      by_cases hz : z.2 ∈ B <;> simp [hz])
  · by_cases hz : z.2 ∈ B <;> simp [hz]

private def indicatorRectLp (T : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (c : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) :=
  (indicatorRect_memLp T hB c).toLp _

private lemma coeFn_indicatorRectLp (T : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (c : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    (indicatorRectLp T hB c : ℝ × ℝ → ℝ) =ᵐ[spaceTimeMeasure T]
      fun z : ℝ × ℝ ↦ B.indicator (fun _ ↦ c z.1) z.2 :=
  (indicatorRect_memLp T hB c).coeFn_toLp

private def simpleToSpaceTime (T : ℝ)
    (s : SimpleFunc ℝ (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))) :
    MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) :=
  ∑ c ∈ s.range, indicatorRectLp T (s.measurableSet_fiber c) c

private lemma coeFn_simpleToSpaceTime (T : ℝ)
    (s : SimpleFunc ℝ (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))) :
    (simpleToSpaceTime T s : ℝ × ℝ → ℝ) =ᵐ[spaceTimeMeasure T]
      fun z : ℝ × ℝ ↦ (s z.2 : ℝ → ℝ) z.1 := by
  unfold simpleToSpaceTime
  have hall : ∀ c ∈ s.range,
      (indicatorRectLp T (s.measurableSet_fiber c) c : ℝ × ℝ → ℝ) =ᵐ[spaceTimeMeasure T]
        fun z : ℝ × ℝ ↦ (s ⁻¹' {c}).indicator (fun _ ↦ c z.1) z.2 :=
    fun c _ ↦ coeFn_indicatorRectLp T (s.measurableSet_fiber c) c
  filter_upwards [MeasureTheory.Lp.coeFn_fun_finsetSum s.range
      (fun c ↦ indicatorRectLp T (s.measurableSet_fiber c) c),
    (eventually_all_finset s.range).mpr hall] with z hsum hpt
  rw [hsum]
  change (∑ c ∈ s.range, (indicatorRectLp T (s.measurableSet_fiber c) c : ℝ × ℝ → ℝ) z) = _
  have hsum_eq : ∑ c ∈ s.range, (indicatorRectLp T (s.measurableSet_fiber c) c : ℝ × ℝ → ℝ) z =
      ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun _ ↦ c z.1) z.2 :=
    Finset.sum_congr rfl fun c hc ↦ hpt c hc
  rw [hsum_eq, Finset.sum_eq_single (s z.2)]
  · simp
  · intro c _ hc
    have hnot : z.2 ∉ s ⁻¹' {c} := fun hm ↦ hc (Set.mem_singleton_iff.mp hm).symm
    simp [hnot]
  · intro hnot
    exact False.elim (hnot (SimpleFunc.mem_range_self s z.2))

private lemma simpleToSpaceTime_congr_ae (T : ℝ)
    {s₁ s₂ : SimpleFunc ℝ (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))}
    (h : (s₁ : ℝ → _) =ᵐ[timeMeasure T] s₂) :
    simpleToSpaceTime T s₁ = simpleToSpaceTime T s₂ := by
  apply MeasureTheory.Lp.ext
  have hprod : ∀ᵐ z ∂spaceTimeMeasure T, s₁ z.2 = s₂ z.2 := by
    rw [spaceTimeMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae_eq_comp h
  filter_upwards [coeFn_simpleToSpaceTime T s₁, coeFn_simpleToSpaceTime T s₂, hprod]
    with z hz1 hz2 hzs
  rw [hz1, hz2, hzs]

private lemma simpleToSpaceTime_add (T : ℝ)
    (s₁ s₂ : SimpleFunc ℝ (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))) :
    simpleToSpaceTime T (s₁ + s₂) = simpleToSpaceTime T s₁ + simpleToSpaceTime T s₂ := by
  apply MeasureTheory.Lp.ext
  have hall1 : ∀ c₁ ∈ s₁.range, ∀ c₂ ∈ s₂.range,
      ∀ᵐ x ∂(volume : Measure ℝ), ((c₁ + c₂ : MeasureTheory.Lp ℝ 2 volume) : ℝ → ℝ) x =
        c₁ x + c₂ x :=
    fun c₁ _ c₂ _ ↦ MeasureTheory.Lp.coeFn_add c₁ c₂
  have hae_x : ∀ᵐ x ∂(volume : Measure ℝ), ∀ c₁ ∈ s₁.range, ∀ c₂ ∈ s₂.range,
      ((c₁ + c₂ : MeasureTheory.Lp ℝ 2 volume) : ℝ → ℝ) x = c₁ x + c₂ x := by
    rw [eventually_all_finset]; intro c₁ hc₁
    rw [eventually_all_finset]; intro c₂ hc₂
    exact hall1 c₁ hc₁ c₂ hc₂
  have hae_z : ∀ᵐ z ∂spaceTimeMeasure T, ∀ c₁ ∈ s₁.range, ∀ c₂ ∈ s₂.range,
      ((c₁ + c₂ : MeasureTheory.Lp ℝ 2 volume) : ℝ → ℝ) z.1 = c₁ z.1 + c₂ z.1 := by
    rw [spaceTimeMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae hae_x
  filter_upwards [coeFn_simpleToSpaceTime T (s₁ + s₂),
    MeasureTheory.Lp.coeFn_add (simpleToSpaceTime T s₁) (simpleToSpaceTime T s₂),
    coeFn_simpleToSpaceTime T s₁, coeFn_simpleToSpaceTime T s₂, hae_z]
    with z hz12 hadd hz1 hz2 hx
  rw [hz12, hadd, Pi.add_apply, hz1, hz2]
  exact hx (s₁ z.2) (SimpleFunc.mem_range_self s₁ z.2)
    (s₂ z.2) (SimpleFunc.mem_range_self s₂ z.2)

private lemma simpleToSpaceTime_smul (T : ℝ) (r : ℝ)
    (s : SimpleFunc ℝ (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))) :
    simpleToSpaceTime T (r • s) = r • simpleToSpaceTime T s := by
  apply MeasureTheory.Lp.ext
  have hae_x : ∀ᵐ x ∂(volume : Measure ℝ), ∀ c ∈ s.range,
      ((r • c : MeasureTheory.Lp ℝ 2 volume) : ℝ → ℝ) x = r * c x := by
    rw [eventually_all_finset]; intro c _
    filter_upwards [MeasureTheory.Lp.coeFn_smul r c] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  have hae_z : ∀ᵐ z ∂spaceTimeMeasure T, ∀ c ∈ s.range,
      ((r • c : MeasureTheory.Lp ℝ 2 volume) : ℝ → ℝ) z.1 = r * c z.1 := by
    rw [spaceTimeMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae hae_x
  filter_upwards [coeFn_simpleToSpaceTime T (r • s),
    MeasureTheory.Lp.coeFn_smul r (simpleToSpaceTime T s),
    coeFn_simpleToSpaceTime T s, hae_z] with z hzs hsm hz hx
  rw [hzs, hsm, Pi.smul_apply, smul_eq_mul, hz]
  exact hx (s z.2) (SimpleFunc.mem_range_self s z.2)

private lemma norm_simpleToSpaceTime (T : ℝ)
    (f : MeasureTheory.Lp.simpleFunc (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) (2 : ℝ≥0∞)
      (timeMeasure T)) :
    ‖simpleToSpaceTime T (MeasureTheory.Lp.simpleFunc.toSimpleFunc f)‖ =
      ‖(f : BochnerTimeL2 T)‖ := by
  let s := MeasureTheory.Lp.simpleFunc.toSimpleFunc f
  let gfn : ℝ × ℝ → ℝ := ⇑(simpleToSpaceTime T s)
  have hsq : ‖simpleToSpaceTime T s‖ ^ 2 = ‖(f : BochnerTimeL2 T)‖ ^ 2 := by
    rw [norm_sq_Lp_spaceTimeMeasure_eq T (simpleToSpaceTime T s),
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (f : BochnerTimeL2 T)]
    have hae_prod : gfn =ᵐ[(volume : Measure ℝ).prod (timeMeasure T)]
        fun z : ℝ × ℝ ↦ (s z.2 : ℝ → ℝ) z.1 := by
      rw [← spaceTimeMeasure_def]
      exact coeFn_simpleToSpaceTime T s
    have hae_t : ∀ᵐ t ∂timeMeasure T,
        ∀ᵐ x ∂(volume : Measure ℝ), gfn (x, t) = (s t : ℝ → ℝ) x := by
      have hswap : ∀ᵐ p ∂(timeMeasure T).prod (volume : Measure ℝ),
          gfn p.swap = (s p.1 : ℝ → ℝ) p.2 :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hae_prod
      exact Measure.ae_ae_of_ae_prod hswap
    refine integral_congr_ae ?_
    filter_upwards [hae_t, MeasureTheory.Lp.simpleFunc.toSimpleFunc_eq_toFun f] with t ht htf
    rw [← htf, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (s t)]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    change gfn (x, t) ^ 2 = _
    rw [hx, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (simpleToSpaceTime T s), norm_nonneg (f : BochnerTimeL2 T)]

private def simpleFuncToSpaceTimeLI (T : ℝ) :
    MeasureTheory.Lp.simpleFunc (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) (2 : ℝ≥0∞)
        (timeMeasure T) →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) where
  toFun f := simpleToSpaceTime T (MeasureTheory.Lp.simpleFunc.toSimpleFunc f)
  map_add' f g := by
    have hadd : (MeasureTheory.Lp.simpleFunc.toSimpleFunc (f + g) : ℝ → _) =ᵐ[timeMeasure T]
        ⇑(MeasureTheory.Lp.simpleFunc.toSimpleFunc f +
          MeasureTheory.Lp.simpleFunc.toSimpleFunc g) :=
      MeasureTheory.Lp.simpleFunc.add_toSimpleFunc f g
    rw [simpleToSpaceTime_congr_ae T hadd, simpleToSpaceTime_add]
  map_smul' r f := by
    have hsmul : (MeasureTheory.Lp.simpleFunc.toSimpleFunc (r • f) : ℝ → _) =ᵐ[timeMeasure T]
        ⇑(r • MeasureTheory.Lp.simpleFunc.toSimpleFunc f) :=
      MeasureTheory.Lp.simpleFunc.smul_toSimpleFunc r f
    rw [RingHom.id_apply, simpleToSpaceTime_congr_ae T hsmul, simpleToSpaceTime_smul]
  norm_map' f := norm_simpleToSpaceTime T f

private def bochnerToSpaceTimeCLM (T : ℝ) :
    BochnerTimeL2 T →L[ℝ] MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) :=
  (simpleFuncToSpaceTimeLI T).toContinuousLinearMap.extend
    (MeasureTheory.Lp.simpleFunc.coeToLp (p := (2 : ℝ≥0∞)) (μ := timeMeasure T) ℝ
      (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) ℝ)

private lemma bochnerToSpaceTimeCLM_coe (T : ℝ)
    (sf : MeasureTheory.Lp.simpleFunc (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) (2 : ℝ≥0∞)
      (timeMeasure T)) :
    bochnerToSpaceTimeCLM T (sf : BochnerTimeL2 T) = simpleFuncToSpaceTimeLI T sf := by
  let e := MeasureTheory.Lp.simpleFunc.coeToLp (p := (2 : ℝ≥0∞)) (μ := timeMeasure T) ℝ
    (MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) ℝ
  have hdr : DenseRange ⇑e :=
    MeasureTheory.Lp.simpleFunc.denseRange (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
  have hui : IsUniformInducing ⇑e :=
    MeasureTheory.Lp.simpleFunc.isUniformInducing (p := (2 : ℝ≥0∞))
  exact ContinuousLinearMap.extend_eq
    (simpleFuncToSpaceTimeLI T).toContinuousLinearMap hdr hui sf

private lemma bochnerToSpaceTimeCLM_indicatorConst (T : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (c : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    bochnerToSpaceTimeCLM T (indicatorConstLp 2 hB (measure_ne_top (timeMeasure T) B) c) =
      indicatorRectLp T hB c := by
  let sf := MeasureTheory.Lp.simpleFunc.indicatorConst (2 : ℝ≥0∞) hB
    (measure_ne_top (timeMeasure T) B) c
  have hcoe : (sf : BochnerTimeL2 T) =
      indicatorConstLp 2 hB (measure_ne_top (timeMeasure T) B) c :=
    MeasureTheory.Lp.simpleFunc.coe_indicatorConst hB (measure_ne_top (timeMeasure T) B) c
  rw [← hcoe, bochnerToSpaceTimeCLM_coe T sf]
  apply MeasureTheory.Lp.ext
  have htsf := MeasureTheory.Lp.simpleFunc.toSimpleFunc_indicatorConst
    (p := (2 : ℝ≥0∞)) (μ := timeMeasure T) hB (measure_ne_top (timeMeasure T) B) c
  have hprod : ∀ᵐ z ∂spaceTimeMeasure T,
      (MeasureTheory.Lp.simpleFunc.toSimpleFunc sf) z.2 =
        ((SimpleFunc.const ℝ c).piecewise B hB (SimpleFunc.const ℝ 0)) z.2 := by
    rw [spaceTimeMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae_eq_comp htsf
  filter_upwards [coeFn_simpleToSpaceTime T (MeasureTheory.Lp.simpleFunc.toSimpleFunc sf),
    coeFn_indicatorRectLp T hB c, hprod] with z hz1 hz2 hzp
  change simpleToSpaceTime T (MeasureTheory.Lp.simpleFunc.toSimpleFunc sf) z =
    indicatorRectLp T hB c z
  rw [hz1, hzp, hz2]
  by_cases hzb : z.2 ∈ B <;> simp [SimpleFunc.piecewise_apply, hzb]

private def bochnerToSpaceTimeLI (T : ℝ) :
    BochnerTimeL2 T →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) where
  toLinearMap := (bochnerToSpaceTimeCLM T).toLinearMap
  norm_map' u := by
    refine (MeasureTheory.Lp.simpleFunc.denseRange
      (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top).induction_on u
      (isClosed_eq (continuous_norm.comp (bochnerToSpaceTimeCLM T).continuous) continuous_norm)
      fun sf ↦ ?_
    change ‖bochnerToSpaceTimeCLM T (sf : BochnerTimeL2 T)‖ = ‖(sf : BochnerTimeL2 T)‖
    rw [bochnerToSpaceTimeCLM_coe T sf]
    exact (simpleFuncToSpaceTimeLI T).norm_map sf

private lemma bochnerToSpaceTimeLI_surjective (T : ℝ) :
    Function.Surjective (bochnerToSpaceTimeLI T) := by
  let K : Submodule ℝ (MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)) :=
    LinearMap.range (bochnerToSpaceTimeLI T).toLinearMap
  have hclosed : IsClosed (K : Set (MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T))) :=
    (bochnerToSpaceTimeLI T).isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace K := hclosed.completeSpace_coe
  have htop : K = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro g hg
    have hg_mem : MemLp g 2 (spaceTimeMeasure T) := MeasureTheory.Lp.memLp g
    have hrect : ∀ ⦃A : Set ℝ⦄, MeasurableSet A → volume A < ⊤ →
        ∀ ⦃B : Set ℝ⦄, MeasurableSet B →
        ∫ z in A ×ˢ B, g z ∂spaceTimeMeasure T = 0 := by
      intro A hA hAfin B hB
      let c : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 hA hAfin.ne (1 : ℝ)
      let u : BochnerTimeL2 T := indicatorConstLp 2 hB (measure_ne_top (timeMeasure T) B) c
      have hu_mem : bochnerToSpaceTimeLI T u ∈ K := ⟨u, rfl⟩
      have horth : ⟪bochnerToSpaceTimeLI T u, g⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' K g).mp hg _ hu_mem
      have heq_u : bochnerToSpaceTimeLI T u = indicatorRectLp T hB c :=
        bochnerToSpaceTimeCLM_indicatorConst T hB c
      rw [heq_u, MeasureTheory.L2.inner_def] at horth
      have hc_ae : ∀ᵐ z ∂spaceTimeMeasure T, c z.1 = A.indicator (fun _ ↦ (1 : ℝ)) z.1 := by
        rw [spaceTimeMeasure_def]
        exact Measure.quasiMeasurePreserving_fst.ae
          (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hAfin.ne) (c := (1 : ℝ)))
      have hind_eq : (fun z : ℝ × ℝ ↦ ⟪indicatorRectLp T hB c z, g z⟫_ℝ) =ᵐ[spaceTimeMeasure T]
          (A ×ˢ B).indicator g := by
        filter_upwards [coeFn_indicatorRectLp T hB c, hc_ae] with z hz1 hz2
        rw [RCLike.inner_apply, conj_trivial, hz1]
        by_cases hzb : z.2 ∈ B
        · by_cases hza : z.1 ∈ A
          · have hmemAB : z ∈ A ×ˢ B := ⟨hza, hzb⟩
            simp [hzb, hz2, hza, hmemAB]
          · have hnotAB : z ∉ A ×ˢ B := fun hm ↦ hza hm.1
            simp [hzb, hz2, hza, hnotAB]
        · have hnotAB : z ∉ A ×ˢ B := fun hm ↦ hzb hm.2
          simp [hzb, hnotAB]
      rw [← integral_indicator (hA.prod hB), ← integral_congr_ae hind_eq]
      exact horth
    have hgz_ae : ∀ᵐ z ∂spaceTimeMeasure T, g z = 0 := by
      have hballs : ∀ n : ℕ,
          ∀ᵐ z ∂((spaceTimeMeasure T).restrict (Metric.ball (0 : ℝ) (n + 1) ×ˢ Set.univ)),
          g z = 0 := by
        intro n
        let Un : Set ℝ := Metric.ball (0 : ℝ) (n + 1)
        have hUn_meas : MeasurableSet Un := Metric.isOpen_ball.measurableSet
        have hUn_fin : volume Un < ⊤ := (Metric.isBounded_ball (α := ℝ)).measure_lt_top
        let μn : Measure ℝ := (volume : Measure ℝ).restrict Un
        have : IsFiniteMeasure μn := ⟨by simpa [μn] using hUn_fin⟩
        have hprod_eq : (spaceTimeMeasure T).restrict (Un ×ˢ Set.univ) =
            μn.prod (timeMeasure T) := by
          rw [spaceTimeMeasure_def, ← Measure.prod_restrict]
          simp [μn, timeMeasure]
        rw [hprod_eq]
        have hg_int : Integrable g (μn.prod (timeMeasure T)) := by
          have hg_mem' : MemLp g 2 (μn.prod (timeMeasure T)) := by
            rw [← hprod_eq]
            exact hg_mem.restrict (Un ×ˢ Set.univ)
          exact hg_mem'.integrable (by norm_num)
        let gp : ℝ × ℝ → ℝ := fun z ↦ max (g z) 0
        let gm : ℝ × ℝ → ℝ := fun z ↦ max (-g z) 0
        have hgp : Integrable gp (μn.prod (timeMeasure T)) := hg_int.pos_part
        have hgm : Integrable gm (μn.prod (timeMeasure T)) := hg_int.neg.pos_part
        have hgp_nn : ∀ z, 0 ≤ gp z := fun _ ↦ le_max_right _ _
        have hgm_nn : ∀ z, 0 ≤ gm z := fun _ ↦ le_max_right _ _
        have hlin_fin : ∫⁻ z, ENNReal.ofReal (gp z) ∂(μn.prod (timeMeasure T)) ≠ (⊤ : ℝ≥0∞) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hgp (.of_forall hgp_nn)]
          exact ENNReal.ofReal_ne_top
        have hlin_eq : ∀ ⦃A : Set ℝ⦄, MeasurableSet A → ∀ ⦃B : Set ℝ⦄, MeasurableSet B →
            ∫⁻ z in A ×ˢ B, ENNReal.ofReal (gp z) ∂(μn.prod (timeMeasure T)) =
              ∫⁻ z in A ×ˢ B, ENNReal.ofReal (gm z) ∂(μn.prod (timeMeasure T)) := by
          intro A hA B hB
          rw [← ofReal_integral_eq_lintegral_ofReal hgp.integrableOn (.of_forall hgp_nn),
            ← ofReal_integral_eq_lintegral_ofReal hgm.integrableOn (.of_forall hgm_nn)]
          congr 1
          have hsub : (∫ z in A ×ˢ B, gp z ∂(μn.prod (timeMeasure T))) -
              (∫ z in A ×ˢ B, gm z ∂(μn.prod (timeMeasure T))) = 0 := by
            rw [← integral_sub hgp.integrableOn hgm.integrableOn]
            have hcon : (fun z ↦ gp z - gm z) = g := funext fun z ↦ by
              dsimp only [gp, gm]
              rcases le_total (g z) 0 with hle | hle
              · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
              · rw [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle)]; ring
            rw [hcon, ← hprod_eq, Measure.restrict_restrict (hA.prod hB)]
            have hinter : (A ×ˢ B) ∩ (Un ×ˢ Set.univ) = (A ∩ Un) ×ˢ B := by
              ext ⟨x, t⟩
              constructor
              · rintro ⟨⟨hxA, htB⟩, hxU, _⟩
                exact ⟨⟨hxA, hxU⟩, htB⟩
              · rintro ⟨⟨hxA, hxU⟩, htB⟩
                exact ⟨⟨hxA, htB⟩, hxU, trivial⟩
            rw [hinter]
            exact hrect (hA.inter hUn_meas)
              (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hUn_fin) hB
          linarith
        have hae := MeasureTheory.ae_eq_of_setLIntegral_prod_eq
          (ENNReal.measurable_ofReal.comp_aemeasurable hgp.aestronglyMeasurable.aemeasurable)
          (ENNReal.measurable_ofReal.comp_aemeasurable hgm.aestronglyMeasurable.aemeasurable)
          hlin_fin hlin_eq
        filter_upwards [hae] with z hz
        have heq : gp z = gm z := (ENNReal.ofReal_eq_ofReal_iff (hgp_nn z) (hgm_nn z)).mp hz
        dsimp only [gp, gm] at heq
        rcases le_total (g z) 0 with hle | hle
        · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)] at heq; linarith
        · rw [max_eq_left hle, max_eq_right (neg_nonpos.mpr hle)] at heq; linarith
      have hcov : (⋃ n : ℕ, Metric.ball (0 : ℝ) (n + 1) ×ˢ (Set.univ : Set ℝ)) = Set.univ := by
        refine Set.eq_univ_of_forall fun ⟨x, t⟩ ↦ Set.mem_iUnion.mpr ⟨⌊|x|⌋₊, ?_⟩
        refine ⟨?_, trivial⟩
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        exact_mod_cast Nat.lt_floor_add_one |x|
      have hae_union := (ae_restrict_iUnion_iff
        (fun n : ℕ ↦ Metric.ball (0 : ℝ) (n + 1) ×ˢ (Set.univ : Set ℝ))
        (fun z ↦ g z = 0)).mpr hballs
      rwa [hcov, Measure.restrict_univ] at hae_union
    apply MeasureTheory.Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 (spaceTimeMeasure T), hgz_ae] with z hz0 hgz
    exact hgz.trans hz0.symm
  intro g
  have hmem : g ∈ K := htop ▸ Submodule.mem_top
  exact hmem

/-- Canonical `ℝ`-linear isometric equivalence `L²((0, T]; L²(ℝ; ℝ)) ≃ₗᵢ[ℝ] L²(ℝ × (0, T])`. -/
def bochnerSpaceTimeEquiv (T : ℝ) :
    BochnerTimeL2 T ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) :=
  LinearIsometryEquiv.ofSurjective (bochnerToSpaceTimeLI T) (bochnerToSpaceTimeLI_surjective T)

/-- Time-slice representation theorem for `bochnerSpaceTimeEquiv T`: for a.e. `t ∈ (0, T]`, the
spatial slice `x ↦ bochnerSpaceTimeEquiv T U (x, t)` agrees a.e. on `ℝ` with `(U t : ℝ → ℝ)`. -/
theorem ae_slice_bochnerSpaceTimeEquiv (T : ℝ) (U : BochnerTimeL2 T) :
    ∀ᵐ t ∂timeMeasure T,
      (fun x : ℝ ↦ bochnerSpaceTimeEquiv T U (x, t)) =ᵐ[volume] (U t : ℝ → ℝ) := by
  let coeSF : MeasureTheory.Lp.simpleFunc (MeasureTheory.Lp ℝ 2 volume) (2 : ℝ≥0∞)
      (timeMeasure T) → BochnerTimeL2 T := Subtype.val
  have hcl : U ∈ closure (Set.range coeSF) :=
    MeasureTheory.Lp.simpleFunc.denseRange (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top U
  obtain ⟨uSeq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose fn hfn_eq using hu_mem
  have hfn_lim : Tendsto (fun n ↦ (fn n : BochnerTimeL2 T)) atTop (𝓝 U) :=
    hu_lim.congr fun n ↦ (hfn_eq n).symm
  have hfn_st : Tendsto (fun n ↦ bochnerSpaceTimeEquiv T (fn n)) atTop
      (𝓝 (bochnerSpaceTimeEquiv T U)) :=
    ((bochnerSpaceTimeEquiv T).continuous.tendsto U).comp hfn_lim
  obtain ⟨φ₁, hφ₁_mono, hφ₁_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hfn_lim).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp
      (hfn_st.comp hφ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_lim : ∀ᵐ t ∂timeMeasure T, Tendsto (fun k ↦ (fn (ψ k) : BochnerTimeL2 T) t) atTop
      (𝓝 (U t)) := by
    filter_upwards [hφ₁_ae] with t ht
    exact ht.comp hφ₂_mono.tendsto_atTop
  let fk : ℕ → ℝ × ℝ → ℝ := fun k ↦ ⇑(bochnerSpaceTimeEquiv T (fn (ψ k)))
  let fU : ℝ × ℝ → ℝ := ⇑(bochnerSpaceTimeEquiv T U)
  have hψ_st_ae : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun k ↦ fk k (x, t)) atTop (𝓝 (fU (x, t))) := by
    have hprod_ae : ∀ᵐ z ∂(volume : Measure ℝ).prod (timeMeasure T),
        Tendsto (fun k ↦ fk k z) atTop (𝓝 (fU z)) := by
      rw [← spaceTimeMeasure_def]
      exact hφ₂_ae
    have hswap : ∀ᵐ p ∂(timeMeasure T).prod (volume : Measure ℝ),
        Tendsto (fun k ↦ fk k p.swap) atTop (𝓝 (fU p.swap)) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_ae
    exact Measure.ae_ae_of_ae_prod hswap
  have hstep_ae : ∀ k : ℕ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure ℝ),
      fk k (x, t) = ((fn (ψ k) : BochnerTimeL2 T) t : ℝ → ℝ) x := by
    intro k
    let sf := fn (ψ k)
    have hsf_eq : bochnerSpaceTimeEquiv T (sf : BochnerTimeL2 T) =
        simpleToSpaceTime T (MeasureTheory.Lp.simpleFunc.toSimpleFunc sf) :=
      bochnerToSpaceTimeCLM_coe T sf
    have hae_prod : fk k =ᵐ[(volume : Measure ℝ).prod (timeMeasure T)]
        fun z : ℝ × ℝ ↦ (MeasureTheory.Lp.simpleFunc.toSimpleFunc sf z.2 : ℝ → ℝ) z.1 := by
      rw [← spaceTimeMeasure_def]
      change (bochnerSpaceTimeEquiv T (sf : BochnerTimeL2 T) : ℝ × ℝ → ℝ) =ᵐ[spaceTimeMeasure T] _
      rw [hsf_eq]
      exact coeFn_simpleToSpaceTime T (MeasureTheory.Lp.simpleFunc.toSimpleFunc sf)
    have hswap : ∀ᵐ p ∂(timeMeasure T).prod (volume : Measure ℝ),
        fk k p.swap =
          (MeasureTheory.Lp.simpleFunc.toSimpleFunc sf p.1 : ℝ → ℝ) p.2 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hae_prod
    filter_upwards [Measure.ae_ae_of_ae_prod hswap,
      MeasureTheory.Lp.simpleFunc.toSimpleFunc_eq_toFun sf] with t ht htf
    filter_upwards [ht] with x hx
    rw [← htf]
    exact hx
  filter_upwards [hψ_lim, hψ_st_ae, ae_all_iff.mpr hstep_ae] with t ht_lp ht_pt htk
  obtain ⟨ξ, hξ_mono, hξ_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp ht_lp).exists_seq_tendsto_ae
  filter_upwards [ht_pt, hξ_ae, ae_all_iff.mpr htk] with x hx_st hx_u hxk
  have h1 : Tendsto (fun m ↦ bochnerSpaceTimeEquiv T (fn (ψ (ξ m))) (x, t)) atTop
      (𝓝 (bochnerSpaceTimeEquiv T U (x, t))) :=
    hx_st.comp hξ_mono.tendsto_atTop
  have h2 : Tendsto (fun m ↦ bochnerSpaceTimeEquiv T (fn (ψ (ξ m))) (x, t)) atTop
      (𝓝 ((U t : ℝ → ℝ) x)) :=
    hx_u.congr fun m ↦ (hxk (ξ m)).symm
  exact tendsto_nhds_unique h1 h2

/-- Inverse time-slice characterization: for `g ∈ L²(ℝ × (0, T])`, for a.e. `t ∈ (0, T]`,
`((bochnerSpaceTimeEquiv T).symm g) t` agrees a.e. on `ℝ` with `x ↦ g (x, t)`. -/
theorem ae_eq_bochnerSpaceTimeEquiv_symm (T : ℝ)
    (g : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T)) :
    ∀ᵐ t ∂timeMeasure T,
      (((bochnerSpaceTimeEquiv T).symm g) t : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ g (x, t) := by
  have h := ae_slice_bochnerSpaceTimeEquiv T ((bochnerSpaceTimeEquiv T).symm g)
  rw [(bochnerSpaceTimeEquiv T).apply_symm_apply] at h
  filter_upwards [h] with t ht
  exact ht.symm

/-- Squared Bochner norm identity: `‖U‖² = ∫ t in Set.Ioc 0 T, ‖U t‖²`. -/
theorem norm_sq_bochnerTimeL2_eq (T : ℝ) (U : BochnerTimeL2 T) :
    ‖U‖ ^ 2 = ∫ t in Set.Ioc 0 T, ‖U t‖ ^ 2 :=
  (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq U).symm

/-- Space-time `L²` Fubini pairing identity via `bochnerSpaceTimeEquiv`: for `U : BochnerTimeL2 T`
and `ψ ∈ L²(ℝ × (0, T])`,
`∫ z, bochnerSpaceTimeEquiv T U z * ψ z = ∫ t in Ioc 0 T, ∫ x, U t x * ψ (x, t)`. -/
theorem integral_bochnerSpaceTimeEquiv_mul (T : ℝ) (U : BochnerTimeL2 T)
    {ψ : ℝ × ℝ → ℝ} (hψ : MemLp ψ 2 (spaceTimeMeasure T)) :
    ∫ z, bochnerSpaceTimeEquiv T U z * ψ z ∂spaceTimeMeasure T =
      ∫ t in Set.Ioc 0 T, ∫ x : ℝ, U t x * ψ (x, t) := by
  have hint : Integrable (fun z ↦ bochnerSpaceTimeEquiv T U z * ψ z) (spaceTimeMeasure T) :=
    (MeasureTheory.Lp.memLp (bochnerSpaceTimeEquiv T U)).integrable_mul hψ
  rw [integral_spaceTimeMeasure_eq T hint]
  refine integral_congr_ae ?_
  filter_upwards [ae_slice_bochnerSpaceTimeEquiv T U] with t ht
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  rw [hx]

/-! ### Section 3: Spatial Fourier transform `realFourierLp` and nonlocal convolution-reaction -/

/-- Spatial Fourier transform `L²(ℝ; ℝ) →ₗᵢ[ℝ] L²(ℝ; ℂ)` (`u ↦ Φ_B(u)`). -/
def realFourierLp :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  ((paperFourierLp.toLinearEquiv.restrictScalars ℝ).toLinearIsometry
    paperFourierLp.isometry).comp realToComplexLp

/-- Norm preservation of `realFourierLp`: `‖realFourierLp f‖ = ‖f‖`. -/
theorem norm_realFourierLp (f : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ‖realFourierLp f‖ = ‖f‖ :=
  realFourierLp.norm_map f

/-- Compatibility of `realFourierLp` with `paperFourierLp ∘ realToComplexLp`. -/
theorem realFourierLp_def (f : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    realFourierLp f = paperFourierLp (realToComplexLp f) := by
  unfold realFourierLp; rfl

/-- Compatibility of `realFourierLp` with `bochnerPlancherelEquivReal ℂ` and `ofRealCLM.compLpL`. -/
theorem realFourierLp_eq_bochnerPlancherel (f : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    realFourierLp f =
      MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
        ((Complex.ofRealCLM.compLpL 2 volume) f) := by
  rw [realFourierLp_def, paperFourierLp_def]
  congr 1
  apply MeasureTheory.Lp.ext
  filter_upwards [coeFn_realToComplexLp f, Complex.ofRealCLM.coeFn_compLpL f] with x hx1 hx2
  rw [hx1, hx2, Complex.ofRealCLM_apply]

/-- Hermitian symmetry of `realFourierLp f`: for any real-valued `f ∈ L²(ℝ; ℝ)`,
`realFourierLp f (-p) = conj (realFourierLp f p)` for almost every `p ∈ ℝ`. -/
theorem hermitian_realFourierLp (f : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp f (-p) = starRingEnd ℂ (realFourierLp f p) := by
  let dil := MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
  let conjOp : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)
  let reflOp : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
    ((dil.toLinearEquiv.restrictScalars ℝ).toLinearIsometry dil.isometry).toContinuousLinearMap
  have hrefl_apply : ∀ w : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ), reflOp w = dil w :=
    fun _ ↦ rfl
  have heq : reflOp (realFourierLp f) = conjOp (realFourierLp f) := by
    let P : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) → Prop := fun g ↦
      reflOp (realFourierLp g) = conjOp (realFourierLp g)
    refine DenseRange.induction_on (p := P)
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top) f
      (isClosed_eq (reflOp.continuous.comp realFourierLp.continuous)
        (conjOp.continuous.comp realFourierLp.continuous))
      fun φ ↦ ?_
    have hφ_toLp : φ.toLp 2 = (φ.memLp 2 volume).toLp (φ : ℝ → ℝ) :=
      MeasureTheory.Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
    have hfour_ae : (realFourierLp (φ.toLp 2) : ℝ → ℂ) =ᵐ[volume] paperFourierReal φ := by
      rw [realFourierLp_def, hφ_toLp]
      exact ae_eq_paperFourierLp_realToComplexLp_of_integrable φ.integrable (φ.memLp 2 volume)
    apply MeasureTheory.Lp.ext
    have hqmp : QuasiMeasurePreserving (fun p : ℝ ↦ (-1 : ℝ) • p) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
    filter_upwards [
      MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
        (realFourierLp (φ.toLp 2)),
      hqmp.ae_eq_comp hfour_ae,
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (realFourierLp (φ.toLp 2)),
      hfour_ae] with p hp1 hp2 hp3 hp4
    change reflOp (realFourierLp (φ.toLp 2)) p = conjOp (realFourierLp (φ.toLp 2)) p
    rw [hrefl_apply]
    dsimp only [dil, conjOp]
    dsimp only [Function.comp_apply] at hp2
    rw [hp1, hp2, hp3, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hp4]
    simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_smul,
      paperFourierReal_eq_inv_sqrt_two_pi_mul_integral, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
    congr 1
    have hint_φ : Integrable (fun x : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) *
        ((φ x : ℝ) : ℂ)) volume := by
      have h1 : Integrable (fun x : ℝ ↦ ((φ x : ℝ) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp φ.integrable
      refine h1.norm.mono' ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ))).aestronglyMeasurable.mul
          h1.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      simp [Complex.norm_exp]
    rw [← Complex.conjCLE_apply, ← ContinuousLinearEquiv.coe_coe,
      ← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_φ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [ContinuousLinearEquiv.coe_coe, ← Complex.exp_conj,
      Complex.conj_I, Complex.conj_ofReal]
  have hae_eq : (reflOp (realFourierLp f) : ℝ → ℂ) =ᵐ[volume] conjOp (realFourierLp f) := by
    rw [heq]
  filter_upwards [
    MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (realFourierLp f),
    Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (realFourierLp f),
    hae_eq] with p hp1 hp2 hp3
  have h1 : reflOp (realFourierLp f) p = realFourierLp f (-p) := by
    rw [hrefl_apply]
    dsimp only [dil]
    rw [hp1]
    simp
  have h2 : conjOp (realFourierLp f) p = starRingEnd ℂ (realFourierLp f p) := by
    dsimp only [conjOp]
    rw [hp2, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
  exact h1.symm.trans (hp3.trans h2)

/-- Spatial nonlocal convolution-reaction operator on `L²(ℝ; ℝ)` mapping `w` to
`x ↦ ∫ y : ℝ, kernelVal G (x - y) * F (w y) y`. -/
def nonlocalReactionLp (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  (convolution_memLp_two (integrable_kernelVal G)
    (MeasureTheory.Lp.memLp (reactionSuperpositionLp hF w))).toLp
    (fun x ↦ ∫ y : ℝ, kernelVal G (x - y) * reactionSuperpositionLp hF w y)

/-- Pointwise a.e. formula for `nonlocalReactionLp G hF w` in terms of `F (w y) y`. -/
theorem coeFn_nonlocalReactionLp_ae (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    (nonlocalReactionLp G hF w : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ ∫ y : ℝ, kernelVal G (x - y) * F (w y) y := by
  unfold nonlocalReactionLp
  filter_upwards [(convolution_memLp_two (integrable_kernelVal G)
    (MeasureTheory.Lp.memLp (reactionSuperpositionLp hF w))).coeFn_toLp] with x hx
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_reactionSuperpositionLp hF w] with y hy
  rw [hy]

/-- Fourier convolution product law for `nonlocalReactionLp`:
`realFourierLp (nonlocalReactionLp G hF w) p = √(2π) * paperFourierReal (kernelVal G) p *
  realFourierLp (reactionSuperpositionLp hF w) p` almost everywhere on `ℝ`. -/
theorem realFourierLp_nonlocalReactionLp_ae (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (nonlocalReactionLp G hF w) p =
        (Real.sqrt (2 * Real.pi) : ℂ) * paperFourierReal (kernelVal G) p *
          realFourierLp (reactionSuperpositionLp hF w) p := by
  have hfv := MeasureTheory.Lp.memLp (reactionSuperpositionLp hF w)
  have htoLp : hfv.toLp (reactionSuperpositionLp hF w) = reactionSuperpositionLp hF w :=
    MeasureTheory.Lp.ext hfv.coeFn_toLp
  have hconv := paperFourierLp_convolution_ae (integrable_kernelVal G) hfv
  filter_upwards [hconv] with p hp
  rw [realFourierLp_def, realFourierLp_def]
  unfold nonlocalReactionLp
  rwa [htoLp] at hp

/-- Spatial `L²(ℝ)` linear growth bound for `nonlocalReactionLp`:
`‖nonlocalReactionLp G hF w‖ ≤ (∫ x, |kernelVal G x|) * (k * ‖w‖ + ‖h‖_{L²})`. -/
theorem norm_nonlocalReactionLp_le (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ‖nonlocalReactionLp G hF w‖ ≤
      (∫ x : ℝ, |kernelVal G x|) * (k * ‖w‖ + ‖hF.h_memLp.toLp h‖) := by
  have hfv := MeasureTheory.Lp.memLp (reactionSuperpositionLp hF w)
  have htoLp : hfv.toLp (reactionSuperpositionLp hF w) = reactionSuperpositionLp hF w :=
    MeasureTheory.Lp.ext hfv.coeFn_toLp
  calc ‖nonlocalReactionLp G hF w‖
      ≤ (∫ x : ℝ, ‖kernelVal G x‖) * ‖hfv.toLp _‖ :=
        norm_convolution_toLp_le (integrable_kernelVal G) hfv
    _ = (∫ x : ℝ, |kernelVal G x|) * ‖reactionSuperpositionLp hF w‖ := by
        rw [htoLp]; rfl
    _ ≤ (∫ x : ℝ, |kernelVal G x|) * (k * ‖w‖ + ‖hF.h_memLp.toLp h‖) :=
        mul_le_mul_of_nonneg_left (norm_reactionSuperposition_le hF w)
          (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Spatial `L²(ℝ)` Lipschitz bound for `nonlocalReactionLp`:
`‖nonlocalReactionLp G hF w₁ - nonlocalReactionLp G hF w₂‖ ≤
  (∫ x, |kernelVal G x|) * l * ‖w₁ - w₂‖`. -/
theorem norm_nonlocalReactionLp_sub_le (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (w₁ w₂ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ‖nonlocalReactionLp G hF w₁ - nonlocalReactionLp G hF w₂‖ ≤
      (∫ x : ℝ, |kernelVal G x|) * l * ‖w₁ - w₂‖ := by
  let f₁ := reactionSuperpositionLp hF w₁
  let f₂ := reactionSuperpositionLp hF w₂
  let C : ℝ := ∫ x : ℝ, |kernelVal G x|
  have hC_nn : 0 ≤ C := integral_nonneg fun x ↦ abs_nonneg _
  have hfour_sub :
      ‖nonlocalReactionLp G hF w₁ - nonlocalReactionLp G hF w₂‖ ^ 2 ≤
        C ^ 2 * ‖f₁ - f₂‖ ^ 2 := by
    rw [← norm_realFourierLp (nonlocalReactionLp G hF w₁ - nonlocalReactionLp G hF w₂),
      ← norm_realFourierLp (f₁ - f₂), map_sub, map_sub,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
    refine integral_mono_ae
      (MeasureTheory.Lp.memLp _).norm.integrable_sq
      ((MeasureTheory.Lp.memLp _).norm.integrable_sq.const_mul (C ^ 2)) ?_
    filter_upwards [
      MeasureTheory.Lp.coeFn_sub (realFourierLp (nonlocalReactionLp G hF w₁))
        (realFourierLp (nonlocalReactionLp G hF w₂)),
      realFourierLp_nonlocalReactionLp_ae G hF w₁,
      realFourierLp_nonlocalReactionLp_ae G hF w₂,
      MeasureTheory.Lp.coeFn_sub (realFourierLp f₁) (realFourierLp f₂)] with p hp1 hp2 hp3 hp4
    change ‖(realFourierLp (nonlocalReactionLp G hF w₁) -
        realFourierLp (nonlocalReactionLp G hF w₂)) p‖ ^ 2 ≤
      C ^ 2 * ‖(realFourierLp f₁ - realFourierLp f₂) p‖ ^ 2
    rw [hp1, Pi.sub_apply, hp2, hp3, ← mul_sub]
    have hfp : realFourierLp f₁ p - realFourierLp f₂ p =
        (realFourierLp f₁ - realFourierLp f₂) p := by
      rw [hp4, Pi.sub_apply]
    rw [hfp, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hGp : Real.sqrt (2 * Real.pi) * ‖paperFourierReal (kernelVal G) p‖ ≤ C := by
      have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      calc Real.sqrt (2 * Real.pi) * ‖paperFourierReal (kernelVal G) p‖
          ≤ Real.sqrt (2 * Real.pi) * ((Real.sqrt (2 * Real.pi))⁻¹ * C) := by
            gcongr; exact norm_paperFourierReal_le (kernelVal G) p
        _ = C := by rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    have hprod_le : (Real.sqrt (2 * Real.pi) * ‖paperFourierReal (kernelVal G) p‖) *
        ‖(realFourierLp f₁ - realFourierLp f₂) p‖ ≤
        C * ‖(realFourierLp f₁ - realFourierLp f₂) p‖ :=
      mul_le_mul_of_nonneg_right hGp (norm_nonneg _)
    calc ((Real.sqrt (2 * Real.pi) * ‖paperFourierReal (kernelVal G) p‖) *
            ‖(realFourierLp f₁ - realFourierLp f₂) p‖) ^ 2
        ≤ (C * ‖(realFourierLp f₁ - realFourierLp f₂) p‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hprod_le 2
      _ = C ^ 2 * ‖(realFourierLp f₁ - realFourierLp f₂) p‖ ^ 2 := mul_pow _ _ 2
  have h1 : ‖nonlocalReactionLp G hF w₁ - nonlocalReactionLp G hF w₂‖ ≤ C * ‖f₁ - f₂‖ := by
    have hnn : 0 ≤ C * ‖f₁ - f₂‖ := mul_nonneg hC_nn (norm_nonneg _)
    nlinarith [norm_nonneg (nonlocalReactionLp G hF w₁ - nonlocalReactionLp G hF w₂),
      mul_pow C ‖f₁ - f₂‖ 2]
  calc ‖nonlocalReactionLp G hF w₁ - nonlocalReactionLp G hF w₂‖
      ≤ C * ‖f₁ - f₂‖ := h1
    _ ≤ C * (l * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left (norm_reactionSuperposition_sub_le hF w₁ w₂) hC_nn
    _ = C * l * ‖w₁ - w₂‖ := (mul_assoc _ _ _).symm

/-- Continuity of `nonlocalReactionLp G hF` on `L²(ℝ; ℝ)`. -/
theorem continuous_nonlocalReactionLp (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h) :
    Continuous (nonlocalReactionLp G hF) := by
  let Lc : ℝ≥0 := ⟨(∫ x : ℝ, |kernelVal G x|) * l,
    mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hF.l_pos.le⟩
  refine (LipschitzWith.of_dist_le_mul (K := Lc) fun w₁ w₂ ↦ ?_).continuous
  change dist (nonlocalReactionLp G hF w₁) (nonlocalReactionLp G hF w₂) ≤
    ((∫ x : ℝ, |kernelVal G x|) * l) * dist w₁ w₂
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_nonlocalReactionLp_sub_le G hF w₁ w₂

/-- Bochner `L²((0, T]; L²(ℝ))` membership of `t ↦ nonlocalReactionLp G hF (U t)`. -/
theorem memLp_nonlocalReactionBochner (T : ℝ) (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (U : BochnerTimeL2 T) :
    MemLp (fun t : ℝ ↦ nonlocalReactionLp G hF (U t)) 2 (timeMeasure T) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ nonlocalReactionLp G hF (U t))
      (timeMeasure T) :=
    (continuous_nonlocalReactionLp G hF).comp_aestronglyMeasurable
      (MeasureTheory.Lp.aestronglyMeasurable U)
  let C : ℝ := ∫ x : ℝ, |kernelVal G x|
  have hdom : MemLp (fun t : ℝ ↦ C * (k * ‖U t‖ + ‖hF.h_memLp.toLp h‖)) 2 (timeMeasure T) := by
    have hU : MemLp (fun t : ℝ ↦ k * ‖U t‖) 2 (timeMeasure T) :=
      (MeasureTheory.Lp.memLp U).norm.const_mul k
    have hconst : MemLp (fun _ : ℝ ↦ ‖hF.h_memLp.toLp h‖) 2 (timeMeasure T) :=
      memLp_const ‖hF.h_memLp.toLp h‖
    exact (hU.add hconst).const_mul C
  exact hdom.mono' hmeas (.of_forall fun t ↦ norm_nonlocalReactionLp_le G hF (U t))

/-- Bochner `L²((0, T]; L²(ℝ))` lift of `nonlocalReactionLp G hF`. -/
def nonlocalReactionBochner (T : ℝ) (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (U : BochnerTimeL2 T) : BochnerTimeL2 T :=
  (memLp_nonlocalReactionBochner T G hF U).toLp (fun t ↦ nonlocalReactionLp G hF (U t))

/-- Slice formula for `nonlocalReactionBochner`: for a.e. `t ∈ (0, T]`,
`nonlocalReactionBochner T G hF U t = nonlocalReactionLp G hF (U t)`. -/
theorem coeFn_nonlocalReactionBochner_ae (T : ℝ) (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (U : BochnerTimeL2 T) :
    (nonlocalReactionBochner T G hF U : ℝ → MeasureTheory.Lp ℝ 2 volume) =ᵐ[timeMeasure T]
      fun t ↦ nonlocalReactionLp G hF (U t) :=
  (memLp_nonlocalReactionBochner T G hF U).coeFn_toLp

/-- Space-time nonlocal convolution-reaction operator on `ParabolicW142 T` (`\label{h}`),
representing `(x, t) ↦ ∫ y : ℝ, G(x - y) * F(v(y, t), y)`. -/
def nonlocalReactionSpaceTime (T : ℝ) (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (v : ParabolicW142 T) : MeasureTheory.Lp ℝ 2 (spaceTimeMeasure T) :=
  bochnerSpaceTimeEquiv T
    (nonlocalReactionBochner T G hF ((bochnerSpaceTimeEquiv T).symm v.val))

/-- Time-slice representation of `nonlocalReactionSpaceTime`:
`(bochnerSpaceTimeEquiv T).symm (nonlocalReactionSpaceTime T G hF v)` equals
`nonlocalReactionBochner T G hF ((bochnerSpaceTimeEquiv T).symm v.val)`. -/
@[simp]
theorem symm_nonlocalReactionSpaceTime (T : ℝ) (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (v : ParabolicW142 T) :
    (bochnerSpaceTimeEquiv T).symm (nonlocalReactionSpaceTime T G hF v) =
      nonlocalReactionBochner T G hF ((bochnerSpaceTimeEquiv T).symm v.val) :=
  (bochnerSpaceTimeEquiv T).symm_apply_apply _

/-- Almost-everywhere space-time integral representation of `nonlocalReactionSpaceTime` matching
the integral term `∫_{-∞}^∞ G(x - y) F(v(y, t), y) dy` in equation `\label{h}`: for a.e.
`t ∈ (0, T]` and a.e. `x ∈ ℝ`,
`nonlocalReactionSpaceTime T G hF v (x, t) = ∫ y : ℝ, kernelVal G (x - y) * F (v.val (y, t)) y`. -/
theorem ae_slice_nonlocalReactionSpaceTime (T : ℝ) (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (v : ParabolicW142 T) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure ℝ),
      nonlocalReactionSpaceTime T G hF v (x, t) =
        ∫ y : ℝ, kernelVal G (x - y) * F (v.val (y, t)) y := by
  let U := (bochnerSpaceTimeEquiv T).symm v.val
  filter_upwards [ae_slice_bochnerSpaceTimeEquiv T (nonlocalReactionBochner T G hF U),
    coeFn_nonlocalReactionBochner_ae T G hF U,
    ae_eq_bochnerSpaceTimeEquiv_symm T v.val] with t ht1 ht2 htU
  filter_upwards [ht1, coeFn_nonlocalReactionLp_ae G hF (U t)] with x hx1 hx2
  change bochnerSpaceTimeEquiv T (nonlocalReactionBochner T G hF U) (x, t) = _
  rw [hx1, ht2, hx2]
  refine integral_congr_ae ?_
  filter_upwards [htU] with y hy
  rw [hy]

end Papers.arxiv_2503_06811
