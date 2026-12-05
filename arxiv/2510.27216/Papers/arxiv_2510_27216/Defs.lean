module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Zhao, Xiao Wen, "Topological and
   Metric Pressure for Singular Flows", arXiv:2510.27216, https://arxiv.org/abs/2510.27216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import PaperLib.Dynamics.Ergodic.GroupSystem
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Flow, Reparametrization, and Classical Pressure Definitions

This module introduces the general flow, reparametrization, orbital integral, and
classical/reparametrized Bowen-ball pressure definitions for the formalization of
Meijie Zhao and Xiao Wen, *Topological and Metric Pressure for Singular Flows*
(`arXiv:2510.27216`). Rescaled Bowen balls and singular-flow pressure definitions live in
`Papers.arxiv_2510_27216.RescaledDefs`.

## Main declarations

- `Papers.arxiv_2510_27216.tendsto_nhdsWithin_Ioi_zero_of_antitoneOn`,
  `Papers.arxiv_2510_27216.tendsto_nhdsWithin_Ioo_zero_one_of_antitoneOn`
- `Papers.arxiv_2510_27216.IsRep`, `Papers.arxiv_2510_27216.IsRep.shift`,
  `Papers.arxiv_2510_27216.IsRep.exists_inv`
- `Papers.arxiv_2510_27216.abs_integral_comp_flow_le`,
  `Papers.arxiv_2510_27216.isErgodicSemiflow_of_isFamilyErgodic`
- `Papers.arxiv_2510_27216.upperPressureAt`, `Papers.arxiv_2510_27216.lowerPressureAt`,
  `Papers.arxiv_2510_27216.upperPressureLim`, `Papers.arxiv_2510_27216.lowerPressureLim`,
  `Papers.arxiv_2510_27216.metricCoverFamily`
- `Papers.arxiv_2510_27216.classicalBowenBall`, `Papers.arxiv_2510_27216.reparamBowenBall`,
  `Papers.arxiv_2510_27216.reparamVar`, `Papers.arxiv_2510_27216.HasBoundedVariation`,
  `Papers.arxiv_2510_27216.classicalMetricSumInf`,
  `Papers.arxiv_2510_27216.reparamMetricSumInf`

## Source correspondence

Corresponds to definitions in `main.tex` (`arXiv:2510.27216`),
Section 1 (lines 119–144) and Appendix A (lines 1518–1533).

## Formalization Notes

None in this definitions module.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_27216

/-! ### Antitone limits in `EReal` as a parameter tends to `0⁺` -/

section AntitoneLimits

/-- An antitone function `g : ℝ → EReal` on `(0, ∞)` converges as `ε → 0⁺` to its supremum
`⨆ ε ∈ Ioi (0 : ℝ), g ε`. -/
theorem tendsto_nhdsWithin_Ioi_zero_of_antitoneOn {g : ℝ → EReal}
    (hanti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → g b ≤ g a) :
    Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (⨆ ε ∈ Ioi (0 : ℝ), g ε)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_iSup_iff.1 ha with ⟨ε₀, hε₀⟩
    rcases lt_iSup_iff.1 hε₀ with ⟨hε₀pos, hlt₀⟩
    filter_upwards [Ioo_mem_nhdsGT hε₀pos] with ε hε
    exact hlt₀.trans_le (hanti hε.1 hε.2.le)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (le_biSup g hε).trans_lt hb

/-- An antitone function `g : ℝ → EReal` on `(0, 1)` converges as `δ → 0⁺` to its supremum
`⨆ δ ∈ Ioo (0 : ℝ) 1, g δ`. -/
theorem tendsto_nhdsWithin_Ioo_zero_one_of_antitoneOn {g : ℝ → EReal}
    (hanti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < 1 → g b ≤ g a) :
    Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (⨆ δ ∈ Ioo (0 : ℝ) 1, g δ)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_iSup_iff.1 ha with ⟨δ₀, hδ₀⟩
    rcases lt_iSup_iff.1 hδ₀ with ⟨hδ₀mem, hlt₀⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₀mem.1] with δ hδ
    exact hlt₀.trans_le (hanti hδ.1 hδ.2.le hδ₀mem.2)
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    exact (le_biSup g hδ).trans_lt hb

end AntitoneLimits

/-! ### Reparametrization functions -/

section Reparametrization

/-- A function `α : ℝ → ℝ` is a *reparametrization function* on a set `J ⊆ ℝ` if it is continuous
and strictly increasing on `J` and satisfies `α 0 = 0`. -/
def IsRep (J : Set ℝ) (α : ℝ → ℝ) : Prop :=
  ContinuousOn α J ∧ StrictMonoOn α J ∧ α 0 = 0

/-- Definitional expansion of `IsRep`. -/
lemma isRep_def (J : Set ℝ) (α : ℝ → ℝ) :
    IsRep J α = (ContinuousOn α J ∧ StrictMonoOn α J ∧ α 0 = 0) := by rfl

/-- Characterization of `IsRep`. -/
@[simp]
lemma isRep_iff {J : Set ℝ} {α : ℝ → ℝ} :
    IsRep J α ↔ ContinuousOn α J ∧ StrictMonoOn α J ∧ α 0 = 0 := by rfl

/-- The identity map is a reparametrization on every subset of `ℝ`. -/
lemma isRep_id (J : Set ℝ) : IsRep J id :=
  ⟨continuousOn_id, strictMonoOn_id, rfl⟩

/-- Restriction of a reparametrization to a subset. -/
lemma IsRep.mono {J₁ J₂ : Set ℝ} {α : ℝ → ℝ} (h : IsRep J₂ α) (hsub : J₁ ⊆ J₂) :
    IsRep J₁ α :=
  ⟨h.1.mono hsub, h.2.1.mono hsub, h.2.2⟩

/-- A reparametrization on `Icc 0 t` is nonnegative on `Icc 0 t`. -/
lemma IsRep.nonneg {t : ℝ} {α : ℝ → ℝ} (h : IsRep (Icc 0 t) α) {s : ℝ}
    (hs : s ∈ Icc 0 t) : 0 ≤ α s := by
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, hs.1.trans hs.2⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · simp [h.2.2]
  · exact (h.2.2 ▸ h.2.1 h0 hs hpos).le

/-- A reparametrization on `J` is monotone on `J`. -/
lemma IsRep.monotoneOn {J : Set ℝ} {α : ℝ → ℝ} (h : IsRep J α) : MonotoneOn α J :=
  h.2.1.monotoneOn

/-- Shifting a reparametrization `α ∈ Rep([0, t])` by `a ∈ [0, t]` produces a reparametrization
`u ↦ α (u + a) - α a` on `[0, t - a]`. -/
theorem IsRep.shift {t a : ℝ} {α : ℝ → ℝ} (h : IsRep (Icc 0 t) α)
    (ha : a ∈ Icc 0 t) : IsRep (Icc 0 (t - a)) (fun u ↦ α (u + a) - α a) := by
  have hmaps : MapsTo (fun u : ℝ ↦ u + a) (Icc 0 (t - a)) (Icc 0 t) := fun u hu ↦
    ⟨by linarith [hu.1, ha.1], by linarith [hu.2]⟩
  refine ⟨?_, ?_, by simp⟩
  · exact (h.1.comp (continuous_id.add continuous_const).continuousOn hmaps).sub
      continuousOn_const
  · intro u₁ hu₁ u₂ hu₂ hlt
    have hlt' : u₁ + a < u₂ + a := by linarith
    have hα := h.2.1 (hmaps hu₁) (hmaps hu₂) hlt'
    linarith

/-- Every reparametrization `α ∈ Rep([0, t])` (`0 ≤ t`) admits a continuous strictly increasing
inverse `β ∈ Rep([0, α t])` satisfying `α (β u) = u` on `[0, α t]` and `β (α s) = s` on
`[0, t]`. -/
theorem IsRep.exists_inv {t : ℝ} (ht : 0 ≤ t) {α : ℝ → ℝ} (h : IsRep (Icc 0 t) α) :
    ∃ β : ℝ → ℝ, IsRep (Icc 0 (α t)) β ∧
      (∀ u ∈ Icc 0 (α t), β u ∈ Icc 0 t ∧ α (β u) = u) ∧
      (∀ s ∈ Icc 0 t, β (α s) = s) := by
  classical
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hsurj : Icc 0 (α t) ⊆ α '' Icc 0 t := by
    have hivt := intermediate_value_Icc ht h.1
    rwa [h.2.2] at hivt
  have hinj : InjOn α (Icc 0 t) := h.2.1.injOn
  let β : ℝ → ℝ := Function.invFunOn α (Icc 0 t)
  have hβ_mem : ∀ u ∈ Icc 0 (α t), β u ∈ Icc 0 t ∧ α (β u) = u := by
    intro u hu
    have hu' : u ∈ α '' Icc 0 t := hsurj hu
    exact ⟨Function.invFunOn_mem hu', Function.invFunOn_eq hu'⟩
  have hβ_left : ∀ s ∈ Icc 0 t, β (α s) = s := by
    intro s hs
    have hmem : α s ∈ Icc 0 (α t) := ⟨h.nonneg hs, h.monotoneOn hs ⟨ht, le_rfl⟩ hs.2⟩
    exact hinj (hβ_mem _ hmem).1 hs (hβ_mem _ hmem).2
  have hβ_zero : β 0 = 0 := by
    simpa [h.2.2] using hβ_left 0 h0t
  have hβ_mono : StrictMonoOn β (Icc 0 (α t)) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    by_contra hle
    push Not at hle
    have h1 := hβ_mem u₁ hu₁
    have h2 := hβ_mem u₂ hu₂
    have hαle : α (β u₂) ≤ α (β u₁) := h.monotoneOn h2.1 h1.1 hle
    rw [h1.2, h2.2] at hαle
    linarith
  have hβ_cont : ContinuousOn β (Icc 0 (α t)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : Icc 0 t → Icc 0 (α t) := fun s ↦
      ⟨α s.1, ⟨h.nonneg s.2, h.monotoneOn s.2 ⟨ht, le_rfl⟩ s.2.2⟩⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 h.1) _
    have hf_bij : Function.Bijective f := by
      refine ⟨fun s₁ s₂ hs ↦ Subtype.ext (hinj s₁.2 s₂.2 (congrArg Subtype.val hs)), ?_⟩
      intro u
      exact ⟨⟨β u.1, (hβ_mem u.1 u.2).1⟩, Subtype.ext (hβ_mem u.1 u.2).2⟩
    have : CompactSpace (Icc (0 : ℝ) t) := isCompact_iff_compactSpace.1 isCompact_Icc
    let e : Icc 0 t ≃ₜ Icc 0 (α t) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
    have hval : (fun u : Icc 0 (α t) ↦ β u.1) = fun u ↦ (e.symm u).1 := by
      funext u
      have hu : f (e.symm u) = u := e.apply_symm_apply u
      have hαeq : α (e.symm u).1 = u.1 := congrArg Subtype.val hu
      exact hinj (hβ_mem u.1 u.2).1 (e.symm u).2 ((hβ_mem u.1 u.2).2.trans hαeq.symm)
    change Continuous (fun u : Icc 0 (α t) ↦ β u.1)
    rw [hval]
    exact continuous_subtype_val.comp e.symm.continuous
  exact ⟨β, ⟨hβ_cont, hβ_mono, hβ_zero⟩, hβ_mem, hβ_left⟩

end Reparametrization

/-! ### Orbital integral helpers for continuous flows -/

section OrbitalIntegralHelpers

variable {M : Type*} [TopologicalSpace M]

/-- Continuity of `s ↦ f (ϕ s x)` for a continuous flow `ϕ` and `f : C(M, ℝ)`. -/
lemma continuous_comp_flow (ϕ : Flow ℝ M) (f : C(M, ℝ)) (x : M) :
    Continuous (fun s : ℝ ↦ f (ϕ s x)) :=
  f.continuous.comp (ϕ.continuous continuous_id continuous_const)

/-- Interval integrability of `s ↦ f (ϕ s x)` on any interval `[a, b]`. -/
lemma intervalIntegrable_comp_flow (ϕ : Flow ℝ M) (f : C(M, ℝ)) (x : M) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ f (ϕ s x)) volume a b :=
  (continuous_comp_flow ϕ f x).intervalIntegrable a b

/-- Bound on the orbital integral `|∫ s in a..b, f (ϕ s x)| ≤ ‖f‖ * |b - a|` on a compact space. -/
theorem abs_integral_comp_flow_le [CompactSpace M] (ϕ : Flow ℝ M) (f : C(M, ℝ))
    (x : M) (a b : ℝ) :
    |∫ s in a..b, f (ϕ s x)| ≤ ‖f‖ * |b - a| := by
  have hnorm : ∀ s ∈ uIoc a b, ‖f (ϕ s x)‖ ≤ ‖f‖ := fun s _ ↦
    ContinuousMap.norm_coe_le_norm f (ϕ s x)
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const hnorm

/-- Difference of orbital integrals over `[0, t₁]` and `[0, t₂]` is bounded by `‖f‖ * |t₂ - t₁|`. -/
theorem abs_integral_comp_flow_sub_le [CompactSpace M] (ϕ : Flow ℝ M) (f : C(M, ℝ))
    (x : M) (t₁ t₂ : ℝ) :
    |(∫ s in (0 : ℝ)..t₂, f (ϕ s x)) - (∫ s in (0 : ℝ)..t₁, f (ϕ s x))| ≤
      ‖f‖ * |t₂ - t₁| := by
  have hsub : (∫ s in (0 : ℝ)..t₂, f (ϕ s x)) - (∫ s in (0 : ℝ)..t₁, f (ϕ s x)) =
      ∫ s in t₁..t₂, f (ϕ s x) := by
    rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_comp_flow ϕ f x 0 t₁) (intervalIntegrable_comp_flow ϕ f x t₁ t₂)]
  rw [hsub]
  exact abs_integral_comp_flow_le ϕ f x t₁ t₂

/-- Bridge from `MeasureTheory.IsFamilyErgodic` to `MeasureTheory.IsErgodicSemiflow` for a flow. -/
theorem isErgodicSemiflow_of_isFamilyErgodic [MeasurableSpace M] {ϕ : Flow ℝ M} {μ : Measure M}
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) :
    IsErgodicSemiflow (fun t : ℝ ↦ ϕ t) μ := by
  rw [isErgodicSemiflow_iff]
  intro A hA hinv
  have hinv_all : ∀ t : ℝ, ϕ t ⁻¹' A =ᵐ[μ] A := by
    intro t
    by_cases ht : 0 ≤ t
    · rw [hinv t ht]
    · have hnt : 0 ≤ -t := by linarith
      have heq : ϕ t ⁻¹' A = A := by
        ext x
        have hx := Set.ext_iff.1 (hinv (-t) hnt) (ϕ t x)
        simpa [← ϕ.map_add, add_neg_cancel, ϕ.map_zero_apply] using hx.symm
      rw [heq]
  exact (isFamilyErgodic_iff.1 hErg).2 A hA hinv_all

end OrbitalIntegralHelpers

/-! ### Generic Pressure Limit Definitions -/

section PressureLimits

/-- Upper growth rate `limsup_{t → ∞} (1/t) log N(t, ε)` in `EReal`. -/
def upperPressureAt (N : ℝ → ℝ → ℝ) (ε : ℝ) : EReal :=
  limsup (fun t : ℝ ↦ (((1 / t) * Real.log (N t ε) : ℝ) : EReal)) atTop

/-- Definitional expansion of `upperPressureAt`. -/
lemma upperPressureAt_def (N : ℝ → ℝ → ℝ) (ε : ℝ) :
    upperPressureAt N ε =
      limsup (fun t : ℝ ↦ (((1 / t) * Real.log (N t ε) : ℝ) : EReal)) atTop := by rfl

/-- Lower growth rate `liminf_{t → ∞} (1/t) log N(t, ε)` in `EReal`. -/
def lowerPressureAt (N : ℝ → ℝ → ℝ) (ε : ℝ) : EReal :=
  liminf (fun t : ℝ ↦ (((1 / t) * Real.log (N t ε) : ℝ) : EReal)) atTop

/-- Definitional expansion of `lowerPressureAt`. -/
lemma lowerPressureAt_def (N : ℝ → ℝ → ℝ) (ε : ℝ) :
    lowerPressureAt N ε =
      liminf (fun t : ℝ ↦ (((1 / t) * Real.log (N t ε) : ℝ) : EReal)) atTop := by rfl

/-- Scale-zero limit `⨆ ε > 0, upperPressureAt N ε` (equals `lim_{ε → 0⁺}` when antitone). -/
def upperPressureLim (N : ℝ → ℝ → ℝ) : EReal :=
  ⨆ ε ∈ Ioi (0 : ℝ), upperPressureAt N ε

/-- Definitional expansion of `upperPressureLim`. -/
lemma upperPressureLim_def (N : ℝ → ℝ → ℝ) :
    upperPressureLim N = ⨆ ε ∈ Ioi (0 : ℝ), upperPressureAt N ε := by rfl

/-- Scale-zero limit `⨆ ε > 0, lowerPressureAt N ε` (equals `lim_{ε → 0⁺}` when antitone). -/
def lowerPressureLim (N : ℝ → ℝ → ℝ) : EReal :=
  ⨆ ε ∈ Ioi (0 : ℝ), lowerPressureAt N ε

/-- Definitional expansion of `lowerPressureLim`. -/
lemma lowerPressureLim_def (N : ℝ → ℝ → ℝ) :
    lowerPressureLim N = ⨆ ε ∈ Ioi (0 : ℝ), lowerPressureAt N ε := by rfl

/-- Lower pressure limit is always at most upper pressure limit. -/
theorem lowerPressureLim_le_upperPressureLim (N : ℝ → ℝ → ℝ) :
    lowerPressureLim N ≤ upperPressureLim N := by
  rw [lowerPressureLim_def, upperPressureLim_def]
  exact iSup₂_mono fun ε _ ↦ liminf_le_limsup

/-- Generic `μ`-measure-`> 1 - δ` finite covering family for an arbitrary ball family `B`. -/
def metricCoverFamily {M : Type*} [MeasurableSpace M] (B : M → ℝ → ℝ → Set M) (μ : Measure M)
    (δ t ε : ℝ) : Set (Finset M) :=
  {F : Finset M | ENNReal.ofReal (1 - δ) < μ (⋃ x ∈ F, B x t ε)}

/-- Definitional expansion of `metricCoverFamily`. -/
lemma metricCoverFamily_def {M : Type*} [MeasurableSpace M] (B : M → ℝ → ℝ → Set M)
    (μ : Measure M) (δ t ε : ℝ) :
    metricCoverFamily B μ δ t ε =
      {F : Finset M | ENNReal.ofReal (1 - δ) < μ (⋃ x ∈ F, B x t ε)} := by rfl

/-- Membership characterization for `metricCoverFamily`. -/
@[simp]
lemma mem_metricCoverFamily_iff {M : Type*} [MeasurableSpace M] {B : M → ℝ → ℝ → Set M}
    {μ : Measure M} {δ t ε : ℝ} {F : Finset M} :
    F ∈ metricCoverFamily B μ δ t ε ↔
      ENNReal.ofReal (1 - δ) < μ (⋃ x ∈ F, B x t ε) := by rfl

end PressureLimits

/-! ### Classical and Reparametrized Bowen Balls and Metric Pressure (Section 1 & Appendix A) -/

section ClassicalAndReparam

variable {M : Type*} [MetricSpace M]

/-- The classical `(t, ε)`-Bowen ball centered at `x` for a continuous flow `ϕ`:
`B(x, t, ε) = {y ∈ M | ∀ s ∈ [0, t], d(ϕ_s x, ϕ_s y) < ε}`. -/
def classicalBowenBall (ϕ : Flow ℝ M) (x : M) (t ε : ℝ) : Set M :=
  {y : M | ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) < ε}

/-- Definitional expansion of `classicalBowenBall`. -/
lemma classicalBowenBall_def (ϕ : Flow ℝ M) (x : M) (t ε : ℝ) :
    classicalBowenBall ϕ x t ε = {y : M | ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) < ε} := by rfl

/-- Membership characterization for `classicalBowenBall`. -/
@[simp]
lemma mem_classicalBowenBall_iff {ϕ : Flow ℝ M} {x y : M} {t ε : ℝ} :
    y ∈ classicalBowenBall ϕ x t ε ↔ ∀ s ∈ Icc 0 t, dist (ϕ s x) (ϕ s y) < ε := by rfl

/-- The center `x` belongs to `classicalBowenBall ϕ x t ε` whenever `0 < ε`. -/
lemma self_mem_classicalBowenBall (ϕ : Flow ℝ M) (x : M) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    x ∈ classicalBowenBall ϕ x t ε := by
  intro s _
  simpa [dist_self] using hε

/-- Monotonicity of `classicalBowenBall` in the radius `ε`. -/
lemma classicalBowenBall_mono_eps (ϕ : Flow ℝ M) (x : M) (t : ℝ) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    classicalBowenBall ϕ x t ε₁ ⊆ classicalBowenBall ϕ x t ε₂ :=
  fun _ hy s hs ↦ (hy s hs).trans_le h

/-- Antitonicity of `classicalBowenBall` in the time horizon `t`. -/
lemma classicalBowenBall_anti_time (ϕ : Flow ℝ M) (x : M) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (ε : ℝ) :
    classicalBowenBall ϕ x t₂ ε ⊆ classicalBowenBall ϕ x t₁ ε :=
  fun _ hy s hs ↦ hy s ⟨hs.1, hs.2.trans h⟩

/-- Every classical Bowen ball `B(x, t, ε)` is open. -/
theorem isOpen_classicalBowenBall (ϕ : Flow ℝ M) (x : M) (t ε : ℝ) :
    IsOpen (classicalBowenBall ϕ x t ε) := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  have hcont : Continuous (fun p : ℝ × M ↦ dist (ϕ p.1 x) (ϕ p.1 p.2)) :=
    (ϕ.continuous continuous_fst continuous_const).dist
      (ϕ.continuous continuous_fst continuous_snd)
  have hopen : IsOpen {p : ℝ × M | dist (ϕ p.1 x) (ϕ p.1 p.2) < ε} :=
    isOpen_lt hcont continuous_const
  have htube : Icc 0 t ×ˢ {y} ⊆ {p : ℝ × M | dist (ϕ p.1 x) (ϕ p.1 p.2) < ε} := by
    rintro ⟨s, z⟩ ⟨hs, rfl⟩
    exact hy s hs
  obtain ⟨U, V, _, hV, hIU, hyV, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen htube
  refine ⟨V, fun z hz s hs ↦ ?_, hV, hyV rfl⟩
  exact hUV (Set.mk_mem_prod (hIU hs) hz)

/-- The reparametrized Bowen ball `B̃(x, t, ε)` centered at `x` (Appendix A):
`{y ∈ M | ∃ α ∈ Rep([0, t]), ∀ s ∈ [0, t], d(ϕ_{α(s)} x, ϕ_s y) < ε}`. -/
def reparamBowenBall (ϕ : Flow ℝ M) (x : M) (t ε : ℝ) : Set M :=
  {y : M | ∃ α : ℝ → ℝ, IsRep (Icc 0 t) α ∧ ∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε}

/-- Definitional expansion of `reparamBowenBall`. -/
lemma reparamBowenBall_def (ϕ : Flow ℝ M) (x : M) (t ε : ℝ) :
    reparamBowenBall ϕ x t ε =
      {y : M | ∃ α : ℝ → ℝ, IsRep (Icc 0 t) α ∧
        ∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε} := by rfl

/-- Membership characterization for `reparamBowenBall`. -/
@[simp]
lemma mem_reparamBowenBall_iff {ϕ : Flow ℝ M} {x y : M} {t ε : ℝ} :
    y ∈ reparamBowenBall ϕ x t ε ↔
      ∃ α : ℝ → ℝ, IsRep (Icc 0 t) α ∧
        ∀ s ∈ Icc 0 t, dist (ϕ (α s) x) (ϕ s y) < ε := by rfl

/-- Classical Bowen balls are contained in reparametrized Bowen balls. -/
lemma classicalBowenBall_subset_reparamBowenBall (ϕ : Flow ℝ M) (x : M) (t ε : ℝ) :
    classicalBowenBall ϕ x t ε ⊆ reparamBowenBall ϕ x t ε :=
  fun _ hy ↦ ⟨id, isRep_id _, hy⟩

/-- The center `x` belongs to `reparamBowenBall ϕ x t ε` whenever `0 < ε`. -/
lemma self_mem_reparamBowenBall (ϕ : Flow ℝ M) (x : M) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    x ∈ reparamBowenBall ϕ x t ε :=
  classicalBowenBall_subset_reparamBowenBall ϕ x t ε (self_mem_classicalBowenBall ϕ x t hε)

/-- Monotonicity of `reparamBowenBall` in `ε`. -/
lemma reparamBowenBall_mono_eps (ϕ : Flow ℝ M) (x : M) (t : ℝ) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    reparamBowenBall ϕ x t ε₁ ⊆ reparamBowenBall ϕ x t ε₂ := by
  rintro y ⟨α, hα, hd⟩
  exact ⟨α, hα, fun s hs ↦ (hd s hs).trans_le h⟩

/-- Antitonicity of `reparamBowenBall` in `t`. -/
lemma reparamBowenBall_anti_time (ϕ : Flow ℝ M) (x : M) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (ε : ℝ) :
    reparamBowenBall ϕ x t₂ ε ⊆ reparamBowenBall ϕ x t₁ ε := by
  rintro y ⟨α, hα, hd⟩
  have hsub : Icc 0 t₁ ⊆ Icc 0 t₂ := Icc_subset_Icc_right h
  exact ⟨α, hα.mono hsub, fun s hs ↦ hd s (hsub hs)⟩

/-- Variation `γ_t(f, ε)` of orbital integrals over reparametrized Bowen balls (Appendix A). -/
def reparamVar (ϕ : Flow ℝ M) (f : C(M, ℝ)) (t ε : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y z : M,
    y ∈ reparamBowenBall ϕ x t ε ∧ z ∈ reparamBowenBall ϕ x t ε ∧
      r = |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s z))|}

/-- Definitional expansion of `reparamVar`. -/
lemma reparamVar_def (ϕ : Flow ℝ M) (f : C(M, ℝ)) (t ε : ℝ) :
    reparamVar ϕ f t ε = sSup {r : ℝ | ∃ x y z : M,
      y ∈ reparamBowenBall ϕ x t ε ∧ z ∈ reparamBowenBall ϕ x t ε ∧
        r = |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s z))|} := by rfl

/-- Bounded variation property for a continuous function `f` along a flow `ϕ` (Appendix A):
`lim_{ε → 0⁺} limsup_{t → ∞} γ_t(f, ε) / t = 0`. -/
def HasBoundedVariation (ϕ : Flow ℝ M) (f : C(M, ℝ)) : Prop :=
  Tendsto
    (fun ε : ℝ ↦ limsup (fun t : ℝ ↦ ((reparamVar ϕ f t ε / t : ℝ) : EReal)) atTop)
    (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Definitional expansion of `HasBoundedVariation`. -/
lemma hasBoundedVariation_def (ϕ : Flow ℝ M) (f : C(M, ℝ)) :
    HasBoundedVariation ϕ f = Tendsto
      (fun ε : ℝ ↦ limsup (fun t : ℝ ↦ ((reparamVar ϕ f t ε / t : ℝ) : EReal)) atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by rfl

/-- Nonnegativity of `reparamVar`. -/
lemma reparamVar_nonneg (ϕ : Flow ℝ M) (f : C(M, ℝ)) (t ε : ℝ) :
    0 ≤ reparamVar ϕ f t ε := by
  rw [reparamVar_def]
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, _, _, rfl⟩
  exact abs_nonneg _

/-- Upper bound for `reparamVar` from a uniform pairwise bound on `B̃`. -/
lemma reparamVar_le_of_forall (ϕ : Flow ℝ M) (f : C(M, ℝ)) (t ε C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x : M, ∀ y ∈ reparamBowenBall ϕ x t ε, ∀ z ∈ reparamBowenBall ϕ x t ε,
      |∫ s in (0 : ℝ)..t, (f (ϕ s y) - f (ϕ s z))| ≤ C) :
    reparamVar ϕ f t ε ≤ C := by
  rw [reparamVar_def]
  refine Real.sSup_le ?_ hC
  rintro r ⟨x, y, z, hy, hz, rfl⟩
  exact h x y hy z hz

/-- Partition sum infimum `N^μ(δ, t, ε, f)` for classical Bowen balls (Section 1 & Appendix A). -/
def classicalMetricSumInf [MeasurableSpace M] (ϕ : Flow ℝ M) (μ : Measure M)
    (δ t ε : ℝ) (f : C(M, ℝ)) : ℝ :=
  sInf ((fun F : Finset M ↦ ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) ''
    metricCoverFamily (classicalBowenBall ϕ) μ δ t ε)

/-- Definitional expansion of `classicalMetricSumInf`. -/
lemma classicalMetricSumInf_def [MeasurableSpace M] (ϕ : Flow ℝ M) (μ : Measure M)
    (δ t ε : ℝ) (f : C(M, ℝ)) :
    classicalMetricSumInf ϕ μ δ t ε f =
      sInf ((fun F : Finset M ↦ ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) ''
        metricCoverFamily (classicalBowenBall ϕ) μ δ t ε) := by rfl

/-- Partition sum infimum `Ñ^μ(δ, t, ε, f)` for reparametrized Bowen balls (Appendix A). -/
def reparamMetricSumInf [MeasurableSpace M] (ϕ : Flow ℝ M) (μ : Measure M)
    (δ t ε : ℝ) (f : C(M, ℝ)) : ℝ :=
  sInf ((fun F : Finset M ↦ ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) ''
    metricCoverFamily (reparamBowenBall ϕ) μ δ t ε)

/-- Definitional expansion of `reparamMetricSumInf`. -/
lemma reparamMetricSumInf_def [MeasurableSpace M] (ϕ : Flow ℝ M) (μ : Measure M)
    (δ t ε : ℝ) (f : C(M, ℝ)) :
    reparamMetricSumInf ϕ μ δ t ε f =
      sInf ((fun F : Finset M ↦ ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x))) ''
        metricCoverFamily (reparamBowenBall ϕ) μ δ t ε) := by rfl

/-- On a compact metric space, `metricCoverFamily (classicalBowenBall ϕ)` is nonempty for
`0 < δ` and `0 < ε`. -/
theorem classicalMetricCoverFamily_nonempty [CompactSpace M] [MeasurableSpace M]
    (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (metricCoverFamily (classicalBowenBall ϕ) μ δ t ε).Nonempty := by
  have hcov : (Set.univ : Set M) ⊆ ⋃ x : M, classicalBowenBall ϕ x t ε := fun x _ ↦
    mem_iUnion.2 ⟨x, self_mem_classicalBowenBall ϕ x t hε⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ classicalBowenBall ϕ x t ε)
    (fun x ↦ isOpen_classicalBowenBall ϕ x t ε) hcov
  refine ⟨F, ?_⟩
  rw [mem_metricCoverFamily_iff]
  have huniv : (⋃ x ∈ F, classicalBowenBall ϕ x t ε) = Set.univ :=
    Set.eq_univ_of_univ_subset hF
  rw [huniv, measure_univ]
  exact ENNReal.ofReal_lt_one.2 (by linarith)

/-- Lower bound `exp (-‖f‖ * t) ≤ classicalMetricSumInf ϕ μ δ t ε f` for `0 < δ`, `0 ≤ t`,
`0 < ε`. -/
theorem exp_neg_norm_le_classicalMetricSumInf [CompactSpace M] [MeasurableSpace M]
    (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    {δ t ε : ℝ} (hδ0 : 0 < δ) (ht : 0 ≤ t) (hε : 0 < ε) (f : C(M, ℝ)) :
    Real.exp (-‖f‖ * t) ≤ classicalMetricSumInf ϕ μ δ t ε f := by
  rw [classicalMetricSumInf_def]
  refine le_csInf ((classicalMetricCoverFamily_nonempty ϕ μ hδ0 t hε).image _) ?_
  rintro _ ⟨F, hF, rfl⟩
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [mem_metricCoverFamily_iff, hemp] at hF
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, measure_empty] at hF
    exact not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ _) hF
  obtain ⟨x, hxF⟩ := hFne
  have hterm : Real.exp (-‖f‖ * t) ≤ Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
    apply Real.exp_le_exp.2
    have hb := abs_integral_comp_flow_le ϕ f x 0 t
    have habs : |t - 0| = t := by simp [abs_of_nonneg ht]
    rw [habs] at hb
    linarith [(abs_le.1 hb).1]
  have hsum : Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) ≤
      ∑ y ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)) :=
    Finset.single_le_sum (f := fun y ↦ Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)))
      (fun y _ ↦ (Real.exp_pos _).le) hxF
  exact hterm.trans hsum

/-- Lower bound `exp (-‖f‖ * t) ≤ reparamMetricSumInf ϕ μ δ t ε f` for `0 < δ`, `0 ≤ t`,
`0 < ε`. -/
theorem exp_neg_norm_le_reparamMetricSumInf [CompactSpace M] [MeasurableSpace M]
    (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    {δ t ε : ℝ} (hδ0 : 0 < δ) (ht : 0 ≤ t) (hε : 0 < ε) (f : C(M, ℝ)) :
    Real.exp (-‖f‖ * t) ≤ reparamMetricSumInf ϕ μ δ t ε f := by
  have hne : (metricCoverFamily (reparamBowenBall ϕ) μ δ t ε).Nonempty := by
    obtain ⟨F, hF⟩ := classicalMetricCoverFamily_nonempty ϕ μ hδ0 t hε
    refine ⟨F, hF.trans_le (measure_mono ?_)⟩
    exact iUnion₂_mono fun x _ ↦ classicalBowenBall_subset_reparamBowenBall ϕ x t ε
  rw [reparamMetricSumInf_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨F, hF, rfl⟩
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [mem_metricCoverFamily_iff, hemp] at hF
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, measure_empty] at hF
    exact not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ _) hF
  obtain ⟨x, hxF⟩ := hFne
  have hterm : Real.exp (-‖f‖ * t) ≤ Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) := by
    apply Real.exp_le_exp.2
    have hb := abs_integral_comp_flow_le ϕ f x 0 t
    have habs : |t - 0| = t := by simp [abs_of_nonneg ht]
    rw [habs] at hb
    linarith [(abs_le.1 hb).1]
  have hsum : Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s x)) ≤
      ∑ y ∈ F, Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)) :=
    Finset.single_le_sum (f := fun y ↦ Real.exp (∫ s in (0 : ℝ)..t, f (ϕ s y)))
      (fun y _ ↦ (Real.exp_pos _).le) hxF
  exact hterm.trans hsum

/-- `reparamMetricSumInf ≤ classicalMetricSumInf`. -/
theorem reparamMetricSumInf_le_classicalMetricSumInf [CompactSpace M] [MeasurableSpace M]
    (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    {δ t ε : ℝ} (hδ0 : 0 < δ) (hε : 0 < ε) (f : C(M, ℝ)) :
    reparamMetricSumInf ϕ μ δ t ε f ≤ classicalMetricSumInf ϕ μ δ t ε f := by
  rw [reparamMetricSumInf_def, classicalMetricSumInf_def]
  refine csInf_le_csInf ⟨0, ?_⟩ ((classicalMetricCoverFamily_nonempty ϕ μ hδ0 t hε).image _) ?_
  · rintro _ ⟨F, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  · refine Set.image_mono fun F hF ↦ ?_
    rw [mem_metricCoverFamily_iff] at hF ⊢
    exact hF.trans_le (measure_mono (iUnion₂_mono fun x _ ↦
      classicalBowenBall_subset_reparamBowenBall ϕ x t ε))

end ClassicalAndReparam

end Papers.arxiv_2510_27216
