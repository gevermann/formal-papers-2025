module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Lee, Shinya Moritoh,
   "Pandey-Upadhyay's wavelet transform and microlocal Sobolev singularities of functions",
   arXiv:2502.14832, https://arxiv.org/abs/2502.14832. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14832.WaveletTransform
public import PaperLib.Analysis.Sobolev.Microlocal.Regularity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Papers.arxiv_2502_14832.WaveletInversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Basic

/-!
# Wavelet Microlocal Sobolev Spaces, Planar Cones, and Local Rapid Decay

Formalizes Definition 2 (`\label{1}`), the planar wavelet cone `Γ_ψ(ξ⁰)` (`\label{3}`), its
compactly nested subcones and frequency-box slope geometry, joint energy integrability, and the
uniform local rapid decay property of Pandey–Upadhyay's wavelet transform outside the support of
`f` from Section 2 of Akira Lee and Shinya Moritoh,
*Pandey-Upadhyay's wavelet transform and microlocal Sobolev singularities of functions*
(`arXiv:2502.14832v1`).

## Main declarations

* `Papers.«arxiv-2502.14832».MemWaveletMicrolocalSobolevAt`:
  Definition 2 (`\label{1}`) — microlocal `H^s` regularity at `(x₀, ξ₀)` via `W_ψ f`.
* `Papers.«arxiv-2502.14832».waveletCone`:
  Equation (`\label{3}`) — the planar open cone `Γ_ψ(ξ⁰)` with `1/5`-to-`5` slope margin.
* `Papers.«arxiv-2502.14832».innerWaveletCone`:
  the stricter `4/5`-to-`5/4` planar subcone used in the proof of Theorem 1.
* `Papers.«arxiv-2502.14832».mem_waveletCone_of_mem_innerWaveletCone_of_mem_box`,
  `Papers.«arxiv-2502.14832».not_mem_waveletFrequencyBox_of_not_mem_waveletCone`:
  forward and converse slope-margin relations between `waveletCone`, `innerWaveletCone`, and
  `waveletFrequencyBox`.
* `Papers.«arxiv-2502.14832».integrableOn_waveletTransform_of_ae_zero_ball`:
  local property / uniform rapid decay of `W_ψ f(x, ξ)` when `f = 0` a.e. near `x₀`.

## Source correspondence

* `CA_Lee_Moritoh.tex`:
  * Definition 2 (`250–262`, `\label{1}`)
  * Cone definition (`265–275`, `\label{3}`)
  * Remark 1 & local rapid decay (`304–327`, `356–365`, `384–387`)
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Real
  RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2502_14832

/-! ### Definition 2 (`\label{1}`): Wavelet Microlocal Sobolev Regularity -/

/-- **Definition 2 (`\label{1}`).** For `f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))`,
`x₀, ξ₀ ∈ ℝⁿ`, and `s : ℝ`, `f` belongs to the Sobolev space `H^s` microlocally at `(x₀, ξ₀)` in
the sense of Pandey–Upadhyay (with respect to `ψ`) if there exist a neighborhood `U` of `x₀` and
an open conical neighborhood `Γ : Opens (EuclideanSpace ℝ (Fin n))` of `ξ₀` in `(ℝ \ {0})ⁿ` such
that `∬_{U × Γ} |W_ψ f(x, ξ)|^2 (1 + ‖ξ‖^2)^s dx dξ / |∏ i, ξ i| < ∞`. -/
@[expose] def MemWaveletMicrolocalSobolevAt {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Prop :=
  ∃ U ∈ 𝓝 x₀, ∃ Γ : Opens (EuclideanSpace ℝ (Fin n)),
    Distribution.IsOpenCone Γ ∧ ξ₀ ∈ Γ ∧ (∀ ξ ∈ Γ, ∀ i : Fin n, ξ i ≠ 0) ∧
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
          |∏ i : Fin n, p.2 i|⁻¹)
      (U ×ˢ (Γ : Set (EuclideanSpace ℝ (Fin n))))

/-- Definitional equation for `MemWaveletMicrolocalSobolevAt`. -/
theorem memWaveletMicrolocalSobolevAt_def {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    MemWaveletMicrolocalSobolevAt ψ f x₀ ξ₀ s =
      (∃ U ∈ 𝓝 x₀, ∃ Γ : Opens (EuclideanSpace ℝ (Fin n)),
        Distribution.IsOpenCone Γ ∧ ξ₀ ∈ Γ ∧ (∀ ξ ∈ Γ, ∀ i : Fin n, ξ i ≠ 0) ∧
        IntegrableOn
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
              |∏ i : Fin n, p.2 i|⁻¹)
          (U ×ˢ (Γ : Set (EuclideanSpace ℝ (Fin n))))) := rfl

/-- Characterization of `MemWaveletMicrolocalSobolevAt`. -/
@[simp, grind =]
theorem memWaveletMicrolocalSobolevAt_iff {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    MemWaveletMicrolocalSobolevAt ψ f x₀ ξ₀ s ↔
      ∃ U ∈ 𝓝 x₀, ∃ Γ : Opens (EuclideanSpace ℝ (Fin n)),
        Distribution.IsOpenCone Γ ∧ ξ₀ ∈ Γ ∧ (∀ ξ ∈ Γ, ∀ i : Fin n, ξ i ≠ 0) ∧
        IntegrableOn
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
              |∏ i : Fin n, p.2 i|⁻¹)
          (U ×ˢ (Γ : Set (EuclideanSpace ℝ (Fin n)))) := Iff.rfl

/-! ### Planar Wavelet Cones (`\label{3}`) and Box-Ratio Geometry -/

/-- **Equation (`\label{3}`).** The planar conical neighborhood `Γ_ψ(ξ⁰)` of `ξ₀ ∈ (ℝ_{>0})²`:
`{τ ∈ (ℝ_{>0})² | (1/5) (ξ₀ 0 / ξ₀ 1) < τ 0 / τ 1 ∧ τ 0 / τ 1 < 5 (ξ₀ 0 / ξ₀ 1)}`. -/
@[expose] def waveletCone (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {τ | (∀ i : Fin 2, 0 < τ i) ∧
    (1 / 5 : ℝ) * (ξ₀ 0 / ξ₀ 1) < τ 0 / τ 1 ∧
    τ 0 / τ 1 < 5 * (ξ₀ 0 / ξ₀ 1)}

/-- Definitional equation for `waveletCone`. -/
theorem waveletCone_def (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    waveletCone ξ₀ =
      {τ | (∀ i : Fin 2, 0 < τ i) ∧
        (1 / 5 : ℝ) * (ξ₀ 0 / ξ₀ 1) < τ 0 / τ 1 ∧
        τ 0 / τ 1 < 5 * (ξ₀ 0 / ξ₀ 1)} := rfl

/-- Membership characterization for `waveletCone`. -/
@[simp, grind =]
theorem mem_waveletCone {ξ₀ τ : EuclideanSpace ℝ (Fin 2)} :
    τ ∈ waveletCone ξ₀ ↔
      (∀ i : Fin 2, 0 < τ i) ∧
      (1 / 5 : ℝ) * (ξ₀ 0 / ξ₀ 1) < τ 0 / τ 1 ∧
      τ 0 / τ 1 < 5 * (ξ₀ 0 / ξ₀ 1) := Iff.rfl

/-- The stricter inner planar cone
`{τ ∈ (ℝ_{>0})² | (4/5) (ξ₀ 0 / ξ₀ 1) < τ 0 / τ 1 ∧ τ 0 / τ 1 < (5/4) (ξ₀ 0 / ξ₀ 1)}`
used in the proof of Theorem 1 (`CA_Lee_Moritoh.tex:337–340`). -/
@[expose] def innerWaveletCone (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {τ | (∀ i : Fin 2, 0 < τ i) ∧
    (4 / 5 : ℝ) * (ξ₀ 0 / ξ₀ 1) < τ 0 / τ 1 ∧
    τ 0 / τ 1 < (5 / 4 : ℝ) * (ξ₀ 0 / ξ₀ 1)}

/-- Definitional equation for `innerWaveletCone`. -/
theorem innerWaveletCone_def (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    innerWaveletCone ξ₀ =
      {τ | (∀ i : Fin 2, 0 < τ i) ∧
        (4 / 5 : ℝ) * (ξ₀ 0 / ξ₀ 1) < τ 0 / τ 1 ∧
        τ 0 / τ 1 < (5 / 4 : ℝ) * (ξ₀ 0 / ξ₀ 1)} := rfl

/-- Membership characterization for `innerWaveletCone`. -/
@[simp, grind =]
theorem mem_innerWaveletCone {ξ₀ τ : EuclideanSpace ℝ (Fin 2)} :
    τ ∈ innerWaveletCone ξ₀ ↔
      (∀ i : Fin 2, 0 < τ i) ∧
      (4 / 5 : ℝ) * (ξ₀ 0 / ξ₀ 1) < τ 0 / τ 1 ∧
      τ 0 / τ 1 < (5 / 4 : ℝ) * (ξ₀ 0 / ξ₀ 1) := Iff.rfl

private def planarSlopeCone (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {τ | (∀ i : Fin 2, 0 < τ i) ∧ a < τ 0 / τ 1 ∧ τ 0 / τ 1 < b}

private theorem isOpen_planarSlopeCone (a b : ℝ) : IsOpen (planarSlopeCone a b) := by
  have hc0 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 1 := PiLp.continuous_apply 2 _ 1
  have hpos_open : IsOpen {τ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < τ i} := by
    have hs : {τ : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < τ i} =
        ⋂ i : Fin 2, {τ : EuclideanSpace ℝ (Fin 2) | 0 < τ i} := by ext; simp
    rw [hs]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  have heq : planarSlopeCone a b =
      {τ | ∀ i : Fin 2, 0 < τ i} ∩ {τ | a * τ 1 < τ 0 ∧ τ 0 < b * τ 1} := by
    ext τ
    simp only [planarSlopeCone, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hp, h1, h2⟩ ↦ ⟨hp, ?_, ?_⟩, fun ⟨hp, h1, h2⟩ ↦ ⟨hp, ?_, ?_⟩⟩
    · exact (lt_div_iff₀ (hp 1)).1 h1
    · exact (div_lt_iff₀ (hp 1)).1 h2
    · exact (lt_div_iff₀ (hp 1)).2 h1
    · exact (div_lt_iff₀ (hp 1)).2 h2
  rw [heq]
  exact hpos_open.inter ((isOpen_lt (continuous_const.mul hc1) hc0).inter
    (isOpen_lt hc0 (continuous_const.mul hc1)))

private theorem smul_mem_planarSlopeCone (a b : ℝ) {t : ℝ} (ht : 0 < t)
    {τ : EuclideanSpace ℝ (Fin 2)} (hτ : τ ∈ planarSlopeCone a b) :
    t • τ ∈ planarSlopeCone a b := by
  obtain ⟨hp, h1, h2⟩ := hτ
  refine ⟨fun i ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_pos ht (hp i), ?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht.ne']
    exact h1
  · simp only [PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht.ne']
    exact h2

/-- `waveletCone ξ₀` is an open subset of `ℝ²`. -/
theorem isOpen_waveletCone (ξ₀ : EuclideanSpace ℝ (Fin 2)) : IsOpen (waveletCone ξ₀) :=
  isOpen_planarSlopeCone _ _

/-- `innerWaveletCone ξ₀` is an open subset of `ℝ²`. -/
theorem isOpen_innerWaveletCone (ξ₀ : EuclideanSpace ℝ (Fin 2)) : IsOpen (innerWaveletCone ξ₀) :=
  isOpen_planarSlopeCone _ _

/-- Open cone `waveletCone ξ₀` bundled as `Opens (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] def waveletConeOpens (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨waveletCone ξ₀, isOpen_waveletCone ξ₀⟩

/-- Coercion of `waveletConeOpens ξ₀` to `Set` is `waveletCone ξ₀`. -/
@[simp]
theorem coe_waveletConeOpens (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    (waveletConeOpens ξ₀ : Set (EuclideanSpace ℝ (Fin 2))) = waveletCone ξ₀ := rfl

/-- Open cone `innerWaveletCone ξ₀` bundled as `Opens (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] def innerWaveletConeOpens (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨innerWaveletCone ξ₀, isOpen_innerWaveletCone ξ₀⟩

/-- Coercion of `innerWaveletConeOpens ξ₀` to `Set` is `innerWaveletCone ξ₀`. -/
@[simp]
theorem coe_innerWaveletConeOpens (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    (innerWaveletConeOpens ξ₀ : Set (EuclideanSpace ℝ (Fin 2))) = innerWaveletCone ξ₀ := rfl

/-- `waveletConeOpens ξ₀` is an open cone in `ℝ²` (`Distribution.IsOpenCone`). -/
theorem isOpenCone_waveletCone (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Distribution.IsOpenCone (waveletConeOpens ξ₀) :=
  fun _ ht _ hτ ↦ smul_mem_planarSlopeCone _ _ ht hτ

/-- `innerWaveletConeOpens ξ₀` is an open cone in `ℝ²` (`Distribution.IsOpenCone`). -/
theorem isOpenCone_innerWaveletCone (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    Distribution.IsOpenCone (innerWaveletConeOpens ξ₀) :=
  fun _ ht _ hτ ↦ smul_mem_planarSlopeCone _ _ ht hτ

/-- For `ξ₀ ∈ (ℝ_{>0})²`, `ξ₀` belongs to `waveletCone ξ₀`. -/
theorem self_mem_waveletCone {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i) :
    ξ₀ ∈ waveletCone ξ₀ := by
  have hdiv : 0 < ξ₀ 0 / ξ₀ 1 := div_pos (hξ₀ 0) (hξ₀ 1)
  exact ⟨hξ₀, by linarith, by linarith⟩

/-- For `ξ₀ ∈ (ℝ_{>0})²`, `ξ₀` belongs to `innerWaveletCone ξ₀`. -/
theorem self_mem_innerWaveletCone {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i) :
    ξ₀ ∈ innerWaveletCone ξ₀ := by
  have hdiv : 0 < ξ₀ 0 / ξ₀ 1 := div_pos (hξ₀ 0) (hξ₀ 1)
  exact ⟨hξ₀, by linarith, by linarith⟩

/-- Every vector in `waveletCone ξ₀` has nonzero coordinates. -/
theorem coord_ne_zero_of_mem_waveletCone {ξ₀ τ : EuclideanSpace ℝ (Fin 2)}
    (hτ : τ ∈ waveletCone ξ₀) (i : Fin 2) : τ i ≠ 0 :=
  (hτ.1 i).ne'

/-- Every vector in `innerWaveletCone ξ₀` has nonzero coordinates. -/
theorem coord_ne_zero_of_mem_innerWaveletCone {ξ₀ τ : EuclideanSpace ℝ (Fin 2)}
    (hτ : τ ∈ innerWaveletCone ξ₀) (i : Fin 2) : τ i ≠ 0 :=
  (hτ.1 i).ne'

/-- Compact spherical nesting `closure (innerWaveletCone ξ₀ ∩ sphere 0 1) ⊆ waveletCone ξ₀`
for `ξ₀ ∈ (ℝ_{>0})²`. -/
theorem closure_innerWaveletCone_inter_sphere_subset {ξ₀ : EuclideanSpace ℝ (Fin 2)}
    (hξ₀ : ∀ i : Fin 2, 0 < ξ₀ i) :
    closure (innerWaveletCone ξ₀ ∩ Metric.sphere 0 1) ⊆ waveletCone ξ₀ := by
  let r : ℝ := ξ₀ 0 / ξ₀ 1
  have hr : 0 < r := div_pos (hξ₀ 0) (hξ₀ 1)
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {τ | 0 ≤ τ 0 ∧ 0 ≤ τ 1 ∧ (4 / 5 : ℝ) * r * τ 1 ≤ τ 0 ∧ τ 0 ≤ (5 / 4 : ℝ) * r * τ 1} ∩
      Metric.sphere 0 1
  have hK_closed : IsClosed K := by
    have hc0 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 0 := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 1 := PiLp.continuous_apply 2 _ 1
    exact ((isClosed_le continuous_const hc0).inter
      ((isClosed_le continuous_const hc1).inter
        ((isClosed_le (continuous_const.mul hc1) hc0).inter
          (isClosed_le hc0 (continuous_const.mul hc1))))).inter Metric.isClosed_sphere
  have hsub_K : innerWaveletCone ξ₀ ∩ Metric.sphere 0 1 ⊆ K := by
    rintro τ ⟨⟨hp, h1, h2⟩, hs⟩
    refine ⟨⟨(hp 0).le, (hp 1).le, ?_, ?_⟩, hs⟩
    · exact ((lt_div_iff₀ (hp 1)).1 h1).le
    · exact ((div_lt_iff₀ (hp 1)).1 h2).le
  refine (closure_minimal hsub_K hK_closed).trans ?_
  rintro τ ⟨⟨_, h1, hlo, hhi⟩, hsph⟩
  rw [Metric.mem_sphere, dist_zero_right] at hsph
  have hτ1_pos : 0 < τ 1 := by
    rcases eq_or_lt_of_le h1 with hτ1_eq | hpos
    · exfalso
      have hτ0_eq : τ 0 = 0 := by nlinarith
      have hτ_zero : τ = 0 := by
        ext i
        fin_cases i
        · exact hτ0_eq
        · exact hτ1_eq.symm
      rw [hτ_zero, norm_zero] at hsph
      norm_num at hsph
    · exact hpos
  have hτ0_pos : 0 < τ 0 := lt_of_lt_of_le (by positivity) hlo
  refine ⟨fun i ↦ by fin_cases i <;> assumption, ?_, ?_⟩
  · rw [lt_div_iff₀ hτ1_pos]
    have : (1 / 5 : ℝ) * r * τ 1 < (4 / 5 : ℝ) * r * τ 1 := by nlinarith
    linarith
  · rw [div_lt_iff₀ hτ1_pos]
    have : (5 / 4 : ℝ) * r * τ 1 < 5 * r * τ 1 := by nlinarith
    linarith

/-- **Key ratio-enlargement lemma (`CA_Lee_Moritoh.tex:356–365`).**
If `ξ ∈ innerWaveletCone ξ₀` and `τ ∈ waveletFrequencyBox ξ`, then `τ ∈ waveletCone ξ₀`. -/
theorem mem_waveletCone_of_mem_innerWaveletCone_of_mem_box
    {ξ₀ ξ τ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ innerWaveletCone ξ₀) (hτ : τ ∈ waveletFrequencyBox ξ) :
    τ ∈ waveletCone ξ₀ := by
  obtain ⟨hξ_pos, hξ_lo, hξ_hi⟩ := hξ
  rw [mem_waveletFrequencyBox] at hτ
  have hbox : ∀ i : Fin 2, (1 / 2 : ℝ) * ξ i ≤ τ i ∧ τ i ≤ 2 * ξ i := fun i ↦ by
    have hi := hτ i
    rwa [Set.uIcc_of_le (by linarith [hξ_pos i])] at hi
  have hτ_pos : ∀ i : Fin 2, 0 < τ i := fun i ↦ by linarith [hξ_pos i, (hbox i).1]
  refine ⟨hτ_pos, ?_, ?_⟩
  · have h1 : (1 / 4 : ℝ) * (ξ 0 / ξ 1) ≤ τ 0 / τ 1 := by
      rw [mul_div_assoc', div_le_div_iff₀ (hξ_pos 1) (hτ_pos 1)]
      nlinarith [(hbox 0).1, (hbox 1).2, hξ_pos 0, hξ_pos 1, hτ_pos 0, hτ_pos 1]
    have h2 : (1 / 5 : ℝ) * (ξ₀ 0 / ξ₀ 1) < (1 / 4 : ℝ) * (ξ 0 / ξ 1) := by linarith
    exact h2.trans_le h1
  · have h1 : τ 0 / τ 1 ≤ 4 * (ξ 0 / ξ 1) := by
      rw [mul_div_assoc', div_le_div_iff₀ (hτ_pos 1) (hξ_pos 1)]
      nlinarith [(hbox 0).2, (hbox 1).1, hξ_pos 0, hξ_pos 1, hτ_pos 0, hτ_pos 1]
    have h2 : 4 * (ξ 0 / ξ 1) < 5 * (ξ₀ 0 / ξ₀ 1) := by linarith
    exact h1.trans_lt h2

/-- **Converse frequency-box disjointness (`CA_Lee_Moritoh.tex:384–387`).**
If `ξ ∈ (ℝ \ {0})²` satisfies `ξ ∉ waveletCone ξ₀` and `τ ∈ innerWaveletCone ξ₀`, then
`τ ∉ waveletFrequencyBox ξ`. -/
theorem not_mem_waveletFrequencyBox_of_not_mem_waveletCone
    {ξ₀ ξ τ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∉ waveletCone ξ₀) (hτ : τ ∈ innerWaveletCone ξ₀) :
    τ ∉ waveletFrequencyBox ξ := by
  intro hbox
  apply hξ
  obtain ⟨hτ_pos, hτ_lo, hτ_hi⟩ := hτ
  rw [mem_waveletFrequencyBox] at hbox
  have hξ_pos : ∀ i : Fin 2, 0 < ξ i := fun i ↦ by
    by_contra hle
    push Not at hle
    have hu : τ i ≤ (1 / 2 : ℝ) * ξ i := by
      have hi := hbox i
      rw [Set.uIcc_of_ge (by linarith)] at hi
      exact hi.2
    linarith [hτ_pos i]
  have hb : ∀ i : Fin 2, (1 / 2 : ℝ) * ξ i ≤ τ i ∧ τ i ≤ 2 * ξ i := fun i ↦ by
    have hi := hbox i
    rwa [Set.uIcc_of_le (by linarith [hξ_pos i])] at hi
  refine ⟨hξ_pos, ?_, ?_⟩
  · have h1 : (1 / 4 : ℝ) * (τ 0 / τ 1) ≤ ξ 0 / ξ 1 := by
      rw [mul_div_assoc', div_le_div_iff₀ (hτ_pos 1) (hξ_pos 1)]
      nlinarith [(hb 0).2, (hb 1).1, hξ_pos 0, hξ_pos 1, hτ_pos 0, hτ_pos 1]
    linarith
  · have h1 : ξ 0 / ξ 1 ≤ 4 * (τ 0 / τ 1) := by
      rw [mul_div_assoc', div_le_div_iff₀ (hξ_pos 1) (hτ_pos 1)]
      nlinarith [(hb 0).1, (hb 1).2, hξ_pos 0, hξ_pos 1, hτ_pos 0, hτ_pos 1]
    linarith

/-- Bracket comparison inside `waveletFrequencyBox`: if `τ ∈ waveletFrequencyBox ξ`, then
`1 + ‖ξ‖^2 ≤ 4 * (1 + ‖τ‖^2)` and `1 + ‖τ‖^2 ≤ 4 * (1 + ‖ξ‖^2)` (`CA_Lee_Moritoh.tex:360, 438`). -/
theorem one_add_norm_sq_le_of_mem_waveletFrequencyBox {n : ℕ}
    {ξ τ : EuclideanSpace ℝ (Fin n)} (hτ : τ ∈ waveletFrequencyBox ξ) :
    1 + ‖ξ‖ ^ 2 ≤ 4 * (1 + ‖τ‖ ^ 2) ∧ 1 + ‖τ‖ ^ 2 ≤ 4 * (1 + ‖ξ‖ ^ 2) := by
  rw [mem_waveletFrequencyBox] at hτ
  have hcoord : ∀ i : Fin n, (ξ i) ^ 2 ≤ 4 * (τ i) ^ 2 ∧ (τ i) ^ 2 ≤ 4 * (ξ i) ^ 2 := fun i ↦ by
    rcases Set.mem_uIcc.1 (hτ i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hξ0 : 0 ≤ ξ i := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
    · have hξ0 : ξ i ≤ 0 := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
  have h1 : ‖ξ‖ ^ 2 ≤ 4 * ‖τ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [Real.norm_eq_abs, sq_abs] using (hcoord i).1
  have h2 : ‖τ‖ ^ 2 ≤ 4 * ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [Real.norm_eq_abs, sq_abs] using (hcoord i).2
  exact ⟨by linarith, by linarith⟩

/-! ### Uniform Coordinate Lower Bound and Joint Measurability -/

/-- Uniform coordinate lower bound on any subcone `Γ'` compactly nested inside an open cone `Γ`
disjoint from coordinate hyperplanes. -/
theorem exists_coord_abs_ge_on_subcone {n : ℕ}
    {Γ Γ' : Opens (EuclideanSpace ℝ (Fin n))}
    (hΓ' : Distribution.IsOpenCone Γ')
    (hsub : closure ((Γ' : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1) ⊆
      (Γ : Set (EuclideanSpace ℝ (Fin n))))
    (hΓ_ne : ∀ ξ ∈ Γ, ∀ i : Fin n, ξ i ≠ 0) :
    ∃ c > 0, ∀ ξ ∈ Γ', ∀ i : Fin n, c * ‖ξ‖ ≤ |ξ i| := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, one_pos, fun _ _ i ↦ Fin.elim0 i⟩
  · have : NeZero n := ⟨hn⟩
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      closure ((Γ' : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1)
    by_cases hK_ne : K.Nonempty
    · have hK_comp : IsCompact K :=
        isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 |>.of_isClosed_subset
          isClosed_closure (closure_minimal (inter_subset_right.trans sphere_subset_closedBall)
            isClosed_closedBall)
      have hcoord : ∀ i : Fin n, ∃ c > 0, ∀ u ∈ K, c ≤ |u i| := fun i ↦ by
        have hcont : ContinuousOn (fun u : EuclideanSpace ℝ (Fin n) ↦ |u i|) K :=
          (PiLp.continuous_apply 2 _ i).abs.continuousOn
        obtain ⟨u₀, hu₀K, hu₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont
        refine ⟨|u₀ i|, abs_pos.2 (hΓ_ne u₀ (hsub hu₀K) i), fun u hu ↦ hu₀_min hu⟩
      choose c hc_pos hc_le using hcoord
      let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c
      have hc_min_pos : 0 < c_min :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hc_pos i
      refine ⟨c_min, hc_min_pos, fun ξ hξ i ↦ ?_⟩
      rcases eq_or_ne ξ 0 with rfl | hξ0
      · simp
      · have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
        have huK : ‖ξ‖⁻¹ • ξ ∈ K := subset_closure ⟨hΓ'.smul_mem (inv_pos.2 hr) hξ, by
          simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩
        have h1 : c_min ≤ |(‖ξ‖⁻¹ • ξ) i| :=
          (Finset.inf'_le c (Finset.mem_univ i)).trans (hc_le i _ huK)
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hr)] at h1
        calc c_min * ‖ξ‖ ≤ (‖ξ‖⁻¹ * |ξ i|) * ‖ξ‖ :=
              mul_le_mul_of_nonneg_right h1 hr.le
          _ = |ξ i| := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    · refine ⟨1, one_pos, fun ξ hξ _ ↦ ?_⟩
      have hξ0 : ξ = 0 := by
        by_contra hne
        have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hne
        exact hK_ne ⟨‖ξ‖⁻¹ • ξ, subset_closure ⟨hΓ'.smul_mem (inv_pos.2 hr) hξ, by
          simp [norm_smul, inv_mul_cancel₀ hr.ne']⟩⟩
      simp [hξ0]

/-- Joint continuity of the weighted wavelet energy integrand
`(x, ξ) ↦ ‖W_ψ f x ξ‖^2 * (1 + ‖ξ‖^2)^s * |∏ i, ξ i|⁻¹` on `ℝⁿ × (ℝ \ {0})ⁿ`. -/
theorem continuousOn_weighted_waveletTransform {n : ℕ}
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (s : ℝ) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
          |∏ i : Fin n, p.2 i|⁻¹)
      (Set.univ ×ˢ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0}) := by
  have hW : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖waveletTransform ψ f p.1 p.2‖ ^ 2)
      (Set.univ ×ˢ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0}) :=
    (continuousOn_waveletTransform ψ f).norm.pow 2
  have hw : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖p.2‖ ^ 2) ^ s :=
    (continuous_const.add (continuous_snd.norm.pow 2)).rpow_const
      fun p ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖p.2‖ ^ 2))
  have hprod : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |∏ i : Fin n, p.2 i|⁻¹)
      (Set.univ ×ˢ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0}) :=
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |∏ i : Fin n, p.2 i|).continuousOn.inv₀ fun p hp ↦
      abs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ hp.2 i)
  exact (hW.mul hw.continuousOn).mul hprod

/-- Joint integrability of `‖W_ψ f(x, ξ)‖^2 * |∏ i, ξ i|⁻¹` on `ℝⁿ × (ℝ \ {0})ⁿ` from Tonelli
and the Calderón energy identity `integral_norm_sq_waveletTransform`. -/
theorem integrableOn_norm_sq_waveletTransform_prod {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹)
      (Set.univ ×ˢ {ξ : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, ξ i ≠ 0}) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  have hS_meas : MeasurableSet S := by
    have hs : S = ⋂ i : Fin n, {ξ : EuclideanSpace ℝ (Fin n) | ξ i ≠ 0} := by ext; simp [S]
    rw [hs]
    exact (isOpen_iInter_of_finite fun i ↦
      isOpen_ne_fun (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i) continuous_const).measurableSet
  have hmeas_all : MeasurableSet
      ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ S) := MeasurableSet.univ.prod hS_meas
  let G0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹
  have hG0_aesm : AEStronglyMeasurable G0
      ((volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).restrict
        (Set.univ ×ˢ S)) := by
    have hc := (continuousOn_weighted_waveletTransform ψ f 0).aestronglyMeasurable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) hmeas_all
    refine hc.congr (.of_forall fun p ↦ ?_)
    dsimp only [G0]
    rw [Real.rpow_zero, mul_one]
  refine ⟨hG0_aesm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p ↦ by dsimp only [G0]; positivity)]
  have hprod_eq : volume.restrict ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ S) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict S) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hae_meas : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (G0 p))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict S)) := by
    rw [← hprod_eq]
    exact hG0_aesm.aemeasurable.ennreal_ofReal
  change (∫⁻ p, ENNReal.ofReal (G0 p) ∂volume.restrict (Set.univ ×ˢ S)) < ⊤
  rw [hprod_eq, lintegral_prod_symm _ hae_meas]
  have hslice : ∀ ξ ∈ S,
      (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (G0 (x, ξ))) =
        ENNReal.ofReal ((∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹) := by
    intro ξ hξ
    have hint_x : Integrable (fun x ↦ G0 (x, ξ)) :=
      ((waveletTransform_memLp ψ (Lp.memLp f) hξ).integrable_norm_pow two_ne_zero).mul_const
        (|∏ i : Fin n, ξ i|⁻¹)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x (.of_forall fun _ ↦ by dsimp [G0]; positivity)]
    dsimp only [G0]
    rw [integral_mul_const]
  rw [setLIntegral_congr_fun hS_meas hslice]
  have hout_int : IntegrableOn
      (fun ξ ↦ (∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹) S := by
    by_contra hnot
    have hzero : (∫ ξ in S,
        (∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹) = 0 :=
      integral_undef hnot
    rw [integral_norm_sq_waveletTransform hψ f] at hzero
    rcases mul_eq_zero.1 hzero with hC | hf0
    · exact hψ.admissibilityConst_pos.ne' hC
    · have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖f x‖ ^ 2) :=
        (Lp.memLp f).integrable_norm_pow two_ne_zero
      have hf_ae0 : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖f x‖ ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf_int).1 hf0
      have hf_zero : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 :=
        hf_ae0.mono fun x hx ↦ norm_eq_zero.1 (sq_eq_zero_iff.1 hx)
      have hW0 : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (∫ x, ‖waveletTransform ψ f x ξ‖ ^ 2) * |∏ i : Fin n, ξ i|⁻¹) = 0 := by
        ext ξ
        have hwx : ∀ x, waveletTransform ψ f x ξ = 0 := fun x ↦ by
          rw [waveletTransform_congr_ae ψ hf_zero x ξ, waveletTransform_def]
          simp
        simp [hwx]
      exact hnot (hW0 ▸ integrableOn_zero)
  rw [← ofReal_integral_eq_lintegral_ofReal hout_int (.of_forall fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

/-! ### Local Property / Uniform Rapid Decay Outside Support (`CA_Lee_Moritoh.tex:321–327`) -/

private theorem schwartz_norm_decay {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (K : ℕ) :
    ∃ C ≥ 0, ∀ u : EuclideanSpace ℝ (Fin n), (1 + ‖u‖) ^ K * ‖ψ u‖ ≤ C := by
  refine ⟨2 ^ K * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ K 0 ψ),
    by positivity, fun u ↦ ?_⟩
  have hpow : (1 + ‖u‖) ^ K ≤ 2 ^ K * (1 + ‖u‖ ^ K) := by
    calc (1 + ‖u‖) ^ K
        ≤ 2 ^ (K - 1) * (1 ^ K + ‖u‖ ^ K) := add_pow_le zero_le_one (norm_nonneg u) K
      _ ≤ 2 ^ K * (1 + ‖u‖ ^ K) := by
          rw [one_pow]
          gcongr
          exacts [one_le_two, Nat.sub_le _ 1]
  have hs0 : ‖ψ u‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ := by
    simpa using ψ.le_seminorm ℝ 0 0 u
  have hsK : ‖u‖ ^ K * ‖ψ u‖ ≤ SchwartzMap.seminorm ℝ K 0 ψ := by
    simpa using ψ.le_seminorm ℝ K 0 u
  calc (1 + ‖u‖) ^ K * ‖ψ u‖
      ≤ 2 ^ K * (1 + ‖u‖ ^ K) * ‖ψ u‖ := by gcongr
    _ = 2 ^ K * (‖ψ u‖ + ‖u‖ ^ K * ‖ψ u‖) := by ring
    _ ≤ 2 ^ K * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ K 0 ψ) := by gcongr

/-- **Local property of Pandey–Upadhyay's wavelet transform (`CA_Lee_Moritoh.tex:321–327`,
analogue of Moritoh [M, Proposition 2]).**
If `f ∈ L²(ℝⁿ)` vanishes almost everywhere on `ball x₀ r` (`r > 0`) and `Γ : Opens (ℝⁿ)` is an
open subset of `(ℝ \ {0})ⁿ` uniformly separated from coordinate hyperplanes (`c * ‖ξ‖ ≤ |ξ i|` on
`Γ` for some `c > 0`), then `‖W_ψ f(x, ξ)‖^2 * (1 + ‖ξ‖^2)^s * |∏ i, ξ i|⁻¹` is integrable on
`ball x₀ (r / 2) × Γ` for every `s ≥ 0`. -/
theorem integrableOn_waveletTransform_of_ae_zero_ball {n : ℕ}
    {ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)} (hψ : IsBoxSupportedWavelet ψ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (hf_zero : ∀ᵐ t : EuclideanSpace ℝ (Fin n), t ∈ Metric.ball x₀ r → f t = 0)
    {Γ : Opens (EuclideanSpace ℝ (Fin n))}
    (hΓ_ne : ∀ ξ ∈ Γ, ∀ i : Fin n, ξ i ≠ 0)
    {c : ℝ} (hc : 0 < c) (hΓ_sep : ∀ ξ ∈ Γ, ∀ i : Fin n, c * ‖ξ‖ ≤ |ξ i|)
    {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s *
          |∏ i : Fin n, p.2 i|⁻¹)
      (Metric.ball x₀ (r / 2) ×ˢ (Γ : Set (EuclideanSpace ℝ (Fin n)))) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ∀ i : Fin n, ξ i ≠ 0}
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin n, p.2 i|⁻¹
  have hΓ_sub_S : (Γ : Set (EuclideanSpace ℝ (Fin n))) ⊆ S := fun ξ hξ i ↦ hΓ_ne ξ hξ i
  let Γ_low : Set (EuclideanSpace ℝ (Fin n)) :=
    (Γ : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.closedBall 0 1
  let Γ_high : Set (EuclideanSpace ℝ (Fin n)) :=
    (Γ : Set (EuclideanSpace ℝ (Fin n))) \ Metric.closedBall 0 1
  have hsplit : Metric.ball x₀ (r / 2) ×ˢ (Γ : Set (EuclideanSpace ℝ (Fin n))) =
      (Metric.ball x₀ (r / 2) ×ˢ Γ_low) ∪ (Metric.ball x₀ (r / 2) ×ˢ Γ_high) := by
    rw [← Set.prod_union, Set.inter_union_sdiff]
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · -- Low-frequency region `‖ξ‖ ≤ 1`: `(1 + ‖ξ‖^2)^s ≤ 2^s` dominated by Calderón identity.
    have hmeas_low : MeasurableSet (Metric.ball x₀ (r / 2) ×ˢ Γ_low) :=
      Metric.isOpen_ball.measurableSet.prod
        (Γ.isOpen.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
    have hsub_low : Metric.ball x₀ (r / 2) ×ˢ Γ_low ⊆ Set.univ ×ˢ S :=
      Set.prod_mono (subset_univ _) (inter_subset_left.trans hΓ_sub_S)
    have haesm_low : AEStronglyMeasurable G (volume.restrict (Metric.ball x₀ (r / 2) ×ˢ Γ_low)) :=
      ((continuousOn_weighted_waveletTransform ψ f s).mono hsub_low).aestronglyMeasurable hmeas_low
    have hdom := ((integrableOn_norm_sq_waveletTransform_prod hψ f).mono_set hsub_low).const_mul
      ((2 : ℝ) ^ s)
    refine hdom.mono' haesm_low ((ae_restrict_iff' hmeas_low).2 (.of_forall fun p hp ↦ ?_))
    dsimp only [G]
    rw [Real.norm_of_nonneg (by positivity)]
    have hp2 : ‖p.2‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.2
    have h12 : 1 + ‖p.2‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg p.2]
    have hrpow : (1 + ‖p.2‖ ^ 2) ^ s ≤ 2 ^ s :=
      Real.rpow_le_rpow (by positivity) h12 hs
    calc ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin n, p.2 i|⁻¹
        ≤ ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * 2 ^ s * |∏ i : Fin n, p.2 i|⁻¹ := by gcongr
      _ = 2 ^ s * (‖waveletTransform ψ f p.1 p.2‖ ^ 2 * |∏ i : Fin n, p.2 i|⁻¹) := by ring
  · -- High-frequency region `‖ξ‖ > 1` on `ball x₀ (r / 2) × Γ_high`: uniform rapid decay in `ξ`.
    have hmeas_high : MeasurableSet (Metric.ball x₀ (r / 2) ×ˢ Γ_high) :=
      Metric.isOpen_ball.measurableSet.prod
        (Γ.isOpen.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
    have hsub_high : Metric.ball x₀ (r / 2) ×ˢ Γ_high ⊆ Set.univ ×ˢ S :=
      Set.prod_mono (subset_univ _) (Set.sdiff_subset.trans hΓ_sub_S)
    have haesm_high : AEStronglyMeasurable G
        (volume.restrict (Metric.ball x₀ (r / 2) ×ˢ Γ_high)) :=
      ((continuousOn_weighted_waveletTransform ψ f s).mono hsub_high).aestronglyMeasurable
        hmeas_high
    obtain ⟨M_s, hMs⟩ := exists_nat_ge s
    let A : ℕ := M_s + n + 1
    let N : ℕ := n + 1
    let K : ℕ := A + n + N
    obtain ⟨Cψ, hCψ0, hψ_dec⟩ := schwartz_norm_decay ψ K
    let w : EuclideanSpace ℝ (Fin n) → ℂ := fun t ↦ (((1 + ‖t - x₀‖) ^ (-(N : ℝ)) : ℝ) : ℂ)
    have hw_mem : MemLp w 2 := by
      have hcont : Continuous w :=
        Complex.continuous_ofReal.comp
          ((continuous_const.add
            (continuous_norm.comp (continuous_id.sub continuous_const))).rpow_const
            fun t ↦ Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖t - x₀‖)))
      refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
      have hint0 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖z‖) ^ (-((2 * N : ℕ) : ℝ))) :=
        integrable_one_add_norm
          (by rw [finrank_euclideanSpace_fin]; dsimp only [N]; push_cast; linarith)
      have htrans : Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
          (1 + ‖x₀ - t‖) ^ (-((2 * N : ℕ) : ℝ))) :=
        ((Measure.measurePreserving_sub_left volume x₀).integrable_comp_emb
          (Homeomorph.subLeft x₀).measurableEmbedding).2 hint0
      refine htrans.congr (.of_forall fun t ↦ ?_)
      dsimp only [w]
      rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hfw_int : Integrable (fun t ↦ f t * w t) := (Lp.memLp f).integrable_mul hw_mem
    let α : ℝ := min 1 (min (c * r / (4 * max 1 (n : ℝ))) (c / (2 * max 1 (n : ℝ))))
    have hα_pos : 0 < α := by
      have hn1 : 0 < max (1 : ℝ) (n : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
      exact lt_min one_pos (lt_min (div_pos (mul_pos hc hr) (mul_pos (by norm_num) hn1))
        (div_pos hc (mul_pos two_pos hn1)))
    let C_W : ℝ := Cψ * (α⁻¹) ^ K * ∫ t, ‖f t * w t‖
    have hCW_nn : 0 ≤ C_W :=
      mul_nonneg (mul_nonneg hCψ0 (pow_nonneg (inv_nonneg.2 hα_pos.le) K))
        (integral_nonneg fun _ ↦ norm_nonneg _)
    have hpt_W : ∀ x ∈ Metric.ball x₀ (r / 2), ∀ ξ ∈ Γ_high,
        ‖waveletTransform ψ f x ξ‖ ≤ C_W * ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (-((A + n : ℕ) : ℝ)) := by
      intro x hx ξ hξ_high
      have hξΓ : ξ ∈ Γ := hξ_high.1
      have hξ_gt1 : 1 < ‖ξ‖ := by
        have hnot : ξ ∉ Metric.closedBall 0 1 := hξ_high.2
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        exact hnot
      rw [Metric.mem_ball, dist_eq_norm] at hx
      rw [waveletTransform_def]
      have hprod_le : |∏ i : Fin n, ξ i| ≤ ‖ξ‖ ^ n := by
        rw [Finset.abs_prod]
        calc ∏ i : Fin n, |ξ i| ≤ ∏ _i : Fin n, ‖ξ‖ :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
          _ = ‖ξ‖ ^ n := by simp
      have hbound_t : ∀ᵐ t : EuclideanSpace ℝ (Fin n),
          ‖f t * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
              star (ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i)))‖ ≤
            (Cψ * (α⁻¹) ^ K * ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (-((A + n : ℕ) : ℝ))) * ‖f t * w t‖ := by
        filter_upwards [hf_zero] with t ht_zero
        by_cases htb : t ∈ Metric.ball x₀ r
        · rw [ht_zero htb]
          simp only [zero_mul, norm_zero]
          positivity
        · rw [Metric.mem_ball, dist_eq_norm, not_lt] at htb
          have htx_ge : r / 2 ≤ ‖t - x‖ := by
            have htri : ‖t - x₀‖ ≤ ‖t - x‖ + ‖x - x₀‖ := by
              calc ‖t - x₀‖ = ‖(t - x) + (x - x₀)‖ := by abel_nf
                _ ≤ ‖t - x‖ + ‖x - x₀‖ := norm_add_le _ _
            linarith
          let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i)
          have hsum_tx : ‖t - x‖ ≤ ∑ i : Fin n, |t i - x i| := by
            have hsq : ‖t - x‖ ^ 2 ≤ (∑ i : Fin n, |t i - x i|) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, sq, Finset.sum_mul]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.norm_eq_abs, sq]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun j _ ↦ abs_nonneg (t j - x j)) (Finset.mem_univ i))
                (abs_nonneg _)
            exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 hsq
          have hu_sum : c * ‖ξ‖ * ‖t - x‖ ≤ max 1 (n : ℝ) * ‖u‖ := by
            calc c * ‖ξ‖ * ‖t - x‖
                ≤ c * ‖ξ‖ * ∑ i : Fin n, |t i - x i| := by gcongr
              _ = ∑ i : Fin n, (c * ‖ξ‖) * |t i - x i| := Finset.mul_sum _ _ _
              _ ≤ ∑ i : Fin n, |ξ i| * |t i - x i| := by
                    gcongr with i
                    exact hΓ_sep ξ hξΓ i
              _ = ∑ i : Fin n, ‖u i‖ := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    simp [u, Real.norm_eq_abs]
              _ ≤ ∑ _i : Fin n, ‖u‖ := by
                    gcongr with i
                    exact PiLp.norm_apply_le u i
              _ = (n : ℝ) * ‖u‖ := by simp
              _ ≤ max 1 (n : ℝ) * ‖u‖ := by gcongr; exact le_max_right 1 (n : ℝ)
          have hn1 : 0 < max (1 : ℝ) (n : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
          have hu_xi : α * (1 + ‖ξ‖) ≤ 1 + ‖u‖ := by
            have h1 : c * r / 2 * ‖ξ‖ ≤ max 1 (n : ℝ) * ‖u‖ := by
              calc c * r / 2 * ‖ξ‖ = c * ‖ξ‖ * (r / 2) := by ring
                _ ≤ c * ‖ξ‖ * ‖t - x‖ := by gcongr
                _ ≤ max 1 (n : ℝ) * ‖u‖ := hu_sum
            have h2 : (c * r / (4 * max 1 (n : ℝ))) * (1 + ‖ξ‖) ≤ ‖u‖ := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              have : 1 + ‖ξ‖ ≤ 2 * ‖ξ‖ := by linarith
              calc c * r * (1 + ‖ξ‖) ≤ c * r * (2 * ‖ξ‖) := by gcongr
                _ = 4 * (c * r / 2 * ‖ξ‖) := by ring
                _ ≤ 4 * (max 1 (n : ℝ) * ‖u‖) := by gcongr
                _ = ‖u‖ * (4 * max 1 (n : ℝ)) := by ring
            have hα1 : α ≤ c * r / (4 * max 1 (n : ℝ)) :=
              (min_le_right _ _).trans (min_le_left _ _)
            calc α * (1 + ‖ξ‖) ≤ (c * r / (4 * max 1 (n : ℝ))) * (1 + ‖ξ‖) := by gcongr
              _ ≤ ‖u‖ := h2
              _ ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
          have hu_tx0 : α * (1 + ‖t - x₀‖) ≤ 1 + ‖u‖ := by
            have htx0_le : ‖t - x₀‖ ≤ 2 * ‖t - x‖ := by
              have htri : ‖t - x₀‖ ≤ ‖t - x‖ + ‖x - x₀‖ := by
                calc ‖t - x₀‖ = ‖(t - x) + (x - x₀)‖ := by abel_nf
                  _ ≤ ‖t - x‖ + ‖x - x₀‖ := norm_add_le _ _
              linarith
            have h1 : c * ‖t - x‖ ≤ max 1 (n : ℝ) * ‖u‖ := by
              have hle_xi : c * ‖t - x‖ ≤ c * ‖ξ‖ * ‖t - x‖ := by
                calc c * ‖t - x‖ = (c * 1) * ‖t - x‖ := by ring
                  _ ≤ (c * ‖ξ‖) * ‖t - x‖ := by gcongr
              exact hle_xi.trans hu_sum
            have h2 : (c / (2 * max 1 (n : ℝ))) * ‖t - x₀‖ ≤ ‖u‖ := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              calc c * ‖t - x₀‖ ≤ c * (2 * ‖t - x‖) := by gcongr
                _ = 2 * (c * ‖t - x‖) := by ring
                _ ≤ 2 * (max 1 (n : ℝ) * ‖u‖) := by gcongr
                _ = ‖u‖ * (2 * max 1 (n : ℝ)) := by ring
            have hα2 : α ≤ c / (2 * max 1 (n : ℝ)) :=
              (min_le_right _ _).trans (min_le_right _ _)
            have hα_le1 : α ≤ 1 := min_le_left _ _
            have h3 : α * ‖t - x₀‖ ≤ ‖u‖ :=
              (mul_le_mul_of_nonneg_right hα2 (norm_nonneg _)).trans h2
            linarith
          have hpow_u : α ^ K * ((1 + ‖ξ‖) ^ (A + n) * (1 + ‖t - x₀‖) ^ N) ≤ (1 + ‖u‖) ^ K := by
            have hK : K = (A + n) + N := rfl
            rw [hK, pow_add α, pow_add (1 + ‖u‖), mul_mul_mul_comm, ← mul_pow, ← mul_pow]
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) hu_xi _)
              (pow_le_pow_left₀ (by positivity) hu_tx0 _) (by positivity) (by positivity)
          have hψ_le : ‖ψ u‖ ≤ Cψ * (α⁻¹) ^ K * (1 + ‖ξ‖) ^ (-((A + n : ℕ) : ℝ)) *
              (1 + ‖t - x₀‖) ^ (-(N : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast,
              Real.rpow_neg (by positivity), Real.rpow_natCast]
            have hpos_den : 0 < α ^ K * ((1 + ‖ξ‖) ^ (A + n) * (1 + ‖t - x₀‖) ^ N) := by
              positivity
            have hdec := hψ_dec u
            have hstep : (α ^ K * ((1 + ‖ξ‖) ^ (A + n) * (1 + ‖t - x₀‖) ^ N)) * ‖ψ u‖ ≤ Cψ :=
              (mul_le_mul_of_nonneg_right hpow_u (norm_nonneg _)).trans hdec
            rw [inv_pow]
            calc ‖ψ u‖ = (α ^ K * ((1 + ‖ξ‖) ^ (A + n) * (1 + ‖t - x₀‖) ^ N))⁻¹ *
                  ((α ^ K * ((1 + ‖ξ‖) ^ (A + n) * (1 + ‖t - x₀‖) ^ N)) * ‖ψ u‖) := by
                    rw [inv_mul_cancel_left₀ hpos_den.ne']
              _ ≤ (α ^ K * ((1 + ‖ξ‖) ^ (A + n) * (1 + ‖t - x₀‖) ^ N))⁻¹ * Cψ := by gcongr
              _ = Cψ * (α ^ K)⁻¹ * ((1 + ‖ξ‖) ^ (A + n))⁻¹ * ((1 + ‖t - x₀‖) ^ N)⁻¹ := by
                    simp only [mul_inv_rev]; ring
          calc ‖f t * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) * star (ψ u)‖
              = ‖f t‖ * |∏ i : Fin n, ξ i| * ‖ψ u‖ := by
                rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
                  Real.norm_of_nonneg (abs_nonneg _)]
            _ ≤ ‖f t‖ * ‖ξ‖ ^ n *
                  (Cψ * (α⁻¹) ^ K * (1 + ‖ξ‖) ^ (-((A + n : ℕ) : ℝ)) *
                    (1 + ‖t - x₀‖) ^ (-(N : ℝ))) := by gcongr
            _ = (Cψ * (α⁻¹) ^ K * ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (-((A + n : ℕ) : ℝ))) *
                  (‖f t‖ * (1 + ‖t - x₀‖) ^ (-(N : ℝ))) := by ring
            _ = (Cψ * (α⁻¹) ^ K * ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (-((A + n : ℕ) : ℝ))) *
                  ‖f t * w t‖ := by
                congr 1
                dsimp only [w]
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hint_maj : Integrable (fun t ↦
          (Cψ * (α⁻¹) ^ K * ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (-((A + n : ℕ) : ℝ))) * ‖f t * w t‖) :=
        hfw_int.norm.const_mul _
      calc ‖∫ t, f t * ((|∏ i : Fin n, ξ i| : ℝ) : ℂ) *
              star (ψ (WithLp.toLp 2 fun i : Fin n ↦ ξ i * (t i - x i)))‖
          ≤ ∫ t, (Cψ * (α⁻¹) ^ K * ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (-((A + n : ℕ) : ℝ))) *
              ‖f t * w t‖ := norm_integral_le_of_norm_le hint_maj hbound_t
        _ = (Cψ * (α⁻¹) ^ K * ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (-((A + n : ℕ) : ℝ))) *
              ∫ t, ‖f t * w t‖ := integral_const_mul _ _
        _ = C_W * ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (-((A + n : ℕ) : ℝ)) := by
              dsimp only [C_W]; ring
    -- Dominate `G` on `ball x₀ (r / 2) ×ˢ Γ_high` by a product integrable function.
    have hint_xi : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖ξ‖) ^ (-((2 * (n + 1) : ℕ) : ℝ))) :=
      integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
    have hint_ball : IntegrableOn (fun _x : EuclideanSpace ℝ (Fin n) ↦
        C_W ^ 2 * (c⁻¹) ^ n) (Metric.ball x₀ (r / 2)) :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hprod_dom : IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (C_W ^ 2 * (c⁻¹) ^ n) * (1 + ‖p.2‖) ^ (-((2 * (n + 1) : ℕ) : ℝ)))
        (Metric.ball x₀ (r / 2) ×ˢ Γ_high) := by
      have h1 : IntegrableOn
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            (C_W ^ 2 * (c⁻¹) ^ n) * (1 + ‖p.2‖) ^ (-((2 * (n + 1) : ℕ) : ℝ)))
          (Metric.ball x₀ (r / 2) ×ˢ Set.univ) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hint_ball.smul_prod hint_xi.integrableOn
      exact h1.mono_set (Set.prod_mono subset_rfl (subset_univ _))
    refine hprod_dom.mono' haesm_high ((ae_restrict_iff' hmeas_high).2 (.of_forall fun p hp ↦ ?_))
    dsimp only [G]
    rw [Real.norm_of_nonneg (by positivity)]
    have hξΓ : p.2 ∈ Γ := hp.2.1
    have hξ_gt1 : 1 < ‖p.2‖ := by
      have hnot : p.2 ∉ Metric.closedBall 0 1 := hp.2.2
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hnot
    have hW_le : ‖waveletTransform ψ f p.1 p.2‖ ≤ C_W * (1 + ‖p.2‖) ^ (-(A : ℝ)) := by
      have hpow_le : ‖p.2‖ ^ n ≤ (1 + ‖p.2‖) ^ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) n
      have hexp : (1 + ‖p.2‖) ^ (n : ℝ) * (1 + ‖p.2‖) ^ (-((A + n : ℕ) : ℝ)) =
          (1 + ‖p.2‖) ^ (-(A : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1
        push_cast
        ring
      calc ‖waveletTransform ψ f p.1 p.2‖
          ≤ C_W * ‖p.2‖ ^ n * (1 + ‖p.2‖) ^ (-((A + n : ℕ) : ℝ)) := hpt_W p.1 hp.1 p.2 hp.2
        _ ≤ C_W * (1 + ‖p.2‖) ^ (n : ℝ) * (1 + ‖p.2‖) ^ (-((A + n : ℕ) : ℝ)) := by gcongr
        _ = C_W * ((1 + ‖p.2‖) ^ (n : ℝ) * (1 + ‖p.2‖) ^ (-((A + n : ℕ) : ℝ))) := by ring
        _ = C_W * (1 + ‖p.2‖) ^ (-(A : ℝ)) := by rw [hexp]
    have hprod_inv : |∏ i : Fin n, p.2 i|⁻¹ ≤ (c⁻¹) ^ n := by
      have hc_le : c ^ n ≤ |∏ i : Fin n, p.2 i| := by
        rw [Finset.abs_prod]
        calc c ^ n = ∏ _i : Fin n, c := by simp
          _ ≤ ∏ i : Fin n, |p.2 i| :=
              Finset.prod_le_prod₀ (fun _ _ ↦ hc.le) fun i _ ↦
                (le_mul_of_one_le_right hc.le hξ_gt1.le).trans (hΓ_sep p.2 hξΓ i)
      rw [inv_pow]
      exact inv_anti₀ (pow_pos hc n) hc_le
    have hs_le : (1 + ‖p.2‖ ^ 2) ^ s ≤ (1 + ‖p.2‖) ^ ((2 * M_s : ℕ) : ℝ) := by
      calc (1 + ‖p.2‖ ^ 2) ^ s
          ≤ (1 + ‖p.2‖ ^ 2) ^ (M_s : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖p.2‖]) hMs
        _ = (1 + ‖p.2‖ ^ 2) ^ M_s := Real.rpow_natCast _ M_s
        _ ≤ ((1 + ‖p.2‖) ^ 2) ^ M_s :=
            pow_le_pow_left₀ (by positivity) (by rw [add_sq]; linarith [norm_nonneg p.2]) M_s
        _ = (1 + ‖p.2‖) ^ (2 * M_s) := by rw [← pow_mul, mul_comm]
        _ = (1 + ‖p.2‖) ^ ((2 * M_s : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    have hexp2 : (1 + ‖p.2‖) ^ (-(A : ℝ)) * (1 + ‖p.2‖) ^ (-(A : ℝ)) *
        (1 + ‖p.2‖) ^ ((2 * M_s : ℕ) : ℝ) = (1 + ‖p.2‖) ^ (-((2 * (n + 1) : ℕ) : ℝ)) := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      congr 1
      dsimp only [A]
      push_cast
      ring
    calc ‖waveletTransform ψ f p.1 p.2‖ ^ 2 * (1 + ‖p.2‖ ^ 2) ^ s * |∏ i : Fin n, p.2 i|⁻¹
        ≤ (C_W * (1 + ‖p.2‖) ^ (-(A : ℝ))) ^ 2 * (1 + ‖p.2‖) ^ ((2 * M_s : ℕ) : ℝ) *
            (c⁻¹) ^ n := by gcongr
      _ = (C_W ^ 2 * (c⁻¹) ^ n) * ((1 + ‖p.2‖) ^ (-(A : ℝ)) * (1 + ‖p.2‖) ^ (-(A : ℝ)) *
            (1 + ‖p.2‖) ^ ((2 * M_s : ℕ) : ℝ)) := by ring
      _ = (C_W ^ 2 * (c⁻¹) ^ n) * (1 + ‖p.2‖) ^ (-((2 * (n + 1) : ℕ) : ℝ)) := by rw [hexp2]

end Papers.arxiv_2502_14832

