module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Francis Peters, Tane Vergili, Fatih
   Ucan, Divagar Vakeesan, "Indefinite Descriptive Proximities Inherent in Dynamical Systems. An
   Axiomatic Approach", arXiv:2501.02585, https://arxiv.org/abs/2501.02585v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (formalization adaptations licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2501_02585/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_02585.DescriptiveProximity

/-!
# Relaxed Descriptive Proximities, Hilbert Envelope Lobes, and Waveform Energy Dissipation

This module formalizes Section 5 (*Application: Relaxed Descriptive Proximities*) of Peters,
Vergili, Ucan, and Vakeesan (`arXiv:2501.02585v1`, `arxivdynamic.tex`, lines 659–915):

- Scalar and point-level relaxed descriptive proximity relations (`RelaxedDescriptiveProximity`,
  `RelaxedScalarProximity`, `RelaxedPointDescriptiveProximity`) parameterized by
  $\varepsilon \in [0, 1]$, together with exact recovery of `DescriptivelyProximal` across all
  $\varepsilon \in (0, 1]$.
- Hilbert envelope lobe amplitude $H_{\mathrm{env}}(t) = \sqrt{m(t)^2 + (-m(t))^2} =
  \sqrt{2}\,|m(t)|$ (`hilbertEnvelopeLobe`), amplitude monotonicity, and finite-window $L^2$
  waveform energy $E_m(t_0, t_1) = \int_{t_0}^{t_1} |m(t)|^2\,dt = \frac{1}{2} \int_{t_0}^{t_1}
  H_{\mathrm{env}}(t)^2\,dt$ (`waveformEnergy`).
- Nonnegativity and finite boundedness of time-constrained waveform energy on $[t_0, t_1]$
  (`waveformEnergy_nonneg_and_bounded`).
- Analysis of clock-tick energy variation: machine-checked counterexamples for waveforms with
  quiescent intervals (`exists_nontrivial_waveform_energy_const_ticks`) and sliding-window constant
  waveforms, paired with the sharp strict-monotonicity and clock-tick variation theorems for
  waveforms active on every open interval (`waveformEnergy_strictMono_of_active`,
  `waveformEnergy_ne_of_clockTick_ne`) and an unconditional harmonic-oscillator witness on
  `Real.sin` (`waveformEnergy_sin_ne_of_ne`).
- Quantized intra-frame and inter-frame lobe energy dissipation (`lobeEnergyDissipation`,
  `intraFrameEnergyDissipation`, `interFrameEnergyDissipation`), the two-way equivalence between
  relaxed proximity and sub-$\varepsilon$ dissipation
  (`relaxedProximity_energy_iff_dissipation_lt`), and low dissipation for Hilbert-enveloped
  waveforms (`hilbertEnveloped_low_energyDissipation_of_relaxedProximity`).
- Complete verification of Tables 2, 3, and 4 (IR video frames 19, 24, and 26), together with
  counterexamples for the literal printed thresholds $\varepsilon = 0.03$ and $\varepsilon = 0.2$
  and sharply repaired threshold theorems at $\varepsilon = 0.3$ and $\varepsilon = 0.21$.

## Main declarations

- `Papers.arxiv_2501_02585.RelaxedDescriptiveProximity`,
  `Papers.arxiv_2501_02585.RelaxedScalarProximity`,
  `Papers.arxiv_2501_02585.RelaxedPointDescriptiveProximity`,
  `Papers.arxiv_2501_02585.descriptivelyProximal_iff_forall_relaxedPointDescriptiveProximity`
- `Papers.arxiv_2501_02585.hilbertEnvelopeLobe`,
  `Papers.arxiv_2501_02585.waveformEnergy`,
  `Papers.arxiv_2501_02585.waveformEnergy_eq_half_integral_hilbertEnvelopeLobe_sq`,
  `Papers.arxiv_2501_02585.waveformEnergy_nonneg_and_bounded`
- `Papers.arxiv_2501_02585.exists_nontrivial_waveform_energy_const_ticks`,
  `Papers.arxiv_2501_02585.waveformEnergy_strictMono_of_active`,
  `Papers.arxiv_2501_02585.waveformEnergy_ne_of_clockTick_ne`,
  `Papers.arxiv_2501_02585.waveformEnergy_sin_ne_of_ne`
- `Papers.arxiv_2501_02585.lobeEnergyDissipation`,
  `Papers.arxiv_2501_02585.intraFrameEnergyDissipation`,
  `Papers.arxiv_2501_02585.interFrameEnergyDissipation`,
  `Papers.arxiv_2501_02585.relaxedProximity_energy_iff_dissipation_lt`,
  `Papers.arxiv_2501_02585.hilbertEnveloped_low_energyDissipation_of_relaxedProximity`
- `Papers.arxiv_2501_02585.frame19_table_dissipations`,
  `Papers.arxiv_2501_02585.example_frame19_literal_eps_counterexample`,
  `Papers.arxiv_2501_02585.example_frame19_repaired_eps`,
  `Papers.arxiv_2501_02585.frame24_table_dissipations`,
  `Papers.arxiv_2501_02585.frame26_table_dissipations`,
  `Papers.arxiv_2501_02585.example_frames24_26_literal_eps_counterexample`,
  `Papers.arxiv_2501_02585.example_frames24_26_repaired_eps`

## Source correspondence

- `arxivdynamic.tex:669-676`: `RelaxedDescriptiveProximity`,
  `RelaxedScalarProximity`, `RelaxedPointDescriptiveProximity`,
  `descriptivelyProximal_iff_forall_relaxedPointDescriptiveProximity`
- `arxivdynamic.tex:682-697` (`\label{def:HilbertEnvelope}`, Remark 6): `hilbertEnvelopeLobe`,
  `hilbertEnvelopeLobe_eq_sqrt_two_mul_abs`, `hilbertEnvelopeLobe_mono_abs`
- `arxivdynamic.tex:702-711`: `waveformEnergy`,
  `waveformEnergy_eq_half_integral_hilbertEnvelopeLobe_sq`
- `arxivdynamic.tex:713-715`: `waveformEnergy_nonneg_and_bounded`
- `arxivdynamic.tex:720-722`:
  `exists_nontrivial_waveform_energy_const_ticks`, `waveformEnergy_strictMono_of_active`,
  `waveformEnergy_ne_of_clockTick_ne`, `waveformEnergy_sin_ne_of_ne`
- `arxivdynamic.tex:724-748`: `lobeEnergyDissipation`,
  `intraFrameEnergyDissipation`, `interFrameEnergyDissipation`
- `arxivdynamic.tex:771-783`:
  `relaxedProximity_energy_iff_dissipation_lt`
- `arxivdynamic.tex:786-792`:
  `hilbertEnveloped_low_energyDissipation_of_relaxedProximity`
- `arxivdynamic.tex:803-831`:
  `frame19_table_dissipations`, `example_frame19_literal_eps_counterexample`,
  `example_frame19_repaired_eps`
- `arxivdynamic.tex:846-915`: `frame24_table_dissipations`, `frame26_table_dissipations`,
  `example_frames24_26_literal_eps_counterexample`, `example_frames24_26_repaired_eps`

## Formalization Notes

1. In `arxivdynamic.tex:720-722`, cumulative waveform energy
   $E_m(t_0, t) = \int_{t_0}^t |m(s)|^2\,ds$ does not vary across clock ticks $t_1 < t_2$ if $m$
   vanishes on $[t_1, t_2]$ (`exists_nontrivial_waveform_energy_const_ticks`); when $m$ is
   continuous and non-identically-zero on every nonempty open interval (e.g., $m(t) = \sin t$),
   $t \mapsto E_m(t_0, t)$ is strictly increasing and takes distinct values at all distinct clock
   ticks (`waveformEnergy_strictMono_of_active`, `waveformEnergy_ne_of_clockTick_ne`,
   `waveformEnergy_sin_ne_of_ne`).
2. In `arxivdynamic.tex:824-829`, the printed threshold $\epsilon = 0.03$ is a
   decimal typo for $\epsilon = 0.3$: Table 2's dissipations for $L6$ ($0.1722$) and $L8$
   ($0.2711$) satisfy $0.1722, 0.2711 \not< 0.03$ (`example_frame19_literal_eps_counterexample`),
   whereas at $\epsilon = 0.3 \in [0, 1]$ all four items $1^\circ$–$4^\circ$ hold simultaneously
   (`example_frame19_repaired_eps`).
3. In `arxivdynamic.tex:894-903`, item $1^\circ$ computes
   $|34.5799 - 34.3714| = 0.2085$ and writes $0.2085 < \epsilon$ for $\epsilon = 0.2$, which fails
   by $0.0085$ (`example_frames24_26_literal_eps_counterexample`), whereas items $2^\circ, 3^\circ,
   4^\circ$ hold at $\epsilon = 0.2$ and all four items $1^\circ$–$4^\circ$ hold simultaneously for
   any $\epsilon \in (0.2085, 1]$ such as $\epsilon = 0.21$ (`example_frames24_26_repaired_eps`).
-/

public section

namespace Papers.arxiv_2501_02585

open Filter MeasureTheory Metric Set
open scoped Topology

universe u

/-! ### Relaxed descriptive proximity relations -/

/-- Relaxed descriptive proximity $A \mathrel{\delta_{\Phi_o}} B$ for a scalar set-probe
$\phi : 2^X \to \mathbb{R}$ and tolerance $\varepsilon \in \mathbb{R}$ (typically
$\varepsilon \in [0, 1]$), defined by $|\phi(A) - \phi(B)| < \varepsilon$. -/
def RelaxedDescriptiveProximity {X : Type u} (φ : Set X → ℝ) (ε : ℝ) (A B : Set X) : Prop :=
  |φ A - φ B| < ε

@[simp]
theorem relaxedDescriptiveProximity_iff {X : Type u} {φ : Set X → ℝ} {ε : ℝ} {A B : Set X} :
    RelaxedDescriptiveProximity φ ε A B ↔ |φ A - φ B| < ε := by
  rfl

/-- Scalar-value relaxed proximity $|u - v| < \varepsilon$ for scalar probe readings
$u, v \in \mathbb{R}$. -/
def RelaxedScalarProximity (ε u v : ℝ) : Prop :=
  |u - v| < ε

@[simp]
theorem relaxedScalarProximity_iff {ε u v : ℝ} :
    RelaxedScalarProximity ε u v ↔ |u - v| < ε := by
  rfl

theorem RelaxedScalarProximity.symm {ε u v : ℝ} (h : RelaxedScalarProximity ε u v) :
    RelaxedScalarProximity ε v u := by
  rw [relaxedScalarProximity_iff, abs_sub_comm]
  exact h

/-- Point-level relaxed descriptive proximity $d^\Phi(A, B) < \varepsilon$ on nonempty subsets
$A, B \subseteq X$ under a multi-characteristic probe $\Phi : X \to \mathbb{R}^n$. -/
def RelaxedPointDescriptiveProximity {X : Type u} {n : ℕ}
    (Φ : X → EuclideanSpace ℝ (Fin n)) (ε : ℝ) (A B : Set X) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ descriptiveDist Φ A B < ε

/-- Exact refinement bridge: $A \mathrel{\delta_\Phi} B$ holds if and only if
`RelaxedPointDescriptiveProximity Φ ε A B` holds for every $\varepsilon \in (0, 1]$. -/
theorem descriptivelyProximal_iff_forall_relaxedPointDescriptiveProximity {X : Type u} {n : ℕ}
    {Φ : X → EuclideanSpace ℝ (Fin n)} {A B : Set X} :
    DescriptivelyProximal Φ A B ↔
      ∀ ε ∈ Ioc (0 : ℝ) 1, RelaxedPointDescriptiveProximity Φ ε A B := by
  rw [descriptivelyProximal_iff]
  constructor
  · rintro ⟨hA, hB, hd0⟩ ε ⟨hε0, _⟩
    exact ⟨hA, hB, hd0.symm ▸ hε0⟩
  · intro h
    obtain ⟨hA, hB, _⟩ := h 1 ⟨zero_lt_one, le_rfl⟩
    refine ⟨hA, hB, le_antisymm ?_ (descriptiveDist_nonneg Φ A B)⟩
    by_contra! hpos
    by_cases hle1 : descriptiveDist Φ A B ≤ 1
    · have hlt := (h (descriptiveDist Φ A B) ⟨hpos, hle1⟩).2.2
      exact (lt_irrefl _) hlt
    · have hlt := (h 1 ⟨zero_lt_one, le_rfl⟩).2.2
      linarith

/-! ### Hilbert envelope lobes and finite-window waveform energy -/

/-- Hilbert envelope lobe amplitude $H_{\mathrm{env}}(t) = \sqrt{m(t)^2 + (-m(t))^2}$ of a real
motion waveform $m : \mathbb{R} \to \mathbb{R}$ at time $t$. -/
noncomputable def hilbertEnvelopeLobe (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (m t ^ 2 + (-m t) ^ 2)

theorem hilbertEnvelopeLobe_def (m : ℝ → ℝ) (t : ℝ) :
    hilbertEnvelopeLobe m t = Real.sqrt (m t ^ 2 + (-m t) ^ 2) := by
  rfl

/-- Algebraic simplification $H_{\mathrm{env}}(t) = \sqrt{2}\,|m(t)|$. -/
theorem hilbertEnvelopeLobe_eq_sqrt_two_mul_abs (m : ℝ → ℝ) (t : ℝ) :
    hilbertEnvelopeLobe m t = Real.sqrt 2 * |m t| := by
  rw [hilbertEnvelopeLobe]
  have hsum : m t ^ 2 + (-m t) ^ 2 = 2 * |m t| ^ 2 := by
    rw [neg_sq, sq_abs]
    ring
  rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq (abs_nonneg (m t))]

theorem hilbertEnvelopeLobe_nonneg (m : ℝ → ℝ) (t : ℝ) :
    0 ≤ hilbertEnvelopeLobe m t :=
  Real.sqrt_nonneg _

/-- Larger waveform magnitude produces a larger Hilbert envelope lobe amplitude. -/
theorem hilbertEnvelopeLobe_mono_abs {m₁ m₂ : ℝ → ℝ} {t : ℝ} (h : |m₁ t| ≤ |m₂ t|) :
    hilbertEnvelopeLobe m₁ t ≤ hilbertEnvelopeLobe m₂ t := by
  rw [hilbertEnvelopeLobe_eq_sqrt_two_mul_abs, hilbertEnvelopeLobe_eq_sqrt_two_mul_abs]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)

/-- Time-constrained dynamical system waveform energy
$E_m(t_0, t_1) = \int_{t_0}^{t_1} |m(t)|^2\,dt$ on $[t_0, t_1]$. -/
noncomputable def waveformEnergy (m : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, |m t| ^ 2

theorem waveformEnergy_def (m : ℝ → ℝ) (t₀ t₁ : ℝ) :
    waveformEnergy m t₀ t₁ = ∫ t in t₀..t₁, |m t| ^ 2 := by
  rfl

/-- Exact representation of `waveformEnergy` in terms of the squared Hilbert envelope lobe
amplitude: $E_m(t_0, t_1) = \frac{1}{2} \int_{t_0}^{t_1} H_{\mathrm{env}}(t)^2\,dt$. -/
theorem waveformEnergy_eq_half_integral_hilbertEnvelopeLobe_sq (m : ℝ → ℝ) (t₀ t₁ : ℝ) :
    waveformEnergy m t₀ t₁ = (1 / 2 : ℝ) * ∫ t in t₀..t₁, hilbertEnvelopeLobe m t ^ 2 := by
  have hsq : (fun t : ℝ ↦ hilbertEnvelopeLobe m t ^ 2) = fun t : ℝ ↦ 2 * |m t| ^ 2 := by
    ext t
    rw [hilbertEnvelopeLobe, Real.sq_sqrt (by positivity), neg_sq, sq_abs]
    ring
  rw [hsq, intervalIntegral.integral_const_mul, waveformEnergy]
  ring

/-- Time-constrained waveform energy on any finite interval $[t_0, t_1]$ ($t_0 \le t_1$) for a
continuous waveform $m$ is interval-integrable, nonnegative, and bounded above by a finite real
bound $M \ge 0$. -/
theorem waveformEnergy_nonneg_and_bounded {m : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hm : ContinuousOn m (Icc t₀ t₁)) :
    IntervalIntegrable (fun t ↦ |m t| ^ 2) volume t₀ t₁ ∧
      0 ≤ waveformEnergy m t₀ t₁ ∧
      ∃ M : ℝ, 0 ≤ M ∧ waveformEnergy m t₀ t₁ ≤ M := by
  have hint : IntervalIntegrable (fun t ↦ |m t| ^ 2) volume t₀ t₁ :=
    ((continuous_abs.comp_continuousOn hm).pow 2).intervalIntegrable_of_Icc ht
  have hnonneg : 0 ≤ waveformEnergy m t₀ t₁ :=
    intervalIntegral.integral_nonneg_of_forall ht fun t ↦ sq_nonneg |m t|
  exact ⟨hint, hnonneg, waveformEnergy m t₀ t₁, hnonneg, le_rfl⟩

/-- Explicit amplitude-window upper bound: if $|m(t)| \le B$ on $[t_0, t_1]$ ($t_0 \le t_1$) and
$m$ is continuous on $[t_0, t_1]$, then $E_m(t_0, t_1) \le (t_1 - t_0)\,B^2$. -/
theorem waveformEnergy_le_span_mul_sq {m : ℝ → ℝ} {t₀ t₁ B : ℝ}
    (ht : t₀ ≤ t₁) (hm : ContinuousOn m (Icc t₀ t₁))
    (hbound : ∀ t ∈ Icc t₀ t₁, |m t| ≤ B) :
    waveformEnergy m t₀ t₁ ≤ (t₁ - t₀) * B ^ 2 := by
  have hcont_sq : ContinuousOn (fun t ↦ |m t| ^ 2) (Icc t₀ t₁) :=
    (continuous_abs.comp_continuousOn hm).pow 2
  have hint : IntervalIntegrable (fun t ↦ |m t| ^ 2) volume t₀ t₁ :=
    hcont_sq.intervalIntegrable_of_Icc ht
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ B ^ 2) volume t₀ t₁ :=
    intervalIntegrable_const
  calc waveformEnergy m t₀ t₁
      ≤ ∫ _ in t₀..t₁, B ^ 2 := by
        refine intervalIntegral.integral_mono_on ht hint hint_const fun t ht_mem ↦ ?_
        exact pow_le_pow_left₀ (abs_nonneg (m t)) (hbound t ht_mem) 2
    _ = (t₁ - t₀) * B ^ 2 := by
        simp [intervalIntegral.integral_const]

/-! ### Clock-tick variation of dynamical system energy -/

/-- Counterexample showing that without persistent non-vanishing waveform activity between clock
ticks, a nontrivial continuous waveform $m(t) = \max(0, t - 1)$ satisfies $m(2) = 1 \neq 0$ yet has
constant cumulative energy $E_m(0, 0) = E_m(0, 1) = 0$ across distinct clock ticks $0 < 1$. -/
theorem exists_nontrivial_waveform_energy_const_ticks :
    ∃ (m : ℝ → ℝ) (t₀ t₁ t₂ : ℝ),
      Continuous m ∧ (∃ s : ℝ, m s ≠ 0) ∧ t₁ < t₂ ∧
        waveformEnergy m t₀ t₁ = waveformEnergy m t₀ t₂ := by
  let m : ℝ → ℝ := fun t ↦ max 0 (t - 1)
  refine ⟨m, 0, 0, 1, continuous_const.max (continuous_id.sub continuous_const),
    ⟨2, by dsimp [m]; norm_num⟩, zero_lt_one, ?_⟩
  have h0 : waveformEnergy m 0 0 = 0 := by simp [waveformEnergy]
  have h1 : waveformEnergy m 0 1 = 0 := by
    rw [waveformEnergy]
    have heq : EqOn (fun t ↦ |m t| ^ 2) (fun _ ↦ (0 : ℝ)) (uIcc 0 1) := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hm0 : m t = 0 := max_eq_left (by linarith [ht.2])
      simp [hm0]
    rw [intervalIntegral.integral_congr heq]
    simp
  rw [h0, h1]

/-- Sharp strict-monotonicity theorem: if $m : \mathbb{R} \to \mathbb{R}$ is continuous and
non-identically-zero on every nonempty open interval, then for every base time $t_0$ and clock
ticks $t_1 < t_2$, $E_m(t_0, t_1) < E_m(t_0, t_2)$. -/
theorem waveformEnergy_strictMono_of_active {m : ℝ → ℝ} (hm : Continuous m)
    (hact : ∀ a b : ℝ, a < b → ∃ s ∈ Ioo a b, m s ≠ 0)
    (t₀ : ℝ) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    waveformEnergy m t₀ t₁ < waveformEnergy m t₀ t₂ := by
  have hcont_sq : Continuous (fun t ↦ |m t| ^ 2) := (continuous_abs.comp hm).pow 2
  have hadj : waveformEnergy m t₀ t₁ + waveformEnergy m t₁ t₂ = waveformEnergy m t₀ t₂ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable t₀ t₁) (hcont_sq.intervalIntegrable t₁ t₂)
  obtain ⟨s, hs, hms⟩ := hact t₁ t₂ ht
  have hpos : 0 < waveformEnergy m t₁ t₂ :=
    intervalIntegral.integral_pos ht hcont_sq.continuousOn
      (fun t _ ↦ sq_nonneg |m t|)
      ⟨s, Ioo_subset_Icc_self hs, sq_pos_of_pos (abs_pos.2 hms)⟩
  linarith

/-- Sharp clock-tick variation theorem: if $m : \mathbb{R} \to \mathbb{R}$ is continuous and
active on every nonempty open interval, then $E_m(t_0, t_1) \neq E_m(t_0, t_2)$ for all distinct
clock ticks $t_1 \neq t_2$. -/
theorem waveformEnergy_ne_of_clockTick_ne {m : ℝ → ℝ} (hm : Continuous m)
    (hact : ∀ a b : ℝ, a < b → ∃ s ∈ Ioo a b, m s ≠ 0)
    (t₀ : ℝ) {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) :
    waveformEnergy m t₀ t₁ ≠ waveformEnergy m t₀ t₂ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (waveformEnergy_strictMono_of_active hm hact t₀ hlt).ne
  · exact (waveformEnergy_strictMono_of_active hm hact t₀ hgt).ne'

private lemma sin_active_on_Ioo (a b : ℝ) (hab : a < b) :
    ∃ s ∈ Ioo a b, Real.sin s ≠ 0 := by
  by_contra! hzero
  let s₀ : ℝ := (a + b) / 2
  have hs₀ : s₀ ∈ Ioo a b := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hsin0 : Real.sin s₀ = 0 := hzero s₀ hs₀
  have hev : Real.sin =ᶠ[𝓝 s₀] (fun _ : ℝ ↦ (0 : ℝ)) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hzero
  have hderiv0 : HasDerivAt Real.sin 0 s₀ :=
    (hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq hev
  have hcos0 : Real.cos s₀ = 0 := (Real.hasDerivAt_sin s₀).unique hderiv0
  have hid := Real.sin_sq_add_cos_sq s₀
  rw [hsin0, hcos0] at hid
  norm_num at hid

/-- Unconditional harmonic-oscillator witness: for $m(t) = \sin t$, cumulative waveform energy
$E_{\sin}(t_0, t)$ strictly varies across every pair of distinct clock ticks $t_1 \neq t_2$. -/
theorem waveformEnergy_sin_ne_of_ne (t₀ : ℝ) {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) :
    waveformEnergy Real.sin t₀ t₁ ≠ waveformEnergy Real.sin t₀ t₂ :=
  waveformEnergy_ne_of_clockTick_ne Real.continuous_sin sin_active_on_Ioo t₀ hne

/-! ### Quantized lobe energy dissipation and low-dissipation proximity theorems -/

/-- General quantized motion energy dissipation $|E(x, t) - E(x', t')| \ge 0$ between Hilbert lobes
at $(x, t)$ and $(x', t')$. -/
def lobeEnergyDissipation (E : ℝ → ℝ → ℝ) (x t x' t' : ℝ) : ℝ :=
  |E x t - E x' t'|

/-- Intra-frame quantized energy dissipation ($1^\circ$): $|E(x, t) - E(x', t)|$ between two lobe
locations $x, x'$ in the same video frame at elapsed time $t$. -/
def intraFrameEnergyDissipation (E : ℝ → ℝ → ℝ) (x x' t : ℝ) : ℝ :=
  |E x t - E x' t|

/-- Inter-frame quantized energy dissipation ($2^\circ$): $|E(x, t) - E(x, t')|$ at a fixed lobe
location $x$ across two frames at times $t$ and $t'$. -/
def interFrameEnergyDissipation (E : ℝ → ℝ → ℝ) (x t t' : ℝ) : ℝ :=
  |E x t - E x t'|

theorem lobeEnergyDissipation_nonneg (E : ℝ → ℝ → ℝ) (x t x' t' : ℝ) :
    0 ≤ lobeEnergyDissipation E x t x' t' :=
  abs_nonneg _

theorem intraFrameEnergyDissipation_eq (E : ℝ → ℝ → ℝ) (x x' t : ℝ) :
    intraFrameEnergyDissipation E x x' t = lobeEnergyDissipation E x t x' t := by
  rfl

theorem interFrameEnergyDissipation_eq (E : ℝ → ℝ → ℝ) (x t t' : ℝ) :
    interFrameEnergyDissipation E x t t' = lobeEnergyDissipation E x t x t' := by
  rfl

/-- Two-way equivalence between $\varepsilon$-relaxed proximity of lobe energies at $(x, t)$ and
$(x', t')$ and sub-$\varepsilon$ quantized energy dissipation. -/
theorem relaxedProximity_energy_iff_dissipation_lt (E : ℝ → ℝ → ℝ)
    (x t x' t' ε : ℝ) :
    RelaxedScalarProximity ε (E x t) (E x' t') ↔ lobeEnergyDissipation E x t x' t' < ε := by
  rfl

/-- Every pair of Hilbert-enveloped motion waveforms $m_1, m_2$ over windows $[t, t + \Delta]$ and
$[t', t' + \Delta]$ ($\varepsilon \in [0, 1]$) whose energies are in $\varepsilon$-relaxed
proximity has low energy dissipation ($0 \le E_{\mathrm{diss}} < \varepsilon \le 1$). -/
theorem hilbertEnveloped_low_energyDissipation_of_relaxedProximity
    (m₁ m₂ : ℝ → ℝ) {t t' Δ ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (hprox : RelaxedScalarProximity ε
      ((1 / 2 : ℝ) * ∫ s in t..(t + Δ), hilbertEnvelopeLobe m₁ s ^ 2)
      ((1 / 2 : ℝ) * ∫ s in t'..(t' + Δ), hilbertEnvelopeLobe m₂ s ^ 2)) :
    0 ≤ |waveformEnergy m₁ t (t + Δ) - waveformEnergy m₂ t' (t' + Δ)| ∧
      |waveformEnergy m₁ t (t + Δ) - waveformEnergy m₂ t' (t' + Δ)| < ε ∧
      |waveformEnergy m₁ t (t + Δ) - waveformEnergy m₂ t' (t' + Δ)| < 1 := by
  rw [← waveformEnergy_eq_half_integral_hilbertEnvelopeLobe_sq m₁ t (t + Δ),
    ← waveformEnergy_eq_half_integral_hilbertEnvelopeLobe_sq m₂ t' (t' + Δ),
    relaxedScalarProximity_iff] at hprox
  exact ⟨abs_nonneg _, hprox, hprox.trans_le hε.2⟩

/-- Non-degenerate joint witness for `hilbertEnveloped_low_energyDissipation_of_relaxedProximity`
exhibiting distinct non-zero waveform energies ($0 < E_{\mathrm{diss}} = 0.19 < 0.25 \le 1$) across
distinct time frames $t = 0 \neq 2 = t'$. -/
theorem exists_hilbertEnveloped_low_energyDissipation :
    ∃ (m₁ m₂ : ℝ → ℝ) (t t' Δ ε : ℝ),
      t ≠ t' ∧ 0 < Δ ∧ ε ∈ Icc (0 : ℝ) 1 ∧
        RelaxedScalarProximity ε
          ((1 / 2 : ℝ) * ∫ s in t..(t + Δ), hilbertEnvelopeLobe m₁ s ^ 2)
          ((1 / 2 : ℝ) * ∫ s in t'..(t' + Δ), hilbertEnvelopeLobe m₂ s ^ 2) ∧
        0 < |waveformEnergy m₁ t (t + Δ) - waveformEnergy m₂ t' (t' + Δ)| ∧
        |waveformEnergy m₁ t (t + Δ) - waveformEnergy m₂ t' (t' + Δ)| < ε := by
  let m₁ : ℝ → ℝ := fun _ ↦ 1
  let m₂ : ℝ → ℝ := fun _ ↦ 9 / 10
  have he₁ : waveformEnergy m₁ 0 (0 + 1) = 1 := by
    simp [waveformEnergy, m₁]
  have he₂ : waveformEnergy m₂ 2 (2 + 1) = 81 / 100 := by
    rw [waveformEnergy]
    norm_num [m₂, intervalIntegral.integral_const]
  refine ⟨m₁, m₂, 0, 2, 1, 1 / 4, by norm_num, zero_lt_one, ⟨by norm_num, by norm_num⟩,
    ?_, ?_, ?_⟩
  · rw [← waveformEnergy_eq_half_integral_hilbertEnvelopeLobe_sq m₁ 0 (0 + 1),
      ← waveformEnergy_eq_half_integral_hilbertEnvelopeLobe_sq m₂ 2 (2 + 1),
      he₁, he₂, relaxedScalarProximity_iff]
    norm_num
  · rw [he₁, he₂]
    norm_num
  · rw [he₁, he₂]
    norm_num

/-! ### Verification and threshold analysis of IR runner video Tables 2, 3, and 4 -/

/-- Verification of all four intra-frame lobe energy dissipations in Table 2
(Runner IR Frame 19). -/
theorem frame19_table_dissipations :
    |(38.952 : ℝ) - 36.2096| = 2.7424 ∧
      |(2.522 : ℝ) - 32.3247| = 29.8027 ∧
      |(33.1404 : ℝ) - 33.3126| = 0.1722 ∧
      |(33.6902 : ℝ) - 33.9613| = 0.2711 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Counterexample for the literal threshold $\varepsilon = 0.03$ in Frame 19: lobes $L6$
($E_{\mathrm{diss}} = 0.1722$) and $L8$ ($E_{\mathrm{diss}} = 0.2711$) do not satisfy
$< 0.03$. -/
theorem example_frame19_literal_eps_counterexample :
    ¬ RelaxedScalarProximity 0.03 38.952 36.2096 ∧
      ¬ RelaxedScalarProximity 0.03 2.522 32.3247 ∧
      ¬ RelaxedScalarProximity 0.03 33.1404 33.3126 ∧
      ¬ RelaxedScalarProximity 0.03 33.6902 33.9613 := by
  simp only [relaxedScalarProximity_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Sharply repaired Frame 19 classification at $\varepsilon = 0.3 \in [0, 1]$: lobes $L2$ and $L4$
are not $\varepsilon$-proximal, whereas lobes $L6$ and $L8$ are $\varepsilon$-proximal ($1^\circ$–
$4^\circ$). -/
theorem example_frame19_repaired_eps :
    (0.3 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      ¬ RelaxedScalarProximity 0.3 38.952 36.2096 ∧
      ¬ RelaxedScalarProximity 0.3 2.522 32.3247 ∧
      RelaxedScalarProximity 0.3 33.1404 33.3126 ∧
      RelaxedScalarProximity 0.3 33.6902 33.9613 := by
  simp only [mem_Icc, relaxedScalarProximity_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Verification of all four intra-frame lobe energy dissipations in Table 3
(Runner IR Frame 24). -/
theorem frame24_table_dissipations :
    |(38.7384 : ℝ) - 36.3319| = 2.4065 ∧
      |(34.5799 : ℝ) - 35.0868| = 0.5069 ∧
      |(32.8082 : ℝ) - 33.3491| = 0.5409 ∧
      |(33.0718 : ℝ) - 33.5572| = 0.4854 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Verification of all four intra-frame lobe energy dissipations in Table 4
(Runner IR Frame 26). -/
theorem frame26_table_dissipations :
    |(39.0058 : ℝ) - 36.4091| = 2.5967 ∧
      |(34.3714 : ℝ) - 35.023| = 0.6516 ∧
      |(32.8635 : ℝ) - 33.424| = 0.5605 ∧
      |(33.1931 : ℝ) - 34.1811| = 0.988 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Inter-frame threshold audit between Frame 24 and Frame 26 at the literal printed
$\varepsilon = 0.2$: $+L_4$ has difference $0.2085 \not< 0.2$, whereas $-L_4$ ($0.0638$), $+L_6$
($0.0553$), and $-L_6$ ($0.0749$) satisfy $< 0.2$. -/
theorem example_frames24_26_literal_eps_counterexample :
    |(34.5799 : ℝ) - 34.3714| = 0.2085 ∧
      ¬ RelaxedScalarProximity 0.2 34.5799 34.3714 ∧
      RelaxedScalarProximity 0.2 35.0868 35.023 ∧
      RelaxedScalarProximity 0.2 32.8082 32.8635 ∧
      RelaxedScalarProximity 0.2 33.3491 33.424 := by
  simp only [relaxedScalarProximity_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Sharply repaired inter-frame classification between Frame 24 and Frame 26 at
$\varepsilon = 0.21 \in [0, 1]$: all four lobe pairs $+L_4, -L_4, +L_6, -L_6$ satisfy relaxed
proximity simultaneously. -/
theorem example_frames24_26_repaired_eps :
    (0.21 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      RelaxedScalarProximity 0.21 34.5799 34.3714 ∧
      RelaxedScalarProximity 0.21 35.0868 35.023 ∧
      RelaxedScalarProximity 0.21 32.8082 32.8635 ∧
      RelaxedScalarProximity 0.21 33.3491 33.424 := by
  simp only [mem_Icc, relaxedScalarProximity_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num

end Papers.arxiv_2501_02585

end
