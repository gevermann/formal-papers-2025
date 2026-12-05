module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Lapo, Samuele Mosso,
   J. Nathan Kutz, "Phasor notation of Dynamic Mode Decomposition",
   arXiv:2509.03183 (v1), https://arxiv.org/abs/2509.03183v1.
   Original paper copyright (c) 2025 Karl Lapo, Samuele Mosso, J. Nathan Kutz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2509_03183.MrCostsBands
public import Papers.arxiv_2509_03183.TransientWavePacket

/-!
# mrCOSTS Two-Window Asymptotics and Local Transient Wave-Packet Decomposition

Formalization of the two-window multi-resolution Coherent Spatiotemporal Scale-separation (mrCOSTS)
non-exactness witness, exponential decay crossover and $t \to \infty$ dominance theorems, and
local frozen-envelope phasor decomposition of the translating transient Gaussian wave packet from
Subsections 4.1–4.3 of Karl Lapo, Samuele Mosso, and J. Nathan Kutz, *Phasor notation of Dynamic
Mode Decomposition* (`arXiv:2509.03183v1`), proved under standard Lean axioms in
`namespace Papers.arxiv_2509_03183`.

## Main declarations

- **Two-window `MrCostsIndex` band infrastructure & non-exactness witness**:
  `twoWindowBand`, `twoWindowBand_def`, `twoWindowBand_nonempty`, `sum_twoWindowBand`,
  `isBandConjugatePaired_twoWindowBand`, `nonExactWindowOneMode`, `nonExactWindowTwoMode`,
  `nonExactModes`, `nonExactModes_isBandConjugatePaired`, `nonExactModes_amplitude_pos`,
  `nonExactModes_bandPhasorSum_ne_mul`.
- **Two-window exponential decay crossover & asymptotic dominance**:
  `DmdMode.exp_mul_amplitude_lt_iff`, `DmdMode.exp_mul_amplitude_lt_of_lt`,
  `bandAmplitude_window1_lt_window2_iff`, `bandAmplitude_window1_lt_window2_of_lt`,
  `tendsto_bandSpatialPattern_pair_atTop`, `tendsto_bandWaveform_pair_sub_atTop`,
  `tendsto_bandSpatialPattern_twoWindowBand_atTop`,
  `tendsto_bandWaveform_twoWindowBand_sub_atTop`, `twoWindowFastDecayMode`,
  `twoWindowNeutralMode`, `twoWindowModes`, `twoWindowModes_summary`.
- **Local frozen-envelope phasor decomposition of `transientWavePacket`**:
  `transientLocalMode`, `transientLocalMode_def`, `transientBandModes`,
  `transientBandModes_def`, `transientBandModes_zero`, `transientBandModes_one`,
  `transientLocalMode_growthRate`, `transientLocalMode_angularFreq`,
  `transientLocalMode_amplitude`, `transientLocalMode_eval_add_conj_eval`,
  `transientLocalMode_spatialPattern`, `transientLocalMode_waveform`,
  `transientBandModes_isBandConjugatePaired`, `transientBandModes_bandAmplitude`,
  `transientBandModes_bandSpatialPattern`, `transientBandModes_bandWaveform`,
  `transientBandModes_mul_eq_transientWavePacket`, `transientBandModes_bandAmplitude_half`.

## Source correspondence

Anchored to `main_article_arxiv.tex` (`arXiv:2509.03183v1`):
- Subsection 4.1, overlapping-window rapid-decay dominance (line 300):
  `DmdMode.exp_mul_amplitude_lt_iff`, `DmdMode.exp_mul_amplitude_lt_of_lt`,
  `bandAmplitude_window1_lt_window2_iff`, `bandAmplitude_window1_lt_window2_of_lt`,
  `tendsto_bandSpatialPattern_pair_atTop`, `tendsto_bandWaveform_pair_sub_atTop`,
  `tendsto_bandSpatialPattern_twoWindowBand_atTop`,
  `tendsto_bandWaveform_twoWindowBand_sub_atTop`, `twoWindowModes_summary`.
- Subsection 4.1, slow-variation product approximation versus exact superposition (line 302):
  `twoWindowBand`, `nonExactModes`, `nonExactModes_bandPhasorSum_ne_mul`.
- Subsections 4.2–4.3, `\label{eq:transient}` and local frozen-envelope separation
  (lines 326–333, 349–357): `transientLocalMode`, `transientBandModes`,
  `transientLocalMode_eval_add_conj_eval`, `transientBandModes_bandAmplitude`,
  `transientBandModes_bandSpatialPattern`, `transientBandModes_bandWaveform`,
  `transientBandModes_mul_eq_transientWavePacket`, `transientBandModes_bandAmplitude_half`.
-/

public section

namespace Papers.arxiv_2509_03183

/-! ### 1. Two-Window `MrCostsIndex` Band Infrastructure & Non-Exactness Witness -/

/-- Canonical four-element mrCOSTS band on `MrCostsIndex` comprising conjugate rank pairs
`(1, 1, 0)` and `(2, 1, 0)` in window `k = 1` together with `(1, 2, 0)` and `(2, 2, 0)` in
window `k = 2` at level `ℓ = 0`. -/
def twoWindowBand : Finset MrCostsIndex :=
  {(1, 1, 0), (2, 1, 0), (1, 2, 0), (2, 2, 0)}

/-- Definitional unfolding of `twoWindowBand`. -/
theorem twoWindowBand_def :
    twoWindowBand =
      ({(1, 1, 0), (2, 1, 0), (1, 2, 0), (2, 2, 0)} : Finset MrCostsIndex) := by rfl

/-- `twoWindowBand` is nonempty. -/
theorem twoWindowBand_nonempty : twoWindowBand.Nonempty :=
  ⟨(1, 1, 0), by simp [twoWindowBand_def]⟩

/-- Explicit four-term expansion of any sum over `twoWindowBand`. -/
theorem sum_twoWindowBand {M : Type*} [AddCommMonoid M] (f : MrCostsIndex → M) :
    ∑ m ∈ twoWindowBand, f m = f (1, 1, 0) + f (2, 1, 0) + f (1, 2, 0) + f (2, 2, 0) := by
  rw [twoWindowBand_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private lemma twoWindowBand_eq_union :
    twoWindowBand =
      ({(1, 1, 0), (2, 1, 0)} : Finset MrCostsIndex) ∪ {(1, 2, 0), (2, 2, 0)} := by
  decide

/-- Any mode family on `MrCostsIndex` pairing `(2, 1, 0)` with `(1, 1, 0)` and `(2, 2, 0)` with
`(1, 2, 0)` makes `twoWindowBand` conjugate-paired. -/
theorem isBandConjugatePaired_twoWindowBand {X : Type*} {modes : MrCostsIndex → DmdMode X}
    (hconj₁ : modes (2, 1, 0) = (modes (1, 1, 0)).conj)
    (hconj₂ : modes (2, 2, 0) = (modes (1, 2, 0)).conj) :
    IsBandConjugatePaired twoWindowBand modes := by
  rw [twoWindowBand_eq_union]
  exact (isBandConjugatePaired_pair hconj₁).union_of_disjoint
    (isBandConjugatePaired_pair hconj₂) (by decide)

private lemma forall_mem_twoWindowBand {P : MrCostsIndex → Prop} :
    (∀ m ∈ twoWindowBand, P m) ↔ P (1, 1, 0) ∧ P (2, 1, 0) ∧ P (1, 2, 0) ∧ P (2, 2, 0) := by
  simp [twoWindowBand_def]

/-- Base window-1 mode for the non-exactness witness on `ℝ`: spatial mode $2 + x^2$, eigenvalue
$i$, and unit amplitude. -/
def nonExactWindowOneMode : DmdMode ℝ where
  spatialMode := fun x ↦ ((2 + x ^ 2 : ℝ) : ℂ)
  eigenvalue := Complex.I
  amplitude := 1

/-- Base window-2 mode for the non-exactness witness on `ℝ`: spatial mode $i (1 + x^2)$,
eigenvalue $i$, and unit amplitude. -/
def nonExactWindowTwoMode : DmdMode ℝ where
  spatialMode := fun x ↦ Complex.I * ((1 + x ^ 2 : ℝ) : ℂ)
  eigenvalue := Complex.I
  amplitude := 1

/-- Concrete conjugate-paired two-window mode family on `MrCostsIndex` and spatial domain `ℝ` whose
spatial patterns and waveforms both vary across windows `k = 1` and `k = 2`. -/
def nonExactModes : MrCostsIndex → DmdMode ℝ
  | (1, 1, 0) => nonExactWindowOneMode
  | (2, 1, 0) => nonExactWindowOneMode.conj
  | (1, 2, 0) => nonExactWindowTwoMode
  | (2, 2, 0) => nonExactWindowTwoMode.conj
  | _ => nonExactWindowOneMode

/-- `nonExactModes` is conjugate-paired on `twoWindowBand`. -/
theorem nonExactModes_isBandConjugatePaired :
    IsBandConjugatePaired twoWindowBand nonExactModes :=
  isBandConjugatePaired_twoWindowBand rfl rfl

/-- Every mode in `twoWindowBand` under `nonExactModes` has strictly positive amplitude $1$. -/
theorem nonExactModes_amplitude_pos :
    ∀ m ∈ twoWindowBand, 0 < (nonExactModes m).amplitude := by
  rw [forall_mem_twoWindowBand]
  norm_num [nonExactModes, nonExactWindowOneMode, nonExactWindowTwoMode]

/-- Explicit non-exactness witness: on the conjugate-paired positive-amplitude two-window band
`twoWindowBand`, `bandPhasorSum` evaluates to `4` at `(t, x) = (0, 0)` whereas the weighted-average
product `bandAmplitude * bandSpatialPattern * bandWaveform` evaluates to `3`. -/
theorem nonExactModes_bandPhasorSum_ne_mul :
    bandPhasorSum twoWindowBand nonExactModes 0 0 ≠
      bandAmplitude twoWindowBand nonExactModes 0 *
        bandSpatialPattern twoWindowBand nonExactModes 0 0 *
        bandWaveform twoWindowBand nonExactModes 0 0 := by
  have hre₁ : nonExactWindowOneMode.modeRe 0 = 2 := by
    rw [DmdMode.modeRe_def]
    norm_num [nonExactWindowOneMode]
  have him₁ : nonExactWindowOneMode.modeIm 0 = 0 := by
    rw [DmdMode.modeIm_def]
    norm_num [nonExactWindowOneMode]
  have hre₂ : nonExactWindowTwoMode.modeRe 0 = 0 := by
    rw [DmdMode.modeRe_def]
    norm_num [nonExactWindowTwoMode]
  have him₂ : nonExactWindowTwoMode.modeIm 0 = 1 := by
    rw [DmdMode.modeIm_def]
    norm_num [nonExactWindowTwoMode]
  have hs₁ : nonExactWindowOneMode.spatialPattern 0 = 2 := by
    rw [DmdMode.spatialPattern_def, hre₁, him₁, show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hs₂ : nonExactWindowTwoMode.spatialPattern 0 = 1 := by
    rw [DmdMode.spatialPattern_def, hre₂, him₂, show (0 : ℝ) ^ 2 + 1 ^ 2 = 1 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hw₁ : nonExactWindowOneMode.waveform 0 0 = 1 := by
    rw [DmdMode.waveform_zero, DmdMode.phaseShift_def, hre₁, him₁,
      cos_arctan2 (Or.inl (by norm_num)), show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hw₂ : nonExactWindowTwoMode.waveform 0 0 = 0 := by
    rw [DmdMode.waveform_zero, DmdMode.phaseShift_def, hre₂, him₂, arctan2_one_zero,
      Real.cos_pi_div_two]
  have hβ : bandAmplitude twoWindowBand nonExactModes 0 = 4 := by
    rw [bandAmplitude_def, sum_twoWindowBand]
    norm_num [nonExactModes, nonExactWindowOneMode, nonExactWindowTwoMode]
  have hS : bandSpatialPattern twoWindowBand nonExactModes 0 0 = 3 / 2 := by
    rw [bandSpatialPattern_eq_sum_spatialPattern_div, hβ, sum_twoWindowBand]
    simp only [nonExactModes, DmdMode.conj_growthRate, DmdMode.conj_amplitude,
      DmdMode.conj_spatialPattern, hs₁, hs₂]
    norm_num [nonExactWindowOneMode, nonExactWindowTwoMode]
  have hW : bandWaveform twoWindowBand nonExactModes 0 0 = 1 / 2 := by
    rw [bandWaveform_eq_sum_waveform_div, hβ, sum_twoWindowBand]
    simp only [nonExactModes, DmdMode.conj_amplitude, DmdMode.conj_growthRate,
      DmdMode.conj_waveform, hw₁, hw₂]
    norm_num [nonExactWindowOneMode, nonExactWindowTwoMode]
  have hP : bandPhasorSum twoWindowBand nonExactModes 0 0 = 4 := by
    rw [bandPhasorSum_def, sum_twoWindowBand]
    simp only [nonExactModes, DmdMode.conj_amplitude, DmdMode.conj_growthRate,
      DmdMode.conj_spatialPattern, DmdMode.conj_waveform, hs₁, hs₂, hw₁, hw₂]
    norm_num [nonExactWindowOneMode, nonExactWindowTwoMode]
  rw [hP, hβ, hS, hW]
  norm_num

/-! ### 2. Two-Window Exponential Decay Dominance -/

section ExponentialDominance

variable {ι X : Type*}

private lemma exp_mul_lt_exp_mul_iff {b₁ b₂ μ₁ μ₂ t : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hμ : μ₁ < μ₂) :
    Real.exp (μ₁ * t) * b₁ < Real.exp (μ₂ * t) * b₂ ↔
      Real.log (b₁ / b₂) / (μ₂ - μ₁) < t := by
  have hsub : 0 < μ₂ - μ₁ := sub_pos.mpr hμ
  have hexp₁ : 0 < Real.exp (μ₁ * t) := Real.exp_pos _
  calc
    Real.exp (μ₁ * t) * b₁ < Real.exp (μ₂ * t) * b₂
        ↔ b₁ / b₂ < Real.exp (μ₂ * t) / Real.exp (μ₁ * t) := by
          rw [div_lt_div_iff₀ hb₂ hexp₁, mul_comm b₁]
    _ ↔ b₁ / b₂ < Real.exp ((μ₂ - μ₁) * t) := by
          rw [← Real.exp_sub, sub_mul]
    _ ↔ Real.log (b₁ / b₂) < (μ₂ - μ₁) * t :=
          (Real.log_lt_iff_lt_exp (div_pos hb₁ hb₂)).symm
    _ ↔ Real.log (b₁ / b₂) / (μ₂ - μ₁) < t := by
          rw [div_lt_iff₀ hsub, mul_comm]

private lemma exp_mul_lt_exp_mul_of_lt {b₁ b₂ μ₁ μ₂ t : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hμ : μ₁ < μ₂) (ht : Real.log (b₁ / b₂) / (μ₂ - μ₁) < t) :
    Real.exp (μ₁ * t) * b₁ < Real.exp (μ₂ * t) * b₂ :=
  (exp_mul_lt_exp_mul_iff hb₁ hb₂ hμ).mpr ht

/-- Exact crossover time characterization for two DMD modes with positive amplitudes and distinct
growth rates: for `0 < m₁.amplitude`, `0 < m₂.amplitude`, and `m₁.growthRate < m₂.growthRate`,
$e^{\mu_1 t} b_1 < e^{\mu_2 t} b_2$ holds if and only if
$t > \log(b_1 / b_2) / (\mu_2 - \mu_1)$. -/
theorem DmdMode.exp_mul_amplitude_lt_iff {m₁ m₂ : DmdMode X}
    (hb₁ : 0 < m₁.amplitude) (hb₂ : 0 < m₂.amplitude)
    (hμ : m₁.growthRate < m₂.growthRate) (t : ℝ) :
    Real.exp (m₁.growthRate * t) * m₁.amplitude <
        Real.exp (m₂.growthRate * t) * m₂.amplitude ↔
      Real.log (m₁.amplitude / m₂.amplitude) / (m₂.growthRate - m₁.growthRate) < t :=
  exp_mul_lt_exp_mul_iff hb₁ hb₂ hμ

/-- Beyond the crossover threshold $t > \log(b_1 / b_2) / (\mu_2 - \mu_1)$, the slower-decaying
(or faster-growing) DMD mode weight $e^{\mu_2 t} b_2$ strictly dominates $e^{\mu_1 t} b_1$. -/
theorem DmdMode.exp_mul_amplitude_lt_of_lt {m₁ m₂ : DmdMode X}
    (hb₁ : 0 < m₁.amplitude) (hb₂ : 0 < m₂.amplitude)
    (hμ : m₁.growthRate < m₂.growthRate) {t : ℝ}
    (ht : Real.log (m₁.amplitude / m₂.amplitude) / (m₂.growthRate - m₁.growthRate) < t) :
    Real.exp (m₁.growthRate * t) * m₁.amplitude <
      Real.exp (m₂.growthRate * t) * m₂.amplitude :=
  (DmdMode.exp_mul_amplitude_lt_iff hb₁ hb₂ hμ t).mpr ht

/-- Exact crossover time characterization comparing the conjugate-paired window-1 band amplitude
`bandAmplitude {(1, 1, 0), (2, 1, 0)} modes t` against the conjugate-paired window-2 band
amplitude `bandAmplitude {(1, 2, 0), (2, 2, 0)} modes t` when window `k = 1` decays faster than
window `k = 2` ($\mu_1 < \mu_2$). -/
theorem bandAmplitude_window1_lt_window2_iff {modes : MrCostsIndex → DmdMode X}
    (hconj₁ : modes (2, 1, 0) = (modes (1, 1, 0)).conj)
    (hconj₂ : modes (2, 2, 0) = (modes (1, 2, 0)).conj)
    (hb₁ : 0 < (modes (1, 1, 0)).amplitude)
    (hb₂ : 0 < (modes (1, 2, 0)).amplitude)
    (hμ : (modes (1, 1, 0)).growthRate < (modes (1, 2, 0)).growthRate) (t : ℝ) :
    bandAmplitude ({(1, 1, 0), (2, 1, 0)} : Finset MrCostsIndex) modes t <
        bandAmplitude ({(1, 2, 0), (2, 2, 0)} : Finset MrCostsIndex) modes t ↔
      Real.log ((modes (1, 1, 0)).amplitude / (modes (1, 2, 0)).amplitude) /
        ((modes (1, 2, 0)).growthRate - (modes (1, 1, 0)).growthRate) < t := by
  rw [bandAmplitude_pair (by decide : ((1, 1, 0) : MrCostsIndex) ≠ (2, 1, 0)) hconj₁,
    bandAmplitude_pair (by decide : ((1, 2, 0) : MrCostsIndex) ≠ (2, 2, 0)) hconj₂,
    mul_assoc 2, mul_assoc 2, mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)]
  exact DmdMode.exp_mul_amplitude_lt_iff hb₁ hb₂ hμ t

/-- Beyond the crossover threshold $t > \log(b_1 / b_2) / (\mu_2 - \mu_1)$, the window-2
conjugate-pair band amplitude strictly dominates the window-1 conjugate-pair band amplitude. -/
theorem bandAmplitude_window1_lt_window2_of_lt {modes : MrCostsIndex → DmdMode X}
    (hconj₁ : modes (2, 1, 0) = (modes (1, 1, 0)).conj)
    (hconj₂ : modes (2, 2, 0) = (modes (1, 2, 0)).conj)
    (hb₁ : 0 < (modes (1, 1, 0)).amplitude)
    (hb₂ : 0 < (modes (1, 2, 0)).amplitude)
    (hμ : (modes (1, 1, 0)).growthRate < (modes (1, 2, 0)).growthRate) {t : ℝ}
    (ht : Real.log ((modes (1, 1, 0)).amplitude / (modes (1, 2, 0)).amplitude) /
      ((modes (1, 2, 0)).growthRate - (modes (1, 1, 0)).growthRate) < t) :
    bandAmplitude ({(1, 1, 0), (2, 1, 0)} : Finset MrCostsIndex) modes t <
      bandAmplitude ({(1, 2, 0), (2, 2, 0)} : Finset MrCostsIndex) modes t :=
  (bandAmplitude_window1_lt_window2_iff hconj₁ hconj₂ hb₁ hb₂ hμ t).mpr ht

private lemma tendsto_exp_weight_ratio_zero {B₁ B₂ μ₁ μ₂ : ℝ} (hb₂ : 0 < B₂) (hμ : μ₁ < μ₂) :
    Filter.Tendsto
      (fun t : ℝ ↦
        Real.exp (μ₁ * t) * B₁ / (Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂))
      Filter.atTop (nhds 0) := by
  have hexp_zero :
      Filter.Tendsto (fun t : ℝ ↦ Real.exp ((μ₁ - μ₂) * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_const_mul_atBot_iff_neg Filter.tendsto_id).mpr (sub_neg.mpr hμ))
  have hnum :
      Filter.Tendsto (fun t : ℝ ↦ Real.exp ((μ₁ - μ₂) * t) * B₁) Filter.atTop (nhds 0) := by
    simpa using hexp_zero.mul_const B₁
  have hden :
      Filter.Tendsto (fun t : ℝ ↦ Real.exp ((μ₁ - μ₂) * t) * B₁ + B₂)
        Filter.atTop (nhds B₂) := by
    simpa using hnum.add_const B₂
  have hquot :
      Filter.Tendsto
        (fun t : ℝ ↦ (Real.exp ((μ₁ - μ₂) * t) * B₁) / (Real.exp ((μ₁ - μ₂) * t) * B₁ + B₂))
        Filter.atTop (nhds 0) := by
    simpa [Pi.div_def] using hnum.div hden hb₂.ne'
  refine hquot.congr fun t ↦ ?_
  have hexp₂ : Real.exp (μ₂ * t) ≠ 0 := Real.exp_ne_zero _
  have hsplit : Real.exp (μ₁ * t) = Real.exp ((μ₁ - μ₂) * t) * Real.exp (μ₂ * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp ((μ₁ - μ₂) * t) * B₁ / (Real.exp ((μ₁ - μ₂) * t) * B₁ + B₂)
        = (Real.exp (μ₂ * t) * (Real.exp ((μ₁ - μ₂) * t) * B₁)) /
            (Real.exp (μ₂ * t) * (Real.exp ((μ₁ - μ₂) * t) * B₁ + B₂)) :=
          (mul_div_mul_left _ _ hexp₂).symm
    _ = Real.exp (μ₁ * t) * B₁ / (Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂) := by
          rw [hsplit]
          congr 1 <;> ring

private lemma tendsto_two_weight_const_atTop {B₁ B₂ μ₁ μ₂ S₂ : ℝ} (S₁ : ℝ)
    (hb₁ : 0 < B₁) (hb₂ : 0 < B₂) (hμ : μ₁ < μ₂) :
    Filter.Tendsto
      (fun t : ℝ ↦
        (Real.exp (μ₁ * t) * B₁ * S₁ + Real.exp (μ₂ * t) * B₂ * S₂) /
          (Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂))
      Filter.atTop (nhds S₂) := by
  have hratio := tendsto_exp_weight_ratio_zero (B₁ := B₁) hb₂ hμ
  have hprod :
      Filter.Tendsto
        (fun t : ℝ ↦
          S₂ + (Real.exp (μ₁ * t) * B₁ / (Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂)) *
            (S₁ - S₂))
        Filter.atTop (nhds S₂) := by
    simpa using tendsto_const_nhds.add (hratio.mul_const (S₁ - S₂))
  refine hprod.congr fun t ↦ ?_
  have hden : Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_nonneg _) hb₁.le)
      (mul_pos (Real.exp_pos _) hb₂))
  field_simp [hden]
  ring

private lemma tendsto_two_weight_osc_sub_atTop {B₁ B₂ μ₁ μ₂ : ℝ} {W₁ W₂ : ℝ → ℝ}
    (hb₁ : 0 < B₁) (hb₂ : 0 < B₂) (hμ : μ₁ < μ₂)
    (hW₁ : ∀ t, |W₁ t| ≤ 1) (hW₂ : ∀ t, |W₂ t| ≤ 1) :
    Filter.Tendsto
      (fun t : ℝ ↦
        (Real.exp (μ₁ * t) * B₁ * W₁ t + Real.exp (μ₂ * t) * B₂ * W₂ t) /
          (Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂) - W₂ t)
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hratio := tendsto_exp_weight_ratio_zero (B₁ := B₁) hb₂ hμ
  have hupper :
      Filter.Tendsto
        (fun t : ℝ ↦
          2 * (Real.exp (μ₁ * t) * B₁ / (Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂)))
        Filter.atTop (nhds 0) := by
    simpa using hratio.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ norm_nonneg _) fun t ↦ ?_
  have hden_pos : 0 < Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂ := by positivity
  have hnum_pos : 0 < Real.exp (μ₁ * t) * B₁ := by positivity
  have hdiff :
      (Real.exp (μ₁ * t) * B₁ * W₁ t + Real.exp (μ₂ * t) * B₂ * W₂ t) /
          (Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂) - W₂ t =
        (Real.exp (μ₁ * t) * B₁ / (Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂)) *
          (W₁ t - W₂ t) := by
    field_simp [hden_pos.ne']
    ring
  rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (div_pos hnum_pos hden_pos)]
  have hw_bound : |W₁ t - W₂ t| ≤ 2 := by
    calc
      |W₁ t - W₂ t| ≤ |W₁ t| + |W₂ t| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hW₁ t) (hW₂ t)
      _ = 2 := by norm_num
  have hr_nonneg :
      0 ≤ Real.exp (μ₁ * t) * B₁ / (Real.exp (μ₁ * t) * B₁ + Real.exp (μ₂ * t) * B₂) :=
    (div_pos hnum_pos hden_pos).le
  linarith [mul_le_mul_of_nonneg_left hw_bound hr_nonneg]

/-- Asymptotic spatial-pattern dominance for a two-mode band `{m₁, m₂}`: when both amplitudes are
positive and $\mu_1 < \mu_2$, `bandSpatialPattern {m₁, m₂} modes x t` converges to
`(modes m₂).spatialPattern x` as $t \to \infty$. -/
theorem tendsto_bandSpatialPattern_pair_atTop [DecidableEq ι] {m₁ m₂ : ι}
    {modes : ι → DmdMode X} (hne : m₁ ≠ m₂) (hb₁ : 0 < (modes m₁).amplitude)
    (hb₂ : 0 < (modes m₂).amplitude) (hμ : (modes m₁).growthRate < (modes m₂).growthRate)
    (x : X) :
    Filter.Tendsto (fun t ↦ bandSpatialPattern {m₁, m₂} modes x t)
      Filter.atTop (nhds ((modes m₂).spatialPattern x)) := by
  refine (tendsto_two_weight_const_atTop ((modes m₁).spatialPattern x) hb₁ hb₂ hμ).congr
    fun t ↦ ?_
  rw [bandSpatialPattern_eq_sum_spatialPattern_div, bandAmplitude_def, Finset.sum_pair hne,
    Finset.sum_pair hne]

/-- Asymptotic waveform dominance for a two-mode band `{m₁, m₂}`: when both amplitudes are
positive and $\mu_1 < \mu_2$, `bandWaveform {m₁, m₂} modes x t - (modes m₂).waveform t x`
converges to `0` as $t \to \infty$, even when both modes oscillate in time. -/
theorem tendsto_bandWaveform_pair_sub_atTop [DecidableEq ι] {m₁ m₂ : ι}
    {modes : ι → DmdMode X} (hne : m₁ ≠ m₂) (hb₁ : 0 < (modes m₁).amplitude)
    (hb₂ : 0 < (modes m₂).amplitude) (hμ : (modes m₁).growthRate < (modes m₂).growthRate)
    (x : X) :
    Filter.Tendsto (fun t ↦ bandWaveform {m₁, m₂} modes x t - (modes m₂).waveform t x)
      Filter.atTop (nhds 0) := by
  refine (tendsto_two_weight_osc_sub_atTop hb₁ hb₂ hμ
    (fun t ↦ (modes m₁).abs_waveform_le_one t x)
    (fun t ↦ (modes m₂).abs_waveform_le_one t x)).congr fun t ↦ ?_
  rw [bandWaveform_eq_sum_waveform_div, bandAmplitude_def, Finset.sum_pair hne,
    Finset.sum_pair hne]
  congr 2
  ring

/-- Asymptotic spatial-pattern dominance for a conjugate-paired two-window band `twoWindowBand`:
when window `k = 1` decays faster than window `k = 2` ($\mu_1 < \mu_2$), `bandSpatialPattern`
converges to the window-2 spatial pattern as $t \to \infty$. -/
theorem tendsto_bandSpatialPattern_twoWindowBand_atTop {modes : MrCostsIndex → DmdMode X}
    (hconj₁ : modes (2, 1, 0) = (modes (1, 1, 0)).conj)
    (hconj₂ : modes (2, 2, 0) = (modes (1, 2, 0)).conj)
    (hb₁ : 0 < (modes (1, 1, 0)).amplitude)
    (hb₂ : 0 < (modes (1, 2, 0)).amplitude)
    (hμ : (modes (1, 1, 0)).growthRate < (modes (1, 2, 0)).growthRate) (x : X) :
    Filter.Tendsto (fun t ↦ bandSpatialPattern twoWindowBand modes x t)
      Filter.atTop (nhds ((modes (1, 2, 0)).spatialPattern x)) := by
  have h2b₁ : 0 < 2 * (modes (1, 1, 0)).amplitude := by positivity
  have h2b₂ : 0 < 2 * (modes (1, 2, 0)).amplitude := by positivity
  refine (tendsto_two_weight_const_atTop ((modes (1, 1, 0)).spatialPattern x)
    h2b₁ h2b₂ hμ).congr fun t ↦ ?_
  rw [bandSpatialPattern_eq_sum_spatialPattern_div, bandAmplitude_def, sum_twoWindowBand,
    sum_twoWindowBand, hconj₁, hconj₂]
  simp only [DmdMode.conj_growthRate, DmdMode.conj_amplitude, DmdMode.conj_spatialPattern]
  congr 1 <;> ring

/-- Asymptotic waveform dominance for a conjugate-paired two-window band `twoWindowBand`: when
window `k = 1` decays faster than window `k = 2` ($\mu_1 < \mu_2$), the difference between
`bandWaveform` and the window-2 waveform tends to `0` as $t \to \infty$. -/
theorem tendsto_bandWaveform_twoWindowBand_sub_atTop {modes : MrCostsIndex → DmdMode X}
    (hconj₁ : modes (2, 1, 0) = (modes (1, 1, 0)).conj)
    (hconj₂ : modes (2, 2, 0) = (modes (1, 2, 0)).conj)
    (hb₁ : 0 < (modes (1, 1, 0)).amplitude)
    (hb₂ : 0 < (modes (1, 2, 0)).amplitude)
    (hμ : (modes (1, 1, 0)).growthRate < (modes (1, 2, 0)).growthRate) (x : X) :
    Filter.Tendsto (fun t ↦ bandWaveform twoWindowBand modes x t - (modes (1, 2, 0)).waveform t x)
      Filter.atTop (nhds 0) := by
  have h2b₁ : 0 < 2 * (modes (1, 1, 0)).amplitude := by positivity
  have h2b₂ : 0 < 2 * (modes (1, 2, 0)).amplitude := by positivity
  refine (tendsto_two_weight_osc_sub_atTop h2b₁ h2b₂ hμ
    (fun t ↦ (modes (1, 1, 0)).abs_waveform_le_one t x)
    (fun t ↦ (modes (1, 2, 0)).abs_waveform_le_one t x)).congr fun t ↦ ?_
  rw [bandWaveform_eq_sum_waveform_div, bandAmplitude_def, sum_twoWindowBand,
    sum_twoWindowBand, hconj₁, hconj₂]
  simp only [DmdMode.conj_amplitude, DmdMode.conj_growthRate, DmdMode.conj_waveform]
  congr 1
  congr 1 <;> ring

end ExponentialDominance

/-- Window-1 rapidly decaying oscillatory mode on `ℝ`: large initial amplitude `b₁ = 10`, rapid
decay rate `μ₁ = -5`, nonzero oscillatory frequency `ω₁ = 3`, and spatial profile $2 e^{i x}$. -/
noncomputable def twoWindowFastDecayMode : DmdMode ℝ where
  spatialMode := fun x ↦ 2 * Complex.exp (Complex.I * ↑x)
  eigenvalue := -5 + 3 * Complex.I
  amplitude := 10

/-- Window-2 neutral oscillatory mode on `ℝ`: smaller initial amplitude `b₂ = 1`, zero growth rate
`μ₂ = 0`, nonzero oscillatory frequency `ω₂ = 2`, and spatial profile $e^{2 i x}$. -/
noncomputable def twoWindowNeutralMode : DmdMode ℝ where
  spatialMode := fun x ↦ Complex.exp (Complex.I * ↑(2 * x))
  eigenvalue := 2 * Complex.I
  amplitude := 1

/-- Concrete conjugate-paired two-window mrCOSTS mode family on `MrCostsIndex` and spatial domain
`ℝ` combining `twoWindowFastDecayMode` in window `k = 1` with `twoWindowNeutralMode` in window
`k = 2`. -/
noncomputable def twoWindowModes : MrCostsIndex → DmdMode ℝ
  | (1, 1, 0) => twoWindowFastDecayMode
  | (2, 1, 0) => twoWindowFastDecayMode.conj
  | (1, 2, 0) => twoWindowNeutralMode
  | (2, 2, 0) => twoWindowNeutralMode.conj
  | _ => twoWindowNeutralMode

/-- Concrete intended-domain verification for overlapping windows on `MrCostsIndex`:
`twoWindowBand` and `twoWindowModes` jointly satisfy nonemptiness, conjugate pairing, positive
amplitudes (`b₁ = 10`, `b₂ = 1`), distinct nonzero oscillatory frequencies (`ω₁ = 3`, `ω₂ = 2`),
rapid window-1 decay (`μ₁ = -5 < 0 = μ₂`), exact weight crossover after $t > \log 10 / 5$, and
asymptotic convergence of both `bandSpatialPattern` and `bandWaveform` to window `k = 2`. -/
theorem twoWindowModes_summary :
    twoWindowBand.Nonempty ∧
      IsBandConjugatePaired twoWindowBand twoWindowModes ∧
      (∀ m ∈ twoWindowBand, 0 < (twoWindowModes m).amplitude) ∧
      (twoWindowModes (1, 1, 0)).amplitude = 10 ∧
      (twoWindowModes (1, 1, 0)).growthRate = -5 ∧
      (twoWindowModes (1, 1, 0)).angularFreq ≠ 0 ∧
      (twoWindowModes (1, 2, 0)).amplitude = 1 ∧
      (twoWindowModes (1, 2, 0)).growthRate = 0 ∧
      (twoWindowModes (1, 2, 0)).angularFreq ≠ 0 ∧
      (∀ t > Real.log 10 / 5,
        Real.exp ((twoWindowModes (1, 1, 0)).growthRate * t) *
            (twoWindowModes (1, 1, 0)).amplitude <
          Real.exp ((twoWindowModes (1, 2, 0)).growthRate * t) *
            (twoWindowModes (1, 2, 0)).amplitude) ∧
      (∀ x : ℝ,
        Filter.Tendsto (fun t ↦ bandSpatialPattern twoWindowBand twoWindowModes x t)
          Filter.atTop (nhds ((twoWindowModes (1, 2, 0)).spatialPattern x))) ∧
      (∀ x : ℝ,
        Filter.Tendsto
          (fun t ↦ bandWaveform twoWindowBand twoWindowModes x t -
            (twoWindowModes (1, 2, 0)).waveform t x)
          Filter.atTop (nhds 0)) := by
  have hb₁ : (twoWindowModes (1, 1, 0)).amplitude = 10 := rfl
  have hμ₁ : (twoWindowModes (1, 1, 0)).growthRate = -5 := by
    rw [twoWindowModes, DmdMode.growthRate_def]
    simp [twoWindowFastDecayMode]
  have hω₁ : (twoWindowModes (1, 1, 0)).angularFreq = 3 := by
    rw [twoWindowModes, DmdMode.angularFreq_def]
    simp [twoWindowFastDecayMode]
  have hb₂ : (twoWindowModes (1, 2, 0)).amplitude = 1 := rfl
  have hμ₂ : (twoWindowModes (1, 2, 0)).growthRate = 0 := by
    rw [twoWindowModes, DmdMode.growthRate_def]
    simp [twoWindowNeutralMode]
  have hω₂ : (twoWindowModes (1, 2, 0)).angularFreq = 2 := by
    rw [twoWindowModes, DmdMode.angularFreq_def]
    simp [twoWindowNeutralMode]
  have hb_all : ∀ m ∈ twoWindowBand, 0 < (twoWindowModes m).amplitude := by
    rw [forall_mem_twoWindowBand]
    norm_num [twoWindowModes, twoWindowFastDecayMode, twoWindowNeutralMode]
  refine ⟨twoWindowBand_nonempty, isBandConjugatePaired_twoWindowBand rfl rfl, hb_all,
    hb₁, hμ₁, by linarith, hb₂, hμ₂, by linarith, ?_, ?_, ?_⟩
  · intro t ht
    refine DmdMode.exp_mul_amplitude_lt_of_lt
      (by rw [hb₁]; norm_num) (by rw [hb₂]; norm_num) (by linarith) ?_
    rw [hb₁, hb₂, hμ₁, hμ₂]
    simpa using ht
  · exact tendsto_bandSpatialPattern_twoWindowBand_atTop rfl rfl
      (by rw [hb₁]; norm_num) (by rw [hb₂]; norm_num) (by linarith)
  · exact tendsto_bandWaveform_twoWindowBand_sub_atTop rfl rfl
      (by rw [hb₁]; norm_num) (by rw [hb₂]; norm_num) (by linarith)

/-! ### 3. Local Frozen-Envelope Phasor Decomposition of `transientWavePacket` -/

/-- Local frozen-envelope DMD mode at anchor time `t₀` for the translating Gaussian transient wave
packet: spatial mode $-i \sigma_x(x, t_0) e^{i x / (2 \pi)}$, carrier eigenvalue $10 i$, and
temporal envelope amplitude $\sigma_t(t_0)$. -/
noncomputable def transientLocalMode (x₀ T t₀ : ℝ) : DmdMode ℝ where
  spatialMode := fun x ↦
    -Complex.I * (transientSigmaX x₀ T x t₀ : ℂ) *
      Complex.exp (Complex.I * (x / (2 * Real.pi) : ℂ))
  eigenvalue := 10 * Complex.I
  amplitude := transientSigmaT T t₀

/-- Definitional unfolding of `transientLocalMode`. -/
theorem transientLocalMode_def (x₀ T t₀ : ℝ) :
    transientLocalMode x₀ T t₀ =
      ⟨fun x ↦
        -Complex.I * (transientSigmaX x₀ T x t₀ : ℂ) *
          Complex.exp (Complex.I * (x / (2 * Real.pi) : ℂ)),
        10 * Complex.I, transientSigmaT T t₀⟩ := by rfl

/-- Rank-2 conjugate-pair DMD family associated to `transientLocalMode` at anchor time `t₀`. -/
noncomputable def transientBandModes (x₀ T t₀ : ℝ) : Fin 2 → DmdMode ℝ :=
  fun j ↦ if j = 0 then transientLocalMode x₀ T t₀ else (transientLocalMode x₀ T t₀).conj

/-- Definitional unfolding of `transientBandModes`. -/
theorem transientBandModes_def (x₀ T t₀ : ℝ) (j : Fin 2) :
    transientBandModes x₀ T t₀ j =
      if j = 0 then transientLocalMode x₀ T t₀ else (transientLocalMode x₀ T t₀).conj := by rfl

@[simp, grind =]
theorem transientBandModes_zero (x₀ T t₀ : ℝ) :
    transientBandModes x₀ T t₀ 0 = transientLocalMode x₀ T t₀ := by rfl

@[simp, grind =]
theorem transientBandModes_one (x₀ T t₀ : ℝ) :
    transientBandModes x₀ T t₀ 1 = (transientLocalMode x₀ T t₀).conj := by rfl

private lemma transientPhase_cast (x : ℝ) :
    Complex.I * (x / (2 * Real.pi) : ℂ) = ↑(x / (2 * Real.pi)) * Complex.I := by
  push_cast
  ring

private lemma transientLocalMode_modeRe (x₀ T t₀ x : ℝ) :
    (transientLocalMode x₀ T t₀).modeRe x =
      transientSigmaX x₀ T x t₀ * Real.sin (x / (2 * Real.pi)) := by
  rw [transientLocalMode_def, DmdMode.modeRe_mk]
  have hexp :
      Complex.exp (Complex.I * (x / (2 * Real.pi) : ℂ)) =
        ↑(Real.cos (x / (2 * Real.pi))) + ↑(Real.sin (x / (2 * Real.pi))) * Complex.I := by
    rw [transientPhase_cast, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im]
  ring

private lemma transientLocalMode_modeIm (x₀ T t₀ x : ℝ) :
    (transientLocalMode x₀ T t₀).modeIm x =
      -(transientSigmaX x₀ T x t₀ * Real.cos (x / (2 * Real.pi))) := by
  rw [transientLocalMode_def, DmdMode.modeIm_mk]
  have hexp :
      Complex.exp (Complex.I * (x / (2 * Real.pi) : ℂ)) =
        ↑(Real.cos (x / (2 * Real.pi))) + ↑(Real.sin (x / (2 * Real.pi))) * Complex.I := by
    rw [transientPhase_cast, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re]
  ring

@[simp, grind =]
theorem transientLocalMode_growthRate (x₀ T t₀ : ℝ) :
    (transientLocalMode x₀ T t₀).growthRate = 0 := by
  simp [transientLocalMode_def]

@[simp, grind =]
theorem transientLocalMode_angularFreq (x₀ T t₀ : ℝ) :
    (transientLocalMode x₀ T t₀).angularFreq = 10 := by
  simp [transientLocalMode_def]

@[simp, grind =]
theorem transientLocalMode_amplitude (x₀ T t₀ : ℝ) :
    (transientLocalMode x₀ T t₀).amplitude = transientSigmaT T t₀ := by rfl

/-- Exact single-pair recovery of `transientWavePacket` at any anchor time `t₀`: evaluating
`transientLocalMode x₀ T t₀` plus its complex conjugate at `t = t₀` reproduces
`transientWavePacket x₀ T x t₀` identically across space-time. -/
theorem transientLocalMode_eval_add_conj_eval (x₀ T t₀ x : ℝ) :
    (transientLocalMode x₀ T t₀).eval t₀ x + (transientLocalMode x₀ T t₀).conj.eval t₀ x =
      ↑(transientWavePacket x₀ T x t₀) := by
  rw [DmdMode.eval_add_conj_eval, transientLocalMode_growthRate, transientLocalMode_angularFreq,
    transientLocalMode_amplitude, transientLocalMode_modeRe, transientLocalMode_modeIm,
    transientWavePacket_def]
  congr 1
  rw [zero_mul, Real.exp_zero, Real.sin_add]
  ring

/-- The single-mode spatial pattern of `transientLocalMode` equals the translating Gaussian profile
`transientSigmaX` unconditionally. -/
@[simp, grind =]
theorem transientLocalMode_spatialPattern (x₀ T t₀ x : ℝ) :
    (transientLocalMode x₀ T t₀).spatialPattern x = transientSigmaX x₀ T x t₀ := by
  rw [DmdMode.spatialPattern_eq_norm, transientLocalMode_def]
  have hexp : ‖Complex.exp (Complex.I * (x / (2 * Real.pi) : ℂ))‖ = 1 := by
    rw [transientPhase_cast]
    exact Complex.norm_exp_ofReal_mul_I (x / (2 * Real.pi))
  simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (transientSigmaX_pos x₀ T x t₀), hexp, one_mul, mul_one]

/-- The single-mode waveform of `transientLocalMode` equals the pure carrier wave
$\sin(10 t + x / (2 \pi))$ unconditionally across all four quadrants and branch cuts. -/
@[simp, grind =]
theorem transientLocalMode_waveform (x₀ T t₀ t x : ℝ) :
    (transientLocalMode x₀ T t₀).waveform t x = Real.sin (10 * t + x / (2 * Real.pi)) := by
  have hpos : (transientSigmaX x₀ T x t₀) ≠ 0 := (transientSigmaX_pos x₀ T x t₀).ne'
  apply mul_left_cancel₀ hpos
  calc
    transientSigmaX x₀ T x t₀ * (transientLocalMode x₀ T t₀).waveform t x
        = (transientLocalMode x₀ T t₀).spatialPattern x *
            (transientLocalMode x₀ T t₀).waveform t x := by
          rw [transientLocalMode_spatialPattern]
    _ = (transientLocalMode x₀ T t₀).modeRe x * Real.cos (10 * t) -
          (transientLocalMode x₀ T t₀).modeIm x * Real.sin (10 * t) := by
          rw [DmdMode.spatialPattern_def, DmdMode.waveform_def, DmdMode.phaseShift_def,
            transientLocalMode_angularFreq, ← mul_cos_sub_mul_sin]
    _ = transientSigmaX x₀ T x t₀ * Real.sin (10 * t + x / (2 * Real.pi)) := by
          rw [transientLocalMode_modeRe, transientLocalMode_modeIm, Real.sin_add]
          ring

/-- The two-mode band `({0, 1} : Finset (Fin 2))` of `transientBandModes` is conjugate-paired. -/
theorem transientBandModes_isBandConjugatePaired (x₀ T t₀ : ℝ) :
    IsBandConjugatePaired ({0, 1} : Finset (Fin 2)) (transientBandModes x₀ T t₀) :=
  isBandConjugatePaired_pair rfl

/-- On `({0, 1} : Finset (Fin 2))`, `bandAmplitude` of `transientBandModes` equals
$2 \sigma_t(t_0)$, capturing the sinusoidal temporal envelope. -/
theorem transientBandModes_bandAmplitude (x₀ T t₀ t : ℝ) :
    bandAmplitude ({0, 1} : Finset (Fin 2)) (transientBandModes x₀ T t₀) t =
      2 * transientSigmaT T t₀ := by
  rw [bandAmplitude_pair (by decide : (0 : Fin 2) ≠ 1) rfl, transientBandModes_zero,
    transientLocalMode_growthRate, transientLocalMode_amplitude, zero_mul, Real.exp_zero, mul_one]

/-- Outside the temporal amplitude-dropout locus (`transientSigmaT T t₀ ≠ 0`),
`bandSpatialPattern` of `transientBandModes` equals the translating Gaussian spatial envelope
`transientSigmaX x₀ T x t₀` independent of $\sigma_t$ and carrier oscillations. -/
theorem transientBandModes_bandSpatialPattern {x₀ T t₀ : ℝ}
    (hσ : transientSigmaT T t₀ ≠ 0) (x t : ℝ) :
    bandSpatialPattern ({0, 1} : Finset (Fin 2)) (transientBandModes x₀ T t₀) x t =
      transientSigmaX x₀ T x t₀ := by
  have hpos : 0 < (transientBandModes x₀ T t₀ 0).amplitude :=
    lt_of_le_of_ne (transientSigmaT_nonneg T t₀) hσ.symm
  rw [bandSpatialPattern_pair (by decide : (0 : Fin 2) ≠ 1) rfl hpos, transientBandModes_zero,
    transientLocalMode_spatialPattern]

/-- Outside the temporal amplitude-dropout locus (`transientSigmaT T t₀ ≠ 0`), `bandWaveform` of
`transientBandModes` equals the pure phase-shifted sine wave $\sin(10 t + x / (2 \pi))$, agnostic
to the Gaussian spatial profile and temporal amplitude. -/
theorem transientBandModes_bandWaveform {x₀ T t₀ : ℝ}
    (hσ : transientSigmaT T t₀ ≠ 0) (x t : ℝ) :
    bandWaveform ({0, 1} : Finset (Fin 2)) (transientBandModes x₀ T t₀) x t =
      Real.sin (10 * t + x / (2 * Real.pi)) := by
  have hpos : 0 < (transientBandModes x₀ T t₀ 0).amplitude :=
    lt_of_le_of_ne (transientSigmaT_nonneg T t₀) hσ.symm
  rw [bandWaveform_pair (by decide : (0 : Fin 2) ≠ 1) rfl hpos, transientBandModes_zero,
    transientLocalMode_waveform]

/-- Outside the amplitude-dropout locus (`transientSigmaT T t₀ ≠ 0`), the mrCOSTS band product
$\beta_p \mathbf{S}_p \boldsymbol{\mathcal{W}}_p$ evaluated at $t = t_0$ recovers
`transientWavePacket` exactly. -/
theorem transientBandModes_mul_eq_transientWavePacket {x₀ T t₀ : ℝ}
    (hσ : transientSigmaT T t₀ ≠ 0) (x : ℝ) :
    bandAmplitude ({0, 1} : Finset (Fin 2)) (transientBandModes x₀ T t₀) t₀ *
        bandSpatialPattern ({0, 1} : Finset (Fin 2)) (transientBandModes x₀ T t₀) x t₀ *
        bandWaveform ({0, 1} : Finset (Fin 2)) (transientBandModes x₀ T t₀) x t₀ =
      transientWavePacket x₀ T x t₀ := by
  rw [transientBandModes_bandAmplitude, transientBandModes_bandSpatialPattern hσ,
    transientBandModes_bandWaveform hσ, transientWavePacket_def]
  ring

/-- At the midpoint dropout time $t_0 = T / 2$, `bandAmplitude` of `transientBandModes` vanishes
identically, reflecting the amplitude-dropout singularity of the weighted-average
normalization. -/
@[simp, grind =]
theorem transientBandModes_bandAmplitude_half (x₀ T t : ℝ) :
    bandAmplitude ({0, 1} : Finset (Fin 2)) (transientBandModes x₀ T (T / 2)) t = 0 := by
  rw [transientBandModes_bandAmplitude, transientSigmaT_half, mul_zero]

end Papers.arxiv_2509_03183
