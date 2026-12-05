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

public import Papers.arxiv_2509_03183.PhasorNotation

/-!
# mrCOSTS Frequency-Band Phasor Notation

Formalization of the multi-resolution Coherent Spatiotemporal Scale-separation (mrCOSTS)
frequency-band phasor definitions, convex and scaling bounds, exact pairwise covariance identity,
and slow-variation error bound from Karl Lapo, Samuele Mosso, and J. Nathan Kutz,
*Phasor notation of Dynamic Mode Decomposition* (`arXiv:2509.03183v1`), proved under standard Lean
axioms in `namespace Papers.arxiv_2509_03183`.

## Main declarations

- **mrCOSTS frequency-band definitions**: `MrCostsIndex`, `bandEval`, `bandPhasorSum`,
  `bandAmplitude`, `bandSpatialPattern`, `bandWaveform`, `bandPhasorSum_eq_sum_phasorEval`,
  `bandSpatialPattern_eq_sum_spatialPattern_div`, `bandWaveform_eq_sum_waveform_div`,
  `mrCostsIndex_band_equations`.
- **Conjugate-pair bands, convex bounds, scaling invariance, and single-pair exactness**:
  `IsBandConjugatePaired`, `bandEval_re_eq_bandPhasorSum`,
  `IsBandConjugatePaired.bandEval_im_eq_zero`, `IsBandConjugatePaired.bandEval_eq_bandPhasorSum`,
  `bandAmplitude_pos`, `bandAmplitude_ne_zero`, `bandSpatialPattern_nonneg`,
  `le_bandSpatialPattern`, `bandSpatialPattern_le`, `bandSpatialPattern_eq_const`,
  `abs_bandWaveform_le_one`, `neg_one_le_bandWaveform`, `bandWaveform_le_one`,
  `DmdMode.scaleAmplitude_spatialPattern`, `DmdMode.scaleAmplitude_waveform`,
  `bandAmplitude_scaleAmplitude`, `bandSpatialPattern_scaleAmplitude`,
  `bandWaveform_scaleAmplitude`, `isBandConjugatePaired_pair`, `bandAmplitude_pair`,
  `bandSpatialPattern_pair`, `bandWaveform_pair`, `bandAmplitude_mul_pair_eq_bandPhasorSum`.
- **Exact covariance identity and slow-variation error bound**:
  `bandPhasorSum_sub_mul_eq_double_sum_div`,
  `bandPhasorSum_eq_mul_of_spatialPattern_or_waveform_eq`,
  `bandPhasorSum_eq_mul_of_spatialPattern_eq`, `bandPhasorSum_eq_mul_of_waveform_eq`,
  `abs_bandPhasorSum_sub_mul_le`.

## Source correspondence

Anchored to `main_article_arxiv.tex` (`arXiv:2509.03183v1`):
- `\label{sect:mrCOSTS-phasor-notation}`, `\label{eq:mrCOSTS-summed}` (lines 274–277), and
  `\label{eq:DMD-summed-phasor}` (lines 279–281): `MrCostsIndex`, `bandEval`, `bandPhasorSum`,
  `IsBandConjugatePaired`, `IsBandConjugatePaired.bandEval_eq_bandPhasorSum`.
- Subsection 4.1, `\label{eq:summed-amplitude}` (line 287), `\label{eq:summed-spatial-pattern}`
  (line 291), and `\label{eq:summed-waveform}` (line 297): `bandAmplitude`, `bandSpatialPattern`,
  `bandWaveform`, `mrCostsIndex_band_equations`.
- Subsection 4.1, slow-variation product approximation versus exact superposition (line 302):
  `bandPhasorSum_sub_mul_eq_double_sum_div`,
  `bandPhasorSum_eq_mul_of_spatialPattern_or_waveform_eq`, `abs_bandPhasorSum_sub_mul_le`.
- Subsection 4.3, `[-1, 1]` waveform scaling, amplitude-scaling invariance, and spatial
  stationarity (lines 340, 349–357): `abs_bandWaveform_le_one`, `bandSpatialPattern_scaleAmplitude`,
  `bandWaveform_scaleAmplitude`, `bandSpatialPattern_eq_const`.

## Formalization notes

- **Subsection 4.1, `\label{eq:summed-waveform}` (`main_article_arxiv.tex`, line 297,
  `arXiv:2509.03183v1`)**: The numerator writes
  `\cos(\omega{j, k, \ell}t + \boldsymbol{\varphi}_{j, k, \ell})` with a missing underscore before
  the subscript `{j, k, \ell}` on `\omega`; formalized as the mode-indexed angular frequency
  `(modes m).angularFreq * t + (modes m).phaseShift x` in `bandWaveform`.
-/

public section

namespace Papers.arxiv_2509_03183

/-! ### 1. mrCOSTS Frequency-Band Definitions -/

/-- Hierarchical mrCOSTS mode index triple `(j, k, ℓ)` consisting of DMD rank `j`, time window
`k`, and decomposition level `ℓ`. -/
abbrev MrCostsIndex : Type := ℕ × ℕ × ℕ

section BandDefs

variable {ι X : Type*}

/-- Complex spatiotemporal reconstruction $\tilde{\mathbf{x}}_p(t, x) = \sum_{m \in p}
b_m e^{\lambda_m t} \boldsymbol{\phi}_m(x)$ of a frequency band $p$. -/
noncomputable def bandEval (p : Finset ι) (modes : ι → DmdMode X) (t : ℝ) (x : X) : ℂ :=
  ∑ m ∈ p, (modes m).eval t x

/-- Definitional unfolding of `bandEval`. -/
theorem bandEval_def (p : Finset ι) (modes : ι → DmdMode X) (t : ℝ) (x : X) :
    bandEval p modes t x = ∑ m ∈ p, (modes m).eval t x := by rfl

@[simp, grind =]
theorem bandEval_empty (modes : ι → DmdMode X) (t : ℝ) (x : X) :
    bandEval ∅ modes t x = 0 := by simp [bandEval_def]

@[simp, grind =]
theorem bandEval_singleton (m : ι) (modes : ι → DmdMode X) (t : ℝ) (x : X) :
    bandEval {m} modes t x = (modes m).eval t x := by simp [bandEval_def]

/-- Explicit complex exponential sum representation $\sum_{m \in p} b_m e^{\lambda_m t}
\boldsymbol{\phi}_m(x)$ of `bandEval`. -/
theorem bandEval_eq_sum_exp (p : Finset ι) (modes : ι → DmdMode X) (t : ℝ) (x : X) :
    bandEval p modes t x =
      ∑ m ∈ p, (modes m).amplitude * Complex.exp ((modes m).eigenvalue * t) *
        (modes m).spatialMode x := by
  rw [bandEval_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [DmdMode.eval_def]; ring

/-- Over the full rank index set `Fin r`, `bandEval` coincides with `dmdEval`. -/
theorem bandEval_univ_eq_dmdEval {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    bandEval Finset.univ modes t x = dmdEval modes t x := by
  rw [bandEval_def, dmdEval_def]

/-- Real phasor superposition $\sum_{m \in p} b_m e^{\mu_m t} \mathbf{S}_m(x)
\boldsymbol{\mathcal{W}}_m(t, x)$ of a frequency band $p$. -/
noncomputable def bandPhasorSum (p : Finset ι) (modes : ι → DmdMode X) (t : ℝ) (x : X) : ℝ :=
  ∑ m ∈ p, (modes m).amplitude * Real.exp ((modes m).growthRate * t) *
    (modes m).spatialPattern x * (modes m).waveform t x

/-- Definitional unfolding of `bandPhasorSum`. -/
theorem bandPhasorSum_def (p : Finset ι) (modes : ι → DmdMode X) (t : ℝ) (x : X) :
    bandPhasorSum p modes t x =
      ∑ m ∈ p, (modes m).amplitude * Real.exp ((modes m).growthRate * t) *
        (modes m).spatialPattern x * (modes m).waveform t x := by rfl

/-- `bandPhasorSum` equals the sum of single-mode phasor evaluations `DmdMode.phasorEval` across
$p$. -/
theorem bandPhasorSum_eq_sum_phasorEval (p : Finset ι) (modes : ι → DmdMode X) (t : ℝ) (x : X) :
    bandPhasorSum p modes t x = ∑ m ∈ p, (modes m).phasorEval t x := by
  rw [bandPhasorSum_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [DmdMode.phasorEval_def]; ring

@[simp, grind =]
theorem bandPhasorSum_empty (modes : ι → DmdMode X) (t : ℝ) (x : X) :
    bandPhasorSum ∅ modes t x = 0 := by simp [bandPhasorSum_def]

@[simp, grind =]
theorem bandPhasorSum_singleton (m : ι) (modes : ι → DmdMode X) (t : ℝ) (x : X) :
    bandPhasorSum {m} modes t x = (modes m).phasorEval t x := by
  rw [bandPhasorSum_eq_sum_phasorEval, Finset.sum_singleton]

/-- Over `Fin r`, `bandPhasorSum` coincides with `dmdPhasorEval`. -/
theorem bandPhasorSum_univ_eq_dmdPhasorEval {r : ℕ} (modes : Fin r → DmdMode X) (t : ℝ) (x : X) :
    bandPhasorSum Finset.univ modes t x = dmdPhasorEval modes t x := by
  rw [bandPhasorSum_eq_sum_phasorEval, dmdPhasorEval_def]

/-- Exponentially weighted band amplitude $\beta_p(t) = \sum_{m \in p} e^{\mu_m t} b_m$. -/
noncomputable def bandAmplitude (p : Finset ι) (modes : ι → DmdMode X) (t : ℝ) : ℝ :=
  ∑ m ∈ p, Real.exp ((modes m).growthRate * t) * (modes m).amplitude

/-- Definitional unfolding of `bandAmplitude`. -/
theorem bandAmplitude_def (p : Finset ι) (modes : ι → DmdMode X) (t : ℝ) :
    bandAmplitude p modes t =
      ∑ m ∈ p, Real.exp ((modes m).growthRate * t) * (modes m).amplitude := by rfl

@[simp, grind =]
theorem bandAmplitude_empty (modes : ι → DmdMode X) (t : ℝ) :
    bandAmplitude ∅ modes t = 0 := by simp [bandAmplitude_def]

@[simp, grind =]
theorem bandAmplitude_singleton (m : ι) (modes : ι → DmdMode X) (t : ℝ) :
    bandAmplitude {m} modes t = Real.exp ((modes m).growthRate * t) * (modes m).amplitude := by
  simp [bandAmplitude_def]

/-- Weighted-average band spatial pattern
$\mathbf{S}_p(x, t) = \left(\sum_{m \in p} e^{\mu_m t} b_m \sqrt{(\phi^R_m)^2 + (\phi^I_m)^2}
\right) / \beta_p(t)$. -/
noncomputable def bandSpatialPattern (p : Finset ι) (modes : ι → DmdMode X)
    (x : X) (t : ℝ) : ℝ :=
  (∑ m ∈ p, Real.exp ((modes m).growthRate * t) * (modes m).amplitude *
    √((modes m).modeRe x ^ 2 + (modes m).modeIm x ^ 2)) / bandAmplitude p modes t

/-- Definitional unfolding of `bandSpatialPattern`. -/
theorem bandSpatialPattern_def (p : Finset ι) (modes : ι → DmdMode X) (x : X) (t : ℝ) :
    bandSpatialPattern p modes x t =
      (∑ m ∈ p, Real.exp ((modes m).growthRate * t) * (modes m).amplitude *
        √((modes m).modeRe x ^ 2 + (modes m).modeIm x ^ 2)) / bandAmplitude p modes t := by rfl

/-- Expression of `bandSpatialPattern` as the `bandAmplitude`-weighted average of
`DmdMode.spatialPattern`. -/
theorem bandSpatialPattern_eq_sum_spatialPattern_div (p : Finset ι) (modes : ι → DmdMode X)
    (x : X) (t : ℝ) :
    bandSpatialPattern p modes x t =
      (∑ m ∈ p, Real.exp ((modes m).growthRate * t) * (modes m).amplitude *
        (modes m).spatialPattern x) / bandAmplitude p modes t := by
  rw [bandSpatialPattern_def]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [← DmdMode.spatialPattern_def]

@[simp, grind =]
theorem bandSpatialPattern_empty (modes : ι → DmdMode X) (x : X) (t : ℝ) :
    bandSpatialPattern ∅ modes x t = 0 := by simp [bandSpatialPattern_def]

/-- Weighted-average band waveform
$\boldsymbol{\mathcal{W}}_p(x, t) = \left(\sum_{m \in p} b_m e^{\mu_m t}
\cos(\omega_m t + \boldsymbol{\varphi}_m(x))\right) / \beta_p(t)$. -/
noncomputable def bandWaveform (p : Finset ι) (modes : ι → DmdMode X)
    (x : X) (t : ℝ) : ℝ :=
  (∑ m ∈ p, (modes m).amplitude * Real.exp ((modes m).growthRate * t) *
    Real.cos ((modes m).angularFreq * t + (modes m).phaseShift x)) / bandAmplitude p modes t

/-- Definitional unfolding of `bandWaveform`. -/
theorem bandWaveform_def (p : Finset ι) (modes : ι → DmdMode X) (x : X) (t : ℝ) :
    bandWaveform p modes x t =
      (∑ m ∈ p, (modes m).amplitude * Real.exp ((modes m).growthRate * t) *
        Real.cos ((modes m).angularFreq * t + (modes m).phaseShift x)) /
        bandAmplitude p modes t := by rfl

/-- Expression of `bandWaveform` as the `bandAmplitude`-weighted average of `DmdMode.waveform`. -/
theorem bandWaveform_eq_sum_waveform_div (p : Finset ι) (modes : ι → DmdMode X)
    (x : X) (t : ℝ) :
    bandWaveform p modes x t =
      (∑ m ∈ p, (modes m).amplitude * Real.exp ((modes m).growthRate * t) *
        (modes m).waveform t x) / bandAmplitude p modes t := by
  rw [bandWaveform_def]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [← DmdMode.waveform_def]

@[simp, grind =]
theorem bandWaveform_empty (modes : ι → DmdMode X) (x : X) (t : ℝ) :
    bandWaveform ∅ modes x t = 0 := by simp [bandWaveform_def]

/-- Explicit `(rank, window, level)` triple-indexed specialization of the mrCOSTS band amplitude,
spatial pattern, and waveform on `p : Finset MrCostsIndex`. -/
theorem mrCostsIndex_band_equations (p : Finset MrCostsIndex) (modes : MrCostsIndex → DmdMode X)
    (x : X) (t : ℝ) :
    bandAmplitude p modes t =
        ∑ jkl ∈ p, Real.exp ((modes jkl).growthRate * t) * (modes jkl).amplitude ∧
      bandSpatialPattern p modes x t =
        (∑ jkl ∈ p, Real.exp ((modes jkl).growthRate * t) * (modes jkl).amplitude *
          (modes jkl).spatialPattern x) / bandAmplitude p modes t ∧
      bandWaveform p modes x t =
        (∑ jkl ∈ p, (modes jkl).amplitude * Real.exp ((modes jkl).growthRate * t) *
          (modes jkl).waveform t x) / bandAmplitude p modes t :=
  ⟨bandAmplitude_def p modes t,
    bandSpatialPattern_eq_sum_spatialPattern_div p modes x t,
    bandWaveform_eq_sum_waveform_div p modes x t⟩

end BandDefs

/-! ### 2. Conjugate-Pair Band Equivalence, Positivity, Convex Bounds & Scaling Invariance -/

section BandProperties

variable {ι X : Type*}

/-- A frequency band $p$ is conjugate-paired if there is a map $\sigma : \iota \to \iota$
preserving $p$, acting as an involution on $p$, and sending each mode in $p$ to its complex
conjugate partner. -/
def IsBandConjugatePaired (p : Finset ι) (modes : ι → DmdMode X) : Prop :=
  ∃ σ : ι → ι, (∀ m ∈ p, σ m ∈ p) ∧ (∀ m ∈ p, σ (σ m) = m) ∧
    ∀ m ∈ p, modes (σ m) = (modes m).conj

/-- Definitional unfolding of `IsBandConjugatePaired`. -/
theorem isBandConjugatePaired_def (p : Finset ι) (modes : ι → DmdMode X) :
    IsBandConjugatePaired p modes =
      ∃ σ : ι → ι, (∀ m ∈ p, σ m ∈ p) ∧ (∀ m ∈ p, σ (σ m) = m) ∧
        ∀ m ∈ p, modes (σ m) = (modes m).conj := by rfl

@[simp, grind =]
theorem isBandConjugatePaired_iff {p : Finset ι} {modes : ι → DmdMode X} :
    IsBandConjugatePaired p modes ↔
      ∃ σ : ι → ι, (∀ m ∈ p, σ m ∈ p) ∧ (∀ m ∈ p, σ (σ m) = m) ∧
        ∀ m ∈ p, modes (σ m) = (modes m).conj := by rfl

/-- Any global rank-$r$ `IsConjugatePaired` family induces a conjugate-paired band on
`Finset.univ`. -/
theorem IsConjugatePaired.isBandConjugatePaired_univ {r : ℕ} {modes : Fin r → DmdMode X}
    (h : IsConjugatePaired modes) :
    IsBandConjugatePaired Finset.univ modes := by
  rw [isConjugatePaired_iff] at h
  rcases h with ⟨σ, hinv, hconj⟩
  exact ⟨σ, fun _ _ ↦ Finset.mem_univ _, fun m _ ↦ hinv m, fun m _ ↦ hconj m⟩

/-- Disjoint union of two conjugate-paired frequency bands remains conjugate-paired. -/
theorem IsBandConjugatePaired.union_of_disjoint [DecidableEq ι] {p₁ p₂ : Finset ι}
    {modes : ι → DmdMode X} (h₁ : IsBandConjugatePaired p₁ modes)
    (h₂ : IsBandConjugatePaired p₂ modes) (hdisj : Disjoint p₁ p₂) :
    IsBandConjugatePaired (p₁ ∪ p₂) modes := by
  rcases h₁ with ⟨σ₁, hmem₁, hinv₁, hconj₁⟩
  rcases h₂ with ⟨σ₂, hmem₂, hinv₂, hconj₂⟩
  refine ⟨fun m ↦ if m ∈ p₁ then σ₁ m else σ₂ m, ?_, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · simp [hm₁, hmem₁ m hm₁]
    · simp [Finset.disjoint_right.mp hdisj hm₂, hmem₂ m hm₂]
  · intro m hm
    rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · simp [hm₁, hmem₁ m hm₁, hinv₁ m hm₁]
    · simp [Finset.disjoint_right.mp hdisj hm₂,
        Finset.disjoint_right.mp hdisj (hmem₂ m hm₂), hinv₂ m hm₂]
  · intro m hm
    rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · simp [hm₁, hconj₁ m hm₁]
    · simp [Finset.disjoint_right.mp hdisj hm₂, hconj₂ m hm₂]

/-- The real part of the complex band superposition `bandEval` always equals the real phasor sum
`bandPhasorSum`. -/
theorem bandEval_re_eq_bandPhasorSum (p : Finset ι) (modes : ι → DmdMode X) (t : ℝ) (x : X) :
    (bandEval p modes t x).re = bandPhasorSum p modes t x := by
  rw [bandEval_def, bandPhasorSum_eq_sum_phasorEval, Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ ↦ (modes m).eval_re_eq_phasorEval t x

/-- For any conjugate-paired frequency band, the imaginary part of `bandEval` vanishes
identically. -/
theorem IsBandConjugatePaired.bandEval_im_eq_zero {p : Finset ι} {modes : ι → DmdMode X}
    (h : IsBandConjugatePaired p modes) (t : ℝ) (x : X) :
    (bandEval p modes t x).im = 0 := by
  rcases h with ⟨σ, hmem, hinv, hconj⟩
  have him : (bandEval p modes t x).im = ∑ m ∈ p, ((modes m).eval t x).im := by
    rw [bandEval_def, Complex.im_sum]
  have hbij :
      ∑ m ∈ p, ((modes (σ m)).eval t x).im = ∑ m ∈ p, ((modes m).eval t x).im := by
    refine Finset.sum_bij (fun m _ ↦ σ m) (fun m hm ↦ hmem m hm) ?_ ?_ (fun _ _ ↦ rfl)
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [← hinv m₁ hm₁, heq, hinv m₂ hm₂]
    · intro b hb
      exact ⟨σ b, hmem b hb, hinv b hb⟩
  have hneg :
      ∑ m ∈ p, ((modes (σ m)).eval t x).im = -∑ m ∈ p, ((modes m).eval t x).im := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [hconj m hm, DmdMode.conj_eval, Complex.conj_im]
  linarith

/-- For any conjugate-paired frequency band, the complex band reconstruction equals the real
phasor sum `bandPhasorSum`. -/
theorem IsBandConjugatePaired.bandEval_eq_bandPhasorSum {p : Finset ι} {modes : ι → DmdMode X}
    (h : IsBandConjugatePaired p modes) (t : ℝ) (x : X) :
    bandEval p modes t x = ↑(bandPhasorSum p modes t x) := by
  apply Complex.ext
  · simpa using bandEval_re_eq_bandPhasorSum p modes t x
  · simpa using h.bandEval_im_eq_zero t x

/-- Nonnegativity of `bandAmplitude` when all mode amplitudes in $p$ are nonnegative. -/
theorem bandAmplitude_nonneg {p : Finset ι} {modes : ι → DmdMode X}
    (hb : ∀ m ∈ p, 0 ≤ (modes m).amplitude) (t : ℝ) :
    0 ≤ bandAmplitude p modes t := by
  rw [bandAmplitude_def]
  exact Finset.sum_nonneg fun m hm ↦ mul_nonneg (Real.exp_nonneg _) (hb m hm)

/-- Strict positivity of `bandAmplitude` on any nonempty band with strictly positive mode
amplitudes. -/
theorem bandAmplitude_pos {p : Finset ι} {modes : ι → DmdMode X}
    (hp : p.Nonempty) (hb : ∀ m ∈ p, 0 < (modes m).amplitude) (t : ℝ) :
    0 < bandAmplitude p modes t := by
  rw [bandAmplitude_def]
  exact Finset.sum_pos (fun m hm ↦ mul_pos (Real.exp_pos _) (hb m hm)) hp

/-- Nonvanishing of `bandAmplitude` on any nonempty band with strictly positive mode amplitudes. -/
theorem bandAmplitude_ne_zero {p : Finset ι} {modes : ι → DmdMode X}
    (hp : p.Nonempty) (hb : ∀ m ∈ p, 0 < (modes m).amplitude) (t : ℝ) :
    bandAmplitude p modes t ≠ 0 :=
  (bandAmplitude_pos hp hb t).ne'

/-- Lower convex-hull bound on `bandSpatialPattern`: if every mode in a nonempty band $p$ with
positive amplitudes has spatial pattern at least $c$ at $x$, then so does $\mathbf{S}_p$. -/
theorem le_bandSpatialPattern {p : Finset ι} {modes : ι → DmdMode X} {x : X} {c : ℝ}
    (hp : p.Nonempty) (hb : ∀ m ∈ p, 0 < (modes m).amplitude)
    (hc : ∀ m ∈ p, c ≤ (modes m).spatialPattern x) (t : ℝ) :
    c ≤ bandSpatialPattern p modes x t := by
  rw [bandSpatialPattern_eq_sum_spatialPattern_div, le_div_iff₀ (bandAmplitude_pos hp hb t),
    bandAmplitude_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hw : 0 ≤ Real.exp ((modes m).growthRate * t) * (modes m).amplitude :=
    mul_nonneg (Real.exp_nonneg _) (hb m hm).le
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc m hm) hw

/-- Upper convex-hull bound on `bandSpatialPattern`: if every mode in a nonempty band $p$ with
positive amplitudes has spatial pattern at most $C$ at $x$, then so does $\mathbf{S}_p$. -/
theorem bandSpatialPattern_le {p : Finset ι} {modes : ι → DmdMode X} {x : X} {C : ℝ}
    (hp : p.Nonempty) (hb : ∀ m ∈ p, 0 < (modes m).amplitude)
    (hC : ∀ m ∈ p, (modes m).spatialPattern x ≤ C) (t : ℝ) :
    bandSpatialPattern p modes x t ≤ C := by
  rw [bandSpatialPattern_eq_sum_spatialPattern_div, div_le_iff₀ (bandAmplitude_pos hp hb t),
    bandAmplitude_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hw : 0 ≤ Real.exp ((modes m).growthRate * t) * (modes m).amplitude :=
    mul_nonneg (Real.exp_nonneg _) (hb m hm).le
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC m hm) hw

/-- Nonnegativity of `bandSpatialPattern` on any nonempty band with strictly positive mode
amplitudes. -/
theorem bandSpatialPattern_nonneg {p : Finset ι} {modes : ι → DmdMode X}
    (hp : p.Nonempty) (hb : ∀ m ∈ p, 0 < (modes m).amplitude) (x : X) (t : ℝ) :
    0 ≤ bandSpatialPattern p modes x t :=
  le_bandSpatialPattern hp hb (fun m _ ↦ (modes m).spatialPattern_nonneg x) t

/-- Temporal stationarity of `bandSpatialPattern`: when all modes in a nonempty band with
positive amplitudes share the spatial pattern value $S_0$ at $x$, $\mathbf{S}_p(x, t) = S_0$ is
independent of time $t$. -/
theorem bandSpatialPattern_eq_const {p : Finset ι} {modes : ι → DmdMode X} {x : X} {S₀ : ℝ}
    (hp : p.Nonempty) (hb : ∀ m ∈ p, 0 < (modes m).amplitude)
    (hS : ∀ m ∈ p, (modes m).spatialPattern x = S₀) (t : ℝ) :
    bandSpatialPattern p modes x t = S₀ :=
  le_antisymm
    (bandSpatialPattern_le hp hb (fun m hm ↦ (hS m hm).le) t)
    (le_bandSpatialPattern hp hb (fun m hm ↦ (hS m hm).ge) t)

/-- Normalization bound $|\boldsymbol{\mathcal{W}}_p(x, t)| \le 1$ on the weighted-average band
waveform for any nonempty band with positive amplitudes. -/
theorem abs_bandWaveform_le_one {p : Finset ι} {modes : ι → DmdMode X}
    (hp : p.Nonempty) (hb : ∀ m ∈ p, 0 < (modes m).amplitude) (x : X) (t : ℝ) :
    |bandWaveform p modes x t| ≤ 1 := by
  have hβ : 0 < bandAmplitude p modes t := bandAmplitude_pos hp hb t
  rw [bandWaveform_eq_sum_waveform_div, abs_div, abs_of_pos hβ, div_le_one hβ, bandAmplitude_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hw_pos : 0 < (modes m).amplitude * Real.exp ((modes m).growthRate * t) :=
    mul_pos (hb m hm) (Real.exp_pos _)
  rw [abs_mul, abs_of_pos hw_pos]
  calc
    (modes m).amplitude * Real.exp ((modes m).growthRate * t) * |(modes m).waveform t x|
        ≤ (modes m).amplitude * Real.exp ((modes m).growthRate * t) * 1 :=
          mul_le_mul_of_nonneg_left ((modes m).abs_waveform_le_one t x) hw_pos.le
    _ = Real.exp ((modes m).growthRate * t) * (modes m).amplitude := by ring

/-- Lower bound $-1 \le \boldsymbol{\mathcal{W}}_p(x, t)$ on the weighted-average band waveform. -/
theorem neg_one_le_bandWaveform {p : Finset ι} {modes : ι → DmdMode X}
    (hp : p.Nonempty) (hb : ∀ m ∈ p, 0 < (modes m).amplitude) (x : X) (t : ℝ) :
    -1 ≤ bandWaveform p modes x t :=
  (abs_le.mp (abs_bandWaveform_le_one hp hb x t)).1

/-- Upper bound $\boldsymbol{\mathcal{W}}_p(x, t) \le 1$ on the weighted-average band waveform. -/
theorem bandWaveform_le_one {p : Finset ι} {modes : ι → DmdMode X}
    (hp : p.Nonempty) (hb : ∀ m ∈ p, 0 < (modes m).amplitude) (x : X) (t : ℝ) :
    bandWaveform p modes x t ≤ 1 :=
  (abs_le.mp (abs_bandWaveform_le_one hp hb x t)).2

@[simp, grind =]
theorem DmdMode.scaleAmplitude_modeRe (c : ℝ) (m : DmdMode X) (x : X) :
    (m.scaleAmplitude c).modeRe x = m.modeRe x := by
  rw [DmdMode.modeRe_def, DmdMode.modeRe_def, DmdMode.scaleAmplitude_spatialMode]

@[simp, grind =]
theorem DmdMode.scaleAmplitude_modeIm (c : ℝ) (m : DmdMode X) (x : X) :
    (m.scaleAmplitude c).modeIm x = m.modeIm x := by
  rw [DmdMode.modeIm_def, DmdMode.modeIm_def, DmdMode.scaleAmplitude_spatialMode]

@[simp, grind =]
theorem DmdMode.scaleAmplitude_growthRate (c : ℝ) (m : DmdMode X) :
    (m.scaleAmplitude c).growthRate = m.growthRate := by
  rw [DmdMode.growthRate_def, DmdMode.growthRate_def, DmdMode.scaleAmplitude_eigenvalue]

@[simp, grind =]
theorem DmdMode.scaleAmplitude_angularFreq (c : ℝ) (m : DmdMode X) :
    (m.scaleAmplitude c).angularFreq = m.angularFreq := by
  rw [DmdMode.angularFreq_def, DmdMode.angularFreq_def, DmdMode.scaleAmplitude_eigenvalue]

@[simp, grind =]
theorem DmdMode.scaleAmplitude_phaseShift (c : ℝ) (m : DmdMode X) (x : X) :
    (m.scaleAmplitude c).phaseShift x = m.phaseShift x := by
  rw [DmdMode.phaseShift_def, DmdMode.phaseShift_def, DmdMode.scaleAmplitude_modeIm,
    DmdMode.scaleAmplitude_modeRe]

@[simp, grind =]
theorem DmdMode.scaleAmplitude_spatialPattern (c : ℝ) (m : DmdMode X) (x : X) :
    (m.scaleAmplitude c).spatialPattern x = m.spatialPattern x := by
  rw [DmdMode.spatialPattern_def, DmdMode.spatialPattern_def, DmdMode.scaleAmplitude_modeRe,
    DmdMode.scaleAmplitude_modeIm]

@[simp, grind =]
theorem DmdMode.scaleAmplitude_waveform (c : ℝ) (m : DmdMode X) (t : ℝ) (x : X) :
    (m.scaleAmplitude c).waveform t x = m.waveform t x := by
  rw [DmdMode.waveform_def, DmdMode.waveform_def, DmdMode.scaleAmplitude_angularFreq,
    DmdMode.scaleAmplitude_phaseShift]

/-- Uniformly rescaling all mode amplitudes by $c$ scales `bandAmplitude` by $c$. -/
theorem bandAmplitude_scaleAmplitude (c : ℝ) (p : Finset ι) (modes : ι → DmdMode X) (t : ℝ) :
    bandAmplitude p (fun m ↦ (modes m).scaleAmplitude c) t = c * bandAmplitude p modes t := by
  rw [bandAmplitude_def, bandAmplitude_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [DmdMode.scaleAmplitude_growthRate, DmdMode.scaleAmplitude_amplitude]
  ring

/-- Uniform positive amplitude rescaling ($c > 0$) leaves `bandSpatialPattern` invariant. -/
theorem bandSpatialPattern_scaleAmplitude {c : ℝ} (hc : 0 < c) (p : Finset ι)
    (modes : ι → DmdMode X) (x : X) (t : ℝ) :
    bandSpatialPattern p (fun m ↦ (modes m).scaleAmplitude c) x t =
      bandSpatialPattern p modes x t := by
  rw [bandSpatialPattern_eq_sum_spatialPattern_div, bandSpatialPattern_eq_sum_spatialPattern_div,
    bandAmplitude_scaleAmplitude]
  have hnum :
      (∑ m ∈ p, Real.exp (((modes m).scaleAmplitude c).growthRate * t) *
          ((modes m).scaleAmplitude c).amplitude * ((modes m).scaleAmplitude c).spatialPattern x) =
        c * ∑ m ∈ p, Real.exp ((modes m).growthRate * t) * (modes m).amplitude *
          (modes m).spatialPattern x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [DmdMode.scaleAmplitude_growthRate, DmdMode.scaleAmplitude_amplitude,
      DmdMode.scaleAmplitude_spatialPattern]
    ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

/-- Uniform positive amplitude rescaling ($c > 0$) leaves `bandWaveform` invariant. -/
theorem bandWaveform_scaleAmplitude {c : ℝ} (hc : 0 < c) (p : Finset ι)
    (modes : ι → DmdMode X) (x : X) (t : ℝ) :
    bandWaveform p (fun m ↦ (modes m).scaleAmplitude c) x t = bandWaveform p modes x t := by
  rw [bandWaveform_eq_sum_waveform_div, bandWaveform_eq_sum_waveform_div,
    bandAmplitude_scaleAmplitude]
  have hnum :
      (∑ m ∈ p, ((modes m).scaleAmplitude c).amplitude *
          Real.exp (((modes m).scaleAmplitude c).growthRate * t) *
          ((modes m).scaleAmplitude c).waveform t x) =
        c * ∑ m ∈ p, (modes m).amplitude * Real.exp ((modes m).growthRate * t) *
          (modes m).waveform t x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [DmdMode.scaleAmplitude_amplitude, DmdMode.scaleAmplitude_growthRate,
      DmdMode.scaleAmplitude_waveform]
    ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

/-- Any two-element band `{m₁, m₂}` where `modes m₂ = (modes m₁).conj` is conjugate-paired. -/
theorem isBandConjugatePaired_pair [DecidableEq ι] {m₁ m₂ : ι} {modes : ι → DmdMode X}
    (hconj : modes m₂ = (modes m₁).conj) :
    IsBandConjugatePaired {m₁, m₂} modes := by
  refine ⟨Equiv.swap m₁ m₂, ?_, fun m _ ↦ Equiv.swap_apply_self m₁ m₂ m, ?_⟩
  · intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm₂
    · simp
    · simp [Finset.mem_singleton.mp hm₂]
  · intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm₂
    · simpa using hconj
    · rw [Finset.mem_singleton.mp hm₂, Equiv.swap_apply_right, hconj, DmdMode.conj_conj]

/-- Band amplitude of a single conjugate-pair band `{m₁, m₂}` equals $2 e^{\mu_1 t} b_1$. -/
theorem bandAmplitude_pair [DecidableEq ι] {m₁ m₂ : ι} {modes : ι → DmdMode X}
    (hne : m₁ ≠ m₂) (hconj : modes m₂ = (modes m₁).conj) (t : ℝ) :
    bandAmplitude {m₁, m₂} modes t =
      2 * Real.exp ((modes m₁).growthRate * t) * (modes m₁).amplitude := by
  rw [bandAmplitude_def, Finset.sum_pair hne, hconj, DmdMode.conj_growthRate,
    DmdMode.conj_amplitude]
  ring

/-- Band spatial pattern of a single conjugate-pair band `{m₁, m₂}` with positive amplitude
recovers `(modes m₁).spatialPattern x` exactly. -/
theorem bandSpatialPattern_pair [DecidableEq ι] {m₁ m₂ : ι} {modes : ι → DmdMode X}
    (hne : m₁ ≠ m₂) (hconj : modes m₂ = (modes m₁).conj) (hb : 0 < (modes m₁).amplitude)
    (x : X) (t : ℝ) :
    bandSpatialPattern {m₁, m₂} modes x t = (modes m₁).spatialPattern x := by
  rw [bandSpatialPattern_eq_sum_spatialPattern_div, bandAmplitude_pair hne hconj,
    Finset.sum_pair hne, hconj, DmdMode.conj_growthRate, DmdMode.conj_amplitude,
    DmdMode.conj_spatialPattern]
  have hden : 2 * Real.exp ((modes m₁).growthRate * t) * (modes m₁).amplitude ≠ 0 := by positivity
  have hnum :
      Real.exp ((modes m₁).growthRate * t) * (modes m₁).amplitude * (modes m₁).spatialPattern x +
        Real.exp ((modes m₁).growthRate * t) * (modes m₁).amplitude *
          (modes m₁).spatialPattern x =
        (2 * Real.exp ((modes m₁).growthRate * t) * (modes m₁).amplitude) *
          (modes m₁).spatialPattern x := by ring
  rw [hnum, mul_div_cancel_left₀ _ hden]

/-- Band waveform of a single conjugate-pair band `{m₁, m₂}` with positive amplitude recovers
`(modes m₁).waveform t x` exactly. -/
theorem bandWaveform_pair [DecidableEq ι] {m₁ m₂ : ι} {modes : ι → DmdMode X}
    (hne : m₁ ≠ m₂) (hconj : modes m₂ = (modes m₁).conj) (hb : 0 < (modes m₁).amplitude)
    (x : X) (t : ℝ) :
    bandWaveform {m₁, m₂} modes x t = (modes m₁).waveform t x := by
  rw [bandWaveform_eq_sum_waveform_div, bandAmplitude_pair hne hconj, Finset.sum_pair hne, hconj,
    DmdMode.conj_amplitude, DmdMode.conj_growthRate, DmdMode.conj_waveform]
  have hden : 2 * Real.exp ((modes m₁).growthRate * t) * (modes m₁).amplitude ≠ 0 := by positivity
  have hnum :
      (modes m₁).amplitude * Real.exp ((modes m₁).growthRate * t) * (modes m₁).waveform t x +
        (modes m₁).amplitude * Real.exp ((modes m₁).growthRate * t) * (modes m₁).waveform t x =
        (2 * Real.exp ((modes m₁).growthRate * t) * (modes m₁).amplitude) *
          (modes m₁).waveform t x := by ring
  rw [hnum, mul_div_cancel_left₀ _ hden]

/-- For a single conjugate-pair band `{m₁, m₂}` with positive amplitude, the product
$\beta_p(t) \mathbf{S}_p(x, t) \boldsymbol{\mathcal{W}}_p(x, t)$ reconstructs `bandPhasorSum`
without approximation error. -/
theorem bandAmplitude_mul_pair_eq_bandPhasorSum [DecidableEq ι] {m₁ m₂ : ι}
    {modes : ι → DmdMode X} (hne : m₁ ≠ m₂) (hconj : modes m₂ = (modes m₁).conj)
    (hb : 0 < (modes m₁).amplitude) (x : X) (t : ℝ) :
    bandAmplitude {m₁, m₂} modes t * bandSpatialPattern {m₁, m₂} modes x t *
        bandWaveform {m₁, m₂} modes x t =
      bandPhasorSum {m₁, m₂} modes t x := by
  rw [bandAmplitude_pair hne hconj, bandSpatialPattern_pair hne hconj hb,
    bandWaveform_pair hne hconj hb, bandPhasorSum_eq_sum_phasorEval, Finset.sum_pair hne, hconj,
    DmdMode.conj_phasorEval, DmdMode.phasorEval_def]
  ring

end BandProperties

/-! ### 3. Exact Covariance Identity, Slow-Variation Error Bound & Non-Exactness Witness -/

section CovarianceAndSlowVariation

variable {ι X : Type*}

/-- Exact algebraic covariance discrepancy identity between the band phasor sum `bandPhasorSum`
and the weighted-average product
$\beta_p(t) \mathbf{S}_p(x, t) \boldsymbol{\mathcal{W}}_p(x, t)$ whenever $\beta_p(t) \neq 0$. -/
theorem bandPhasorSum_sub_mul_eq_double_sum_div {p : Finset ι} {modes : ι → DmdMode X}
    {t : ℝ} (hβ : bandAmplitude p modes t ≠ 0) (x : X) :
    bandPhasorSum p modes t x -
        bandAmplitude p modes t * bandSpatialPattern p modes x t * bandWaveform p modes x t =
      (∑ m ∈ p, ∑ n ∈ p,
        (modes m).amplitude * (modes n).amplitude *
          Real.exp (((modes m).growthRate + (modes n).growthRate) * t) *
          ((modes m).spatialPattern x - (modes n).spatialPattern x) *
          ((modes m).waveform t x - (modes n).waveform t x)) /
        (2 * bandAmplitude p modes t) := by
  let w : ι → ℝ := fun m ↦ Real.exp ((modes m).growthRate * t) * (modes m).amplitude
  let S : ι → ℝ := fun m ↦ (modes m).spatialPattern x
  let W : ι → ℝ := fun m ↦ (modes m).waveform t x
  have hβ_eq : bandAmplitude p modes t = ∑ m ∈ p, w m := by rw [bandAmplitude_def]
  have hP_eq : bandPhasorSum p modes t x = ∑ m ∈ p, w m * S m * W m := by
    rw [bandPhasorSum_def]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [w, S, W]; ring
  have hS_eq : bandAmplitude p modes t * bandSpatialPattern p modes x t = ∑ m ∈ p, w m * S m := by
    rw [bandSpatialPattern_eq_sum_spatialPattern_div]
    exact mul_div_cancel₀ _ hβ
  have hW_eq : bandWaveform p modes x t = (∑ n ∈ p, w n * W n) / bandAmplitude p modes t := by
    rw [bandWaveform_eq_sum_waveform_div]
    congr 1
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [w, W]; ring
  have hfact : ∀ f g : ι → ℝ,
      (∑ m ∈ p, ∑ n ∈ p, f m * g n) = (∑ m ∈ p, f m) * (∑ n ∈ p, g n) := by
    intro f g
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hdouble :
      (∑ m ∈ p, ∑ n ∈ p,
        (modes m).amplitude * (modes n).amplitude *
          Real.exp (((modes m).growthRate + (modes n).growthRate) * t) *
          ((modes m).spatialPattern x - (modes n).spatialPattern x) *
          ((modes m).waveform t x - (modes n).waveform t x)) =
        2 * (∑ m ∈ p, w m) * (∑ m ∈ p, w m * S m * W m) -
          2 * (∑ m ∈ p, w m * S m) * (∑ n ∈ p, w n * W n) := by
    have hterm : ∀ m ∈ p, ∀ n ∈ p,
        (modes m).amplitude * (modes n).amplitude *
            Real.exp (((modes m).growthRate + (modes n).growthRate) * t) *
            ((modes m).spatialPattern x - (modes n).spatialPattern x) *
            ((modes m).waveform t x - (modes n).waveform t x) =
          (w m * S m * W m) * w n + w m * (w n * S n * W n) -
            (w m * S m) * (w n * W n) - (w m * W m) * (w n * S n) := by
      intro m _ n _
      dsimp only [w, S, W]
      rw [add_mul, Real.exp_add]; ring
    calc
      (∑ m ∈ p, ∑ n ∈ p,
          (modes m).amplitude * (modes n).amplitude *
            Real.exp (((modes m).growthRate + (modes n).growthRate) * t) *
            ((modes m).spatialPattern x - (modes n).spatialPattern x) *
            ((modes m).waveform t x - (modes n).waveform t x))
          = ∑ m ∈ p, ∑ n ∈ p,
              ((w m * S m * W m) * w n + w m * (w n * S n * W n) -
                (w m * S m) * (w n * W n) - (w m * W m) * (w n * S n)) :=
            Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hterm m hm n hn
      _ = (∑ m ∈ p, ∑ n ∈ p, (w m * S m * W m) * w n) +
            (∑ m ∈ p, ∑ n ∈ p, w m * (w n * S n * W n)) -
            (∑ m ∈ p, ∑ n ∈ p, (w m * S m) * (w n * W n)) -
            (∑ m ∈ p, ∑ n ∈ p, (w m * W m) * (w n * S n)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * (∑ m ∈ p, w m) * (∑ m ∈ p, w m * S m * W m) -
            2 * (∑ m ∈ p, w m * S m) * (∑ n ∈ p, w n * W n) := by
          rw [hfact, hfact, hfact, hfact]; ring
  rw [hdouble, hP_eq, hS_eq, hW_eq, hβ_eq]
  have hβ' : ∑ m ∈ p, w m ≠ 0 := hβ
  have h2β : 2 * ∑ m ∈ p, w m ≠ 0 := mul_ne_zero two_ne_zero hβ'
  field_simp [hβ', h2β]

/-- Exact product reconstruction when either all spatial patterns or all waveforms coincide across
the band $p$ at $(t, x)$ and $\beta_p(t) \neq 0$. -/
theorem bandPhasorSum_eq_mul_of_spatialPattern_or_waveform_eq {p : Finset ι}
    {modes : ι → DmdMode X} {t : ℝ} {x : X} (hβ : bandAmplitude p modes t ≠ 0)
    (h : (∀ m ∈ p, ∀ n ∈ p, (modes m).spatialPattern x = (modes n).spatialPattern x) ∨
      (∀ m ∈ p, ∀ n ∈ p, (modes m).waveform t x = (modes n).waveform t x)) :
    bandPhasorSum p modes t x =
      bandAmplitude p modes t * bandSpatialPattern p modes x t * bandWaveform p modes x t := by
  refine sub_eq_zero.mp ?_
  rw [bandPhasorSum_sub_mul_eq_double_sum_div hβ x, div_eq_zero_iff]
  left
  refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n hn ↦ ?_
  rcases h with hS | hW
  · rw [hS m hm n hn, sub_self, mul_zero, zero_mul]
  · rw [hW m hm n hn, sub_self, mul_zero]

/-- Exact product reconstruction when all modes in $p$ have identical spatial pattern values at
$x$ and $\beta_p(t) \neq 0$. -/
theorem bandPhasorSum_eq_mul_of_spatialPattern_eq {p : Finset ι} {modes : ι → DmdMode X}
    {t : ℝ} {x : X} (hβ : bandAmplitude p modes t ≠ 0)
    (hS : ∀ m ∈ p, ∀ n ∈ p, (modes m).spatialPattern x = (modes n).spatialPattern x) :
    bandPhasorSum p modes t x =
      bandAmplitude p modes t * bandSpatialPattern p modes x t * bandWaveform p modes x t :=
  bandPhasorSum_eq_mul_of_spatialPattern_or_waveform_eq hβ (Or.inl hS)

/-- Exact product reconstruction when all modes in $p$ have identical waveform values at $(t, x)$
and $\beta_p(t) \neq 0$. -/
theorem bandPhasorSum_eq_mul_of_waveform_eq {p : Finset ι} {modes : ι → DmdMode X}
    {t : ℝ} {x : X} (hβ : bandAmplitude p modes t ≠ 0)
    (hW : ∀ m ∈ p, ∀ n ∈ p, (modes m).waveform t x = (modes n).waveform t x) :
    bandPhasorSum p modes t x =
      bandAmplitude p modes t * bandSpatialPattern p modes x t * bandWaveform p modes x t :=
  bandPhasorSum_eq_mul_of_spatialPattern_or_waveform_eq hβ (Or.inr hW)

/-- Quantitative slow-variation approximation bound: if pairwise spatial-pattern variations across
a nonempty positive-amplitude band are bounded by $\varepsilon_S$ and pairwise waveform variations
are bounded by $\varepsilon_W$, the discrepancy between `bandPhasorSum` and
$\beta_p \mathbf{S}_p \boldsymbol{\mathcal{W}}_p$ is at most
$\frac{1}{2} \beta_p(t) \varepsilon_S \varepsilon_W$. -/
theorem abs_bandPhasorSum_sub_mul_le {p : Finset ι} {modes : ι → DmdMode X} {t : ℝ} {x : X}
    {εS εW : ℝ} (hp : p.Nonempty) (hb : ∀ m ∈ p, 0 < (modes m).amplitude)
    (hS : ∀ m ∈ p, ∀ n ∈ p, |(modes m).spatialPattern x - (modes n).spatialPattern x| ≤ εS)
    (hW : ∀ m ∈ p, ∀ n ∈ p, |(modes m).waveform t x - (modes n).waveform t x| ≤ εW) :
    |bandPhasorSum p modes t x -
        bandAmplitude p modes t * bandSpatialPattern p modes x t * bandWaveform p modes x t| ≤
      (1 / 2 : ℝ) * bandAmplitude p modes t * εS * εW := by
  have hβ_pos : 0 < bandAmplitude p modes t := bandAmplitude_pos hp hb t
  have h2β_pos : 0 < 2 * bandAmplitude p modes t := by positivity
  rcases hp with ⟨m₀, hm₀⟩
  have hεS : 0 ≤ εS := by simpa using hS m₀ hm₀ m₀ hm₀
  rw [bandPhasorSum_sub_mul_eq_double_sum_div hβ_pos.ne' x, abs_div, abs_of_pos h2β_pos,
    div_le_iff₀ h2β_pos]
  have hsum_le :
      |∑ m ∈ p, ∑ n ∈ p,
          (modes m).amplitude * (modes n).amplitude *
            Real.exp (((modes m).growthRate + (modes n).growthRate) * t) *
            ((modes m).spatialPattern x - (modes n).spatialPattern x) *
            ((modes m).waveform t x - (modes n).waveform t x)| ≤
        ∑ m ∈ p, ∑ n ∈ p,
          (Real.exp ((modes m).growthRate * t) * (modes m).amplitude) *
            (Real.exp ((modes n).growthRate * t) * (modes n).amplitude) * (εS * εW) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    have hm_pos := hb m hm
    have hn_pos := hb n hn
    have hw_pos :
        0 < (modes m).amplitude * (modes n).amplitude *
          Real.exp (((modes m).growthRate + (modes n).growthRate) * t) := by positivity
    rw [abs_mul, abs_mul, abs_of_pos hw_pos, mul_assoc]
    have hprod_le :
        |(modes m).spatialPattern x - (modes n).spatialPattern x| *
            |(modes m).waveform t x - (modes n).waveform t x| ≤ εS * εW :=
      mul_le_mul (hS m hm n hn) (hW m hm n hn) (abs_nonneg _) hεS
    have hweight_eq :
        (modes m).amplitude * (modes n).amplitude *
            Real.exp (((modes m).growthRate + (modes n).growthRate) * t) =
          (Real.exp ((modes m).growthRate * t) * (modes m).amplitude) *
            (Real.exp ((modes n).growthRate * t) * (modes n).amplitude) := by
      rw [add_mul, Real.exp_add]; ring
    rw [hweight_eq]
    exact mul_le_mul_of_nonneg_left hprod_le (by rw [← hweight_eq]; exact hw_pos.le)
  have hfactor :
      (∑ m ∈ p, ∑ n ∈ p,
          (Real.exp ((modes m).growthRate * t) * (modes m).amplitude) *
            (Real.exp ((modes n).growthRate * t) * (modes n).amplitude) * (εS * εW)) =
        (1 / 2 : ℝ) * bandAmplitude p modes t * εS * εW * (2 * bandAmplitude p modes t) := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← bandAmplitude_def]
    ring
  exact hsum_le.trans_eq hfactor

end CovarianceAndSlowVariation

end Papers.arxiv_2509_03183
