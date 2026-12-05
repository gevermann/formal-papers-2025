module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.MixingMoments
public import Papers.arxiv_2509_08924.MixingCovariance

/-!
# Discrete-Process Mixing Coefficients and Asymptotic Mixing Hierarchies

Formalizes the lag-$n$ mixing sequences $(\rho_n, \psi_n)$, their monotonicity, the asymptotic
mixing predicates `IsRhoMixing`, `IsPsiMixing`, and `IsPhiMixing` (reusing
`ProbabilityTheory.natPastSigma`, `ProbabilityTheory.natFutureSigma`, and
`ProbabilityTheory.natProcessPhiMixing` from `PaperLib`), and the implications
`IsPsiMixing → IsRhoMixing` and `IsPhiMixing → IsRhoMixing` from Section 4.1 of Pathirana and
Schenker (`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».processRhoMixing`, `processPsiMixing`: lag-$n$ mixing sequences
  $(\rho_n, \psi_n)$ on `ProbabilityTheory.natPastSigma` and `ProbabilityTheory.natFutureSigma`,
  and their antitonicity.
* `Papers.«arxiv-2509.08924».IsRhoMixing`, `IsPsiMixing`, `IsPhiMixing`: asymptotic mixing
  predicates ($\rho_n \to 0$, $\psi_n \to 0$, $\varphi_n \to 0$).
* `Papers.«arxiv-2509.08924».IsPsiMixing.isRhoMixing`, `IsPhiMixing.isRhoMixing`: process-level
  reductions to $\rho$-mixing.

## Source correspondence

Corresponds to `Sections/4_mixing.tex`, Subsection 4.1:
* `\label{def:mixing_coefficients}` (`\label{rho}`, `\label{oldpsi}`, `\label{phi}`):
  `processRhoMixing`, `processPsiMixing`, `processRhoMixing_anti`, `processPsiMixing_anti`,
  `IsRhoMixing`, `IsPsiMixing`, `IsPhiMixing`.
* `\label{prop:rho_small_psi}` and `\label{prop:phi_small_psi}` (process-level corollaries):
  `ofReal_processRhoMixing_le_processPsiMixing`, `IsPsiMixing.isRhoMixing`,
  `processRhoMixing_le_two_mul_natProcessPhiMixing_rpow`, `IsPhiMixing.isRhoMixing`.

-/

public section

open MeasureTheory Filter PaperLib
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2509_08924

section ProcessMixing

/-- Lag-$n$ maximal correlation coefficient $\rho_n = \sup_{k \in \mathbb{N}}
\rho(\mathcal{F}_k, \mathcal{F}^{k + n})$ of a process `X : ℕ → Ω → E`. -/
noncomputable def processRhoMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) (n : ℕ) : ℝ :=
  ⨆ k : ℕ,
    rhoMixing (ProbabilityTheory.natPastSigma X k)
      (ProbabilityTheory.natFutureSigma X (k + n)) μ

/-- Definitional equality for `processRhoMixing`. -/
lemma processRhoMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) (n : ℕ) :
    processRhoMixing X μ n =
      ⨆ k : ℕ,
        rhoMixing (ProbabilityTheory.natPastSigma X k)
          (ProbabilityTheory.natFutureSigma X (k + n)) μ := by rfl

/-- Lag-$n$ $\psi$-mixing coefficient $\psi_n = \sup_{k \in \mathbb{N}}
\psi(\mathcal{F}_k, \mathcal{F}^{k + n}) \in \mathbb{R}_{\ge 0}^\infty$ of `X : ℕ → Ω → E`. -/
noncomputable def processPsiMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) (n : ℕ) : ℝ≥0∞ :=
  ⨆ k : ℕ,
    psiMixing (ProbabilityTheory.natPastSigma X k)
      (ProbabilityTheory.natFutureSigma X (k + n)) μ

/-- Definitional equality for `processPsiMixing`. -/
lemma processPsiMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) (n : ℕ) :
    processPsiMixing X μ n =
      ⨆ k : ℕ,
        psiMixing (ProbabilityTheory.natPastSigma X k)
          (ProbabilityTheory.natFutureSigma X (k + n)) μ := by rfl

private lemma bddAbove_rhoMixing_process {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    BddAbove (Set.range fun k : ℕ ↦
      rhoMixing (ProbabilityTheory.natPastSigma X k)
        (ProbabilityTheory.natFutureSigma X (k + n)) μ) :=
  ⟨1, fun _ ⟨k, hk⟩ ↦ hk ▸
    rhoMixing_le_one (ProbabilityTheory.natPastSigma X k)
      (ProbabilityTheory.natFutureSigma X (k + n)) μ⟩

/-- Pointwise bound on `rhoMixing` at time `k` and lag `n` by `processRhoMixing X μ n`. -/
lemma rhoMixing_past_future_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ] (k n : ℕ) :
    rhoMixing (ProbabilityTheory.natPastSigma X k)
      (ProbabilityTheory.natFutureSigma X (k + n)) μ ≤ processRhoMixing X μ n :=
  le_ciSup (bddAbove_rhoMixing_process X μ n) k

/-- Pointwise bound on `psiMixing` at time `k` and lag `n` by `processPsiMixing X μ n`. -/
lemma psiMixing_past_future_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) (k n : ℕ) :
    psiMixing (ProbabilityTheory.natPastSigma X k)
      (ProbabilityTheory.natFutureSigma X (k + n)) μ ≤ processPsiMixing X μ n :=
  le_iSup
    (fun k ↦ psiMixing (ProbabilityTheory.natPastSigma X k)
      (ProbabilityTheory.natFutureSigma X (k + n)) μ) k

/-- Nonnegativity of `processRhoMixing X μ n` on a probability space. -/
lemma processRhoMixing_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    0 ≤ processRhoMixing X μ n :=
  (rhoMixing_nonneg _ _ μ).trans (rhoMixing_past_future_le X μ 0 n)

/-- Universal upper bound `processRhoMixing X μ n ≤ 1` on a probability space. -/
lemma processRhoMixing_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    processRhoMixing X μ n ≤ 1 :=
  ciSup_le fun k ↦
    rhoMixing_le_one (ProbabilityTheory.natPastSigma X k)
      (ProbabilityTheory.natFutureSigma X (k + n)) μ

/-- The lag-$n$ maximal correlation sequence $\rho_n$ is antitone in $n$. -/
theorem processRhoMixing_anti {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Antitone (processRhoMixing X μ) := fun m _ hmn ↦
  ciSup_le fun k ↦
    (rhoMixing_mono le_rfl
      (ProbabilityTheory.natFutureSigma_anti X (Nat.add_le_add_left hmn k))).trans
      (rhoMixing_past_future_le X μ k m)

/-- The lag-$n$ $\psi$-mixing sequence $\psi_n$ is antitone in $n$. -/
theorem processPsiMixing_anti {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) : Antitone (processPsiMixing X μ) := fun m _ hmn ↦
  iSup_le fun k ↦
    (psiMixing_mono le_rfl
      (ProbabilityTheory.natFutureSigma_anti X (Nat.add_le_add_left hmn k))).trans
      (psiMixing_past_future_le X μ k m)

/-- A process `X : ℕ → Ω → E` is $\rho$-mixing under `μ` if $\rho_n \to 0$ as $n \to \infty$. -/
def IsRhoMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) : Prop :=
  Tendsto (processRhoMixing X μ) atTop (𝓝 0)

/-- A process `X : ℕ → Ω → E` is $\psi$-mixing under `μ` if $\psi_n \to 0$ as $n \to \infty$. -/
def IsPsiMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) : Prop :=
  Tendsto (processPsiMixing X μ) atTop (𝓝 0)

/-- A process `X : ℕ → Ω → E` is $\varphi$-mixing under `μ` if
`ProbabilityTheory.natProcessPhiMixing X μ n → 0` as $n \to \infty$. -/
def IsPhiMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) : Prop :=
  Tendsto (ProbabilityTheory.natProcessPhiMixing X μ) atTop (𝓝 0)

@[simp]
lemma isRhoMixing_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) :
    IsRhoMixing X μ ↔ Tendsto (processRhoMixing X μ) atTop (𝓝 0) := by rfl

@[simp]
lemma isPsiMixing_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) :
    IsPsiMixing X μ ↔ Tendsto (processPsiMixing X μ) atTop (𝓝 0) := by rfl

@[simp]
lemma isPhiMixing_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (μ : Measure Ω) :
    IsPhiMixing X μ ↔ Tendsto (ProbabilityTheory.natProcessPhiMixing X μ) atTop (𝓝 0) := by
  rfl

end ProcessMixing

section ProcessMixingHierarchy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Process-level dominance $\rho_n \le \psi_n$ for every measurable process `X : ℕ → Ω → E`. -/
theorem ofReal_processRhoMixing_le_processPsiMixing {E : Type*} [MeasurableSpace E]
    [IsProbabilityMeasure μ] {X : ℕ → Ω → E} (hX : ∀ n : ℕ, Measurable (X n)) (n : ℕ) :
    ENNReal.ofReal (processRhoMixing X μ n) ≤ processPsiMixing X μ n := by
  by_cases htop : processPsiMixing X μ n = ⊤
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine ciSup_le fun k ↦ (ENNReal.ofReal_le_iff_le_toReal htop).mp ?_
  exact (ofReal_rhoMixing_le_psiMixing (ProbabilityTheory.natPastSigma_le hX k)
    (ProbabilityTheory.natFutureSigma_le hX (k + n))).trans (psiMixing_past_future_le X μ k n)

/-- Every measurable $\psi$-mixing process is $\rho$-mixing. -/
theorem IsPsiMixing.isRhoMixing {E : Type*} [MeasurableSpace E] [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} (hX : ∀ n : ℕ, Measurable (X n)) (hpsi : IsPsiMixing X μ) :
    IsRhoMixing X μ := by
  rw [isRhoMixing_iff]
  have h0 : Tendsto (fun n ↦ (processPsiMixing X μ n).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hpsi
  refine squeeze_zero' (Eventually.of_forall fun n ↦ processRhoMixing_nonneg X μ n) ?_ h0
  filter_upwards [hpsi.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with n hn
  exact (ENNReal.ofReal_le_iff_le_toReal hn.ne).mp
    (ofReal_processRhoMixing_le_processPsiMixing hX n)

/-- Process-level bound $\rho_n \le 2\,\varphi_n^{1/2}$ for every measurable process
`X : ℕ → Ω → E`. -/
theorem processRhoMixing_le_two_mul_natProcessPhiMixing_rpow {E : Type*} [MeasurableSpace E]
    [IsProbabilityMeasure μ] {X : ℕ → Ω → E} (hX : ∀ n : ℕ, Measurable (X n)) (n : ℕ) :
    processRhoMixing X μ n ≤ 2 * (ProbabilityTheory.natProcessPhiMixing X μ n) ^ (1 / 2 : ℝ) :=
  ciSup_le fun k ↦
    (rhoMixing_le_two_mul_phiMixing_rpow (ProbabilityTheory.natPastSigma_le hX k)
      (ProbabilityTheory.natFutureSigma_le hX (k + n))).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ProbabilityTheory.phiMixing_nonneg _ _ μ)
          (ProbabilityTheory.phiMixing_natPastSigma_natFutureSigma_le X μ k n) (by positivity))
        zero_le_two)

/-- Every measurable $\varphi$-mixing process is $\rho$-mixing. -/
theorem IsPhiMixing.isRhoMixing {E : Type*} [MeasurableSpace E] [IsProbabilityMeasure μ]
    {X : ℕ → Ω → E} (hX : ∀ n : ℕ, Measurable (X n)) (hphi : IsPhiMixing X μ) :
    IsRhoMixing X μ := by
  rw [isRhoMixing_iff]
  have hpow : Tendsto (fun n ↦ (ProbabilityTheory.natProcessPhiMixing X μ n) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
        hphi
  exact squeeze_zero (fun n ↦ processRhoMixing_nonneg X μ n)
    (fun n ↦ processRhoMixing_le_two_mul_natProcessPhiMixing_rpow hX n)
    (by simpa only [mul_zero] using hpow.const_mul 2)

end ProcessMixingHierarchy

end Papers.arxiv_2509_08924
