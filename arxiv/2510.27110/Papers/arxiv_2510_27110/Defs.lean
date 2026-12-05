module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shtendel, Ayush Bhandari, "Unlimited
   Sampling of Multiband Signals: Single-Channel Acquisition and Recovery", arXiv:2510.27110
   (v1), https://arxiv.org/abs/2510.27110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.Fourier.ModuloSampling
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Finsupp.Basic

/-!
# Unlimited Sampling of Multiband Signals: Signal Model, Modulo Operator, and FIR Filters

This module formalizes the foundational definitions and Section II (§II, lines 82–129,
Equations (1)–(5)) of Gal Shtendel and Ayush Bhandari, *"Unlimited Sampling of Multiband
Signals: Single-Channel Acquisition and Recovery"*, IEEE Signal Processing Letters (2025),
`arXiv:2510.27110v1`:

1. **Multiband signal model** (`multibandSignal`, `IsMultibandBaseband`, `HasDisjointBands`,
   `HasDisjointBands.injective`, `IsMultibandSignal`, Equation (1) / `\label{eq:MBsig}`).
2. **Uniform point sampling and modulated baseband sequences** (`sampleSeq`,
   `modulatedBasebandSeq`, `sampleSeq_multibandSignal_eq_sum_modulatedBasebandSeq`,
   `IsSeqBounded`).
3. **Finitely supported discrete FIR filters and sequence convolution** (`filterConv`,
   `deltaZeroFilter`, `filterPow`, `seqConv`, `filterL1Norm`, submultiplicativity
   `filterL1Norm_filterConv_le`, and Young's $\ell^1$-$\ell^\infty$ inequality
   `norm_seqConv_le_filterL1Norm_mul`).
4. **Centered modulo operator and modulo decomposition** built on canonical `Real.centeredModulo`
   and `Real.moduloResidue` from `PaperLib.Analysis.Fourier.ModuloSampling`
   (`centeredModulo_eq_arg_exp`, `centeredModulo_eq_arg_exp_of_ne_neg`, `centeredModComplex`,
   `modResidualComplex`, `IsTwoLambdaGaussianInt`, Equations (2)–(3) / `\label{eq:fwd}`,
   `\label{eq:decomp}`).
5. **Finite-difference filter $\Delta$, character twist, and single-band modulated filter $\psi$**
   (`deltaFilter`, `filterPow_deltaFilter_apply`, `seqConv_filterPow_deltaFilter_apply`,
   `twistFilter`, `singleBandFilter`, Equation (4) `filterPow_singleBandFilter_apply`, and
   Equation (5) / `\label{eq:psi_delta}` `seqConv_filterPow_singleBandFilter`).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Finset
open scoped BigOperators

namespace Papers.arxiv_2510_27110

/-! ## Section 1: Multiband Signal Model (Equation (1)) -/

/-- A complex-valued $P$-band multiband (MB) signal (Equation (1), `\label{eq:MBsig}`):
$$x(t) = \sum_{p=0}^{P-1} \varphi_p(t) e^{-\jmath \omega_p t},$$
comprising $P$ baseband components $\varphi_p : \mathbb{R} \to \mathbb{C}$ modulated to carrier
frequencies $\omega_p \in \mathbb{R}$. -/
def multibandSignal {P : ℕ} (ω : Fin P → ℝ) (φ : Fin P → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ p : Fin P, φ p t * Complex.exp (-Complex.I * (ω p : ℂ) * (t : ℂ))

theorem multibandSignal_def {P : ℕ} (ω : Fin P → ℝ) (φ : Fin P → ℝ → ℂ) (t : ℝ) :
    multibandSignal ω φ t =
      ∑ p : Fin P, φ p t * Complex.exp (-Complex.I * (ω p : ℂ) * (t : ℂ)) := by
  unfold multibandSignal; rfl

@[simp]
theorem multibandSignal_apply {P : ℕ} (ω : Fin P → ℝ) (φ : Fin P → ℝ → ℂ) (t : ℝ) :
    multibandSignal ω φ t =
      ∑ p : Fin P, φ p t * Complex.exp (-Complex.I * (ω p : ℂ) * (t : ℂ)) := by
  unfold multibandSignal; rfl

theorem multibandSignal_zero (ω : Fin 0 → ℝ) (φ : Fin 0 → ℝ → ℂ) (t : ℝ) :
    multibandSignal ω φ t = 0 := by
  simp [multibandSignal]

/-- Single-band ($P = 1$) bandpass specialization $x_{\mathrm{BP}}(t) = \varphi_0(t)
e^{-\jmath \omega_0 t}$ (§II, line 117). -/
theorem multibandSignal_one (ω : Fin 1 → ℝ) (φ : Fin 1 → ℝ → ℂ) (t : ℝ) :
    multibandSignal ω φ t =
      φ 0 t * Complex.exp (-Complex.I * (ω 0 : ℂ) * (t : ℂ)) := by
  simp [multibandSignal]

/-- Helper: a purely imaginary complex exponential $\exp(-\jmath \theta)$ with
$\theta \in \mathbb{R}$ has unit norm. -/
theorem norm_exp_neg_I_mul_ofReal (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  have h : -Complex.I * (a : ℂ) * (b : ℂ) = ((-(a * b) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem norm_exp_neg_I_mul_three_ofReal (a b c : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ) * (c : ℂ))‖ = 1 := by
  have h : -Complex.I * (a : ℂ) * (b : ℂ) * (c : ℂ) =
      ((-(a * b * c) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The $P$ baseband signals $\{\varphi_p\}_{p=0}^{P-1}$ belong to
$\mathcal{B}_{\Omega_{\mathsf{B}}}$ (each $\varphi_p$ is $\Omega_{\mathsf{B}}$-bandlimited and
continuous) with uniform amplitude bound $\|\varphi\|_\infty = \max_p \|\varphi_p\|_\infty \le M$
(Equation (1), Lemma 1). -/
def IsMultibandBaseband {P : ℕ} (Ω_B M : ℝ) (φ : Fin P → ℝ → ℂ) : Prop :=
  ∀ p : Fin P, MeasureTheory.IsBandLimited Ω_B (φ p) ∧ Continuous (φ p) ∧ ∀ t : ℝ, ‖φ p t‖ ≤ M

theorem isMultibandBaseband_def {P : ℕ} (Ω_B M : ℝ) (φ : Fin P → ℝ → ℂ) :
    IsMultibandBaseband Ω_B M φ =
      (∀ p : Fin P, MeasureTheory.IsBandLimited Ω_B (φ p) ∧
        Continuous (φ p) ∧ ∀ t : ℝ, ‖φ p t‖ ≤ M) := by
  unfold IsMultibandBaseband; rfl

@[simp]
theorem isMultibandBaseband_iff {P : ℕ} {Ω_B M : ℝ} {φ : Fin P → ℝ → ℂ} :
    IsMultibandBaseband Ω_B M φ ↔
      ∀ p : Fin P, MeasureTheory.IsBandLimited Ω_B (φ p) ∧
        Continuous (φ p) ∧ ∀ t : ℝ, ‖φ p t‖ ≤ M := by
  unfold IsMultibandBaseband; rfl

theorem IsMultibandBaseband.isBandLimited {P : ℕ} {Ω_B M : ℝ} {φ : Fin P → ℝ → ℂ}
    (h : IsMultibandBaseband Ω_B M φ) (p : Fin P) :
    MeasureTheory.IsBandLimited Ω_B (φ p) :=
  (h p).1

theorem IsMultibandBaseband.continuous {P : ℕ} {Ω_B M : ℝ} {φ : Fin P → ℝ → ℂ}
    (h : IsMultibandBaseband Ω_B M φ) (p : Fin P) :
    Continuous (φ p) :=
  (h p).2.1

theorem IsMultibandBaseband.norm_le {P : ℕ} {Ω_B M : ℝ} {φ : Fin P → ℝ → ℂ}
    (h : IsMultibandBaseband Ω_B M φ) (p : Fin P) (t : ℝ) :
    ‖φ p t‖ ≤ M :=
  (h p).2.2 t

theorem IsMultibandBaseband.norm_multibandSignal_le {P : ℕ} {Ω_B M : ℝ}
    {φ : Fin P → ℝ → ℂ} (h : IsMultibandBaseband Ω_B M φ) (ω : Fin P → ℝ) (t : ℝ) :
    ‖multibandSignal ω φ t‖ ≤ (P : ℝ) * M := by
  calc
    ‖multibandSignal ω φ t‖
      ≤ ∑ p : Fin P, ‖φ p t * Complex.exp (-Complex.I * (ω p : ℂ) * (t : ℂ))‖ :=
      norm_sum_le _ _
    _ = ∑ p : Fin P, ‖φ p t‖ := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
    _ ≤ ∑ _p : Fin P, M := Finset.sum_le_sum fun p _ ↦ h.norm_le p t
    _ = (P : ℝ) * M := by simp

/-- Disjoint carrier-band separation assumption (§II, line 92):
$|\omega_p - \omega_q| > \Omega_{\mathsf{B}}$ for all $p \ne q$ in $\mathbb{I}_P$. -/
def HasDisjointBands {P : ℕ} (Ω_B : ℝ) (ω : Fin P → ℝ) : Prop :=
  ∀ p q : Fin P, p ≠ q → Ω_B < |ω p - ω q|

theorem hasDisjointBands_def {P : ℕ} (Ω_B : ℝ) (ω : Fin P → ℝ) :
    HasDisjointBands Ω_B ω = (∀ p q : Fin P, p ≠ q → Ω_B < |ω p - ω q|) := by
  unfold HasDisjointBands; rfl

@[simp]
theorem hasDisjointBands_iff {P : ℕ} {Ω_B : ℝ} {ω : Fin P → ℝ} :
    HasDisjointBands Ω_B ω ↔ ∀ p q : Fin P, p ≠ q → Ω_B < |ω p - ω q| := by
  unfold HasDisjointBands; rfl

/-- Under `0 ≤ Ω_B`, disjoint spectral bands `HasDisjointBands Ω_B ω` imply that the carrier
frequencies $\omega_0, \dots, \omega_{P-1}$ are pairwise distinct (`Function.Injective ω`),
so $\#\Omega_{\mathsf{C}} = P$. -/
theorem HasDisjointBands.injective {P : ℕ} {Ω_B : ℝ} {ω : Fin P → ℝ}
    (h : HasDisjointBands Ω_B ω) (hΩ : 0 ≤ Ω_B) :
    Function.Injective ω := by
  intro p q hpq
  by_contra hne
  have hlt : Ω_B < |ω p - ω q| := h p q hne
  rw [hpq, sub_self, abs_zero] at hlt
  linarith

theorem HasDisjointBands.card_image_univ {P : ℕ} {Ω_B : ℝ} {ω : Fin P → ℝ}
    (h : HasDisjointBands Ω_B ω) (hΩ : 0 ≤ Ω_B) :
    (Finset.univ.image ω).card = P := by
  rw [Finset.card_image_of_injective _ (h.injective hΩ), Finset.card_fin]

/-- Predicate characterizing a $P$-band multiband signal $x : \mathbb{R} \to \mathbb{C}$ with
half-bandwidth $\Omega_{\mathsf{B}}$, baseband amplitude bound $M$, disjoint carrier frequencies
$\omega$, and baseband components $\varphi$ (Equation (1)). -/
def IsMultibandSignal {P : ℕ} (Ω_B M : ℝ) (ω : Fin P → ℝ) (φ : Fin P → ℝ → ℂ)
    (x : ℝ → ℂ) : Prop :=
  IsMultibandBaseband Ω_B M φ ∧ HasDisjointBands Ω_B ω ∧ x = multibandSignal ω φ

theorem isMultibandSignal_def {P : ℕ} (Ω_B M : ℝ) (ω : Fin P → ℝ) (φ : Fin P → ℝ → ℂ)
    (x : ℝ → ℂ) :
    IsMultibandSignal Ω_B M ω φ x =
      (IsMultibandBaseband Ω_B M φ ∧ HasDisjointBands Ω_B ω ∧ x = multibandSignal ω φ) := by
  unfold IsMultibandSignal; rfl

@[simp]
theorem isMultibandSignal_iff {P : ℕ} {Ω_B M : ℝ} {ω : Fin P → ℝ} {φ : Fin P → ℝ → ℂ}
    {x : ℝ → ℂ} :
    IsMultibandSignal Ω_B M ω φ x ↔
      IsMultibandBaseband Ω_B M φ ∧ HasDisjointBands Ω_B ω ∧ x = multibandSignal ω φ := by
  unfold IsMultibandSignal; rfl

theorem IsMultibandSignal.baseband {P : ℕ} {Ω_B M : ℝ} {ω : Fin P → ℝ}
    {φ : Fin P → ℝ → ℂ} {x : ℝ → ℂ} (h : IsMultibandSignal Ω_B M ω φ x) :
    IsMultibandBaseband Ω_B M φ :=
  h.1

theorem IsMultibandSignal.disjointBands {P : ℕ} {Ω_B M : ℝ} {ω : Fin P → ℝ}
    {φ : Fin P → ℝ → ℂ} {x : ℝ → ℂ} (h : IsMultibandSignal Ω_B M ω φ x) :
    HasDisjointBands Ω_B ω :=
  h.2.1

theorem IsMultibandSignal.eq_multibandSignal {P : ℕ} {Ω_B M : ℝ} {ω : Fin P → ℝ}
    {φ : Fin P → ℝ → ℂ} {x : ℝ → ℂ} (h : IsMultibandSignal Ω_B M ω φ x) :
    x = multibandSignal ω φ :=
  h.2.2

/-! ## Section 2: Uniform Point Sampling and Modulated Baseband Sequences -/

/-- Uniform point sampling of a continuous-time signal $f : \mathbb{R} \to \mathbb{C}$ with sampling
period $T_{\mathsf{S}}$: $f[k] = f(k T_{\mathsf{S}})$ for $k \in \mathbb{Z}$. -/
def sampleSeq (T_S : ℝ) (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  f ((k : ℝ) * T_S)

theorem sampleSeq_def (T_S : ℝ) (f : ℝ → ℂ) (k : ℤ) :
    sampleSeq T_S f k = f ((k : ℝ) * T_S) := by
  unfold sampleSeq; rfl

@[simp]
theorem sampleSeq_apply (T_S : ℝ) (f : ℝ → ℂ) (k : ℤ) :
    sampleSeq T_S f k = f ((k : ℝ) * T_S) := by
  unfold sampleSeq; rfl

theorem norm_sampleSeq_le {T_S M : ℝ} {f : ℝ → ℂ} (hf : ∀ t : ℝ, ‖f t‖ ≤ M) (k : ℤ) :
    ‖sampleSeq T_S f k‖ ≤ M :=
  hf ((k : ℝ) * T_S)

/-- Sampled modulated baseband sequence (§II.A, line 158; Supplementary Material line 338):
$$\widetilde{\varphi}_p[k] = \varphi_p(k T_{\mathsf{S}}) e^{-\jmath \omega_p k T_{\mathsf{S}}}.$$ -/
def modulatedBasebandSeq (T_S ω_p : ℝ) (φ_p : ℝ → ℂ) (k : ℤ) : ℂ :=
  φ_p ((k : ℝ) * T_S) * Complex.exp (-Complex.I * (ω_p : ℂ) * (k : ℂ) * (T_S : ℂ))

theorem modulatedBasebandSeq_def (T_S ω_p : ℝ) (φ_p : ℝ → ℂ) (k : ℤ) :
    modulatedBasebandSeq T_S ω_p φ_p k =
      φ_p ((k : ℝ) * T_S) * Complex.exp (-Complex.I * (ω_p : ℂ) * (k : ℂ) * (T_S : ℂ)) := by
  unfold modulatedBasebandSeq; rfl

@[simp]
theorem modulatedBasebandSeq_apply (T_S ω_p : ℝ) (φ_p : ℝ → ℂ) (k : ℤ) :
    modulatedBasebandSeq T_S ω_p φ_p k =
      φ_p ((k : ℝ) * T_S) * Complex.exp (-Complex.I * (ω_p : ℂ) * (k : ℂ) * (T_S : ℂ)) := by
  unfold modulatedBasebandSeq; rfl

theorem modulatedBasebandSeq_eq_sampleSeq_mul (T_S ω_p : ℝ) (φ_p : ℝ → ℂ) (k : ℤ) :
    modulatedBasebandSeq T_S ω_p φ_p k =
      sampleSeq T_S φ_p k * Complex.exp (-Complex.I * (ω_p : ℂ) * (k : ℂ) * (T_S : ℂ)) := by
  unfold modulatedBasebandSeq sampleSeq; rfl

theorem norm_modulatedBasebandSeq (T_S ω_p : ℝ) (φ_p : ℝ → ℂ) (k : ℤ) :
    ‖modulatedBasebandSeq T_S ω_p φ_p k‖ = ‖sampleSeq T_S φ_p k‖ := by
  have hcast : (-Complex.I * (ω_p : ℂ) * (k : ℂ) * (T_S : ℂ)) =
      (-Complex.I * (ω_p : ℂ) * ((k : ℝ) : ℂ) * (T_S : ℂ)) := by
    simp
  rw [modulatedBasebandSeq_eq_sampleSeq_mul, norm_mul, hcast,
    norm_exp_neg_I_mul_three_ofReal, mul_one]

/-- Pointwise decomposition of the sampled multiband signal $x[k] = x(k T_{\mathsf{S}})$ into the
sum of its $P$ sampled modulated baseband sequences $\widetilde{\varphi}_p[k]$. -/
theorem sampleSeq_multibandSignal_eq_sum_modulatedBasebandSeq {P : ℕ} (T_S : ℝ)
    (ω : Fin P → ℝ) (φ : Fin P → ℝ → ℂ) (k : ℤ) :
    sampleSeq T_S (multibandSignal ω φ) k =
      ∑ p : Fin P, modulatedBasebandSeq T_S (ω p) (φ p) k := by
  simp only [sampleSeq_apply, multibandSignal_apply, modulatedBasebandSeq_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  push_cast
  ring_nf

/-- Uniform $\ell^\infty$ sequence bound $\|x\|_\infty = \sup_{k \in \mathbb{Z}} |x[k]| \le M$
(§I, Notation, line 82). -/
def IsSeqBounded (x : ℤ → ℂ) (M : ℝ) : Prop :=
  ∀ k : ℤ, ‖x k‖ ≤ M

theorem isSeqBounded_def (x : ℤ → ℂ) (M : ℝ) :
    IsSeqBounded x M = (∀ k : ℤ, ‖x k‖ ≤ M) := by
  unfold IsSeqBounded; rfl

@[simp]
theorem isSeqBounded_iff {x : ℤ → ℂ} {M : ℝ} :
    IsSeqBounded x M ↔ ∀ k : ℤ, ‖x k‖ ≤ M := by
  unfold IsSeqBounded; rfl

theorem isSeqBounded_sampleSeq {T_S M : ℝ} {f : ℝ → ℂ} (hf : ∀ t : ℝ, ‖f t‖ ≤ M) :
    IsSeqBounded (sampleSeq T_S f) M :=
  fun k ↦ hf ((k : ℝ) * T_S)

theorem isSeqBounded_modulatedBasebandSeq {T_S ω_p M : ℝ} {φ_p : ℝ → ℂ}
    (hφ : ∀ t : ℝ, ‖φ_p t‖ ≤ M) :
    IsSeqBounded (modulatedBasebandSeq T_S ω_p φ_p) M := by
  intro k
  rw [norm_modulatedBasebandSeq]
  exact hφ ((k : ℝ) * T_S)

/-! ## Section 3: Discrete FIR Filters (`ℤ →₀ ℂ`), Convolution, and Young's Inequality -/

/-- Discrete convolution $h_1 \ast h_2$ of two finitely supported FIR filters
$h_1, h_2 : \mathbb{Z} \to_0 \mathbb{C}$, defined by
$(h_1 \ast h_2)[k] = \sum_{n \in \mathrm{supp}(h_1)} h_1[n]\, h_2[k - n]$. -/
def filterConv (h₁ h₂ : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  h₁.sum fun n a ↦ h₂.sum fun m b ↦ Finsupp.single (n + m) (a * b)

theorem filterConv_def (h₁ h₂ : ℤ →₀ ℂ) :
    filterConv h₁ h₂ =
      h₁.sum fun n a ↦ h₂.sum fun m b ↦ Finsupp.single (n + m) (a * b) := by
  unfold filterConv; rfl

private theorem sum_support_single_add_apply (h₂ : ℤ →₀ ℂ) (n k : ℤ) (a : ℂ) :
    (∑ m ∈ h₂.support, (Finsupp.single (n + m) (a * h₂ m) : ℤ →₀ ℂ) k) =
      a * h₂ (k - n) := by
  have hrew : ∀ m : ℤ, (Finsupp.single (n + m) (a * h₂ m) : ℤ →₀ ℂ) k =
      if m = k - n then a * h₂ m else 0 := by
    intro m
    rw [Finsupp.single_apply]
    by_cases hmk : n + m = k
    · have hm : m = k - n := by omega
      simp only [hm, add_sub_cancel, ↓reduceIte]
    · have hm : m ≠ k - n := by omega
      simp only [hmk, hm, ↓reduceIte]
  simp_rw [hrew]
  rw [Finset.sum_ite_eq']
  by_cases hmem : k - n ∈ h₂.support
  · simp [hmem]
  · simp only [hmem, ↓reduceIte]
    rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]

/-- Pointwise formula for discrete filter convolution:
$(h_1 \ast h_2)[k] = \sum_{n \in \mathrm{supp}(h_1)} h_1[n]\, h_2[k - n]$. -/
@[simp]
theorem filterConv_apply (h₁ h₂ : ℤ →₀ ℂ) (k : ℤ) :
    filterConv h₁ h₂ k = ∑ n ∈ h₁.support, h₁ n * h₂ (k - n) := by
  unfold filterConv
  rw [Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only
  rw [Finsupp.sum_apply]
  exact sum_support_single_add_apply h₂ n k (h₁ n)

/-- Filter convolution evaluated over any finite superset $S \supseteq \mathrm{supp}(h_1)$. -/
theorem filterConv_apply_of_subset (h₁ h₂ : ℤ →₀ ℂ) {S : Finset ℤ}
    (hS : h₁.support ⊆ S) (k : ℤ) :
    filterConv h₁ h₂ k = ∑ n ∈ S, h₁ n * h₂ (k - n) := by
  rw [filterConv_apply]
  refine Finset.sum_subset hS fun n _ hn ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

/-- Support bound for discrete filter convolution:
$\mathrm{supp}(h_1 \ast h_2) \subseteq \mathrm{supp}(h_1) + \mathrm{supp}(h_2)$. -/
theorem filterConv_support_subset (h₁ h₂ : ℤ →₀ ℂ) :
    (filterConv h₁ h₂).support ⊆
      h₁.support.biUnion fun n ↦ h₂.support.image fun m ↦ n + m := by
  intro k hk
  rw [Finsupp.mem_support_iff, filterConv_apply] at hk
  obtain ⟨n, hn, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hkn : k - n ∈ h₂.support :=
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [Finset.mem_biUnion]
  refine ⟨n, hn, Finset.mem_image.mpr ⟨k - n, hkn, by omega⟩⟩

/-- Commutativity of discrete filter convolution: $h_1 \ast h_2 = h_2 \ast h_1$. -/
theorem filterConv_comm (h₁ h₂ : ℤ →₀ ℂ) :
    filterConv h₁ h₂ = filterConv h₂ h₁ := by
  ext k
  rw [filterConv_apply, filterConv_apply]
  simp_rw [← sum_support_single_add_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [add_comm n m, mul_comm (h₁ n) (h₂ m)]

/-- Right-hand pointwise formula for filter convolution:
$(h_1 \ast h_2)[k] = \sum_{m \in \mathrm{supp}(h_2)} h_1[k - m]\, h_2[m]$. -/
theorem filterConv_apply_right (h₁ h₂ : ℤ →₀ ℂ) (k : ℤ) :
    filterConv h₁ h₂ k = ∑ m ∈ h₂.support, h₁ (k - m) * h₂ m := by
  rw [filterConv_comm]
  simp only [filterConv_apply]
  refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

@[simp]
theorem filterConv_zero_left (h : ℤ →₀ ℂ) : filterConv 0 h = 0 := by
  ext k; simp

@[simp]
theorem filterConv_zero_right (h : ℤ →₀ ℂ) : filterConv h 0 = 0 := by
  rw [filterConv_comm, filterConv_zero_left]

theorem filterConv_add_left (h₁ h₂ h₃ : ℤ →₀ ℂ) :
    filterConv (h₁ + h₂) h₃ = filterConv h₁ h₃ + filterConv h₂ h₃ := by
  ext k
  have hsub₁ : h₁.support ⊆ h₁.support ∪ h₂.support := Finset.subset_union_left
  have hsub₂ : h₂.support ⊆ h₁.support ∪ h₂.support := Finset.subset_union_right
  have hsub₁₂ : (h₁ + h₂).support ⊆ h₁.support ∪ h₂.support := Finsupp.support_add
  rw [Finsupp.add_apply,
    filterConv_apply_of_subset (h₁ + h₂) h₃ hsub₁₂,
    filterConv_apply_of_subset h₁ h₃ hsub₁,
    filterConv_apply_of_subset h₂ h₃ hsub₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finsupp.add_apply, add_mul]

theorem filterConv_add_right (h₁ h₂ h₃ : ℤ →₀ ℂ) :
    filterConv h₁ (h₂ + h₃) = filterConv h₁ h₂ + filterConv h₁ h₃ := by
  rw [filterConv_comm h₁ (h₂ + h₃), filterConv_add_left,
    filterConv_comm h₂ h₁, filterConv_comm h₃ h₁]

theorem filterConv_single_left (m : ℤ) (a : ℂ) (h : ℤ →₀ ℂ) (k : ℤ) :
    filterConv (Finsupp.single m a) h k = a * h (k - m) := by
  rw [filterConv_apply_of_subset (Finsupp.single m a) h Finsupp.support_single_subset]
  simp

theorem filterConv_single_right (h : ℤ →₀ ℂ) (m : ℤ) (a : ℂ) (k : ℤ) :
    filterConv h (Finsupp.single m a) k = h (k - m) * a := by
  rw [filterConv_comm, filterConv_single_left, mul_comm]

@[simp]
theorem filterConv_single_single (n m : ℤ) (a b : ℂ) :
    filterConv (Finsupp.single n a) (Finsupp.single m b) =
      Finsupp.single (n + m) (a * b) := by
  ext k
  rw [filterConv_single_left, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : m = k - n
  · simp only [h, add_sub_cancel, ↓reduceIte]
  · have hk : n + m ≠ k := by omega
    simp only [h, hk, ↓reduceIte, mul_zero]

/-- The Kronecker impulse filter $\delta_0 = \delta[\cdot] : \mathbb{Z} \to_0 \mathbb{C}$ with
$\delta_0[0] = 1$ and $\delta_0[k] = 0$ for $k \ne 0$, serving as the identity for `filterConv`. -/
def deltaZeroFilter : ℤ →₀ ℂ :=
  Finsupp.single 0 1

theorem deltaZeroFilter_def : deltaZeroFilter = Finsupp.single 0 1 := by
  unfold deltaZeroFilter; rfl

@[simp]
theorem deltaZeroFilter_apply (k : ℤ) :
    deltaZeroFilter k = if k = 0 then 1 else 0 := by
  simp [deltaZeroFilter, Finsupp.single_apply, eq_comm]

@[simp]
theorem deltaZeroFilter_support : deltaZeroFilter.support = {0} := by
  ext k
  simp [Finsupp.mem_support_iff]

@[simp]
theorem deltaZeroFilter_filterConv (h : ℤ →₀ ℂ) :
    filterConv deltaZeroFilter h = h := by
  ext k
  rw [deltaZeroFilter_def, filterConv_single_left, sub_zero, one_mul]

@[simp]
theorem filterConv_deltaZeroFilter (h : ℤ →₀ ℂ) :
    filterConv h deltaZeroFilter = h := by
  rw [filterConv_comm, deltaZeroFilter_filterConv]

/-- Discrete convolution $(h \ast x)[k] = \sum_{n \in \mathrm{supp}(h)} h[n]\, x[k - n]$ of a
finitely supported FIR filter $h : \mathbb{Z} \to_0 \mathbb{C}$ with an arbitrary discrete
sequence $x : \mathbb{Z} \to \mathbb{C}$. -/
def seqConv (h : ℤ →₀ ℂ) (x : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ n ∈ h.support, h n * x (k - n)

theorem seqConv_def (h : ℤ →₀ ℂ) (x : ℤ → ℂ) (k : ℤ) :
    seqConv h x k = ∑ n ∈ h.support, h n * x (k - n) := by
  unfold seqConv; rfl

@[simp]
theorem seqConv_apply (h : ℤ →₀ ℂ) (x : ℤ → ℂ) (k : ℤ) :
    seqConv h x k = ∑ n ∈ h.support, h n * x (k - n) := by
  unfold seqConv; rfl

/-- `seqConv` evaluated over any finite superset $S \supseteq \mathrm{supp}(h)$. -/
theorem seqConv_apply_of_subset (h : ℤ →₀ ℂ) (x : ℤ → ℂ) {S : Finset ℤ}
    (hS : h.support ⊆ S) (k : ℤ) :
    seqConv h x k = ∑ n ∈ S, h n * x (k - n) := by
  rw [seqConv_apply]
  refine Finset.sum_subset hS fun n _ hn ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

/-- `filterConv` agrees pointwise with `seqConv`. -/
theorem filterConv_eq_seqConv (h₁ h₂ : ℤ →₀ ℂ) (k : ℤ) :
    filterConv h₁ h₂ k = seqConv h₁ (fun m ↦ h₂ m) k := by
  rw [filterConv_apply, seqConv_apply]

theorem seqConv_zero_left (x : ℤ → ℂ) (k : ℤ) : seqConv 0 x k = 0 := by
  simp [seqConv]

theorem seqConv_zero_right (h : ℤ →₀ ℂ) (k : ℤ) : seqConv h 0 k = 0 := by
  simp [seqConv]

theorem seqConv_add_left (h₁ h₂ : ℤ →₀ ℂ) (x : ℤ → ℂ) (k : ℤ) :
    seqConv (h₁ + h₂) x k = seqConv h₁ x k + seqConv h₂ x k := by
  have hsub₁ : h₁.support ⊆ h₁.support ∪ h₂.support := Finset.subset_union_left
  have hsub₂ : h₂.support ⊆ h₁.support ∪ h₂.support := Finset.subset_union_right
  have hsub₁₂ : (h₁ + h₂).support ⊆ h₁.support ∪ h₂.support := Finsupp.support_add
  rw [seqConv_apply_of_subset (h₁ + h₂) x hsub₁₂,
    seqConv_apply_of_subset h₁ x hsub₁,
    seqConv_apply_of_subset h₂ x hsub₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finsupp.add_apply, add_mul]

theorem seqConv_single_left (m : ℤ) (a : ℂ) (x : ℤ → ℂ) (k : ℤ) :
    seqConv (Finsupp.single m a) x k = a * x (k - m) := by
  rw [seqConv_apply_of_subset (Finsupp.single m a) x Finsupp.support_single_subset]
  simp

theorem seqConv_deltaZeroFilter (x : ℤ → ℂ) (k : ℤ) :
    seqConv deltaZeroFilter x k = x k := by
  rw [deltaZeroFilter_def, seqConv_single_left, sub_zero, one_mul]

/-- Linearity of `seqConv` in the sequence argument: addition. -/
theorem seqConv_add (h : ℤ →₀ ℂ) (x y : ℤ → ℂ) (k : ℤ) :
    seqConv h (x + y) k = seqConv h x k + seqConv h y k := by
  simp only [seqConv_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Linearity of `seqConv` in the sequence argument: subtraction (used in Equation (13),
`\label{eq:filt_decomp}`). -/
theorem seqConv_sub (h : ℤ →₀ ℂ) (x y : ℤ → ℂ) (k : ℤ) :
    seqConv h (x - y) k = seqConv h x k - seqConv h y k := by
  simp only [seqConv_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `seqConv` in the sequence argument: negation. -/
theorem seqConv_neg (h : ℤ →₀ ℂ) (x : ℤ → ℂ) (k : ℤ) :
    seqConv h (-x) k = -seqConv h x k := by
  simp only [seqConv_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Linearity of `seqConv` in the sequence argument: scalar multiplication. -/
theorem seqConv_smul (h : ℤ →₀ ℂ) (c : ℂ) (x : ℤ → ℂ) (k : ℤ) :
    seqConv h (fun m ↦ c * x m) k = c * seqConv h x k := by
  simp only [seqConv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Linearity of `seqConv` over a finite sum of sequences. -/
theorem seqConv_finset_sum {ι : Type*} (h : ℤ →₀ ℂ) (s : Finset ι) (x : ι → ℤ → ℂ)
    (k : ℤ) :
    seqConv h (fun m ↦ ∑ i ∈ s, x i m) k = ∑ i ∈ s, seqConv h (x i) k := by
  simp only [seqConv_apply]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Associativity of `seqConv` with `filterConv`:
$((h_1 \ast h_2) \ast x)[k] = (h_1 \ast (h_2 \ast x))[k]$. -/
theorem seqConv_filterConv (h₁ h₂ : ℤ →₀ ℂ) (x : ℤ → ℂ) (k : ℤ) :
    seqConv (filterConv h₁ h₂) x k = seqConv h₁ (seqConv h₂ x) k := by
  let S : Finset ℤ := h₁.support.biUnion fun n ↦ h₂.support.image fun m ↦ n + m
  rw [seqConv_apply_of_subset (filterConv h₁ h₂) x (filterConv_support_subset h₁ h₂)]
  simp only [filterConv_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [seqConv_apply, Finset.mul_sum]
  have hsub : (h₂.support.image fun m ↦ n + m) ⊆ S :=
    Finset.subset_biUnion_of_mem (fun n ↦ h₂.support.image fun m ↦ n + m) hn
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hidx : k - (n + m) = k - n - m := by omega
    have hnm : n + m - n = m := by omega
    rw [hidx, hnm, mul_assoc]
  · intro l _ hl
    have hmem : l - n ∉ h₂.support := by
      intro hln
      exact hl (Finset.mem_image.mpr ⟨l - n, hln, by omega⟩)
    rw [Finsupp.notMem_support_iff.mp hmem, mul_zero, zero_mul]

/-- Associativity of discrete filter convolution:
$(h_1 \ast h_2) \ast h_3 = h_1 \ast (h_2 \ast h_3)$. -/
theorem filterConv_assoc (h₁ h₂ h₃ : ℤ →₀ ℂ) :
    filterConv (filterConv h₁ h₂) h₃ = filterConv h₁ (filterConv h₂ h₃) := by
  ext k
  have h1 : filterConv (filterConv h₁ h₂) h₃ k =
      seqConv (filterConv h₁ h₂) (fun m ↦ h₃ m) k := by
    rw [filterConv_apply, seqConv_apply]
  have h2 : filterConv h₁ (filterConv h₂ h₃) k =
      seqConv h₁ (seqConv h₂ (fun m ↦ h₃ m)) k := by
    simp only [filterConv_apply, seqConv_apply]
  rw [h1, h2, seqConv_filterConv]

/-- Iterated $N$-th order filter convolution power $h^N = h \ast h^{N-1}$ with $h^0 = \delta_0$
(§II, line 119; Lemma 1, line 150). -/
def filterPow (h : ℤ →₀ ℂ) : ℕ → (ℤ →₀ ℂ)
  | 0 => deltaZeroFilter
  | N + 1 => filterConv h (filterPow h N)

@[simp]
theorem filterPow_zero (h : ℤ →₀ ℂ) : filterPow h 0 = deltaZeroFilter := by
  rfl

@[simp]
theorem filterPow_succ (h : ℤ →₀ ℂ) (N : ℕ) :
    filterPow h (N + 1) = filterConv h (filterPow h N) := by
  rfl

theorem filterPow_one (h : ℤ →₀ ℂ) : filterPow h 1 = h := by
  simp

theorem filterPow_succ_right (h : ℤ →₀ ℂ) (N : ℕ) :
    filterPow h (N + 1) = filterConv (filterPow h N) h := by
  rw [filterPow_succ, filterConv_comm]

theorem filterPow_add (h : ℤ →₀ ℂ) (M N : ℕ) :
    filterPow h (M + N) = filterConv (filterPow h M) (filterPow h N) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_add, filterPow_succ, ih, filterPow_succ, filterConv_assoc]

/-- The $\ell^1$ norm $\|h\|_1 = \sum_{n \in \mathrm{supp}(h)} \|h[n]\|$ of an FIR filter
$h : \mathbb{Z} \to_0 \mathbb{C}$ (§I, Notation, line 83). -/
def filterL1Norm (h : ℤ →₀ ℂ) : ℝ :=
  ∑ n ∈ h.support, ‖h n‖

theorem filterL1Norm_def (h : ℤ →₀ ℂ) :
    filterL1Norm h = ∑ n ∈ h.support, ‖h n‖ := by
  unfold filterL1Norm; rfl

theorem filterL1Norm_eq_sum_of_subset (h : ℤ →₀ ℂ) {S : Finset ℤ}
    (hS : h.support ⊆ S) :
    filterL1Norm h = ∑ n ∈ S, ‖h n‖ := by
  rw [filterL1Norm_def]
  refine Finset.sum_subset hS fun n _ hn ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hn, norm_zero]

theorem filterL1Norm_nonneg (h : ℤ →₀ ℂ) : 0 ≤ filterL1Norm h :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp]
theorem filterL1Norm_zero : filterL1Norm 0 = 0 := by
  simp [filterL1Norm]

@[simp]
theorem filterL1Norm_deltaZeroFilter : filterL1Norm deltaZeroFilter = 1 := by
  simp [filterL1Norm]

/-- Submultiplicativity of the $\ell^1$ norm under discrete filter convolution:
$\|h_1 \ast h_2\|_1 \le \|h_1\|_1\, \|h_2\|_1$. -/
theorem filterL1Norm_filterConv_le (h₁ h₂ : ℤ →₀ ℂ) :
    filterL1Norm (filterConv h₁ h₂) ≤ filterL1Norm h₁ * filterL1Norm h₂ := by
  let S : Finset ℤ := h₁.support.biUnion fun n ↦ h₂.support.image fun m ↦ n + m
  rw [filterL1Norm_eq_sum_of_subset (filterConv h₁ h₂) (filterConv_support_subset h₁ h₂)]
  calc
    ∑ k ∈ S, ‖filterConv h₁ h₂ k‖
      ≤ ∑ k ∈ S, ∑ n ∈ h₁.support, ‖h₁ n‖ * ‖h₂ (k - n)‖ := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [filterConv_apply]
      calc
        ‖∑ n ∈ h₁.support, h₁ n * h₂ (k - n)‖
          ≤ ∑ n ∈ h₁.support, ‖h₁ n * h₂ (k - n)‖ := norm_sum_le _ _
        _ = ∑ n ∈ h₁.support, ‖h₁ n‖ * ‖h₂ (k - n)‖ := by
          refine Finset.sum_congr rfl fun n _ ↦ norm_mul _ _
    _ = ∑ n ∈ h₁.support, ‖h₁ n‖ * ∑ k ∈ S, ‖h₂ (k - n)‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.mul_sum]
    _ = ∑ n ∈ h₁.support, ‖h₁ n‖ * filterL1Norm h₂ := by
      refine Finset.sum_congr rfl fun n hn ↦ congrArg (‖h₁ n‖ * ·) ?_
      have hsub : (h₂.support.image fun m ↦ n + m) ⊆ S :=
        Finset.subset_biUnion_of_mem (fun n ↦ h₂.support.image fun m ↦ n + m) hn
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hidx : n + m - n = m := by omega
        rw [hidx]
      · intro k _ hk
        have hmem : k - n ∉ h₂.support := by
          intro hkn
          exact hk (Finset.mem_image.mpr ⟨k - n, hkn, by omega⟩)
        rw [Finsupp.notMem_support_iff.mp hmem, norm_zero]
    _ = filterL1Norm h₁ * filterL1Norm h₂ := by
      rw [← Finset.sum_mul, ← filterL1Norm_def]

/-- Young's discrete $\ell^1$-$\ell^\infty$ convolution inequality (used in Equation (9),
`\label{eq:normPsiPhi}`): if $\|x[m]\| \le M$ for all $m \in \mathbb{Z}$, then
$\|(h \ast x)[k]\| \le \|h\|_1 M$. -/
theorem norm_seqConv_le_filterL1Norm_mul (h : ℤ →₀ ℂ) {x : ℤ → ℂ} {M : ℝ}
    (hx : ∀ m : ℤ, ‖x m‖ ≤ M) (k : ℤ) :
    ‖seqConv h x k‖ ≤ filterL1Norm h * M := by
  rw [seqConv_apply, filterL1Norm_def, Finset.sum_mul]
  calc
    ‖∑ n ∈ h.support, h n * x (k - n)‖
      ≤ ∑ n ∈ h.support, ‖h n * x (k - n)‖ := norm_sum_le _ _
    _ = ∑ n ∈ h.support, ‖h n‖ * ‖x (k - n)‖ := by
      refine Finset.sum_congr rfl fun n _ ↦ norm_mul _ _
    _ ≤ ∑ n ∈ h.support, ‖h n‖ * M := by
      refine Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_left (hx (k - n)) (norm_nonneg _)

/-- Alias for Young's discrete $\ell^1$-$\ell^\infty$ inequality under `IsSeqBounded x M`. -/
theorem norm_seqConv_le (h : ℤ →₀ ℂ) {x : ℤ → ℂ} {M : ℝ}
    (hx : IsSeqBounded x M) (k : ℤ) :
    ‖seqConv h x k‖ ≤ filterL1Norm h * M :=
  norm_seqConv_le_filterL1Norm_mul h hx k

/-! ## Section 4: Centered Modulo Operator & Decomposition (Equations (2)–(3)) -/

/-- Equivalence of `Real.centeredModulo` on $(-\lambda, \lambda)$ with the complex-argument formula
$\mathscr{M}_\lambda(t) = (\frac{\lambda}{\pi}) \angle \exp(\jmath \frac{\pi}{\lambda} t)$
stated in §II, Problem Formulation, line 100 (Equation (2), `\label{eq:fwd}`). -/
theorem centeredModulo_eq_arg_exp {lam t : ℝ} (ht : t ∈ Set.Ioo (-lam) lam) :
    Real.centeredModulo lam t =
      (lam / Real.pi) * Complex.arg (Complex.exp (Complex.I * ((Real.pi / lam) * t : ℝ))) := by
  have hlam : 0 < lam := by linarith [ht.1, ht.2]
  have hpi : 0 < Real.pi := Real.pi_pos
  let θ : ℝ := (Real.pi / lam) * t
  have hθ_gt : -Real.pi < θ := by
    have h1 : (Real.pi / lam) * (-lam) < (Real.pi / lam) * t :=
      mul_lt_mul_of_pos_left ht.1 (div_pos hpi hlam)
    have h2 : (Real.pi / lam) * (-lam) = -Real.pi := by
      field_simp [ne_of_gt hlam]
    linarith
  have hθ_lt : θ < Real.pi := by
    have h1 : (Real.pi / lam) * t < (Real.pi / lam) * lam :=
      mul_lt_mul_of_pos_left ht.2 (div_pos hpi hlam)
    have h2 : (Real.pi / lam) * lam = Real.pi :=
      div_mul_cancel₀ Real.pi (ne_of_gt hlam)
    linarith
  have hcast : Complex.I * ((Real.pi : ℂ) / (lam : ℂ) * (t : ℂ)) = (θ : ℂ) * Complex.I := by
    dsimp [θ]
    push_cast
    ring
  rw [Real.centeredModulo_eq_self (le_of_lt ht.1) ht.2]
  push_cast
  rw [hcast, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨hθ_gt, le_of_lt hθ_lt⟩]
  dsimp [θ]
  field_simp [ne_of_gt hlam, ne_of_gt hpi]

/-- Global equivalence of `Real.centeredModulo` with the complex-argument formula
$\mathscr{M}_\lambda(t) = (\frac{\lambda}{\pi}) \angle \exp(\jmath \frac{\pi}{\lambda} t)$
(§II, Problem Formulation, line 100, Equation (2), `\label{eq:fwd}`) for all $t \in \mathbb{R}$
off the branch cut $\mathscr{M}_\lambda(t) \ne -\lambda$. -/
theorem centeredModulo_eq_arg_exp_of_ne_neg {lam t : ℝ} (hlam : 0 < lam)
    (hne : Real.centeredModulo lam t ≠ -lam) :
    Real.centeredModulo lam t =
      (lam / Real.pi) * Complex.arg (Complex.exp (Complex.I * ((Real.pi / lam) * t : ℝ))) := by
  let u : ℝ := Real.centeredModulo lam t
  have hu_mem : u ∈ Set.Ioo (-lam) lam :=
    ⟨lt_of_le_of_ne (Real.neg_le_centeredModulo hlam t) (Ne.symm hne),
      Real.centeredModulo_lt hlam t⟩
  have h1 := centeredModulo_eq_arg_exp hu_mem
  rw [Real.centeredModulo_centeredModulo hlam] at h1
  obtain ⟨m, hm⟩ := Real.exists_int_moduloResidue_eq hlam t
  have ht_eq : t = u + 2 * lam * (m : ℝ) := by
    have hdec := Real.eq_centeredModulo_add_moduloResidue lam t
    dsimp [u]
    rw [hm] at hdec
    linarith
  have hexp :
      Complex.exp (Complex.I * (((Real.pi / lam) * t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((Real.pi / lam) * u : ℝ) : ℂ)) := by
    have hdiff :
        Complex.I * (((Real.pi / lam) * t : ℝ) : ℂ) =
          Complex.I * (((Real.pi / lam) * u : ℝ) : ℂ) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [ht_eq]
      push_cast
      have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlam)
      field_simp [hlam_ne]
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]
  exact h1

/-- Componentwise complex centered modulo operator (Equation (2), `\label{eq:fwd}`, line 100,
following [Fernández-Menduiña et al. 2021]) built on canonical `Real.centeredModulo`:
$$\mathscr{M}_\lambda(z) = \mathscr{M}_\lambda(\Re z) + \jmath\,\mathscr{M}_\lambda(\Im z).$$ -/
def centeredModComplex (lam : ℝ) (z : ℂ) : ℂ :=
  ⟨Real.centeredModulo lam z.re, Real.centeredModulo lam z.im⟩

theorem centeredModComplex_def (lam : ℝ) (z : ℂ) :
    centeredModComplex lam z = ⟨Real.centeredModulo lam z.re, Real.centeredModulo lam z.im⟩ := by
  unfold centeredModComplex; rfl

@[simp]
theorem centeredModComplex_re (lam : ℝ) (z : ℂ) :
    (centeredModComplex lam z).re = Real.centeredModulo lam z.re := by
  unfold centeredModComplex; rfl

@[simp]
theorem centeredModComplex_im (lam : ℝ) (z : ℂ) :
    (centeredModComplex lam z).im = Real.centeredModulo lam z.im := by
  unfold centeredModComplex; rfl

/-- Componentwise complex modulo residual $r(z) = r(\Re z) + \jmath\, r(\Im z)$
(Equation (3), `\label{eq:decomp}`) built on canonical `Real.moduloResidue`. -/
def modResidualComplex (lam : ℝ) (z : ℂ) : ℂ :=
  ⟨Real.moduloResidue lam z.re, Real.moduloResidue lam z.im⟩

theorem modResidualComplex_def (lam : ℝ) (z : ℂ) :
    modResidualComplex lam z = ⟨Real.moduloResidue lam z.re, Real.moduloResidue lam z.im⟩ := by
  unfold modResidualComplex; rfl

@[simp]
theorem modResidualComplex_re (lam : ℝ) (z : ℂ) :
    (modResidualComplex lam z).re = Real.moduloResidue lam z.re := by
  unfold modResidualComplex; rfl

@[simp]
theorem modResidualComplex_im (lam : ℝ) (z : ℂ) :
    (modResidualComplex lam z).im = Real.moduloResidue lam z.im := by
  unfold modResidualComplex; rfl

/-- Complex $2\lambda$-Gaussian integer lattice predicate
$r \in 2\lambda(\mathbb{Z} + \jmath\mathbb{Z})$ (written $r[k] \in 2\lambda\mathbb{Z}$ for
componentwise complex modulo folding in Equation (3), `\label{eq:decomp}`). -/
def IsTwoLambdaGaussianInt (lam : ℝ) (r : ℂ) : Prop :=
  (∃ m : ℤ, r.re = 2 * lam * (m : ℝ)) ∧ (∃ n : ℤ, r.im = 2 * lam * (n : ℝ))

theorem isTwoLambdaGaussianInt_def (lam : ℝ) (r : ℂ) :
    IsTwoLambdaGaussianInt lam r =
      ((∃ m : ℤ, r.re = 2 * lam * (m : ℝ)) ∧ (∃ n : ℤ, r.im = 2 * lam * (n : ℝ))) := by
  unfold IsTwoLambdaGaussianInt; rfl

@[simp]
theorem isTwoLambdaGaussianInt_iff {lam : ℝ} {r : ℂ} :
    IsTwoLambdaGaussianInt lam r ↔
      (∃ m : ℤ, r.re = 2 * lam * (m : ℝ)) ∧ (∃ n : ℤ, r.im = 2 * lam * (n : ℝ)) := by
  unfold IsTwoLambdaGaussianInt; rfl

/-- Modulo decomposition property (Equation (3), `\label{eq:decomp}`):
$z = \mathscr{M}_\lambda(z) + r(z)$ and $\mathscr{M}_\lambda(z) = z - r(z)$. -/
@[simp]
theorem centeredModComplex_add_modResidualComplex (lam : ℝ) (z : ℂ) :
    centeredModComplex lam z + modResidualComplex lam z = z := by
  apply Complex.ext <;> simp

theorem eq_centeredModComplex_add_modResidualComplex (lam : ℝ) (z : ℂ) :
    z = centeredModComplex lam z + modResidualComplex lam z :=
  (centeredModComplex_add_modResidualComplex lam z).symm

theorem centeredModComplex_eq_sub_modResidualComplex (lam : ℝ) (z : ℂ) :
    centeredModComplex lam z = z - modResidualComplex lam z :=
  eq_sub_of_add_eq (centeredModComplex_add_modResidualComplex lam z)

alias eq_sub_modResidualComplex := centeredModComplex_eq_sub_modResidualComplex

theorem modResidualComplex_eq_sub_centeredModComplex (lam : ℝ) (z : ℂ) :
    modResidualComplex lam z = z - centeredModComplex lam z :=
  eq_sub_of_add_eq' (centeredModComplex_add_modResidualComplex lam z)

/-- For $\lambda > 0$, the modulo residual `modResidualComplex lam z` lies in the
$2\lambda$-Gaussian integer lattice `IsTwoLambdaGaussianInt lam`. -/
theorem isTwoLambdaGaussianInt_modResidualComplex {lam : ℝ} (hlam : 0 < lam) (z : ℂ) :
    IsTwoLambdaGaussianInt lam (modResidualComplex lam z) := by
  obtain ⟨m, hm⟩ := Real.exists_int_moduloResidue_eq hlam z.re
  obtain ⟨n, hn⟩ := Real.exists_int_moduloResidue_eq hlam z.im
  exact ⟨⟨m, by simp [hm, mul_comm]⟩, ⟨n, by simp [hn, mul_comm]⟩⟩

theorem IsTwoLambdaGaussianInt.zero (lam : ℝ) :
    IsTwoLambdaGaussianInt lam 0 :=
  ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

theorem IsTwoLambdaGaussianInt.add {lam : ℝ} {r₁ r₂ : ℂ}
    (h₁ : IsTwoLambdaGaussianInt lam r₁) (h₂ : IsTwoLambdaGaussianInt lam r₂) :
    IsTwoLambdaGaussianInt lam (r₁ + r₂) := by
  rcases h₁ with ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩
  rcases h₂ with ⟨⟨m₂, hm₂⟩, ⟨n₂, hn₂⟩⟩
  refine ⟨⟨m₁ + m₂, ?_⟩, ⟨n₁ + n₂, ?_⟩⟩
  · simp [hm₁, hm₂]; ring
  · simp [hn₁, hn₂]; ring

theorem IsTwoLambdaGaussianInt.neg {lam : ℝ} {r : ℂ}
    (h : IsTwoLambdaGaussianInt lam r) :
    IsTwoLambdaGaussianInt lam (-r) := by
  rcases h with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  refine ⟨⟨-m, ?_⟩, ⟨-n, ?_⟩⟩
  · simp [hm]
  · simp [hn]

theorem IsTwoLambdaGaussianInt.sub {lam : ℝ} {r₁ r₂ : ℂ}
    (h₁ : IsTwoLambdaGaussianInt lam r₁) (h₂ : IsTwoLambdaGaussianInt lam r₂) :
    IsTwoLambdaGaussianInt lam (r₁ - r₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

theorem centeredModComplex_add_of_isTwoLambdaGaussianInt {lam : ℝ} (hlam : 0 < lam)
    (z : ℂ) {r : ℂ} (hr : IsTwoLambdaGaussianInt lam r) :
    centeredModComplex lam (z + r) = centeredModComplex lam z := by
  rcases hr with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  apply Complex.ext
  · simp only [centeredModComplex_re, Complex.add_re, hm, mul_comm (2 * lam) (m : ℝ),
      Real.centeredModulo_add_int_mul hlam]
  · simp only [centeredModComplex_im, Complex.add_im, hn, mul_comm (2 * lam) (n : ℝ),
      Real.centeredModulo_add_int_mul hlam]

theorem centeredModComplex_sub_of_isTwoLambdaGaussianInt {lam : ℝ} (hlam : 0 < lam)
    (z : ℂ) {r : ℂ} (hr : IsTwoLambdaGaussianInt lam r) :
    centeredModComplex lam (z - r) = centeredModComplex lam z := by
  rw [sub_eq_add_neg]
  exact centeredModComplex_add_of_isTwoLambdaGaussianInt hlam z hr.neg

theorem centeredModComplex_eq_zero_of_isTwoLambdaGaussianInt {lam : ℝ} (hlam : 0 < lam)
    {r : ℂ} (hr : IsTwoLambdaGaussianInt lam r) :
    centeredModComplex lam r = 0 := by
  have h := centeredModComplex_add_of_isTwoLambdaGaussianInt hlam 0 hr
  rw [zero_add] at h
  rw [h]
  apply Complex.ext <;> simp

theorem centeredModComplex_eq_self_of_re_im_mem_Ico {lam : ℝ} {z : ℂ}
    (hre : z.re ∈ Set.Ico (-lam) lam) (him : z.im ∈ Set.Ico (-lam) lam) :
    centeredModComplex lam z = z := by
  apply Complex.ext
  · simp [Real.centeredModulo_eq_self hre.1 hre.2]
  · simp [Real.centeredModulo_eq_self him.1 him.2]

/-- If $\|z\| < \lambda$, then $\Re z, \Im z \in (-\lambda, \lambda)$, so
$\mathscr{M}_\lambda(z) = z$. -/
theorem centeredModComplex_eq_self_of_norm_lt {lam : ℝ} {z : ℂ} (hz : ‖z‖ < lam) :
    centeredModComplex lam z = z := by
  have hre : |z.re| < lam := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  have him : |z.im| < lam := lt_of_le_of_lt (Complex.abs_im_le_norm z) hz
  exact centeredModComplex_eq_self_of_re_im_mem_Ico
    ⟨le_of_lt (abs_lt.mp hre).1, (abs_lt.mp hre).2⟩
    ⟨le_of_lt (abs_lt.mp him).1, (abs_lt.mp him).2⟩

@[simp]
theorem centeredModComplex_idem {lam : ℝ} (hlam : 0 < lam) (z : ℂ) :
    centeredModComplex lam (centeredModComplex lam z) = centeredModComplex lam z := by
  apply Complex.ext <;> simp [Real.centeredModulo_centeredModulo hlam]

/-- Core unfolding identity used in Theorem 1 (Equations (16)–(17)): if $\|w\| < \lambda$ and
$r \in 2\lambda(\mathbb{Z} + \jmath\mathbb{Z})$, then $\mathscr{M}_\lambda(w - r) = w$. -/
theorem centeredModComplex_sub_eq_left_of_norm_lt {lam : ℝ} {w r : ℂ}
    (hw : ‖w‖ < lam) (hr : IsTwoLambdaGaussianInt lam r) :
    centeredModComplex lam (w - r) = w := by
  have hlam : 0 < lam := lt_of_le_of_lt (norm_nonneg w) hw
  rw [centeredModComplex_sub_of_isTwoLambdaGaussianInt hlam w hr,
    centeredModComplex_eq_self_of_norm_lt hw]

/-- Residual recovery identity (Equation (17)): if $\|w\| < \lambda$ and
$r \in 2\lambda(\mathbb{Z} + \jmath\mathbb{Z})$, then
$\mathscr{M}_\lambda(w - r) - (w - r) = r$. -/
theorem centeredModComplex_sub_self_eq_residual_of_norm_lt {lam : ℝ} {w r : ℂ}
    (hw : ‖w‖ < lam) (hr : IsTwoLambdaGaussianInt lam r) :
    centeredModComplex lam (w - r) - (w - r) = r := by
  rw [centeredModComplex_sub_eq_left_of_norm_lt hw hr, sub_sub_cancel]

/-! ## Section 5: Finite-Difference Filter $\Delta$ and Single-Band Filter $\psi$ (Eqs. (4)–(5)) -/

/-- Causal first-order finite-difference filter $\Delta : \mathbb{Z} \to_0 \mathbb{C}$ with
$\Delta[0] = 1$ and $\Delta[1] = -1$, so $(\Delta \ast x)[k] = x[k] - x[k - 1]$
(§II, lines 113–127; Supplementary Material line 360). -/
def deltaFilter : ℤ →₀ ℂ :=
  Finsupp.single 0 1 + Finsupp.single 1 (-1)

theorem deltaFilter_def : deltaFilter = Finsupp.single 0 1 + Finsupp.single 1 (-1) := by
  unfold deltaFilter; rfl

@[simp]
theorem deltaFilter_zero : deltaFilter 0 = 1 := by
  simp [deltaFilter]

@[simp]
theorem deltaFilter_one : deltaFilter 1 = -1 := by
  simp [deltaFilter]

theorem deltaFilter_apply (k : ℤ) :
    deltaFilter k = (if k = 0 then 1 else 0) + (if k = 1 then -1 else 0) := by
  rw [deltaFilter_def, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  congr 1 <;> simp [eq_comm]

theorem filterConv_deltaFilter_apply (h : ℤ →₀ ℂ) (k : ℤ) :
    filterConv deltaFilter h k = h k - h (k - 1) := by
  rw [deltaFilter_def, filterConv_add_left, Finsupp.add_apply,
    filterConv_single_left, filterConv_single_left, sub_zero]
  ring

theorem seqConv_deltaFilter_apply (x : ℤ → ℂ) (k : ℤ) :
    seqConv deltaFilter x k = x k - x (k - 1) := by
  rw [deltaFilter_def, seqConv_add_left, seqConv_single_left, seqConv_single_left, sub_zero]
  ring

/-- Vanishing of $\Delta^N[k]$ for negative indices $k < 0$. -/
theorem filterPow_deltaFilter_of_neg (N : ℕ) {k : ℤ} (hk : k < 0) :
    filterPow deltaFilter N k = 0 := by
  induction N generalizing k with
  | zero =>
    have hne : k ≠ 0 := by omega
    simp [hne]
  | succ N ih =>
    rw [filterPow_succ, filterConv_deltaFilter_apply,
      ih hk, ih (by omega : k - 1 < 0), sub_zero]

/-- Exact binomial formula for $\Delta^N[j]$ at every non-negative integer $j \in \mathbb{N}$:
$\Delta^N[j] = (-1)^j \binom{N}{j}$ (which vanishes automatically for $j > N$). -/
@[simp]
theorem filterPow_deltaFilter_natCast (N j : ℕ) :
    filterPow deltaFilter N (j : ℤ) = (-1 : ℂ) ^ j * (N.choose j : ℂ) := by
  induction N generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ m =>
      have hne : ((m + 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simp only [filterPow_zero, deltaZeroFilter_apply, hne, ↓reduceIte,
        Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
  | succ N ih =>
    rw [filterPow_succ, filterConv_deltaFilter_apply]
    cases j with
    | zero =>
      have h0 : filterPow deltaFilter N (-1) = 0 :=
        filterPow_deltaFilter_of_neg N (by omega)
      rw [ih 0]
      simp [h0]
    | succ m =>
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hsub, ih (m + 1), ih m, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

/-- Closed-form binomial coefficient formula for the $N$-th order finite-difference filter
$\Delta^N[k]$ for all $k \in \mathbb{Z}$. -/
theorem filterPow_deltaFilter_apply (N : ℕ) (k : ℤ) :
    filterPow deltaFilter N k =
      if ∃ j ≤ N, k = (j : ℤ) then (-1 : ℂ) ^ k.toNat * (N.choose k.toNat : ℂ) else 0 := by
  split_ifs with h
  · rcases h with ⟨j, _, rfl⟩
    rw [Int.toNat_natCast, filterPow_deltaFilter_natCast]
  · by_cases hk : k < 0
    · exact filterPow_deltaFilter_of_neg N hk
    · have hk' : 0 ≤ k := not_lt.mp hk
      have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk'
      have hgt : N < k.toNat := by
        by_contra hle
        exact h ⟨k.toNat, not_lt.mp hle, hcast.symm⟩
      rw [← hcast, filterPow_deltaFilter_natCast, Nat.choose_eq_zero_of_lt hgt]
      simp

theorem filterPow_deltaFilter_support_subset (N : ℕ) :
    (filterPow deltaFilter N).support ⊆
      (Finset.range (N + 1)).image (fun j : ℕ ↦ (j : ℤ)) := by
  intro k hk
  rw [Finsupp.mem_support_iff, filterPow_deltaFilter_apply] at hk
  by_cases hex : ∃ j ≤ N, k = (j : ℤ)
  · rcases hex with ⟨j, hj, rfl⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
  · simp [hex] at hk

/-- Closed-form expansion of $N$-th order finite-difference convolution:
$$(\Delta^N \ast x)[k] = \sum_{j=0}^{N} (-1)^j \binom{N}{j} x[k - j].$$ -/
theorem seqConv_filterPow_deltaFilter_apply (N : ℕ) (x : ℤ → ℂ) (k : ℤ) :
    seqConv (filterPow deltaFilter N) x k =
      ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * (N.choose j : ℂ) * x (k - (j : ℤ)) := by
  rw [seqConv_apply_of_subset (filterPow deltaFilter N) x
    (filterPow_deltaFilter_support_subset N)]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [filterPow_deltaFilter_natCast]

/-- Character twist of an FIR filter $h : \mathbb{Z} \to_0 \mathbb{C}$ by a carrier frequency
$\omega_0$ and sampling period $T_{\mathsf{S}}$:
$(\mathrm{twistFilter}_{\omega_0, T_{\mathsf{S}}} h)[k] =
h[k]\, e^{-\jmath \omega_0 k T_{\mathsf{S}}}$. -/
def twistFilter (ω₀ T_S : ℝ) (h : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  Finsupp.onFinset h.support
    (fun k ↦ h k * Complex.exp (-Complex.I * (ω₀ : ℂ) * (k : ℂ) * (T_S : ℂ)))
    (fun _ hk ↦ Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hk))

theorem twistFilter_def (ω₀ T_S : ℝ) (h : ℤ →₀ ℂ) :
    twistFilter ω₀ T_S h =
      Finsupp.onFinset h.support
        (fun k ↦ h k * Complex.exp (-Complex.I * (ω₀ : ℂ) * (k : ℂ) * (T_S : ℂ)))
        (fun _ hk ↦ Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hk)) := by
  unfold twistFilter; rfl

@[simp]
theorem twistFilter_apply (ω₀ T_S : ℝ) (h : ℤ →₀ ℂ) (k : ℤ) :
    twistFilter ω₀ T_S h k =
      h k * Complex.exp (-Complex.I * (ω₀ : ℂ) * (k : ℂ) * (T_S : ℂ)) := by
  unfold twistFilter; rfl

@[simp]
theorem twistFilter_support (ω₀ T_S : ℝ) (h : ℤ →₀ ℂ) :
    (twistFilter ω₀ T_S h).support = h.support := by
  ext k
  simp [Finsupp.mem_support_iff, Complex.exp_ne_zero]

@[simp]
theorem twistFilter_deltaZeroFilter (ω₀ T_S : ℝ) :
    twistFilter ω₀ T_S deltaZeroFilter = deltaZeroFilter := by
  ext k
  rw [twistFilter_apply, deltaZeroFilter_apply]
  split_ifs with hk
  · subst hk; simp
  · simp

/-- Character-twist homomorphism property with respect to discrete filter convolution:
$\mathrm{twistFilter}_{\omega_0, T_{\mathsf{S}}}(h_1 \ast h_2) =
(\mathrm{twistFilter}_{\omega_0, T_{\mathsf{S}}} h_1) \ast
(\mathrm{twistFilter}_{\omega_0, T_{\mathsf{S}}} h_2)$. -/
theorem twistFilter_filterConv (ω₀ T_S : ℝ) (h₁ h₂ : ℤ →₀ ℂ) :
    twistFilter ω₀ T_S (filterConv h₁ h₂) =
      filterConv (twistFilter ω₀ T_S h₁) (twistFilter ω₀ T_S h₂) := by
  ext k
  simp only [twistFilter_apply, filterConv_apply, twistFilter_support, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp : Complex.exp (-Complex.I * (ω₀ : ℂ) * (k : ℂ) * (T_S : ℂ)) =
      Complex.exp (-Complex.I * (ω₀ : ℂ) * (n : ℂ) * (T_S : ℂ)) *
        Complex.exp (-Complex.I * (ω₀ : ℂ) * ((k - n : ℤ) : ℂ) * (T_S : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Character-twist homomorphism property for $N$-th order filter powers:
$\mathrm{twistFilter}_{\omega_0, T_{\mathsf{S}}}(h^N) =
(\mathrm{twistFilter}_{\omega_0, T_{\mathsf{S}}} h)^N$. -/
theorem twistFilter_filterPow (ω₀ T_S : ℝ) (h : ℤ →₀ ℂ) (N : ℕ) :
    twistFilter ω₀ T_S (filterPow h N) = filterPow (twistFilter ω₀ T_S h) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [filterPow_succ, twistFilter_filterConv, ih, ← filterPow_succ]

/-- Single-band carrier-adapted finite-difference filter $\psi_{\omega_0, T_{\mathsf{S}}}$
(§II, line 118; Lemma 1, Equation (6), `\label{eq:psi}`) with $\psi[0] = 1$ and
$\psi[1] = -e^{-\jmath \omega_0 T_{\mathsf{S}}}$, so
$(\psi \ast x)[k] = x[k] - e^{-\jmath \omega_0 T_{\mathsf{S}}} x[k - 1]$. -/
def singleBandFilter (ω₀ T_S : ℝ) : ℤ →₀ ℂ :=
  twistFilter ω₀ T_S deltaFilter

theorem singleBandFilter_def (ω₀ T_S : ℝ) :
    singleBandFilter ω₀ T_S = twistFilter ω₀ T_S deltaFilter := by
  unfold singleBandFilter; rfl

@[simp]
theorem singleBandFilter_apply (ω₀ T_S : ℝ) (k : ℤ) :
    singleBandFilter ω₀ T_S k =
      deltaFilter k * Complex.exp (-Complex.I * (ω₀ : ℂ) * (k : ℂ) * (T_S : ℂ)) := by
  unfold singleBandFilter
  rw [twistFilter_apply]

theorem singleBandFilter_zero (ω₀ T_S : ℝ) :
    singleBandFilter ω₀ T_S 0 = 1 := by
  simp [singleBandFilter_apply]

theorem singleBandFilter_one (ω₀ T_S : ℝ) :
    singleBandFilter ω₀ T_S 1 =
      -Complex.exp (-Complex.I * (ω₀ : ℂ) * (T_S : ℂ)) := by
  simp [singleBandFilter_apply]

theorem singleBandFilter_eq_add_single (ω₀ T_S : ℝ) :
    singleBandFilter ω₀ T_S =
      Finsupp.single 0 1 +
        Finsupp.single 1 (-Complex.exp (-Complex.I * (ω₀ : ℂ) * (T_S : ℂ))) := by
  ext k
  rw [singleBandFilter_apply, deltaFilter_def]
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h1 : k = 1
    · subst h1; simp
    · have h0' : (0 : ℤ) ≠ k := Ne.symm h0
      have h1' : (1 : ℤ) ≠ k := Ne.symm h1
      simp [h0', h1']

theorem seqConv_singleBandFilter_apply (ω₀ T_S : ℝ) (x : ℤ → ℂ) (k : ℤ) :
    seqConv (singleBandFilter ω₀ T_S) x k =
      x k - Complex.exp (-Complex.I * (ω₀ : ℂ) * (T_S : ℂ)) * x (k - 1) := by
  rw [singleBandFilter_eq_add_single, seqConv_add_left,
    seqConv_single_left, seqConv_single_left, sub_zero]
  ring

/-- **Equation (4)** (§II, line 121): The $N$-th order single-band filter $\psi^N$ is related to
the $N$-th order finite-difference filter $\Delta^N$ by
$$\psi^N[k] = \Delta^N[k]\, e^{-\jmath \omega_0 k T_{\mathsf{S}}}.$$ -/
theorem filterPow_singleBandFilter_apply (ω₀ T_S : ℝ) (N : ℕ) (k : ℤ) :
    filterPow (singleBandFilter ω₀ T_S) N k =
      filterPow deltaFilter N k *
        Complex.exp (-Complex.I * (ω₀ : ℂ) * (k : ℂ) * (T_S : ℂ)) := by
  rw [singleBandFilter_def, ← twistFilter_filterPow, twistFilter_apply]

/-- **Equation (5)** (`\label{eq:psi_delta}`, §II, line 126): Convolving $\psi^N$ with a
single-band modulated baseband signal $\widetilde{\varphi}_0[k] = \varphi_0(k T_{\mathsf{S}})
e^{-\jmath \omega_0 k T_{\mathsf{S}}}$ factors out the carrier modulation:
$$(\psi^N \ast \widetilde{\varphi}_0)[k] =
  e^{-\jmath \omega_0 k T_{\mathsf{S}}} (\Delta^N \ast \varphi_0)[k].$$ -/
theorem seqConv_filterPow_singleBandFilter (ω₀ T_S : ℝ) (φ₀ : ℝ → ℂ) (N : ℕ) (k : ℤ) :
    seqConv (filterPow (singleBandFilter ω₀ T_S) N) (modulatedBasebandSeq T_S ω₀ φ₀) k =
      Complex.exp (-Complex.I * (ω₀ : ℂ) * (k : ℂ) * (T_S : ℂ)) *
        seqConv (filterPow deltaFilter N) (sampleSeq T_S φ₀) k := by
  rw [singleBandFilter_def, ← twistFilter_filterPow]
  simp only [seqConv_apply, twistFilter_support, twistFilter_apply,
    modulatedBasebandSeq_eq_sampleSeq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp :
      Complex.exp (-Complex.I * (ω₀ : ℂ) * (n : ℂ) * (T_S : ℂ)) *
        Complex.exp (-Complex.I * (ω₀ : ℂ) * ((k - n : ℤ) : ℂ) * (T_S : ℂ)) =
        Complex.exp (-Complex.I * (ω₀ : ℂ) * (k : ℂ) * (T_S : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    filterPow deltaFilter N n *
        Complex.exp (-Complex.I * (ω₀ : ℂ) * (n : ℂ) * (T_S : ℂ)) *
        (sampleSeq T_S φ₀ (k - n) *
          Complex.exp (-Complex.I * (ω₀ : ℂ) * ((k - n : ℤ) : ℂ) * (T_S : ℂ)))
      = (Complex.exp (-Complex.I * (ω₀ : ℂ) * (n : ℂ) * (T_S : ℂ)) *
          Complex.exp (-Complex.I * (ω₀ : ℂ) * ((k - n : ℤ) : ℂ) * (T_S : ℂ))) *
        (filterPow deltaFilter N n * sampleSeq T_S φ₀ (k - n)) := by ring
    _ = Complex.exp (-Complex.I * (ω₀ : ℂ) * (k : ℂ) * (T_S : ℂ)) *
        (filterPow deltaFilter N n * sampleSeq T_S φ₀ (k - n)) := by rw [hexp]

/-- Carrier-frequency invariance of the magnitude $\|(\psi^N \ast \widetilde{\varphi}_0)[k]\| =
\|(\Delta^N \ast \varphi_0)[k]\|$ (§II, line 128). -/
theorem norm_seqConv_filterPow_singleBandFilter_eq (ω₀ T_S : ℝ) (φ₀ : ℝ → ℂ)
    (N : ℕ) (k : ℤ) :
    ‖seqConv (filterPow (singleBandFilter ω₀ T_S) N) (modulatedBasebandSeq T_S ω₀ φ₀) k‖ =
      ‖seqConv (filterPow deltaFilter N) (sampleSeq T_S φ₀) k‖ := by
  have hcast : (-Complex.I * (ω₀ : ℂ) * (k : ℂ) * (T_S : ℂ)) =
      (-Complex.I * (ω₀ : ℂ) * ((k : ℝ) : ℂ) * (T_S : ℂ)) := by
    simp
  rw [seqConv_filterPow_singleBandFilter, norm_mul, hcast,
    norm_exp_neg_I_mul_three_ofReal, one_mul]

end Papers.arxiv_2510_27110

end
