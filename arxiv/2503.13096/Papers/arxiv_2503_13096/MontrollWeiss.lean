module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cypres Verbeeck and Nikolaos Sfakianakis,
"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems",
arXiv:2503.13096 (v1), https://arxiv.org/abs/2503.13096. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2503.13096/README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.WeylFourier
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import TauCeti.Probability.Renewal.Count

import PaperLib.Analysis.FractionalCalculus.Substantial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Continuous-Time Random Walks and the Montroll–Weiss Equation

Formalizes Sections 2.1 and 2.2 of Cypres Verbeeck and Nikolaos Sfakianakis,
*"Beyond Classical Diffusion: Fractional Derivatives in Transport and Stochastic Systems"*
(`arXiv:2503.13096v1`):

1. **Continuous-time random walk (CTRW) trajectories (Section 2.1)**:
   jump epochs $t_n = t_0 + \sum_{i=0}^{n-1} \tau_i$, increment and monotonicity laws, bridge to
   `TauCeti.Probability.arrival`, cumulative position $x(t) = x_0 + \sum_{i=0}^{N(t)-1} \xi_i$ on
   `TauCeti.Probability.renewalCountNat`, and $N(t) = \max \{n \in \mathbb{N} \mid t_n \le t\}$.
2. **Master and flux renewal equations and the Montroll–Weiss formula (Section 2.2)**:
   survival probability $\Psi(t)$, master and flux renewal integral operators, spatial Fourier
   convolution identities, temporal Laplace identities, and the Montroll–Weiss equation (with its
   joint Erlang CTRW non-vacuity witness in `MontrollWeissWitness.lean`).

## Main declarations

* `Papers.«arxiv-2503.13096».ctrwEpoch`, `Papers.«arxiv-2503.13096».ctrwPosition`:
  CTRW epochs and position (`ctrwEpoch_succ_sub`, `monotone_ctrwEpoch`, `ctrwEpoch_zero_eq_arrival`,
  `ctrwPosition_zero_time`, `isGreatest_setOf_arrival_le_renewalCountNat`).
* `Papers.«arxiv-2503.13096».survivalProb`, `Papers.«arxiv-2503.13096».ctrwMasterRHS`,
  `Papers.«arxiv-2503.13096».ctrwFluxRHS`, `Papers.«arxiv-2503.13096».fourierLaplace`,
  `Papers.«arxiv-2503.13096».montrollWeissTransform`:
  CTRW renewal kernels and Montroll–Weiss equation (`survivalProb_eq_one_sub`, `survivalProb_mul`,
  `angularFourier_ctrwMasterRHS`, `angularFourier_ctrwFluxRHS`, `fourierLaplace_of_ctrwMasterRHS`,
  `fourierLaplace_of_ctrwFluxRHS`, `oneSidedLaplace_survivalProb`,
  `oneSidedLaplace_survivalProb_mul`, `fourierLaplace_eq_montrollWeissTransform`).

## Source correspondence

* `\label{CTRWs}`, `\label{Nt}` (`ex_article.tex`, lines 264–280):
  `ctrwEpoch`, `ctrwEpoch_succ_sub`, `monotone_ctrwEpoch`, `ctrwEpoch_zero_eq_arrival`,
  `ctrwPosition`, `ctrwPosition_zero_time`, `isGreatest_setOf_arrival_le_renewalCountNat`.
* `\label{massprob}`–`\label{MontrollWeiss}` (`ex_article.tex`, lines 281–389):
  `survivalProb`, `survivalProb_eq_one_sub`, `survivalProb_zero`, `survivalProb_mul`,
  `ctrwMasterRHS`, `ctrwFluxRHS`, `fourierLaplace`, `oneSidedLaplace_ofReal`,
  `angularFourier_spatialConv`, `angularFourier_ctrwMasterRHS`, `angularFourier_ctrwFluxRHS`,
  `fourierLaplace_of_ctrwMasterRHS`, `fourierLaplace_ctrwFlux_linear`,
  `fourierLaplace_of_ctrwFluxRHS`, `oneSidedLaplace_survivalProb`,
  `oneSidedLaplace_survivalProb_mul`, `montrollWeissTransform`,
  `fourierLaplace_eq_montrollWeissTransform`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_13096

open Filter MeasureTheory Set
open scoped Convolution ENNReal NNReal Nat Topology

/-! ### Section 2.1: Continuous-Time Random Walk Trajectories -/

section CTRWPaths

/-- Jump epoch $t_n = t_0 + \sum_{i=0}^{n-1} \tau_i$ after $n$ waiting intervals starting at $t_0$.
-/
def ctrwEpoch (t₀ : ℝ) (τ : ℕ → ℝ) (n : ℕ) : ℝ := t₀ + ∑ i ∈ Finset.range n, τ i

lemma ctrwEpoch_def (t₀ : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    ctrwEpoch t₀ τ n = t₀ + ∑ i ∈ Finset.range n, τ i := by rfl

@[simp, grind =]
theorem ctrwEpoch_zero (t₀ : ℝ) (τ : ℕ → ℝ) : ctrwEpoch t₀ τ 0 = t₀ := by simp [ctrwEpoch_def]

@[simp, grind =]
theorem ctrwEpoch_succ (t₀ : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    ctrwEpoch t₀ τ (n + 1) = ctrwEpoch t₀ τ n + τ n := by
  rw [ctrwEpoch_def, ctrwEpoch_def, Finset.sum_range_succ, add_assoc]

/-- Consecutive jump epochs differ by the individual waiting time $\tau_k$. -/
theorem ctrwEpoch_succ_sub (t₀ : ℝ) (τ : ℕ → ℝ) (k : ℕ) :
    ctrwEpoch t₀ τ (k + 1) - ctrwEpoch t₀ τ k = τ k := by rw [ctrwEpoch_succ]; ring

/-- Nonnegative waiting times produce a monotone sequence of jump epochs. -/
theorem monotone_ctrwEpoch (t₀ : ℝ) {τ : ℕ → ℝ} (hτ : ∀ i, 0 ≤ τ i) :
    Monotone (ctrwEpoch t₀ τ) := by
  exact monotone_nat_of_le_succ fun n ↦ by rw [ctrwEpoch_succ]; linarith [hτ n]

/-- At initial time $t_0 = 0$, `ctrwEpoch` agrees with `TauCeti.Probability.arrival`. -/
theorem ctrwEpoch_zero_eq_arrival {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    ctrwEpoch 0 (fun i ↦ (T i ω : ℝ)) n = (TauCeti.Probability.arrival T n ω : ℝ) := by
  rw [ctrwEpoch_def, zero_add, TauCeti.Probability.arrival_def, NNReal.coe_sum]

/-- Cumulative CTRW particle position $x(t) = x_0 + \sum_{i=0}^{N(t)-1} \xi_i$ driven by jump
displacements $\xi$ and renewal waiting times $T$. -/
def ctrwPosition {Ω : Type*} (x₀ : ℝ) (ξ : ℕ → Ω → ℝ) (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ + ∑ i ∈ Finset.range (TauCeti.Probability.renewalCountNat T t ω), ξ i ω

lemma ctrwPosition_def {Ω : Type*} (x₀ : ℝ) (ξ : ℕ → Ω → ℝ) (T : ℕ → Ω → ℝ≥0) (t : ℝ≥0)
    (ω : Ω) :
    ctrwPosition x₀ ξ T t ω =
      x₀ + ∑ i ∈ Finset.range (TauCeti.Probability.renewalCountNat T t ω), ξ i ω := by rfl

/-- When the first waiting time is strictly positive, the CTRW position at $t = 0$ equals $x_0$. -/
theorem ctrwPosition_zero_time {Ω : Type*} (x₀ : ℝ) (ξ : ℕ → Ω → ℝ) {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hT : 0 < T 0 ω) : ctrwPosition x₀ ξ T 0 ω = x₀ := by
  have hN : TauCeti.Probability.renewalCountNat T 0 ω = 0 := by
    by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop
    · exact (TauCeti.Probability.renewalCountNat_eq_iff hω).mpr
        ⟨by simp [TauCeti.Probability.arrival_zero],
         by simpa [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero] using hT⟩
    · exact TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto T hω 0
  simp [ctrwPosition_def, hN]

/-- Pathwise maximum characterization $N(t) = \max \{n \in \mathbb{N} \mid t_n \le t\}$ of
`TauCeti.Probability.renewalCountNat` on non-explosive arrival paths. -/
theorem isGreatest_setOf_arrival_le_renewalCountNat {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop) (t : ℝ≥0) :
    IsGreatest {n : ℕ | TauCeti.Probability.arrival T n ω ≤ t}
      (TauCeti.Probability.renewalCountNat T t ω) := by
  exact ⟨TauCeti.Probability.arrival_renewalCountNat_le hω t, fun _ hn ↦
    (TauCeti.Probability.le_renewalCountNat_iff hω).mpr hn⟩

end CTRWPaths

/-! ### Section 2.2: Survival Probability, Master/Flux Equations, and Montroll–Weiss Formula -/

section MontrollWeissDerivation

/-- Survival probability $\Psi(t) = \int_t^\infty \int_{\mathbb{R}} \phi(y, \tau)\,\mathrm{d}y\,
\mathrm{d}\tau$ of remaining unjumped past waiting time $t$. -/
def survivalProb (ϕ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in Ioi t, ∫ y : ℝ, ϕ y τ

lemma survivalProb_def (ϕ : ℝ → ℝ → ℝ) (t : ℝ) :
    survivalProb ϕ t = ∫ τ in Ioi t, ∫ y : ℝ, ϕ y τ := by rfl

/-- At $t = 0$, the survival probability of a normalized joint density on
$\mathbb{R} \times (0, \infty)$ equals $1$. -/
theorem survivalProb_zero {ϕ : ℝ → ℝ → ℝ}
    (hnorm : ∫ τ in Ioi (0 : ℝ), ∫ y : ℝ, ϕ y τ = 1) : survivalProb ϕ 0 = 1 := by
  rw [survivalProb_def, hnorm]

/-- Complement representation $\Psi(t) = 1 - \int_0^t \int_{\mathbb{R}} \phi(y, \tau)\,\mathrm{d}y\,
\mathrm{d}\tau$ for $t \ge 0$ and normalized joint density $\phi$ on
$\mathbb{R} \times (0, \infty)$. -/
theorem survivalProb_eq_one_sub {ϕ : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hϕ : Integrable (Function.uncurry ϕ) (volume.prod (volume.restrict (Ioi 0))))
    (hnorm : ∫ τ in Ioi (0 : ℝ), ∫ y : ℝ, ϕ y τ = 1) :
    survivalProb ϕ t = 1 - ∫ τ in Ioo 0 t, ∫ y : ℝ, ϕ y τ := by
  have hg : IntegrableOn (fun τ : ℝ ↦ ∫ y : ℝ, ϕ y τ) (Ioi 0) volume := hϕ.integral_prod_right
  have hsplit : (∫ τ in Ioi (0 : ℝ), ∫ y : ℝ, ϕ y τ) =
      (∫ τ in Ioc 0 t, ∫ y : ℝ, ϕ y τ) + ∫ τ in Ioi t, ∫ y : ℝ, ϕ y τ := by
    rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi ht))]
  rw [survivalProb_def, ← integral_Ioc_eq_integral_Ioo]
  linarith [hnorm, hsplit]

/-- Under independence $\phi(y, \tau) = w(y) \eta(\tau)$ with $\int_{\mathbb{R}} w = 1$,
`survivalProb` reduces to $\int_t^\infty \eta(\tau)\,\mathrm{d}\tau$. -/
theorem survivalProb_mul {w η : ℝ → ℝ} (hw : ∫ y : ℝ, w y = 1) (t : ℝ) :
    survivalProb (fun y τ ↦ w y * η τ) t = ∫ τ in Ioi t, η τ := by
  rw [survivalProb_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [integral_mul_const, hw, one_mul]

/-- Right-hand side $p_0(x) \Psi(t) + \int_0^t j(x, t - \tau) \Psi(\tau)\,\mathrm{d}\tau$ of the
CTRW master probability balance equation. -/
def ctrwMasterRHS (p₀ : ℝ → ℝ) (ϕ j : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  p₀ x * survivalProb ϕ t + ∫ τ in Ioo 0 t, j x (t - τ) * survivalProb ϕ τ

lemma ctrwMasterRHS_def (p₀ : ℝ → ℝ) (ϕ j : ℝ → ℝ → ℝ) (x t : ℝ) :
    ctrwMasterRHS p₀ ϕ j x t =
      p₀ x * survivalProb ϕ t + ∫ τ in Ioo 0 t, j x (t - τ) * survivalProb ϕ τ := by rfl

/-- Right-hand side $\int_{\mathbb{R}} p_0(x - z) \phi(z, t)\,\mathrm{d}z +
\int_0^t \int_{\mathbb{R}} j(x - z, t - \tau) \phi(z, \tau)\,\mathrm{d}z\,\mathrm{d}\tau$ of the
CTRW arrival-flux renewal equation. -/
def ctrwFluxRHS (p₀ : ℝ → ℝ) (ϕ j : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ z : ℝ, p₀ (x - z) * ϕ z t) + ∫ τ in Ioo 0 t, ∫ z : ℝ, j (x - z) (t - τ) * ϕ z τ

lemma ctrwFluxRHS_def (p₀ : ℝ → ℝ) (ϕ j : ℝ → ℝ → ℝ) (x t : ℝ) :
    ctrwFluxRHS p₀ ϕ j x t =
      (∫ z : ℝ, p₀ (x - z) * ϕ z t) +
        ∫ τ in Ioo 0 t, ∫ z : ℝ, j (x - z) (t - τ) * ϕ z τ := by rfl

/-- Joint spatial-angular-Fourier and temporal-one-sided-Laplace transform
$\mathcal{L}[\mathcal{F}[u(\cdot, t)](k)](s)$. -/
def fourierLaplace (u : ℝ → ℝ → ℝ) (k : ℝ) (s : ℂ) : ℂ :=
  PaleyWiener.oneSidedLaplace (fun t ↦ angularFourier (fun x ↦ (u x t : ℂ)) k) s

lemma fourierLaplace_def (u : ℝ → ℝ → ℝ) (k : ℝ) (s : ℂ) :
    fourierLaplace u k s =
      PaleyWiener.oneSidedLaplace (fun t ↦ angularFourier (fun x ↦ (u x t : ℂ)) k) s := by rfl

/-- On real Laplace frequencies $\sigma \in \mathbb{R}$ and real-valued signals $f : \mathbb{R} \to
\mathbb{R}$, `PaleyWiener.oneSidedLaplace` coincides with `LaplaceTransform.realLaplaceTransform`.
-/
theorem oneSidedLaplace_ofReal (f : ℝ → ℝ) (σ : ℝ) :
    PaleyWiener.oneSidedLaplace (fun t ↦ (f t : ℂ)) (σ : ℂ) =
      (LaplaceTransform.realLaplaceTransform f σ : ℂ) := by
  rw [PaleyWiener.oneSidedLaplace_def, LaplaceTransform.realLaplaceTransform_def,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring

/-- Factorization $\mathcal{L}[\mathcal{F}[w \otimes \eta]](k, s) = \mathcal{F}[w](k)\,
\mathcal{L}[\eta](s)$ for a separable space-time kernel $(x, t) \mapsto w(x) \eta(t)$. -/
theorem fourierLaplace_mul (w η : ℝ → ℝ) (k : ℝ) (s : ℂ) :
    fourierLaplace (fun x t ↦ w x * η t) k s =
      angularFourier (fun x ↦ (w x : ℂ)) k *
        PaleyWiener.oneSidedLaplace (fun t ↦ (η t : ℂ)) s := by
  rw [fourierLaplace_def, PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hF : angularFourier (fun x ↦ ((w x * η t : ℝ) : ℂ)) k =
      angularFourier (fun x ↦ (w x : ℂ)) k * (η t : ℂ) := by
    rw [angularFourier_def, angularFourier_def, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)
  rw [hF]; ring

/-- Real-Laplace slice of `fourierLaplace_mul` at $s = \sigma \in \mathbb{R}$. -/
theorem fourierLaplace_mul_ofReal (w η : ℝ → ℝ) (k σ : ℝ) :
    fourierLaplace (fun x t ↦ w x * η t) k (σ : ℂ) =
      angularFourier (fun x ↦ (w x : ℂ)) k *
        (LaplaceTransform.realLaplaceTransform η σ : ℂ) := by
  rw [fourierLaplace_mul, oneSidedLaplace_ofReal]

private lemma norm_cexp_neg_I_mul_mul (k x : ℝ) :
    ‖Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (k : ℂ) * (x : ℂ)) = -Complex.I * ((k * x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp]
  simp

private lemma integrable_cexp_fourier_comp {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α}
    {θ : α → ℝ} (hθ : Continuous θ) {g : α → ℝ} (hg : Integrable g μ) (k : ℝ) :
    Integrable (fun p : α ↦ Complex.exp (-(Complex.I * (k : ℂ) * (θ p : ℂ))) * (g p : ℂ)) μ :=
  hg.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable))
    (ae_of_all _ fun p ↦ by rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul, Complex.norm_real])

private lemma integral_cexp_shift_mul (f : ℝ → ℝ) (k z : ℝ) :
    (∫ x : ℝ, Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (f (x - z) : ℂ)) =
      Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))) * angularFourier (fun u ↦ (f u : ℂ)) k := by
  have hsplit : ∀ x : ℝ, Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (f (x - z) : ℂ) =
      Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))) *
        (Complex.exp (-(Complex.I * (k : ℂ) * ((x - z : ℝ) : ℂ))) * (f (x - z) : ℂ)) := fun x ↦ by
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hsplit, integral_const_mul, angularFourier_def]
  exact congrArg _ (integral_sub_right_eq_self
    (fun u : ℝ ↦ Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ))) * (f u : ℂ)) z)

/-- Spatial convolution theorem for `angularFourier` via $u = x - z$: for
$f, g \in L^1(\mathbb{R})$,
$\mathcal{F}\!\left[\int_{\mathbb{R}} f(\cdot - z) g(z)\,\mathrm{d}z\right](k) =
\mathcal{F}[g](k)\,\mathcal{F}[f](k)$. -/
theorem angularFourier_spatialConv {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (k : ℝ) :
    angularFourier (fun x ↦ ((∫ z : ℝ, f (x - z) * g z : ℝ) : ℂ)) k =
      angularFourier (fun z ↦ (g z : ℂ)) k * angularFourier (fun x ↦ (f x : ℂ)) k := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f (p.1 - p.2) * g p.2) (volume.prod volume) :=
    (hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  let H : ℝ → ℝ → ℂ := fun x z ↦
    Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * ((f (x - z) * g z : ℝ) : ℂ)
  have hH : Integrable (Function.uncurry H) (volume.prod volume) :=
    integrable_cexp_fourier_comp continuous_fst hprod k
  have hlhs : angularFourier (fun x ↦ ((∫ z : ℝ, f (x - z) * g z : ℝ) : ℂ)) k =
      ∫ x : ℝ, ∫ z : ℝ, H x z := by
    rw [angularFourier_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [H]; rw [← integral_complex_ofReal, ← integral_const_mul]
  rw [hlhs, integral_integral_swap hH]
  have hinner : ∀ z : ℝ, (∫ x : ℝ, H x z) =
      (Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))) * (g z : ℂ)) *
        angularFourier (fun u ↦ (f u : ℂ)) k := fun z ↦ by
    have hpull : ∀ x : ℝ, H x z =
        (g z : ℂ) * (Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (f (x - z) : ℂ)) :=
      fun x ↦ by dsimp only [H]; push_cast; ring
    simp_rw [hpull, integral_const_mul, integral_cexp_shift_mul]; ring
  simp_rw [hinner]; rw [integral_mul_const, ← angularFourier_def]

/-- Spatial angular-Fourier transform of `ctrwMasterRHS`:
$\mathcal{F}[\mathrm{ctrwMasterRHS}](k, t) = \mathcal{F}[p_0](k) \Psi(t) +
\int_0^t \mathcal{F}[j(\cdot, t - \tau)](k) \Psi(\tau)\,\mathrm{d}\tau$. -/
theorem angularFourier_ctrwMasterRHS {p₀ : ℝ → ℝ} {ϕ j : ℝ → ℝ → ℝ} {t : ℝ}
    (hp₀ : Integrable p₀ volume)
    (hjψ : Integrable (fun p : ℝ × ℝ ↦ j p.1 (t - p.2) * survivalProb ϕ p.2)
      (volume.prod (volume.restrict (Ioo 0 t))))
    (k : ℝ) :
    angularFourier (fun x ↦ (ctrwMasterRHS p₀ ϕ j x t : ℂ)) k =
      angularFourier (fun x ↦ (p₀ x : ℂ)) k * (survivalProb ϕ t : ℂ) +
        ∫ τ in Ioo 0 t, angularFourier (fun x ↦ (j x (t - τ) : ℂ)) k * (survivalProb ϕ τ : ℂ) := by
  let μ_t : Measure ℝ := volume.restrict (Ioo 0 t)
  have h1 := integrable_cexp_fourier_comp continuous_id' (hp₀.mul_const (survivalProb ϕ t)) k
  let H : ℝ → ℝ → ℂ := fun x τ ↦
    Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
      ((j x (t - τ) * survivalProb ϕ τ : ℝ) : ℂ)
  have hH : Integrable (Function.uncurry H) (volume.prod μ_t) :=
    integrable_cexp_fourier_comp continuous_fst hjψ k
  have h2_eq : ∀ x : ℝ, Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
      ((∫ τ in Ioo 0 t, j x (t - τ) * survivalProb ϕ τ : ℝ) : ℂ) = ∫ τ, H x τ ∂μ_t := fun x ↦ by
    dsimp only [H, μ_t]; rw [← integral_complex_ofReal, ← integral_const_mul]
  have h2 := hH.integral_prod_left.congr (ae_of_all _ fun x ↦ (h2_eq x).symm)
  rw [angularFourier_def]
  have hadd : ∀ x : ℝ, Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
      (ctrwMasterRHS p₀ ϕ j x t : ℂ) =
      Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * ((p₀ x * survivalProb ϕ t : ℝ) : ℂ) +
      Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
        ((∫ τ in Ioo 0 t, j x (t - τ) * survivalProb ϕ τ : ℝ) : ℂ) := fun x ↦ by
    rw [ctrwMasterRHS_def]; push_cast; ring
  simp_rw [hadd]; rw [integral_add h1 h2]
  congr 1
  · rw [angularFourier_def, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)
  · simp_rw [h2_eq]; rw [integral_integral_swap hH]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [angularFourier_def, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [H]; push_cast; ring)

/-- Spatial angular-Fourier transform of `ctrwFluxRHS`:
$\mathcal{F}[\mathrm{ctrwFluxRHS}](k, t) = \mathcal{F}[\phi(\cdot, t)](k)\,\mathcal{F}[p_0](k) +
\int_0^t \mathcal{F}[j(\cdot, t - \tau)](k)\,\mathcal{F}[\phi(\cdot, \tau)](k)\,\mathrm{d}\tau$. -/
theorem angularFourier_ctrwFluxRHS {p₀ : ℝ → ℝ} {ϕ j : ℝ → ℝ → ℝ} {t : ℝ}
    (hp₀ : Integrable p₀ volume) (hϕt : Integrable (fun z ↦ ϕ z t) volume)
    (hI2 : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ j (p.1 - p.2.2) (t - p.2.1) * ϕ p.2.2 p.2.1)
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)))
    (k : ℝ) :
    angularFourier (fun x ↦ (ctrwFluxRHS p₀ ϕ j x t : ℂ)) k =
      angularFourier (fun z ↦ (ϕ z t : ℂ)) k * angularFourier (fun x ↦ (p₀ x : ℂ)) k +
        ∫ τ in Ioo 0 t,
          angularFourier (fun x ↦ (j x (t - τ) : ℂ)) k *
            angularFourier (fun z ↦ (ϕ z τ : ℂ)) k := by
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioo 0 t)).prod (volume : Measure ℝ)
  have hconv1 : Integrable (fun x : ℝ ↦ ∫ z : ℝ, p₀ (x - z) * ϕ z t) volume :=
    ((hϕt.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hp₀).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)).integral_prod_left
  have h1 := integrable_cexp_fourier_comp continuous_id' hconv1 k
  let H : ℝ → ℝ × ℝ → ℂ := fun x q ↦
    Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
      ((j (x - q.2) (t - q.1) * ϕ q.2 q.1 : ℝ) : ℂ)
  have hH : Integrable (Function.uncurry H) (volume.prod ν) :=
    integrable_cexp_fourier_comp continuous_fst hI2 k
  have hae : ∀ᵐ x : ℝ ∂volume,
      Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
        ((∫ τ in Ioo 0 t, ∫ z : ℝ, j (x - z) (t - τ) * ϕ z τ : ℝ) : ℂ) =
      ∫ q, H x q ∂ν := by
    filter_upwards [hI2.prod_right_ae] with x hx
    dsimp only [H, ν]; rw [← integral_prod _ hx, ← integral_complex_ofReal, ← integral_const_mul]
  have h2 := hH.integral_prod_left.congr (hae.mono fun _ hx ↦ hx.symm)
  rw [angularFourier_def]
  have hsplit : ∀ x : ℝ, Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
      (ctrwFluxRHS p₀ ϕ j x t : ℂ) =
      Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
        ((∫ z : ℝ, p₀ (x - z) * ϕ z t : ℝ) : ℂ) +
      Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) *
        ((∫ τ in Ioo 0 t, ∫ z : ℝ, j (x - z) (t - τ) * ϕ z τ : ℝ) : ℂ) := fun x ↦ by
    rw [ctrwFluxRHS_def]; push_cast; ring
  simp_rw [hsplit]
  rw [integral_add h1 h2, ← angularFourier_def, angularFourier_spatialConv hp₀ hϕt k]
  congr 1
  rw [integral_congr_ae hae, integral_integral_swap hH]
  dsimp only [ν]
  rw [integral_prod (fun y : ℝ × ℝ ↦ ∫ x : ℝ, H x y) hH.integral_prod_right]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  have hinner : ∀ z : ℝ, (∫ x : ℝ, H x (τ, z)) =
      angularFourier (fun u ↦ (j u (t - τ) : ℂ)) k *
        (Complex.exp (-(Complex.I * (k : ℂ) * (z : ℂ))) * (ϕ z τ : ℂ)) := fun z ↦ by
    have hpull : ∀ x : ℝ, H x (τ, z) =
        (ϕ z τ : ℂ) *
          (Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ))) * (j (x - z) (t - τ) : ℂ)) :=
      fun x ↦ by dsimp only [H]; push_cast; ring
    simp_rw [hpull]
    rw [integral_const_mul, integral_cexp_shift_mul (fun u ↦ j u (t - τ)) k z]; ring
  simp_rw [hinner]; rw [integral_const_mul, ← angularFourier_def]

private lemma integrableOn_exp_Ioo_conv {f₁ f₂ : ℝ → ℂ} {s : ℂ}
    (hf₁ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f₁ t) (Ioi 0))
    (hf₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f₂ t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ∫ τ in Ioo 0 t, f₁ (t - τ) * f₂ τ)
      (Ioi 0) := by
  refine (integrable_posConvolution hf₂ hf₁ (ContinuousLinearMap.mul ℝ ℂ)).integrableOn.congr_fun
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [posConvolution, indicator_of_mem ht, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  simp only [ContinuousLinearMap.mul_apply']
  have hexp : Complex.exp (-s * (t : ℂ)) =
      Complex.exp (-s * (τ : ℂ)) * Complex.exp (-s * ((t - τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

private lemma oneSidedLaplace_Ioo_conv {f₁ f₂ : ℝ → ℂ} {s : ℂ}
    (hf₁ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f₁ t) (Ioi 0))
    (hf₂ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * f₂ t) (Ioi 0)) :
    PaleyWiener.oneSidedLaplace (fun t ↦ ∫ τ in Ioo 0 t, f₁ (t - τ) * f₂ τ) s =
      PaleyWiener.oneSidedLaplace f₁ s * PaleyWiener.oneSidedLaplace f₂ s := by
  have hpos := integral_posConvolution hf₂ hf₁ (ContinuousLinearMap.mul ℝ ℂ)
  rw [ContinuousLinearMap.mul_apply'] at hpos
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
    PaleyWiener.oneSidedLaplace_def, mul_comm, ← hpos]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  simp only [ContinuousLinearMap.mul_apply']
  have hexp : Complex.exp (-s * (t : ℂ)) =
      Complex.exp (-s * (τ : ℂ)) * Complex.exp (-s * ((t - τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Joint Fourier–Laplace transform of a density $p$ satisfying the CTRW master equation on
$t > 0$: $\mathcal{L}[\mathcal{F}[p](k, \cdot)](s) =
(\mathcal{F}[p_0](k) + \mathcal{L}[\mathcal{F}[j](k, \cdot)](s))\,\mathcal{L}[\Psi](s)$. -/
theorem fourierLaplace_of_ctrwMasterRHS {p₀ : ℝ → ℝ} {ϕ j p : ℝ → ℝ → ℝ} {k : ℝ} {s : ℂ}
    (hp : ∀ t > 0, ∀ x : ℝ, p x t = ctrwMasterRHS p₀ ϕ j x t) (hp₀ : Integrable p₀ volume)
    (hjψ : ∀ t > 0, Integrable (fun q : ℝ × ℝ ↦ j q.1 (t - q.2) * survivalProb ϕ q.2)
      (volume.prod (volume.restrict (Ioo 0 t))))
    (hLψ : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (survivalProb ϕ t : ℂ)) (Ioi 0))
    (hLj : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (j x t : ℂ)) k) (Ioi 0)) :
    fourierLaplace p k s =
      (angularFourier (fun x ↦ (p₀ x : ℂ)) k + fourierLaplace j k s) *
        PaleyWiener.oneSidedLaplace (fun t ↦ (survivalProb ϕ t : ℂ)) s := by
  let c₀ : ℂ := angularFourier (fun x ↦ (p₀ x : ℂ)) k
  have h1 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (c₀ * (survivalProb ϕ t : ℂ))) (Ioi 0) :=
    Integrable.congr (hLψ.const_mul c₀) (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have h2 := integrableOn_exp_Ioo_conv hLj hLψ
  have hconv := oneSidedLaplace_Ioo_conv hLj hLψ
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def,
    PaleyWiener.oneSidedLaplace_def] at hconv
  rw [fourierLaplace_def, fourierLaplace_def, PaleyWiener.oneSidedLaplace_def]
  have hcongr : EqOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      angularFourier (fun x ↦ (p x t : ℂ)) k)
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (c₀ * (survivalProb ϕ t : ℂ)) +
        Complex.exp (-s * (t : ℂ)) * ∫ τ in Ioo 0 t,
          angularFourier (fun x ↦ (j x (t - τ) : ℂ)) k * (survivalProb ϕ τ : ℂ)) (Ioi 0) := by
    intro t (ht : 0 < t); dsimp only
    have hpt : (fun x : ℝ ↦ (p x t : ℂ)) = fun x : ℝ ↦ (ctrwMasterRHS p₀ ϕ j x t : ℂ) := by
      ext x; rw [hp t ht x]
    rw [hpt, angularFourier_ctrwMasterRHS hp₀ (hjψ t ht) k, mul_add]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add h1 h2, hconv]
  have hfirst : (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (c₀ * (survivalProb ϕ t : ℂ))) =
      c₀ * PaleyWiener.oneSidedLaplace (fun t ↦ (survivalProb ϕ t : ℂ)) s := by
    rw [PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hfirst, ← PaleyWiener.oneSidedLaplace_def, ← PaleyWiener.oneSidedLaplace_def, add_mul]

/-- Linear algebraic relation $(1 - \mathcal{L}[\mathcal{F}[\phi]](k, s))\,
\mathcal{L}[\mathcal{F}[j]](k, s) = \mathcal{L}[\mathcal{F}[\phi]](k, s)\,\mathcal{F}[p_0](k)$
derived from the CTRW flux renewal equation on $t > 0$. -/
theorem fourierLaplace_ctrwFlux_linear {p₀ : ℝ → ℝ} {ϕ j : ℝ → ℝ → ℝ} {k : ℝ} {s : ℂ}
    (hj : ∀ t > 0, ∀ x : ℝ, j x t = ctrwFluxRHS p₀ ϕ j x t) (hp₀ : Integrable p₀ volume)
    (hϕt : ∀ t > 0, Integrable (fun z ↦ ϕ z t) volume)
    (hI2 : ∀ t > 0, Integrable
      (fun p : ℝ × (ℝ × ℝ) ↦ j (p.1 - p.2.2) (t - p.2.1) * ϕ p.2.2 p.2.1)
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)))
    (hLϕ : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * angularFourier (fun z ↦ (ϕ z t : ℂ)) k) (Ioi 0))
    (hLj : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (j x t : ℂ)) k) (Ioi 0)) :
    (1 - fourierLaplace ϕ k s) * fourierLaplace j k s =
      fourierLaplace ϕ k s * angularFourier (fun x ↦ (p₀ x : ℂ)) k := by
  let c₀ : ℂ := angularFourier (fun x ↦ (p₀ x : ℂ)) k
  have h1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      (angularFourier (fun z ↦ (ϕ z t : ℂ)) k * c₀)) (Ioi 0) :=
    Integrable.congr (hLϕ.mul_const c₀) (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have h2 := integrableOn_exp_Ioo_conv hLj hLϕ
  have hconv := oneSidedLaplace_Ioo_conv hLj hLϕ
  rw [ ← fourierLaplace_def, ← fourierLaplace_def, PaleyWiener.oneSidedLaplace_def ] at hconv
  have hsum : fourierLaplace j k s =
      fourierLaplace ϕ k s * c₀ + fourierLaplace j k s * fourierLaplace ϕ k s := by
    nth_rw 1 [fourierLaplace_def, PaleyWiener.oneSidedLaplace_def]
    have hcongr : EqOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
        angularFourier (fun x ↦ (j x t : ℂ)) k)
        (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
          (angularFourier (fun z ↦ (ϕ z t : ℂ)) k * c₀) +
          Complex.exp (-s * (t : ℂ)) * ∫ τ in Ioo 0 t,
            angularFourier (fun x ↦ (j x (t - τ) : ℂ)) k *
              angularFourier (fun z ↦ (ϕ z τ : ℂ)) k) (Ioi 0) := by
      intro t (ht : 0 < t); dsimp only
      have hjt : (fun x : ℝ ↦ (j x t : ℂ)) = fun x : ℝ ↦ (ctrwFluxRHS p₀ ϕ j x t : ℂ) := by
        ext x; rw [hj t ht x]
      rw [hjt, angularFourier_ctrwFluxRHS hp₀ (hϕt t ht) (hI2 t ht) k, mul_add]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add h1 h2, hconv]
    congr 1
    rw [fourierLaplace_def, PaleyWiener.oneSidedLaplace_def, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  dsimp only [c₀] at hsum
  linear_combination hsum

/-- Closed-form Fourier–Laplace flux $\mathcal{L}[\mathcal{F}[j]](k, s) =
\mathcal{L}[\mathcal{F}[\phi]](k, s)\,\mathcal{F}[p_0](k) /
(1 - \mathcal{L}[\mathcal{F}[\phi]](k, s))$ when $\mathcal{L}[\mathcal{F}[\phi]](k, s) \ne 1$. -/
theorem fourierLaplace_of_ctrwFluxRHS {p₀ : ℝ → ℝ} {ϕ j : ℝ → ℝ → ℝ} {k : ℝ} {s : ℂ}
    (hj : ∀ t > 0, ∀ x : ℝ, j x t = ctrwFluxRHS p₀ ϕ j x t) (hp₀ : Integrable p₀ volume)
    (hϕt : ∀ t > 0, Integrable (fun z ↦ ϕ z t) volume)
    (hI2 : ∀ t > 0, Integrable
      (fun p : ℝ × (ℝ × ℝ) ↦ j (p.1 - p.2.2) (t - p.2.1) * ϕ p.2.2 p.2.1)
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)))
    (hLϕ : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * angularFourier (fun z ↦ (ϕ z t : ℂ)) k) (Ioi 0))
    (hLj : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (j x t : ℂ)) k) (Ioi 0))
    (hne : fourierLaplace ϕ k s ≠ 1) :
    fourierLaplace j k s =
      fourierLaplace ϕ k s * angularFourier (fun x ↦ (p₀ x : ℂ)) k /
        (1 - fourierLaplace ϕ k s) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne.symm), mul_comm]
  exact fourierLaplace_ctrwFlux_linear hj hp₀ hϕt hI2 hLϕ hLj

private lemma cexp_neg_mul_re_le_one {s : ℂ} (hs : 0 ≤ s.re) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp ((-s * (t : ℂ)).re) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, mul_zero, sub_zero]
  nlinarith

private lemma integrableOn_exp_real_mul {f : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hf : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * f t) (Ioi 0) volume := by
  refine hf.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma integrableOn_cexp_mul_ofReal {f : ℝ → ℝ} {s : ℂ} (hs : 0 ≤ s.re)
    (hf : IntegrableOn f (Ioi 0) volume) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0) volume := by
  refine hf.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (cexp_neg_mul_re_le_one hs ht.le)

private lemma integrable_survivalKernel {ϕ : ℝ → ℝ → ℝ} {s : ℂ} (hs : 0 < s.re)
    (hϕ : Integrable (Function.uncurry ϕ) (volume.prod (volume.restrict (Ioi 0)))) :
    Integrable (Function.uncurry fun t τ : ℝ ↦
      if t < τ then Complex.exp (-s * (t : ℂ)) * ((∫ y : ℝ, ϕ y τ : ℝ) : ℂ) else 0)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  have hg : Integrable (fun τ : ℝ ↦ ((∫ y : ℝ, ϕ y τ : ℝ) : ℂ)) μ₀ :=
    Complex.ofRealCLM.integrable_comp hϕ.integral_prod_right
  have he : Integrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) μ₀ := by
    have hreal : IntegrableOn (fun t : ℝ ↦ Real.exp (-s.re * t)) (Ioi 0) volume := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    exact hreal.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ by rw [Complex.norm_exp]; exact le_of_eq (by simp [Complex.mul_re]))
  refine ((he.mul_prod hg).indicator (isOpen_lt continuous_fst continuous_snd).measurableSet).congr
    (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.uncurry, Set.indicator]; rfl

private lemma integral_survivalKernel_right (ϕ : ℝ → ℝ → ℝ) (s : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ τ in Ioi (0 : ℝ),
      if t < τ then Complex.exp (-s * (t : ℂ)) * ((∫ y : ℝ, ϕ y τ : ℝ) : ℂ) else 0) =
      Complex.exp (-s * (t : ℂ)) * (survivalProb ϕ t : ℂ) := by
  have hind : (fun τ : ℝ ↦
      if t < τ then Complex.exp (-s * (t : ℂ)) * ((∫ y : ℝ, ϕ y τ : ℝ) : ℂ) else 0) =
      Set.indicator (Ioi t)
        (fun τ ↦ Complex.exp (-s * (t : ℂ)) * ((∫ y : ℝ, ϕ y τ : ℝ) : ℂ)) := by
    ext τ; dsimp only [Set.indicator]; rfl
  rw [hind, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ht.le),
    integral_const_mul, integral_complex_ofReal, ← survivalProb_def]

/-- Exponentially damped integrability on $(0, \infty)$ of `survivalProb ϕ` whenever
$\mathrm{Re}(s) > 0$ and $\phi \in L^1(\mathbb{R} \times (0, \infty))$. -/
theorem integrableOn_exp_mul_survivalProb {ϕ : ℝ → ℝ → ℝ} {s : ℂ} (hs : 0 < s.re)
    (hϕ : Integrable (Function.uncurry ϕ) (volume.prod (volume.restrict (Ioi 0)))) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (survivalProb ϕ t : ℂ)) (Ioi 0) := by
  refine (integrable_survivalKernel hs hϕ).integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  exact integral_survivalKernel_right ϕ s ht

/-- Laplace transform $\mathcal{L}[\Psi](s) = \frac{1}{s}\left(1 - \int_{\mathbb{R}}
\mathcal{L}[\phi(y, \cdot)](s)\,\mathrm{d}y\right)$ of the survival probability for
$\mathrm{Re}(s) > 0$ via Fubini's theorem on $\{0 < t < \tau\}$. -/
theorem oneSidedLaplace_survivalProb {ϕ : ℝ → ℝ → ℝ} {s : ℂ} (hs : 0 < s.re)
    (hϕ : Integrable (Function.uncurry ϕ) (volume.prod (volume.restrict (Ioi 0))))
    (hnorm : ∫ τ in Ioi (0 : ℝ), ∫ y : ℝ, ϕ y τ = 1) :
    PaleyWiener.oneSidedLaplace (fun t ↦ (survivalProb ϕ t : ℂ)) s =
      (1 - ∫ y : ℝ, PaleyWiener.oneSidedLaplace (fun τ ↦ (ϕ y τ : ℂ)) s) / s := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let g : ℝ → ℝ := fun τ ↦ ∫ y : ℝ, ϕ y τ
  have hg : Integrable (fun τ : ℝ ↦ (g τ : ℂ)) μ₀ :=
    Complex.ofRealCLM.integrable_comp hϕ.integral_prod_right
  have heg : Integrable (fun τ : ℝ ↦ Complex.exp (-s * (τ : ℂ)) * (g τ : ℂ)) μ₀ :=
    integrableOn_cexp_mul_ofReal hs.le hϕ.integral_prod_right
  have hK := integrable_survivalKernel hs hϕ
  have hlhs : PaleyWiener.oneSidedLaplace (fun t ↦ (survivalProb ϕ t : ℂ)) s =
      ∫ t, ∫ τ, (if t < τ then Complex.exp (-s * (t : ℂ)) * (g τ : ℂ) else 0) ∂μ₀ ∂μ₀ := by
    rw [PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      (integral_survivalKernel_right ϕ s ht).symm
  rw [hlhs, integral_integral_swap hK]
  have hftc : ∀ τ > (0 : ℝ),
      (∫ t in Ioo 0 τ, Complex.exp (-s * (t : ℂ))) = (1 - Complex.exp (-s * (τ : ℂ))) / s := by
    intro τ hτ
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.le]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt (fun u : ℝ ↦ -Complex.exp (-s * (u : ℂ)) / s)
          (Complex.exp (-s * (t : ℂ))) t := fun t _ ↦
      (((((hasDerivAt_id t).ofReal_comp).const_mul (-s)).cexp.neg).div_const s).congr_deriv
        (by simp [hs_ne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)]
    simp [div_eq_mul_inv]; ring
  have hrhs1 : (∫ τ, ∫ t, (if t < τ then Complex.exp (-s * (t : ℂ)) * (g τ : ℂ) else 0) ∂μ₀ ∂μ₀) =
      ∫ τ in Ioi (0 : ℝ), ((1 - Complex.exp (-s * (τ : ℂ))) / s) * (g τ : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
    have hind : (fun t : ℝ ↦ if t < τ then Complex.exp (-s * (t : ℂ)) * (g τ : ℂ) else 0) =
        Set.indicator (Iio τ) (fun t ↦ Complex.exp (-s * (t : ℂ)) * (g τ : ℂ)) := by
      ext t; dsimp only [Set.indicator]; rfl
    rw [hind, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_mul_const, hftc τ hτ]
  have hswap_y : (∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * (g τ : ℂ)) =
      ∫ y : ℝ, PaleyWiener.oneSidedLaplace (fun τ ↦ (ϕ y τ : ℂ)) s := by
    let F : ℝ → ℝ → ℂ := fun y τ ↦ Complex.exp (-s * (τ : ℂ)) * (ϕ y τ : ℂ)
    have hF : Integrable (Function.uncurry F) (volume.prod μ₀) := by
      refine hϕ.norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hϕ.aestronglyMeasurable)) ?_
      have hae_pos : ∀ᵐ p : ℝ × ℝ ∂volume.prod μ₀, 0 < p.2 := by
        rw [ae_iff, show {p : ℝ × ℝ | ¬ 0 < p.2} = univ ×ˢ (Ioi (0 : ℝ))ᶜ by ext p; simp,
          Measure.prod_prod, Measure.restrict_apply measurableSet_Ioi.compl,
          compl_inter_self, measure_empty, mul_zero]
      filter_upwards [hae_pos] with p hp
      dsimp only [Function.uncurry, F]; rw [norm_mul, Complex.norm_exp, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (cexp_neg_mul_re_le_one hs.le (le_of_lt hp))
    have hl : (∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * (g τ : ℂ)) =
        ∫ τ, (∫ y : ℝ, F y τ) ∂μ₀ :=
      setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
        dsimp only [F, g]; rw [← integral_complex_ofReal, ← integral_const_mul]
    rw [hl, ← integral_integral_swap hF]
    dsimp only [F, μ₀]
    simp_rw [← PaleyWiener.oneSidedLaplace_def]
  rw [hrhs1]
  have hlin : ∀ τ : ℝ, ((1 - Complex.exp (-s * (τ : ℂ))) / s) * (g τ : ℂ) =
      s⁻¹ * (g τ : ℂ) - s⁻¹ * (Complex.exp (-s * (τ : ℂ)) * (g τ : ℂ)) := fun _ ↦ by
    field_simp [hs_ne]
  simp_rw [hlin]
  rw [integral_sub (hg.const_mul s⁻¹) (heg.const_mul s⁻¹), integral_const_mul, integral_const_mul,
    hswap_y, show (∫ τ in Ioi (0 : ℝ), (g τ : ℂ)) = 1 by
      dsimp only [g]; rw [integral_complex_ofReal, hnorm, Complex.ofReal_one]]
  field_simp [hs_ne]

/-- Under independence $\phi(y, \tau) = w(y) \eta(\tau)$ with normalized densities $w$ and $\eta$,
$\mathcal{L}[\Psi](s) = (1 - \mathcal{L}[\eta](s)) / s$ for $\mathrm{Re}(s) > 0$. -/
theorem oneSidedLaplace_survivalProb_mul {w η : ℝ → ℝ} {s : ℂ} (hs : 0 < s.re)
    (hw_int : Integrable w volume) (hw : ∫ y : ℝ, w y = 1)
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη : ∫ τ in Ioi (0 : ℝ), η τ = 1) :
    PaleyWiener.oneSidedLaplace (fun t ↦ (survivalProb (fun y τ ↦ w y * η τ) t : ℂ)) s =
      (1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s) / s := by
  have hnorm : (∫ τ in Ioi (0 : ℝ), ∫ y : ℝ, w y * η τ) = 1 := by
    simp_rw [integral_mul_const, hw, one_mul, hη]
  have hprod : Integrable (Function.uncurry fun y τ ↦ w y * η τ)
      (volume.prod (volume.restrict (Ioi 0))) := hw_int.mul_prod hη_int
  rw [oneSidedLaplace_survivalProb hs hprod hnorm]
  have hfac : ∀ y : ℝ, PaleyWiener.oneSidedLaplace (fun τ ↦ ((w y * η τ : ℝ) : ℂ)) s =
      (w y : ℂ) * PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s := fun y ↦ by
    rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
  simp_rw [hfac, integral_mul_const, integral_complex_ofReal, hw, Complex.ofReal_one, one_mul]

/-- Montroll–Weiss Fourier–Laplace transform
$\frac{\mathcal{F}[p_0](k)}{s} \frac{1 - \mathcal{L}[\eta](s)}{1 - \mathcal{F}[w](k)\,
\mathcal{L}[\eta](s)}$ for an uncoupled CTRW with initial density $p_0$, jump density $w$, and
waiting-time density $\eta$. -/
def montrollWeissTransform (p₀ w η : ℝ → ℝ) (k : ℝ) (s : ℂ) : ℂ :=
  angularFourier (fun x ↦ (p₀ x : ℂ)) k / s *
    ((1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s) /
      (1 - angularFourier (fun x ↦ (w x : ℂ)) k *
        PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s))

lemma montrollWeissTransform_def (p₀ w η : ℝ → ℝ) (k : ℝ) (s : ℂ) :
  montrollWeissTransform p₀ w η k s =
    angularFourier (fun x ↦ (p₀ x : ℂ)) k / s *
      ((1 - PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s) /
        (1 - angularFourier (fun x ↦ (w x : ℂ)) k *
          PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s)) := by rfl

/-- For nonnegative probability densities $w$ on $\mathbb{R}$ and $\eta$ on $(0, \infty)$,
$1 - \mathcal{F}[w](k)\,\mathcal{L}[\eta](s) \ne 0$ whenever $\mathrm{Re}(s) > 0$. -/
theorem one_sub_angularFourier_mul_oneSidedLaplace_ne_zero {w η : ℝ → ℝ} {s : ℂ}
    (hs : 0 < s.re) (hw_nn : ∀ x, 0 ≤ w x)
    (hw : ∫ x : ℝ, w x = 1) (hη_nn : ∀ τ > 0, 0 ≤ η τ)
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη : ∫ τ in Ioi (0 : ℝ), η τ = 1) (k : ℝ) :
    1 - angularFourier (fun x ↦ (w x : ℂ)) k *
      PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s ≠ 0 := by
  have hnorm_w : ‖angularFourier (fun x ↦ (w x : ℂ)) k‖ ≤ 1 := by
    rw [angularFourier_def]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← hw]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw_nn x)])
  have hnorm_η : ‖PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s‖ < 1 := by
    rw [PaleyWiener.oneSidedLaplace_def]
    have hle1 : ‖∫ τ in Ioi (0 : ℝ), Complex.exp (-s * (τ : ℂ)) * (η τ : ℂ)‖ ≤
        ∫ τ in Ioi (0 : ℝ), Real.exp (-s.re * τ) * η τ :=
      (norm_integral_le_integral_norm _).trans (le_of_eq <|
        setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ by
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hη_nn τ hτ)]
          congr 1; simp [Complex.mul_re])
    have heη := integrableOn_exp_real_mul hs.le hη_int
    refine hle1.trans_lt ?_
    by_contra! hge
    have hdiff_int : Integrable (fun τ : ℝ ↦ η τ - Real.exp (-s.re * τ) * η τ)
        (volume.restrict (Ioi 0)) := hη_int.sub heη
    have hdiff_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
        fun τ : ℝ ↦ η τ - Real.exp (-s.re * τ) * η τ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      exact sub_nonneg.mpr (mul_le_of_le_one_left (hη_nn τ hτ)
        (Real.exp_le_one_iff.mpr (by nlinarith)))
    have hint_eq : (∫ τ in Ioi (0 : ℝ), (η τ - Real.exp (-s.re * τ) * η τ)) =
        (∫ τ in Ioi (0 : ℝ), η τ) - ∫ τ in Ioi (0 : ℝ), Real.exp (-s.re * τ) * η τ :=
      integral_sub hη_int heη
    have heq0 : (∫ τ in Ioi (0 : ℝ), (η τ - Real.exp (-s.re * τ) * η τ)) = 0 :=
      le_antisymm (by linarith [hη, hge, hint_eq]) (integral_nonneg_of_ae hdiff_nn)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp heq0
    have hη_ae0 : (fun τ : ℝ ↦ η τ) =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [hae0, ae_restrict_mem measurableSet_Ioi] with τ hτ0 (hτ : 0 < τ)
      dsimp only [Pi.zero_apply] at hτ0 ⊢
      have hlt_e : Real.exp (-s.re * τ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      nlinarith [hη_nn τ hτ]
    have h0 : (∫ τ in Ioi (0 : ℝ), η τ) = 0 := by rw [integral_congr_ae hη_ae0]; simp
    linarith [hη, h0]
  intro hsub
  have heq : angularFourier (fun x ↦ (w x : ℂ)) k *
      PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s = 1 :=
    (sub_eq_zero.mp hsub).symm
  have h1 : (1 : ℝ) = ‖angularFourier (fun x ↦ (w x : ℂ)) k‖ *
      ‖PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s‖ := by rw [← norm_mul, heq, norm_one]
  nlinarith [norm_nonneg (PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s)]

/-- **Montroll–Weiss equation**: for an uncoupled CTRW $\phi(y, \tau) = w(y) \eta(\tau)$ whose
density $p$ and arrival flux $j$ satisfy the master and flux renewal equations on $t > 0$,
$\mathcal{L}[\mathcal{F}[p](k, \cdot)](s) = \mathrm{montrollWeissTransform}\,p_0\,w\,\eta\,k\,s$
for all $\mathrm{Re}(s) > 0$ with $\mathcal{F}[w](k)\,\mathcal{L}[\eta](s) \ne 1$. -/
theorem fourierLaplace_eq_montrollWeissTransform {p₀ w η : ℝ → ℝ} {j p : ℝ → ℝ → ℝ}
    {k : ℝ} {s : ℂ} (hs : 0 < s.re)
    (hp : ∀ t > 0, ∀ x : ℝ, p x t = ctrwMasterRHS p₀ (fun y τ ↦ w y * η τ) j x t)
    (hj : ∀ t > 0, ∀ x : ℝ, j x t = ctrwFluxRHS p₀ (fun y τ ↦ w y * η τ) j x t)
    (hp₀ : Integrable p₀ volume) (hw_int : Integrable w volume) (hw : ∫ y : ℝ, w y = 1)
    (hη_int : IntegrableOn η (Ioi 0) volume) (hη : ∫ τ in Ioi (0 : ℝ), η τ = 1)
    (hjψ : ∀ t > 0, Integrable
      (fun q : ℝ × ℝ ↦ j q.1 (t - q.2) * survivalProb (fun y τ ↦ w y * η τ) q.2)
      (volume.prod (volume.restrict (Ioo 0 t))))
    (hI2 : ∀ t > 0, Integrable
      (fun q : ℝ × (ℝ × ℝ) ↦ j (q.1 - q.2.2) (t - q.2.1) * (w q.2.2 * η q.2.1))
      (volume.prod ((volume.restrict (Ioo 0 t)).prod volume)))
    (hLj : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * angularFourier (fun x ↦ (j x t : ℂ)) k) (Ioi 0))
    (hne : angularFourier (fun x ↦ (w x : ℂ)) k *
      PaleyWiener.oneSidedLaplace (fun τ ↦ (η τ : ℂ)) s ≠ 1) :
    fourierLaplace p k s = montrollWeissTransform p₀ w η k s := by
  let ϕ : ℝ → ℝ → ℝ := fun y τ ↦ w y * η τ
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hLψ := integrableOn_exp_mul_survivalProb (ϕ := ϕ) hs (hw_int.mul_prod hη_int)
  have hLϕ : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * angularFourier (fun z ↦ (ϕ z t : ℂ)) k)
      (Ioi 0) := by
    have hF : ∀ t : ℝ, angularFourier (fun z ↦ (ϕ z t : ℂ)) k =
        angularFourier (fun z ↦ (w z : ℂ)) k * (η t : ℂ) := fun t ↦ by
      dsimp only [ϕ]; rw [angularFourier_def, angularFourier_def, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)
    exact Integrable.congr ((integrableOn_cexp_mul_ofReal hs.le hη_int).const_mul _)
      (ae_of_all _ fun t ↦ by dsimp only; rw [hF t]; ring)
  have hFL_ϕ := fourierLaplace_mul w η k s
  rw [fourierLaplace_of_ctrwMasterRHS hp hp₀ hjψ hLψ hLj,
    fourierLaplace_of_ctrwFluxRHS hj hp₀ (fun t _ ↦ hw_int.mul_const (η t)) hI2 hLϕ hLj
      (by rwa [hFL_ϕ]),
    oneSidedLaplace_survivalProb_mul hs hw_int hw hη_int hη, hFL_ϕ, montrollWeissTransform_def]
  field_simp [hs_ne, sub_ne_zero.mpr hne.symm]; ring

end MontrollWeissDerivation
end Papers.arxiv_2503_13096
