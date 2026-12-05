module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagmur Kati, Ralf Toenjes, Benjamin
   Lindner, "Effects of inertia on the asynchronous state of a disordered Kuramoto model",
   arXiv:2503.08572 (v1), https://arxiv.org/abs/2503.08572. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Inertial Disordered Kuramoto Dynamics and Rescaling

Formalization of the inertial Kuramoto model with random couplings, co-rotating frame
invariance, disorder moment identities, complex local mean field representation, global Kuramoto
order parameter properties, and exact time-rescaling equivalence from Yagmur Kati, Ralf Toenjes,
and Benjamin Lindner, *Effects of inertia on the asynchronous state of a disordered Kuramoto model*
(`arXiv:2503.08572v1`).

## Main declarations

- `Papers.«arxiv-2503.08572».IsInertialKuramotoSolution`: second-order inertial Kuramoto ODE.
- `Papers.«arxiv-2503.08572».isInertialKuramotoSolution_coRotating_iff`: co-rotating frame
  invariance under $\theta_\ell(t) \mapsto \theta_\ell(t) + \Omega t$ and
  $\omega_\ell \mapsto \omega_\ell + \Omega$.
- `Papers.«arxiv-2503.08572».randomCouplingMatrix`: coupling matrix
  $K_{\ell j} = K / N + k G_{\ell j} / \sqrt{N}$ and its mean/covariance identities.
- `Papers.«arxiv-2503.08572».complexLocalMeanField`: local mean field
  $\zeta_\ell = \sum_j K_{\ell j} e^{i \phi_j}$ and equivalence with sine coupling for $\gamma = 1$.
- `Papers.«arxiv-2503.08572».kuramotoOrderParam_coRotating`,
  `Papers.«arxiv-2503.08572».kuramotoOrderParam_mem_Icc`, and
  `Papers.«arxiv-2503.08572».expectation_kuramotoOrderParam_sq_uncorrelated`: co-rotating frame
  invariance, $[0, 1]$ bounds, and exact $1 / N$ second moment of the Kuramoto order parameter for
  uncorrelated zero-mean unit-modulus phase pointers.
- `Papers.«arxiv-2503.08572».isInertialKuramotoSolution_timeRescale_iff`: exact time-rescaling
  equivalence $\bar{t} = t / \tau$ with $\tau = \gamma / k$ and $\bar{m} = m k / \gamma^2$.

## Source correspondence

- `Kuramoto_Model_Inertia.tex`, Section 2.1 (`eq:eom`, lines 57--94),
  Section 3 (`eq:NWnoise`, lines 127--133), and Appendix A (`app:rescaling`, Eqs. (A1)--(A2),
  Eq. (A5), lines 362--391). See `README.md` (`## Formalization Notes`) for time-rescaling
  remarks and counterexamples (`section21_rescaling_counterexample`,
  `frequencyDisorder_rescaling_counterexample`).
-/

public section

namespace Papers.arxiv_2503_08572

open MeasureTheory ProbabilityTheory

section Model

/-- Second-order equations of motion for $N$ coupled Kuramoto phase oscillators with inertia $m$,
damping $\gamma$, natural frequencies $\omega$, and coupling matrix $K$:
$$m \ddot{\theta}_\ell(t) = \gamma(\omega_\ell - \dot{\theta}_\ell(t)) +
  \sum_{j=1}^N K_{\ell j} \sin(\theta_j(t) - \theta_\ell(t)).$$ -/
def IsInertialKuramotoSolution {N : ℕ} (m γ : ℝ) (ω : Fin N → ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ (t : ℝ) (ℓ : Fin N),
    DifferentiableAt ℝ (fun s ↦ θ s ℓ) t ∧
    DifferentiableAt ℝ (deriv (fun s ↦ θ s ℓ)) t ∧
    m * deriv (deriv (fun s ↦ θ s ℓ)) t =
      γ * (ω ℓ - deriv (fun s ↦ θ s ℓ) t) +
        ∑ j : Fin N, K ℓ j * Real.sin (θ t j - θ t ℓ)

/-- Unfolding lemma for `IsInertialKuramotoSolution`. -/
theorem isInertialKuramotoSolution_def {N : ℕ} (m γ : ℝ) (ω : Fin N → ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ) :
    IsInertialKuramotoSolution m γ ω K θ ↔
      ∀ (t : ℝ) (ℓ : Fin N),
        DifferentiableAt ℝ (fun s ↦ θ s ℓ) t ∧
        DifferentiableAt ℝ (deriv (fun s ↦ θ s ℓ)) t ∧
        m * deriv (deriv (fun s ↦ θ s ℓ)) t =
          γ * (ω ℓ - deriv (fun s ↦ θ s ℓ) t) +
            ∑ j : Fin N, K ℓ j * Real.sin (θ t j - θ t ℓ) := by
  unfold IsInertialKuramotoSolution
  rfl

/-- Characterization of `IsInertialKuramotoSolution` via explicit first and second `HasDerivAt`
witnesses `v` and `a`. -/
theorem isInertialKuramotoSolution_iff_hasDerivAt {N : ℕ} (m γ : ℝ) (ω : Fin N → ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ) :
    IsInertialKuramotoSolution m γ ω K θ ↔
      ∀ (t : ℝ) (ℓ : Fin N),
        ∃ v a : ℝ,
          HasDerivAt (fun s ↦ θ s ℓ) v t ∧
          HasDerivAt (deriv (fun s ↦ θ s ℓ)) a t ∧
          m * a = γ * (ω ℓ - v) + ∑ j : Fin N, K ℓ j * Real.sin (θ t j - θ t ℓ) := by
  constructor
  · intro h t ℓ
    rcases h t ℓ with ⟨hd1, hd2, heq⟩
    exact ⟨deriv (fun s ↦ θ s ℓ) t, deriv (deriv (fun s ↦ θ s ℓ)) t,
      hd1.hasDerivAt, hd2.hasDerivAt, heq⟩
  · intro h t ℓ
    rcases h t ℓ with ⟨v, a, hv, ha, heq⟩
    refine ⟨hv.differentiableAt, ha.differentiableAt, ?_⟩
    rw [hv.deriv, ha.deriv]
    exact heq

private lemma deriv_add_const_mul (f : ℝ → ℝ) (Ω t : ℝ) (hf : DifferentiableAt ℝ f t) :
    deriv (fun s ↦ f s + Ω * s) t = deriv f t + Ω := by
  have hlin : HasDerivAt (fun s ↦ Ω * s) Ω t := by
    simpa using (hasDerivAt_id t).const_mul Ω
  exact (hf.hasDerivAt.add hlin).deriv

private lemma deriv_deriv_add_const_mul (f : ℝ → ℝ) (Ω t : ℝ)
    (hf : ∀ s, DifferentiableAt ℝ f s) (hf' : DifferentiableAt ℝ (deriv f) t) :
    deriv (deriv (fun s ↦ f s + Ω * s)) t = deriv (deriv f) t := by
  have hfn : deriv (fun s ↦ f s + Ω * s) = fun s ↦ deriv f s + Ω := by
    ext s
    exact deriv_add_const_mul f Ω s (hf s)
  rw [hfn]
  exact (hf'.hasDerivAt.add_const Ω).deriv

/-- Co-rotating reference frame invariance: shifting phases by $\theta_\ell(t) \mapsto
\theta_\ell(t) + \Omega t$ and natural frequencies by $\omega_\ell \mapsto \omega_\ell + \Omega$
leaves the inertial Kuramoto equations of motion invariant. -/
theorem isInertialKuramotoSolution_coRotating_iff {N : ℕ} (m γ : ℝ) (ω : Fin N → ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ) (Ω : ℝ) :
    IsInertialKuramotoSolution m γ (fun ℓ ↦ ω ℓ + Ω) K (fun t ℓ ↦ θ t ℓ + Ω * t) ↔
      IsInertialKuramotoSolution m γ ω K θ := by
  constructor
  · intro h
    have hd1 : ∀ (s : ℝ) (ℓ : Fin N), DifferentiableAt ℝ (fun u ↦ θ u ℓ) s := by
      intro s ℓ
      have h1 := (h s ℓ).1
      have hsub : (fun u ↦ θ u ℓ) = fun u ↦ (θ u ℓ + Ω * u) - Ω * u := by
        ext u; ring
      rw [hsub]
      exact h1.sub (differentiableAt_id.const_mul Ω)
    intro t ℓ
    rcases h t ℓ with ⟨_, hd2, heq⟩
    have hd2' : DifferentiableAt ℝ (deriv (fun s ↦ θ s ℓ)) t := by
      have hfn : deriv (fun s ↦ θ s ℓ) = fun s ↦ deriv (fun u ↦ θ u ℓ + Ω * u) s - Ω := by
        ext s
        rw [deriv_add_const_mul (fun u ↦ θ u ℓ) Ω s (hd1 s ℓ)]
        ring
      rw [hfn]
      exact hd2.sub_const Ω
    refine ⟨hd1 t ℓ, hd2', ?_⟩
    rw [deriv_add_const_mul (fun u ↦ θ u ℓ) Ω t (hd1 t ℓ),
      deriv_deriv_add_const_mul (fun u ↦ θ u ℓ) Ω t (fun s ↦ hd1 s ℓ) hd2'] at heq
    have hdiff : ∀ j : Fin N, (θ t j + Ω * t) - (θ t ℓ + Ω * t) = θ t j - θ t ℓ := by
      intro j; ring
    simp only [hdiff] at heq
    have hfreq : ω ℓ + Ω - (deriv (fun s ↦ θ s ℓ) t + Ω) = ω ℓ - deriv (fun s ↦ θ s ℓ) t := by
      ring
    rw [hfreq] at heq
    exact heq
  · intro h t ℓ
    rcases h t ℓ with ⟨hd1, hd2, heq⟩
    have hd1' : DifferentiableAt ℝ (fun s ↦ θ s ℓ + Ω * s) t :=
      hd1.add (differentiableAt_id.const_mul Ω)
    have hd2' : DifferentiableAt ℝ (deriv (fun s ↦ θ s ℓ + Ω * s)) t := by
      have hfn : deriv (fun s ↦ θ s ℓ + Ω * s) = fun s ↦ deriv (fun u ↦ θ u ℓ) s + Ω := by
        ext s
        exact deriv_add_const_mul (fun u ↦ θ u ℓ) Ω s (h s ℓ).1
      rw [hfn]
      exact hd2.add_const Ω
    refine ⟨hd1', hd2', ?_⟩
    rw [deriv_add_const_mul (fun u ↦ θ u ℓ) Ω t hd1,
      deriv_deriv_add_const_mul (fun u ↦ θ u ℓ) Ω t (fun s ↦ (h s ℓ).1) hd2]
    have hdiff : ∀ j : Fin N, (θ t j + Ω * t) - (θ t ℓ + Ω * t) = θ t j - θ t ℓ := by
      intro j; ring
    simp only [hdiff]
    have hfreq : ω ℓ + Ω - (deriv (fun s ↦ θ s ℓ) t + Ω) = ω ℓ - deriv (fun s ↦ θ s ℓ) t := by
      ring
    rw [hfreq]
    exact heq

/-- Existence of a co-rotating frame in which the arithmetic mean natural frequency vanishes,
for any nonempty finite population $N > 0$. -/
theorem exists_zero_mean_coRotating_frame {N : ℕ} (hN : 0 < N) (m γ : ℝ) (ω : Fin N → ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ)
    (hsol : IsInertialKuramotoSolution m γ ω K θ) :
    ∃ (Ω : ℝ) (ω' : Fin N → ℝ) (θ' : ℝ → Fin N → ℝ),
      (∑ ℓ : Fin N, ω' ℓ = 0) ∧
      (∀ t ℓ, θ' t ℓ = θ t ℓ + Ω * t) ∧
      IsInertialKuramotoSolution m γ ω' K θ' := by
  let Ω : ℝ := -((N : ℝ)⁻¹ * ∑ ℓ : Fin N, ω ℓ)
  refine ⟨Ω, fun ℓ ↦ ω ℓ + Ω, fun t ℓ ↦ θ t ℓ + Ω * t, ?_, fun _ _ ↦ rfl, ?_⟩
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Ω]
    field_simp [hNne]
    ring
  · exact (isInertialKuramotoSolution_coRotating_iff m γ ω K θ Ω).mpr hsol

/-- Coupling matrix $K_{\ell j} = K / N + k G_{\ell j} / \sqrt{N}$ combining uniform mean-field
coupling $K$ and heterogeneous coupling $k G_{\ell j}$. -/
noncomputable def randomCouplingMatrix {N : ℕ} (K k : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun ℓ j ↦ K / (N : ℝ) + k * G ℓ j / Real.sqrt (N : ℝ)

@[simp]
theorem randomCouplingMatrix_apply {N : ℕ} (K k : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (ℓ j : Fin N) :
    randomCouplingMatrix K k G ℓ j = K / (N : ℝ) + k * G ℓ j / Real.sqrt (N : ℝ) := by
  unfold randomCouplingMatrix
  rfl

/-- Covariance identity $\mathbb{E}[\omega_\ell \omega_m] = \sigma_\omega^2 \delta_{\ell m}$ for
scaled uncorrelated zero-mean unit-variance natural frequencies
$\omega_\ell = \sigma_\omega G_\ell$. -/
theorem expectation_scaledFrequency_mul {Ω : Type*} [MeasureSpace Ω]
    {N : ℕ} (σ : ℝ) (G : Ω → Fin N → ℝ)
    (hmeas : ∀ ℓ : Fin N, Measurable (fun ω ↦ G ω ℓ))
    (hindep : Pairwise fun ℓ j ↦
      (fun ω ↦ G ω ℓ) ⟂ᵢ[(volume : Measure Ω)] (fun ω ↦ G ω j))
    (hmean : ∀ ℓ : Fin N, ∫ ω, G ω ℓ = 0)
    (hvar : ∀ ℓ : Fin N, ∫ ω, G ω ℓ ^ 2 = 1) (ℓ m : Fin N) :
    ∫ ω, (σ * G ω ℓ) * (σ * G ω m) = if ℓ = m then σ ^ 2 else 0 := by
  have hfactor : ∀ ω : Ω, (σ * G ω ℓ) * (σ * G ω m) = σ ^ 2 * (G ω ℓ * G ω m) := by
    intro ω; ring
  simp_rw [hfactor]
  rw [integral_const_mul]
  split_ifs with hlm
  · subst hlm
    have hsq : ∀ ω : Ω, G ω ℓ * G ω ℓ = G ω ℓ ^ 2 := fun ω ↦ (sq (G ω ℓ)).symm
    simp_rw [hsq]
    rw [hvar ℓ, mul_one]
  · have hprod : ∫ ω, G ω ℓ * G ω m = (∫ ω, G ω ℓ) * ∫ ω, G ω m :=
      (hindep hlm).integral_mul_eq_mul_integral
        (hmeas ℓ).aestronglyMeasurable (hmeas m).aestronglyMeasurable
    rw [hprod, hmean ℓ, zero_mul, mul_zero]

/-- Second-moment identity $\mathbb{E}[K_{\ell m} K_{\ell n}] = \frac{k^2}{N} \delta_{mn} +
\frac{K^2}{N^2}$ for the random coupling matrix $K_{\ell j} = K/N + k G_{\ell j}/\sqrt{N}$
with independent zero-mean unit-variance entries $G_{\ell j}$. -/
theorem expectation_randomCouplingMatrix_mul {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ} (K k : ℝ)
    (G : Ω → Matrix (Fin N) (Fin N) ℝ) (ℓ m n : Fin N)
    (hmeas : ∀ j : Fin N, Measurable (fun ω ↦ G ω ℓ j))
    (hint1 : ∀ j : Fin N, Integrable (fun ω ↦ G ω ℓ j))
    (hint2 : ∀ j : Fin N, Integrable (fun ω ↦ G ω ℓ j ^ 2))
    (hindep : Pairwise fun j₁ j₂ ↦
      (fun ω ↦ G ω ℓ j₁) ⟂ᵢ[(volume : Measure Ω)] (fun ω ↦ G ω ℓ j₂))
    (hmean : ∀ j : Fin N, ∫ ω, G ω ℓ j = 0)
    (hvar : ∀ j : Fin N, ∫ ω, G ω ℓ j ^ 2 = 1) :
    ∫ ω, randomCouplingMatrix K k (G ω) ℓ m * randomCouplingMatrix K k (G ω) ℓ n =
      (if m = n then k ^ 2 / (N : ℝ) else 0) + K ^ 2 / (N : ℝ) ^ 2 := by
  let a : ℝ := K / (N : ℝ)
  let b : ℝ := k / Real.sqrt (N : ℝ)
  have hexpand : ∀ ω : Ω,
      randomCouplingMatrix K k (G ω) ℓ m * randomCouplingMatrix K k (G ω) ℓ n =
        (a ^ 2 + a * b * G ω ℓ m) + (a * b * G ω ℓ n + b ^ 2 * (G ω ℓ m * G ω ℓ n)) := by
    intro ω
    simp only [randomCouplingMatrix_apply, a, b]
    ring
  have hint_prod : Integrable (fun ω ↦ G ω ℓ m * G ω ℓ n) := by
    by_cases hmn : m = n
    · subst hmn
      simpa [sq] using hint2 m
    · exact (hindep hmn).integrable_mul (hint1 m) (hint1 n)
  rw [integral_congr_ae (Filter.Eventually.of_forall hexpand)]
  have h1 : Integrable (fun _ : Ω ↦ a ^ 2) := integrable_const _
  have h2 : Integrable (fun ω : Ω ↦ a * b * G ω ℓ m) := (hint1 m).const_mul _
  have h3 : Integrable (fun ω : Ω ↦ a * b * G ω ℓ n) := (hint1 n).const_mul _
  have h4 : Integrable (fun ω : Ω ↦ b ^ 2 * (G ω ℓ m * G ω ℓ n)) := hint_prod.const_mul _
  rw [integral_add (f := fun ω ↦ a ^ 2 + a * b * G ω ℓ m)
      (g := fun ω ↦ a * b * G ω ℓ n + b ^ 2 * (G ω ℓ m * G ω ℓ n)) (h1.add h2) (h3.add h4),
    integral_add (f := fun _ : Ω ↦ a ^ 2) (g := fun ω ↦ a * b * G ω ℓ m) h1 h2,
    integral_add (f := fun ω ↦ a * b * G ω ℓ n) (g := fun ω ↦ b ^ 2 * (G ω ℓ m * G ω ℓ n)) h3 h4]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, hmean m, hmean n,
    mul_zero, add_zero, zero_add]
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hb2 : b ^ 2 = k ^ 2 / (N : ℝ) := by
    simp only [b, div_pow, Real.sq_sqrt hNnonneg]
  have ha2 : a ^ 2 = K ^ 2 / (N : ℝ) ^ 2 := by
    simp only [a, div_pow]
  split_ifs with hmn
  · subst hmn
    have hsq : ∀ ω : Ω, G ω ℓ m * G ω ℓ m = G ω ℓ m ^ 2 := fun ω ↦ (sq (G ω ℓ m)).symm
    simp_rw [hsq]
    rw [hvar m, mul_one, hb2, ha2]
    ring
  · have hprod : ∫ ω, G ω ℓ m * G ω ℓ n = (∫ ω, G ω ℓ m) * ∫ ω, G ω ℓ n :=
      (hindep hmn).integral_mul_eq_mul_integral
        (hmeas m).aestronglyMeasurable (hmeas n).aestronglyMeasurable
    rw [hprod, hmean m, zero_mul, mul_zero, add_zero, ha2]
    ring

/-- Complex local mean field $\zeta_\ell = \sum_{j=1}^N K_{\ell j} e^{i \phi_j}$ driving
oscillator $\ell$. -/
noncomputable def complexLocalMeanField {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (ϕ : Fin N → ℝ)
    (ℓ : Fin N) : ℂ :=
  ∑ j : Fin N, (K ℓ j : ℂ) * Complex.exp (Complex.I * (ϕ j : ℂ))

/-- Unfolding lemma for `complexLocalMeanField`. -/
theorem complexLocalMeanField_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (ϕ : Fin N → ℝ)
    (ℓ : Fin N) :
    complexLocalMeanField K ϕ ℓ =
      ∑ j : Fin N, (K ℓ j : ℂ) * Complex.exp (Complex.I * (ϕ j : ℂ)) := by
  unfold complexLocalMeanField
  rfl

private lemma im_ofReal_mul_exp_I_sub (a x y : ℝ) :
    ((a : ℂ) * Complex.exp (Complex.I * ((y - x : ℝ) : ℂ))).im = a * Real.sin (y - x) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  ring

/-- Identity rewriting pairwise sine coupling via the complex local mean field:
$$\mathrm{Im}\left(e^{-i \phi_\ell} \zeta_\ell\right) =
  \sum_{j=1}^N K_{\ell j} \sin(\phi_j - \phi_\ell).$$ -/
theorem im_exp_neg_mul_complexLocalMeanField {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (ϕ : Fin N → ℝ) (ℓ : Fin N) :
    (Complex.exp (-(Complex.I * (ϕ ℓ : ℂ))) * complexLocalMeanField K ϕ ℓ).im =
      ∑ j : Fin N, K ℓ j * Real.sin (ϕ j - ϕ ℓ) := by
  rw [complexLocalMeanField_def, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (-(Complex.I * (ϕ ℓ : ℂ))) *
        ((K ℓ j : ℂ) * Complex.exp (Complex.I * (ϕ j : ℂ))) =
      (K ℓ j : ℂ) * Complex.exp (Complex.I * ((ϕ j - ϕ ℓ : ℝ) : ℂ)) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hexp, im_ofReal_mul_exp_I_sub]

/-- Equivalence between the second-order ODE with $\gamma = 1$ and the complex local mean field
formulation $m \ddot{\theta}_\ell(t) + \dot{\theta}_\ell(t) =
\omega_\ell + \mathrm{Im}(e^{-i\theta_\ell(t)} \zeta_\ell(t))$. -/
theorem isInertialKuramotoSolution_unitDamping_iff_localMeanField {N : ℕ} (m : ℝ)
    (ω : Fin N → ℝ) (K : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ → Fin N → ℝ) :
    IsInertialKuramotoSolution m 1 ω K θ ↔
      ∀ (t : ℝ) (ℓ : Fin N),
        DifferentiableAt ℝ (fun s ↦ θ s ℓ) t ∧
        DifferentiableAt ℝ (deriv (fun s ↦ θ s ℓ)) t ∧
        m * deriv (deriv (fun s ↦ θ s ℓ)) t + deriv (fun s ↦ θ s ℓ) t =
          ω ℓ +
            (Complex.exp (-(Complex.I * (θ t ℓ : ℂ))) *
              complexLocalMeanField K (θ t) ℓ).im := by
  constructor
  · intro h t ℓ
    rcases h t ℓ with ⟨hd1, hd2, heq⟩
    refine ⟨hd1, hd2, ?_⟩
    rw [im_exp_neg_mul_complexLocalMeanField]
    linarith
  · intro h t ℓ
    rcases h t ℓ with ⟨hd1, hd2, heq⟩
    refine ⟨hd1, hd2, ?_⟩
    rw [im_exp_neg_mul_complexLocalMeanField] at heq
    linarith

/-- Decomposition of the local mean field for `randomCouplingMatrix K k G` in terms of the
canonical global Kuramoto mean field `Dynamics.kuramotoMeanField`. -/
theorem complexLocalMeanField_randomCoupling_eq {N : ℕ} (K k : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (ϕ : Fin N → ℝ) (ℓ : Fin N) :
    complexLocalMeanField (randomCouplingMatrix K k G) ϕ ℓ =
      (K : ℂ) * Dynamics.kuramotoMeanField N ϕ +
        ((k / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
          ∑ j : Fin N, (G ℓ j : ℂ) * Complex.exp (Complex.I * (ϕ j : ℂ)) := by
  rw [complexLocalMeanField_def, Dynamics.kuramotoMeanField_def]
  simp only [randomCouplingMatrix_apply, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [div_eq_mul_inv, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Invariance of the Kuramoto order parameter `Dynamics.kuramotoOrderParam` along a
co-rotating frame transformation $\theta_\ell(t) \mapsto \theta_\ell(t) + \Omega t$. -/
theorem kuramotoOrderParam_coRotating (N : ℕ) (θ : ℝ → Fin N → ℝ) (Ω t : ℝ) :
    Dynamics.kuramotoOrderParam N (fun ℓ ↦ θ t ℓ + Ω * t) =
      Dynamics.kuramotoOrderParam N (θ t) :=
  Dynamics.kuramotoOrderParam_add_const N (θ t) (Ω * t)

/-- Bound $0 \le r(\theta(t)) \le 1$ for the Kuramoto order parameter along any trajectory. -/
theorem kuramotoOrderParam_mem_Icc (N : ℕ) (ϕ : Fin N → ℝ) :
    Dynamics.kuramotoOrderParam N ϕ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Dynamics.kuramotoOrderParam_nonneg N ϕ, Dynamics.kuramotoOrderParam_le_one N ϕ⟩

private lemma re_mul_conj_eq_normSq (z : ℂ) :
    (z * starRingEnd ℂ z).re = Complex.normSq z := by
  simp [Complex.normSq_apply]

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasureSpace Ω]
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ ω, ∑ i ∈ s, f i ω = ∑ i ∈ s, ∫ ω, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) := by
      clear ha ih ha_int hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp only [Finset.sum_insert hb]
        exact (hs_int b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hs_int i (Finset.mem_insert_of_mem hi))
    rw [integral_add (f := f a) (g := fun ω ↦ ∑ i ∈ s, f i ω) ha_int hsum_int, ih hs_int]

/-- Second-moment $1 / N$ scaling of the Kuramoto order parameter in the incoherent state:
when $N > 0$ and the complex phase pointers $z_\ell = e^{i\theta_\ell}$ are pairwise independent
with zero mean $\mathbb{E}[e^{i\theta_\ell}] = 0$, the expected squared order parameter equals
$\mathbb{E}[r(\theta)^2] = 1 / N$. -/
theorem expectation_kuramotoOrderParam_sq_uncorrelated {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ} (hN : 0 < N)
    (θ : Ω → Fin N → ℝ)
    (hmeas : ∀ ℓ : Fin N, Measurable (fun ω ↦ Complex.exp (Complex.I * (θ ω ℓ : ℂ))))
    (hindep : Pairwise fun ℓ j ↦
      (fun ω ↦ Complex.exp (Complex.I * (θ ω ℓ : ℂ))) ⟂ᵢ[(volume : Measure Ω)]
      (fun ω ↦ Complex.exp (Complex.I * (θ ω j : ℂ))))
    (hmean : ∀ ℓ : Fin N, ∫ ω, Complex.exp (Complex.I * (θ ω ℓ : ℂ)) = 0) :
    ∫ ω, Dynamics.kuramotoOrderParam N (θ ω) ^ 2 = (N : ℝ)⁻¹ := by
  let z : Fin N → Ω → ℂ := fun ℓ ω ↦ Complex.exp (Complex.I * (θ ω ℓ : ℂ))
  have hsq : ∀ ω : Ω,
      Dynamics.kuramotoOrderParam N (θ ω) ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 *
          (∑ ℓ : Fin N, ∑ j : Fin N, (z ℓ ω * starRingEnd ℂ (z j ω)).re) := by
    intro ω
    rw [Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def, norm_mul, mul_pow]
    have hinv_norm : ‖((N : ℝ)⁻¹ : ℂ)‖ ^ 2 = ((N : ℝ)⁻¹) ^ 2 := by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hinv_norm, ← Complex.normSq_eq_norm_sq, ← re_mul_conj_eq_normSq,
      map_sum, Finset.sum_mul]
    congr 1
    simp only [Finset.mul_sum, Complex.re_sum, z]
  have hint_pair : ∀ ℓ j : Fin N,
      Integrable (fun ω ↦ (z ℓ ω * starRingEnd ℂ (z j ω)).re) := by
    intro ℓ j
    have hpairC : Integrable (fun ω ↦ z ℓ ω * starRingEnd ℂ (z j ω)) :=
      Integrable.of_bound
        ((hmeas ℓ).aestronglyMeasurable.mul
          (Complex.continuous_conj.measurable.comp (hmeas j)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω ↦ by
          simp [z, Complex.norm_exp_I_mul_ofReal])
    exact Complex.reCLM.integrable_comp hpairC
  have hint_sum :
      ∫ ω, ∑ ℓ : Fin N, ∑ j : Fin N, (z ℓ ω * starRingEnd ℂ (z j ω)).re =
        ∑ ℓ : Fin N, ∑ j : Fin N, ∫ ω, (z ℓ ω * starRingEnd ℂ (z j ω)).re := by
    rw [integral_finset_sum_real fun ℓ _ ↦ by
      classical
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (hint_pair ℓ j).add ih]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    exact integral_finset_sum_real fun j _ ↦ hint_pair ℓ j
  have hdiag : ∀ ℓ : Fin N, ∫ ω, (z ℓ ω * starRingEnd ℂ (z ℓ ω)).re = 1 := by
    intro ℓ
    have hone : ∀ ω : Ω, (z ℓ ω * starRingEnd ℂ (z ℓ ω)).re = 1 := by
      intro ω
      rw [re_mul_conj_eq_normSq, Complex.normSq_eq_norm_sq]
      simp [z, Complex.norm_exp_I_mul_ofReal]
    simp [hone]
  have hoff : ∀ ℓ j : Fin N, ℓ ≠ j → ∫ ω, (z ℓ ω * starRingEnd ℂ (z j ω)).re = 0 := by
    intro ℓ j hne
    have hconj_indep :
        (z ℓ) ⟂ᵢ[(volume : Measure Ω)] (fun ω ↦ starRingEnd ℂ (z j ω)) :=
      (hindep hne).comp measurable_id Complex.continuous_conj.measurable
    have hpairC : Integrable (fun ω ↦ z ℓ ω * starRingEnd ℂ (z j ω)) :=
      Integrable.of_bound
        ((hmeas ℓ).aestronglyMeasurable.mul
          (Complex.continuous_conj.measurable.comp (hmeas j)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω ↦ by
          simp [z, Complex.norm_exp_I_mul_ofReal])
    have hprod :
        ∫ ω, z ℓ ω * starRingEnd ℂ (z j ω) =
          (∫ ω, z ℓ ω) * ∫ ω, starRingEnd ℂ (z j ω) :=
      hconj_indep.integral_mul_eq_mul_integral
        (hmeas ℓ).aestronglyMeasurable
        (Complex.continuous_conj.measurable.comp (hmeas j)).aestronglyMeasurable
    have hre :
        ∫ ω, (z ℓ ω * starRingEnd ℂ (z j ω)).re =
          (∫ ω, z ℓ ω * starRingEnd ℂ (z j ω)).re :=
      integral_re hpairC
    rw [hre, hprod, hmean ℓ, zero_mul, Complex.zero_re]
  rw [integral_congr_ae (Filter.Eventually.of_forall hsq), integral_const_mul, hint_sum]
  have hdouble :
      ∑ ℓ : Fin N, ∑ j : Fin N, ∫ ω, (z ℓ ω * starRingEnd ℂ (z j ω)).re = (N : ℝ) := by
    have hinner : ∀ ℓ : Fin N,
        ∑ j : Fin N, ∫ ω, (z ℓ ω * starRingEnd ℂ (z j ω)).re = 1 := by
      intro ℓ
      rw [Finset.sum_eq_single ℓ]
      · exact hdiag ℓ
      · intro j _ hne; exact hoff ℓ j hne.symm
      · intro hmem; exact False.elim (hmem (Finset.mem_univ ℓ))
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hdouble]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp [hNne]

end Model

section TimeRescaling

private lemma deriv_comp_div_const (f : ℝ → ℝ) (τ t : ℝ)
    (hf : DifferentiableAt ℝ f (t / τ)) :
    deriv (fun s ↦ f (s / τ)) t = τ⁻¹ * deriv f (t / τ) := by
  have hlin : HasDerivAt (fun s ↦ s / τ) τ⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const τ⁻¹
  have hcomp : HasDerivAt (fun s ↦ f (s / τ)) (deriv f (t / τ) * τ⁻¹) t :=
    hf.hasDerivAt.comp t hlin
  rw [hcomp.deriv, mul_comm]

private lemma deriv_deriv_comp_div_const (f : ℝ → ℝ) (τ t : ℝ)
    (hf : ∀ u, DifferentiableAt ℝ f u) (hf' : DifferentiableAt ℝ (deriv f) (t / τ)) :
    deriv (deriv (fun s ↦ f (s / τ))) t = (τ⁻¹) ^ 2 * deriv (deriv f) (t / τ) := by
  have hfn : deriv (fun s ↦ f (s / τ)) = fun s ↦ τ⁻¹ * deriv f (s / τ) := by
    ext s
    exact deriv_comp_div_const f τ s (hf (s / τ))
  rw [hfn]
  have hlin : HasDerivAt (fun s ↦ s / τ) τ⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const τ⁻¹
  have hcomp : HasDerivAt (fun s ↦ τ⁻¹ * deriv f (s / τ))
      (τ⁻¹ * (deriv (deriv f) (t / τ) * τ⁻¹)) t := by
    simpa [Function.comp_def] using (hf'.hasDerivAt.comp t hlin).const_mul τ⁻¹
  rw [hcomp.deriv]
  ring

/-- Exact time-rescaling equivalence (Appendix A, `app:rescaling`): for $K = 0$, $\gamma \ne 0$,
and $k \ne 0$, setting $\tau = \gamma / k$, $\bar{m} = m k / \gamma^2$,
$\bar{\omega}_\ell = (\gamma / k)\omega_\ell$, and $\bar{\theta}_\ell(\bar{t}) =
\theta_\ell(\tau \bar{t})$, the trajectory $\theta$ solves the inertial Kuramoto system with
parameters $(m, \gamma, \omega, k)$ if and only if $\bar{\theta}$ solves the dimensionless
unit-damping, unit-coupling system with parameters $(\bar{m}, 1, \bar{\omega}, 1)$. -/
theorem isInertialKuramotoSolution_timeRescale_iff {N : ℕ} {m γ k : ℝ}
    (hγ : γ ≠ 0) (hk : k ≠ 0) (ω : Fin N → ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (θBar : ℝ → Fin N → ℝ) :
    let τ : ℝ := γ / k
    let mBar : ℝ := m * k / γ ^ 2
    let ωBar : Fin N → ℝ := fun ℓ ↦ τ * ω ℓ
    IsInertialKuramotoSolution m γ ω (randomCouplingMatrix 0 k G)
        (fun t ℓ ↦ θBar (t / τ) ℓ) ↔
      IsInertialKuramotoSolution mBar 1 ωBar (randomCouplingMatrix 0 1 G) θBar := by
  dsimp only
  set τ : ℝ := γ / k
  have hτ : τ ≠ 0 := div_ne_zero hγ hk
  constructor
  · intro h
    have hd1Bar : ∀ (u : ℝ) (ℓ : Fin N), DifferentiableAt ℝ (fun s ↦ θBar s ℓ) u := by
      intro u ℓ
      have h1 := (h (u * τ) ℓ).1
      have hlin : HasDerivAt (fun s ↦ s * τ) τ u := by
        simpa using (hasDerivAt_id u).mul_const τ
      have hcomp : DifferentiableAt ℝ (fun s ↦ θBar ((s * τ) / τ) ℓ) u := by
        simpa [Function.comp_def] using h1.comp u hlin.differentiableAt
      have heqfn : (fun s ↦ θBar s ℓ) = fun s ↦ θBar ((s * τ) / τ) ℓ := by
        ext s; simp [mul_div_cancel_right₀ s hτ]
      rw [heqfn]
      exact hcomp
    intro u ℓ
    have htu : (u * τ) / τ = u := mul_div_cancel_right₀ u hτ
    rcases h (u * τ) ℓ with ⟨_, hd2, heq⟩
    have hd2Bar : DifferentiableAt ℝ (deriv (fun s ↦ θBar s ℓ)) u := by
      have hfn : deriv (fun s ↦ θBar s ℓ) =
          fun s ↦ τ * deriv (fun r ↦ θBar (r / τ) ℓ) (s * τ) := by
        ext s
        rw [deriv_comp_div_const (fun r ↦ θBar r ℓ) τ (s * τ) (hd1Bar _ ℓ),
          mul_div_cancel_right₀ s hτ]
        field_simp [hτ]
      rw [hfn]
      have hlin : HasDerivAt (fun s ↦ s * τ) τ u := by
        simpa using (hasDerivAt_id u).mul_const τ
      simpa [Function.comp_def] using (hd2.comp u hlin.differentiableAt).const_mul τ
    refine ⟨hd1Bar u ℓ, hd2Bar, ?_⟩
    rw [deriv_comp_div_const (fun r ↦ θBar r ℓ) τ (u * τ) (hd1Bar _ ℓ),
      deriv_deriv_comp_div_const (fun r ↦ θBar r ℓ) τ (u * τ) (fun s ↦ hd1Bar s ℓ)
        (by rw [htu]; exact hd2Bar)] at heq
    simp_rw [htu] at heq
    simp only [randomCouplingMatrix_apply, zero_div, zero_add, one_mul, τ] at heq ⊢
    have hdiv := congrArg (fun x ↦ x / k) heq
    have hsum_div :
        (∑ j : Fin N, k * G ℓ j / Real.sqrt (N : ℝ) * Real.sin (θBar u j - θBar u ℓ)) / k =
          ∑ j : Fin N, G ℓ j / Real.sqrt (N : ℝ) * Real.sin (θBar u j - θBar u ℓ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hk]
    rw [add_div, hsum_div] at hdiv
    have hlhs :
        (m * ((γ / k)⁻¹ ^ 2 * deriv (deriv (fun s ↦ θBar s ℓ)) u)) / k =
          m * k / γ ^ 2 * deriv (deriv (fun s ↦ θBar s ℓ)) u := by
      field_simp [hk, hγ]
    have hrhs1 :
        (γ * (ω ℓ - (γ / k)⁻¹ * deriv (fun s ↦ θBar s ℓ) u)) / k =
          γ / k * ω ℓ - deriv (fun s ↦ θBar s ℓ) u := by
      field_simp [hk, hγ]
    rw [hlhs, hrhs1] at hdiv
    exact hdiv
  · intro h t ℓ
    rcases h (t / τ) ℓ with ⟨hd1Bar, hd2Bar, heq⟩
    have hd1 : DifferentiableAt ℝ (fun s ↦ θBar (s / τ) ℓ) t := by
      have hlin : HasDerivAt (fun s ↦ s / τ) τ⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const τ⁻¹
      exact hd1Bar.comp t hlin.differentiableAt
    have hd2 : DifferentiableAt ℝ (deriv (fun s ↦ θBar (s / τ) ℓ)) t := by
      have hfn : deriv (fun s ↦ θBar (s / τ) ℓ) =
          fun s ↦ τ⁻¹ * deriv (fun r ↦ θBar r ℓ) (s / τ) := by
        ext s
        exact deriv_comp_div_const (fun r ↦ θBar r ℓ) τ s (h (s / τ) ℓ).1
      rw [hfn]
      have hlin : HasDerivAt (fun s ↦ s / τ) τ⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const τ⁻¹
      simpa [Function.comp_def] using (hd2Bar.comp t hlin.differentiableAt).const_mul τ⁻¹
    refine ⟨hd1, hd2, ?_⟩
    rw [deriv_comp_div_const (fun r ↦ θBar r ℓ) τ t hd1Bar,
      deriv_deriv_comp_div_const (fun r ↦ θBar r ℓ) τ t (fun s ↦ (h s ℓ).1) hd2Bar]
    simp only [randomCouplingMatrix_apply, zero_div, zero_add, one_mul, τ] at heq ⊢
    have hmul := congrArg (fun x ↦ k * x) heq
    rw [mul_add, Finset.mul_sum] at hmul
    have hlhs :
        m * ((γ / k)⁻¹ ^ 2 * deriv (deriv (fun s ↦ θBar s ℓ)) (t / (γ / k))) =
          k * (m * k / γ ^ 2 * deriv (deriv (fun s ↦ θBar s ℓ)) (t / (γ / k))) := by
      field_simp [hk, hγ]
    have hrhs1 :
        γ * (ω ℓ - (γ / k)⁻¹ * deriv (fun s ↦ θBar s ℓ) (t / (γ / k))) =
          k * (γ / k * ω ℓ - deriv (fun s ↦ θBar s ℓ) (t / (γ / k))) := by
      field_simp [hk, hγ]
    have hrhs2 :
        ∑ j : Fin N, k * G ℓ j / Real.sqrt (N : ℝ) *
          Real.sin (θBar (t / (γ / k)) j - θBar (t / (γ / k)) ℓ) =
        ∑ j : Fin N, k * (G ℓ j / Real.sqrt (N : ℝ) *
          Real.sin (θBar (t / (γ / k)) j - θBar (t / (γ / k)) ℓ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs, hrhs1, hrhs2]
    exact hmul

/-- Exact frequency-disorder rescaling law (Appendix A, `app:rescaling`, Eq. (A5)):
under the time rescaling $\bar{t} = t / (\gamma / k)$ of
`isInertialKuramotoSolution_timeRescale_iff`, the dimensionless natural frequencies are
$\bar{\omega}_\ell = (\gamma / k) \omega_\ell$. Hence when $\omega_\ell = \sigma_\omega g_\ell$ with
$\bar{\sigma}_\omega = (\gamma / k) \sigma_\omega$, recovering the dimensional disorder strength
gives $\sigma_\omega = (k / \gamma) \bar{\sigma}_\omega$ (not $(\gamma / k) \bar{\sigma}_\omega$)
and the dimensional frequency covariance satisfies `expectation_scaledFrequency_mul`. -/
theorem frequencyDisorder_rescale {Ω : Type*} [MeasureSpace Ω]
    {N : ℕ} {g : Ω → Fin N → ℝ}
    (hmeas : ∀ ℓ, Measurable (fun ω ↦ g ω ℓ))
    (hindep : Pairwise fun ℓ j ↦
      (fun ω ↦ g ω ℓ) ⟂ᵢ[(volume : Measure Ω)] (fun ω ↦ g ω j))
    (hmean : ∀ ℓ, ∫ ω, g ω ℓ = 0)
    (hvar : ∀ ℓ, ∫ ω, g ω ℓ ^ 2 = 1)
    {γ k σ σBar : ℝ} (hγ : γ ≠ 0) (hk : k ≠ 0)
    (hσBar : σBar = (γ / k) * σ) (ℓ m : Fin N) :
    σ = (k / γ) * σBar ∧
      ∫ ω, (((k / γ) * σBar) * g ω ℓ) * (((k / γ) * σBar) * g ω m) =
        if ℓ = m then ((k / γ) * σBar) ^ 2 else 0 := by
  have hσ : σ = (k / γ) * σBar := by
    rw [hσBar]
    field_simp [hγ, hk]
  exact ⟨hσ, expectation_scaledFrequency_mul ((k / γ) * σBar) g hmeas hindep hmean hvar ℓ m⟩

/-- Concrete witness ($\gamma = 2$, $k = 1$, $\bar{\sigma}_\omega = 1$, $N = 2$) showing that the
prefactor $\gamma / k$ written in Appendix A (Eq. (A5), line 390) fails to match the rescaled
frequency $(\gamma / k) \omega_\ell = \bar{\sigma}_\omega g_\ell$ in
`isInertialKuramotoSolution_timeRescale_iff`, whereas
$\sigma_\omega = (k / \gamma) \bar{\sigma}_\omega$ recovers `IsInertialKuramotoSolution`. -/
theorem frequencyDisorder_rescaling_counterexample :
    ∃ (θBar : ℝ → Fin 2 → ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ),
      let g : Fin 2 → ℝ := fun ℓ ↦ if ℓ = 0 then 0 else 1
      let σWrong : ℝ := (2 / 1 : ℝ) * 1
      let σRight : ℝ := (1 / 2 : ℝ) * 1
      IsInertialKuramotoSolution 1 2 (fun ℓ ↦ σRight * g ℓ)
        (randomCouplingMatrix 0 1 G) (fun t ℓ ↦ θBar (t / (2 / 1 : ℝ)) ℓ) ∧
      ¬ IsInertialKuramotoSolution 1 2 (fun ℓ ↦ σWrong * g ℓ)
        (randomCouplingMatrix 0 1 G) (fun t ℓ ↦ θBar (t / (2 / 1 : ℝ)) ℓ) := by
  let θBar : ℝ → Fin 2 → ℝ := fun u ℓ ↦ if ℓ = 0 then 0 else u
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 0
  refine ⟨θBar, G, ?_, ?_⟩
  · dsimp only
    refine (isInertialKuramotoSolution_timeRescale_iff
      (by norm_num) (by norm_num) _ G θBar).mpr ?_
    intro u ℓ
    fin_cases ℓ <;> dsimp only
    · have h0fn : (fun s : ℝ ↦ θBar s ⟨0, by omega⟩) = fun _ ↦ 0 := by
        ext s; simp [θBar]
      refine ⟨?_, ?_, ?_⟩
      · rw [h0fn]; exact differentiableAt_const (0 : ℝ)
      · rw [h0fn]; simp
      · rw [h0fn]; simp [G, θBar]
    · have h1fn : (fun s : ℝ ↦ θBar s ⟨1, by omega⟩) = id := by
        ext s; simp [θBar]
      have hd1 : ∀ s : ℝ, DifferentiableAt ℝ (fun r : ℝ ↦ θBar r ⟨1, by omega⟩) s := by
        intro s; rw [h1fn]; exact differentiableAt_id
      have hderiv1 : deriv (fun s : ℝ ↦ θBar s ⟨1, by omega⟩) = fun _ ↦ (1 : ℝ) := by
        ext s; rw [h1fn]; simp
      refine ⟨hd1 u, ?_, ?_⟩
      · rw [hderiv1]; exact differentiableAt_const _
      · rw [hderiv1]; simp [G, θBar]
  · dsimp only
    intro h
    have h0 := ((isInertialKuramotoSolution_timeRescale_iff
      (by norm_num) (by norm_num) _ G θBar).mp h 0 1).2.2
    have h1fn : (fun s : ℝ ↦ θBar s 1) = id := by
      ext s; simp [θBar]
    rw [h1fn] at h0
    simp [G, θBar] at h0
    norm_num at h0

/-- Counterexample demonstrating that the Section 2.1 (line 74) rescaling choice $\tau = k / \gamma$
and division by $\gamma$ fails to reduce both friction and coupling heterogeneity to $1$ whenever
$\gamma \ne k$ (specifically for $\gamma = 2$, $k = 1$, $m = 1$, $N = 2$): the dimensionless damping
becomes $\gamma / k = 2 \ne 1$ and the coupling becomes $k / \gamma = 1/2 \ne 1$. -/
theorem section21_rescaling_counterexample :
    ∃ (θBar : ℝ → Fin 2 → ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ),
      IsInertialKuramotoSolution 1 2 (fun ℓ ↦ if ℓ = 0 then 0 else 2)
        (randomCouplingMatrix 0 1 G) (fun t ℓ ↦ θBar (t / (1 / 2 : ℝ)) ℓ) ∧
      ¬ IsInertialKuramotoSolution (1 * 1 / 2 ^ 2) 1 (fun ℓ ↦ if ℓ = 0 then 0 else 2)
        (randomCouplingMatrix 0 1 G) θBar := by
  let θBar : ℝ → Fin 2 → ℝ := fun u ℓ ↦ if ℓ = 0 then 0 else u
  let ω : Fin 2 → ℝ := fun ℓ ↦ if ℓ = 0 then 0 else 2
  refine ⟨θBar, Matrix.of fun _ _ ↦ 0, ?_, ?_⟩
  · intro t ℓ
    fin_cases ℓ <;> dsimp only
    · have h0fn : (fun s : ℝ ↦ θBar (s / (1 / 2 : ℝ)) ⟨0, by omega⟩) = fun _ ↦ 0 := by
        ext s; simp [θBar]
      refine ⟨?_, ?_, ?_⟩
      · rw [h0fn]; exact differentiableAt_const (0 : ℝ)
      · rw [h0fn]; simp
      · rw [h0fn]
        simp [randomCouplingMatrix_apply, θBar]
    · have h1fn : (fun s : ℝ ↦ θBar (s / (1 / 2 : ℝ)) ⟨1, by omega⟩) = fun s ↦ 2 * s := by
        ext s; simp [θBar]; ring
      have hd1 : ∀ s : ℝ,
          DifferentiableAt ℝ (fun r : ℝ ↦ θBar (r / (1 / 2 : ℝ)) ⟨1, by omega⟩) s := by
        intro s; rw [h1fn]; exact differentiableAt_id.const_mul 2
      have hderiv1 : deriv (fun s : ℝ ↦ θBar (s / (1 / 2 : ℝ)) ⟨1, by omega⟩) = fun _ ↦ 2 := by
        ext s; rw [h1fn]; simp
      refine ⟨hd1 t, ?_, ?_⟩
      · rw [hderiv1]; exact differentiableAt_const (2 : ℝ)
      · rw [hderiv1]
        simp [randomCouplingMatrix_apply, θBar]
  · intro h
    have h0 := (h 0 1).2.2
    have h1fn : (fun s : ℝ ↦ θBar s 1) = id := by
      ext s; simp [θBar]
    rw [h1fn] at h0
    simp [randomCouplingMatrix_apply, θBar] at h0
    norm_num at h0

end TimeRescaling

section NonVacuity

/-- Nontrivial coupled witness for `IsInertialKuramotoSolution` with nonzero coupling ($K \ne 0$,
$k \ne 0$), nonzero inertia $m = 1$, nonzero damping $\gamma = 2$, and distinct oscillator phases
($\theta_0(t) = t/2$, $\theta_1(t) = t/2 + \pi$) satisfying the full second-order coupled system. -/
theorem exists_nontrivial_inertialKuramotoSolution :
    ∃ (m γ K k : ℝ) (ω : Fin 2 → ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ → Fin 2 → ℝ),
      m ≠ 0 ∧ γ ≠ 0 ∧ K ≠ 0 ∧ k ≠ 0 ∧ (∀ t : ℝ, θ t 0 ≠ θ t 1) ∧
      IsInertialKuramotoSolution m γ ω (randomCouplingMatrix K k G) θ := by
  let θ : ℝ → Fin 2 → ℝ := fun t ℓ ↦ if ℓ = 0 then t / 2 else t / 2 + Real.pi
  let ω : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  refine ⟨1, 2, 1, 1, ω, G, θ, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro t h
    simp only [θ, Fin.isValue, ite_true, Fin.reduceEq, ite_false] at h
    linarith [Real.pi_pos]
  · intro t ℓ
    fin_cases ℓ <;> dsimp
    · have hfn : (fun s : ℝ ↦ θ s 0) = fun s ↦ s / 2 := by
        ext s; simp [θ]
      have hd1 : ∀ s : ℝ, DifferentiableAt ℝ (fun r ↦ θ r 0) s := by
        intro s; rw [hfn]; exact differentiableAt_id.div_const 2
      have hderiv : deriv (fun r ↦ θ r 0) = fun _ ↦ (1 / 2 : ℝ) := by
        ext s; rw [hfn]
        simp [div_eq_mul_inv]
      refine ⟨hd1 t, ?_, ?_⟩
      · rw [hderiv]; exact differentiableAt_const _
      · rw [hderiv]
        have hsin0 : Real.sin (θ t 0 - θ t 0) = 0 := by simp
        have hsin1 : Real.sin (θ t 1 - θ t 0) = 0 := by
          have : θ t 1 - θ t 0 = Real.pi := by simp [θ]
          rw [this, Real.sin_pi]
        rw [Fin.sum_univ_two, hsin0, hsin1]
        simp only [mul_zero, add_zero, deriv_const]
        norm_num [ω]
    · have hfn : (fun s : ℝ ↦ θ s 1) = fun s ↦ s / 2 + Real.pi := by
        ext s; simp [θ]
      have hd1 : ∀ s : ℝ, DifferentiableAt ℝ (fun r ↦ θ r 1) s := by
        intro s; rw [hfn]; exact (differentiableAt_id.div_const 2).add_const Real.pi
      have hderiv : deriv (fun r ↦ θ r 1) = fun _ ↦ (1 / 2 : ℝ) := by
        ext s; rw [hfn]
        simp [div_eq_mul_inv]
      refine ⟨hd1 t, ?_, ?_⟩
      · rw [hderiv]; exact differentiableAt_const _
      · rw [hderiv]
        have hsin0 : Real.sin (θ t 0 - θ t 1) = 0 := by
          have : θ t 0 - θ t 1 = -Real.pi := by simp [θ]
          rw [this, Real.sin_neg, Real.sin_pi, neg_zero]
        have hsin1 : Real.sin (θ t 1 - θ t 1) = 0 := by simp
        rw [Fin.sum_univ_two, hsin0, hsin1]
        simp only [mul_zero, add_zero, deriv_const]
        norm_num [ω]

/-- Nontrivial finite-product probability space (`Fin 2 → Bool` with fair Bernoulli product
measure) simultaneously satisfying the independence, zero-mean, and unit-variance hypotheses of
`expectation_scaledFrequency_mul` and `expectation_randomCouplingMatrix_mul`. -/
theorem exists_nontrivial_disorder_probability_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (g : Ω → Fin 2 → ℝ),
      Nontrivial Ω ∧
      (∀ ℓ : Fin 2, Measurable (fun ω ↦ g ω ℓ)) ∧
      (∀ ℓ : Fin 2, Integrable (fun ω ↦ g ω ℓ) μ) ∧
      (∀ ℓ : Fin 2, Integrable (fun ω ↦ g ω ℓ ^ 2) μ) ∧
      (Pairwise fun ℓ j ↦ (fun ω ↦ g ω ℓ) ⟂ᵢ[μ] (fun ω ↦ g ω j)) ∧
      (∀ ℓ : Fin 2, ∫ ω, g ω ℓ ∂μ = 0) ∧
      (∀ ℓ : Fin 2, ∫ ω, g ω ℓ ^ 2 ∂μ = 1) := by
  let μ₀ : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac false + Measure.dirac true)
  have hprob₀ : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ μ₀)
  have hprob : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let g : (Fin 2 → Bool) → Fin 2 → ℝ := fun ω ℓ ↦ sgn (ω ℓ)
  have hmeas_sgn : Measurable sgn := measurable_of_finite sgn
  have hint_sgn : Integrable sgn μ₀ := .of_finite
  have hint_sq_sgn : Integrable (fun b : Bool ↦ sgn b ^ 2) μ₀ := .of_finite
  have hmean_sgn : ∫ b : Bool, sgn b ∂μ₀ = 0 := by
    simp only [μ₀, integral_smul_measure,
      integral_add_measure (Integrable.of_finite : Integrable sgn (Measure.dirac false))
        (Integrable.of_finite : Integrable sgn (Measure.dirac true)),
      integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, sgn,
      Bool.false_eq_true, ↓reduceIte]
    norm_num
  have hvar_sgn : ∫ b : Bool, sgn b ^ 2 ∂μ₀ = 1 := by
    have h1 : (fun b : Bool ↦ sgn b ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext b; cases b <;> norm_num [sgn]
    rw [h1, integral_const, smul_eq_mul, mul_one, measureReal_def, hprob₀.measure_univ]
    simp
  have hindep_coord : iIndepFun (fun ℓ (ω : Fin 2 → Bool) ↦ sgn (ω ℓ)) μ :=
    iIndepFun_pi (X := fun _ ↦ sgn) (fun _ ↦ hmeas_sgn.aemeasurable)
  have hmp : ∀ ℓ : Fin 2, MeasurePreserving (fun ω : Fin 2 → Bool ↦ ω ℓ) μ μ₀ :=
    fun ℓ ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) ℓ
  refine ⟨Fin 2 → Bool, inferInstance, μ, hprob, g, inferInstance,
    fun ℓ ↦ hmeas_sgn.comp (measurable_pi_apply ℓ),
    fun ℓ ↦ (hmp ℓ).integrable_comp_of_integrable hint_sgn,
    fun ℓ ↦ (hmp ℓ).integrable_comp_of_integrable hint_sq_sgn,
    fun ℓ j hne ↦ hindep_coord.indepFun hne,
    fun ℓ ↦ ?_,
    fun ℓ ↦ ?_⟩
  · have heq : ∫ ω : Fin 2 → Bool, g ω ℓ ∂μ = ∫ b : Bool, sgn b ∂(μ.map fun ω ↦ ω ℓ) :=
      (integral_map (φ := fun ω : Fin 2 → Bool ↦ ω ℓ) (f := sgn)
        (measurable_pi_apply ℓ).aemeasurable hmeas_sgn.aestronglyMeasurable).symm
    rw [heq, (hmp ℓ).map_eq, hmean_sgn]
  · have heq : ∫ ω : Fin 2 → Bool, g ω ℓ ^ 2 ∂μ =
        ∫ b : Bool, (sgn b ^ 2) ∂(μ.map fun ω ↦ ω ℓ) :=
      (integral_map (φ := fun ω : Fin 2 → Bool ↦ ω ℓ) (f := fun b : Bool ↦ sgn b ^ 2)
        (measurable_pi_apply ℓ).aemeasurable
        (hmeas_sgn.pow_const 2).aestronglyMeasurable).symm
    rw [heq, (hmp ℓ).map_eq, hvar_sgn]

end NonVacuity

end Papers.arxiv_2503_08572
