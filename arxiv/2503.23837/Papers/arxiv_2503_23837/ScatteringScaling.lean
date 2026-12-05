module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2503_23837.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comb Schrödinger Solutions and Spatial Coordinate Rescaling

Formalization of the stationary Schrödinger equation with $\delta'_\theta$-comb point
interactions and the spatial rescaling $x \mapsto h x$, $k \mapsto k / h$ reducing arbitrary
lattice spacing $h > 0$ to unit spacing $h = 1$ (`arXiv:2503.23837`, Section 2,
`main.tex:224-262`), under standard Lean axioms.

## Main declarations

- `IsCombSchrodingerSolution`, `isCombSchrodingerSolution_iff`,
  `IsCombSchrodingerSolution.eq_on_Ioo`: piecewise-$C^2$ Schrödinger equation
  $\psi'' + k^2 \psi = 0$ on $\mathbb{R} \setminus X_h$ with $\delta'_\theta$ interface jumps.
- `rescaleWavefunction`, `deriv_rescaleWavefunction`, `deriv_deriv_rescaleWavefunction`:
  coordinate rescaling $(\mathcal{S}_h \psi)(y) = \psi(h y)$ and its derivatives.
- `inDeltaPrimeCombDomain_rescale_iff`, `isCombSchrodingerSolution_rescale_iff`,
  `hasLeftScatteringAsymptotics_rescale_iff`: equivalence between lattice spacing $h > 0$ at
  wavenumber $k$ and unit spacing $1$ at wavenumber $h k$.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:setting}`,
  eqs. `(2.1)`–`(2.6)`, `(2.8)`–`(2.10)`, lines 224–262).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter Topology

/-! ### Piecewise-$C^2$ Schrödinger equation on $\mathbb{R} \setminus X_h$ -/

/-- Stationary Schrödinger equation $\psi''(x) + k^2 \psi(x) = 0$ on $\mathbb{R} \setminus X_h$
with $\delta'_\theta$ interface conditions at every site $x = j h \in X_h = \{0, h, \dots, (n-1)h\}$
(`main.tex`, eqs. `(2.1)`–`(2.5)`, `(2.8)`–`(2.9)`). -/
def IsCombSchrodingerSolution (θ h k : ℝ) (n : ℕ) (ψ : ℝ → ℂ) : Prop :=
  InDeltaPrimeCombDomain θ h n ψ (deriv ψ) ∧
  ∀ x : ℝ, (∀ j : ℕ, j < n → x ≠ (j : ℝ) * h) →
    DifferentiableAt ℝ ψ x ∧
    DifferentiableAt ℝ (deriv ψ) x ∧
    deriv (deriv ψ) x + ((k : ℂ) ^ 2) * ψ x = 0

theorem isCombSchrodingerSolution_iff (θ h k : ℝ) (n : ℕ) (ψ : ℝ → ℂ) :
    IsCombSchrodingerSolution θ h k n ψ ↔
      InDeltaPrimeCombDomain θ h n ψ (deriv ψ) ∧
      ∀ x : ℝ, (∀ j : ℕ, j < n → x ≠ (j : ℝ) * h) →
        DifferentiableAt ℝ ψ x ∧
        DifferentiableAt ℝ (deriv ψ) x ∧
        deriv (deriv ψ) x + ((k : ℂ) ^ 2) * ψ x = 0 :=
  Iff.rfl

theorem IsCombSchrodingerSolution.eq_on_Ioo
    {θ h k : ℝ} {n : ℕ} {ψ : ℝ → ℂ} (hsol : IsCombSchrodingerSolution θ h k n ψ)
    {a b : ℝ} (hdisj : ∀ j : ℕ, j < n → (j : ℝ) * h ∉ Set.Ioo a b)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    DifferentiableAt ℝ ψ x ∧
      DifferentiableAt ℝ (deriv ψ) x ∧
      deriv (deriv ψ) x + ((k : ℂ) ^ 2) * ψ x = 0 := by
  refine hsol.2 x fun j hj hxj => hdisj j hj ?_
  rwa [← hxj]

/-! ### Coordinate rescaling $x \mapsto h x$, $k \mapsto k / h$ (`main.tex:256-262`) -/

/-- Spatial coordinate rescaling $(\mathcal{S}_h \psi)(y) = \psi(h y)$ reducing arbitrary lattice
spacing $h > 0$ to unit spacing (`main.tex:256-262`). -/
def rescaleWavefunction (h : ℝ) (ψ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ψ (h * y)

theorem rescaleWavefunction_def (h : ℝ) (ψ : ℝ → ℂ) :
    rescaleWavefunction h ψ = fun y => ψ (h * y) := by
  unfold rescaleWavefunction; rfl

@[simp]
theorem rescaleWavefunction_apply (h : ℝ) (ψ : ℝ → ℂ) (y : ℝ) :
    rescaleWavefunction h ψ y = ψ (h * y) := by
  unfold rescaleWavefunction; rfl

private lemma hasDerivAt_mul_const_left (h y : ℝ) :
    HasDerivAt (fun t : ℝ => h * t) h y := by
  simpa using (hasDerivAt_id y).const_mul h

private lemma differentiableAt_rescale_iff
    {h : ℝ} (hh : h ≠ 0) (ψ : ℝ → ℂ) (y : ℝ) :
    DifferentiableAt ℝ (rescaleWavefunction h ψ) y ↔ DifferentiableAt ℝ ψ (h * y) := by
  constructor
  · intro hdiff
    have hinv : DifferentiableAt ℝ (fun t : ℝ => h⁻¹ * t) (h * y) :=
      (differentiableAt_id).const_mul h⁻¹
    have hmul : h⁻¹ * (h * y) = y := by rw [← mul_assoc, inv_mul_cancel₀ hh, one_mul]
    have hdiff' : DifferentiableAt ℝ (rescaleWavefunction h ψ) (h⁻¹ * (h * y)) := by
      rwa [hmul]
    have hcomp := hdiff'.comp (h * y) hinv
    have heq : (rescaleWavefunction h ψ ∘ fun t : ℝ => h⁻¹ * t) = ψ := by
      ext t
      simp [rescaleWavefunction, ← mul_assoc, mul_inv_cancel₀ hh]
    rwa [heq] at hcomp
  · intro hdiff
    exact hdiff.comp y ((differentiableAt_id).const_mul h)

theorem deriv_rescaleWavefunction
    {h : ℝ} (hh : h ≠ 0) (ψ : ℝ → ℂ) (y : ℝ) :
    deriv (rescaleWavefunction h ψ) y = (h : ℂ) * deriv ψ (h * y) := by
  by_cases hdiff : DifferentiableAt ℝ ψ (h * y)
  · have hd : HasDerivAt (rescaleWavefunction h ψ) ((h : ℂ) * deriv ψ (h * y)) y := by
      have hc := hdiff.hasDerivAt.scomp y (hasDerivAt_mul_const_left h y)
      rw [Complex.real_smul] at hc
      exact hc
    exact hd.deriv
  · have hndiff : ¬ DifferentiableAt ℝ (rescaleWavefunction h ψ) y := by
      rwa [differentiableAt_rescale_iff hh]
    rw [deriv_zero_of_not_differentiableAt hndiff, deriv_zero_of_not_differentiableAt hdiff,
      mul_zero]

private lemma deriv_rescaleWavefunction_eq
    {h : ℝ} (hh : h ≠ 0) (ψ : ℝ → ℂ) :
    deriv (rescaleWavefunction h ψ) = fun y => (h : ℂ) * deriv ψ (h * y) :=
  funext (deriv_rescaleWavefunction hh ψ)

private lemma differentiableAt_deriv_rescale_iff
    {h : ℝ} (hh : h ≠ 0) (ψ : ℝ → ℂ) (y : ℝ) :
    DifferentiableAt ℝ (deriv (rescaleWavefunction h ψ)) y ↔
      DifferentiableAt ℝ (deriv ψ) (h * y) := by
  rw [deriv_rescaleWavefunction_eq hh]
  have hC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  constructor
  · intro hdiff
    have h1 : DifferentiableAt ℝ (fun t : ℝ => (h : ℂ)⁻¹ * ((h : ℂ) * deriv ψ (h * t))) y :=
      hdiff.const_mul (h : ℂ)⁻¹
    have h2 : (fun t : ℝ => (h : ℂ)⁻¹ * ((h : ℂ) * deriv ψ (h * t))) =
        rescaleWavefunction h (deriv ψ) := by
      ext t
      simp [rescaleWavefunction, ← mul_assoc, inv_mul_cancel₀ hC]
    rw [h2] at h1
    exact (differentiableAt_rescale_iff hh (deriv ψ) y).mp h1
  · intro hdiff
    exact ((differentiableAt_rescale_iff hh (deriv ψ) y).mpr hdiff).const_mul (h : ℂ)

theorem deriv_deriv_rescaleWavefunction
    {h : ℝ} (hh : h ≠ 0) (ψ : ℝ → ℂ) (y : ℝ) :
    deriv (deriv (rescaleWavefunction h ψ)) y =
      ((h : ℂ) ^ 2) * deriv (deriv ψ) (h * y) := by
  rw [deriv_rescaleWavefunction_eq hh, deriv_const_mul_field,
    ← rescaleWavefunction_def, deriv_rescaleWavefunction hh]
  ring

private lemma tendsto_mul_left_nhdsWithin_Iio {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Tendsto (fun y : ℝ => h * y) (nhdsWithin a (Set.Iio a))
      (nhdsWithin (h * a) (Set.Iio (h * a))) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact mul_lt_mul_of_pos_left hy hh

private lemma tendsto_mul_left_nhdsWithin_Ioi {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Tendsto (fun y : ℝ => h * y) (nhdsWithin a (Set.Ioi a))
      (nhdsWithin (h * a) (Set.Ioi (h * a))) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact mul_lt_mul_of_pos_left hy hh

private lemma hasDeltaPrimeInterface_rescale_iff
    {θ h : ℝ} (hh : 0 < h) (ψ : ℝ → ℂ) (a : ℝ) :
    HasDeltaPrimeInterface θ ψ (deriv ψ) (h * a) ↔
      HasDeltaPrimeInterface θ (rescaleWavefunction h ψ)
        (deriv (rescaleWavefunction h ψ)) a := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0
  have hinv_pos : 0 < h⁻¹ := inv_pos.mpr hh
  simp only [hasDeltaPrimeInterface_iff]
  constructor
  · rintro ⟨ψL, ψR, dψL, dψR, hL, hR, hdL, hdR, hjump, hdjump⟩
    refine ⟨ψL, ψR, (h : ℂ) * dψL, (h : ℂ) * dψR, ?_, ?_, ?_, ?_, hjump, ?_⟩
    · exact hL.comp (tendsto_mul_left_nhdsWithin_Iio hh a)
    · exact hR.comp (tendsto_mul_left_nhdsWithin_Ioi hh a)
    · rw [deriv_rescaleWavefunction_eq hh0]
      exact (hdL.comp (tendsto_mul_left_nhdsWithin_Iio hh a)).const_mul (h : ℂ)
    · rw [deriv_rescaleWavefunction_eq hh0]
      exact (hdR.comp (tendsto_mul_left_nhdsWithin_Ioi hh a)).const_mul (h : ℂ)
    · rw [hdjump]
      ring
  · rintro ⟨ψL, ψR, dψL, dψR, hL, hR, hdL, hdR, hjump, hdjump⟩
    have hmul : h⁻¹ * (h * a) = a := by rw [← mul_assoc, inv_mul_cancel₀ hh0, one_mul]
    refine ⟨ψL, ψR, (h : ℂ)⁻¹ * dψL, (h : ℂ)⁻¹ * dψR, ?_, ?_, ?_, ?_, hjump, ?_⟩
    · have hL' : Tendsto (rescaleWavefunction h ψ)
          (nhdsWithin (h⁻¹ * (h * a)) (Set.Iio (h⁻¹ * (h * a)))) (nhds ψL) := by
        rwa [hmul]
      have hc := hL'.comp (tendsto_mul_left_nhdsWithin_Iio hinv_pos (h * a))
      have heq : (rescaleWavefunction h ψ ∘ fun x : ℝ => h⁻¹ * x) = ψ := by
        ext x
        simp [rescaleWavefunction, ← mul_assoc, mul_inv_cancel₀ hh0]
      rwa [heq] at hc
    · have hR' : Tendsto (rescaleWavefunction h ψ)
          (nhdsWithin (h⁻¹ * (h * a)) (Set.Ioi (h⁻¹ * (h * a)))) (nhds ψR) := by
        rwa [hmul]
      have hc := hR'.comp (tendsto_mul_left_nhdsWithin_Ioi hinv_pos (h * a))
      have heq : (rescaleWavefunction h ψ ∘ fun x : ℝ => h⁻¹ * x) = ψ := by
        ext x
        simp [rescaleWavefunction, ← mul_assoc, mul_inv_cancel₀ hh0]
      rwa [heq] at hc
    · rw [deriv_rescaleWavefunction_eq hh0] at hdL
      have hdL' : Tendsto (fun y : ℝ => (h : ℂ) * deriv ψ (h * y))
          (nhdsWithin (h⁻¹ * (h * a)) (Set.Iio (h⁻¹ * (h * a)))) (nhds dψL) := by
        rwa [hmul]
      have hc := (hdL'.comp (tendsto_mul_left_nhdsWithin_Iio hinv_pos (h * a))).const_mul (h : ℂ)⁻¹
      have heq :
          (fun x : ℝ => (h : ℂ)⁻¹ * ((fun y : ℝ => (h : ℂ) * deriv ψ (h * y)) ∘
            fun y : ℝ => h⁻¹ * y) x) = deriv ψ := by
        ext x
        simp [Function.comp_apply, ← mul_assoc, mul_inv_cancel₀ hh0, inv_mul_cancel₀ hC]
      rwa [heq] at hc
    · rw [deriv_rescaleWavefunction_eq hh0] at hdR
      have hdR' : Tendsto (fun y : ℝ => (h : ℂ) * deriv ψ (h * y))
          (nhdsWithin (h⁻¹ * (h * a)) (Set.Ioi (h⁻¹ * (h * a)))) (nhds dψR) := by
        rwa [hmul]
      have hc := (hdR'.comp (tendsto_mul_left_nhdsWithin_Ioi hinv_pos (h * a))).const_mul (h : ℂ)⁻¹
      have heq :
          (fun x : ℝ => (h : ℂ)⁻¹ * ((fun y : ℝ => (h : ℂ) * deriv ψ (h * y)) ∘
            fun y : ℝ => h⁻¹ * y) x) = deriv ψ := by
        ext x
        simp [Function.comp_apply, ← mul_assoc, mul_inv_cancel₀ hh0, inv_mul_cancel₀ hC]
      rwa [heq] at hc
    · rw [hdjump]
      ring

theorem inDeltaPrimeCombDomain_rescale_iff
    {θ h : ℝ} (hh : 0 < h) (n : ℕ) (ψ : ℝ → ℂ) :
    InDeltaPrimeCombDomain θ h n ψ (deriv ψ) ↔
      InDeltaPrimeCombDomain θ 1 n (rescaleWavefunction h ψ) (deriv (rescaleWavefunction h ψ)) := by
  simp only [inDeltaPrimeCombDomain_iff]
  constructor
  · intro hdom j hj
    have h1 := hdom j hj
    rw [mul_comm] at h1
    rw [mul_one]
    exact (hasDeltaPrimeInterface_rescale_iff hh ψ j).mp h1
  · intro hdom j hj
    have h1 := hdom j hj
    rw [mul_one] at h1
    rw [mul_comm]
    exact (hasDeltaPrimeInterface_rescale_iff hh ψ j).mpr h1

theorem isCombSchrodingerSolution_rescale_iff
    {θ h k : ℝ} (hh : 0 < h) (n : ℕ) (ψ : ℝ → ℂ) :
    IsCombSchrodingerSolution θ h k n ψ ↔
      IsCombSchrodingerSolution θ 1 (h * k) n (rescaleWavefunction h ψ) := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hC2 : ((h : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh0)
  rw [isCombSchrodingerSolution_iff, isCombSchrodingerSolution_iff,
    inDeltaPrimeCombDomain_rescale_iff hh]
  apply and_congr_right'
  constructor
  · intro hode y hy
    have hxy : ∀ j : ℕ, j < n → h * y ≠ (j : ℝ) * h := by
      intro j hj heq
      apply hy j hj
      rw [mul_one]
      exact mul_left_cancel₀ hh0 (heq.trans (mul_comm _ _))
    obtain ⟨hd1, hd2, heq⟩ := hode (h * y) hxy
    refine ⟨(differentiableAt_rescale_iff hh0 ψ y).mpr hd1,
      (differentiableAt_deriv_rescale_iff hh0 ψ y).mpr hd2, ?_⟩
    rw [deriv_deriv_rescaleWavefunction hh0, rescaleWavefunction_apply]
    have halg :
        ((h : ℂ) ^ 2) * deriv (deriv ψ) (h * y) +
          (((h * k : ℝ) : ℂ) ^ 2) * ψ (h * y) =
        ((h : ℂ) ^ 2) * (deriv (deriv ψ) (h * y) + ((k : ℂ) ^ 2) * ψ (h * y)) := by
      push_cast
      ring
    rw [halg, heq, mul_zero]
  · intro hode x hx
    have hy : ∀ j : ℕ, j < n → h⁻¹ * x ≠ (j : ℝ) * 1 := by
      intro j hj heq
      apply hx j hj
      rw [mul_one] at heq
      calc
        x = h * (h⁻¹ * x) := by rw [← mul_assoc, mul_inv_cancel₀ hh0, one_mul]
        _ = h * (j : ℝ) := by rw [heq]
        _ = (j : ℝ) * h := mul_comm _ _
    obtain ⟨hd1, hd2, heq⟩ := hode (h⁻¹ * x) hy
    have hmul : h * (h⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ hh0, one_mul]
    rw [differentiableAt_rescale_iff hh0, hmul] at hd1
    rw [differentiableAt_deriv_rescale_iff hh0, hmul] at hd2
    rw [deriv_deriv_rescaleWavefunction hh0, rescaleWavefunction_apply, hmul] at heq
    refine ⟨hd1, hd2, ?_⟩
    have halg :
        ((h : ℂ) ^ 2) * (deriv (deriv ψ) x + ((k : ℂ) ^ 2) * ψ x) =
        ((h : ℂ) ^ 2) * deriv (deriv ψ) x + (((h * k : ℝ) : ℂ) ^ 2) * ψ x := by
      push_cast
      ring
    rw [heq] at halg
    exact mul_left_cancel₀ hC2 (halg.trans (mul_zero _).symm)

theorem hasLeftScatteringAsymptotics_rescale_iff
    {h k : ℝ} (hh : 0 < h) (n : ℕ) (r t : ℂ) (ψ : ℝ → ℂ) :
    HasLeftScatteringAsymptotics h k n r t ψ ↔
      HasLeftScatteringAsymptotics 1 (h * k) n r t (rescaleWavefunction h ψ) := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  simp only [hasLeftScatteringAsymptotics_iff]
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have hhy : h * y < 0 := mul_neg_of_pos_of_neg hh hy
      rw [rescaleWavefunction_apply, hL (h * y) hhy]
      push_cast
      ring_nf
    · rw [mul_one] at hy
      have hhy : ((n : ℝ) - 1) * h < h * y := by
        rw [mul_comm]
        exact mul_lt_mul_of_pos_left hy hh
      rw [rescaleWavefunction_apply, hR (h * y) hhy]
      push_cast
      ring_nf
  · rintro ⟨hL, hR⟩
    have hC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hhy : h⁻¹ * x < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hh) hx
      have h1 := hL (h⁻¹ * x) hhy
      have hmul : h * (h⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ hh0, one_mul]
      rw [rescaleWavefunction_apply, hmul] at h1
      rw [h1]
      push_cast
      have he1 : Complex.I * ((h : ℂ) * (k : ℂ)) * ((h : ℂ)⁻¹ * (x : ℂ)) =
          Complex.I * (k : ℂ) * (x : ℂ) := by
        field_simp [hC]
      have he2 : -Complex.I * ((h : ℂ) * (k : ℂ)) * ((h : ℂ)⁻¹ * (x : ℂ)) =
          -Complex.I * (k : ℂ) * (x : ℂ) := by
        field_simp [hC]
      rw [he1, he2]
    · have hhy : ((n : ℝ) - 1) * 1 < h⁻¹ * x := by
        rw [mul_one]
        have hx' : h * ((n : ℝ) - 1) < x := by linarith [mul_comm ((n : ℝ) - 1) h]
        calc
          (n : ℝ) - 1 = h⁻¹ * (h * ((n : ℝ) - 1)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hh0, one_mul]
          _ < h⁻¹ * x := mul_lt_mul_of_pos_left hx' (inv_pos.mpr hh)
      have h1 := hR (h⁻¹ * x) hhy
      have hmul : h * (h⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ hh0, one_mul]
      rw [rescaleWavefunction_apply, hmul] at h1
      rw [h1]
      push_cast
      have he1 : Complex.I * ((h : ℂ) * (k : ℂ)) * ((h : ℂ)⁻¹ * (x : ℂ)) =
          Complex.I * (k : ℂ) * (x : ℂ) := by
        field_simp [hC]
      rw [he1]

end Papers.arxiv_2503_23837
