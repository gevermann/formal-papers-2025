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

public import Papers.arxiv_2503_23837.ScatteringScaling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Left Scattering Wavefunction: Construction, Asymptotics, and Uniqueness

Formalization of the transfer-matrix construction and uniqueness of the left scattering solution
$\psi_-(x; k)$ for unit-spacing $\delta'_\theta$-combs (`arXiv:2503.23837`, Sections 2–3,
`main.tex:236-275`, `288-340`), under standard Lean axioms.

## Main declarations

- `planeWave`, `planeWave_interface_of_eventuallyEq`, `exists_planeWave_eqOn`,
  `planeWave_unique_on_open`: plane-wave ODE basis, interface matching, and uniqueness on open
  intervals.
- `siteCount`, `transferMatrixWavefunction`, `transferMatrixWavefunction_isCombSchrodingerSolution`:
  piecewise plane-wave propagation via partial transfer matrices $M_m(\theta, k)$.
- `leftScatteringWavefunction`, `leftScatteringWavefunction_isCombSchrodingerSolution`,
  `leftScatteringWavefunction_hasLeftAsymptotics`, `leftScatteringWavefunction_unique`:
  existence, asymptotics, and uniqueness of $\psi_-(x; k)$.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:setting}`, eqs. `(2.5)`–`(2.6)`,
  `(2.8)`–`(2.10)`, lines 236–275) and Section 3 (`\label{sec:transfer-matrix}`,
  eqs. `(3.1)`–`(3.5)`, lines 288–340).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter Topology

/-! ### Plane-wave ODE helpers on open intervals -/

/-- General plane wave $\alpha_1 e^{ikx} + \alpha_2 e^{-ikx}$ solving $\psi'' + k^2\psi = 0$. -/
noncomputable def planeWave (k : ℝ) (α₁ α₂ : ℂ) (x : ℝ) : ℂ :=
  α₁ * Complex.exp (Complex.I * k * x) + α₂ * Complex.exp (-Complex.I * k * x)

theorem planeWave_def (k : ℝ) (α₁ α₂ : ℂ) :
    planeWave k α₁ α₂ = fun x : ℝ =>
      α₁ * Complex.exp (Complex.I * k * x) + α₂ * Complex.exp (-Complex.I * k * x) := by
  unfold planeWave; rfl

@[simp]
theorem planeWave_apply (k : ℝ) (α₁ α₂ : ℂ) (x : ℝ) :
    planeWave k α₁ α₂ x =
      α₁ * Complex.exp (Complex.I * k * x) + α₂ * Complex.exp (-Complex.I * k * x) := by
  unfold planeWave; rfl

private lemma hasDerivAt_ofReal_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
  simpa using ((hasDerivAt_id x).ofReal_comp).const_mul c

private lemma hasDerivAt_planeWave (k : ℝ) (α₁ α₂ : ℂ) (x : ℝ) :
    HasDerivAt (planeWave k α₁ α₂)
      (Complex.I * k * (α₁ * Complex.exp (Complex.I * k * x) -
        α₂ * Complex.exp (-Complex.I * k * x))) x := by
  have h1 := hasDerivAt_ofReal_mul (Complex.I * (k : ℂ)) x
  have h2 := hasDerivAt_ofReal_mul (-Complex.I * (k : ℂ)) x
  have he1 := ((Complex.hasDerivAt_exp _).comp x h1).const_mul α₁
  have he2 := ((Complex.hasDerivAt_exp _).comp x h2).const_mul α₂
  have hsum := he1.add he2
  have hfn : ((fun y : ℝ => α₁ * (Complex.exp ∘ fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) y) +
      fun y : ℝ => α₂ * (Complex.exp ∘ fun t : ℝ => -Complex.I * (k : ℂ) * (t : ℂ)) y) =
      planeWave k α₁ α₂ := by
    ext t
    simp [planeWave]
  rw [hfn] at hsum
  convert hsum using 1
  ring

private lemma differentiableAt_planeWave (k : ℝ) (α₁ α₂ : ℂ) (x : ℝ) :
    DifferentiableAt ℝ (planeWave k α₁ α₂) x :=
  (hasDerivAt_planeWave k α₁ α₂ x).differentiableAt

private lemma deriv_planeWave_eq (k : ℝ) (α₁ α₂ : ℂ) :
    deriv (planeWave k α₁ α₂) =
      fun x : ℝ => Complex.I * k * (α₁ * Complex.exp (Complex.I * k * x) -
        α₂ * Complex.exp (-Complex.I * k * x)) :=
  funext fun x => (hasDerivAt_planeWave k α₁ α₂ x).deriv

private lemma hasDerivAt_deriv_planeWave (k : ℝ) (α₁ α₂ : ℂ) (x : ℝ) :
    HasDerivAt (deriv (planeWave k α₁ α₂))
      (-((k : ℂ) ^ 2) * planeWave k α₁ α₂ x) x := by
  rw [deriv_planeWave_eq]
  have he1 := ((Complex.hasDerivAt_exp _).comp x
    (hasDerivAt_ofReal_mul (Complex.I * (k : ℂ)) x)).const_mul α₁
  have he2 := ((Complex.hasDerivAt_exp _).comp x
    (hasDerivAt_ofReal_mul (-Complex.I * (k : ℂ)) x)).const_mul α₂
  convert (he1.sub he2).const_mul (Complex.I * (k : ℂ)) using 1
  · rfl
  · simp only [planeWave]
    calc
      -((k : ℂ) ^ 2) *
          (α₁ * Complex.exp (Complex.I * k * x) + α₂ * Complex.exp (-Complex.I * k * x))
        = (Complex.I ^ 2) * ((k : ℂ) ^ 2) *
            (α₁ * Complex.exp (Complex.I * k * x) + α₂ * Complex.exp (-Complex.I * k * x)) := by
            rw [Complex.I_sq]; ring
      _ = _ := by ring

private lemma differentiableAt_deriv_planeWave (k : ℝ) (α₁ α₂ : ℂ) (x : ℝ) :
    DifferentiableAt ℝ (deriv (planeWave k α₁ α₂)) x :=
  (hasDerivAt_deriv_planeWave k α₁ α₂ x).differentiableAt

private lemma planeWave_ode (k : ℝ) (α₁ α₂ : ℂ) (x : ℝ) :
    deriv (deriv (planeWave k α₁ α₂)) x + ((k : ℂ) ^ 2) * planeWave k α₁ α₂ x = 0 := by
  rw [(hasDerivAt_deriv_planeWave k α₁ α₂ x).deriv]
  ring

private lemma planeWave_tendsto (k : ℝ) (α₁ α₂ : ℂ) (a : ℝ) (s : Set ℝ) :
    Tendsto (planeWave k α₁ α₂) (nhdsWithin a s) (nhds (planeWave k α₁ α₂ a)) :=
  (differentiableAt_planeWave k α₁ α₂ a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma deriv_planeWave_tendsto (k : ℝ) (α₁ α₂ : ℂ) (a : ℝ) (s : Set ℝ) :
    Tendsto (deriv (planeWave k α₁ α₂)) (nhdsWithin a s)
      (nhds (Complex.I * k * (α₁ * Complex.exp (Complex.I * k * a) -
        α₂ * Complex.exp (-Complex.I * k * a)))) := by
  have ht : Tendsto (fun x : ℝ => Complex.I * k * (α₁ * Complex.exp (Complex.I * k * x) -
      α₂ * Complex.exp (-Complex.I * k * x))) (nhdsWithin a s)
      (nhds (Complex.I * k * (α₁ * Complex.exp (Complex.I * k * a) -
        α₂ * Complex.exp (-Complex.I * k * a)))) := by
    have hcont : ContinuousAt (deriv (planeWave k α₁ α₂)) a :=
      (differentiableAt_deriv_planeWave k α₁ α₂ a).continuousAt
    rw [deriv_planeWave_eq] at hcont
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  rwa [deriv_planeWave_eq]

private lemma deriv_eventuallyEq_nhdsWithin_of_open
    {s : Set ℝ} (hs : IsOpen s) {a : ℝ} {f g : ℝ → ℂ}
    (heq : f =ᶠ[nhdsWithin a s] g) :
    deriv f =ᶠ[nhdsWithin a s] deriv g := by
  rw [eventuallyEq_nhdsWithin_iff] at heq ⊢
  obtain ⟨U, hU, hUopen, haU⟩ := eventually_nhds_iff.mp heq
  refine eventually_nhds_iff.mpr ⟨U, fun x hxU hxs => ?_, hUopen, haU⟩
  have hnhds : U ∩ s ∈ 𝓝 x := (hUopen.inter hs).mem_nhds ⟨hxU, hxs⟩
  have heq_x : f =ᶠ[𝓝 x] g := Filter.mem_of_superset hnhds fun y ⟨hyU, hys⟩ => hU y hyU hys
  exact heq_x.deriv_eq

theorem planeWave_interface_of_eventuallyEq
    {θ a k : ℝ} (hθ : θ ≠ 0) (hk : k ≠ 0) (α₁ α₂ β₁ β₂ : ℂ)
    {ψ : ℝ → ℂ}
    (hL : ψ =ᶠ[nhdsWithin a (Set.Iio a)] planeWave k α₁ α₂)
    (hR : ψ =ᶠ[nhdsWithin a (Set.Ioi a)] planeWave k β₁ β₂) :
    HasDeltaPrimeInterface θ ψ (deriv ψ) a ↔
      (β₁ = singleTransferMatrix θ (a * k) 0 0 * α₁ +
            singleTransferMatrix θ (a * k) 0 1 * α₂ ∧
        β₂ = singleTransferMatrix θ (a * k) 1 0 * α₁ +
            singleTransferMatrix θ (a * k) 1 1 * α₂) := by
  have hdL : deriv ψ =ᶠ[nhdsWithin a (Set.Iio a)] deriv (planeWave k α₁ α₂) :=
    deriv_eventuallyEq_nhdsWithin_of_open isOpen_Iio hL
  have hdR : deriv ψ =ᶠ[nhdsWithin a (Set.Ioi a)] deriv (planeWave k β₁ β₂) :=
    deriv_eventuallyEq_nhdsWithin_of_open isOpen_Ioi hR
  have htL : Tendsto ψ (nhdsWithin a (Set.Iio a)) (nhds (planeWave k α₁ α₂ a)) :=
    (planeWave_tendsto k α₁ α₂ a (Set.Iio a)).congr' hL.symm
  have htR : Tendsto ψ (nhdsWithin a (Set.Ioi a)) (nhds (planeWave k β₁ β₂ a)) :=
    (planeWave_tendsto k β₁ β₂ a (Set.Ioi a)).congr' hR.symm
  have htdL : Tendsto (deriv ψ) (nhdsWithin a (Set.Iio a))
      (nhds (Complex.I * k * (α₁ * Complex.exp (Complex.I * k * a) -
        α₂ * Complex.exp (-Complex.I * k * a)))) :=
    (deriv_planeWave_tendsto k α₁ α₂ a (Set.Iio a)).congr' hdL.symm
  have htdR : Tendsto (deriv ψ) (nhdsWithin a (Set.Ioi a))
      (nhds (Complex.I * k * (β₁ * Complex.exp (Complex.I * k * a) -
        β₂ * Complex.exp (-Complex.I * k * a)))) :=
    (deriv_planeWave_tendsto k β₁ β₂ a (Set.Ioi a)).congr' hdR.symm
  rw [hasDeltaPrimeInterface_iff, ← planeWave_interface_iff_singleTransferMatrix hθ hk α₁ α₂ β₁ β₂]
  constructor
  · rintro ⟨ψL, ψR, dψL, dψR, h1, h2, h3, h4, hjump, hdjump⟩
    have e1 : ψL = planeWave k α₁ α₂ a := tendsto_nhds_unique h1 htL
    have e2 : ψR = planeWave k β₁ β₂ a := tendsto_nhds_unique h2 htR
    have e3 : dψL = Complex.I * k * (α₁ * Complex.exp (Complex.I * k * a) -
        α₂ * Complex.exp (-Complex.I * k * a)) := tendsto_nhds_unique h3 htdL
    have e4 : dψR = Complex.I * k * (β₁ * Complex.exp (Complex.I * k * a) -
        β₂ * Complex.exp (-Complex.I * k * a)) := tendsto_nhds_unique h4 htdR
    rw [e1, e2, planeWave, planeWave] at hjump
    rw [e3, e4] at hdjump
    exact ⟨hjump, hdjump⟩
  · rintro ⟨hjump, hdjump⟩
    exact ⟨planeWave k α₁ α₂ a, planeWave k β₁ β₂ a,
      Complex.I * k * (α₁ * Complex.exp (Complex.I * k * a) -
        α₂ * Complex.exp (-Complex.I * k * a)),
      Complex.I * k * (β₁ * Complex.exp (Complex.I * k * a) -
        β₂ * Complex.exp (-Complex.I * k * a)),
      htL, htR, htdL, htdR, hjump, hdjump⟩

theorem exists_planeWave_eqOn
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {k : ℝ} (hk : k ≠ 0) {ψ : ℝ → ℂ}
    (hode : ∀ x ∈ s,
      DifferentiableAt ℝ ψ x ∧
      DifferentiableAt ℝ (deriv ψ) x ∧
      deriv (deriv ψ) x + ((k : ℂ) ^ 2) * ψ x = 0) :
    ∃ α₁ α₂ : ℂ, ∀ x ∈ s, ψ x = planeWave k α₁ α₂ x := by
  let gPlus : ℝ → ℂ := fun x =>
    Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (deriv ψ x + Complex.I * (k : ℂ) * ψ x)
  let gMinus : ℝ → ℂ := fun x =>
    Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (deriv ψ x - Complex.I * (k : ℂ) * ψ x)
  have hgPlus_deriv : ∀ x ∈ s, HasDerivAt gPlus 0 x := by
    intro x hx
    obtain ⟨hd1, hd2, heq⟩ := hode x hx
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)))
        (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (-Complex.I * (k : ℂ))) x :=
      (Complex.hasDerivAt_exp _).comp x (hasDerivAt_ofReal_mul (-Complex.I * (k : ℂ)) x)
    have hlin : HasDerivAt (fun t : ℝ => deriv ψ t + Complex.I * (k : ℂ) * ψ t)
        (deriv (deriv ψ) x + Complex.I * (k : ℂ) * deriv ψ x) x :=
      hd2.hasDerivAt.add (hd1.hasDerivAt.const_mul (Complex.I * (k : ℂ)))
    convert hexp.mul hlin using 1
    calc
      (0 : ℂ) = Complex.exp (-Complex.I * k * x) * (deriv (deriv ψ) x + ((k : ℂ) ^ 2) * ψ x) -
          Complex.exp (-Complex.I * k * x) * ((k : ℂ) ^ 2) * ψ x * (Complex.I ^ 2 + 1) := by
          rw [heq, Complex.I_sq]; ring
      _ = _ := by ring
  have hgMinus_deriv : ∀ x ∈ s, HasDerivAt gMinus 0 x := by
    intro x hx
    obtain ⟨hd1, hd2, heq⟩ := hode x hx
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (k : ℂ))) x :=
      (Complex.hasDerivAt_exp _).comp x (hasDerivAt_ofReal_mul (Complex.I * (k : ℂ)) x)
    have hlin : HasDerivAt (fun t : ℝ => deriv ψ t - Complex.I * (k : ℂ) * ψ t)
        (deriv (deriv ψ) x - Complex.I * (k : ℂ) * deriv ψ x) x :=
      hd2.hasDerivAt.sub (hd1.hasDerivAt.const_mul (Complex.I * (k : ℂ)))
    convert hexp.mul hlin using 1
    calc
      (0 : ℂ) = Complex.exp (Complex.I * k * x) * (deriv (deriv ψ) x + ((k : ℂ) ^ 2) * ψ x) -
          Complex.exp (Complex.I * k * x) * ((k : ℂ) ^ 2) * ψ x * (Complex.I ^ 2 + 1) := by
          rw [heq, Complex.I_sq]; ring
      _ = _ := by ring
  obtain ⟨cPlus, hcPlus⟩ := hs_open.exists_is_const_of_deriv_eq_zero hs_conn
    (fun x hx => (hgPlus_deriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hgPlus_deriv x hx).deriv)
  obtain ⟨cMinus, hcMinus⟩ := hs_open.exists_is_const_of_deriv_eq_zero hs_conn
    (fun x hx => (hgMinus_deriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hgMinus_deriv x hx).deriv)
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have h2ik : (2 * Complex.I * (k : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (two_ne_zero' ℂ) Complex.I_ne_zero) hkC
  refine ⟨cPlus / (2 * Complex.I * (k : ℂ)), -(cMinus / (2 * Complex.I * (k : ℂ))),
    fun x hx => ?_⟩
  have hp1 : deriv ψ x + Complex.I * (k : ℂ) * ψ x = cPlus * Complex.exp (Complex.I * k * x) := by
    have h1 := congrArg (fun z : ℂ => Complex.exp (Complex.I * k * x) * z) (hcPlus x hx)
    dsimp only [gPlus] at h1
    rw [← mul_assoc, ← Complex.exp_add] at h1
    have hexp0 : Complex.I * (k : ℂ) * (x : ℂ) + -Complex.I * (k : ℂ) * (x : ℂ) = 0 := by ring
    rw [hexp0, Complex.exp_zero, one_mul, mul_comm (Complex.exp _) _] at h1
    exact h1
  have hm1 : deriv ψ x - Complex.I * (k : ℂ) * ψ x = cMinus * Complex.exp (-Complex.I * k * x) := by
    have h1 := congrArg (fun z : ℂ => Complex.exp (-Complex.I * k * x) * z) (hcMinus x hx)
    dsimp only [gMinus] at h1
    rw [← mul_assoc, ← Complex.exp_add] at h1
    have hexp0 : -Complex.I * (k : ℂ) * (x : ℂ) + Complex.I * (k : ℂ) * (x : ℂ) = 0 := by ring
    rw [hexp0, Complex.exp_zero, one_mul, mul_comm (Complex.exp _) _] at h1
    exact h1
  have hdiff : (2 * Complex.I * (k : ℂ)) * ψ x =
      cPlus * Complex.exp (Complex.I * k * x) - cMinus * Complex.exp (-Complex.I * k * x) := by
    linear_combination hp1 - hm1
  apply mul_left_cancel₀ h2ik
  rw [hdiff, planeWave]
  field_simp [h2ik, hkC]
  ring

theorem planeWave_unique_on_open
    {s : Set ℝ} (hs_ne : s.Nonempty) (hs_open : IsOpen s)
    {k : ℝ} (hk : k ≠ 0) {α₁ α₂ β₁ β₂ : ℂ}
    (heq : ∀ x ∈ s, planeWave k α₁ α₂ x = planeWave k β₁ β₂ x) :
    α₁ = β₁ ∧ α₂ = β₂ := by
  obtain ⟨x₀, hx₀⟩ := hs_ne
  have hev : planeWave k α₁ α₂ =ᶠ[𝓝 x₀] planeWave k β₁ β₂ :=
    Filter.mem_of_superset (hs_open.mem_nhds hx₀) heq
  have hd0 := hev.deriv_eq
  rw [deriv_planeWave_eq, deriv_planeWave_eq] at hd0
  have hval0 := heq x₀ hx₀
  simp only [planeWave] at hval0
  have hik : (Complex.I * (k : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  have hd0' : α₁ * Complex.exp (Complex.I * k * x₀) - α₂ * Complex.exp (-Complex.I * k * x₀) =
      β₁ * Complex.exp (Complex.I * k * x₀) - β₂ * Complex.exp (-Complex.I * k * x₀) :=
    mul_left_cancel₀ hik hd0
  have hsum : 2 * (α₁ * Complex.exp (Complex.I * k * x₀)) =
      2 * (β₁ * Complex.exp (Complex.I * k * x₀)) := by
    linear_combination hval0 + hd0'
  have hsub : 2 * (α₂ * Complex.exp (-Complex.I * k * x₀)) =
      2 * (β₂ * Complex.exp (-Complex.I * k * x₀)) := by
    linear_combination hval0 - hd0'
  have hp_ne : 2 * Complex.exp (Complex.I * (k : ℂ) * (x₀ : ℂ)) ≠ 0 :=
    mul_ne_zero (two_ne_zero' ℂ) (Complex.exp_ne_zero _)
  have hm_ne : 2 * Complex.exp (-Complex.I * (k : ℂ) * (x₀ : ℂ)) ≠ 0 :=
    mul_ne_zero (two_ne_zero' ℂ) (Complex.exp_ne_zero _)
  refine ⟨mul_right_cancel₀ hp_ne ?_, mul_right_cancel₀ hm_ne ?_⟩
  · linear_combination hsum
  · linear_combination hsub

/-! ### Site counting and transfer-matrix propagation -/

/-- Number of lattice sites $j \in \{0, \dots, n - 1\}$ satisfying $j \le x$. -/
noncomputable def siteCount (n : ℕ) (x : ℝ) : ℕ :=
  (Finset.filter (fun j : ℕ => (j : ℝ) ≤ x) (Finset.range n)).card

theorem siteCount_zero (x : ℝ) : siteCount 0 x = 0 := by
  simp [siteCount]

theorem siteCount_of_lt_zero (n : ℕ) {x : ℝ} (hx : x < 0) :
    siteCount n x = 0 := by
  unfold siteCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

theorem siteCount_of_mem_Ico {n j : ℕ} (hj : j < n) {x : ℝ}
    (hx1 : (j : ℝ) ≤ x) (hx2 : x < (j + 1 : ℕ)) :
    siteCount n x = j + 1 := by
  unfold siteCount
  have hfilter :
      Finset.filter (fun i : ℕ => (i : ℝ) ≤ x) (Finset.range n) = Finset.range (j + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hix⟩
      have hilt : (i : ℝ) < (j + 1 : ℕ) := lt_of_le_of_lt hix hx2
      exact Nat.cast_lt.mp hilt
    · intro hi
      refine ⟨lt_of_lt_of_le hi (Nat.succ_le_of_lt hj), ?_⟩
      have hij : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hi)
      exact le_trans hij hx1
  rw [hfilter, Finset.card_range]

theorem siteCount_of_le_right {n : ℕ} {x : ℝ}
    (hx : ((n - 1 : ℕ) : ℝ) ≤ x) :
    siteCount n x = n := by
  unfold siteCount
  have hfilter :
      Finset.filter (fun i : ℕ => (i : ℝ) ≤ x) (Finset.range n) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hi
    have hile : i ≤ n - 1 := Nat.le_sub_one_of_lt hi
    exact le_trans (Nat.cast_le.mpr hile) hx
  rw [hfilter, Finset.card_range]

private lemma siteCount_eventuallyEq_of_not_site {n : ℕ} {x : ℝ}
    (hx : ∀ j : ℕ, j < n → x ≠ (j : ℝ)) :
    siteCount n =ᶠ[𝓝 x] fun _ => siteCount n x := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.range n, ((j : ℝ) ≤ y ↔ (j : ℝ) ≤ x) := by
    rw [Filter.eventually_all_finset]
    intro j hj
    have hne : x ≠ (j : ℝ) := hx j (Finset.mem_range.mp hj)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [Iio_mem_nhds hlt] with y hy
      rw [Set.mem_Iio] at hy
      constructor <;> intro h <;> linarith
    · filter_upwards [Ioi_mem_nhds hgt] with y hy
      rw [Set.mem_Ioi] at hy
      constructor <;> intro h <;> linarith
  filter_upwards [hall] with y hy
  unfold siteCount
  congr 1
  exact Finset.filter_congr hy

private lemma siteCount_eventuallyEq_nhdsWithin_Iio {n j : ℕ} (hj : j < n) :
    siteCount n =ᶠ[nhdsWithin (j : ℝ) (Set.Iio (j : ℝ))] fun _ => j := by
  have hmem : Set.Ioo ((j : ℝ) - 1) (j : ℝ) ∈ nhdsWithin (j : ℝ) (Set.Iio (j : ℝ)) :=
    Ioo_mem_nhdsLT (sub_one_lt (j : ℝ))
  filter_upwards [hmem] with y ⟨hy1, hy2⟩
  cases j with
  | zero =>
    simp only [Nat.cast_zero] at hy2
    exact siteCount_of_lt_zero n hy2
  | succ m =>
    have hm_lt : m < n := Nat.lt_of_succ_lt hj
    have hy1' : (m : ℝ) ≤ y := by
      push_cast at hy1
      linarith
    have hy2' : y < (m + 1 : ℕ) := hy2
    exact siteCount_of_mem_Ico hm_lt hy1' hy2'

private lemma siteCount_eventuallyEq_nhdsWithin_Ioi {n j : ℕ} (hj : j < n) :
    siteCount n =ᶠ[nhdsWithin (j : ℝ) (Set.Ioi (j : ℝ))] fun _ => j + 1 := by
  have hmem : Set.Ioo (j : ℝ) ((j + 1 : ℕ) : ℝ) ∈ nhdsWithin (j : ℝ) (Set.Ioi (j : ℝ)) := by
    refine Ioo_mem_nhdsGT ?_
    push_cast
    linarith
  filter_upwards [hmem] with y ⟨hy1, hy2⟩
  exact siteCount_of_mem_Ico hj (le_of_lt hy1) hy2

/-- Piecewise plane-wave solution propagated across $\{0, \dots, n - 1\}$ by partial transfer
matrices $M_m(\theta, k)$ applied to $[a_0, a_1]^\top$. -/
@[expose] noncomputable def transferMatrixWavefunction
    (θ k : ℝ) (n : ℕ) (a₀ a₁ : ℂ) (x : ℝ) : ℂ :=
  let m := siteCount n x
  let c0 := combTransferMatrix θ k m 0 0 * a₀ + combTransferMatrix θ k m 0 1 * a₁
  let c1 := combTransferMatrix θ k m 1 0 * a₀ + combTransferMatrix θ k m 1 1 * a₁
  c0 * Complex.exp (Complex.I * k * x) + c1 * Complex.exp (-Complex.I * k * x)

theorem transferMatrixWavefunction_def (θ k : ℝ) (n : ℕ) (a₀ a₁ : ℂ) :
    transferMatrixWavefunction θ k n a₀ a₁ = fun x =>
      let m := siteCount n x
      let c0 := combTransferMatrix θ k m 0 0 * a₀ + combTransferMatrix θ k m 0 1 * a₁
      let c1 := combTransferMatrix θ k m 1 0 * a₀ + combTransferMatrix θ k m 1 1 * a₁
      c0 * Complex.exp (Complex.I * k * x) + c1 * Complex.exp (-Complex.I * k * x) :=
  rfl

@[simp]
theorem transferMatrixWavefunction_apply (θ k : ℝ) (n : ℕ) (a₀ a₁ : ℂ) (x : ℝ) :
    transferMatrixWavefunction θ k n a₀ a₁ x =
      let m := siteCount n x
      let c0 := combTransferMatrix θ k m 0 0 * a₀ + combTransferMatrix θ k m 0 1 * a₁
      let c1 := combTransferMatrix θ k m 1 0 * a₀ + combTransferMatrix θ k m 1 1 * a₁
      c0 * Complex.exp (Complex.I * k * x) + c1 * Complex.exp (-Complex.I * k * x) :=
  rfl

theorem transferMatrixWavefunction_isCombSchrodingerSolution
    {θ k : ℝ} (hθ : θ ≠ 0) (hk : k ≠ 0) (n : ℕ) (a₀ a₁ : ℂ) :
    IsCombSchrodingerSolution θ 1 k n (transferMatrixWavefunction θ k n a₀ a₁) := by
  rw [isCombSchrodingerSolution_iff, inDeltaPrimeCombDomain_iff]
  refine ⟨fun j hj => ?_, fun x hx => ?_⟩
  · rw [mul_one]
    let α₁ := combTransferMatrix θ k j 0 0 * a₀ + combTransferMatrix θ k j 0 1 * a₁
    let α₂ := combTransferMatrix θ k j 1 0 * a₀ + combTransferMatrix θ k j 1 1 * a₁
    let β₁ := combTransferMatrix θ k (j + 1) 0 0 * a₀ + combTransferMatrix θ k (j + 1) 0 1 * a₁
    let β₂ := combTransferMatrix θ k (j + 1) 1 0 * a₀ + combTransferMatrix θ k (j + 1) 1 1 * a₁
    have hL : transferMatrixWavefunction θ k n a₀ a₁ =ᶠ[nhdsWithin (j : ℝ) (Set.Iio (j : ℝ))]
        planeWave k α₁ α₂ := by
      filter_upwards [siteCount_eventuallyEq_nhdsWithin_Iio hj] with y hy
      dsimp only [transferMatrixWavefunction, planeWave]
      rw [hy]
    have hR : transferMatrixWavefunction θ k n a₀ a₁ =ᶠ[nhdsWithin (j : ℝ) (Set.Ioi (j : ℝ))]
        planeWave k β₁ β₂ := by
      filter_upwards [siteCount_eventuallyEq_nhdsWithin_Ioi hj] with y hy
      dsimp only [transferMatrixWavefunction, planeWave]
      rw [hy]
    rw [planeWave_interface_of_eventuallyEq hθ hk α₁ α₂ β₁ β₂ hL hR]
    refine ⟨?_, ?_⟩
    · dsimp only [β₁, α₁, α₂]
      simp [combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · dsimp only [β₂, α₁, α₂]
      simp [combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · have hx' : ∀ j : ℕ, j < n → x ≠ (j : ℝ) := by
      intro j hj
      simpa using hx j hj
    let m := siteCount n x
    let c0 := combTransferMatrix θ k m 0 0 * a₀ + combTransferMatrix θ k m 0 1 * a₁
    let c1 := combTransferMatrix θ k m 1 0 * a₀ + combTransferMatrix θ k m 1 1 * a₁
    have hev : transferMatrixWavefunction θ k n a₀ a₁ =ᶠ[𝓝 x] planeWave k c0 c1 := by
      filter_upwards [siteCount_eventuallyEq_of_not_site hx'] with y hy
      dsimp only [transferMatrixWavefunction, planeWave]
      rw [hy]
    have hdev : deriv (transferMatrixWavefunction θ k n a₀ a₁) =ᶠ[𝓝 x]
        deriv (planeWave k c0 c1) := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      exact hy.deriv_eq
    refine ⟨hev.differentiableAt_iff.mpr (differentiableAt_planeWave k c0 c1 x),
      hdev.differentiableAt_iff.mpr (differentiableAt_deriv_planeWave k c0 c1 x), ?_⟩
    rw [hdev.deriv_eq, hev.eq_of_nhds]
    exact planeWave_ode k c0 c1 x

/-! ### Left scattering wavefunction $\psi_-(x; k)$ (`main.tex:240-275`, `(3.1)`–`(3.5)`) -/

/-- Left scattering wavefunction $\psi_-(x; k)$ at unit site spacing $h = 1$
(`main.tex`, eqs. `(2.5)`–`(2.6)`, `(3.1)`–`(3.5)`), propagated across the $n$ sites
$0, 1, \dots, n - 1$ by the partial transfer matrices $M_m(\theta, k)$ applied to
$[1, r_n(\theta, k)]^\top$. -/
noncomputable def leftScatteringWavefunction (θ k : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  transferMatrixWavefunction θ k n 1 (reflectionAmp θ k n) x

theorem leftScatteringWavefunction_def (θ k : ℝ) (n : ℕ) :
    leftScatteringWavefunction θ k n = fun x =>
      let m := siteCount n x
      let c0 := combTransferMatrix θ k m 0 0 * 1 +
        combTransferMatrix θ k m 0 1 * reflectionAmp θ k n
      let c1 := combTransferMatrix θ k m 1 0 * 1 +
        combTransferMatrix θ k m 1 1 * reflectionAmp θ k n
      c0 * Complex.exp (Complex.I * k * x) + c1 * Complex.exp (-Complex.I * k * x) := by
  unfold leftScatteringWavefunction transferMatrixWavefunction
  rfl

@[simp]
theorem leftScatteringWavefunction_apply (θ k : ℝ) (n : ℕ) (x : ℝ) :
    leftScatteringWavefunction θ k n x =
      let m := siteCount n x
      let c0 := combTransferMatrix θ k m 0 0 * 1 +
        combTransferMatrix θ k m 0 1 * reflectionAmp θ k n
      let c1 := combTransferMatrix θ k m 1 0 * 1 +
        combTransferMatrix θ k m 1 1 * reflectionAmp θ k n
      c0 * Complex.exp (Complex.I * k * x) + c1 * Complex.exp (-Complex.I * k * x) := by
  unfold leftScatteringWavefunction transferMatrixWavefunction
  rfl

theorem leftScatteringWavefunction_zero (θ k : ℝ) (x : ℝ) :
    leftScatteringWavefunction θ k 0 x = Complex.exp (Complex.I * k * x) := by
  rw [leftScatteringWavefunction_apply, siteCount_zero]
  simp [reflectionAmp_def, reflOverTransAmp_def]

theorem leftScatteringWavefunction_of_lt_zero (θ k : ℝ) (n : ℕ) {x : ℝ} (hx : x < 0) :
    leftScatteringWavefunction θ k n x =
      Complex.exp (Complex.I * k * x) + reflectionAmp θ k n * Complex.exp (-Complex.I * k * x) := by
  rw [leftScatteringWavefunction_apply, siteCount_of_lt_zero n hx]
  simp

theorem leftScatteringWavefunction_of_mem_Ico (θ k : ℝ) {n j : ℕ} (hj : j < n) {x : ℝ}
    (hx1 : (j : ℝ) ≤ x) (hx2 : x < (j + 1 : ℕ)) :
    leftScatteringWavefunction θ k n x =
      (combTransferMatrix θ k (j + 1) 0 0 * 1 +
          combTransferMatrix θ k (j + 1) 0 1 * reflectionAmp θ k n) *
        Complex.exp (Complex.I * k * x) +
      (combTransferMatrix θ k (j + 1) 1 0 * 1 +
          combTransferMatrix θ k (j + 1) 1 1 * reflectionAmp θ k n) *
        Complex.exp (-Complex.I * k * x) := by
  rw [leftScatteringWavefunction_apply, siteCount_of_mem_Ico hj hx1 hx2]

theorem leftScatteringWavefunction_of_le_right {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) {n : ℕ}
    {x : ℝ} (hx : ((n - 1 : ℕ) : ℝ) ≤ x) :
    leftScatteringWavefunction θ k n x =
      transmissionAmp θ k n * Complex.exp (Complex.I * k * x) := by
  obtain ⟨h0, h1⟩ := combTransferMatrix_mul_scattering_vec hθ k n
  rw [leftScatteringWavefunction_apply, siteCount_of_le_right hx]
  dsimp only
  rw [h0, h1]
  simp

theorem leftScatteringWavefunction_isCombSchrodingerSolution
    {θ k : ℝ} (hθ : θ ≠ 0) (hk : k ≠ 0) (n : ℕ) :
    IsCombSchrodingerSolution θ 1 k n (leftScatteringWavefunction θ k n) := by
  unfold leftScatteringWavefunction
  exact transferMatrixWavefunction_isCombSchrodingerSolution hθ hk n 1 (reflectionAmp θ k n)

theorem leftScatteringWavefunction_hasLeftAsymptotics
    {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) (n : ℕ) :
    HasLeftScatteringAsymptotics 1 k n (reflectionAmp θ k n) (transmissionAmp θ k n)
      (leftScatteringWavefunction θ k n) := by
  rw [hasLeftScatteringAsymptotics_iff]
  refine ⟨fun x hx => leftScatteringWavefunction_of_lt_zero θ k n hx, fun x hx => ?_⟩
  rw [mul_one] at hx
  cases n with
  | zero =>
    rw [leftScatteringWavefunction_zero]
    simp [transmissionAmp_def, invTransmissionAmp_def]
  | succ m =>
    have hx' : (((m + 1 - 1 : ℕ) : ℝ)) ≤ x := by
      simp only [Nat.add_sub_cancel]
      push_cast at hx
      linarith
    exact leftScatteringWavefunction_of_le_right hθ k hx'

theorem leftScatteringWavefunction_unique
    {θ k : ℝ} (hθ : θ ≠ 0) (hk : k ≠ 0) (n : ℕ) {t r : ℂ} {ψ : ℝ → ℂ}
    (hsol : IsCombSchrodingerSolution θ 1 k n ψ)
    (hasymp : HasLeftScatteringAsymptotics 1 k n r t ψ) :
    t = transmissionAmp θ k n ∧
    r = reflectionAmp θ k n ∧
    ∀ x : ℝ, (∀ j : ℕ, j < n → x ≠ (j : ℝ)) →
      ψ x = leftScatteringWavefunction θ k n x := by
  obtain ⟨hdom, _⟩ := (isCombSchrodingerSolution_iff _ _ _ _ _).mp hsol
  rw [inDeltaPrimeCombDomain_iff] at hdom
  rw [hasLeftScatteringAsymptotics_iff] at hasymp
  have ht_eq : ∀ {t0 r0 : ℂ},
      (combTransferMatrix θ k n 0 0 * 1 + combTransferMatrix θ k n 0 1 * r0 = t0 ∧
        combTransferMatrix θ k n 1 0 * 1 + combTransferMatrix θ k n 1 1 * r0 = 0) →
      t0 = transmissionAmp θ k n ∧ r0 = reflectionAmp θ k n := by
    intro t0 r0 ⟨h0, h1⟩
    have h11_ne : combTransferMatrix θ k n 1 1 ≠ 0 :=
      invTransmissionAmp_ne_zero hθ k n
    have hr0 : r0 = reflectionAmp θ k n := by
      rw [reflectionAmp_def, reflOverTransAmp_def, transmissionAmp_def, invTransmissionAmp_def]
      apply mul_left_cancel₀ h11_ne
      calc
        combTransferMatrix θ k n 1 1 * r0
            = -combTransferMatrix θ k n 1 0 := by linear_combination h1
        _ = combTransferMatrix θ k n 1 1 *
              (-combTransferMatrix θ k n 1 0 * (combTransferMatrix θ k n 1 1)⁻¹) := by
            field_simp [h11_ne]
    rw [hr0] at h0
    have hvec0 := (combTransferMatrix_mul_scattering_vec hθ k n).1
    exact ⟨h0.symm.trans hvec0, hr0⟩
  cases n with
  | zero =>
    have hL : ∀ x : ℝ, x < 0 → ψ x = planeWave k 1 r x := by
      intro x hx
      simpa [planeWave] using hasymp.1 x hx
    have hR : ∀ x : ℝ, (-1 : ℝ) < x → ψ x = planeWave k t 0 x := by
      intro x hx
      have hx' : ((0 : ℕ) - 1 : ℝ) * 1 < x := by
        simp only [Nat.cast_zero]
        linarith
      simpa [planeWave] using hasymp.2 x hx'
    have hov : ∀ x ∈ Set.Ioo (-1 : ℝ) 0, planeWave k 1 r x = planeWave k t 0 x := by
      intro x ⟨hx1, hx2⟩
      rw [← hL x hx2, ← hR x hx1]
    have hne : (Set.Ioo (-1 : ℝ) 0).Nonempty := ⟨-1 / 2, by norm_num, by norm_num⟩
    obtain ⟨h1t, hr0⟩ := planeWave_unique_on_open hne isOpen_Ioo hk hov
    have ht0 : t = transmissionAmp θ k 0 := by
      rw [← h1t]
      simp [transmissionAmp_def, invTransmissionAmp_def]
    have hr0' : r = reflectionAmp θ k 0 := by
      rw [hr0]
      simp [reflectionAmp_def, reflOverTransAmp_def]
    refine ⟨ht0, hr0', fun x _ => ?_⟩
    rw [leftScatteringWavefunction_zero]
    rcases lt_or_ge x 0 with hx | hx
    · rw [hL x hx, hr0]
      simp [planeWave]
    · have hx1 : (-1 : ℝ) < x := by linarith
      rw [hR x hx1, ← h1t]
      simp [planeWave]
  | succ m =>
    have hcoeff : ∀ j : ℕ, j ≤ m + 1 →
        let α0 := combTransferMatrix θ k j 0 0 * 1 + combTransferMatrix θ k j 0 1 * r
        let α1 := combTransferMatrix θ k j 1 0 * 1 + combTransferMatrix θ k j 1 1 * r
        (j = 0 → ∀ x : ℝ, x < 0 → ψ x = planeWave k α0 α1 x) ∧
        (∀ l : ℕ, j = l + 1 → l < m →
          ∀ x ∈ Set.Ioo (l : ℝ) ((l + 1 : ℕ) : ℝ), ψ x = planeWave k α0 α1 x) ∧
        (j = m + 1 → ∀ x : ℝ, (m : ℝ) < x → ψ x = planeWave k α0 α1 x) := by
      intro j hj
      induction j with
      | zero =>
        refine ⟨fun _ x hx => ?_, fun l h => by omega, fun h => by omega⟩
        simpa [planeWave] using hasymp.1 x hx
      | succ l ih =>
        have hl_le : l ≤ m := Nat.le_of_succ_le_succ hj
        obtain ⟨ih0, ih_mid, _⟩ := ih (Nat.le_succ_of_le hl_le)
        let α0 := combTransferMatrix θ k l 0 0 * 1 + combTransferMatrix θ k l 0 1 * r
        let α1 := combTransferMatrix θ k l 1 0 * 1 + combTransferMatrix θ k l 1 1 * r
        have hL_ev : ψ =ᶠ[nhdsWithin (l : ℝ) (Set.Iio (l : ℝ))] planeWave k α0 α1 := by
          cases l with
          | zero =>
            filter_upwards [self_mem_nhdsWithin] with x hx
            exact ih0 rfl x (by simpa using Set.mem_Iio.mp hx)
          | succ p =>
            have hp : p < m := Nat.lt_of_succ_le hl_le
            have hmem : Set.Ioo (p : ℝ) ((p + 1 : ℕ) : ℝ) ∈
                nhdsWithin ((p + 1 : ℕ) : ℝ) (Set.Iio ((p + 1 : ℕ) : ℝ)) := by
              refine Ioo_mem_nhdsLT ?_
              push_cast
              linarith
            filter_upwards [hmem] with x hx
            exact ih_mid p rfl hp x hx
        refine ⟨fun h => by omega, fun l' hlj hl' => ?_, fun htop_eq => ?_⟩
        · obtain rfl : l = l' := Nat.succ.inj hlj
          have hdisj : ∀ i : ℕ, i < m + 1 → (i : ℝ) * 1 ∉ Set.Ioo (l : ℝ) ((l + 1 : ℕ) : ℝ) := by
            intro i _ ⟨hi1, hi2⟩
            rw [mul_one] at hi1 hi2
            have hilt : l < i := Nat.cast_lt.mp hi1
            have higt : i < l + 1 := Nat.cast_lt.mp hi2
            omega
          obtain ⟨β0, β1, hβ⟩ := exists_planeWave_eqOn isOpen_Ioo isPreconnected_Ioo hk
            (fun x hx => hsol.eq_on_Ioo hdisj hx)
          have hR_ev : ψ =ᶠ[nhdsWithin (l : ℝ) (Set.Ioi (l : ℝ))] planeWave k β0 β1 := by
            have hmem : Set.Ioo (l : ℝ) ((l + 1 : ℕ) : ℝ) ∈
                nhdsWithin (l : ℝ) (Set.Ioi (l : ℝ)) := by
              refine Ioo_mem_nhdsGT ?_
              push_cast
              linarith
            filter_upwards [hmem] with x hx
            exact hβ x hx
          have hint := hdom l (Nat.lt_succ_of_le hl_le)
          rw [mul_one] at hint
          obtain ⟨hβ0, hβ1⟩ :=
            (planeWave_interface_of_eventuallyEq hθ hk α0 α1 β0 β1 hL_ev hR_ev).mp hint
          have hβ0_eq : β0 = combTransferMatrix θ k (l + 1) 0 0 * 1 +
              combTransferMatrix θ k (l + 1) 0 1 * r := by
            rw [hβ0]; dsimp only [α0, α1]
            simp [combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]; ring
          have hβ1_eq : β1 = combTransferMatrix θ k (l + 1) 1 0 * 1 +
              combTransferMatrix θ k (l + 1) 1 1 * r := by
            rw [hβ1]; dsimp only [α0, α1]
            simp [combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]; ring
          intro x hx
          rw [hβ x hx, hβ0_eq, hβ1_eq]
        · obtain rfl : l = m := Nat.succ.inj htop_eq
          have hR_ev : ψ =ᶠ[nhdsWithin (l : ℝ) (Set.Ioi (l : ℝ))] planeWave k t 0 := by
            filter_upwards [self_mem_nhdsWithin] with x hx
            have hx_gt : (l : ℝ) < x := hx
            have hx' : (((l + 1 : ℕ) : ℝ) - 1) * 1 < x := by push_cast; linarith
            simpa [planeWave] using hasymp.2 x hx'
          have hint := hdom l (Nat.lt_succ_self l)
          rw [mul_one] at hint
          obtain ⟨ht0, h01⟩ :=
            (planeWave_interface_of_eventuallyEq hθ hk α0 α1 t 0 hL_ev hR_ev).mp hint
          have ht0_eq : t = combTransferMatrix θ k (l + 1) 0 0 * 1 +
              combTransferMatrix θ k (l + 1) 0 1 * r := by
            rw [ht0]; dsimp only [α0, α1]
            simp [combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]; ring
          have h01_eq : (0 : ℂ) = combTransferMatrix θ k (l + 1) 1 0 * 1 +
              combTransferMatrix θ k (l + 1) 1 1 * r := by
            rw [h01]; dsimp only [α0, α1]
            simp [combTransferMatrix_succ, Matrix.mul_apply, Fin.sum_univ_two]; ring
          intro x hx
          have hx' : (((l + 1 : ℕ) : ℝ) - 1) * 1 < x := by push_cast; linarith
          have hψx : ψ x = planeWave k t 0 x := by simpa [planeWave] using hasymp.2 x hx'
          rw [hψx, ht0_eq, h01_eq]
    have htop := (hcoeff (m + 1) (le_refl _)).2.2 rfl
    have hne : (Set.Ioi (m : ℝ)).Nonempty := ⟨(m : ℝ) + 1, Set.mem_Ioi.mpr (by linarith)⟩
    have hov : ∀ x ∈ Set.Ioi (m : ℝ),
        planeWave k t 0 x =
          planeWave k
            (combTransferMatrix θ k (m + 1) 0 0 * 1 +
              combTransferMatrix θ k (m + 1) 0 1 * r)
            (combTransferMatrix θ k (m + 1) 1 0 * 1 +
              combTransferMatrix θ k (m + 1) 1 1 * r) x := by
      intro x hx
      have hx_gt : (m : ℝ) < x := hx
      have hx' : (((m + 1 : ℕ) : ℝ) - 1) * 1 < x := by
        push_cast
        linarith
      have h1 : ψ x = planeWave k t 0 x := by
        simpa [planeWave] using hasymp.2 x hx'
      rw [← h1, htop x hx]
    obtain ⟨ht_top, hr_top⟩ := planeWave_unique_on_open hne isOpen_Ioi hk hov
    obtain ⟨ht_ans, hr_ans⟩ := ht_eq ⟨ht_top.symm, hr_top.symm⟩
    refine ⟨ht_ans, hr_ans, fun x hx => ?_⟩
    have hx' : ∀ j : ℕ, j < m + 1 → x ≠ (j : ℝ) := by
      intro j hj
      simpa using hx j hj
    rcases lt_or_ge x 0 with hx0 | hx0
    · have h0 := (hcoeff 0 (Nat.zero_le _)).1 rfl x hx0
      rw [h0, leftScatteringWavefunction_of_lt_zero θ k (m + 1) hx0, hr_ans]
      simp [planeWave]
    · rcases lt_or_ge x (m : ℝ) with hxm | hxm
      · obtain ⟨j, hj_lt, hj1, hj2⟩ : ∃ j : ℕ, j < m ∧ (j : ℝ) ≤ x ∧ x < (j + 1 : ℕ) := by
          refine ⟨Nat.floor x, ?_, Nat.floor_le hx0, ?_⟩
          · have hfl : (Nat.floor x : ℝ) < (m : ℝ) := lt_of_le_of_lt (Nat.floor_le hx0) hxm
            exact Nat.cast_lt.mp hfl
          · push_cast
            exact Nat.lt_floor_add_one x
        have hx_ne_j : (j : ℝ) < x := lt_of_le_of_ne hj1 (hx' j (Nat.lt_succ_of_lt hj_lt)).symm
        have hj_step := (hcoeff (j + 1) (Nat.succ_le_of_lt (Nat.lt_succ_of_lt hj_lt))).2.1
          j rfl hj_lt
        rw [hj_step x ⟨hx_ne_j, hj2⟩,
          leftScatteringWavefunction_of_mem_Ico θ k (Nat.lt_succ_of_lt hj_lt) hj1 hj2, hr_ans]
        simp [planeWave]
      · have hx_gt : (m : ℝ) < x := lt_of_le_of_ne hxm (hx' m (Nat.lt_succ_self m)).symm
        have htop_x := htop x hx_gt
        have hright := leftScatteringWavefunction_of_le_right hθ k (n := m + 1) (by simpa using hxm)
        rw [htop_x, hright, hr_ans]
        obtain ⟨h0, h1⟩ := combTransferMatrix_mul_scattering_vec hθ k (m + 1)
        dsimp only [planeWave]
        rw [h0, h1]
        ring

end Papers.arxiv_2503_23837
