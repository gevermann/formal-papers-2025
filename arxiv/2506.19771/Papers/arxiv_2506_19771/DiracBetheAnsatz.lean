/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, Patrick Azaria,
   "Interplay between Symmetry Breaking and Interactions in a Symmetry Protected Topological
   Phase", arXiv:2506.19771 (v1), https://arxiv.org/abs/2506.19771. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19771.Defs
public import PaperLib.Analysis.Fourier.HyperbolicKernel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Massive Thirring Bethe Ansatz, Boundary Equations, and Hyperbolic Kernels

This module formalizes the coupling relations, sine-Gordon topological charge, one-particle and
two-particle Massive Thirring Bethe wavefunctions, `N`-particle Bethe equations and their discrete
symmetries, boundary string poles, and the logarithmic-derivative kernel identity from Sections 1–3
and Appendices A–B of `arXiv:2506.19771v1`. All results use only standard Lean axioms.

## Main declarations

* Coupling & RG scaling: `luttingerBetaSq_renormalizedCoupling`, `solitonMass_div_cutoff_scaling`,
  and the Case-1 disproof `apobcNaiveCoupling_ne_renormalizedCoupling` for Eq. (`\ref{apobc}`).
* Topological charge: `sineGordon_topologicalCharge_eq` for Eq. (`\ref{SGcharge}`).
* One-particle Bethe ansatz: `mtWaveR1`, `mtWaveR2`, `mtWaveL1`, `mtWaveL2`, `chi1pR`, `chi1pL`,
  `oneParticle_dirac_R`, `oneParticle_dirac_L`, boundary equivalence, and `N = 1` Bethe equations.
* Two-particle Bethe ansatz: `twoParticleWave`, `twoParticleWave_antisymm`, Case-1 disproofs
  `twoParticleWaveNaiveL545_not_antisymm` and `twoParticle_LL_literal_ne_zero`, repaired
  `twoParticle_bulk_PDEs`, and the `LR`/`RL` scattering solutions `sol11` and `sol21`.
* `N`-particle Bethe equations & kernel: `betheBoundaryFactor`, `betheScatteringFactor`,
  `SatisfiesBetheEq`, reflection/duality/charge-conjugation symmetries, `boundaryString_pole_zero`,
  `closeBoundaryString_scattering`, and the hyperbolic Poisson log-derivative identity.

## Source correspondence

`PRB.tex`: Eqs. (166)–(174), (\ref{SGcharge}), (\ref{BEMT})–(\ref{BEMTcctr}), and Appendices A–B.1.

## Formalization Notes

1. Eq. (\ref{apobc}) (`PRB.tex:464`) writes `u = π/2 - arctan g` instead of `π/2 - arctan (g/2)`.
2. Eq. (\ref{2peq}) (`PRB.tex:534`) writes `-i(∂_{x₁} + ∂_{x₂})` for the `LL` channel instead of
   `+i(∂_{x₁} + ∂_{x₂})`.
3. `PRB.tex:545` places `A₁₂ θ(x₁ - x₂) + A₂₁ θ(x₂ - x₁)` outside the antisymmetrization `𝒜`,
   violating fermionic antisymmetry whenever `A₁₂ ≠ A₂₁`.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2506_19771

/-! ### 1. Coupling, Luttinger parameter, and RG scaling -/

/-- Exact relation `β²(u(g)) = 4π + 8 arctan (g / 2)` for the renormalized coupling. -/
theorem luttingerBetaSq_renormalizedCoupling (g : ℝ) :
    luttingerBetaSq (renormalizedCoupling g) = 4 * Real.pi + 8 * Real.arctan (g / 2) := by
  rw [luttingerBetaSq_eq, renormalizedCoupling_def]; ring

/-- Small-`g` linear approximation slope `d/dg (β²(u(g)) / (4π))|_{g=0} = 1 / π`. -/
theorem hasDerivAt_luttingerBetaSq_div_four_pi_zero :
    HasDerivAt (fun g ↦ luttingerBetaSq (renormalizedCoupling g) / (4 * Real.pi))
      (1 / Real.pi) 0 := by
  have hfun : (fun g ↦ luttingerBetaSq (renormalizedCoupling g) / (4 * Real.pi)) =
      fun g ↦ 1 + (2 / Real.pi) * Real.arctan (g / 2) := by
    ext g; rw [luttingerBetaSq_renormalizedCoupling]; field_simp [Real.pi_ne_zero]; ring
  have harctan : HasDerivAt (fun g : ℝ ↦ Real.arctan (g / 2)) (1 / 2) 0 := by
    have h := (Real.hasDerivAt_arctan ((0 : ℝ) / 2)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ))
    simpa [Function.comp_def] using h
  rw [hfun]; convert (harctan.const_mul (2 / Real.pi)).const_add 1 using 1
  field_simp [Real.pi_ne_zero]

/-- Scaling exponent identity `(2 - β²(u) / (4π))⁻¹ = γ(u)` for `u ≠ 0`. -/
theorem one_div_two_sub_luttinger_eq_scalingGamma {u : ℝ} (hu : u ≠ 0) :
    (2 - luttingerBetaSq u / (4 * Real.pi))⁻¹ = scalingGamma u := by
  rw [luttingerBetaSq_eq, scalingGamma_def]
  field_simp [Real.pi_ne_zero, hu]; ring_nf; simp [hu]

/-- Cutoff scaling form of the soliton mass `m / D = C(u) (|m₀| / D)^{γ(u)}` for
`u ≠ π / 2` and `Λ = log (D / |m₀|)`. -/
theorem solitonMass_div_cutoff_scaling {m₀ u D : ℝ} (hD : 0 < D) (hm₀ : m₀ ≠ 0)
    (hu : u ≠ Real.pi / 2) :
    solitonMass m₀ u (Real.log (D / |m₀|)) / D =
      (scalingGamma u / (Real.pi * (scalingGamma u - 1)) * Real.tan (Real.pi * scalingGamma u)) *
        (|m₀| / D) ^ scalingGamma u := by
  have hm := abs_pos.mpr hm₀
  have hinv : 0 < |m₀| / D := div_pos hm hD
  rw [solitonMass_of_ne hu,
    (Real.rpow_def_of_pos (div_pos hD hm) (1 - scalingGamma u)).symm,
    show D / |m₀| = (|m₀| / D)⁻¹ by field_simp [hD.ne', hm.ne'],
    Real.inv_rpow hinv.le, ← Real.rpow_neg hinv.le]
  have hpow : (|m₀| / D) * (|m₀| / D) ^ (-(1 - scalingGamma u)) =
      (|m₀| / D) ^ scalingGamma u := by
    conv_lhs => lhs; rw [← Real.rpow_one (|m₀| / D)]
    rw [← Real.rpow_add hinv]; congr 1; ring
  calc _ = (scalingGamma u / (Real.pi * (scalingGamma u - 1)) *
          Real.tan (Real.pi * scalingGamma u)) *
        ((|m₀| / D) * (|m₀| / D) ^ (-(1 - scalingGamma u))) := by ring
    _ = _ := by rw [hpow]

/-- Attractive regime characterization: `π / 2 < renormalizedCoupling g` iff `g < 0`. -/
theorem renormalizedCoupling_gt_pi_div_two_iff {g : ℝ} :
    Real.pi / 2 < renormalizedCoupling g ↔ g < 0 := by
  rw [renormalizedCoupling_def]
  refine ⟨fun h ↦ ?_, fun hg ↦ ?_⟩
  · by_contra hge; push Not at hge
    have := Real.arctan_nonneg.mpr (by linarith : 0 ≤ g / 2); linarith
  · have : Real.arctan (g / 2) < Real.arctan 0 := Real.arctan_strictMono (by linarith)
    rw [Real.arctan_zero] at this; linarith

/-- Naive coupling `u_apobc(g) = π / 2 - arctan g` written in Appendix Eq. (\ref{apobc}). -/
def apobcNaiveCoupling (g : ℝ) : ℝ := Real.pi / 2 - Real.arctan g

/-- Unfolding lemma for `apobcNaiveCoupling`. -/
theorem apobcNaiveCoupling_def (g : ℝ) :
    apobcNaiveCoupling g = Real.pi / 2 - Real.arctan g := by rfl

/-- Case-1 disproof for Eq. (\ref{apobc}): `apobcNaiveCoupling g ≠ renormalizedCoupling g`
for repulsive couplings `g > 0`. -/
theorem apobcNaiveCoupling_ne_renormalizedCoupling :
    ∃ g : ℝ, 0 < g ∧ apobcNaiveCoupling g ≠ renormalizedCoupling g := by
  refine ⟨2, by norm_num, fun h ↦ ?_⟩
  rw [apobcNaiveCoupling_def, renormalizedCoupling_def] at h
  have hinj := Real.arctan_strictMono.injective
    (by linarith : Real.arctan 2 = Real.arctan (2 / 2))
  norm_num at hinj

/-- The naive formula in Eq. (\ref{apobc}) agrees with `renormalizedCoupling` iff `g = 0`. -/
theorem apobcNaiveCoupling_eq_iff (g : ℝ) :
    apobcNaiveCoupling g = renormalizedCoupling g ↔ g = 0 := by
  rw [apobcNaiveCoupling_def, renormalizedCoupling_def]
  refine ⟨fun h ↦ ?_, fun hg ↦ by subst hg; norm_num⟩
  have hinj := Real.arctan_strictMono.injective
    (by linarith : Real.arctan g = Real.arctan (g / 2))
  linarith

/-! ### 2. Sine-Gordon topological charge (`Eq. (SGcharge)`) -/

/-- Exact topological charge formula `(1 / √π) ∫₀^L Φ'(x) dx = (φ_L + φ_R) / (2π)` from
boundary values `Φ(0) = -φ_L / (2√π)` and `Φ(L) = φ_R / (2√π)`. -/
theorem sineGordon_topologicalCharge_eq {L φL φR : ℝ} (hL : 0 ≤ L) (Φ : ℝ → ℝ)
    (hΦ_cont : ContinuousOn Φ (Set.Icc 0 L))
    (hΦ_deriv : ∀ x ∈ Set.Ioo 0 L, HasDerivAt Φ (deriv Φ x) x)
    (hΦ_int : IntervalIntegrable (deriv Φ) MeasureTheory.volume 0 L)
    (h0 : Φ 0 = -φL / (2 * Real.sqrt Real.pi))
    (hLval : Φ L = φR / (2 * Real.sqrt Real.pi)) :
    (1 / Real.sqrt Real.pi) * ∫ x in (0 : ℝ)..L, deriv Φ x = (φL + φR) / (2 * Real.pi) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hΦ_cont hΦ_deriv hΦ_int, hLval, h0]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hsn : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc (1 / Real.sqrt Real.pi) * (φR / (2 * Real.sqrt Real.pi) - -φL / (2 * Real.sqrt Real.pi))
      = (φL + φR) / (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by field_simp [hsn]; ring
    _ = (φL + φR) / (2 * Real.pi) := by rw [hsq]

/-! ### 3. One-particle Massive Thirring wavefunction and Bethe equation -/

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hmul : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (c * (x : ℂ))).scomp x hmul

/-- First right-moving plane-wave component `Y_{1β}^R(x)` from Eq. (\ref{1pansatz}). -/
def mtWaveR1 (β m₀ : ℂ) (x : ℝ) : ℂ :=
  -Complex.I * Complex.exp (-β / 2) * Complex.exp (-Complex.I * m₀ * (x : ℂ) * Complex.sinh β)

/-- Unfolding lemma for `mtWaveR1`. -/
theorem mtWaveR1_def (β m₀ : ℂ) (x : ℝ) :
    mtWaveR1 β m₀ x = -Complex.I * Complex.exp (-β / 2) *
      Complex.exp (-Complex.I * m₀ * (x : ℂ) * Complex.sinh β) := by rfl

/-- Second right-moving plane-wave component `Y_{2β}^R(x)` from Eq. (\ref{1pansatz}). -/
def mtWaveR2 (β m₀ : ℂ) (x : ℝ) : ℂ :=
  Complex.I * Complex.exp (β / 2) * Complex.exp (Complex.I * m₀ * (x : ℂ) * Complex.sinh β)

/-- Unfolding lemma for `mtWaveR2`. -/
theorem mtWaveR2_def (β m₀ : ℂ) (x : ℝ) :
    mtWaveR2 β m₀ x = Complex.I * Complex.exp (β / 2) *
      Complex.exp (Complex.I * m₀ * (x : ℂ) * Complex.sinh β) := by rfl

/-- First left-moving plane-wave component `Y_{1β}^L(x)` from Eq. (\ref{1pansatz}). -/
def mtWaveL1 (β m₀ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (β / 2) * Complex.exp (-Complex.I * m₀ * (x : ℂ) * Complex.sinh β)

/-- Unfolding lemma for `mtWaveL1`. -/
theorem mtWaveL1_def (β m₀ : ℂ) (x : ℝ) :
    mtWaveL1 β m₀ x =
      Complex.exp (β / 2) * Complex.exp (-Complex.I * m₀ * (x : ℂ) * Complex.sinh β) := by rfl

/-- Second left-moving plane-wave component `Y_{2β}^L(x)` from Eq. (\ref{1pansatz}). -/
def mtWaveL2 (β m₀ : ℂ) (x : ℝ) : ℂ :=
  -Complex.exp (-β / 2) * Complex.exp (Complex.I * m₀ * (x : ℂ) * Complex.sinh β)

/-- Unfolding lemma for `mtWaveL2`. -/
theorem mtWaveL2_def (β m₀ : ℂ) (x : ℝ) :
    mtWaveL2 β m₀ x =
      -Complex.exp (-β / 2) * Complex.exp (Complex.I * m₀ * (x : ℂ) * Complex.sinh β) := by rfl

/-- Right-moving one-particle Bethe wavefunction amplitude `χ_β^R(x)` (bulk plane-wave form). -/
def chi1pR (A₁ A₂ β m₀ : ℂ) (x : ℝ) : ℂ :=
  A₁ * mtWaveR1 β m₀ x + A₂ * mtWaveR2 β m₀ x

/-- Unfolding lemma for `chi1pR`. -/
theorem chi1pR_def (A₁ A₂ β m₀ : ℂ) (x : ℝ) :
    chi1pR A₁ A₂ β m₀ x = A₁ * mtWaveR1 β m₀ x + A₂ * mtWaveR2 β m₀ x := by rfl

/-- Left-moving one-particle Bethe wavefunction amplitude `χ_β^L(x)` (bulk plane-wave form). -/
def chi1pL (A₁ A₂ β m₀ : ℂ) (x : ℝ) : ℂ :=
  A₁ * mtWaveL1 β m₀ x + A₂ * mtWaveL2 β m₀ x

/-- Unfolding lemma for `chi1pL`. -/
theorem chi1pL_def (A₁ A₂ β m₀ : ℂ) (x : ℝ) :
    chi1pL A₁ A₂ β m₀ x = A₁ * mtWaveL1 β m₀ x + A₂ * mtWaveL2 β m₀ x := by rfl

private lemma hasDerivAt_mtWave_exp (a c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * Complex.exp (c * (t : ℂ)))
      (c * (a * Complex.exp (c * (x : ℂ)))) x :=
  ((hasDerivAt_cexp_mul_ofReal c x).const_mul a).congr_deriv (by ring)

private lemma hasDerivAt_mtWaveR1 (β m₀ : ℂ) (x : ℝ) :
    HasDerivAt (mtWaveR1 β m₀) (-Complex.I * m₀ * Complex.sinh β * mtWaveR1 β m₀ x) x := by
  convert hasDerivAt_mtWave_exp (-Complex.I * Complex.exp (-β / 2))
    (-Complex.I * m₀ * Complex.sinh β) x using 1 <;>
    [ext t; skip] <;> simp only [mtWaveR1_def, mul_right_comm (-Complex.I * m₀)]

private lemma hasDerivAt_mtWaveR2 (β m₀ : ℂ) (x : ℝ) :
    HasDerivAt (mtWaveR2 β m₀) (Complex.I * m₀ * Complex.sinh β * mtWaveR2 β m₀ x) x := by
  convert hasDerivAt_mtWave_exp (Complex.I * Complex.exp (β / 2))
    (Complex.I * m₀ * Complex.sinh β) x using 1 <;>
    [ext t; skip] <;> simp only [mtWaveR2_def, mul_right_comm (Complex.I * m₀)]

private lemma hasDerivAt_mtWaveL1 (β m₀ : ℂ) (x : ℝ) :
    HasDerivAt (mtWaveL1 β m₀) (-Complex.I * m₀ * Complex.sinh β * mtWaveL1 β m₀ x) x := by
  convert hasDerivAt_mtWave_exp (Complex.exp (β / 2))
    (-Complex.I * m₀ * Complex.sinh β) x using 1 <;>
    [ext t; skip] <;> simp only [mtWaveL1_def, mul_right_comm (-Complex.I * m₀)]

private lemma hasDerivAt_mtWaveL2 (β m₀ : ℂ) (x : ℝ) :
    HasDerivAt (mtWaveL2 β m₀) (Complex.I * m₀ * Complex.sinh β * mtWaveL2 β m₀ x) x := by
  convert hasDerivAt_mtWave_exp (-Complex.exp (-β / 2))
    (Complex.I * m₀ * Complex.sinh β) x using 1 <;>
    [ext t; skip] <;> simp only [mtWaveL2_def, mul_right_comm (Complex.I * m₀)]

private lemma csinh_eq (w : ℂ) : Complex.sinh w = (Complex.exp w - Complex.exp (-w)) / 2 :=
  (eq_div_iff two_ne_zero).mpr (by rw [mul_comm, Complex.two_sinh])

private lemma ccosh_eq (w : ℂ) : Complex.cosh w = (Complex.exp w + Complex.exp (-w)) / 2 :=
  (eq_div_iff two_ne_zero).mpr (by rw [mul_comm, Complex.two_cosh])

private lemma sinh_exp_half (β : ℂ) :
    (Complex.sinh β * Complex.exp (-β / 2) - Complex.exp (β / 2) =
      -Complex.cosh β * Complex.exp (-β / 2)) ∧
    (Complex.sinh β * Complex.exp (β / 2) + Complex.exp (-β / 2) =
      Complex.cosh β * Complex.exp (β / 2)) := by
  have h1 : Complex.exp β = Complex.exp (β / 2) * Complex.exp (β / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-β) = Complex.exp (-β / 2) * Complex.exp (-β / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h3 : Complex.exp (β / 2) * Complex.exp (-β / 2) = 1 := by
    rw [← Complex.exp_add, show β / 2 + -β / 2 = 0 by ring, Complex.exp_zero]
  rw [csinh_eq, ccosh_eq, h1, h2]
  exact ⟨by linear_combination Complex.exp (β / 2) * h3,
    by linear_combination -Complex.exp (-β / 2) * h3⟩

private lemma mtWave_dirac_R1 (β m₀ : ℂ) (x : ℝ) :
    -Complex.I * (-Complex.I * m₀ * Complex.sinh β * mtWaveR1 β m₀ x) -
        Complex.I * m₀ * mtWaveL1 β m₀ x = m₀ * Complex.cosh β * mtWaveR1 β m₀ x := by
  simp only [mtWaveR1_def, mtWaveL1_def]
  set e := Complex.exp (-Complex.I * m₀ * (x : ℂ) * Complex.sinh β)
  linear_combination Complex.I * m₀ * e * (sinh_exp_half β).1 -
    Complex.I * m₀ * Complex.sinh β * Complex.exp (-β / 2) * e * Complex.I_sq

private lemma mtWave_dirac_R2 (β m₀ : ℂ) (x : ℝ) :
    -Complex.I * (Complex.I * m₀ * Complex.sinh β * mtWaveR2 β m₀ x) -
        Complex.I * m₀ * mtWaveL2 β m₀ x = m₀ * Complex.cosh β * mtWaveR2 β m₀ x := by
  simp only [mtWaveR2_def, mtWaveL2_def]
  set e := Complex.exp (Complex.I * m₀ * (x : ℂ) * Complex.sinh β)
  linear_combination Complex.I * m₀ * e * (sinh_exp_half β).2 -
    Complex.I * m₀ * Complex.sinh β * Complex.exp (β / 2) * e * Complex.I_sq

private lemma mtWave_dirac_L1 (β m₀ : ℂ) (x : ℝ) :
    Complex.I * (-Complex.I * m₀ * Complex.sinh β * mtWaveL1 β m₀ x) +
        Complex.I * m₀ * mtWaveR1 β m₀ x = m₀ * Complex.cosh β * mtWaveL1 β m₀ x := by
  simp only [mtWaveL1_def, mtWaveR1_def]
  set e := Complex.exp (-Complex.I * m₀ * (x : ℂ) * Complex.sinh β)
  linear_combination m₀ * e * (sinh_exp_half β).2 -
    m₀ * e * (Complex.sinh β * Complex.exp (β / 2) + Complex.exp (-β / 2)) * Complex.I_sq

private lemma mtWave_dirac_L2 (β m₀ : ℂ) (x : ℝ) :
    Complex.I * (Complex.I * m₀ * Complex.sinh β * mtWaveL2 β m₀ x) +
        Complex.I * m₀ * mtWaveR2 β m₀ x = m₀ * Complex.cosh β * mtWaveL2 β m₀ x := by
  simp only [mtWaveL2_def, mtWaveR2_def]
  set e := Complex.exp (Complex.I * m₀ * (x : ℂ) * Complex.sinh β)
  linear_combination m₀ * e * (sinh_exp_half β).1 -
    m₀ * e * (Complex.sinh β * Complex.exp (-β / 2) - Complex.exp (β / 2)) * Complex.I_sq

/-- Right-chiral component of the one-particle Dirac eigenvalue equation (`Eq. (\ref{1peq})`). -/
theorem oneParticle_dirac_R (A₁ A₂ β m₀ E : ℂ) (x : ℝ) :
    (-Complex.I * deriv (chi1pR A₁ A₂ β m₀) x - E * chi1pR A₁ A₂ β m₀ x) -
        Complex.I * m₀ * chi1pL A₁ A₂ β m₀ x = (m₀ * Complex.cosh β - E) * chi1pR A₁ A₂ β m₀ x := by
  have hd := ((hasDerivAt_mtWaveR1 β m₀ x).const_mul A₁).fun_add
    ((hasDerivAt_mtWaveR2 β m₀ x).const_mul A₂)
  rw [show chi1pR A₁ A₂ β m₀ = _ from funext (chi1pR_def A₁ A₂ β m₀), hd.deriv, chi1pL_def]
  dsimp only
  linear_combination A₁ * mtWave_dirac_R1 β m₀ x + A₂ * mtWave_dirac_R2 β m₀ x

/-- Left-chiral component of the one-particle Dirac eigenvalue equation (`Eq. (\ref{1peq})`). -/
theorem oneParticle_dirac_L (A₁ A₂ β m₀ E : ℂ) (x : ℝ) :
    (Complex.I * deriv (chi1pL A₁ A₂ β m₀) x - E * chi1pL A₁ A₂ β m₀ x) +
        Complex.I * m₀ * chi1pR A₁ A₂ β m₀ x = (m₀ * Complex.cosh β - E) * chi1pL A₁ A₂ β m₀ x := by
  have hd := ((hasDerivAt_mtWaveL1 β m₀ x).const_mul A₁).fun_add
    ((hasDerivAt_mtWaveL2 β m₀ x).const_mul A₂)
  rw [show chi1pL A₁ A₂ β m₀ = _ from funext (chi1pL_def A₁ A₂ β m₀), hd.deriv, chi1pR_def]
  dsimp only
  linear_combination A₁ * mtWave_dirac_L1 β m₀ x + A₂ * mtWave_dirac_L2 β m₀ x

private lemma cexp_pi_div_two_mul_I :
    Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]; simp

private lemma cexp_neg_pi_div_two_mul_I :
    Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)) = -Complex.I := by
  rw [show -Complex.I * (Real.pi / 2 : ℂ) = ↑(-(Real.pi / 2)) * Complex.I by
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]; ring,
    Complex.exp_mul_I]; simp

private lemma two_exp_cosh_sub (β θ : ℂ) :
    2 * Complex.exp θ * Complex.cosh (β / 2 - θ) =
      Complex.exp (β / 2) + Complex.exp (2 * θ) * Complex.exp (-β / 2) := by
  rw [ccosh_eq, show 2 * Complex.exp θ * ((Complex.exp (β / 2 - θ) +
      Complex.exp (-(β / 2 - θ))) / 2) = Complex.exp θ * Complex.exp (β / 2 - θ) +
      Complex.exp θ * Complex.exp (-(β / 2 - θ)) by ring,
    ← Complex.exp_add, ← Complex.exp_add, show θ + (β / 2 - θ) = β / 2 by ring,
    show θ + -(β / 2 - θ) = 2 * θ + -β / 2 by ring, Complex.exp_add]

private lemma two_exp_cosh_add (β θ : ℂ) :
    2 * Complex.exp θ * Complex.cosh (β / 2 + θ) =
      Complex.exp (-β / 2) + Complex.exp (2 * θ) * Complex.exp (β / 2) := by
  rw [ccosh_eq, show 2 * Complex.exp θ * ((Complex.exp (β / 2 + θ) +
      Complex.exp (-(β / 2 + θ))) / 2) = Complex.exp θ * Complex.exp (β / 2 + θ) +
      Complex.exp θ * Complex.exp (-(β / 2 + θ)) by ring,
    ← Complex.exp_add, ← Complex.exp_add, show θ + (β / 2 + θ) = 2 * θ + β / 2 by ring,
    show θ + -(β / 2 + θ) = -β / 2 by ring, Complex.exp_add, add_comm]

/-- Left boundary condition at `x = 0` is equivalent to the amplitude ratio relation. -/
theorem oneParticle_bc_left_iff (A₁ A₂ β m₀ φ : ℂ) :
    chi1pL A₁ A₂ β m₀ 0 = Complex.exp (Complex.I * φ) * chi1pR A₁ A₂ β m₀ 0 ↔
      A₁ * Complex.cosh ((β - Complex.I * φ - Complex.I * (Real.pi / 2)) / 2) =
        A₂ * Complex.cosh ((β + Complex.I * φ + Complex.I * (Real.pi / 2)) / 2) := by
  simp only [chi1pL_def, chi1pR_def, mtWaveL1_def, mtWaveL2_def, mtWaveR1_def, mtWaveR2_def,
    Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  set θ : ℂ := Complex.I * (φ + (Real.pi / 2 : ℂ)) / 2
  have hθ_ne : 2 * Complex.exp θ ≠ 0 := mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  have he2 : Complex.exp (2 * θ) = Complex.I * Complex.exp (Complex.I * φ) := by
    rw [show 2 * θ = Complex.I * (Real.pi / 2 : ℂ) + Complex.I * φ by dsimp [θ]; ring,
      Complex.exp_add, cexp_pi_div_two_mul_I]
  have hc1 : 2 * Complex.exp θ *
      Complex.cosh ((β - Complex.I * φ - Complex.I * (Real.pi / 2)) / 2) =
      Complex.exp (β / 2) + Complex.I * Complex.exp (Complex.I * φ) * Complex.exp (-β / 2) := by
    rw [show (β - Complex.I * φ - Complex.I * (Real.pi / 2)) / 2 = β / 2 - θ by dsimp [θ]; ring,
      two_exp_cosh_sub, he2]
  have hc2 : 2 * Complex.exp θ *
      Complex.cosh ((β + Complex.I * φ + Complex.I * (Real.pi / 2)) / 2) =
      Complex.exp (-β / 2) + Complex.I * Complex.exp (Complex.I * φ) * Complex.exp (β / 2) := by
    rw [show (β + Complex.I * φ + Complex.I * (Real.pi / 2)) / 2 = β / 2 + θ by dsimp [θ]; ring,
      two_exp_cosh_add, he2]
  refine ⟨fun h ↦ mul_left_cancel₀ hθ_ne (by linear_combination h + A₁ * hc1 - A₂ * hc2),
    fun h ↦ by linear_combination (2 * Complex.exp θ) * h - A₁ * hc1 + A₂ * hc2⟩

/-- Right boundary condition at `x = L` is equivalent to the amplitude ratio relation. -/
theorem oneParticle_bc_right_iff (A₁ A₂ β m₀ φ' : ℂ) (L : ℝ) :
    chi1pL A₁ A₂ β m₀ L = -Complex.exp (-Complex.I * φ') * chi1pR A₁ A₂ β m₀ L ↔
      A₁ * Complex.exp (-Complex.I * m₀ * L * Complex.sinh β) *
          Complex.cosh ((β + Complex.I * φ' + Complex.I * (Real.pi / 2)) / 2) =
        A₂ * Complex.exp (Complex.I * m₀ * L * Complex.sinh β) *
          Complex.cosh ((β - Complex.I * φ' - Complex.I * (Real.pi / 2)) / 2) := by
  simp only [chi1pL_def, chi1pR_def, mtWaveL1_def, mtWaveL2_def, mtWaveR1_def, mtWaveR2_def]
  set θ' : ℂ := Complex.I * (φ' + (Real.pi / 2 : ℂ)) / 2
  have hθ_ne : 2 * Complex.exp (-θ') ≠ 0 := mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  have he2 : Complex.exp (2 * (-θ')) = -Complex.I * Complex.exp (-Complex.I * φ') := by
    rw [show 2 * (-θ') = -Complex.I * (Real.pi / 2 : ℂ) + -Complex.I * φ' by dsimp [θ']; ring,
      Complex.exp_add, cexp_neg_pi_div_two_mul_I]
  have hc1 : 2 * Complex.exp (-θ') *
      Complex.cosh ((β + Complex.I * φ' + Complex.I * (Real.pi / 2)) / 2) =
      Complex.exp (β / 2) - Complex.I * Complex.exp (-Complex.I * φ') * Complex.exp (-β / 2) := by
    rw [show (β + Complex.I * φ' + Complex.I * (Real.pi / 2)) / 2 = β / 2 - (-θ') by
      dsimp [θ']; ring, two_exp_cosh_sub, he2]; ring
  have hc2 : 2 * Complex.exp (-θ') *
      Complex.cosh ((β - Complex.I * φ' - Complex.I * (Real.pi / 2)) / 2) =
      Complex.exp (-β / 2) - Complex.I * Complex.exp (-Complex.I * φ') * Complex.exp (β / 2) := by
    rw [show (β - Complex.I * φ' - Complex.I * (Real.pi / 2)) / 2 = β / 2 + (-θ') by
      dsimp [θ']; ring, two_exp_cosh_add, he2]; ring
  set eM := Complex.exp (-Complex.I * m₀ * L * Complex.sinh β)
  set eP := Complex.exp (Complex.I * m₀ * L * Complex.sinh β)
  refine ⟨fun h ↦ mul_left_cancel₀ hθ_ne (by linear_combination h + A₁ * eM * hc1 - A₂ * eP * hc2),
    fun h ↦ by linear_combination (2 * Complex.exp (-θ')) * h - A₁ * eM * hc1 + A₂ * eP * hc2⟩

/-- Eliminating `(A₁, A₂)` from the `x = 0` and `x = L` boundary conditions yields the
one-particle Bethe equation. -/
theorem oneParticle_betheEq_of_bc {A₁ A₂ β m₀ φ φ' : ℂ} {L : ℝ}
    (hA : A₁ ≠ 0 ∨ A₂ ≠ 0)
    (hden₀ : Complex.cosh ((β - Complex.I * φ - Complex.I * (Real.pi / 2)) / 2) ≠ 0)
    (hdenL : Complex.cosh ((β - Complex.I * φ' - Complex.I * (Real.pi / 2)) / 2) ≠ 0)
    (h0 : chi1pL A₁ A₂ β m₀ 0 = Complex.exp (Complex.I * φ) * chi1pR A₁ A₂ β m₀ 0)
    (hL : chi1pL A₁ A₂ β m₀ L = -Complex.exp (-Complex.I * φ') * chi1pR A₁ A₂ β m₀ L) :
    Complex.exp (2 * Complex.I * m₀ * L * Complex.sinh β) =
      (Complex.cosh ((β + Complex.I * φ + Complex.I * (Real.pi / 2)) / 2) /
          Complex.cosh ((β - Complex.I * φ - Complex.I * (Real.pi / 2)) / 2)) *
        (Complex.cosh ((β + Complex.I * φ' + Complex.I * (Real.pi / 2)) / 2) /
          Complex.cosh ((β - Complex.I * φ' - Complex.I * (Real.pi / 2)) / 2)) := by
  have hbc0 := (oneParticle_bc_left_iff A₁ A₂ β m₀ φ).mp h0
  have hbcL := (oneParticle_bc_right_iff A₁ A₂ β m₀ φ' L).mp hL
  have hA2 : A₂ ≠ 0 := fun h2 ↦ by
    rw [h2, zero_mul] at hbc0
    rcases mul_eq_zero.mp hbc0 with h1 | hc
    · exact hA.elim (fun h ↦ h h1) (fun h ↦ h h2)
    · exact hden₀ hc
  set cL0 := Complex.cosh ((β - Complex.I * φ - Complex.I * (Real.pi / 2)) / 2)
  set cL1 := Complex.cosh ((β + Complex.I * φ + Complex.I * (Real.pi / 2)) / 2)
  set cR0 := Complex.cosh ((β - Complex.I * φ' - Complex.I * (Real.pi / 2)) / 2)
  set cR1 := Complex.cosh ((β + Complex.I * φ' + Complex.I * (Real.pi / 2)) / 2)
  set eM := Complex.exp (-Complex.I * m₀ * L * Complex.sinh β)
  set eP := Complex.exp (Complex.I * m₀ * L * Complex.sinh β)
  have hexp_split : Complex.exp (2 * Complex.I * m₀ * L * Complex.sinh β) = eP / eM := by
    rw [div_eq_mul_inv, show eM⁻¹ = eP by dsimp [eM, eP]; rw [← Complex.exp_neg]; congr 1; ring]
    dsimp [eP]; rw [← Complex.exp_add]; congr 1; ring
  rw [hexp_split]
  change eP / eM = (cL1 / cL0) * (cR1 / cR0)
  rw [div_mul_div_comm, div_eq_div_iff (Complex.exp_ne_zero _) (mul_ne_zero hden₀ hdenL)]
  exact mul_left_cancel₀ hA2 (by linear_combination -cL0 * hbcL + eM * cR1 * hbc0)

private lemma cosh_add_pi_div_two_mul_I (z : ℂ) :
    Complex.cosh (z + Complex.I * (Real.pi / 2 : ℂ)) = Complex.I * Complex.sinh z := by
  rw [Complex.cosh_add, mul_comm Complex.I, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp [mul_comm]

private lemma cosh_sub_pi_div_two_mul_I (z : ℂ) :
    Complex.cosh (z - Complex.I * (Real.pi / 2 : ℂ)) = -Complex.I * Complex.sinh z := by
  rw [Complex.cosh_sub, mul_comm Complex.I, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp [mul_comm]

/-- Substituting `OBC` phases `(φ, φ') = obcPhases u φL φR` into the one-particle boundary factor
product recovers the `N = 1` `BEMT` (`cosh`) Bethe equation RHS. -/
theorem oneParticle_obc_rhs (β : ℂ) (u φL φR : ℝ) :
    let φ : ℂ := ((obcPhases u φL φR).1 : ℂ)
    let φ' : ℂ := ((obcPhases u φL φR).2 : ℂ)
    (Complex.cosh ((β + Complex.I * φ + Complex.I * (Real.pi / 2)) / 2) /
        Complex.cosh ((β - Complex.I * φ - Complex.I * (Real.pi / 2)) / 2)) *
      (Complex.cosh ((β + Complex.I * φ' + Complex.I * (Real.pi / 2)) / 2) /
        Complex.cosh ((β - Complex.I * φ' - Complex.I * (Real.pi / 2)) / 2)) =
    (Complex.cosh ((β + Complex.I * φL + Complex.I * u) / 2) /
        Complex.cosh ((β - Complex.I * φL - Complex.I * u) / 2)) *
      (Complex.cosh ((β + Complex.I * φR + Complex.I * u) / 2) /
        Complex.cosh ((β - Complex.I * φR - Complex.I * u) / 2)) := by
  simp only [obcPhases_def, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  congr 2 <;> congr 1 <;> congr 1 <;> ring

/-- Substituting dual `OBC` phases `(φ, φ') = dualObcPhases u φL φR` into the one-particle boundary
factor product recovers the `N = 1` `BEMTtr` (`sinh`) Bethe equation RHS (`(-1) * (-1) = +1`). -/
theorem oneParticle_dualObc_rhs (β : ℂ) (u φL φR : ℝ) :
    let φ : ℂ := ((dualObcPhases u φL φR).1 : ℂ)
    let φ' : ℂ := ((dualObcPhases u φL φR).2 : ℂ)
    (Complex.cosh ((β + Complex.I * φ + Complex.I * (Real.pi / 2)) / 2) /
        Complex.cosh ((β - Complex.I * φ - Complex.I * (Real.pi / 2)) / 2)) *
      (Complex.cosh ((β + Complex.I * φ' + Complex.I * (Real.pi / 2)) / 2) /
        Complex.cosh ((β - Complex.I * φ' - Complex.I * (Real.pi / 2)) / 2)) =
    (Complex.sinh ((β + Complex.I * φL + Complex.I * u) / 2) /
        Complex.sinh ((β - Complex.I * φL - Complex.I * u) / 2)) *
      (Complex.sinh ((β + Complex.I * φR + Complex.I * u) / 2) /
        Complex.sinh ((β - Complex.I * φR - Complex.I * u) / 2)) := by
  simp only [dualObcPhases_def, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hp : ∀ ψ : ℝ, (β + Complex.I * (ψ + u + Real.pi / 2) + Complex.I * (Real.pi / 2)) / 2 =
      (β + Complex.I * ψ + Complex.I * u) / 2 + Complex.I * (Real.pi / 2 : ℂ) := fun _ ↦ by ring
  have hm : ∀ ψ : ℝ, (β - Complex.I * (ψ + u + Real.pi / 2) - Complex.I * (Real.pi / 2)) / 2 =
      (β - Complex.I * ψ - Complex.I * u) / 2 - Complex.I * (Real.pi / 2 : ℂ) := fun _ ↦ by ring
  rw [hp φL, hm φL, hp φR, hm φR, cosh_add_pi_div_two_mul_I, cosh_sub_pi_div_two_mul_I,
    cosh_add_pi_div_two_mul_I, cosh_sub_pi_div_two_mul_I]
  field_simp [Complex.I_ne_zero]

/-! ### 4. Two-particle wavefunction, bulk PDE erratum, antisymmetry, and Bethe scattering -/

/-- Heaviside step function with midpoint value `θ(0) = 1 / 2` (`PRB.tex:493`). -/
def heaviside (x : ℝ) : ℂ := if 0 < x then 1 else if x = 0 then 1 / 2 else 0

/-- Unfolding lemma for `heaviside`. -/
theorem heaviside_def (x : ℝ) :
    heaviside x = if 0 < x then 1 else if x = 0 then 1 / 2 else 0 := by rfl

/-- Value of `heaviside` on positive reals. -/
@[simp]
theorem heaviside_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 := by simp [heaviside_def, hx]

/-- Value of `heaviside` on negative reals. -/
@[simp]
theorem heaviside_neg {x : ℝ} (hx : x < 0) : heaviside x = 0 := by
  simp [heaviside_def, hx.not_gt, hx.ne]

/-- Midpoint value `heaviside 0 = 1 / 2`. -/
@[simp]
theorem heaviside_zero : heaviside 0 = 1 / 2 := by simp [heaviside_def]

/-- Unified single-particle plane-wave component `Y_{δβ}^α(x)` (`α = false` for `R`, `true`
for `L`; `δ = 0` for `1`, `1` for `2`). -/
def mtWave (β m₀ : ℂ) (δ : Fin 2) (α : Bool) (x : ℝ) : ℂ :=
  match δ, α with
  | 0, false => mtWaveR1 β m₀ x
  | 1, false => mtWaveR2 β m₀ x
  | 0, true => mtWaveL1 β m₀ x
  | 1, true => mtWaveL2 β m₀ x

/-- Unfolding lemma for `mtWave`. -/
theorem mtWave_def (β m₀ : ℂ) (δ : Fin 2) (α : Bool) (x : ℝ) :
    mtWave β m₀ δ α x =
      match δ, α with
      | 0, false => mtWaveR1 β m₀ x
      | 1, false => mtWaveR2 β m₀ x
      | 0, true => mtWaveL1 β m₀ x
      | 1, true => mtWaveL2 β m₀ x := by rfl

/-- Specialization `mtWave β m₀ 0 false = mtWaveR1 β m₀`. -/
@[simp] theorem mtWave_zero_false (β m₀ : ℂ) (x : ℝ) :
    mtWave β m₀ 0 false x = mtWaveR1 β m₀ x := by rfl

/-- Specialization `mtWave β m₀ 1 false = mtWaveR2 β m₀`. -/
@[simp] theorem mtWave_one_false (β m₀ : ℂ) (x : ℝ) :
    mtWave β m₀ 1 false x = mtWaveR2 β m₀ x := by rfl

/-- Specialization `mtWave β m₀ 0 true = mtWaveL1 β m₀`. -/
@[simp] theorem mtWave_zero_true (β m₀ : ℂ) (x : ℝ) :
    mtWave β m₀ 0 true x = mtWaveL1 β m₀ x := by rfl

/-- Specialization `mtWave β m₀ 1 true = mtWaveL2 β m₀`. -/
@[simp] theorem mtWave_one_true (β m₀ : ℂ) (x : ℝ) :
    mtWave β m₀ 1 true x = mtWaveL2 β m₀ x := by rfl

private lemma hasDerivAt_mtWave (β m₀ : ℂ) (δ : Fin 2) (α : Bool) (x : ℝ) :
    HasDerivAt (mtWave β m₀ δ α)
      ((if δ = 0 then -1 else 1) * Complex.I * m₀ * Complex.sinh β * mtWave β m₀ δ α x) x := by
  fin_cases δ <;> cases α
  · exact (hasDerivAt_mtWaveR1 β m₀ x).congr_deriv (by simp [mtWaveR1_def])
  · exact (hasDerivAt_mtWaveL1 β m₀ x).congr_deriv (by simp [mtWaveL1_def])
  · exact (hasDerivAt_mtWaveR2 β m₀ x).congr_deriv (by simp [mtWaveR2_def])
  · exact (hasDerivAt_mtWaveL2 β m₀ x).congr_deriv (by simp [mtWaveL2_def])

private lemma mtWave_dirac_R (β m₀ : ℂ) (δ : Fin 2) (x : ℝ) :
    -Complex.I * ((if δ = 0 then -1 else 1) * Complex.I * m₀ * Complex.sinh β *
        mtWave β m₀ δ false x) - Complex.I * m₀ * mtWave β m₀ δ true x =
      m₀ * Complex.cosh β * mtWave β m₀ δ false x := by
  fin_cases δ <;> [simpa using mtWave_dirac_R1 β m₀ x; simpa using mtWave_dirac_R2 β m₀ x]

private lemma mtWave_dirac_L (β m₀ : ℂ) (δ : Fin 2) (x : ℝ) :
    Complex.I * ((if δ = 0 then -1 else 1) * Complex.I * m₀ * Complex.sinh β *
        mtWave β m₀ δ true x) + Complex.I * m₀ * mtWave β m₀ δ false x =
      m₀ * Complex.cosh β * mtWave β m₀ δ true x := by
  fin_cases δ <;> [simpa using mtWave_dirac_L1 β m₀ x; simpa using mtWave_dirac_L2 β m₀ x]

/-- Ordered two-particle amplitude `Υ^{α₁ α₂}(x₁, x₂)` using `A₁₂` for `x₁ < x₂` and `A₂₁` for
`x₁ > x₂`. -/
def twoParticleUnsym (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    mtWave β₁ m₀ i α₁ x₁ * mtWave β₂ m₀ j α₂ x₂ *
      (A₁₂ i j * heaviside (x₂ - x₁) + A₂₁ i j * heaviside (x₁ - x₂))

/-- Unfolding lemma for `twoParticleUnsym`. -/
theorem twoParticleUnsym_def (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) :
    twoParticleUnsym A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ =
      ∑ i : Fin 2, ∑ j : Fin 2,
        mtWave β₁ m₀ i α₁ x₁ * mtWave β₂ m₀ j α₂ x₂ *
          (A₁₂ i j * heaviside (x₂ - x₁) + A₂₁ i j * heaviside (x₁ - x₂)) := by rfl

/-- Properly antisymmetrized two-particle wavefunction
`𝒜 Υ^{α₁ α₂}(x₁, x₂) = Υ^{α₁ α₂}(x₁, x₂) - Υ^{α₂ α₁}(x₂, x₁)` (`PRB.tex:523`). -/
def twoParticleWave (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) : ℂ :=
  twoParticleUnsym A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ -
    twoParticleUnsym A₁₂ A₂₁ β₁ β₂ m₀ α₂ α₁ x₂ x₁

/-- Unfolding lemma for `twoParticleWave`. -/
theorem twoParticleWave_def (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) :
    twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ =
      twoParticleUnsym A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ -
        twoParticleUnsym A₁₂ A₂₁ β₁ β₂ m₀ α₂ α₁ x₂ x₁ := by rfl

/-- Literal bulk ansatz written at `PRB.tex:545` with the Heaviside ordering factors placed
outside the antisymmetrization. -/
def twoParticleWaveNaiveL545 (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (mtWave β₁ m₀ i α₁ x₁ * mtWave β₂ m₀ j α₂ x₂ -
      mtWave β₁ m₀ i α₂ x₂ * mtWave β₂ m₀ j α₁ x₁) *
      (A₁₂ i j * heaviside (x₁ - x₂) + A₂₁ i j * heaviside (x₂ - x₁))

/-- Unfolding lemma for `twoParticleWaveNaiveL545`. -/
theorem twoParticleWaveNaiveL545_def (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) :
    twoParticleWaveNaiveL545 A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (mtWave β₁ m₀ i α₁ x₁ * mtWave β₂ m₀ j α₂ x₂ -
          mtWave β₁ m₀ i α₂ x₂ * mtWave β₂ m₀ j α₁ x₁) *
          (A₁₂ i j * heaviside (x₁ - x₂) + A₂₁ i j * heaviside (x₂ - x₁)) := by rfl

/-- Exact fermionic antisymmetry of `twoParticleWave`. -/
theorem twoParticleWave_antisymm (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) :
    twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ =
      -twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ α₂ α₁ x₂ x₁ := by
  rw [twoParticleWave_def, twoParticleWave_def]; ring

/-- Antisymmetry defect of `twoParticleWaveNaiveL545` for `x₁ ≠ x₂`. -/
theorem twoParticleWaveNaiveL545_add_swap (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂) :
    twoParticleWaveNaiveL545 A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ +
        twoParticleWaveNaiveL545 A₁₂ A₂₁ β₁ β₂ m₀ α₂ α₁ x₂ x₁ =
      (if x₁ < x₂ then (-1 : ℂ) else 1) * ∑ i : Fin 2, ∑ j : Fin 2,
        (A₁₂ i j - A₂₁ i j) * (mtWave β₁ m₀ i α₁ x₁ * mtWave β₂ m₀ j α₂ x₂ -
          mtWave β₁ m₀ i α₂ x₂ * mtWave β₂ m₀ j α₁ x₁) := by
  simp only [twoParticleWaveNaiveL545_def, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.sum_univ_two]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), heaviside_neg (sub_neg.mpr hlt),
      heaviside_pos (sub_pos.mpr hlt)]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hgt)),
      heaviside_pos (sub_pos.mpr hgt), heaviside_neg (sub_neg.mpr hgt)]; ring

/-- Case-1 disproof (`PRB.tex:545`): whenever `x₁ ≠ x₂` and the weighted antisymmetrized
spinor factor is nonzero, `twoParticleWaveNaiveL545` fails fermionic antisymmetry. -/
theorem twoParticleWaveNaiveL545_not_antisymm_of (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂)
    (hsum : ∑ i : Fin 2, ∑ j : Fin 2, (A₁₂ i j - A₂₁ i j) *
      (mtWave β₁ m₀ i α₁ x₁ * mtWave β₂ m₀ j α₂ x₂ -
        mtWave β₁ m₀ i α₂ x₂ * mtWave β₂ m₀ j α₁ x₁) ≠ 0) :
    twoParticleWaveNaiveL545 A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ ≠
      -twoParticleWaveNaiveL545 A₁₂ A₂₁ β₁ β₂ m₀ α₂ α₁ x₂ x₁ := by
  intro heq
  have h0 : twoParticleWaveNaiveL545 A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ +
      twoParticleWaveNaiveL545 A₁₂ A₂₁ β₁ β₂ m₀ α₂ α₁ x₂ x₁ = 0 := by rw [heq]; ring
  rw [twoParticleWaveNaiveL545_add_swap A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ hne] at h0
  rcases mul_eq_zero.mp h0 with hs | hzero
  · split_ifs at hs <;> norm_num at hs
  · exact hsum hzero

/-- Case-1 disproof witness (`PRB.tex:545`): `twoParticleWaveNaiveL545` is not antisymmetric
for generic unequal ordered amplitudes `A₁₂ ≠ A₂₁`. -/
theorem twoParticleWaveNaiveL545_not_antisymm :
    ∃ (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ) (α₁ α₂ : Bool) (x₁ x₂ : ℝ),
      A₁₂ ≠ A₂₁ ∧
      twoParticleWaveNaiveL545 A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ ≠
        -twoParticleWaveNaiveL545 A₁₂ A₂₁ β₁ β₂ m₀ α₂ α₁ x₂ x₁ := by
  let A₁₂ : Fin 2 → Fin 2 → ℂ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨A₁₂, 0, Real.pi * Complex.I, 0, 0, false, true, 0, 1, fun h ↦ by
    simpa [A₁₂] using congrFun (congrFun h 0) 0, ?_⟩
  apply twoParticleWaveNaiveL545_not_antisymm_of A₁₂ 0 (Real.pi * Complex.I) 0 0 false true
    (by norm_num)
  simp only [Fin.sum_univ_two, Fin.isValue, Pi.zero_apply, sub_zero, mtWave_zero_false,
    mtWave_zero_true, mtWave_one_false, mtWave_one_true, mtWaveR1_def, mtWaveR2_def,
    mtWaveL1_def, mtWaveL2_def, A₁₂, and_self, ite_true, one_ne_zero, and_false, false_and,
    ite_false, zero_mul, add_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, one_mul]
  rw [show -(Real.pi * Complex.I) / 2 = -Complex.I * (Real.pi / 2 : ℂ) by ring,
    show Real.pi * Complex.I / 2 = Complex.I * (Real.pi / 2 : ℂ) by ring,
    cexp_neg_pi_div_two_mul_I, cexp_pi_div_two_mul_I]
  ring_nf; simp only [Complex.I_sq]; norm_num

/-- Single-ordering piecewise expression of the antisymmetrized two-particle wavefunction:
equals `twoParticleWave A₁₂ A₂₁` when `x₁ < x₂`, and with `A₁₂ ↔ A₂₁` when `x₁ > x₂`. -/
def twoParticleRegion (P Q : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (P i j * mtWave β₁ m₀ i α₁ x₁ * mtWave β₂ m₀ j α₂ x₂ -
      Q i j * mtWave β₁ m₀ i α₂ x₂ * mtWave β₂ m₀ j α₁ x₁)

/-- Unfolding lemma for `twoParticleRegion`. -/
theorem twoParticleRegion_def (P Q : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) :
    twoParticleRegion P Q β₁ β₂ m₀ α₁ α₂ x₁ x₂ =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (P i j * mtWave β₁ m₀ i α₁ x₁ * mtWave β₂ m₀ j α₂ x₂ -
          Q i j * mtWave β₁ m₀ i α₂ x₂ * mtWave β₂ m₀ j α₁ x₁) := by rfl

private lemma twoParticleWave_eq_region_lt {A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ} {β₁ β₂ m₀ : ℂ}
    {α₁ α₂ : Bool} {x₁ x₂ : ℝ} (hlt : x₁ < x₂) :
    twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ =
      twoParticleRegion A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ := by
  simp only [twoParticleWave_def, twoParticleUnsym_def, twoParticleRegion_def,
    heaviside_pos (sub_pos.mpr hlt), heaviside_neg (sub_neg.mpr hlt), mul_one, mul_zero,
    add_zero, zero_add, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma twoParticleWave_eq_region_gt {A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ} {β₁ β₂ m₀ : ℂ}
    {α₁ α₂ : Bool} {x₁ x₂ : ℝ} (hgt : x₂ < x₁) :
    twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ x₂ =
      twoParticleRegion A₂₁ A₁₂ β₁ β₂ m₀ α₁ α₂ x₁ x₂ := by
  simp only [twoParticleWave_def, twoParticleUnsym_def, twoParticleRegion_def,
    heaviside_pos (sub_pos.mpr hgt), heaviside_neg (sub_neg.mpr hgt), mul_one, mul_zero,
    add_zero, zero_add, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma deriv_region_x₁ (P Q : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) :
    deriv (fun t ↦ twoParticleRegion P Q β₁ β₂ m₀ α₁ α₂ t x₂) x₁ =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (P i j * ((if i = 0 then -1 else 1) * Complex.I * m₀ * Complex.sinh β₁ *
            mtWave β₁ m₀ i α₁ x₁) * mtWave β₂ m₀ j α₂ x₂ -
          Q i j * mtWave β₁ m₀ i α₂ x₂ *
            ((if j = 0 then -1 else 1) * Complex.I * m₀ * Complex.sinh β₂ *
              mtWave β₂ m₀ j α₁ x₁)) :=
  HasDerivAt.deriv <| by
    simp only [twoParticleRegion_def]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact ((((hasDerivAt_mtWave β₁ m₀ i α₁ x₁).const_mul (P i j)).mul_const _).sub
      ((hasDerivAt_mtWave β₂ m₀ j α₁ x₁).const_mul (Q i j * mtWave β₁ m₀ i α₂ x₂))).congr_deriv
      (by ring)

private lemma deriv_region_x₂ (P Q : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ : ℂ)
    (α₁ α₂ : Bool) (x₁ x₂ : ℝ) :
    deriv (fun t ↦ twoParticleRegion P Q β₁ β₂ m₀ α₁ α₂ x₁ t) x₂ =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (P i j * mtWave β₁ m₀ i α₁ x₁ *
            ((if j = 0 then -1 else 1) * Complex.I * m₀ * Complex.sinh β₂ *
              mtWave β₂ m₀ j α₂ x₂) -
          Q i j * ((if i = 0 then -1 else 1) * Complex.I * m₀ * Complex.sinh β₁ *
            mtWave β₁ m₀ i α₂ x₂) * mtWave β₂ m₀ j α₁ x₁) :=
  HasDerivAt.deriv <| by
    simp only [twoParticleRegion_def]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (((hasDerivAt_mtWave β₂ m₀ j α₂ x₂).const_mul (P i j * mtWave β₁ m₀ i α₁ x₁)).sub
      (((hasDerivAt_mtWave β₁ m₀ i α₂ x₂).const_mul (Q i j)).mul_const _)).congr_deriv (by ring)

private lemma twoParticle_deriv_eq_region {A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ} {β₁ β₂ m₀ : ℂ}
    {α₁ α₂ : Bool} {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂) :
    let P := if x₁ < x₂ then A₁₂ else A₂₁
    let Q := if x₁ < x₂ then A₂₁ else A₁₂
    deriv (fun t ↦ twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ t x₂) x₁ =
      deriv (fun t ↦ twoParticleRegion P Q β₁ β₂ m₀ α₁ α₂ t x₂) x₁ ∧
    deriv (fun t ↦ twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ α₁ α₂ x₁ t) x₂ =
      deriv (fun t ↦ twoParticleRegion P Q β₁ β₂ m₀ α₁ α₂ x₁ t) x₂ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    exact ⟨Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds hlt)
        fun _ ht ↦ twoParticleWave_eq_region_lt ht),
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hlt)
        fun _ ht ↦ twoParticleWave_eq_region_lt ht)⟩
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hgt))]
    exact ⟨Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hgt)
        fun _ ht ↦ twoParticleWave_eq_region_gt ht),
      Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds hgt)
        fun _ ht ↦ twoParticleWave_eq_region_gt ht)⟩

private lemma twoParticleRegion_bulk_PDEs (P Q : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ E₁ E₂ : ℂ)
    (hE : E₁ + E₂ = m₀ * Complex.cosh β₁ + m₀ * Complex.cosh β₂) (x₁ x₂ : ℝ) :
    let ψ := twoParticleRegion P Q β₁ β₂ m₀
    let d₁ (α₁ α₂ : Bool) := deriv (fun t ↦ ψ α₁ α₂ t x₂) x₁
    let d₂ (α₁ α₂ : Bool) := deriv (fun t ↦ ψ α₁ α₂ x₁ t) x₂
    ((-Complex.I * (d₁ false false + d₂ false false) - (E₁ + E₂) * ψ false false x₁ x₂) -
        Complex.I * m₀ * (ψ false true x₁ x₂ + ψ true false x₁ x₂) = 0) ∧
    ((Complex.I * (d₁ true true + d₂ true true) - (E₁ + E₂) * ψ true true x₁ x₂) +
        Complex.I * m₀ * (ψ false true x₁ x₂ + ψ true false x₁ x₂) = 0) ∧
    ((Complex.I * (d₁ true false - d₂ true false) - (E₁ + E₂) * ψ true false x₁ x₂) +
        Complex.I * m₀ * (-ψ true true x₁ x₂ + ψ false false x₁ x₂) = 0) ∧
    ((-Complex.I * (d₁ false true - d₂ false true) - (E₁ + E₂) * ψ false true x₁ x₂) +
        Complex.I * m₀ * (-ψ true true x₁ x₂ + ψ false false x₁ x₂) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [deriv_region_x₁, deriv_region_x₂, hE] <;>
    simp only [twoParticleRegion_def, mul_add, mul_sub, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum] <;>
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  · linear_combination P i j * mtWave β₂ m₀ j false x₂ * mtWave_dirac_R β₁ m₀ i x₁ +
      P i j * mtWave β₁ m₀ i false x₁ * mtWave_dirac_R β₂ m₀ j x₂ -
      Q i j * mtWave β₂ m₀ j false x₁ * mtWave_dirac_R β₁ m₀ i x₂ -
      Q i j * mtWave β₁ m₀ i false x₂ * mtWave_dirac_R β₂ m₀ j x₁
  · linear_combination P i j * mtWave β₂ m₀ j true x₂ * mtWave_dirac_L β₁ m₀ i x₁ +
      P i j * mtWave β₁ m₀ i true x₁ * mtWave_dirac_L β₂ m₀ j x₂ -
      Q i j * mtWave β₂ m₀ j true x₁ * mtWave_dirac_L β₁ m₀ i x₂ -
      Q i j * mtWave β₁ m₀ i true x₂ * mtWave_dirac_L β₂ m₀ j x₁
  · linear_combination P i j * mtWave β₂ m₀ j false x₂ * mtWave_dirac_L β₁ m₀ i x₁ +
      P i j * mtWave β₁ m₀ i true x₁ * mtWave_dirac_R β₂ m₀ j x₂ -
      Q i j * mtWave β₂ m₀ j true x₁ * mtWave_dirac_R β₁ m₀ i x₂ -
      Q i j * mtWave β₁ m₀ i false x₂ * mtWave_dirac_L β₂ m₀ j x₁
  · linear_combination P i j * mtWave β₂ m₀ j true x₂ * mtWave_dirac_R β₁ m₀ i x₁ +
      P i j * mtWave β₁ m₀ i false x₁ * mtWave_dirac_L β₂ m₀ j x₂ -
      Q i j * mtWave β₂ m₀ j false x₁ * mtWave_dirac_L β₁ m₀ i x₂ -
      Q i j * mtWave β₁ m₀ i true x₂ * mtWave_dirac_R β₂ m₀ j x₁

/-- Repaired bulk two-particle Dirac PDEs (`PRB.tex:532–536`) across all four chirality
channels `RR`, `LL` (with `+i(∂_{x₁} + ∂_{x₂})`), `LR`, and `RL` on `x₁ ≠ x₂`. -/
theorem twoParticle_bulk_PDEs (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ m₀ E₁ E₂ : ℂ)
    (hE : E₁ + E₂ = m₀ * Complex.cosh β₁ + m₀ * Complex.cosh β₂)
    {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂) :
    let ψ := twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀
    let d₁ (α₁ α₂ : Bool) := deriv (fun t ↦ ψ α₁ α₂ t x₂) x₁
    let d₂ (α₁ α₂ : Bool) := deriv (fun t ↦ ψ α₁ α₂ x₁ t) x₂
    ((-Complex.I * (d₁ false false + d₂ false false) - (E₁ + E₂) * ψ false false x₁ x₂) -
        Complex.I * m₀ * (ψ false true x₁ x₂ + ψ true false x₁ x₂) = 0) ∧
    ((Complex.I * (d₁ true true + d₂ true true) - (E₁ + E₂) * ψ true true x₁ x₂) +
        Complex.I * m₀ * (ψ false true x₁ x₂ + ψ true false x₁ x₂) = 0) ∧
    ((Complex.I * (d₁ true false - d₂ true false) - (E₁ + E₂) * ψ true false x₁ x₂) +
        Complex.I * m₀ * (-ψ true true x₁ x₂ + ψ false false x₁ x₂) = 0) ∧
    ((-Complex.I * (d₁ false true - d₂ false true) - (E₁ + E₂) * ψ false true x₁ x₂) +
        Complex.I * m₀ * (-ψ true true x₁ x₂ + ψ false false x₁ x₂) = 0) := by
  have hd (α₁ α₂ : Bool) := twoParticle_deriv_eq_region (A₁₂ := A₁₂) (A₂₁ := A₂₁)
    (β₁ := β₁) (β₂ := β₂) (m₀ := m₀) (α₁ := α₁) (α₂ := α₂) hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hd
    simpa [twoParticleWave_eq_region_lt hlt, (hd _ _).1, (hd _ _).2] using
      twoParticleRegion_bulk_PDEs A₁₂ A₂₁ β₁ β₂ m₀ E₁ E₂ hE x₁ x₂
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hgt))] at hd
    simpa [twoParticleWave_eq_region_gt hgt, (hd _ _).1, (hd _ _).2] using
      twoParticleRegion_bulk_PDEs A₂₁ A₁₂ β₁ β₂ m₀ E₁ E₂ hE x₁ x₂

/-- Case-1 disproof (`Eq. (2peq)`, `PRB.tex:534`): the literal `-i(∂_{x₁} + ∂_{x₂})` sign in
the `LL` channel fails for every nonzero mass `m₀ ≠ 0`. -/
theorem twoParticle_LL_literal_ne_zero {m₀ : ℂ} (hm₀ : m₀ ≠ 0) :
    ∃ (A₁₂ A₂₁ : Fin 2 → Fin 2 → ℂ) (β₁ β₂ : ℂ) (x₁ x₂ : ℝ), x₁ ≠ x₂ ∧
      (-Complex.I * (deriv (fun t ↦ twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ true true t x₂) x₁ +
          deriv (fun t ↦ twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ true true x₁ t) x₂) -
        (m₀ * Complex.cosh β₁ + m₀ * Complex.cosh β₂) *
          twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ true true x₁ x₂) +
        Complex.I * m₀ *
          (twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ false true x₁ x₂ +
            twoParticleWave A₁₂ A₂₁ β₁ β₂ m₀ true false x₁ x₂) ≠ 0 := by
  let A₁₂ : Fin 2 → Fin 2 → ℂ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨A₁₂, 0, 1, 1, 0, 1, by norm_num, fun hlit ↦ ?_⟩
  have hrep := (twoParticle_bulk_PDEs A₁₂ 0 1 1 m₀ (m₀ * Complex.cosh 1) (m₀ * Complex.cosh 1)
    rfl (x₁ := 0) (x₂ := 1) (by norm_num)).2.1
  have hd := twoParticle_deriv_eq_region (A₁₂ := A₁₂) (A₂₁ := 0)
    (β₁ := 1) (β₂ := 1) (m₀ := m₀) (α₁ := true) (α₂ := true) (x₁ := 0) (x₂ := 1) (by norm_num)
  simp only [ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num : (0 : ℝ) < 1) h)] at hd
  have hdiff : -2 * Complex.I *
      (deriv (fun t ↦ twoParticleRegion A₁₂ 0 1 1 m₀ true true t 1) 0 +
       deriv (fun t ↦ twoParticleRegion A₁₂ 0 1 1 m₀ true true 0 t) 1) = 0 := by
    dsimp only at hrep; rw [hd.1, hd.2] at hlit hrep; linear_combination hlit - hrep
  rw [deriv_region_x₁, deriv_region_x₂] at hdiff
  simp only [Fin.sum_univ_two, Fin.isValue, Pi.zero_apply, mtWave_zero_true, mtWaveL1_def,
    A₁₂, and_self, ite_true, one_ne_zero, and_false, false_and, ite_false,
    Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_one, one_mul, add_zero, sub_zero] at hdiff
  have hdiff' : m₀ * Complex.sinh (1 : ℂ) * Complex.exp (1 / 2 : ℂ) ^ 2 *
      Complex.exp (-(Complex.I * m₀ * Complex.sinh 1)) = 0 := by
    ring_nf at hdiff; simp only [Complex.I_sq] at hdiff
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination -hdiff)
  have hsinh_ne : Complex.sinh (1 : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr one_pos).ne'
  simp [hm₀, hsinh_ne, Complex.exp_ne_zero] at hdiff'


end Papers.arxiv_2506_19771

end
