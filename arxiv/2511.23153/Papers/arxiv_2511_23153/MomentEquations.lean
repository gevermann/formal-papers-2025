module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Koellermeier, Michael Redle, Manuel
   Torrilhon, "Moment Approximations to Magnetic Rotating Shallow Flows", arXiv:2511.23153,
   https://arxiv.org/abs/2511.23153. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_23153.LegendreBasis
public import Papers.arxiv_2511_23153.ReferenceModel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Arbitrary-Order Magnetic Rotating Shallow Water Moment Equations

This module formalizes the derivation of the arbitrary-order Magnetic Rotating Shallow Water
Moment Equations (MRSWME) from the vertically resolved reference model via shifted Legendre
polynomial expansions, together with:

1. Vertical coupling moment integrals for `hOmegaInt` and `hCInt`, including the Kronecker-delta
   correction and counterexample;
2. Arbitrary-order mean and moment quadratic fluxes `meanFluxQuad`, `momentFluxQuad`, and the
   unified vertical coupling right-hand side `momentCouplingRhs`, with the index-typo
   counterexample, zero-moment reduction, odd-moment parity vanishing, and zeroth- and first-order
   specializations;
3. The nonconservative matrix blocks `qBlockHB`, `qBlockHBeta`, and `qBlockHEta` in 1-D, their
   exact contraction to `momentCouplingRhs`, and the index-swap counterexample;
4. Exact initial profile expansions and sinusoidal Legendre moment projections for the benchmark
   initial conditions, including the cubic profile correction and counterexample.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2511_23153

open MeasureTheory intervalIntegral
open scoped BigOperators

public section

noncomputable section

private theorem continuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun ζ ↦ ∑ i ∈ s, f i ζ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_cont {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ ζ in a..b, ∑ i ∈ s, f i ζ = ∑ i ∈ s, ∫ ζ in a..b, f i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hs := continuous_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add ((hf k (Finset.mem_insert_self k s)).intervalIntegrable a b)
      (hs.intervalIntegrable a b), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_add_cont {f g : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ ζ in a..b, (f ζ + g ζ) = (∫ ζ in a..b, f ζ) + ∫ ζ in a..b, g ζ :=
  intervalIntegral.integral_add (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

/-! ### 1. Vertical coupling moment integrals -/

/-- Derivative of a finite shifted Legendre moment expansion with respect to `ζ`. -/
theorem hasDerivAt_momentExpansion (M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) (ζ : ℝ) :
    HasDerivAt (momentExpansion M w_m ψ) (∑ n ∈ Finset.Icc 1 M, ψ n * phiDeriv n ζ) ζ := by
  have hsum : HasDerivAt (fun τ ↦ ∑ n ∈ Finset.Icc 1 M, ψ n * phi n τ)
      (∑ n ∈ Finset.Icc 1 M, ψ n * phiDeriv n ζ) ζ :=
    HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_phi n ζ).const_mul (ψ n)
  have hadd := (hasDerivAt_const ζ w_m).add hsum
  rw [zero_add] at hadd
  exact hadd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by simp [momentExpansion_apply])

/-- Derivative of the polynomial velocity vertical coupling profile with respect to `ζ`. -/
theorem hasDerivAt_hOmegaPoly (M : ℕ) (D : ℕ → ℝ) (ζ : ℝ) :
    HasDerivAt (fun τ ↦ -∑ ℓ ∈ Finset.Icc 1 M, D ℓ * phiAntideriv ℓ τ)
      (-∑ ℓ ∈ Finset.Icc 1 M, D ℓ * phi ℓ ζ) ζ :=
  (HasDerivAt.fun_sum fun ℓ _ ↦ (hasDerivAt_phiAntideriv ℓ ζ).const_mul (D ℓ)).fun_neg

/-- Derivative of the polynomial magnetic vertical coupling profile with respect to `ζ`. -/
theorem hasDerivAt_hCPoly (M : ℕ) (divB : ℝ) (calD : ℕ → ℝ) (ζ : ℝ) :
    HasDerivAt (fun τ ↦ -divB * τ - ∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phiAntideriv ℓ τ)
      (-divB - ∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phi ℓ ζ) ζ := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ -divB * τ) (-divB) ζ := by
    simpa using (hasDerivAt_id' ζ).const_mul (-divB)
  have hsum : HasDerivAt (fun τ ↦ ∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phiAntideriv ℓ τ)
      (∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phi ℓ ζ) ζ :=
    HasDerivAt.fun_sum fun ℓ _ ↦ (hasDerivAt_phiAntideriv ℓ ζ).const_mul (calD ℓ)
  exact hlin.fun_sub hsum

private theorem integral_momentExpansion_zero_to_zeta (M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) (ζ : ℝ) :
    ∫ τ in (0 : ℝ)..ζ, momentExpansion M w_m ψ τ =
      w_m * ζ + ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * phiAntideriv ℓ ζ := by
  have hcont : Continuous (fun τ ↦ ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * phi ℓ τ) :=
    continuous_finset_sum' _ fun ℓ _ ↦ continuous_const.mul (continuous_phi ℓ)
  simp_rw [momentExpansion_apply]
  rw [integral_add_cont continuous_const hcont, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, integral_finset_sum_cont]
  · rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [intervalIntegral.integral_const_mul, phiAntideriv_apply]
  · exact fun ℓ _ ↦ continuous_const.mul (continuous_phi ℓ)

/-- Velocity vertical coupling `hOmegaInt` evaluated on shifted Legendre moment expansions. -/
theorem hOmegaInt_momentExpansion (M : ℕ) (hu_m_x hv_m_y : ℝ) (hα_x hβ_y : ℕ → ℝ) (ζ : ℝ) :
    hOmegaInt (momentExpansion M hu_m_x hα_x) (momentExpansion M hv_m_y hβ_y) ζ =
      -∑ ℓ ∈ Finset.Icc 1 M, (hα_x ℓ + hβ_y ℓ) * phiAntideriv ℓ ζ := by
  have hint_sub : ∀ (c : ℝ) (ψ : ℕ → ℝ),
      ∫ τ in (0 : ℝ)..ζ, (momentExpansion M c ψ τ - ∫ ξ in (0 : ℝ)..1, momentExpansion M c ψ ξ) =
        ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * phiAntideriv ℓ ζ := by
    intro c ψ
    rw [integral_momentExpansion,
      intervalIntegral.integral_sub
        ((continuous_momentExpansion M c ψ).intervalIntegrable 0 ζ) intervalIntegrable_const,
      integral_momentExpansion_zero_to_zeta, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [hOmegaInt_apply, hint_sub hu_m_x hα_x, hint_sub hv_m_y hβ_y]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

/-- Magnetic vertical coupling `hCInt` evaluated on shifted Legendre moment expansions. -/
theorem hCInt_momentExpansion (M : ℕ) (ha_m_x hb_m_y : ℝ) (hγ_x hη_y : ℕ → ℝ) (ζ : ℝ) :
    hCInt (momentExpansion M ha_m_x hγ_x) (momentExpansion M hb_m_y hη_y) ζ =
      -(ha_m_x + hb_m_y) * ζ - ∑ ℓ ∈ Finset.Icc 1 M, (hγ_x ℓ + hη_y ℓ) * phiAntideriv ℓ ζ := by
  rw [hCInt_apply, integral_momentExpansion_zero_to_zeta, integral_momentExpansion_zero_to_zeta]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

/-- Moment projection of the velocity vertical coupling derivative `(w * hω)_ζ` against `phi i`. -/
theorem integral_phi_mul_deriv_moment_hOmega (M : ℕ) (w_m : ℝ) (ψ D : ℕ → ℝ)
    {w' ω' : ℝ → ℝ} {i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M)
    (hw' : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (momentExpansion M w_m ψ) (w' ζ) ζ)
    (hω' : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ -∑ ℓ ∈ Finset.Icc 1 M, D ℓ * phiAntideriv ℓ τ) (ω' ζ) ζ) :
    ∫ ζ in (0 : ℝ)..1, phi i ζ *
        (w' ζ * (-∑ ℓ ∈ Finset.Icc 1 M, D ℓ * phiAntideriv ℓ ζ) +
          momentExpansion M w_m ψ ζ * ω' ζ) =
      -(1 / (2 * (i : ℝ) + 1)) * (w_m * D i -
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * ψ n * D ℓ) := by
  have hne : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  let ω : ℝ → ℝ := fun τ ↦ -∑ ℓ ∈ Finset.Icc 1 M, D ℓ * phiAntideriv ℓ τ
  let w0' : ℝ → ℝ := fun τ ↦ ∑ n ∈ Finset.Icc 1 M, ψ n * phiDeriv n τ
  let ω0' : ℝ → ℝ := fun τ ↦ -∑ ℓ ∈ Finset.Icc 1 M, D ℓ * phi ℓ τ
  have hcongr :
      ∫ ζ in (0 : ℝ)..1, phi i ζ * (w' ζ * ω ζ + momentExpansion M w_m ψ ζ * ω' ζ) =
        ∫ ζ in (0 : ℝ)..1, phi i ζ * (w0' ζ * ω ζ + momentExpansion M w_m ψ ζ * ω0' ζ) :=
    intervalIntegral.integral_congr fun ζ hζ ↦ by
      rw [(hw' ζ hζ).unique (hasDerivAt_momentExpansion M w_m ψ ζ),
        (hω' ζ hζ).unique (hasDerivAt_hOmegaPoly M D ζ)]
  rw [hcongr]
  have hv'_cont : Continuous (fun ζ ↦ w0' ζ * ω ζ + momentExpansion M w_m ψ ζ * ω0' ζ) :=
    ((continuous_finset_sum' _ fun n _ ↦ continuous_const.mul (continuous_phiDeriv n)).mul
      (continuous_finset_sum' _ fun ℓ _ ↦ continuous_const.mul (continuous_phiAntideriv ℓ)).neg).add
      ((continuous_momentExpansion M w_m ψ).mul
        (continuous_finset_sum' _ fun ℓ _ ↦ continuous_const.mul (continuous_phi ℓ)).neg)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := phi i) (v := fun τ ↦ momentExpansion M w_m ψ τ * ω τ)
    (u' := phiDeriv i) (v' := fun τ ↦ w0' τ * ω τ + momentExpansion M w_m ψ τ * ω0' τ)
    (fun ζ _ ↦ hasDerivAt_phi i ζ)
    (fun ζ _ ↦ (hasDerivAt_momentExpansion M w_m ψ ζ).mul (hasDerivAt_hOmegaPoly M D ζ))
    ((continuous_phiDeriv i).intervalIntegrable 0 1) (hv'_cont.intervalIntegrable 0 1)
  have hω0 : ω 0 = 0 := by simp [ω]
  have hω1 : ω 1 = 0 := by
    simp only [ω, neg_eq_zero]
    exact Finset.sum_eq_zero fun ℓ hℓ ↦ by rw [phiAntideriv_one (Finset.mem_Icc.mp hℓ).1, mul_zero]
  have hfun :
      (fun ζ ↦ -(phiDeriv i ζ * (momentExpansion M w_m ψ ζ * ω ζ))) =
        fun ζ ↦ w_m * ∑ ℓ ∈ Finset.Icc 1 M, D ℓ * (phiDeriv i ζ * phiAntideriv ℓ ζ) +
          ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
            (ψ n * D ℓ) * (phiDeriv i ζ * phiAntideriv ℓ ζ * phi n ζ) := by
    funext ζ
    simp only [ω, momentExpansion_apply]
    have h1 :
        phiDeriv i ζ * (w_m * ∑ ℓ ∈ Finset.Icc 1 M, D ℓ * phiAntideriv ℓ ζ) =
          w_m * ∑ ℓ ∈ Finset.Icc 1 M, D ℓ * (phiDeriv i ζ * phiAntideriv ℓ ζ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    have h2 :
        phiDeriv i ζ * ((∑ n ∈ Finset.Icc 1 M, ψ n * phi n ζ) *
            (∑ ℓ ∈ Finset.Icc 1 M, D ℓ * phiAntideriv ℓ ζ)) =
          ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
            (ψ n * D ℓ) * (phiDeriv i ζ * phiAntideriv ℓ ζ * phi n ζ) := by
      rw [mul_comm (∑ n ∈ Finset.Icc 1 M, ψ n * phi n ζ), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    linarith [h1, h2]
  have hneg :
      phi i 1 * (momentExpansion M w_m ψ 1 * ω 1) - phi i 0 * (momentExpansion M w_m ψ 0 * ω 0) -
          ∫ ζ in (0 : ℝ)..1, phiDeriv i ζ * (momentExpansion M w_m ψ ζ * ω ζ) =
        ∫ ζ in (0 : ℝ)..1,
          (w_m * ∑ ℓ ∈ Finset.Icc 1 M, D ℓ * (phiDeriv i ζ * phiAntideriv ℓ ζ) +
            ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
              (ψ n * D ℓ) * (phiDeriv i ζ * phiAntideriv ℓ ζ * phi n ζ)) := by
    rw [hω0, hω1, mul_zero, mul_zero, mul_zero, mul_zero, sub_zero, zero_sub,
      ← intervalIntegral.integral_neg, hfun]
  have hcont_a : Continuous
      (fun ζ ↦ w_m * ∑ ℓ ∈ Finset.Icc 1 M, D ℓ * (phiDeriv i ζ * phiAntideriv ℓ ζ)) :=
    continuous_const.mul (continuous_finset_sum' _ fun ℓ _ ↦
      continuous_const.mul ((continuous_phiDeriv i).mul (continuous_phiAntideriv ℓ)))
  have hcont_b : Continuous
      (fun ζ ↦ ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
        (ψ n * D ℓ) * (phiDeriv i ζ * phiAntideriv ℓ ζ * phi n ζ)) :=
    continuous_finset_sum' _ fun ℓ _ ↦ continuous_finset_sum' _ fun n _ ↦
      continuous_const.mul
        (((continuous_phiDeriv i).mul (continuous_phiAntideriv ℓ)).mul (continuous_phi n))
  rw [hibp, hneg, integral_add_cont hcont_a hcont_b]
  have hpart1 :
      ∫ ζ in (0 : ℝ)..1, w_m * ∑ ℓ ∈ Finset.Icc 1 M, D ℓ * (phiDeriv i ζ * phiAntideriv ℓ ζ) =
        -(1 / (2 * (i : ℝ) + 1)) * (w_m * D i) := by
    rw [intervalIntegral.integral_const_mul, integral_finset_sum_cont]
    · have hterm : ∀ ℓ ∈ Finset.Icc 1 M,
          ∫ ζ in (0 : ℝ)..1, D ℓ * (phiDeriv i ζ * phiAntideriv ℓ ζ) =
            if ℓ = i then -(1 / (2 * (i : ℝ) + 1)) * D i else 0 := by
        intro ℓ hℓ
        rw [intervalIntegral.integral_const_mul,
          integral_phiDeriv_mul_phiAntideriv i (Finset.mem_Icc.mp hℓ).1]
        by_cases h : ℓ = i
        · subst h; simp [mul_comm]
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 M) i]
      simp only [Finset.mem_Icc.mpr ⟨hi1, hiM⟩, ↓reduceIte]
      ring
    · exact fun ℓ _ ↦ continuous_const.mul ((continuous_phiDeriv i).mul (continuous_phiAntideriv ℓ))
  have hpart2 :
      ∫ ζ in (0 : ℝ)..1, ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          (ψ n * D ℓ) * (phiDeriv i ζ * phiAntideriv ℓ ζ * phi n ζ) =
        (1 / (2 * (i : ℝ) + 1)) *
          ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * ψ n * D ℓ := by
    rw [integral_finset_sum_cont]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [integral_finset_sum_cont]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, coeffB_def]
        field_simp [hne]
      · exact fun n _ ↦ continuous_const.mul
          (((continuous_phiDeriv i).mul (continuous_phiAntideriv ℓ)).mul (continuous_phi n))
    · exact fun ℓ _ ↦ continuous_finset_sum' _ fun n _ ↦ continuous_const.mul
        (((continuous_phiDeriv i).mul (continuous_phiAntideriv ℓ)).mul (continuous_phi n))
  rw [hpart1, hpart2]; ring

private theorem integral_phi_mul_deriv_moment_id (M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ)
    {i : ℕ} (hi1 : 1 ≤ i) :
    ∫ ζ in (0 : ℝ)..1, phi i ζ *
        ((∑ n ∈ Finset.Icc 1 M, ψ n * phiDeriv n ζ) * ζ + momentExpansion M w_m ψ ζ * 1) =
      (1 / (2 * (i : ℝ) + 1)) *
        ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * ((if i = ℓ then (1 : ℝ) else 0) + coeffGamma i ℓ) := by
  have hne : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  let w0' : ℝ → ℝ := fun τ ↦ ∑ n ∈ Finset.Icc 1 M, ψ n * phiDeriv n τ
  have hv'_cont : Continuous (fun ζ ↦ w0' ζ * ζ + momentExpansion M w_m ψ ζ * 1) :=
    ((continuous_finset_sum' _ fun n _ ↦ continuous_const.mul (continuous_phiDeriv n)).mul
      continuous_id).add ((continuous_momentExpansion M w_m ψ).mul continuous_const)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := phi i) (v := fun τ ↦ momentExpansion M w_m ψ τ * τ)
    (u' := phiDeriv i) (v' := fun τ ↦ w0' τ * τ + momentExpansion M w_m ψ τ * 1)
    (fun ζ _ ↦ hasDerivAt_phi i ζ)
    (fun ζ _ ↦ (hasDerivAt_momentExpansion M w_m ψ ζ).mul (hasDerivAt_id ζ))
    ((continuous_phiDeriv i).intervalIntegrable 0 1) (hv'_cont.intervalIntegrable 0 1)
  have hsplit :
      (fun ζ ↦ phiDeriv i ζ * (momentExpansion M w_m ψ ζ * ζ)) =
        fun ζ ↦ w_m * (ζ * phiDeriv i ζ) +
          ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * (ζ * phiDeriv i ζ * phi ℓ ζ) := by
    funext ζ
    rw [momentExpansion_apply]
    have hsum :
        phiDeriv i ζ * ((∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * phi ℓ ζ) * ζ) =
          ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * (ζ * phiDeriv i ζ * phi ℓ ζ) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    linarith [hsum]
  have hcont_a : Continuous (fun ζ ↦ w_m * (ζ * phiDeriv i ζ)) :=
    continuous_const.mul (continuous_id.mul (continuous_phiDeriv i))
  have hcont_b : Continuous (fun ζ ↦ ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * (ζ * phiDeriv i ζ * phi ℓ ζ)) :=
    continuous_finset_sum' _ fun ℓ _ ↦
      continuous_const.mul ((continuous_id.mul (continuous_phiDeriv i)).mul (continuous_phi ℓ))
  rw [hibp, hsplit, integral_add_cont hcont_a hcont_b, intervalIntegral.integral_const_mul,
    integral_id_mul_phiDeriv hi1, integral_finset_sum_cont]
  · have hsum_eval :
        ∑ ℓ ∈ Finset.Icc 1 M, ∫ ζ in (0 : ℝ)..1, ψ ℓ * (ζ * phiDeriv i ζ * phi ℓ ζ) =
          (∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * (phi i 1 * phi ℓ 1)) -
            (1 / (2 * (i : ℝ) + 1)) *
              ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * ((if i = ℓ then (1 : ℝ) else 0) + coeffGamma i ℓ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_id_mul_phiDeriv_mul_phi]
      split_ifs <;> field_simp [hne] <;> ring
    rw [hsum_eval, momentExpansion_apply, mul_one, mul_zero, mul_zero, sub_zero, mul_add,
      Finset.mul_sum]
    have hmatch :
        ∑ ℓ ∈ Finset.Icc 1 M, phi i 1 * (ψ ℓ * phi ℓ 1) =
          ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * (phi i 1 * phi ℓ 1) :=
      Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hmatch]; ring
  · exact fun ℓ _ ↦
      continuous_const.mul ((continuous_id.mul (continuous_phiDeriv i)).mul (continuous_phi ℓ))

/-- Repaired moment projection of the magnetic vertical coupling derivative `(w * hC)_ζ` against
`phi i`, including the Kronecker delta term multiplying the mean magnetic divergence. -/
theorem integral_phi_mul_deriv_moment_hC (M : ℕ) (w_m divB : ℝ) (ψ calD : ℕ → ℝ)
    {w' C' : ℝ → ℝ} {i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M)
    (hw' : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (momentExpansion M w_m ψ) (w' ζ) ζ)
    (hC' : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ -divB * τ - ∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phiAntideriv ℓ τ)
        (C' ζ) ζ) :
    ∫ ζ in (0 : ℝ)..1, phi i ζ *
        (w' ζ * (-divB * ζ - ∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phiAntideriv ℓ ζ) +
          momentExpansion M w_m ψ ζ * C' ζ) =
      -(1 / (2 * (i : ℝ) + 1)) * (w_m * calD i -
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * ψ n * calD ℓ +
        divB * ∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * ((if i = ℓ then (1 : ℝ) else 0) + coeffGamma i ℓ)) := by
  let w0' : ℝ → ℝ := fun τ ↦ ∑ n ∈ Finset.Icc 1 M, ψ n * phiDeriv n τ
  let ω : ℝ → ℝ := fun τ ↦ -∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phiAntideriv ℓ τ
  let ω0' : ℝ → ℝ := fun τ ↦ -∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phi ℓ τ
  have hcongr :
      ∫ ζ in (0 : ℝ)..1, phi i ζ *
          (w' ζ * (-divB * ζ - ∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phiAntideriv ℓ ζ) +
            momentExpansion M w_m ψ ζ * C' ζ) =
        ∫ ζ in (0 : ℝ)..1,
          (-divB * (phi i ζ * (w0' ζ * ζ + momentExpansion M w_m ψ ζ * 1)) +
            phi i ζ * (w0' ζ * ω ζ + momentExpansion M w_m ψ ζ * ω0' ζ)) :=
    intervalIntegral.integral_congr fun ζ hζ ↦ by
      rw [(hw' ζ hζ).unique (hasDerivAt_momentExpansion M w_m ψ ζ),
        (hC' ζ hζ).unique (hasDerivAt_hCPoly M divB calD ζ)]
      simp only [ω, ω0']; ring
  have hw0'_cont : Continuous w0' :=
    continuous_finset_sum' _ fun n _ ↦ continuous_const.mul (continuous_phiDeriv n)
  have hω_cont : Continuous ω :=
    (continuous_finset_sum' _ fun ℓ _ ↦ continuous_const.mul (continuous_phiAntideriv ℓ)).neg
  have hω0'_cont : Continuous ω0' :=
    (continuous_finset_sum' _ fun ℓ _ ↦ continuous_const.mul (continuous_phi ℓ)).neg
  have hcont_id : Continuous
      (fun ζ ↦ -divB * (phi i ζ * (w0' ζ * ζ + momentExpansion M w_m ψ ζ * 1))) :=
    continuous_const.mul ((continuous_phi i).mul ((hw0'_cont.mul continuous_id).add
      ((continuous_momentExpansion M w_m ψ).mul continuous_const)))
  have hcont_rem : Continuous
      (fun ζ ↦ phi i ζ * (w0' ζ * ω ζ + momentExpansion M w_m ψ ζ * ω0' ζ)) :=
    (continuous_phi i).mul
      ((hw0'_cont.mul hω_cont).add ((continuous_momentExpansion M w_m ψ).mul hω0'_cont))
  rw [hcongr, integral_add_cont hcont_id hcont_rem, intervalIntegral.integral_const_mul,
    integral_phi_mul_deriv_moment_id M w_m ψ hi1,
    integral_phi_mul_deriv_moment_hOmega M w_m ψ calD hi1 hiM
      (fun ζ _ ↦ hasDerivAt_momentExpansion M w_m ψ ζ)
      (fun ζ _ ↦ hasDerivAt_hOmegaPoly M calD ζ)]
  ring

/-- Counterexample showing that omitting the Kronecker delta from the magnetic vertical coupling
moment integral fails at `M = 2`, `i = 1`, `w_m = 0`, `ψ = δ_2`, `divB = 1`, `calD = 0`, where the
printed and exact expressions differ by `-1 / 3`. -/
theorem counterexample_eq_int_mcC_missing_kronecker :
    let ψ : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 0
    let calD : ℕ → ℝ := fun _ ↦ 0
    let w' : ℝ → ℝ := fun ζ ↦ ∑ n ∈ Finset.Icc 1 2, ψ n * phiDeriv n ζ
    let C' : ℝ → ℝ := fun ζ ↦ -(1 : ℝ) - ∑ ℓ ∈ Finset.Icc 1 2, calD ℓ * phi ℓ ζ
    let exactVal := ∫ ζ in (0 : ℝ)..1, phi 1 ζ *
      (w' ζ * (-(1 : ℝ) * ζ - ∑ ℓ ∈ Finset.Icc 1 2, calD ℓ * phiAntideriv ℓ ζ) +
        momentExpansion 2 0 ψ ζ * C' ζ)
    let printedVal := -(1 / (2 * (1 : ℝ) + 1)) *
      ((1 : ℝ) * ∑ ℓ ∈ Finset.Icc 1 2, ψ ℓ * (1 + coeffGamma 1 ℓ))
    printedVal - exactVal = -(1 / 3) ∧ exactVal ≠ printedVal := by
  dsimp only
  have hexact := integral_phi_mul_deriv_moment_hC 2 0 1
    (fun n ↦ if n = 2 then 1 else 0) (fun _ ↦ 0) (i := 1) (by norm_num) (by norm_num)
    (fun ζ _ ↦ hasDerivAt_momentExpansion 2 0 (fun n ↦ if n = 2 then 1 else 0) ζ)
    (fun ζ _ ↦ hasDerivAt_hCPoly 2 1 (fun _ ↦ 0) ζ)
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hexact]
  simp only [hIcc, Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, not_false_eq_true, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
    one_mul, sub_zero]
  exact ⟨by ring, fun heq ↦ by linarith⟩

/-! ### 2. Arbitrary-order MRSWME flux integrals, coupling right-hand side, and reductions -/

/-- Depth-averaged quadratic flux integral `h * (w1 * w2 + ∑ ℓ, ψ1 ℓ * ψ2 ℓ / (2ℓ + 1))`. -/
def meanFluxQuad (M : ℕ) (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) : ℝ :=
  h * (w1 * w2 + ∑ ℓ ∈ Finset.Icc 1 M, ψ1 ℓ * ψ2 ℓ / (2 * (ℓ : ℝ) + 1))

/-- Function-level definitional equation for `meanFluxQuad`. -/
theorem meanFluxQuad_def :
    meanFluxQuad = fun (M : ℕ) (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) ↦
      h * (w1 * w2 + ∑ ℓ ∈ Finset.Icc 1 M, ψ1 ℓ * ψ2 ℓ / (2 * (ℓ : ℝ) + 1)) := by rfl

/-- Evaluation formula for `meanFluxQuad`. -/
@[simp]
theorem meanFluxQuad_apply (M : ℕ) (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) :
    meanFluxQuad M h w1 w2 ψ1 ψ2 =
      h * (w1 * w2 + ∑ ℓ ∈ Finset.Icc 1 M, ψ1 ℓ * ψ2 ℓ / (2 * (ℓ : ℝ) + 1)) := by rfl

/-- Scaled `i`-th moment quadratic flux `h * (w1 * ψ2 i + w2 * ψ1 i + ∑ ℓ, ∑ n, A_{iℓn} ψ1 ℓ ψ2 n)`.
-/
def momentFluxQuad (M i : ℕ) (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) : ℝ :=
  h * (w1 * ψ2 i + w2 * ψ1 i +
    ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffA i ℓ n * ψ1 ℓ * ψ2 n)

/-- Function-level definitional equation for `momentFluxQuad`. -/
theorem momentFluxQuad_def :
    momentFluxQuad = fun (M i : ℕ) (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) ↦
      h * (w1 * ψ2 i + w2 * ψ1 i +
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffA i ℓ n * ψ1 ℓ * ψ2 n) := by rfl

/-- Evaluation formula for `momentFluxQuad`. -/
@[simp]
theorem momentFluxQuad_apply (M i : ℕ) (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) :
    momentFluxQuad M i h w1 w2 ψ1 ψ2 =
      h * (w1 * ψ2 i + w2 * ψ1 i +
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffA i ℓ n * ψ1 ℓ * ψ2 n) := by rfl

/-- Repaired vertical coupling right-hand side for the `i`-th moment evolution equation. -/
def momentCouplingRhs (M i : ℕ) (w1_m w2_m divB : ℝ) (ψ1 ψ2 D calD : ℕ → ℝ) : ℝ :=
  w1_m * D i - w2_m * calD i -
    divB * ∑ ℓ ∈ Finset.Icc 1 M, ψ2 ℓ * ((if i = ℓ then (1 : ℝ) else 0) + coeffGamma i ℓ) -
    ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * (ψ1 n * D ℓ - ψ2 n * calD ℓ)

/-- Function-level definitional equation for `momentCouplingRhs`. -/
theorem momentCouplingRhs_def :
    momentCouplingRhs = fun (M i : ℕ) (w1_m w2_m divB : ℝ) (ψ1 ψ2 D calD : ℕ → ℝ) ↦
      w1_m * D i - w2_m * calD i -
        divB * ∑ ℓ ∈ Finset.Icc 1 M, ψ2 ℓ * ((if i = ℓ then (1 : ℝ) else 0) + coeffGamma i ℓ) -
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          coeffB i ℓ n * (ψ1 n * D ℓ - ψ2 n * calD ℓ) := by rfl

/-- Evaluation formula for `momentCouplingRhs`. -/
@[simp]
theorem momentCouplingRhs_apply (M i : ℕ) (w1_m w2_m divB : ℝ) (ψ1 ψ2 D calD : ℕ → ℝ) :
    momentCouplingRhs M i w1_m w2_m divB ψ1 ψ2 D calD =
      w1_m * D i - w2_m * calD i -
        divB * ∑ ℓ ∈ Finset.Icc 1 M, ψ2 ℓ * ((if i = ℓ then (1 : ℝ) else 0) + coeffGamma i ℓ) -
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          coeffB i ℓ n * (ψ1 n * D ℓ - ψ2 n * calD ℓ) := by rfl

/-- Exact integral identity for the depth-averaged quadratic flux `meanFluxQuad`. -/
theorem meanFluxQuad_eq_integral (M : ℕ) (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) :
    meanFluxQuad M h w1 w2 ψ1 ψ2 =
      h * ∫ ζ in (0 : ℝ)..1, momentExpansion M w1 ψ1 ζ * momentExpansion M w2 ψ2 ζ := by
  rw [meanFluxQuad_apply, integral_momentExpansion_mul]

/-- Exact integral identity for the `i`-th moment quadratic flux `momentFluxQuad`. -/
theorem momentFluxQuad_eq_integral (M : ℕ) (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) {i : ℕ}
    (hi1 : 1 ≤ i) (hiM : i ≤ M) :
    momentFluxQuad M i h w1 w2 ψ1 ψ2 =
      (2 * (i : ℝ) + 1) * h *
        ∫ ζ in (0 : ℝ)..1, phi i ζ * momentExpansion M w1 ψ1 ζ * momentExpansion M w2 ψ2 ζ := by
  have hne : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  rw [momentFluxQuad_apply, integral_phi_mul_momentExpansion_mul M w1 w2 ψ1 ψ2 hi1 hiM]
  field_simp [hne]

/-- Derivation of `momentCouplingRhs` as `-(2i + 1)` times the difference of the velocity and
magnetic vertical coupling moment integrals. -/
theorem momentCouplingRhs_eq_neg_integral (M : ℕ) (w1_m w2_m divB : ℝ) (ψ1 ψ2 D calD : ℕ → ℝ)
    {w1' w2' ω' C' : ℝ → ℝ} {i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M)
    (hw1' : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (momentExpansion M w1_m ψ1) (w1' ζ) ζ)
    (hω' : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ -∑ ℓ ∈ Finset.Icc 1 M, D ℓ * phiAntideriv ℓ τ) (ω' ζ) ζ)
    (hw2' : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (momentExpansion M w2_m ψ2) (w2' ζ) ζ)
    (hC' : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ -divB * τ - ∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phiAntideriv ℓ τ)
        (C' ζ) ζ) :
    momentCouplingRhs M i w1_m w2_m divB ψ1 ψ2 D calD =
      -(2 * (i : ℝ) + 1) *
        ((∫ ζ in (0 : ℝ)..1, phi i ζ *
            (w1' ζ * (-∑ ℓ ∈ Finset.Icc 1 M, D ℓ * phiAntideriv ℓ ζ) +
              momentExpansion M w1_m ψ1 ζ * ω' ζ)) -
          (∫ ζ in (0 : ℝ)..1, phi i ζ *
            (w2' ζ * (-divB * ζ - ∑ ℓ ∈ Finset.Icc 1 M, calD ℓ * phiAntideriv ℓ ζ) +
              momentExpansion M w2_m ψ2 ζ * C' ζ))) := by
  have hne : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  rw [integral_phi_mul_deriv_moment_hOmega M w1_m ψ1 D hi1 hiM hw1' hω',
    integral_phi_mul_deriv_moment_hC M w2_m divB ψ2 calD hi1 hiM hw2' hC',
    momentCouplingRhs_apply]
  have hsum_sub :
      ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * (ψ1 n * D ℓ - ψ2 n * calD ℓ) =
        (∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * ψ1 n * D ℓ) -
          (∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * ψ2 n * calD ℓ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsum_sub]; field_simp [hne]; ring

/-- Counterexample showing that replacing `calD ℓ` by `calD n` in the `B_{iℓn}` coupling sum fails
at `M = 2`, `i = 1`, `α = δ_1`, `calD = δ_2`, where the exact coupling evaluates to `-1 / 5` while
the mistyped sum vanishes. -/
theorem counterexample_eq_h_gamma_index_typo :
    let α : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
    let calD : ℕ → ℝ := fun ℓ ↦ if ℓ = 2 then 1 else 0
    let exactSum :=
      ∑ ℓ ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2, coeffB 1 ℓ n * α n * calD ℓ
    let typoSum :=
      ∑ ℓ ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2, coeffB 1 ℓ n * α n * calD n
    exactSum = -(1 / 5) ∧ typoSum = 0 ∧ exactSum ≠ typoSum ∧
      momentCouplingRhs 2 1 0 0 0 (fun _ ↦ 0) α (fun _ ↦ 0) calD ≠
        -(∑ ℓ ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
          coeffB 1 ℓ n * ((0 : ℝ) - α n * calD n)) := by
  dsimp only
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hexact :
      ∑ ℓ ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
          coeffB 1 ℓ n * (if n = 1 then (1 : ℝ) else 0) * (if ℓ = 2 then (1 : ℝ) else 0) =
        -(1 / 5) := by
    simp only [hIcc, Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte, mul_zero, zero_mul,
      add_zero, zero_add, mul_one]
    exact coeffB_121
  have htypo :
      ∑ ℓ ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
          coeffB 1 ℓ n * (if n = 1 then (1 : ℝ) else 0) * (if n = 2 then (1 : ℝ) else 0) = 0 := by
    simp [hIcc]
  have hrhs :
      momentCouplingRhs 2 1 0 0 0 (fun _ ↦ 0) (fun n ↦ if n = 1 then 1 else 0) (fun _ ↦ 0)
        (fun ℓ ↦ if ℓ = 2 then 1 else 0) = -(1 / 5) := by
    rw [momentCouplingRhs_apply]
    simp only [hIcc, Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, zero_sub, mul_neg, mul_one, neg_zero]
    rw [coeffB_121]; ring
  refine ⟨hexact, htypo, by rw [hexact, htypo]; norm_num, ?_⟩
  rw [hrhs]
  have hzero :
      -(∑ ℓ ∈ Finset.Icc 1 2, ∑ n ∈ Finset.Icc 1 2,
        coeffB 1 ℓ n * ((0 : ℝ) - (if n = 1 then (1 : ℝ) else 0) *
          (if n = 2 then (1 : ℝ) else 0))) = 0 := by simp [hIcc]
  rw [hzero]; norm_num

/-- When all higher moments and moment divergences vanish, the MRSWME fluxes and coupling terms
reduce to the depth-averaged MRSW system with zero moment forcing. -/
theorem zero_moments_reduction (M i : ℕ) (h w1 w2 divB : ℝ) :
    meanFluxQuad M h w1 w2 (fun _ ↦ 0) (fun _ ↦ 0) = h * w1 * w2 ∧
    momentFluxQuad M i h w1 w2 (fun _ ↦ 0) (fun _ ↦ 0) = 0 ∧
    momentCouplingRhs M i w1 w2 divB (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) = 0 :=
  ⟨by simp [meanFluxQuad_apply, mul_assoc], by simp [momentFluxQuad_apply],
    by simp [momentCouplingRhs_apply]⟩

/-- Parity invariance of even vertical profiles: if `i` is odd, `divB = 0`, and all odd moments and
odd moment divergences vanish, then both the `i`-th moment quadratic flux and the `i`-th moment
coupling right-hand side vanish identically. -/
theorem even_profile_odd_moment_vanishing (M i : ℕ) (h w1 w2 : ℝ) (ψ1 ψ2 D calD : ℕ → ℝ)
    (hi : Odd i)
    (hodd : ∀ k, Odd k → ψ1 k = 0 ∧ ψ2 k = 0 ∧ D k = 0 ∧ calD k = 0) :
    momentFluxQuad M i h w1 w2 ψ1 ψ2 = 0 ∧
    momentCouplingRhs M i w1 w2 0 ψ1 ψ2 D calD = 0 := by
  obtain ⟨hψ1_i, hψ2_i, hD_i, hcalD_i⟩ := hodd i hi
  constructor
  · rw [momentFluxQuad_apply, hψ1_i, hψ2_i]
    have hsum :
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffA i ℓ n * ψ1 ℓ * ψ2 n = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rcases Nat.even_or_odd ℓ with hℓ | hℓ
      · rcases Nat.even_or_odd n with hn | hn
        · rw [coeffA_eq_zero_of_odd_even_even hi hℓ hn, zero_mul, zero_mul]
        · rw [(hodd n hn).2.1, mul_zero]
      · rw [(hodd ℓ hℓ).1, mul_zero, zero_mul]
    rw [hsum]; ring
  · rw [momentCouplingRhs_apply, hD_i, hcalD_i]
    have hsum :
        ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M,
          coeffB i ℓ n * (ψ1 n * D ℓ - ψ2 n * calD ℓ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rcases Nat.even_or_odd ℓ with hℓe | hℓo
      · rcases Nat.even_or_odd n with hne | hno
        · rw [coeffB_eq_zero_of_odd_even_even hi hℓe (Finset.mem_Icc.mp hℓ).1 hne, zero_mul]
        · obtain ⟨h1, h2, _, _⟩ := hodd n hno
          rw [h1, h2]; ring
      · obtain ⟨_, _, h3, h4⟩ := hodd ℓ hℓo
        rw [h3, h4]; ring
    rw [hsum]; ring

/-- Zeroth-order (`M = 0`) specialization of the mean quadratic flux. -/
theorem meanFluxQuad_zero (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) :
    meanFluxQuad 0 h w1 w2 ψ1 ψ2 = h * (w1 * w2) := by
  simp [meanFluxQuad_apply]

/-- First-order (`M = 1`) specialization of the mean quadratic flux. -/
theorem meanFluxQuad_one (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) :
    meanFluxQuad 1 h w1 w2 ψ1 ψ2 = h * (w1 * w2 + ψ1 1 * ψ2 1 / 3) := by
  rw [meanFluxQuad_apply]; norm_num

/-- First-order (`M = 1`) specialization of the first-moment quadratic flux. -/
theorem momentFluxQuad_one (h w1 w2 : ℝ) (ψ1 ψ2 : ℕ → ℝ) :
    momentFluxQuad 1 1 h w1 w2 ψ1 ψ2 = h * (w1 * ψ2 1 + w2 * ψ1 1) := by
  rw [momentFluxQuad_apply]; simp [coeffA_111]

/-- First-order (`M = 1`) specialization of the vertical coupling right-hand side. -/
theorem momentCouplingRhs_one (w1 w2 divB : ℝ) (ψ1 ψ2 D calD : ℕ → ℝ) :
    momentCouplingRhs 1 1 w1 w2 divB ψ1 ψ2 D calD =
      w1 * D 1 - w2 * calD 1 - 2 * ψ2 1 * divB := by
  rw [momentCouplingRhs_apply]
  simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, coeffGamma_11, coeffB_111]
  ring

/-- Free-surface evaluation (`ζ = 1`) of a first-order moment expansion equals `w_m - ψ 1`. -/
theorem momentExpansion_one_eval_one (w_m : ℝ) (ψ : ℕ → ℝ) :
    momentExpansion 1 w_m ψ 1 = w_m - ψ 1 := by
  rw [momentExpansion_apply]
  simp only [Finset.Icc_self, Finset.sum_singleton, phi_eval_one]
  ring

/-! ### 3. Nonconservative matrix `Q(U)` blocks and contraction identity -/

/-- Repaired nonconservative matrix block entry multiplying `(hb_m)_y` in the `i`-th moment row. -/
def qBlockHB (i M : ℕ) (ψ : ℕ → ℝ) : ℝ :=
  -∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * ((if i = ℓ then (1 : ℝ) else 0) + coeffGamma i ℓ)

/-- Function-level definitional equation for `qBlockHB`. -/
theorem qBlockHB_def :
    qBlockHB = fun (i M : ℕ) (ψ : ℕ → ℝ) ↦
      -∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * ((if i = ℓ then (1 : ℝ) else 0) + coeffGamma i ℓ) := by rfl

/-- Evaluation formula for `qBlockHB`. -/
@[simp]
theorem qBlockHB_apply (i M : ℕ) (ψ : ℕ → ℝ) :
    qBlockHB i M ψ =
      -∑ ℓ ∈ Finset.Icc 1 M, ψ ℓ * ((if i = ℓ then (1 : ℝ) else 0) + coeffGamma i ℓ) := by rfl

/-- Repaired nonconservative matrix block entry multiplying `(hβ_n)_y` in the `i`-th moment row. -/
def qBlockHBeta (i n M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) : ℝ :=
  w_m * (if i = n then (1 : ℝ) else 0) - ∑ ℓ ∈ Finset.Icc 1 M, coeffB i n ℓ * ψ ℓ

/-- Function-level definitional equation for `qBlockHBeta`. -/
theorem qBlockHBeta_def :
    qBlockHBeta = fun (i n M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) ↦
      w_m * (if i = n then (1 : ℝ) else 0) - ∑ ℓ ∈ Finset.Icc 1 M, coeffB i n ℓ * ψ ℓ := by rfl

/-- Evaluation formula for `qBlockHBeta`. -/
@[simp]
theorem qBlockHBeta_apply (i n M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) :
    qBlockHBeta i n M w_m ψ =
      w_m * (if i = n then (1 : ℝ) else 0) - ∑ ℓ ∈ Finset.Icc 1 M, coeffB i n ℓ * ψ ℓ := by rfl

/-- Repaired nonconservative matrix block entry multiplying `(hη_n)_y` in the `i`-th moment row. -/
def qBlockHEta (i n M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) : ℝ :=
  -w_m * (if i = n then (1 : ℝ) else 0) + ∑ ℓ ∈ Finset.Icc 1 M, coeffB i n ℓ * ψ ℓ

/-- Function-level definitional equation for `qBlockHEta`. -/
theorem qBlockHEta_def :
    qBlockHEta = fun (i n M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) ↦
      -w_m * (if i = n then (1 : ℝ) else 0) + ∑ ℓ ∈ Finset.Icc 1 M, coeffB i n ℓ * ψ ℓ := by rfl

/-- Evaluation formula for `qBlockHEta`. -/
@[simp]
theorem qBlockHEta_apply (i n M : ℕ) (w_m : ℝ) (ψ : ℕ → ℝ) :
    qBlockHEta i n M w_m ψ =
      -w_m * (if i = n then (1 : ℝ) else 0) + ∑ ℓ ∈ Finset.Icc 1 M, coeffB i n ℓ * ψ ℓ := by rfl

/-- Exact contraction of the repaired nonconservative matrix blocks against the 1-D spatial
derivative vector `((hb_m)_y, (hβ_n)_y, (hη_n)_y)` reproduces `momentCouplingRhs`. -/
theorem qBlocks_mul_Uy_eq_momentCouplingRhs (M : ℕ) (w1_m w2_m hbm_y : ℝ)
    (ψ1 ψ2 hβ_y hη_y : ℕ → ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M) :
    qBlockHB i M ψ2 * hbm_y +
      ∑ n ∈ Finset.Icc 1 M, qBlockHBeta i n M w1_m ψ1 * hβ_y n +
      ∑ n ∈ Finset.Icc 1 M, qBlockHEta i n M w2_m ψ2 * hη_y n =
      momentCouplingRhs M i w1_m w2_m hbm_y ψ1 ψ2 hβ_y hη_y := by
  have hi_mem : i ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hi1, hiM⟩
  have hkr : ∀ (c : ℝ) (g : ℕ → ℝ),
      ∑ n ∈ Finset.Icc 1 M, c * (if i = n then (1 : ℝ) else 0) * g n = c * g i := by
    intro c g
    have hterm : ∀ n ∈ Finset.Icc 1 M,
        c * (if i = n then (1 : ℝ) else 0) * g n = if n = i then c * g i else 0 := by
      intro n _
      by_cases h : n = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 M) i]
    simp [hi_mem]
  have hbeta :
      ∑ n ∈ Finset.Icc 1 M, qBlockHBeta i n M w1_m ψ1 * hβ_y n =
        w1_m * hβ_y i -
          ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * ψ1 n * hβ_y ℓ := by
    simp only [qBlockHBeta_apply, sub_mul, Finset.sum_sub_distrib, hkr w1_m hβ_y]
    congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_mul _ _ _
  have heta :
      ∑ n ∈ Finset.Icc 1 M, qBlockHEta i n M w2_m ψ2 * hη_y n =
        -w2_m * hη_y i +
          ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * ψ2 n * hη_y ℓ := by
    simp only [qBlockHEta_apply, add_mul, Finset.sum_add_distrib, hkr (-w2_m) hη_y]
    congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_mul _ _ _
  have hsum_sub :
      ∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * (ψ1 n * hβ_y ℓ - ψ2 n * hη_y ℓ) =
        (∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * ψ1 n * hβ_y ℓ) -
          (∑ ℓ ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 M, coeffB i ℓ n * ψ2 n * hη_y ℓ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hbeta, heta, qBlockHB_apply, momentCouplingRhs_apply, hsum_sub]; ring

/-- Counterexample showing that swapping the second and third indices of `B` in the nonconservative
matrix block entry fails at `M = 2`, `i = 1`, `n = 2`, `w_m = 0`, `ψ = δ_1`, where the repaired
entry is `1 / 5` while the printed formula gives `-1 / 5`. -/
theorem counterexample_eq_Q_Piece_index_swap :
    let ψ : ℕ → ℝ := fun ℓ ↦ if ℓ = 1 then 1 else 0
    let printedEntry : ℝ :=
      (0 : ℝ) * (if (1 : ℕ) = 2 then (1 : ℝ) else 0) -
        ∑ ℓ ∈ Finset.Icc 1 2, coeffB 1 ℓ 2 * ψ ℓ
    qBlockHBeta 1 2 2 0 ψ = 1 / 5 ∧
      printedEntry = -(1 / 5) ∧
      qBlockHBeta 1 2 2 0 ψ ≠ printedEntry := by
  dsimp only
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hrep : qBlockHBeta 1 2 2 0 (fun ℓ ↦ if ℓ = 1 then 1 else 0) = 1 / 5 := by
    rw [qBlockHBeta_apply]
    simp only [hIcc, Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte, mul_zero,
      add_zero, mul_one, zero_sub]
    rw [coeffB_121]; norm_num
  have hpr :
      (0 : ℝ) * (if (1 : ℕ) = 2 then (1 : ℝ) else 0) -
          ∑ ℓ ∈ Finset.Icc 1 2, coeffB 1 ℓ 2 * (if ℓ = 1 then (1 : ℝ) else 0) =
        -(1 / 5) := by
    simp only [hIcc, Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte, mul_zero,
      add_zero, mul_one, zero_sub]
    rw [coeffB_112]
  exact ⟨hrep, hpr, by rw [hrep, hpr]; norm_num⟩

/-! ### 4. Initial condition profile expansions and sinusoidal projections -/

/-- Linear initial vertical profile `(1 / 2) * ζ` represented by `v_m = 1 / 4`, `β_1 = -1 / 4`. -/
theorem ex1_linear_profile (ζ : ℝ) :
    momentExpansion 1 (1 / 4) (fun k ↦ if k = 1 then -(1 / 4) else 0) ζ = (1 / 2) * ζ := by
  rw [momentExpansion_apply]
  simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, phi_one]
  ring

/-- Quadratic initial vertical profile `(3 / 2) * ζ * (1 - ζ)` represented by `v_m = 1 / 4`,
`β_1 = 0`, `β_2 = -1 / 4`. -/
theorem ex1_quadratic_profile (ζ : ℝ) :
    momentExpansion 2 (1 / 4) (fun k ↦ if k = 2 then -(1 / 4) else 0) ζ =
      (3 / 2) * ζ * (1 - ζ) := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [momentExpansion_apply, hIcc]
  simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton, OfNat.one_ne_ofNat,
    not_false_eq_true, ↓reduceIte, zero_mul, zero_add, phi_two]
  ring

/-- Repaired cubic initial vertical profile `3 * ζ * (1 - (5 / 2) * ζ + (5 / 3) * ζ^2)`
represented by `v_m = 1 / 4`, `β_1 = β_2 = 0`, `β_3 = -1 / 4`. -/
theorem ex1_cubic_profile_repaired (ζ : ℝ) :
    momentExpansion 3 (1 / 4) (fun k ↦ if k = 3 then -(1 / 4) else 0) ζ =
      3 * ζ * (1 - (5 / 2) * ζ + (5 / 3) * ζ ^ 2) := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [momentExpansion_apply, hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceIte, zero_mul,
    zero_add, phi_three]
  ring

/-- Counterexample showing that the printed cubic initial profile
`3 * ζ * (1 - (5 / 2) * ζ - (5 / 6) * ζ^2)` has mean `-13 / 8 ≠ 1 / 4`. -/
theorem counterexample_ex1_cubic_profile :
    (∫ ζ in (0 : ℝ)..1, 3 * ζ * (1 - (5 / 2) * ζ - (5 / 6) * ζ ^ 2)) = -(13 / 8) ∧
    (∫ ζ in (0 : ℝ)..1, 3 * ζ * (1 - (5 / 2) * ζ - (5 / 6) * ζ ^ 2)) ≠ 1 / 4 := by
  have hderiv : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s ^ 2 - (5 / 2) * s ^ 3 - (5 / 8) * s ^ 4)
        (3 * ζ * (1 - (5 / 2) * ζ - (5 / 6) * ζ ^ 2)) ζ := by
    intro ζ _
    have hd := (((hasDerivAt_pow 2 ζ).const_mul (3 / 2 : ℝ)).fun_sub
      ((hasDerivAt_pow 3 ζ).const_mul (5 / 2 : ℝ))).fun_sub
      ((hasDerivAt_pow 4 ζ).const_mul (5 / 8 : ℝ))
    convert hd using 1; ring
  have hcont : Continuous (fun ζ : ℝ ↦ 3 * ζ * (1 - (5 / 2) * ζ - (5 / 6) * ζ ^ 2)) := by
    fun_prop
  have hint :
      ∫ ζ in (0 : ℝ)..1, 3 * ζ * (1 - (5 / 2) * ζ - (5 / 6) * ζ ^ 2) = -(13 / 8) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    norm_num
  exact ⟨hint, by rw [hint]; norm_num⟩

private theorem integral_cubic_mul_sin_two_pi (c0 c1 c2 c3 : ℝ) :
    ∫ ζ in (0 : ℝ)..1, (c0 + c1 * ζ + c2 * ζ ^ 2 + c3 * ζ ^ 3) * Real.sin (2 * Real.pi * ζ) =
      -(c1 + c2 + c3) / (2 * Real.pi) + 6 * c3 / (2 * Real.pi) ^ 3 := by
  set k : ℝ := 2 * Real.pi
  have hk : k ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  let P : ℝ → ℝ := fun ζ ↦ -(c0 + c1 * ζ + c2 * ζ ^ 2 + c3 * ζ ^ 3) / k +
    (2 * c2 + 6 * c3 * ζ) / k ^ 3
  let Q : ℝ → ℝ := fun ζ ↦ (c1 + 2 * c2 * ζ + 3 * c3 * ζ ^ 2) / k ^ 2 - 6 * c3 / k ^ 4
  let F : ℝ → ℝ := fun ζ ↦ P ζ * Real.cos (k * ζ) + Q ζ * Real.sin (k * ζ)
  have hderiv : ∀ ζ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((c0 + c1 * ζ + c2 * ζ ^ 2 + c3 * ζ ^ 3) * Real.sin (k * ζ)) ζ := by
    intro ζ _
    have hkx : HasDerivAt (fun τ : ℝ ↦ k * τ) k ζ := by
      simpa using (hasDerivAt_id' ζ).const_mul k
    have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (k * τ)) (-Real.sin (k * ζ) * k) ζ :=
      (Real.hasDerivAt_cos (k * ζ)).comp ζ hkx
    have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (k * τ)) (Real.cos (k * ζ) * k) ζ :=
      (Real.hasDerivAt_sin (k * ζ)).comp ζ hkx
    have hp0 : HasDerivAt (fun τ : ℝ ↦ c0 + c1 * τ + c2 * τ ^ 2 + c3 * τ ^ 3)
        (c1 + 2 * c2 * ζ + 3 * c3 * ζ ^ 2) ζ := by
      have hd := (((hasDerivAt_const ζ c0).fun_add ((hasDerivAt_id' ζ).const_mul c1)).fun_add
        ((hasDerivAt_pow 2 ζ).const_mul c2)).fun_add ((hasDerivAt_pow 3 ζ).const_mul c3)
      convert hd using 1; norm_num; ring
    have hp2 : HasDerivAt (fun τ : ℝ ↦ 2 * c2 + 6 * c3 * τ) (6 * c3) ζ := by
      have hd := (hasDerivAt_const ζ (2 * c2)).fun_add ((hasDerivAt_id' ζ).const_mul (6 * c3))
      convert hd using 1; ring
    have hP : HasDerivAt P (-(c1 + 2 * c2 * ζ + 3 * c3 * ζ ^ 2) / k + 6 * c3 / k ^ 3) ζ :=
      (hp0.fun_neg.div_const k).fun_add (hp2.div_const (k ^ 3))
    have hp1 : HasDerivAt (fun τ : ℝ ↦ c1 + 2 * c2 * τ + 3 * c3 * τ ^ 2)
        (2 * c2 + 6 * c3 * ζ) ζ := by
      have hd := ((hasDerivAt_const ζ c1).fun_add ((hasDerivAt_id' ζ).const_mul (2 * c2))).fun_add
        ((hasDerivAt_pow 2 ζ).const_mul (3 * c3))
      convert hd using 1; norm_num; ring
    have hQ : HasDerivAt Q ((2 * c2 + 6 * c3 * ζ) / k ^ 2) ζ :=
      (hp1.div_const (k ^ 2)).sub_const (6 * c3 / k ^ 4)
    have hF := (hP.fun_mul hcos).fun_add (hQ.fun_mul hsin)
    convert hF using 1
    simp only [P, Q]; field_simp [hk]; ring
  have hcont : Continuous
      (fun ζ : ℝ ↦ (c0 + c1 * ζ + c2 * ζ ^ 2 + c3 * ζ ^ 3) * Real.sin (k * ζ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [F, P, Q, k, mul_one, mul_zero, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero,
    Real.sin_zero, one_pow, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)]
  field_simp [hk]; ring

/-- The sinusoidal vertical profile `(1 / 4) * sin(2πζ)` has zero depth average on `[0, 1]`. -/
theorem ex3_sin_mean_zero :
    ∫ ζ in (0 : ℝ)..1, (1 / 4 : ℝ) * Real.sin (2 * Real.pi * ζ) = 0 := by
  have h := integral_cubic_mul_sin_two_pi (1 / 4) 0 0 0
  have hfun : (fun ζ : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * Real.pi * ζ)) =
      fun ζ : ℝ ↦ (1 / 4 + 0 * ζ + 0 * ζ ^ 2 + 0 * ζ ^ 3) * Real.sin (2 * Real.pi * ζ) := by
    funext ζ; ring
  rw [hfun, h]; ring

/-- Exact first Legendre moment `β_1 = 3 / (4π)` of `(1 / 4) * sin(2πζ)`. -/
theorem ex3_beta1 :
    (2 * (1 : ℕ) + 1 : ℝ) *
      ∫ ζ in (0 : ℝ)..1, phi 1 ζ * ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * ζ)) =
      3 / (4 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h := integral_cubic_mul_sin_two_pi (1 / 4) (-(1 / 2)) 0 0
  have hfun :
      (fun ζ : ℝ ↦ phi 1 ζ * ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * ζ))) =
        fun ζ : ℝ ↦ (1 / 4 + -(1 / 2) * ζ + 0 * ζ ^ 2 + 0 * ζ ^ 3) *
          Real.sin (2 * Real.pi * ζ) := by
    funext ζ; rw [phi_one]; ring
  rw [hfun, h]; field_simp [hpi]; ring

/-- Exact second Legendre moment `β_2 = 0` of `(1 / 4) * sin(2πζ)`. -/
theorem ex3_beta2 :
    (2 * (2 : ℕ) + 1 : ℝ) *
      ∫ ζ in (0 : ℝ)..1, phi 2 ζ * ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * ζ)) = 0 := by
  have h := integral_cubic_mul_sin_two_pi (1 / 4) (-(3 / 2)) (3 / 2) 0
  have hfun :
      (fun ζ : ℝ ↦ phi 2 ζ * ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * ζ))) =
        fun ζ : ℝ ↦ (1 / 4 + -(3 / 2) * ζ + (3 / 2) * ζ ^ 2 + 0 * ζ ^ 3) *
          Real.sin (2 * Real.pi * ζ) := by
    funext ζ; rw [phi_two]; ring
  rw [hfun, h]; ring

/-- Exact third Legendre moment `β_3 = 7 / (4π^3) * (π^2 - 15)` of `(1 / 4) * sin(2πζ)`. -/
theorem ex3_beta3 :
    (2 * (3 : ℕ) + 1 : ℝ) *
      ∫ ζ in (0 : ℝ)..1, phi 3 ζ * ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * ζ)) =
      7 / (4 * Real.pi ^ 3) * (Real.pi ^ 2 - 15) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h := integral_cubic_mul_sin_two_pi (1 / 4) (-3) (15 / 2) (-5)
  have hfun :
      (fun ζ : ℝ ↦ phi 3 ζ * ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * ζ))) =
        fun ζ : ℝ ↦ (1 / 4 + -3 * ζ + (15 / 2) * ζ ^ 2 + -5 * ζ ^ 3) *
          Real.sin (2 * Real.pi * ζ) := by
    funext ζ; rw [phi_three]; ring
  rw [hfun, h]; field_simp [hpi]; ring

end

end

end Papers.arxiv_2511_23153
