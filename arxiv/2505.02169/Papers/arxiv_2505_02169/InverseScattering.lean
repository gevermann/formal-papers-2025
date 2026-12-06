module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02169.JostSPPS
public import Papers.arxiv_2505_02169.SolitonExamples

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Section 5: Inverse Scattering Equations `(s1)–(s4)`, Convergence, and Erratum 5

Formalization of Section 5 (analytic inverse scattering equations) of Vladislav V. Kravchenko,
*Spectral parameter power series for Zakharov-Shabat direct and inverse scattering problems*
(`arXiv:2505.02169v1`), under standard Lean axioms:

1. Pointwise discrete eigenvalue SPPS equations `(s3)` `(908)` and `(s4)` `(915)`, truncated forms
   `zsInvEq3LHS` and `zsInvEq4LHS`, and pointwise convergence `tendsto_zsInvEq3LHS` and
   `tendsto_zsInvEq4LHS`.
2. Real-line inverse scattering equations `(s1)` `(886)` (with Erratum 5 repair `Re a_n(x)` in the
   middle term) and `(s2)` `(895)`, truncated operators `zsInvEq1LHS` and `zsInvEq2LHS`,
   algebraic remainder identities `zsInvEq1LHS_sub_eq` and `zsInvEq2LHS_sub_eq`, and global
   `L²(ℝ)` convergence `tendsto_eLpNorm_zsInvEq1LHS` and `tendsto_eLpNorm_zsInvEq2LHS`.
3. Exact SPPS coefficients of `qEx1 1` (`zsLeftSPPSCoeff_qEx1_one`, `zsRightSPPSCoeff_qEx1_one`),
   partial-sum identities `zsSPPSCoeff_qEx1_one_partialSums`, and `erratum5_counterexample` at
   `r = 0`, `x = Real.log 2`.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex Finset
open scoped ENNReal Topology

/-! ### 1. Discrete eigenvalue inverse scattering equations `(s3)` `(908)` and `(s4)` `(915)` -/

/-- Discrete eigenvalue inverse scattering equation `(s3)` (`(908)`) at an open upper half-plane
eigenvalue `ρ` with norming constant `c = normingConstant q ρ` and Cayley parameter `z`. -/
theorem zsInvEq3_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ_eig : IsZSEigenvalue q ρ) (x : ℝ) :
    let c := normingConstant q ρ
    let z := Complex.cayleyUpperToDisk ρ
    Complex.exp (-Complex.I * ρ * (x : ℂ)) * (z + 1) *
        (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).re : ℂ)) +
      c * Complex.exp (Complex.I * ρ * (x : ℂ)) * (z + 1) *
        (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).im : ℂ)) =
      -Complex.exp (-Complex.I * ρ * (x : ℂ)) := by
  obtain ⟨hρ, ha⟩ := isZSEigenvalue_iff.mp hρ_eig
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hprop := congrArg Prod.fst
    ((zsJostPhi_eq_normingConstant_smul hq_pc1.continuous hq_int hρ.le ha).2 x)
  simp only [Prod.smul_fst, smul_eq_mul] at hprop
  rw [zsJostPhi_fst_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    zsJostPsi_fst_eq_cayley_tsum hq_pc1 hsq hqp hρ x] at hprop
  dsimp only; linear_combination hprop

/-- Discrete eigenvalue inverse scattering equation `(s4)` (`(915)`) at an open upper half-plane
eigenvalue `ρ` with norming constant `c = normingConstant q ρ` and Cayley parameter `z`. -/
theorem zsInvEq4_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ_eig : IsZSEigenvalue q ρ) (x : ℝ) :
    let c := normingConstant q ρ
    let z := Complex.cayleyUpperToDisk ρ
    Complex.exp (-Complex.I * ρ * (x : ℂ)) * (z + 1) *
        (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).im : ℂ)) -
      c * Complex.exp (Complex.I * ρ * (x : ℂ)) * (z + 1) *
        (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) =
      c * Complex.exp (Complex.I * ρ * (x : ℂ)) := by
  obtain ⟨hρ, ha⟩ := isZSEigenvalue_iff.mp hρ_eig
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hprop := congrArg Prod.snd
    ((zsJostPhi_eq_normingConstant_smul hq_pc1.continuous hq_int hρ.le ha).2 x)
  simp only [Prod.smul_snd, smul_eq_mul] at hprop
  rw [zsJostPhi_snd_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    zsJostPsi_snd_eq_cayley_tsum hq_pc1 hsq hqp hρ x] at hprop
  dsimp only; linear_combination hprop

/-- Truncated LHS of discrete equation `(s3)` (`(908)`) up to index `N`. -/
@[nolint defsWithUnderscore]
noncomputable def zsInvEq3LHS (q : ℝ → ℝ) (p : DiscreteEigenpair) (x : ℝ) (N : ℕ) : ℂ :=
  let z := Complex.cayleyUpperToDisk p.eigenvalue
  Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
      (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).re : ℂ)) +
    p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
      (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).im : ℂ))

theorem zsInvEq3LHS_def : zsInvEq3LHS = fun q p (x : ℝ) N ↦
    let z := Complex.cayleyUpperToDisk p.eigenvalue
    Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
        (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).re : ℂ)) +
      p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
        (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).im : ℂ)) :=
  by rfl

@[simp] theorem zsInvEq3LHS_apply (q : ℝ → ℝ) (p : DiscreteEigenpair) (x : ℝ) (N : ℕ) :
    zsInvEq3LHS q p x N =
      let z := Complex.cayleyUpperToDisk p.eigenvalue
      Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
          (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).re : ℂ)) +
        p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
          (∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).im : ℂ)) := by rfl

/-- Truncated LHS of discrete equation `(s4)` (`(915)`) up to index `N`. -/
@[nolint defsWithUnderscore]
noncomputable def zsInvEq4LHS (q : ℝ → ℝ) (p : DiscreteEigenpair) (x : ℝ) (N : ℕ) : ℂ :=
  let z := Complex.cayleyUpperToDisk p.eigenvalue
  Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
      (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).im : ℂ)) -
    p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
      (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).re : ℂ))

theorem zsInvEq4LHS_def : zsInvEq4LHS = fun q p (x : ℝ) N ↦
    let z := Complex.cayleyUpperToDisk p.eigenvalue
    Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
        (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).im : ℂ)) -
      p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
        (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) :=
  by rfl

@[simp] theorem zsInvEq4LHS_apply (q : ℝ → ℝ) (p : DiscreteEigenpair) (x : ℝ) (N : ℕ) :
    zsInvEq4LHS q p x N =
      let z := Complex.cayleyUpperToDisk p.eigenvalue
      Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
          (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).im : ℂ)) -
        p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)) * (z + 1) *
          (∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) := by rfl

private lemma zsInvEq3LHS_sub_eq {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {p : DiscreteEigenpair}
    (hρ_eig : IsZSEigenvalue q p.eigenvalue) (hc : p.norming = normingConstant q p.eigenvalue)
    (x : ℝ) (N : ℕ) :
    zsInvEq3LHS q p x N - (-Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ))) =
      (zsPhi1PartialSum q x N p.eigenvalue - (zsJostPhi q p.eigenvalue x).1) -
        p.norming * (zsPsi1PartialSum q x N p.eigenvalue - (zsJostPsi q p.eigenvalue x).1) := by
  obtain ⟨hρ, ha⟩ := isZSEigenvalue_iff.mp hρ_eig
  have hprop := congrArg Prod.fst
    ((zsJostPhi_eq_normingConstant_smul hq_cont hq_int hρ.le ha).2 x)
  simp only [Prod.smul_fst, smul_eq_mul] at hprop
  rw [← hc] at hprop
  rw [zsInvEq3LHS_apply, zsPhi1PartialSum_apply, zsPsi1PartialSum_apply]
  dsimp only; rw [hprop]; ring

private lemma zsInvEq4LHS_sub_eq {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) {p : DiscreteEigenpair}
    (hρ_eig : IsZSEigenvalue q p.eigenvalue) (hc : p.norming = normingConstant q p.eigenvalue)
    (x : ℝ) (N : ℕ) :
    zsInvEq4LHS q p x N - p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)) =
      (zsPhi2PartialSum q x N p.eigenvalue - (zsJostPhi q p.eigenvalue x).2) -
        p.norming * (zsPsi2PartialSum q x N p.eigenvalue - (zsJostPsi q p.eigenvalue x).2) := by
  obtain ⟨hρ, ha⟩ := isZSEigenvalue_iff.mp hρ_eig
  have hprop := congrArg Prod.snd
    ((zsJostPhi_eq_normingConstant_smul hq_cont hq_int hρ.le ha).2 x)
  simp only [Prod.smul_snd, smul_eq_mul] at hprop
  rw [← hc] at hprop
  rw [zsInvEq4LHS_apply, zsPhi2PartialSum_apply, zsPsi2PartialSum_apply]
  dsimp only; rw [hprop]; ring

private lemma tendsto_zero_of_norm_sub_le_tail {f : ℕ → ℂ} {L : ℂ} (c : ℕ → ℂ) (C : ℝ)
    (hle : ∀ N : ℕ, ‖L - f N‖ ≤ Real.sqrt (∑' k : ℕ, ‖c (N + 1 + k)‖ ^ 2) * C) :
    Tendsto f atTop (𝓝 L) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖c (N + 1 + k)‖ ^ 2) atTop (𝓝 0) :=
    ((tendsto_sum_nat_add (fun n ↦ ‖c n‖ ^ 2)).comp
      (tendsto_add_atTop_nat 1)).congr fun N ↦ tsum_congr fun k ↦ by rw [Nat.add_comm]
  have hlim : Tendsto (fun N : ℕ ↦ Real.sqrt (∑' k : ℕ, ‖c (N + 1 + k)‖ ^ 2) * C)
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using htail.sqrt.mul_const C
  refine squeeze_zero_norm (fun N ↦ ?_) hlim
  rw [norm_sub_rev]
  exact hle N

/-- Pointwise convergence of the truncated discrete inverse scattering equation `(s3)` (`(908)`)
to `-exp (-i ρ x)` as `N → ∞` at any discrete eigenpair `(ρ, c(ρ))`. -/
theorem tendsto_zsInvEq3LHS {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {p : DiscreteEigenpair} (hρ_eig : IsZSEigenvalue q p.eigenvalue)
    (hc : p.norming = normingConstant q p.eigenvalue) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ zsInvEq3LHS q p x N) atTop
      (𝓝 (-Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ)))) := by
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hρ := (isZSEigenvalue_iff.mp hρ_eig).1
  have hφ1 := tendsto_zero_of_norm_sub_le_tail (zsLeftSPPSCoeff q x) _ fun N ↦ by
    simpa only [zsLeftSPPSTailNorm_apply] using
      norm_zsJostPhi_fst_sub_partialSum_le hq_pc1 hsq hqp hρ x N
  have hψ1 := tendsto_zero_of_norm_sub_le_tail (zsRightSPPSCoeff q x) _ fun N ↦ by
    simpa only [zsRightSPPSTailNorm_apply] using
      norm_zsJostPsi_fst_sub_partialSum_le hq_pc1 hsq hqp hρ x N
  have hdiff : Tendsto (fun N : ℕ ↦
      zsInvEq3LHS q p x N - (-Complex.exp (-Complex.I * p.eigenvalue * (x : ℂ))))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦
        (zsPhi1PartialSum q x N p.eigenvalue - (zsJostPhi q p.eigenvalue x).1) -
          p.norming * (zsPsi1PartialSum q x N p.eigenvalue - (zsJostPsi q p.eigenvalue x).1))
        atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        (hφ1.sub_const (zsJostPhi q p.eigenvalue x).1).sub
          ((hψ1.sub_const (zsJostPsi q p.eigenvalue x).1).const_mul p.norming)
    exact h0.congr fun N ↦ (zsInvEq3LHS_sub_eq hq_pc1.continuous hq_int hρ_eig hc x N).symm
  exact tendsto_sub_nhds_zero_iff.mp hdiff

/-- Pointwise convergence of the truncated discrete inverse scattering equation `(s4)` (`(915)`)
to `c(ρ) exp (i ρ x)` as `N → ∞` at any discrete eigenpair `(ρ, c(ρ))`. -/
theorem tendsto_zsInvEq4LHS {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {p : DiscreteEigenpair} (hρ_eig : IsZSEigenvalue q p.eigenvalue)
    (hc : p.norming = normingConstant q p.eigenvalue) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ zsInvEq4LHS q p x N) atTop
      (𝓝 (p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)))) := by
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hρ := (isZSEigenvalue_iff.mp hρ_eig).1
  have hφ2 := tendsto_zero_of_norm_sub_le_tail (zsLeftSPPSCoeff q x) _ fun N ↦ by
    simpa only [zsLeftSPPSTailNorm_apply] using
      norm_zsJostPhi_snd_sub_partialSum_le hq_pc1 hsq hqp hρ x N
  have hψ2 := tendsto_zero_of_norm_sub_le_tail (zsRightSPPSCoeff q x) _ fun N ↦ by
    simpa only [zsRightSPPSTailNorm_apply] using
      norm_zsJostPsi_snd_sub_partialSum_le hq_pc1 hsq hqp hρ x N
  have hdiff : Tendsto (fun N : ℕ ↦
      zsInvEq4LHS q p x N - p.norming * Complex.exp (Complex.I * p.eigenvalue * (x : ℂ)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦
        (zsPhi2PartialSum q x N p.eigenvalue - (zsJostPhi q p.eigenvalue x).2) -
          p.norming * (zsPsi2PartialSum q x N p.eigenvalue - (zsJostPsi q p.eigenvalue x).2))
        atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        (hφ2.sub_const (zsJostPhi q p.eigenvalue x).2).sub
          ((hψ2.sub_const (zsJostPsi q p.eigenvalue x).2).const_mul p.norming)
    exact h0.congr fun N ↦ (zsInvEq4LHS_sub_eq hq_pc1.continuous hq_int hρ_eig hc x N).symm
  exact tendsto_sub_nhds_zero_iff.mp hdiff

/-! ### 2. Real-line inverse scattering equations `(s1)` `(886)` (repaired) and `(s2)` `(895)` -/

/-- Truncated LHS of the first real-line inverse scattering equation `(s1)` (`(886)`), with the
Erratum 5 repair `Re a_n(x)` replacing the source's misprinted `Im b_n(x)` in the middle term. -/
@[nolint defsWithUnderscore]
noncomputable def zsInvEq1LHS (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (r : ℝ) : ℂ :=
  let z := Complex.cayleyUpperToDisk (r : ℂ)
  Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
      (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).re : ℂ)) -
    scatteringA q r * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (star z + 1) *
      (∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (star z) ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) +
    scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
      (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).im : ℂ))

theorem zsInvEq1LHS_def : zsInvEq1LHS = fun q (x : ℝ) N (r : ℝ) ↦
    let z := Complex.cayleyUpperToDisk (r : ℂ)
    Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
        (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).re : ℂ)) -
      scatteringA q r * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (star z + 1) *
        (∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (star z) ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) +
      scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
        (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).im : ℂ)) :=
  by rfl

@[simp] theorem zsInvEq1LHS_apply (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (r : ℝ) :
    zsInvEq1LHS q x N r =
      let z := Complex.cayleyUpperToDisk (r : ℂ)
      Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
          (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).re : ℂ)) -
        scatteringA q r * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (star z + 1) *
          (∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * (star z) ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) +
        scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
          (∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).im : ℂ)) := by rfl

/-- Truncated LHS of the second real-line inverse scattering equation `(s2)` (`(895)`). -/
@[nolint defsWithUnderscore]
noncomputable def zsInvEq2LHS (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (r : ℝ) : ℂ :=
  let z := Complex.cayleyUpperToDisk (r : ℂ)
  Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
      (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).im : ℂ)) -
    scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
      (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) -
    scatteringA q r * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (star z + 1) *
      (∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (star z) ^ n * ((zsRightSPPSCoeff q x n).im : ℂ))

theorem zsInvEq2LHS_def : zsInvEq2LHS = fun q (x : ℝ) N (r : ℝ) ↦
    let z := Complex.cayleyUpperToDisk (r : ℂ)
    Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
        (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).im : ℂ)) -
      scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
        (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) -
      scatteringA q r * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (star z + 1) *
        (∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (star z) ^ n * ((zsRightSPPSCoeff q x n).im : ℂ)) := by rfl

@[simp] theorem zsInvEq2LHS_apply (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (r : ℝ) :
    zsInvEq2LHS q x N r =
      let z := Complex.cayleyUpperToDisk (r : ℂ)
      Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
          (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).im : ℂ)) -
        scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
          (∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) -
        scatteringA q r * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (star z + 1) *
          (∑ n ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ n * (star z) ^ n * ((zsRightSPPSCoeff q x n).im : ℂ)) := by rfl

/-- Remainder decomposition of the truncated first inverse scattering equation `(s1)` (`(886)`) in
terms of the Jost partial-sum remainders. -/
theorem zsInvEq1LHS_sub_eq {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (x : ℝ) (N : ℕ) (r : ℝ) :
    zsInvEq1LHS q x N r -
        (scatteringA q r - 1) * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) =
      -(zsJostPhi q r x).1 + zsPhi1PartialSum q x N r +
        (scatteringA q r * ((zsJostPsi q (-(r : ℂ)) x).2 - zsPsi2PartialSum q x N (-(r : ℂ))) +
          scatteringB q r * ((zsJostPsi q r x).1 - zsPsi1PartialSum q x N r)) := by
  have hcomb := congrArg Prod.fst (zsJostPhi_eq_scattering_comb hq_cont hq_int r x)
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, zsTilde_apply] at hcomb
  rw [zsInvEq1LHS_apply, zsPhi1PartialSum_apply, zsPsi1PartialSum_apply, zsPsi2PartialSum_apply,
    ← Complex.star_cayleyUpperToDisk_ofReal r]
  dsimp only; rw [hcomb]
  have hexp : Complex.exp (Complex.I * (-(r : ℂ)) * (x : ℂ)) =
      Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) := by congr 1; ring
  rw [hexp]; ring

/-- Remainder decomposition of the truncated second inverse scattering equation `(s2)` (`(895)`) in
terms of the Jost partial-sum remainders. -/
theorem zsInvEq2LHS_sub_eq {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (x : ℝ) (N : ℕ) (r : ℝ) :
    zsInvEq2LHS q x N r - scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) =
      -((zsJostPhi q r x).2 - zsPhi2PartialSum q x N r) +
        (scatteringB q r * ((zsJostPsi q r x).2 - zsPsi2PartialSum q x N r) -
          scatteringA q r *
            ((zsJostPsi q (-(r : ℂ)) x).1 - zsPsi1PartialSum q x N (-(r : ℂ)))) := by
  have hcomb := congrArg Prod.snd (zsJostPhi_eq_scattering_comb hq_cont hq_int r x)
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zsTilde_apply] at hcomb
  rw [zsInvEq2LHS_apply, zsPhi2PartialSum_apply, zsPsi1PartialSum_apply, zsPsi2PartialSum_apply,
    ← Complex.star_cayleyUpperToDisk_ofReal r]
  dsimp only; rw [hcomb]
  have hexp : Complex.exp (Complex.I * (-(r : ℂ)) * (x : ℂ)) =
      Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) := by congr 1; ring
  rw [hexp]; ring

private lemma norm_scattering_le_one {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_int : Integrable q volume) (r : ℝ) :
    ‖scatteringA q r‖ ≤ 1 ∧ ‖scatteringB q r‖ ≤ 1 := by
  have h := norm_scatteringA_sq_add_norm_scatteringB_sq hq_cont hq_int r
  exact ⟨by nlinarith [norm_nonneg (scatteringA q r), sq_nonneg (‖scatteringB q r‖)],
    by nlinarith [norm_nonneg (scatteringB q r), sq_nonneg (‖scatteringA q r‖)]⟩

private lemma continuous_range_sum (N : ℕ) (f : ℕ → ℝ → ℂ) (hf : ∀ n, Continuous (f n)) :
    Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range N, f n r) := by
  induction N with
  | zero => simp [continuous_const]
  | succ k ih => simpa only [Finset.sum_range_succ] using ih.fun_add (hf k)

private lemma continuous_jostLeft_real {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    Continuous (fun r : ℝ ↦ ODE.jostLeft Q (r : ℂ) x) := by
  have heq : (fun r : ℝ ↦ ODE.jostLeft Q (r : ℂ) x) = fun r : ℝ ↦
      Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) +
        ∫ t in Iio x, ODE.levinKernelLeft Q x t * Complex.exp (-Complex.I * (r : ℂ) * (t : ℂ)) :=
    funext fun r ↦ ODE.jostLeft_eq_levin Q (r : ℂ) x
  rw [heq]
  refine (Complex.continuous_exp.comp (by fun_prop)).fun_add
    (MeasureTheory.continuous_of_dominated (μ := volume.restrict (Iio x))
      (bound := fun t ↦ ‖ODE.levinKernelLeft Q x t‖) ?_ ?_
      (hQ.integrableOn_levinKernelLeft_Iio x).norm ?_)
  · intro r; exact (hQ.integrableOn_levinKernelLeft_Iio x).aestronglyMeasurable.mul
      (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  · intro r; filter_upwards with t
    rw [norm_mul, Complex.norm_exp, show (-Complex.I * (r : ℂ) * (t : ℂ)).re = 0 by simp,
      Real.exp_zero, mul_one]
  · filter_upwards with t
    exact continuous_const.fun_mul (Complex.continuous_exp.comp (by fun_prop))

private lemma continuous_jostRight_real {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    Continuous (fun r : ℝ ↦ ODE.jostRight Q (r : ℂ) x) := by
  have heq : (fun r : ℝ ↦ ODE.jostRight Q (r : ℂ) x) = fun r : ℝ ↦
      Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) +
        ∫ t in Ioi x, ODE.levinKernelRight Q x t * Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) :=
    funext fun r ↦ ODE.jostRight_apply Q (r : ℂ) x
  rw [heq]
  refine (Complex.continuous_exp.comp (by fun_prop)).fun_add
    (MeasureTheory.continuous_of_dominated (μ := volume.restrict (Ioi x))
      (bound := fun t ↦ ‖ODE.levinKernelRight Q x t‖) ?_ ?_
      (hQ.integrableOn_levinKernelRight_Ioi x).norm ?_)
  · intro r; exact (hQ.integrableOn_levinKernelRight_Ioi x).aestronglyMeasurable.mul
      (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  · intro r; filter_upwards with t
    rw [norm_mul, Complex.norm_exp, show (Complex.I * (r : ℂ) * (t : ℂ)).re = 0 by simp,
      Real.exp_zero, mul_one]
  · filter_upwards with t
    exact continuous_const.fun_mul (Complex.continuous_exp.comp (by fun_prop))

private lemma continuous_zsJostPhi_real {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Continuous (fun r : ℝ ↦ zsJostPhi q (r : ℂ) x) := by
  have hQ1 := isFaddeevPotential_zsPot1 hq_pc1 hsq hqp
  have hQ2 := isFaddeevPotential_zsPot2 hq_pc1 hsq hqp
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have h1 : Continuous (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) x).1) :=
    (continuous_const.fun_mul ((continuous_jostLeft_real hQ1 x).fun_add
      (continuous_jostLeft_real hQ2 x))).congr fun r ↦ by
        rw [zsJostPhi_fst_eq, congrFun (zsU_L_eq_jostLeft hq_pc1 hq_int hQ1 (by simp)) x,
          congrFun (zsV_L_eq_jostLeft hq_pc1 hq_int hQ1 (by simp)) x]
  have h2 : Continuous (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) x).2) :=
    (continuous_const.fun_mul ((continuous_jostLeft_real hQ1 x).fun_sub
      (continuous_jostLeft_real hQ2 x))).congr fun r ↦ by
        rw [zsJostPhi_snd_eq, congrFun (zsU_L_eq_jostLeft hq_pc1 hq_int hQ1 (by simp)) x,
          congrFun (zsV_L_eq_jostLeft hq_pc1 hq_int hQ1 (by simp)) x]
  exact h1.prodMk h2

private lemma continuous_zsJostPsi_real {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Continuous (fun r : ℝ ↦ zsJostPsi q (r : ℂ) x) := by
  have hQ1 := isFaddeevPotential_zsPot1 hq_pc1 hsq hqp
  have hQ2 := isFaddeevPotential_zsPot2 hq_pc1 hsq hqp
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have h1 : Continuous (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).1) :=
    (continuous_const.fun_mul ((continuous_jostRight_real hQ1 x).fun_sub
      (continuous_jostRight_real hQ2 x))).congr fun r ↦ by
        rw [zsJostPsi_fst_eq, congrFun (zsU_R_eq_jostRight hq_pc1 hq_int hQ1 (by simp)) x,
          congrFun (zsV_R_eq_jostRight hq_pc1 hq_int hQ1 (by simp)) x]
  have h2 : Continuous (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).2) :=
    (continuous_const.fun_mul ((continuous_jostRight_real hQ1 x).fun_add
      (continuous_jostRight_real hQ2 x))).congr fun r ↦ by
        rw [zsJostPsi_snd_eq, congrFun (zsU_R_eq_jostRight hq_pc1 hq_int hQ1 (by simp)) x,
          congrFun (zsV_R_eq_jostRight hq_pc1 hq_int hQ1 (by simp)) x]
  exact h1.prodMk h2

private lemma continuous_cayley_real :
    Continuous (fun r : ℝ ↦ Complex.cayleyUpperToDisk (r : ℂ)) :=
  ((continuous_const.fun_add (continuous_const.fun_mul Complex.continuous_ofReal)).div
    (continuous_const.fun_sub (continuous_const.fun_mul Complex.continuous_ofReal))
    fun r ↦ Complex.one_div_two_sub_I_mul_ne_zero (by simp)).congr fun r ↦
      (Complex.cayleyUpperToDisk_apply (r : ℂ)).symm

private lemma continuous_scatteringA_real {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    Continuous (fun r : ℝ ↦ scatteringA q (r : ℂ)) := by
  have hφ := continuous_zsJostPhi_real hq_pc1 hsq hqp 0
  have hψ := continuous_zsJostPsi_real hq_pc1 hsq hqp 0
  exact ((hφ.fst.fun_mul hψ.snd).fun_sub (hφ.snd.fun_mul hψ.fst)).congr fun r ↦ by
    rw [scatteringA_apply, zsWronskian_apply]

private lemma continuous_scatteringB_real {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    Continuous (fun r : ℝ ↦ scatteringB q r) := by
  have hφ := continuous_zsJostPhi_real hq_pc1 hsq hqp 0
  have hψ : Continuous (fun r : ℝ ↦ zsJostPsi q (-(r : ℂ)) 0) :=
    ((continuous_zsJostPsi_real hq_pc1 hsq hqp 0).comp continuous_neg).congr fun r ↦ by
      simp [Complex.ofReal_neg]
  exact ((hψ.snd.fun_mul hφ.snd).fun_sub (hψ.fst.fun_neg.fun_mul hφ.fst)).congr fun r ↦ by
    rw [scatteringB_apply, zsWronskian_apply, zsTilde_apply]

private lemma continuous_zsPsiPartialSum_real (q : ℝ → ℝ) (x : ℝ) (N : ℕ) :
    Continuous (fun r : ℝ ↦ zsPsi1PartialSum q x N (r : ℂ)) ∧
    Continuous (fun r : ℝ ↦ zsPsi2PartialSum q x N (r : ℂ)) := by
  have hc := continuous_cayley_real
  have hc1 : Continuous (fun r : ℝ ↦ Complex.cayleyUpperToDisk (r : ℂ) + 1) :=
    hc.fun_add continuous_const
  have hexp : Continuous (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.fun_mul Complex.continuous_ofReal).fun_mul
      continuous_const)
  have hs1 : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n *
      (Complex.cayleyUpperToDisk (r : ℂ)) ^ n * ((zsRightSPPSCoeff q x n).im : ℂ)) :=
    continuous_range_sum (N + 1) _ fun n ↦
      (continuous_const.fun_mul (hc.pow n)).fun_mul continuous_const
  have hs2 : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n *
      (Complex.cayleyUpperToDisk (r : ℂ)) ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) :=
    continuous_range_sum (N + 1) _ fun n ↦
      (continuous_const.fun_mul (hc.pow n)).fun_mul continuous_const
  refine ⟨((hexp.fun_neg.fun_mul hc1).fun_mul hs1).congr fun r ↦ by
      rw [zsPsi1PartialSum_apply]; ring,
    (hexp.fun_mul (continuous_const.fun_add (hc1.fun_mul hs2))).congr
      fun r ↦ (zsPsi2PartialSum_apply q x N (r : ℂ)).symm⟩

private lemma eLpNorm_comp_neg {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun r : ℝ ↦ f (-r)) 2 volume = eLpNorm f 2 volume :=
  eLpNorm_comp_measurePreserving hf (Measure.measurePreserving_neg volume)

/-- Global `L²(ℝ)` convergence of the truncated first inverse scattering equation `(s1)` (`(886)`,
with Erratum 5 repair) to `(a(r) - 1) e^{-i r x}` as `N → ∞`. -/
theorem tendsto_eLpNorm_zsInvEq1LHS {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun r : ℝ ↦
        zsInvEq1LHS q x N r - (scatteringA q r - 1) * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)))
      2 volume) atTop (𝓝 0) := by
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hcontA := continuous_scatteringA_real hq_pc1 hsq hqp
  have hcontB := continuous_scatteringB_real hq_pc1 hsq hqp
  have hcontPsi := continuous_zsJostPsi_real hq_pc1 hsq hqp x
  have h_le : ∀ N : ℕ, eLpNorm (fun r : ℝ ↦ zsInvEq1LHS q x N r -
        (scatteringA q r - 1) * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ))) 2 volume ≤
      eLpNorm (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) x).1 - zsPhi1PartialSum q x N (r : ℂ)) 2 volume +
      (eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).2 - zsPsi2PartialSum q x N (r : ℂ)) 2 volume +
      eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).1 - zsPsi1PartialSum q x N (r : ℂ))
        2 volume) := fun N ↦ by
    obtain ⟨hcontPs1, hcontPs2⟩ := continuous_zsPsiPartialSum_real q x N
    let g₁ : ℝ → ℂ := fun r ↦ (zsJostPhi q (r : ℂ) x).1 - zsPhi1PartialSum q x N (r : ℂ)
    let f₂ : ℝ → ℂ := fun r ↦
      scatteringA q r * ((zsJostPsi q (-(r : ℂ)) x).2 - zsPsi2PartialSum q x N (-(r : ℂ)))
    let f₃ : ℝ → ℂ := fun r ↦
      scatteringB q r * ((zsJostPsi q (r : ℂ) x).1 - zsPsi1PartialSum q x N (r : ℂ))
    have hsplit : (fun r : ℝ ↦ zsInvEq1LHS q x N r -
        (scatteringA q r - 1) * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ))) =
        (-g₁) + (f₂ + f₃) := funext fun r ↦ by
      dsimp only [Pi.add_apply, Pi.neg_apply, g₁, f₂, f₃]
      rw [zsInvEq1LHS_sub_eq hq_pc1.continuous hq_int x N r]; ring
    have hf2_cont : Continuous f₂ :=
      hcontA.mul (((hcontPsi.snd.comp continuous_neg).sub
        (hcontPs2.comp continuous_neg)).congr fun r ↦ by simp [Complex.ofReal_neg])
    have hf2_bd : eLpNorm f₂ 2 volume ≤
        eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).2 - zsPsi2PartialSum q x N (r : ℂ))
          2 volume := by
      refine (eLpNorm_mono hf2_cont.aestronglyMeasurable fun r ↦ ?_).trans_eq
        (eLpNorm_comp_neg (hcontPsi.snd.sub hcontPs2).aestronglyMeasurable)
      dsimp only [f₂]; rw [norm_mul, Complex.ofReal_neg]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_scattering_le_one hq_pc1.continuous hq_int r).1
    have hf3_bd : eLpNorm f₃ 2 volume ≤
        eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).1 - zsPsi1PartialSum q x N (r : ℂ))
          2 volume := by
      refine eLpNorm_mono (hcontB.mul (hcontPsi.fst.sub hcontPs1)).aestronglyMeasurable fun r ↦ ?_
      dsimp only [f₃]; rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_scattering_le_one hq_pc1.continuous hq_int r).2
    rw [hsplit]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (eLpNorm_neg g₁ 2 volume).le
      ((eLpNorm_add_le (by norm_num)).trans (add_le_add hf2_bd hf3_bd)))
  have hsum_lim : Tendsto (fun N : ℕ ↦
      eLpNorm (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) x).1 - zsPhi1PartialSum q x N (r : ℂ)) 2 volume +
      (eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).2 - zsPsi2PartialSum q x N (r : ℂ)) 2 volume +
      eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).1 - zsPsi1PartialSum q x N (r : ℂ)) 2 volume))
      atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_zsPhi1PartialSum_eLpNorm hq_pc1 hsq hqp x).add
      ((tendsto_zsPsi2PartialSum_eLpNorm hq_pc1 hsq hqp x).add
      (tendsto_zsPsi1PartialSum_eLpNorm hq_pc1 hsq hqp x))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun _ ↦ bot_le) h_le

/-- Global `L²(ℝ)` convergence of the truncated second inverse scattering equation `(s2)` (`(895)`)
to `b(r) e^{i r x}` as `N → ∞`. -/
theorem tendsto_eLpNorm_zsInvEq2LHS {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun r : ℝ ↦
        zsInvEq2LHS q x N r - scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)))
      2 volume) atTop (𝓝 0) := by
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hcontA := continuous_scatteringA_real hq_pc1 hsq hqp
  have hcontB := continuous_scatteringB_real hq_pc1 hsq hqp
  have hcontPsi := continuous_zsJostPsi_real hq_pc1 hsq hqp x
  have h_le : ∀ N : ℕ, eLpNorm (fun r : ℝ ↦ zsInvEq2LHS q x N r -
        scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))) 2 volume ≤
      eLpNorm (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) x).2 - zsPhi2PartialSum q x N (r : ℂ)) 2 volume +
      (eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).2 - zsPsi2PartialSum q x N (r : ℂ)) 2 volume +
      eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).1 - zsPsi1PartialSum q x N (r : ℂ))
        2 volume) := fun N ↦ by
    obtain ⟨hcontPs1, hcontPs2⟩ := continuous_zsPsiPartialSum_real q x N
    let g₁ : ℝ → ℂ := fun r ↦ (zsJostPhi q (r : ℂ) x).2 - zsPhi2PartialSum q x N (r : ℂ)
    let f₂ : ℝ → ℂ := fun r ↦
      scatteringB q r * ((zsJostPsi q (r : ℂ) x).2 - zsPsi2PartialSum q x N (r : ℂ))
    let f₃ : ℝ → ℂ := fun r ↦
      -(scatteringA q r * ((zsJostPsi q (-(r : ℂ)) x).1 - zsPsi1PartialSum q x N (-(r : ℂ))))
    have hsplit : (fun r : ℝ ↦ zsInvEq2LHS q x N r -
        scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))) =
        (-g₁) + (f₂ + f₃) := funext fun r ↦ by
      dsimp only [Pi.add_apply, Pi.neg_apply, g₁, f₂, f₃]
      rw [zsInvEq2LHS_sub_eq hq_pc1.continuous hq_int x N r]; ring
    have hf2_bd : eLpNorm f₂ 2 volume ≤
        eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).2 - zsPsi2PartialSum q x N (r : ℂ))
          2 volume := by
      refine eLpNorm_mono (hcontB.mul (hcontPsi.snd.sub hcontPs2)).aestronglyMeasurable fun r ↦ ?_
      dsimp only [f₂]; rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_scattering_le_one hq_pc1.continuous hq_int r).2
    have hf3_cont : Continuous f₃ :=
      (hcontA.mul (((hcontPsi.fst.comp continuous_neg).sub
        (hcontPs1.comp continuous_neg)).congr fun r ↦ by simp [Complex.ofReal_neg])).neg
    have hf3_bd : eLpNorm f₃ 2 volume ≤
        eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).1 - zsPsi1PartialSum q x N (r : ℂ))
          2 volume := by
      refine (eLpNorm_mono hf3_cont.aestronglyMeasurable fun r ↦ ?_).trans_eq
        (eLpNorm_comp_neg (hcontPsi.fst.sub hcontPs1).aestronglyMeasurable)
      dsimp only [f₃]; rw [norm_neg, norm_mul, Complex.ofReal_neg]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (norm_scattering_le_one hq_pc1.continuous hq_int r).1
    rw [hsplit]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (eLpNorm_neg g₁ 2 volume).le
      ((eLpNorm_add_le (by norm_num)).trans (add_le_add hf2_bd hf3_bd)))
  have hsum_lim : Tendsto (fun N : ℕ ↦
      eLpNorm (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) x).2 - zsPhi2PartialSum q x N (r : ℂ)) 2 volume +
      (eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).2 - zsPsi2PartialSum q x N (r : ℂ)) 2 volume +
      eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).1 - zsPsi1PartialSum q x N (r : ℂ)) 2 volume))
      atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_zsPhi2PartialSum_eLpNorm hq_pc1 hsq hqp x).add
      ((tendsto_zsPsi2PartialSum_eLpNorm hq_pc1 hsq hqp x).add
      (tendsto_zsPsi1PartialSum_eLpNorm hq_pc1 hsq hqp x))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun _ ↦ bot_le) h_le

/-! ### 3. Exact SPPS coefficients of `qEx1 1` and `erratum5_counterexample` -/

private lemma ofReal_sub_I_mul_parts (a b : ℝ) :
    (((a : ℂ) - Complex.I * (b : ℂ)).re = a ∧ ((a : ℂ) - Complex.I * (b : ℂ)).im = -b) ∧
    (((a : ℂ) + Complex.I * (b : ℂ)).re = a ∧ ((a : ℂ) + Complex.I * (b : ℂ)).im = b) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Complex.ofReal_re, Complex.ofReal_im]

private lemma zsLeftSPPSCoeff_qEx1_one_zero (x : ℝ) :
    zsLeftSPPSCoeff (qEx1 1) x 0 =
      (((-Real.tanh x - 1) / 2 : ℝ) : ℂ) - Complex.I * (((Real.cosh x)⁻¹ / 2 : ℝ) : ℂ) := by
  have hb0 := zsJostPhi_half_I_eq_b0 (isPiecewiseC1Real_qEx1 1)
    (integrable_moment_sq_qEx1 zero_lt_one) (integrable_moment_deriv_qEx1 zero_lt_one) x
  have h1 := hb0.1; have h2 := hb0.2
  rw [zsJostPhi_qEx1 zero_lt_one (by simp) x] at h1 h2
  have hexp : -Complex.I * (Complex.I / 2) * (x : ℂ) = (x : ℂ) / 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  have h2I : 2 * Complex.I * (Complex.I / 2) = -1 := by ring_nf; rw [Complex.I_sq]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hexp, h2I, ofReal_one, one_mul] at h1 h2
  have h1' := mul_left_cancel₀ (Complex.exp_ne_zero ((x : ℂ) / 2)) h1
  have h2' := mul_left_cancel₀ (Complex.exp_ne_zero ((x : ℂ) / 2)) h2
  have hre : (zsLeftSPPSCoeff (qEx1 1) x 0).re = (-Real.tanh x - 1) / 2 := by
    have hre0 := congrArg Complex.re h1'
    have hlhs : ((-1 + (Real.tanh x : ℂ)) / (-1 - 1) : ℂ) =
        ((((-Real.tanh x - 1) / 2 + 1 : ℝ)) : ℂ) := by push_cast; ring
    rw [hlhs, Complex.ofReal_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre0
    linarith
  have him : (zsLeftSPPSCoeff (qEx1 1) x 0).im = -((Real.cosh x)⁻¹ / 2) := by
    have him0 := congrArg Complex.re h2'
    have hlhs : (1 / (Real.cosh x : ℂ) / (-1 - 1) : ℂ) =
        (((-((Real.cosh x)⁻¹ / 2) : ℝ)) : ℂ) := by push_cast; ring
    rw [hlhs, Complex.ofReal_re, Complex.ofReal_re] at him0
    exact him0.symm
  exact Complex.ext (hre.trans (ofReal_sub_I_mul_parts _ _).1.1.symm)
    (him.trans (ofReal_sub_I_mul_parts _ _).1.2.symm)

private lemma cayley_qEx1_one_rat_eq (r x : ℝ) :
    ((1 / 2 : ℂ) - Complex.I * (r : ℂ))⁻¹ *
        ((((-Real.tanh x - 1) / 2 : ℝ) : ℂ) - Complex.I * (((Real.cosh x)⁻¹ / 2 : ℝ) : ℂ)) =
      (2 * Complex.I * (r : ℂ) + (Real.tanh x : ℂ)) / (2 * Complex.I * (r : ℂ) - 1) +
        Complex.I * (1 / (Real.cosh x : ℂ) / (2 * Complex.I * (r : ℂ) - 1)) - 1 := by
  have h12 : (1 / 2 : ℂ) - Complex.I * (r : ℂ) = (1 - 2 * Complex.I * (r : ℂ)) / 2 := by ring
  have hne : 1 - 2 * Complex.I * (r : ℂ) ≠ 0 := by
    intro h; apply Complex.one_div_two_sub_I_mul_ne_zero (ρ := (r : ℂ)) (by simp)
    rw [h12, h, zero_div]
  have hD_eq : 2 * Complex.I * (r : ℂ) - 1 = -(1 - 2 * Complex.I * (r : ℂ)) := by ring
  have hcosh_ne : (Real.cosh x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [h12, inv_div, hD_eq]; field_simp [hne, hcosh_ne]; ring

private lemma zsShiftLeftKer_qEx1_one_eq_zero_of_ge_one (x : ℝ) :
    ∀ k : ℕ, zsLeftSPPSCoeff (qEx1 1) x (1 + k) = 0 := by
  have hpc1 := isPiecewiseC1Real_qEx1 1
  have hsq := integrable_moment_sq_qEx1 zero_lt_one
  have hqp := integrable_moment_deriv_qEx1 zero_lt_one
  have hQ1 := isFaddeevPotential_zsPot1 hpc1 hsq hqp
  have hq_int := integrable_qEx1 zero_lt_one
  let f : ℝ → ℂ := fun u ↦ ODE.levinKernelLeft (zsPot1 (qEx1 1)) x (x - u)
  have hem : MeasurableEmbedding (fun u : ℝ ↦ x - u) :=
    ⟨fun a b h ↦ by linarith, measurable_const.sub measurable_id, fun s hs ↦ by
      have heq : (fun u : ℝ ↦ x - u) '' s = (fun u : ℝ ↦ x - u) ⁻¹' s := by
        ext t; constructor
        · rintro ⟨u, hu, rfl⟩; simpa using hu
        · intro ht; exact ⟨x - t, ht, by ring⟩
      rw [heq]; exact hs.preimage (measurable_const.sub measurable_id)⟩
  have hpre : (fun u : ℝ ↦ x - u) ⁻¹' Iio x = Ioi (0 : ℝ) := by ext u; simp
  have hmp : MeasurePreserving (fun u : ℝ ↦ x - u) (volume.restrict (Ioi (0 : ℝ)))
      (volume.restrict (Iio x)) :=
    hpre ▸ (Measure.measurePreserving_sub_left volume x).restrict_preimage_emb hem (Iio x)
  have hf_mem : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) :=
    (hQ1.memLp_two_levinKernelLeft_Iio x).comp_measurePreserving hmp
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume :=
    (hmp.integrable_comp_emb hem).mpr (hQ1.integrableOn_levinKernelLeft_Iio x)
  have hpl := Complex.integral_real_norm_sub_partialSum_sq hf_mem hf_int 0
  have hint_eq : ∀ r : ℝ, (∫ u in Ioi (0 : ℝ), f u * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) =
      (Complex.cayleyUpperToDisk (r : ℂ) + 1) * zsLeftSPPSCoeff (qEx1 1) x 0 := fun r ↦ by
    have h1 : Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * zsU_L (qEx1 1) r x =
        1 + ∫ u in Ioi (0 : ℝ), f u * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) := by
      rw [congrFun (zsU_L_eq_jostLeft hpc1 hq_int hQ1 (by simp)) x, ODE.jostLeft_eq_levin,
        mul_add, ← Complex.exp_add, show Complex.I * (r : ℂ) * (x : ℂ) +
          (-Complex.I * (r : ℂ) * (x : ℂ)) = 0 by ring, Complex.exp_zero,
        ← hmp.integral_comp hem (fun t ↦ ODE.levinKernelLeft (zsPot1 (qEx1 1)) x t *
          Complex.exp (-Complex.I * (r : ℂ) * (t : ℂ))), ← MeasureTheory.integral_const_mul]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [f]
      have hexp' : Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) *
          Complex.exp (-Complex.I * (r : ℂ) * ((x - u : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ODE.levinKernelLeft (zsPot1 (qEx1 1)) x (x - u) * hexp'
    have hexpc : Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h0_eq : (Complex.cayleyUpperToDisk (r : ℂ) + 1) * zsLeftSPPSCoeff (qEx1 1) x 0 =
        Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * zsU_L (qEx1 1) r x - 1 := by
      rw [Complex.cayleyUpperToDisk_add_one (by simp : 0 ≤ (r : ℂ).im),
        zsLeftSPPSCoeff_qEx1_one_zero, cayley_qEx1_one_rat_eq r x,
        zsU_L_apply, zsJostPhi_qEx1 zero_lt_one (by simp) x]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ofReal_one, one_mul]
      linear_combination
        -((2 * Complex.I * (r : ℂ) + (Real.tanh x : ℂ)) / (2 * Complex.I * (r : ℂ) - 1) +
          Complex.I * (1 / (Real.cosh x : ℂ) / (2 * Complex.I * (r : ℂ) - 1))) * hexpc
    rw [h0_eq, h1]; ring
  have hzero : (∫ r : ℝ, ‖(∫ u in Ioi (0 : ℝ), f u * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) -
      (Complex.cayleyUpperToDisk (r : ℂ) + 1) *
        ∑ n ∈ Finset.range (0 + 1), (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (r : ℂ)) ^ n *
          Polynomial.laguerreExpCoeff f n‖ ^ 2) = 0 := by
    have heq : (fun r : ℝ ↦ ‖(∫ u in Ioi (0 : ℝ),
        f u * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) -
        (Complex.cayleyUpperToDisk (r : ℂ) + 1) *
          ∑ n ∈ Finset.range (0 + 1), (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk (r : ℂ)) ^ n *
            Polynomial.laguerreExpCoeff f n‖ ^ 2) = fun _ ↦ (0 : ℝ) := funext fun r ↦ by
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
      have hcf : Polynomial.laguerreExpCoeff f 0 = zsLeftSPPSCoeff (qEx1 1) x 0 := by
        rw [zsLeftSPPSCoeff_apply, schrLeftSPPSCoeff_apply]
      rw [hcf, hint_eq r, sub_self, norm_zero, sq, mul_zero]
    rw [heq, integral_zero]
  rw [hzero] at hpl
  have hsum_zero : (∑' k : ℕ, ‖Polynomial.laguerreExpCoeff f (0 + 1 + k)‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hpl.symm).resolve_left Real.two_pi_pos.ne'
  have hsumm : Summable (fun k : ℕ ↦ ‖Polynomial.laguerreExpCoeff f (0 + 1 + k)‖ ^ 2) :=
    ((summable_nat_add_iff 1).mpr
      (Polynomial.summable_norm_laguerreExpCoeff_sq hf_mem)).congr fun k ↦ by
        rw [zero_add, Nat.add_comm]
  intro k
  have hk_sq : ‖Polynomial.laguerreExpCoeff f (0 + 1 + k)‖ ^ 2 = 0 :=
    le_antisymm (hsum_zero ▸ hsumm.le_tsum k fun j _ ↦ sq_nonneg _) (sq_nonneg _)
  simpa only [zsLeftSPPSCoeff_apply, schrLeftSPPSCoeff_apply, zero_add] using
    norm_eq_zero.mp (sq_eq_zero_iff.mp hk_sq)

/-- Exact left SPPS coefficients `b_n(x)` for `qEx1 1 (t) = sech t`: only `n = 0` is nonzero. -/
theorem zsLeftSPPSCoeff_qEx1_one (x : ℝ) (n : ℕ) :
    zsLeftSPPSCoeff (qEx1 1) x n =
      if n = 0 then (((-Real.tanh x - 1) / 2 : ℝ) : ℂ) - Complex.I * (((Real.cosh x)⁻¹ / 2 : ℝ) : ℂ)
      else 0 := by
  cases n with
  | zero => rw [ite_eq_left rfl, zsLeftSPPSCoeff_qEx1_one_zero]
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), show k + 1 = 1 + k by omega]
    exact zsShiftLeftKer_qEx1_one_eq_zero_of_ge_one x k

private lemma zsRightSPPSCoeff_qEx1_one_eq_star_neg (x : ℝ) (n : ℕ) :
    zsRightSPPSCoeff (qEx1 1) x n = star (zsLeftSPPSCoeff (qEx1 1) (-x) n) := by
  rw [zsRightSPPSCoeff_apply, zsLeftSPPSCoeff_apply, schrRightSPPSCoeff_apply,
    schrLeftSPPSCoeff_apply]
  have hQ_neg : (fun s : ℝ ↦ zsPot1 (qEx1 1) (-s)) = zsPot2 (qEx1 1) := funext fun s ↦ by
    have hd : deriv (qEx1 1) (-s) = -deriv (qEx1 1) s := by
      rw [(hasDerivAt_qEx1 1 (-s)).deriv, (hasDerivAt_qEx1 1 s).deriv]
      simp [Real.tanh_neg, Real.cosh_neg]; ring
    simp only [zsPot1_apply, zsPot2_apply, qEx1_apply, one_mul, Real.cosh_neg, hd,
      Complex.ofReal_neg, mul_neg, neg_neg]
  have hker : (fun u : ℝ ↦ ODE.levinKernelRight (zsPot1 (qEx1 1)) x (x + u)) =
      fun u : ℝ ↦ star (ODE.levinKernelLeft (zsPot1 (qEx1 1)) (-x) ((-x) - u)) := funext fun u ↦ by
    rw [ODE.levinKernelLeft_def]
    simp only [neg_neg, show -((-x) - u) = x + u by ring]
    rw [hQ_neg, show zsPot2 (qEx1 1) = fun s ↦ star (zsPot1 (qEx1 1) s) from
      funext (zsPot2_eq_star_zsPot1 (qEx1 1)), ODE.levinKernelRight_star]
    simp
  rw [hker, Polynomial.laguerreExpCoeff_star]

/-- Exact right SPPS coefficients `a_n(x)` for `qEx1 1 (t) = sech t`: only `n = 0` is nonzero. -/
theorem zsRightSPPSCoeff_qEx1_one (x : ℝ) (n : ℕ) :
    zsRightSPPSCoeff (qEx1 1) x n =
      if n = 0 then (((Real.tanh x - 1) / 2 : ℝ) : ℂ) + Complex.I * (((Real.cosh x)⁻¹ / 2 : ℝ) : ℂ)
      else 0 := by
  rw [zsRightSPPSCoeff_qEx1_one_eq_star_neg, zsLeftSPPSCoeff_qEx1_one]
  cases n with
  | zero =>
    simp only [↓reduceIte, Real.tanh_neg, Real.cosh_neg, star_sub, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  | succ k => simp

private lemma sum_cayley_zero_only {f : ℕ → ℝ} {c : ℝ}
    (h0 : f 0 = c) (hpos : ∀ n, n ≠ 0 → f n = 0) (z : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * (f n : ℂ)) = (c : ℂ) := by
  rw [Finset.sum_eq_single 0 (fun n _ hn ↦ by rw [hpos n hn]; simp)
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h), h0]
  simp

/-- Closed-form Cayley partial sums of the SPPS coefficients of `qEx1 1` for every `N : ℕ`. -/
theorem zsSPPSCoeff_qEx1_one_partialSums (x : ℝ) (z : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff (qEx1 1) x n).re : ℂ)) =
        (((-Real.tanh x - 1) / 2 : ℝ) : ℂ) ∧
      (∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff (qEx1 1) x n).im : ℂ)) =
        -(((Real.cosh x)⁻¹ / 2 : ℝ) : ℂ) ∧
      (∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff (qEx1 1) x n).re : ℂ)) =
        (((Real.tanh x - 1) / 2 : ℝ) : ℂ) ∧
      (∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff (qEx1 1) x n).im : ℂ)) =
        (((Real.cosh x)⁻¹ / 2 : ℝ) : ℂ) := by
  refine ⟨sum_cayley_zero_only ?_ ?_ z N,
    (sum_cayley_zero_only (c := -((Real.cosh x)⁻¹ / 2)) ?_ ?_ z N).trans (by push_cast; ring),
    sum_cayley_zero_only ?_ ?_ z N, sum_cayley_zero_only ?_ ?_ z N⟩
  · rw [zsLeftSPPSCoeff_qEx1_one, ite_eq_left rfl, (ofReal_sub_I_mul_parts _ _).1.1]
  · intro n hn; rw [zsLeftSPPSCoeff_qEx1_one, ite_eq_right hn]; simp
  · rw [zsLeftSPPSCoeff_qEx1_one, ite_eq_left rfl, (ofReal_sub_I_mul_parts _ _).1.2]
  · intro n hn; rw [zsLeftSPPSCoeff_qEx1_one, ite_eq_right hn]; simp
  · rw [zsRightSPPSCoeff_qEx1_one, ite_eq_left rfl, (ofReal_sub_I_mul_parts _ _).2.1]
  · intro n hn; rw [zsRightSPPSCoeff_qEx1_one, ite_eq_right hn]; simp
  · rw [zsRightSPPSCoeff_qEx1_one, ite_eq_left rfl, (ofReal_sub_I_mul_parts _ _).2.2]
  · intro n hn; rw [zsRightSPPSCoeff_qEx1_one, ite_eq_right hn]; simp

/-- **Erratum 5 counterexample**: on `qEx1 1` at `r = 0` and `x = Real.log 2`, the paper's
misprinted `(886)` (using `Im b_n(x)` in the middle term) evaluates to `-(12 / 5 : ℂ) ≠ (-2 : ℂ)`,
whereas the repaired `(886)` (`zsInvEq1LHS`) equals `(-2 : ℂ)` identically for every `N : ℕ`. -/
theorem erratum5_counterexample (N : ℕ) :
    let q := qEx1 1
    let r : ℝ := 0
    let x : ℝ := Real.log 2
    let z := Complex.cayleyUpperToDisk (r : ℂ)
    (Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
        (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((zsLeftSPPSCoeff q x n).re : ℂ)) -
      scatteringA q r * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) * (star z + 1) *
        (∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (star z) ^ n * ((zsLeftSPPSCoeff q x n).im : ℂ)) +
      scatteringB q r * Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) * (z + 1) *
        (∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * z ^ n * ((zsRightSPPSCoeff q x n).im : ℂ))) = -(12 / 5 : ℂ) ∧
    -(12 / 5 : ℂ) ≠ (scatteringA q r - 1) * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) ∧
    zsInvEq1LHS q x N r = (scatteringA q r - 1) * Complex.exp (-Complex.I * (r : ℂ) * (x : ℂ)) := by
  have hc0 : Complex.cayleyUpperToDisk ((0 : ℝ) : ℂ) = 1 := by
    rw [Complex.cayleyUpperToDisk_apply]; simp
  have hcosh : Real.cosh (Real.log 2) = 5 / 4 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
  have htanh : Real.tanh (Real.log 2) = 3 / 5 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.exp_neg, Real.exp_log zero_lt_two, hcosh]
    norm_num
  have ha0 : scatteringA (qEx1 1) ((0 : ℝ) : ℂ) = -1 := by
    rw [scatteringA_qEx1 zero_lt_one (by simp)]; simp
  have hb0 : scatteringB (qEx1 1) 0 = 0 := scatteringB_qEx1 zero_lt_one 0
  have h1 := (zsSPPSCoeff_qEx1_one_partialSums (Real.log 2)
    (Complex.cayleyUpperToDisk ((0 : ℝ) : ℂ)) N).1
  have h2 := (zsSPPSCoeff_qEx1_one_partialSums (Real.log 2)
    (star (Complex.cayleyUpperToDisk ((0 : ℝ) : ℂ))) N).2.1
  have h3 := (zsSPPSCoeff_qEx1_one_partialSums (Real.log 2)
    (star (Complex.cayleyUpperToDisk ((0 : ℝ) : ℂ))) N).2.2.1
  dsimp only; rw [zsInvEq1LHS_apply]; dsimp only
  rw [h1, h2, h3, hc0, ha0, hb0, htanh, hcosh]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

end Papers.arxiv_2505_02169
