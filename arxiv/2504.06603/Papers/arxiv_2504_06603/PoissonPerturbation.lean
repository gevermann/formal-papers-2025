module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Jasra, Abylay Zhumekenov, "Asymptotic
   Variance in the Central Limit Theorem for Multilevel Markovian Stochastic Approximation",
   arXiv:2504.06603v2, https://arxiv.org/abs/2504.06603v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06603.Defs
public import Papers.arxiv_2504_06603.PoissonStability

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# General Kernel-Pair Perturbation Bounds for Poisson Solutions

Telescoping perturbation analysis for Poisson equation solutions (`\eqref{eq:pois_eq}`) for
pairs of geometrically ergodic Markov kernels, supporting Appendix A, Lemmas A.2
(`\label{lem:pois_perturb}`) and A.3 (`\label{lem:pois_cont_theta}`) of *Asymptotic Variance in the
Central Limit Theorem for Multilevel Markovian Stochastic Approximation* (`arXiv:2504.06603`):

1. **Fractional-power drift moments and kernel-norm bounds** (`rpow_integral_le_of_drift`,
   `rpow_invariant_integrable_and_le`, `bddAbove_kernelWeightedNorm_of_integral_le`,
   `bddAbove_level_exact_conv`).
2. **General kernel-pair Poisson perturbation** (`perturbConst`, `poissonSol_perturb_general`):
   finite-sum telescoping decomposition of
   $K_1^n(\varphi_1) - \pi_1(\varphi_1) - (K_2^n(\varphi_2) - \pi_2(\varphi_2))$ into a kernel
   perturbation sum ($T_1$), an invariant-measure perturbation sum ($T_2$), and a
   function-difference series ($T_3$), yielding weighted bounds for both
   $\widehat{\varphi}_1 - \widehat{\varphi}_2$ and
   $K_1(\widehat{\varphi}_1) - K_2(\widehat{\varphi}_2)$.

## Main declarations

* `Papers.«arxiv-2504.06603».rpow_integral_le_of_drift`
* `Papers.«arxiv-2504.06603».rpow_invariant_integrable_and_le`
* `Papers.«arxiv-2504.06603».bddAbove_kernelWeightedNorm_of_integral_le`
* `Papers.«arxiv-2504.06603».bddAbove_level_exact_conv`
* `Papers.«arxiv-2504.06603».perturbConst`
* `Papers.«arxiv-2504.06603».poissonSol_perturb_general`

## Source correspondence

* `main.tex`, Appendix A, proof of Lemma A.2
  (`\label{lem:pois_perturb}`, equations `\eqref{eq:lem11}`–`\eqref{eq:lem15}`):
  `perturbConst`, `poissonSol_perturb_general`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2504_06603

section Helpers

variable {X : Type*} [MeasurableSpace X]

/-- One-step fractional-power Foster–Lyapunov moment bound $\kappa(V^r)(x) \le (b^r + 2) V(x)^r$. -/
theorem rpow_integral_le_of_drift {κ : Kernel X X} [IsMarkovKernel κ]
    {C : Set X} {V : X → ℝ} {lam b r : ℝ}
    (hdrift : SatisfiesUnivariateDrift κ C V lam b) (hr : r ∈ Set.Ioc (0 : ℝ) 1) (x : X) :
    ∫ y, (V y) ^ r ∂(κ x) ≤ (b ^ r + 2) * (V x) ^ r := by
  obtain ⟨_, hle_sub⟩ := rpow_drift_of_satisfiesUnivariateDrift hdrift hr x
  have hint : Integrable (fun y ↦ (V y) ^ r) (κ x) := by
    simpa [pow_one] using integrable_rpow_pow_kernel hdrift hr x 1
  have hVx1 : 1 ≤ (V x) ^ r := Real.one_le_rpow (hdrift.one_le x) hr.1.le
  have hlam_r : lam ^ r ≤ 1 := Real.rpow_le_one hdrift.lam_nonneg hdrift.lam_lt_one.le hr.1.le
  have hbr0 : 0 ≤ b ^ r := Real.rpow_nonneg hdrift.b_nonneg r
  rw [integral_sub hint (integrable_const 1), integral_const, probReal_univ, one_smul] at hle_sub
  have hstep : ∫ y, (V y) ^ r ∂(κ x) ≤ (V x) ^ r + (b ^ r + 1) := by
    nlinarith [sub_nonneg.mpr hVx1]
  nlinarith

/-- Stationary integrability and uniform upper bound for $\pi(V^r)$ under univariate drift. -/
theorem rpow_invariant_integrable_and_le {κ : Kernel X X} [IsMarkovKernel κ]
    {C : Set X} {V : X → ℝ} {lam b r : ℝ}
    (hdrift : SatisfiesUnivariateDrift κ C V lam b) (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    {π : Measure X} [IsProbabilityMeasure π] (hinv : κ.Invariant π) :
    Integrable (fun y ↦ (V y) ^ r) π ∧
      ∫ y, (V y) ^ r ∂π ≤ (1 + b ^ r) / (1 - lam ^ r) + 1 := by
  have hW_meas : Measurable (fun y ↦ (V y) ^ r - 1) :=
    (hdrift.measurable.pow_const r).sub measurable_const
  have hW0 : ∀ y, 0 ≤ (V y) ^ r - 1 := fun y ↦
    sub_nonneg.mpr (Real.one_le_rpow (hdrift.one_le y) hr.1.le)
  have hlam_lt : lam ^ r < 1 := Real.rpow_lt_one hdrift.lam_nonneg hdrift.lam_lt_one hr.1
  have hb0 : 0 ≤ lam ^ r + b ^ r :=
    add_nonneg (Real.rpow_nonneg hdrift.lam_nonneg r) (Real.rpow_nonneg hdrift.b_nonneg r)
  obtain ⟨hint_sub, hle_sub⟩ := integrable_and_integral_le_of_drift_invariant
    hW_meas hW0 hlam_lt hb0 (rpow_drift_of_satisfiesUnivariateDrift hdrift hr) hinv
  have hint : Integrable (fun y ↦ (V y) ^ r) π :=
    (hint_sub.add (integrable_const 1)).congr (ae_of_all _ fun y ↦ sub_add_cancel _ _)
  refine ⟨hint, ?_⟩
  rw [integral_sub hint (integrable_const 1), integral_const, probReal_univ, one_smul] at hle_sub
  have hnum : lam ^ r + b ^ r ≤ 1 + b ^ r := by
    linarith [Real.rpow_le_one hdrift.lam_nonneg hdrift.lam_lt_one.le hr.1.le]
  have hdiv : (lam ^ r + b ^ r) / (1 - lam ^ r) ≤ (1 + b ^ r) / (1 - lam ^ r) :=
    div_le_div_of_nonneg_right hnum (sub_pos.mpr hlam_lt).le
  linarith

/-- Boundedness of `kernelWeightedNorm` ratios from one-step $W$-moment bounds. -/
theorem bddAbove_kernelWeightedNorm_of_integral_le {W : X → ℝ}
    (hW1 : ∀ x, 1 ≤ W x) {K₁ K₂ : Kernel X X}
    {C₁ C₂ : ℝ} (h1 : ∀ x, ∫ y, W y ∂(K₁ x) ≤ C₁ * W x)
    (h2 : ∀ x, ∫ y, W y ∂(K₂ x) ≤ C₂ * W x)
    (hint₁ : ∀ x, Integrable W (K₁ x)) (hint₂ : ∀ x, Integrable W (K₂ x)) :
    BddAbove (Set.range fun x ↦ weightedTVDist W (K₁ x) (K₂ x) / W x) := by
  refine ⟨C₁ + C₂, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hWx : 0 < W x := zero_lt_one.trans_le (hW1 x)
  rw [div_le_iff₀ hWx]
  calc weightedTVDist W (K₁ x) (K₂ x)
      ≤ ∫ y, W y ∂(K₁ x) + ∫ y, W y ∂(K₂ x) :=
        weightedTVDist_le_add_integral (fun y ↦ (zero_lt_one.trans_le (hW1 y)).le)
          (hint₁ x) (hint₂ x)
    _ ≤ C₁ * W x + C₂ * W x := add_le_add (h1 x) (h2 x)
    _ = (C₁ + C₂) * W x := by ring

/-- Boundedness of the $V_{\theta, m}^r$-weighted kernel distance between $K_{\theta, m}$ and
$K_\theta$ when $V_\theta$ and $V_{\theta, m}$ are comparable. -/
theorem bddAbove_level_exact_conv {M : MultilevelMSAModel X} (hA1 : AssumptionsA1 M)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hV_exact_le : ∀ θ l x, hA1.V_exact θ x ≤ hA1.C5 * hA1.V_level θ l x)
    (θ : ℝ) (m : ℕ) :
    BddAbove (Set.range fun x ↦
      weightedTVDist (fun u ↦ (hA1.V_level θ m u) ^ r) (M.KLevel θ m x) (M.K θ x) /
        (hA1.V_level θ m x) ^ r) := by
  have := hA1.isMarkovKernel_KLevel θ m
  have := hA1.isMarkovKernel_K θ
  let W : X → ℝ := fun u ↦ (hA1.V_level θ m u) ^ r
  have hW_ge1 : ∀ u, 1 ≤ W u := fun u ↦ Real.one_le_rpow ((hA1.drift_level θ m).one_le u) hr.1.le
  have hW_Kl : ∀ x, Integrable W (M.KLevel θ m x) := fun x ↦ by
    simpa [pow_one] using integrable_rpow_pow_kernel (hA1.drift_level θ m) hr x 1
  have hW_K : ∀ x, Integrable W (M.K θ x) := fun x ↦ by
    have hex1 : Integrable (fun u ↦ (hA1.V_exact θ u) ^ r) (M.K θ x) := by
      simpa [pow_one] using integrable_rpow_pow_kernel (hA1.drift_exact θ) hr x 1
    refine (hex1.const_mul (hA1.C5 ^ r)).mono'
      ((hA1.drift_level θ m).measurable.pow_const r).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (zero_lt_one.trans_le (hW_ge1 u)).le]
    have hV0 : 0 ≤ hA1.V_level θ m u := (zero_lt_one.trans_le ((hA1.drift_level θ m).one_le u)).le
    calc W u ≤ (hA1.C5 * hA1.V_exact θ u) ^ r :=
          Real.rpow_le_rpow hV0 (hA1.V_level_le_V_exact θ m u) hr.1.le
      _ = hA1.C5 ^ r * (hA1.V_exact θ u) ^ r :=
          Real.mul_rpow hA1.C5_pos.le (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le u)).le
  have hW_K_le : ∀ x, ∫ u, W u ∂(M.K θ x) ≤
      (hA1.C5 ^ (2 * r) * (hA1.b_exact ^ r + 2)) * W x := by
    intro x
    have hex1 : Integrable (fun u ↦ (hA1.V_exact θ u) ^ r) (M.K θ x) := by
      simpa [pow_one] using integrable_rpow_pow_kernel (hA1.drift_exact θ) hr x 1
    have hle_pt : ∀ u, W u ≤ hA1.C5 ^ r * (hA1.V_exact θ u) ^ r := fun u ↦ by
      have hV0 : 0 ≤ hA1.V_level θ m u := (zero_lt_one.trans_le ((hA1.drift_level θ m).one_le u)).le
      calc W u ≤ (hA1.C5 * hA1.V_exact θ u) ^ r :=
            Real.rpow_le_rpow hV0 (hA1.V_level_le_V_exact θ m u) hr.1.le
        _ = hA1.C5 ^ r * (hA1.V_exact θ u) ^ r :=
            Real.mul_rpow hA1.C5_pos.le (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le u)).le
    have hex_le_W : (hA1.V_exact θ x) ^ r ≤ hA1.C5 ^ r * W x := by
      have hV0 : 0 ≤ hA1.V_exact θ x := (zero_lt_one.trans_le ((hA1.drift_exact θ).one_le x)).le
      calc (hA1.V_exact θ x) ^ r ≤ (hA1.C5 * hA1.V_level θ m x) ^ r :=
            Real.rpow_le_rpow hV0 (hV_exact_le θ m x) hr.1.le
        _ = hA1.C5 ^ r * W x :=
            Real.mul_rpow hA1.C5_pos.le (zero_lt_one.trans_le ((hA1.drift_level θ m).one_le x)).le
    have hC5r0 : 0 ≤ hA1.C5 ^ r := Real.rpow_nonneg hA1.C5_pos.le r
    have hbe0 : 0 ≤ hA1.b_exact ^ r + 2 := by
      linarith [Real.rpow_nonneg (hA1.drift_exact θ).b_nonneg r]
    calc ∫ u, W u ∂(M.K θ x)
        ≤ ∫ u, hA1.C5 ^ r * (hA1.V_exact θ u) ^ r ∂(M.K θ x) :=
          integral_mono (hW_K x) (hex1.const_mul _) hle_pt
      _ = hA1.C5 ^ r * ∫ u, (hA1.V_exact θ u) ^ r ∂(M.K θ x) := integral_const_mul _ _
      _ ≤ hA1.C5 ^ r * ((hA1.b_exact ^ r + 2) * (hA1.V_exact θ x) ^ r) :=
          mul_le_mul_of_nonneg_left (rpow_integral_le_of_drift (hA1.drift_exact θ) hr x) hC5r0
      _ ≤ hA1.C5 ^ r * ((hA1.b_exact ^ r + 2) * (hA1.C5 ^ r * W x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hex_le_W hbe0) hC5r0
      _ = (hA1.C5 ^ (2 * r) * (hA1.b_exact ^ r + 2)) * W x := by
          have hpow2 : hA1.C5 ^ r * hA1.C5 ^ r = hA1.C5 ^ (2 * r) := by
            rw [← Real.rpow_add hA1.C5_pos, two_mul]
          calc hA1.C5 ^ r * ((hA1.b_exact ^ r + 2) * (hA1.C5 ^ r * W x))
              = (hA1.C5 ^ r * hA1.C5 ^ r) * (hA1.b_exact ^ r + 2) * W x := by ring
            _ = (hA1.C5 ^ (2 * r) * (hA1.b_exact ^ r + 2)) * W x := by rw [hpow2]
  exact bddAbove_kernelWeightedNorm_of_integral_le hW_ge1
    (rpow_integral_le_of_drift (hA1.drift_level θ m) hr) hW_K_le hW_Kl hW_K

private lemma markovOpFun_kernel_pow_succ_right {κ : Kernel X X}
    (k : ℕ) {ψ : X → ℝ} (hψ_int : ∀ z, Integrable ψ ((κ ^ (k + 1)) z)) (x : X) :
    markovOpFun (κ ^ (k + 1)) ψ x = markovOpFun κ (markovOpFun (κ ^ k) ψ) x := by
  have hpow : κ ^ (k + 1) = (κ ^ k) ∘ₖ κ := by
    simpa only [pow_one] using Kernel.pow_add κ k 1
  have hc := hψ_int x
  rw [markovOpFun_def, hpow]
  rw [hpow] at hc
  exact Kernel.integral_comp hc

private lemma integrable_markovOpFun_of_invariant {κ : Kernel X X}
    {π : Measure X} (hinv : κ.Invariant π)
    {ψ : X → ℝ} (hψ_int : Integrable ψ π) :
    Integrable (markovOpFun κ ψ) π := by
  have h' : Integrable ψ ((κ ∘ₖ Kernel.const Unit π) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hinv.def]
  change Integrable (fun x ↦ ∫ y, ψ y ∂(κ x)) π
  simpa [Kernel.const_apply] using h'.integral_comp

private lemma integral_markovOpFun_of_invariant {κ : Kernel X X}
    {π : Measure X} (hinv : κ.Invariant π)
    {ψ : X → ℝ} (hψ_int : Integrable ψ π) :
    ∫ y, markovOpFun κ ψ y ∂π = ∫ z, ψ z ∂π := by
  have h' : Integrable ψ ((κ ∘ₖ Kernel.const Unit π) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hinv.def]
  have hcomp := Kernel.integral_comp h'
  simp only [Kernel.const_apply] at hcomp
  rw [← Measure.comp_eq_comp_const_apply, hinv.def] at hcomp
  exact hcomp.symm

private lemma integral_invariant_sub_eq_zero {κ : Kernel X X}
    {π : Measure X} [IsProbabilityMeasure π] (hinv : κ.Invariant π)
    {ψ : X → ℝ} (hψ_int : Integrable ψ π) :
    ∫ y, (markovOpFun κ ψ y - ∫ z, ψ z ∂π) ∂π = 0 := by
  rw [integral_sub (integrable_markovOpFun_of_invariant hinv hψ_int) (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_markovOpFun_of_invariant hinv hψ_int,
    sub_self]

/-- Finite-sum telescoping identity for $K_1^{n+1}(\varphi) - K_2^{n+1}(\varphi)$. -/
private lemma kernel_pow_sub_telescoping {K₁ K₂ : Kernel X X}
    {φ : X → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : ∀ (i j : ℕ) (z : X), Integrable φ (((K₂ ^ j) ∘ₖ (K₁ ^ i)) z))
    (n : ℕ) (x : X) :
    markovOpFun (K₁ ^ (n + 1)) φ x - markovOpFun (K₂ ^ (n + 1)) φ x =
      ∑ i ∈ Finset.range (n + 1),
        markovOpFun (K₁ ^ i)
          (fun y ↦ markovOpFun K₁ (markovOpFun (K₂ ^ (n - i)) φ) y -
            markovOpFun K₂ (markovOpFun (K₂ ^ (n - i)) φ) y) x := by
  let u : ℕ → X → ℝ := fun i z ↦ markovOpFun (K₁ ^ i) (markovOpFun (K₂ ^ (n + 1 - i)) φ) z
  have hu0 : u 0 x = markovOpFun (K₂ ^ (n + 1)) φ x := by
    dsimp [u]
    rw [pow_zero, markovOpFun_def, Kernel.one_def, Kernel.id_apply]
    exact integral_dirac' _ x (hφ_meas.stronglyMeasurable.integral_kernel)
  have hun : u (n + 1) x = markovOpFun (K₁ ^ (n + 1)) φ x := by
    dsimp [u]
    rw [Nat.sub_self, markovOpFun_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    rw [markovOpFun_def, pow_zero, Kernel.one_def, Kernel.id_apply,
      integral_dirac' _ y hφ_meas.stronglyMeasurable]
  rw [← hun, ← hu0, ← Finset.sum_range_sub (fun i ↦ u i x) (n + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub_eq : n + 1 - i = (n - i) + 1 := Nat.sub_add_comm hi_le
  have hsub_succ : n + 1 - (i + 1) = n - i := by omega
  have hu_succ : u (i + 1) x =
      markovOpFun (K₁ ^ i) (markovOpFun K₁ (markovOpFun (K₂ ^ (n - i)) φ)) x := by
    dsimp [u]
    rw [hsub_succ]
    have hpow : K₁ ^ (i + 1) = K₁ ∘ₖ (K₁ ^ i) := by
      simpa only [pow_one, add_comm] using Kernel.pow_add K₁ 1 i
    have hint_outer : Integrable (markovOpFun (K₂ ^ (n - i)) φ) ((K₁ ^ (i + 1)) x) :=
      (hφ_int (i + 1) (n - i) x).integral_comp
    rw [markovOpFun_def, hpow]
    rw [hpow] at hint_outer
    exact Kernel.integral_comp hint_outer
  have hu_curr : u i x =
      markovOpFun (K₁ ^ i) (markovOpFun K₂ (markovOpFun (K₂ ^ (n - i)) φ)) x := by
    dsimp [u]
    rw [hsub_eq]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact markovOpFun_kernel_pow_succ_right (n - i)
      (fun z ↦ by simpa [pow_zero, Kernel.one_def] using hφ_int 0 (n - i + 1) z) y
  rw [hu_succ, hu_curr, markovOpFun_def, markovOpFun_def, markovOpFun_def]
  have hint1 : Integrable (markovOpFun K₁ (markovOpFun (K₂ ^ (n - i)) φ)) ((K₁ ^ i) x) := by
    have hpow : K₁ ^ (i + 1) = K₁ ∘ₖ (K₁ ^ i) := by
      simpa only [pow_one, add_comm] using Kernel.pow_add K₁ 1 i
    have hint_outer : Integrable (markovOpFun (K₂ ^ (n - i)) φ) ((K₁ ^ (i + 1)) x) :=
      (hφ_int (i + 1) (n - i) x).integral_comp
    rw [hpow] at hint_outer
    exact hint_outer.integral_comp
  have hint2 : Integrable (markovOpFun K₂ (markovOpFun (K₂ ^ (n - i)) φ)) ((K₁ ^ i) x) := by
    have hcomp : K₂ ^ (n - i + 1) = (K₂ ^ (n - i)) ∘ₖ K₂ := by
      simpa only [pow_one] using Kernel.pow_add K₂ (n - i) 1
    have hc : Integrable φ (((K₂ ^ (n - i + 1)) ∘ₖ (K₁ ^ i)) x) := hφ_int i (n - i + 1) x
    rw [hcomp, Kernel.comp_assoc] at hc
    exact hc.integral_comp.integral_comp
  exact (integral_sub hint1 hint2).symm

end Helpers

/-! ### 1. General Kernel-Pair Poisson Perturbation Bound -/

section GeneralPerturbation

variable {X : Type*} [MeasurableSpace X]

/-- Explicit constant for `poissonSol_perturb_general` depending only on the uniform ergodicity,
weight-comparison, and stationary-moment constants. -/
def perturbConst (M₁ M₂ ρ₁ ρ₂ α B_pi : ℝ) : ℝ :=
  2 * max
    (M₁ * M₂ * α * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (max ρ₁ ρ₂) ^ k) +
      M₂ * α / (1 - ρ₂) + M₂ * α / (1 - ρ₂))
    (α * (1 + B_pi) + 1)

lemma perturbConst_def (M₁ M₂ ρ₁ ρ₂ α B_pi : ℝ) :
    perturbConst M₁ M₂ ρ₁ ρ₂ α B_pi =
      2 * max
        (M₁ * M₂ * α * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (max ρ₁ ρ₂) ^ k) +
          M₂ * α / (1 - ρ₂) + M₂ * α / (1 - ρ₂))
        (α * (1 + B_pi) + 1) := rfl

private lemma markovOpFun_pow_abs_le {K : Kernel X X}
    {W : X → ℝ} (hW_meas : Measurable W)
    {C_step : ℝ} (hC_step : 1 ≤ C_step) (hW_step : ∀ x, ∫ y, W y ∂(K x) ≤ C_step * W x)
    (hW_pow_int : ∀ x n, Integrable W ((K ^ n) x))
    {φ : X → ℝ} (hφ_meas : Measurable φ) {Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hφ_le : ∀ y, |φ y| ≤ Mφ * W y) :
    (∀ (j : ℕ) (y : X), ∫ u, W u ∂((K ^ j) y) ≤ C_step ^ j * W y) ∧
    (∀ (j : ℕ) (y : X), |markovOpFun (K ^ j) φ y| ≤ Mφ * C_step ^ j * W y) := by
  have hW_K : ∀ y, Integrable W (K y) := fun y ↦ by simpa [pow_one] using hW_pow_int y 1
  have hW_pow : ∀ (j : ℕ) (y : X), ∫ u, W u ∂((K ^ j) y) ≤ C_step ^ j * W y := by
    intro j
    induction j with
    | zero =>
      intro y
      rw [pow_zero, Kernel.one_def, Kernel.id_apply, integral_dirac' _ y hW_meas.stronglyMeasurable,
        pow_zero, one_mul]
    | succ j ih =>
      intro y
      have hpow : K ^ (j + 1) = (K ^ j) ∘ₖ K := by
        simpa only [pow_one] using Kernel.pow_add K j 1
      have hint : Integrable W (((K ^ j) ∘ₖ K) y) := by
        rw [← hpow]; exact hW_pow_int y (j + 1)
      rw [hpow, Kernel.integral_comp hint]
      calc ∫ w, (∫ u, W u ∂((K ^ j) w)) ∂(K y)
          ≤ ∫ w, (C_step ^ j * W w) ∂(K y) :=
            integral_mono hint.integral_comp ((hW_K y).const_mul _) ih
        _ = C_step ^ j * ∫ w, W w ∂(K y) := integral_const_mul _ _
        _ ≤ C_step ^ j * (C_step * W y) :=
            mul_le_mul_of_nonneg_left (hW_step y) (pow_nonneg (zero_le_one.trans hC_step) j)
        _ = C_step ^ (j + 1) * W y := by rw [pow_succ']; ring
  refine ⟨hW_pow, fun j y ↦ ?_⟩
  have hint_j : Integrable φ ((K ^ j) y) :=
    ((hW_pow_int y j).const_mul Mφ).mono' hφ_meas.aestronglyMeasurable
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hφ_le u)
  rw [markovOpFun_def]
  calc |∫ u, φ u ∂((K ^ j) y)|
      ≤ ∫ u, |φ u| ∂((K ^ j) y) := abs_integral_le_integral_abs
    _ ≤ ∫ u, Mφ * W u ∂((K ^ j) y) :=
        integral_mono hint_j.norm ((hW_pow_int y j).const_mul Mφ) hφ_le
    _ = Mφ * ∫ u, W u ∂((K ^ j) y) := integral_const_mul _ _
    _ ≤ Mφ * (C_step ^ j * W y) := mul_le_mul_of_nonneg_left (hW_pow j y) hMφ
    _ = Mφ * C_step ^ j * W y := by ring

private lemma perturb_step_succ_bound
    {K₁ K₂ Kref : Kernel X X} [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    {π₁ π₂ : Measure X} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hinv₁ : K₁.Invariant π₁) (hinv₂ : K₂.Invariant π₂)
    {W₁ W₂ : X → ℝ} (hW₂_meas : Measurable W₂)
    (hW₁_ge1 : ∀ x, 1 ≤ W₁ x) (hW₂_ge1 : ∀ x, 1 ≤ W₂ x)
    {α C₂_step : ℝ} (hα : 1 ≤ α) (hW₂_le : ∀ x, W₂ x ≤ α * W₁ x)
    (hC₂_step : 1 ≤ C₂_step) (hW₂_step : ∀ x, ∫ y, W₂ y ∂(K₂ x) ≤ C₂_step * W₂ x)
    {M₁ M₂ ρ₁ ρ₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hρ₁0 : 0 ≤ ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1)
    (hW₁_pow_int : ∀ x n, Integrable W₁ ((K₁ ^ n) x))
    (hW₂_pow_int : ∀ x n, Integrable W₂ ((K₂ ^ n) x))
    (hW₂_Kref : ∀ x, Integrable W₂ (Kref x))
    (hW₁_pi₁ : Integrable W₁ π₁) (hW₂_pi₂ : Integrable W₂ π₂)
    (hW₂_bdd : BddAbove (Set.range fun x ↦ weightedTVDist W₂ (K₂ x) (Kref x) / W₂ x))
    (hgeom₁ : ∀ {ψ : X → ℝ}, Measurable ψ → ∀ {Cψ : ℝ}, 0 ≤ Cψ → (∀ y, |ψ y| ≤ Cψ * W₁ y) →
      ∀ (x : X) (n : ℕ), |markovOpFun (K₁ ^ n) ψ x - ∫ y, ψ y ∂π₁| ≤ M₁ * Cψ * W₁ x * ρ₁ ^ n)
    (hgeom₂ : ∀ {ψ : X → ℝ}, Measurable ψ → ∀ {Cψ : ℝ}, 0 ≤ Cψ → (∀ y, |ψ y| ≤ Cψ * W₂ y) →
      ∀ (x : X) (n : ℕ), |markovOpFun (K₂ ^ n) ψ x - ∫ y, ψ y ∂π₂| ≤ M₂ * Cψ * W₂ x * ρ₂ ^ n)
    {φ₁ φ₂ : X → ℝ} (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    {Mφ Δφ δK δKref δπ δKref_diff : ℝ}
    (hMφ : 0 ≤ Mφ) (hΔφ : 0 ≤ Δφ) (hδK : 0 ≤ δK) (hδKref : 0 ≤ δKref)
    (hδπ : 0 ≤ δπ) (hδKref_diff : 0 ≤ δKref_diff)
    (hφ₁_le : ∀ y, |φ₁ y| ≤ Mφ * W₂ y)
    (hdiff_le : ∀ y, |φ₁ y - φ₂ y| ≤ Δφ * W₂ y)
    (hK_tv : ∀ y, weightedTVDist W₂ (K₁ y) (K₂ y) ≤ δK * W₁ y)
    (hKref_norm : kernelWeightedNorm W₂ K₂ Kref ≤ δKref)
    (hpi_dist : weightedTVDist W₂ π₂ π₁ ≤ δπ)
    (hKref_diff_le : ∀ y, |markovOpFun Kref (fun z ↦ φ₁ z - φ₂ z) y| ≤ δKref_diff * W₂ y)
    (k : ℕ) (x : X) :
    |(markovOpFun (K₁ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₁) -
      (markovOpFun (K₂ ^ (k + 1)) φ₂ x - ∫ y, φ₂ y ∂π₂)| ≤
    (M₁ * M₂ * α * Mφ * δK) * (((k + 1 : ℕ) : ℝ) * (max ρ₁ ρ₂) ^ k) * W₁ x +
      (M₂ * α * Mφ * δπ) * ρ₂ ^ k * W₁ x +
      (M₂ * α * (Δφ * δKref + δKref_diff)) * ρ₂ ^ k * W₁ x := by
  set ρm : ℝ := max ρ₁ ρ₂
  have hρm0 : 0 ≤ ρm := le_trans hρ₁0 (le_max_left _ _)
  have hW₁_K₁ : ∀ y, Integrable W₁ (K₁ y) := fun y ↦ by simpa [pow_one] using hW₁_pow_int y 1
  have hW₂_K₂ : ∀ y, Integrable W₂ (K₂ y) := fun y ↦ by simpa [pow_one] using hW₂_pow_int y 1
  have hW₂_K₁ : ∀ y, Integrable W₂ (K₁ y) := fun y ↦
    ((hW₁_K₁ y).const_mul α).mono' hW₂_meas.aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (zero_lt_one.trans_le (hW₂_ge1 u)).le]
        exact hW₂_le u)
  have hW₂_pi₁ : Integrable W₂ π₁ :=
    (hW₁_pi₁.const_mul α).mono' hW₂_meas.aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (zero_lt_one.trans_le (hW₂_ge1 u)).le]
        exact hW₂_le u)
  obtain ⟨hW₂_pow_bound, hK2_φ1_bound⟩ := markovOpFun_pow_abs_le hW₂_meas hC₂_step
    hW₂_step hW₂_pow_int hφ₁_meas hMφ hφ₁_le
  have hφ₂_le : ∀ y, |φ₂ y| ≤ (Mφ + Δφ) * W₂ y := fun y ↦ by
    calc |φ₂ y| = |φ₁ y - (φ₁ y - φ₂ y)| := by ring_nf
      _ ≤ |φ₁ y| + |φ₁ y - φ₂ y| := abs_sub _ _
      _ ≤ Mφ * W₂ y + Δφ * W₂ y := add_le_add (hφ₁_le y) (hdiff_le y)
      _ = (Mφ + Δφ) * W₂ y := by ring
  have hφ₁_W₁ : ∀ y, |φ₁ y| ≤ (Mφ * α) * W₁ y := fun y ↦
    calc |φ₁ y| ≤ Mφ * W₂ y := hφ₁_le y
      _ ≤ Mφ * (α * W₁ y) := mul_le_mul_of_nonneg_left (hW₂_le y) hMφ
      _ = (Mφ * α) * W₁ y := by ring
  have hsplit_step :
      (markovOpFun (K₁ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₁) -
        (markovOpFun (K₂ ^ (k + 1)) φ₂ x - ∫ y, φ₂ y ∂π₂) =
      ((markovOpFun (K₁ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₁) -
        (markovOpFun (K₂ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₂)) +
      (markovOpFun (K₂ ^ (k + 1)) (fun y ↦ φ₁ y - φ₂ y) x -
        ∫ y, (φ₁ y - φ₂ y) ∂π₂) := by
    have hK_sub : markovOpFun (K₂ ^ (k + 1)) (fun y ↦ φ₁ y - φ₂ y) x =
        markovOpFun (K₂ ^ (k + 1)) φ₁ x - markovOpFun (K₂ ^ (k + 1)) φ₂ x := by
      rw [markovOpFun_def, markovOpFun_def, markovOpFun_def]
      refine integral_sub ?_ ?_
      · exact ((hW₂_pow_int x (k + 1)).const_mul Mφ).mono' hφ₁_meas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ₁_le y)
      · exact ((hW₂_pow_int x (k + 1)).const_mul (Mφ + Δφ)).mono' hφ₂_meas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ₂_le y)
    have hpi_sub : ∫ y, (φ₁ y - φ₂ y) ∂π₂ = ∫ y, φ₁ y ∂π₂ - ∫ y, φ₂ y ∂π₂ :=
      integral_sub
        ((hW₂_pi₂.const_mul Mφ).mono' hφ₁_meas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ₁_le y))
        ((hW₂_pi₂.const_mul (Mφ + Δφ)).mono' hφ₂_meas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ₂_le y))
    rw [hK_sub, hpi_sub]
    ring
  have hA_bound :
      |(markovOpFun (K₁ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₁) -
        (markovOpFun (K₂ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₂)| ≤
      (M₁ * M₂ * α * Mφ * δK) * (((k + 1 : ℕ) : ℝ) * ρm ^ k) * W₁ x +
        (M₂ * α * Mφ * δπ) * ρ₂ ^ k * W₁ x := by
    have hφ₁_comp_int : ∀ (i j : ℕ) (z : X), Integrable φ₁ (((K₂ ^ j) ∘ₖ (K₁ ^ i)) z) := by
      intro i j z
      refine ⟨hφ₁_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, Kernel.comp_apply,
        Measure.lintegral_bind (K₂ ^ j).aemeasurable hφ₁_meas.eNorm.aemeasurable]
      have hdom : Integrable (fun y ↦ Mφ * C₂_step ^ j * α * W₁ y) ((K₁ ^ i) z) :=
        (hW₁_pow_int z i).const_mul _
      have hdom_fin : ∫⁻ y, ENNReal.ofReal (Mφ * C₂_step ^ j * α * W₁ y) ∂((K₁ ^ i) z) < ⊤ :=
        (lintegral_mono fun y ↦ Real.ofReal_le_eNorm _).trans_lt hdom.hasFiniteIntegral
      refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) hdom_fin
      have hint_j : Integrable φ₁ ((K₂ ^ j) y) :=
        ((hW₂_pow_int y j).const_mul Mφ).mono' hφ₁_meas.aestronglyMeasurable
          (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hφ₁_le u)
      calc ∫⁻ u, ‖φ₁ u‖ₑ ∂((K₂ ^ j) y)
          = ENNReal.ofReal (∫ u, ‖φ₁ u‖ ∂((K₂ ^ j) y)) :=
            (ofReal_integral_norm_eq_lintegral_eNorm hint_j).symm
        _ ≤ ENNReal.ofReal (Mφ * C₂_step ^ j * α * W₁ y) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc ∫ u, ‖φ₁ u‖ ∂((K₂ ^ j) y)
                ≤ ∫ u, Mφ * W₂ u ∂((K₂ ^ j) y) :=
                  integral_mono hint_j.norm ((hW₂_pow_int y j).const_mul Mφ)
                    (fun u ↦ by rw [Real.norm_eq_abs]; exact hφ₁_le u)
              _ = Mφ * ∫ u, W₂ u ∂((K₂ ^ j) y) := integral_const_mul _ _
              _ ≤ Mφ * (C₂_step ^ j * W₂ y) :=
                  mul_le_mul_of_nonneg_left (hW₂_pow_bound j y) hMφ
              _ ≤ Mφ * (C₂_step ^ j * (α * W₁ y)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hW₂_le y)
                      (pow_nonneg (zero_le_one.trans hC₂_step) j)) hMφ
              _ = Mφ * C₂_step ^ j * α * W₁ y := by ring
    let g : ℕ → X → ℝ := fun m u ↦ markovOpFun (K₂ ^ m) φ₁ u - ∫ v, φ₁ v ∂π₂
    have hg_meas : ∀ m, Measurable (g m) := fun m ↦
      (hφ₁_meas.stronglyMeasurable.integral_kernel).measurable.sub measurable_const
    have hg_bound : ∀ m u, |g m u| ≤ (M₂ * Mφ * ρ₂ ^ m) * W₂ u := fun m u ↦
      (hgeom₂ hφ₁_meas hMφ hφ₁_le u m).trans_eq (by ring)
    let ψ : ℕ → X → ℝ := fun i y ↦ markovOpFun K₁ (g (k - i)) y - markovOpFun K₂ (g (k - i)) y
    have hψ_meas : ∀ i, Measurable (ψ i) := fun i ↦
      (hg_meas (k - i)).stronglyMeasurable.integral_kernel.measurable.sub
        (hg_meas (k - i)).stronglyMeasurable.integral_kernel.measurable
    have hψ_bound : ∀ i y, |ψ i y| ≤ (M₂ * Mφ * δK * ρ₂ ^ (k - i)) * W₁ y := by
      intro i y
      dsimp [ψ]
      set c := M₂ * Mφ * ρ₂ ^ (k - i)
      have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hM₂.le hMφ) (pow_nonneg hρ₂0 (k - i))
      have htv := abs_integral_sub_le_weightedTVDist
        ((hW₂_K₁ y).const_mul c) ((hW₂_K₂ y).const_mul c) (hg_meas (k - i))
        (hg_bound (k - i))
      rw [weightedTVDist_const_mul hc0 (hW₂_K₁ y) (hW₂_K₂ y)] at htv
      calc |markovOpFun K₁ (g (k - i)) y - markovOpFun K₂ (g (k - i)) y|
          ≤ c * weightedTVDist W₂ (K₁ y) (K₂ y) := htv
        _ ≤ c * (δK * W₁ y) := mul_le_mul_of_nonneg_left (hK_tv y) hc0
        _ = (M₂ * Mφ * δK * ρ₂ ^ (k - i)) * W₁ y := by dsimp [c]; ring
    have htele_g : ∀ z,
        markovOpFun (K₁ ^ (k + 1)) φ₁ z - markovOpFun (K₂ ^ (k + 1)) φ₁ z =
        ∑ i ∈ Finset.range (k + 1), markovOpFun (K₁ ^ i) (ψ i) z := by
      intro z
      rw [kernel_pow_sub_telescoping hφ₁_meas hφ₁_comp_int k z]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      ext y
      dsimp [ψ, g]
      have hint_k1 : Integrable (markovOpFun (K₂ ^ (k - i)) φ₁) (K₁ y) :=
        ((hW₂_K₁ y).const_mul (Mφ * C₂_step ^ (k - i))).mono'
          (hφ₁_meas.stronglyMeasurable.integral_kernel).aestronglyMeasurable
          (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hK2_φ1_bound (k - i) u)
      have hint_k2 : Integrable (markovOpFun (K₂ ^ (k - i)) φ₁) (K₂ y) :=
        ((hW₂_K₂ y).const_mul (Mφ * C₂_step ^ (k - i))).mono'
          (hφ₁_meas.stronglyMeasurable.integral_kernel).aestronglyMeasurable
          (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hK2_φ1_bound (k - i) u)
      rw [markovOpFun_def, markovOpFun_def, markovOpFun_def, markovOpFun_def,
        integral_sub hint_k1 (integrable_const _), integral_sub hint_k2 (integrable_const _),
        integral_const, integral_const]
      simp only [probReal_univ, one_smul]
      ring
    have hint_K2_pi1 : Integrable (markovOpFun (K₂ ^ (k + 1)) φ₁) π₁ :=
      (hW₁_pi₁.const_mul (Mφ * C₂_step ^ (k + 1) * α)).mono'
        (hφ₁_meas.stronglyMeasurable.integral_kernel).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]
          calc |markovOpFun (K₂ ^ (k + 1)) φ₁ y|
              ≤ Mφ * C₂_step ^ (k + 1) * W₂ y := hK2_φ1_bound (k + 1) y
            _ ≤ Mφ * C₂_step ^ (k + 1) * (α * W₁ y) :=
                mul_le_mul_of_nonneg_left (hW₂_le y)
                  (mul_nonneg hMφ (pow_nonneg (zero_le_one.trans hC₂_step) _))
            _ = Mφ * C₂_step ^ (k + 1) * α * W₁ y := by ring)
    have hpi1_sum :
        ∑ i ∈ Finset.range (k + 1), ∫ y, ψ i y ∂π₁ =
          ∫ y, φ₁ y ∂π₁ - ∫ y, markovOpFun (K₂ ^ (k + 1)) φ₁ y ∂π₁ := by
      have hint_ψ : ∀ i, Integrable (ψ i) π₁ := fun i ↦
        (hW₁_pi₁.const_mul (M₂ * Mφ * δK * ρ₂ ^ (k - i))).mono'
          (hψ_meas i).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hψ_bound i y)
      have hcomp_π₁ : ∀ i, ∫ y, markovOpFun (K₁ ^ i) (ψ i) y ∂π₁ = ∫ y, ψ i y ∂π₁ :=
        fun i ↦ integral_markovOpFun_of_invariant (hinv₁.pow i) (hint_ψ i)
      simp_rw [← hcomp_π₁]
      have hint_tele : ∀ i, Integrable (markovOpFun (K₁ ^ i) (ψ i)) π₁ :=
        fun i ↦ integrable_markovOpFun_of_invariant (hinv₁.pow i) (hint_ψ i)
      have hint_part : ∀ m : ℕ,
          Integrable (fun y ↦ ∑ i ∈ Finset.range m, markovOpFun (K₁ ^ i) (ψ i) y) π₁ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (hint_tele m)
      have hsum_int : ∀ m : ℕ,
          ∑ i ∈ Finset.range m, ∫ y, markovOpFun (K₁ ^ i) (ψ i) y ∂π₁ =
            ∫ y, ∑ i ∈ Finset.range m, markovOpFun (K₁ ^ i) (ψ i) y ∂π₁ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          simp_rw [Finset.sum_range_succ]
          exact (integral_add (hint_part m) (hint_tele m)).symm
      rw [hsum_int (k + 1)]
      have hfun_eq : (fun y ↦ ∑ i ∈ Finset.range (k + 1), markovOpFun (K₁ ^ i) (ψ i) y) =
          fun y ↦ markovOpFun (K₁ ^ (k + 1)) φ₁ y - markovOpFun (K₂ ^ (k + 1)) φ₁ y := by
        ext y; exact (htele_g y).symm
      rw [hfun_eq]
      have hint_φ₁_pi1 : Integrable φ₁ π₁ :=
        (hW₁_pi₁.const_mul (Mφ * α)).mono' hφ₁_meas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ₁_W₁ y)
      have hint_K1 := integrable_markovOpFun_of_invariant (hinv₁.pow (k + 1)) hint_φ₁_pi1
      rw [integral_sub hint_K1 hint_K2_pi1,
        integral_markovOpFun_of_invariant (hinv₁.pow (k + 1)) hint_φ₁_pi1]
    have hdecomp_A :
        (markovOpFun (K₁ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₁) -
          (markovOpFun (K₂ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₂) =
        (∑ i ∈ Finset.range (k + 1),
          (markovOpFun (K₁ ^ i) (ψ i) x - ∫ y, ψ i y ∂π₁)) +
        (∫ y, g (k + 1) y ∂π₂ - ∫ y, g (k + 1) y ∂π₁) := by
      rw [Finset.sum_sub_distrib, hpi1_sum, ← htele_g x]
      have hpi2_g : ∫ y, g (k + 1) y ∂π₂ = 0 :=
        integral_invariant_sub_eq_zero (hinv₂.pow (k + 1))
          ((hW₂_pi₂.const_mul Mφ).mono' hφ₁_meas.aestronglyMeasurable
            (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ₁_le y))
      have hpi1_g : ∫ y, g (k + 1) y ∂π₁ =
          ∫ y, markovOpFun (K₂ ^ (k + 1)) φ₁ y ∂π₁ - ∫ y, φ₁ y ∂π₂ := by
        dsimp [g]
        rw [integral_sub hint_K2_pi1 (integrable_const _), integral_const, probReal_univ,
          one_smul]
      rw [hpi2_g, hpi1_g]
      ring
    rw [hdecomp_A]
    have hT1_sum :
        |∑ i ∈ Finset.range (k + 1),
            (markovOpFun (K₁ ^ i) (ψ i) x - ∫ y, ψ i y ∂π₁)| ≤
        (M₁ * M₂ * α * Mφ * δK) * (((k + 1 : ℕ) : ℝ) * ρm ^ k) * W₁ x := by
      calc |∑ i ∈ Finset.range (k + 1),
              (markovOpFun (K₁ ^ i) (ψ i) x - ∫ y, ψ i y ∂π₁)|
          ≤ ∑ i ∈ Finset.range (k + 1),
              |markovOpFun (K₁ ^ i) (ψ i) x - ∫ y, ψ i y ∂π₁| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (k + 1),
              (M₁ * M₂ * Mφ * δK * W₁ x) * ρm ^ k := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hc_nn : 0 ≤ M₂ * Mφ * δK * ρ₂ ^ (k - i) :=
              mul_nonneg (mul_nonneg (mul_nonneg hM₂.le hMφ) hδK) (pow_nonneg hρ₂0 (k - i))
            have hgi := hgeom₁ (hψ_meas i) hc_nn (hψ_bound i) x i
            have hpow_le : ρ₁ ^ i * ρ₂ ^ (k - i) ≤ ρm ^ k := by
              calc ρ₁ ^ i * ρ₂ ^ (k - i)
                  ≤ ρm ^ i * ρm ^ (k - i) :=
                    mul_le_mul (pow_le_pow_left₀ hρ₁0 (le_max_left _ _) i)
                      (pow_le_pow_left₀ hρ₂0 (le_max_right _ _) (k - i))
                      (pow_nonneg hρ₂0 _) (pow_nonneg hρm0 _)
                _ = ρm ^ (i + (k - i)) := (pow_add ρm i (k - i)).symm
                _ = ρm ^ k := by rw [Nat.add_sub_of_le hi_le]
            have hW1_nn : 0 ≤ W₁ x := (zero_lt_one.trans_le (hW₁_ge1 x)).le
            calc |markovOpFun (K₁ ^ i) (ψ i) x - ∫ y, ψ i y ∂π₁|
                ≤ M₁ * (M₂ * Mφ * δK * ρ₂ ^ (k - i)) * W₁ x * ρ₁ ^ i := hgi
              _ = (M₁ * M₂ * Mφ * δK * W₁ x) * (ρ₁ ^ i * ρ₂ ^ (k - i)) := by ring
              _ ≤ (M₁ * M₂ * Mφ * δK * W₁ x) * ρm ^ k :=
                  mul_le_mul_of_nonneg_left hpow_le
                    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM₁.le hM₂.le) hMφ) hδK)
                      hW1_nn)
        _ = ((k + 1 : ℕ) : ℝ) * ((M₁ * M₂ * Mφ * δK * W₁ x) * ρm ^ k) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (M₁ * M₂ * α * Mφ * δK) * (((k + 1 : ℕ) : ℝ) * ρm ^ k) * W₁ x := by
            have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * (M₁ * M₂ * Mφ * δK * W₁ x) * ρm ^ k :=
              mul_nonneg
                (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM₁.le hM₂.le) hMφ) hδK)
                    (zero_lt_one.trans_le (hW₁_ge1 x)).le))
                (pow_nonneg hρm0 k)
            nlinarith
    have hT2_term :
        |∫ y, g (k + 1) y ∂π₂ - ∫ y, g (k + 1) y ∂π₁| ≤
        (M₂ * α * Mφ * δπ) * ρ₂ ^ k * W₁ x := by
      set c := M₂ * Mφ * ρ₂ ^ (k + 1)
      have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hM₂.le hMφ) (pow_nonneg hρ₂0 (k + 1))
      have htv := abs_integral_sub_le_weightedTVDist
        (hW₂_pi₂.const_mul c) (hW₂_pi₁.const_mul c) (hg_meas (k + 1)) (hg_bound (k + 1))
      rw [weightedTVDist_const_mul hc0 hW₂_pi₂ hW₂_pi₁] at htv
      have hρ_le : ρ₂ ^ (k + 1) ≤ ρ₂ ^ k := by
        rw [pow_succ']
        exact mul_le_of_le_one_left (pow_nonneg hρ₂0 k) hρ₂1.le
      have h1_le_W1 : 1 ≤ W₁ x := hW₁_ge1 x
      have hcoeff_nn : 0 ≤ M₂ * Mφ * δπ := mul_nonneg (mul_nonneg hM₂.le hMφ) hδπ
      calc |∫ y, g (k + 1) y ∂π₂ - ∫ y, g (k + 1) y ∂π₁|
          ≤ c * weightedTVDist W₂ π₂ π₁ := htv
        _ ≤ c * δπ := mul_le_mul_of_nonneg_left hpi_dist hc0
        _ = (M₂ * Mφ * δπ) * ρ₂ ^ (k + 1) := by dsimp [c]; ring
        _ ≤ (M₂ * Mφ * δπ) * ρ₂ ^ k := mul_le_mul_of_nonneg_left hρ_le hcoeff_nn
        _ ≤ (M₂ * α * Mφ * δπ) * ρ₂ ^ k :=
            mul_le_mul_of_nonneg_right
              (by have := mul_le_mul_of_nonneg_left hα hcoeff_nn; linarith)
              (pow_nonneg hρ₂0 k)
        _ ≤ (M₂ * α * Mφ * δπ) * ρ₂ ^ k * W₁ x :=
            le_mul_of_one_le_right (by positivity) h1_le_W1
    exact (abs_add_le _ _).trans (add_le_add hT1_sum hT2_term)
  have hB_bound :
      |markovOpFun (K₂ ^ (k + 1)) (fun y ↦ φ₁ y - φ₂ y) x -
        ∫ y, (φ₁ y - φ₂ y) ∂π₂| ≤
      (M₂ * α * (Δφ * δKref + δKref_diff)) * ρ₂ ^ k * W₁ x := by
    let δ : X → ℝ := fun y ↦ φ₁ y - φ₂ y
    have hδ_meas : Measurable δ := hφ₁_meas.sub hφ₂_meas
    have hK2δ_meas : Measurable (markovOpFun K₂ δ) :=
      hδ_meas.stronglyMeasurable.integral_kernel.measurable
    have hK2δ_bound : ∀ y, |markovOpFun K₂ δ y| ≤ (Δφ * δKref + δKref_diff) * W₂ y := by
      intro y
      have hsplit_y : markovOpFun K₂ δ y =
          (markovOpFun K₂ δ y - markovOpFun Kref δ y) + markovOpFun Kref δ y := by ring
      have htv := abs_integral_sub_le_weightedTVDist
        ((hW₂_K₂ y).const_mul Δφ) ((hW₂_Kref y).const_mul Δφ) hδ_meas hdiff_le
      rw [weightedTVDist_const_mul hΔφ (hW₂_K₂ y) (hW₂_Kref y)] at htv
      have hKref_y : weightedTVDist W₂ (K₂ y) (Kref y) ≤ δKref * W₂ y :=
        ((div_le_iff₀ (zero_lt_one.trans_le (hW₂_ge1 y))).mp (le_ciSup hW₂_bdd y)).trans
          (mul_le_mul_of_nonneg_right hKref_norm (zero_lt_one.trans_le (hW₂_ge1 y)).le)
      rw [hsplit_y]
      calc |(markovOpFun K₂ δ y - markovOpFun Kref δ y) + markovOpFun Kref δ y|
          ≤ |markovOpFun K₂ δ y - markovOpFun Kref δ y| + |markovOpFun Kref δ y| :=
            abs_add_le _ _
        _ ≤ Δφ * weightedTVDist W₂ (K₂ y) (Kref y) + δKref_diff * W₂ y :=
            add_le_add htv (hKref_diff_le y)
        _ ≤ Δφ * (δKref * W₂ y) + δKref_diff * W₂ y :=
            add_le_add (mul_le_mul_of_nonneg_left hKref_y hΔφ) le_rfl
        _ = (Δφ * δKref + δKref_diff) * W₂ y := by ring
    have hrew_k1 : markovOpFun (K₂ ^ (k + 1)) δ x - ∫ y, δ y ∂π₂ =
        markovOpFun (K₂ ^ k) (markovOpFun K₂ δ) x - ∫ y, markovOpFun K₂ δ y ∂π₂ := by
      have hpow : K₂ ^ (k + 1) = K₂ ∘ₖ (K₂ ^ k) := by
        simpa only [pow_one, add_comm] using Kernel.pow_add K₂ 1 k
      have hint_k1 : Integrable δ ((K₂ ∘ₖ (K₂ ^ k)) x) := by
        rw [← hpow]
        exact ((hW₂_pow_int x (k + 1)).const_mul Δφ).mono' hδ_meas.aestronglyMeasurable
          (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hdiff_le u)
      have hδ_pi2 : Integrable δ π₂ :=
        (hW₂_pi₂.const_mul Δφ).mono' hδ_meas.aestronglyMeasurable
          (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hdiff_le u)
      rw [markovOpFun_def, hpow, Kernel.integral_comp hint_k1,
        integral_markovOpFun_of_invariant hinv₂ hδ_pi2]
      rfl
    rw [hrew_k1]
    have hgk := hgeom₂ hK2δ_meas
      (add_nonneg (mul_nonneg hΔφ hδKref) hδKref_diff) hK2δ_bound x k
    calc |markovOpFun (K₂ ^ k) (markovOpFun K₂ δ) x - ∫ y, markovOpFun K₂ δ y ∂π₂|
        ≤ M₂ * (Δφ * δKref + δKref_diff) * W₂ x * ρ₂ ^ k := hgk
      _ ≤ M₂ * (Δφ * δKref + δKref_diff) * (α * W₁ x) * ρ₂ ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hW₂_le x)
              (mul_nonneg hM₂.le (add_nonneg (mul_nonneg hΔφ hδKref) hδKref_diff)))
            (pow_nonneg hρ₂0 k)
      _ = (M₂ * α * (Δφ * δKref + δKref_diff)) * ρ₂ ^ k * W₁ x := by ring
  rw [hsplit_step]
  exact (abs_add_le _ _).trans (add_le_add hA_bound hB_bound)

/-- General weighted perturbation bound for two geometrically ergodic Markov kernels
$(K_1, \pi_1, \varphi_1)$ and $(K_2, \pi_2, \varphi_2)$ relative to a reference kernel
$K_{\mathrm{ref}}$, controlling both $\widehat{\varphi}_1 - \widehat{\varphi}_2$ and
$K_1(\widehat{\varphi}_1) - K_2(\widehat{\varphi}_2)$ with explicit uniform constant
`perturbConst M₁ M₂ ρ₁ ρ₂ α B_pi`. -/
theorem poissonSol_perturb_general
    {K₁ K₂ Kref : Kernel X X} [IsMarkovKernel K₁] [IsMarkovKernel K₂]
    {π₁ π₂ : Measure X} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hinv₁ : K₁.Invariant π₁) (hinv₂ : K₂.Invariant π₂)
    {W₁ W₂ : X → ℝ} (_hW₁_meas : Measurable W₁) (hW₂_meas : Measurable W₂)
    (hW₁_ge1 : ∀ x, 1 ≤ W₁ x) (hW₂_ge1 : ∀ x, 1 ≤ W₂ x)
    {α C₂_step B_pi : ℝ} (hα : 1 ≤ α) (hW₂_le : ∀ x, W₂ x ≤ α * W₁ x)
    (hC₂_step : 1 ≤ C₂_step) (hW₂_step : ∀ x, ∫ y, W₂ y ∂(K₂ x) ≤ C₂_step * W₂ x)
    (hW₂_pi₂_le : ∫ y, W₂ y ∂π₂ ≤ B_pi)
    {M₁ M₂ ρ₁ ρ₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hρ₁0 : 0 ≤ ρ₁) (hρ₁1 : ρ₁ < 1) (hρ₂0 : 0 ≤ ρ₂) (hρ₂1 : ρ₂ < 1)
    (hW₁_pow_int : ∀ x n, Integrable W₁ ((K₁ ^ n) x))
    (hW₂_pow_int : ∀ x n, Integrable W₂ ((K₂ ^ n) x))
    (hW₂_Kref : ∀ x, Integrable W₂ (Kref x))
    (hW₁_pi₁ : Integrable W₁ π₁) (hW₂_pi₂ : Integrable W₂ π₂)
    (hW₂_bdd : BddAbove (Set.range fun x ↦ weightedTVDist W₂ (K₂ x) (Kref x) / W₂ x))
    (hgeom₁ : ∀ {ψ : X → ℝ}, Measurable ψ → ∀ {Cψ : ℝ}, 0 ≤ Cψ → (∀ y, |ψ y| ≤ Cψ * W₁ y) →
      ∀ (x : X) (n : ℕ), |markovOpFun (K₁ ^ n) ψ x - ∫ y, ψ y ∂π₁| ≤ M₁ * Cψ * W₁ x * ρ₁ ^ n)
    (hgeom₂ : ∀ {ψ : X → ℝ}, Measurable ψ → ∀ {Cψ : ℝ}, 0 ≤ Cψ → (∀ y, |ψ y| ≤ Cψ * W₂ y) →
      ∀ (x : X) (n : ℕ), |markovOpFun (K₂ ^ n) ψ x - ∫ y, ψ y ∂π₂| ≤ M₂ * Cψ * W₂ x * ρ₂ ^ n)
    {φ₁ φ₂ : X → ℝ} (hφ₁_meas : Measurable φ₁) (hφ₂_meas : Measurable φ₂)
    {Mφ Δφ δK δKref δπ δKref_diff : ℝ}
    (hMφ : 0 ≤ Mφ) (hΔφ : 0 ≤ Δφ) (hδK : 0 ≤ δK) (hδKref : 0 ≤ δKref)
    (hδπ : 0 ≤ δπ) (hδKref_diff : 0 ≤ δKref_diff)
    (hφ₁_le : ∀ y, |φ₁ y| ≤ Mφ * W₂ y)
    (hdiff_le : ∀ y, |φ₁ y - φ₂ y| ≤ Δφ * W₂ y)
    (hK_tv : ∀ y, weightedTVDist W₂ (K₁ y) (K₂ y) ≤ δK * W₁ y)
    (hKref_norm : kernelWeightedNorm W₂ K₂ Kref ≤ δKref)
    (hpi_dist : weightedTVDist W₂ π₂ π₁ ≤ δπ)
    (hKref_diff_le : ∀ y, |markovOpFun Kref (fun z ↦ φ₁ z - φ₂ z) y| ≤ δKref_diff * W₂ y) :
    (∀ x, |poissonSol K₁ π₁ φ₁ x - poissonSol K₂ π₂ φ₂ x| ≤
      perturbConst M₁ M₂ ρ₁ ρ₂ α B_pi *
        (Mφ * (δK + δπ) + Δφ + (Δφ * δKref + δKref_diff)) * W₁ x) ∧
    (∀ x, |markovOpFun K₁ (poissonSol K₁ π₁ φ₁) x - markovOpFun K₂ (poissonSol K₂ π₂ φ₂) x| ≤
      perturbConst M₁ M₂ ρ₁ ρ₂ α B_pi *
        (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) * W₁ x) := by
  set ρm : ℝ := max ρ₁ ρ₂
  have hρm0 : 0 ≤ ρm := le_trans hρ₁0 (le_max_left _ _)
  have hρm1 : ρm < 1 := max_lt hρ₁1 hρ₂1
  have hsum_n : Summable (fun n : ℕ ↦ (n : ℝ) * ρm ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg hρm0]; exact hρm1)
  have hsum_n1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ρm ^ k) := by
    have hshift : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ρm ^ (k + 1)) :=
      hsum_n.comp_injective (add_left_injective 1)
    rcases eq_or_lt_of_le hρm0 with hρm_eq | hρm_pos
    · rw [← hρm_eq]
      refine Summable.of_norm_bounded (summable_geometric_of_lt_one le_rfl zero_lt_one) fun k ↦ ?_
      cases k <;> simp
    · have hrew : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ρm ^ k) =
          fun k : ℕ ↦ ρm⁻¹ * (((k + 1 : ℕ) : ℝ) * ρm ^ (k + 1)) := by
        ext k; rw [pow_succ']; field_simp [hρm_pos.ne']
      rw [hrew]
      exact hshift.mul_left _
  set S_n1 : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ρm ^ k
  set C_base : ℝ :=
    max (M₁ * M₂ * α * S_n1 + M₂ * α / (1 - ρ₂) + M₂ * α / (1 - ρ₂))
      (α * (1 + B_pi) + 1)
  have hB_pi_nn : 0 ≤ B_pi :=
    (integral_nonneg fun y ↦ (zero_lt_one.trans_le (hW₂_ge1 y)).le).trans hW₂_pi₂_le
  have hC_base_pos : 0 < C_base := by
    have hpos2 : 0 < α * (1 + B_pi) + 1 := by nlinarith
    exact lt_of_lt_of_le hpos2 (le_max_right _ _)
  have hpert_eq : perturbConst M₁ M₂ ρ₁ ρ₂ α B_pi = 2 * C_base := rfl
  have hW₂_pi₁ : Integrable W₂ π₁ :=
    (hW₁_pi₁.const_mul α).mono' hW₂_meas.aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (zero_lt_one.trans_le (hW₂_ge1 u)).le]
        exact hW₂_le u)
  have hφ₂_le : ∀ y, |φ₂ y| ≤ (Mφ + Δφ) * W₂ y := fun y ↦ by
    calc |φ₂ y| = |φ₁ y - (φ₁ y - φ₂ y)| := by ring_nf
      _ ≤ |φ₁ y| + |φ₁ y - φ₂ y| := abs_sub _ _
      _ ≤ Mφ * W₂ y + Δφ * W₂ y := add_le_add (hφ₁_le y) (hdiff_le y)
      _ = (Mφ + Δφ) * W₂ y := by ring
  have hφ₁_W₁ : ∀ y, |φ₁ y| ≤ (Mφ * α) * W₁ y := fun y ↦
    calc |φ₁ y| ≤ Mφ * W₂ y := hφ₁_le y
      _ ≤ Mφ * (α * W₁ y) := mul_le_mul_of_nonneg_left (hW₂_le y) hMφ
      _ = (Mφ * α) * W₁ y := by ring
  have hgeom_φ₁ : ∀ (x : X) (n : ℕ),
      |markovOpFun (K₁ ^ n) φ₁ x - ∫ y, φ₁ y ∂π₁| ≤ M₁ * (Mφ * α) * W₁ x * ρ₁ ^ n :=
    fun x n ↦ hgeom₁ hφ₁_meas (mul_nonneg hMφ (zero_le_one.trans hα)) hφ₁_W₁ x n
  have hgeom_φ₂ : ∀ (x : X) (n : ℕ),
      |markovOpFun (K₂ ^ n) φ₂ x - ∫ y, φ₂ y ∂π₂| ≤ M₂ * (Mφ + Δφ) * W₂ x * ρ₂ ^ n :=
    fun x n ↦ hgeom₂ hφ₂_meas (add_nonneg hMφ hΔφ) hφ₂_le x n
  have hstep_succ := perturb_step_succ_bound hinv₁ hinv₂ hW₂_meas hW₁_ge1 hW₂_ge1
    hα hW₂_le hC₂_step hW₂_step hM₁ hM₂ hρ₁0 hρ₂0 hρ₂1 hW₁_pow_int hW₂_pow_int hW₂_Kref
    hW₁_pi₁ hW₂_pi₂ hW₂_bdd hgeom₁ hgeom₂ hφ₁_meas hφ₂_meas hMφ hΔφ hδK hδKref hδπ
    hδKref_diff hφ₁_le hdiff_le hK_tv hKref_norm hpi_dist hKref_diff_le
  have hK_bound : ∀ x,
      |markovOpFun K₁ (poissonSol K₁ π₁ φ₁) x - markovOpFun K₂ (poissonSol K₂ π₂ φ₂) x| ≤
        C_base * (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) * W₁ x := by
    intro x
    rw [markovOpFun_poissonSol_eq_tsum_succ (κ := K₁) hρ₁0 hρ₁1 hφ₁_meas
          (fun y ↦ by rw [Real.rpow_one]; exact hφ₁_W₁ y)
          (fun z n ↦ by simp only [Real.rpow_one]; exact hW₁_pow_int z n)
          (fun z n ↦ by rw [Real.rpow_one]; exact hgeom_φ₁ z n) x,
        markovOpFun_poissonSol_eq_tsum_succ (κ := K₂) hρ₂0 hρ₂1 hφ₂_meas
          (fun y ↦ by rw [Real.rpow_one]; exact hφ₂_le y)
          (fun z n ↦ by simp only [Real.rpow_one]; exact hW₂_pow_int z n)
          (fun z n ↦ by rw [Real.rpow_one]; exact hgeom_φ₂ z n) x]
    have hs1 : Summable (fun k : ℕ ↦ markovOpFun (K₁ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₁) :=
      (summable_poissonSol hρ₁0 hρ₁1
        (fun z n ↦ by rw [Real.rpow_one]; exact hgeom_φ₁ z n) x).comp_injective
        (add_left_injective 1)
    have hs2 : Summable (fun k : ℕ ↦ markovOpFun (K₂ ^ (k + 1)) φ₂ x - ∫ y, φ₂ y ∂π₂) :=
      (summable_poissonSol hρ₂0 hρ₂1
        (fun z n ↦ by rw [Real.rpow_one]; exact hgeom_φ₂ z n) x).comp_injective
        (add_left_injective 1)
    rw [← Summable.tsum_sub hs1 hs2]
    set A₁ := M₁ * M₂ * α * Mφ * δK * W₁ x
    set A₂ := M₂ * α * Mφ * δπ * W₁ x
    set A₃ := M₂ * α * (Δφ * δKref + δKref_diff) * W₁ x
    have hdom : Summable (fun k : ℕ ↦
        A₁ * (((k + 1 : ℕ) : ℝ) * ρm ^ k) + (A₂ + A₃) * ρ₂ ^ k) :=
      (hsum_n1.mul_left A₁).add ((summable_geometric_of_lt_one hρ₂0 hρ₂1).mul_left (A₂ + A₃))
    have hW1_nn : 0 ≤ W₁ x := (zero_lt_one.trans_le (hW₁_ge1 x)).le
    calc |∑' k : ℕ, ((markovOpFun (K₁ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₁) -
            (markovOpFun (K₂ ^ (k + 1)) φ₂ x - ∫ y, φ₂ y ∂π₂))|
        ≤ ∑' k : ℕ, |(markovOpFun (K₁ ^ (k + 1)) φ₁ x - ∫ y, φ₁ y ∂π₁) -
            (markovOpFun (K₂ ^ (k + 1)) φ₂ x - ∫ y, φ₂ y ∂π₂)| := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hs1.sub hs2).norm
      _ ≤ ∑' k : ℕ, (A₁ * (((k + 1 : ℕ) : ℝ) * ρm ^ k) + (A₂ + A₃) * ρ₂ ^ k) :=
          (hs1.sub hs2).norm.tsum_le_tsum
            (fun k ↦ (hstep_succ k x).trans_eq (by dsimp [A₁, A₂, A₃, ρm]; ring))
            hdom
      _ = A₁ * S_n1 + (A₂ + A₃) * (1 - ρ₂)⁻¹ := by
          rw [Summable.tsum_add (hsum_n1.mul_left A₁)
            ((summable_geometric_of_lt_one hρ₂0 hρ₂1).mul_left (A₂ + A₃)),
            tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hρ₂0 hρ₂1]
      _ = (M₁ * M₂ * α * S_n1 * (Mφ * δK) +
            M₂ * α / (1 - ρ₂) * (Mφ * δπ) +
            M₂ * α / (1 - ρ₂) * (Δφ * δKref + δKref_diff)) * W₁ x := by
          dsimp [A₁, A₂, A₃, S_n1]; ring
      _ ≤ C_base * (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) * W₁ x := by
          have hC1 : M₁ * M₂ * α * S_n1 + M₂ * α / (1 - ρ₂) + M₂ * α / (1 - ρ₂) ≤ C_base :=
            le_max_left _ _
          have hcoeff : M₁ * M₂ * α * S_n1 * (Mφ * δK) +
              M₂ * α / (1 - ρ₂) * (Mφ * δπ) +
              M₂ * α / (1 - ρ₂) * (Δφ * δKref + δKref_diff) ≤
              C_base * (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) := by
            have h1 : 0 ≤ M₁ * M₂ * α * S_n1 := by
              have hS_n1 : 0 ≤ S_n1 :=
                tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρm0 k)
              positivity
            have h2 : 0 ≤ M₂ * α / (1 - ρ₂) := div_nonneg (by positivity) (sub_pos.mpr hρ₂1).le
            have h3 : 0 ≤ Mφ * δK := mul_nonneg hMφ hδK
            have h4 : 0 ≤ Mφ * δπ := mul_nonneg hMφ hδπ
            have h5 : 0 ≤ Δφ * δKref + δKref_diff := add_nonneg (mul_nonneg hΔφ hδKref) hδKref_diff
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoeff hW1_nn
  refine ⟨fun x ↦ ?_, fun x ↦ (hK_bound x).trans ?_⟩
  · have hpeq1 := poissonSol_sub_markovOpFun_eq (κ := K₁) hρ₁0 hρ₁1 hφ₁_meas
      (fun y ↦ by rw [Real.rpow_one]; exact hφ₁_W₁ y)
      (fun z n ↦ by simp only [Real.rpow_one]; exact hW₁_pow_int z n)
      (fun z n ↦ by rw [Real.rpow_one]; exact hgeom_φ₁ z n) x
    have hpeq2 := poissonSol_sub_markovOpFun_eq (κ := K₂) hρ₂0 hρ₂1 hφ₂_meas
      (fun y ↦ by rw [Real.rpow_one]; exact hφ₂_le y)
      (fun z n ↦ by simp only [Real.rpow_one]; exact hW₂_pow_int z n)
      (fun z n ↦ by rw [Real.rpow_one]; exact hgeom_φ₂ z n) x
    have h1_le_W1 : 1 ≤ W₁ x := hW₁_ge1 x
    have hW1_nn : 0 ≤ W₁ x := (zero_lt_one.trans_le h1_le_W1).le
    have hC2_ge : α * (1 + B_pi) + 1 ≤ C_base := le_max_right _ _
    have hC2_one : 1 ≤ C_base := by
      have hαB : 0 ≤ α * B_pi := mul_nonneg (zero_le_one.trans hα) hB_pi_nn
      exact (by linarith : (1 : ℝ) ≤ α * (1 + B_pi) + 1).trans hC2_ge
    have h0_bound : |(φ₁ x - φ₂ x) - ∫ y, (φ₁ y - φ₂ y) ∂π₂| ≤ C_base * Δφ * W₁ x := by
      have hδ_int_pi2 : Integrable (fun y ↦ φ₁ y - φ₂ y) π₂ :=
        (hW₂_pi₂.const_mul Δφ).mono' (hφ₁_meas.sub hφ₂_meas).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hdiff_le y)
      have hint_le : |∫ y, (φ₁ y - φ₂ y) ∂π₂| ≤ Δφ * ∫ y, W₂ y ∂π₂ :=
        (abs_integral_le_integral_abs).trans
          ((integral_mono hδ_int_pi2.norm (hW₂_pi₂.const_mul Δφ)
            (fun y ↦ by rw [Real.norm_eq_abs]; exact hdiff_le y)).trans_eq
            (integral_const_mul _ _))
      have hab_le_C : α + B_pi ≤ C_base := by nlinarith
      calc |(φ₁ x - φ₂ x) - ∫ y, (φ₁ y - φ₂ y) ∂π₂|
          ≤ |φ₁ x - φ₂ x| + |∫ y, (φ₁ y - φ₂ y) ∂π₂| := abs_sub _ _
        _ ≤ Δφ * W₂ x + Δφ * ∫ y, W₂ y ∂π₂ := add_le_add (hdiff_le x) hint_le
        _ ≤ Δφ * (α * W₁ x) + Δφ * (B_pi * W₁ x) :=
            add_le_add (mul_le_mul_of_nonneg_left (hW₂_le x) hΔφ)
              (mul_le_mul_of_nonneg_left
                (hW₂_pi₂_le.trans (le_mul_of_one_le_right hB_pi_nn h1_le_W1)) hΔφ)
        _ = (α + B_pi) * Δφ * W₁ x := by ring
        _ ≤ C_base * Δφ * W₁ x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab_le_C hΔφ) hW1_nn
    have hpi2_sub : ∫ y, (φ₁ y - φ₂ y) ∂π₂ = ∫ y, φ₁ y ∂π₂ - ∫ y, φ₂ y ∂π₂ :=
      integral_sub
        ((hW₂_pi₂.const_mul Mφ).mono' hφ₁_meas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ₁_le y))
        ((hW₂_pi₂.const_mul (Mφ + Δφ)).mono' hφ₂_meas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hφ₂_le y))
    have hsplit : poissonSol K₁ π₁ φ₁ x - poissonSol K₂ π₂ φ₂ x =
        ((φ₁ x - φ₂ x) - ∫ y, (φ₁ y - φ₂ y) ∂π₂) +
          (markovOpFun K₁ (poissonSol K₁ π₁ φ₁) x - markovOpFun K₂ (poissonSol K₂ π₂ φ₂) x) +
          (∫ y, φ₁ y ∂π₂ - ∫ y, φ₁ y ∂π₁) := by
      rw [hpi2_sub]; linarith
    have hpi_term : |∫ y, φ₁ y ∂π₂ - ∫ y, φ₁ y ∂π₁| ≤ C_base * (Mφ * δπ) * W₁ x := by
      have htv := abs_integral_sub_le_weightedTVDist
        (hW₂_pi₂.const_mul Mφ) (hW₂_pi₁.const_mul Mφ) hφ₁_meas hφ₁_le
      rw [weightedTVDist_const_mul hMφ hW₂_pi₂ hW₂_pi₁] at htv
      calc |∫ y, φ₁ y ∂π₂ - ∫ y, φ₁ y ∂π₁|
          ≤ Mφ * weightedTVDist W₂ π₂ π₁ := htv
        _ ≤ Mφ * δπ := mul_le_mul_of_nonneg_left hpi_dist hMφ
        _ = 1 * (Mφ * δπ) * 1 := by ring
        _ ≤ C_base * (Mφ * δπ) * W₁ x :=
            mul_le_mul (mul_le_mul_of_nonneg_right hC2_one (mul_nonneg hMφ hδπ))
              h1_le_W1 zero_le_one (by positivity)
    rw [hsplit, hpert_eq]
    calc |((φ₁ x - φ₂ x) - ∫ y, (φ₁ y - φ₂ y) ∂π₂) +
            (markovOpFun K₁ (poissonSol K₁ π₁ φ₁) x - markovOpFun K₂ (poissonSol K₂ π₂ φ₂) x) +
            (∫ y, φ₁ y ∂π₂ - ∫ y, φ₁ y ∂π₁)|
        ≤ |((φ₁ x - φ₂ x) - ∫ y, (φ₁ y - φ₂ y) ∂π₂) +
            (markovOpFun K₁ (poissonSol K₁ π₁ φ₁) x - markovOpFun K₂ (poissonSol K₂ π₂ φ₂) x)| +
            |∫ y, φ₁ y ∂π₂ - ∫ y, φ₁ y ∂π₁| := abs_add_le _ _
      _ ≤ (|(φ₁ x - φ₂ x) - ∫ y, (φ₁ y - φ₂ y) ∂π₂| +
            |markovOpFun K₁ (poissonSol K₁ π₁ φ₁) x - markovOpFun K₂ (poissonSol K₂ π₂ φ₂) x|) +
            |∫ y, φ₁ y ∂π₂ - ∫ y, φ₁ y ∂π₁| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (C_base * Δφ * W₁ x +
            C_base * (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) * W₁ x) +
            C_base * (Mφ * δπ) * W₁ x :=
          add_le_add (add_le_add h0_bound (hK_bound x)) hpi_term
      _ ≤ (2 * C_base) * (Mφ * (δK + δπ) + Δφ + (Δφ * δKref + δKref_diff)) * W₁ x := by
          have hlin : C_base * Δφ * W₁ x +
              C_base * (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) * W₁ x +
              C_base * (Mφ * δπ) * W₁ x ≤
              (2 * C_base) * (Mφ * (δK + δπ) + Δφ + (Δφ * δKref + δKref_diff)) * W₁ x := by
            have hident :
                (2 * C_base) * (Mφ * (δK + δπ) + Δφ + (Δφ * δKref + δKref_diff)) * W₁ x -
                (C_base * Δφ * W₁ x +
                  C_base * (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) * W₁ x +
                  C_base * (Mφ * δπ) * W₁ x) =
                C_base * (Mφ * δK + Δφ + Δφ * δKref + δKref_diff) * W₁ x := by ring
            have hrem : 0 ≤ C_base * (Mφ * δK + Δφ + Δφ * δKref + δKref_diff) * W₁ x := by
              positivity
            linarith
          exact hlin
  · rw [hpert_eq]
    have hW1_nn : 0 ≤ W₁ x := (zero_lt_one.trans_le (hW₁_ge1 x)).le
    have hterm_nn : 0 ≤ Mφ * (δK + δπ) + Δφ * δKref + δKref_diff := by positivity
    have hident : (2 * C_base) * (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) * W₁ x -
        C_base * (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) * W₁ x =
        C_base * (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) * W₁ x := by ring
    have hrem : 0 ≤ C_base * (Mφ * (δK + δπ) + Δφ * δKref + δKref_diff) * W₁ x := by
      positivity
    linarith [hK_bound x]

end GeneralPerturbation

end Papers.arxiv_2504_06603
