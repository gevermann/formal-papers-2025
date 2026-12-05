module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05819.AsymptoticRates
public import Papers.arxiv_2504_05819.UpperBound

/-!
# Section 4 Polynomial Convergence Rates

This module bridges the finite-sample upper bound of Theorem 3.1 (`UpperBound`) and the
asymptotic rate limits of Section 4 (`AsymptoticRates`) to prove polynomial convergence rates for
the functional local polynomial regression estimator under supersmoothness (4.1) and exponential
covariance tail decay (4.2):

* `b2cond_of_sup_norm_iteratedFDeriv_le`: links (4.1) to condition (3.10) with
  $c_3 = C_{\mathrm{Fre}} \exp(\delta)$.
* `sum_bias_le_of_sup_norm_iteratedFDeriv_le`: bounds $\sum_{d < K} (J^d / d!^2)
  \|g^{(d)}(x)\|^2 \le C_{\mathrm{Fre}}^2 e J^K$.
* `tsum_condCovOp_tail_le_exp`: links (4.2) to the tail covariance bound
  $\sum_{m=0}^\infty \langle \varphi_{J+m}, \Gamma_{\mathcal{N}} \varphi_{J+m} \rangle
  \le C_{\Gamma, 2} \exp(-C_{\Gamma, 1} J^\gamma)$.
* `upperBoundRate_section4_le`: bounds `upperBoundRate` by the three Section 4 exponential rates.
* `polynomial_convergence_rate`: Section 4 convergence theorem establishing
  $|\hat{g}(x) - g(x)|^2 = o_P(n^{-\kappa})$ (uniformly in $g$, $P$, $X$, $\varepsilon$) for any
  $\kappa < 1 - (8 c_1 + 3) D_0 D_1$ (Erratum 3 repaired).
* `polynomial_convergence_rate_isBigOP`: $\mathcal{O}_P(n^{-\kappa})$ formulation.

## Source correspondence

* Section 4 (`main.tex`, lines 280–324): all declarations in this module.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset

namespace Papers.arxiv_2504_05819

section BridgeBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Link from condition (4.1) to condition (3.10): uniform derivative bounds up to order `K`
imply $\sum_{k=1}^{K-1} \frac{\delta^{k-1}}{(k-1)!} \|g^{(k)}(x)\| \le C_{\mathrm{Fre}}
\exp \delta$. -/
theorem b2cond_of_sup_norm_iteratedFDeriv_le (g : H → ℝ) (x : H) {δ C_Fre : ℝ}
    (hδ : 0 ≤ δ) (hC : 0 ≤ C_Fre) (K : ℕ)
    (hg_bound : ∀ k ∈ Finset.Ico 1 K, ‖iteratedFDeriv ℝ k g x‖ ≤ C_Fre) :
    (∑ k ∈ Finset.Ico 1 K,
      δ ^ (k - 1) / ((k - 1).factorial : ℝ) * ‖iteratedFDeriv ℝ k g x‖) ≤
      C_Fre * Real.exp δ := by
  calc
    (∑ k ∈ Finset.Ico 1 K,
        δ ^ (k - 1) / ((k - 1).factorial : ℝ) * ‖iteratedFDeriv ℝ k g x‖)
      ≤ ∑ k ∈ Finset.Ico 1 K, δ ^ (k - 1) / ((k - 1).factorial : ℝ) * C_Fre := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact mul_le_mul_of_nonneg_left (hg_bound k hk) (by positivity)
    _ = (∑ k ∈ Finset.Ico 1 K, δ ^ (k - 1) / ((k - 1).factorial : ℝ)) * C_Fre := by
          rw [Finset.sum_mul]
    _ ≤ Real.exp δ * C_Fre := mul_le_mul_of_nonneg_right (sum_div_factorial_le_exp hδ K) hC
    _ = C_Fre * Real.exp δ := mul_comm _ _

/-- Bias sum upper bound under condition (4.1):
$\sum_{d=0}^{K-1} \frac{J^d}{d!^2} \|g^{(d)}(x)\|^2 \le C_{\mathrm{Fre}}^2 e J^K$ (`main.tex`,
line 313). -/
theorem sum_bias_le_of_sup_norm_iteratedFDeriv_le (g : H → ℝ) (x : H) {J K : ℕ}
    (hJ : 1 ≤ J) (C_Fre : ℝ)
    (hg_bound : ∀ d ∈ Finset.range K, ‖iteratedFDeriv ℝ d g x‖ ≤ C_Fre) :
    (∑ d ∈ Finset.range K,
      (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) ≤
      C_Fre ^ 2 * Real.exp 1 * (J : ℝ) ^ K := by
  calc
    (∑ d ∈ Finset.range K,
        (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2)
      ≤ ∑ d ∈ Finset.range K, (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * C_Fre ^ 2 := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hsq : ‖iteratedFDeriv ℝ d g x‖ ^ 2 ≤ C_Fre ^ 2 := by
            nlinarith [norm_nonneg (iteratedFDeriv ℝ d g x), hg_bound d hd]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (∑ d ∈ Finset.range K, (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2)) * C_Fre ^ 2 := by
          rw [Finset.sum_mul]
    _ ≤ (Real.exp 1 * (J : ℝ) ^ K) * C_Fre ^ 2 :=
          mul_le_mul_of_nonneg_right (sum_pow_div_factorial_sq_le hJ K) (sq_nonneg _)
    _ = C_Fre ^ 2 * Real.exp 1 * (J : ℝ) ^ K := by ring

/-- Tail covariance bound under condition (4.2) (`main.tex`, lines 298–301):
$\sum_{m=0}^\infty \langle \varphi_{J+m}, \Gamma_{\mathcal{N}} \varphi_{J+m} \rangle \le
C_{\Gamma, 2} \exp(-C_{\Gamma, 1} J^\gamma)$, together with summability of the tail series. -/
theorem tsum_condCovOp_tail_le_exp [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) {δ : ℝ} (X₁ : Ω → H) (hX₁ : Measurable X₁)
    {C_Γ1 C_Γ2 γ : ℝ} (hΓ1 : 0 < C_Γ1) (hγ : 0 < γ)
    (hsumm : Summable fun j : ℕ ↦
      Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ)
    (htail : ∑' j : ℕ,
      Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ ≤ C_Γ2) :
    (Summable fun m : ℕ ↦ ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) ∧
      ∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ ≤
        C_Γ2 * Real.exp (-C_Γ1 * (J : ℝ) ^ γ) := by
  have hcov_nonneg : ∀ j : ℕ, 0 ≤ ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ := fun j ↦ by
    rw [inner_condCovOp_basis P x δ hX₁ φ j]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg (hX₁ (measurableSet_localBall x δ)) fun _ _ ↦ sq_nonneg _)
  have hterm_le : ∀ m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ ≤
      Real.exp (-C_Γ1 * (J : ℝ) ^ γ) *
        (Real.exp (C_Γ1 * (((J + m : ℕ) + 1 : ℝ) ^ γ)) *
          ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) := by
    intro m
    have hpow_le : (J : ℝ) ^ γ ≤ ((J + m : ℕ) + 1 : ℝ) ^ γ := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg J) ?_ hγ.le
      have : (J : ℝ) ≤ (J : ℝ) + (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      simpa [Nat.cast_add, add_assoc] using this
    have hexp_le : Real.exp (C_Γ1 * (J : ℝ) ^ γ) ≤
        Real.exp (C_Γ1 * (((J + m : ℕ) + 1 : ℝ) ^ γ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow_le hΓ1.le)
    have hmul := mul_le_mul_of_nonneg_right hexp_le (hcov_nonneg (J + m))
    have hcancel : Real.exp (-C_Γ1 * (J : ℝ) ^ γ) * Real.exp (C_Γ1 * (J : ℝ) ^ γ) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ
        = Real.exp (-C_Γ1 * (J : ℝ) ^ γ) *
            (Real.exp (C_Γ1 * (J : ℝ) ^ γ) * ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) := by
            rw [← mul_assoc, hcancel, one_mul]
      _ ≤ Real.exp (-C_Γ1 * (J : ℝ) ^ γ) *
            (Real.exp (C_Γ1 * (((J + m : ℕ) + 1 : ℝ) ^ γ)) *
              ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
  have hshift_summ : Summable fun m : ℕ ↦
      Real.exp (C_Γ1 * (((J + m : ℕ) + 1 : ℝ) ^ γ)) *
        ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ :=
    hsumm.comp_injective (add_right_injective J)
  have htail_summ : Summable fun m : ℕ ↦ ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ :=
    Summable.of_nonneg_of_le (fun m ↦ hcov_nonneg (J + m)) hterm_le (hshift_summ.mul_left _)
  refine ⟨htail_summ, ?_⟩
  have hshift_le_total :
      (∑' m : ℕ, Real.exp (C_Γ1 * (((J + m : ℕ) + 1 : ℝ) ^ γ)) *
        ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) ≤
      ∑' j : ℕ, Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ := by
    have hsplit := hsumm.sum_add_tsum_nat_add J
    have hpart_nonneg : 0 ≤ ∑ j ∈ Finset.range J,
        Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (hcov_nonneg j)
    have hcomm : (∑' m : ℕ, Real.exp (C_Γ1 * (((J + m : ℕ) + 1 : ℝ) ^ γ)) *
          ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) =
        ∑' m : ℕ, Real.exp (C_Γ1 * (((m + J : ℕ) + 1 : ℝ) ^ γ)) *
          ⟪φ (m + J), condCovOp P x δ X₁ (φ (m + J))⟫_ℝ := by
      refine tsum_congr fun m ↦ ?_; simp only [add_comm J m]
    rw [hcomm]
    have hsplit' : (∑ i ∈ Finset.range J,
        Real.exp (C_Γ1 * ((i + 1 : ℝ) ^ γ)) * ⟪φ i, condCovOp P x δ X₁ (φ i)⟫_ℝ) +
        ∑' k : ℕ, Real.exp (C_Γ1 * (((k + J : ℕ) + 1 : ℝ) ^ γ)) *
          ⟪φ (k + J), condCovOp P x δ X₁ (φ (k + J))⟫_ℝ =
        ∑' j : ℕ, Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ := by
      simpa [Nat.cast_add] using hsplit
    linarith
  calc
    ∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ
      ≤ ∑' m : ℕ, Real.exp (-C_Γ1 * (J : ℝ) ^ γ) *
          (Real.exp (C_Γ1 * (((J + m : ℕ) + 1 : ℝ) ^ γ)) *
            ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) :=
          htail_summ.tsum_le_tsum hterm_le (hshift_summ.mul_left _)
    _ = Real.exp (-C_Γ1 * (J : ℝ) ^ γ) *
          ∑' m : ℕ, Real.exp (C_Γ1 * (((J + m : ℕ) + 1 : ℝ) ^ γ)) *
            ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ := tsum_mul_left
    _ ≤ Real.exp (-C_Γ1 * (J : ℝ) ^ γ) * C_Γ2 :=
          mul_le_mul_of_nonneg_left (hshift_le_total.trans htail) (Real.exp_pos _).le
    _ = C_Γ2 * Real.exp (-C_Γ1 * (J : ℝ) ^ γ) := mul_comm _ _

/-- Pointwise bound on `upperBoundRate` under Section 4 conditions (4.1) and (4.2) with
$P[X_1 \in \mathcal{N}] > 0$ (`main.tex`, lines 298–317). -/
theorem upperBoundRate_section4_le [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (g : H → ℝ) (x : H) (φ : HilbertBasis ℕ ℝ H) {J K n : ℕ}
    (hJ : 1 ≤ J) (hK : 1 ≤ K) (hn : 1 ≤ n)
    {δ c₁ σ C_Fre C_Γ1 C_Γ2 γ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc₁ : 0 < c₁)
    (X₁ : Ω → H) (hX₁ : Measurable X₁)
    (hball_pos : 0 < P.real (X₁ ⁻¹' localBall x δ))
    (hg_bound : ∀ k ∈ Finset.range K, ‖iteratedFDeriv ℝ k g x‖ ≤ C_Fre)
    (hΓ1 : 0 < C_Γ1) (hγ : 0 < γ)
    (hsumm : Summable fun j : ℕ ↦
      Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ)
    (htail : ∑' j : ℕ,
      Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ ≤ C_Γ2) :
    upperBoundRate P g x φ J K K n δ c₁ σ C_Fre X₁ ≤
      C_Γ2 * Real.exp (8 * c₁ * ((K : ℝ) - 1) +
        (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ) - C_Γ1 * (J : ℝ) ^ γ) +
      C_Fre ^ 2 * Real.exp (8 * c₁ * ((K : ℝ) - 1) +
        (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ) +
        2 * (K : ℝ) - 2 * (K : ℝ) * Real.log (K : ℝ)) +
      ((σ ^ 2 + C_Fre ^ 2 * Real.exp 1) / P.real (X₁ ⁻¹' localBall x δ)) *
        Real.exp (8 * c₁ * (K : ℝ) +
          (8 * c₁ + 3) * (K : ℝ) * Real.log (J : ℝ) - Real.log (n : ℝ)) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set p_ball : ℝ := P.real (X₁ ⁻¹' localBall x δ)
  set E_K : ℝ := Real.exp (8 * c₁ * ((K : ℝ) - 1)) * (J : ℝ) ^ ((8 * c₁ + 2) * ((K : ℝ) - 1))
  have hE_K_eq : E_K = Real.exp (8 * c₁ * ((K : ℝ) - 1) +
      (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ)) := by
    dsimp only [E_K]
    rw [Real.rpow_def_of_pos hJ_pos, ← Real.exp_add]
    congr 1; ring
  have hE_K_pos : 0 < E_K := by rw [hE_K_eq]; exact Real.exp_pos _
  -- 1. Covariance tail bound
  have hcov_le := (tsum_condCovOp_tail_le_exp P x φ J X₁ hX₁ hΓ1 hγ hsumm htail).2
  have hterm_cov : E_K * (∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) ≤
      C_Γ2 * Real.exp (8 * c₁ * ((K : ℝ) - 1) +
        (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ) - C_Γ1 * (J : ℝ) ^ γ) := by
    calc
      E_K * (∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ)
        ≤ E_K * (C_Γ2 * Real.exp (-C_Γ1 * (J : ℝ) ^ γ)) :=
            mul_le_mul_of_nonneg_left hcov_le hE_K_pos.le
      _ = C_Γ2 * (Real.exp (8 * c₁ * ((K : ℝ) - 1) +
            (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ)) *
            Real.exp (-C_Γ1 * (J : ℝ) ^ γ)) := by rw [hE_K_eq]; ring
      _ = C_Γ2 * Real.exp (8 * c₁ * ((K : ℝ) - 1) +
            (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ) - C_Γ1 * (J : ℝ) ^ γ) := by
            rw [← Real.exp_add]; ring_nf
  -- 2. Smoothness remainder bound
  have hδ_pow_le1 : δ ^ (2 * K) ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hfact_sq := inv_factorial_sq_le_exp hK
  have hsmooth_inner : δ ^ (2 * K) * C_Fre ^ 2 / ((K.factorial : ℝ) ^ 2) ≤
      C_Fre ^ 2 * Real.exp (2 * (K : ℝ) - 2 * (K : ℝ) * Real.log (K : ℝ)) := by
    have h1 : δ ^ (2 * K) * C_Fre ^ 2 ≤ 1 * C_Fre ^ 2 :=
      mul_le_mul_of_nonneg_right hδ_pow_le1 (sq_nonneg _)
    rw [one_mul] at h1
    calc
      δ ^ (2 * K) * C_Fre ^ 2 / ((K.factorial : ℝ) ^ 2)
        = (δ ^ (2 * K) * C_Fre ^ 2) * (1 / ((K.factorial : ℝ) ^ 2)) := by ring
      _ ≤ C_Fre ^ 2 * Real.exp (2 * (K : ℝ) - 2 * (K : ℝ) * Real.log (K : ℝ)) :=
          mul_le_mul h1 hfact_sq (by positivity) (sq_nonneg _)
  have hterm_smooth : E_K * (δ ^ (2 * K) * C_Fre ^ 2 / ((K.factorial : ℝ) ^ 2)) ≤
      C_Fre ^ 2 * Real.exp (8 * c₁ * ((K : ℝ) - 1) +
        (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ) +
        2 * (K : ℝ) - 2 * (K : ℝ) * Real.log (K : ℝ)) := by
    calc
      E_K * (δ ^ (2 * K) * C_Fre ^ 2 / ((K.factorial : ℝ) ^ 2))
        ≤ E_K * (C_Fre ^ 2 * Real.exp (2 * (K : ℝ) - 2 * (K : ℝ) * Real.log (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hsmooth_inner hE_K_pos.le
      _ = C_Fre ^ 2 * (Real.exp (8 * c₁ * ((K : ℝ) - 1) +
            (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ)) *
            Real.exp (2 * (K : ℝ) - 2 * (K : ℝ) * Real.log (K : ℝ))) := by
            rw [hE_K_eq]; ring
      _ = C_Fre ^ 2 * Real.exp (8 * c₁ * ((K : ℝ) - 1) +
            (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ) +
            2 * (K : ℝ) - 2 * (K : ℝ) * Real.log (K : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
  -- 3. Variance and regularization bias bound
  have hS_bias := sum_bias_le_of_sup_norm_iteratedFDeriv_le g x hJ C_Fre hg_bound
  have hJK_ge1 : (1 : ℝ) ≤ (J : ℝ) ^ K := one_le_pow₀ hJ_ge1
  have hnum_le : σ ^ 2 + ∑ d ∈ Finset.range K,
      (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2 ≤
      (σ ^ 2 + C_Fre ^ 2 * Real.exp 1) * (J : ℝ) ^ K := by
    have hσ_le : σ ^ 2 ≤ σ ^ 2 * (J : ℝ) ^ K := by
      simpa using mul_le_mul_of_nonneg_left hJK_ge1 (sq_nonneg σ)
    linarith
  have hvar_div : (σ ^ 2 + ∑ d ∈ Finset.range K,
      (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) /
      ((n : ℝ) * p_ball) ≤
      ((σ ^ 2 + C_Fre ^ 2 * Real.exp 1) / p_ball) * ((J : ℝ) ^ K / (n : ℝ)) := by
    calc
      (σ ^ 2 + ∑ d ∈ Finset.range K,
          (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) /
          ((n : ℝ) * p_ball)
        ≤ ((σ ^ 2 + C_Fre ^ 2 * Real.exp 1) * (J : ℝ) ^ K) / ((n : ℝ) * p_ball) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = ((σ ^ 2 + C_Fre ^ 2 * Real.exp 1) / p_ball) * ((J : ℝ) ^ K / (n : ℝ)) := by ring
  have hEK_mul_JK : E_K * ((J : ℝ) ^ K / (n : ℝ)) ≤
      Real.exp (8 * c₁ * (K : ℝ) +
        (8 * c₁ + 3) * (K : ℝ) * Real.log (J : ℝ) - Real.log (n : ℝ)) := by
    have hJK_exp : (J : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log (J : ℝ)) := by
      rw [← Real.rpow_natCast (J : ℝ) K, Real.rpow_def_of_pos hJ_pos, mul_comm]
    have hn_exp : ((n : ℝ)⁻¹) = Real.exp (-Real.log (n : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hn_pos]
    have hexp_le : 8 * c₁ * ((K : ℝ) - 1) +
        (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ) + (K : ℝ) * Real.log (J : ℝ) -
        Real.log (n : ℝ) ≤
        8 * c₁ * (K : ℝ) + (8 * c₁ + 3) * (K : ℝ) * Real.log (J : ℝ) - Real.log (n : ℝ) := by
      have hlogJ_nn : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg hJ_ge1
      have hc1_nn : 0 ≤ 8 * c₁ := by positivity
      have h8c1_nn : 0 ≤ 8 * c₁ + 2 := by positivity
      nlinarith
    calc
      E_K * ((J : ℝ) ^ K / (n : ℝ))
        = Real.exp (8 * c₁ * ((K : ℝ) - 1) +
            (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ)) *
            (Real.exp ((K : ℝ) * Real.log (J : ℝ)) * Real.exp (-Real.log (n : ℝ))) := by
            rw [hE_K_eq, hJK_exp, div_eq_mul_inv, hn_exp]
      _ = Real.exp (8 * c₁ * ((K : ℝ) - 1) +
            (8 * c₁ + 2) * ((K : ℝ) - 1) * Real.log (J : ℝ) +
            (K : ℝ) * Real.log (J : ℝ) - Real.log (n : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (8 * c₁ * (K : ℝ) +
            (8 * c₁ + 3) * (K : ℝ) * Real.log (J : ℝ) - Real.log (n : ℝ)) :=
            Real.exp_le_exp.mpr hexp_le
  have hterm_var : E_K * ((σ ^ 2 + ∑ d ∈ Finset.range K,
      (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) /
      ((n : ℝ) * p_ball)) ≤
      ((σ ^ 2 + C_Fre ^ 2 * Real.exp 1) / p_ball) *
        Real.exp (8 * c₁ * (K : ℝ) +
          (8 * c₁ + 3) * (K : ℝ) * Real.log (J : ℝ) - Real.log (n : ℝ)) := by
    calc
      E_K * ((σ ^ 2 + ∑ d ∈ Finset.range K,
          (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) /
          ((n : ℝ) * p_ball))
        ≤ E_K * (((σ ^ 2 + C_Fre ^ 2 * Real.exp 1) / p_ball) * ((J : ℝ) ^ K / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hvar_div hE_K_pos.le
      _ = ((σ ^ 2 + C_Fre ^ 2 * Real.exp 1) / p_ball) * (E_K * ((J : ℝ) ^ K / (n : ℝ))) := by
            ring
      _ ≤ ((σ ^ 2 + C_Fre ^ 2 * Real.exp 1) / p_ball) *
            Real.exp (8 * c₁ * (K : ℝ) +
              (8 * c₁ + 3) * (K : ℝ) * Real.log (J : ℝ) - Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hEK_mul_JK (by positivity)
  rw [upperBoundRate_def]
  have hdist : E_K * ((σ ^ 2 + ∑ d ∈ Finset.range K,
      (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) /
      ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ)) +
      δ ^ (2 * K) * C_Fre ^ 2 / ((K.factorial : ℝ) ^ 2) +
      ∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) =
      E_K * ((σ ^ 2 + ∑ d ∈ Finset.range K,
          (J : ℝ) ^ d / ((d.factorial : ℝ) ^ 2) * ‖iteratedFDeriv ℝ d g x‖ ^ 2) /
          ((n : ℝ) * P.real (X₁ ⁻¹' localBall x δ))) +
        E_K * (δ ^ (2 * K) * C_Fre ^ 2 / ((K.factorial : ℝ) ^ 2)) +
        E_K * (∑' m : ℕ, ⟪φ (J + m), condCovOp P x δ X₁ (φ (J + m))⟫_ℝ) := by
    ring
  change _ ≤ _
  linarith [hdist, hterm_var, hterm_smooth, hterm_cov]

end BridgeBounds

section MainRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]

/-- Section 4 polynomial convergence rate theorem (`main.tex`, lines 280–323; Erratum 3 repaired):
under conditions (4.1)–(4.4), repaired (4.5), (4.6), and $\kappa < 1 - (8 c_1 + 3) D_0 D_1$, with
$J(n) \asymp (\log n)^{D_0}$ and $K(n) = \lfloor D_1 \log n / \log \log n \rfloor$, the squared
pointwise estimation error satisfies $|\hat{g}(x) - g(x)|^2 = o_P(n^{-\kappa})$ uniformly over
regression functions $g$ and admissible covariate/noise distributions. -/
theorem polynomial_convergence_rate (x : H) (φ : HilbertBasis ℕ ℝ H)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c₁ c₂ p_ball σ C_Fre C_Γ1 C_Γ2 γ D₀ D₁ κ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp_ball : 0 < p_ball) (hC_Fre : 0 ≤ C_Fre)
    (hΓ1 : 0 < C_Γ1) (hγ : 0 < γ) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hcond44 : 1 < γ * D₀)
    (hcond45 : 1 < 2 * D₁ * (1 - (4 * c₁ + 1) * D₀))
    (hκ : κ < 1 - (8 * c₁ + 3) * D₀ * D₁)
    (J : ℕ → ℕ) (hJ_asymp : IsAsympLogPow J D₀)
    {ε₀ η : ℝ} (hε₀ : 0 < ε₀) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 ≤ canonicalK D₁ n ∧ 2 ≤ J n ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (normLam : EuclideanSpace ℝ (Fin (J n)) → ℝ),
        Measurable normLam →
        (∀ v, normLam v = 0 → v = 0) →
        ∀ (X : Fin n → Ω → H) (X₁ : Ω → H) (Y ε : Fin n → Ω → ℝ),
        (∀ j : Fin n, Measurable (X j)) →
        Measurable X₁ →
        (∀ j : Fin n, IdentDistrib (X j) X₁ P P) →
        (Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P) →
        HasCondRadialDensityBound P normLam x φ δ X₁ c₁ c₂ →
        (popDesignMatrix P x φ (J n) (canonicalK D₁ n) δ X₁).PosDef →
        p_ball ≤ P.real (X₁ ⁻¹' localBall x δ) →
        (Summable fun j : ℕ ↦
          Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ) →
        (∑' j : ℕ,
          Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ ≤ C_Γ2) →
        (∀ j j' : Fin n, Integrable (fun ω ↦ ε j ω * ε j' ω) P) →
        (∀ j j' : Fin n, j ≠ j' →
          P[fun ω ↦ ε j ω * ε j' ω |
            ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] =ᵐ[P] 0) →
        (∀ j : Fin n,
          P[fun ω ↦ (ε j ω) ^ 2 |
            ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] ≤ᵐ[P] fun _ ↦ σ ^ 2) →
        ∀ (g : H → ℝ),
        (∀ j : Fin n, ∀ ω, Y j ω = g (X j ω) + ε j ω) →
        (∀ (k : ℕ) (z : H), z ∈ localBall x δ → ContDiffAt ℝ k g z) →
        (∀ (k : ℕ) (y : H), y ∈ localBall x δ → ‖iteratedFDeriv ℝ k g y‖ ≤ C_Fre) →
        ∀ (hK : 1 ≤ canonicalK D₁ n),
        P.real {ω | η * (n : ℝ) ^ (-κ) <
          (localPolyEstimator x φ (J n) (canonicalK D₁ n) hK δ
            (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} < ε₀ := by
  have h1δ_pos : 0 < 1 - δ ^ 2 := by nlinarith
  have h2δ_pos : 0 < 2 - δ ^ 2 := by nlinarith
  set κδ : ℝ := (2 - δ ^ 2) / (1 - δ ^ 2)
  have hκδ_pos : 0 < κδ := div_pos h2δ_pos h1δ_pos
  set c₃ : ℝ := C_Fre * Real.exp δ
  have hc₃ : 0 ≤ c₃ := by positivity
  set A₁ : ℝ := 8 * κδ * c₂
  set A₂ : ℝ := 4 * Real.sqrt 2 * Real.sqrt (κδ * c₂) * max 1 c₃
  have hA₁_nonneg : 0 ≤ A₁ := by positivity
  set ηT : ℝ := max 1 (((A₁ + A₂) / (ε₀ / 2)) ^ 2)
  have hηT_ge1 : 1 ≤ ηT := le_max_left 1 _
  have hηT_pos : 0 < ηT := lt_of_lt_of_le zero_lt_one hηT_ge1
  have hT_prob_lt : A₁ / ηT + A₂ / Real.sqrt ηT < ε₀ := by
    have hsqr_le : Real.sqrt ηT ≤ ηT := by nlinarith [Real.sq_sqrt hηT_pos.le]
    have hA₁_div : A₁ / ηT ≤ A₁ / Real.sqrt ηT := by
      rcases eq_or_lt_of_le hA₁_nonneg with h0 | hpos
      · simp [← h0]
      · exact div_le_div_of_nonneg_left hA₁_nonneg (by positivity) hsqr_le
    have hsqr_ge_ratio : (A₁ + A₂) / (ε₀ / 2) ≤ Real.sqrt ηT := by
      have h1 : ((A₁ + A₂) / (ε₀ / 2)) ^ 2 ≤ ηT := le_max_right 1 _
      calc
        (A₁ + A₂) / (ε₀ / 2) ≤ Real.sqrt (((A₁ + A₂) / (ε₀ / 2)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm.le
        _ ≤ Real.sqrt ηT := Real.sqrt_le_sqrt h1
    have hsum_le : (A₁ + A₂) / Real.sqrt ηT ≤ ε₀ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hsqr_ge_ratio
      linarith
    have hadd_div : A₁ / Real.sqrt ηT + A₂ / Real.sqrt ηT = (A₁ + A₂) / Real.sqrt ηT :=
      (add_div A₁ A₂ (Real.sqrt ηT)).symm
    linarith
  set C_smooth : ℝ := C_Fre ^ 2
  set C_var : ℝ := (σ ^ 2 + C_Fre ^ 2 * Real.exp 1) / p_ball
  let B_det : ℕ → ℝ := fun n ↦
    C_Γ2 * Real.exp (8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
        (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) -
        C_Γ1 * (J n : ℝ) ^ γ) +
     C_smooth * Real.exp (8 * c₁ * ((canonicalK D₁ n : ℝ) - 1) +
        (8 * c₁ + 2) * ((canonicalK D₁ n : ℝ) - 1) * Real.log (J n : ℝ) +
        2 * (canonicalK D₁ n : ℝ) -
        2 * (canonicalK D₁ n : ℝ) * Real.log (canonicalK D₁ n : ℝ)) +
     C_var * Real.exp (8 * c₁ * (canonicalK D₁ n : ℝ) +
        (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) -
        Real.log (n : ℝ))
  have hB_lim : Tendsto (fun n : ℕ ↦ B_det n * (n : ℝ) ^ κ) atTop (𝓝 0) :=
    tendsto_section4_upperBoundRate_mul_rpow_zero hc₁ hD₀ hD₁ hΓ1 hγ hcond44 hcond45 hκ hJ_asymp
  have hB_ev := hB_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / ηT))
  have hcomb_ev := (eventually_ge_atTop 1).and
    ((eventually_one_le_canonicalK hD₁).and
      ((eventually_two_le_of_isAsympLogPow hD₀ hJ_asymp).and hB_ev))
  rw [eventually_atTop] at hcomb_ev
  obtain ⟨N₀, hN₀⟩ := hcomb_ev
  refine ⟨N₀, fun n hnN ↦ ?_⟩
  obtain ⟨hn1, hK1, hJ2, hBn⟩ := hN₀ n hnN
  refine ⟨hK1, hJ2, ?_⟩
  intro Ω _ P _ normLam hnorm_meas hnorm_zero X X₁ Y ε hX hX₁ hident hindep hcond hM_pd
    hball_ge hsumm htail hε_int hε_uncorr hε_var g hmodel hg_cd hg_bound hK
  have hball_pos : 0 < P.real (X₁ ⁻¹' localBall x δ) := lt_of_lt_of_le hp_ball hball_ge
  have hcov_tail := tsum_condCovOp_tail_le_exp P x φ (J n) X₁ hX₁ hΓ1 hγ hsumm htail
  have hx_mem : x ∈ localBall x δ := self_mem_localBall hδ0.le
  have hB2cond : ∑ k ∈ Finset.Ico 1 (canonicalK D₁ n),
      δ ^ (k - 1) / ((k - 1).factorial : ℝ) * ‖iteratedFDeriv ℝ k g x‖ ≤ c₃ :=
    b2cond_of_sup_norm_iteratedFDeriv_le g x hδ0.le hC_Fre (canonicalK D₁ n)
      fun k _ ↦ hg_bound k x hx_mem
  have hp_T31 := prob_sq_error_gt_le P x φ hJ2 hK hK le_rfl hn1 hδ0 hδ1
    normLam hnorm_meas hnorm_zero hc₁ hc₂ hc₃ X X₁ Y ε hX hX₁ hident hindep hcond hM_pd
    hball_pos hε_int hε_uncorr hε_var g hC_Fre hmodel
    (fun z hz ↦ hg_cd (canonicalK D₁ n) z hz)
    (fun y hy ↦ hg_bound (canonicalK D₁ n) y hy) hB2cond hηT_pos
  have hrate_le : upperBoundRate P g x φ (J n) (canonicalK D₁ n) (canonicalK D₁ n) n
      δ c₁ σ C_Fre X₁ ≤ B_det n := by
    have h0 := upperBoundRate_section4_le P g x φ (J := J n) (by omega) hK hn1 hδ0 hδ1.le
      hc₁ (σ := σ) X₁ hX₁ hball_pos (fun k _ ↦ hg_bound k x hx_mem) hΓ1 hγ hsumm htail
    have hdiv_le : (σ ^ 2 + C_Fre ^ 2 * Real.exp 1) / P.real (X₁ ⁻¹' localBall x δ) ≤ C_var :=
      div_le_div_of_nonneg_left (by positivity) hp_ball hball_ge
    have hterm_le := mul_le_mul_of_nonneg_right hdiv_le
      (Real.exp_pos (8 * c₁ * (canonicalK D₁ n : ℝ) +
        (8 * c₁ + 3) * (canonicalK D₁ n : ℝ) * Real.log (J n : ℝ) - Real.log (n : ℝ))).le
    dsimp only [B_det]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hrpow_pos : 0 < (n : ℝ) ^ κ := Real.rpow_pos_of_pos hn_pos κ
  have hη_threshold : ηT * upperBoundRate P g x φ (J n) (canonicalK D₁ n) (canonicalK D₁ n) n
      δ c₁ σ C_Fre X₁ ≤ η * (n : ℝ) ^ (-κ) := by
    have h1 : B_det n * (n : ℝ) ^ κ ≤ η / ηT := hBn.le
    have h2 : B_det n ≤ (η / ηT) * (n : ℝ) ^ (-κ) := by
      rw [Real.rpow_neg hn_pos.le]
      exact (le_mul_inv_iff₀ hrpow_pos).mpr h1
    calc
      ηT * upperBoundRate P g x φ (J n) (canonicalK D₁ n) (canonicalK D₁ n) n δ c₁ σ C_Fre X₁
        ≤ ηT * B_det n := mul_le_mul_of_nonneg_left hrate_le hηT_pos.le
      _ ≤ ηT * ((η / ηT) * (n : ℝ) ^ (-κ)) := mul_le_mul_of_nonneg_left h2 hηT_pos.le
      _ = η * (n : ℝ) ^ (-κ) := by field_simp [hηT_pos.ne']
  have hset_sub : {ω | η * (n : ℝ) ^ (-κ) <
      (localPolyEstimator x φ (J n) (canonicalK D₁ n) hK δ
        (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} ⊆
      {ω | ηT * upperBoundRate P g x φ (J n) (canonicalK D₁ n) (canonicalK D₁ n) n
          δ c₁ σ C_Fre X₁ <
        (localPolyEstimator x φ (J n) (canonicalK D₁ n) hK δ
          (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} := fun ω hω ↦
    lt_of_le_of_lt hη_threshold hω
  have hmono : P.real {ω | η * (n : ℝ) ^ (-κ) <
      (localPolyEstimator x φ (J n) (canonicalK D₁ n) hK δ
        (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} ≤
      P.real {ω | ηT * upperBoundRate P g x φ (J n) (canonicalK D₁ n) (canonicalK D₁ n) n
          δ c₁ σ C_Fre X₁ <
        (localPolyEstimator x φ (J n) (canonicalK D₁ n) hK δ
          (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} :=
    measureReal_mono hset_sub
  dsimp only [A₁, A₂, κδ] at hT_prob_lt
  linarith

/-- Big-$\mathcal{O}_P(n^{-\kappa})$ formulation of Section 4 (`main.tex`, line 322):
$|\hat{g}(x) - g(x)|^2 = \mathcal{O}_P(n^{-\kappa})$. -/
theorem polynomial_convergence_rate_isBigOP (x : H) (φ : HilbertBasis ℕ ℝ H)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {c₁ c₂ p_ball σ C_Fre C_Γ1 C_Γ2 γ D₀ D₁ κ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp_ball : 0 < p_ball) (hC_Fre : 0 ≤ C_Fre)
    (hΓ1 : 0 < C_Γ1) (hγ : 0 < γ) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hcond44 : 1 < γ * D₀)
    (hcond45 : 1 < 2 * D₁ * (1 - (4 * c₁ + 1) * D₀))
    (hκ : κ < 1 - (8 * c₁ + 3) * D₀ * D₁)
    (J : ℕ → ℕ) (hJ_asymp : IsAsympLogPow J D₀)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 ≤ canonicalK D₁ n ∧ 2 ≤ J n ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (normLam : EuclideanSpace ℝ (Fin (J n)) → ℝ),
        Measurable normLam →
        (∀ v, normLam v = 0 → v = 0) →
        ∀ (X : Fin n → Ω → H) (X₁ : Ω → H) (Y ε : Fin n → Ω → ℝ),
        (∀ j : Fin n, Measurable (X j)) →
        Measurable X₁ →
        (∀ j : Fin n, IdentDistrib (X j) X₁ P P) →
        (Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P) →
        HasCondRadialDensityBound P normLam x φ δ X₁ c₁ c₂ →
        (popDesignMatrix P x φ (J n) (canonicalK D₁ n) δ X₁).PosDef →
        p_ball ≤ P.real (X₁ ⁻¹' localBall x δ) →
        (Summable fun j : ℕ ↦
          Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ) →
        (∑' j : ℕ,
          Real.exp (C_Γ1 * ((j + 1 : ℝ) ^ γ)) * ⟪φ j, condCovOp P x δ X₁ (φ j)⟫_ℝ ≤ C_Γ2) →
        (∀ j j' : Fin n, Integrable (fun ω ↦ ε j ω * ε j' ω) P) →
        (∀ j j' : Fin n, j ≠ j' →
          P[fun ω ↦ ε j ω * ε j' ω |
            ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] =ᵐ[P] 0) →
        (∀ j : Fin n,
          P[fun ω ↦ (ε j ω) ^ 2 |
            ⨆ i : Fin n, MeasurableSpace.comap (X i) ‹MeasurableSpace H›] ≤ᵐ[P] fun _ ↦ σ ^ 2) →
        ∀ (g : H → ℝ),
        (∀ j : Fin n, ∀ ω, Y j ω = g (X j ω) + ε j ω) →
        (∀ (k : ℕ) (z : H), z ∈ localBall x δ → ContDiffAt ℝ k g z) →
        (∀ (k : ℕ) (y : H), y ∈ localBall x δ → ‖iteratedFDeriv ℝ k g y‖ ≤ C_Fre) →
        ∀ (hK : 1 ≤ canonicalK D₁ n),
        P.real {ω | η * (n : ℝ) ^ (-κ) <
          (localPolyEstimator x φ (J n) (canonicalK D₁ n) hK δ
            (fun j ↦ X j ω) (fun j ↦ Y j ω) - g x) ^ 2} < ε₀ :=
  ⟨1, zero_lt_one, polynomial_convergence_rate x φ hδ0 hδ1 hc₁ hc₂ hp_ball hC_Fre
    hΓ1 hγ hD₀ hD₁ hcond44 hcond45 hκ J hJ_asymp hε₀ zero_lt_one⟩

end MainRates

end Papers.arxiv_2504_05819
