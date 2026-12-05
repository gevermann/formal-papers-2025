module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.RoundDrift

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# One-Round Contraction Bounds for PEARL-SGD

This module proves the conditional and integrated one-round contraction inequalities closing
Theorem 2 (`theorem:stochastic-local-GDA`, `1_arxiv.tex:452-461`) with the exact `+ q / (2 τ)`
neighborhood coefficient across both `τ = 1` and `2 ≤ τ`.

## Main declarations

- `Papers.arxiv_2501_08263.pearlStoch_round_contraction_cond`: conditional one-round contraction
  inequality given `ℱ (τ * p)`.
- `Papers.arxiv_2501_08263.pearlStoch_round_contraction_integral`: integrated one-round
  contraction inequality in `L²(P)`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_08263

section RoundContraction

variable {ι Ω : Type*} {E : ι → Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [IsProbabilityMeasure P]

/-- **Sharp conditional one-round contraction** for `PEARL-SGD` closing Theorem 2 across both
`τ = 1` and `2 ≤ τ` with the exact `+ q / (2 τ)` neighborhood coefficient. -/
theorem pearlStoch_round_contraction_cond {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ} {xStar : PiLp 2 E} {μ ℓ : ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (hqsm : HasQSM G xStar μ) (hsco : HasSCO G xStar ℓ) [Nontrivial (PiLp 2 E)]
    (γ : ℕ → ℝ) {τ : ℕ} (hτ : 1 ≤ τ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hstep : γ₀ * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt (kappa μ ℓ)) ≤ 1)
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) :
    P[fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω - xStar‖ ^ 2 | ℱ (τ * p)] ≤ᵐ[P]
      fun ω ↦ (1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ) *
          ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 +
        γ₀ ^ 2 * (τ : ℝ) *
          (1 + ((τ : ℝ) - 1) *
            ((4 + Real.sqrt 3 * qParam (Lmax L) μ ℓ) * γ₀ * (τ : ℝ) * Lmax L +
              qParam (Lmax L) μ ℓ / (2 * (τ : ℝ)))) *
          totalVariance σ := by
  have hμℓ : μ ≤ ℓ := mu_le_ell_of_hasQSM_hasSCO hqsm hsco
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  have hxNext := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * (p + 1))
  have hDiff_m : StronglyMeasurable[ℱ (τ * p)]
      (fun ω ↦ pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar) :=
    hxSync.2.2.1.sub stronglyMeasurable_const
  have hDiff_lp : MemLp (fun ω ↦ pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar) 2 P :=
    hxSync.2.2.2.sub (memLp_const xStar)
  have hgrad := fun s ↦ roundGrads_adapted_condExp hsm hbv γ τ hx₀m hx₀lp p s
  have hint_x0 : Integrable
      (fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2) P :=
    hDiff_lp.integrable_norm_pow two_ne_zero
  have hint_full : Integrable (fun ω ↦
      ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω‖ ^ 2) P :=
    (hxSync.2.2.2.sub hxNext.2.2.2).integrable_norm_pow two_ne_zero
  have hint_ip_g : ∀ s : ℕ, Integrable (fun ω ↦
      ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
        roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ) P := fun s ↦
    integrable_inner_of_memLp_two hDiff_lp (hgrad s).2.1
  have hint_ip_f : ∀ s : ℕ, Integrable (fun ω ↦
      ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
        roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ) P := fun s ↦
    integrable_inner_of_memLp_two hDiff_lp (hgrad s).2.2.2.1
  have hce_ip : ∀ s : ℕ,
      P[fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ | ℱ (τ * p)] =ᵐ[P]
        P[fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ | ℱ (τ * p)] := by
    intro s
    have h0_s : P[fun ω ↦ ⟪roundStochGrad gStoch γ τ x₀ p s ω -
          roundLocalGrad G gStoch γ τ x₀ p s ω,
          pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ | ℱ (τ * p + s)] =ᵐ[P] 0 :=
      condExp_inner_sub_eq_zero (ℱ.le (τ * p + s)) (hgrad s).2.1 (hgrad s).2.2.2.1
        (hgrad s).2.2.2.2 (hgrad s).2.2.1
        (hDiff_m.mono (ℱ.mono (Nat.le_add_right (τ * p) s))) hDiff_lp
    have h0_diff : P[fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ -
          ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
            roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ | ℱ (τ * p + s)] =ᵐ[P] 0 := by
      have heq : (fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
            roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ -
            ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
              roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ) =
          fun ω ↦ ⟪roundStochGrad gStoch γ τ x₀ p s ω -
            roundLocalGrad G gStoch γ τ x₀ p s ω,
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ := by
        ext ω; rw [← inner_sub_right, real_inner_comm]
      rw [heq]; exact h0_s
    have htw := (condExp_condExp_of_le (μ := P) (m₁ := ℱ (τ * p)) (m₂ := ℱ (τ * p + s))
      (f := fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ -
          ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
            roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ)
      (ℱ.mono (Nat.le_add_right (τ * p) s)) (ℱ.le (τ * p + s))).symm
    have hsub := condExp_sub (hint_ip_g s) (hint_ip_f s) (ℱ (τ * p))
    have hc := condExp_congr_ae (m := ℱ (τ * p)) h0_diff
    filter_upwards [htw, hc, hsub] with ω h1 h2 h3
    have hsub' : P[fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ -
          ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
            roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ | ℱ (τ * p)] ω =
        P[fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ | ℱ (τ * p)] ω -
          P[fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
            roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ | ℱ (τ * p)] ω := h3
    rw [h2, condExp_zero] at h1
    simp only [Pi.zero_apply] at h1
    rw [h1] at hsub'
    exact sub_eq_zero.mp hsub'.symm
  let f_x0 : Ω → ℝ := fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2
  let f_sum : Ω → ℝ := fun ω ↦ (-2 * γ₀) * ∑ s ∈ Finset.range τ,
    ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar, roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ
  let f_full : Ω → ℝ := fun ω ↦
    ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω‖ ^ 2
  have hsum_id : (fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω - xStar‖ ^ 2) =
      fun ω ↦ (f_x0 ω + f_sum ω) + f_full ω := by
    ext ω
    dsimp [f_x0, f_sum, f_full]
    rw [pearlStoch_round_sq_dist_identity gStoch γ x₀ p hγ_const xStar ω]
    ring
  have hint_sum_g : Integrable f_sum P :=
    (integrable_finsetSum (Finset.range τ) fun s _ ↦ hint_ip_g s).const_mul _
  have hce_add1 := condExp_add_apply (P := P) (ℱ (τ * p)) (hint_x0.add hint_sum_g) hint_full
  have hce_add2 := condExp_add_apply (P := P) (ℱ (τ * p)) hint_x0 hint_sum_g
  have hce_sm := condExp_smul_apply (P := P) (ℱ (τ * p)) (-2 * γ₀)
    (fun ω ↦ ∑ s ∈ Finset.range τ,
      ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar, roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ)
  have hce_fin_g := condExp_finsetSum_apply (P := P) (ℱ (τ * p)) (Finset.range τ)
    (fun s ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
      roundStochGrad gStoch γ τ x₀ p s ω⟫_ℝ)
    (fun s _ ↦ hint_ip_g s)
  have hce_x0 : P[f_x0 | ℱ (τ * p)] = f_x0 :=
    condExp_norm_sq_of_stronglyMeasurable (ℱ.le (τ * p)) hDiff_m hDiff_lp
  have heq0 : (fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)) =
      roundLocalGrad G gStoch γ τ x₀ p 0 := by
    funext ω; exact (roundLocalGrad_zero G gStoch γ τ x₀ p ω).symm
  have hg0_sm : StronglyMeasurable[ℱ (τ * p)]
      (fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)) := by
    rw [heq0]; exact (hgrad 0).2.2.1
  have hg0_lp : MemLp (fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)) 2 P := by
    rw [heq0]; exact (hgrad 0).2.2.2.1
  have h0_eq : (fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
        roundLocalGrad G gStoch γ τ x₀ p 0 ω⟫_ℝ) =
      fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ := by
    ext ω; rw [roundLocalGrad_zero, real_inner_comm]
  have h0_sm : StronglyMeasurable[ℱ (τ * p)] (fun ω ↦
      ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ) := hg0_sm.inner hDiff_m
  have h0_int : Integrable (fun ω ↦
      ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ) P := by
    rw [← h0_eq]; exact hint_ip_f 0
  have hce_f0 : P[fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
        roundLocalGrad G gStoch γ τ x₀ p 0 ω⟫_ℝ | ℱ (τ * p)] =
      fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ := by
    rw [h0_eq]
    exact condExp_of_stronglyMeasurable (ℱ.le (τ * p)) h0_sm h0_int
  have hae_ip : ∀ᵐ ω ∂P, ∀ s ∈ Finset.range τ,
      P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω =
        P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun s _ ↦ hce_ip s
  rcases Nat.eq_or_lt_of_le hτ with rfl | hτ2
  · have hfull_eq : f_full = fun ω ↦ γ₀ ^ 2 * ‖roundStochGrad gStoch γ 1 x₀ p 0 ω‖ ^ 2 := by
      ext ω
      dsimp [f_full]
      have hsub := pearlStoch_round_sub_full_eq_smul_sum gStoch γ x₀ p hγ_const ω
      simp only [Finset.range_one, Finset.sum_singleton] at hsub
      rw [hsub, norm_smul, Real.norm_of_nonneg hγ₀.le, mul_pow]
    have hce_full_sm := condExp_smul_apply (P := P) (ℱ (1 * p)) (γ₀ ^ 2)
      (fun ω ↦ ‖roundStochGrad gStoch γ 1 x₀ p 0 ω‖ ^ 2)
    have hgrad_var := roundStochGrad_zero_norm_sq_condExp_le hsm hbv γ 1 hx₀m hx₀lp p
    filter_upwards [hce_add1, hce_add2, hce_sm, hce_fin_g, hae_ip, hce_full_sm, hgrad_var] with
      ω ha1 ha2 hsm_w hfg haip hfsm hv
    rw [hsum_id]
    have ha1' : P[fun ω ↦ (f_x0 ω + f_sum ω) + f_full ω | ℱ (1 * p)] ω =
        P[fun ω ↦ f_x0 ω + f_sum ω | ℱ (1 * p)] ω + P[f_full | ℱ (1 * p)] ω := ha1
    have ha2' : P[fun ω ↦ f_x0 ω + f_sum ω | ℱ (1 * p)] ω =
        P[f_x0 | ℱ (1 * p)] ω + P[f_sum | ℱ (1 * p)] ω := ha2
    have hfull_le : P[f_full | ℱ (1 * p)] ω ≤
        γ₀ ^ 2 * ‖jointGrad G (pearlStoch gStoch γ 1 x₀ (1 * p) ω)‖ ^ 2 +
          γ₀ ^ 2 * totalVariance σ := by
      rw [hfull_eq, hfsm]
      have h1 := mul_le_mul_of_nonneg_left hv (sq_nonneg γ₀)
      linarith
    have hsum_0 : ∑ s ∈ Finset.range 1,
        P[fun ω' ↦ ⟪pearlStoch gStoch γ 1 x₀ (1 * p) ω' - xStar,
          roundStochGrad gStoch γ 1 x₀ p s ω'⟫_ℝ | ℱ (1 * p)] ω =
        ⟪jointGrad G (pearlStoch gStoch γ 1 x₀ (1 * p) ω),
          pearlStoch gStoch γ 1 x₀ (1 * p) ω - xStar⟫_ℝ := by
      rw [Finset.sum_range_one, haip 0 (Finset.mem_range.mpr zero_lt_one), hce_f0]
    change _ ≤ _
    rw [ha1', ha2', hce_x0, hsm_w, hfg, hsum_0]
    have hraw : f_x0 ω + (-2 * γ₀) *
          ⟪jointGrad G (pearlStoch gStoch γ 1 x₀ (1 * p) ω),
            pearlStoch gStoch γ 1 x₀ (1 * p) ω - xStar⟫_ℝ +
          P[f_full | ℱ (1 * p)] ω ≤
        ‖pearlStoch gStoch γ 1 x₀ (1 * p) ω - xStar‖ ^ 2 -
          2 * γ₀ * (1 : ℕ) *
            ⟪jointGrad G (pearlStoch gStoch γ 1 x₀ (1 * p) ω),
              pearlStoch gStoch γ 1 x₀ (1 * p) ω - xStar⟫_ℝ +
          γ₀ ^ 2 * (1 : ℕ) ^ 2 * ‖jointGrad G (pearlStoch gStoch γ 1 x₀ (1 * p) ω)‖ ^ 2 +
          γ₀ ^ 2 * (1 : ℕ) *
            (1 + 2 * ((1 : ℕ) - 1) * ((1 : ℕ) + 1) * γ₀ * Lmax L) *
            totalVariance σ +
          γ₀ * Lmax L * ‖pearlStoch gStoch γ 1 x₀ (1 * p) ω - xStar‖ *
            driftSum 1 γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ 1 x₀ (1 * p) ω)‖
              (Real.sqrt (totalVariance σ)) := by
      simp only [Nat.cast_one, one_pow, sub_self, zero_mul, mul_zero, add_zero, mul_one,
        driftSum_def, Finset.Ico_self, Finset.sum_empty]
      dsimp [f_x0] at *
      linarith
    have hbound := sharp_drift_real_bound hτ (L_max := Lmax L)
      (D := ‖pearlStoch gStoch γ 1 x₀ (1 * p) ω - xStar‖)
      (P_ip := ⟪jointGrad G (pearlStoch gStoch γ 1 x₀ (1 * p) ω),
        pearlStoch gStoch γ 1 x₀ (1 * p) ω - xStar⟫_ℝ)
      (G := ‖jointGrad G (pearlStoch gStoch γ 1 x₀ (1 * p) ω)‖)
      (σ := Real.sqrt (totalVariance σ))
      hγ₀ (lmax_nonneg L) hqsm.pos hμℓ (norm_nonneg _) (norm_nonneg _)
      (hqsm.inner_ge _) (hsco.norm_sq_le _) hstep
    rw [Real.sq_sqrt (totalVariance_nonneg σ)] at hbound
    exact hraw.trans hbound
  · have hkappa1 : 1 ≤ kappa μ ℓ := one_le_kappa hqsm.pos hμℓ
    have hsqrt_k1 : 1 ≤ Real.sqrt (kappa μ ℓ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hkappa1
    have hτ1 : (1 : ℝ) ≤ (τ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ2
      linarith
    have hγLτ : γ₀ * Lmax L * ((τ : ℝ) - 1) ≤ 1 := by
      have hlt : 0 ≤ γ₀ * (ℓ * (τ : ℝ)) := mul_nonneg hγ₀.le
        (mul_nonneg hsco.pos.le (Nat.cast_nonneg τ))
      have h1 : 2 * ((τ : ℝ) - 1) * (γ₀ * Lmax L) ≤
          2 * ((τ : ℝ) - 1) * γ₀ * Lmax L * Real.sqrt (kappa μ ℓ) := by
        have hnn : 0 ≤ 2 * ((τ : ℝ) - 1) * γ₀ * Lmax L := by
          have hτsub : 0 ≤ (τ : ℝ) - 1 := by linarith
          have hLnn : 0 ≤ Lmax L := lmax_nonneg L
          positivity
        simpa [mul_assoc] using le_mul_of_one_le_right hnn hsqrt_k1
      have h2 : γ₀ * (2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt (kappa μ ℓ)) ≤ 1 := by linarith
      nlinarith
    have hγL1 : γ₀ * Lmax L ≤ 1 := by
      have hnn : 0 ≤ γ₀ * Lmax L := mul_nonneg hγ₀.le (lmax_nonneg L)
      nlinarith
    have hdiff_full : P[f_full | ℱ (τ * p)] ≤ᵐ[P]
        fun ω ↦ γ₀ ^ 2 * (τ : ℝ) ^ 2 * ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖ ^ 2 +
          γ₀ ^ 2 * (τ : ℝ) * (1 + 2 * ((τ : ℝ) - 1) * ((τ : ℝ) + 1) * γ₀ * Lmax L) *
            totalVariance σ := by
      have h := pearlStoch_round_diff_sq_le hcvx hsm hbv γ hx₀m hx₀lp p hγ₀ hγL1 hγLτ
        hγ_const le_rfl
      simpa only [f_full, mul_add, mul_one] using h
    have hcross_eq : ∀ s ∈ Finset.Ico 1 τ,
        P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
            roundLocalGrad G gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] =ᵐ[P]
          fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
              pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ -
            ⟪P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
                roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω,
              pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ := by
      intro s _
      let Δ : Ω → PiLp 2 E := fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
        roundLocalGrad G gStoch γ τ x₀ p s ω
      have hΔ_lp : MemLp Δ 2 P := hg0_lp.sub (hgrad s).2.2.2.1
      have hint_Δ : Integrable (fun ω ↦ ⟪Δ ω, pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ) P :=
        integrable_inner_of_memLp_two hΔ_lp hDiff_lp
      have hbil : P[fun ω ↦ ⟪Δ ω, pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ | ℱ (τ * p)] =ᵐ[P]
          fun ω ↦ ⟪P[Δ | ℱ (τ * p)] ω, pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ :=
        condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hDiff_m hint_Δ
          (memLp_one_iff_integrable.mp (hΔ_lp.mono_exponent one_le_two))
      have hsub_eq : (fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
            roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ) =
          fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
              pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ -
            ⟪Δ ω, pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ := by
        ext ω
        dsimp [Δ]
        rw [inner_sub_left (jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)), sub_sub_cancel,
          real_inner_comm]
      have hsub_ce := condExp_sub h0_int hint_Δ (ℱ (τ * p))
      have h0_ce : P[fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ | ℱ (τ * p)] =
          fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ :=
        condExp_of_stronglyMeasurable (ℱ.le (τ * p)) h0_sm h0_int
      filter_upwards [hsub_ce, hbil] with ω hsc hbi
      have hsc' : P[fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ -
            ⟪Δ ω, pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ | ℱ (τ * p)] ω =
          P[fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
              pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ | ℱ (τ * p)] ω -
            P[fun ω ↦ ⟪Δ ω, pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ | ℱ (τ * p)] ω := hsc
      rw [hsub_eq, hsc', h0_ce, hbi]
    have hae_cross := (ae_ball_iff (Finset.countable_toSet _)).mpr hcross_eq
    have hdrift := pearlStoch_round_cocoercive_cross_le hcvx hsm hbv γ hx₀m hx₀lp p hγ₀ hγL1 hγLτ
      hγ_const
    filter_upwards [hce_add1, hce_add2, hce_sm, hce_fin_g, hae_ip, hae_cross, hdiff_full, hdrift]
      with ω ha1 ha2 hsm_w hfg haip hac hfd hdr
    rw [hsum_id]
    have ha1' : P[fun ω ↦ (f_x0 ω + f_sum ω) + f_full ω | ℱ (τ * p)] ω =
        P[fun ω ↦ f_x0 ω + f_sum ω | ℱ (τ * p)] ω + P[f_full | ℱ (τ * p)] ω := ha1
    have ha2' : P[fun ω ↦ f_x0 ω + f_sum ω | ℱ (τ * p)] ω =
        P[f_x0 | ℱ (τ * p)] ω + P[f_sum | ℱ (τ * p)] ω := ha2
    change _ ≤ _
    rw [ha1', ha2', hce_x0, hsm_w, hfg]
    have hsplit_r : Finset.range τ = insert 0 (Finset.Ico 1 τ) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0mem : (0 : ℕ) ∉ Finset.Ico 1 τ := by simp
    have hcongr : ∑ s ∈ Finset.range τ,
        P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω =
        ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
          ∑ s ∈ Finset.Ico 1 τ,
            (⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
                pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ -
              ⟪P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
                  roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω,
                pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ) := by
      rw [Finset.sum_congr rfl haip, hsplit_r, Finset.sum_insert h0mem, hce_f0]
      congr 1
      exact Finset.sum_congr rfl hac
    have hcard : ((Finset.Ico 1 τ).card : ℝ) = (τ : ℝ) - 1 := by
      rw [Nat.card_Ico, Nat.cast_sub hτ, Nat.cast_one]
    have hneg_ip : (-2 * γ₀) * ∑ s ∈ Finset.range τ,
          P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
            roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω ≤
        -2 * γ₀ * (τ : ℝ) * ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
          γ₀ * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ *
            (Lmax L * driftSum τ γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
              (Real.sqrt (totalVariance σ))) := by
      rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      have hcs : ∑ s ∈ Finset.Ico 1 τ,
            ⟪P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
                roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω,
              pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ ≤
          ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ *
            ∑ s ∈ Finset.Ico 1 τ,
              ‖P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
                  roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        exact (real_inner_le_norm _ _).trans_eq (mul_comm _ _)
      have h2_le : 2 * ∑ s ∈ Finset.Ico 1 τ,
            ⟪P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
                roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω,
              pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ ≤
          ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ *
            (Lmax L * driftSum τ γ₀ (Lmax L) ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
              (Real.sqrt (totalVariance σ))) := by
        calc
          2 * ∑ s ∈ Finset.Ico 1 τ,
              ⟪P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
                  roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω,
                pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ
              ≤ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ *
                  (2 * ∑ s ∈ Finset.Ico 1 τ,
                    ‖P[fun ω' ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω') -
                        roundLocalGrad G gStoch γ τ x₀ p s ω' | ℱ (τ * p)] ω‖) := by
                nlinarith
          _ ≤ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ *
                  (Lmax L * driftSum τ γ₀ (Lmax L)
                    ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖
                    (Real.sqrt (totalVariance σ))) :=
                mul_le_mul_of_nonneg_left hdr (norm_nonneg _)
      nlinarith
    have hbound := sharp_drift_real_bound hτ (L_max := Lmax L)
      (D := ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖)
      (P_ip := ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ)
      (G := ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)‖)
      (σ := Real.sqrt (totalVariance σ))
      hγ₀ (lmax_nonneg L) hqsm.pos hμℓ (norm_nonneg _) (norm_nonneg _)
      (hqsm.inner_ge _) (hsco.norm_sq_le _) hstep
    rw [Real.sq_sqrt (totalVariance_nonneg σ)] at hbound
    dsimp [f_x0] at *
    linarith

/-- Integrated (total-expectation) one-round contraction inequality for `PEARL-SGD` on round `p`
with constant round step-size `γ₀`. -/
theorem pearlStoch_round_contraction_integral {ℱ : MeasureTheory.Filtration ℕ m₀}
    {G : MpFLGame ι E} {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    {xStar : PiLp 2 E} {μ ℓ : ℝ}
    (hcvx : HasCVX G) (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (hqsm : HasQSM G xStar μ) (hsco : HasSCO G xStar ℓ) [Nontrivial (PiLp 2 E)]
    (γ : ℕ → ℝ) {τ : ℕ} (hτ : 1 ≤ τ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p : ℕ) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hstep : γ₀ * (ℓ * (τ : ℝ) + 2 * ((τ : ℝ) - 1) * Lmax L * Real.sqrt (kappa μ ℓ)) ≤ 1)
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) :
    ∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω - xStar‖ ^ 2 ∂P ≤
      (1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ) *
          (∫ ω, ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 ∂P) +
        γ₀ ^ 2 * (τ : ℝ) *
          (1 + ((τ : ℝ) - 1) *
            ((4 + Real.sqrt 3 * qParam (Lmax L) μ ℓ) * γ₀ * (τ : ℝ) * Lmax L +
              qParam (Lmax L) μ ℓ / (2 * (τ : ℝ)))) *
          totalVariance σ := by
  have hxSync := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * p)
  have hxNext := pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp (τ * (p + 1))
  have hint_sync : Integrable (fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2) P :=
    (hxSync.2.2.2.sub (memLp_const xStar)).integrable_norm_pow two_ne_zero
  let c₁ : ℝ := 1 - γ₀ * (τ : ℝ) * μ * zeta τ γ₀ (Lmax L) μ ℓ
  let c₂ : ℝ := γ₀ ^ 2 * (τ : ℝ) *
    (1 + ((τ : ℝ) - 1) *
      ((4 + Real.sqrt 3 * qParam (Lmax L) μ ℓ) * γ₀ * (τ : ℝ) * Lmax L +
        qParam (Lmax L) μ ℓ / (2 * (τ : ℝ)))) *
    totalVariance σ
  have hint_rhs : Integrable (fun ω ↦ c₁ * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 + c₂)
      P :=
    (hint_sync.const_mul c₁).add (integrable_const c₂)
  have hcond := pearlStoch_round_contraction_cond hcvx hsm hbv hqsm hsco γ hτ hx₀m hx₀lp p hγ₀
    hstep hγ_const
  have hint_mono := integral_mono_ae integrable_condExp hint_rhs hcond
  have htower := integral_condExp (μ := P) (m := ℱ (τ * p)) (ℱ.le (τ * p))
    (f := fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω - xStar‖ ^ 2)
  rw [htower, integral_add (hint_sync.const_mul c₁) (integrable_const c₂),
    integral_const_mul, integral_const] at hint_mono
  dsimp [c₁, c₂] at hint_mono
  simpa [smul_eq_mul, Measure.real_def] using hint_mono

end RoundContraction

end Papers.arxiv_2501_08263

end
