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

public import Papers.arxiv_2501_08263.LocalBounds

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Basic One-Round Bound for PEARL-SGD (Lemma 1)

This module formalizes Lemma 1 (`lemma:proof-outline-basic-bound`,
`1_arxiv.tex:529-539, 849-902`), controlling the conditional one-round squared distance to an
equilibrium under `(SM)` and `(BV)` for arbitrary Young parameter `α > 0`.

## Main declarations

- `Papers.arxiv_2501_08263.pearlStoch_round_basic_bound`: Lemma 1
  (`lemma:proof-outline-basic-bound`, `1_arxiv.tex:529`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_08263

section RoundBasicBound

variable {ι Ω : Type*} {E : ι → Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [IsProbabilityMeasure P]

/-- **Lemma 1** (`lemma:proof-outline-basic-bound`, `1_arxiv.tex:529-539`):
under `(SM)` and `(BV)`, for any round `p`, `1 ≤ τ`, constant step-size `γ₀ > 0` on round `p`,
any `α > 0`, and any `xStar : PiLp 2 E`:
`𝔼[‖x_{τ(p+1)} - x⋆‖² | ℱ_{τp}] ≤ (1 + (τ-1)αγ₀) ‖x_{τp} - x⋆‖² - 2γ₀τ ⟪F(x_{τp}), x_{τp} - x⋆⟫`
`+ (γ₀ L_max² / α) ∑_{t=1}^{τ-1} 𝔼[‖x_{τp} - x_{τp+t}‖² | ℱ_{τp}]`
`+ 𝔼[‖x_{τp} - x_{τ(p+1)}‖² | ℱ_{τp}]`. -/
theorem pearlStoch_round_basic_bound {ℱ : MeasureTheory.Filtration ℕ m₀} {G : MpFLGame ι E}
    {gStoch : ∀ i : ι, ℕ → Ω → PiLp 2 E → E i} {L σ : ι → ℝ}
    (hsm : HasSM G L) (hbv : HasStochBV P ℱ G gStoch σ)
    (γ : ℕ → ℝ) {τ : ℕ} (hτ : 1 ≤ τ) {x₀ : Ω → PiLp 2 E}
    (hx₀m : StronglyMeasurable[ℱ 0] x₀) (hx₀lp : MemLp x₀ 2 P)
    (p : ℕ) {γ₀ α : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α)
    (hγ_const : ∀ s < τ, γ (τ * p + s) = γ₀) (xStar : PiLp 2 E) :
    P[fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω - xStar‖ ^ 2 | ℱ (τ * p)] ≤ᵐ[P]
      fun ω ↦ (1 + ((τ : ℝ) - 1) * α * γ₀) * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 -
        2 * γ₀ * (τ : ℝ) *
          ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
        (γ₀ * (Lmax L) ^ 2 / α) * ∑ t ∈ Finset.Ico 1 τ,
          P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
            pearlStoch gStoch γ τ x₀ (τ * p + t) ω'‖ ^ 2 | ℱ (τ * p)] ω +
        P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
          pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω'‖ ^ 2 | ℱ (τ * p)] ω := by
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
  have hint_step_sq : ∀ t : ℕ, Integrable (fun ω ↦
      ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + t) ω‖ ^ 2) P :=
    fun t ↦
      ((hxSync.2.2.2.sub
        (pearlStoch_stronglyMeasurable_memLp hbv γ τ hx₀m hx₀lp
          (τ * p + t)).2.2.2).integrable_norm_pow two_ne_zero)
  have hint_full : Integrable (fun ω ↦
      ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * (p + 1)) ω‖ ^ 2) P := by
    simpa [mul_add, mul_one] using hint_step_sq τ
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
        ext ω
        rw [← inner_sub_right, real_inner_comm]
      rw [heq]
      exact h0_s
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
  have hyoung : ∀ s : ℕ, ∀ ω : Ω,
      -⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ ≤
        -⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
          pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
          (α / 2) * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 +
          ((Lmax L) ^ 2 / (2 * α)) *
            ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω‖ ^ 2 := by
    intro s ω
    have hlip_norm : ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
        roundLocalGrad G gStoch γ τ x₀ p s ω‖ ≤
        Lmax L *
          ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω‖ := by
      have hsq : ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
          roundLocalGrad G gStoch γ τ x₀ p s ω‖ ^ 2 ≤
          (Lmax L *
            ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 E, mul_pow, PiLp.norm_sq_eq_of_L2 E, Finset.mul_sum]
        simp only [WithLp.ofLp_sub, Pi.sub_apply]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hl := hsm.lipschitz i (pearlStoch gStoch γ τ x₀ (τ * p) ω)
          ((pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i)
          ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i)
        rw [updatePlayer_eq_self] at hl
        have hl' : ‖G.grad i (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
            G.grad i (updatePlayer (pearlStoch gStoch γ τ x₀ (τ * p) ω) i
              ((pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i))‖ ≤
            Lmax L * ‖(pearlStoch gStoch γ τ x₀ (τ * p) ω).ofLp i -
              (pearlStoch gStoch γ τ x₀ (τ * p + s) ω).ofLp i‖ :=
          hl.trans (mul_le_mul_of_nonneg_right (le_lmax L i) (norm_nonneg _))
        have hsq_i := (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (lmax_nonneg L) (norm_nonneg _))).mpr hl'
        exact hsq_i.trans_eq (by ring)
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (lmax_nonneg L) (norm_nonneg _))).mp hsq
    have hsplit : -⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ =
        -⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
          ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
            jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
              roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ := by
      have h1 : ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
            jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
              roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ =
          ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
              pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ -
            ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
              roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ := by
        rw [inner_sub_right, real_inner_comm (jointGrad G _)]
      linarith
    have hy : ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
            roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ ≤
        (α / 2) * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 +
          ((Lmax L) ^ 2 / (2 * α)) *
            ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω‖ ^ 2 := by
      set a := ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖
      set b := ‖jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
        roundLocalGrad G gStoch γ τ x₀ p s ω‖
      set c := Lmax L *
        ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω‖
      have hab : ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω) -
            roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ ≤ a * b := real_inner_le_norm _ _
      have hac : a * b ≤ a * c := mul_le_mul_of_nonneg_left hlip_norm (norm_nonneg _)
      have hsq_ab : 0 ≤ (Real.sqrt α * a - c / Real.sqrt α) ^ 2 := sq_nonneg _
      have hsq_eq : (Real.sqrt α * a - c / Real.sqrt α) ^ 2 =
          α * a ^ 2 - 2 * (a * c) + c ^ 2 / α := by
        have hs2 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
        have hsne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
        field_simp [hα.ne', hsne]
        rw [hs2]
        ring
      have hc2 : c ^ 2 / (2 * α) = ((Lmax L) ^ 2 / (2 * α)) *
          ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω‖ ^ 2 := by
        dsimp [c]; ring
      have hdiv2 : (α / 2) * a ^ 2 + c ^ 2 / (2 * α) = (α * a ^ 2 + c ^ 2 / α) / 2 := by ring
      linarith [hab, hac, hsq_ab, hsq_eq, hc2, hdiv2]
    linarith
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
    ext ω i; simp
  have h0_sm : StronglyMeasurable[ℱ (τ * p)] (fun ω ↦
      ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ) := by
    have hloc0 : StronglyMeasurable[ℱ (τ * p)]
        (fun ω ↦ jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω)) := by
      rw [heq0]
      exact (hgrad 0).2.2.1
    exact hloc0.inner hDiff_m
  have h0_eq : (fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
        roundLocalGrad G gStoch γ τ x₀ p 0 ω⟫_ℝ) =
      fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ := by
    ext ω
    rw [roundLocalGrad_zero, real_inner_comm]
  have h0_int : Integrable (fun ω ↦
      ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ) P := by
    rw [← h0_eq]
    exact hint_ip_f 0
  have hce_f0 : P[fun ω ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
        roundLocalGrad G gStoch γ τ x₀ p 0 ω⟫_ℝ | ℱ (τ * p)] =
      fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ := by
    rw [h0_eq]
    exact condExp_of_stronglyMeasurable (ℱ.le (τ * p)) h0_sm h0_int
  have hce_pos0 : P[fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ | ℱ (τ * p)] =
      fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ :=
    condExp_of_stronglyMeasurable (ℱ.le (τ * p)) h0_sm h0_int
  have hint_neg0 : Integrable (fun ω ↦
      -⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ) P :=
    h0_int.neg
  have hce_fs_le : ∀ s ∈ Finset.Ico 1 τ,
      P[fun ω ↦ -⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ | ℱ (τ * p)] ≤ᵐ[P]
        fun ω ↦ -⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
          (α / 2) * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 +
          ((Lmax L) ^ 2 / (2 * α)) *
            P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
              pearlStoch gStoch γ τ x₀ (τ * p + s) ω'‖ ^ 2 | ℱ (τ * p)] ω := by
    intro s _
    let r0 : Ω → ℝ := fun ω ↦ -⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
      pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ
    let r1 : Ω → ℝ := fun ω ↦ (α / 2) * f_x0 ω
    let r2 : Ω → ℝ := fun ω ↦ ((Lmax L) ^ 2 / (2 * α)) *
      ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω‖ ^ 2
    have hmono := condExp_mono (m := ℱ (τ * p)) (hint_ip_f s).neg
      ((hint_neg0.add (hint_x0.const_mul (α / 2))).add ((hint_step_sq s).const_mul _))
      (ae_of_all P fun ω ↦ hyoung s ω)
    have hce_rhs1 := condExp_add_apply (P := P) (ℱ (τ * p))
      (hint_neg0.add (hint_x0.const_mul (α / 2)))
      ((hint_step_sq s).const_mul ((Lmax L) ^ 2 / (2 * α)))
    have hce_rhs2 := condExp_add_apply (P := P) (ℱ (τ * p))
      hint_neg0 (hint_x0.const_mul (α / 2))
    have hce_sm1 := condExp_smul_apply (P := P) (ℱ (τ * p)) (α / 2) f_x0
    have hce_sm2 := condExp_smul_apply (P := P) (ℱ (τ * p)) ((Lmax L) ^ 2 / (2 * α))
      (fun ω ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - pearlStoch gStoch γ τ x₀ (τ * p + s) ω‖ ^ 2)
    have hce_neg0 := condExp_neg (m := ℱ (τ * p)) (μ := P) (fun ω ↦
      ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
        pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ)
    filter_upwards [hmono, hce_rhs1, hce_rhs2, hce_sm1, hce_sm2, hce_neg0] with
      ω hm hr1 hr2 hs1 hs2 hn0
    have hr1' : P[fun ω ↦ (r0 ω + r1 ω) + r2 ω | ℱ (τ * p)] ω =
        P[fun ω ↦ r0 ω + r1 ω | ℱ (τ * p)] ω + P[r2 | ℱ (τ * p)] ω := hr1
    have hr2' : P[fun ω ↦ r0 ω + r1 ω | ℱ (τ * p)] ω =
        P[r0 | ℱ (τ * p)] ω + P[r1 | ℱ (τ * p)] ω := hr2
    have hm' : P[fun ω ↦ -⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ | ℱ (τ * p)] ω ≤
        P[fun ω ↦ (r0 ω + r1 ω) + r2 ω | ℱ (τ * p)] ω := hm
    have hn0' : P[r0 | ℱ (τ * p)] ω =
        -P[fun ω ↦ ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
          pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ | ℱ (τ * p)] ω := hn0
    rw [hr1', hr2', hn0', hce_pos0, hs1, hs2, hce_x0] at hm'
    exact hm'
  have hae_ip : ∀ᵐ ω ∂P, ∀ s ∈ Finset.range τ,
      P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω =
        P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun s _ ↦ hce_ip s
  have hae_fs : ∀ᵐ ω ∂P, ∀ s ∈ Finset.Ico 1 τ,
      P[fun ω' ↦ -⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω ≤
        -⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
          (α / 2) * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 +
          ((Lmax L) ^ 2 / (2 * α)) *
            P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
              pearlStoch gStoch γ τ x₀ (τ * p + s) ω'‖ ^ 2 | ℱ (τ * p)] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hce_fs_le
  have hneg_all : ∀ s : ℕ,
      P[fun ω ↦ -⟪pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω⟫_ℝ | ℱ (τ * p)] =ᵐ[P]
        fun ω ↦ -P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω :=
    fun s ↦ condExp_neg _ _
  have hae_neg : ∀ᵐ ω ∂P, ∀ s ∈ Finset.range τ,
      P[fun ω' ↦ -⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω =
        -P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundLocalGrad G gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun s _ ↦ hneg_all s
  filter_upwards [hce_add1, hce_add2, hce_sm, hce_fin_g, hae_ip, hae_fs, hae_neg] with
    ω ha1 ha2 hsm hfg haip_eq hfs hneg
  rw [hsum_id]
  have ha1' : P[fun ω ↦ (f_x0 ω + f_sum ω) + f_full ω | ℱ (τ * p)] ω =
      P[fun ω ↦ f_x0 ω + f_sum ω | ℱ (τ * p)] ω + P[f_full | ℱ (τ * p)] ω := ha1
  have ha2' : P[fun ω ↦ f_x0 ω + f_sum ω | ℱ (τ * p)] ω =
      P[f_x0 | ℱ (τ * p)] ω + P[f_sum | ℱ (τ * p)] ω := ha2
  change _ ≤ _
  rw [ha1', ha2', hce_x0, hsm, hfg]
  have hsum_neg : -(∑ s ∈ Finset.range τ,
      P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
        roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω) =
      -P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundLocalGrad G gStoch γ τ x₀ p 0 ω'⟫_ℝ | ℱ (τ * p)] ω +
        ∑ s ∈ Finset.Ico 1 τ,
          P[fun ω' ↦ -⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
            roundLocalGrad G gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω := by
    have hsplit : Finset.range τ = insert 0 (Finset.Ico 1 τ) := by
      ext s
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0mem : (0 : ℕ) ∉ Finset.Ico 1 τ := by simp
    have hcongr : ∑ s ∈ Finset.range τ,
        P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω =
        ∑ s ∈ Finset.range τ,
          P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
            roundLocalGrad G gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω :=
      Finset.sum_congr rfl haip_eq
    rw [hcongr, hsplit, Finset.sum_insert h0mem, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_r : s ∈ Finset.range τ := Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
    exact (hneg s hs_r).symm
  have hsum_le : -(∑ s ∈ Finset.range τ,
      P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
        roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω) ≤
      -((τ : ℝ)) * ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
          pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
        ((τ : ℝ) - 1) * (α / 2) * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 +
        ((Lmax L) ^ 2 / (2 * α)) * ∑ t ∈ Finset.Ico 1 τ,
          P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
            pearlStoch gStoch γ τ x₀ (τ * p + t) ω'‖ ^ 2 | ℱ (τ * p)] ω := by
    have hcard : ((Finset.Ico 1 τ).card : ℝ) = (τ : ℝ) - 1 := by
      rw [Nat.card_Ico, Nat.cast_sub hτ, Nat.cast_one]
    calc
      -(∑ s ∈ Finset.range τ,
          P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
            roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω)
          = -⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
              pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
            ∑ s ∈ Finset.Ico 1 τ,
              P[fun ω' ↦ -⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
                roundLocalGrad G gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω := by
            rw [hsum_neg, hce_f0]
      _ ≤ -⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
              pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
            ∑ s ∈ Finset.Ico 1 τ,
              (-⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
                  pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
                (α / 2) * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 +
                ((Lmax L) ^ 2 / (2 * α)) *
                  P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
                    pearlStoch gStoch γ τ x₀ (τ * p + s) ω'‖ ^ 2 | ℱ (τ * p)] ω) :=
            add_le_add le_rfl (Finset.sum_le_sum hfs)
      _ = -((τ : ℝ)) * ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
              pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
            ((τ : ℝ) - 1) * (α / 2) * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 +
            ((Lmax L) ^ 2 / (2 * α)) * ∑ t ∈ Finset.Ico 1 τ,
              P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
                pearlStoch gStoch γ τ x₀ (τ * p + t) ω'‖ ^ 2 | ℱ (τ * p)] ω := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
              hcard]
            ring
  have hmul_le : (-2 * γ₀) * ∑ s ∈ Finset.range τ,
        P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
          roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω ≤
      ((τ : ℝ) - 1) * α * γ₀ * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 -
        2 * γ₀ * (τ : ℝ) *
          ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
            pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
        (γ₀ * (Lmax L) ^ 2 / α) * ∑ t ∈ Finset.Ico 1 τ,
          P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
            pearlStoch gStoch γ τ x₀ (τ * p + t) ω'‖ ^ 2 | ℱ (τ * p)] ω := by
    have h2g : 0 ≤ 2 * γ₀ := by positivity
    calc
      (-2 * γ₀) * ∑ s ∈ Finset.range τ,
          P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
            roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω
          = (2 * γ₀) * -(∑ s ∈ Finset.range τ,
              P[fun ω' ↦ ⟪pearlStoch gStoch γ τ x₀ (τ * p) ω' - xStar,
                roundStochGrad gStoch γ τ x₀ p s ω'⟫_ℝ | ℱ (τ * p)] ω) := by ring
      _ ≤ (2 * γ₀) *
            (-((τ : ℝ)) * ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
                pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
              ((τ : ℝ) - 1) * (α / 2) * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 +
              ((Lmax L) ^ 2 / (2 * α)) * ∑ t ∈ Finset.Ico 1 τ,
                P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
                  pearlStoch gStoch γ τ x₀ (τ * p + t) ω'‖ ^ 2 | ℱ (τ * p)] ω) :=
            mul_le_mul_of_nonneg_left hsum_le h2g
      _ = ((τ : ℝ) - 1) * α * γ₀ * ‖pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar‖ ^ 2 -
            2 * γ₀ * (τ : ℝ) *
              ⟪jointGrad G (pearlStoch gStoch γ τ x₀ (τ * p) ω),
                pearlStoch gStoch γ τ x₀ (τ * p) ω - xStar⟫_ℝ +
            (γ₀ * (Lmax L) ^ 2 / α) * ∑ t ∈ Finset.Ico 1 τ,
              P[fun ω' ↦ ‖pearlStoch gStoch γ τ x₀ (τ * p) ω' -
                pearlStoch gStoch γ τ x₀ (τ * p + t) ω'‖ ^ 2 | ℱ (τ * p)] ω := by
            field_simp [hα.ne']; ring
  linarith

end RoundBasicBound

end Papers.arxiv_2501_08263

end
