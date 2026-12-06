module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, Le Thi Thanh Hai, "Global
   Finite-time and Global Fixed-time stable Dynamical Systems for solving Inverse Quasi-variational
   inequality problems", arXiv:2503.04590v1, https://arxiv.org/abs/2503.04590.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2503_04590.Discretization
public import Papers.arxiv_2503_04590.FixedTime

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Consistent Forward-Euler Discretization for IQVIP (`arXiv:2503.04590`, Section 5.3)

Formalization of Theorem 5.3 (Eq. (5.3), lines 742–757 of `main.tex`) and Remark 5.1 (Eq. (5.4),
lines 759–764 of `main.tex`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
- `fixedTimeEulerStep`: single forward-Euler step
  `u ↦ u - λ ψ(u) (f(u) - P_{Φ(u)}(f(u) - α u))` (Eq. (5.3)).
- `fixedTimeEulerSeq`: constant-stepsize forward-Euler iteration Eq. (5.3) starting from `u₀`.
- `fixedTimeEulerSeq_consistent_of_beta` and `fixedTimeEulerSeq_consistent_of_assumptionA`
  (**Theorem 5.3**): discrete fixed-time convergence envelope for the IQVIP dynamical system
  (`c = 1/2`, `1 / √(1/2) = √2`, `ν > 2`).
- `fixedTimeVarStepEulerSeq` (**Remark 5.1**, Eq. (5.4)): variable-stepsize forward-Euler
  iteration `u_{n+1} = u_n - λ_n ψ(u_n)(f(u_n) - P_{Φ(u_n)}(f(u_n) - α u_n))` and its
  stationary-point characterization.
-/

public section

open Filter
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2503_04590

/-! ### Consistent Forward-Euler Discretization for IQVIP (Theorem 5.3 & Remark 5.1) -/

section Theorem53AndRemark51

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single forward-Euler step of Eq. (4.2) (Eq. (5.3), line 745 of `main.tex`):
`u ↦ u - λ ψ(u) (f(u) - P_{Φ(u)}(f(u) - α u))`. -/
@[expose] noncomputable def fixedTimeEulerStep (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    (f : H → H) (α a₁ a₂ r₁ r₂ lam : ℝ) (u : H) : H :=
  forwardEulerStep (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) lam u

/-- Definitional unfolding of `fixedTimeEulerStep` in terms of `fixedTimeGain` and
`iqviResidual`. -/
theorem fixedTimeEulerStep_def (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    (f : H → H) (α a₁ a₂ r₁ r₂ lam : ℝ) (u : H) :
    fixedTimeEulerStep Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u =
      u - lam • (fixedTimeGain Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ u •
        iqviResidual Φ hne hcomp hconv f α u) := by
  dsimp [fixedTimeEulerStep]
  rw [fixedTimeField_def, smul_neg, sub_eq_add_neg]

/-- Constant-stepsize forward-Euler iteration Eq. (5.3) (lines 744–746 of `main.tex`) starting
from `u₀` with stepsize `lam`. -/
@[expose] noncomputable def fixedTimeEulerSeq (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    (f : H → H) (α a₁ a₂ r₁ r₂ lam : ℝ) (u₀ : H) : ℕ → H
  | 0 => u₀
  | n + 1 =>
    fixedTimeEulerStep Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam
      (fixedTimeEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀ n)

/-- `fixedTimeEulerSeq` is a forward-Euler discretization sequence for the singleton set-valued
mapping `u ↦ {fixedTimeField ... u}`. -/
theorem fixedTimeEulerSeq_isDiffInclusionEulerSeq (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    (f : H → H) (α a₁ a₂ r₁ r₂ lam : ℝ) (u₀ : H) :
    IsDiffInclusionEulerSeq
      (fun u ↦ {fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ u})
      lam u₀ (fixedTimeEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀) := by
  refine ⟨rfl, fun n ↦ ⟨fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂
    (fixedTimeEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀ n), Set.mem_singleton _, ?_⟩⟩
  dsimp [fixedTimeEulerSeq, fixedTimeEulerStep]

private lemma continuous_fixedTimeField_of_assumptionA
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ a₁ a₂ r₁ r₂ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Continuous (fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂) := by
  set R : H → H := iqviResidual Φ hne hcomp hconv f α
  have hR_cont : Continuous R :=
    (lipschitzWith_iqviResidual Φ hne hcomp hconv hA.lip hA.movingProjLip
      hA.alpha_pos.le).continuous
  change Continuous (biPowerNormField R a₁ a₂ r₁ r₂)
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : R u = 0
  · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hFu : biPowerNormField R a₁ a₂ r₁ r₂ u = 0 := by simp [biPowerNormField_def, hu]
    rw [hFu]
    simp only [sub_zero, norm_biPowerNormField_eq R ha₁.le ha₂.le hr₁ hr₂]
    have hnorm_tendsto : Tendsto (fun w ↦ ‖R w‖) (𝓝 u) (𝓝 0) := by
      have h0 : ‖R u‖ = 0 := by simp [hu]
      rw [← h0]
      exact (continuous_norm.comp hR_cont).continuousAt.tendsto
    have h1 : Tendsto (fun w ↦ a₁ * ‖R w‖ ^ r₁) (𝓝 u) (𝓝 0) := by
      have hr := (continuous_id.rpow_const fun _ ↦ Or.inr hr₁.le).continuousAt.tendsto.comp
        hnorm_tendsto
      simpa [Real.zero_rpow hr₁.ne'] using hr.const_mul a₁
    have h2 : Tendsto (fun w ↦ a₂ * ‖R w‖ ^ r₂) (𝓝 u) (𝓝 0) := by
      have hr := (continuous_id.rpow_const fun _ ↦ Or.inr hr₂.le).continuousAt.tendsto.comp
        hnorm_tendsto
      simpa [Real.zero_rpow hr₂.ne'] using hr.const_mul a₂
    simpa using h1.add h2
  · have hopen : {w : H | R w ≠ 0} ∈ 𝓝 u := (isOpen_ne.preimage hR_cont).mem_nhds hu
    have hnorm_cont : ContinuousAt (fun w ↦ ‖R w‖) u := (continuous_norm.comp hR_cont).continuousAt
    have hnorm_ne : ‖R u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hr1 : ContinuousAt (fun w ↦ a₁ / ‖R w‖ ^ (1 - r₁)) u :=
      continuousAt_const.div (hnorm_cont.rpow_const (Or.inl hnorm_ne))
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _).ne'
    have hr2 : ContinuousAt (fun w ↦ a₂ / ‖R w‖ ^ (1 - r₂)) u :=
      continuousAt_const.div (hnorm_cont.rpow_const (Or.inl hnorm_ne))
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _).ne'
    have hg_cont :
        ContinuousAt (fun w ↦ -(a₁ / ‖R w‖ ^ (1 - r₁) + a₂ / ‖R w‖ ^ (1 - r₂)) • R w) u :=
      ((hr1.add hr2).neg).smul hR_cont.continuousAt
    refine hg_cont.congr ?_
    filter_upwards [hopen] with w hw
    rw [biPowerNormField_def, biPowerNormGain_of_ne_zero _ _ _ _ hw, neg_smul]

private lemma fixedTimeEulerSeq_consistent_of_kappa [FiniteDimensional ℝ H] [Nontrivial H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ a₁ a₂ ν κ : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (hκ : 0 < κ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hν : 2 < ν)
    {uStar : H}
    (h_in : ∀ u, κ * ‖u - uStar‖ ^ 2 ≤ ⟪u - uStar, iqviResidual Φ hne hcomp hconv f α u⟫_ℝ)
    (h_le : ∀ u, ‖iqviResidual Φ hne hcomp hconv f α u‖ ≤
      (L + μ + Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)) * ‖u - uStar‖)
    (h_ge : ∀ u, κ * ‖u - uStar‖ ≤ ‖iqviResidual Φ hne hcomp hconv f α u‖)
    (u₀ : H) {eps : ℝ} (heps : 0 < eps) :
    let c : ℝ := Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)
    let r₁ : ℝ := 1 - 2 / ν
    let r₂ : ℝ := 1 + 2 / ν
    let p₁ : ℝ := (1 + r₁) / 2
    let p₂ : ℝ := (1 + r₂) / 2
    let q₁ : ℝ := a₁ * κ / (L + μ + c) ^ (1 - r₁)
    let q₂ : ℝ := a₂ * κ ^ r₂
    let s₁ : ℝ := (2 : ℝ) ^ p₁ * q₁
    let s₂ : ℝ := (2 : ℝ) ^ p₂ * q₂
    ∃ lamStar > (0 : ℝ), ∀ lam : ℝ, 0 < lam → lam ≤ lamStar →
      ∀ n : ℕ, 1 ≤ n →
        ‖fixedTimeEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀ n - uStar‖ <
          if (n : ℝ) < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lam) then
            Real.sqrt 2 *
              (Real.sqrt (s₁ / s₂) *
                Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * lam * (n : ℝ))) ^ (ν / 2) + eps
          else
            eps := by
  intro c r₁ r₂ p₁ p₂ q₁ q₂ s₁ s₂
  have hν_pos : 0 < ν := by linarith
  have hν_gt1 : 1 < ν := by linarith
  have hr₁ : 0 < r₁ := by
    dsimp [r₁]; rw [sub_pos, div_lt_one hν_pos]; exact hν
  have hr₁' : r₁ < 1 := by
    dsimp [r₁]; linarith [div_pos zero_lt_two hν_pos]
  have hr₂ : 1 < r₂ := by
    dsimp [r₂]; linarith [div_pos zero_lt_two hν_pos]
  have hM : 0 < L + μ + c := by
    have := hA.lip_pos; have := hA.mu_pos; have := Real.sqrt_nonneg (L ^ 2 + α ^ 2 - 2 * α * β)
    dsimp [c]; linarith
  have hs₁ : 0 < s₁ := by dsimp [s₁, q₁]; positivity
  have hs₂ : 0 < s₂ := by dsimp [s₂, q₂]; positivity
  let T : H → H := fixedTimeField Φ hne hcomp hconv f α a₁ a₂ r₁ r₂
  have hT_cont : Continuous T :=
    continuous_fixedTimeField_of_assumptionA Φ hne hcomp hconv hA ha₁ ha₂ hr₁
      (zero_lt_one.trans hr₂)
  have hΥ_marchaud : ODE.IsMarchaudMap (fun u ↦ {T u}) :=
    ODE.isMarchaudMap_singleton_of_continuous hT_cont
  let V : H → ℝ := fun u ↦ (1 / 2) * ‖u - uStar‖ ^ 2
  have hV_zero : V uStar = 0 := by simp [V]
  have hV_pos : ∀ u, u ≠ uStar → 0 < V u := fun u hu ↦ by
    dsimp [V]
    have : 0 < ‖u - uStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
    positivity
  have hV_rad : IsRadiallyUnbounded (fun x ↦ V (uStar + x)) := by
    intro R
    refine ⟨Real.sqrt (2 * max R 0) + 1, by positivity, fun x hx ↦ ?_⟩
    dsimp [V]
    rw [add_sub_cancel_left]
    have h1 : Real.sqrt (2 * max R 0) ≤ ‖x‖ := by linarith
    have h2 : 2 * max R 0 ≤ ‖x‖ ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rw [Real.mul_self_sqrt (by positivity), ← sq] at hsq
      exact hsq
    have hR : R ≤ max R 0 := le_max_left R 0
    linarith
  have hV_fderiv : ∀ u : H, HasFDerivAt V (innerSL ℝ (u - uStar)) u := fun u ↦ by
    have hid : HasFDerivAt (fun w : H ↦ w - uStar) (ContinuousLinearMap.id ℝ H) u :=
      (hasFDerivAt_id u).sub_const uStar
    have hinner : HasFDerivAt (fun w : H ↦ ⟪w - uStar, w - uStar⟫_ℝ)
        ((2 : ℝ) • innerSL ℝ (u - uStar)) u := by
      refine (hid.inner ℝ hid).congr_fderiv ?_
      ext v
      simp [two_smul, inner_sub_left, inner_sub_right, real_inner_comm]
    have hsq : V = fun w : H ↦ (1 / 2 : ℝ) * ⟪w - uStar, w - uStar⟫_ℝ := by
      ext w; dsimp [V]; rw [real_inner_self_eq_norm_sq]
    rw [hsq]
    simpa [smul_smul] using hinner.const_mul (1 / 2 : ℝ)
  have hV_lip : LocallyLipschitz V := fun u ↦
    ⟨‖u - uStar‖₊ + 1, Metric.ball u 1, Metric.ball_mem_nhds u zero_lt_one,
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
        rw [Real.dist_eq, dist_eq_norm]
        dsimp [V]
        have hx_norm : ‖x - uStar‖ ≤ ‖u - uStar‖ + 1 := by
          rw [Metric.mem_ball, dist_eq_norm] at hx
          calc ‖x - uStar‖ = ‖(x - u) + (u - uStar)‖ := by congr 1; abel
            _ ≤ ‖x - u‖ + ‖u - uStar‖ := norm_add_le _ _
            _ ≤ 1 + ‖u - uStar‖ := by linarith
            _ = ‖u - uStar‖ + 1 := add_comm _ _
        have hy_norm : ‖y - uStar‖ ≤ ‖u - uStar‖ + 1 := by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          calc ‖y - uStar‖ = ‖(y - u) + (u - uStar)‖ := by congr 1; abel
            _ ≤ ‖y - u‖ + ‖u - uStar‖ := norm_add_le _ _
            _ ≤ 1 + ‖u - uStar‖ := by linarith
            _ = ‖u - uStar‖ + 1 := add_comm _ _
        have hdiff : |(1 / 2) * ‖x - uStar‖ ^ 2 - (1 / 2) * ‖y - uStar‖ ^ 2| =
            (1 / 2) * |‖x - uStar‖ + ‖y - uStar‖| * |‖x - uStar‖ - ‖y - uStar‖| := by
          have heq : (1 / 2) * ‖x - uStar‖ ^ 2 - (1 / 2) * ‖y - uStar‖ ^ 2 =
              (1 / 2) * ((‖x - uStar‖ + ‖y - uStar‖) * (‖x - uStar‖ - ‖y - uStar‖)) := by ring
          rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
        rw [hdiff]
        have hsum_le : |‖x - uStar‖ + ‖y - uStar‖| ≤ 2 * (‖u - uStar‖ + 1) := by
          rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          linarith
        have hsub_le : |‖x - uStar‖ - ‖y - uStar‖| ≤ ‖x - y‖ := by
          have heq : x - uStar - (y - uStar) = x - y := by abel
          simpa [heq] using abs_norm_sub_norm_le (x - uStar) (y - uStar)
        calc (1 / 2) * |‖x - uStar‖ + ‖y - uStar‖| * |‖x - uStar‖ - ‖y - uStar‖|
            ≤ (1 / 2) * (2 * (‖u - uStar‖ + 1)) * ‖x - y‖ := by gcongr
          _ = ((‖u - uStar‖₊ + 1 : ℝ≥0) : ℝ) * ‖x - y‖ := by
              push_cast; ring⟩
  have hV_reg : IsClarkeRegular V :=
    HasFDerivAt.isClarkeRegular_of_continuous hV_fderiv (continuous_id.sub continuous_const)
  have hV_diss : IsStrongSetValuedLyapunovDissipation (fun u ↦ {T u}) V uStar s₁ s₂ ν := by
    refine isStrongSetValuedLyapunovDissipation_singleton_of_hasFDerivAt hV_fderiv
      (continuous_id.sub continuous_const) fun u hu ↦ ?_
    set R : H → H := iqviResidual Φ hne hcomp hconv f α
    have hnorm_u_pos : 0 < ‖u - uStar‖ := norm_sub_pos_iff.mpr hu
    have hnorm_R_pos : 0 < ‖R u‖ := (mul_pos hκ hnorm_u_pos).trans_le (h_ge u)
    have hRu_ne : R u ≠ 0 := norm_pos_iff.mp hnorm_R_pos
    have hc1_nn : 0 ≤ a₁ / ‖R u‖ ^ (1 - r₁) := by positivity
    have hc2_nn : 0 ≤ a₂ / ‖R u‖ ^ (1 - r₂) := by positivity
    have hterm1 : q₁ * ‖u - uStar‖ ^ (1 + r₁) ≤
        (a₁ / ‖R u‖ ^ (1 - r₁)) * ⟪u - uStar, R u⟫_ℝ := by
      have h1 : (a₁ / ‖R u‖ ^ (1 - r₁)) * (κ * ‖u - uStar‖ ^ 2) ≤
          (a₁ / ‖R u‖ ^ (1 - r₁)) * ⟪u - uStar, R u⟫_ℝ :=
        mul_le_mul_of_nonneg_left (h_in u) hc1_nn
      have hpow : ‖R u‖ ^ (1 - r₁) ≤ (L + μ + c) ^ (1 - r₁) * ‖u - uStar‖ ^ (1 - r₁) := by
        rw [← Real.mul_rpow hM.le hnorm_u_pos.le]
        exact Real.rpow_le_rpow hnorm_R_pos.le (h_le u) (sub_nonneg.mpr hr₁'.le)
      have hdiv :
          a₁ * (κ * ‖u - uStar‖ ^ 2) / ((L + μ + c) ^ (1 - r₁) * ‖u - uStar‖ ^ (1 - r₁)) ≤
            a₁ * (κ * ‖u - uStar‖ ^ 2) / ‖R u‖ ^ (1 - r₁) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      have hM_pow_ne : (L + μ + c) ^ (1 - r₁) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
      have hu_pow_ne : ‖u - uStar‖ ^ (1 - r₁) ≠ 0 := (Real.rpow_pos_of_pos hnorm_u_pos _).ne'
      have halg :
          a₁ * (κ * ‖u - uStar‖ ^ 2) / ((L + μ + c) ^ (1 - r₁) * ‖u - uStar‖ ^ (1 - r₁)) =
            q₁ * ‖u - uStar‖ ^ (1 + r₁) := by
        dsimp [q₁]
        field_simp [hM_pow_ne, hu_pow_ne]
        rw [← Real.rpow_two ‖u - uStar‖, ← Real.rpow_add hnorm_u_pos]
        congr 2; ring
      linarith [show (a₁ / ‖R u‖ ^ (1 - r₁)) * (κ * ‖u - uStar‖ ^ 2) =
        a₁ * (κ * ‖u - uStar‖ ^ 2) / ‖R u‖ ^ (1 - r₁) by ring]
    have hterm2 : q₂ * ‖u - uStar‖ ^ (1 + r₂) ≤
        (a₂ / ‖R u‖ ^ (1 - r₂)) * ⟪u - uStar, R u⟫_ℝ := by
      have h1 : (a₂ / ‖R u‖ ^ (1 - r₂)) * (κ * ‖u - uStar‖ ^ 2) ≤
          (a₂ / ‖R u‖ ^ (1 - r₂)) * ⟪u - uStar, R u⟫_ℝ :=
        mul_le_mul_of_nonneg_left (h_in u) hc2_nn
      have hrew : (a₂ / ‖R u‖ ^ (1 - r₂)) * (κ * ‖u - uStar‖ ^ 2) =
          a₂ * κ * ‖R u‖ ^ (r₂ - 1) * ‖u - uStar‖ ^ 2 := by
        rw [div_eq_mul_one_div, one_div, ← Real.rpow_neg hnorm_R_pos.le,
          show -(1 - r₂) = r₂ - 1 by ring]
        ring
      have hpow : κ ^ (r₂ - 1) * ‖u - uStar‖ ^ (r₂ - 1) ≤ ‖R u‖ ^ (r₂ - 1) := by
        rw [← Real.mul_rpow hκ.le hnorm_u_pos.le]
        exact Real.rpow_le_rpow (by positivity) (h_ge u) (sub_nonneg.mpr hr₂.le)
      have hmul : a₂ * κ * (κ ^ (r₂ - 1) * ‖u - uStar‖ ^ (r₂ - 1)) * ‖u - uStar‖ ^ 2 ≤
          a₂ * κ * ‖R u‖ ^ (r₂ - 1) * ‖u - uStar‖ ^ 2 := by
        gcongr
      have halg : a₂ * κ * (κ ^ (r₂ - 1) * ‖u - uStar‖ ^ (r₂ - 1)) * ‖u - uStar‖ ^ 2 =
          q₂ * ‖u - uStar‖ ^ (1 + r₂) := by
        dsimp [q₂]
        have hk_pow : κ * κ ^ (r₂ - 1) = κ ^ r₂ := by
          nth_rw 1 [← Real.rpow_one κ]
          rw [← Real.rpow_add hκ]; congr 1; ring
        have hu_pow : ‖u - uStar‖ ^ (r₂ - 1) * ‖u - uStar‖ ^ 2 = ‖u - uStar‖ ^ (1 + r₂) := by
          rw [← Real.rpow_two ‖u - uStar‖, ← Real.rpow_add hnorm_u_pos]; congr 1; ring
        calc a₂ * κ * (κ ^ (r₂ - 1) * ‖u - uStar‖ ^ (r₂ - 1)) * ‖u - uStar‖ ^ 2
            = a₂ * (κ * κ ^ (r₂ - 1)) * (‖u - uStar‖ ^ (r₂ - 1) * ‖u - uStar‖ ^ 2) := by ring
          _ = q₂ * ‖u - uStar‖ ^ (1 + r₂) := by rw [hk_pow, hu_pow]
      linarith
    have hV_pow : ∀ r : ℝ, (2 : ℝ) ^ ((1 + r) / 2) * (V u) ^ ((1 + r) / 2) =
        ‖u - uStar‖ ^ (1 + r) := fun r ↦ by
      dsimp [V]
      rw [← Real.mul_rpow two_pos.le (by positivity),
        show (2 : ℝ) * ((1 / 2 : ℝ) * ‖u - uStar‖ ^ 2) = ‖u - uStar‖ ^ (2 : ℝ) by
          rw [Real.rpow_two]; ring,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℝ) * ((1 + r) / 2) = 1 + r by ring]
    have hp₁_eq : p₁ = 1 - 1 / ν := by dsimp [p₁, r₁]; ring
    have hp₂_eq : p₂ = 1 + 1 / ν := by dsimp [p₂, r₂]; ring
    have hs1 : s₁ * (V u) ^ (1 - 1 / ν) = q₁ * ‖u - uStar‖ ^ (1 + r₁) := by
      calc s₁ * (V u) ^ (1 - 1 / ν)
          = q₁ * ((2 : ℝ) ^ p₁ * (V u) ^ p₁) := by dsimp [s₁]; rw [← hp₁_eq]; ring
        _ = q₁ * ‖u - uStar‖ ^ (1 + r₁) := by dsimp [p₁]; rw [hV_pow r₁]
    have hs2 : s₂ * (V u) ^ (1 + 1 / ν) = q₂ * ‖u - uStar‖ ^ (1 + r₂) := by
      calc s₂ * (V u) ^ (1 + 1 / ν)
          = q₂ * ((2 : ℝ) ^ p₂ * (V u) ^ p₂) := by dsimp [s₂]; rw [← hp₂_eq]; ring
        _ = q₂ * ‖u - uStar‖ ^ (1 + r₂) := by dsimp [p₂]; rw [hV_pow r₂]
    dsimp [T]
    classical
    rw [fixedTimeField_def, fixedTimeGain_def, ite_eq_right hRu_ne,
      inner_neg_right, real_inner_smul_right, add_mul, hs1, hs2]
    linarith
  have huStar_res : iqviResidual Φ hne hcomp hconv f α uStar = 0 := by
    have h0 := h_le uStar
    simp only [sub_self, norm_zero, mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  have huStar_mem : (0 : H) ∈ ({T uStar} : Set H) := by
    rw [Set.mem_singleton_iff]
    dsimp [T]
    rw [fixedTimeField_def, huStar_res, smul_zero, neg_zero]
  obtain ⟨lamStar, hlamStar_pos, hbound⟩ :=
    garg_diffInclusion_euler_consistent hΥ_marchaud huStar_mem hs₁ hs₂ hν_gt1
      (by norm_num : (0 : ℝ) < 1 / 2) hV_zero hV_pos hV_rad hV_lip hV_reg
      (fun u hu w hw ↦ hV_diss.mem_diffInclusionLieDerivSet_le hV_lip hu hw)
      (fun u ↦ le_rfl) u₀ heps
  refine ⟨lamStar, hlamStar_pos, fun lam hlam_pos hlam_le n hn1 ↦ ?_⟩
  have h1 := hbound lam hlam_pos hlam_le
    (fixedTimeEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀)
    (fixedTimeEulerSeq_isDiffInclusionEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀)
    n hn1
  rw [gargDiscretizationBound_def] at h1
  have hsqrt_half : 1 / Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 := by
    rw [one_div, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div, inv_inv]
  rwa [hsqrt_half] at h1

/-- Consistent forward-Euler convergence envelope predicate for `fixedTimeEulerSeq` (Theorem 5.3,
Eq. (5.3)): for every tolerance `ε > 0`, there exists `λ* > 0` such that every forward-Euler
trajectory with `λ ∈ (0, λ*]` satisfies the trigonometric fixed-time error bound for all `n ≥ 1`. -/
@[expose] def IsFixedTimeEulerConsistent (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    (f : H → H) (α a₁ a₂ ν s₁ s₂ : ℝ) (uStar u₀ : H) : Prop :=
  let r₁ : ℝ := 1 - 2 / ν
  let r₂ : ℝ := 1 + 2 / ν
  ∀ eps : ℝ, 0 < eps →
    ∃ lamStar > (0 : ℝ), ∀ lam : ℝ, 0 < lam → lam ≤ lamStar →
      ∀ n : ℕ, 1 ≤ n →
        ‖fixedTimeEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀ n - uStar‖ <
          if (n : ℝ) < Real.pi * ν / (2 * Real.sqrt (s₁ * s₂) * lam) then
            Real.sqrt 2 *
              (Real.sqrt (s₁ / s₂) *
                Real.tan (Real.pi / 2 - (Real.sqrt (s₁ * s₂) / ν) * lam * (n : ℝ))) ^ (ν / 2) + eps
          else
            eps

/-- **Theorem 5.3** (Eq. (5.3), lines 742–757 of `main.tex`, under Eq. (3.3)):
under Assumption `(A)` and Eq. (3.3) (`√(L^2 + α^2 - 2αβ) + μ < β`) on a
finite-dimensional real Hilbert space `H`, for every initial state `u₀`, tolerance `ε > 0`,
gains `a₁, a₂ > 0`, and exponent parameter `ν > 2` (`r₁ = 1 - 2/ν`, `r₂ = 1 + 2/ν`), there exists
`λ* > 0` such that for all `λ ∈ (0, λ*]` the forward-Euler sequence Eq. (5.3) satisfies the
explicit trigonometric fixed-time error envelope for all `n ≥ 1`. -/
theorem fixedTimeEulerSeq_consistent_of_beta [FiniteDimensional ℝ H] [Nontrivial H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ a₁ a₂ ν : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (hbeta : Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) + μ < β)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hν : 2 < ν)
    {uStar : H} (huStar : IsIQVIPSol Φ f uStar) (u₀ : H) :
    let c : ℝ := Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)
    let r₁ : ℝ := 1 - 2 / ν
    let r₂ : ℝ := 1 + 2 / ν
    let s₁ : ℝ := (2 : ℝ) ^ ((1 + r₁) / 2) * (a₁ * (β - μ - c) / (L + μ + c) ^ (1 - r₁))
    let s₂ : ℝ := (2 : ℝ) ^ ((1 + r₂) / 2) * (a₂ * (β - μ - c) ^ r₂)
    IsFixedTimeEulerConsistent Φ hne hcomp hconv f α a₁ a₂ ν s₁ s₂ uStar u₀ := by
  intro c r₁ r₂ s₁ s₂ eps heps
  have hκ : 0 < β - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) := by linarith
  have h_in : ∀ u, (β - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)) * ‖u - uStar‖ ^ 2 ≤
      ⟪u - uStar, iqviResidual Φ hne hcomp hconv f α u⟫_ℝ := fun u ↦ by
    rcases eq_or_ne u uStar with rfl | hu
    · simp [(isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hA.alpha_pos).mp huStar]
    · have h := (inner_iqviResidual_ge_of_beta Φ hne hcomp hconv hA.lip hA.stronglyMonotone
        hA.movingProjLip hA.alpha_pos hbeta huStar hu).2
      linarith
  have h_le : ∀ u, ‖iqviResidual Φ hne hcomp hconv f α u‖ ≤
      (L + μ + Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)) * ‖u - uStar‖ :=
    norm_iqviResidual_le Φ hne hcomp hconv hA.lip hA.stronglyMonotone
      hA.movingProjLip hA.alpha_pos huStar
  have h_ge : ∀ u, (β - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)) * ‖u - uStar‖ ≤
      ‖iqviResidual Φ hne hcomp hconv f α u‖ := fun u ↦ by
    have habs : |β - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)| =
        β - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) := abs_of_nonneg hκ.le
    rw [← habs]
    exact norm_iqviResidual_ge_of_beta Φ hne hcomp hconv hA.lip hA.stronglyMonotone
      hA.movingProjLip hA.alpha_pos hbeta.le huStar u
  exact fixedTimeEulerSeq_consistent_of_kappa Φ hne hcomp hconv hA hκ ha₁ ha₂ hν
    h_in h_le h_ge u₀ heps

/-- **Sharper `(A)`-only consistent discretization theorem** (Theorem 5.3 / Eq. (5.3)): without
requiring Eq. (3.3), Assumption `(A)` alone guarantees consistent forward-Euler discretization
with gain margin `α - μ - √(L^2 + α^2 - 2αβ) > 0`. -/
theorem fixedTimeEulerSeq_consistent_of_assumptionA [FiniteDimensional ℝ H] [Nontrivial H]
    (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty) (hcomp : ∀ u, IsComplete (Φ u))
    (hconv : ∀ u, Convex ℝ (Φ u)) {f : H → H} {L β α μ a₁ a₂ ν : ℝ}
    (hA : IsAssumptionA Φ hne hcomp hconv f L β α μ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hν : 2 < ν)
    {uStar : H} (huStar : IsIQVIPSol Φ f uStar) (u₀ : H) :
    let c : ℝ := Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)
    let r₁ : ℝ := 1 - 2 / ν
    let r₂ : ℝ := 1 + 2 / ν
    let s₁ : ℝ := (2 : ℝ) ^ ((1 + r₁) / 2) * (a₁ * (α - μ - c) / (L + μ + c) ^ (1 - r₁))
    let s₂ : ℝ := (2 : ℝ) ^ ((1 + r₂) / 2) * (a₂ * (α - μ - c) ^ r₂)
    IsFixedTimeEulerConsistent Φ hne hcomp hconv f α a₁ a₂ ν s₁ s₂ uStar u₀ := by
  intro c r₁ r₂ s₁ s₂ eps heps
  have hκ : 0 < α - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β) := by linarith [hA.contraction_lt]
  have h_in : ∀ u, (α - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)) * ‖u - uStar‖ ^ 2 ≤
      ⟪u - uStar, iqviResidual Φ hne hcomp hconv f α u⟫_ℝ := fun u ↦ by
    have h := inner_iqviResidual_ge_of_assumptionA Φ hne hcomp hconv hA huStar u
    linarith
  have h_le : ∀ u, ‖iqviResidual Φ hne hcomp hconv f α u‖ ≤
      (L + μ + Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)) * ‖u - uStar‖ :=
    norm_iqviResidual_le Φ hne hcomp hconv hA.lip hA.stronglyMonotone
      hA.movingProjLip hA.alpha_pos huStar
  have h_ge : ∀ u, (α - μ - Real.sqrt (L ^ 2 + α ^ 2 - 2 * α * β)) * ‖u - uStar‖ ≤
      ‖iqviResidual Φ hne hcomp hconv f α u‖ := fun u ↦ by
    have h := norm_iqviResidual_ge_of_assumptionA Φ hne hcomp hconv hA huStar u
    linarith
  exact fixedTimeEulerSeq_consistent_of_kappa Φ hne hcomp hconv hA hκ ha₁ ha₂ hν
    h_in h_le h_ge u₀ heps

/-- **Remark 5.1** (Eq. (5.4), lines 759–764 of `main.tex`): variable-stepsize forward-Euler
iteration `u_{n+1} = u_n - λ_n ψ(u_n)(f(u_n) - P_{Φ(u_n)}(f(u_n) - α u_n))` with iteration-dependent
stepsizes `lam : ℕ → ℝ`. -/
@[expose] noncomputable def fixedTimeVarStepEulerSeq (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    (f : H → H) (α a₁ a₂ r₁ r₂ : ℝ) (lam : ℕ → ℝ) (u₀ : H) : ℕ → H
  | 0 => u₀
  | n + 1 =>
    fixedTimeEulerStep Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ (lam n)
      (fixedTimeVarStepEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀ n)

/-- Every IQVIP solution is a stationary point of the variable-stepsize forward-Euler iteration
Eq. (5.4) for any stepsize sequence `lam : ℕ → ℝ`. -/
theorem fixedTimeVarStepEulerSeq_eq_of_isIQVIPSol (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    {f : H → H} {α a₁ a₂ r₁ r₂ : ℝ} (hα : 0 < α)
    {uStar : H} (huStar : IsIQVIPSol Φ f uStar) (lam : ℕ → ℝ) (n : ℕ) :
    fixedTimeVarStepEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam uStar n = uStar := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fixedTimeVarStepEulerSeq, ih, fixedTimeEulerStep_def]
    rw [(isIQVIPSol_iff_iqviResidual_eq_zero Φ hne hcomp hconv hα).mp huStar,
      smul_zero, smul_zero, sub_zero]

/-- Conversely, any stationary iterate `u_{n+1} = u_n` of Eq. (5.4) with `lam n ≠ 0` and
`a₁, a₂ > 0` solves the IQVIP. -/
theorem isIQVIPSol_of_fixedTimeVarStepEulerSeq_succ_eq (Φ : H → Set H) (hne : ∀ u, (Φ u).Nonempty)
    (hcomp : ∀ u, IsComplete (Φ u)) (hconv : ∀ u, Convex ℝ (Φ u))
    {f : H → H} {α a₁ a₂ r₁ r₂ : ℝ} (hα : 0 < α) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {lam : ℕ → ℝ} {u₀ : H} {n : ℕ} (hlam : lam n ≠ 0)
    (hfix : fixedTimeVarStepEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀ (n + 1) =
      fixedTimeVarStepEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀ n) :
    IsIQVIPSol Φ f (fixedTimeVarStepEulerSeq Φ hne hcomp hconv f α a₁ a₂ r₁ r₂ lam u₀ n) := by
  dsimp only [fixedTimeVarStepEulerSeq, fixedTimeEulerStep] at hfix
  rw [forwardEulerStep_def, add_eq_left, smul_eq_zero] at hfix
  rcases hfix with hlam0 | hfield
  · exact absurd hlam0 hlam
  · exact (isIQVIPSol_iff_isEquilibrium_fixedTimeField Φ hne hcomp hconv hα ha₁ ha₂).mpr hfield

end Theorem53AndRemark51

end Papers.arxiv_2503_04590
