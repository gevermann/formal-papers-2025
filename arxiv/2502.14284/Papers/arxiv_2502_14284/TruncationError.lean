module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward M. Terrell, Boyce E. Griffith, "An
   efficient and accurate semi-implicit time integration scheme for dynamics in nearly- and
   fully-incompressible hyperelastic solids", arXiv:2502.14284 (v1),
   https://arxiv.org/abs/2502.14284v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14284.TaylorRemainders

/-!
# Local Truncation Error Analysis for MSBDF2 and FEBDF2 (Section 4.1, Appendices A & B)

Formalizes the second-order local truncation error proofs for `MSBDF2` (Section 4.1 & Appendix
`\ref{appendix_A}`) and `FEBDF2` (Section 4.1 & Appendix `\ref{appendix_B}`), including both the
`t^{n+1}`-centered Banach-space rate residuals (`msbdf2_localTruncationError_secondOrder`,
`febdf2_localTruncationError_secondOrder`) and the `t^n`-centered one-step `O(Δt³)` formulas of
Appendices A and B (`msbdf2_appendixA_oneStepError_eq`, `febdf2_appendixB_oneStepError_eq`), as
well as the first-order accuracy degradation when the cofactor tensor `H` is not extrapolated
(lines 318 and 776) of Terrell and Griffith (`arXiv:2502.14284v1`).

## Formalization Notes

Eqs. 312, 316, 774, and 793 (`terrell_MSBDF2_FEBDF2.tex`, lines 312, 316, 774, 793) print `ρ₀ / 12`
instead of `ρ₀ / 6` for the `t^n`-centered BDF2 cubic coefficient, and Eqs. 312 & 774 print
`+ P̈^{dev,n} + (1/2) p̈^n H^n - ṗ^n Ḣ^n - (1/2) p^n Ḧ^n` instead of
`+ (1/2) P̈^{dev,n} - (1/2) p̈^n H^n - ṗ^n Ḣ^n + (1/2) p^n Ḧ^n` (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2502_14284

open Asymptotics Filter Topology

section SchemeLTE

variable {VSpace SSpace : Type*}
  [NormedAddCommGroup VSpace] [NormedSpace ℝ VSpace]
  [NormedAddCommGroup SSpace] [NormedSpace ℝ SSpace]

/-- Local truncation error residual of `MSBDF2` (Eq. `MSBDF2` & Appendix `\ref{appendix_A}`):
`τ_{MSBDF2}(t, Δt) = ρ₀ D_{BDF2}(V^{n+1}, V^n, V^{n-1}) - div₀(P̃^{dev})`
`                    - div₀(p^{n+1} H̃) - ρ₀ B^{n+1}`. -/
noncomputable def msbdf2TruncationResidual (ρ₀ : ℝ) (div₀ : SSpace →L[ℝ] VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (U V B : ℝ → VSpace) (p : ℝ → ℝ) (t Δt : ℝ) : VSpace :=
  ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
    (div₀ (ab2Extrapolate (Pdev (U t)) (Pdev (U (t - Δt)))) +
      div₀ (p (t + Δt) • ab2Extrapolate (H (U t)) (H (U (t - Δt)))) +
      ρ₀ • B (t + Δt))

@[simp]
lemma msbdf2TruncationResidual_apply (ρ₀ : ℝ) (div₀ : SSpace →L[ℝ] VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (U V B : ℝ → VSpace) (p : ℝ → ℝ) (t Δt : ℝ) :
    msbdf2TruncationResidual ρ₀ div₀ Pdev H U V B p t Δt =
      ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
        (div₀ (ab2Extrapolate (Pdev (U t)) (Pdev (U (t - Δt)))) +
          div₀ (p (t + Δt) • ab2Extrapolate (H (U t)) (H (U (t - Δt)))) +
          ρ₀ • B (t + Δt)) := by
  unfold msbdf2TruncationResidual; rfl

/-- Local truncation error residual of `FEBDF2` (Eq. `FEBDF2` & Appendix `\ref{appendix_B}`):
`τ_{FEBDF2}(t, Δt) = ρ₀ D_{BDF2}(V^{n+1}, V^n, V^{n-1}) - div₀(P^{dev}(U^*))`
`                    - div₀(p^{n+1} H(U^*)) - ρ₀ B^{n+1}`. -/
noncomputable def febdf2TruncationResidual (ρ₀ : ℝ) (div₀ : SSpace →L[ℝ] VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (U V B : ℝ → VSpace) (p : ℝ → ℝ) (t Δt : ℝ) : VSpace :=
  let UStar := forwardEulerPredictor Δt (U t) (V t)
  ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
    (div₀ (Pdev UStar) + div₀ (p (t + Δt) • H UStar) + ρ₀ • B (t + Δt))

@[simp]
lemma febdf2TruncationResidual_apply (ρ₀ : ℝ) (div₀ : SSpace →L[ℝ] VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (U V B : ℝ → VSpace) (p : ℝ → ℝ) (t Δt : ℝ) :
    febdf2TruncationResidual ρ₀ div₀ Pdev H U V B p t Δt =
      ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
        (div₀ (Pdev (forwardEulerPredictor Δt (U t) (V t))) +
          div₀ (p (t + Δt) • H (forwardEulerPredictor Δt (U t) (V t))) +
          ρ₀ • B (t + Δt)) := by
  unfold febdf2TruncationResidual; rfl

/-- **Second-Order Local Truncation Error of MSBDF2 (Section 4.1 & Appendix A)**:
along any smooth solution of `ρ₀ V̇(s) = div₀(P^{dev}(U(s))) + div₀(p(s) H(U(s))) + ρ₀ B(s)`,
the MSBDF2 local truncation residual satisfies
`τ_{MSBDF2}(t, Δt) = Δt² [ -(ρ₀/3) V'''(t) + div₀(d²/dt²(P^{dev} ∘ U)(t) + p(t) d²/dt²(H ∘ U)(t)) ]`
`                    + o(Δt²)`,
establishing second-order accuracy in time. -/
theorem msbdf2_localTruncationError_secondOrder
    (ρ₀ : ℝ) (div₀ : SSpace →L[ℝ] VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (U V B : ℝ → VSpace) (p : ℝ → ℝ)
    (hV : ContDiff ℝ 3 V)
    (hp : Continuous p)
    (hP_t : ContDiff ℝ 2 (fun s => Pdev (U s)))
    (hH_t : ContDiff ℝ 2 (fun s => H (U s)))
    (hpde : ∀ s : ℝ,
      ρ₀ • deriv V s = div₀ (Pdev (U s)) + div₀ (p s • H (U s)) + ρ₀ • B s)
    (t : ℝ) :
    (fun Δt : ℝ =>
      msbdf2TruncationResidual ρ₀ div₀ Pdev H U V B p t Δt -
        (Δt ^ 2) •
          ((-(ρ₀ / 3)) • iteratedDeriv 3 V t +
            div₀ (iteratedDeriv 2 (fun s => Pdev (U s)) t +
              p t • iteratedDeriv 2 (fun s => H (U s)) t))) =o[𝓝[≠] 0]
      fun Δt : ℝ => Δt ^ 2 := by
  have hbdf := (bdf2Rate_sub_deriv_next_isLittleO hV t).const_smul_left ρ₀
  have hP :=
    ((div₀.isBigO_comp _ _).trans_isLittleO (ab2Extrapolate_sub_next_isLittleO hP_t t)).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hH_raw := ab2Extrapolate_sub_next_isLittleO hH_t t
  have hp_tendsto : Tendsto (fun Δt : ℝ => p (t + Δt)) (𝓝 0) (𝓝 (p t)) :=
    hp.continuousAt.tendsto.comp (tendsto_add_zero_nhds t)
  have hp_bigO : (fun Δt : ℝ => p (t + Δt)) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    hp_tendsto.isBigO_one ℝ
  have hH_scaled :
      (fun Δt : ℝ =>
        p (t + Δt) •
          (ab2Extrapolate (H (U t)) (H (U (t - Δt))) -
            (H (U (t + Δt)) - (Δt ^ 2) • iteratedDeriv 2 (fun s => H (U s)) t))) =o[𝓝 0]
        fun Δt : ℝ => Δt ^ 2 := by
    have hsmul := hp_bigO.smul_isLittleO hH_raw
    refine hsmul.congr_right ?_
    intro Δt
    simp
  have hp_diff : (fun Δt : ℝ => p (t + Δt) - p t) =o[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    isLittleO_one_of_tendsto_zero (sub_self (p t) ▸ hp_tendsto.sub_const (p t))
  have hp_diff_term :
      (fun Δt : ℝ =>
        (p (t + Δt) - p t) • ((Δt ^ 2) • iteratedDeriv 2 (fun s => H (U s)) t)) =o[𝓝 0]
        fun Δt : ℝ => Δt ^ 2 := by
    have h1 : (fun Δt : ℝ => (Δt ^ 2) • iteratedDeriv 2 (fun s => H (U s)) t) =O[𝓝 0]
        fun Δt : ℝ => Δt ^ 2 := by
      rw [isBigO_iff]
      refine ⟨‖iteratedDeriv 2 (fun s => H (U s)) t‖, ?_⟩
      filter_upwards with Δt
      simp [norm_smul, mul_comm]
    have h2 := hp_diff.smul_isBigO h1
    refine h2.congr_right ?_
    intro Δt
    simp
  have hH :=
    ((div₀.isBigO_comp _ _).trans_isLittleO (hH_scaled.sub hp_diff_term)).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have htot := (hbdf.sub hP).sub hH
  refine htot.congr_left ?_
  intro Δt
  dsimp only [Pi.smul_apply, Function.comp_apply]
  have hpde_next :
      ρ₀ • deriv V (t + Δt) -
        (div₀ (Pdev (U (t + Δt))) + p (t + Δt) • div₀ (H (U (t + Δt))) + ρ₀ • B (t + Δt)) = 0 := by
    have h := hpde (t + Δt)
    rw [map_smul] at h
    exact sub_eq_zero.mpr h
  unfold msbdf2TruncationResidual
  simp only [map_add, map_sub, map_smul, smul_sub, smul_add]
  calc
    ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
          (ρ₀ • deriv V (t + Δt) - ρ₀ • (((1 / 3 : ℝ) * Δt ^ 2) • iteratedDeriv 3 V t)) -
        (div₀ (ab2Extrapolate (Pdev (U t)) (Pdev (U (t - Δt)))) -
          (div₀ (Pdev (U (t + Δt))) -
            (Δt ^ 2) • div₀ (iteratedDeriv 2 (fun s => Pdev (U s)) t))) -
        (p (t + Δt) • div₀ (ab2Extrapolate (H (U t)) (H (U (t - Δt)))) -
            (p (t + Δt) • div₀ (H (U (t + Δt))) -
              p (t + Δt) • ((Δt ^ 2) • div₀ (iteratedDeriv 2 (fun s => H (U s)) t))) -
          (p (t + Δt) - p t) • ((Δt ^ 2) • div₀ (iteratedDeriv 2 (fun s => H (U s)) t)))
        = ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
            (div₀ (ab2Extrapolate (Pdev (U t)) (Pdev (U (t - Δt)))) +
              p (t + Δt) • div₀ (ab2Extrapolate (H (U t)) (H (U (t - Δt)))) +
              ρ₀ • B (t + Δt)) -
            (ρ₀ • deriv V (t + Δt) -
              (div₀ (Pdev (U (t + Δt))) + p (t + Δt) • div₀ (H (U (t + Δt))) +
                ρ₀ • B (t + Δt))) -
            ((Δt ^ 2) • ((-(ρ₀ / 3)) • iteratedDeriv 3 V t) +
              ((Δt ^ 2) • div₀ (iteratedDeriv 2 (fun s => Pdev (U s)) t) +
                (Δt ^ 2) • (p t • div₀ (iteratedDeriv 2 (fun s => H (U s)) t)))) := by
          module
    _ = ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
          (div₀ (ab2Extrapolate (Pdev (U t)) (Pdev (U (t - Δt)))) +
            p (t + Δt) • div₀ (ab2Extrapolate (H (U t)) (H (U (t - Δt)))) +
            ρ₀ • B (t + Δt)) -
          ((Δt ^ 2) • ((-(ρ₀ / 3)) • iteratedDeriv 3 V t) +
            ((Δt ^ 2) • div₀ (iteratedDeriv 2 (fun s => Pdev (U s)) t) +
              (Δt ^ 2) • (p t • div₀ (iteratedDeriv 2 (fun s => H (U s)) t)))) := by
          rw [hpde_next, sub_zero]

/-- **Second-Order Local Truncation Error of FEBDF2 (Section 4.1 & Appendix B)**:
along any smooth solution of `ρ₀ V̇(s) = div₀(P^{dev}(U(s))) + div₀(p(s) H(U(s))) + ρ₀ B(s)` with
`U̇ = V`, the FEBDF2 local truncation residual satisfies
`τ_{FEBDF2}(t, Δt) = Δt² [ -(ρ₀/3) V'''(t) + (1/2) div₀(DP^{dev}(U t)(V' t) + p(t) DH(U t)(V' t)) ]`
`                    + o(Δt²)`,
establishing second-order accuracy in time. -/
theorem febdf2_localTruncationError_secondOrder
    (ρ₀ : ℝ) (div₀ : SSpace →L[ℝ] VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (U V B : ℝ → VSpace) (p : ℝ → ℝ)
    (hU : ContDiff ℝ 4 U)
    (hkin : ∀ s : ℝ, deriv U s = V s)
    (hp : Continuous p)
    (hP : ContDiff ℝ 2 Pdev)
    (hH : ContDiff ℝ 2 H)
    (hpde : ∀ s : ℝ,
      ρ₀ • deriv V s = div₀ (Pdev (U s)) + div₀ (p s • H (U s)) + ρ₀ • B s)
    (t : ℝ) :
    (fun Δt : ℝ =>
      febdf2TruncationResidual ρ₀ div₀ Pdev H U V B p t Δt -
        (Δt ^ 2) •
          ((-(ρ₀ / 3)) • iteratedDeriv 3 V t +
            (1 / 2 : ℝ) •
              div₀ (fderiv ℝ Pdev (U t) (deriv V t) +
                p t • fderiv ℝ H (U t) (deriv V t)))) =o[𝓝[≠] 0]
      fun Δt : ℝ => Δt ^ 2 := by
  have hV : ContDiff ℝ 3 V := by
    have hV_eq : V = deriv U := funext fun s => (hkin s).symm
    have hU' : ContDiff ℝ (3 + 1) U := hU
    rw [hV_eq]
    exact (contDiff_succ_iff_deriv.mp hU').2.2
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by norm_num)
  have hU'' : iteratedDeriv 2 U t = deriv V t := by
    have hV_eq : V = deriv U := funext fun s => (hkin s).symm
    rw [hV_eq, iteratedDeriv_succ, iteratedDeriv_one]
  have hbdf := (bdf2Rate_sub_deriv_next_isLittleO hV t).const_smul_left ρ₀
  have hP :=
    ((div₀.isBigO_comp _ _).trans_isLittleO
      (forwardEuler_comp_sub_next_isLittleO hP hU2 t)).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hH_raw := forwardEuler_comp_sub_next_isLittleO hH hU2 t
  have hp_tendsto : Tendsto (fun Δt : ℝ => p (t + Δt)) (𝓝 0) (𝓝 (p t)) :=
    hp.continuousAt.tendsto.comp (tendsto_add_zero_nhds t)
  have hp_bigO : (fun Δt : ℝ => p (t + Δt)) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    hp_tendsto.isBigO_one ℝ
  have hp_diff : (fun Δt : ℝ => p (t + Δt) - p t) =o[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    isLittleO_one_of_tendsto_zero (sub_self (p t) ▸ hp_tendsto.sub_const (p t))
  have hH_scaled :
      (fun Δt : ℝ =>
        p (t + Δt) •
          (H (forwardEulerPredictor Δt (U t) (deriv U t)) -
            (H (U (t + Δt)) -
              ((1 / 2 : ℝ) * Δt ^ 2) • fderiv ℝ H (U t) (iteratedDeriv 2 U t)))) =o[𝓝 0]
        fun Δt : ℝ => Δt ^ 2 := by
    have hsmul := hp_bigO.smul_isLittleO hH_raw
    refine hsmul.congr_right ?_
    intro Δt
    simp
  have hp_diff_term :
      (fun Δt : ℝ =>
        (p (t + Δt) - p t) •
          (((1 / 2 : ℝ) * Δt ^ 2) • fderiv ℝ H (U t) (iteratedDeriv 2 U t))) =o[𝓝 0]
        fun Δt : ℝ => Δt ^ 2 := by
    have h1 :
        (fun Δt : ℝ =>
          (((1 / 2 : ℝ) * Δt ^ 2) • fderiv ℝ H (U t) (iteratedDeriv 2 U t))) =O[𝓝 0]
          fun Δt : ℝ => Δt ^ 2 := by
      rw [isBigO_iff]
      refine ⟨‖(1 / 2 : ℝ) • fderiv ℝ H (U t) (iteratedDeriv 2 U t)‖, ?_⟩
      filter_upwards with Δt
      have hrewrite :
          ((1 / 2 : ℝ) * Δt ^ 2) • fderiv ℝ H (U t) (iteratedDeriv 2 U t) =
            (Δt ^ 2) • ((1 / 2 : ℝ) • fderiv ℝ H (U t) (iteratedDeriv 2 U t)) := by
        module
      rw [hrewrite, norm_smul, mul_comm]
    have h2 := hp_diff.smul_isBigO h1
    refine h2.congr_right ?_
    intro Δt
    simp
  have hH :=
    ((div₀.isBigO_comp _ _).trans_isLittleO (hH_scaled.sub hp_diff_term)).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have htot := (hbdf.sub hP).sub hH
  refine htot.congr_left ?_
  intro Δt
  dsimp only [Pi.smul_apply, Function.comp_apply]
  have hpde_next :
      ρ₀ • deriv V (t + Δt) -
        (div₀ (Pdev (U (t + Δt))) + p (t + Δt) • div₀ (H (U (t + Δt))) + ρ₀ • B (t + Δt)) = 0 := by
    have h := hpde (t + Δt)
    rw [map_smul] at h
    exact sub_eq_zero.mpr h
  unfold febdf2TruncationResidual
  dsimp only
  rw [hkin t, hU'']
  simp only [map_add, map_sub, map_smul, smul_sub, smul_add]
  calc
    ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
          (ρ₀ • deriv V (t + Δt) - ρ₀ • (((1 / 3 : ℝ) * Δt ^ 2) • iteratedDeriv 3 V t)) -
        (div₀ (Pdev (forwardEulerPredictor Δt (U t) (V t))) -
          (div₀ (Pdev (U (t + Δt))) -
            ((1 / 2 : ℝ) * Δt ^ 2) • div₀ (fderiv ℝ Pdev (U t) (deriv V t)))) -
        (p (t + Δt) • div₀ (H (forwardEulerPredictor Δt (U t) (V t))) -
            (p (t + Δt) • div₀ (H (U (t + Δt))) -
              p (t + Δt) • (((1 / 2 : ℝ) * Δt ^ 2) • div₀ (fderiv ℝ H (U t) (deriv V t)))) -
          (p (t + Δt) - p t) •
            (((1 / 2 : ℝ) * Δt ^ 2) • div₀ (fderiv ℝ H (U t) (deriv V t))))
        = ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
            (div₀ (Pdev (forwardEulerPredictor Δt (U t) (V t))) +
              p (t + Δt) • div₀ (H (forwardEulerPredictor Δt (U t) (V t))) +
              ρ₀ • B (t + Δt)) -
            (ρ₀ • deriv V (t + Δt) -
              (div₀ (Pdev (U (t + Δt))) + p (t + Δt) • div₀ (H (U (t + Δt))) +
                ρ₀ • B (t + Δt))) -
            ((Δt ^ 2) • ((-(ρ₀ / 3)) • iteratedDeriv 3 V t) +
              ((Δt ^ 2) • ((1 / 2 : ℝ) • div₀ (fderiv ℝ Pdev (U t) (deriv V t))) +
                (Δt ^ 2) • ((1 / 2 : ℝ) • (p t • div₀ (fderiv ℝ H (U t) (deriv V t)))))) := by
          module
    _ = ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
          (div₀ (Pdev (forwardEulerPredictor Δt (U t) (V t))) +
            p (t + Δt) • div₀ (H (forwardEulerPredictor Δt (U t) (V t))) +
            ρ₀ • B (t + Δt)) -
          ((Δt ^ 2) • ((-(ρ₀ / 3)) • iteratedDeriv 3 V t) +
            ((Δt ^ 2) • ((1 / 2 : ℝ) • div₀ (fderiv ℝ Pdev (U t) (deriv V t))) +
              (Δt ^ 2) • ((1 / 2 : ℝ) • (p t • div₀ (fderiv ℝ H (U t) (deriv V t)))))) := by
          rw [hpde_next, sub_zero]

/-- **First-Order Accuracy Degradation Without Cofactor Extrapolation (lines 318 & 776)**:
replacing `H̃` in MSBDF2 by the unextrapolated `H(U(t))` adds
`Δt • div₀(p(t + Δt) • ((H(U(t + Δt)) - H(U(t))) / Δt))`, leaving a leading `O(Δt)` truncation
term `Δt • div₀(p(t) • d/dt(H ∘ U)(t))` and reducing the scheme to first order. -/
theorem unextrapolated_cofactor_firstOrder_term
    (ρ₀ : ℝ) (div₀ : SSpace →L[ℝ] VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (U V B : ℝ → VSpace) (p : ℝ → ℝ)
    (hV : ContDiff ℝ 3 V)
    (hp : Continuous p)
    (hP_t : ContDiff ℝ 2 (fun s => Pdev (U s)))
    (hH_t : ContDiff ℝ 2 (fun s => H (U s)))
    (hpde : ∀ s : ℝ,
      ρ₀ • deriv V s = div₀ (Pdev (U s)) + div₀ (p s • H (U s)) + ρ₀ • B s)
    (t : ℝ) :
    (fun Δt : ℝ =>
      (ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
        (div₀ (ab2Extrapolate (Pdev (U t)) (Pdev (U (t - Δt)))) +
          div₀ (p (t + Δt) • H (U t)) + ρ₀ • B (t + Δt))) -
        Δt • div₀ (p t • deriv (fun s => H (U s)) t)) =o[𝓝[≠] 0]
      fun Δt : ℝ => Δt := by
  have hms :=
    msbdf2_localTruncationError_secondOrder ρ₀ div₀ Pdev H U V B p hV hp hP_t hH_t hpde t
  have hsq_o1_nhds : (fun Δt : ℝ => Δt ^ 2) =o[𝓝 0] (fun Δt : ℝ => Δt) := by
    rw [isLittleO_iff]
    intro c hc
    have htend : Tendsto (fun Δt : ℝ => |Δt|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun Δt : ℝ => |Δt|) := continuous_abs
      simpa using hcont.tendsto (0 : ℝ)
    filter_upwards [htend.eventually (gt_mem_nhds hc)] with Δt hΔt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt hΔt) (abs_nonneg Δt)
  have hsq_o1 := hsq_o1_nhds.mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hms_o1 :
      (fun Δt : ℝ => msbdf2TruncationResidual ρ₀ div₀ Pdev H U V B p t Δt) =o[𝓝[≠] 0]
        fun Δt : ℝ => Δt := by
    have hms_trans := hms.trans hsq_o1
    have hquad :
        (fun Δt : ℝ =>
          (Δt ^ 2) •
            ((-(ρ₀ / 3)) • iteratedDeriv 3 V t +
              div₀ (iteratedDeriv 2 (fun s => Pdev (U s)) t +
                p t • iteratedDeriv 2 (fun s => H (U s)) t))) =o[𝓝[≠] 0]
          fun Δt : ℝ => Δt := by
      rw [isLittleO_iff] at hsq_o1 ⊢
      intro c hc
      set C := ‖(-(ρ₀ / 3)) • iteratedDeriv 3 V t +
        div₀ (iteratedDeriv 2 (fun s => Pdev (U s)) t +
          p t • iteratedDeriv 2 (fun s => H (U s)) t)‖
      have hc' : 0 < c / (C + 1) := div_pos hc (by positivity)
      filter_upwards [hsq_o1 hc'] with Δt hΔt
      rw [norm_smul]
      calc
        ‖Δt ^ 2‖ * C ≤ (c / (C + 1) * ‖Δt‖) * C :=
          mul_le_mul_of_nonneg_right hΔt (norm_nonneg _)
        _ ≤ c * ‖Δt‖ := by
          have hC : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc
            (c / (C + 1) * ‖Δt‖) * C = (c * (C / (C + 1))) * ‖Δt‖ := by ring
            _ ≤ (c * 1) * ‖Δt‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hc.le) (norm_nonneg _)
            _ = c * ‖Δt‖ := by ring
    simpa using hms_trans.add hquad
  have hH_diff_nhds :
      (fun Δt : ℝ =>
        div₀ (p (t + Δt) • (ab2Extrapolate (H (U t)) (H (U (t - Δt))) - H (U t))) -
          Δt • div₀ (p t • deriv (fun s => H (U s)) t)) =o[𝓝 0]
        fun Δt : ℝ => Δt := by
    have hH_t' : ContDiff ℝ 1 (fun s => H (U s)) := hH_t.of_le (by norm_num)
    have hdiff_t : DifferentiableAt ℝ (fun s => H (U s)) t :=
      (hH_t'.differentiable (by decide)).differentiableAt
    have hstep_raw := (hasDerivAt_iff_isLittleO.mp hdiff_t.hasDerivAt).comp_tendsto
      (tendsto_sub_zero_nhds t)
    have hneg_O : (fun Δt : ℝ => (t - Δt) - t) =O[𝓝 0] (fun Δt : ℝ => Δt) := by
      rw [isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards with Δt
      have hsub : t - Δt - t = -Δt := by ring
      rw [hsub, norm_neg, one_mul]
    have hstep := (hstep_raw.trans_isBigO hneg_O).neg_left
    have hstep' :
        (fun Δt : ℝ =>
          (ab2Extrapolate (H (U t)) (H (U (t - Δt))) - H (U t)) -
            Δt • deriv (fun s => H (U s)) t) =o[𝓝 0]
          fun Δt : ℝ => Δt := by
      refine hstep.congr_left ?_
      intro Δt
      simp only [Function.comp_apply, ab2Extrapolate_apply]
      have hsub : t - Δt - t = -Δt := by ring
      rw [hsub, neg_smul]
      module
    have hp_tendsto : Tendsto (fun Δt : ℝ => p (t + Δt)) (𝓝 0) (𝓝 (p t)) :=
      hp.continuousAt.tendsto.comp (tendsto_add_zero_nhds t)
    have hp_bigO : (fun Δt : ℝ => p (t + Δt)) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
      hp_tendsto.isBigO_one ℝ
    have hp_diff : (fun Δt : ℝ => p (t + Δt) - p t) =o[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
      isLittleO_one_of_tendsto_zero (sub_self (p t) ▸ hp_tendsto.sub_const (p t))
    have h1 :
        (fun Δt : ℝ =>
          p (t + Δt) •
            ((ab2Extrapolate (H (U t)) (H (U (t - Δt))) - H (U t)) -
              Δt • deriv (fun s => H (U s)) t)) =o[𝓝 0]
          fun Δt : ℝ => Δt := by
      refine (hp_bigO.smul_isLittleO hstep').congr_right ?_
      intro Δt
      simp
    have h2 :
        (fun Δt : ℝ => (p (t + Δt) - p t) • (Δt • deriv (fun s => H (U s)) t)) =o[𝓝 0]
          fun Δt : ℝ => Δt := by
      have hlin : (fun Δt : ℝ => Δt • deriv (fun s => H (U s)) t) =O[𝓝 0]
          fun Δt : ℝ => Δt := by
        rw [isBigO_iff]
        refine ⟨‖deriv (fun s => H (U s)) t‖, ?_⟩
        filter_upwards with Δt
        simp [norm_smul, mul_comm]
      have h2' := hp_diff.smul_isBigO hlin
      refine h2'.congr_right ?_
      intro Δt
      simp
    have hcomb := (div₀.isBigO_comp _ _).trans_isLittleO (h1.add h2)
    refine hcomb.congr_left ?_
    intro Δt
    simp only [map_add, map_sub, map_smul, smul_sub, sub_smul]
    module
  have hfinal := hms_o1.add (hH_diff_nhds.mono (nhdsWithin_le_nhds (s := {0}ᶜ)))
  refine hfinal.congr_left ?_
  intro Δt
  unfold msbdf2TruncationResidual
  simp only [map_sub, map_smul, smul_sub]
  module

/-- Differentiated homogeneous momentum balance at `t` (Appendix A, line 771):
`ρ₀ V''(t) = div₀(d/dt(P^{dev} ∘ U)(t)) + div₀(p'(t) • H(U(t)) + p(t) • d/dt(H ∘ U)(t))`. -/
private lemma hom_pde_second_deriv_eq
    (ρ₀ : ℝ) (div₀ : SSpace →L[ℝ] VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (U V : ℝ → VSpace) (p : ℝ → ℝ)
    (hV : ContDiff ℝ 3 V)
    (hp : ContDiff ℝ 2 p)
    (hP_t : ContDiff ℝ 2 (fun s => Pdev (U s)))
    (hH_t : ContDiff ℝ 2 (fun s => H (U s)))
    (hpde : ∀ s : ℝ,
      ρ₀ • deriv V s = div₀ (Pdev (U s)) + div₀ (p s • H (U s)) + ρ₀ • (0 : VSpace))
    (t : ℝ) :
    ρ₀ • iteratedDeriv 2 V t =
      div₀ (deriv (fun s => Pdev (U s)) t) +
        div₀ (deriv p t • H (U t) + p t • deriv (fun s => H (U s)) t) := by
  have hderivV : ContDiff ℝ 2 (deriv V) := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num] at hV
    exact (contDiff_succ_iff_deriv.mp hV).2.2
  have hd_lhs : HasDerivAt (fun s : ℝ => ρ₀ • deriv V s) (ρ₀ • iteratedDeriv 2 V t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hderivV.differentiable (by decide)).differentiableAt).hasDerivAt.const_smul ρ₀
  have hd_P :
      HasDerivAt (fun s : ℝ => div₀ (Pdev (U s))) (div₀ (deriv (fun s => Pdev (U s)) t)) t := by
    have h1 := ((hP_t.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
    simpa only [Function.comp_def] using div₀.hasFDerivAt.comp_hasDerivAt t h1
  have hd_pH :
      HasDerivAt (fun s : ℝ => div₀ (p s • H (U s)))
        (div₀ (deriv p t • H (U t) + p t • deriv (fun s => H (U s)) t)) t := by
    have hp1 := ((hp.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
    have hH1 := ((hH_t.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
    have hraw := div₀.hasFDerivAt.comp_hasDerivAt t (hp1.smul hH1)
    rw [add_comm]
    exact hraw
  have hd_rhs := hd_P.add hd_pH
  have hfun :
      (fun s : ℝ => ρ₀ • deriv V s) =
        fun s : ℝ => div₀ (Pdev (U s)) + div₀ (p s • H (U s)) := by
    ext s
    simpa only [smul_zero, add_zero] using hpde s
  rw [hfun] at hd_lhs
  exact hd_lhs.unique hd_rhs

/-- **Repaired Appendix A `t^n`-Centered One-Step Local Truncation Error for MSBDF2
(Eqs. 312 & 774, lines 762–774)**:
expanding around `t^n = t` along a smooth homogeneous (`B = 0`) solution and multiplying the rate
residual by `Δt` yields
`L^n_{MSBDF2} = Δt³ [ (ρ₀ / 6) V⃛(t) + div₀((1/2) P̈^{dev}(t) - (1/2) p̈(t) H(t) - ṗ(t) Ḣ(t)`
`                                           + (1/2) p(t) Ḧ(t)) ] + o(Δt³)`
(repairing `ρ₀ / 12` and `+ P̈^{dev} + (1/2) p̈ H - ṗ Ḣ - (1/2) p Ḧ` in Eqs. 312 & 774). -/
theorem msbdf2_appendixA_oneStepError_eq
    (ρ₀ : ℝ) (div₀ : SSpace →L[ℝ] VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (U V : ℝ → VSpace) (p : ℝ → ℝ)
    (hV : ContDiff ℝ 3 V)
    (hp : ContDiff ℝ 2 p)
    (hP_t : ContDiff ℝ 2 (fun s => Pdev (U s)))
    (hH_t : ContDiff ℝ 2 (fun s => H (U s)))
    (hpde : ∀ s : ℝ,
      ρ₀ • deriv V s = div₀ (Pdev (U s)) + div₀ (p s • H (U s)) + ρ₀ • (0 : VSpace))
    (t : ℝ) :
    (fun Δt : ℝ =>
      Δt • msbdf2TruncationResidual ρ₀ div₀ Pdev H U V 0 p t Δt -
        (Δt ^ 3) •
          ((ρ₀ / 6) • iteratedDeriv 3 V t +
            div₀ ((1 / 2 : ℝ) • iteratedDeriv 2 (fun s => Pdev (U s)) t -
              ((1 / 2 : ℝ) * iteratedDeriv 2 p t) • H (U t) -
              deriv p t • deriv (fun s => H (U s)) t +
              ((1 / 2 : ℝ) * p t) • iteratedDeriv 2 (fun s => H (U s)) t))) =o[𝓝[≠] 0]
      fun Δt : ℝ => Δt ^ 3 := by
  have hbdf := (bdf2_oneStep_sub_taylor_curr_isLittleO hV t).const_smul_left ρ₀
  have hP :=
    smul_id_isLittleO_pow
      (((div₀.isBigO_comp _ _).trans_isLittleO
        (ab2Extrapolate_sub_taylor_curr_isLittleO hP_t t)).mono
        (nhdsWithin_le_nhds (s := {0}ᶜ)))
  have hH_ab2 :
      (fun Δt : ℝ =>
        ab2Extrapolate (H (U t)) (H (U (t - Δt))) -
          (H (U t) + Δt • deriv (fun s => H (U s)) t +
            (Δt ^ 2) • (-(1 / 2 : ℝ) • iteratedDeriv 2 (fun s => H (U s)) t))) =o[𝓝 0]
        fun Δt : ℝ => Δt ^ 2 := by
    refine (ab2Extrapolate_sub_taylor_curr_isLittleO hH_t t).congr_left ?_
    intro Δt
    module
  have hpH := smul_taylor_two_isLittleO hp t hH_ab2
  have hH :=
    smul_id_isLittleO_pow
      (((div₀.isBigO_comp _ _).trans_isLittleO hpH).mono (nhdsWithin_le_nhds (s := {0}ᶜ)))
  have hpde0 : ρ₀ • deriv V t = div₀ (Pdev (U t)) + div₀ (p t • H (U t)) := by
    simpa only [smul_zero, add_zero] using hpde t
  have hpde1 := hom_pde_second_deriv_eq ρ₀ div₀ Pdev H U V p hV hp hP_t hH_t hpde t
  refine ((hbdf.sub hP).sub hH).congr_left ?_
  intro Δt
  dsimp only [Pi.smul_apply, Pi.zero_apply, Function.comp_apply]
  have hsplit :
      ρ₀ • (Δt • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
          (Δt • deriv V t + (Δt ^ 2) • iteratedDeriv 2 V t +
            ((1 / 6 : ℝ) * Δt ^ 3) • iteratedDeriv 3 V t)) =
        Δt • (ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt))) -
          Δt • (ρ₀ • deriv V t) - (Δt ^ 2) • (ρ₀ • iteratedDeriv 2 V t) -
          ((ρ₀ / 6) * Δt ^ 3) • iteratedDeriv 3 V t := by
    module
  rw [hsplit, hpde0, hpde1, msbdf2TruncationResidual_apply]
  simp only [Pi.zero_apply, smul_zero, add_zero, map_add, map_sub, map_smul]
  module

/-- **Repaired Appendix B `t^n`-Centered One-Step Local Truncation Error for FEBDF2
(Eqs. 316 & 793, lines 783–793)**:
expanding around `t^n = t` along a smooth homogeneous (`B = 0`) solution with `U' = V` yields
`L^n_{FEBDF2} = Δt³ [ (ρ₀ / 6) V⃛(t) - div₀((1/2) D²P^{dev}(U t)(V t, V t) + (1/2) p̈(t) H(U t)`
`                     + ṗ(t) Ḣ(t) + (1/2) p(t) D²H(U t)(V t, V t)) ] + o(Δt³)`
(repairing `ρ₀ / 12` to `ρ₀ / 6` in Eqs. 316 & 793). -/
theorem febdf2_appendixB_oneStepError_eq
    (ρ₀ : ℝ) (div₀ : SSpace →L[ℝ] VSpace)
    (Pdev : VSpace → SSpace) (H : VSpace → SSpace)
    (U V : ℝ → VSpace) (p : ℝ → ℝ)
    (hU : ContDiff ℝ 2 U)
    (hV : ContDiff ℝ 3 V)
    (hkin : ∀ s : ℝ, deriv U s = V s)
    (hp : ContDiff ℝ 2 p)
    (hP : ContDiff ℝ 2 Pdev)
    (hH : ContDiff ℝ 2 H)
    (hpde : ∀ s : ℝ,
      ρ₀ • deriv V s = div₀ (Pdev (U s)) + div₀ (p s • H (U s)) + ρ₀ • (0 : VSpace))
    (t : ℝ) :
    (fun Δt : ℝ =>
      Δt • febdf2TruncationResidual ρ₀ div₀ Pdev H U V 0 p t Δt -
        (Δt ^ 3) •
          ((ρ₀ / 6) • iteratedDeriv 3 V t -
            div₀ ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ Pdev) (U t) (V t) (V t) +
              ((1 / 2 : ℝ) * iteratedDeriv 2 p t) • H (U t) +
              deriv p t • deriv (fun s => H (U s)) t +
              ((1 / 2 : ℝ) * p t) • fderiv ℝ (fderiv ℝ H) (U t) (V t) (V t)))) =o[𝓝[≠] 0]
      fun Δt : ℝ => Δt ^ 3 := by
  have hP_t : ContDiff ℝ 2 (fun s => Pdev (U s)) := hP.comp hU
  have hH_t : ContDiff ℝ 2 (fun s => H (U s)) := hH.comp hU
  have hU_has : HasDerivAt U (V t) t := by
    rw [← hkin t]
    exact ((hU.differentiable (by decide)).differentiableAt (x := t)).hasDerivAt
  have hP_chain : deriv (fun s => Pdev (U s)) t = fderiv ℝ Pdev (U t) (V t) :=
    (((hP.differentiable (by decide) (U t)).hasFDerivAt).comp_hasDerivAt t hU_has).deriv
  have hH_chain : deriv (fun s => H (U s)) t = fderiv ℝ H (U t) (V t) :=
    (((hH.differentiable (by decide) (U t)).hasFDerivAt).comp_hasDerivAt t hU_has).deriv
  have hbdf := (bdf2_oneStep_sub_taylor_curr_isLittleO hV t).const_smul_left ρ₀
  have hP_fe :=
    smul_id_isLittleO_pow
      (((div₀.isBigO_comp _ _).trans_isLittleO
        (forwardEuler_comp_sub_taylor_curr_isLittleO hP (U t) (V t))).mono
        (nhdsWithin_le_nhds (s := {0}ᶜ)))
  have hH_fe :
      (fun Δt : ℝ =>
        H (forwardEulerPredictor Δt (U t) (V t)) -
          (H (U t) + Δt • deriv (fun s => H (U s)) t +
            (Δt ^ 2) • ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ H) (U t) (V t) (V t)))) =o[𝓝 0]
        fun Δt : ℝ => Δt ^ 2 := by
    refine (forwardEuler_comp_sub_taylor_curr_isLittleO hH (U t) (V t)).congr_left ?_
    intro Δt
    rw [hH_chain]
    module
  have hpH := smul_taylor_two_isLittleO hp t hH_fe
  have hH_tot :=
    smul_id_isLittleO_pow
      (((div₀.isBigO_comp _ _).trans_isLittleO hpH).mono (nhdsWithin_le_nhds (s := {0}ᶜ)))
  have hpde0 : ρ₀ • deriv V t = div₀ (Pdev (U t)) + div₀ (p t • H (U t)) := by
    simpa only [smul_zero, add_zero] using hpde t
  have hpde1 := hom_pde_second_deriv_eq ρ₀ div₀ Pdev H U V p hV hp hP_t hH_t hpde t
  refine ((hbdf.sub hP_fe).sub hH_tot).congr_left ?_
  intro Δt
  dsimp only [Pi.smul_apply, Pi.zero_apply, Function.comp_apply]
  have hsplit :
      ρ₀ • (Δt • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt)) -
          (Δt • deriv V t + (Δt ^ 2) • iteratedDeriv 2 V t +
            ((1 / 6 : ℝ) * Δt ^ 3) • iteratedDeriv 3 V t)) =
        Δt • (ρ₀ • bdf2Rate Δt (V (t + Δt)) (V t) (V (t - Δt))) -
          Δt • (ρ₀ • deriv V t) - (Δt ^ 2) • (ρ₀ • iteratedDeriv 2 V t) -
          ((ρ₀ / 6) * Δt ^ 3) • iteratedDeriv 3 V t := by
    module
  rw [hsplit, hpde0, hpde1, febdf2TruncationResidual_apply, ← hP_chain]
  simp only [Pi.zero_apply, smul_zero, add_zero, map_add, map_sub, map_smul]
  module

end SchemeLTE

end Papers.arxiv_2502_14284
