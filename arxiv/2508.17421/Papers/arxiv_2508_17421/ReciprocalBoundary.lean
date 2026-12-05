module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Colin Rogers and Adriana C. Briozzo,
"Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle
and reciprocal transformation applications", arXiv:2508.17421,
https://arxiv.org/abs/2508.17421v2 (DOI: 10.46298/ocnmp.16483). Original paper copyright (c) 2025
Colin Rogers and Adriana C. Briozzo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_17421.ReciprocalStefan
public import Papers.arxiv_2508_17421.MovingBoundarySolvability

/-!
# Reciprocal Boundary Trajectories, Flux Exponent Analysis, and Joint Solvability

Formalization of the quartic-versus-cubic boundary flux exponent analysis, fixed-boundary
constancy, logarithmic moving-boundary trajectory, and joint Airy–Ermakov solvability from the
Appendix ("Reciprocal Transformation: Application to Moving Boundary Problem", `lines 339–366`)
of Colin Rogers and Adriana C. Briozzo, *Moving boundary problems with Ermakov symmetry reduction:
nonlinear superposition principle and reciprocal transformation applications* (`arXiv:2508.17421v2`,
`OCNMP__3_.tex`).

## Main declarations

* `Papers.arxiv_2508_17421.printedReciprocalBoundaryFlux`,
  `Papers.arxiv_2508_17421.printedReciprocalBoundaryFlux_sub_reciprocalBoundaryFlux`,
  `Papers.arxiv_2508_17421.not_printedReciprocalBoundaryA5_of_airyStefanSol`,
  `Papers.arxiv_2508_17421.not_printedReciprocalBoundaryZero_of_airyStefanSol`:
  quartic-exponent reciprocal boundary flux variant, exact discrepancy formula against the cubic
  flux, and Airy–Ermakov counterexamples at both the moving and fixed boundaries.
* `Papers.arxiv_2508_17421.deriv_zero_reciprocalCoord_of_isZetaReducedSol_zero`,
  `Papers.arxiv_2508_17421.zero_reciprocalCoord_eq_const_of_isZetaReducedSol_zero`,
  `Papers.arxiv_2508_17421.reducedFixedFlux_eq_zero_of_isZetaReducedSol_zero`,
  `Papers.arxiv_2508_17421.similarityReciprocalCoord_zero_zeta_zero_left`,
  `Papers.arxiv_2508_17421.deriv_similarityReciprocalCoord_zero_zeta_zero_left`,
  `Papers.arxiv_2508_17421.similarityReciprocalCoord_moving_sub_zero`,
  `Papers.arxiv_2508_17421.similarityReciprocalCoord_moving_sub_zero_pos`:
  constancy of the fixed-boundary reciprocal image at `ζ = 0` and strict width of the reciprocal
  strip.
* `Papers.arxiv_2508_17421.deriv_movingBoundary_reciprocalCoord_eq_boundaryCondI`,
  `Papers.arxiv_2508_17421.deriv_movingBoundary_reciprocalCoord`,
  `Papers.arxiv_2508_17421.movingBoundary_reciprocalCoord_eq_log_add_const`,
  `Papers.arxiv_2508_17421.reciprocalMovingBoundary`,
  `Papers.arxiv_2508_17421.reciprocalMovingBoundary_zero`,
  `Papers.arxiv_2508_17421.reciprocalMovingBoundary_eq_neg_zeta_mul_log`,
  `Papers.arxiv_2508_17421.reciprocalMovingBoundary_eq_zero_of_isZetaReducedSol_zero`,
  `Papers.arxiv_2508_17421.similarityReciprocalCoord_neg_profilePrimitive_movingBoundary_eq`,
  `Papers.arxiv_2508_17421.exists_airy_reciprocalStefanMovingBoundarySol`:
  intermediate `(A7)` reciprocal moving-boundary velocity identity for general `i`, logarithmic
  reciprocal moving boundary `S^*(t^*)`, its evaluation `-ζ log(t^* + a)` under the reduced
  moving-boundary BVP, exact zero-constant realization via similarity coordinates, and joint
  Airy–Ermakov existence for the original and reciprocal Stefan moving boundary problems.

## Source correspondence

- `OCNMP__3_.tex`, Appendix (`lines 339–366`):
  - Reciprocal moving-boundary and fixed-boundary flux conditions (`lines 340–343`, Eq. `(A5)`):
    `Papers.arxiv_2508_17421.printedReciprocalBoundaryFlux`,
    `Papers.arxiv_2508_17421.printedReciprocalBoundaryFlux_sub_reciprocalBoundaryFlux`,
    `Papers.arxiv_2508_17421.not_printedReciprocalBoundaryA5_of_airyStefanSol`,
    `Papers.arxiv_2508_17421.not_printedReciprocalBoundaryZero_of_airyStefanSol`.
  - Fixed-boundary constancy and `H_0 = 0` at `ζ = 0` (`lines 347–350`, Eq. `(A6)`):
    `Papers.arxiv_2508_17421.deriv_zero_reciprocalCoord_of_isZetaReducedSol_zero`,
    `Papers.arxiv_2508_17421.zero_reciprocalCoord_eq_const_of_isZetaReducedSol_zero`,
    `Papers.arxiv_2508_17421.reducedFixedFlux_eq_zero_of_isZetaReducedSol_zero`,
    `Papers.arxiv_2508_17421.similarityReciprocalCoord_zero_zeta_zero_left`,
    `Papers.arxiv_2508_17421.deriv_similarityReciprocalCoord_zero_zeta_zero_left`.
  - Logarithmic reciprocal moving boundary and initial condition (`lines 353–366`,
    Eqs. `(A7)`–`(A9)`; note `(A7)` in `v2` includes `dt` at `line 354`, while `line 357` retains
    the print typo `(t+a)^{-}`):
    `Papers.arxiv_2508_17421.deriv_movingBoundary_reciprocalCoord_eq_boundaryCondI`,
    `Papers.arxiv_2508_17421.deriv_movingBoundary_reciprocalCoord`,
    `Papers.arxiv_2508_17421.movingBoundary_reciprocalCoord_eq_log_add_const`,
    `Papers.arxiv_2508_17421.reciprocalMovingBoundary`,
    `Papers.arxiv_2508_17421.reciprocalMovingBoundary_zero`,
    `Papers.arxiv_2508_17421.reciprocalMovingBoundary_eq_neg_zeta_mul_log`,
    `Papers.arxiv_2508_17421.reciprocalMovingBoundary_eq_zero_of_isZetaReducedSol_zero`,
    `Papers.arxiv_2508_17421.similarityReciprocalCoord_neg_profilePrimitive_movingBoundary_eq`,
    `Papers.arxiv_2508_17421.exists_airy_reciprocalStefanMovingBoundarySol`.
-/

public section

namespace Papers.arxiv_2508_17421

open Set

/-! ### 1. Quartic vs Cubic Exponent in the Reciprocal Boundary Flux -/

/-- Quartic boundary flux variant
`∂_{x^*}((1 / u^*) ∂_{x^*}(1 / u^*)) (1 / u^*) - (λ / 3) (u^*)^4 (t^* + a)^{-2}` carrying exponent
`4` on `u^*` instead of `3`. -/
noncomputable def printedReciprocalBoundaryFlux (lam a : ℝ) (uStar : ℝ → ℝ → ℝ)
    (xStar tStar : ℝ) : ℝ :=
  reciprocalInnerDeriv uStar xStar tStar * (uStar xStar tStar)⁻¹ -
    (lam / 3) * (uStar xStar tStar) ^ 4 * (tStar + a) ^ (-2 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.printedReciprocalBoundaryFlux`. -/
theorem printedReciprocalBoundaryFlux_def (lam a : ℝ) (uStar : ℝ → ℝ → ℝ) :
    printedReciprocalBoundaryFlux lam a uStar = fun xStar tStar ↦
      reciprocalInnerDeriv uStar xStar tStar * (uStar xStar tStar)⁻¹ -
        (lam / 3) * (uStar xStar tStar) ^ 4 * (tStar + a) ^ (-2 : ℝ) := by rfl

@[simp, grind =] theorem printedReciprocalBoundaryFlux_apply (lam a : ℝ) (uStar : ℝ → ℝ → ℝ)
    (xStar tStar : ℝ) :
    printedReciprocalBoundaryFlux lam a uStar xStar tStar =
      reciprocalInnerDeriv uStar xStar tStar * (uStar xStar tStar)⁻¹ -
        (lam / 3) * (uStar xStar tStar) ^ 4 * (tStar + a) ^ (-2 : ℝ) := by rfl

/-- Exact discrepancy between `Papers.arxiv_2508_17421.printedReciprocalBoundaryFlux` and
`Papers.arxiv_2508_17421.reciprocalBoundaryFlux`:
`printedFlux - repairedFlux = -(λ / 3) (u^*)^3 (u^* - 1) (t^* + a)^{-2}`. -/
theorem printedReciprocalBoundaryFlux_sub_reciprocalBoundaryFlux (lam a : ℝ) (uStar : ℝ → ℝ → ℝ)
    (xStar tStar : ℝ) :
    printedReciprocalBoundaryFlux lam a uStar xStar tStar -
        reciprocalBoundaryFlux lam a uStar xStar tStar =
      -(lam / 3) * (uStar xStar tStar) ^ 3 * (uStar xStar tStar - 1) * (tStar + a) ^ (-2 : ℝ) := by
  rw [printedReciprocalBoundaryFlux_apply, reciprocalBoundaryFlux_apply]; ring

private lemma cube_rpow_third {b : ℝ} (hb : 0 ≤ b) : (b ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = b := by
  rw [← Real.rpow_mul hb, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma airy_reciprocal_stefan_core {lam a gamma Pm : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hgamma : 0 < gamma) (hPm : 0 < Pm) (c₀ : (ℝ → ℝ) → ℝ) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧
      c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2 ∧
      let Ψ := airySymmetryProfile c₁ c₂ c₃
      let S := similarityMovingBoundary gamma a
      let u := ermakovSimilarityAnsatz a Ψ
      let Xstar := similarityReciprocalCoord a 0 (c₀ Ψ) Ψ
      let uStar := similarityReciprocalField a 0 (c₀ Ψ) Ψ
      (∀ x t : ℝ, 0 < t + a → 0 < u x t) ∧
      IsZetaReducedSol lam 0 Ψ ∧ (∀ ξ : ℝ, 0 < Ψ ξ) ∧
      IsStefanMovingBoundarySol lam a Pm Pm 0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ)) S u ∧
      IsReciprocalStefanMovingBoundarySol lam a Pm Pm 0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
        S (fun t ↦ Xstar 0 t) (fun t ↦ Xstar (S t) t) uStar ∧
      (∀ t : ℝ, 0 < t + a → uStar (Xstar 0 t) t = (Ψ 0)⁻¹ * (t + a) ^ (1 / 3 : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hdet, hpos, hsol⟩ :=
    exists_airySymmetryProfile_isStefanMovingBoundarySol hlam ha hgamma hPm
  have hk : 0 < ermakovCouplingConst lam := ermakovCouplingConst_pos_iff.mpr hlam
  have hW : ODE.airyErmakovScale / Real.pi ≠ 0 :=
    div_ne_zero ODE.airyErmakovScale_ne_zero Real.pi_ne_zero
  have hdet_pos : 0 < c₁ * c₃ - c₂ ^ 2 := hdet ▸ div_pos hk (sq_pos_of_ne_zero hW)
  let Ψ := airySymmetryProfile c₁ c₂ c₃
  have hΨ : IsZetaReducedSol lam 0 Ψ := isZetaReducedSol_zero_airySymmetryProfile hc₁ hdet_pos hdet
  have hΨ_pos : ∀ ξ : ℝ, 0 < Ψ ξ := airySymmetryProfile_pos hc₁ hdet_pos
  have hopen := isOpen_similarityReciprocalDomain a 0 (c₀ Ψ)
    (contDiff_airySymmetryProfile hc₁ hdet_pos).continuous hΨ_pos
  have hpair :=
    isReciprocalCoordinatePairOn_similarityReciprocalCoord (a := a) (c₀ := c₀ Ψ) hΨ hΨ_pos
  have hrec := isReciprocalStefanMovingBoundarySol_of_isStefanMovingBoundarySol hopen hpair
    (fun t ht _ _ ↦ by change 0 < t + a; linarith) (fun t ht x _ ↦ hpos x t (by linarith)) hsol
  refine ⟨c₁, c₂, c₃, hc₁, hdet, hpos, hΨ, hΨ_pos, hsol, hrec, fun t ht ↦ ?_⟩
  rw [hpair.reciprocal_field_forward_eq (p := (0, t)) ht, ermakovSimilarityAnsatz_apply,
    ermakovSimilarityVar_zero_left, mul_inv, mul_comm,
    show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg ht.le, inv_inv]

/-- **Airy–Ermakov counterexample for the quartic moving-boundary flux.** On a strictly positive
Airy–Ermakov Stefan solution `(u, S)` with `λ = 3`, `a = 1`, `γ = 1`, `P_m = L_m = 1`, `H_0 = 0`,
`i = j = k = -1`, and `S_0 = 1`, the reciprocal transform satisfies the cubic system
`Papers.arxiv_2508_17421.IsReciprocalStefanMovingBoundarySol`, yet at `t^* = 7` (`S(7) = 2`,
`u^*(x^*|_{x = S(7)}, 7) = 2`) `Papers.arxiv_2508_17421.printedReciprocalBoundaryFlux` disagrees
with `L_m S(7)^i S'(7)`. -/
theorem not_printedReciprocalBoundaryA5_of_airyStefanSol :
    ∃ c₁ c₂ c₃ : ℝ,
      let Ψ := airySymmetryProfile c₁ c₂ c₃; let S := similarityMovingBoundary 1 1
      let u := ermakovSimilarityAnsatz 1 Ψ; let Xstar := similarityReciprocalCoord 1 0 0 Ψ
      let uStar := similarityReciprocalField 1 0 0 Ψ
      (∀ x t : ℝ, 0 < t + 1 → 0 < u x t) ∧
      IsStefanMovingBoundarySol 3 1 1 1 0 (-1) (-1) (-1) 1 S u ∧
      IsReciprocalStefanMovingBoundarySol 3 1 1 1 0 (-1) (-1) (-1) 1 S
        (fun t ↦ Xstar 0 t) (fun t ↦ Xstar (S t) t) uStar ∧
      printedReciprocalBoundaryFlux 3 1 uStar (Xstar (S 7) 7) 7 ≠
        1 * (S 7) ^ (-1 : ℝ) * deriv S 7 := by
  obtain ⟨c₁, c₂, c₃, _, _, hpos, _, _, hsol, hrec, _⟩ :=
    airy_reciprocal_stefan_core zero_lt_three zero_lt_one zero_lt_one zero_lt_one (fun _ ↦ 0)
  rw [Real.one_rpow, mul_one] at hsol hrec
  refine ⟨c₁, c₂, c₃, hpos, hsol, hrec, ?_⟩
  obtain ⟨_, _, _, _, _, hbc1, hbc2_all, _⟩ := isReciprocalStefanMovingBoundarySol_iff.mp hrec
  have h7_pos : (0 : ℝ) < 7 := by norm_num
  have hS7 : similarityMovingBoundary 1 1 7 = 2 := by
    rw [similarityMovingBoundary_apply, one_mul, show (7 : ℝ) + 1 = (2 : ℝ) ^ (3 : ℝ) by norm_num,
      cube_rpow_third (by norm_num)]
  have huStar7 : similarityReciprocalField 1 0 0 (airySymmetryProfile c₁ c₂ c₃)
      (similarityReciprocalCoord 1 0 0 (airySymmetryProfile c₁ c₂ c₃)
        (similarityMovingBoundary 1 1 7) 7) 7 = 2 := by
    have hbc2 := congrArg Inv.inv (hbc2_all 7 h7_pos)
    simpa only [hS7, Real.rpow_neg_one, one_mul, inv_inv] using hbc2
  have hflux7 := (hbc1 7 h7_pos).2
  intro hprint
  have hdiff := printedReciprocalBoundaryFlux_sub_reciprocalBoundaryFlux 3 1
    (similarityReciprocalField 1 0 0 (airySymmetryProfile c₁ c₂ c₃))
    (similarityReciprocalCoord 1 0 0 (airySymmetryProfile c₁ c₂ c₃)
      (similarityMovingBoundary 1 1 7) 7) 7
  rw [hprint, hflux7, sub_self, huStar7] at hdiff
  have hne : -((3 : ℝ) / 3) * (2 : ℝ) ^ 3 * (2 - 1) * ((7 : ℝ) + 1) ^ (-2 : ℝ) ≠ 0 := by
    rw [show -((3 : ℝ) / 3) * (2 : ℝ) ^ 3 * (2 - 1) = -8 by norm_num, Real.rpow_neg (by norm_num)]
    positivity
  exact hne hdiff.symm

/-- **Airy–Ermakov counterexample for the quartic fixed-boundary flux.** On the same Airy–Ermakov
Stefan solution (`λ = 3`, `a = 1`, `H_0 = 0`),
`Papers.arxiv_2508_17421.printedReciprocalBoundaryFlux` along `x = 0` fails to vanish identically
on `t^* > 0`. -/
theorem not_printedReciprocalBoundaryZero_of_airyStefanSol :
    ∃ c₁ c₂ c₃ : ℝ,
      let Ψ := airySymmetryProfile c₁ c₂ c₃; let S := similarityMovingBoundary 1 1
      let u := ermakovSimilarityAnsatz 1 Ψ; let Xstar := similarityReciprocalCoord 1 0 0 Ψ
      let uStar := similarityReciprocalField 1 0 0 Ψ
      IsStefanMovingBoundarySol 3 1 1 1 0 (-1) (-1) (-1) 1 S u ∧
      IsReciprocalStefanMovingBoundarySol 3 1 1 1 0 (-1) (-1) (-1) 1 S
        (fun t ↦ Xstar 0 t) (fun t ↦ Xstar (S t) t) uStar ∧
      ¬ (∀ t > 0, printedReciprocalBoundaryFlux 3 1 uStar (Xstar 0 t) t = 0) := by
  obtain ⟨c₁, c₂, c₃, _, _, _, _, _, hsol, hrec, huStar_zero⟩ :=
    airy_reciprocal_stefan_core zero_lt_three zero_lt_one zero_lt_one zero_lt_one (fun _ ↦ 0)
  rw [Real.one_rpow, mul_one] at hsol hrec
  refine ⟨c₁, c₂, c₃, hsol, hrec, fun hforall ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hbc0⟩ := isReciprocalStefanMovingBoundarySol_iff.mp hrec
  let Ψ := airySymmetryProfile c₁ c₂ c₃
  let Xstar := similarityReciprocalCoord 1 0 0 Ψ
  let uStar := similarityReciprocalField 1 0 0 Ψ
  have h_one : ∀ t > 0, uStar (Xstar 0 t) t = 1 := fun t ht ↦ by
    have hrep := (hbc0 t ht).2; rw [zero_mul] at hrep
    have hdiff : printedReciprocalBoundaryFlux 3 1 uStar (Xstar 0 t) t -
        reciprocalBoundaryFlux 3 1 uStar (Xstar 0 t) t = 0 := by linarith [hforall t ht]
    rw [printedReciprocalBoundaryFlux_sub_reciprocalBoundaryFlux] at hdiff
    have hta : (t + 1) ^ (-2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) (-2 : ℝ)).ne'
    have hmul := (mul_eq_zero.mp hdiff).resolve_right hta
    have hne_uStar : uStar (Xstar 0 t) t ≠ 0 :=
      (isReciprocalSpatialC2At_iff.mp (hbc0 t ht).1).1
    have hcoef : -((3 : ℝ) / 3) * (uStar (Xstar 0 t) t) ^ 3 ≠ 0 := by
      rw [show -((3 : ℝ) / 3) = -1 by norm_num, neg_one_mul]
      exact neg_ne_zero.mpr (pow_ne_zero 3 hne_uStar)
    linarith [(mul_eq_zero.mp hmul).resolve_left hcoef]
  have h7 := (huStar_zero 7 (by norm_num)).symm.trans (h_one 7 (by norm_num))
  have h26 := (huStar_zero 26 (by norm_num)).symm.trans (h_one 26 (by norm_num))
  rw [show (7 : ℝ) + 1 = (2 : ℝ) ^ (3 : ℝ) by norm_num, cube_rpow_third (by norm_num)] at h7
  rw [show (26 : ℝ) + 1 = (3 : ℝ) ^ (3 : ℝ) by norm_num, cube_rpow_third (by norm_num)] at h26
  linarith

/-! ### 2. Reciprocal Boundary Trajectories and Joint Airy–Ermakov Solvability -/

/-- **Vanishing velocity of the reciprocal fixed-boundary image.** -/
theorem deriv_zero_reciprocalCoord_of_isZetaReducedSol_zero {lam a : ℝ} {Ψ : ℝ → ℝ}
    {Xstar : ℝ → ℝ → ℝ} (hΨ : IsZetaReducedSol lam 0 Ψ)
    (hflux : ∀ t : ℝ, 0 < t + a →
      partialT Xstar 0 t = reciprocalFlux lam a (ermakovSimilarityAnsatz a Ψ) 0 t)
    {t : ℝ} (ht : 0 < t + a) : deriv (fun τ ↦ Xstar 0 τ) t = 0 := by
  have hΨ0 := (isZetaReducedSol_iff.mp hΨ) 0
  have hc2 : IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ) 0 t := by
    rw [isSpatiallyC2At_ermakovSimilarityAnsatz_iff ht, ermakovSimilarityVar_zero_left]
    exact ⟨hΨ0.2.1, hΨ0.2.2.1⟩
  have hzeta0 : deriv (deriv Ψ) 0 - (lam / 3) * (Ψ 0) ^ (-3 : ℤ) = 0 := by linarith [hΨ0.2.2.2]
  rw [← partialT_apply, hflux t ht, reciprocalFlux_eq_neg_spatialFlux,
    spatialFlux_ermakovSimilarityAnsatz ht hc2, ermakovSimilarityVar_zero_left, hzeta0, mul_zero,
    neg_zero]

/-- **Constancy of the reciprocal fixed-boundary image `x^*|_{x = 0}`.** -/
theorem zero_reciprocalCoord_eq_const_of_isZetaReducedSol_zero {lam a : ℝ} {Ψ : ℝ → ℝ}
    {Xstar : ℝ → ℝ → ℝ} (ha : 0 < a) (hΨ : IsZetaReducedSol lam 0 Ψ)
    (hdiff : ∀ t : ℝ, 0 < t + a → DifferentiableAt ℝ (fun τ ↦ Xstar 0 τ) t)
    (hflux : ∀ t : ℝ, 0 < t + a →
      partialT Xstar 0 t = reciprocalFlux lam a (ermakovSimilarityAnsatz a Ψ) 0 t)
    {t : ℝ} (ht : 0 ≤ t) : Xstar 0 t = Xstar 0 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rfl
  · have hcont : ContinuousOn (fun τ ↦ Xstar 0 τ) (Icc 0 t) := fun τ hτ ↦
      (hdiff τ (by linarith [hτ.1])).continuousAt.continuousWithinAt
    have hd : ∀ τ ∈ Ioo 0 t, HasDerivAt (fun s ↦ Xstar 0 s) 0 τ := fun τ hτ ↦ by
      have hτ_pos : 0 < τ + a := by linarith [hτ.1]
      have hhd := (hdiff τ hτ_pos).hasDerivAt
      rwa [deriv_zero_reciprocalCoord_of_isZetaReducedSol_zero hΨ hflux hτ_pos] at hhd
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ Xstar 0 τ) (fun _ ↦ 0) hpos hcont hd
    linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hpos.ne')]

/-- **Zero fixed-boundary flux compatibility (`H_0 = 0`).** -/
theorem reducedFixedFlux_eq_zero_of_isZetaReducedSol_zero {lam : ℝ} {Ψ : ℝ → ℝ}
    (hΨ : IsZetaReducedSol lam 0 Ψ) : deriv (deriv Ψ) 0 - (lam / 3) * (Ψ 0) ^ (-3 : ℤ) = 0 := by
  linarith [((isZetaReducedSol_iff.mp hΨ) 0).2.2.2]

/-- Direct evaluation `similarityReciprocalCoord a 0 c₀ Ψ 0 t = c₀` at `ζ = 0`. -/
@[grind =] theorem similarityReciprocalCoord_zero_zeta_zero_left (a c₀ : ℝ) (Ψ : ℝ → ℝ)
    (t : ℝ) : similarityReciprocalCoord a 0 c₀ Ψ 0 t = c₀ := by
  rw [similarityReciprocalCoord_apply, zero_mul, sub_zero, ermakovSimilarityVar_zero_left,
    profilePrimitive_zero, add_zero]

/-- Vanishing time derivative of `t ↦ similarityReciprocalCoord a 0 c₀ Ψ 0 t`. -/
@[grind =] theorem deriv_similarityReciprocalCoord_zero_zeta_zero_left (a c₀ : ℝ)
    (Ψ : ℝ → ℝ) (t : ℝ) : deriv (fun τ ↦ similarityReciprocalCoord a 0 c₀ Ψ 0 τ) t = 0 := by
  simp only [similarityReciprocalCoord_zero_zeta_zero_left, deriv_const]

/-- Strip width `Xstar (S t) t - Xstar 0 t = profilePrimitive Ψ γ` for `0 < t + a`. -/
theorem similarityReciprocalCoord_moving_sub_zero (a zeta c₀ gamma : ℝ) (Ψ : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t + a) :
    similarityReciprocalCoord a zeta c₀ Ψ (similarityMovingBoundary gamma a t) t -
        similarityReciprocalCoord a zeta c₀ Ψ 0 t = profilePrimitive Ψ gamma := by
  rw [similarityReciprocalCoord_apply, similarityReciprocalCoord_apply,
    ermakovSimilarityVar_similarityMovingBoundary ht, ermakovSimilarityVar_zero_left,
    profilePrimitive_zero, add_zero]; ring

/-- Strict ordering `Xstar 0 t < Xstar (S t) t` for `0 < γ`, `0 < t + a`, and positive `Ψ`. -/
theorem similarityReciprocalCoord_moving_sub_zero_pos {a zeta c₀ gamma : ℝ} {Ψ : ℝ → ℝ}
    (hcont : Continuous Ψ) (hpos : ∀ ξ : ℝ, 0 < Ψ ξ) (hgamma : 0 < gamma) {t : ℝ}
    (ht : 0 < t + a) :
    similarityReciprocalCoord a zeta c₀ Ψ 0 t <
      similarityReciprocalCoord a zeta c₀ Ψ (similarityMovingBoundary gamma a t) t := by
  linarith [similarityReciprocalCoord_moving_sub_zero a zeta c₀ gamma Ψ ht,
    profilePrimitive_pos hcont hpos hgamma]

section MovingBoundaryTrajectory

variable {lam a gamma Lm : ℝ} {Ψ : ℝ → ℝ} {Xstar : ℝ → ℝ → ℝ}

private lemma hasDerivAt_movingBoundary_reciprocalCoord_raw {t : ℝ} (ht : 0 < t + a)
    (hX : DifferentiableAt ℝ (Function.uncurry Xstar) (similarityMovingBoundary gamma a t, t))
    (hX_x : partialX Xstar (similarityMovingBoundary gamma a t) t =
      ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t)
    (hX_t : partialT Xstar (similarityMovingBoundary gamma a t) t =
      reciprocalFlux lam a (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a t) t)
    (hbc1 : partialXX (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a t) t -
      (lam / 3) * (t + a) ^ (-2 : ℝ) *
        (ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t) ^ (-3 : ℤ) =
      Lm * (similarityMovingBoundary gamma a t) ^ (-1 : ℝ) *
        deriv (similarityMovingBoundary gamma a) t) :
    HasDerivAt (fun τ ↦ Xstar (similarityMovingBoundary gamma a τ) τ)
      ((t + a)⁻¹ * (Ψ gamma - Lm * gamma⁻¹) * (gamma / 3)) t := by
  have hS := hasDerivAt_similarityMovingBoundary (gamma := gamma) (a := a) ht
  refine (hasDerivAt_comp₂ hX hS (hasDerivAt_id t)).congr_deriv ?_
  dsimp only [id_eq]
  rw [hX_x, hX_t, reciprocalFlux_eq_neg_spatialFlux, hbc1, mul_one,
    ermakovSimilarityAnsatz_apply, ermakovSimilarityVar_similarityMovingBoundary ht,
    similarityMovingBoundary_apply, hS.deriv, Real.rpow_neg_one, mul_inv,
    ← Real.rpow_neg ht.le, show -(1 / 3 : ℝ) = -1 / 3 by norm_num]
  have hpow1 : (t + a) ^ (-1 / 3 : ℝ) * (t + a) ^ (-2 / 3 : ℝ) = (t + a)⁻¹ := by
    rw [← Real.rpow_add ht, show (-1 / 3 : ℝ) + (-2 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  calc (t + a) ^ (-1 / 3 : ℝ) * Ψ gamma * (1 / 3 * gamma * (t + a) ^ (-2 / 3 : ℝ)) +
        -(Lm * (gamma⁻¹ * (t + a) ^ (-1 / 3 : ℝ)) * (1 / 3 * gamma * (t + a) ^ (-2 / 3 : ℝ)))
      = ((t + a) ^ (-1 / 3 : ℝ) * (t + a) ^ (-2 / 3 : ℝ)) * (Ψ gamma - Lm * gamma⁻¹) *
          (gamma / 3) := by ring
    _ = (t + a)⁻¹ * (Ψ gamma - Lm * gamma⁻¹) * (gamma / 3) := by rw [hpow1]

/-- **Reciprocal moving-boundary velocity identity for arbitrary exponent `i`.** Along
`S(t) = γ (t + a)^{1/3}` (`0 < t + a`), if `Xstar` satisfies `∂_x Xstar = u`,
`∂_t Xstar = reciprocalFlux λ a u`, and Boundary Condition (I) with exponent `i` and coefficient
`L_m` for `u = ermakovSimilarityAnsatz a Ψ`, then
`deriv (fun τ ↦ Xstar (S τ) τ) t = (t + a)^{-1/3} * Ψ γ * S'(t) - L_m * S(t)^i * S'(t)`. -/
theorem deriv_movingBoundary_reciprocalCoord_eq_boundaryCondI {iExp : ℝ} {t : ℝ} (ht : 0 < t + a)
    (hX : DifferentiableAt ℝ (Function.uncurry Xstar) (similarityMovingBoundary gamma a t, t))
    (hX_x : partialX Xstar (similarityMovingBoundary gamma a t) t =
      ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t)
    (hX_t : partialT Xstar (similarityMovingBoundary gamma a t) t =
      reciprocalFlux lam a (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a t) t)
    (hbc1 : partialXX (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a t) t -
      (lam / 3) * (t + a) ^ (-2 : ℝ) *
        (ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t) ^ (-3 : ℤ) =
      Lm * (similarityMovingBoundary gamma a t) ^ iExp *
        deriv (similarityMovingBoundary gamma a) t) :
    deriv (fun τ ↦ Xstar (similarityMovingBoundary gamma a τ) τ) t =
      (t + a) ^ (-1 / 3 : ℝ) * Ψ gamma * deriv (similarityMovingBoundary gamma a) t -
        Lm * (similarityMovingBoundary gamma a t) ^ iExp *
          deriv (similarityMovingBoundary gamma a) t := by
  have hS := hasDerivAt_similarityMovingBoundary (gamma := gamma) (a := a) ht
  have hd := (hasDerivAt_comp₂ hX hS (hasDerivAt_id t)).deriv
  dsimp only [id_eq] at hd
  rw [hd, ← hS.deriv, hX_x, hX_t, reciprocalFlux_eq_neg_spatialFlux, hbc1, mul_one,
    ermakovSimilarityAnsatz_apply, ermakovSimilarityVar_similarityMovingBoundary ht]
  ring

/-- **Time derivative of the reciprocal moving-boundary trajectory.** Along
`S(t) = γ (t + a)^{1/3}` (`0 < t + a`), if `Xstar` satisfies `∂_x Xstar = u`,
`∂_t Xstar = reciprocalFlux λ a u`, and the moving-boundary flux law (`i = -1`, `L_m`) for
`u = ermakovSimilarityAnsatz a Ψ`, then
`deriv (fun τ ↦ Xstar (S τ) τ) t = (t + a)⁻¹ * (Ψ γ - L_m γ⁻¹) * (γ / 3)`. -/
theorem deriv_movingBoundary_reciprocalCoord {t : ℝ} (ht : 0 < t + a)
    (hX : DifferentiableAt ℝ (Function.uncurry Xstar) (similarityMovingBoundary gamma a t, t))
    (hX_x : partialX Xstar (similarityMovingBoundary gamma a t) t =
      ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t)
    (hX_t : partialT Xstar (similarityMovingBoundary gamma a t) t =
      reciprocalFlux lam a (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a t) t)
    (hbc1 : partialXX (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a t) t -
      (lam / 3) * (t + a) ^ (-2 : ℝ) *
        (ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t) ^ (-3 : ℤ) =
      Lm * (similarityMovingBoundary gamma a t) ^ (-1 : ℝ) *
        deriv (similarityMovingBoundary gamma a) t) :
    deriv (fun τ ↦ Xstar (similarityMovingBoundary gamma a τ) τ) t =
      (t + a)⁻¹ * (Ψ gamma - Lm * gamma⁻¹) * (gamma / 3) :=
  (hasDerivAt_movingBoundary_reciprocalCoord_raw ht hX hX_x hX_t hbc1).deriv

/-- **Logarithmic law for the reciprocal moving boundary up to an additive constant.** -/
theorem movingBoundary_reciprocalCoord_eq_log_add_const (ha : 0 < a)
    (hX : ∀ τ : ℝ, 0 ≤ τ →
      DifferentiableAt ℝ (Function.uncurry Xstar) (similarityMovingBoundary gamma a τ, τ))
    (hX_x : ∀ τ : ℝ, 0 < τ → partialX Xstar (similarityMovingBoundary gamma a τ) τ =
      ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a τ) τ)
    (hX_t : ∀ τ : ℝ, 0 < τ → partialT Xstar (similarityMovingBoundary gamma a τ) τ =
      reciprocalFlux lam a (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a τ) τ)
    (hbc1 : ∀ τ : ℝ, 0 < τ →
      partialXX (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a τ) τ -
        (lam / 3) * (τ + a) ^ (-2 : ℝ) *
          (ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a τ) τ) ^ (-3 : ℤ) =
        Lm * (similarityMovingBoundary gamma a τ) ^ (-1 : ℝ) *
          deriv (similarityMovingBoundary gamma a) τ)
    {t : ℝ} (ht : 0 ≤ t) :
    Xstar (similarityMovingBoundary gamma a t) t =
      (gamma / 3) * (Ψ gamma - Lm * gamma⁻¹) * Real.log (t + a) +
        (Xstar (similarityMovingBoundary gamma a 0) 0 -
          (gamma / 3) * (Ψ gamma - Lm * gamma⁻¹) * Real.log a) := by
  let C : ℝ := (gamma / 3) * (Ψ gamma - Lm * gamma⁻¹)
  let G : ℝ → ℝ := fun τ ↦ Xstar (similarityMovingBoundary gamma a τ) τ - C * Real.log (τ + a)
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [zero_add]; ring
  · have hcont : ContinuousOn G (Icc 0 t) := fun τ hτ ↦ by
      have hτa : 0 < τ + a := by linarith [hτ.1]
      exact ((hasDerivAt_comp₂ (hX τ hτ.1) (hasDerivAt_similarityMovingBoundary hτa)
        (hasDerivAt_id τ)).continuousAt.sub
        ((((hasDerivAt_id τ).add_const a).log hτa.ne').const_mul C).continuousAt).continuousWithinAt
    have hG_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt G 0 τ := fun τ hτ ↦ by
      have hτa : 0 < τ + a := by linarith [hτ.1]
      have h1 := hasDerivAt_movingBoundary_reciprocalCoord_raw hτa
        (hX τ hτ.1.le) (hX_x τ hτ.1) (hX_t τ hτ.1) (hbc1 τ hτ.1)
      have hshift : HasDerivAt (fun s : ℝ ↦ s + a) 1 τ := by
        simpa using (hasDerivAt_id τ).add_const a
      exact (h1.sub (((hshift.log hτa.ne').const_mul C).congr_deriv (by ring :
        C * (1 / (τ + a)) = C * (τ + a)⁻¹))).congr_deriv (by dsimp only [C]; ring)
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope G (fun _ ↦ 0) hpos hcont hG_deriv
    have hG_eval : Xstar (similarityMovingBoundary gamma a t) t - C * Real.log (t + a) =
        Xstar (similarityMovingBoundary gamma a 0) 0 - C * Real.log a := by
      simpa only [G, zero_add] using
        (by linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hpos.ne')] :
          G t = G 0)
    change Xstar (similarityMovingBoundary gamma a t) t =
      C * Real.log (t + a) + (Xstar (similarityMovingBoundary gamma a 0) 0 - C * Real.log a)
    linarith [hG_eval]

end MovingBoundaryTrajectory

/-- Logarithmic reciprocal moving boundary `S^*(t^*) = (γ / 3) [Ψ(γ) - L_m γ⁻¹] log(t^* + a)`. -/
noncomputable def reciprocalMovingBoundary (gamma a Lm : ℝ) (Ψ : ℝ → ℝ) (tStar : ℝ) : ℝ :=
  (gamma / 3) * (Ψ gamma - Lm * gamma⁻¹) * Real.log (tStar + a)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.reciprocalMovingBoundary`. -/
theorem reciprocalMovingBoundary_def (gamma a Lm : ℝ) (Ψ : ℝ → ℝ) :
    reciprocalMovingBoundary gamma a Lm Ψ =
      fun tStar ↦ (gamma / 3) * (Ψ gamma - Lm * gamma⁻¹) * Real.log (tStar + a) := by rfl

@[simp, grind =] theorem reciprocalMovingBoundary_apply (gamma a Lm : ℝ) (Ψ : ℝ → ℝ) (tStar : ℝ) :
    reciprocalMovingBoundary gamma a Lm Ψ tStar =
      (gamma / 3) * (Ψ gamma - Lm * gamma⁻¹) * Real.log (tStar + a) := by rfl

/-- Initial value `S^*(0) = (γ / 3) [Ψ(γ) - L_m γ⁻¹] log(a)` of
`Papers.arxiv_2508_17421.reciprocalMovingBoundary`. -/
theorem reciprocalMovingBoundary_zero (gamma a Lm : ℝ) (Ψ : ℝ → ℝ) :
    reciprocalMovingBoundary gamma a Lm Ψ 0 =
      (gamma / 3) * (Ψ gamma - Lm * gamma⁻¹) * Real.log a := by
  rw [reciprocalMovingBoundary_apply, zero_add]

/-- **Evaluation of `Papers.arxiv_2508_17421.reciprocalMovingBoundary` under the reduced
moving-boundary BVP.** For any `0 < γ` and global `ζ`-reduced profile `Ψ` solving
`Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`, the logarithmic coefficient simplifies to
`-ζ`, giving `reciprocalMovingBoundary gamma a Lm Ψ tStar = -ζ * Real.log (tStar + a)`. -/
theorem reciprocalMovingBoundary_eq_neg_zeta_mul_log {lam zeta gamma a Lm Pm H0 : ℝ} {Ψ : ℝ → ℝ}
    (hgamma : 0 < gamma) (hΨ : IsZetaReducedSol lam zeta Ψ)
    (hbvp : IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ) (tStar : ℝ) :
    reciprocalMovingBoundary gamma a Lm Ψ tStar = -zeta * Real.log (tStar + a) := by
  obtain ⟨hval, hLm, _⟩ := (isReducedMovingBoundaryBVP_iff_of_isZetaReducedSol hgamma hΨ).mp hbvp
  have hgΨ : gamma * Ψ gamma = Pm := by rw [hval, mul_comm Pm, mul_inv_cancel_left₀ hgamma.ne']
  have hgLm : gamma * (Lm * gamma⁻¹) = Lm := by rw [mul_comm Lm, mul_inv_cancel_left₀ hgamma.ne']
  have hcoef : (gamma / 3) * (Ψ gamma - Lm * gamma⁻¹) = -zeta := by linarith
  rw [reciprocalMovingBoundary_apply, hcoef]

/-- **Vanishing of `Papers.arxiv_2508_17421.reciprocalMovingBoundary` at `ζ = 0`.** For any
`0 < γ` and global classical Ermakov (`ζ = 0`) profile `Ψ` solving
`Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP`, `L_m = P_m = γ Ψ(γ)` forces
`reciprocalMovingBoundary gamma a Lm Ψ tStar = 0`. -/
theorem reciprocalMovingBoundary_eq_zero_of_isZetaReducedSol_zero {lam gamma a Lm Pm H0 : ℝ}
    {Ψ : ℝ → ℝ} (hgamma : 0 < gamma) (hΨ : IsZetaReducedSol lam 0 Ψ)
    (hbvp : IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ) (tStar : ℝ) :
    reciprocalMovingBoundary gamma a Lm Ψ tStar = 0 := by
  rw [reciprocalMovingBoundary_eq_neg_zeta_mul_log hgamma hΨ hbvp tStar, neg_zero, zero_mul]

/-- **Exact realization of `Papers.arxiv_2508_17421.reciprocalMovingBoundary` with zero additive
constant.** Choosing `c₀ := -profilePrimitive Ψ gamma` in
`Papers.arxiv_2508_17421.similarityReciprocalCoord a zeta c₀ Ψ` for any positive `ζ`-reduced
profile `Ψ` solving `Papers.arxiv_2508_17421.IsReducedMovingBoundaryBVP` yields
`Xstar (S t) t = reciprocalMovingBoundary gamma a Lm Ψ t` and `Xstar 0 t < Xstar (S t) t` on
`0 < t + a`. -/
theorem similarityReciprocalCoord_neg_profilePrimitive_movingBoundary_eq
    {lam zeta a gamma Lm Pm H0 : ℝ} {Ψ : ℝ → ℝ} (hgamma : 0 < gamma)
    (hΨ : IsZetaReducedSol lam zeta Ψ) (hpos : ∀ ξ : ℝ, 0 < Ψ ξ)
    (hbvp : IsReducedMovingBoundaryBVP lam gamma Lm Pm H0 Ψ) :
    let Xstar := similarityReciprocalCoord a zeta (-profilePrimitive Ψ gamma) Ψ
    (∀ t : ℝ, 0 < t + a →
      Xstar (similarityMovingBoundary gamma a t) t = reciprocalMovingBoundary gamma a Lm Ψ t) ∧
    (∀ t : ℝ, 0 < t + a → Xstar 0 t < Xstar (similarityMovingBoundary gamma a t) t) := by
  have hcont : Continuous Ψ :=
    continuous_iff_continuousAt.mpr fun ξ ↦ ((isZetaReducedSol_iff.mp hΨ) ξ).2.1.continuousAt
  refine ⟨fun t ht ↦ ?_,
    fun t ht ↦ similarityReciprocalCoord_moving_sub_zero_pos hcont hpos hgamma ht⟩
  rw [similarityReciprocalCoord_apply, ermakovSimilarityVar_similarityMovingBoundary ht,
    reciprocalMovingBoundary_eq_neg_zeta_mul_log hgamma hΨ hbvp t]; ring

/-- **Joint Airy–Ermakov existence theorem for original and reciprocal Stefan moving boundary
problems.** -/
theorem exists_airy_reciprocalStefanMovingBoundarySol {lam a gamma Pm : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hgamma : 0 < gamma) (hPm : 0 < Pm) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧
      c₁ * c₃ - c₂ ^ 2 = ermakovCouplingConst lam / (ODE.airyErmakovScale / Real.pi) ^ 2 ∧
      let Ψ := airySymmetryProfile c₁ c₂ c₃; let S := similarityMovingBoundary gamma a
      let u := ermakovSimilarityAnsatz a Ψ
      let Xstar := similarityReciprocalCoord a 0 (-profilePrimitive Ψ gamma) Ψ
      let uStar := similarityReciprocalField a 0 (-profilePrimitive Ψ gamma) Ψ
      (∀ x t : ℝ, 0 < t + a → 0 < u x t) ∧
      IsStefanMovingBoundarySol lam a Pm Pm 0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ)) S u ∧
      IsReciprocalStefanMovingBoundarySol lam a Pm Pm 0 (-1) (-1) (-1) (gamma * a ^ (1 / 3 : ℝ))
        S (fun t ↦ Xstar 0 t) (fun t ↦ Xstar (S t) t) uStar ∧
      (∀ t : ℝ, Xstar 0 t = -profilePrimitive Ψ gamma) ∧
      (∀ t : ℝ, 0 < t + a → Xstar (S t) t = reciprocalMovingBoundary gamma a Pm Ψ t) ∧
      (∀ t : ℝ, 0 < t + a → Xstar 0 t < Xstar (S t) t) := by
  obtain ⟨c₁, c₂, c₃, hc₁, hdet, hpos, hΨ, hΨ_pos, hsol, hrec, _⟩ :=
    airy_reciprocal_stefan_core hlam ha hgamma hPm (fun Ψ ↦ -profilePrimitive Ψ gamma)
  obtain ⟨hmb, hord⟩ := similarityReciprocalCoord_neg_profilePrimitive_movingBoundary_eq hgamma hΨ
    hΨ_pos ((isStefanMovingBoundarySol_ermakovSimilarityAnsatz_iff ha hgamma).mp hsol)
  exact ⟨c₁, c₂, c₃, hc₁, hdet, hpos, hsol, hrec,
    fun t ↦ similarityReciprocalCoord_zero_zeta_zero_left a _ _ t, hmb, hord⟩

end Papers.arxiv_2508_17421
