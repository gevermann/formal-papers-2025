module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruonan Cao, Nianyu Yi, "A linear,
   unconditionally stable, second order decoupled method for the Ericksen-Leslie model with SAV
   approach", arXiv:2503.19424, https://arxiv.org/abs/2503.19424. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19424.PCSAVDecoupled

/-!
# PCSAV-ECT Scheme, Unconditional Stability, Decoupling, and Source Discrepancies

Formalization of Section 3 (`\label{sec:PCSAV-ECT}`, `Scheme 3.1`, `Theorem 3.1`, and decoupled
subproblems `\eqref{PCSAV-ECT Subproblems 3}`–`\eqref{2stAn+1-ect}`) of Cao–Yi
(`arXiv:2503.19424`): explicit convection treatment (PCSAV-ECT), its unconditional discrete energy
dissipation law, decoupled linear subproblems, positivity of $A^{n+1} > 0$, recombination
equivalence, and formal counterexamples for two typographical errata in Section 3.

## Main declarations

- `Papers.arxiv_2503_19424.IsPCSAVECTStep`: PCSAV-ECT semi-discrete scheme (`Scheme 3.1`,
  `\eqref{eq:2stPCSAV4-ect}`–`\eqref{eq:2stPCSAV6-ect}`).
- `Papers.arxiv_2503_19424.pcsav_ect_velocity_energy_identity`,
  `Papers.arxiv_2503_19424.pcsav_ect_energy_stability`: unconditional discrete energy
  dissipation law (`Theorem 3.1`, `\eqref{2stenergy-ect}` with $\gamma$ in place of undefined $M$).
- `Papers.arxiv_2503_19424.pcsavECTCoeffA`, `Papers.arxiv_2503_19424.pcsavECTCoeffB`,
  `Papers.arxiv_2503_19424.IsPCSAVECTDecoupledStep`: decoupled PCSAV-ECT subproblems
  (`\eqref{PCSAV-ECT Subproblems 3}`–`\eqref{2stAn+1-ect}`).
- `Papers.arxiv_2503_19424.pcsav_ect_velocity_decoupled_term_nonneg`,
  `Papers.arxiv_2503_19424.pcsav_ect_coeffA_pos`,
  `Papers.arxiv_2503_19424.pcsav_ect_existsUnique_kNext`,
  `Papers.arxiv_2503_19424.pcsav_ect_decoupled_implies_coupled`: positivity of $A^{n+1}$,
  unique solvability, and recombination equivalence.
- `Papers.arxiv_2503_19424.pcsav_ect_printed_M_counterexample`,
  `Papers.arxiv_2503_19424.pcsav_ect_printed_subproblem3_counterexample`: counterexamples for
  the printed constant $M$ in `\eqref{2stenergy-ect}` and printed $+\mathbf{u}^n$ in
  `\eqref{PCSAV-ECT Subproblems 3}`.

## Source correspondence

- `review1_SAVFEM4NLCF.tex` (`arXiv:2503.19424`), Section 3:
  - Scheme 3.1: `IsPCSAVECTStep`.
  - Theorem 3.1: `pcsav_ect_energy_stability`.
  - Decoupled subproblems `\eqref{PCSAV-ECT Subproblems 3}`–`\eqref{2stAn+1-ect}`:
    `IsPCSAVECTDecoupledStep`, `pcsavECTCoeffA`, `pcsavECTCoeffB`, `pcsav_ect_coeffA_pos`,
    `pcsav_ect_decoupled_implies_coupled`.

## Formalization Notes

1. `review1_SAVFEM4NLCF.tex`, Section 3, Theorem 3.1 (`\eqref{2stenergy-ect}`, line 748): the
   director dissipation term is printed as $2\Delta t \lambda M \|\mathbf{w}^{n+1}\|^2$ with an
   undefined constant $M$ instead of the relaxation parameter $\gamma$ from `\eqref{eq:2stPCSAV2}`.
   Formalized in `pcsav_ect_energy_stability` (with $\gamma$) and refuted for general $M > \gamma$
   in `pcsav_ect_printed_M_counterexample`.
2. `review1_SAVFEM4NLCF.tex`, Section 3, Step 2 (`\eqref{PCSAV-ECT Subproblems 3}`, line 777):
   the BDF2 difference numerator is printed as
   $3\hat{\mathbf{u}}_*^{n+1} - 4\mathbf{u}^n + \mathbf{u}^n$ instead of
   $3\hat{\mathbf{u}}_*^{n+1} - 4\mathbf{u}^n + \mathbf{u}^{n-1}$. Formalized with
   `bdf2DiffVec uStarHat uCurr uPrev` in `IsPCSAVECTDecoupledStep` and refuted for the printed
   $+\mathbf{u}^n$ numerator whenever $\mathbf{u}^n \neq \mathbf{u}^{n-1}$ in
   `pcsav_ect_printed_subproblem3_counterexample`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_19424

open MeasureTheory Set Filter
open scoped ContDiff RealInnerProductSpace Topology

section PCSAVECTSchemeSection

variable {d : ℕ} (Ω : Set (SpaceVec d))

/-- PCSAV-ECT semi-discrete scheme (`Scheme 3.1`, `\eqref{eq:2stPCSAV2}`–`\eqref{eq:2stPCSAV3}`,
`\eqref{eq:2stPCSAV4-ect}`–`\eqref{eq:2stPCSAV6-ect}`, `\eqref{eq:2stPCSAV5}`, `\eqref{eq:nabu0}`)
with explicit extrapolation in the velocity convection term. -/
def IsPCSAVECTStep (D : GaussGreenBundle d) (dt ν lam γ ε T tNext : ℝ)
    (uPrev uCurr dPrev dCurr : SpaceVec d → SpaceVec d)
    (pCurr : SpaceVec d → ℝ)
    (qPrev qCurr : SpaceVec d → ℝ)
    (wPrev wCurr : SpaceVec d → SpaceVec d)
    (sPrev sCurr : ℝ)
    (uStar uNext dNext : SpaceVec d → SpaceVec d)
    (pNext qNext : SpaceVec d → ℝ)
    (wNext : SpaceVec d → SpaceVec d)
    (sNext : ℝ) : Prop :=
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let wTil := extrap2Vec wPrev wCurr
  let α := sNext / savExp tNext T
  (∀ x ∈ Ω,
    (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x + α • convectVec uTil dTil x +
      γ • wNext x = 0) ∧
  (∀ x ∈ Ω, wNext x = -laplacianVec dNext x + qNext x • dTil x) ∧
  (∀ x ∈ Ω,
    (1 / (2 * dt)) * bdf2DiffScalarField qNext qCurr qPrev x =
      (2 / ε ^ 2) * ⟪dTil x, (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x⟫) ∧
  ((∀ x ∈ Ω,
    (1 / (2 * dt)) • bdf2DiffVec uStar uCurr uPrev x + α • convectVec uTil uTil x -
      ν • laplacianVec uStar x + gradScalar pCurr x =
      (lam * α) • gradVecTransposeMul dTil wTil x) ∧
    (∀ x ∈ frontier Ω, uStar x = 0)) ∧
  (∀ x ∈ Ω,
    (1 / (2 * dt)) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) +
      gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x = 0) ∧
  ((∀ x ∈ Ω, divVec uNext x = 0) ∧
    (∀ x ∈ frontier Ω, ∑ i : Fin d, uNext x i * D.outwardNormal x i = 0)) ∧
  (1 / (2 * dt)) * bdf2DiffReal sNext sCurr sPrev =
    -(sNext / T) + (1 / savExp tNext T) *
      (l2InnerVec Ω (convectVec uTil dTil) wNext -
        l2InnerVec Ω (convectVec uStar dTil) wTil) +
      (1 / (lam * savExp tNext T)) * l2InnerVec Ω (convectVec uTil uTil) uStar

/-- Velocity-pressure energy identity for PCSAV-ECT (`Scheme 3.1`, `\eqref{eq:2stPCSAV4-ect}`). -/
theorem pcsav_ect_velocity_energy_identity
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν lam : ℝ} (hdt : dt ≠ 0) (hν : ν ≠ 0)
    {uPrev uCurr uStar uNext dPrev dCurr wPrev wCurr : SpaceVec d → SpaceVec d}
    {pCurr pNext gCurr : SpaceVec d → ℝ} {α : ℝ}
    (heq_uStar : ∀ x ∈ Ω,
      (1 / (2 * dt)) • bdf2DiffVec uStar uCurr uPrev x +
        α • convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x -
        ν • laplacianVec uStar x + gradScalar pCurr x =
      (lam * α) • gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x)
    (hbnd_uStar : ∀ x ∈ frontier Ω, uStar x = 0)
    (heq_uNext : ∀ x ∈ Ω,
      (1 / (2 * dt)) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) +
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x = 0)
    (hdiv_uNext : ∀ x ∈ Ω, divVec uNext x = 0)
    (hdiv_uCurr : ∀ x ∈ Ω, divVec uCurr x = 0)
    (hdiv_uPrev : ∀ x ∈ Ω, divVec uPrev x = 0)
    (hbnd_uNext : ∀ x ∈ frontier Ω, ∑ i : Fin d, uNext x i * D.outwardNormal x i = 0)
    (hbnd_uCurr : ∀ x ∈ frontier Ω, ∑ i : Fin d, uCurr x i * D.outwardNormal x i = 0)
    (hbnd_uPrev : ∀ x ∈ frontier Ω, ∑ i : Fin d, uPrev x i * D.outwardNormal x i = 0)
    (huStar : ContDiff ℝ 2 uStar)
    (huNext : ContDiff ℝ 1 uNext) (huCurr : ContDiff ℝ 1 uCurr) (huPrev : ContDiff ℝ 1 uPrev)
    (hpCurr : ContDiff ℝ 1 pCurr) (hpNext : ContDiff ℝ 1 pNext) (hgCurr : ContDiff ℝ 1 gCurr)
    (hint_bu_us : IntegrableOn (fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫) Ω)
    (hint_conv_us : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x, uStar x⟫) Ω)
    (hint_lap_us : IntegrableOn (fun x ↦ ⟪-laplacianVec uStar x, uStar x⟫) Ω)
    (hint_grad_us : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec uStar x i j ^ 2) Ω)
    (hint_gp0_us : IntegrableOn (fun x ↦ ⟪gradScalar pCurr x, uStar x⟫) Ω)
    (hint_stress_us : IntegrableOn
      (fun x ↦ ⟪gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x,
        uStar x⟫) Ω)
    (hint_us_u : IntegrableOn (fun x ↦ ⟪uStar x - uNext x, uStar x⟫) Ω)
    (hint_bu_u : IntegrableOn (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x, uNext x⟫) Ω)
    (hint_bu_diff : IntegrableOn
      (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x, uStar x - uNext x⟫) Ω)
    (hint_bu_gphi : IntegrableOn
      (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x,
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x⟫) Ω)
    (hint_phi_div : IntegrableOn
      (fun x ↦ (pNext x - pCurr x + ν * divVec uStar x) *
        divVec (bdf2DiffVec uNext uCurr uPrev) x) Ω)
    (hint_us_sq : IntegrableOn (fun x ↦ ‖uStar x‖ ^ 2) Ω)
    (hint_u1_sq : IntegrableOn (fun x ↦ ‖uNext x‖ ^ 2) Ω)
    (hint_us_u1_sq : IntegrableOn (fun x ↦ ‖uStar x - uNext x‖ ^ 2) Ω)
    (hint_u2_sq : IntegrableOn (fun x ↦ ‖extrap2Vec uCurr uNext x‖ ^ 2) Ω)
    (hint_u0_sq : IntegrableOn (fun x ↦ ‖uCurr x‖ ^ 2) Ω)
    (hint_u01_sq : IntegrableOn (fun x ↦ ‖extrap2Vec uPrev uCurr x‖ ^ 2) Ω)
    (hint_ud2_sq : IntegrableOn
      (fun x ↦ ‖uNext x - (2 : ℝ) • uCurr x + uPrev x‖ ^ 2) Ω)
    (hint_gh1 : IntegrableOn (fun x ↦ ‖gradScalar (hField pNext (gStep ν uStar gCurr)) x‖ ^ 2) Ω)
    (hint_gh0 : IntegrableOn (fun x ↦ ‖gradScalar (hField pCurr gCurr) x‖ ^ 2) Ω)
    (hint_u1_gh1 : IntegrableOn
      (fun x ↦ ⟪uNext x, gradScalar (hField pNext (gStep ν uStar gCurr)) x⟫) Ω)
    (hint_us_gh0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar (hField pCurr gCurr) x⟫) Ω)
    (hint_us_gp0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar pCurr x⟫) Ω)
    (hint_us_gg0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar gCurr x⟫) Ω)
    (hint_h1_div1 : IntegrableOn
      (fun x ↦ hField pNext (gStep ν uStar gCurr) x * divVec uNext x) Ω)
    (hint_g0_divus : IntegrableOn (fun x ↦ gCurr x * divVec uStar x) Ω)
    (hint_g1_sq : IntegrableOn (fun x ↦ (gStep ν uStar gCurr x) ^ 2) Ω)
    (hint_g0_sq : IntegrableOn (fun x ↦ (gCurr x) ^ 2) Ω)
    (hint_divus_sq : IntegrableOn (fun x ↦ (divVec uStar x) ^ 2) Ω)
    (hint_curl_us : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (gradVec uStar x j i - gradVec uStar x i j) ^ 2) Ω) :
    (1 / 2 : ℝ) * l2NormSqVec Ω uNext +
      (1 / 2 : ℝ) * l2NormSqVec Ω (extrap2Vec uCurr uNext) +
      (2 / 3 : ℝ) * dt ^ 2 * l2NormSqVec Ω (gradScalar (hField pNext (gStep ν uStar gCurr))) +
      dt * ν⁻¹ * l2NormSqScalar Ω (gStep ν uStar gCurr) +
      (3 / 2 : ℝ) * l2NormSqVec Ω (fun x ↦ uStar x - uNext x) +
      dt * ν * l2NormSqMat Ω (gradVec uStar) +
      dt * ν * curlNormSq Ω uStar +
      (1 / 2 : ℝ) * l2NormSqVec Ω (fun x ↦ uNext x - (2 : ℝ) • uCurr x + uPrev x) =
    (1 / 2 : ℝ) * l2NormSqVec Ω uCurr +
      (1 / 2 : ℝ) * l2NormSqVec Ω (extrap2Vec uPrev uCurr) +
      (2 / 3 : ℝ) * dt ^ 2 * l2NormSqVec Ω (gradScalar (hField pCurr gCurr)) +
      dt * ν⁻¹ * l2NormSqScalar Ω gCurr +
      2 * dt * lam * α *
        l2InnerVec Ω (convectVec uStar (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) -
      2 * dt * α *
        l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr)) uStar := by
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let wTil := extrap2Vec wPrev wCurr
  let buStar := bdf2DiffVec uStar uCurr uPrev
  have hlap := l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG huStar
    (huStar.of_le one_le_two) hint_lap_us (by simpa [sq] using hint_grad_us)
    (fun x hx ↦ by simp [hbnd_uStar x hx])
  rw [l2InnerMat_self] at hlap
  have hm_int : l2InnerVec Ω buStar uStar +
      2 * dt * α * l2InnerVec Ω (convectVec uTil uTil) uStar +
      2 * dt * ν * l2NormSqMat Ω (gradVec uStar) +
      2 * dt * l2InnerVec Ω (gradScalar pCurr) uStar =
      2 * dt * lam * α * l2InnerVec Ω (gradVecTransposeMul dTil wTil) uStar := by
    have hpt : ∀ x ∈ Ω,
        ⟪buStar x, uStar x⟫ +
          2 * dt * α * ⟪convectVec uTil uTil x, uStar x⟫ +
          2 * dt * ν * ⟪-laplacianVec uStar x, uStar x⟫ +
          2 * dt * ⟪gradScalar pCurr x, uStar x⟫ -
          2 * dt * lam * α * ⟪gradVecTransposeMul dTil wTil x, uStar x⟫ = 0 := by
      intro x hx
      have h0 : ⟪(1 / (2 * dt)) • buStar x + α • convectVec uTil uTil x -
          ν • laplacianVec uStar x + gradScalar pCurr x, uStar x⟫ =
          ⟪(lam * α) • gradVecTransposeMul dTil wTil x, uStar x⟫ :=
        congrArg (fun z ↦ ⟪z, uStar x⟫) (heq_uStar x hx)
      have hneg : -(ν • laplacianVec uStar x) = ν • (-laplacianVec uStar x) := by
        rw [← smul_neg]
      rw [sub_eq_add_neg _ (ν • laplacianVec uStar x), hneg,
        inner_add_left, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real] at h0
      have hmul : (2 * dt) *
          ((1 / (2 * dt)) * ⟪buStar x, uStar x⟫ + α * ⟪convectVec uTil uTil x, uStar x⟫ +
            ν * ⟪-laplacianVec uStar x, uStar x⟫ + ⟪gradScalar pCurr x, uStar x⟫ -
            lam * α * ⟪gradVecTransposeMul dTil wTil x, uStar x⟫) = 0 := by
        rw [sub_eq_zero.mpr h0, mul_zero]
      have hcancel : (2 * dt) * (1 / (2 * dt)) = 1 := by field_simp
      rw [mul_sub, mul_add, mul_add, mul_add, ← mul_assoc (2 * dt) (1 / (2 * dt)),
        hcancel, one_mul] at hmul
      linarith
    have hint0 : ∫ x in Ω,
        ((⟪buStar x, uStar x⟫ + 2 * dt * α * ⟪convectVec uTil uTil x, uStar x⟫ +
          2 * dt * ν * ⟪-laplacianVec uStar x, uStar x⟫ +
          2 * dt * ⟪gradScalar pCurr x, uStar x⟫) -
          2 * dt * lam * α * ⟪gradVecTransposeMul dTil wTil x, uStar x⟫) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hpt
    have h12 := hint_bu_us.add (hint_conv_us.const_mul (2 * dt * α))
    have h123 := h12.add (hint_lap_us.const_mul (2 * dt * ν))
    have h1234 := h123.add (hint_gp0_us.const_mul (2 * dt))
    dsimp only [buStar, uTil, dTil, wTil] at hint0
    rw [integral_sub
        (f := fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫ +
          2 * dt * α * ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x, uStar x⟫ +
          2 * dt * ν * ⟪-laplacianVec uStar x, uStar x⟫ +
          2 * dt * ⟪gradScalar pCurr x, uStar x⟫)
        (g := fun x ↦ 2 * dt * lam * α *
          ⟪gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x, uStar x⟫)
        h1234 (hint_stress_us.const_mul (2 * dt * lam * α)),
      integral_add
        (f := fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫ +
          2 * dt * α * ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x, uStar x⟫ +
          2 * dt * ν * ⟪-laplacianVec uStar x, uStar x⟫)
        (g := fun x ↦ 2 * dt * ⟪gradScalar pCurr x, uStar x⟫)
        h123 (hint_gp0_us.const_mul (2 * dt)),
      integral_add
        (f := fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫ +
          2 * dt * α * ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x, uStar x⟫)
        (g := fun x ↦ 2 * dt * ν * ⟪-laplacianVec uStar x, uStar x⟫)
        h12 (hint_lap_us.const_mul (2 * dt * ν)),
      integral_add
        (f := fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫)
        (g := fun x ↦ 2 * dt * α *
          ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x, uStar x⟫)
        hint_bu_us (hint_conv_us.const_mul (2 * dt * α)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hint0
    simp only [← l2InnerVec_def] at hint0
    rw [hlap] at hint0
    dsimp only [buStar, uTil, dTil, wTil]
    linarith
  have hsplit := pcsav_velocity_bdf2_split Ω hGG hdt heq_uNext hdiv_uNext hdiv_uCurr hdiv_uPrev
    hbnd_uNext hbnd_uCurr hbnd_uPrev huStar huNext huCurr huPrev hpNext hpCurr
    hint_bu_us hint_us_u hint_bu_u hint_bu_diff hint_bu_gphi hint_phi_div
    hint_us_sq hint_u1_sq hint_us_u1_sq hint_u2_sq hint_u0_sq hint_u01_sq hint_ud2_sq
  have hproj := pcsav_pressure_projection_identity Ω hGG hdt hν heq_uNext hdiv_uNext
    hbnd_uNext hbnd_uStar huStar huNext hpCurr hpNext hgCurr
    hint_u1_sq hint_us_sq hint_gh1 hint_gh0 hint_u1_gh1 hint_us_gh0 hint_us_gp0 hint_us_gg0
    hint_h1_div1 hint_g0_divus hint_g1_sq hint_g0_sq hint_divus_sq hint_curl_us hint_grad_us
  have hadj := l2InnerVec_convectVec_eq Ω uStar dTil wTil
  have hgp_symm : l2InnerVec Ω uStar (gradScalar pCurr) = l2InnerVec Ω (gradScalar pCurr) uStar :=
    l2InnerVec_comm Ω uStar (gradScalar pCurr)
  dsimp only [buStar, uTil, dTil, wTil] at hm_int hsplit hadj
  linear_combination hm_int - hsplit + hproj +
    (2 * dt) * hgp_symm - (2 * dt * lam * α) * hadj

/-- **Theorem 3.1 (`\label{pcsav-ectthm}`, `\eqref{2stenergy-ect}` repaired with $\gamma$)**:
Unconditional discrete energy dissipation law for the PCSAV-ECT scheme `Scheme 3.1`:
$$E^*(\mathbf{u}^{n+1}, \mathbf{d}^{n+1}, q^{n+1}, p^{n+1}, s^{n+1}) +
2\Delta t \lambda \gamma \|\mathbf{w}^{n+1}\|^2 +
\nu \Delta t \|\nabla \mathbf{u}_*^{n+1}\|^2 +
\nu \Delta t \|\nabla \times \mathbf{u}_*^{n+1}\|^2 +
\lambda \frac{2\Delta t}{T}|s^{n+1}|^2 \leq
E^*(\mathbf{u}^n, \mathbf{d}^n, q^n, p^n, s^n).$$ -/
theorem pcsav_ect_energy_stability
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν lam γ ε T tNext : ℝ}
    (hdt : dt ≠ 0) (hν : ν ≠ 0) (hlam : 0 < lam) (hε : ε ≠ 0)
    {uPrev uCurr dPrev dCurr : SpaceVec d → SpaceVec d}
    {pCurr : SpaceVec d → ℝ}
    {qPrev qCurr : SpaceVec d → ℝ}
    {wPrev wCurr : SpaceVec d → SpaceVec d}
    {sPrev sCurr : ℝ}
    {uStar uNext dNext : SpaceVec d → SpaceVec d}
    {pNext qNext : SpaceVec d → ℝ}
    {wNext : SpaceVec d → SpaceVec d}
    {sNext : ℝ}
    {gCurr : SpaceVec d → ℝ}
    (hstep : IsPCSAVECTStep Ω D dt ν lam γ ε T tNext
      uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
      uStar uNext dNext pNext qNext wNext sNext)
    (hdiv_uCurr : ∀ x ∈ Ω, divVec uCurr x = 0)
    (hdiv_uPrev : ∀ x ∈ Ω, divVec uPrev x = 0)
    (hbnd_uCurr : ∀ x ∈ frontier Ω, ∑ i : Fin d, uCurr x i * D.outwardNormal x i = 0)
    (hbnd_uPrev : ∀ x ∈ frontier Ω, ∑ i : Fin d, uPrev x i * D.outwardNormal x i = 0)
    (hbnd_dn : ∀ x ∈ frontier Ω,
      ∑ i : Fin d, (∑ j : Fin d, gradVec dNext x i j * D.outwardNormal x j) *
        bdf2DiffVec dNext dCurr dPrev x i = 0)
    (huStar : ContDiff ℝ 2 uStar)
    (huNext : ContDiff ℝ 1 uNext) (huCurr : ContDiff ℝ 1 uCurr) (huPrev : ContDiff ℝ 1 uPrev)
    (hdNext : ContDiff ℝ 2 dNext) (hdCurr : ContDiff ℝ 1 dCurr) (hdPrev : ContDiff ℝ 1 dPrev)
    (hpCurr : ContDiff ℝ 1 pCurr) (hpNext : ContDiff ℝ 1 pNext) (hgCurr : ContDiff ℝ 1 gCurr)
    (hint_bd_w : IntegrableOn (fun x ↦ ⟪bdf2DiffVec dNext dCurr dPrev x, wNext x⟫) Ω)
    (hint_conv_w : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wNext x⟫) Ω)
    (hint_w_sq : IntegrableOn (fun x ↦ ‖wNext x‖ ^ 2) Ω)
    (hint_d_lap1 : IntegrableOn
      (fun x ↦ ⟪-laplacianVec dNext x, bdf2DiffVec dNext dCurr dPrev x⟫) Ω)
    (hint_d_lap2 : IntegrableOn
      (fun x ↦ ∑ i, ∑ j, gradVec dNext x i j * gradVec (bdf2DiffVec dNext dCurr dPrev) x i j) Ω)
    (hint_qd : IntegrableOn
      (fun x ↦ qNext x * ⟪extrap2Vec dPrev dCurr x, bdf2DiffVec dNext dCurr dPrev x⟫) Ω)
    (hint_bq_q : IntegrableOn (fun x ↦ bdf2DiffScalarField qNext qCurr qPrev x * qNext x) Ω)
    (hint_gd1 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dNext x i j ^ 2) Ω)
    (hint_gd2 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec (extrap2Vec dCurr dNext) x i j ^ 2) Ω)
    (hint_gd0 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dCurr x i j ^ 2) Ω)
    (hint_gd01 : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec (extrap2Vec dPrev dCurr) x i j ^ 2) Ω)
    (hint_gdd : IntegrableOn
      (fun x ↦ ∑ i, ∑ j,
        (gradVec dNext x i j - 2 * gradVec dCurr x i j + gradVec dPrev x i j) ^ 2) Ω)
    (hint_q1 : IntegrableOn (fun x ↦ (qNext x) ^ 2) Ω)
    (hint_q2 : IntegrableOn (fun x ↦ (extrap2ScalarField qCurr qNext x) ^ 2) Ω)
    (hint_q0 : IntegrableOn (fun x ↦ (qCurr x) ^ 2) Ω)
    (hint_q01 : IntegrableOn (fun x ↦ (extrap2ScalarField qPrev qCurr x) ^ 2) Ω)
    (hint_qd2 : IntegrableOn (fun x ↦ (qNext x - 2 * qCurr x + qPrev x) ^ 2) Ω)
    (hint_bu_us : IntegrableOn (fun x ↦ ⟪bdf2DiffVec uStar uCurr uPrev x, uStar x⟫) Ω)
    (hint_conv_us : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x, uStar x⟫) Ω)
    (hint_lap_us : IntegrableOn (fun x ↦ ⟪-laplacianVec uStar x, uStar x⟫) Ω)
    (hint_grad_us : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec uStar x i j ^ 2) Ω)
    (hint_gp0_us : IntegrableOn (fun x ↦ ⟪gradScalar pCurr x, uStar x⟫) Ω)
    (hint_stress_us : IntegrableOn
      (fun x ↦ ⟪gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x,
        uStar x⟫) Ω)
    (hint_us_u : IntegrableOn (fun x ↦ ⟪uStar x - uNext x, uStar x⟫) Ω)
    (hint_bu_u : IntegrableOn (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x, uNext x⟫) Ω)
    (hint_bu_diff : IntegrableOn
      (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x, uStar x - uNext x⟫) Ω)
    (hint_bu_gphi : IntegrableOn
      (fun x ↦ ⟪bdf2DiffVec uNext uCurr uPrev x,
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x⟫) Ω)
    (hint_phi_div : IntegrableOn
      (fun x ↦ (pNext x - pCurr x + ν * divVec uStar x) *
        divVec (bdf2DiffVec uNext uCurr uPrev) x) Ω)
    (hint_us_sq : IntegrableOn (fun x ↦ ‖uStar x‖ ^ 2) Ω)
    (hint_u1_sq : IntegrableOn (fun x ↦ ‖uNext x‖ ^ 2) Ω)
    (hint_us_u1_sq : IntegrableOn (fun x ↦ ‖uStar x - uNext x‖ ^ 2) Ω)
    (hint_u2_sq : IntegrableOn (fun x ↦ ‖extrap2Vec uCurr uNext x‖ ^ 2) Ω)
    (hint_u0_sq : IntegrableOn (fun x ↦ ‖uCurr x‖ ^ 2) Ω)
    (hint_u01_sq : IntegrableOn (fun x ↦ ‖extrap2Vec uPrev uCurr x‖ ^ 2) Ω)
    (hint_ud2_sq : IntegrableOn
      (fun x ↦ ‖uNext x - (2 : ℝ) • uCurr x + uPrev x‖ ^ 2) Ω)
    (hint_gh1 : IntegrableOn (fun x ↦ ‖gradScalar (hField pNext (gStep ν uStar gCurr)) x‖ ^ 2) Ω)
    (hint_gh0 : IntegrableOn (fun x ↦ ‖gradScalar (hField pCurr gCurr) x‖ ^ 2) Ω)
    (hint_u1_gh1 : IntegrableOn
      (fun x ↦ ⟪uNext x, gradScalar (hField pNext (gStep ν uStar gCurr)) x⟫) Ω)
    (hint_us_gh0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar (hField pCurr gCurr) x⟫) Ω)
    (hint_us_gp0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar pCurr x⟫) Ω)
    (hint_us_gg0 : IntegrableOn (fun x ↦ ⟪uStar x, gradScalar gCurr x⟫) Ω)
    (hint_h1_div1 : IntegrableOn
      (fun x ↦ hField pNext (gStep ν uStar gCurr) x * divVec uNext x) Ω)
    (hint_g0_divus : IntegrableOn (fun x ↦ gCurr x * divVec uStar x) Ω)
    (hint_g1_sq : IntegrableOn (fun x ↦ (gStep ν uStar gCurr x) ^ 2) Ω)
    (hint_g0_sq : IntegrableOn (fun x ↦ (gCurr x) ^ 2) Ω)
    (hint_divus_sq : IntegrableOn (fun x ↦ (divVec uStar x) ^ 2) Ω)
    (hint_curl_us : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (gradVec uStar x j i - gradVec uStar x i j) ^ 2) Ω) :
    pcsavDiscreteEnergy Ω dt ν lam ε uCurr uNext dCurr dNext qCurr qNext sCurr sNext
        (gStep ν uStar gCurr) (hField pNext (gStep ν uStar gCurr)) +
      2 * dt * lam * γ * l2NormSqVec Ω wNext +
      ν * dt * l2NormSqMat Ω (gradVec uStar) +
      ν * dt * curlNormSq Ω uStar +
      lam * (2 * dt / T) * sNext ^ 2 ≤
    pcsavDiscreteEnergy Ω dt ν lam ε uPrev uCurr dPrev dCurr qPrev qCurr sPrev sCurr
      gCurr (hField pCurr gCurr) := by
  obtain ⟨heq_d, heq_w, heq_q, ⟨heq_uStar, hbnd_uStar⟩, heq_uNext,
    ⟨hdiv_uNext, hbnd_uNext⟩, heq_s⟩ := hstep
  have hep2 := pcsav_director_energy_identity Ω hGG (lam := lam) (γ := γ) (T := T) (tNext := tNext)
    hdt hε heq_d heq_w heq_q
    hdNext hdCurr hdPrev hbnd_dn
    hint_bd_w hint_conv_w hint_w_sq hint_d_lap1 hint_d_lap2 hint_qd hint_bq_q
    hint_gd1 hint_gd2 hint_gd0 hint_gd01 hint_gdd
    hint_q1 hint_q2 hint_q0 hint_q01 hint_qd2
  have hep5 := pcsav_ect_velocity_energy_identity Ω hGG (lam := lam) hdt hν heq_uStar hbnd_uStar
    heq_uNext hdiv_uNext hdiv_uCurr hdiv_uPrev hbnd_uNext hbnd_uCurr hbnd_uPrev
    huStar huNext huCurr huPrev hpCurr hpNext hgCurr
    hint_bu_us hint_conv_us hint_lap_us hint_grad_us hint_gp0_us hint_stress_us
    hint_us_u hint_bu_u hint_bu_diff hint_bu_gphi hint_phi_div
    hint_us_sq hint_u1_sq hint_us_u1_sq hint_u2_sq hint_u0_sq hint_u01_sq hint_ud2_sq
    hint_gh1 hint_gh0 hint_u1_gh1 hint_us_gh0 hint_us_gp0 hint_us_gg0
    hint_h1_div1 hint_g0_divus hint_g1_sq hint_g0_sq hint_divus_sq hint_curl_us
  have hep6 :
      (lam / 2) * sNext ^ 2 + (lam / 2) * (extrap2Real sCurr sNext) ^ 2 -
        (lam / 2) * sCurr ^ 2 - (lam / 2) * (extrap2Real sPrev sCurr) ^ 2 +
        (lam / 2) * (sNext - 2 * sCurr + sPrev) ^ 2 =
      -(2 * lam * dt / T) * sNext ^ 2 +
        2 * dt * lam * (sNext / savExp tNext T) *
          l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wNext -
        2 * dt * lam * (sNext / savExp tNext T) *
          l2InnerVec Ω (convectVec uStar (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) +
        2 * dt * (sNext / savExp tNext T) *
          l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr)) uStar := by
    have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
    have hmul := congrArg ((2 * dt * lam * sNext) * ·) heq_s
    have hc : (2 * dt * lam * sNext) * ((1 / (2 * dt)) * bdf2DiffReal sNext sCurr sPrev) =
        lam * ((3 * sNext - 4 * sCurr + sPrev) * sNext) := by
      simp only [bdf2DiffReal_def]; field_simp
    have hb := scalar_bdf2_mul_self sNext sCurr sPrev
    rw [hc, hb] at hmul
    simp only [extrap2Real_def]
    have hrhs : (2 * dt * lam * sNext) *
        (-(sNext / T) + (1 / savExp tNext T) *
          (l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wNext -
            l2InnerVec Ω (convectVec uStar (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr)) +
          (1 / (lam * savExp tNext T)) *
            l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr)) uStar) =
        -(2 * lam * dt / T) * sNext ^ 2 +
          2 * dt * lam * (sNext / savExp tNext T) *
            l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wNext -
          2 * dt * lam * (sNext / savExp tNext T) *
            l2InnerVec Ω (convectVec uStar (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) +
          2 * dt * (sNext / savExp tNext T) *
            l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr)) uStar := by
      have hlam_ne := hlam.ne'
      field_simp
      ring
    rw [hrhs] at hmul
    linarith
  have hnonneg1 : 0 ≤ (lam / 2) *
      l2NormSqMat Ω (fun x i j ↦ gradVec dNext x i j - 2 * gradVec dCurr x i j +
        gradVec dPrev x i j) :=
    mul_nonneg (by positivity) (l2NormSqMat_nonneg Ω _)
  have hnonneg2 : 0 ≤ (lam * ε ^ 2 / 4) *
      l2NormSqScalar Ω (fun x ↦ qNext x - 2 * qCurr x + qPrev x) :=
    mul_nonneg (by positivity) (l2NormSqScalar_nonneg Ω _)
  have hnonneg3 : 0 ≤ (3 / 2 : ℝ) * l2NormSqVec Ω (fun x ↦ uStar x - uNext x) :=
    mul_nonneg (by positivity) (l2NormSqVec_nonneg Ω _)
  have hnonneg4 : 0 ≤ (1 / 2 : ℝ) *
      l2NormSqVec Ω (fun x ↦ uNext x - (2 : ℝ) • uCurr x + uPrev x) :=
    mul_nonneg (by positivity) (l2NormSqVec_nonneg Ω _)
  have hnonneg5 : 0 ≤ (lam / 2) * (sNext - 2 * sCurr + sPrev) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  simp only [pcsavDiscreteEnergy_def]
  simp only [mul_comm dt ν⁻¹, mul_comm dt ν] at hep5
  have hs_term : (2 * lam * dt / T) * sNext ^ 2 = lam * (2 * dt / T) * sNext ^ 2 := by ring
  linarith

/-- Scalar SAV linear system coefficient $A^{n+1}$ for PCSAV-ECT (`\eqref{2stAn+1-ect}`). -/
def pcsavECTCoeffA (dt lam T tNext : ℝ)
    (uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve : SpaceVec d → SpaceVec d) : ℝ :=
  (3 / (2 * dt) + 1 / T) * (savExp tNext T) ^ 2 -
    l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wBreve +
    l2InnerVec Ω (convectVec uStarBreve (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) -
    (1 / lam) *
      l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr)) uStarBreve

/-- Unfolding lemma for `pcsavECTCoeffA`. -/
theorem pcsavECTCoeffA_def (dt lam T tNext : ℝ)
    (uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve : SpaceVec d → SpaceVec d) :
    pcsavECTCoeffA Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve =
      (3 / (2 * dt) + 1 / T) * (savExp tNext T) ^ 2 -
        l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wBreve +
        l2InnerVec Ω (convectVec uStarBreve (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) -
        (1 / lam) *
          l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr))
            uStarBreve := rfl

/-- Scalar SAV linear system right-hand side $B^{n+1}$ for PCSAV-ECT (Section 3, Step 5). -/
def pcsavECTCoeffB (dt lam T tNext : ℝ)
    (uPrev uCurr dPrev dCurr wPrev wCurr : SpaceVec d → SpaceVec d)
    (sPrev sCurr : ℝ)
    (uStarHat wHat : SpaceVec d → SpaceVec d) : ℝ :=
  (2 * sCurr / dt - sPrev / (2 * dt)) * savExp tNext T +
    l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wHat -
    l2InnerVec Ω (convectVec uStarHat (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) +
    (1 / lam) *
      l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr)) uStarHat

/-- Unfolding lemma for `pcsavECTCoeffB`. -/
theorem pcsavECTCoeffB_def (dt lam T tNext : ℝ)
    (uPrev uCurr dPrev dCurr wPrev wCurr : SpaceVec d → SpaceVec d)
    (sPrev sCurr : ℝ)
    (uStarHat wHat : SpaceVec d → SpaceVec d) :
    pcsavECTCoeffB Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr sPrev sCurr
        uStarHat wHat =
      (2 * sCurr / dt - sPrev / (2 * dt)) * savExp tNext T +
        l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr)) wHat -
        l2InnerVec Ω (convectVec uStarHat (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) +
        (1 / lam) *
          l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr))
            uStarHat := rfl

/-- Decoupled PCSAV-ECT subproblems Steps 1–5 (`\eqref{PCSAV-ECT Subproblems 3}`–
`\eqref{2stAn+1-ect}`, with the BDF2 numerator $3\hat{\mathbf{u}}_*^{n+1} - 4\mathbf{u}^n +
\mathbf{u}^{n-1}$ repaired in Step 2). -/
def IsPCSAVECTDecoupledStep (D : GaussGreenBundle d) (dt ν lam γ ε T tNext : ℝ)
    (uPrev uCurr dPrev dCurr : SpaceVec d → SpaceVec d)
    (pCurr : SpaceVec d → ℝ)
    (qPrev qCurr : SpaceVec d → ℝ)
    (wPrev wCurr : SpaceVec d → SpaceVec d)
    (sPrev sCurr : ℝ)
    (dHat dBreve uStarHat uStarBreve uHat uBreve : SpaceVec d → SpaceVec d)
    (pHat pBreve : SpaceVec d → ℝ)
    (wHat wBreve : SpaceVec d → SpaceVec d)
    (kNext : ℝ) : Prop :=
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let wTil := extrap2Vec wPrev wCurr
  (∀ x ∈ Ω,
    (1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x - γ • laplacianVec dHat x +
      ((γ / 3) * (4 * qCurr x - qPrev x)) • dTil x +
      ((2 * γ / (3 * ε ^ 2)) * ⟪dTil x, bdf2DiffVec dHat dCurr dPrev x⟫) • dTil x = 0) ∧
  (∀ x ∈ Ω,
    (3 / (2 * dt)) • dBreve x + convectVec uTil dTil x - γ • laplacianVec dBreve x +
      ((2 * γ / ε ^ 2) * ⟪dTil x, dBreve x⟫) • dTil x = 0) ∧
  ((∀ x ∈ Ω,
    (1 / (2 * dt)) • bdf2DiffVec uStarHat uCurr uPrev x - ν • laplacianVec uStarHat x +
      gradScalar pCurr x = 0) ∧
    (∀ x ∈ frontier Ω, uStarHat x = 0)) ∧
  ((∀ x ∈ Ω,
    (3 / (2 * dt)) • uStarBreve x + convectVec uTil uTil x - ν • laplacianVec uStarBreve x =
      lam • gradVecTransposeMul dTil wTil x) ∧
    (∀ x ∈ frontier Ω, uStarBreve x = 0)) ∧
  ((∀ x ∈ Ω,
    (3 : ℝ) • uHat x - (3 : ℝ) • uStarHat x +
      (2 * dt) • gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x = 0) ∧
    (∀ x ∈ Ω, divVec uHat x = 0) ∧
    (∀ x ∈ frontier Ω, ∑ i : Fin d, uHat x i * D.outwardNormal x i = 0)) ∧
  ((∀ x ∈ Ω,
    (3 : ℝ) • uBreve x - (3 : ℝ) • uStarBreve x +
      (2 * dt) • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x = 0) ∧
    (∀ x ∈ Ω, divVec uBreve x = 0) ∧
    (∀ x ∈ frontier Ω, ∑ i : Fin d, uBreve x i * D.outwardNormal x i = 0)) ∧
  (∀ x ∈ Ω,
    wHat x = -(1 / γ) • ((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x)) ∧
  (∀ x ∈ Ω,
    wBreve x = -(1 / γ) • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x)) ∧
  pcsavECTCoeffA Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve * kNext =
    pcsavECTCoeffB Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr sPrev sCurr uStarHat wHat

/-- Nonnegativity of the velocity-convection decoupled contribution in PCSAV-ECT
(`\eqref{tmp4-ect}`):
$\left(\breve{\mathbf{u}}_*^{n+1}\cdot\nabla\tilde{\mathbf{d}}^{n+1},
\tilde{\mathbf{w}}^{n+1}\right) -
\frac{1}{\lambda}\left(\tilde{\mathbf{u}}^{n+1}\cdot\nabla\tilde{\mathbf{u}}^{n+1},
\breve{\mathbf{u}}_*^{n+1}\right) =
\frac{3}{2\lambda\Delta t}\|\breve{\mathbf{u}}_*^{n+1}\|^2 +
\frac{\nu}{\lambda}\|\nabla\breve{\mathbf{u}}_*^{n+1}\|^2 \ge 0$. -/
theorem pcsav_ect_velocity_decoupled_term_nonneg
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν lam : ℝ} (hdt : 0 < dt) (hν : 0 ≤ ν) (hlam : 0 < lam)
    {uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve : SpaceVec d → SpaceVec d}
    (huStarBreve_eq : ∀ x ∈ Ω,
      (3 / (2 * dt)) • uStarBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x -
        ν • laplacianVec uStarBreve x =
      lam • gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x)
    (hbnd_uStarBreve : ∀ x ∈ frontier Ω, uStarBreve x = 0)
    (huStarBreve : ContDiff ℝ 2 uStarBreve)
    (hint_us_sq : IntegrableOn (fun x ↦ ‖uStarBreve x‖ ^ 2) Ω)
    (hint_conv_us : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x,
        uStarBreve x⟫) Ω)
    (hint_lap_us : IntegrableOn (fun x ↦ ⟪-laplacianVec uStarBreve x, uStarBreve x⟫) Ω)
    (hint_grad_us : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec uStarBreve x i j ^ 2) Ω)
    (hint_stress_us : IntegrableOn
      (fun x ↦ ⟪gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x,
        uStarBreve x⟫) Ω) :
    0 ≤ l2InnerVec Ω (convectVec uStarBreve (extrap2Vec dPrev dCurr)) (extrap2Vec wPrev wCurr) -
      (1 / lam) *
        l2InnerVec Ω (convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr))
          uStarBreve := by
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let wTil := extrap2Vec wPrev wCurr
  have hlap := l2InnerVec_neg_laplacianVec_eq_l2InnerMat_gradVec hGG huStarBreve
    (huStarBreve.of_le one_le_two) hint_lap_us (by simpa [sq] using hint_grad_us)
    (fun x hx ↦ by simp [hbnd_uStarBreve x hx])
  rw [l2InnerMat_self] at hlap
  have hpt : ∀ x ∈ Ω,
      (3 / (2 * dt)) * ‖uStarBreve x‖ ^ 2 +
        ⟪convectVec uTil uTil x, uStarBreve x⟫ +
        ν * ⟪-laplacianVec uStarBreve x, uStarBreve x⟫ -
        lam * ⟪gradVecTransposeMul dTil wTil x, uStarBreve x⟫ = 0 := by
    intro x hx
    have h0 : ⟪(3 / (2 * dt)) • uStarBreve x + convectVec uTil uTil x -
        ν • laplacianVec uStarBreve x, uStarBreve x⟫ =
        ⟪lam • gradVecTransposeMul dTil wTil x, uStarBreve x⟫ :=
      congrArg (fun z ↦ ⟪z, uStarBreve x⟫) (huStarBreve_eq x hx)
    have hneg : -(ν • laplacianVec uStarBreve x) = ν • (-laplacianVec uStarBreve x) := by
      rw [← smul_neg]
    rw [sub_eq_add_neg _ (ν • laplacianVec uStarBreve x), hneg,
      inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at h0
    linarith
  have h0 : ∫ x in Ω,
      ((3 / (2 * dt)) * ‖uStarBreve x‖ ^ 2 + ⟪convectVec uTil uTil x, uStarBreve x⟫ +
        ν * ⟪-laplacianVec uStarBreve x, uStarBreve x⟫ -
        lam * ⟪gradVecTransposeMul dTil wTil x, uStarBreve x⟫) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hpt
  have h12 := (hint_us_sq.const_mul (3 / (2 * dt))).add hint_conv_us
  have h123 := h12.add (hint_lap_us.const_mul ν)
  dsimp only [uTil, dTil, wTil] at h0
  rw [integral_sub
      (f := fun x ↦ (3 / (2 * dt)) * ‖uStarBreve x‖ ^ 2 +
        ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x, uStarBreve x⟫ +
        ν * ⟪-laplacianVec uStarBreve x, uStarBreve x⟫)
      (g := fun x ↦ lam * ⟪gradVecTransposeMul (extrap2Vec dPrev dCurr)
        (extrap2Vec wPrev wCurr) x, uStarBreve x⟫)
      h123 (hint_stress_us.const_mul lam),
    integral_add
      (f := fun x ↦ (3 / (2 * dt)) * ‖uStarBreve x‖ ^ 2 +
        ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x, uStarBreve x⟫)
      (g := fun x ↦ ν * ⟪-laplacianVec uStarBreve x, uStarBreve x⟫)
      h12 (hint_lap_us.const_mul ν),
    integral_add
      (f := fun x ↦ (3 / (2 * dt)) * ‖uStarBreve x‖ ^ 2)
      (g := fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x, uStarBreve x⟫)
      (hint_us_sq.const_mul (3 / (2 * dt))) hint_conv_us,
    integral_const_mul, integral_const_mul, integral_const_mul] at h0
  simp only [← l2NormSqVec_def, ← l2InnerVec_def] at h0
  rw [hlap] at h0
  have hadj := l2InnerVec_convectVec_eq Ω uStarBreve dTil wTil
  have hn1 : 0 ≤ (3 / (2 * dt)) * l2NormSqVec Ω uStarBreve :=
    mul_nonneg (by positivity) (l2NormSqVec_nonneg Ω uStarBreve)
  have hn2 : 0 ≤ ν * l2NormSqMat Ω (gradVec uStarBreve) :=
    mul_nonneg hν (l2NormSqMat_nonneg Ω (gradVec uStarBreve))
  have hlam_prod : 0 ≤ lam *
      (l2InnerVec Ω (convectVec uStarBreve dTil) wTil -
        (1 / lam) * l2InnerVec Ω (convectVec uTil uTil) uStarBreve) := by
    have hlam_ne := hlam.ne'
    have hcancel : lam * ((1 / lam) * l2InnerVec Ω (convectVec uTil uTil) uStarBreve) =
        l2InnerVec Ω (convectVec uTil uTil) uStarBreve := by field_simp
    rw [mul_sub, hcancel, hadj]
    linarith
  exact nonneg_of_mul_nonneg_right hlam_prod hlam

/-- Positivity of $A^{n+1} > 0$ (`\eqref{2stAn+1-ect}`) for PCSAV-ECT. -/
theorem pcsav_ect_coeffA_pos
    {D : GaussGreenBundle d} (hGG : IsGaussGreenBoundaryDomain Ω D)
    {dt ν lam γ ε T tNext : ℝ}
    (hdt : 0 < dt) (hν : 0 ≤ ν) (hlam : 0 < lam) (hγ : 0 < γ) (hT : 0 < T)
    {uPrev uCurr dPrev dCurr wPrev wCurr dBreve wBreve uStarBreve : SpaceVec d → SpaceVec d}
    (hdBreve_eq : ∀ x ∈ Ω,
      (3 / (2 * dt)) • dBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x -
        γ • laplacianVec dBreve x +
        ((2 * γ / ε ^ 2) * ⟪extrap2Vec dPrev dCurr x, dBreve x⟫) •
          extrap2Vec dPrev dCurr x = 0)
    (hwBreve_eq : ∀ x ∈ Ω,
      wBreve x = -(1 / γ) • ((3 / (2 * dt)) • dBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x))
    (huStarBreve_eq : ∀ x ∈ Ω,
      (3 / (2 * dt)) • uStarBreve x +
        convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x -
        ν • laplacianVec uStarBreve x =
      lam • gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x)
    (hbnd_dn : ∀ x ∈ frontier Ω,
      ∑ i : Fin d, (∑ j : Fin d, gradVec dBreve x i j * D.outwardNormal x j) * dBreve x i = 0)
    (hbnd_uStarBreve : ∀ x ∈ frontier Ω, uStarBreve x = 0)
    (hdBreve : ContDiff ℝ 2 dBreve)
    (huStarBreve : ContDiff ℝ 2 uStarBreve)
    (hint_w_sq : IntegrableOn (fun x ↦ ‖wBreve x‖ ^ 2) Ω)
    (hint_db_w : IntegrableOn (fun x ↦ ⟪dBreve x, wBreve x⟫) Ω)
    (hint_conv_w : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wBreve x⟫) Ω)
    (hint_lap_db : IntegrableOn (fun x ↦ ⟪-laplacianVec dBreve x, dBreve x⟫) Ω)
    (hint_grad_db : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec dBreve x i j ^ 2) Ω)
    (hint_proj_sq : IntegrableOn
      (fun x ↦ ⟪extrap2Vec dPrev dCurr x, dBreve x⟫ ^ 2) Ω)
    (hint_us_sq : IntegrableOn (fun x ↦ ‖uStarBreve x‖ ^ 2) Ω)
    (hint_conv_us : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x,
        uStarBreve x⟫) Ω)
    (hint_lap_us : IntegrableOn (fun x ↦ ⟪-laplacianVec uStarBreve x, uStarBreve x⟫) Ω)
    (hint_grad_us : IntegrableOn (fun x ↦ ∑ i, ∑ j, gradVec uStarBreve x i j ^ 2) Ω)
    (hint_stress_us : IntegrableOn
      (fun x ↦ ⟪gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x,
        uStarBreve x⟫) Ω) :
    0 < pcsavECTCoeffA Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve := by
  have hd_nonneg := pcsav_director_decoupled_term_nonneg Ω hGG hdt hγ
    hdBreve_eq hwBreve_eq hdBreve hbnd_dn
    hint_w_sq hint_db_w hint_conv_w hint_lap_db hint_grad_db hint_proj_sq
  have hu_nonneg := pcsav_ect_velocity_decoupled_term_nonneg Ω hGG hdt hν hlam
    huStarBreve_eq hbnd_uStarBreve huStarBreve
    hint_us_sq hint_conv_us hint_lap_us hint_grad_us hint_stress_us
  have hexp_pos : 0 < (savExp tNext T) ^ 2 := sq_pos_of_pos (savExp_pos tNext T)
  have hlead_pos : 0 < (3 / (2 * dt) + 1 / T) * (savExp tNext T) ^ 2 :=
    mul_pos (by positivity) hexp_pos
  simp only [pcsavECTCoeffA]
  linarith

/-- Unique solvability of $A^{n+1} K^{n+1} = B^{n+1}$ (`\eqref{2stK^n+1-ect}`) for PCSAV-ECT. -/
theorem pcsav_ect_existsUnique_kNext
    {dt lam T tNext : ℝ}
    {uPrev uCurr dPrev dCurr wPrev wCurr uStarHat uStarBreve wHat wBreve : SpaceVec d → SpaceVec d}
    {sPrev sCurr : ℝ}
    (hA :
      pcsavECTCoeffA Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve ≠ 0) :
    ∃! kNext : ℝ,
      pcsavECTCoeffA Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve *
          kNext =
        pcsavECTCoeffB Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr sPrev sCurr
          uStarHat wHat := by
  refine ⟨pcsavECTCoeffB Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr sPrev sCurr
        uStarHat wHat /
      pcsavECTCoeffA Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve,
    mul_div_cancel₀ _ hA, ?_⟩
  intro y hy
  rw [eq_div_iff hA]
  linarith

/-- Exact recombination equivalence for PCSAV-ECT (`IsPCSAVECTDecoupledStep` implies
`IsPCSAVECTStep`). -/
theorem pcsav_ect_decoupled_implies_coupled
    {D : GaussGreenBundle d}
    {dt ν lam γ ε T tNext : ℝ} (hdt : dt ≠ 0) (hlam : lam ≠ 0) (hγ : γ ≠ 0)
    {uPrev uCurr dPrev dCurr : SpaceVec d → SpaceVec d}
    {pCurr : SpaceVec d → ℝ}
    {qPrev qCurr : SpaceVec d → ℝ}
    {wPrev wCurr : SpaceVec d → SpaceVec d}
    {sPrev sCurr : ℝ}
    {dHat dBreve uStarHat uStarBreve uHat uBreve : SpaceVec d → SpaceVec d}
    {pHat pBreve : SpaceVec d → ℝ}
    {wHat wBreve : SpaceVec d → SpaceVec d}
    {kNext : ℝ}
    (hdec : IsPCSAVECTDecoupledStep Ω D dt ν lam γ ε T tNext
      uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
      dHat dBreve uStarHat uStarBreve uHat uBreve pHat pBreve wHat wBreve kNext)
    (hdHat : ContDiff ℝ 2 dHat) (hdBreve : ContDiff ℝ 2 dBreve)
    (huStarHat : ContDiff ℝ 2 uStarHat) (huStarBreve : ContDiff ℝ 2 uStarBreve)
    (huHat : ContDiff ℝ 1 uHat) (huBreve : ContDiff ℝ 1 uBreve)
    (hpHat : ContDiff ℝ 1 pHat) (hpBreve : ContDiff ℝ 1 pBreve)
    (hpCurr : ContDiff ℝ 1 pCurr)
    (hint_conv_wHat : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wHat x⟫) Ω)
    (hint_conv_wBreve : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec dPrev dCurr) x, wBreve x⟫) Ω)
    (hint_usHat_wTil : IntegrableOn
      (fun x ↦ ⟪convectVec uStarHat (extrap2Vec dPrev dCurr) x, extrap2Vec wPrev wCurr x⟫) Ω)
    (hint_usBreve_wTil : IntegrableOn
      (fun x ↦ ⟪convectVec uStarBreve (extrap2Vec dPrev dCurr) x, extrap2Vec wPrev wCurr x⟫) Ω)
    (hint_conv_uHat : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x, uStarHat x⟫) Ω)
    (hint_conv_uBreve : IntegrableOn
      (fun x ↦ ⟪convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x,
        uStarBreve x⟫) Ω) :
    IsPCSAVECTStep Ω D dt ν lam γ ε T tNext
      uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
      (recombineVec uStarHat uStarBreve kNext)
      (recombineVec uHat uBreve kNext)
      (recombineVec dHat dBreve kNext)
      (recombineScalar pHat pBreve kNext)
      (qFromDirector ε qPrev qCurr dPrev dCurr (recombineVec dHat dBreve kNext))
      (recombineVec wHat wBreve kNext)
      (savExp tNext T * kNext) := by
  obtain ⟨hd1, hd2, ⟨huS1, hbndS1⟩, ⟨huS2, hbndS2⟩, ⟨hu1, hdiv1, hbnd1⟩,
    ⟨hu2, hdiv2, hbnd2⟩, hw1, hw2, hk⟩ := hdec
  let uTil := extrap2Vec uPrev uCurr
  let dTil := extrap2Vec dPrev dCurr
  let wTil := extrap2Vec wPrev wCurr
  let dNext := recombineVec dHat dBreve kNext
  let uStar := recombineVec uStarHat uStarBreve kNext
  let uNext := recombineVec uHat uBreve kNext
  let pNext := recombineScalar pHat pBreve kNext
  let wNext := recombineVec wHat wBreve kNext
  let sNext := savExp tNext T * kNext
  let qNext := qFromDirector ε qPrev qCurr dPrev dCurr dNext
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  have hα : sNext / savExp tNext T = kNext := by
    simp only [sNext]
    exact mul_div_cancel_left₀ kNext (savExp_ne_zero tNext T)
  have heq_d : ∀ x ∈ Ω,
      (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
        (sNext / savExp tNext T) • convectVec uTil dTil x + γ • wNext x = 0 := by
    intro x hx
    rw [hα]
    have hbd : bdf2DiffVec dNext dCurr dPrev x =
        bdf2DiffVec dHat dCurr dPrev x + (3 * kNext) • dBreve x :=
      bdf2DiffVec_recombineVec dHat dBreve dCurr dPrev kNext x
    have hw_comb : γ • wNext x =
        -((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x +
          kNext • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x)) := by
      simp only [wNext, recombineVec_def, hw1 x hx, hw2 x hx]
      have hc : γ * (1 / γ) = 1 := by field_simp
      calc γ • (-(1 / γ) • ((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x) +
            kNext • (-(1 / γ) • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x)))
        _ = -(γ * (1 / γ)) • ((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x) -
              (kNext * (γ * (1 / γ))) • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x) := by
            module
        _ = -((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x +
              kNext • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x)) := by
            rw [hc]; module
    rw [hbd, hw_comb]
    have hsc : (1 / (2 * dt)) • ((3 * kNext) • dBreve x) =
        kNext • ((3 / (2 * dt)) • dBreve x) := by
      rw [smul_smul, smul_smul]
      congr 1; ring
    rw [smul_add, hsc]
    module
  refine ⟨heq_d, ?_, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    have h1 := hd1 x hx
    have h2 := hd2 x hx
    have heq_d_x := heq_d x hx
    rw [hα] at heq_d_x
    have hw_from_d : γ • wNext x =
        -((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
          kNext • convectVec uTil dTil x) := by
      calc γ • wNext x
        _ = ((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x + γ • wNext x) -
            ((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x) := by module
        _ = -((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x) := by rw [heq_d_x, zero_sub]
    have hlap_comb : laplacianVec dNext x =
        laplacianVec dHat x + kNext • laplacianVec dBreve x :=
      laplacianVec_recombineVec hdHat hdBreve kNext x
    have hbd_comb : bdf2DiffVec dNext dCurr dPrev x =
        bdf2DiffVec dHat dCurr dPrev x + (3 * kNext) • dBreve x :=
      bdf2DiffVec_recombineVec dHat dBreve dCurr dPrev kNext x
    have h_inner_comb : ⟪dTil x, bdf2DiffVec dNext dCurr dPrev x⟫ =
        ⟪dTil x, bdf2DiffVec dHat dCurr dPrev x⟫ +
          (3 * kNext) * ⟪dTil x, dBreve x⟫ := by
      rw [hbd_comb, inner_add_right, real_inner_smul_right]
    have hq_expand : (γ * qNext x) • dTil x =
        (((γ / 3) * (4 * qCurr x - qPrev x)) • dTil x +
          ((2 * γ / (3 * ε ^ 2)) * ⟪dTil x, bdf2DiffVec dHat dCurr dPrev x⟫) • dTil x) +
        kNext • (((2 * γ / ε ^ 2) * ⟪dTil x, dBreve x⟫) • dTil x) := by
      have h_ic : ⟪extrap2Vec dPrev dCurr x, bdf2DiffVec dNext dCurr dPrev x⟫ =
          ⟪dTil x, bdf2DiffVec dHat dCurr dPrev x⟫ +
            (3 * kNext) * ⟪dTil x, dBreve x⟫ := h_inner_comb
      simp only [qNext, qFromDirector_def, h_ic, smul_smul, ← add_smul]
      congr 1; ring
    have hcomb_eq : (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
        kNext • convectVec uTil dTil x - γ • laplacianVec dNext x +
        (γ * qNext x) • dTil x = 0 := by
      calc (1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
            kNext • convectVec uTil dTil x - γ • laplacianVec dNext x +
            (γ * qNext x) • dTil x
        _ = ((1 / (2 * dt)) • bdf2DiffVec dHat dCurr dPrev x - γ • laplacianVec dHat x +
              ((γ / 3) * (4 * qCurr x - qPrev x)) • dTil x +
              ((2 * γ / (3 * ε ^ 2)) * ⟪dTil x, bdf2DiffVec dHat dCurr dPrev x⟫) • dTil x) +
            kNext • ((3 / (2 * dt)) • dBreve x + convectVec uTil dTil x -
              γ • laplacianVec dBreve x +
              ((2 * γ / ε ^ 2) * ⟪dTil x, dBreve x⟫) • dTil x) := by
            rw [hbd_comb, hlap_comb, hq_expand]
            have hsc : (1 / (2 * dt)) • ((3 * kNext) • dBreve x) =
                kNext • ((3 / (2 * dt)) • dBreve x) := by
              rw [smul_smul, smul_smul]; congr 1; ring
            rw [smul_add, hsc]
            module
        _ = 0 + kNext • 0 := by rw [h1, h2]
        _ = 0 := by simp
    have hγw : γ • wNext x = γ • (-laplacianVec dNext x + qNext x • dTil x) := by
      calc γ • wNext x
        _ = -((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x) := hw_from_d
        _ = ((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x - γ • laplacianVec dNext x +
              (γ * qNext x) • dTil x) -
            ((1 / (2 * dt)) • bdf2DiffVec dNext dCurr dPrev x +
              kNext • convectVec uTil dTil x) := by rw [hcomb_eq, zero_sub]
        _ = γ • (-laplacianVec dNext x + qNext x • dTil x) := by module
    exact smul_right_injective (SpaceVec d) hγ hγw
  · intro x _
    simp only [qFromDirector_def, bdf2DiffScalarField_def, inner_smul_right]
    field_simp
    ring
  · intro x hx
    rw [hα]
    have hbd : bdf2DiffVec uStar uCurr uPrev x =
        bdf2DiffVec uStarHat uCurr uPrev x + (3 * kNext) • uStarBreve x :=
      bdf2DiffVec_recombineVec uStarHat uStarBreve uCurr uPrev kNext x
    have hlap : laplacianVec uStar x =
        laplacianVec uStarHat x + kNext • laplacianVec uStarBreve x :=
      laplacianVec_recombineVec huStarHat huStarBreve kNext x
    have h1 := huS1 x hx
    have h2 := huS2 x hx
    have hsc : (1 / (2 * dt)) • ((3 * kNext) • uStarBreve x) =
        kNext • ((3 / (2 * dt)) • uStarBreve x) := by
      rw [smul_smul, smul_smul]; congr 1; ring
    calc (1 / (2 * dt)) • bdf2DiffVec uStar uCurr uPrev x + kNext • convectVec uTil uTil x -
          ν • laplacianVec uStar x + gradScalar pCurr x
      _ = ((1 / (2 * dt)) • bdf2DiffVec uStarHat uCurr uPrev x - ν • laplacianVec uStarHat x +
            gradScalar pCurr x) +
          kNext • ((3 / (2 * dt)) • uStarBreve x + convectVec uTil uTil x -
            ν • laplacianVec uStarBreve x) := by
          rw [hbd, hlap, smul_add, hsc]
          module
      _ = 0 + kNext • (lam • gradVecTransposeMul dTil wTil x) := by rw [h1, h2]
      _ = (lam * kNext) • gradVecTransposeMul dTil wTil x := by module
  · intro x hx
    simp only [recombineVec_def, hbndS1 x hx, hbndS2 x hx, smul_zero, add_zero]
  · intro x hx
    have h1 := hu1 x hx
    have h2 := hu2 x hx
    have hdiv_cd1 : ContDiff ℝ 1 (divVec uStarHat) := contDiff_divVec huStarHat
    have hdiv_cd2 : ContDiff ℝ 1 (divVec uStarBreve) := contDiff_divVec huStarBreve
    have hgrad_comb :
        gradScalar (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) x =
          gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x +
            kNext • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x := by
      have heq_fn : (fun y ↦ pNext y - pCurr y + ν * divVec uStar y) =
          recombineScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y)
            (fun y ↦ pBreve y + ν * divVec uStarBreve y) kNext := by
        ext y
        simp only [pNext, uStar, recombineScalar_def,
          divVec_recombineVec (huStarHat.of_le one_le_two) (huStarBreve.of_le one_le_two) kNext y]
        ring
      rw [heq_fn]
      exact gradScalar_recombineScalar ((hpHat.sub hpCurr).add (hdiv_cd1.const_smul ν))
        (hpBreve.add (hdiv_cd2.const_smul ν)) kNext x
    have hmul : (1 / (2 * dt)) •
        (((3 : ℝ) • uHat x - (3 : ℝ) • uStarHat x +
            (2 * dt) • gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x) +
          kNext • ((3 : ℝ) • uBreve x - (3 : ℝ) • uStarBreve x +
            (2 * dt) • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x)) = 0 := by
      rw [h1, h2]; simp
    have hsc : (1 / (2 * dt)) • ((2 * dt) •
        (gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x +
          kNext • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x)) =
        gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x +
          kNext • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x := by
      rw [smul_smul]
      have hc : (1 / (2 * dt)) * (2 * dt) = 1 := by field_simp
      rw [hc, one_smul]
    rw [hgrad_comb, ← hsc]
    calc (1 / (2 * dt)) • ((3 : ℝ) • uNext x - (3 : ℝ) • uStar x) +
          (1 / (2 * dt)) • ((2 * dt) •
            (gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x +
              kNext • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x))
      _ = (1 / (2 * dt)) •
            (((3 : ℝ) • uHat x - (3 : ℝ) • uStarHat x +
                (2 * dt) • gradScalar (fun y ↦ pHat y - pCurr y + ν * divVec uStarHat y) x) +
              kNext • ((3 : ℝ) • uBreve x - (3 : ℝ) • uStarBreve x +
                (2 * dt) • gradScalar (fun y ↦ pBreve y + ν * divVec uStarBreve y) x)) := by
          simp only [uNext, uStar, recombineVec_def]
          rw [← smul_add]
          congr 1
          module
      _ = 0 := hmul
  · intro x hx
    rw [divVec_recombineVec huHat huBreve kNext x, hdiv1 x hx, hdiv2 x hx, mul_zero, add_zero]
  · intro x hx
    simp only [recombineVec_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin d, (uHat x i + kNext * uBreve x i) * D.outwardNormal x i =
        (∑ i : Fin d, uHat x i * D.outwardNormal x i) +
          kNext * ∑ i : Fin d, uBreve x i * D.outwardNormal x i := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hbnd1 x hx, hbnd2 x hx, mul_zero, add_zero]
  · have h_lhs : (1 / (2 * dt)) * bdf2DiffReal sNext sCurr sPrev =
        (3 / (2 * dt)) * savExp tNext T * kNext -
          (2 * sCurr / dt - sPrev / (2 * dt)) := by
      simp only [sNext, bdf2DiffReal_def]
      field_simp
      ring
    have hw_comb_int : l2InnerVec Ω (convectVec uTil dTil) wNext =
        l2InnerVec Ω (convectVec uTil dTil) wHat +
          kNext * l2InnerVec Ω (convectVec uTil dTil) wBreve := by
      simp only [l2InnerVec_def, wNext, recombineVec_def]
      have hpt : ∀ x, ⟪convectVec uTil dTil x, wHat x + kNext • wBreve x⟫ =
          ⟪convectVec uTil dTil x, wHat x⟫ +
            kNext * ⟪convectVec uTil dTil x, wBreve x⟫ := fun x ↦ by
        rw [inner_add_right, real_inner_smul_right]
      simp_rw [hpt]
      rw [integral_add hint_conv_wHat (hint_conv_wBreve.const_mul kNext), integral_const_mul]
    have hus_comb_int : l2InnerVec Ω (convectVec uStar dTil) wTil =
        l2InnerVec Ω (convectVec uStarHat dTil) wTil +
          kNext * l2InnerVec Ω (convectVec uStarBreve dTil) wTil := by
      simp only [l2InnerVec_def, uStar]
      have hpt : ∀ x, ⟪convectVec (recombineVec uStarHat uStarBreve kNext) dTil x, wTil x⟫ =
          ⟪convectVec uStarHat dTil x, wTil x⟫ +
            kNext * ⟪convectVec uStarBreve dTil x, wTil x⟫ := fun x ↦ by
        rw [convectVec_recombineVec_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      simp_rw [hpt]
      rw [integral_add hint_usHat_wTil (hint_usBreve_wTil.const_mul kNext), integral_const_mul]
    have hu_comb_int : l2InnerVec Ω (convectVec uTil uTil) uStar =
        l2InnerVec Ω (convectVec uTil uTil) uStarHat +
          kNext * l2InnerVec Ω (convectVec uTil uTil) uStarBreve := by
      simp only [l2InnerVec_def, uStar, recombineVec_def]
      have hpt : ∀ x, ⟪convectVec uTil uTil x, uStarHat x + kNext • uStarBreve x⟫ =
          ⟪convectVec uTil uTil x, uStarHat x⟫ +
            kNext * ⟪convectVec uTil uTil x, uStarBreve x⟫ := fun x ↦ by
        rw [inner_add_right, real_inner_smul_right]
      simp_rw [hpt]
      rw [integral_add hint_conv_uHat (hint_conv_uBreve.const_mul kNext), integral_const_mul]
    have hmul : (1 / savExp tNext T) *
        (pcsavECTCoeffA Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr uStarBreve wBreve *
            kNext -
          pcsavECTCoeffB Ω dt lam T tNext uPrev uCurr dPrev dCurr wPrev wCurr sPrev sCurr
            uStarHat wHat) = 0 := by
      rw [sub_eq_zero.mpr hk, mul_zero]
    have hexp_ne := savExp_ne_zero tNext T
    have hc1 : (1 / savExp tNext T) * ((3 / (2 * dt) + 1 / T) * (savExp tNext T) ^ 2 * kNext) =
        (3 / (2 * dt)) * savExp tNext T * kNext + sNext / T := by
      simp only [sNext]; field_simp
    have hc2 : (1 / savExp tNext T) * ((2 * sCurr / dt - sPrev / (2 * dt)) * savExp tNext T) =
        2 * sCurr / dt - sPrev / (2 * dt) := by
      field_simp
    have hc3 : (1 / savExp tNext T) *
        ((1 / lam) * l2InnerVec Ω (convectVec uTil uTil) uStarHat +
          (1 / lam) * l2InnerVec Ω (convectVec uTil uTil) uStarBreve * kNext) =
        (1 / (lam * savExp tNext T)) * l2InnerVec Ω (convectVec uTil uTil) uStar := by
      rw [hu_comb_int]
      field_simp
    have hexp_inv : savExp tNext T * (savExp tNext T)⁻¹ = 1 := mul_inv_cancel₀ hexp_ne
    simp only [pcsavECTCoeffA, pcsavECTCoeffB] at hmul
    rw [h_lhs, hw_comb_int, hus_comb_int]
    dsimp only [uTil, dTil, wTil] at hmul hc3 ⊢
    linear_combination hmul - hc1 - hc2 + hc3 + (4 * dt⁻¹ * sCurr - dt⁻¹ * sPrev) * hexp_inv

/-- Counterexample to the printed constant $M$ in `Theorem 3.1`, `\eqref{2stenergy-ect}`
(`review1_SAVFEM4NLCF.tex`, line 748): on the unit ball $\Omega = B_1(0) \subset \mathbb{R}^3$
with $\Delta t = \nu = \lambda = \gamma = \varepsilon = T = 1$, there is an exact solution of
`IsPCSAVECTStep` with $\mathbf{w}^{n+1} \neq \mathbf{0}$ and vanishing BDF2 quadratic remainders
for which the printed inequality with $2\Delta t \lambda M \|\mathbf{w}^{n+1}\|^2$ fails for
every $M > \gamma$. -/
theorem pcsav_ect_printed_M_counterexample :
    ∃ (uPrev uCurr dPrev dCurr : SpaceVec 3 → SpaceVec 3)
      (pCurr : SpaceVec 3 → ℝ)
      (qPrev qCurr : SpaceVec 3 → ℝ)
      (wPrev wCurr : SpaceVec 3 → SpaceVec 3)
      (sPrev sCurr : ℝ)
      (uStar uNext dNext : SpaceVec 3 → SpaceVec 3)
      (pNext qNext : SpaceVec 3 → ℝ)
      (wNext : SpaceVec 3 → SpaceVec 3)
      (sNext : ℝ),
      IsPCSAVECTStep (Metric.ball (0 : SpaceVec 3) 1) (MeasureTheory.ballGaussGreenBundle3 0 1)
        1 1 1 1 1 1 1
        uPrev uCurr dPrev dCurr pCurr qPrev qCurr wPrev wCurr sPrev sCurr
        uStar uNext dNext pNext qNext wNext sNext ∧
      0 < l2NormSqVec (Metric.ball (0 : SpaceVec 3) 1) wNext ∧
      ∀ M : ℝ, 1 < M →
        ¬ (pcsavDiscreteEnergy (Metric.ball (0 : SpaceVec 3) 1) 1 1 1 1
              uCurr uNext dCurr dNext qCurr qNext sCurr sNext
              (gStep 1 uStar 0) (hField pNext (gStep 1 uStar 0)) +
            2 * 1 * 1 * M * l2NormSqVec (Metric.ball (0 : SpaceVec 3) 1) wNext +
            1 * 1 * l2NormSqMat (Metric.ball (0 : SpaceVec 3) 1) (gradVec uStar) +
            1 * 1 * curlNormSq (Metric.ball (0 : SpaceVec 3) 1) uStar +
            1 * (2 * 1 / 1) * sNext ^ 2 ≤
          pcsavDiscreteEnergy (Metric.ball (0 : SpaceVec 3) 1) 1 1 1 1
            uPrev uCurr dPrev dCurr qPrev qCurr sPrev sCurr
            0 (hField pCurr 0)) := by
  let Ω := Metric.ball (0 : SpaceVec 3) 1
  let e₀ := basisVec 3 0
  let dPrev : SpaceVec 3 → SpaceVec 3 := fun _ ↦ (3 : ℝ) • e₀
  let dCurr : SpaceVec 3 → SpaceVec 3 := fun _ ↦ (2 : ℝ) • e₀
  let dNext : SpaceVec 3 → SpaceVec 3 := fun _ ↦ e₀
  let qPrev : SpaceVec 3 → ℝ := fun _ ↦ 5
  let qCurr : SpaceVec 3 → ℝ := fun _ ↦ 3
  let qNext : SpaceVec 3 → ℝ := fun _ ↦ 1
  let wPrev : SpaceVec 3 → SpaceVec 3 := fun _ ↦ (5 : ℝ) • e₀
  let wCurr : SpaceVec 3 → SpaceVec 3 := fun _ ↦ (3 : ℝ) • e₀
  let wNext : SpaceVec 3 → SpaceVec 3 := fun _ ↦ e₀
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, dPrev, dCurr, fun _ ↦ 0, qPrev, qCurr, wPrev, wCurr, 0, 0,
    fun _ ↦ 0, fun _ ↦ 0, dNext, fun _ ↦ 0, qNext, wNext, 0, ?_, ?_, ?_⟩
  · have hlap0 : laplacianVec dNext = fun _ ↦ 0 := by
      ext x i
      simp [laplacianVec_apply, laplacianScalar_def, dNext]
    have hdTil : extrap2Vec dPrev dCurr = fun _ ↦ e₀ := by
      funext x; simp only [extrap2Vec_def, dPrev, dCurr]; module
    have hbd : bdf2DiffVec dNext dCurr dPrev = fun _ ↦ (-2 : ℝ) • e₀ := by
      funext x; simp only [bdf2DiffVec_def, dNext, dCurr, dPrev]; module
    have huTil : extrap2Vec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) (fun _ ↦ 0) = fun _ ↦ 0 := by
      funext x; simp [extrap2Vec_def]
    have hconv0 : convectVec (extrap2Vec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) (fun _ ↦ 0))
        (extrap2Vec dPrev dCurr) = fun _ ↦ 0 := by
      ext x i; simp [convectVec_apply, gradVec_apply, extrap2Vec_def]
    have hconv_u0 : convectVec (extrap2Vec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) (fun _ ↦ 0))
        (extrap2Vec (fun _ ↦ 0) (fun _ ↦ 0)) = fun _ ↦ 0 := by
      ext x i; simp [convectVec_apply, gradVec_apply, extrap2Vec_def]
    have hconv_us0 : convectVec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3))
        (extrap2Vec dPrev dCurr) = fun _ ↦ 0 := by
      ext x i; simp [convectVec_apply, gradVec_apply]
    have hgrad0 : gradScalar (fun _ : SpaceVec 3 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      ext x j; simp [gradScalar_apply]
    have hdiv0 : divVec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) = fun _ ↦ 0 := by
      ext x; simp [divVec_def, gradVec_apply]
    have hlap_u0 : laplacianVec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) = fun _ ↦ 0 := by
      ext x i; simp [laplacianVec_apply, laplacianScalar_def]
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro x _
      simp only [hbd, hconv0, wNext, smul_zero, add_zero, zero_div]
      module
    · intro x _
      simp only [wNext, hlap0, qNext, hdTil, neg_zero, one_smul, zero_add]
    · intro x _
      have he0_norm : ⟪e₀, e₀⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq]
        simp [e₀, basisVec_def]
      simp only [bdf2DiffScalarField_def, qNext, qCurr, qPrev, hdTil, hbd,
        real_inner_smul_right, he0_norm]
      norm_num
    · intro x _
      simp [bdf2DiffVec_def, huTil, hlap_u0, hgrad0]
    · intro x _
      rfl
    · intro x _
      have hphi : (fun y : SpaceVec 3 ↦ (0 : ℝ) - 0 + 1 * divVec (fun _ : SpaceVec 3 ↦ 0) y) =
          fun _ ↦ 0 := by
        ext y; simp [hdiv0]
      rw [hphi, hgrad0]
      simp
    · intro x _
      simp [hdiv0]
    · intro x _
      simp
    · simp [bdf2DiffReal_def, hconv0, hconv_us0, hconv_u0, l2InnerVec_def]
  · have hpos : volume Ω ≠ 0 := (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    have htop : volume Ω ≠ ⊤ := (measure_ball_lt_top (x := (0 : SpaceVec 3)) (r := 1)).ne
    have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos htop
    have hw_norm : l2NormSqVec Ω wNext = (volume Ω).toReal := by
      have he0 : ‖e₀‖ ^ 2 = 1 := by simp [e₀, basisVec_def]
      simp only [l2NormSqVec_def, wNext, he0, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]
    rw [hw_norm]
    exact hvol_pos
  · intro M hM hle
    have hpos : volume Ω ≠ 0 := (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    have htop : volume Ω ≠ ⊤ := (measure_ball_lt_top (x := (0 : SpaceVec 3)) (r := 1)).ne
    have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos htop
    have hw_norm : l2NormSqVec Ω wNext = (volume Ω).toReal := by
      have he0 : ‖e₀‖ ^ 2 = 1 := by simp [e₀, basisVec_def]
      simp only [l2NormSqVec_def, wNext, he0, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def]
    have hconst_sq : ∀ c : ℝ, l2NormSqScalar Ω (fun _ ↦ c) = (volume Ω).toReal * c ^ 2 := by
      intro c
      simp only [l2NormSqScalar_def, setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvec0 : l2NormSqVec Ω (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) = 0 := by
      simp [l2NormSqVec_def]
    have hmat0 : l2NormSqMat Ω (gradVec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3))) = 0 := by
      simp [l2NormSqMat_def, gradVec_apply]
    have hmat_dCurr : l2NormSqMat Ω (gradVec dCurr) = 0 := by
      simp [l2NormSqMat_def, gradVec_apply, dCurr]
    have hmat_dNext : l2NormSqMat Ω (gradVec dNext) = 0 := by
      simp [l2NormSqMat_def, gradVec_apply, dNext]
    have hmat_dTil0 : l2NormSqMat Ω (gradVec (extrap2Vec dPrev dCurr)) = 0 := by
      have hex : extrap2Vec dPrev dCurr = fun _ ↦ e₀ := by
        funext x; simp only [extrap2Vec_def, dPrev, dCurr]; module
      simp [hex, l2NormSqMat_def, gradVec_apply]
    have hmat_dTil1 : l2NormSqMat Ω (gradVec (extrap2Vec dCurr dNext)) = 0 := by
      have hex : extrap2Vec dCurr dNext = fun _ ↦ (0 : SpaceVec 3) := by
        funext x; simp only [extrap2Vec_def, dCurr, dNext]; module
      simp [hex, l2NormSqMat_def, gradVec_apply]
    have hcurl0 : curlNormSq Ω (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) = 0 := by
      simp [curlNormSq_def, gradVec_apply]
    have hgrad0 : gradScalar (fun _ : SpaceVec 3 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      ext x j; simp [gradScalar_apply]
    have hgrad_h0 : l2NormSqVec Ω (gradScalar (hField (fun _ ↦ 0) 0)) = 0 := by
      have hh : hField (fun _ : SpaceVec 3 ↦ (0 : ℝ)) 0 = fun _ ↦ 0 := by
        ext x; simp [hField_def]
      simp [hh, hgrad0, l2NormSqVec_def]
    have hgrad_h1 :
        l2NormSqVec Ω (gradScalar (hField (fun _ ↦ 0) (gStep 1 (fun _ ↦ 0) 0))) = 0 := by
      have hh : hField (fun _ : SpaceVec 3 ↦ (0 : ℝ)) (gStep 1 (fun _ ↦ 0) 0) = fun _ ↦ 0 := by
        ext x; simp [hField_def, gStep_def, divVec_def, gradVec_apply]
      simp [hh, hgrad0, l2NormSqVec_def]
    have hg1 : l2NormSqScalar Ω (gStep 1 (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) 0) = 0 := by
      have hg : gStep 1 (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) 0 = fun _ ↦ 0 := by
        ext x; simp [gStep_def, divVec_def, gradVec_apply]
      simp [hg, l2NormSqScalar_def]
    have hg0 : l2NormSqScalar Ω (0 : SpaceVec 3 → ℝ) = 0 := by
      simp [l2NormSqScalar_def]
    have huTil0 : extrap2Vec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3)) (fun _ ↦ 0) = fun _ ↦ 0 := by
      funext x; simp [extrap2Vec_def]
    have hqTil0 : extrap2ScalarField qPrev qCurr = fun _ ↦ 1 := by
      funext x; simp [extrap2ScalarField_def, qPrev, qCurr]; ring
    have hqTil1 : extrap2ScalarField qCurr qNext = fun _ ↦ -1 := by
      funext x; simp [extrap2ScalarField_def, qCurr, qNext]; ring
    simp only [Ω, qCurr, qNext, pcsavDiscreteEnergy_def, huTil0, hqTil0, hqTil1, hvec0, hmat0,
      hmat_dCurr, hmat_dNext, hmat_dTil0, hmat_dTil1, hcurl0, hgrad_h0, hgrad_h1, hg1, hg0,
      hconst_sq, hw_norm] at hle
    have hdiff_pos : 0 < 2 * (M - 1) * (volume (Metric.ball (0 : SpaceVec 3) 1)).toReal := by
      have hM1 : 0 < M - 1 := sub_pos.mpr hM
      dsimp only [Ω] at hvol_pos
      positivity
    linarith

/-- Counterexample to the printed BDF2 numerator $3\hat{\mathbf{u}}_*^{n+1} - 4\mathbf{u}^n +
\mathbf{u}^n$ in Step 2 (`\eqref{PCSAV-ECT Subproblems 3}`, `review1_SAVFEM4NLCF.tex`,
line 777): on $\Omega = B_1(0) \subset \mathbb{R}^3$ with $\mathbf{u}^{n-1} = \mathbf{0}$ and
$\mathbf{u}^n = \mathbf{e}_0 \neq \mathbf{u}^{n-1}$, solving the printed subproblem with
$+\mathbf{u}^n$ produces a recombined velocity $\mathbf{u}_*^{n+1}$ that violates
`\eqref{eq:2stPCSAV4-ect}` by $\frac{1}{2\Delta t}(\mathbf{u}^n - \mathbf{u}^{n-1}) \neq
\mathbf{0}$. -/
theorem pcsav_ect_printed_subproblem3_counterexample :
    ∃ (uPrev uCurr dPrev dCurr wPrev wCurr uStarHat uStarBreve : SpaceVec 3 → SpaceVec 3)
      (pCurr : SpaceVec 3 → ℝ) (kNext : ℝ),
      (∀ x ∈ Metric.ball (0 : SpaceVec 3) 1,
        (1 / (2 * (1 : ℝ))) • ((3 : ℝ) • uStarHat x - (4 : ℝ) • uCurr x + uCurr x) -
          (1 : ℝ) • laplacianVec uStarHat x + gradScalar pCurr x = 0) ∧
      (∀ x ∈ Metric.ball (0 : SpaceVec 3) 1,
        (3 / (2 * (1 : ℝ))) • uStarBreve x +
          convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x -
          (1 : ℝ) • laplacianVec uStarBreve x =
        (1 : ℝ) • gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x) ∧
      ¬ (∀ x ∈ Metric.ball (0 : SpaceVec 3) 1,
        (1 / (2 * (1 : ℝ))) •
            bdf2DiffVec (recombineVec uStarHat uStarBreve kNext) uCurr uPrev x +
          kNext • convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) x -
          (1 : ℝ) • laplacianVec (recombineVec uStarHat uStarBreve kNext) x +
          gradScalar pCurr x =
        ((1 : ℝ) * kNext) •
          gradVecTransposeMul (extrap2Vec dPrev dCurr) (extrap2Vec wPrev wCurr) x) := by
  let e₀ := basisVec 3 0
  let uPrev : SpaceVec 3 → SpaceVec 3 := fun _ ↦ 0
  let uCurr : SpaceVec 3 → SpaceVec 3 := fun _ ↦ e₀
  let uStarHat : SpaceVec 3 → SpaceVec 3 := fun _ ↦ e₀
  let uStarBreve : SpaceVec 3 → SpaceVec 3 := fun _ ↦ 0
  refine ⟨uPrev, uCurr, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    uStarHat, uStarBreve, fun _ ↦ 0, 1, ?_, ?_, ?_⟩
  · intro x _
    have hlap : laplacianVec uStarHat = fun _ ↦ 0 := by
      ext y i; simp [laplacianVec_apply, laplacianScalar_def, uStarHat]
    have hgrad : gradScalar (fun _ : SpaceVec 3 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      ext y j; simp [gradScalar_apply]
    simp only [hlap, hgrad, uStarHat, uCurr]
    module
  · intro x _
    have hconv : convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) = fun _ ↦ 0 := by
      ext y i; simp [convectVec_apply, gradVec_apply, extrap2Vec_def, uPrev, uCurr]
    have hlap : laplacianVec uStarBreve = fun _ ↦ 0 := by
      ext y i; simp [laplacianVec_apply, laplacianScalar_def, uStarBreve]
    have hstress : gradVecTransposeMul (extrap2Vec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3))
        (fun _ ↦ 0)) (extrap2Vec (fun _ ↦ 0) (fun _ ↦ 0)) = fun _ ↦ 0 := by
      ext y j; simp [gradVecTransposeMul_apply, gradVec_apply, extrap2Vec_def]
    simp [hconv, hlap, hstress, uStarBreve]
  · intro hforall
    have h0 := hforall 0 (Metric.mem_ball_self zero_lt_one)
    have hrec : recombineVec uStarHat uStarBreve 1 = fun _ ↦ e₀ := by
      ext y; simp [recombineVec_def, uStarHat, uStarBreve]
    have hconv : convectVec (extrap2Vec uPrev uCurr) (extrap2Vec uPrev uCurr) = fun _ ↦ 0 := by
      ext y i; simp [convectVec_apply, gradVec_apply, extrap2Vec_def, uPrev, uCurr]
    have hlap : laplacianVec (fun _ : SpaceVec 3 ↦ e₀) = fun _ ↦ 0 := by
      ext y i; simp [laplacianVec_apply, laplacianScalar_def]
    have hgrad : gradScalar (fun _ : SpaceVec 3 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      ext y j; simp [gradScalar_apply]
    have hstress : gradVecTransposeMul (extrap2Vec (fun _ : SpaceVec 3 ↦ (0 : SpaceVec 3))
        (fun _ ↦ 0)) (extrap2Vec (fun _ ↦ 0) (fun _ ↦ 0)) = fun _ ↦ 0 := by
      ext y j; simp [gradVecTransposeMul_apply, gradVec_apply, extrap2Vec_def]
    rw [hrec, hconv, hlap, hgrad, hstress] at h0
    simp only [bdf2DiffVec_def, uCurr, uPrev, smul_zero, add_zero, sub_zero] at h0
    have hcoeff : (1 / (2 * (1 : ℝ))) • ((3 : ℝ) • e₀ - (4 : ℝ) • e₀) =
        (-1 / 2 : ℝ) • e₀ := by module
    rw [hcoeff] at h0
    have h0_coord := congrArg (fun v : SpaceVec 3 ↦ v 0) h0
    simp [e₀, basisVec_def] at h0_coord

end PCSAVECTSchemeSection

end Papers.arxiv_2503_19424
