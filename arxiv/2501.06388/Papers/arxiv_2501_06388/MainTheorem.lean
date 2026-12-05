module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hunter, Eirik Endeve, M. Paul Laiu,
   Yulong Xing, "Realizability-Preserving Discontinuous Galerkin Method for Spectral Two-Moment
   Radiation Transport in Special Relativity", arXiv:2501.06388,
   https://arxiv.org/abs/2501.06388. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06388.ExplicitUpdate
public import Papers.arxiv_2501_06388.IterativeSolvers
public import Papers.arxiv_2501_06388.ConvergenceAnalysis

/-!
# Implicit Stage Realizability (Proposition 6), Main Result (Theorem 1), and Non-Vacuity

Formalization of Proposition 6 (`prop:realizable_stage_values`), Theorem 1
(`thm:realizable_scheme`), and joint non-vacuity witnesses for Hunter, Endeve, Laiu, and Xing
(`arXiv:2501.06388`), under standard Lean axioms.
-/

namespace Papers.arxiv_2501_06388

open scoped BigOperators RealInnerProductSpace
open MeasureTheory

public section
noncomputable section

/-! ### Section 1: Implicit Collision Fixed-Point Equivalence and Proposition 6 -/

private lemma isLagrangianMoment_primToHat {v : Vec3} (hv : ‖v‖ < 1)
    (K : Matrix (Fin 4) (Fin 4) ℝ) (M : MomentPair) :
    IsLagrangianMoment v (primToHat v K M) := by
  rw [isLagrangianMoment_iff hv, primToHat_def]; simp

/-- Any fixed point `Mstar` of the modified Richardson collision map Eq. (1285) under the
algebraic Minerbo closure yields a conserved Eulerian moment pair solving the implicit backward-
Euler stage equation Eq. (1370):
`U_K = U_Ex + dtau • C(Mstar)`. -/
theorem implicit_update_eq_of_collisionMap_fixedPoint {v : Vec3} (hv : ‖v‖ < 1)
    {lam dtau chi kappa JEq : ℝ} {U_Ex Mstar : MomentPair}
    (hUe : IsEulerianMoment U_Ex)
    (hlam_pos : 0 < lam) (hdtau : 0 ≤ dtau) (hchi : 0 ≤ chi) (hkappa : 0 ≤ kappa)
    (hfix : collisionMap v (algebraicPressureTensor v) lam dtau chi kappa JEq
      (conservedToHat v U_Ex) Mstar = Mstar) :
    let U_K := hatToConserved v (primToHat v (algebraicPressureTensor v Mstar) Mstar)
    U_K = U_Ex + dtau • collisionSource v chi kappa JEq Mstar := by
  dsimp only
  set UhatM := primToHat v (algebraicPressureTensor v Mstar) Mstar
  set UhatStar := conservedToHat v U_Ex
  have hWpos : 0 < lorentzW v := lorentzW_pos hv
  have hldc : 0 ≤ lam * dtau * chi := by positivity
  have hldk : 0 ≤ lam * dtau * kappa := by positivity
  have hmuChi_pos : 0 < (lorentzW v + lam * dtau * chi)⁻¹ := inv_pos.mpr (by linarith)
  have hmuKap_pos : 0 < (lorentzW v + lam * dtau * kappa)⁻¹ := inv_pos.mpr (by linarith)
  have h1 : UhatM.1 = UhatStar.1 + dtau * chi * (JEq - Mstar.1) := by
    have hfst := congrArg Prod.fst hfix
    simp only [collisionMap_def] at hfst
    have hcoeff : lam * (lorentzW v + lam * dtau * chi)⁻¹ ≠ 0 :=
      ne_of_gt (mul_pos hlam_pos hmuChi_pos)
    have hzero : lam * (lorentzW v + lam * dtau * chi)⁻¹ *
        (UhatM.1 - (UhatStar.1 + dtau * chi * (JEq - Mstar.1))) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hcoeff)
  have h2 : spatialPart UhatM.2 =
      spatialPart UhatStar.2 - (dtau * kappa) • spatialPart Mstar.2 := by
    have hsnd := congrArg (fun p : MomentPair => spatialPart p.2) hfix
    simp only [collisionMap_def, spatialPart_mkVec4] at hsnd
    have hcoeff : lam * (lorentzW v + lam * dtau * kappa)⁻¹ ≠ 0 :=
      ne_of_gt (mul_pos hlam_pos hmuKap_pos)
    have hzero : (lam * (lorentzW v + lam * dtau * kappa)⁻¹) •
        (spatialPart UhatM.2 -
          (spatialPart UhatStar.2 - (dtau * kappa) • spatialPart Mstar.2)) = 0 :=
      sub_eq_self.mp hsnd
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hcoeff)
  have hUhatM_lag : IsLagrangianMoment v UhatM :=
    isLagrangianMoment_primToHat hv (algebraicPressureTensor v Mstar) Mstar
  have hRHS_lag :
      IsLagrangianMoment v (UhatStar + dtau • collisionSourceHat v chi kappa JEq Mstar) :=
    isLagrangianMoment_add (isLagrangianMoment_conservedToHat hv U_Ex)
      (isLagrangianMoment_smul (isLagrangianMoment_collisionSourceHat hv chi kappa JEq Mstar) dtau)
  have hUhat_eq : UhatM = UhatStar + dtau • collisionSourceHat v chi kappa JEq Mstar := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, collisionSourceHat_def]
      linarith
    · have hsp_eq : spatialPart UhatM.2 =
          spatialPart (UhatStar + dtau • collisionSourceHat v chi kappa JEq Mstar).2 := by
        simp only [Prod.snd_add, Prod.smul_snd, spatialPart_add, spatialPart_smul,
          collisionSourceHat_def, spatialPart_mkVec4]
        rw [h2]
        module
      have h0_eq : UhatM.2 0 =
          (UhatStar + dtau • collisionSourceHat v chi kappa JEq Mstar).2 0 := by
        rw [(isLagrangianMoment_iff hv).mp hUhatM_lag,
          (isLagrangianMoment_iff hv).mp hRHS_lag, hsp_eq]
      ext μ
      refine Fin.cases h0_eq (fun i => ?_) μ
      have hi := congr_arg (fun x : Vec3 => x i) hsp_eq
      simpa [spatialPart_apply] using hi
  rw [backwardEuler_conserved_iff_hat hv (isEulerianMoment_hatToConserved v UhatM) hUe
    dtau chi kappa JEq]
  rw [conservedToHat_hatToConserved hv hUhatM_lag]
  exact hUhat_eq

/-- Core form of **Proposition 6** (`prop:realizable_stage_values`): given a realizable Eulerian
explicit update `U_Ex`, convergence of the modified Richardson collision iteration Eq. (1285)
with `0 < λ ≤ (1 + ‖v‖)⁻¹` produces a strictly realizable Eulerian stage value `U_K`. -/
theorem prop_realizable_stage_values_of_explicit {s : ℕ} (S : ShuOsherIMEX s) (i : Fin s)
    {v : Vec3} {dt lam chi kappa JEq : ℝ} {U_Ex Mstar : MomentPair}
    (hv : ‖v‖ < 1) (hdt : 0 ≤ dt)
    (hUe : IsEulerianMoment U_Ex) (hUr : IsRealizable U_Ex)
    (hlam_pos : 0 < lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    (hchi : 0 ≤ chi) (hchikappa : chi ≤ kappa) (hJEq : 0 ≤ JEq)
    (htend : Filter.Tendsto
      (fun k => (collisionMap v (algebraicPressureTensor v) lam (S.aDiag i * dt) chi kappa JEq
        (conservedToHat v U_Ex))^[k] (conservedToHat v U_Ex))
      Filter.atTop (nhds Mstar)) :
    let U_K := hatToConserved v (primToHat v (algebraicPressureTensor v Mstar) Mstar)
    IsRealizable U_K ∧ IsEulerianMoment U_K := by
  have hdtau : 0 ≤ S.aDiag i * dt := mul_nonneg (S.aDiag_nonneg i) hdt
  have h0 := lemma_realizable_hat_moments hv hUe hUr
  have hlim := collisionMap_limit_realizable_algebraic hv h0.2 h0.1 hUe hUr
    hlam_pos hlam1 hdtau hchi hchikappa hJEq htend
  exact lemma_12 hv hlim.2 hlim.1

/-- **Proposition 6** (`prop:realizable_stage_values`, `aps_paper_revision.tex:1399-1405`,
proof `L2059-2064`): under the conditions of Proposition 5 (`prop_explicit_step_realizable`),
the explicit update `U_Ex^{(i)}` is realizable, and the stage value `U_K^{(i)}` obtained by the
modified Richardson collision iteration Eq. (1285) with `0 < λ ≤ (1 + ‖v‖)⁻¹` is strictly
realizable and Eulerian. -/
theorem prop_realizable_stage_values {s d m_x m_ε m_lg : ℕ}
    (S : ShuOsherIMEX s) (hS_pos : 0 < S.maxCHat) (K : DGElement d)
    (hm_x : 1 ≤ m_x) (hm_ε : 2 ≤ m_ε) (i : Fin s) (dir : Fin d → Fin 3)
    {dt : ℝ} (hdt : 0 ≤ dt)
    (vε : Fin s → (Fin d → Fin (m_lg + 1)) → Vec3)
    (duε : Fin s → (Fin d → Fin (m_lg + 1)) → Matrix (Fin 4) (Fin 4) ℝ)
    (aEps : Fin s → (Fin d → Fin (m_lg + 1)) → ℝ)
    (fε : Fin s → (Fin d → Fin (m_lg + 1)) → Fin (m_ε + 1) → Sphere2 → ℝ)
    (fεLo fεHi : Fin s → (Fin d → Fin (m_lg + 1)) → Sphere2 → ℝ)
    (hvε : ∀ j ≤ i, ∀ qx, ‖vε j qx‖ < 1)
    (haEps : ∀ j ≤ i, ∀ qx ω, |energyShiftQ (vε j qx) (duε j qx) ω| ≤ aEps j qx)
    (hfε : ∀ j ≤ i, ∀ qx q, IsRealizableDist (fε j qx q))
    (hfεLo : ∀ j ≤ i, ∀ qx, IsRealizableDist (fεLo j qx))
    (hfεHi : ∀ j ≤ i, ∀ qx, IsRealizableDist (fεHi j qx))
    (aSpace : Fin s → Fin d → ℝ)
    (vx : Fin s → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Fin (m_x + 1) → Vec3)
    (fx : Fin s → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Fin (m_x + 1) → Sphere2 → ℝ)
    (vxLo vxHi : Fin s → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Vec3)
    (fxLo fxHi : Fin s → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Sphere2 → ℝ)
    (haSpace : ∀ j ≤ i, ∀ ℓ, 1 ≤ aSpace j ℓ)
    (hvx : ∀ j ≤ i, ∀ ℓ q qx, ‖vx j ℓ q qx‖ < 1)
    (hfx : ∀ j ≤ i, ∀ ℓ q qx, IsRealizableDist (fx j ℓ q qx))
    (hvxLo : ∀ j ≤ i, ∀ ℓ q, ‖vxLo j ℓ q‖ < 1)
    (hvxHi : ∀ j ≤ i, ∀ ℓ q, ‖vxHi j ℓ q‖ < 1)
    (hfxLo : ∀ j ≤ i, ∀ ℓ q, IsRealizableDist (fxLo j ℓ q))
    (hfxHi : ∀ j ≤ i, ∀ ℓ q, IsRealizableDist (fxHi j ℓ q))
    (hcfl_ε : ∀ j ≤ i, ∀ qx,
      (d + 1 : ℝ) * dt * K.εH * aEps j qx ≤
        S.cHatMin * lorentzW (vε j qx) * (1 - ‖vε j qx‖) *
          (Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps)
    (hcfl_x : ∀ j ≤ i, ∀ ℓ,
      dt ≤ S.cHatMin *
        ((Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) * K.dx ℓ /
          ((d + 1 : ℝ) * aSpace j ℓ)))
    {vK : Vec3} {lam chi kappa JEq : ℝ} {Mstar : MomentPair}
    (hvK : ‖vK‖ < 1) (hlam_pos : 0 < lam) (hlam1 : lam ≤ (1 + ‖vK‖)⁻¹)
    (hchi : 0 ≤ chi) (hchikappa : chi ≤ kappa) (hJEq : 0 ≤ JEq)
    (htend :
      let U_ij : Fin s → MomentPair := fun j =>
        uExplicitStep K m_lg
          (fun qx =>
            gammaEnergy d m_ε (S.cHat i j) dt K.εL K.εH
              (fun q => momentU (vε j qx) (lglNode m_ε K.εL K.εH q) (fε j qx q))
              (numFluxEnergy (aEps j qx) (momentUTilde (vε j qx) K.εL (fεLo j qx))
                (momentUTilde (vε j qx) K.εL (fε j qx 0))
                (energyFlux (vε j qx) (duε j qx) K.εL (fεLo j qx))
                (energyFlux (vε j qx) (duε j qx) K.εL (fε j qx 0)))
              (numFluxEnergy (aEps j qx) (momentUTilde (vε j qx) K.εH (fε j qx (Fin.last m_ε)))
                (momentUTilde (vε j qx) K.εH (fεHi j qx))
                (energyFlux (vε j qx) (duε j qx) K.εH (fε j qx (Fin.last m_ε)))
                (energyFlux (vε j qx) (duε j qx) K.εH (fεHi j qx))))
          (fun ℓ q =>
            let εq := lgNode m_lg K.εL K.εH q.1
            gammaSpace d m_x (S.cHat i j) dt (K.dx ℓ)
              (fun qx => momentU (vx j ℓ q qx) εq (fx j ℓ q qx))
              (numFluxSpace (aSpace j ℓ) (momentU (vxLo j ℓ q) εq (fxLo j ℓ q))
                (momentU (vx j ℓ q 0) εq (fx j ℓ q 0))
                (spatialFlux (vxLo j ℓ q) εq (fxLo j ℓ q) (dir ℓ))
                (spatialFlux (vx j ℓ q 0) εq (fx j ℓ q 0) (dir ℓ)))
              (numFluxSpace (aSpace j ℓ)
                (momentU (vx j ℓ q (Fin.last m_x)) εq (fx j ℓ q (Fin.last m_x)))
                (momentU (vxHi j ℓ q) εq (fxHi j ℓ q))
                (spatialFlux (vx j ℓ q (Fin.last m_x)) εq (fx j ℓ q (Fin.last m_x)) (dir ℓ))
                (spatialFlux (vxHi j ℓ q) εq (fxHi j ℓ q) (dir ℓ))))
      let U_Ex := uStageExplicit S i U_ij
      Filter.Tendsto
        (fun k => (collisionMap vK (algebraicPressureTensor vK) lam (S.aDiag i * dt) chi kappa JEq
          (conservedToHat vK U_Ex))^[k] (conservedToHat vK U_Ex))
        Filter.atTop (nhds Mstar)) :
    let U_K := hatToConserved vK (primToHat vK (algebraicPressureTensor vK Mstar) Mstar)
    IsRealizable U_K ∧ IsEulerianMoment U_K := by
  have hEx := prop_explicit_step_realizable S hS_pos K hm_x hm_ε i dir hdt
    vε duε aEps fε fεLo fεHi hvε haEps hfε hfεLo hfεHi
    aSpace vx fx vxLo vxHi fxLo fxHi haSpace hvx hfx hvxLo hvxHi hfxLo hfxHi hcfl_ε hcfl_x
  exact prop_realizable_stage_values_of_explicit S i hvK hdt hEx.2 hEx.1
    hlam_pos hlam1 hchi hchikappa hJEq htend

/-! ### Section 2: Main Theorem (Theorem 1 — Realizability-Preserving DG-IMEX Scheme) -/

/-- Explicit stage-`i` update value `U_{\mathrm{Ex}}^{(i)}` extracted from stage data `0, ..., i`
for an `s`-stage Shu–Osher IMEX-DG scheme. -/
def stageExplicitCellAvg {s d m_x m_ε m_lg : ℕ}
    (S : ShuOsherIMEX s) (K : DGElement d) (dir : Fin d → Fin 3) (dt : ℝ)
    (vε : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Vec3)
    (duε : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Matrix (Fin 4) (Fin 4) ℝ)
    (aEps : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → ℝ)
    (fε : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Fin (m_ε + 1) → Sphere2 → ℝ)
    (fεLo fεHi : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Sphere2 → ℝ)
    (aSpace : Fin (s + 1) → Fin d → ℝ)
    (vx : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Fin (m_x + 1) → Vec3)
    (fx : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Fin (m_x + 1) → Sphere2 → ℝ)
    (vxLo vxHi : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Vec3)
    (fxLo fxHi : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Sphere2 → ℝ)
    (i : Fin s) : MomentPair :=
  uStageExplicit S i fun j =>
    uExplicitStep K m_lg
      (fun qx =>
        gammaEnergy d m_ε (S.cHat i j) dt K.εL K.εH
          (fun q => momentU (vε j.castSucc qx) (lglNode m_ε K.εL K.εH q) (fε j.castSucc qx q))
          (numFluxEnergy (aEps j.castSucc qx)
            (momentUTilde (vε j.castSucc qx) K.εL (fεLo j.castSucc qx))
            (momentUTilde (vε j.castSucc qx) K.εL (fε j.castSucc qx 0))
            (energyFlux (vε j.castSucc qx) (duε j.castSucc qx) K.εL (fεLo j.castSucc qx))
            (energyFlux (vε j.castSucc qx) (duε j.castSucc qx) K.εL (fε j.castSucc qx 0)))
          (numFluxEnergy (aEps j.castSucc qx)
            (momentUTilde (vε j.castSucc qx) K.εH (fε j.castSucc qx (Fin.last m_ε)))
            (momentUTilde (vε j.castSucc qx) K.εH (fεHi j.castSucc qx))
            (energyFlux (vε j.castSucc qx) (duε j.castSucc qx) K.εH
              (fε j.castSucc qx (Fin.last m_ε)))
            (energyFlux (vε j.castSucc qx) (duε j.castSucc qx) K.εH (fεHi j.castSucc qx))))
      (fun ℓ q =>
        let εq := lgNode m_lg K.εL K.εH q.1
        gammaSpace d m_x (S.cHat i j) dt (K.dx ℓ)
          (fun qx => momentU (vx j.castSucc ℓ q qx) εq (fx j.castSucc ℓ q qx))
          (numFluxSpace (aSpace j.castSucc ℓ)
            (momentU (vxLo j.castSucc ℓ q) εq (fxLo j.castSucc ℓ q))
            (momentU (vx j.castSucc ℓ q 0) εq (fx j.castSucc ℓ q 0))
            (spatialFlux (vxLo j.castSucc ℓ q) εq (fxLo j.castSucc ℓ q) (dir ℓ))
            (spatialFlux (vx j.castSucc ℓ q 0) εq (fx j.castSucc ℓ q 0) (dir ℓ)))
          (numFluxSpace (aSpace j.castSucc ℓ)
            (momentU (vx j.castSucc ℓ q (Fin.last m_x)) εq
              (fx j.castSucc ℓ q (Fin.last m_x)))
            (momentU (vxHi j.castSucc ℓ q) εq (fxHi j.castSucc ℓ q))
            (spatialFlux (vx j.castSucc ℓ q (Fin.last m_x)) εq
              (fx j.castSucc ℓ q (Fin.last m_x)) (dir ℓ))
            (spatialFlux (vxHi j.castSucc ℓ q) εq (fxHi j.castSucc ℓ q) (dir ℓ))))

lemma stageExplicitCellAvg_def {s d m_x m_ε m_lg : ℕ}
    (S : ShuOsherIMEX s) (K : DGElement d) (dir : Fin d → Fin 3) (dt : ℝ)
    (vε : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Vec3)
    (duε : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Matrix (Fin 4) (Fin 4) ℝ)
    (aEps : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → ℝ)
    (fε : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Fin (m_ε + 1) → Sphere2 → ℝ)
    (fεLo fεHi : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Sphere2 → ℝ)
    (aSpace : Fin (s + 1) → Fin d → ℝ)
    (vx : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Fin (m_x + 1) → Vec3)
    (fx : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Fin (m_x + 1) → Sphere2 → ℝ)
    (vxLo vxHi : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Vec3)
    (fxLo fxHi : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Sphere2 → ℝ)
    (i : Fin s) :
    stageExplicitCellAvg S K dir dt vε duε aEps fε fεLo fεHi aSpace vx fx vxLo vxHi fxLo fxHi i =
      uStageExplicit S i fun j =>
        uExplicitStep K m_lg
          (fun qx =>
            gammaEnergy d m_ε (S.cHat i j) dt K.εL K.εH
              (fun q => momentU (vε j.castSucc qx) (lglNode m_ε K.εL K.εH q) (fε j.castSucc qx q))
              (numFluxEnergy (aEps j.castSucc qx)
                (momentUTilde (vε j.castSucc qx) K.εL (fεLo j.castSucc qx))
                (momentUTilde (vε j.castSucc qx) K.εL (fε j.castSucc qx 0))
                (energyFlux (vε j.castSucc qx) (duε j.castSucc qx) K.εL (fεLo j.castSucc qx))
                (energyFlux (vε j.castSucc qx) (duε j.castSucc qx) K.εL (fε j.castSucc qx 0)))
              (numFluxEnergy (aEps j.castSucc qx)
                (momentUTilde (vε j.castSucc qx) K.εH (fε j.castSucc qx (Fin.last m_ε)))
                (momentUTilde (vε j.castSucc qx) K.εH (fεHi j.castSucc qx))
                (energyFlux (vε j.castSucc qx) (duε j.castSucc qx) K.εH
                  (fε j.castSucc qx (Fin.last m_ε)))
                (energyFlux (vε j.castSucc qx) (duε j.castSucc qx) K.εH (fεHi j.castSucc qx))))
          (fun ℓ q =>
            let εq := lgNode m_lg K.εL K.εH q.1
            gammaSpace d m_x (S.cHat i j) dt (K.dx ℓ)
              (fun qx => momentU (vx j.castSucc ℓ q qx) εq (fx j.castSucc ℓ q qx))
              (numFluxSpace (aSpace j.castSucc ℓ)
                (momentU (vxLo j.castSucc ℓ q) εq (fxLo j.castSucc ℓ q))
                (momentU (vx j.castSucc ℓ q 0) εq (fx j.castSucc ℓ q 0))
                (spatialFlux (vxLo j.castSucc ℓ q) εq (fxLo j.castSucc ℓ q) (dir ℓ))
                (spatialFlux (vx j.castSucc ℓ q 0) εq (fx j.castSucc ℓ q 0) (dir ℓ)))
              (numFluxSpace (aSpace j.castSucc ℓ)
                (momentU (vx j.castSucc ℓ q (Fin.last m_x)) εq
                  (fx j.castSucc ℓ q (Fin.last m_x)))
                (momentU (vxHi j.castSucc ℓ q) εq (fxHi j.castSucc ℓ q))
                (spatialFlux (vx j.castSucc ℓ q (Fin.last m_x)) εq
                  (fx j.castSucc ℓ q (Fin.last m_x)) (dir ℓ))
                (spatialFlux (vxHi j.castSucc ℓ q) εq (fxHi j.castSucc ℓ q) (dir ℓ)))) := by rfl

/-- **Theorem 1** (`thm:realizable_scheme`, `aps_paper_revision.tex:1407-1416`, proof `L2069-2074`):
Consider an `s`-stage Shu–Osher IMEX scheme (`0 < s`, `u^{n+1} = u^{(s)}`) applied to the DG
discretization of the special-relativistic two-moment transport equations. Assume:
1. Conditions 1, 2, and 4 of Proposition 5 hold at every stage, and Condition 3 of Proposition 5
   holds for `i = 1` (the initial stage `j = 0`).
2. At each stage `i : Fin s`, the implicit collision update `U_K^{(i+1)}` is obtained via the
   modified Richardson iteration Eq. (1285) with `0 < λ_i ≤ (1 + ‖v_{K,i}‖)⁻¹`, and once
   `U_K^{(i+1)} ∈ R`, invoking the two-step realizability-enforcing limiter (`limitMoments`)
   enforces pointwise realizability on stage `i + 1` (producing realizable exact-closure nodal
   distributions for the next stage).
3. The final update is `U_K^{n+1} = U_K^{(s)}`.

Then every intermediate stage cell average `U_K^{(i)}` (`i = 1, ..., s`), every limited nodal
value, and the final update `U_K^{n+1}` are strictly realizable and Eulerian. -/
theorem thm_realizable_scheme {s d m_x m_ε m_lg : ℕ} {Q : Type*} [Fintype Q] [Nonempty Q]
    (hs : 0 < s) (S : ShuOsherIMEX s) (hS_pos : 0 < S.maxCHat) (K : DGElement d)
    (hm_x : 1 ≤ m_x) (hm_ε : 2 ≤ m_ε) (dir : Fin d → Fin 3)
    {dt : ℝ} (hdt : 0 ≤ dt)
    -- Quadrature-node velocity, gradient, wave-speed, and exact-closure distributions per stage
    (vε : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Vec3)
    (duε : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Matrix (Fin 4) (Fin 4) ℝ)
    (aEps : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → ℝ)
    (fε : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Fin (m_ε + 1) → Sphere2 → ℝ)
    (fεLo fεHi : Fin (s + 1) → (Fin d → Fin (m_lg + 1)) → Sphere2 → ℝ)
    (aSpace : Fin (s + 1) → Fin d → ℝ)
    (vx : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Fin (m_x + 1) → Vec3)
    (fx : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Fin (m_x + 1) → Sphere2 → ℝ)
    (vxLo vxHi : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Vec3)
    (fxLo fxHi : Fin (s + 1) → (ℓ : Fin d) → FaceIndex d m_lg ℓ → Sphere2 → ℝ)
    -- Subluminal velocity, wave-speed, and CFL conditions (Conditions 1, 2, 4 of Prop 5)
    (hvε : ∀ j : Fin s, ∀ qx, ‖vε j.castSucc qx‖ < 1)
    (haEps : ∀ j : Fin s, ∀ qx ω,
      |energyShiftQ (vε j.castSucc qx) (duε j.castSucc qx) ω| ≤ aEps j.castSucc qx)
    (haSpace : ∀ j : Fin s, ∀ ℓ, 1 ≤ aSpace j.castSucc ℓ)
    (hvx : ∀ j : Fin s, ∀ ℓ q qx, ‖vx j.castSucc ℓ q qx‖ < 1)
    (hvxLo : ∀ j : Fin s, ∀ ℓ q, ‖vxLo j.castSucc ℓ q‖ < 1)
    (hvxHi : ∀ j : Fin s, ∀ ℓ q, ‖vxHi j.castSucc ℓ q‖ < 1)
    (hcfl_ε : ∀ j : Fin s, ∀ qx,
      (d + 1 : ℝ) * dt * K.εH * aEps j.castSucc qx ≤
        S.cHatMin * lorentzW (vε j.castSucc qx) * (1 - ‖vε j.castSucc qx‖) *
          (Quadrature.gaussLobattoUnitRule m_ε).weights (Fin.last m_ε) * K.dEps)
    (hcfl_x : ∀ j : Fin s, ∀ ℓ,
      dt ≤ S.cHatMin *
        ((Quadrature.gaussLobattoUnitRule m_x).weights (Fin.last m_x) * K.dx ℓ /
          ((d + 1 : ℝ) * aSpace j.castSucc ℓ)))
    -- Condition 3 of Prop 5 for i = 1 (initial stage j = 0)
    (hfε0 : ∀ qx q, IsRealizableDist (fε 0 qx q))
    (hfεLo0 : ∀ qx, IsRealizableDist (fεLo 0 qx))
    (hfεHi0 : ∀ qx, IsRealizableDist (fεHi 0 qx))
    (hfx0 : ∀ ℓ q qx, IsRealizableDist (fx 0 ℓ q qx))
    (hfxLo0 : ∀ ℓ q, IsRealizableDist (fxLo 0 ℓ q))
    (hfxHi0 : ∀ ℓ q, IsRealizableDist (fxHi 0 ℓ q))
    -- Implicit collision solver data per stage i : Fin s
    (vK : Fin s → Vec3) (lam chi kappa JEq : Fin s → ℝ) (Mstar : Fin s → MomentPair)
    (hvK : ∀ i, ‖vK i‖ < 1)
    (hlam_pos : ∀ i, 0 < lam i) (hlam1 : ∀ i, lam i ≤ (1 + ‖vK i‖)⁻¹)
    (hchi : ∀ i, 0 ≤ chi i) (hchikappa : ∀ i, chi i ≤ kappa i) (hJEq : ∀ i, 0 ≤ JEq i)
    (htend : ∀ i : Fin s,
      let U_Ex := stageExplicitCellAvg S K dir dt vε duε aEps fε fεLo fεHi
        aSpace vx fx vxLo vxHi fxLo fxHi i
      Filter.Tendsto
        (fun k => (collisionMap (vK i) (algebraicPressureTensor (vK i)) (lam i)
          (S.aDiag i * dt) (chi i) (kappa i) (JEq i)
          (conservedToHat (vK i) U_Ex))^[k] (conservedToHat (vK i) U_Ex))
        Filter.atTop (nhds (Mstar i)))
    -- Condition 2 of Theorem 7: two-step limiter and exact-closure reconstruction at stage i.succ
    (U_raw : Fin s → Q → MomentPair) (mFloor : Fin s → ℝ → ℝ)
    (hU_raw_eu : ∀ i q, IsEulerianMoment (U_raw i q))
    (hmFloor : ∀ i E, 0 < E → 0 < mFloor i E ∧ mFloor i E ≤ E)
    (hlimiter_closure : ∀ i : Fin s,
      let U_K_i := hatToConserved (vK i)
        (primToHat (vK i) (algebraicPressureTensor (vK i) (Mstar i)) (Mstar i))
      (∀ q : Q, IsRealizable (limitMoments (mFloor i U_K_i.1) U_K_i (U_raw i) q) ∧
        IsEulerianMoment (limitMoments (mFloor i U_K_i.1) U_K_i (U_raw i) q)) →
      (∀ qx q, IsRealizableDist (fε i.succ qx q)) ∧
        (∀ qx, IsRealizableDist (fεLo i.succ qx)) ∧
        (∀ qx, IsRealizableDist (fεHi i.succ qx)) ∧
        (∀ ℓ q qx, IsRealizableDist (fx i.succ ℓ q qx)) ∧
        (∀ ℓ q, IsRealizableDist (fxLo i.succ ℓ q)) ∧
        (∀ ℓ q, IsRealizableDist (fxHi i.succ ℓ q)))
    -- Condition 3: GSA assembly u^{n+1} = u^{(s)}
    (U_next : MomentPair)
    (hU_next : U_next =
      let last : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
      hatToConserved (vK last)
        (primToHat (vK last) (algebraicPressureTensor (vK last) (Mstar last)) (Mstar last))) :
    (∀ i : Fin s,
      let U_K_i := hatToConserved (vK i)
        (primToHat (vK i) (algebraicPressureTensor (vK i) (Mstar i)) (Mstar i))
      IsRealizable U_K_i ∧ IsEulerianMoment U_K_i ∧
        ∀ q : Q, IsRealizable (limitMoments (mFloor i U_K_i.1) U_K_i (U_raw i) q) ∧
          IsEulerianMoment (limitMoments (mFloor i U_K_i.1) U_K_i (U_raw i) q)) ∧
    IsRealizable U_next ∧ IsEulerianMoment U_next := by
  -- Strong induction on stage index `k ≤ s` showing quadrature distributions at stage `k` are
  -- realizable, and for `k ≥ 1`, stage `k`'s cell average and limited nodal states are realizable.
  let StageDistReal (k : Fin (s + 1)) : Prop :=
    (∀ qx q, IsRealizableDist (fε k qx q)) ∧
    (∀ qx, IsRealizableDist (fεLo k qx)) ∧
    (∀ qx, IsRealizableDist (fεHi k qx)) ∧
    (∀ ℓ q qx, IsRealizableDist (fx k ℓ q qx)) ∧
    (∀ ℓ q, IsRealizableDist (fxLo k ℓ q)) ∧
    (∀ ℓ q, IsRealizableDist (fxHi k ℓ q))
  have hstage_dist : ∀ n : ℕ, (hn : n ≤ s) → StageDistReal ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      cases n with
      | zero =>
        exact ⟨hfε0, hfεLo0, hfεHi0, hfx0, hfxLo0, hfxHi0⟩
      | succ k =>
        have hk_lt : k < s := Nat.lt_of_succ_le hn
        let i : Fin s := ⟨k, hk_lt⟩
        have hprev : ∀ j : Fin s, j ≤ i → StageDistReal j.castSucc := fun j hj => by
          have hj_lt : j.1 < k + 1 := Nat.lt_succ_of_le hj
          exact ih j.1 hj_lt (le_of_lt j.2)
        have hEx := prop_explicit_step_realizable S hS_pos K hm_x hm_ε i dir hdt
          (fun j => vε j.castSucc) (fun j => duε j.castSucc) (fun j => aEps j.castSucc)
          (fun j => fε j.castSucc) (fun j => fεLo j.castSucc) (fun j => fεHi j.castSucc)
          (fun j _ => hvε j) (fun j _ => haEps j)
          (fun j hj => (hprev j hj).1) (fun j hj => (hprev j hj).2.1)
          (fun j hj => (hprev j hj).2.2.1)
          (fun j => aSpace j.castSucc) (fun j => vx j.castSucc) (fun j => fx j.castSucc)
          (fun j => vxLo j.castSucc) (fun j => vxHi j.castSucc)
          (fun j => fxLo j.castSucc) (fun j => fxHi j.castSucc)
          (fun j _ => haSpace j) (fun j _ => hvx j) (fun j hj => (hprev j hj).2.2.2.1)
          (fun j _ => hvxLo j) (fun j _ => hvxHi j)
          (fun j hj => (hprev j hj).2.2.2.2.1) (fun j hj => (hprev j hj).2.2.2.2.2)
          (fun j _ => hcfl_ε j) (fun j _ => hcfl_x j)
        have hStage := prop_realizable_stage_values_of_explicit S i (hvK i) hdt hEx.2 hEx.1
          (hlam_pos i) (hlam1 i) (hchi i) (hchikappa i) (hJEq i) (htend i)
        have hFloor := hmFloor i _ (isRealizable_iff_gap.mp hStage.1).1
        have hLim : ∀ q : Q,
            IsRealizable (limitMoments
              (mFloor i (hatToConserved (vK i)
                (primToHat (vK i) (algebraicPressureTensor (vK i) (Mstar i)) (Mstar i))).1)
              (hatToConserved (vK i)
                (primToHat (vK i) (algebraicPressureTensor (vK i) (Mstar i)) (Mstar i)))
              (U_raw i) q) ∧
            IsEulerianMoment (limitMoments
              (mFloor i (hatToConserved (vK i)
                (primToHat (vK i) (algebraicPressureTensor (vK i) (Mstar i)) (Mstar i))).1)
              (hatToConserved (vK i)
                (primToHat (vK i) (algebraicPressureTensor (vK i) (Mstar i)) (Mstar i)))
              (U_raw i) q) :=
          limitMoments_realizable hFloor.1 hFloor.2 hStage.1 hStage.2 (hU_raw_eu i)
        have hsucc : i.succ = ⟨k + 1, Nat.lt_succ_of_le hn⟩ := rfl
        rw [← hsucc]
        exact hlimiter_closure i hLim
  have hall : ∀ i : Fin s,
      let U_K_i := hatToConserved (vK i)
        (primToHat (vK i) (algebraicPressureTensor (vK i) (Mstar i)) (Mstar i))
      IsRealizable U_K_i ∧ IsEulerianMoment U_K_i ∧
        ∀ q : Q, IsRealizable (limitMoments (mFloor i U_K_i.1) U_K_i (U_raw i) q) ∧
          IsEulerianMoment (limitMoments (mFloor i U_K_i.1) U_K_i (U_raw i) q) := by
    intro i
    have hprev : ∀ j : Fin s, j ≤ i → StageDistReal j.castSucc := fun j _ =>
      hstage_dist j.1 (le_of_lt j.2)
    have hEx := prop_explicit_step_realizable S hS_pos K hm_x hm_ε i dir hdt
      (fun j => vε j.castSucc) (fun j => duε j.castSucc) (fun j => aEps j.castSucc)
      (fun j => fε j.castSucc) (fun j => fεLo j.castSucc) (fun j => fεHi j.castSucc)
      (fun j _ => hvε j) (fun j _ => haEps j)
      (fun j hj => (hprev j hj).1) (fun j hj => (hprev j hj).2.1)
      (fun j hj => (hprev j hj).2.2.1)
      (fun j => aSpace j.castSucc) (fun j => vx j.castSucc) (fun j => fx j.castSucc)
      (fun j => vxLo j.castSucc) (fun j => vxHi j.castSucc)
      (fun j => fxLo j.castSucc) (fun j => fxHi j.castSucc)
      (fun j _ => haSpace j) (fun j _ => hvx j) (fun j hj => (hprev j hj).2.2.2.1)
      (fun j _ => hvxLo j) (fun j _ => hvxHi j)
      (fun j hj => (hprev j hj).2.2.2.2.1) (fun j hj => (hprev j hj).2.2.2.2.2)
      (fun j _ => hcfl_ε j) (fun j _ => hcfl_x j)
    have hStage := prop_realizable_stage_values_of_explicit S i (hvK i) hdt hEx.2 hEx.1
      (hlam_pos i) (hlam1 i) (hchi i) (hchikappa i) (hJEq i) (htend i)
    have hFloor := hmFloor i _ (isRealizable_iff_gap.mp hStage.1).1
    exact ⟨hStage.1, hStage.2,
      limitMoments_realizable hFloor.1 hFloor.2 hStage.1 hStage.2 (hU_raw_eu i)⟩
  let last : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have hlast := hall last
  refine ⟨hall, ?_, ?_⟩
  · rw [hU_next]; exact hlast.1
  · rw [hU_next]; exact hlast.2.1

/-! ### Section 3: Joint Non-Vacuity Witnesses (Relativistic and Collisional IMEX PD-ARS) -/

private lemma isRealizableDist_const_one : IsRealizableDist (fun _ : Sphere2 => (1 : ℝ)) := by
  rw [isRealizableDist_def, sphereMeasure_def]
  refine ⟨integrable_const (1 : ℝ), fun _ => zero_le_one, ?_⟩
  rw [integral_const, smul_eq_mul, mul_one]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one]
  exact zero_lt_one

private def witnessVel : Vec3 :=
  WithLp.toLp 2 ![(1 : ℝ) / 10, 0, 0]

private lemma norm_witnessVel : ‖witnessVel‖ = (1 : ℝ) / 10 := by
  have hsq : ‖witnessVel‖ ^ 2 = ((1 : ℝ) / 10) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp [witnessVel]
  nlinarith [norm_nonneg witnessVel]

private def witnessDu : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => if μ = 1 ∧ ν = 1 then (1 : ℝ) / 10 else 0

private def witnessElement : DGElement 1 where
  εL := 1
  εH := 2
  hεL_nonneg := zero_le_one
  hε_lt := one_lt_two
  xL _ := 0
  xH _ := 1
  hx_lt _ := zero_lt_one

/-- Joint non-vacuity witness for **Theorem 1**, **Proposition 6**, **Proposition 5**, and
**Appendix B** (Banach contraction): on the 2-stage IMEX PD-ARS scheme (`imexPDARSShuOsher`,
`s = 2`, `cHatMin = 1`), 1D phase-space element `[1, 2] × [0, 1]`, nonzero relativistic velocity
`v = (1/10, 0, 0)` (`‖v‖ = 1/10 < 0.221075`), nonzero velocity gradient `∂₁ v₁ = 1/10`, and
strictly positive time step `dt > 0`, all hypotheses of `thm_realizable_scheme` hold jointly and
the modified Richardson iteration converges uniquely via `momentConv_converges_unique`, producing
a strictly realizable Eulerian final state `U_next`. -/
theorem joint_nonvacuous_relativistic_imexPDARS :
    ∃ (v : Vec3) (du : Matrix (Fin 4) (Fin 4) ℝ) (dt : ℝ) (U_next : MomentPair),
      0 < dt ∧ 0 < ‖v‖ ∧ ‖v‖ < 221075 / 1000000 ∧
      0 < aMaxEps v du ∧
      IsRealizable U_next ∧ IsEulerianMoment U_next := by
  have hv_norm : ‖witnessVel‖ = (1 : ℝ) / 10 := norm_witnessVel
  have hv_lt : ‖witnessVel‖ < 221075 / 1000000 := by rw [hv_norm]; norm_num
  have hv1 : ‖witnessVel‖ < 1 := by rw [hv_norm]; norm_num
  have hWpos : 0 < lorentzW witnessVel := lorentzW_pos hv1
  have hwε_pos : 0 < (Quadrature.gaussLobattoUnitRule 2).weights (Fin.last 2) :=
    Quadrature.isPositive_gaussLobattoUnitRule (by norm_num) (Fin.last 2)
  have hwx_pos : 0 < (Quadrature.gaussLobattoUnitRule 1).weights (Fin.last 1) :=
    Quadrature.isPositive_gaussLobattoUnitRule le_rfl (Fin.last 1)
  have haEps_pos : 0 < aMaxEps witnessVel witnessDu := by
    let ω₁ : Sphere2 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0, 0], by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![(1 : ℝ), 0, 0]‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0, 0])]⟩
    have hq_le := abs_energyShiftQ_le_aMaxEps hv1 witnessDu ω₁
    have hq_pos : 0 < energyShiftQ witnessVel witnessDu ω₁ := by
      rw [energyShiftQ_def]
      simp only [witnessDu, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue,
        zero_ne_one, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add,
        show ¬((2 : Fin 4) = 1) by decide, show ¬((3 : Fin 4) = 1) by decide, and_self]
      have hinner : ⟪witnessVel, (ω₁ : Vec3)⟫ = (1 : ℝ) / 10 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [witnessVel, ω₁]
      have h1 : 0 < uFourVec witnessVel 1 + lagrangianDir witnessVel ω₁ 1 := by
        have h1eq : (1 : Fin 4) = (0 : Fin 3).succ := rfl
        rw [h1eq, uFourVec_succ, lagrangianDir_succ, hinner]
        have hv0 : witnessVel 0 = (1 : ℝ) / 10 := by simp [witnessVel]
        have hω0 : (ω₁ : Vec3) 0 = 1 := by simp [ω₁]
        rw [hv0, hω0]
        have hden : 0 < lorentzW witnessVel + 1 := by linarith
        have hterm : 0 ≤ lorentzW witnessVel ^ 2 / (lorentzW witnessVel + 1) *
            ((1 : ℝ) / 10) * ((1 : ℝ) / 10) := by positivity
        linarith
      positivity
    exact lt_of_lt_of_le (abs_pos.mpr (ne_of_gt hq_pos)) hq_le
  set dtEps : ℝ := lorentzW witnessVel * (1 - ‖witnessVel‖) *
      (Quadrature.gaussLobattoUnitRule 2).weights (Fin.last 2) * witnessElement.dEps /
      ((1 + 1 : ℝ) * witnessElement.εH * aMaxEps witnessVel witnessDu)
  set dtX : ℝ := (Quadrature.gaussLobattoUnitRule 1).weights (Fin.last 1) *
      witnessElement.dx 0 / ((1 + 1 : ℝ) * 1)
  have hdtEps_pos : 0 < dtEps := by
    have h1 : 0 < 1 - ‖witnessVel‖ := by linarith
    have h2 : 0 < witnessElement.dEps := witnessElement.dEps_pos
    have h3 : 0 < witnessElement.εH := by simp [witnessElement]
    positivity
  have hdtX_pos : 0 < dtX := by
    have h1 : 0 < witnessElement.dx 0 := witnessElement.dx_pos 0
    positivity
  set dt : ℝ := min dtEps dtX
  have hdt_pos : 0 < dt := lt_min hdtEps_pos hdtX_pos
  have hS_pos : 0 < imexPDARSShuOsher.maxCHat := by
    have h := imexPDARSShuOsher_cHatMin
    rw [ShuOsherIMEX.cHatMin_def] at h
    have h1 : imexPDARSShuOsher.maxCHat = 1 := by
      have := congrArg Inv.inv h; simpa using this
    linarith
  let fConst : Sphere2 → ℝ := fun _ => 1
  have hfConst : IsRealizableDist fConst := isRealizableDist_const_one
  let U_Ex_fn : Fin 2 → MomentPair := fun i =>
    stageExplicitCellAvg (m_x := 1) (m_ε := 2) (m_lg := 0)
      imexPDARSShuOsher witnessElement (fun _ => 0) dt
      (fun _ _ => witnessVel) (fun _ _ => witnessDu)
      (fun _ _ => aMaxEps witnessVel witnessDu)
      (fun _ _ _ => fConst) (fun _ _ => fConst) (fun _ _ => fConst)
      (fun _ _ => 1) (fun _ _ _ _ => witnessVel) (fun _ _ _ _ => fConst)
      (fun _ _ _ => witnessVel) (fun _ _ _ => witnessVel)
      (fun _ _ _ => fConst) (fun _ _ _ => fConst) i
  have hcfl_ε : ∀ j : Fin 2, ∀ qx : Fin 1 → Fin 1,
      ((1 : ℕ) + 1 : ℝ) * dt * witnessElement.εH * aMaxEps witnessVel witnessDu ≤
        imexPDARSShuOsher.cHatMin * lorentzW witnessVel * (1 - ‖witnessVel‖) *
          (Quadrature.gaussLobattoUnitRule 2).weights (Fin.last 2) * witnessElement.dEps := by
    intro _ _
    rw [imexPDARSShuOsher_cHatMin, one_mul]
    have hden : 0 < ((1 : ℕ) + 1 : ℝ) * witnessElement.εH * aMaxEps witnessVel witnessDu := by
      have : (0 : ℝ) < witnessElement.εH := by simp [witnessElement]
      positivity
    have hle : dt ≤ dtEps := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hle hden.le
    have hcalc : dtEps * (((1 : ℕ) + 1 : ℝ) * witnessElement.εH * aMaxEps witnessVel witnessDu) =
        lorentzW witnessVel * (1 - ‖witnessVel‖) *
          (Quadrature.gaussLobattoUnitRule 2).weights (Fin.last 2) * witnessElement.dEps := by
      have hεH_ne : witnessElement.εH ≠ 0 := by simp [witnessElement]
      dsimp only [dtEps]; push_cast; field_simp [ne_of_gt hden, hεH_ne]
    linarith
  have hcfl_x : ∀ j : Fin 2, ∀ ℓ : Fin 1,
      dt ≤ imexPDARSShuOsher.cHatMin *
        ((Quadrature.gaussLobattoUnitRule 1).weights (Fin.last 1) * witnessElement.dx ℓ /
          (((1 : ℕ) + 1 : ℝ) * 1)) := by
    intro _ ℓ
    fin_cases ℓ
    rw [imexPDARSShuOsher_cHatMin, one_mul]
    push_cast
    exact min_le_right dtEps dtX
  have hEx_all : ∀ i : Fin 2, IsRealizable (U_Ex_fn i) ∧ IsEulerianMoment (U_Ex_fn i) := fun i =>
    prop_explicit_step_realizable imexPDARSShuOsher hS_pos witnessElement le_rfl (by norm_num)
      i (fun _ => 0) hdt_pos.le
      (fun _ _ => witnessVel) (fun _ _ => witnessDu) (fun _ _ => aMaxEps witnessVel witnessDu)
      (fun _ _ _ => fConst) (fun _ _ => fConst) (fun _ _ => fConst)
      (fun _ _ _ => hv1) (fun _ _ _ ω => abs_energyShiftQ_le_aMaxEps hv1 witnessDu ω)
      (fun _ _ _ _ => hfConst) (fun _ _ _ => hfConst) (fun _ _ _ => hfConst)
      (fun _ _ => 1) (fun _ _ _ _ => witnessVel) (fun _ _ _ _ => fConst)
      (fun _ _ _ => witnessVel) (fun _ _ _ => witnessVel)
      (fun _ _ _ => fConst) (fun _ _ _ => fConst)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => hv1) (fun _ _ _ _ _ => hfConst)
      (fun _ _ _ _ => hv1) (fun _ _ _ _ => hv1)
      (fun _ _ _ _ => hfConst) (fun _ _ _ _ => hfConst)
      (fun j _ qx => hcfl_ε j qx) (fun j _ ℓ => hcfl_x j ℓ)
  set lam : ℝ := (1 + ‖witnessVel‖)⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr (by linarith [norm_nonneg witnessVel])
  have hconv_ex : ∀ i : Fin 2, ∃ Mstar : MomentPair,
      Filter.Tendsto
        (fun k => (collisionMap witnessVel (algebraicPressureTensor witnessVel) lam
          (imexPDARSShuOsher.aDiag i * dt) 0 0 0
          (conservedToHat witnessVel (U_Ex_fn i)))^[k] (conservedToHat witnessVel (U_Ex_fn i)))
        Filter.atTop (nhds Mstar) := by
    intro i
    have hhat := lemma_realizable_hat_moments hv1 (hEx_all i).2 (hEx_all i).1
    obtain ⟨Mstar, ⟨_, _, _, hconv⟩, _⟩ :=
      momentConv_converges_unique hv_lt hlam_pos le_rfl hhat.1 hhat.2
    refine ⟨Mstar, ?_⟩
    have heq : collisionMap witnessVel (algebraicPressureTensor witnessVel) lam
        (imexPDARSShuOsher.aDiag i * dt) 0 0 0 (conservedToHat witnessVel (U_Ex_fn i)) =
        momentConvMap witnessVel (algebraicPressureTensor witnessVel) lam
          (conservedToHat witnessVel (U_Ex_fn i)) :=
      funext fun M => collisionMap_zero_opacities witnessVel (algebraicPressureTensor witnessVel)
        lam (imexPDARSShuOsher.aDiag i * dt) 0 (conservedToHat witnessVel (U_Ex_fn i)) M
    rw [heq]
    exact (hconv (conservedToHat witnessVel (U_Ex_fn i)) hhat.1 hhat.2).2
  choose Mstar hMstar using hconv_ex
  let U_K : Fin 2 → MomentPair := fun i =>
    hatToConserved witnessVel
      (primToHat witnessVel (algebraicPressureTensor witnessVel (Mstar i)) (Mstar i))
  have hthm := thm_realizable_scheme (Q := Fin 1) Nat.zero_lt_two imexPDARSShuOsher hS_pos
    witnessElement le_rfl (by norm_num) (fun _ => 0) hdt_pos.le
    (fun _ _ => witnessVel) (fun _ _ => witnessDu) (fun _ _ => aMaxEps witnessVel witnessDu)
    (fun _ _ _ => fConst) (fun _ _ => fConst) (fun _ _ => fConst)
    (fun _ _ => 1) (fun _ _ _ _ => witnessVel) (fun _ _ _ _ => fConst)
    (fun _ _ _ => witnessVel) (fun _ _ _ => witnessVel)
    (fun _ _ _ => fConst) (fun _ _ _ => fConst)
    (fun _ _ => hv1) (fun _ _ ω => abs_energyShiftQ_le_aMaxEps hv1 witnessDu ω)
    (fun _ _ => le_rfl) (fun _ _ _ _ => hv1) (fun _ _ _ => hv1) (fun _ _ _ => hv1)
    hcfl_ε hcfl_x
    (fun _ _ => hfConst) (fun _ => hfConst) (fun _ => hfConst)
    (fun _ _ _ => hfConst) (fun _ _ => hfConst) (fun _ _ => hfConst)
    (fun _ => witnessVel) (fun _ => lam) (fun _ => 0) (fun _ => 0) (fun _ => 0) Mstar
    (fun _ => hv1) (fun _ => hlam_pos) (fun _ => le_rfl)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hMstar
    (fun i _ => U_K i) (fun _ E => E / 2)
    (fun i _ => isEulerianMoment_hatToConserved witnessVel _)
    (fun _ E hE => ⟨half_pos hE, by linarith⟩)
    (fun _ _ => ⟨fun _ _ => hfConst, fun _ => hfConst, fun _ => hfConst,
      fun _ _ _ => hfConst, fun _ _ => hfConst, fun _ _ => hfConst⟩)
    (U_K 1) rfl
  exact ⟨witnessVel, witnessDu, dt, U_K 1, hdt_pos, by rw [hv_norm]; norm_num, hv_lt,
    haEps_pos, hthm.2.1, hthm.2.2⟩

/-- Joint non-vacuity witness for **Proposition 6** and the implicit backward-Euler collision
equation Eq. (1370) with strictly positive opacities (`χ = 1/2`, `κ = 1`, `J_Eq = 1`),
strictly positive `dt = 1/2`, and explicit geometric convergence of the modified Richardson
collision iterates on `imexPDARSShuOsher` (`aDiag 0 = 1`) to a strictly realizable post-collision
fixed point distinct from the explicit predictor `U_Ex`. -/
theorem joint_nonvacuous_collisional_imexPDARS :
    ∃ (U_Ex Mstar U_K : MomentPair),
      IsRealizable U_Ex ∧ IsEulerianMoment U_Ex ∧
      IsRealizable U_K ∧ IsEulerianMoment U_K ∧
      U_K ≠ U_Ex ∧
      U_K = U_Ex + (imexPDARSShuOsher.aDiag 0 * ((1 : ℝ) / 2)) •
        collisionSource 0 ((1 : ℝ) / 2) 1 1 Mstar := by
  let U_Ex : MomentPair := (2, 0)
  let dtau : ℝ := imexPDARSShuOsher.aDiag 0 * ((1 : ℝ) / 2)
  have hdtau_eq : dtau = (1 : ℝ) / 2 := by
    dsimp only [dtau]; rw [imexPDARSShuOsher_aDiag_zero]; norm_num
  have hv0 : ‖(0 : Vec3)‖ < 1 := by simp
  have hW0 : lorentzW (0 : Vec3) = 1 := lorentzW_zero
  have hUe : IsEulerianMoment U_Ex := by rw [isEulerianMoment_def]; rfl
  have hUr : IsRealizable U_Ex := by
    rw [isRealizable_eulerian_iff hUe]; simp [U_Ex]
  have hhat0 : conservedToHat (0 : Vec3) U_Ex = U_Ex := by
    ext
    · simp [conservedToHat_def, hW0, U_Ex]
    · rename_i μ; refine Fin.cases ?_ (fun i => ?_) μ <;>
        simp [conservedToHat_def, hW0, U_Ex]
  let Q := collisionMap (0 : Vec3) (algebraicPressureTensor 0) ((1 : ℝ) / 2) dtau
    ((1 : ℝ) / 2) 1 1 (conservedToHat 0 U_Ex)
  let Mstar : MomentPair := ((9 : ℝ) / 5, 0)
  have hprim_zero : ∀ J : ℝ,
      primToHat (0 : Vec3) (algebraicPressureTensor 0 (J, 0)) (J, 0) = (J, 0) := fun J => by
    ext
    · simp [primToHat_def, hW0]
    · rename_i μ; refine Fin.cases ?_ (fun i => ?_) μ <;>
        simp [primToHat_def, hW0]
  have hQ_step : ∀ J : ℝ,
      Q (J, 0) = ((9 : ℝ) / 5 + ((4 : ℝ) / 9) * (J - (9 : ℝ) / 5), 0) := fun J => by
    dsimp only [Q]
    rw [hhat0, collisionMap_def]; dsimp only
    rw [hprim_zero J, hW0, hdtau_eq]
    ext
    · simp only [U_Ex]; ring
    · rename_i μ; refine Fin.cases ?_ (fun i => ?_) μ <;> simp [U_Ex]
  have hiter : ∀ k : ℕ, Q^[k] U_Ex = ((9 : ℝ) / 5 + ((4 : ℝ) / 9) ^ k * ((1 : ℝ) / 5), 0) := by
    intro k
    induction k with
    | zero =>
      ext
      · simp [U_Ex]; norm_num
      · simp [U_Ex]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hQ_step]
      ext
      · ring
      · rfl
  have htend : Filter.Tendsto (fun k => Q^[k] (conservedToHat 0 U_Ex))
      Filter.atTop (nhds Mstar) := by
    rw [hhat0]
    have hfun : (fun k => Q^[k] U_Ex) =
        fun k => ((9 : ℝ) / 5 + ((4 : ℝ) / 9) ^ k * ((1 : ℝ) / 5), (0 : Vec4)) :=
      funext hiter
    rw [hfun]
    have hpow : Filter.Tendsto (fun k : ℕ => ((4 : ℝ) / 9) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hfst : Filter.Tendsto (fun k : ℕ => (9 : ℝ) / 5 + ((4 : ℝ) / 9) ^ k * ((1 : ℝ) / 5))
        Filter.atTop (nhds ((9 : ℝ) / 5)) := by
      simpa using (tendsto_const_nhds.add (hpow.mul tendsto_const_nhds))
    exact hfst.prodMk_nhds tendsto_const_nhds
  have hprop := prop_realizable_stage_values_of_explicit imexPDARSShuOsher 0 hv0 (by norm_num)
    hUe hUr (by norm_num) (by simp; norm_num) (by norm_num) (by norm_num) (by norm_num) htend
  have hfix : Q Mstar = Mstar := by
    rw [hQ_step]; ext <;> simp [Mstar]
  have heq := implicit_update_eq_of_collisionMap_fixedPoint hv0 hUe
    (by norm_num) (by rw [hdtau_eq]; norm_num) (by norm_num) (by norm_num) hfix
  let U_K := hatToConserved 0 (primToHat 0 (algebraicPressureTensor 0 Mstar) Mstar)
  have hUK_eq : U_K = Mstar := by
    dsimp only [U_K]
    rw [hprim_zero ((9 : ℝ) / 5)]
    ext
    · simp [hatToConserved_def, hW0, Mstar]
    · rename_i μ; refine Fin.cases ?_ (fun i => ?_) μ <;>
        simp [hatToConserved_def, hW0, Mstar]
  have hne : U_K ≠ U_Ex := fun h => by
    rw [hUK_eq] at h
    have h1 := congrArg Prod.fst h
    norm_num [Mstar, U_Ex] at h1
  exact ⟨U_Ex, Mstar, U_K, hUr, hUe, hprop.1, hprop.2, hne, heq⟩

end
end

end Papers.arxiv_2501_06388
