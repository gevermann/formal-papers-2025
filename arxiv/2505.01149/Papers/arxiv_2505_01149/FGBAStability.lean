module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Shen, Simon Levin, Denis D.
   Patterson, "Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and
   timescale separation", arXiv:2505.01149 (v1), https://arxiv.org/abs/2505.01149v1, DOI:
   https://doi.org/10.1007/s00285-026-02363-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01149.GBAAnalysis
public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import PaperLib.Analysis.ODE.Chetaev

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# FGBA Invasion Stability, Forward Invariance, and Transcritical Bifurcation

This module formalizes the 3D reduced FGBA stability, invariance, and bifurcation results from
`arXiv:2505.01149v1` (Section 3.1.1 Proposition 3, Section 3.2 Proposition 4, and Appendix A
`\label{secA1}`) under standard Lean axioms:

1. **Proposition 3 (`\label{eqn:GBA_stability}`, `L416-435`)**:
   - `fgbaJacobianAtGBA`, `hasFDerivAt_fgbaField3_at_gba`, `fgbaJacobianAtGBA_charpoly`,
     `isHurwitzStable_fgbaJacobianAtGBA_iff`: `3 × 3` linearization at `(0, \overline{G},
     \overline{B})`, block-triangular characteristic polynomial factorization, and exact Hurwitz
     threshold `\varphi_G \overline{G} + \varphi_A \overline{A} < \beta_F \overline{B} +
     \Phi_F(\overline{G}) + \mu`.
   - `exists_ball_localExpDecay_fgba_at_gba`: nonlinear local exponential stability when
     `\varphi_G \overline{G} + \varphi_A \overline{A} < \beta_F \overline{B} +
     \Phi_F(\overline{G}) + \mu`.
   - `not_isLyapunovStableIn_fgbaTetrahedron_of_invasion`: nonlinear Chetaev instability inside
     `fgbaTetrahedron` when `\beta_F \overline{B} + \Phi_F(\overline{G}) + \mu <
     \varphi_G \overline{G} + \varphi_A \overline{A}`.
2. **Proposition 4 (`\label{prop.fwd.FGBA}`, `L490-492`, Appendix A `L692-703`)**:
   - `mfField4_inward`, `fgbaTetrahedron_mem_of_localODESol`,
     `isPositivelyInvariant_fgbaTetrahedron`, `fgba_existsUnique_sol_on_Icc`: forward invariance
     (`t ≥ 0`) and global existence and uniqueness on `[0, T]` inside `fgbaTetrahedron` for both
     general `(\varphi_G, \varphi_A)` and `\varphi = \varphi_G = \varphi_A`.
3. **Section 3.2 (`L494-520`) — Transcritical bifurcation and parameter sensitivities**:
   - `transcriticalQ`, `transcriticalQ_eq_fgbaField3_zero`, `hasDerivAt_transcriticalQ_zero`,
     `deriv_transcriticalQ_zero_eq_zero_iff`, `deriv_deriv_transcriticalQ_zero`,
     `exists_fgba_transcritical_branch`: Hadamard divided-slope transcritical bifurcation at
     `\overline{B}(0) = (\varphi - \tilde{\mu}) / (\varphi + \beta_F)` with exact secondary-branch
     slope and stability exchange.
   - `transcritical_branch_sensitivity_phi`, `transcritical_branch_sensitivity_betaF`,
     `transcritical_branch_sensitivity_muTilde`: exact first-order implicit parameter
     sensitivities at the branch point.

## Source correspondence

* `arxiv_plain_version.tex` (`arXiv:2505.01149v1`):
  - Section 3.1.1 (Proposition 3, lines 416-435):
    `fgbaJacobianAtGBA`, `hasFDerivAt_fgbaField3_at_gba`, `fgbaJacobianAtGBA_charpoly`,
    `isHurwitzStable_fgbaJacobianAtGBA_iff`, `exists_ball_localExpDecay_fgba_at_gba`,
    `not_isLyapunovStableIn_fgbaTetrahedron_of_invasion`.
  - Section 3.2 (Proposition 4, lines 490-492) & Appendix A
    (lines 692-703): `mfField4_inward`, `fgbaTetrahedron_mem_of_localODESol`,
    `isPositivelyInvariant_fgbaTetrahedron`, `fgba_existsUnique_sol_on_Icc`.
  - Section 3.2 (lines 494-520): `transcriticalQ`, `transcriticalQ_eq_fgbaField3_zero`,
    `hasDerivAt_transcriticalQ_zero`, `deriv_transcriticalQ_zero_eq_zero_iff`,
    `deriv_deriv_transcriticalQ_zero`, `exists_fgba_transcritical_branch`,
    `transcritical_branch_sensitivity_phi`, `transcritical_branch_sensitivity_betaF`,
    `transcritical_branch_sensitivity_muTilde`.

## Formalization Notes

* Section 3.2 (Proposition 4, line 491) states invariance of `fgbaTetrahedron` "for all times
  `t ∈ ℝ`"; backward-in-time trajectories exit `fgbaTetrahedron` in finite time, whereas Appendix A
  (lines 692-703) establishes forward invariance for `t ≥ 0`. Here we formalize forward invariance
  (`t ≥ 0`) and global well-posedness on `[0, T]`.
* Section 3.2 (line 517) prints `[-1 / (φ + βF)^2] δμ̃` instead of `[-1 / (φ + βF)] δμ̃`;
  `transcritical_branch_sensitivity_muTilde` proves the exact coefficient `-1 / (φ + βF)`.
-/

public section

namespace Papers.arxiv_2505_01149

open Filter Matrix Metric Polynomial Set Topology
open scoped ContDiff NNReal

/-! ### 1. Proposition 3: Linearization and Forest-Invasion Stability/Instability -/

/-- `3 × 3` Jacobian matrix `\mathbf{J}(F = 0, G, B)` of `fgbaField3` at the forest-free
boundary `F = 0` (`arXiv:2505.01149v1`, lines 428-432). -/
def fgbaJacobianAtGBA (φG φA βF βG μ q γ ΦG ΦG' ΦF G B : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![φG * G + φA * (1 - G - B) - βF * B - ΦF - μ, 0, 0],
      ![-γ - φG * G + μ, -γ - ΦG' * G - ΦG - βG * B, -γ - βG * G],
      ![ΦF + βF * B, ΦG' * G + ΦG + βG * B, -q + βG * G]]

theorem fgbaJacobianAtGBA_def (φG φA βF βG μ q γ ΦG ΦG' ΦF G B : ℝ) :
    fgbaJacobianAtGBA φG φA βF βG μ q γ ΦG ΦG' ΦF G B =
      Matrix.of
        ![![φG * G + φA * (1 - G - B) - βF * B - ΦF - μ, 0, 0],
          ![-γ - φG * G + μ, -γ - ΦG' * G - ΦG - βG * B, -γ - βG * G],
          ![ΦF + βF * B, ΦG' * G + ΦG + βG * B, -q + βG * G]] := by
  simp [fgbaJacobianAtGBA]

@[simp] theorem fgbaJacobianAtGBA_apply (φG φA βF βG μ q γ ΦG ΦG' ΦF G B : ℝ) (i j : Fin 3) :
    fgbaJacobianAtGBA φG φA βF βG μ q γ ΦG ΦG' ΦF G B i j =
      (![![φG * G + φA * (1 - G - B) - βF * B - ΦF - μ, 0, 0],
         ![-γ - φG * G + μ, -γ - ΦG' * G - ΦG - βG * B, -γ - βG * G],
         ![ΦF + βF * B, ΦG' * G + ΦG + βG * B, -q + βG * G]] :
        Fin 3 → Fin 3 → ℝ) i j := by
  simp [fgbaJacobianAtGBA]

private lemma hasFDerivAt_continuousAt_mul_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g h : E → ℝ} {x₀ : E} {h' : E →L[ℝ] ℝ}
    (hg : ContinuousAt g x₀) (hh : HasFDerivAt h h' x₀) (hh0 : h x₀ = 0) :
    HasFDerivAt (fun y ↦ g y * h y) (g x₀ • h') x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun z : E ↦ g (x₀ + z) * h (x₀ + z) - g x₀ * h x₀ - (g x₀ • h') z) =
      fun z ↦ (g (x₀ + z) - g x₀) * (h (x₀ + z) - h x₀ - h' z) +
        (g (x₀ + z) - g x₀) * h' z + g x₀ * (h (x₀ + z) - h x₀ - h' z) := by
    ext z; simp only [hh0, smul_apply, smul_eq_mul]; ring
  rw [h1]
  have hlim : Tendsto (fun z : E ↦ g (x₀ + z) - g x₀) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : E ↦ g (x₀ + z)) 0 :=
      (by simpa using hg : ContinuousAt g (x₀ + 0)).comp
        (continuous_const.add continuous_id).continuousAt
    simpa using hc.tendsto.sub_const (g x₀)
  have ho : (fun z : E ↦ h (x₀ + z) - h x₀ - h' z) =o[𝓝 0] fun z ↦ z :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp hh
  have hterm1 :
      (fun z : E ↦ (g (x₀ + z) - g x₀) * (h (x₀ + z) - h x₀ - h' z)) =o[𝓝 0] fun z ↦ z := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hg_small : ∀ᶠ z : E in 𝓝 0, ‖g (x₀ + z) - g x₀‖ ≤ c := by
      have hball : Metric.ball (0 : ℝ) c ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hc
      filter_upwards [hlim hball] with z hz
      rw [mem_preimage, mem_ball, dist_zero_right] at hz
      exact hz.le
    have hh_small : ∀ᶠ z : E in 𝓝 0, ‖h (x₀ + z) - h x₀ - h' z‖ ≤ 1 * ‖z‖ :=
      (Asymptotics.isLittleO_iff.mp ho) zero_lt_one
    filter_upwards [hg_small, hh_small] with z hgz hhz
    calc ‖(g (x₀ + z) - g x₀) * (h (x₀ + z) - h x₀ - h' z)‖
      _ = ‖g (x₀ + z) - g x₀‖ * ‖h (x₀ + z) - h x₀ - h' z‖ := norm_mul _ _
      _ ≤ c * (1 * ‖z‖) := mul_le_mul hgz hhz (norm_nonneg _) hc.le
      _ = c * ‖z‖ := by ring
  have hterm2 : (fun z : E ↦ (g (x₀ + z) - g x₀) * h' z) =o[𝓝 0] fun z ↦ z := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hnorm_pos : 0 < ‖h'‖ + 1 := by positivity
    have hg_small : ∀ᶠ z : E in 𝓝 0, ‖g (x₀ + z) - g x₀‖ ≤ c / (‖h'‖ + 1) := by
      have hball : Metric.ball (0 : ℝ) (c / (‖h'‖ + 1)) ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (div_pos hc hnorm_pos)
      filter_upwards [hlim hball] with z hz
      rw [mem_preimage, mem_ball, dist_zero_right] at hz
      exact hz.le
    filter_upwards [hg_small] with z hgz
    calc ‖(g (x₀ + z) - g x₀) * h' z‖
      _ = ‖g (x₀ + z) - g x₀‖ * ‖h' z‖ := norm_mul _ _
      _ ≤ (c / (‖h'‖ + 1)) * ((‖h'‖ + 1) * ‖z‖) := by
          gcongr
          exact (h'.le_opNorm z).trans (by nlinarith [norm_nonneg z])
      _ = c * ‖z‖ := by field_simp [hnorm_pos.ne']
  have hterm3 : (fun z : E ↦ g x₀ * (h (x₀ + z) - h x₀ - h' z)) =o[𝓝 0] fun z ↦ z :=
    ho.const_mul_left (g x₀)
  exact (hterm1.add hterm2).add hterm3

/-- Fréchet derivative of `fgbaField3` at `![0, G, B]` whenever `HasDerivAt ΦG ΦG' G` and
`ContinuousAt ΦF G` (`arXiv:2505.01149v1`, lines 424-432). -/
theorem hasFDerivAt_fgbaField3_at_gba (φG φA βF βG μ q γ G B : ℝ)
    {ΦG ΦF : ℝ → ℝ} {ΦG' : ℝ}
    (hΦG : HasDerivAt ΦG ΦG' G) (hΦF : ContinuousAt ΦF G) :
    HasFDerivAt (fgbaField3 φG φA βF βG μ q γ ΦG ΦF)
      (LinearMap.toContinuousLinearMap
        (fgbaJacobianAtGBA φG φA βF βG μ q γ (ΦG G) ΦG' (ΦF G) G B).mulVecLin)
      ![0, G, B] := by
  let x₀ : Fin 3 → ℝ := ![0, G, B]
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have hp0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) p0 x₀ := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) p1 x₀ := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) p2 x₀ := p2.hasFDerivAt
  have hx₀0 : x₀ 0 = 0 := by simp [x₀]
  have hx₀1 : x₀ 1 = G := by simp [x₀]
  have hx₀2 : x₀ 2 = B := by simp [x₀]
  have hΦF_cont : ContinuousAt (fun y : Fin 3 → ℝ ↦ ΦF (y 1)) x₀ :=
    ContinuousAt.comp (f := fun y : Fin 3 → ℝ ↦ y 1) (g := ΦF) (hx₀1 ▸ hΦF) hp1.continuousAt
  have hΦF_mul : HasFDerivAt (fun y : Fin 3 → ℝ ↦ ΦF (y 1) * y 0) (ΦF G • p0) x₀ := by
    simpa [hx₀1] using hasFDerivAt_continuousAt_mul_zero hΦF_cont hp0 hx₀0
  have hf0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ fgbaField3 φG φA βF βG μ q γ ΦG ΦF y 0)
      ((φG * G + φA * (1 - G - B) - βF * B - ΦF G - μ) • p0) x₀ := by
    let g0 : (Fin 3 → ℝ) → ℝ := fun y ↦
      φG * y 1 + φA * (1 - y 0 - y 1 - y 2) - βF * y 2 - ΦF (y 1) - μ
    have hg0_cont : ContinuousAt g0 x₀ := by
      dsimp only [g0]
      exact (((((continuousAt_const.mul hp1.continuousAt).add
        (continuousAt_const.mul (((continuousAt_const.sub hp0.continuousAt).sub
          hp1.continuousAt).sub hp2.continuousAt))).sub
        (continuousAt_const.mul hp2.continuousAt)).sub hΦF_cont).sub continuousAt_const)
    have hmul := hasFDerivAt_continuousAt_mul_zero hg0_cont hp0 hx₀0
    have hfun : (fun y : Fin 3 → ℝ ↦ g0 y * y 0) =
        fun y ↦ fgbaField3 φG φA βF βG μ q γ ΦG ΦF y 0 := by
      ext y; simp [g0, fgbaField3_zero]; ring
    have hg0_val : g0 x₀ = φG * G + φA * (1 - G - B) - βF * B - ΦF G - μ := by
      simp [g0, hx₀0, hx₀1, hx₀2]
    rwa [hfun, hg0_val] at hmul
  have hΦG_comp : HasFDerivAt (fun y : Fin 3 → ℝ ↦ ΦG (y 1)) (ΦG' • p1) x₀ := by
    simpa [Function.comp_def, hx₀1] using (hx₀1 ▸ hΦG).comp_hasFDerivAt x₀ hp1
  have hΦGy : HasFDerivAt (fun y : Fin 3 → ℝ ↦ ΦG (y 1) * y 1)
      (ΦG G • p1 + G • (ΦG' • p1)) x₀ := by
    convert hΦG_comp.mul hp1 using 1
    rw [hx₀1, add_comm]
  have hβGy : HasFDerivAt (fun y : Fin 3 → ℝ ↦ βG * y 2 * y 1)
      ((βG * B) • p1 + G • (βG • p2)) x₀ := by
    convert (hp2.const_mul βG).mul hp1 using 1
    rw [hx₀1, hx₀2, add_comm]
  have hφGy : HasFDerivAt (fun y : Fin 3 → ℝ ↦ φG * y 0 * y 1)
      ((φG * G) • p0) x₀ := by
    have hm := (hp0.const_mul φG).mul hp1
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hx₀0, hx₀1]; ring
  have hf1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ fgbaField3 φG φA βF βG μ q γ ΦG ΦF y 1)
      ((γ • (-(p0 + p1 + p2)) + μ • p0 - (φG * G) • p0) -
        (ΦG G • p1 + G • (ΦG' • p1)) - ((βG * B) • p1 + G • (βG • p2))) x₀ := by
    have hrem : HasFDerivAt (fun y : Fin 3 → ℝ ↦ γ * (1 - y 0 - y 1 - y 2))
        (γ • (-(p0 + p1 + p2))) x₀ := by
      have hs := (((hasFDerivAt_const (1 : ℝ) x₀).sub hp0).sub hp1).sub hp2
      exact (hs.const_mul γ).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp; ring)
    have hd := (((hrem.add (hp0.const_mul μ)).sub hφGy).sub hΦGy).sub hβGy
    convert hd using 1
    ext y; simp [fgbaField3_one]
  have hβ2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (βG * y 1 + βF * y 0) * y 2)
      ((βG * G) • p2 + (βF * B) • p0 + (βG * B) • p1) x₀ := by
    have hm := ((hp1.const_mul βG).add (hp0.const_mul βF)).mul hp2
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [hx₀0, hx₀1, hx₀2]; ring
  have hf2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ fgbaField3 φG φA βF βG μ q γ ΦG ΦF y 2)
      ((ΦG G • p1 + G • (ΦG' • p1)) + ΦF G • p0 +
        ((βG * G) • p2 + (βF * B) • p0 + (βG * B) • p1) - q • p2) x₀ := by
    have hd := ((hΦGy.add hΦF_mul).add hβ2).sub (hp2.const_mul q)
    convert hd using 1
    ext y; simp [fgbaField3_two]
  let L0 := (φG * G + φA * (1 - G - B) - βF * B - ΦF G - μ) • p0
  let L1 := (γ • (-(p0 + p1 + p2)) + μ • p0 - (φG * G) • p0) -
      (ΦG G • p1 + G • (ΦG' • p1)) - ((βG * B) • p1 + G • (βG • p2))
  let L2 := (ΦG G • p1 + G • (ΦG' • p1)) + ΦF G • p0 +
      ((βG * G) • p2 + (βF * B) • p0 + (βG * B) • p1) - q • p2
  have hpi : HasFDerivAt (fun y i ↦ fgbaField3 φG φA βF βG μ q γ ΦG ΦF y i)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        if i = 0 then L0 else if i = 1 then L1 else L2) x₀ := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa [L0] using hf0
    · simpa [L1] using hf1
    · simpa [L2] using hf2
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i; fin_cases i
  · simp [L0, p0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [L1, p0, p1, p2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [L2, p0, p1, p2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Block lower-triangular factorization of the characteristic polynomial of `fgbaJacobianAtGBA`
into the invasion eigenvalue factor and the `2 × 2` GBA Jacobian characteristic polynomial
(`arXiv:2505.01149v1`, line 434). -/
theorem fgbaJacobianAtGBA_charpoly (φG φA βF βG μ q γ ΦG ΦG' ΦF G B : ℝ) :
    (fgbaJacobianAtGBA φG φA βF βG μ q γ ΦG ΦG' ΦF G B).charpoly =
      (X - C (φG * G + φA * (1 - G - B) - βF * B - ΦF - μ)) *
        (gbaJacobian γ q βG ΦG ΦG' G B).charpoly := by
  have h2 : (gbaJacobian γ q βG ΦG ΦG' G B).charpoly =
      X ^ 2 - C (gbaJacobian γ q βG ΦG ΦG' G B).trace * X +
        C (gbaJacobian γ q βG ΦG ΦG' G B).det := by
    rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      map_add, map_sub, map_mul]
    ring
  rw [Matrix.charpoly_fin_three_eq, h2, Matrix.trace_fin_three, Matrix.det_fin_three,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [fgbaJacobianAtGBA_apply, gbaJacobian_zero_zero, gbaJacobian_zero_one,
    gbaJacobian_one_zero, gbaJacobian_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_zero, map_one, map_add, map_sub,
    map_mul, map_neg]
  ring

/-- **Proposition 3 (spectral criterion, `L416-435`)**: when the
`2 × 2` GBA Jacobian `gbaJacobian γ q βG ΦG ΦG' G B` is Hurwitz stable, the `3 × 3` Jacobian
`fgbaJacobianAtGBA` is Hurwitz stable if and only if
`\varphi_G G + \varphi_A (1 - G - B) < \beta_F B + \Phi_F + \mu`. -/
theorem isHurwitzStable_fgbaJacobianAtGBA_iff {φG φA βF βG μ q γ ΦG ΦG' ΦF G B : ℝ}
    (hJ2 : (gbaJacobian γ q βG ΦG ΦG' G B).IsHurwitzStable) :
    (fgbaJacobianAtGBA φG φA βF βG μ q γ ΦG ΦG' ΦF G B).IsHurwitzStable ↔
      φG * G + φA * (1 - G - B) < βF * B + ΦF + μ := by
  let J := fgbaJacobianAtGBA φG φA βF βG μ q γ ΦG ΦG' ΦF G B
  let J₂ := gbaJacobian γ q βG ΦG ΦG' G B
  let lam := φG * G + φA * (1 - G - B) - βF * B - ΦF - μ
  obtain ⟨htr2, hdet2⟩ := (Matrix.isHurwitzStable_fin_two_iff J₂).mp hJ2
  have h2 : J₂.charpoly = X ^ 2 - C J₂.trace * X + C J₂.det := by
    rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      map_add, map_sub, map_mul]
    ring
  have hchar3 :
      J.charpoly =
        X ^ 3 + C (-lam - J₂.trace) * X ^ 2 + C (lam * J₂.trace + J₂.det) * X +
          C (-lam * J₂.det) := by
    have hf := fgbaJacobianAtGBA_charpoly φG φA βF βG μ q γ ΦG ΦG' ΦF G B
    change J.charpoly = (X - C lam) * J₂.charpoly at hf
    rw [hf, h2]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  have hcoeff := J.charpoly_fin_three
  have ha1 : -J.trace = -lam - J₂.trace := by
    have hc2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) (hchar3.symm.trans hcoeff)
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2
    norm_num at hc2
    linarith
  have ha2 : J.principalMinorSum 2 = lam * J₂.trace + J₂.det := by
    have hc1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) (hchar3.symm.trans hcoeff)
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc1
    norm_num at hc1
    linarith
  have ha3 : -J.det = -lam * J₂.det := by
    have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) (hchar3.symm.trans hcoeff)
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc0
    norm_num at hc0
    linarith
  rw [Matrix.isHurwitzStable_fin_three_iff_charpoly, ha1, ha2, ha3]
  constructor
  · rintro ⟨_, _, h3, _⟩
    have hlam_neg : lam < 0 := by nlinarith
    dsimp only [lam] at hlam_neg
    linarith
  · intro hlt
    have hlam_neg : lam < 0 := by dsimp only [lam]; linarith
    refine ⟨by linarith, by nlinarith, by nlinarith, ?_⟩
    set tr2 := J₂.trace
    set det2 := J₂.det
    have hdiff : (-lam - tr2) * (lam * tr2 + det2) - (-lam * det2) =
        (-tr2) * (lam ^ 2 + lam * tr2 + det2) := by ring
    have hq_pos : 0 < lam ^ 2 + lam * tr2 + det2 := by nlinarith [sq_nonneg lam]
    have hp_pos : 0 < (-tr2) * (lam ^ 2 + lam * tr2 + det2) :=
      mul_pos (neg_pos.mpr htr2) hq_pos
    linarith

/-- **Proposition 3 (nonlinear stability under forest invasion)**:
when `\varphi_G \overline{G} + \varphi_A (1 - \overline{G} - \overline{B}) <
\beta_F \overline{B} + \Phi_F(\overline{G}) + \mu`, the GBA equilibrium `(0, \overline{G},
\overline{B})` is locally exponentially attracting in `ℝ³`. -/
theorem exists_ball_localExpDecay_fgba_at_gba
    {φG φA βF βG μ q γ G B r : ℝ} (hr : 0 < r)
    (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG)
    {ΦG ΦF : ℝ → ℝ} {ΦG' : ℝ}
    (hΦG_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG g)
    (hΦG_deriv : HasDerivAt ΦG ΦG' G) (hΦG'_nonneg : 0 ≤ ΦG')
    (hΦF_cont : ContinuousAt ΦF G)
    (hx_tri : ![G, B] ∈ gbaTriangle) (hx_eq : gbaField2 γ q βG ΦG ![G, B] = 0)
    (hinv : φG * G + φA * (1 - G - B) < βF * B + ΦF G + μ) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt x (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t)) (Ici 0) t) →
        ‖x 0 - ![0, G, B]‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - ![0, G, B]‖ < r ∧
          ‖x t - ![0, G, B]‖ ≤ K * Real.exp (-α * t) * ‖x 0 - ![0, G, B]‖ := by
  obtain ⟨hG_Ioo, hB_pos, -, -⟩ :=
    gbaSteadyState_mem_Ioo_and_ratio hγ hq hβG hΦG_pos hx_tri hx_eq
  obtain ⟨_, hF, hB⟩ :=
    (gbaField2_eq_zero_iff hγ hq hG_Ioo.1.le).mp hx_eq
  have hΦG_nonneg : 0 ≤ ΦG G :=
    (hΦG_pos G ⟨hG_Ioo.1, (hG_Ioo.2.trans_le (min_le_right _ _)).le⟩).le
  have hJ2 := isHurwitzStable_gbaJacobian hγ hq hβG hΦG_nonneg hΦG'_nonneg hG_Ioo hB_pos.le hF hB
  have hJ3 := (isHurwitzStable_fgbaJacobianAtGBA_iff hJ2).mpr hinv
  have hf0 : fgbaField3 φG φA βF βG μ q γ ΦG ΦF ![0, G, B] = 0 := by
    have h0 := congrFun hx_eq 0
    have h1 := congrFun hx_eq 1
    simp only [gbaField2_zero, gbaField2_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h0 h1
    ext i; fin_cases i
    · simp only [Fin.zero_eta, fgbaField3_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
      ring
    · simp only [Fin.mk_one, fgbaField3_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
      linarith
    · simp only [Fin.reduceFinMk, fgbaField3_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
      linarith
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable
    hr hf0 (hasFDerivAt_fgbaField3_at_gba φG φA βF βG μ q γ G B hΦG_deriv hΦF_cont) hJ3

/-- **Proposition 3 (nonlinear Chetaev instability to forest invasion)**: when `\beta_F
\overline{B} + \Phi_F(\overline{G}) + \mu <
\varphi_G \overline{G} + \varphi_A (1 - \overline{G} - \overline{B})`, the GBA equilibrium
`(0, \overline{G}, \overline{B})` is Lyapunov unstable inside `fgbaTetrahedron` (and hence in
`ℝ³`). -/
theorem not_isLyapunovStableIn_fgbaTetrahedron_of_invasion
    {φG φA βF βG μ q γ G B : ℝ}
    (hγ : 0 < γ) (hq : 0 < q) (hβG : 0 < βG)
    {ΦG ΦF : ℝ → ℝ}
    (hΦG_pos : ∀ g ∈ Ioc 0 1, 0 < ΦG g)
    (hΦG_c1 : ContDiff ℝ 1 ΦG) (hΦF_c1 : ContDiff ℝ 1 ΦF)
    (hx_tri : ![G, B] ∈ gbaTriangle) (hx_eq : gbaField2 γ q βG ΦG ![G, B] = 0)
    (hinv : βF * B + ΦF G + μ < φG * G + φA * (1 - G - B)) :
    ¬ ODE.IsLyapunovStableIn (fgbaField3 φG φA βF βG μ q γ ΦG ΦF) fgbaTetrahedron ![0, G, B] ∧
      ¬ ODE.IsLyapunovStable (fgbaField3 φG φA βF βG μ q γ ΦG ΦF) ![0, G, B] := by
  obtain ⟨hG_Ioo, hB_pos, hGB_lt1, -⟩ :=
    gbaSteadyState_mem_Ioo_and_ratio hγ hq hβG hΦG_pos hx_tri hx_eq
  let x₀ : Fin 3 → ℝ := ![0, G, B]
  let g : (Fin 3 → ℝ) → ℝ := fun y ↦
    φG * y 1 + φA * (1 - y 0 - y 1 - y 2) - βF * y 2 - ΦF (y 1) - μ
  have hg_cont : Continuous g := by
    have hΦF_cont : Continuous ΦF := hΦF_c1.continuous
    dsimp only [g]
    fun_prop
  have hg0 : 0 < g x₀ := by
    have hx₀_eq : g x₀ = φG * G + φA * (1 - G - B) - βF * B - ΦF G - μ := by
      simp [g, x₀]
    linarith
  obtain ⟨r₁, hr₁, hr₁_ball⟩ :=
    Metric.continuousAt_iff.mp hg_cont.continuousAt (g x₀ / 2) (half_pos hg0)
  let r₀ : ℝ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  have hv_smooth : ContDiff ℝ 1 (fgbaField3 φG φA βF βG μ q γ ΦG ΦF) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · have hc : ContDiff ℝ 1 (fun y : Fin 3 → ℝ ↦
          (φG * y 1 + φA * (1 - y 0 - y 1 - y 2)) * y 0 - βF * y 2 * y 0 -
            ΦF (y 1) * y 0 - μ * y 0) := by fun_prop
      simpa only [Fin.zero_eta, fgbaField3_zero] using hc
    · have hc : ContDiff ℝ 1 (fun y : Fin 3 → ℝ ↦
          γ * (1 - y 0 - y 1 - y 2) + μ * y 0 - φG * y 0 * y 1 - ΦG (y 1) * y 1 -
            βG * y 2 * y 1) := by fun_prop
      simpa only [Fin.mk_one, fgbaField3_one] using hc
    · have hc : ContDiff ℝ 1 (fun y : Fin 3 → ℝ ↦
          ΦG (y 1) * y 1 + ΦF (y 1) * y 0 + (βG * y 1 + βF * y 0) * y 2 - q * y 2) := by
        fun_prop
      simpa only [Fin.reduceFinMk, fgbaField3_two] using hc
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
  let V : (Fin 3 → ℝ) → ℝ := fun y ↦ y 0
  let V' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun _ ↦ p0
  have hnot_in :
      ¬ ODE.IsLyapunovStableIn (fgbaField3 φG φA βF βG μ q γ ΦG ΦF) fgbaTetrahedron x₀ := by
    refine ODE.not_isLyapunovStableIn_of_chetaev (V' := V') isOpen_univ hr₀ (subset_univ _)
      hv_smooth.locallyLipschitz.locallyLipschitzOn
      p0.continuous.continuousOn (continuousOn_const (c := p0))
      (fun y hy hVy ↦ ?_) (fun δ hδ ↦ ?_)
    · refine ⟨by dsimp [V']; exact p0.hasFDerivAt, ?_⟩
      have hdist : dist y x₀ < r₁ :=
        (mem_closedBall.mp hy).trans_lt (half_lt_self hr₁)
      have hgy_gt : g x₀ / 2 < g y := by
        have habs := Real.dist_eq (g y) (g x₀) ▸ hr₁_ball hdist
        linarith [(abs_lt.mp habs).1]
      have hderiv_eq :
          V' y (fgbaField3 φG φA βF βG μ q γ ΦG ΦF y) = g y * y 0 := by
        simp only [V', p0, ContinuousLinearMap.proj_apply, fgbaField3_zero, g]
        ring
      rw [hderiv_eq]
      exact mul_pos (by linarith) hVy
    · let m : ℝ := min (G / 2) (min (B / 2) ((1 - G - B) / 2))
      have hm : 0 < m := lt_min (half_pos hG_Ioo.1)
        (lt_min (half_pos hB_pos) (half_pos (sub_pos.mpr (by linarith : B < 1 - G))))
      let ε : ℝ := min (δ / 2) m
      have hε : 0 < ε := lt_min (half_pos hδ) hm
      let y₀ : Fin 3 → ℝ := ![ε, G, B]
      have hy₀_ball : y₀ ∈ ball x₀ δ := by
        rw [mem_ball, dist_pi_lt_iff hδ]
        intro i; fin_cases i
        · simp only [y₀, x₀, Real.dist_eq]
          change |ε - 0| < δ
          rw [sub_zero, abs_of_pos hε]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ)
        · simp [y₀, x₀, hδ]
        · simp [y₀, x₀, hδ]
      have hy₀_tet : y₀ ∈ fgbaTetrahedron := by
        rw [mem_fgbaTetrahedron_iff]
        simp only [y₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        have hε_le : ε ≤ (1 - G - B) / 2 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        refine ⟨hε.le, hG_Ioo.1.le, hB_pos.le, by linarith⟩
      exact ⟨y₀, ⟨hy₀_ball, hy₀_tet⟩, by simp [y₀, p0, hε]⟩
  have hx₀_tet : x₀ ∈ fgbaTetrahedron := by
    rw [mem_fgbaTetrahedron_iff]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    exact ⟨le_rfl, hG_Ioo.1.le, hB_pos.le, by linarith⟩
  exact ⟨hnot_in, ODE.not_isLyapunovStable_of_not_isLyapunovStableIn hx₀_tet hnot_in⟩

/-! ### 2. Proposition 4: Forward Invariance and Well-Posedness on `fgbaTetrahedron` -/

/-- Canonical embedding of `(F, G, B) : Fin 3 → ℝ` into the mass-`1` hyperplane
`A = 1 - F - G - B` of `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def fgbaToSimplex (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, x 1, x 2, 1 - x 0 - x 1 - x 2]

/-- Canonical projection from `EuclideanSpace ℝ (Fin 4)` onto `(F, G, B) : Fin 3 → ℝ`. -/
def simplexToFgba (y : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℝ :=
  ![y 0, y 1, y 2]

@[simp] theorem fgbaToSimplex_zero (x : Fin 3 → ℝ) : fgbaToSimplex x 0 = x 0 := by
  simp [fgbaToSimplex]
@[simp] theorem fgbaToSimplex_one (x : Fin 3 → ℝ) : fgbaToSimplex x 1 = x 1 := by
  simp [fgbaToSimplex]
@[simp] theorem fgbaToSimplex_two (x : Fin 3 → ℝ) : fgbaToSimplex x 2 = x 2 := by
  simp [fgbaToSimplex]
@[simp] theorem fgbaToSimplex_three (x : Fin 3 → ℝ) :
    fgbaToSimplex x 3 = 1 - x 0 - x 1 - x 2 := by
  simp [fgbaToSimplex]

@[simp] theorem simplexToFgba_zero (y : EuclideanSpace ℝ (Fin 4)) : simplexToFgba y 0 = y 0 := by
  simp [simplexToFgba]
@[simp] theorem simplexToFgba_one (y : EuclideanSpace ℝ (Fin 4)) : simplexToFgba y 1 = y 1 := by
  simp [simplexToFgba]
@[simp] theorem simplexToFgba_two (y : EuclideanSpace ℝ (Fin 4)) : simplexToFgba y 2 = y 2 := by
  simp [simplexToFgba]

@[simp] theorem simplexToFgba_fgbaToSimplex (x : Fin 3 → ℝ) :
    simplexToFgba (fgbaToSimplex x) = x := by
  ext i; fin_cases i <;> simp

theorem fgbaToSimplex_simplexToFgba {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y 0 + y 1 + y 2 + y 3 = 1) : fgbaToSimplex (simplexToFgba y) = y := by
  ext i; fin_cases i <;> simp [fgbaToSimplex, simplexToFgba]; linarith

theorem fgbaToSimplex_mem_massSimplex_iff {x : Fin 3 → ℝ} :
    fgbaToSimplex x ∈ ODE.massSimplex (Fin 4) 1 ↔ x ∈ fgbaTetrahedron := by
  rw [ODE.mem_massSimplex_iff, mem_fgbaTetrahedron_iff, Fin.sum_univ_four]
  simp only [fgbaToSimplex_zero, fgbaToSimplex_one, fgbaToSimplex_two, fgbaToSimplex_three,
    Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, _⟩
    change 0 ≤ fgbaToSimplex x 3 at h3
    rw [fgbaToSimplex_three] at h3
    exact ⟨h0, h1, h2, by linarith⟩
  · rintro ⟨h0, h1, h2, h012⟩
    refine ⟨⟨h0, h1, h2, ?_⟩, by ring⟩
    change 0 ≤ fgbaToSimplex x 3
    rw [fgbaToSimplex_three]
    linarith

theorem simplexToFgba_mem_fgbaTetrahedron {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ ODE.massSimplex (Fin 4) 1) : simplexToFgba y ∈ fgbaTetrahedron := by
  rw [← fgbaToSimplex_mem_massSimplex_iff, fgbaToSimplex_simplexToFgba]
  · exact hy
  · simpa [Fin.sum_univ_four] using hy.2

/-- Inward-pointing boundary condition for `mfField4` on `ODE.nonnegOrthant (Fin 4)`
(Appendix A, Eqs. `L696-701`). -/
theorem mfField4_inward {φG φA βF βG μ q γ : ℝ} (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hγ : 0 ≤ γ)
    {ΦG ΦF : ℝ → ℝ} (hΦG : ∀ g, 0 ≤ ΦG g) (hΦF : ∀ g, 0 ≤ ΦF g)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ODE.nonnegOrthant (Fin 4))
    (i : Fin 4) (hyi : y i = 0) :
    0 ≤ mfField4 φG φA βF βG μ q γ ΦG ΦF y i := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, mfField4_zero] at hyi ⊢
    rw [hyi]; ring_nf; exact le_rfl
  · simp only [Fin.mk_one, Fin.isValue, mfField4_one] at hyi ⊢
    rw [hyi, mul_zero, mul_zero, mul_zero, sub_zero, sub_zero, sub_zero]
    exact add_nonneg (mul_nonneg hγ (hy 3)) (mul_nonneg hμ (hy 0))
  · simp only [Fin.reduceFinMk, Fin.isValue, mfField4_two] at hyi ⊢
    rw [hyi, mul_zero, mul_zero, add_zero, sub_zero]
    exact add_nonneg (mul_nonneg (hΦG (y 1)) (hy 1)) (mul_nonneg (hΦF (y 1)) (hy 0))
  · simp only [Fin.reduceFinMk, Fin.isValue, mfField4_three] at hyi ⊢
    rw [hyi, mul_zero, mul_zero, sub_zero, sub_zero]
    exact mul_nonneg hq (hy 2)

private lemma hasDerivWithinAt_fgbaToSimplex {φG φA βF βG μ q γ : ℝ} {ΦG ΦF : ℝ → ℝ}
    {x : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t)) s t) :
    HasDerivWithinAt (fun r ↦ fgbaToSimplex (x r))
      (mfField4 φG φA βF βG μ q γ ΦG ΦF (fgbaToSimplex (x t))) s t := by
  have h0 : HasDerivWithinAt (fun r ↦ x r 0)
      (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t) 0) s t := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hx
  have h1 : HasDerivWithinAt (fun r ↦ x r 1)
      (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t) 1) s t := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hx
  have h2 : HasDerivWithinAt (fun r ↦ x r 2)
      (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t) 2) s t := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt t hx
  have h3 : HasDerivWithinAt (fun r ↦ 1 - x r 0 - x r 1 - x r 2)
      (q * x t 2 - γ * (1 - x t 0 - x t 1 - x t 2) -
        φA * x t 0 * (1 - x t 0 - x t 1 - x t 2)) s t := by
    refine (((((hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt).sub h0).sub h1).sub h2).congr_deriv
      ?_
    simp only [fgbaField3_zero, fgbaField3_one, fgbaField3_two]; ring
  let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasDerivWithinAt (fun r ↦ ![x r 0, x r 1, x r 2, 1 - x r 0 - x r 1 - x r 2])
      ![fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t) 0,
        fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t) 1,
        fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t) 2,
        q * x t 2 - γ * (1 - x t 0 - x t 1 - x t 2) -
          φA * x t 0 * (1 - x t 0 - x t 1 - x t 2)] s t := by
    rw [hasDerivWithinAt_pi]; intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have heq : mfField4 φG φA βF βG μ q γ ΦG ΦF (fgbaToSimplex (x t)) =
      e ![fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t) 0,
          fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t) 1,
          fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t) 2,
          q * x t 2 - γ * (1 - x t 0 - x t 1 - x t 2) -
            φA * x t 0 * (1 - x t 0 - x t 1 - x t 2)] := by
    ext i; fin_cases i <;> simp [e, mfField4_zero, mfField4_one, mfField4_two, mfField4_three,
      fgbaField3_zero, fgbaField3_one, fgbaField3_two]
  rw [heq]
  exact e.hasFDerivAt.comp_hasDerivWithinAt t hpi

private lemma lipschitzOnWith_mfField4_boxCube {φG φA βF βG μ q γ R : ℝ} (hR : 0 ≤ R)
    {ΦG ΦF : ℝ → ℝ} {KG KF : ℝ≥0}
    (hΦG_lip : LipschitzOnWith KG ΦG (Icc (-R) R))
    (hΦF_lip : LipschitzOnWith KF ΦF (Icc (-R) R)) :
    ∃ L : ℝ≥0,
      LipschitzOnWith L (mfField4 φG φA βF βG μ q γ ΦG ΦF) (ODE.boxCube (Fin 4) (-R) R) := by
  let MG : ℝ := |ΦG 0| + (KG : ℝ) * R
  let MF : ℝ := |ΦF 0| + (KF : ℝ) * R
  have hΦG_bound : ∀ g ∈ Icc (-R) R, |ΦG g| ≤ MG := fun g hg ↦ by
    have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
    have hd := hΦG_lip.dist_le_mul g hg 0 h0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have htri : |ΦG g| ≤ |ΦG 0| + |ΦG g - ΦG 0| := by
      have hs := abs_sub_le (ΦG g) (ΦG 0) 0; rw [sub_zero, sub_zero, add_comm] at hs; exact hs
    calc |ΦG g| ≤ |ΦG 0| + |ΦG g - ΦG 0| := htri
      _ ≤ |ΦG 0| + (KG : ℝ) * |g| := by linarith
      _ ≤ MG := by dsimp [MG]; gcongr; exact abs_le.mpr hg
  have hΦF_bound : ∀ g ∈ Icc (-R) R, |ΦF g| ≤ MF := fun g hg ↦ by
    have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
    have hd := hΦF_lip.dist_le_mul g hg 0 h0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have htri : |ΦF g| ≤ |ΦF 0| + |ΦF g - ΦF 0| := by
      have hs := abs_sub_le (ΦF g) (ΦF 0) 0; rw [sub_zero, sub_zero, add_comm] at hs; exact hs
    calc |ΦF g| ≤ |ΦF 0| + |ΦF g - ΦF 0| := htri
      _ ≤ |ΦF 0| + (KF : ℝ) * |g| := by linarith
      _ ≤ MF := by dsimp [MF]; gcongr; exact abs_le.mpr hg
  let B : ℝ := 2 * |φG| * R + 2 * |φA| * R + 2 * |βF| * R + 2 * |βG| * R +
    |μ| + |q| + |γ| + MG + (KG : ℝ) * R + MF + (KF : ℝ) * R
  have hB : 0 ≤ B := by dsimp [B, MG, MF]; positivity
  refine ⟨⟨4 * B, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hcoord (i : Fin 4) : |y i - z i| ≤ ‖y - z‖ := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) i
  have hbilin (c : ℝ) (i j : Fin 4) :
      |c * y i * y j - c * z i * z j| ≤ 2 * |c| * R * ‖y - z‖ := by
    calc |c * y i * y j - c * z i * z j|
      _ = |c| * |y i * (y j - z j) + (y i - z i) * z j| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ |c| * (|y i * (y j - z j)| + |(y i - z i) * z j|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ = |c| * (|y i| * |y j - z j| + |y i - z i| * |z j|) := by rw [abs_mul, abs_mul]
      _ ≤ |c| * (R * ‖y - z‖ + ‖y - z‖ * R) := by
          gcongr
          · exact abs_le.mpr (hy i)
          · exact hcoord j
          · exact hcoord i
          · exact abs_le.mpr (hz j)
      _ = 2 * |c| * R * ‖y - z‖ := by ring
  have hΦG_prod : |ΦG (y 1) * y 1 - ΦG (z 1) * z 1| ≤ (MG + (KG : ℝ) * R) * ‖y - z‖ := by
    have hd : |ΦG (y 1) - ΦG (z 1)| ≤ (KG : ℝ) * |y 1 - z 1| := by
      simpa [Real.dist_eq] using hΦG_lip.dist_le_mul (y 1) (hy 1) (z 1) (hz 1)
    calc |ΦG (y 1) * y 1 - ΦG (z 1) * z 1|
      _ = |ΦG (y 1) * (y 1 - z 1) + (ΦG (y 1) - ΦG (z 1)) * z 1| := by ring_nf
      _ ≤ |ΦG (y 1)| * |y 1 - z 1| + |ΦG (y 1) - ΦG (z 1)| * |z 1| := by
          simpa [abs_mul] using abs_add_le (ΦG (y 1) * (y 1 - z 1)) ((ΦG (y 1) - ΦG (z 1)) * z 1)
      _ ≤ MG * ‖y - z‖ + ((KG : ℝ) * ‖y - z‖) * R := by
          gcongr
          · exact hΦG_bound (y 1) (hy 1)
          · exact hcoord 1
          · exact hd.trans (mul_le_mul_of_nonneg_left (hcoord 1) KG.2)
          · exact abs_le.mpr (hz 1)
      _ = (MG + (KG : ℝ) * R) * ‖y - z‖ := by ring
  have hΦF_prod : |ΦF (y 1) * y 0 - ΦF (z 1) * z 0| ≤ (MF + (KF : ℝ) * R) * ‖y - z‖ := by
    have hd : |ΦF (y 1) - ΦF (z 1)| ≤ (KF : ℝ) * |y 1 - z 1| := by
      simpa [Real.dist_eq] using hΦF_lip.dist_le_mul (y 1) (hy 1) (z 1) (hz 1)
    calc |ΦF (y 1) * y 0 - ΦF (z 1) * z 0|
      _ = |ΦF (y 1) * (y 0 - z 0) + (ΦF (y 1) - ΦF (z 1)) * z 0| := by ring_nf
      _ ≤ |ΦF (y 1)| * |y 0 - z 0| + |ΦF (y 1) - ΦF (z 1)| * |z 0| := by
          simpa [abs_mul] using abs_add_le (ΦF (y 1) * (y 0 - z 0)) ((ΦF (y 1) - ΦF (z 1)) * z 0)
      _ ≤ MF * ‖y - z‖ + ((KF : ℝ) * ‖y - z‖) * R := by
          gcongr
          · exact hΦF_bound (y 1) (hy 1)
          · exact hcoord 0
          · exact hd.trans (mul_le_mul_of_nonneg_left (hcoord 1) KF.2)
          · exact abs_le.mpr (hz 0)
      _ = (MF + (KF : ℝ) * R) * ‖y - z‖ := by ring
  have hlin (c : ℝ) (i : Fin 4) : |c * y i - c * z i| ≤ |c| * ‖y - z‖ := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
  have hMG_nn : 0 ≤ MG := by dsimp [MG]; positivity
  have hMF_nn : 0 ≤ MF := by dsimp [MF]; positivity
  have hc0 : |mfField4 φG φA βF βG μ q γ ΦG ΦF y 0 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 0| ≤
      B * ‖y - z‖ := by
    have hsp : mfField4 φG φA βF βG μ q γ ΦG ΦF y 0 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 0 =
        ((φG * y 1 * y 0 - φG * z 1 * z 0) + (φA * y 3 * y 0 - φA * z 3 * z 0)) -
          (βF * y 2 * y 0 - βF * z 2 * z 0) - (ΦF (y 1) * y 0 - ΦF (z 1) * z 0) -
          (μ * y 0 - μ * z 0) := by
      rw [mfField4_zero, mfField4_zero]; ring
    have htri : |((φG * y 1 * y 0 - φG * z 1 * z 0) + (φA * y 3 * y 0 - φA * z 3 * z 0)) -
        (βF * y 2 * y 0 - βF * z 2 * z 0) - (ΦF (y 1) * y 0 - ΦF (z 1) * z 0) -
        (μ * y 0 - μ * z 0)| ≤
        |φG * y 1 * y 0 - φG * z 1 * z 0| + |φA * y 3 * y 0 - φA * z 3 * z 0| +
        |βF * y 2 * y 0 - βF * z 2 * z 0| + |ΦF (y 1) * y 0 - ΦF (z 1) * z 0| +
        |μ * y 0 - μ * z 0| := by
      linarith [abs_sub (((φG * y 1 * y 0 - φG * z 1 * z 0) + (φA * y 3 * y 0 - φA * z 3 * z 0)) -
          (βF * y 2 * y 0 - βF * z 2 * z 0) - (ΦF (y 1) * y 0 - ΦF (z 1) * z 0))
          (μ * y 0 - μ * z 0),
        abs_sub (((φG * y 1 * y 0 - φG * z 1 * z 0) + (φA * y 3 * y 0 - φA * z 3 * z 0)) -
          (βF * y 2 * y 0 - βF * z 2 * z 0)) (ΦF (y 1) * y 0 - ΦF (z 1) * z 0),
        abs_sub ((φG * y 1 * y 0 - φG * z 1 * z 0) + (φA * y 3 * y 0 - φA * z 3 * z 0))
          (βF * y 2 * y 0 - βF * z 2 * z 0),
        abs_add_le (φG * y 1 * y 0 - φG * z 1 * z 0) (φA * y 3 * y 0 - φA * z 3 * z 0)]
    have h1 := hbilin φG 1 0; have h2 := hbilin φA 3 0; have h3 := hbilin βF 2 0
    have h4 := hlin μ 0
    have hsum : (2 * |φG| * R + 2 * |φA| * R + 2 * |βF| * R + (MF + (KF : ℝ) * R) + |μ|) *
        ‖y - z‖ ≤ B * ‖y - z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [B]
      linarith [(by positivity : 0 ≤ 2 * |βG| * R), abs_nonneg q, abs_nonneg γ,
        hMG_nn, (by positivity : 0 ≤ (KG : ℝ) * R)]
    calc |mfField4 φG φA βF βG μ q γ ΦG ΦF y 0 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 0|
      _ = |((φG * y 1 * y 0 - φG * z 1 * z 0) + (φA * y 3 * y 0 - φA * z 3 * z 0)) -
          (βF * y 2 * y 0 - βF * z 2 * z 0) - (ΦF (y 1) * y 0 - ΦF (z 1) * z 0) -
          (μ * y 0 - μ * z 0)| := congrArg abs hsp
      _ ≤ |φG * y 1 * y 0 - φG * z 1 * z 0| + |φA * y 3 * y 0 - φA * z 3 * z 0| +
          |βF * y 2 * y 0 - βF * z 2 * z 0| + |ΦF (y 1) * y 0 - ΦF (z 1) * z 0| +
          |μ * y 0 - μ * z 0| := htri
      _ ≤ 2 * |φG| * R * ‖y - z‖ + 2 * |φA| * R * ‖y - z‖ + 2 * |βF| * R * ‖y - z‖ +
          (MF + (KF : ℝ) * R) * ‖y - z‖ + |μ| * ‖y - z‖ := by gcongr
      _ = (2 * |φG| * R + 2 * |φA| * R + 2 * |βF| * R + (MF + (KF : ℝ) * R) + |μ|) * ‖y - z‖ := by
          ring
      _ ≤ B * ‖y - z‖ := hsum
  have hc1 : |mfField4 φG φA βF βG μ q γ ΦG ΦF y 1 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 1| ≤
      B * ‖y - z‖ := by
    have hsp : mfField4 φG φA βF βG μ q γ ΦG ΦF y 1 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 1 =
        (γ * y 3 - γ * z 3) + (μ * y 0 - μ * z 0) - (φG * y 0 * y 1 - φG * z 0 * z 1) -
          (ΦG (y 1) * y 1 - ΦG (z 1) * z 1) - (βG * y 2 * y 1 - βG * z 2 * z 1) := by
      rw [mfField4_one, mfField4_one]; ring
    have htri : |(γ * y 3 - γ * z 3) + (μ * y 0 - μ * z 0) - (φG * y 0 * y 1 - φG * z 0 * z 1) -
        (ΦG (y 1) * y 1 - ΦG (z 1) * z 1) - (βG * y 2 * y 1 - βG * z 2 * z 1)| ≤
        |γ * y 3 - γ * z 3| + |μ * y 0 - μ * z 0| + |φG * y 0 * y 1 - φG * z 0 * z 1| +
        |ΦG (y 1) * y 1 - ΦG (z 1) * z 1| + |βG * y 2 * y 1 - βG * z 2 * z 1| := by
      linarith [abs_sub ((γ * y 3 - γ * z 3) + (μ * y 0 - μ * z 0) -
          (φG * y 0 * y 1 - φG * z 0 * z 1) - (ΦG (y 1) * y 1 - ΦG (z 1) * z 1))
          (βG * y 2 * y 1 - βG * z 2 * z 1),
        abs_sub ((γ * y 3 - γ * z 3) + (μ * y 0 - μ * z 0) - (φG * y 0 * y 1 - φG * z 0 * z 1))
          (ΦG (y 1) * y 1 - ΦG (z 1) * z 1),
        abs_sub ((γ * y 3 - γ * z 3) + (μ * y 0 - μ * z 0)) (φG * y 0 * y 1 - φG * z 0 * z 1),
        abs_add_le (γ * y 3 - γ * z 3) (μ * y 0 - μ * z 0)]
    have h1 := hlin γ 3; have h2 := hlin μ 0; have h3 := hbilin φG 0 1; have h4 := hbilin βG 2 1
    have hsum : (|γ| + |μ| + 2 * |φG| * R + (MG + (KG : ℝ) * R) + 2 * |βG| * R) * ‖y - z‖ ≤
        B * ‖y - z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [B]
      linarith [(by positivity : 0 ≤ 2 * |φA| * R),
        (by positivity : 0 ≤ 2 * |βF| * R), abs_nonneg q,
        hMF_nn, (by positivity : 0 ≤ (KF : ℝ) * R)]
    calc |mfField4 φG φA βF βG μ q γ ΦG ΦF y 1 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 1|
      _ = |(γ * y 3 - γ * z 3) + (μ * y 0 - μ * z 0) - (φG * y 0 * y 1 - φG * z 0 * z 1) -
          (ΦG (y 1) * y 1 - ΦG (z 1) * z 1) - (βG * y 2 * y 1 - βG * z 2 * z 1)| :=
          congrArg abs hsp
      _ ≤ |γ * y 3 - γ * z 3| + |μ * y 0 - μ * z 0| + |φG * y 0 * y 1 - φG * z 0 * z 1| +
          |ΦG (y 1) * y 1 - ΦG (z 1) * z 1| + |βG * y 2 * y 1 - βG * z 2 * z 1| := htri
      _ ≤ |γ| * ‖y - z‖ + |μ| * ‖y - z‖ + 2 * |φG| * R * ‖y - z‖ +
          (MG + (KG : ℝ) * R) * ‖y - z‖ + 2 * |βG| * R * ‖y - z‖ := by gcongr
      _ = (|γ| + |μ| + 2 * |φG| * R + (MG + (KG : ℝ) * R) + 2 * |βG| * R) * ‖y - z‖ := by ring
      _ ≤ B * ‖y - z‖ := hsum
  have hc2 : |mfField4 φG φA βF βG μ q γ ΦG ΦF y 2 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 2| ≤
      B * ‖y - z‖ := by
    have hsp : mfField4 φG φA βF βG μ q γ ΦG ΦF y 2 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 2 =
        (ΦG (y 1) * y 1 - ΦG (z 1) * z 1) + (ΦF (y 1) * y 0 - ΦF (z 1) * z 0) +
          (βG * y 1 * y 2 - βG * z 1 * z 2) + (βF * y 0 * y 2 - βF * z 0 * z 2) -
          (q * y 2 - q * z 2) := by
      rw [mfField4_two, mfField4_two]; ring
    have htri : |(ΦG (y 1) * y 1 - ΦG (z 1) * z 1) + (ΦF (y 1) * y 0 - ΦF (z 1) * z 0) +
        (βG * y 1 * y 2 - βG * z 1 * z 2) + (βF * y 0 * y 2 - βF * z 0 * z 2) -
        (q * y 2 - q * z 2)| ≤
        |ΦG (y 1) * y 1 - ΦG (z 1) * z 1| + |ΦF (y 1) * y 0 - ΦF (z 1) * z 0| +
        |βG * y 1 * y 2 - βG * z 1 * z 2| + |βF * y 0 * y 2 - βF * z 0 * z 2| +
        |q * y 2 - q * z 2| := by
      linarith [abs_sub ((ΦG (y 1) * y 1 - ΦG (z 1) * z 1) + (ΦF (y 1) * y 0 - ΦF (z 1) * z 0) +
          (βG * y 1 * y 2 - βG * z 1 * z 2) + (βF * y 0 * y 2 - βF * z 0 * z 2))
          (q * y 2 - q * z 2),
        abs_add_le ((ΦG (y 1) * y 1 - ΦG (z 1) * z 1) + (ΦF (y 1) * y 0 - ΦF (z 1) * z 0) +
          (βG * y 1 * y 2 - βG * z 1 * z 2)) (βF * y 0 * y 2 - βF * z 0 * z 2),
        abs_add_le ((ΦG (y 1) * y 1 - ΦG (z 1) * z 1) + (ΦF (y 1) * y 0 - ΦF (z 1) * z 0))
          (βG * y 1 * y 2 - βG * z 1 * z 2),
        abs_add_le (ΦG (y 1) * y 1 - ΦG (z 1) * z 1) (ΦF (y 1) * y 0 - ΦF (z 1) * z 0)]
    have h1 := hbilin βG 1 2; have h2 := hbilin βF 0 2; have h3 := hlin q 2
    have hsum : ((MG + (KG : ℝ) * R) + (MF + (KF : ℝ) * R) + 2 * |βG| * R +
        2 * |βF| * R + |q|) * ‖y - z‖ ≤ B * ‖y - z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [B]
      linarith [(by positivity : 0 ≤ 2 * |φG| * R),
        (by positivity : 0 ≤ 2 * |φA| * R), abs_nonneg μ, abs_nonneg γ]
    calc |mfField4 φG φA βF βG μ q γ ΦG ΦF y 2 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 2|
      _ = |(ΦG (y 1) * y 1 - ΦG (z 1) * z 1) + (ΦF (y 1) * y 0 - ΦF (z 1) * z 0) +
          (βG * y 1 * y 2 - βG * z 1 * z 2) + (βF * y 0 * y 2 - βF * z 0 * z 2) -
          (q * y 2 - q * z 2)| := congrArg abs hsp
      _ ≤ |ΦG (y 1) * y 1 - ΦG (z 1) * z 1| + |ΦF (y 1) * y 0 - ΦF (z 1) * z 0| +
          |βG * y 1 * y 2 - βG * z 1 * z 2| + |βF * y 0 * y 2 - βF * z 0 * z 2| +
          |q * y 2 - q * z 2| := htri
      _ ≤ (MG + (KG : ℝ) * R) * ‖y - z‖ + (MF + (KF : ℝ) * R) * ‖y - z‖ +
          2 * |βG| * R * ‖y - z‖ + 2 * |βF| * R * ‖y - z‖ + |q| * ‖y - z‖ := by gcongr
      _ = ((MG + (KG : ℝ) * R) + (MF + (KF : ℝ) * R) + 2 * |βG| * R +
          2 * |βF| * R + |q|) * ‖y - z‖ := by ring
      _ ≤ B * ‖y - z‖ := hsum
  have hc3 : |mfField4 φG φA βF βG μ q γ ΦG ΦF y 3 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 3| ≤
      B * ‖y - z‖ := by
    have hsp : mfField4 φG φA βF βG μ q γ ΦG ΦF y 3 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 3 =
        (q * y 2 - q * z 2) - (γ * y 3 - γ * z 3) - (φA * y 0 * y 3 - φA * z 0 * z 3) := by
      rw [mfField4_three, mfField4_three]; ring
    have htri : |(q * y 2 - q * z 2) - (γ * y 3 - γ * z 3) - (φA * y 0 * y 3 - φA * z 0 * z 3)| ≤
        |q * y 2 - q * z 2| + |γ * y 3 - γ * z 3| + |φA * y 0 * y 3 - φA * z 0 * z 3| := by
      linarith [abs_sub ((q * y 2 - q * z 2) - (γ * y 3 - γ * z 3))
          (φA * y 0 * y 3 - φA * z 0 * z 3),
        abs_sub (q * y 2 - q * z 2) (γ * y 3 - γ * z 3)]
    have h1 := hlin q 2; have h2 := hlin γ 3; have h3 := hbilin φA 0 3
    have hsum : (|q| + |γ| + 2 * |φA| * R) * ‖y - z‖ ≤ B * ‖y - z‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp [B]
      linarith [(by positivity : 0 ≤ 2 * |φG| * R),
        (by positivity : 0 ≤ 2 * |βF| * R),
        (by positivity : 0 ≤ 2 * |βG| * R), abs_nonneg μ,
        hMG_nn, (by positivity : 0 ≤ (KG : ℝ) * R), hMF_nn, (by positivity : 0 ≤ (KF : ℝ) * R)]
    calc |mfField4 φG φA βF βG μ q γ ΦG ΦF y 3 - mfField4 φG φA βF βG μ q γ ΦG ΦF z 3|
      _ = |(q * y 2 - q * z 2) - (γ * y 3 - γ * z 3) - (φA * y 0 * y 3 - φA * z 0 * z 3)| :=
          congrArg abs hsp
      _ ≤ |q * y 2 - q * z 2| + |γ * y 3 - γ * z 3| + |φA * y 0 * y 3 - φA * z 0 * z 3| := htri
      _ ≤ |q| * ‖y - z‖ + |γ| * ‖y - z‖ + 2 * |φA| * R * ‖y - z‖ := by gcongr
      _ = (|q| + |γ| + 2 * |φA| * R) * ‖y - z‖ := by ring
      _ ≤ B * ‖y - z‖ := hsum
  rw [dist_eq_norm, dist_eq_norm]
  change ‖mfField4 φG φA βF βG μ q γ ΦG ΦF y - mfField4 φG φA βF βG μ q γ ΦG ΦF z‖ ≤
    (4 * B) * ‖y - z‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hsq_abs :
      ∑ i : Fin 4, (mfField4 φG φA βF βG μ q γ ΦG ΦF y - mfField4 φG φA βF βG μ q γ ΦG ΦF z) i ^ 2 =
        ∑ i : Fin 4,
          |(mfField4 φG φA βF βG μ q γ ΦG ΦF y - mfField4 φG φA βF βG μ q γ ΦG ΦF z) i| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
  have hsum_sq :
      ∑ i : Fin 4,
          |(mfField4 φG φA βF βG μ q γ ΦG ΦF y - mfField4 φG φA βF βG μ q γ ΦG ΦF z) i| ^ 2 ≤
        (∑ i : Fin 4,
          |(mfField4 φG φA βF βG μ q γ ΦG ΦF y - mfField4 φG φA βF βG μ q γ ΦG ΦF z) i|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_le :
      ∑ i : Fin 4,
          |(mfField4 φG φA βF βG μ q γ ΦG ΦF y - mfField4 φG φA βF βG μ q γ ΦG ΦF z) i| ≤
        (4 * B) * ‖y - z‖ := by
    rw [Fin.sum_univ_four]; simp only [PiLp.sub_apply]; linarith
  rw [hsq_abs]
  exact hsum_sq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum_le 2)

/-- **Proposition 4 (forward invariance on `[0, T]`)**: for `0 ≤ μ, q, γ`,
locally Lipschitz `ΦG, ΦF` with `0 ≤ ΦG, ΦF`, every local forward ODE solution `x` of `fgbaField3`
on `[0, T]` starting in `fgbaTetrahedron` remains in `fgbaTetrahedron` for all `t ∈ [0, T]`. -/
theorem fgbaTetrahedron_mem_of_localODESol {φG φA βF βG μ q γ T : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hγ : 0 ≤ γ)
    {ΦG ΦF : ℝ → ℝ}
    (hΦG_lip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K ΦG (Icc (-R) R))
    (hΦF_lip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K ΦF (Icc (-R) R))
    (hΦG_nonneg : ∀ g, 0 ≤ ΦG g) (hΦF_nonneg : ∀ g, 0 ≤ ΦF g)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ fgbaTetrahedron) {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol (fgbaField3 φG φA βF βG μ q γ ΦG ΦF) univ x₀ T x) :
    ∀ t ∈ Icc 0 T, x t ∈ fgbaTetrahedron := by
  let y : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ fgbaToSimplex (x t)
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    have hx_cont := hx.continuousOn
    have h0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hx_cont
    have h1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) :=
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hx_cont
    have h2 : ContinuousOn (fun t ↦ x t 2) (Icc 0 T) :=
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hx_cont
    let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
    refine e.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]; intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · exact ((continuousOn_const.sub h0).sub h1).sub h2
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  let R : ℝ := max B 1
  have hR : 0 ≤ R := by positivity
  have hnegR : -R ≤ R := by linarith
  obtain ⟨KG, hKG⟩ := hΦG_lip R hR
  obtain ⟨KF, hKF⟩ := hΦF_lip R hR
  obtain ⟨L, hL⟩ :=
    lipschitzOnWith_mfField4_boxCube (φG := φG) (φA := φA) (βF := βF) (βG := βG)
      (μ := μ) (q := q) (γ := γ) hR hKG hKF
  let v : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun _ z ↦ mfField4 φG φA βF βG μ q γ ΦG ΦF (ODE.clampCube hnegR z)
  have hv_lip : ∀ t ∈ Ioo 0 T, ∀ z₁ z₂, ‖v t z₁ - v t z₂‖ ≤ L * ‖z₁ - z₂‖ := fun _ _ z₁ z₂ ↦ by
    dsimp only [v]
    have hcl : ‖ODE.clampCube hnegR z₁ - ODE.clampCube hnegR z₂‖ ≤ ‖z₁ - z₂‖ := by
      simpa [dist_eq_norm] using (ODE.lipschitzWith_one_clampCube hnegR).dist_le_mul z₁ z₂
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (hL.dist_le_mul _ (ODE.clampCube_mem_boxCube hnegR z₁) _
      (ODE.clampCube_mem_boxCube hnegR z₂)).trans (mul_le_mul_of_nonneg_left hcl L.2)
  have hy_box : ∀ t ∈ Icc 0 T, y t ∈ ODE.boxCube (Fin 4) (-R) R := fun t ht i ↦ by
    have hproj : |y t i| ≤ ‖y t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y t) i
    exact abs_le.mp ((hproj.trans (hB t ht)).trans (le_max_left B 1))
  have hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (v t (y t)) t := fun t ht ↦ by
    dsimp only [v]
    rw [ODE.clampCube_eq_self hnegR (hy_box t (Ioo_subset_Icc_self ht))]
    exact (hasDerivWithinAt_fgbaToSimplex
      (hx.hasDerivWithinAt (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hy0 : y 0 ∈ ODE.massSimplex (Fin 4) 1 := by
    have h0 : y 0 = fgbaToSimplex x₀ := by dsimp [y]; rw [hx.apply_zero]
    rw [h0]; exact fgbaToSimplex_mem_massSimplex_iff.mpr hx₀
  have hclamp_nonneg : ∀ z ∈ ODE.nonnegOrthant (Fin 4),
      ODE.clampCube hnegR z ∈ ODE.nonnegOrthant (Fin 4) := fun z hz j ↦ by
    rw [ODE.clampCube_apply]
    rcases le_total (z j) R with hle | hge
    · rw [Set.projIcc_of_mem hnegR ⟨by linarith [hz j], hle⟩]; exact hz j
    · rw [Set.projIcc_of_right_le hnegR hge]; exact hR
  have hy_simplex : ∀ t ∈ Icc 0 T, y t ∈ ODE.massSimplex (Fin 4) 1 :=
    ODE.mem_massSimplex_of_inward_conservative hy_cont hy_deriv hy0 hv_lip
      (fun _ _ _ ↦ mfField4_sum_eq_zero φG φA βF βG μ q γ ΦG ΦF _)
      (fun _ _ z hz i hzi ↦ mfField4_inward hμ hq hγ hΦG_nonneg hΦF_nonneg (hclamp_nonneg z hz) i
        (by rw [ODE.clampCube_apply, hzi, Set.projIcc_of_mem hnegR ⟨by linarith, hR⟩]))
  intro t ht
  simpa only [y, simplexToFgba_fgbaToSimplex] using
    simplexToFgba_mem_fgbaTetrahedron (hy_simplex t ht)

/-- **Proposition 4 (positive invariance on `[0, ∞)`)**: `fgbaTetrahedron`
is positively invariant for `fgbaField3`. -/
theorem isPositivelyInvariant_fgbaTetrahedron {φG φA βF βG μ q γ : ℝ}
    (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hγ : 0 ≤ γ)
    {ΦG ΦF : ℝ → ℝ}
    (hΦG_lip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K ΦG (Icc (-R) R))
    (hΦF_lip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, LipschitzOnWith K ΦF (Icc (-R) R))
    (hΦG_nonneg : ∀ g, 0 ≤ ΦG g) (hΦF_nonneg : ∀ g, 0 ≤ ΦF g) :
    ODE.IsPositivelyInvariant (fgbaField3 φG φA βF βG μ q γ ΦG ΦF) fgbaTetrahedron :=
  fun _ hx hx₀ t ht ↦ fgbaTetrahedron_mem_of_localODESol hμ hq hγ hΦG_lip hΦF_lip
    hΦG_nonneg hΦF_nonneg hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

private lemma lipschitzOnWith_mfField4_boxCube_unit {φG φA βF βG μ q γ : ℝ}
    {ΦG ΦF : ℝ → ℝ} {KG KF : ℝ≥0}
    (hΦG_lip : LipschitzOnWith KG ΦG (Icc 0 1))
    (hΦF_lip : LipschitzOnWith KF ΦF (Icc 0 1)) :
    ∃ L : ℝ≥0,
      LipschitzOnWith L (mfField4 φG φA βF βG μ q γ ΦG ΦF) (ODE.boxCube (Fin 4) 0 1) := by
  let ΦGext : ℝ → ℝ := fun g ↦ ΦG (Set.projIcc 0 1 zero_le_one g)
  let ΦFext : ℝ → ℝ := fun g ↦ ΦF (Set.projIcc 0 1 zero_le_one g)
  have hΦGext_lip : LipschitzOnWith KG ΦGext (Icc (-1) 1) :=
    LipschitzOnWith.of_dist_le_mul fun g₁ _ g₂ _ ↦ by
      have hp : dist ((Set.projIcc 0 1 zero_le_one g₁ : ℝ))
          ((Set.projIcc 0 1 zero_le_one g₂ : ℝ)) ≤ dist g₁ g₂ := by
        rw [← Subtype.dist_eq]
        simpa using (LipschitzWith.projIcc zero_le_one).dist_le_mul g₁ g₂
      exact (hΦG_lip.dist_le_mul _ (Set.projIcc 0 1 zero_le_one g₁).2 _
        (Set.projIcc 0 1 zero_le_one g₂).2).trans (mul_le_mul_of_nonneg_left hp KG.2)
  have hΦFext_lip : LipschitzOnWith KF ΦFext (Icc (-1) 1) :=
    LipschitzOnWith.of_dist_le_mul fun g₁ _ g₂ _ ↦ by
      have hp : dist ((Set.projIcc 0 1 zero_le_one g₁ : ℝ))
          ((Set.projIcc 0 1 zero_le_one g₂ : ℝ)) ≤ dist g₁ g₂ := by
        rw [← Subtype.dist_eq]
        simpa using (LipschitzWith.projIcc zero_le_one).dist_le_mul g₁ g₂
      exact (hΦF_lip.dist_le_mul _ (Set.projIcc 0 1 zero_le_one g₁).2 _
        (Set.projIcc 0 1 zero_le_one g₂).2).trans (mul_le_mul_of_nonneg_left hp KF.2)
  obtain ⟨L, hL⟩ :=
    lipschitzOnWith_mfField4_boxCube (φG := φG) (φA := φA) (βF := βF) (βG := βG)
      (μ := μ) (q := q) (γ := γ) zero_le_one hΦGext_lip hΦFext_lip
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_⟩
  have hext_y : mfField4 φG φA βF βG μ q γ ΦGext ΦFext y =
      mfField4 φG φA βF βG μ q γ ΦG ΦF y := by
    have h1G : ΦGext (y 1) = ΦG (y 1) := by
      dsimp only [ΦGext]; rw [Set.projIcc_of_mem zero_le_one (hy 1)]
    have h1F : ΦFext (y 1) = ΦF (y 1) := by
      dsimp only [ΦFext]; rw [Set.projIcc_of_mem zero_le_one (hy 1)]
    ext i; fin_cases i <;>
      simp [mfField4_zero, mfField4_one, mfField4_two, mfField4_three, h1G, h1F]
  have hext_z : mfField4 φG φA βF βG μ q γ ΦGext ΦFext z =
      mfField4 φG φA βF βG μ q γ ΦG ΦF z := by
    have h1G : ΦGext (z 1) = ΦG (z 1) := by
      dsimp only [ΦGext]; rw [Set.projIcc_of_mem zero_le_one (hz 1)]
    have h1F : ΦFext (z 1) = ΦF (z 1) := by
      dsimp only [ΦFext]; rw [Set.projIcc_of_mem zero_le_one (hz 1)]
    ext i; fin_cases i <;>
      simp [mfField4_zero, mfField4_one, mfField4_two, mfField4_three, h1G, h1F]
  have hy1 : y ∈ ODE.boxCube (Fin 4) (-1) 1 := fun i ↦ ⟨by linarith [(hy i).1], (hy i).2⟩
  have hz1 : z ∈ ODE.boxCube (Fin 4) (-1) 1 := fun i ↦ ⟨by linarith [(hz i).1], (hz i).2⟩
  rw [← hext_y, ← hext_z]
  exact hL.dist_le_mul y hy1 z hz1

/-- **Proposition 4 (global existence and uniqueness on `[0, T]`)**: for
any `T ≥ 0`, `0 ≤ μ, q, γ`, `ΦG, ΦF` Lipschitz and nonnegative on `[0, 1]`, and initial state
`x₀ ∈ fgbaTetrahedron`, there exists a unique trajectory `x` on `[0, T]` starting at `x₀`, staying
in `fgbaTetrahedron`, and solving `x' = fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t)`. -/
theorem fgba_existsUnique_sol_on_Icc {φG φA βF βG μ q γ T : ℝ}
    (hT : 0 ≤ T) (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hγ : 0 ≤ γ)
    {ΦG ΦF : ℝ → ℝ} {KG KF : ℝ≥0}
    (hΦG_lip : LipschitzOnWith KG ΦG (Icc 0 1))
    (hΦF_lip : LipschitzOnWith KF ΦF (Icc 0 1))
    (hΦG_nonneg : ∀ g ∈ Icc 0 1, 0 ≤ ΦG g) (hΦF_nonneg : ∀ g ∈ Icc 0 1, 0 ≤ ΦF g)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ fgbaTetrahedron) :
    ∃ x : ℝ → Fin 3 → ℝ,
      ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x t ∈ fgbaTetrahedron) ∧
      (∀ t ∈ Icc 0 T,
        HasDerivWithinAt x (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T,
        HasDerivAt x (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (x t)) t) ∧
      ∀ z : ℝ → Fin 3 → ℝ, ContinuousOn z (Icc 0 T) → z 0 = x₀ →
        (∀ t ∈ Icc 0 T, z t ∈ fgbaTetrahedron) →
        (∀ t ∈ Ioo 0 T,
          HasDerivAt z (fgbaField3 φG φA βF βG μ q γ ΦG ΦF (z t)) t) → EqOn z x (Icc 0 T) := by
  let ΦGext : ℝ → ℝ := fun g ↦ ΦG ↑(Set.projIcc 0 1 zero_le_one g)
  let ΦFext : ℝ → ℝ := fun g ↦ ΦF ↑(Set.projIcc 0 1 zero_le_one g)
  have hΦGext_lip : LipschitzOnWith KG ΦGext (Icc 0 1) :=
    fun g hg g' hg' ↦ by
      dsimp only [ΦGext]
      rw [Set.projIcc_of_mem zero_le_one hg, Set.projIcc_of_mem zero_le_one hg']
      exact hΦG_lip hg hg'
  have hΦFext_lip : LipschitzOnWith KF ΦFext (Icc 0 1) :=
    fun g hg g' hg' ↦ by
      dsimp only [ΦFext]
      rw [Set.projIcc_of_mem zero_le_one hg, Set.projIcc_of_mem zero_le_one hg']
      exact hΦF_lip hg hg'
  obtain ⟨L, hL01⟩ :=
    lipschitzOnWith_mfField4_boxCube_unit (φG := φG) (φA := φA) (βF := βF) (βG := βG)
      (μ := μ) (q := q) (γ := γ) hΦGext_lip hΦFext_lip
  have hext_sim : ∀ w ∈ ODE.massSimplex (Fin 4) 1,
      mfField4 φG φA βF βG μ q γ ΦGext ΦFext w = mfField4 φG φA βF βG μ q γ ΦG ΦF w := by
    intro w hw
    have hw1 : w 1 ∈ Icc 0 1 := ODE.massSimplex_subset_boxCube (Fin 4) 1 hw 1
    have h1G : ΦGext (w 1) = ΦG (w 1) := by
      dsimp only [ΦGext]; rw [Set.projIcc_of_mem zero_le_one hw1]
    have h1F : ΦFext (w 1) = ΦF (w 1) := by
      dsimp only [ΦFext]; rw [Set.projIcc_of_mem zero_le_one hw1]
    ext i; fin_cases i <;>
      simp [mfField4_zero, mfField4_one, mfField4_two, mfField4_three, h1G, h1F]
  obtain ⟨y, hy_cont, hy0, hy_sim, hy_dw, hy_da, hy_uniq⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc (v := fun _ ↦ mfField4 φG φA βF βG μ q γ ΦGext ΦFext)
      hT zero_le_one (fgbaToSimplex_mem_massSimplex_iff.mpr hx₀)
      (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ hL01)
      (fun _ _ z _ ↦ mfField4_sum_eq_zero φG φA βF βG μ q γ ΦGext ΦFext z)
      (fun _ _ z hz i hzi ↦ mfField4_inward hμ hq hγ
        (fun g ↦ hΦG_nonneg _ (Set.projIcc 0 1 zero_le_one g).2)
        (fun g ↦ hΦF_nonneg _ (Set.projIcc 0 1 zero_le_one g).2)
        (fun j ↦ (hz j).1) i hzi)
  let proj4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj i
  refine ⟨fun t ↦ simplexToFgba (y t), ?_, ?_,
    fun t ht ↦ simplexToFgba_mem_fgbaTetrahedron (hy_sim t ht), ?_, ?_, ?_⟩
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact (proj4 0).continuous.comp_continuousOn hy_cont
    · exact (proj4 1).continuous.comp_continuousOn hy_cont
    · exact (proj4 2).continuous.comp_continuousOn hy_cont
  · dsimp only; rw [hy0]; exact simplexToFgba_fgbaToSimplex x₀
  · intro t ht
    have hsim_eq : fgbaToSimplex (simplexToFgba (y t)) = y t :=
      fgbaToSimplex_simplexToFgba (by simpa [Fin.sum_univ_four] using (hy_sim t ht).2)
    have hy3 : y t 3 = 1 - y t 0 - y t 1 - y t 2 := by
      have hs := (hy_sim t ht).2; simp only [Fin.sum_univ_four] at hs; linarith
    have hdw := hy_dw t ht
    rw [hext_sim (y t) (hy_sim t ht), ← hsim_eq] at hdw
    rw [hasDerivWithinAt_pi]; intro i; fin_cases i
    · refine ((proj4 0).hasFDerivAt.comp_hasDerivWithinAt t hdw).congr_deriv ?_
      change (mfField4 φG φA βF βG μ q γ ΦG ΦF (fgbaToSimplex (simplexToFgba (y t)))) 0 =
        fgbaField3 φG φA βF βG μ q γ ΦG ΦF (simplexToFgba (y t)) 0
      rw [hsim_eq, mfField4_zero, fgbaField3_zero, simplexToFgba_zero, simplexToFgba_one,
        simplexToFgba_two, hy3]
    · refine ((proj4 1).hasFDerivAt.comp_hasDerivWithinAt t hdw).congr_deriv ?_
      change (mfField4 φG φA βF βG μ q γ ΦG ΦF (fgbaToSimplex (simplexToFgba (y t)))) 1 =
        fgbaField3 φG φA βF βG μ q γ ΦG ΦF (simplexToFgba (y t)) 1
      rw [hsim_eq, mfField4_one, fgbaField3_one, simplexToFgba_zero, simplexToFgba_one,
        simplexToFgba_two, hy3]
    · refine ((proj4 2).hasFDerivAt.comp_hasDerivWithinAt t hdw).congr_deriv ?_
      change (mfField4 φG φA βF βG μ q γ ΦG ΦF (fgbaToSimplex (simplexToFgba (y t)))) 2 =
        fgbaField3 φG φA βF βG μ q γ ΦG ΦF (simplexToFgba (y t)) 2
      rw [hsim_eq, mfField4_two, fgbaField3_two, simplexToFgba_zero, simplexToFgba_one,
        simplexToFgba_two]
  · intro t ht
    have hsim_eq : fgbaToSimplex (simplexToFgba (y t)) = y t :=
      fgbaToSimplex_simplexToFgba
        (by simpa [Fin.sum_univ_four] using (hy_sim t (Ioo_subset_Icc_self ht)).2)
    have hy3 : y t 3 = 1 - y t 0 - y t 1 - y t 2 := by
      have hs := (hy_sim t (Ioo_subset_Icc_self ht)).2
      simp only [Fin.sum_univ_four] at hs; linarith
    have hda := hy_da t ht
    rw [hext_sim (y t) (hy_sim t (Ioo_subset_Icc_self ht)), ← hsim_eq] at hda
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · refine ((proj4 0).hasFDerivAt.comp_hasDerivAt t hda).congr_deriv ?_
      change (mfField4 φG φA βF βG μ q γ ΦG ΦF (fgbaToSimplex (simplexToFgba (y t)))) 0 =
        fgbaField3 φG φA βF βG μ q γ ΦG ΦF (simplexToFgba (y t)) 0
      rw [hsim_eq, mfField4_zero, fgbaField3_zero, simplexToFgba_zero, simplexToFgba_one,
        simplexToFgba_two, hy3]
    · refine ((proj4 1).hasFDerivAt.comp_hasDerivAt t hda).congr_deriv ?_
      change (mfField4 φG φA βF βG μ q γ ΦG ΦF (fgbaToSimplex (simplexToFgba (y t)))) 1 =
        fgbaField3 φG φA βF βG μ q γ ΦG ΦF (simplexToFgba (y t)) 1
      rw [hsim_eq, mfField4_one, fgbaField3_one, simplexToFgba_zero, simplexToFgba_one,
        simplexToFgba_two, hy3]
    · refine ((proj4 2).hasFDerivAt.comp_hasDerivAt t hda).congr_deriv ?_
      change (mfField4 φG φA βF βG μ q γ ΦG ΦF (fgbaToSimplex (simplexToFgba (y t)))) 2 =
        fgbaField3 φG φA βF βG μ q γ ΦG ΦF (simplexToFgba (y t)) 2
      rw [hsim_eq, mfField4_two, fgbaField3_two, simplexToFgba_zero, simplexToFgba_one,
        simplexToFgba_two]
  · intro z hz_cont hz0 hz_tet hz_da t ht
    have hyz_cont : ContinuousOn (fun s ↦ fgbaToSimplex (z s)) (Icc 0 T) := by
      have h0 : ContinuousOn (fun s ↦ z s 0) (Icc 0 T) :=
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hz_cont
      have h1 : ContinuousOn (fun s ↦ z s 1) (Icc 0 T) :=
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hz_cont
      have h2 : ContinuousOn (fun s ↦ z s 2) (Icc 0 T) :=
        (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hz_cont
      let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
      refine e.continuous.comp_continuousOn ?_
      rw [continuousOn_pi]; intro i; fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · exact ((continuousOn_const.sub h0).sub h1).sub h2
    have hyz_eq := hy_uniq (fun s ↦ fgbaToSimplex (z s)) hyz_cont (by rw [hz0])
      (fun s hs ↦ ODE.massSimplex_subset_boxCube (Fin 4) 1
        (fgbaToSimplex_mem_massSimplex_iff.mpr (hz_tet s (Ioo_subset_Icc_self hs))))
      (fun s hs ↦ by
        have hmem : fgbaToSimplex (z s) ∈ ODE.massSimplex (Fin 4) 1 :=
          fgbaToSimplex_mem_massSimplex_iff.mpr (hz_tet s (Ioo_subset_Icc_self hs))
        rw [hext_sim (fgbaToSimplex (z s)) hmem]
        exact (hasDerivWithinAt_fgbaToSimplex (hz_da s hs).hasDerivWithinAt).hasDerivAt
          (Ioo_mem_nhds hs.1 hs.2)) ht
    have hproj : simplexToFgba (fgbaToSimplex (z t)) = simplexToFgba (y t) :=
      congrArg simplexToFgba hyz_eq
    rwa [simplexToFgba_fgbaToSimplex] at hproj

/-! ### 3. Section 3.2: Transcritical Bifurcation and Parameter Sensitivities -/

/-- Effective scalar forest vector field `Q(F) = -BBar(F) F (φ + βF) - φ F^2 + F (φ - μ̃)` along
the quasi-equilibrium burning branch `BBar(F)` (`arXiv:2505.01149v1`, Eqs. `L496-498`). -/
def transcriticalQ (φ βF μtilde : ℝ) (BBar : ℝ → ℝ) (F : ℝ) : ℝ :=
  -BBar F * F * (φ + βF) - φ * F ^ 2 + F * (φ - μtilde)

theorem transcriticalQ_def (φ βF μtilde : ℝ) (BBar : ℝ → ℝ) (F : ℝ) :
    transcriticalQ φ βF μtilde BBar F =
      -BBar F * F * (φ + βF) - φ * F ^ 2 + F * (φ - μtilde) := by rfl

@[simp] theorem transcriticalQ_apply (φ βF μtilde : ℝ) (BBar : ℝ → ℝ) (F : ℝ) :
    transcriticalQ φ βF μtilde BBar F =
      -BBar F * F * (φ + βF) - φ * F ^ 2 + F * (φ - μtilde) := by rfl

theorem transcriticalQ_zero (φ βF μtilde : ℝ) (BBar : ℝ → ℝ) :
    transcriticalQ φ βF μtilde BBar 0 = 0 := by
  simp [transcriticalQ]

/-- Exact algebraic equivalence between `transcriticalQ` (with `\tilde{\mu} = \mu + f_1`) and the
forest component `fgbaField3 ... ![F, G, BBar F] 0` when `\varphi_G = \varphi_A = \varphi` and
`\Phi_F(G) = f_1` (`arXiv:2505.01149v1`, line 496). -/
theorem transcriticalQ_eq_fgbaField3_zero (φ βF βG μ f₁ q γ G F : ℝ) (ΦG : ℝ → ℝ)
    (BBar : ℝ → ℝ) :
    transcriticalQ φ βF (μ + f₁) BBar F =
      fgbaField3 φ φ βF βG μ q γ ΦG (fun _ ↦ f₁) ![F, G, BBar F] 0 := by
  simp only [transcriticalQ_apply, fgbaField3_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Derivative `Q'(0) = -\overline{B}(0)(\varphi + \beta_F) + \varphi - \tilde{\mu}` at `F = 0`
whenever `BBar` is continuous at `0` (`arXiv:2505.01149v1`, line 501). -/
theorem hasDerivAt_transcriticalQ_zero (φ βF μtilde : ℝ) {BBar : ℝ → ℝ}
    (hB : ContinuousAt BBar 0) :
    HasDerivAt (transcriticalQ φ βF μtilde BBar) (-BBar 0 * (φ + βF) + φ - μtilde) 0 := by
  have hm1 : HasDerivAt (fun F : ℝ ↦ BBar F * F) (BBar 0 * 1) 0 := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using
      (hasFDerivAt_continuousAt_mul_zero hB (hasDerivAt_id (0 : ℝ)).hasFDerivAt rfl).hasDerivAt
  have hm2 : HasDerivAt (fun F : ℝ ↦ -BBar F * F * (φ + βF)) (-BBar 0 * (φ + βF)) 0 := by
    have h1 := hm1.neg.mul_const (φ + βF)
    have h1' : HasDerivAt (fun F : ℝ ↦ -BBar F * F * (φ + βF)) (-(BBar 0 * 1) * (φ + βF)) 0 := by
      convert h1 using 1
      ext F; dsimp; ring
    refine h1'.congr_deriv ?_; ring
  have hsq : HasDerivAt (fun F : ℝ ↦ φ * F ^ 2) 0 0 := by
    have hp := (hasDerivAt_pow 2 (0 : ℝ)).const_mul φ
    simpa using hp
  have hlin : HasDerivAt (fun F : ℝ ↦ F * (φ - μtilde)) (φ - μtilde) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (φ - μtilde)
  have hfull := (hm2.sub hsq).add hlin
  refine hfull.congr_deriv ?_; ring

/-- Transcritical threshold `Q'(0) = 0 ↔ \overline{B}(0) = (\varphi - \tilde{\mu}) /
(\varphi + \beta_F)` when `\varphi + \beta_F \ne 0` (`arXiv:2505.01149v1`, line 509). -/
theorem deriv_transcriticalQ_zero_eq_zero_iff {φ βF μtilde : ℝ} (hφβ : φ + βF ≠ 0)
    {BBar : ℝ → ℝ} (hB : ContinuousAt BBar 0) :
    deriv (transcriticalQ φ βF μtilde BBar) 0 = 0 ↔ BBar 0 = (φ - μtilde) / (φ + βF) := by
  rw [(hasDerivAt_transcriticalQ_zero φ βF μtilde hB).deriv]
  constructor
  · intro h
    rw [eq_div_iff hφβ]
    linarith
  · intro h
    have hmul : BBar 0 * (φ + βF) = φ - μtilde := (eq_div_iff hφβ).mp h
    linarith

/-- Second derivative `Q''(0) = -2 \overline{B}'(0)(\varphi + \beta_F) - 2\varphi` at `F = 0` when
`BBar` is `C²` at `0` (`arXiv:2505.01149v1`, line 505). -/
theorem deriv_deriv_transcriticalQ_zero (φ βF μtilde : ℝ) {BBar : ℝ → ℝ}
    (hB : ContDiffAt ℝ 2 BBar 0) :
    deriv (deriv (transcriticalQ φ βF μtilde BBar)) 0 =
      -2 * deriv BBar 0 * (φ + βF) - 2 * φ := by
  have hB1 : ContDiffAt ℝ 1 BBar 0 := hB.of_le (by norm_num)
  have hf' : ContDiffAt ℝ 1 (fderiv ℝ BBar) 0 :=
    (show ContDiffAt ℝ (1 + 1) BBar 0 from hB).fderiv_right_succ
  have hB'_cd : ContDiffAt ℝ 1 (deriv BBar) 0 := hf'.clm_apply contDiffAt_const
  have hB'_diff : DifferentiableAt ℝ (deriv BBar) 0 := hB'_cd.differentiableAt one_ne_zero
  have hB_diff : DifferentiableAt ℝ BBar 0 := hB1.differentiableAt one_ne_zero
  have hd_eq : deriv (transcriticalQ φ βF μtilde BBar) =ᶠ[𝓝 0]
      fun F : ℝ ↦ (-deriv BBar F * F - BBar F) * (φ + βF) - 2 * φ * F + (φ - μtilde) := by
    filter_upwards [hB1.eventually (by simp)] with F hBF
    have hFd : HasDerivAt BBar (deriv BBar F) F :=
      (hBF.differentiableAt one_ne_zero).hasDerivAt
    have hm1 : HasDerivAt (fun x : ℝ ↦ -BBar x * x * (φ + βF))
        ((-deriv BBar F * F - BBar F) * (φ + βF)) F := by
      have hm := (hFd.neg.mul (hasDerivAt_id F)).mul_const (φ + βF)
      have hm' : HasDerivAt (fun x : ℝ ↦ -BBar x * x * (φ + βF))
          ((-deriv BBar F * id F + (-BBar) F * 1) * (φ + βF)) F := by
        convert hm using 1
        ext x; simp
      refine hm'.congr_deriv ?_; dsimp; ring
    have hsq : HasDerivAt (fun x : ℝ ↦ φ * x ^ 2) (2 * φ * F) F := by
      have hp := (hasDerivAt_pow 2 F).const_mul φ
      refine hp.congr_deriv ?_; simp; ring
    have hlin : HasDerivAt (fun x : ℝ ↦ x * (φ - μtilde)) (φ - μtilde) F := by
      simpa using (hasDerivAt_id F).mul_const (φ - μtilde)
    exact ((hm1.sub hsq).add hlin).deriv
  rw [hd_eq.deriv_eq]
  have hd2 : HasDerivAt
      (fun F : ℝ ↦ (-deriv BBar F * F - BBar F) * (φ + βF) - 2 * φ * F + (φ - μtilde))
      ((-2 * deriv BBar 0) * (φ + βF) - 2 * φ) 0 := by
    have hm1 : HasDerivAt (fun F : ℝ ↦ -deriv BBar F * F) (-deriv BBar 0) 0 := by
      have hm := hB'_diff.hasDerivAt.neg.mul (hasDerivAt_id (0 : ℝ))
      refine hm.congr_deriv ?_; simp
    have hd_sub := ((hm1.sub hB_diff.hasDerivAt).mul_const (φ + βF)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * φ))
    have hd_full := hd_sub.add_const (φ - μtilde)
    refine hd_full.congr_deriv ?_; ring
  exact hd2.deriv

/-- **Transcritical bifurcation of the FGBA forest equilibrium (`arXiv:2505.01149v1`, lines
494-510)**: when `BBar` is `C²` near `0`, `\varphi + \beta_F \ne 0`, and
`Q''(0) = -2 \overline{B}'(0)(\varphi + \beta_F) - 2\varphi \ne 0`, the critical parameter
`\tilde{\mu}_0 = \varphi - \overline{B}(0)(\varphi + \beta_F)` is a genuine bifurcation point
emitting a unique local `C¹` secondary nonzero-forest equilibrium branch `uBranch(\tilde{\mu})`
with slope `uBranch'(\tilde{\mu}_0) = -1 / (\overline{B}'(0)(\varphi + \beta_F) + \varphi)` and
strict stability exchange across `\tilde{\mu}_0`. -/
theorem exists_fgba_transcritical_branch {φ βF : ℝ} {BBar : ℝ → ℝ}
    (hB : ContDiffAt ℝ 2 BBar 0)
    (hnondeg : deriv BBar 0 * (φ + βF) + φ ≠ 0) :
    let μtilde₀ : ℝ := φ - BBar 0 * (φ + βF)
    let f : ℝ × ℝ → ℝ := fun p ↦ transcriticalQ φ βF p.1 BBar p.2
    Bifurcation.IsBifurcationPoint f μtilde₀ ∧
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ),
        ∃ uBranch : ℝ → ℝ,
          ContDiffOn ℝ 1 uBranch (Ioo (μtilde₀ - η) (μtilde₀ + η)) ∧
          uBranch μtilde₀ = 0 ∧
          (∀ m ∈ Ioo (μtilde₀ - η) (μtilde₀ + η), m ≠ μtilde₀ → uBranch m ≠ 0) ∧
          (∀ m ∈ Ioo (μtilde₀ - η) (μtilde₀ + η),
            transcriticalQ φ βF m BBar (uBranch m) = 0) ∧
          (∀ m ∈ Ioo (μtilde₀ - η) (μtilde₀ + η), ∀ F ∈ Ioo (-ε) ε,
            transcriticalQ φ βF m BBar F = 0 ↔ F = 0 ∨ F = uBranch m) ∧
          deriv uBranch μtilde₀ = -1 / (deriv BBar 0 * (φ + βF) + φ) ∧
          ∀ m ∈ Ioo (μtilde₀ - η) (μtilde₀ + η), m ≠ μtilde₀ →
            deriv (transcriticalQ φ βF m BBar) 0 *
              deriv (transcriticalQ φ βF m BBar) (uBranch m) < 0 := by
  dsimp only
  let μtilde₀ : ℝ := φ - BBar 0 * (φ + βF)
  let f : ℝ × ℝ → ℝ := fun p ↦ transcriticalQ φ βF p.1 BBar p.2
  obtain ⟨u, hu_open, h0u, hB_cd⟩ := hB.contDiffOn' le_rfl (by simp)
  obtain ⟨δ, hδ, hball_u⟩ := Metric.isOpen_iff.mp hu_open 0 h0u
  let Ω : Set (ℝ × ℝ) := univ ×ˢ Ioo (-δ) δ
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioo
  have hmem : (μtilde₀, (0 : ℝ)) ∈ Ω :=
    ⟨mem_univ _, ⟨neg_lt_zero.mpr hδ, hδ⟩⟩
  have hf_cd : ContDiffOn ℝ ((1 : ℕ∞) + 1) f Ω := by
    have hB_snd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ BBar p.2) Ω :=
      hB_cd.comp contDiff_snd.contDiffOn fun p hp ↦
        ⟨mem_insert_of_mem 0 (mem_univ _), hball_u (by simpa [Real.ball_eq_Ioo] using hp.2)⟩
    have h2 : ContDiffOn ℝ 2 f Ω := by
      dsimp only [f, transcriticalQ]
      have hc1 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.1) Ω := contDiff_fst.contDiffOn
      have hc2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ p.2) Ω := contDiff_snd.contDiffOn
      exact (((hB_snd.neg.mul hc2).mul contDiffOn_const).sub
        (contDiffOn_const.mul (hc2.pow 2))).add (hc2.mul (contDiffOn_const.sub hc1))
    exact h2
  have hf0 : ∀ m, (m, (0 : ℝ)) ∈ Ω → f (m, 0) = 0 := fun m _ ↦ transcriticalQ_zero φ βF m BBar
  have hdu0 : deriv (fun F ↦ f (μtilde₀, F)) 0 = 0 := by
    change deriv (transcriticalQ φ βF μtilde₀ BBar) 0 = 0
    have hB_cont : ContinuousAt BBar 0 :=
      ((hB.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero).continuousAt
    rw [(hasDerivAt_transcriticalQ_zero φ βF μtilde₀ hB_cont).deriv]
    dsimp only [μtilde₀]; ring
  have htrans_eq :
      deriv (fun m ↦ deriv (fun F ↦ f (m, F)) 0) μtilde₀ = -1 := by
    have hB_cont : ContinuousAt BBar 0 :=
      ((hB.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero).continuousAt
    have hfun : (fun m : ℝ ↦ deriv (fun F ↦ f (m, F)) 0) =
        fun m : ℝ ↦ -BBar 0 * (φ + βF) + φ - m := by
      ext m
      exact (hasDerivAt_transcriticalQ_zero φ βF m hB_cont).deriv
    rw [hfun]
    have hd : HasDerivAt (fun m : ℝ ↦ -BBar 0 * (φ + βF) + φ - m) (-1) μtilde₀ := by
      simpa using (hasDerivAt_id μtilde₀).const_sub (-BBar 0 * (φ + βF) + φ)
    exact hd.deriv
  have htrans : deriv (fun m ↦ deriv (fun F ↦ f (m, F)) 0) μtilde₀ ≠ 0 := by
    rw [htrans_eq]; norm_num
  have huu_eq : deriv (deriv (fun F ↦ f (μtilde₀, F))) 0 =
      -2 * (deriv BBar 0 * (φ + βF) + φ) := by
    change deriv (deriv (transcriticalQ φ βF μtilde₀ BBar)) 0 = _
    rw [deriv_deriv_transcriticalQ_zero φ βF μtilde₀ hB]; ring
  have huu : deriv (deriv (fun F ↦ f (μtilde₀, F))) 0 ≠ 0 := by
    rw [huu_eq]
    exact mul_ne_zero (by norm_num) hnondeg
  have hbif := Bifurcation.isBifurcationPoint_of_dividedSlope
    hΩ hmem le_rfl hf_cd hf0 hdu0 htrans
  obtain ⟨ε, hε, η, hη, _, uBranch, hC, hu0, _, hne, hsol, hiff, hduB, _, _, _, hstab⟩ :=
    Bifurcation.exists_transcritical_branch hΩ hmem le_rfl hf_cd hf0 hdu0 htrans huu
  have hslope : deriv uBranch μtilde₀ = -1 / (deriv BBar 0 * (φ + βF) + φ) := by
    rw [hduB, htrans_eq, huu_eq]
    field_simp [hnondeg]
  exact ⟨hbif, ε, hε, η, hη, uBranch, hC, hu0, hne, hsol, hiff, hslope, hstab⟩

private lemma transcritical_implicit_sensitivity
    {φ βF μtilde BBar F : ℝ → ℝ} {s₀ : ℝ}
    (hφ : DifferentiableAt ℝ φ s₀) (hβF : DifferentiableAt ℝ βF s₀)
    (hμ : DifferentiableAt ℝ μtilde s₀)
    (hB : DifferentiableAt ℝ BBar 0) (hF : DifferentiableAt ℝ F s₀)
    (hF0 : F s₀ = 0)
    (hB0 : BBar 0 = (φ s₀ - μtilde s₀) / (φ s₀ + βF s₀))
    (hφβ : φ s₀ + βF s₀ ≠ 0)
    (heq : ∀ᶠ s in 𝓝 s₀,
      (φ s - μtilde s) - φ s * F s - (φ s + βF s) * BBar (F s) = 0) :
    (φ s₀ / (φ s₀ + βF s₀) + deriv BBar 0) * deriv F s₀ =
      ((μtilde s₀ + βF s₀) * deriv φ s₀ + (μtilde s₀ - φ s₀) * deriv βF s₀ -
        (φ s₀ + βF s₀) * deriv μtilde s₀) / (φ s₀ + βF s₀) ^ 2 := by
  have hB_comp : HasDerivAt (fun s ↦ BBar (F s)) (deriv BBar 0 * deriv F s₀) s₀ := by
    rw [← Function.comp_def]
    exact ((hF0 ▸ hB.hasDerivAt).comp s₀ hF.hasDerivAt).congr_deriv (by rw [hF0])
  have hd_g :
      HasDerivAt (fun s ↦ (φ s - μtilde s) - φ s * F s - (φ s + βF s) * BBar (F s))
        ((deriv φ s₀ - deriv μtilde s₀) - (deriv φ s₀ * F s₀ + φ s₀ * deriv F s₀) -
          ((deriv φ s₀ + deriv βF s₀) * BBar (F s₀) +
            (φ s₀ + βF s₀) * (deriv BBar 0 * deriv F s₀))) s₀ :=
    ((hφ.hasDerivAt.sub hμ.hasDerivAt).sub (hφ.hasDerivAt.mul hF.hasDerivAt)).sub
      ((hφ.hasDerivAt.add hβF.hasDerivAt).mul hB_comp)
  have hev : (fun s ↦ (φ s - μtilde s) - φ s * F s - (φ s + βF s) * BBar (F s)) =ᶠ[𝓝 s₀]
      fun _ ↦ (0 : ℝ) := heq
  have hd0 : deriv (fun s ↦ (φ s - μtilde s) - φ s * F s - (φ s + βF s) * BBar (F s)) s₀ = 0 := by
    rw [hev.deriv_eq, deriv_const]
  rw [hd_g.deriv, hF0, hB0] at hd0
  field_simp [hφβ] at hd0 ⊢
  linarith

/-- First-order `\varphi`-sensitivity at the transcritical branch point
(`arXiv:2505.01149v1`, line 517):
`(\varphi_0 / (\varphi_0 + \beta_{F,0}) + \overline{B}'(0)) F'(\varphi_0) =
(\tilde{\mu}_0 + \beta_{F,0}) / (\varphi_0 + \beta_{F,0})^2`. -/
theorem transcritical_branch_sensitivity_phi
    {φ₀ βF₀ μtilde₀ : ℝ} (hφβ : φ₀ + βF₀ ≠ 0)
    {BBar F : ℝ → ℝ} (hB : DifferentiableAt ℝ BBar 0) (hF : DifferentiableAt ℝ F φ₀)
    (hF0 : F φ₀ = 0) (hB0 : BBar 0 = (φ₀ - μtilde₀) / (φ₀ + βF₀))
    (heq : ∀ᶠ φ in 𝓝 φ₀, (φ - μtilde₀) - φ * F φ - (φ + βF₀) * BBar (F φ) = 0) :
    (φ₀ / (φ₀ + βF₀) + deriv BBar 0) * deriv F φ₀ =
      (μtilde₀ + βF₀) / (φ₀ + βF₀) ^ 2 := by
  have h := transcritical_implicit_sensitivity
    differentiableAt_id (differentiableAt_const βF₀) (differentiableAt_const μtilde₀)
    hB hF hF0 hB0 hφβ heq
  simp only [id_eq, deriv_id', deriv_const, mul_one, mul_zero, add_zero, sub_zero] at h
  exact h

/-- First-order `\beta_F`-sensitivity at the transcritical branch point
(`arXiv:2505.01149v1`, line 517):
`(\varphi_0 / (\varphi_0 + \beta_{F,0}) + \overline{B}'(0)) F'(\beta_{F,0}) =
(\tilde{\mu}_0 - \varphi_0) / (\varphi_0 + \beta_{F,0})^2`. -/
theorem transcritical_branch_sensitivity_betaF
    {φ₀ βF₀ μtilde₀ : ℝ} (hφβ : φ₀ + βF₀ ≠ 0)
    {BBar F : ℝ → ℝ} (hB : DifferentiableAt ℝ BBar 0) (hF : DifferentiableAt ℝ F βF₀)
    (hF0 : F βF₀ = 0) (hB0 : BBar 0 = (φ₀ - μtilde₀) / (φ₀ + βF₀))
    (heq : ∀ᶠ βF in 𝓝 βF₀, (φ₀ - μtilde₀) - φ₀ * F βF - (φ₀ + βF) * BBar (F βF) = 0) :
    (φ₀ / (φ₀ + βF₀) + deriv BBar 0) * deriv F βF₀ =
      (μtilde₀ - φ₀) / (φ₀ + βF₀) ^ 2 := by
  have h := transcritical_implicit_sensitivity
    (differentiableAt_const φ₀) differentiableAt_id (differentiableAt_const μtilde₀)
    hB hF hF0 hB0 hφβ heq
  simp only [id_eq, deriv_id', deriv_const, mul_one, mul_zero, zero_add, sub_zero] at h
  exact h

/-- First-order `\tilde{\mu}`-sensitivity at the transcritical branch point
(`arXiv:2505.01149v1`, line 517, with corrected denominator `\varphi_0 + \beta_{F,0}`):
`(\varphi_0 / (\varphi_0 + \beta_{F,0}) + \overline{B}'(0)) F'(\tilde{\mu}_0) =
-1 / (\varphi_0 + \beta_{F,0})`. -/
theorem transcritical_branch_sensitivity_muTilde
    {φ₀ βF₀ μtilde₀ : ℝ} (hφβ : φ₀ + βF₀ ≠ 0)
    {BBar F : ℝ → ℝ} (hB : DifferentiableAt ℝ BBar 0) (hF : DifferentiableAt ℝ F μtilde₀)
    (hF0 : F μtilde₀ = 0) (hB0 : BBar 0 = (φ₀ - μtilde₀) / (φ₀ + βF₀))
    (heq : ∀ᶠ m in 𝓝 μtilde₀, (φ₀ - m) - φ₀ * F m - (φ₀ + βF₀) * BBar (F m) = 0) :
    (φ₀ / (φ₀ + βF₀) + deriv BBar 0) * deriv F μtilde₀ =
      -1 / (φ₀ + βF₀) := by
  have h := transcritical_implicit_sensitivity
    (differentiableAt_const φ₀) (differentiableAt_const βF₀) differentiableAt_id
    hB hF hF0 hB0 hφβ heq
  simp only [id_eq, deriv_id', deriv_const, mul_one, mul_zero, add_zero, zero_sub] at h
  rw [h]
  field_simp [hφβ]

end Papers.arxiv_2505_01149
