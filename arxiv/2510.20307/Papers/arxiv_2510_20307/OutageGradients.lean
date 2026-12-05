module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris, "Ergodic Mutual Information and Outage
   Probability for SIM-Assisted Holographic MIMO Communications", arXiv:2510.20307 (v1),
   https://arxiv.org/abs/2510.20307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20307.OutageOptimization
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Wirtinger Gradients for Dual-SIM Outage Probability Optimization

Formalizes the rigorous Fréchet and complex conjugate Wirtinger gradient identities for the
Gaussian approximated dual-SIM outage objective (`approxOutageObj`), the outage z-score
(`outageZScore`), the deterministic ergodic mutual information (`simMeanMI`), the Kronecker
fixed-point parameters (`kroneckerFixedPoint`), the squared-resolvent stability parameters
(`kroneckerGammaR`, `kroneckerGammaT`), and the fluctuation variance (`simVarMI`), together with a
concrete joint non-vacuity witness.

## Source correspondence

* `arXiv:2510.20307v1`: Proposition 3 (`\label{lemmaGradient}`, Appendix B), Lemma 1
  (`\label{lemmaGradient1}`, Appendix C, repaired via the envelope theorem for
  `kroneckerDetEquiv`), and Lemma 2 (`\label{lemmaGradient2}`, Appendix D, repaired with the
  nonhomogeneous forcing term in the implicit fixed-point system and restored `ρ`, `Δ` factors).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20307

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ContDiff

/-! ### 1. Determinant Log Derivative and Envelope Theorem for `kroneckerDetEquiv` -/

section EnvelopeAndLogDet

/-- Strict Fréchet derivative of `x ↦ Real.log (1 + (c x : ℂ) • R x).det.re` at a PSD matrix
`R x₀` and nonnegative scalar shift `c x₀`. -/
theorem hasStrictFDerivAt_log_det_one_add
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {R : E → Matrix ι ι ℂ} {dR : E →L[ℝ] Matrix ι ι ℂ} {c : E → ℝ} {dc : E →L[ℝ] ℝ} {x₀ : E}
    (hR : HasStrictFDerivAt R dR x₀) (hc : HasStrictFDerivAt c dc x₀)
    (hR_psd : (R x₀).PosSemidef) (hc₀ : 0 ≤ c x₀) :
    ∃ L : E →L[ℝ] ℝ,
      HasStrictFDerivAt (fun x ↦ Real.log (1 + (c x : ℂ) • R x).det.re) L x₀ ∧
      ∀ v, L v = (kroneckerResolventR (R x₀) (c x₀) * (c x₀ • dR v + dc v • R x₀)).trace.re := by
  let A : E → Matrix ι ι ℂ := fun x ↦ 1 + (c x : ℂ) • R x
  let dA : E →L[ℝ] Matrix ι ι ℂ := c x₀ • dR + dc.smulRight (R x₀)
  have hSmul : HasStrictFDerivAt (fun x ↦ (c x : ℂ) • R x) dA x₀ := by
    rw [show (fun x ↦ (c x : ℂ) • R x) = fun x ↦ c x • R x from by
      ext x i j; simp [Complex.real_smul]]
    exact hc.smul hR
  set A₀ := A x₀
  have hUnit : IsUnit A₀.det := isUnit_det_one_add_smul_of_posSemidef hR_psd hc₀
  have hDetDiff : ContDiffAt ℂ 1 (Matrix.det : Matrix ι ι ℂ → ℂ) A₀ := by
    let entryLM : ι → ι → Matrix ι ι ℂ →ₗ[ℂ] ℂ := fun i j ↦
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let entryCLM : ι → ι → Matrix ι ι ℂ →L[ℂ] ℂ := fun i j ↦
      ⟨entryLM i j, LinearMap.continuous_of_finiteDimensional (entryLM i j)⟩
    have hEq : (Matrix.det : Matrix ι ι ℂ → ℂ) = fun A ↦
        ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, entryCLM (σ i) i A := by
      ext A; simp [Matrix.det_apply']; rfl
    rw [hEq]
    exact (ContDiff.sum fun σ _ ↦ contDiff_const.mul
      (contDiff_prod fun i _ ↦ (entryCLM (σ i) i).contDiff)).contDiffAt
  obtain ⟨Ldet, hDetC⟩ :
      ∃ Ldet, HasStrictFDerivAt (Matrix.det : Matrix ι ι ℂ → ℂ) Ldet A₀ :=
    ⟨_, hDetDiff.hasStrictFDerivAt_fderiv one_ne_zero⟩
  have hLdet_apply : ∀ H : Matrix ι ι ℂ, Ldet H = A₀.det * (A₀⁻¹ * H).trace := by
    intro H
    have hLine : HasDerivAt (fun t : ℂ ↦ A₀ + t • H) H 0 :=
      (((hasDerivAt_id (0 : ℂ)).smul_const H).const_add A₀).congr_deriv (one_smul ℂ H)
    have hDetAt : HasFDerivAt (Matrix.det : Matrix ι ι ℂ → ℂ) Ldet (A₀ + (0 : ℂ) • H) := by
      simpa only [zero_smul, add_zero] using hDetC.hasFDerivAt
    have hComp : HasDerivAt (fun t : ℂ ↦ (A₀ + t • H).det) (Ldet H) 0 :=
      hDetAt.comp_hasDerivAt 0 hLine
    have hRHS : HasDerivAt (fun t : ℂ ↦ (A₀ + t • H).det) (A₀.det * (A₀⁻¹ * H).trace) 0 := by
      have hInvMul : A₀ * A₀⁻¹ = 1 := Matrix.mul_nonsing_inv A₀ hUnit
      have hEq : (fun t : ℂ ↦ (A₀ + t • H).det) =
          fun t : ℂ ↦ A₀.det * (1 + t • (A₀⁻¹ * H)).det := by
        ext t
        have hM : A₀ * (1 + t • (A₀⁻¹ * H)) = A₀ + t • H := by
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hInvMul,
            Matrix.one_mul]
        rw [← Matrix.det_mul, hM]
      rw [hEq]
      exact (Matrix.hasDerivAt_det_one_add_smul (A₀⁻¹ * H)).const_mul A₀.det
    exact hComp.unique hRHS
  have hDetRe := Complex.reCLM.hasStrictFDerivAt.comp x₀
    ((hDetC.restrictScalars ℝ).comp x₀ (hSmul.const_add 1))
  have hDetPos : 0 < A₀.det.re := det_one_add_smul_re_pos hR_psd hc₀
  have hHerm : A₀.IsHermitian := (posDef_one_add_smul_of_posSemidef hR_psd hc₀).isHermitian
  have hIm : A₀.det.im = 0 := Complex.conj_eq_iff_im.mp
    (by rw [← Complex.star_def, ← Matrix.det_conjTranspose, hHerm.eq])
  have hDetReal : A₀.det = (A₀.det.re : ℂ) := Complex.ext rfl (by simp [hIm])
  have hLog := (Real.hasStrictDerivAt_log hDetPos.ne').comp_hasStrictFDerivAt x₀ hDetRe
  refine ⟨_, hLog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl), fun v ↦ ?_⟩
  change A₀.det.re⁻¹ * (Ldet (dA v)).re = _
  rw [hLdet_apply (dA v), hDetReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, inv_mul_cancel_left₀ hDetPos.ne',
    show A₀⁻¹ = kroneckerResolventR (R x₀) (c x₀) from (kroneckerResolventR_def _ _).symm]
  simp [dA]

private lemma trace_re_resolvent_smul_add {ι : Type*} [Fintype ι]
    (S M dM : Matrix ι ι ℂ) (a b : ℝ) :
    (S * (a • dM + b • M)).trace.re = a * (S * dM).trace.re + b * (S * M).trace.re := by
  rw [show S * (a • dM + b • M) = (a : ℝ) • (S * dM) + (b : ℝ) • (S * M) from by
    simp [Matrix.mul_add], Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Complex.add_re, Complex.real_smul, Complex.real_smul]
  simp [Complex.mul_re]

/-- **Envelope theorem for `kroneckerDetEquiv`**: the implicit fixed-point derivatives `df` and
`dft` cancel identically, leaving only direct derivatives with respect to `R1` and `R2`. -/
theorem hasStrictFDerivAt_kroneckerDetEquiv_of_posSemidef
    {E ιR ιT : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {R1 : E → Matrix ιR ιR ℂ} {R2 : E → Matrix ιT ιT ℂ}
    {dR1 : E →L[ℝ] Matrix ιR ιR ℂ} {dR2 : E →L[ℝ] Matrix ιT ιT ℂ} {x₀ : E} {α ρ : ℝ}
    (hPos : ∀ x, (R1 x).PosSemidef ∧ (R2 x).PosSemidef)
    (hR1 : HasStrictFDerivAt R1 dR1 x₀) (hR2 : HasStrictFDerivAt R2 dR2 x₀)
    (hR1_ne : R1 x₀ ≠ 0) (hR2_ne : R2 x₀ ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ L : E →L[ℝ] ℝ, HasStrictFDerivAt (fun x ↦ kroneckerDetEquiv (R1 x) (R2 x) α ρ) L x₀ ∧
      ∀ v, L v =
        let p₀ := kroneckerFixedPoint (R1 x₀) (R2 x₀) α ρ
        let S := kroneckerResolventR (R1 x₀) (ρ * p₀.2)
        let St := kroneckerResolventR (R2 x₀) (ρ * p₀.1)
        ρ * p₀.2 * (S * dR1 v).trace.re + ρ * p₀.1 * (St * dR2 v).trace.re := by
  have hp := hasStrictFDerivAt_kroneckerFixedPoint_of_posSemidef hPos hR1 hR2 hR1_ne hR2_ne hα hρ
  have hf := (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp x₀ hp
  have hft := (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp x₀ hp
  set p₀ := kroneckerFixedPoint (R1 x₀) (R2 x₀) α ρ; set f₀ := p₀.1; set ft₀ := p₀.2
  have hf₀_pos := kroneckerFixedPoint_fst_pos (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ
  have hft₀_pos := kroneckerFixedPoint_snd_pos (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ
  obtain ⟨L_T, hT, hLT⟩ := hasStrictFDerivAt_log_det_one_add hR2 (hf.const_mul ρ) (hPos x₀).2
    (mul_pos hρ hf₀_pos).le
  obtain ⟨L_R, hR, hLR⟩ := hasStrictFDerivAt_log_det_one_add hR1 (hft.const_mul ρ) (hPos x₀).1
    (mul_pos hρ hft₀_pos).le
  have hComb := (((hT.add hR).sub ((hf.const_mul (ρ / α)).mul hft))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (kroneckerDetEquiv_def ..).symm)
  refine ⟨_, hComb, fun v ↦ ?_⟩
  set S := kroneckerResolventR (R1 x₀) (ρ * ft₀); set St := kroneckerResolventR (R2 x₀) (ρ * f₀)
  have hfst : (S * R1 x₀).trace.re = f₀ / α := by
    rw [Matrix.trace_mul_comm]; exact eq_div_of_mul_eq hα.ne'
      (by linarith [kroneckerFixedPoint_fst_eq (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ])
  have hsnd : (St * R2 x₀).trace.re = ft₀ / α := by
    rw [Matrix.trace_mul_comm]; exact eq_div_of_mul_eq hα.ne'
      (by linarith [kroneckerFixedPoint_snd_eq (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ])
  have hLTv := hLT v; have hLRv := hLR v
  simp only [smul_apply, smul_eq_mul] at hLTv hLRv
  rw [trace_re_resolvent_smul_add, hsnd] at hLTv; rw [trace_re_resolvent_smul_add, hfst] at hLRv
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  rw [hLTv, hLRv]; field_simp [hα.ne']; ring

end EnvelopeAndLogDet

/-! ### 2. Lemma 1 Repaired: SIM Mean Mutual Information Gradients -/

section Lemma1Repaired

variable {Nr Nt M N L K : ℕ} (arch : SIMArchitecture Nr Nt M N L K)
  {RR : Matrix (Fin N) (Fin N) ℂ} {RT : Matrix (Fin M) (Fin M) ℂ} {α ρ : ℝ}

private lemma txUpdate_psd (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L) :
    ∀ v : Fin M → ℂ, (equivRxCorr RR (arch.rxMatrix ψ)).PosSemidef ∧
      (equivTxCorr RT (arch.txMatrix (Function.update φ l v))).PosSemidef :=
  fun _ ↦ ⟨posSemidef_equivRxCorr hRR _, posSemidef_equivTxCorr hRT _⟩
private lemma rxUpdate_psd (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K) :
    ∀ v : Fin N → ℂ, (equivRxCorr RR (arch.rxMatrix (Function.update ψ k v))).PosSemidef ∧
      (equivTxCorr RT (arch.txMatrix φ)).PosSemidef :=
  fun _ ↦ ⟨posSemidef_equivRxCorr hRR _, posSemidef_equivTxCorr hRT _⟩

/-- Strict Fréchet derivative of `simMeanMI` with respect to `φ l`. -/
theorem hasStrictFDerivAt_simMeanMI_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ L₁ : (Fin M → ℂ) →L[ℝ] ℝ, HasStrictFDerivAt
        (fun v ↦ simMeanMI arch RR RT α ρ (Function.update φ l v) ψ) L₁ (φ l) ∧
      ∀ h : Fin M → ℂ, L₁ h =
        let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
        let f := (kroneckerFixedPoint RbarR RbarT α ρ).1
        let St := kroneckerResolventR RbarT (ρ * f)
        (ρ * f) * (St * equivTxCorrUpdateCLM arch RT φ l (φ l) h).trace.re := by
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_kroneckerDetEquiv_of_posSemidef
    (txUpdate_psd arch hRR hRT φ ψ l) (hasStrictFDerivAt_const _ (φ l))
    (hasStrictFDerivAt_equivTxCorr_update arch RT φ l (φ l)) hR_ne
    (by simpa [Function.update_eq_self] using hT_ne) hα hρ
  refine ⟨L₁, by simpa only [simMeanMI_def] using hL₁, fun h ↦ ?_⟩
  rw [hL₁_eq h]; simp only [Function.update_eq_self, zero_apply, Matrix.trace_zero,
    Complex.zero_re, mul_zero, zero_add]
/-- Strict Fréchet derivative of `simMeanMI` with respect to `ψ k`. -/
theorem hasStrictFDerivAt_simMeanMI_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ L₁ : (Fin N → ℂ) →L[ℝ] ℝ, HasStrictFDerivAt
        (fun v ↦ simMeanMI arch RR RT α ρ φ (Function.update ψ k v)) L₁ (ψ k) ∧
      ∀ h : Fin N → ℂ, L₁ h =
        let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
        let ft := (kroneckerFixedPoint RbarR RbarT α ρ).2
        let S := kroneckerResolventR RbarR (ρ * ft)
        (ρ * ft) * (S * equivRxCorrUpdateCLM arch RR ψ k (ψ k) h).trace.re := by
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_kroneckerDetEquiv_of_posSemidef
    (rxUpdate_psd arch hRR hRT φ ψ k) (hasStrictFDerivAt_equivRxCorr_update arch RR ψ k (ψ k))
    (hasStrictFDerivAt_const _ (ψ k)) (by simpa [Function.update_eq_self] using hR_ne) hT_ne hα hρ
  refine ⟨L₁, by simpa only [simMeanMI_def] using hL₁, fun h ↦ ?_⟩
  rw [hL₁_eq h]; simp only [Function.update_eq_self, zero_apply, Matrix.trace_zero,
    Complex.zero_re, mul_zero, add_zero]
/-- **Lemma 1 (repaired, TX)**: Conjugate Wirtinger gradient of `simMeanMI` at `φ l`. -/
theorem conjWirtingerGrad_simMeanMI_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ simMeanMI arch RR RT α ρ (Function.update φ l v) ψ) (φ l) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let f := (kroneckerFixedPoint RbarR RbarT α ρ).1; let St := kroneckerResolventR RbarT (ρ * f)
      ((ρ * f : ℝ) : ℂ) • Matrix.diag ((txSandwich arch φ l (St * (arch.txMatrix φ)ᴴ * RT))ᴴ) := by
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_simMeanMI_tx arch hRR hRT φ ψ l hR_ne hT_ne hα hρ
  have hf_pos := kroneckerFixedPoint_fst_pos (posSemidef_equivRxCorr hRR _) hR_ne
    (posSemidef_equivTxCorr hRT _) hT_ne hα hρ
  have hSt_herm := (posDef_kroneckerResolventR (posSemidef_equivTxCorr hRT (arch.txMatrix φ))
    (mul_pos hρ hf_pos).le).isHermitian
  exact conjWirtingerGrad_eq_smul_re_trace_equivTxCorr arch hRT.isHermitian hSt_herm φ l _
    (hasStrictFDerivAt_equivTxCorr_update arch RT φ l (φ l)).hasFDerivAt hL₁.hasFDerivAt hL₁_eq
/-- **Lemma 1 (repaired, RX)**: Conjugate Wirtinger gradient of `simMeanMI` at `ψ k`. -/
theorem conjWirtingerGrad_simMeanMI_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ simMeanMI arch RR RT α ρ φ (Function.update ψ k v)) (ψ k) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let ft := (kroneckerFixedPoint RbarR RbarT α ρ).2
      let S := kroneckerResolventR RbarR (ρ * ft)
      ((ρ * ft : ℝ) : ℂ) • Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * S))ᴴ) := by
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_simMeanMI_rx arch hRR hRT φ ψ k hR_ne hT_ne hα hρ
  have hft_pos := kroneckerFixedPoint_snd_pos (posSemidef_equivRxCorr hRR _) hR_ne
    (posSemidef_equivTxCorr hRT _) hT_ne hα hρ
  have hS_herm := (posDef_kroneckerResolventR (posSemidef_equivRxCorr hRR (arch.rxMatrix ψ))
    (mul_pos hρ hft_pos).le).isHermitian
  exact conjWirtingerGrad_eq_smul_re_trace_equivRxCorr arch hRR.isHermitian hS_herm ψ k _
    (hasStrictFDerivAt_equivRxCorr_update arch RR ψ k (ψ k)).hasFDerivAt hL₁.hasFDerivAt hL₁_eq

end Lemma1Repaired

/-! ### 3. Fixed-Point, Gamma, and Variance Derivatives (Lemma 2 Repaired) -/

section Lemma2Repaired

private lemma kroneckerResolventR_mul_self_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR : R.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    R * kroneckerResolventR R c = kroneckerResolventR R c * R := by
  set S := kroneckerResolventR R c; have hU := isUnit_det_one_add_smul_of_posSemidef hR hc
  have hSR : S * (1 + (c : ℂ) • R) = 1 := by
    rw [show S = (1 + (c : ℂ) • R)⁻¹ from kroneckerResolventR_def R c]
    exact Matrix.nonsing_inv_mul _ hU
  have hRS : (1 + (c : ℂ) • R) * S = 1 := by
    rw [show S = (1 + (c : ℂ) • R)⁻¹ from kroneckerResolventR_def R c]
    exact Matrix.mul_nonsing_inv _ hU
  have hC : (1 + (c : ℂ) • R) * R = R * (1 + (c : ℂ) • R) := by
    simp [Matrix.mul_add, Matrix.add_mul]
  calc R * S = (S * (1 + (c : ℂ) • R)) * R * S := by rw [hSR, Matrix.one_mul]
    _ = S * (R * (1 + (c : ℂ) • R)) * S := by simp only [Matrix.mul_assoc, hC]
    _ = S * R := by simp only [Matrix.mul_assoc, hRS, Matrix.mul_one]

private lemma one_sub_smul_mul_kroneckerResolventR {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR : R.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    1 - (c : ℂ) • (R * kroneckerResolventR R c) = kroneckerResolventR R c := by
  set S := kroneckerResolventR R c
  have hRS : (1 + (c : ℂ) • R) * S = 1 := by
    rw [show S = (1 + (c : ℂ) • R)⁻¹ from kroneckerResolventR_def R c]
    exact Matrix.mul_nonsing_inv _ (isUnit_det_one_add_smul_of_posSemidef hR hc)
  exact (eq_sub_iff_add_eq.mpr (by simpa [Matrix.add_mul, Matrix.smul_mul] using hRS)).symm

private lemma isHermitian_kroneckerResolventR_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR : R.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (kroneckerResolventR R c ^ 2).IsHermitian := by
  have hS := (posDef_kroneckerResolventR hR hc).isHermitian
  rw [sq, Matrix.IsHermitian, Matrix.conjTranspose_mul, hS.eq]

private lemma isHermitian_kroneckerResolventR_mul_self_mul_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Matrix ι ι ℂ} (hR : R.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (kroneckerResolventR R c * R * kroneckerResolventR R c ^ 2).IsHermitian := by
  have hS := (posDef_kroneckerResolventR hR hc).isHermitian
  rw [Matrix.IsHermitian, sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hS.eq, hR.isHermitian.eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (kroneckerResolventR R c) R _,
    ← kroneckerResolventR_mul_self_comm hR hc, Matrix.mul_assoc]

private lemma hasStrictFDerivAt_trace_mul_resolvent_sq
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {R : E → Matrix ι ι ℂ} {dR : E →L[ℝ] Matrix ι ι ℂ} {c : E → ℝ} {dc : E →L[ℝ] ℝ} {x₀ : E}
    (hR : HasStrictFDerivAt R dR x₀) (hc : HasStrictFDerivAt c dc x₀)
    (hR_psd : (R x₀).PosSemidef) (hc₀ : 0 ≤ c x₀) :
    ∃ L : E →L[ℝ] ℝ,
      HasStrictFDerivAt (fun x ↦ ((R x * kroneckerResolventR (R x) (c x)) ^ 2).trace.re) L x₀ ∧
      ∀ v, L v =
        let S := kroneckerResolventR (R x₀) (c x₀)
        2 * ((S * R x₀ * S ^ 2 * dR v).trace.re - dc v * ((R x₀ * S) ^ 3).trace.re) := by
  set S := kroneckerResolventR (R x₀) (c x₀)
  obtain ⟨dQ, hQ, hdQ⟩ := hasStrictFDerivAt_kroneckerResolventR hR hc hR_psd hc₀
  set M₀ := R x₀ * S
  have hM := (Matrix.isBoundedBilinearMap_matrix_mul.hasStrictFDerivAt (R x₀, S)).comp x₀
    (hR.prodMk hQ)
  set dM := (Matrix.isBoundedBilinearMap_matrix_mul.deriv (R x₀, S)).comp (dR.prod dQ)
  have hdM : ∀ v, dM v = R x₀ * dQ v + dR v * S := fun v ↦ by
    simp [dM, ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply]
  have hM2 := (Matrix.isBoundedBilinearMap_matrix_mul.hasStrictFDerivAt (M₀, M₀)).comp x₀
    (hM.prodMk hM)
  set dM2 := (Matrix.isBoundedBilinearMap_matrix_mul.deriv (M₀, M₀)).comp (dM.prod dM)
  have hSq : HasStrictFDerivAt
      (fun x ↦ ((R x * kroneckerResolventR (R x) (c x)) ^ 2).trace.re)
      ((Complex.reCLM.comp (Matrix.traceCLM ι)).comp dM2) x₀ :=
    ((Complex.reCLM.comp (Matrix.traceCLM ι)).hasStrictFDerivAt.comp x₀ hM2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Matrix.traceCLM_apply, sq])
  refine ⟨(Complex.reCLM.comp (Matrix.traceCLM ι)).comp dM2, hSq, fun v ↦ ?_⟩
  have hdM2v : dM2 v = M₀ * dM v + dM v * M₀ := by
    simp [dM2, ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    Matrix.traceCLM_apply, hdM2v, Matrix.trace_add, Matrix.trace_mul_comm (dM v) M₀, ← two_mul,
    hdM v, hdQ v]
  change (2 * (R x₀ * S * (R x₀ * -(S * (c x₀ • dR v + dc v • R x₀) * S) + dR v * S)).trace).re =
    _
  have hsm1 : c x₀ • dR v = (c x₀ : ℂ) • dR v := by ext i j; simp [Complex.real_smul]
  have hsm2 : dc v • R x₀ = (dc v : ℂ) • R x₀ := by ext i j; simp [Complex.real_smul]
  have ht1 : (R x₀ * (S * (dR v * S))).trace = (S * R x₀ * S * dR v).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have ht2 : (R x₀ * (S * (R x₀ * (S * (dR v * S))))).trace =
      (S * R x₀ * S * R x₀ * S * dR v).trace := by
    iterate 4 rw [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have ht3 : (R x₀ * (S * (R x₀ * (S * (R x₀ * S))))).trace = ((R x₀ * S) ^ 3).trace := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  have h1 : (R x₀ * S * (R x₀ * -(S * (c x₀ • dR v + dc v • R x₀) * S) + dR v * S)).trace =
      (S * R x₀ * S * dR v).trace - (c x₀ : ℂ) * (S * R x₀ * S * R x₀ * S * dR v).trace -
        (dc v : ℂ) * ((R x₀ * S) ^ 3).trace := by
    rw [hsm1, hsm2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [ht1, ht2, ht3]; simp only [Matrix.mul_assoc]; ring
  have h2 : (S * R x₀ * S * dR v).trace - (c x₀ : ℂ) * (S * R x₀ * S * R x₀ * S * dR v).trace =
      (S * R x₀ * S ^ 2 * dR v).trace := by
    have hmat : S * R x₀ * S - (c x₀ : ℂ) • (S * R x₀ * S * R x₀ * S) = S * R x₀ * S ^ 2 := by
      rw [show S * R x₀ * S - (c x₀ : ℂ) • (S * R x₀ * S * R x₀ * S) =
          S * R x₀ * S * (1 - (c x₀ : ℂ) • (R x₀ * S)) from by
        simp [Matrix.mul_sub, Matrix.mul_assoc],
        one_sub_smul_mul_kroneckerResolventR hR_psd hc₀, sq, Matrix.mul_assoc]
    rw [← hmat, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [h1, h2, Complex.mul_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

/-- Strict Fréchet derivative of `x ↦ kroneckerGammaR (R1 x) (R2 x) α ρ` under PSD hypotheses. -/
theorem hasStrictFDerivAt_kroneckerGammaR_of_posSemidef
    {E ιR ιT : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {R1 : E → Matrix ιR ιR ℂ} {R2 : E → Matrix ιT ιT ℂ}
    {dR1 : E →L[ℝ] Matrix ιR ιR ℂ} {dR2 : E →L[ℝ] Matrix ιT ιT ℂ} {x₀ : E} {α ρ : ℝ}
    (hPos : ∀ x, (R1 x).PosSemidef ∧ (R2 x).PosSemidef)
    (hR1 : HasStrictFDerivAt R1 dR1 x₀) (hR2 : HasStrictFDerivAt R2 dR2 x₀)
    (hR1_ne : R1 x₀ ≠ 0) (hR2_ne : R2 x₀ ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ L : E →L[ℝ] ℝ, HasStrictFDerivAt (fun x ↦ kroneckerGammaR (R1 x) (R2 x) α ρ) L x₀ ∧
      ∀ v, L v =
        let p₀ := kroneckerFixedPoint (R1 x₀) (R2 x₀) α ρ
        let S := kroneckerResolventR (R1 x₀) (ρ * p₀.2)
        let dft := (kroneckerFixedPointFDeriv (R1 x₀) (R2 x₀) α ρ dR1 dR2 v).2
        2 * α * ((S * R1 x₀ * S ^ 2 * dR1 v).trace.re -
          (ρ * dft) * ((R1 x₀ * S) ^ 3).trace.re) := by
  have hft := (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp x₀
    (hasStrictFDerivAt_kroneckerFixedPoint_of_posSemidef hPos hR1 hR2 hR1_ne hR2_ne hα hρ)
  have hft₀_pos := kroneckerFixedPoint_snd_pos (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ
  obtain ⟨L, hL, hL_eq⟩ := hasStrictFDerivAt_trace_mul_resolvent_sq hR1 (hft.const_mul ρ)
    (hPos x₀).1 (mul_pos hρ hft₀_pos).le
  refine ⟨α • L, (hL.const_mul α).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (kroneckerGammaR_def ..).symm), fun v ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, hL_eq v]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
  ring

/-- Strict Fréchet derivative of `x ↦ kroneckerGammaT (R1 x) (R2 x) α ρ` under PSD hypotheses. -/
theorem hasStrictFDerivAt_kroneckerGammaT_of_posSemidef
    {E ιR ιT : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {R1 : E → Matrix ιR ιR ℂ} {R2 : E → Matrix ιT ιT ℂ}
    {dR1 : E →L[ℝ] Matrix ιR ιR ℂ} {dR2 : E →L[ℝ] Matrix ιT ιT ℂ} {x₀ : E} {α ρ : ℝ}
    (hPos : ∀ x, (R1 x).PosSemidef ∧ (R2 x).PosSemidef)
    (hR1 : HasStrictFDerivAt R1 dR1 x₀) (hR2 : HasStrictFDerivAt R2 dR2 x₀)
    (hR1_ne : R1 x₀ ≠ 0) (hR2_ne : R2 x₀ ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ L : E →L[ℝ] ℝ, HasStrictFDerivAt (fun x ↦ kroneckerGammaT (R1 x) (R2 x) α ρ) L x₀ ∧
      ∀ v, L v =
        let p₀ := kroneckerFixedPoint (R1 x₀) (R2 x₀) α ρ
        let St := kroneckerResolventR (R2 x₀) (ρ * p₀.1)
        let df := (kroneckerFixedPointFDeriv (R1 x₀) (R2 x₀) α ρ dR1 dR2 v).1
        2 * α * ((St * R2 x₀ * St ^ 2 * dR2 v).trace.re -
          (ρ * df) * ((R2 x₀ * St) ^ 3).trace.re) := by
  have hf := (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp x₀
    (hasStrictFDerivAt_kroneckerFixedPoint_of_posSemidef hPos hR1 hR2 hR1_ne hR2_ne hα hρ)
  have hf₀_pos := kroneckerFixedPoint_fst_pos (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ
  obtain ⟨L, hL, hL_eq⟩ := hasStrictFDerivAt_trace_mul_resolvent_sq hR2 (hf.const_mul ρ)
    (hPos x₀).2 (mul_pos hρ hf₀_pos).le
  refine ⟨α • L, (hL.const_mul α).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (kroneckerGammaT_def ..).symm), fun v ↦ ?_⟩
  rw [smul_apply, smul_eq_mul, hL_eq v]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
  ring

/-- Strict Fréchet derivative of `x ↦ kroneckerVariance (R1 x) (R2 x) α ρ` under PSD
hypotheses. -/
theorem hasStrictFDerivAt_kroneckerVariance_of_posSemidef
    {E ιR ιT : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {R1 : E → Matrix ιR ιR ℂ} {R2 : E → Matrix ιT ιT ℂ}
    {dR1 : E →L[ℝ] Matrix ιR ιR ℂ} {dR2 : E →L[ℝ] Matrix ιT ιT ℂ} {x₀ : E} {α ρ : ℝ}
    (hPos : ∀ x, (R1 x).PosSemidef ∧ (R2 x).PosSemidef)
    (hR1 : HasStrictFDerivAt R1 dR1 x₀) (hR2 : HasStrictFDerivAt R2 dR2 x₀)
    (hR1_ne : R1 x₀ ≠ 0) (hR2_ne : R2 x₀ ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ L : E →L[ℝ] ℝ, HasStrictFDerivAt (fun x ↦ kroneckerVariance (R1 x) (R2 x) α ρ) L x₀ ∧
      ∀ v, L v =
        let p₀ := kroneckerFixedPoint (R1 x₀) (R2 x₀) α ρ
        let S := kroneckerResolventR (R1 x₀) (ρ * p₀.2)
        let St := kroneckerResolventR (R2 x₀) (ρ * p₀.1)
        let γ := kroneckerGammaR (R1 x₀) (R2 x₀) α ρ
        let γt := kroneckerGammaT (R1 x₀) (R2 x₀) α ρ
        let Δ := 1 - ρ ^ 2 * γ * γt
        let dp := kroneckerFixedPointFDeriv (R1 x₀) (R2 x₀) α ρ dR1 dR2 v
        let dγ := 2 * α * ((S * R1 x₀ * S ^ 2 * dR1 v).trace.re -
          (ρ * dp.2) * ((R1 x₀ * S) ^ 3).trace.re)
        let dγt := 2 * α * ((St * R2 x₀ * St ^ 2 * dR2 v).trace.re -
          (ρ * dp.1) * ((R2 x₀ * St) ^ 3).trace.re)
        ρ ^ 2 * (dγ * γt + γ * dγt) / Δ := by
  obtain ⟨Lγ, hγ, hLγ⟩ :=
    hasStrictFDerivAt_kroneckerGammaR_of_posSemidef hPos hR1 hR2 hR1_ne hR2_ne hα hρ
  obtain ⟨Lγt, hγt, hLγt⟩ :=
    hasStrictFDerivAt_kroneckerGammaT_of_posSemidef hPos hR1 hR2 hR1_ne hR2_ne hα hρ
  set γ₀ := kroneckerGammaR (R1 x₀) (R2 x₀) α ρ; set γt₀ := kroneckerGammaT (R1 x₀) (R2 x₀) α ρ
  set Δ := 1 - ρ ^ 2 * γ₀ * γt₀
  have hΔ_pos : 0 < Δ :=
    sub_pos.mpr (sq_mul_kroneckerGamma_lt_one (hPos x₀).1 hR1_ne (hPos x₀).2 hR2_ne hα hρ)
  have hLog := (Real.hasStrictDerivAt_log hΔ_pos.ne').comp_hasStrictFDerivAt x₀
    ((hasStrictFDerivAt_const 1 x₀).sub ((hγ.const_mul (ρ ^ 2)).mul hγt))
  refine ⟨_, hLog.neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (kroneckerVariance_def ..).symm), fun v ↦ ?_⟩
  simp only [neg_apply, smul_apply, smul_eq_mul, sub_apply, zero_apply, add_apply]
  change -(Δ⁻¹ * (0 - ((ρ ^ 2 * γ₀) * Lγt v + γt₀ * (ρ ^ 2 * Lγ v)))) = _
  rw [hLγ v, hLγt v]; dsimp only [Δ, γ₀, γt₀]; ring

section CoordinateGradients

variable {Nr Nt M N L K : ℕ} (arch : SIMArchitecture Nr Nt M N L K)
  {RR : Matrix (Fin N) (Fin N) ℂ} {RT : Matrix (Fin M) (Fin M) ℂ} {α ρ : ℝ}

private lemma txUpdate_hasStrictFDerivAt_fixedPoint (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    HasStrictFDerivAt (fun v ↦ kroneckerFixedPoint (equivRxCorr RR (arch.rxMatrix ψ))
        (equivTxCorr RT (arch.txMatrix (Function.update φ l v))) α ρ)
      (kroneckerFixedPointFDeriv (equivRxCorr RR (arch.rxMatrix ψ))
        (equivTxCorr RT (arch.txMatrix φ)) α ρ 0 (equivTxCorrUpdateCLM arch RT φ l (φ l)))
      (φ l) := by
  simpa only [Function.update_eq_self] using hasStrictFDerivAt_kroneckerFixedPoint_of_posSemidef
    (txUpdate_psd arch hRR hRT φ ψ l) (hasStrictFDerivAt_const _ (φ l))
    (hasStrictFDerivAt_equivTxCorr_update arch RT φ l (φ l)) hR_ne
    (by simpa [Function.update_eq_self] using hT_ne) hα hρ
private lemma rxUpdate_hasStrictFDerivAt_fixedPoint (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    HasStrictFDerivAt (fun v ↦ kroneckerFixedPoint
        (equivRxCorr RR (arch.rxMatrix (Function.update ψ k v)))
        (equivTxCorr RT (arch.txMatrix φ)) α ρ)
      (kroneckerFixedPointFDeriv (equivRxCorr RR (arch.rxMatrix ψ))
        (equivTxCorr RT (arch.txMatrix φ)) α ρ (equivRxCorrUpdateCLM arch RR ψ k (ψ k)) 0)
      (ψ k) := by
  simpa only [Function.update_eq_self] using hasStrictFDerivAt_kroneckerFixedPoint_of_posSemidef
    (rxUpdate_psd arch hRR hRT φ ψ k) (hasStrictFDerivAt_equivRxCorr_update arch RR ψ k (ψ k))
    (hasStrictFDerivAt_const _ (ψ k)) (by simpa [Function.update_eq_self] using hR_ne) hT_ne hα hρ
private lemma tx_St_sq_herm (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    (kroneckerResolventR (equivTxCorr RT (arch.txMatrix φ)) (ρ * (kroneckerFixedPoint
      (equivRxCorr RR (arch.rxMatrix ψ)) (equivTxCorr RT (arch.txMatrix φ)) α ρ).1) ^ 2
      ).IsHermitian :=
  isHermitian_kroneckerResolventR_sq (posSemidef_equivTxCorr hRT _) (mul_pos hρ
    (kroneckerFixedPoint_fst_pos (posSemidef_equivRxCorr hRR _) hR_ne
      (posSemidef_equivTxCorr hRT _) hT_ne hα hρ)).le
private lemma tx_St_mul_sq_herm (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    let RbarT := equivTxCorr RT (arch.txMatrix φ)
    let St := kroneckerResolventR RbarT (ρ * (kroneckerFixedPoint
      (equivRxCorr RR (arch.rxMatrix ψ)) RbarT α ρ).1)
    (St * RbarT * St ^ 2).IsHermitian :=
  isHermitian_kroneckerResolventR_mul_self_mul_sq (posSemidef_equivTxCorr hRT _) (mul_pos hρ
    (kroneckerFixedPoint_fst_pos (posSemidef_equivRxCorr hRR _) hR_ne
      (posSemidef_equivTxCorr hRT _) hT_ne hα hρ)).le
private lemma rx_S_sq_herm (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    (kroneckerResolventR (equivRxCorr RR (arch.rxMatrix ψ)) (ρ * (kroneckerFixedPoint
      (equivRxCorr RR (arch.rxMatrix ψ)) (equivTxCorr RT (arch.txMatrix φ)) α ρ).2) ^ 2
      ).IsHermitian :=
  isHermitian_kroneckerResolventR_sq (posSemidef_equivRxCorr hRR _) (mul_pos hρ
    (kroneckerFixedPoint_snd_pos (posSemidef_equivRxCorr hRR _) hR_ne
      (posSemidef_equivTxCorr hRT _) hT_ne hα hρ)).le
private lemma rx_S_mul_sq_herm (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    let RbarR := equivRxCorr RR (arch.rxMatrix ψ)
    let S := kroneckerResolventR RbarR (ρ * (kroneckerFixedPoint
      RbarR (equivTxCorr RT (arch.txMatrix φ)) α ρ).2)
    (S * RbarR * S ^ 2).IsHermitian :=
  isHermitian_kroneckerResolventR_mul_self_mul_sq (posSemidef_equivRxCorr hRR _) (mul_pos hρ
    (kroneckerFixedPoint_snd_pos (posSemidef_equivRxCorr hRR _) hR_ne
      (posSemidef_equivTxCorr hRT _) hT_ne hα hρ)).le
private lemma kroneckerDelta_ne_zero (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    1 - ρ ^ 2 * kroneckerGammaR (equivRxCorr RR (arch.rxMatrix ψ))
        (equivTxCorr RT (arch.txMatrix φ)) α ρ *
      kroneckerGammaT (equivRxCorr RR (arch.rxMatrix ψ))
        (equivTxCorr RT (arch.txMatrix φ)) α ρ ≠ 0 :=
  (sub_pos.mpr (sq_mul_kroneckerGamma_lt_one (posSemidef_equivRxCorr hRR _) hR_ne
    (posSemidef_equivTxCorr hRT _) hT_ne hα hρ)).ne'

/-- **Lemma 2 (repaired, `f`, TX)**: Conjugate Wirtinger gradient of
`(kroneckerFixedPoint ..).1` at `φ l`. -/
theorem conjWirtingerGrad_kroneckerFixedPoint_fst_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint (equivRxCorr RR (arch.rxMatrix ψ))
        (equivTxCorr RT (arch.txMatrix (Function.update φ l v))) α ρ).1) (φ l) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let f := (kroneckerFixedPoint RbarR RbarT α ρ).1; let St := kroneckerResolventR RbarT (ρ * f)
      let γ := kroneckerGammaR RbarR RbarT α ρ; let γt := kroneckerGammaT RbarR RbarT α ρ
      let Δ := 1 - ρ ^ 2 * γ * γt
      ((-(ρ * α * γ / Δ) : ℝ) : ℂ) •
        Matrix.diag ((txSandwich arch φ l (St ^ 2 * (arch.txMatrix φ)ᴴ * RT))ᴴ) := by
  have hf := ((hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (φ l)
    (txUpdate_hasStrictFDerivAt_fixedPoint arch hRR hRT φ ψ l hR_ne hT_ne hα hρ)).hasFDerivAt
  refine conjWirtingerGrad_eq_smul_re_trace_equivTxCorr arch hRT.isHermitian
    (tx_St_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ) φ l _
    (hasStrictFDerivAt_equivTxCorr_update arch RT φ l (φ l)).hasFDerivAt hf fun h ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', kroneckerFixedPointFDeriv_apply]
  simp only [zero_apply, Matrix.trace_zero, Complex.zero_re, mul_zero, zero_sub]; ring
/-- **Lemma 2 (repaired, `ft`, TX)**: Gradient of `(kroneckerFixedPoint ..).2` at `φ l`. -/
theorem conjWirtingerGrad_kroneckerFixedPoint_snd_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint (equivRxCorr RR (arch.rxMatrix ψ))
        (equivTxCorr RT (arch.txMatrix (Function.update φ l v))) α ρ).2) (φ l) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let f := (kroneckerFixedPoint RbarR RbarT α ρ).1; let St := kroneckerResolventR RbarT (ρ * f)
      let γ := kroneckerGammaR RbarR RbarT α ρ; let γt := kroneckerGammaT RbarR RbarT α ρ
      let Δ := 1 - ρ ^ 2 * γ * γt
      ((α / Δ : ℝ) : ℂ) •
        Matrix.diag ((txSandwich arch φ l (St ^ 2 * (arch.txMatrix φ)ᴴ * RT))ᴴ) := by
  have hft := ((hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (φ l)
    (txUpdate_hasStrictFDerivAt_fixedPoint arch hRR hRT φ ψ l hR_ne hT_ne hα hρ)).hasFDerivAt
  refine conjWirtingerGrad_eq_smul_re_trace_equivTxCorr arch hRT.isHermitian
    (tx_St_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ) φ l _
    (hasStrictFDerivAt_equivTxCorr_update arch RT φ l (φ l)).hasFDerivAt hft fun h ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', kroneckerFixedPointFDeriv_apply]
  simp only [zero_apply, Matrix.trace_zero, Complex.zero_re, mul_zero, sub_zero]; ring
/-- **Lemma 2 (repaired, `f`, RX)**: Conjugate Wirtinger gradient of
`(kroneckerFixedPoint ..).1` at `ψ k`. -/
theorem conjWirtingerGrad_kroneckerFixedPoint_fst_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint
        (equivRxCorr RR (arch.rxMatrix (Function.update ψ k v)))
        (equivTxCorr RT (arch.txMatrix φ)) α ρ).1) (ψ k) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let ft := (kroneckerFixedPoint RbarR RbarT α ρ).2; let S := kroneckerResolventR RbarR (ρ * ft)
      let γ := kroneckerGammaR RbarR RbarT α ρ; let γt := kroneckerGammaT RbarR RbarT α ρ
      let Δ := 1 - ρ ^ 2 * γ * γt
      ((α / Δ : ℝ) : ℂ) •
        Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * S ^ 2))ᴴ) := by
  have hf := ((hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (ψ k)
    (rxUpdate_hasStrictFDerivAt_fixedPoint arch hRR hRT φ ψ k hR_ne hT_ne hα hρ)).hasFDerivAt
  refine conjWirtingerGrad_eq_smul_re_trace_equivRxCorr arch hRR.isHermitian
    (rx_S_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ) ψ k _
    (hasStrictFDerivAt_equivRxCorr_update arch RR ψ k (ψ k)).hasFDerivAt hf fun h ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', kroneckerFixedPointFDeriv_apply]
  simp only [zero_apply, Matrix.trace_zero, Complex.zero_re, mul_zero, sub_zero]; ring
/-- **Lemma 2 (repaired, `ft`, RX)**: Gradient of `(kroneckerFixedPoint ..).2` at `ψ k`. -/
theorem conjWirtingerGrad_kroneckerFixedPoint_snd_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ (kroneckerFixedPoint
        (equivRxCorr RR (arch.rxMatrix (Function.update ψ k v)))
        (equivTxCorr RT (arch.txMatrix φ)) α ρ).2) (ψ k) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let ft := (kroneckerFixedPoint RbarR RbarT α ρ).2; let S := kroneckerResolventR RbarR (ρ * ft)
      let γ := kroneckerGammaR RbarR RbarT α ρ; let γt := kroneckerGammaT RbarR RbarT α ρ
      let Δ := 1 - ρ ^ 2 * γ * γt
      ((-(ρ * α * γt / Δ) : ℝ) : ℂ) •
        Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * S ^ 2))ᴴ) := by
  have hft := ((hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (ψ k)
    (rxUpdate_hasStrictFDerivAt_fixedPoint arch hRR hRT φ ψ k hR_ne hT_ne hα hρ)).hasFDerivAt
  refine conjWirtingerGrad_eq_smul_re_trace_equivRxCorr arch hRR.isHermitian
    (rx_S_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ) ψ k _
    (hasStrictFDerivAt_equivRxCorr_update arch RR ψ k (ψ k)).hasFDerivAt hft fun h ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', kroneckerFixedPointFDeriv_apply]
  simp only [zero_apply, Matrix.trace_zero, Complex.zero_re, mul_zero, zero_sub]; ring
/-- **Lemma 2 (repaired, `γ`, TX)**: Conjugate Wirtinger gradient of `kroneckerGammaR`
at `φ l`. -/
theorem conjWirtingerGrad_kroneckerGammaR_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaR (equivRxCorr RR (arch.rxMatrix ψ))
        (equivTxCorr RT (arch.txMatrix (Function.update φ l v))) α ρ) (φ l) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let p₀ := kroneckerFixedPoint RbarR RbarT α ρ
      let S := kroneckerResolventR RbarR (ρ * p₀.2); let St := kroneckerResolventR RbarT (ρ * p₀.1)
      let Δ := 1 - ρ ^ 2 * kroneckerGammaR RbarR RbarT α ρ * kroneckerGammaT RbarR RbarT α ρ
      ((-(2 * α ^ 2 * ρ * ((RbarR * S) ^ 3).trace.re / Δ) : ℝ) : ℂ) •
        Matrix.diag ((txSandwich arch φ l (St ^ 2 * (arch.txMatrix φ)ᴴ * RT))ᴴ) := by
  have hR2 := hasStrictFDerivAt_equivTxCorr_update arch RT φ l (φ l)
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_kroneckerGammaR_of_posSemidef
    (txUpdate_psd arch hRR hRT φ ψ l) (hasStrictFDerivAt_const _ (φ l)) hR2 hR_ne
    (by simpa [Function.update_eq_self] using hT_ne) hα hρ
  refine conjWirtingerGrad_eq_smul_re_trace_equivTxCorr arch hRT.isHermitian
    (tx_St_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ) φ l _
    hR2.hasFDerivAt hL₁.hasFDerivAt fun h ↦ ?_
  rw [hL₁_eq h]; simp only [Function.update_eq_self, zero_apply, Matrix.trace_zero,
    Complex.zero_re, zero_sub, kroneckerFixedPointFDeriv_apply, mul_zero, sub_zero]; ring
/-- **Lemma 2 (repaired, `γ̃`, TX)**: Conjugate Wirtinger gradient of `kroneckerGammaT`
at `φ l`. -/
theorem conjWirtingerGrad_kroneckerGammaT_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT (equivRxCorr RR (arch.rxMatrix ψ))
        (equivTxCorr RT (arch.txMatrix (Function.update φ l v))) α ρ) (φ l) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let f := (kroneckerFixedPoint RbarR RbarT α ρ).1; let St := kroneckerResolventR RbarT (ρ * f)
      let γ := kroneckerGammaR RbarR RbarT α ρ; let γt := kroneckerGammaT RbarR RbarT α ρ
      let Δ := 1 - ρ ^ 2 * γ * γt
      ((2 * α : ℝ) : ℂ) • Matrix.diag ((txSandwich arch φ l
          ((St * RbarT * St ^ 2) * (arch.txMatrix φ)ᴴ * RT))ᴴ) +
        ((2 * α ^ 2 * ρ ^ 2 * γ * ((RbarT * St) ^ 3).trace.re / Δ : ℝ) : ℂ) •
          Matrix.diag ((txSandwich arch φ l (St ^ 2 * (arch.txMatrix φ)ᴴ * RT))ᴴ) := by
  have hR2 := hasStrictFDerivAt_equivTxCorr_update arch RT φ l (φ l)
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_kroneckerGammaT_of_posSemidef
    (txUpdate_psd arch hRR hRT φ ψ l) (hasStrictFDerivAt_const _ (φ l)) hR2 hR_ne
    (by simpa [Function.update_eq_self] using hT_ne) hα hρ
  dsimp only
  refine conjWirtingerGrad_eq_of_hasFDerivAt_equivTxCorr arch hRT.isHermitian
    (tx_St_mul_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ)
    (tx_St_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ) φ l (2 * α) _
    hR2.hasFDerivAt hL₁.hasFDerivAt fun h ↦ ?_
  rw [hL₁_eq h]; simp only [Function.update_eq_self, zero_apply, Matrix.trace_zero,
    Complex.zero_re, kroneckerFixedPointFDeriv_apply, mul_zero, zero_sub]; ring
/-- **Lemma 2 (repaired, `γ`, RX)**: Conjugate Wirtinger gradient of `kroneckerGammaR`
at `ψ k`. -/
theorem conjWirtingerGrad_kroneckerGammaR_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaR
        (equivRxCorr RR (arch.rxMatrix (Function.update ψ k v)))
        (equivTxCorr RT (arch.txMatrix φ)) α ρ) (ψ k) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let ft := (kroneckerFixedPoint RbarR RbarT α ρ).2; let S := kroneckerResolventR RbarR (ρ * ft)
      let γ := kroneckerGammaR RbarR RbarT α ρ; let γt := kroneckerGammaT RbarR RbarT α ρ
      let Δ := 1 - ρ ^ 2 * γ * γt
      ((2 * α : ℝ) : ℂ) •
          Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * (S * RbarR * S ^ 2)))ᴴ) +
        ((2 * α ^ 2 * ρ ^ 2 * γt * ((RbarR * S) ^ 3).trace.re / Δ : ℝ) : ℂ) •
          Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * S ^ 2))ᴴ) := by
  have hR1 := hasStrictFDerivAt_equivRxCorr_update arch RR ψ k (ψ k)
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_kroneckerGammaR_of_posSemidef
    (rxUpdate_psd arch hRR hRT φ ψ k) hR1 (hasStrictFDerivAt_const _ (ψ k))
    (by simpa [Function.update_eq_self] using hR_ne) hT_ne hα hρ
  dsimp only
  refine conjWirtingerGrad_eq_of_hasFDerivAt_equivRxCorr arch hRR.isHermitian
    (rx_S_mul_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ)
    (rx_S_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ) ψ k (2 * α) _
    hR1.hasFDerivAt hL₁.hasFDerivAt fun h ↦ ?_
  rw [hL₁_eq h]; simp only [Function.update_eq_self, zero_apply, Matrix.trace_zero,
    Complex.zero_re, kroneckerFixedPointFDeriv_apply, mul_zero, zero_sub]; ring
/-- **Lemma 2 (repaired, `γ̃`, RX)**: Conjugate Wirtinger gradient of `kroneckerGammaT`
at `ψ k`. -/
theorem conjWirtingerGrad_kroneckerGammaT_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ kroneckerGammaT
        (equivRxCorr RR (arch.rxMatrix (Function.update ψ k v)))
        (equivTxCorr RT (arch.txMatrix φ)) α ρ) (ψ k) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let p₀ := kroneckerFixedPoint RbarR RbarT α ρ
      let S := kroneckerResolventR RbarR (ρ * p₀.2); let St := kroneckerResolventR RbarT (ρ * p₀.1)
      let Δ := 1 - ρ ^ 2 * kroneckerGammaR RbarR RbarT α ρ * kroneckerGammaT RbarR RbarT α ρ
      ((-(2 * α ^ 2 * ρ * ((RbarT * St) ^ 3).trace.re / Δ) : ℝ) : ℂ) •
        Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * S ^ 2))ᴴ) := by
  have hR1 := hasStrictFDerivAt_equivRxCorr_update arch RR ψ k (ψ k)
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_kroneckerGammaT_of_posSemidef
    (rxUpdate_psd arch hRR hRT φ ψ k) hR1 (hasStrictFDerivAt_const _ (ψ k))
    (by simpa [Function.update_eq_self] using hR_ne) hT_ne hα hρ
  refine conjWirtingerGrad_eq_smul_re_trace_equivRxCorr arch hRR.isHermitian
    (rx_S_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ) ψ k _
    hR1.hasFDerivAt hL₁.hasFDerivAt fun h ↦ ?_
  rw [hL₁_eq h]; simp only [Function.update_eq_self, zero_apply, Matrix.trace_zero,
    Complex.zero_re, zero_sub, kroneckerFixedPointFDeriv_apply, mul_zero, sub_zero]; ring
/-- Strict Fréchet derivative of `simVarMI` with respect to `φ l`. -/
theorem hasStrictFDerivAt_simVarMI_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ L₁ : (Fin M → ℂ) →L[ℝ] ℝ, HasStrictFDerivAt
        (fun v ↦ simVarMI arch RR RT α ρ (Function.update φ l v) ψ) L₁ (φ l) ∧
      ∀ h : Fin M → ℂ, L₁ h =
        let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
        let p₀ := kroneckerFixedPoint RbarR RbarT α ρ
        let S := kroneckerResolventR RbarR (ρ * p₀.2)
        let St := kroneckerResolventR RbarT (ρ * p₀.1)
        let γ := kroneckerGammaR RbarR RbarT α ρ; let γt := kroneckerGammaT RbarR RbarT α ρ
        let Δ := 1 - ρ ^ 2 * γ * γt; let dR2 := equivTxCorrUpdateCLM arch RT φ l (φ l) h
        (2 * α * ρ ^ 2 * γ / Δ) * ((St * RbarT * St ^ 2) * dR2).trace.re +
          (2 * α ^ 2 * ρ ^ 3 * (ρ * γ ^ 2 * ((RbarT * St) ^ 3).trace.re -
            γt * ((RbarR * S) ^ 3).trace.re) / Δ ^ 2) * (St ^ 2 * dR2).trace.re := by
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_kroneckerVariance_of_posSemidef
    (txUpdate_psd arch hRR hRT φ ψ l) (hasStrictFDerivAt_const _ (φ l))
    (hasStrictFDerivAt_equivTxCorr_update arch RT φ l (φ l)) hR_ne
    (by simpa [Function.update_eq_self] using hT_ne) hα hρ
  have hΔ_ne := kroneckerDelta_ne_zero arch hRR hRT φ ψ hR_ne hT_ne hα hρ
  refine ⟨L₁, by simpa only [simVarMI_def] using hL₁, fun h ↦ ?_⟩
  rw [hL₁_eq h]; simp only [Function.update_eq_self, zero_apply, Matrix.trace_zero,
    Complex.zero_re, zero_sub, kroneckerFixedPointFDeriv_apply, mul_zero, sub_zero]
  field_simp [hΔ_ne]; ring
/-- Strict Fréchet derivative of `simVarMI` with respect to `ψ k`. -/
theorem hasStrictFDerivAt_simVarMI_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ L₁ : (Fin N → ℂ) →L[ℝ] ℝ, HasStrictFDerivAt
        (fun v ↦ simVarMI arch RR RT α ρ φ (Function.update ψ k v)) L₁ (ψ k) ∧
      ∀ h : Fin N → ℂ, L₁ h =
        let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
        let p₀ := kroneckerFixedPoint RbarR RbarT α ρ
        let S := kroneckerResolventR RbarR (ρ * p₀.2)
        let St := kroneckerResolventR RbarT (ρ * p₀.1)
        let γ := kroneckerGammaR RbarR RbarT α ρ; let γt := kroneckerGammaT RbarR RbarT α ρ
        let Δ := 1 - ρ ^ 2 * γ * γt; let dR1 := equivRxCorrUpdateCLM arch RR ψ k (ψ k) h
        (2 * α * ρ ^ 2 * γt / Δ) * ((S * RbarR * S ^ 2) * dR1).trace.re +
          (2 * α ^ 2 * ρ ^ 3 * (ρ * γt ^ 2 * ((RbarR * S) ^ 3).trace.re -
            γ * ((RbarT * St) ^ 3).trace.re) / Δ ^ 2) * (S ^ 2 * dR1).trace.re := by
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_kroneckerVariance_of_posSemidef
    (rxUpdate_psd arch hRR hRT φ ψ k) (hasStrictFDerivAt_equivRxCorr_update arch RR ψ k (ψ k))
    (hasStrictFDerivAt_const _ (ψ k)) (by simpa [Function.update_eq_self] using hR_ne) hT_ne hα hρ
  have hΔ_ne := kroneckerDelta_ne_zero arch hRR hRT φ ψ hR_ne hT_ne hα hρ
  have hΔ_ne' := hΔ_ne; rw [mul_right_comm] at hΔ_ne'
  refine ⟨L₁, by simpa only [simVarMI_def] using hL₁, fun h ↦ ?_⟩
  rw [hL₁_eq h]; simp only [Function.update_eq_self, zero_apply, Matrix.trace_zero,
    Complex.zero_re, zero_sub, kroneckerFixedPointFDeriv_apply, mul_zero, sub_zero]
  field_simp [hΔ_ne, hΔ_ne']; ring
/-- **Lemma 2 (repaired, TX)**: Conjugate Wirtinger gradient of `simVarMI` at `φ l`. -/
theorem conjWirtingerGrad_simVarMI_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch RR RT α ρ (Function.update φ l v) ψ) (φ l) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let p₀ := kroneckerFixedPoint RbarR RbarT α ρ
      let S := kroneckerResolventR RbarR (ρ * p₀.2); let St := kroneckerResolventR RbarT (ρ * p₀.1)
      let γ := kroneckerGammaR RbarR RbarT α ρ; let γt := kroneckerGammaT RbarR RbarT α ρ
      let Δ := 1 - ρ ^ 2 * γ * γt
      ((2 * α * ρ ^ 2 * γ / Δ : ℝ) : ℂ) • Matrix.diag ((txSandwich arch φ l
          ((St * RbarT * St ^ 2) * (arch.txMatrix φ)ᴴ * RT))ᴴ) +
        ((2 * α ^ 2 * ρ ^ 3 * (ρ * γ ^ 2 * ((RbarT * St) ^ 3).trace.re -
            γt * ((RbarR * S) ^ 3).trace.re) / Δ ^ 2 : ℝ) : ℂ) •
          Matrix.diag ((txSandwich arch φ l (St ^ 2 * (arch.txMatrix φ)ᴴ * RT))ᴴ) := by
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_simVarMI_tx arch hRR hRT φ ψ l hR_ne hT_ne hα hρ
  dsimp only
  exact conjWirtingerGrad_eq_of_hasFDerivAt_equivTxCorr arch hRT.isHermitian
    (tx_St_mul_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ)
    (tx_St_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ) φ l _ _
    (hasStrictFDerivAt_equivTxCorr_update arch RT φ l (φ l)).hasFDerivAt hL₁.hasFDerivAt hL₁_eq
/-- **Lemma 2 (repaired, RX)**: Conjugate Wirtinger gradient of `simVarMI` at `ψ k`. -/
theorem conjWirtingerGrad_simVarMI_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad (fun v ↦ simVarMI arch RR RT α ρ φ (Function.update ψ k v)) (ψ k) =
      let RbarR := equivRxCorr RR (arch.rxMatrix ψ); let RbarT := equivTxCorr RT (arch.txMatrix φ)
      let p₀ := kroneckerFixedPoint RbarR RbarT α ρ
      let S := kroneckerResolventR RbarR (ρ * p₀.2); let St := kroneckerResolventR RbarT (ρ * p₀.1)
      let γ := kroneckerGammaR RbarR RbarT α ρ; let γt := kroneckerGammaT RbarR RbarT α ρ
      let Δ := 1 - ρ ^ 2 * γ * γt
      ((2 * α * ρ ^ 2 * γt / Δ : ℝ) : ℂ) •
          Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * (S * RbarR * S ^ 2)))ᴴ) +
        ((2 * α ^ 2 * ρ ^ 3 * (ρ * γt ^ 2 * ((RbarR * S) ^ 3).trace.re -
            γ * ((RbarT * St) ^ 3).trace.re) / Δ ^ 2 : ℝ) : ℂ) •
          Matrix.diag ((rxSandwich arch ψ k (RR * (arch.rxMatrix ψ)ᴴ * S ^ 2))ᴴ) := by
  obtain ⟨L₁, hL₁, hL₁_eq⟩ := hasStrictFDerivAt_simVarMI_rx arch hRR hRT φ ψ k hR_ne hT_ne hα hρ
  dsimp only
  exact conjWirtingerGrad_eq_of_hasFDerivAt_equivRxCorr arch hRR.isHermitian
    (rx_S_mul_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ)
    (rx_S_sq_herm arch hRR hRT φ ψ hR_ne hT_ne hα hρ) ψ k _ _
    (hasStrictFDerivAt_equivRxCorr_update arch RR ψ k (ψ k)).hasFDerivAt hL₁.hasFDerivAt hL₁_eq

end CoordinateGradients

end Lemma2Repaired

/-! ### 4. Proposition 3 Repaired: Outage Z-Score and Objective Gradients -/

section Proposition3Repaired

variable {Nr Nt M N L K : ℕ} (arch : SIMArchitecture Nr Nt M N L K)
  {RR : Matrix (Fin N) (Fin N) ℂ} {RT : Matrix (Fin M) (Fin M) ℂ} {α ρ : ℝ}

private lemma simVarMI_pos_of (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    0 < simVarMI arch RR RT α ρ φ ψ := by
  rw [simVarMI_def]; exact kroneckerVariance_pos (posSemidef_equivRxCorr hRR _) hR_ne
    (posSemidef_equivTxCorr hRT _) hT_ne hα hρ

private lemma differentiableAt_zScore_of_parts {d : ℕ} {R : ℝ} {C V : (Fin d → ℂ) → ℝ}
    {z : Fin d → ℂ} (hC : DifferentiableAt ℝ C z) (hV : DifferentiableAt ℝ V z)
    (hV_pos : 0 < V z) : DifferentiableAt ℝ (fun v ↦ (R - C v) / Real.sqrt (V v)) z := by
  have hNum : DifferentiableAt ℝ (fun v ↦ R - C v) z := hC.const_sub R
  have hS : DifferentiableAt ℝ (fun v ↦ Real.sqrt (V v)) z :=
    ((Real.hasDerivAt_sqrt hV_pos.ne').comp_hasFDerivAt z hV.hasFDerivAt).differentiableAt
  have hInv : DifferentiableAt ℝ (fun v ↦ (Real.sqrt (V v))⁻¹) z :=
    hS.inv (Real.sqrt_pos.mpr hV_pos).ne'
  exact (hNum.hasFDerivAt.fun_mul hInv.hasFDerivAt).differentiableAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ div_eq_mul_inv (R - C v) (Real.sqrt (V v)))

private lemma conjWirtingerGrad_zScore_of_parts {d : ℕ} {R : ℝ} {C V : (Fin d → ℂ) → ℝ}
    {z : Fin d → ℂ} (hC : DifferentiableAt ℝ C z) (hV : DifferentiableAt ℝ V z)
    (hV_pos : 0 < V z) :
    Matrix.conjWirtingerGrad (fun v ↦ (R - C v) / Real.sqrt (V v)) z =
      (((V z ^ (3 / 2 : ℝ))⁻¹ : ℝ) : ℂ) •
        (-(V z : ℂ) • Matrix.conjWirtingerGrad C z -
          ((1 / 2 : ℝ) * (R - C z) : ℂ) • Matrix.conjWirtingerGrad V z) := by
  have hNumDiff : DifferentiableAt ℝ (fun v ↦ R - C v) z := hC.const_sub R
  have hS : DifferentiableAt ℝ (fun v ↦ Real.sqrt (V v)) z :=
    ((Real.hasDerivAt_sqrt hV_pos.ne').comp_hasFDerivAt z hV.hasFDerivAt).differentiableAt
  have hDiv := Matrix.conjWirtingerGrad_div hNumDiff hS (Real.sqrt_pos.mpr hV_pos).ne'
  have hNum : Matrix.conjWirtingerGrad (fun v ↦ R - C v) z = -Matrix.conjWirtingerGrad C z := by
    rw [Matrix.conjWirtingerGrad_sub (differentiableAt_const R) hC,
      Matrix.conjWirtingerGrad_const, zero_sub]
  rw [hDiv, hNum, conjWirtingerGrad_comp_real (Real.hasDerivAt_sqrt hV_pos.ne') hV]
  set s₀ := Real.sqrt (V z)
  have hs₀_neC : (s₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hV_pos).ne'
  have hV_eq : V z = s₀ ^ 2 := (Real.sq_sqrt hV_pos.le).symm
  have hrpow : V z ^ (3 / 2 : ℝ) = s₀ ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hV_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    change V z * s₀ = s₀ ^ 3; rw [hV_eq]; ring
  ext m; rw [hrpow, hV_eq]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_inv, Complex.ofReal_sub]
  field_simp [hs₀_neC]

/-- Real Fréchet differentiability of `simMeanMI` with respect to `φ l`. -/
theorem differentiableAt_simMeanMI_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    DifferentiableAt ℝ (fun v ↦ simMeanMI arch RR RT α ρ (Function.update φ l v) ψ) (φ l) :=
  (hasStrictFDerivAt_simMeanMI_tx arch hRR hRT φ ψ l hR_ne hT_ne hα
    hρ).choose_spec.1.differentiableAt
/-- Real Fréchet differentiability of `simMeanMI` with respect to `ψ k`. -/
theorem differentiableAt_simMeanMI_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    DifferentiableAt ℝ (fun v ↦ simMeanMI arch RR RT α ρ φ (Function.update ψ k v)) (ψ k) :=
  (hasStrictFDerivAt_simMeanMI_rx arch hRR hRT φ ψ k hR_ne hT_ne hα
    hρ).choose_spec.1.differentiableAt
/-- Real Fréchet differentiability of `simVarMI` with respect to `φ l`. -/
theorem differentiableAt_simVarMI_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    DifferentiableAt ℝ (fun v ↦ simVarMI arch RR RT α ρ (Function.update φ l v) ψ) (φ l) :=
  (hasStrictFDerivAt_simVarMI_tx arch hRR hRT φ ψ l hR_ne hT_ne hα
    hρ).choose_spec.1.differentiableAt
/-- Real Fréchet differentiability of `simVarMI` with respect to `ψ k`. -/
theorem differentiableAt_simVarMI_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    DifferentiableAt ℝ (fun v ↦ simVarMI arch RR RT α ρ φ (Function.update ψ k v)) (ψ k) :=
  (hasStrictFDerivAt_simVarMI_rx arch hRR hRT φ ψ k hR_ne hT_ne hα
    hρ).choose_spec.1.differentiableAt
/-- Real Fréchet differentiability of `outageZScore` with respect to `φ l`. -/
theorem differentiableAt_outageZScore_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef) (R : ℝ)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    DifferentiableAt ℝ
      (fun v ↦ outageZScore arch RR RT α ρ R (Function.update φ l v) ψ) (φ l) := by
  simp_rw [outageZScore_def]; exact differentiableAt_zScore_of_parts
    (differentiableAt_simMeanMI_tx arch hRR hRT φ ψ l hR_ne hT_ne hα hρ)
    (differentiableAt_simVarMI_tx arch hRR hRT φ ψ l hR_ne hT_ne hα hρ)
    (by simpa [Function.update_eq_self] using simVarMI_pos_of arch hRR hRT φ ψ hR_ne hT_ne hα hρ)
/-- Real Fréchet differentiability of `outageZScore` with respect to `ψ k`. -/
theorem differentiableAt_outageZScore_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef) (R : ℝ)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    DifferentiableAt ℝ
      (fun v ↦ outageZScore arch RR RT α ρ R φ (Function.update ψ k v)) (ψ k) := by
  simp_rw [outageZScore_def]; exact differentiableAt_zScore_of_parts
    (differentiableAt_simMeanMI_rx arch hRR hRT φ ψ k hR_ne hT_ne hα hρ)
    (differentiableAt_simVarMI_rx arch hRR hRT φ ψ k hR_ne hT_ne hα hρ)
    (by simpa [Function.update_eq_self] using simVarMI_pos_of arch hRR hRT φ ψ hR_ne hT_ne hα hρ)
/-- Real Fréchet differentiability of `approxOutageObj` with respect to `φ l`. -/
theorem differentiableAt_approxOutageObj_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef) (R : ℝ)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    DifferentiableAt ℝ
      (fun v ↦ approxOutageObj arch RR RT α ρ R (Function.update φ l v) ψ) (φ l) := by
  simp_rw [approxOutageObj_def]
  exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).differentiableAt.comp
    (φ l) (differentiableAt_outageZScore_tx arch hRR hRT R φ ψ l hR_ne hT_ne hα hρ)
/-- Real Fréchet differentiability of `approxOutageObj` with respect to `ψ k`. -/
theorem differentiableAt_approxOutageObj_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef) (R : ℝ)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    DifferentiableAt ℝ
      (fun v ↦ approxOutageObj arch RR RT α ρ R φ (Function.update ψ k v)) (ψ k) := by
  simp_rw [approxOutageObj_def]
  exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).differentiableAt.comp
    (ψ k) (differentiableAt_outageZScore_rx arch hRR hRT R φ ψ k hR_ne hT_ne hα hρ)
/-- **Proposition 3 (repaired, z-score, TX)**: Conjugate Wirtinger gradient of `outageZScore`
w.r.t. `φ l`. -/
theorem conjWirtingerGrad_outageZScore_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef) (R : ℝ)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad
        (fun v ↦ outageZScore arch RR RT α ρ R (Function.update φ l v) ψ) (φ l) =
      (((simVarMI arch RR RT α ρ φ ψ ^ (3 / 2 : ℝ))⁻¹ : ℝ) : ℂ) •
        (-(simVarMI arch RR RT α ρ φ ψ : ℂ) • Matrix.conjWirtingerGrad
            (fun v ↦ simMeanMI arch RR RT α ρ (Function.update φ l v) ψ) (φ l) -
          ((1 / 2 : ℝ) * (R - simMeanMI arch RR RT α ρ φ ψ) : ℂ) • Matrix.conjWirtingerGrad
            (fun v ↦ simVarMI arch RR RT α ρ (Function.update φ l v) ψ) (φ l)) := by
  simp_rw [outageZScore_def]
  simpa only [Function.update_eq_self] using conjWirtingerGrad_zScore_of_parts
    (differentiableAt_simMeanMI_tx arch hRR hRT φ ψ l hR_ne hT_ne hα hρ)
    (differentiableAt_simVarMI_tx arch hRR hRT φ ψ l hR_ne hT_ne hα hρ)
    (by simpa [Function.update_eq_self] using simVarMI_pos_of arch hRR hRT φ ψ hR_ne hT_ne hα hρ)
/-- **Proposition 3 (repaired, z-score, RX)**: Conjugate Wirtinger gradient of `outageZScore`
w.r.t. `ψ k`. -/
theorem conjWirtingerGrad_outageZScore_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef) (R : ℝ)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad
        (fun v ↦ outageZScore arch RR RT α ρ R φ (Function.update ψ k v)) (ψ k) =
      (((simVarMI arch RR RT α ρ φ ψ ^ (3 / 2 : ℝ))⁻¹ : ℝ) : ℂ) •
        (-(simVarMI arch RR RT α ρ φ ψ : ℂ) • Matrix.conjWirtingerGrad
            (fun v ↦ simMeanMI arch RR RT α ρ φ (Function.update ψ k v)) (ψ k) -
          ((1 / 2 : ℝ) * (R - simMeanMI arch RR RT α ρ φ ψ) : ℂ) • Matrix.conjWirtingerGrad
            (fun v ↦ simVarMI arch RR RT α ρ φ (Function.update ψ k v)) (ψ k)) := by
  simp_rw [outageZScore_def]
  simpa only [Function.update_eq_self] using conjWirtingerGrad_zScore_of_parts
    (differentiableAt_simMeanMI_rx arch hRR hRT φ ψ k hR_ne hT_ne hα hρ)
    (differentiableAt_simVarMI_rx arch hRR hRT φ ψ k hR_ne hT_ne hα hρ)
    (by simpa [Function.update_eq_self] using simVarMI_pos_of arch hRR hRT φ ψ hR_ne hT_ne hα hρ)
/-- **Proposition 3 (repaired, chain rule, TX)**: Conjugate Wirtinger gradient of
`approxOutageObj` w.r.t. `φ l`. -/
theorem conjWirtingerGrad_approxOutageObj_tx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef) (R : ℝ)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad
        (fun v ↦ approxOutageObj arch RR RT α ρ R (Function.update φ l v) ψ) (φ l) =
      (gaussianPDFReal 0 1 (outageZScore arch RR RT α ρ R φ ψ) : ℂ) • Matrix.conjWirtingerGrad
        (fun v ↦ outageZScore arch RR RT α ρ R (Function.update φ l v) ψ) (φ l) := by
  simp_rw [approxOutageObj_def]
  simpa only [Function.update_eq_self] using conjWirtingerGrad_comp_real
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _)
    (differentiableAt_outageZScore_tx arch hRR hRT R φ ψ l hR_ne hT_ne hα hρ)
/-- **Proposition 3 (repaired, closed form, TX)**: Expanded conjugate Wirtinger gradient of
`approxOutageObj` in terms of `∇C̄` and `∇V` with respect to `φ l`. -/
theorem conjWirtingerGrad_approxOutageObj_tx_eq (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (R : ℝ) (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (l : Fin L)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad
        (fun v ↦ approxOutageObj arch RR RT α ρ R (Function.update φ l v) ψ) (φ l) =
      ((gaussianPDFReal 0 1 (outageZScore arch RR RT α ρ R φ ψ) *
          (simVarMI arch RR RT α ρ φ ψ ^ (3 / 2 : ℝ))⁻¹ : ℝ) : ℂ) •
        (-(simVarMI arch RR RT α ρ φ ψ : ℂ) • Matrix.conjWirtingerGrad
            (fun v ↦ simMeanMI arch RR RT α ρ (Function.update φ l v) ψ) (φ l) -
          ((1 / 2 : ℝ) * (R - simMeanMI arch RR RT α ρ φ ψ) : ℂ) • Matrix.conjWirtingerGrad
            (fun v ↦ simVarMI arch RR RT α ρ (Function.update φ l v) ψ) (φ l)) := by
  rw [conjWirtingerGrad_approxOutageObj_tx arch hRR hRT R φ ψ l hR_ne hT_ne hα hρ,
    conjWirtingerGrad_outageZScore_tx arch hRR hRT R φ ψ l hR_ne hT_ne hα hρ, smul_smul,
    Complex.ofReal_mul]
/-- **Proposition 3 (repaired, chain rule, RX)**: Conjugate Wirtinger gradient of
`approxOutageObj` w.r.t. `ψ k`. -/
theorem conjWirtingerGrad_approxOutageObj_rx (hRR : RR.PosSemidef) (hRT : RT.PosSemidef) (R : ℝ)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad
        (fun v ↦ approxOutageObj arch RR RT α ρ R φ (Function.update ψ k v)) (ψ k) =
      (gaussianPDFReal 0 1 (outageZScore arch RR RT α ρ R φ ψ) : ℂ) • Matrix.conjWirtingerGrad
        (fun v ↦ outageZScore arch RR RT α ρ R φ (Function.update ψ k v)) (ψ k) := by
  simp_rw [approxOutageObj_def]
  simpa only [Function.update_eq_self] using conjWirtingerGrad_comp_real
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _)
    (differentiableAt_outageZScore_rx arch hRR hRT R φ ψ k hR_ne hT_ne hα hρ)
/-- **Proposition 3 (repaired, closed form, RX)**: Expanded conjugate Wirtinger gradient of
`approxOutageObj` in terms of `∇C̄` and `∇V` with respect to `ψ k`. -/
theorem conjWirtingerGrad_approxOutageObj_rx_eq (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
    (R : ℝ) (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ) (k : Fin K)
    (hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0) (hα : 0 < α) (hρ : 0 < ρ) :
    Matrix.conjWirtingerGrad
        (fun v ↦ approxOutageObj arch RR RT α ρ R φ (Function.update ψ k v)) (ψ k) =
      ((gaussianPDFReal 0 1 (outageZScore arch RR RT α ρ R φ ψ) *
          (simVarMI arch RR RT α ρ φ ψ ^ (3 / 2 : ℝ))⁻¹ : ℝ) : ℂ) •
        (-(simVarMI arch RR RT α ρ φ ψ : ℂ) • Matrix.conjWirtingerGrad
            (fun v ↦ simMeanMI arch RR RT α ρ φ (Function.update ψ k v)) (ψ k) -
          ((1 / 2 : ℝ) * (R - simMeanMI arch RR RT α ρ φ ψ) : ℂ) • Matrix.conjWirtingerGrad
            (fun v ↦ simVarMI arch RR RT α ρ φ (Function.update ψ k v)) (ψ k)) := by
  rw [conjWirtingerGrad_approxOutageObj_rx arch hRR hRT R φ ψ k hR_ne hT_ne hα hρ,
    conjWirtingerGrad_outageZScore_rx arch hRR hRT R φ ψ k hR_ne hT_ne hα hρ, smul_smul,
    Complex.ofReal_mul]

end Proposition3Repaired

/-! ### 5. Joint Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity witness on a `1 × 1` dual-SIM system with `M = 2` meta-atoms and
non-diagonal correlation `RT = !![2, 1; 1, 2]`: all standing hypotheses hold jointly, all
gradient formulas apply, and the outage objective conjugate Wirtinger gradient is nonzero. -/
theorem sim_gradients_joint_witness :
    let arch : SIMArchitecture 1 1 2 1 1 1 := ⟨!![1; 1], fun _ ↦ 1, 1, fun _ ↦ 1⟩
    let RR : Matrix (Fin 1) (Fin 1) ℂ := 1
    let RT : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]
    let φ : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, Complex.I]
    let ψ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let R : ℝ := simMeanMI arch RR RT (1 / 2) 1 φ ψ
    RR.PosSemidef ∧ RT.PosSemidef ∧
    equivRxCorr RR (arch.rxMatrix ψ) ≠ 0 ∧ equivTxCorr RT (arch.txMatrix φ) ≠ 0 ∧
    IsFeasibleSIMPhases φ ψ ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 1 ∧
    DifferentiableAt ℝ (fun v ↦ simMeanMI arch RR RT (1 / 2) 1 (Function.update φ 0 v) ψ)
      (φ 0) ∧
    DifferentiableAt ℝ (fun v ↦ simVarMI arch RR RT (1 / 2) 1 (Function.update φ 0 v) ψ)
      (φ 0) ∧
    DifferentiableAt ℝ (fun v ↦ outageZScore arch RR RT (1 / 2) 1 R (Function.update φ 0 v) ψ)
      (φ 0) ∧
    DifferentiableAt ℝ (fun v ↦ approxOutageObj arch RR RT (1 / 2) 1 R (Function.update φ 0 v) ψ)
      (φ 0) ∧
    Matrix.conjWirtingerGrad
        (fun v ↦ simMeanMI arch RR RT (1 / 2) 1 (Function.update φ 0 v) ψ) (φ 0) ≠ 0 ∧
    Matrix.conjWirtingerGrad
        (fun v ↦ approxOutageObj arch RR RT (1 / 2) 1 R (Function.update φ 0 v) ψ) (φ 0) ≠ 0 := by
  dsimp only
  let arch : SIMArchitecture 1 1 2 1 1 1 := ⟨!![1; 1], fun _ ↦ 1, 1, fun _ ↦ 1⟩
  let RR : Matrix (Fin 1) (Fin 1) ℂ := 1; let RT : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]
  let φ : Fin 1 → Fin 2 → ℂ := fun _ ↦ ![1, Complex.I]; let ψ : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
  let R : ℝ := simMeanMI arch RR RT (1 / 2) 1 φ ψ
  have hRR : RR.PosSemidef := Matrix.PosSemidef.one
  have hRT : RT.PosSemidef := by
    let u : Matrix (Fin 2) (Fin 1) ℂ := !![1; 1]
    have hEq : RT = 1 + u * uᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [RT, u, Matrix.vecMul, dotProduct] <;> norm_num
    rw [hEq]; exact Matrix.PosSemidef.one.add (Matrix.posSemidef_self_mul_conjTranspose u)
  have hRx_eq : arch.rxMatrix ψ = 1 := by
    rw [SIMArchitecture.rxMatrix_def, rxSIMMatrix_one_layer, show ψ 0 = 1 from rfl,
      layerPhaseMatrix_one, Matrix.mul_one]
  have hR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; simp [equivRxCorr_def, hRx_eq, RR] at h00
  have hTx_eq : arch.txMatrix φ = !![1; Complex.I] := by
    rw [SIMArchitecture.txMatrix_def, txSIMMatrix_one_layer]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, layerPhaseMatrix_apply_same,
        layerPhaseMatrix_apply_ne, arch, φ]
  have hT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    simp only [equivTxCorr_def, hTx_eq, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, map_one, Complex.conj_I, RT, Matrix.zero_apply] at h00
    ring_nf at h00; simp [Complex.I_sq] at h00
  have hFeas : IsFeasibleSIMPhases φ ψ := by
    rw [isFeasibleSIMPhases_iff]
    refine ⟨fun _ ↦ mem_unitModulusSet_iff.mpr fun i ↦ by fin_cases i <;> simp [φ],
      fun _ ↦ mem_unitModulusSet_iff.mpr fun _ ↦ by simp [ψ]⟩
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ : (0 : ℝ) < 1 := zero_lt_one
  have hf_pos := kroneckerFixedPoint_fst_pos (posSemidef_equivRxCorr hRR _) hR_ne
    (posSemidef_equivTxCorr hRT _) hT_ne hα hρ
  set St := kroneckerResolventR (equivTxCorr RT (arch.txMatrix φ))
    (1 * (kroneckerFixedPoint (equivRxCorr RR (arch.rxMatrix ψ))
      (equivTxCorr RT (arch.txMatrix φ)) (1 / 2) 1).1)
  have hSt00_ne : St 0 0 ≠ 0 :=
    (posDef_kroneckerResolventR (posSemidef_equivTxCorr hRT _) (mul_pos hρ hf_pos).le).diag_pos.ne'
  have hSand00 : ((txSandwich arch φ 0 (St * (arch.txMatrix φ)ᴴ * RT))ᴴ) 0 0 =
      star (St 0 0) * (2 + Complex.I) := by
    set Z := St * (arch.txMatrix φ)ᴴ * RT; set e₀ : Fin 2 → ℂ := Pi.single 0 1
    have htr_lhs : (1 * layerPhaseMatrix e₀ * txSandwich arch φ 0 Z).trace =
        txSandwich arch φ 0 Z 0 0 := by rw [trace_mul_layerPhaseMatrix_mul]; simp [e₀]
    have htr_rhs : (1 * layerPhaseMatrix e₀ * (arch.W₁ * Z)).trace = (arch.W₁ * Z) 0 0 := by
      rw [trace_mul_layerPhaseMatrix_mul]; simp [e₀]
    have hcyc : txSandwich arch φ 0 Z 0 0 = (arch.W₁ * Z) 0 0 := by
      rw [← htr_lhs, ← htr_rhs, Matrix.one_mul, txSandwich_def,
        show layerPhaseMatrix e₀ * (txRightFactor arch.W₁ arch.W φ 0 * Z *
          txLeftFactor arch.W φ 0) = (layerPhaseMatrix e₀ * txRightFactor arch.W₁ arch.W φ 0) *
          (Z * txLeftFactor arch.W φ 0) from by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show Z * txLeftFactor arch.W φ 0 *
          (layerPhaseMatrix e₀ * txRightFactor arch.W₁ arch.W φ 0) =
          Z * (txLeftFactor arch.W φ 0 * layerPhaseMatrix e₀ * txRightFactor arch.W₁ arch.W φ 0)
          from by simp only [Matrix.mul_assoc], ← txSIMMatrix_update,
        show Function.update φ 0 e₀ = fun _ ↦ e₀ from by ext l m; fin_cases l; rfl,
        txSIMMatrix_one_layer, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hZ00 : (arch.W₁ * Z) 0 0 = St 0 0 * (2 - Complex.I) := by
      simp only [Z, arch, hTx_eq, RT, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.isValue, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_one, Complex.conj_I]
      ring
    rw [Matrix.conjTranspose_apply, hcyc, hZ00, star_mul', star_sub, Complex.star_def, map_ofNat,
      Complex.conj_I, sub_neg_eq_add]
  have hMean_grad0_ne : Matrix.conjWirtingerGrad
      (fun v ↦ simMeanMI arch RR RT (1 / 2) 1 (Function.update φ 0 v) ψ) (φ 0) 0 ≠ 0 := by
    rw [conjWirtingerGrad_simMeanMI_tx arch hRR hRT φ ψ 0 hR_ne hT_ne hα hρ]; dsimp only
    rw [Pi.smul_apply, smul_eq_mul, Matrix.diag_apply, hSand00, one_mul]
    have h2I_ne : (2 : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; norm_num at hre
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hf_pos.ne')
      (mul_ne_zero (star_ne_zero.mpr hSt00_ne) h2I_ne)
  have hV_pos := simVarMI_pos_of arch hRR hRT φ ψ hR_ne hT_ne hα hρ
  have hObj_grad_ne : Matrix.conjWirtingerGrad
      (fun v ↦ approxOutageObj arch RR RT (1 / 2) 1 R (Function.update φ 0 v) ψ) (φ 0) ≠ 0 := by
    rw [conjWirtingerGrad_approxOutageObj_tx_eq arch hRR hRT R φ ψ 0 hR_ne hT_ne hα hρ]
    have hZ0 : outageZScore arch RR RT (1 / 2) 1 R φ ψ = 0 := by simp [outageZScore_def, R]
    have hR0C : (R : ℂ) - (simMeanMI arch RR RT (1 / 2) 1 φ ψ : ℂ) = 0 := by
      rw [← Complex.ofReal_sub, sub_self, Complex.ofReal_zero]
    rw [hZ0, hR0C, mul_zero, zero_smul, sub_zero, smul_smul]
    intro h0; have h00 := congrFun h0 0
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h00
    have hc_ne : ((gaussianPDFReal 0 1 0 *
        (simVarMI arch RR RT (1 / 2) 1 φ ψ ^ (3 / 2 : ℝ))⁻¹ : ℝ) : ℂ) *
        -(simVarMI arch RR RT (1 / 2) 1 φ ψ : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos (gaussianPDFReal_pos 0 1 0 one_ne_zero)
        (inv_pos.mpr (Real.rpow_pos_of_pos hV_pos _))).ne')
        (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hV_pos.ne'))
    exact hMean_grad0_ne ((mul_eq_zero.mp h00).resolve_left hc_ne)
  exact ⟨hRR, hRT, hR_ne, hT_ne, hFeas, hα, hρ,
    differentiableAt_simMeanMI_tx arch hRR hRT φ ψ 0 hR_ne hT_ne hα hρ,
    differentiableAt_simVarMI_tx arch hRR hRT φ ψ 0 hR_ne hT_ne hα hρ,
    differentiableAt_outageZScore_tx arch hRR hRT R φ ψ 0 hR_ne hT_ne hα hρ,
    differentiableAt_approxOutageObj_tx arch hRR hRT R φ ψ 0 hR_ne hT_ne hα hρ,
    fun h0 ↦ hMean_grad0_ne (congrFun h0 0), hObj_grad_ne⟩

end NonVacuity

end Papers.arxiv_2510_20307
