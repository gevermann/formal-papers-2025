module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne, "Rationally-extended
   radial harmonic oscillator in a position-dependent mass background", arXiv:2512.16510 (v1),
   https://arxiv.org/abs/2512.16510. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16510.PdmExtensions

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Papers.arxiv_2512_16510.DeformedSusy

/-!
# Deformed Supersymmetry and Shape Invariance of Extended PDM Oscillators (Section 3.3)

Formalizes the deformed supersymmetric quantum mechanics (SUSYQM) of the rationally-extended
position-dependent mass (PDM) radial harmonic oscillator from Section 3.3 of Christiane Quesne's
*Rationally-extended radial harmonic oscillator in a position-dependent mass background*
(`arXiv:2512.16510v1`):

* Seed superpotentials `pdmExtSeedSuperpotential` (Eqs. (3.29)–(3.30)) and deformed Riccati
  factorizations `pdmExtSeed_riccati_minus` and `pdmExtSeed_riccati_plus` (Eq. (3.31)).
* Contiguous Jacobi polynomial identities (`jacobiPoly_contiguous_typeI`,
  `jacobiPoly_contiguous_typeII`) yielding the single-term ground-state `X_m`-Jacobi reductions
  `pdmXmJacobiPoly_zero_typeI` and `pdmXmJacobiPoly_zero_typeII`.
* Extended superpotential `pdmExtSuperpotential` (Eqs. (3.33), (3.38)) and deformed shape
  invariance `pdmExtPotential_deformedShapeInvariance` for Type I and Type II extensions
  (Eq. (3.39)).

## Main declarations

* `Papers.arxiv_2512_16510.pdmExtSeedSuperpotential`,
  `Papers.arxiv_2512_16510.pdmExtSeedSuperpotential_eq_log_deriv`,
  `Papers.arxiv_2512_16510.deformedOscillatorOp_pdmSeedWave`,
  `Papers.arxiv_2512_16510.pdmExtSeed_riccati_minus`,
  `Papers.arxiv_2512_16510.pdmExtSeed_riccati_plus`.
* `Papers.arxiv_2512_16510.jacobiPoly_contiguous_typeI`,
  `Papers.arxiv_2512_16510.jacobiPoly_contiguous_typeII`,
  `Papers.arxiv_2512_16510.pdmXmJacobiPoly_zero_typeI`,
  `Papers.arxiv_2512_16510.pdmXmJacobiPoly_zero_typeII`,
  `Papers.arxiv_2512_16510.pdmExtSuperpotential`,
  `Papers.arxiv_2512_16510.pdmExtSuperpotential_eq_log_deriv`,
  `Papers.arxiv_2512_16510.pdmExtPotential_deformedShapeInvariance`.

## Source correspondence

* `RHO-PDM.tex` (`arXiv:2512.16510v1`, Section 3.3):
  - Eqs. (3.29)–(3.31) (`pdmExtSeedSuperpotential`, `pdmExtSeedSuperpotential_eq_log_deriv`,
    `pdmExtSeed_riccati_minus`, `pdmExtSeed_riccati_plus`).
  - Eqs. (3.33)–(3.39) (`jacobiPoly_contiguous_typeI`, `jacobiPoly_contiguous_typeII`,
    `pdmXmJacobiPoly_zero_typeI`, `pdmXmJacobiPoly_zero_typeII`, `pdmExtSuperpotential`,
    `pdmExtSuperpotential_eq_log_deriv`, `pdmExtPotential_deformedShapeInvariance`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2512_16510

/-! ### 1. Seed Superpotentials and Deformed Riccati Equations (Section 3.3, Eqs. (3.29)–(3.31)) -/

/-- Seed deformed superpotential `W_α^{(m)}(r; L', ω')` connecting `V(r; L', ω')` and
`V_{ext}^{(m)}(r; L, ω) + γ` (Eq. (3.30)). -/
def pdmExtSeedSuperpotential (tp : ExtensionType) (m : ℕ) (α L ω r : ℝ) : ℝ :=
  let p := pdmDenomPoly tp m α L ω
  let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
  let logDeriv := deriv (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r / p.eval t
  match tp with
  | .typeI => -(L / r) - α * r * (1 / 2 + ptDelta α ω / (2 * α)) - deformingFn α r * logDeriv
  | .typeII => (L + 1) / r - α * r * (1 / 2 - ptDelta α ω / (2 * α)) - deformingFn α r * logDeriv
  | .typeIII => (L + 1) / r - α * r * (1 / 2 + ptDelta α ω / (2 * α)) - deformingFn α r * logDeriv

/-- Definitional formula for `pdmExtSeedSuperpotential`. -/
theorem pdmExtSeedSuperpotential_def (tp : ExtensionType) (m : ℕ) (α L ω r : ℝ) :
    pdmExtSeedSuperpotential tp m α L ω r =
      let p := pdmDenomPoly tp m α L ω
      let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
      let logDeriv := deriv (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r / p.eval t
      match tp with
      | .typeI => -(L / r) - α * r * (1 / 2 + ptDelta α ω / (2 * α)) - deformingFn α r * logDeriv
      | .typeII =>
          (L + 1) / r - α * r * (1 / 2 - ptDelta α ω / (2 * α)) - deformingFn α r * logDeriv
      | .typeIII =>
          (L + 1) / r - α * r * (1 / 2 + ptDelta α ω / (2 * α)) - deformingFn α r * logDeriv := rfl

private lemma ptDelta_pdmPartnerOmega (tp : ExtensionType) {α ω : ℝ} (hα : 0 < α)
    (hreg : tp = .typeII → α < |ω| / (2 * Real.sqrt 2)) :
    ptDelta α (pdmPartnerOmega tp α ω) =
      match tp with
      | .typeI | .typeIII => ptDelta α ω + 2 * α
      | .typeII => ptDelta α ω - 2 * α := by
  have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have hDsq := ptDelta_sq α ω
  cases tp with
  | typeI | typeIII =>
    rw [ptDelta_def, pdmPartnerOmega_def]
    have hsq : Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω) ^ 2 =
        ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω := Real.sq_sqrt (by positivity)
    have hsum : Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω) ^ 2 + α ^ 2 =
        (ptDelta α ω + 2 * α) ^ 2 := by nlinarith [hsq, hDsq]
    rw [hsum, Real.sqrt_sq (by positivity)]
  | typeII =>
    have h1 : α * (2 * Real.sqrt 2) < |ω| := (lt_div_iff₀ (by positivity)).mp (hreg rfl)
    have h2 : 8 * α ^ 2 < ω ^ 2 := by
      have hsq1 : (α * (2 * Real.sqrt 2)) ^ 2 < |ω| ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_abs]; exact h1)
      have h2sq : (2 * Real.sqrt 2) ^ 2 = 8 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [mul_pow, h2sq, sq_abs] at hsq1; linarith
    have hnonneg : 0 ≤ ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω := by
      have hsq_lt : (4 * α * ptDelta α ω) ^ 2 < (ω ^ 2 + 4 * α ^ 2) ^ 2 := by
        nlinarith [hDsq, sq_pos_of_ne_zero (show ω ≠ 0 by intro h; rw [h] at h2; nlinarith)]
      nlinarith
    have hD_gt : 2 * α < ptDelta α ω := by nlinarith [hDsq]
    rw [ptDelta_def, pdmPartnerOmega_def]
    have hsq : Real.sqrt (ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω) ^ 2 =
        ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω := Real.sq_sqrt hnonneg
    have hsum : Real.sqrt (ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω) ^ 2 + α ^ 2 =
        (ptDelta α ω - 2 * α) ^ 2 := by nlinarith [hsq, hDsq]
    rw [hsum, Real.sqrt_sq (by linarith)]

private lemma hasDerivAt_deformingFn_susy (α r : ℝ) :
    HasDerivAt (deformingFn α) (2 * α * r) r := by
  have hfn_eq : deformingFn α = fun s ↦ 1 + α * s ^ 2 := rfl
  rw [hfn_eq]
  exact (((hasDerivAt_pow 2 r).const_mul α).const_add (1 : ℝ)).congr_deriv (by ring)

private lemma hasDerivAt_poly_eval_susy (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t ↦ p.eval t) (p.derivative.eval x) x :=
  p.hasDerivAt x

private lemma hasDerivAt_pct_poly (p : ℝ[X]) {α r : ℝ} (hα : 0 < α) :
    HasDerivAt (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)))
      (p.derivative.eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) *
        (-4 * α * r / deformingFn α r ^ 2)) r := by
  have hf : deformingFn α r ≠ 0 := (deformingFn_pos hα r).ne'
  have ht : HasDerivAt (fun s : ℝ ↦ (1 - α * s ^ 2) / (1 + α * s ^ 2))
      (-4 * α * r / deformingFn α r ^ 2) r := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 1 - α * s ^ 2) (-2 * α * r) r :=
      (((hasDerivAt_pow 2 r).const_mul α).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + α * s ^ 2) (2 * α * r) r :=
      (((hasDerivAt_pow 2 r).const_mul α).const_add (1 : ℝ)).congr_deriv (by ring)
    refine (hnum.div hden (by simpa [deformingFn_def] using hf)).congr_deriv ?_
    rw [deformingFn_def]; field_simp [hf]; ring
  exact (hasDerivAt_poly_eval_susy p ((1 - α * r ^ 2) / (1 + α * r ^ 2))).comp r ht

private lemma deriv_log_rpow_rpow_poly (p : ℝ[X]) (a b : ℝ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hp : p.eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0) :
    let ψ := fun s ↦ s ^ a * deformingFn α s ^ b * p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))
    deriv ψ r / ψ r =
      a / r + b * (2 * α * r / deformingFn α r) +
        deriv (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r /
          p.eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) := by
  intro ψ
  have hf : deformingFn α r ≠ 0 := (deformingFn_pos hα r).ne'
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ a) (a * r ^ (a - 1)) r :=
    ((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).congr_deriv (by simp)
  have hd2 : HasDerivAt (fun s ↦ deformingFn α s ^ b)
      (b * deformingFn α r ^ (b - 1) * (2 * α * r)) r :=
    ((hasDerivAt_deformingFn_susy α r).rpow_const (Or.inl hf)).congr_deriv (by ring)
  have hd3 := hasDerivAt_pct_poly p (r := r) hα
  have hd_all : HasDerivAt ψ
      ((a * r ^ (a - 1) * deformingFn α r ^ b +
          r ^ a * (b * deformingFn α r ^ (b - 1) * (2 * α * r))) *
        p.eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) +
        r ^ a * deformingFn α r ^ b *
          (p.derivative.eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) *
            (-4 * α * r / deformingFn α r ^ 2))) r :=
    (hd1.mul hd2).mul hd3
  have hψ_ne : ψ r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hr a).ne'
      (Real.rpow_pos_of_pos (deformingFn_pos hα r) b).ne') hp
  rw [hd_all.deriv, hd3.deriv]
  dsimp only [ψ]
  rw [Real.rpow_sub hr, Real.rpow_sub (deformingFn_pos hα r), Real.rpow_one, Real.rpow_one]
  set P := p.eval ((1 - α * r ^ 2) / (1 + α * r ^ 2))
  set dP := p.derivative.eval ((1 - α * r ^ 2) / (1 + α * r ^ 2))
  have hp' : P ≠ 0 := hp
  have hra : r ^ a ≠ 0 := (Real.rpow_pos_of_pos hr a).ne'
  have hfb : deformingFn α r ^ b ≠ 0 := (Real.rpow_pos_of_pos (deformingFn_pos hα r) b).ne'
  field_simp [hr.ne', hf, hp', hra, hfb]

/-- **Logarithmic-derivative representation of the seed superpotential** (Eqs. (3.29)–(3.30)):
`W_α^{(m)}(r; L', ω') = -f (d/dr) log χ_m(r; L', ω') - (1/2) f'`. -/
theorem pdmExtSeedSuperpotential_eq_log_deriv (tp : ExtensionType) (m : ℕ) {α r ω : ℝ}
    (hα : 0 < α) (hr : 0 < r) (L : ℝ)
    (hp : (pdmDenomPoly tp m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0)
    (hreg : tp = .typeII → α < |ω| / (2 * Real.sqrt 2)) :
    pdmExtSeedSuperpotential tp m α L ω r =
      -deformingFn α r *
        (deriv (pdmSeedWave tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω)) r /
          pdmSeedWave tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) r) -
        (1 / 2 : ℝ) * deriv (deformingFn α) r := by
  have hD' := ptDelta_pdmPartnerOmega tp hα hreg
  have hdf : deriv (deformingFn α) r = 2 * α * r := (hasDerivAt_deformingFn_susy α r).deriv
  have hf : deformingFn α r ≠ 0 := (deformingFn_pos hα r).ne'
  cases tp with
  | typeI =>
    have hpoly : Polynomial.jacobiPoly ℝ (pdmPartnerL .typeI L + 1 / 2)
        (-ptDelta α (pdmPartnerOmega .typeI α ω) / (2 * α)) m = pdmDenomPoly .typeI m α L ω := by
      rw [pdmPartnerL_def, hD', pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def]
      dsimp only
      refine congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) ?_
      field_simp [hα.ne']; ring
    have hfn : pdmSeedWave .typeI m α (pdmPartnerL .typeI L) (pdmPartnerOmega .typeI α ω) =
        fun s ↦ s ^ (pdmPartnerL .typeI L + 1) *
          deformingFn α s ^ (-(1 / 2 : ℝ) *
            (pdmPartnerL .typeI L + 5 / 2 - ptDelta α (pdmPartnerOmega .typeI α ω) / (2 * α))) *
          (pdmDenomPoly .typeI m α L ω).eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)) := by
      ext s; rw [pdmSeedWave_def, hpoly]
    rw [hfn, deriv_log_rpow_rpow_poly (pdmDenomPoly .typeI m α L ω) _ _ hα hr hp, hdf,
      pdmExtSeedSuperpotential_def, pdmPartnerL_def, hD']
    dsimp only
    rw [deformingFn_def]
    field_simp [hα.ne', hr.ne', hf]; ring
  | typeII =>
    have hpoly : Polynomial.jacobiPoly ℝ (-pdmPartnerL .typeII L - 1 / 2)
        (ptDelta α (pdmPartnerOmega .typeII α ω) / (2 * α)) m = pdmDenomPoly .typeII m α L ω := by
      rw [pdmPartnerL_def, hD', pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def]
      dsimp only
      refine congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) ?_
      field_simp [hα.ne']; ring
    have hfn : pdmSeedWave .typeII m α (pdmPartnerL .typeII L) (pdmPartnerOmega .typeII α ω) =
        fun s ↦ s ^ (-pdmPartnerL .typeII L) *
          deformingFn α s ^ (-(1 / 2 : ℝ) *
            (-pdmPartnerL .typeII L + 3 / 2 + ptDelta α (pdmPartnerOmega .typeII α ω) / (2 * α))) *
          (pdmDenomPoly .typeII m α L ω).eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)) := by
      ext s; rw [pdmSeedWave_def, hpoly]
    rw [hfn, deriv_log_rpow_rpow_poly (pdmDenomPoly .typeII m α L ω) _ _ hα hr hp, hdf,
      pdmExtSeedSuperpotential_def, pdmPartnerL_def, hD']
    dsimp only
    rw [deformingFn_def]
    field_simp [hα.ne', hr.ne', hf]; ring
  | typeIII =>
    have hpoly : Polynomial.jacobiPoly ℝ (-pdmPartnerL .typeIII L - 1 / 2)
        (-ptDelta α (pdmPartnerOmega .typeIII α ω) / (2 * α)) m =
        pdmDenomPoly .typeIII m α L ω := by
      rw [pdmPartnerL_def, hD', pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def]
      dsimp only
      refine congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) ?_
      field_simp [hα.ne']; ring
    have hfn : pdmSeedWave .typeIII m α (pdmPartnerL .typeIII L) (pdmPartnerOmega .typeIII α ω) =
        fun s ↦ s ^ (-pdmPartnerL .typeIII L) *
          deformingFn α s ^ (-(1 / 2 : ℝ) *
            (-pdmPartnerL .typeIII L + 3 / 2 -
              ptDelta α (pdmPartnerOmega .typeIII α ω) / (2 * α))) *
          (pdmDenomPoly .typeIII m α L ω).eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)) := by
      ext s; rw [pdmSeedWave_def, hpoly]
    rw [hfn, deriv_log_rpow_rpow_poly (pdmDenomPoly .typeIII m α L ω) _ _ hα hr hp, hdf,
      pdmExtSeedSuperpotential_def, pdmPartnerL_def, hD']
    dsimp only
    rw [deformingFn_def]
    field_simp [hα.ne', hr.ne', hf]; ring

/-- **Deformed eigenvalue equation for virtual-state seed wavefunctions** (Eq. (3.13)):
`[π_r^2 + V(r; L', ω')] χ_m(r; L', ω') = ℰ_m(L', ω') χ_m(r; L', ω')`. -/
theorem deformedOscillatorOp_pdmSeedWave (tp : ExtensionType) (m : ℕ) {α r ω : ℝ}
    (hα : 0 < α) (hr : 0 < r) (L : ℝ)
    (hreg : tp = .typeII → α < |ω| / (2 * Real.sqrt 2)) :
    deformedOscillatorOp α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω)
        (pdmSeedWave tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω)) r =
      pdmSeedEnergy tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) *
        pdmSeedWave tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) r := by
  have hD' := ptDelta_pdmPartnerOmega tp hα hreg
  have hu := pctCoord_mem_Ioo hα hr
  have hAB : ptParamA (pdmPartnerL tp L) = ptPartnerA tp (ptParamA L) ∧
      ptParamB α (pdmPartnerOmega tp α ω) = ptPartnerB tp (ptParamB α ω) := by
    refine ⟨by cases tp with
      | typeI => simp only [pdmPartnerL_def, ptParamA_def, ptPartnerA_def]; ring
      | typeII | typeIII => simp only [pdmPartnerL_def, ptParamA_def, ptPartnerA_def], ?_⟩
    cases tp with
    | typeI =>
      have hD1 := ptDelta_pdmPartnerOmega .typeI (ω := ω) hα (fun h ↦ by cases h)
      dsimp only at hD1; rw [ptParamB_def, hD1]; simp only [ptParamB_def, ptPartnerB_def]
      rw [add_div, mul_div_cancel_right₀ _ hα.ne']; ring
    | typeII =>
      have hD2 := ptDelta_pdmPartnerOmega .typeII (ω := ω) hα hreg
      dsimp only at hD2; rw [ptParamB_def, hD2]; simp only [ptParamB_def, ptPartnerB_def]
      rw [sub_div, mul_div_cancel_right₀ _ hα.ne']; ring
    | typeIII =>
      have hD3 := ptDelta_pdmPartnerOmega .typeIII (ω := ω) hα (fun h ↦ by cases h)
      dsimp only at hD3; rw [ptParamB_def, hD3]; simp only [ptParamB_def, ptPartnerB_def]
      rw [add_div, mul_div_cancel_right₀ _ hα.ne']; ring
  let κ : ℝ := match tp with
    | .typeI => Real.sqrt α ^ L
    | .typeII | .typeIII => Real.sqrt α ^ (-1 - L)
  have hκ : κ ≠ 0 := by
    cases tp <;> exact (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hα) _).ne'
  have hwave_eq : ∀ s > 0,
      pdmSeedWave tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) s =
        κ⁻¹ * (Real.sqrt (deformingFn α s))⁻¹ *
          ptSeedWave tp m (ptPartnerA tp (ptParamA L)) (ptPartnerB tp (ptParamB α ω))
            (pctCoord α s) := fun s hs ↦ by
    have hsin : Real.sin (pctCoord α s) = Real.sqrt α * s / Real.sqrt (deformingFn α s) :=
      (sin_cos_pctCoord hα s).1
    have hcos : Real.cos (pctCoord α s) = 1 / Real.sqrt (deformingFn α s) :=
      (sin_cos_pctCoord hα s).2
    have hcos2 : Real.cos (2 * pctCoord α s) = (1 - α * s ^ 2) / (1 + α * s ^ 2) :=
      cos_two_mul_pctCoord hα s
    have hsqf_pos : 0 < Real.sqrt (deformingFn α s) := Real.sqrt_pos.mpr (deformingFn_pos hα s)
    have hinv_sqf : (1 : ℝ) / Real.sqrt (deformingFn α s) = (Real.sqrt (deformingFn α s))⁻¹ :=
      one_div _
    have hhalf : (1 : ℝ) * 2⁻¹ = 1 / 2 := by ring
    cases tp with
    | typeI =>
      have hD1 := ptDelta_pdmPartnerOmega .typeI (ω := ω) hα (fun h ↦ by cases h)
      dsimp only [κ] at hD1 ⊢
      simp only [pdmSeedWave_def, ptSeedWave_def, Polynomial.jacobiWave_def,
        Polynomial.jacobiGround_def, hsin, hcos, hcos2, hinv_sqf, ptParamA_def,
        ptParamB_def, pdmPartnerL_def, ptPartnerA_def, ptPartnerB_def, hD1]
      have hpoly : Polynomial.jacobiPoly ℝ (L - 1 + 1 / 2)
          (-(ptDelta α ω + 2 * α) / (2 * α)) m =
          Polynomial.jacobiPoly ℝ (L + 1 - 1 - 1 / 2)
            (1 - 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α) - 1 / 2) m := by
        refine congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) ?_
        field_simp [hα.ne']; ring
      rw [hpoly, Real.div_rpow (mul_nonneg (Real.sqrt_nonneg α) hs.le) hsqf_pos.le,
        Real.mul_rpow (Real.sqrt_nonneg α) hs.le, Real.inv_rpow hsqf_pos.le, div_eq_mul_inv,
        show L - 1 + 1 = L by ring]
      have hpow_f : deformingFn α s ^ (-(1 * 2⁻¹ : ℝ) *
          (L - 1 + 5 / 2 - (ptDelta α ω + 2 * α) / (2 * α))) =
          (Real.sqrt (deformingFn α s))⁻¹ *
            ((Real.sqrt (deformingFn α s) ^ (L + 1 - 1))⁻¹ *
              (Real.sqrt (deformingFn α s) ^
                (1 - 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α)))⁻¹) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (deformingFn_pos hα s).le,
          ← Real.rpow_mul (deformingFn_pos hα s).le,
          ← Real.rpow_neg (deformingFn_pos hα s).le,
          ← Real.rpow_neg (deformingFn_pos hα s).le,
          ← Real.rpow_neg (deformingFn_pos hα s).le,
          ← Real.rpow_add (deformingFn_pos hα s),
          ← Real.rpow_add (deformingFn_pos hα s)]
        congr 1; field_simp [hα.ne']; ring
      have hB_eq : 1 - (1 * 2⁻¹ * (1 + ptDelta α ω / α) + 1) =
          1 - 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α) := by
        rw [add_div, mul_div_cancel_right₀ _ hα.ne']; ring
      have hα_cancel : (Real.sqrt α ^ L)⁻¹ * Real.sqrt α ^ L = 1 :=
        inv_mul_cancel₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hα) L).ne'
      rw [hpow_f, hB_eq, show L + 1 - 1 = L by ring, hhalf]; linear_combination
        (s ^ L * (Real.sqrt (deformingFn α s))⁻¹ * (Real.sqrt (deformingFn α s) ^ L)⁻¹ *
          (Real.sqrt (deformingFn α s) ^
            (1 - 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α)))⁻¹ *
          (Polynomial.jacobiPoly ℝ (L - 1 / 2)
            (1 - 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α) - 1 / 2) m).eval
              ((1 - α * s ^ 2) / (1 + α * s ^ 2))) *
          (-hα_cancel)
    | typeII =>
      have hD2 := ptDelta_pdmPartnerOmega .typeII (ω := ω) hα hreg
      dsimp only [κ] at hD2 ⊢
      simp only [pdmSeedWave_def, ptSeedWave_def, Polynomial.jacobiWave_def,
        Polynomial.jacobiGround_def, hsin, hcos, hcos2, hinv_sqf, ptParamA_def,
        ptParamB_def, pdmPartnerL_def, ptPartnerA_def, ptPartnerB_def, hD2]
      have hpoly : Polynomial.jacobiPoly ℝ (-(L + 1) - 1 / 2)
          ((ptDelta α ω - 2 * α) / (2 * α)) m =
          Polynomial.jacobiPoly ℝ (1 - (L + 1 + 1) - 1 / 2)
            (1 / 2 * (1 + (ptDelta α ω - 2 * α) / α) - 1 / 2) m := by
        refine congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) ?_
        field_simp [hα.ne']; ring
      rw [hpoly, Real.div_rpow (mul_nonneg (Real.sqrt_nonneg α) hs.le) hsqf_pos.le,
        Real.mul_rpow (Real.sqrt_nonneg α) hs.le, Real.inv_rpow hsqf_pos.le, div_eq_mul_inv]
      have hpow_r : Real.sqrt α ^ (1 - (L + 1 + 1)) * s ^ (1 - (L + 1 + 1)) =
          (Real.sqrt α) ^ (-(L + 1)) * s ^ (-(L + 1)) := by
        rw [show 1 - (L + 1 + 1) = -(L + 1) by ring]
      rw [hpow_r]
      have hpow_f : deformingFn α s ^ (-(1 * 2⁻¹ : ℝ) *
          (-(L + 1) + 3 / 2 + (ptDelta α ω - 2 * α) / (2 * α))) =
          (Real.sqrt (deformingFn α s))⁻¹ *
            ((Real.sqrt (deformingFn α s) ^ (1 - (L + 1 + 1)))⁻¹ *
              (Real.sqrt (deformingFn α s) ^
                (1 / 2 * (1 + (ptDelta α ω - 2 * α) / α)))⁻¹) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (deformingFn_pos hα s).le,
          ← Real.rpow_mul (deformingFn_pos hα s).le,
          ← Real.rpow_neg (deformingFn_pos hα s).le,
          ← Real.rpow_neg (deformingFn_pos hα s).le,
          ← Real.rpow_neg (deformingFn_pos hα s).le,
          ← Real.rpow_add (deformingFn_pos hα s),
          ← Real.rpow_add (deformingFn_pos hα s)]
        congr 1; field_simp [hα.ne']; ring
      have hB_eq : 1 * 2⁻¹ * (1 + ptDelta α ω / α) - 1 =
          1 / 2 * (1 + (ptDelta α ω - 2 * α) / α) := by
        rw [sub_div, mul_div_cancel_right₀ _ hα.ne']; ring
      have hα_cancel : (Real.sqrt α ^ (-1 - L))⁻¹ * Real.sqrt α ^ (-(L + 1)) = 1 := by
        rw [show -(L + 1) = -1 - L by ring]
        exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hα) _).ne'
      rw [hpow_f, hB_eq, hhalf]; linear_combination
        (s ^ (-(L + 1)) * (Real.sqrt (deformingFn α s))⁻¹ *
          (Real.sqrt (deformingFn α s) ^ (1 - (L + 1 + 1)))⁻¹ *
          (Real.sqrt (deformingFn α s) ^
            (1 / 2 * (1 + (ptDelta α ω - 2 * α) / α)))⁻¹ *
          (Polynomial.jacobiPoly ℝ (1 - (L + 1 + 1) - 1 / 2)
            (1 / 2 * (1 + (ptDelta α ω - 2 * α) / α) - 1 / 2) m).eval
              ((1 - α * s ^ 2) / (1 + α * s ^ 2))) *
          (-hα_cancel)
    | typeIII =>
      have hD3 := ptDelta_pdmPartnerOmega .typeIII (ω := ω) hα (fun h ↦ by cases h)
      dsimp only [κ] at hD3 ⊢
      simp only [pdmSeedWave_def, ptSeedWave_def, Polynomial.jacobiWave_def,
        Polynomial.jacobiGround_def, hsin, hcos, hcos2, hinv_sqf, ptParamA_def,
        ptParamB_def, pdmPartnerL_def, ptPartnerA_def, ptPartnerB_def, hD3]
      have hpoly : Polynomial.jacobiPoly ℝ (-(L + 1) - 1 / 2)
          (-(ptDelta α ω + 2 * α) / (2 * α)) m =
          Polynomial.jacobiPoly ℝ (1 - (L + 1 + 1) - 1 / 2)
            (1 - 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α) - 1 / 2) m := by
        refine congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) ?_
        field_simp [hα.ne']; ring
      rw [hpoly, Real.div_rpow (mul_nonneg (Real.sqrt_nonneg α) hs.le) hsqf_pos.le,
        Real.mul_rpow (Real.sqrt_nonneg α) hs.le, Real.inv_rpow hsqf_pos.le, div_eq_mul_inv]
      have hpow_r : Real.sqrt α ^ (1 - (L + 1 + 1)) * s ^ (1 - (L + 1 + 1)) =
          (Real.sqrt α) ^ (-(L + 1)) * s ^ (-(L + 1)) := by
        rw [show 1 - (L + 1 + 1) = -(L + 1) by ring]
      rw [hpow_r]
      have hpow_f : deformingFn α s ^ (-(1 * 2⁻¹ : ℝ) *
          (-(L + 1) + 3 / 2 - (ptDelta α ω + 2 * α) / (2 * α))) =
          (Real.sqrt (deformingFn α s))⁻¹ *
            ((Real.sqrt (deformingFn α s) ^ (1 - (L + 1 + 1)))⁻¹ *
              (Real.sqrt (deformingFn α s) ^
                (1 - 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α)))⁻¹) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (deformingFn_pos hα s).le,
          ← Real.rpow_mul (deformingFn_pos hα s).le,
          ← Real.rpow_neg (deformingFn_pos hα s).le,
          ← Real.rpow_neg (deformingFn_pos hα s).le,
          ← Real.rpow_neg (deformingFn_pos hα s).le,
          ← Real.rpow_add (deformingFn_pos hα s),
          ← Real.rpow_add (deformingFn_pos hα s)]
        congr 1; field_simp [hα.ne']; ring
      have hB_eq : 1 - (1 * 2⁻¹ * (1 + ptDelta α ω / α) + 1) =
          1 - 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α) := by
        rw [add_div, mul_div_cancel_right₀ _ hα.ne']; ring
      have hα_cancel : (Real.sqrt α ^ (-1 - L))⁻¹ * Real.sqrt α ^ (-(L + 1)) = 1 := by
        rw [show -(L + 1) = -1 - L by ring]
        exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hα) _).ne'
      rw [hpow_f, hB_eq, hhalf]; linear_combination
        (s ^ (-(L + 1)) * (Real.sqrt (deformingFn α s))⁻¹ *
          (Real.sqrt (deformingFn α s) ^ (1 - (L + 1 + 1)))⁻¹ *
          (Real.sqrt (deformingFn α s) ^
            (1 - 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α)))⁻¹ *
          (Polynomial.jacobiPoly ℝ (1 - (L + 1 + 1) - 1 / 2)
            (1 - 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α) - 1 / 2) m).eval
              ((1 - α * s ^ 2) / (1 + α * s ^ 2))) *
          (-hα_cancel)
  have hpot : radialOscPotential (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) r =
      Real.sqrt α ^ 2 *
        poschlTellerIPotential (ptPartnerA tp (ptParamA L)) (ptPartnerB tp (ptParamB α ω))
          (pctCoord α r) +
        ptEnergyShift α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) := by
    rw [Real.sq_sqrt hα.le,
      radialOscPotential_eq_poschlTellerI hα hr (pdmPartnerL tp L) (pdmPartnerOmega tp α ω),
      hAB.1, hAB.2]
  have heig : pdmSeedEnergy tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) =
      Real.sqrt α ^ 2 *
        ptSeedEnergy tp m (ptPartnerA tp (ptParamA L)) (ptPartnerB tp (ptParamB α ω)) +
        ptEnergyShift α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) := by
    have hDsq' := ptDelta_sq α (pdmPartnerOmega tp α ω)
    rw [Real.sq_sqrt hα.le, ← hAB.1, ← hAB.2]
    cases tp <;>
    · simp only [pdmSeedEnergy_def, ptSeedEnergy_def, ptParamA_def, ptParamB_def,
        ptEnergyShift_def]
      field_simp [hα.ne']; ring_nf; rw [hDsq']; ring
  have hf_cd : ContDiffAt ℝ 2 (deformingFn α) r :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hu_cd : ContDiffAt ℝ 2 (pctCoord α) r :=
    Real.contDiff_arctan.contDiffAt.comp r (contDiffAt_const.mul contDiffAt_id)
  have huderiv : ∀ᶠ s in 𝓝 r, deriv (pctCoord α) s = Real.sqrt α / deformingFn α s := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hd : HasDerivAt (pctCoord α)
        (1 / (1 + (Real.sqrt α * s) ^ 2) * (Real.sqrt α * 1)) s :=
      (Real.hasDerivAt_arctan (Real.sqrt α * s)).comp s
        ((hasDerivAt_id s).const_mul (Real.sqrt α))
    rw [hd.deriv, deformingFn_def, mul_pow, Real.sq_sqrt hα.le]; ring
  have hseed_cd : ContDiffAt ℝ 2
      (ptSeedWave tp m (ptPartnerA tp (ptParamA L)) (ptPartnerB tp (ptParamB α ω)))
      (pctCoord α r) := by
    have hu_sin : pctCoord α r ∈ Set.Ioo 0 Real.pi :=
      ⟨hu.1, lt_trans hu.2 (half_lt_self Real.pi_pos)⟩
    have hu_cos : pctCoord α r ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hs := Real.sin_pos_of_mem_Ioo hu_sin
    have hc := Real.cos_pos_of_mem_Ioo hu_cos
    have hpoly_cd : ∀ p : ℝ[X], ContDiffAt ℝ 2 (fun t ↦ p.eval (Real.cos (2 * t))) (pctCoord α r) :=
      fun p ↦ by
        have heq : (fun t ↦ p.eval t) =
            fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i := by
          ext t; exact Polynomial.eval_eq_sum_range t
        exact ((heq ▸ ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i))).comp
          (pctCoord α r) (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt
    have hjac : ∀ a b : ℝ, ContDiffAt ℝ 2 (Polynomial.jacobiWave a b m) (pctCoord α r) :=
      fun a b ↦ by
      have hfn : Polynomial.jacobiWave a b m = fun t ↦
          (Real.sin t ^ a * Real.cos t ^ b) *
            (Polynomial.jacobiPoly ℝ (a - 1 / 2) (b - 1 / 2) m).eval (Real.cos (2 * t)) := by
        ext t; simp [Polynomial.jacobiWave_def, Polynomial.jacobiGround_def]
      rw [hfn]
      exact ((Real.contDiff_sin.contDiffAt.rpow_const_of_ne hs.ne').mul
        (Real.contDiff_cos.contDiffAt.rpow_const_of_ne hc.ne')).mul (hpoly_cd _)
    cases tp <;> exact hjac _ _
  have hwave_ev : ∀ᶠ s in 𝓝 r,
      pdmSeedWave tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) s =
        κ⁻¹ * (Real.sqrt (deformingFn α s))⁻¹ *
          ptSeedWave tp m (ptPartnerA tp (ptParamA L)) (ptPartnerB tp (ptParamB α ω))
            (pctCoord α s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hwave_eq s hs
  rw [deformedOscillatorOp_def, deformedKineticOp_def,
    pct_deformedOscillator_iff_schrodingerOp hf_cd hu_cd hseed_cd (deformingFn_pos hα r)
      (Real.sqrt_pos.mpr hα).ne' hκ huderiv hwave_ev hpot heig]
  exact schrodingerOp_ptSeedWave tp m _ _ hu

/-- **First deformed Riccati factorization of the seed superpotential** (Eq. (3.31a)):
`[W_α^{(m)}(r; L', ω')]^2 - f W_α^{(m)'}(r; L', ω') + ℰ_m(L', ω') = V(r; L', ω')`. -/
theorem pdmExtSeed_riccati_minus (tp : ExtensionType) (m : ℕ) {α r ω : ℝ}
    (hα : 0 < α) (hr : 0 < r) (L : ℝ)
    (hp : (pdmDenomPoly tp m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0)
    (hreg : tp = .typeII → α < |ω| / (2 * Real.sqrt 2)) :
    pdmExtSeedSuperpotential tp m α L ω r ^ 2 -
      deformingFn α r * deriv (pdmExtSeedSuperpotential tp m α L ω) r +
      pdmSeedEnergy tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) =
        radialOscPotential (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) r := by
  have hD' := ptDelta_pdmPartnerOmega tp hα hreg
  have hf : deformingFn α r ≠ 0 := (deformingFn_pos hα r).ne'
  set ψ := pdmSeedWave tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω)
  have hψ_eq_ev : (fun s ↦ pdmExtSeedSuperpotential tp m α L ω s) =ᶠ[𝓝 r]
      fun s ↦ -deformingFn α s * (deriv ψ s / ψ s) - (1 / 2 : ℝ) * deriv (deformingFn α) s := by
    have hcont_p : ContinuousAt
        (fun s ↦ (pdmDenomPoly tp m α L ω).eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r :=
      (hasDerivAt_pct_poly (pdmDenomPoly tp m α L ω) hα).continuousAt
    filter_upwards [Ioi_mem_nhds hr, hcont_p.eventually_ne hp] with s hs hps
    exact pdmExtSeedSuperpotential_eq_log_deriv tp m hα hs L hps hreg
  have hψ_cd : ContDiffAt ℝ 3 ψ r := by
    have hpoly_cd : ∀ p : ℝ[X],
        ContDiffAt ℝ 3 (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r := fun p ↦ by
      have heq : (fun s ↦ p.eval s) =
          fun s ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * s ^ i := by
        ext s; exact Polynomial.eval_eq_sum_range s
      have ht_cd : ContDiffAt ℝ 3 (fun s : ℝ ↦ (1 - α * s ^ 2) / (1 + α * s ^ 2)) r :=
        (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).div
          (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2)))
          (by simpa [deformingFn_def] using hf)
      exact ((heq ▸ ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i))).comp
        r ht_cd
    have hf_cd : ContDiffAt ℝ 3 (deformingFn α) r :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
    cases tp <;>
      exact ((contDiffAt_id.rpow_const_of_ne hr.ne').mul
        (hf_cd.rpow_const_of_ne hf)).mul (hpoly_cd _)
  have hψ_ne : ψ r ≠ 0 := by
    cases tp with
    | typeI =>
      have hpoly : Polynomial.jacobiPoly ℝ (pdmPartnerL .typeI L + 1 / 2)
          (-ptDelta α (pdmPartnerOmega .typeI α ω) / (2 * α)) m = pdmDenomPoly .typeI m α L ω := by
        rw [pdmPartnerL_def, hD', pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def]
        dsimp only
        refine congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) ?_
        field_simp [hα.ne']; ring
      dsimp only [ψ]; rw [pdmSeedWave_def, hpoly]
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hr _).ne'
        (Real.rpow_pos_of_pos (deformingFn_pos hα r) _).ne') hp
    | typeII =>
      have hpoly : Polynomial.jacobiPoly ℝ (-pdmPartnerL .typeII L - 1 / 2)
          (ptDelta α (pdmPartnerOmega .typeII α ω) / (2 * α)) m = pdmDenomPoly .typeII m α L ω := by
        rw [pdmPartnerL_def, hD', pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def]
        dsimp only
        refine congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) ?_
        field_simp [hα.ne']; ring
      dsimp only [ψ]; rw [pdmSeedWave_def, hpoly]
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hr _).ne'
        (Real.rpow_pos_of_pos (deformingFn_pos hα r) _).ne') hp
    | typeIII =>
      have hpoly : Polynomial.jacobiPoly ℝ (-pdmPartnerL .typeIII L - 1 / 2)
          (-ptDelta α (pdmPartnerOmega .typeIII α ω) / (2 * α)) m =
          pdmDenomPoly .typeIII m α L ω := by
        rw [pdmPartnerL_def, hD', pdmDenomPoly_def, ptDenomPoly_def, ptParamA_def, ptParamB_def]
        dsimp only
        refine congrArg₂ (Polynomial.jacobiPoly ℝ · · m) (by ring) ?_
        field_simp [hα.ne']; ring
      dsimp only [ψ]; rw [pdmSeedWave_def, hpoly]
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hr _).ne'
        (Real.rpow_pos_of_pos (deformingFn_pos hα r) _).ne') hp
  have hd_f1 : deriv (deformingFn α) =ᶠ[𝓝 r] fun s ↦ 2 * α * s := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hd : HasDerivAt (deformingFn α) (2 * α * s) s := by
      have hfn_eq : deformingFn α = fun u ↦ 1 + α * u ^ 2 := rfl
      rw [hfn_eq]
      exact (((hasDerivAt_pow 2 s).const_mul α).const_add (1 : ℝ)).congr_deriv (by ring)
    exact hd.deriv
  have hd_df : HasDerivAt (deriv (deformingFn α)) (2 * α) r :=
    (((hasDerivAt_id r).const_mul (2 * α)).congr_deriv (by simp)).congr_of_eventuallyEq hd_f1
  have hd_f2 : deriv (deriv (deformingFn α)) r = 2 * α := hd_df.deriv
  have hd_ψ : HasDerivAt ψ (deriv ψ r) r := (hψ_cd.differentiableAt (by norm_num)).hasDerivAt
  have hd_dψ : HasDerivAt (deriv ψ) (deriv (deriv ψ) r) r :=
    ((hψ_cd.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hd_f : HasDerivAt (deformingFn α) (2 * α * r) r := by
    have hfn_eq : deformingFn α = fun u ↦ 1 + α * u ^ 2 := rfl
    rw [hfn_eq]
    exact (((hasDerivAt_pow 2 r).const_mul α).const_add (1 : ℝ)).congr_deriv (by ring)
  have hd_W : HasDerivAt (fun s ↦ -deformingFn α s * (deriv ψ s / ψ s) -
      (1 / 2 : ℝ) * deriv (deformingFn α) s)
      (-(2 * α * r) * (deriv ψ r / ψ r) +
        -deformingFn α r * ((deriv (deriv ψ) r * ψ r - deriv ψ r * deriv ψ r) / ψ r ^ 2) -
        (1 / 2 : ℝ) * (2 * α)) r :=
    (hd_f.neg.mul (hd_dψ.div hd_ψ hψ_ne)).sub (hd_df.const_mul (1 / 2 : ℝ))
  have hW_cd : ContDiffAt ℝ 2 (pdmExtSeedSuperpotential tp m α L ω) r := by
    have hfn_cd : ContDiffAt ℝ 2 (fun s ↦ -deformingFn α s * (deriv ψ s / ψ s) -
        (1 / 2 : ℝ) * deriv (deformingFn α) s) r := by
      have hf2_cd : ContDiffAt ℝ 2 (deformingFn α) r :=
        contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))
      have hdf_cd : ContDiffAt ℝ 2 (deriv (deformingFn α)) r :=
        (contDiffAt_const.mul contDiffAt_id).congr_of_eventuallyEq hd_f1
      have hdψ_cd : ContDiffAt ℝ 2 (deriv ψ) r := hψ_cd.derivWithin (m := 2) (by norm_num)
      exact (hf2_cd.neg.mul (hdψ_cd.div (hψ_cd.of_le (by norm_num)) hψ_ne)).sub
        (contDiffAt_const.mul hdf_cd)
    exact hfn_cd.congr_of_eventuallyEq hψ_eq_ev
  have hminus_ev : deformedLadderGenMinus α (pdmExtSeedSuperpotential tp m α L ω) ψ =ᶠ[𝓝 r] 0 := by
    have hψ_ne_ev : ∀ᶠ s in 𝓝 r, ψ s ≠ 0 := hψ_cd.continuousAt.eventually_ne hψ_ne
    have hψ_diff_ev : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ ψ s :=
      (hψ_cd.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)
    filter_upwards [hψ_eq_ev, hd_f1, hψ_ne_ev, hψ_diff_ev] with s hWs hfs hψs hdiff
    have hf_pos := deformingFn_pos hα s
    have hd_s : HasDerivAt (fun t ↦ Real.sqrt (deformingFn α t))
        ((2 * α * s) / (2 * Real.sqrt (deformingFn α s))) s := by
      simp_rw [Real.sqrt_eq_rpow]
      have hrpow_eq : (2 * α * s) * (1 / 2 : ℝ) * deformingFn α s ^ ((1 / 2 : ℝ) - 1) =
          (2 * α * s) / (2 * deformingFn α s ^ (1 / 2 : ℝ)) := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hf_pos.le]
        field_simp [(Real.rpow_pos_of_pos hf_pos (1 / 2 : ℝ)).ne']
      exact ((hasDerivAt_deformingFn_susy α s).rpow_const (Or.inl hf_pos.ne')).congr_deriv hrpow_eq
    have hd_prod : HasDerivAt (fun t ↦ Real.sqrt (deformingFn α t) * ψ t)
        ((2 * α * s) / (2 * Real.sqrt (deformingFn α s)) * ψ s +
          Real.sqrt (deformingFn α s) * deriv ψ s) s :=
      hd_s.mul hdiff.hasDerivAt
    rw [deformedLadderGenMinus_def, hd_prod.deriv, hWs, hfs]
    have hsqf : Real.sqrt (deformingFn α s) ^ 2 = deformingFn α s := Real.sq_sqrt hf_pos.le
    have hsqf_ne : Real.sqrt (deformingFn α s) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
    field_simp [hψs, hsqf_ne]
    simp only [Pi.zero_apply]; rw [hsqf]; ring
  have hplus_zero : deformedLadderGenPlus α (pdmExtSeedSuperpotential tp m α L ω)
      (deformedLadderGenMinus α (pdmExtSeedSuperpotential tp m α L ω) ψ) r = 0 := by
    have hcongr : (fun s ↦ Real.sqrt (deformingFn α s) *
        deformedLadderGenMinus α (pdmExtSeedSuperpotential tp m α L ω) ψ s) =ᶠ[𝓝 r]
        fun _ ↦ (0 : ℝ) :=
      hminus_ev.mono fun s hs ↦ by simp [hs]
    simp [deformedLadderGenPlus_def, hcongr.deriv_eq, hminus_ev.self_of_nhds]
  have hfac := deformedLadderGen_plus_minus hα hW_cd (hψ_cd.of_le (by norm_num))
  rw [hplus_zero] at hfac
  have heig := deformedOscillatorOp_pdmSeedWave tp m hα hr L hreg
  rw [deformedOscillatorOp_def] at heig
  have hmul : (pdmExtSeedSuperpotential tp m α L ω r ^ 2 -
      deformingFn α r * deriv (pdmExtSeedSuperpotential tp m α L ω) r +
      pdmSeedEnergy tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω)) * ψ r =
      radialOscPotential (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) r * ψ r := by
    linarith [hfac, heig]
  exact mul_right_cancel₀ hψ_ne hmul

private lemma deriv_pdmExtSeedSuperpotential (tp : ExtensionType) (m : ℕ) {α r ω : ℝ}
    (hα : 0 < α) (hr : 0 < r) (L : ℝ)
    (hp : (pdmDenomPoly tp m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0) :
    let p := pdmDenomPoly tp m α L ω
    let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
    let logDeriv := deriv (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r / p.eval t
    let dLogDeriv :=
      (p.derivative.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2) ^ 2 +
        p.derivative.eval t *
          ((-4 * α * deformingFn α r ^ 2 - (-4 * α * r) * (2 * deformingFn α r * (2 * α * r))) /
            deformingFn α r ^ 4)) / p.eval t - logDeriv ^ 2
    deriv (pdmExtSeedSuperpotential tp m α L ω) r =
      (match tp with
        | .typeI => L / r ^ 2 - α * (1 / 2 + ptDelta α ω / (2 * α))
        | .typeII => -(L + 1) / r ^ 2 - α * (1 / 2 - ptDelta α ω / (2 * α))
        | .typeIII => -(L + 1) / r ^ 2 - α * (1 / 2 + ptDelta α ω / (2 * α))) -
        ((2 * α * r) * logDeriv + deformingFn α r * dLogDeriv) := by
  intro p t logDeriv dLogDeriv
  have hf : deformingFn α r ≠ 0 := (deformingFn_pos hα r).ne'
  have hd_f : HasDerivAt (deformingFn α) (2 * α * r) r := by
    have hfn_eq : deformingFn α = fun u ↦ 1 + α * u ^ 2 := rfl
    rw [hfn_eq]
    exact (((hasDerivAt_pow 2 r).const_mul α).const_add (1 : ℝ)).congr_deriv (by ring)
  have hd_p : HasDerivAt (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)))
      (p.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2)) r :=
    hasDerivAt_pct_poly p hα
  have hdp_ev : deriv (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) =ᶠ[𝓝 r]
      fun s ↦ p.derivative.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)) *
        (-4 * α * s / deformingFn α s ^ 2) :=
    Filter.Eventually.of_forall fun s ↦ (hasDerivAt_pct_poly p hα).deriv
  have hd_dt : HasDerivAt (fun s : ℝ ↦ -4 * α * s / deformingFn α s ^ 2)
      ((-4 * α * deformingFn α r ^ 2 - (-4 * α * r) * (2 * deformingFn α r * (2 * α * r))) /
        deformingFn α r ^ 4) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -4 * α * s) (-4 * α) r :=
      ((hasDerivAt_id r).const_mul (-4 * α)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ deformingFn α s ^ 2)
        (2 * deformingFn α r ^ 1 * (2 * α * r)) r := hd_f.pow 2
    refine (h1.div h2 (pow_ne_zero 2 hf)).congr_deriv ?_
    rw [pow_succ]; field_simp [hf]
  have hd_dp : HasDerivAt (deriv (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))))
      (p.derivative.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2) ^ 2 +
        p.derivative.eval t *
          ((-4 * α * deformingFn α r ^ 2 - (-4 * α * r) * (2 * deformingFn α r * (2 * α * r))) /
            deformingFn α r ^ 4)) r :=
    (((hasDerivAt_pct_poly p.derivative hα).mul hd_dt).congr_deriv (by ring)).congr_of_eventuallyEq
      hdp_ev
  have hd_ld : HasDerivAt (fun s ↦
      deriv (fun u ↦ p.eval ((1 - α * u ^ 2) / (1 + α * u ^ 2))) s /
        p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) dLogDeriv r := by
    refine (hd_dp.div hd_p hp).congr_deriv ?_
    dsimp only [dLogDeriv, logDeriv, t]
    rw [hd_p.deriv]
    field_simp [hp]; ring
  have hd_invr : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-r ^ (-2 : ℤ)) r := hasDerivAt_inv hr.ne'
  cases tp with
  | typeI =>
    have hfn : pdmExtSeedSuperpotential .typeI m α L ω = fun s ↦
        -L * s⁻¹ - α * (1 / 2 + ptDelta α ω / (2 * α)) * s -
          deformingFn α s * (deriv (fun u ↦ p.eval ((1 - α * u ^ 2) / (1 + α * u ^ 2))) s /
            p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) := by
      ext s; rw [pdmExtSeedSuperpotential_def]; dsimp only [p]; ring
    rw [hfn]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ (α * (1 / 2 + ptDelta α ω / (2 * α))) * s)
        (α * (1 / 2 + ptDelta α ω / (2 * α))) r :=
      ((hasDerivAt_id r).const_mul (α * (1 / 2 + ptDelta α ω / (2 * α)))).congr_deriv (by simp)
    have hd_all := ((hd_invr.const_mul (-L)).sub hd_lin).sub (hd_f.mul hd_ld)
    refine hd_all.deriv.trans ?_
    dsimp only [logDeriv, t]
    rw [zpow_neg, zpow_two]
    field_simp [hr.ne']
  | typeII =>
    have hfn : pdmExtSeedSuperpotential .typeII m α L ω = fun s ↦
        (L + 1) * s⁻¹ - α * (1 / 2 - ptDelta α ω / (2 * α)) * s -
          deformingFn α s * (deriv (fun u ↦ p.eval ((1 - α * u ^ 2) / (1 + α * u ^ 2))) s /
            p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) := by
      ext s; rw [pdmExtSeedSuperpotential_def]; dsimp only [p]; ring
    rw [hfn]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ (α * (1 / 2 - ptDelta α ω / (2 * α))) * s)
        (α * (1 / 2 - ptDelta α ω / (2 * α))) r :=
      ((hasDerivAt_id r).const_mul (α * (1 / 2 - ptDelta α ω / (2 * α)))).congr_deriv (by simp)
    have hd_all := ((hd_invr.const_mul (L + 1)).sub hd_lin).sub (hd_f.mul hd_ld)
    refine hd_all.deriv.trans ?_
    dsimp only [logDeriv, t]
    rw [zpow_neg, zpow_two]
    field_simp [hr.ne']
  | typeIII =>
    have hfn : pdmExtSeedSuperpotential .typeIII m α L ω = fun s ↦
        (L + 1) * s⁻¹ - α * (1 / 2 + ptDelta α ω / (2 * α)) * s -
          deformingFn α s * (deriv (fun u ↦ p.eval ((1 - α * u ^ 2) / (1 + α * u ^ 2))) s /
            p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) := by
      ext s; rw [pdmExtSeedSuperpotential_def]; dsimp only [p]; ring
    rw [hfn]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ (α * (1 / 2 + ptDelta α ω / (2 * α))) * s)
        (α * (1 / 2 + ptDelta α ω / (2 * α))) r :=
      ((hasDerivAt_id r).const_mul (α * (1 / 2 + ptDelta α ω / (2 * α)))).congr_deriv (by simp)
    have hd_all := ((hd_invr.const_mul (L + 1)).sub hd_lin).sub (hd_f.mul hd_ld)
    refine hd_all.deriv.trans ?_
    dsimp only [logDeriv, t]
    rw [zpow_neg, zpow_two]
    field_simp [hr.ne']

/-- **Second deformed Riccati factorization of the seed superpotential** (Eq. (3.31b)):
`[W_α^{(m)}(r; L', ω')]^2 + f W_α^{(m)'}(r; L', ω') + ℰ_m(L', ω') = V_{ext}^{(m)}(r; L, ω) + γ`. -/
theorem pdmExtSeed_riccati_plus (tp : ExtensionType) (m : ℕ) {α r ω : ℝ}
    (hα : 0 < α) (hr : 0 < r) (L : ℝ)
    (hp : (pdmDenomPoly tp m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0)
    (hreg : tp = .typeII → α < |ω| / (2 * Real.sqrt 2)) :
    pdmExtSeedSuperpotential tp m α L ω r ^ 2 +
      deformingFn α r * deriv (pdmExtSeedSuperpotential tp m α L ω) r +
      pdmSeedEnergy tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) =
        pdmExtPotential tp m α L ω r + pdmPartnerGamma tp α L ω := by
  have hminus := pdmExtSeed_riccati_minus tp m hα hr L hp hreg
  have hDsq := ptDelta_sq α ω
  have hDnn : 0 ≤ ptDelta α ω := (ptDelta_pos_of_alpha_ne_zero hα.ne' ω).le
  have hωsq : ω ^ 2 = ptDelta α ω ^ 2 - α ^ 2 := by linarith
  have hf : deformingFn α r ≠ 0 := (deformingFn_pos hα r).ne'
  set t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
  set p := pdmDenomPoly tp m α L ω
  have hdp : deriv (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r =
      p.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2) :=
    (hasDerivAt_pct_poly p hα).deriv
  have hdW := deriv_pdmExtSeedSuperpotential tp m hα hr L hp
  dsimp only at hdW
  rw [hdp] at hdW
  have ht_id : 1 - t ^ 2 = 4 * α * r ^ 2 / deformingFn α r ^ 2 := by
    dsimp only [t]; rw [deformingFn_def]; field_simp [hf]; ring
  have hlin : (pdmExtSeedSuperpotential tp m α L ω r ^ 2 +
      deformingFn α r * deriv (pdmExtSeedSuperpotential tp m α L ω) r +
      pdmSeedEnergy tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω)) -
      (pdmExtPotential tp m α L ω r + pdmPartnerGamma tp α L ω) =
      (pdmExtSeedSuperpotential tp m α L ω r ^ 2 -
        deformingFn α r * deriv (pdmExtSeedSuperpotential tp m α L ω) r +
        pdmSeedEnergy tp m α (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) -
        radialOscPotential (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) r) +
      (radialOscPotential (pdmPartnerL tp L) (pdmPartnerOmega tp α ω) r -
        pdmExtPotential tp m α L ω r - pdmPartnerGamma tp α L ω +
        2 * deformingFn α r * deriv (pdmExtSeedSuperpotential tp m α L ω) r) := by ring
  rw [← sub_eq_zero] at hminus
  rw [← sub_eq_zero, hlin, hminus, zero_add]
  cases tp with
  | typeI =>
    have hode := Polynomial.jacobiPoly_ode ℝ (ptParamA L - 3 / 2) (-ptParamB α ω - 1 / 2) m
    have hp_eq : Polynomial.jacobiPoly ℝ (ptParamA L - 3 / 2) (-ptParamB α ω - 1 / 2) m = p := by
      simp only [p, pdmDenomPoly_def, ptDenomPoly_def]
    rw [hp_eq] at hode
    have hode_eval := congrArg (Polynomial.eval t) hode
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      at hode_eval
    rw [pdmExtPotential_def, pdmRationalPotential_def, pdmPartnerGamma_def,
      radialOscPotential_def, radialOscPotential_def, pdmPartnerL_def, pdmPartnerOmega_def, hdW]
    dsimp only
    have hsq : Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω) ^ 2 =
        ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω := Real.sq_sqrt (by positivity)
    rw [hsq]
    have hode_t : p.derivative.derivative.eval t =
        -(p.derivative.eval t *
          (-ptParamB α ω - 1 / 2 - (ptParamA L - 3 / 2) -
            (ptParamA L - 3 / 2 + (-ptParamB α ω - 1 / 2) + 2) * t) +
          (m : ℝ) * ((m : ℝ) + (ptParamA L - 3 / 2) + (-ptParamB α ω - 1 / 2) + 1) *
            p.eval t) / (1 - t ^ 2) := by
      have h1t : 1 - t ^ 2 ≠ 0 := by rw [ht_id]; positivity
      rw [eq_div_iff h1t]; linarith
    rw [hode_t, ht_id, ptParamA_def, ptParamB_def, deformingFn_def, hωsq]
    dsimp only [t]
    field_simp [hα.ne', hr.ne', hf, hp]; ring
  | typeII =>
    have hode := Polynomial.jacobiPoly_ode ℝ (-ptParamA L - 1 / 2) (ptParamB α ω - 3 / 2) m
    have hp_eq : Polynomial.jacobiPoly ℝ (-ptParamA L - 1 / 2) (ptParamB α ω - 3 / 2) m = p := by
      simp only [p, pdmDenomPoly_def, ptDenomPoly_def]
    rw [hp_eq] at hode
    have hode_eval := congrArg (Polynomial.eval t) hode
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      at hode_eval
    have hαlt : α < |ω| / (2 * Real.sqrt 2) := hreg rfl
    have h1 : α * (2 * Real.sqrt 2) < |ω| := (lt_div_iff₀ (by positivity)).mp hαlt
    have h2 : 8 * α ^ 2 < ω ^ 2 := by
      have hsq1 : (α * (2 * Real.sqrt 2)) ^ 2 < |ω| ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by positivity), abs_abs]; exact h1)
      have h2sq : (2 * Real.sqrt 2) ^ 2 = 8 := by
        calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
          _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ = 8 := by norm_num
      rw [mul_pow, h2sq, sq_abs] at hsq1
      linarith
    have hnonneg : 0 ≤ ω ^ 2 + 4 * α ^ 2 - 4 * α * ptDelta α ω := by
      have hsq_lt : (4 * α * ptDelta α ω) ^ 2 < (ω ^ 2 + 4 * α ^ 2) ^ 2 := by
        calc (4 * α * ptDelta α ω) ^ 2 = 16 * α ^ 2 * ptDelta α ω ^ 2 := by ring
          _ = 16 * α ^ 2 * (ω ^ 2 + α ^ 2) := by rw [hDsq]
          _ = (ω ^ 2 + 4 * α ^ 2) ^ 2 - ω ^ 2 * (ω ^ 2 - 8 * α ^ 2) := by ring
          _ < (ω ^ 2 + 4 * α ^ 2) ^ 2 := by nlinarith
      nlinarith
    rw [pdmExtPotential_def, pdmRationalPotential_def, pdmPartnerGamma_def,
      radialOscPotential_def, radialOscPotential_def, pdmPartnerL_def, pdmPartnerOmega_def, hdW]
    dsimp only
    rw [Real.sq_sqrt hnonneg]
    have hode_t : p.derivative.derivative.eval t =
        -(p.derivative.eval t *
          (ptParamB α ω - 3 / 2 - (-ptParamA L - 1 / 2) -
            (-ptParamA L - 1 / 2 + (ptParamB α ω - 3 / 2) + 2) * t) +
          (m : ℝ) * ((m : ℝ) + (-ptParamA L - 1 / 2) + (ptParamB α ω - 3 / 2) + 1) *
            p.eval t) / (1 - t ^ 2) := by
      have h1t : 1 - t ^ 2 ≠ 0 := by rw [ht_id]; positivity
      rw [eq_div_iff h1t]; linarith
    rw [hode_t, ht_id, ptParamA_def, ptParamB_def, deformingFn_def, hωsq]
    dsimp only [t]
    field_simp [hα.ne', hr.ne', hf, hp]; ring
  | typeIII =>
    have hode := Polynomial.jacobiPoly_ode ℝ (-ptParamA L - 1 / 2) (-ptParamB α ω - 1 / 2) m
    have hp_eq : Polynomial.jacobiPoly ℝ (-ptParamA L - 1 / 2) (-ptParamB α ω - 1 / 2) m =
        p := by
      simp only [p, pdmDenomPoly_def, ptDenomPoly_def]
    rw [hp_eq] at hode
    have hode_eval := congrArg (Polynomial.eval t) hode
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      at hode_eval
    rw [pdmExtPotential_def, pdmRationalPotential_def, pdmPartnerGamma_def,
      radialOscPotential_def, radialOscPotential_def, pdmPartnerL_def, pdmPartnerOmega_def, hdW]
    dsimp only
    have hsq : Real.sqrt (ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω) ^ 2 =
        ω ^ 2 + 4 * α ^ 2 + 4 * α * ptDelta α ω := Real.sq_sqrt (by positivity)
    rw [hsq]
    have hode_t : p.derivative.derivative.eval t =
        -(p.derivative.eval t *
          (-ptParamB α ω - 1 / 2 - (-ptParamA L - 1 / 2) -
            (-ptParamA L - 1 / 2 + (-ptParamB α ω - 1 / 2) + 2) * t) +
          (m : ℝ) * ((m : ℝ) + (-ptParamA L - 1 / 2) + (-ptParamB α ω - 1 / 2) + 1) *
            p.eval t) / (1 - t ^ 2) := by
      have h1t : 1 - t ^ 2 ≠ 0 := by rw [ht_id]; positivity
      rw [eq_div_iff h1t]; linarith
    rw [hode_t, ht_id, ptParamA_def, ptParamB_def, deformingFn_def, hωsq]
    dsimp only [t]
    field_simp [hα.ne', hr.ne', hf, hp]; ring

/-! ### 2. Contiguous Jacobi Identities, `Q_0^{(m)}` Reductions, and Deformed Shape Invariance -/

/-- **Type I contiguous Jacobi polynomial identity** (Eqs. (3.34), (3.36)):
`-b P_m^{(a, b)}(X) - (1/2)(m + a + b + 1)(1 + X) P_{m-1}^{(a+1, b+1)}(X) =`
`(-b - m) P_m^{(a+1, b-1)}(X)`. -/
theorem jacobiPoly_contiguous_typeI (a b : ℝ) (m : ℕ) :
    C (-b) * Polynomial.jacobiPoly ℝ a b m -
      C ((1 / 2 : ℝ) * ((m : ℝ) + a + b + 1)) * (1 + X) *
        (if m = 0 then 0 else Polynomial.jacobiPoly ℝ (a + 1) (b + 1) (m - 1)) =
    C (-b - (m : ℝ)) * Polynomial.jacobiPoly ℝ (a + 1) (b - 1) m := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun x _ ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, ↓reduceIte, mul_zero,
      Polynomial.jacobiPoly_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
  | succ k =>
    set u := (x - 1) / 2
    have h1x : (1 / 2 : ℝ) * (1 + x) = 1 + u := by dsimp only [u]; ring
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X]
    rw [mul_assoc (1 / 2 : ℝ), mul_comm (((k + 1 : ℕ) : ℝ) + a + b + 1) (1 + x),
      ← mul_assoc (1 / 2 : ℝ), h1x]
    rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.jacobiPoly_eq_sum_sub_one,
      Polynomial.jacobiPoly_eq_sum_sub_one]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    have hsplit : (1 + u) *
        ∑ j ∈ Finset.range (k + 1),
          Ring.choose (a + 1 + (k : ℝ)) (k - j) *
            Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + (j : ℝ)) j * u ^ j =
        ∑ j ∈ Finset.range (k + 2),
          ((if j < k + 1 then
              Ring.choose (a + 1 + (k : ℝ)) (k - j) *
                Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + (j : ℝ)) j
            else 0) +
           (if 0 < j then
              Ring.choose (a + 1 + (k : ℝ)) (k - (j - 1)) *
                Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + ((j - 1 : ℕ) : ℝ)) (j - 1)
            else 0)) * u ^ j := by
      set f : ℕ → ℝ := fun j ↦
        Ring.choose (a + 1 + (k : ℝ)) (k - j) *
          Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + (j : ℝ)) j
      have h1 : ∑ j ∈ Finset.range (k + 2), (if j < k + 1 then f j else 0) * u ^ j =
          ∑ j ∈ Finset.range (k + 1), f j * u ^ j := by
        rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (by omega), zero_mul, add_zero]
        exact Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj
          rw [ite_eq_left_iff.mpr (by omega)]
      have h2 : ∑ j ∈ Finset.range (k + 2), (if 0 < j then f (j - 1) else 0) * u ^ j =
          ∑ j ∈ Finset.range (k + 1), f j * u ^ (j + 1) := by
        rw [Finset.sum_range_succ']; simp
      simp only [add_mul, Finset.sum_add_distrib]
      rw [h1, h2, one_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    have hu_eq : 2⁻¹ * (x - 1) = u := by dsimp only [u]; ring
    rw [hu_eq, mul_right_comm (1 + u), hsplit, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set A := Ring.choose (a + ((k + 1 : ℕ) : ℝ)) (k + 1 - j) *
      Ring.choose (((k + 1 : ℕ) : ℝ) + a + b + (j : ℝ)) j
    set B := (if j < k + 1 then
        Ring.choose (a + 1 + (k : ℝ)) (k - j) *
          Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + (j : ℝ)) j
      else 0) +
      if 0 < j then
        Ring.choose (a + 1 + (k : ℝ)) (k - (j - 1)) *
          Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + ((j - 1 : ℕ) : ℝ)) (j - 1)
      else 0
    set C := Ring.choose (a + 1 + ((k + 1 : ℕ) : ℝ)) (k + 1 - j) *
      Ring.choose (((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) + (j : ℝ)) j
    suffices hcoeff : -b * A - (((k + 1 : ℕ) : ℝ) + a + b + 1) * B = (-b - ((k + 1 : ℕ) : ℝ)) * C by
      calc -b * (A * u ^ j) - B * u ^ j * (((k + 1 : ℕ) : ℝ) + a + b + 1)
          = (-b * A - (((k + 1 : ℕ) : ℝ) + a + b + 1) * B) * u ^ j := by ring
        _ = ((-b - ((k + 1 : ℕ) : ℝ)) * C) * u ^ j := congrArg (· * u ^ j) hcoeff
        _ = (-b - ((k + 1 : ℕ) : ℝ)) * (C * u ^ j) := by ring
    dsimp only [A, B, C]
    have hchoose_step : ∀ (z : ℝ) (r : ℕ),
        ((r + 1 : ℕ) : ℝ) * Ring.choose z (r + 1) = (z - (r : ℝ)) * Ring.choose z r := by
      intro z r
      cases r with
      | zero => simp
      | succ s =>
        have h0 := Ring.choose_smul_choose z (show 1 ≤ s + 2 by omega)
        have h1 := Ring.choose_smul_choose z (show 1 ≤ s + 1 by omega)
        simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one]
          at h0 h1
        have hpas := Ring.choose_succ_succ (z - 1) s
        have hsub1 : z - 1 + 1 = z := by ring
        have hidx0 : s + 2 - 1 = s + 1 := by omega
        have hidx1 : s + 1 - 1 = s := by omega
        rw [hsub1] at hpas
        rw [hidx0] at h0
        rw [hidx1] at h1
        have hcast : ((s + 2 : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hm := congrArg (z * ·) hpas
        linarith
    by_cases hjk : j = k + 1
    · subst hjk
      simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, Nat.succ_pos k, Nat.add_sub_cancel,
        zero_add, Nat.cast_add, Nat.cast_one, Ring.choose_zero_right, one_mul]
      have hstep := hchoose_step (2 + b + (k : ℝ) * 2 + a) k
      have harg_top : ((k : ℝ) + 1) + a + b + ((k : ℝ) + 1) = 2 + b + (k : ℝ) * 2 + a := by ring
      have harg_top2 :
          ((k : ℝ) + 1) + (a + 1) + (b - 1) + ((k : ℝ) + 1) = 2 + b + (k : ℝ) * 2 + a := by ring
      have harg_k : (k : ℝ) + (a + 1) + (b + 1) + (k : ℝ) = 2 + b + (k : ℝ) * 2 + a := by ring
      rw [harg_top, harg_top2, harg_k]
      push_cast at hstep; linarith
    · have hj_lt : j < k + 1 := Nat.lt_of_le_of_ne hj_le hjk
      simp only [hj_lt, ↓reduceIte]
      have hden_ne : (((k + 1 - j : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc1 : (((k + 1 - j : ℕ) : ℝ)) * Ring.choose (a + ((k + 1 : ℕ) : ℝ)) (k + 1 - j) =
          (a + 1 + (j : ℝ)) * Ring.choose (a + 1 + (k : ℝ)) (k - j) := by
        have hs := hchoose_step (a + 1 + (k : ℝ)) (k - j)
        have hidx : k - j + 1 = k + 1 - j := by omega
        have harg : a + ((k + 1 : ℕ) : ℝ) = a + 1 + (k : ℝ) := by push_cast; ring
        have hsub : a + 1 + (k : ℝ) - (((k - j : ℕ) : ℝ)) = a + 1 + (j : ℝ) := by
          rw [Nat.cast_sub (by omega : j ≤ k)]; ring
        rw [hidx, hsub] at hs; rw [harg, hs]
      have hc2 : (((k + 1 - j : ℕ) : ℝ)) * Ring.choose (a + 1 + ((k + 1 : ℕ) : ℝ)) (k + 1 - j) =
          (a + 1 + ((k + 1 : ℕ) : ℝ)) * Ring.choose (a + 1 + (k : ℝ)) (k - j) := by
        have h0 :=
          Ring.choose_smul_choose (a + 1 + ((k + 1 : ℕ) : ℝ)) (show 1 ≤ k + 1 - j by omega)
        simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one] at h0
        have hidx : k + 1 - j - 1 = k - j := by omega
        have harg : a + 1 + ((k + 1 : ℕ) : ℝ) - 1 = a + 1 + (k : ℝ) := by push_cast; ring
        rw [hidx, harg] at h0; exact h0
      have hc3 : (((k + 1 : ℕ) : ℝ) + a + b + 1) *
          Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + (j : ℝ)) j =
          (((k + 1 : ℕ) : ℝ) + a + b + 1 + (j : ℝ)) *
            Ring.choose (((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) + (j : ℝ)) j := by
        have harg1 : (k : ℝ) + (a + 1) + (b + 1) + (j : ℝ) =
            ((k + 1 : ℕ) : ℝ) + a + b + 1 + (j : ℝ) := by push_cast; ring
        have harg2 : ((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) + (j : ℝ) =
            ((k + 1 : ℕ) : ℝ) + a + b + (j : ℝ) := by push_cast; ring
        rw [harg1, harg2]
        cases j with
        | zero => simp
        | succ r =>
          have h0 := Ring.choose_smul_choose
            (((k + 1 : ℕ) : ℝ) + a + b + 1 + ((r + 1 : ℕ) : ℝ)) (show 1 ≤ r + 1 by omega)
          simp only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right,
            Nat.cast_one, Nat.add_sub_cancel] at h0
          have hpas := Ring.choose_succ_succ (((k + 1 : ℕ) : ℝ) + a + b + ((r + 1 : ℕ) : ℝ)) r
          have harg3 : ((k + 1 : ℕ) : ℝ) + a + b + ((r + 1 : ℕ) : ℝ) + 1 =
              ((k + 1 : ℕ) : ℝ) + a + b + 1 + ((r + 1 : ℕ) : ℝ) := by push_cast; ring
          have harg4 : ((k + 1 : ℕ) : ℝ) + a + b + 1 + ((r + 1 : ℕ) : ℝ) - 1 =
              ((k + 1 : ℕ) : ℝ) + a + b + ((r + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [harg3] at hpas; rw [harg4] at h0; rw [hpas] at h0 ⊢
          have hcast : (((r + 1 : ℕ) : ℝ)) = (r : ℝ) + 1 := by push_cast; ring
          linarith
      have harg_b : ((k + 1 : ℕ) : ℝ) + a + b + (j : ℝ) =
          ((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) + (j : ℝ) := by push_cast; ring
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.not_lt_zero, ↓reduceIte, add_zero, Nat.sub_zero, Nat.cast_zero]
          at hc1 hc2 hc3 hden_ne ⊢
        apply mul_left_cancel₀ hden_ne
        have harg_b0 : ((k + 1 : ℕ) : ℝ) + a + b = ((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) := by
          push_cast; ring
        calc (((k + 1 : ℕ) : ℝ)) *
              (-b * (Ring.choose (a + ((k + 1 : ℕ) : ℝ)) (k + 1) *
                  Ring.choose (((k + 1 : ℕ) : ℝ) + a + b) 0) -
                (((k + 1 : ℕ) : ℝ) + a + b + 1) *
                  (Ring.choose (a + 1 + (k : ℝ)) k *
                    Ring.choose ((k : ℝ) + (a + 1) + (b + 1)) 0))
            = -b * ((((k + 1 : ℕ) : ℝ)) * Ring.choose (a + ((k + 1 : ℕ) : ℝ)) (k + 1)) *
                  Ring.choose (((k + 1 : ℕ) : ℝ) + a + b) 0 -
                Ring.choose (a + 1 + (k : ℝ)) k *
                  ((((k + 1 : ℕ) : ℝ) + a + b + 1) *
                    Ring.choose ((k : ℝ) + (a + 1) + (b + 1)) 0) * (((k + 1 : ℕ) : ℝ)) := by ring
          _ = -b * ((a + 1) * Ring.choose (a + 1 + (k : ℝ)) k) *
                  Ring.choose (((k + 1 : ℕ) : ℝ) + a + b) 0 -
                Ring.choose (a + 1 + (k : ℝ)) k *
                  ((((k + 1 : ℕ) : ℝ) + a + b + 1) *
                    Ring.choose (((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1)) 0) *
                  (((k + 1 : ℕ) : ℝ)) := by rw [hc1, hc3]
          _ = (-b - ((k + 1 : ℕ) : ℝ)) *
                ((((k + 1 : ℕ) : ℝ)) * Ring.choose (a + 1 + ((k + 1 : ℕ) : ℝ)) (k + 1)) *
                Ring.choose (((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1)) 0 := by rw [hc2, harg_b0]; ring
          _ = _ := by ring
      · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
        simp only [hj_pos, ↓reduceIte]
        have hc4 : (((k + 1 : ℕ) : ℝ) + a + b + 1) *
            Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + ((j - 1 : ℕ) : ℝ)) (j - 1) =
            (j : ℝ) * Ring.choose (((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) + (j : ℝ)) j := by
          have hs := hchoose_step (((k + 1 : ℕ) : ℝ) + a + b + (j : ℝ)) (j - 1)
          have hidx_j : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
          have harg1 : (k : ℝ) + (a + 1) + (b + 1) + ((j - 1 : ℕ) : ℝ) =
              ((k + 1 : ℕ) : ℝ) + a + b + (j : ℝ) := by
            rw [Nat.cast_sub hj_pos]; push_cast; ring
          have hsub : ((k + 1 : ℕ) : ℝ) + a + b + (j : ℝ) - (((j - 1 : ℕ) : ℝ)) =
              ((k + 1 : ℕ) : ℝ) + a + b + 1 := by
            rw [Nat.cast_sub hj_pos]; push_cast; ring
          rw [hidx_j, hsub] at hs; rw [harg1, ← harg_b, hs]
        have hc1' : (((k + 1 - j : ℕ) : ℝ)) * Ring.choose (a + 1 + (k : ℝ)) (k + 1 - j) =
            (a + 1 + (j : ℝ)) * Ring.choose (a + 1 + (k : ℝ)) (k - j) := by
          have hs := hchoose_step (a + 1 + (k : ℝ)) (k - j)
          have hidx' : k - j + 1 = k + 1 - j := by omega
          have hsub' : a + 1 + (k : ℝ) - (((k - j : ℕ) : ℝ)) = a + 1 + (j : ℝ) := by
            rw [Nat.cast_sub (by omega : j ≤ k)]; ring
          rw [hidx', hsub'] at hs; exact hs
        have hidx_prev : k - (j - 1) = k + 1 - j := by omega
        apply mul_left_cancel₀ hden_ne
        calc (((k + 1 - j : ℕ) : ℝ)) *
              (-b * (Ring.choose (a + ((k + 1 : ℕ) : ℝ)) (k + 1 - j) *
                  Ring.choose (((k + 1 : ℕ) : ℝ) + a + b + (j : ℝ)) j) -
                (((k + 1 : ℕ) : ℝ) + a + b + 1) *
                  (Ring.choose (a + 1 + (k : ℝ)) (k - j) *
                      Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + (j : ℝ)) j +
                    Ring.choose (a + 1 + (k : ℝ)) (k - (j - 1)) *
                      Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + ((j - 1 : ℕ) : ℝ)) (j - 1)))
            = -b * ((((k + 1 - j : ℕ) : ℝ)) * Ring.choose (a + ((k + 1 : ℕ) : ℝ)) (k + 1 - j)) *
                  Ring.choose (((k + 1 : ℕ) : ℝ) + a + b + (j : ℝ)) j -
                Ring.choose (a + 1 + (k : ℝ)) (k - j) *
                  ((((k + 1 : ℕ) : ℝ) + a + b + 1) *
                    Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + (j : ℝ)) j) *
                  (((k + 1 - j : ℕ) : ℝ)) -
                (((k + 1 - j : ℕ) : ℝ)) * Ring.choose (a + 1 + (k : ℝ)) (k + 1 - j) *
                  ((((k + 1 : ℕ) : ℝ) + a + b + 1) *
                    Ring.choose ((k : ℝ) + (a + 1) + (b + 1) + ((j - 1 : ℕ) : ℝ)) (j - 1)) := by
              rw [hidx_prev]; ring
          _ = -b * ((a + 1 + (j : ℝ)) * Ring.choose (a + 1 + (k : ℝ)) (k - j)) *
                  Ring.choose (((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) + (j : ℝ)) j -
                Ring.choose (a + 1 + (k : ℝ)) (k - j) *
                  ((((k + 1 : ℕ) : ℝ) + a + b + 1 + (j : ℝ)) *
                    Ring.choose (((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) + (j : ℝ)) j) *
                  (((k + 1 - j : ℕ) : ℝ)) -
                ((a + 1 + (j : ℝ)) * Ring.choose (a + 1 + (k : ℝ)) (k - j)) *
                  ((j : ℝ) * Ring.choose (((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) + (j : ℝ)) j) := by
              rw [hc1, harg_b, hc3, hc1', hc4]
          _ = (-b - ((k + 1 : ℕ) : ℝ)) *
                ((a + 1 + ((k + 1 : ℕ) : ℝ)) * Ring.choose (a + 1 + (k : ℝ)) (k - j)) *
                Ring.choose (((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) + (j : ℝ)) j := by
              have hcast : (((k + 1 - j : ℕ) : ℝ)) = (k : ℝ) + 1 - (j : ℝ) := by
                rw [Nat.cast_sub (by omega : j ≤ k + 1)]; push_cast; ring
              rw [hcast]; push_cast; ring
          _ = (((k + 1 - j : ℕ) : ℝ)) *
                ((-b - ((k + 1 : ℕ) : ℝ)) *
                  (Ring.choose (a + 1 + ((k + 1 : ℕ) : ℝ)) (k + 1 - j) *
                    Ring.choose (((k + 1 : ℕ) : ℝ) + (a + 1) + (b - 1) + (j : ℝ)) j)) := by
              rw [← hc2]; ring

/-- **Type II contiguous Jacobi polynomial identity** (Eqs. (3.35), (3.37)):
`a P_m^{(a, b)}(X) - (1/2)(m + a + b + 1)(1 - X) P_{m-1}^{(a+1, b+1)}(X) =`
`(a + m) P_m^{(a-1, b+1)}(X)`. -/
theorem jacobiPoly_contiguous_typeII (a b : ℝ) (m : ℕ) :
    C a * Polynomial.jacobiPoly ℝ a b m -
      C ((1 / 2 : ℝ) * ((m : ℝ) + a + b + 1)) * (1 - X) *
        (if m = 0 then 0 else Polynomial.jacobiPoly ℝ (a + 1) (b + 1) (m - 1)) =
    C (a + (m : ℝ)) * Polynomial.jacobiPoly ℝ (a - 1) (b + 1) m := by
  have hneg1 : ∀ n : ℕ, (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ m ih => rw [pow_succ _ (m + 1), pow_succ _ m]; linear_combination ih
  cases m with
  | zero => simp [Polynomial.jacobiPoly_zero]
  | succ k =>
    have h1 := congrArg (fun p : ℝ[X] ↦ C ((-1 : ℝ) ^ (k + 2)) * p.comp (-X))
      (jacobiPoly_contiguous_typeI b a (k + 1))
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_sub, sub_comp, mul_comp,
      add_comp, one_comp, X_comp, C_comp, Polynomial.jacobiPoly_comp_neg_X] at h1
    rw [show (1 + -X : ℝ[X]) = 1 - X by ring] at h1
    have hL1 : C ((-1 : ℝ) ^ (k + 2)) * (C (-a) * (C ((-1 : ℝ) ^ (k + 1)) *
        Polynomial.jacobiPoly ℝ a b (k + 1))) =
        C a * Polynomial.jacobiPoly ℝ a b (k + 1) := by
      rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
      congr 2; linear_combination (-a) * hneg1 (k + 1)
    have hL2 : C ((-1 : ℝ) ^ (k + 2)) *
        (C ((1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) + b + a + 1)) * (1 - X) *
          (C ((-1 : ℝ) ^ k) * Polynomial.jacobiPoly ℝ (a + 1) (b + 1) k)) =
        C ((1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) + a + b + 1)) * (1 - X) *
          Polynomial.jacobiPoly ℝ (a + 1) (b + 1) k := by
      have hneg2 : (-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ k = 1 := by
        rw [pow_succ _ (k + 1)]; linear_combination -hneg1 k
      have hre : C ((-1 : ℝ) ^ (k + 2)) *
            (C ((1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) + b + a + 1)) * (1 - X) *
              (C ((-1 : ℝ) ^ k) * Polynomial.jacobiPoly ℝ (a + 1) (b + 1) k)) =
          (C ((-1 : ℝ) ^ (k + 2)) * C ((-1 : ℝ) ^ k)) *
            C ((1 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) + b + a + 1)) * (1 - X) *
            Polynomial.jacobiPoly ℝ (a + 1) (b + 1) k := by ring
      rw [hre, ← C_mul, hneg2, map_one, one_mul]; congr 3; ring
    have hR : C ((-1 : ℝ) ^ (k + 2)) * (C (-a - ((k + 1 : ℕ) : ℝ)) * (C ((-1 : ℝ) ^ (k + 1)) *
        Polynomial.jacobiPoly ℝ (a - 1) (b + 1) (k + 1))) =
        C (a + ((k + 1 : ℕ) : ℝ)) * Polynomial.jacobiPoly ℝ (a - 1) (b + 1) (k + 1) := by
      rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
      congr 2; linear_combination (-a - ((k + 1 : ℕ) : ℝ)) * hneg1 (k + 1)
    rwa [hL1, hL2, hR] at h1

/-- **Single-term ground-state `X_m`-Jacobi polynomial for Type I**:
`Q_0^{(m)}(t; L, ω) = (1 + Δ / (2 α) - m) p_m^{(L + 1, Δ + 2 α)}(t)`. -/
theorem pdmXmJacobiPoly_zero_typeI (m : ℕ) {α : ℝ} (hα : 0 < α) (L ω : ℝ) :
    pdmXmJacobiPoly .typeI m 0 α L ω =
      C (1 + ptDelta α ω / (2 * α) - (m : ℝ)) *
        pdmDenomPoly .typeI m α (L + 1) (pdmPartnerOmega .typeI α ω) := by
  have hD' := ptDelta_pdmPartnerOmega .typeI (ω := ω) hα (fun h ↦ by cases h)
  have h1 := jacobiPoly_contiguous_typeI (L - 1 / 2) (-ptDelta α ω / (2 * α) - 1) m
  simp only [pdmXmJacobiPoly_def, xmJacobiPoly_def, pdmDenomPoly_def, ptDenomPoly_def,
    ptParamA_def, ptParamB_def, Polynomial.jacobiPoly_zero, Nat.cast_zero, ↓reduceIte,
    mul_one, mul_zero, zero_sub, hD']
  have ha0 : L + 1 - 3 / 2 = L - 1 / 2 := by ring
  have hb0 : -(1 / 2 * (1 + ptDelta α ω / α)) - 1 / 2 = -ptDelta α ω / (2 * α) - 1 := by ring
  have ha1 : L + 1 + 1 - 3 / 2 = L - 1 / 2 + 1 := by ring
  have hb1 : -(1 / 2 * (1 + ptDelta α ω / α) - 1) - 1 / 2 =
      -ptDelta α ω / (2 * α) - 1 + 1 := by ring
  have hb2 : -(1 / 2 * (1 + (ptDelta α ω + 2 * α) / α)) - 1 / 2 =
      -ptDelta α ω / (2 * α) - 1 - 1 := by
    field_simp [hα.ne']; ring
  have hc1 : 1 / 2 * (1 + ptDelta α ω / α) + 1 / 2 = -(-ptDelta α ω / (2 * α) - 1) := by ring
  have hc2 : (m : ℝ) + (L + 1) - 1 / 2 * (1 + ptDelta α ω / α) - 1 =
      (m : ℝ) + (L - 1 / 2) + (-ptDelta α ω / (2 * α) - 1) + 1 := by ring
  have hc3 : 1 + ptDelta α ω / (2 * α) - (m : ℝ) =
      -(-ptDelta α ω / (2 * α) - 1) - (m : ℝ) := by ring
  rw [ha0, hb0, ha1, hb1, hb2, hc1, hc2, hc3, mul_neg, ← sub_eq_add_neg, ← h1]
  simp only [C_mul]; ring

/-- **Single-term ground-state `X_m`-Jacobi polynomial for Type II**:
`Q_0^{(m)}(t; L, ω) = (m - L - 3/2) p_m^{(L + 1, Δ + 2 α)}(t)`. -/
theorem pdmXmJacobiPoly_zero_typeII (m : ℕ) {α : ℝ} (hα : 0 < α) (L ω : ℝ) :
    pdmXmJacobiPoly .typeII m 0 α L ω =
      C ((m : ℝ) - L - 3 / 2) *
        pdmDenomPoly .typeII m α (L + 1) (pdmPartnerOmega .typeI α ω) := by
  have hD' := ptDelta_pdmPartnerOmega .typeI (ω := ω) hα (fun h ↦ by cases h)
  have h1 := jacobiPoly_contiguous_typeII (-L - 3 / 2) (ptDelta α ω / (2 * α) - 1) m
  simp only [pdmXmJacobiPoly_def, xmJacobiPoly_def, pdmDenomPoly_def, ptDenomPoly_def,
    ptParamA_def, ptParamB_def, Polynomial.jacobiPoly_zero, Nat.cast_zero, ↓reduceIte,
    mul_one, mul_zero, zero_sub, hD']
  have ha0 : -(L + 1) - 1 / 2 = -L - 3 / 2 := by ring
  have hb0 : 1 / 2 * (1 + ptDelta α ω / α) - 3 / 2 = ptDelta α ω / (2 * α) - 1 := by ring
  have ha1 : -(L + 1 - 1) - 1 / 2 = -L - 3 / 2 + 1 := by ring
  have hb1 : 1 / 2 * (1 + ptDelta α ω / α) + 1 - 3 / 2 = ptDelta α ω / (2 * α) - 1 + 1 := by ring
  have ha2 : -(L + 1 + 1) - 1 / 2 = -L - 3 / 2 - 1 := by ring
  have hb2 : 1 / 2 * (1 + (ptDelta α ω + 2 * α) / α) - 3 / 2 = ptDelta α ω / (2 * α) - 1 + 1 := by
    field_simp [hα.ne']; ring
  have hc1 : -(L + 1 + 1 / 2) = -L - 3 / 2 := by ring
  have hc2 : (m : ℝ) - (L + 1) + 1 / 2 * (1 + ptDelta α ω / α) - 1 =
      (m : ℝ) + (-L - 3 / 2) + (ptDelta α ω / (2 * α) - 1) + 1 := by ring
  have hc3 : (m : ℝ) - L - 3 / 2 = -L - 3 / 2 + (m : ℝ) := by ring
  rw [ha0, hb0, ha1, hb1, ha2, hb2, hc1, hc2, hc3, mul_neg, ← sub_eq_add_neg, ← h1]
  simp only [C_mul]; ring

/-- Deformed superpotential `W_{ext}^{(m)}(r; L, ω)` of the Type I and Type II rationally-extended
PDM radial harmonic oscillators (Eqs. (3.33), (3.38)). -/
def pdmExtSuperpotential (tp : ExtensionType) (m : ℕ) (α L ω r : ℝ) : ℝ :=
  let p0 := pdmDenomPoly tp m α L ω
  let p1 := pdmDenomPoly tp m α (L + 1) (pdmPartnerOmega .typeI α ω)
  let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
  let ld1 := deriv (fun s ↦ p1.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r / p1.eval t
  let ld0 := deriv (fun s ↦ p0.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r / p0.eval t
  0 - (L + 1) / r + α * (1 / 2 + ptDelta α ω / (2 * α)) * r - deformingFn α r * (ld1 - ld0)

/-- Definitional formula for `pdmExtSuperpotential`. -/
theorem pdmExtSuperpotential_def (tp : ExtensionType) (m : ℕ) (α L ω r : ℝ) :
    pdmExtSuperpotential tp m α L ω r =
      let p0 := pdmDenomPoly tp m α L ω
      let p1 := pdmDenomPoly tp m α (L + 1) (pdmPartnerOmega .typeI α ω)
      let t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
      let ld1 := deriv (fun s ↦ p1.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r / p1.eval t
      let ld0 := deriv (fun s ↦ p0.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) r / p0.eval t
      0 - (L + 1) / r + α * (1 / 2 + ptDelta α ω / (2 * α)) * r -
        deformingFn α r * (ld1 - ld0) := rfl

/-- **Logarithmic-derivative representation of `W_{ext}^{(m)}(r; L, ω)`** (Eqs. (3.33), (3.38)):
for Types I and II, `W_{ext}^{(m)}(r; L, ω) = -f (d/dr) log ψ_0^{(ext)}(r; L, ω) - (1/2) f'`. -/
theorem pdmExtSuperpotential_eq_log_deriv {tp : ExtensionType} (htp : tp = .typeI ∨ tp = .typeII)
    (m : ℕ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {L : ℝ} (hL : -3 / 2 < L) (ω : ℝ)
    (hp0 : (pdmDenomPoly tp m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0)
    (hp1 : (pdmDenomPoly tp m α (L + 1) (pdmPartnerOmega .typeI α ω)).eval
      ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0)
    (hc : match tp with
      | .typeI => 1 + ptDelta α ω / (2 * α) - (m : ℝ) ≠ 0
      | .typeII => (m : ℝ) - L - 3 / 2 ≠ 0
      | .typeIII => True) :
    pdmExtSuperpotential tp m α L ω r =
      -deformingFn α r *
        (deriv (pdmExtWave tp m 0 α L ω) r / pdmExtWave tp m 0 α L ω r) -
        (1 / 2 : ℝ) * deriv (deformingFn α) r := by
  have hf : deformingFn α r ≠ 0 := (deformingFn_pos hα r).ne'
  have hdf : deriv (deformingFn α) r = 2 * α * r := by
    have hd : HasDerivAt (deformingFn α) (2 * α * r) r := by
      have hfn_eq : deformingFn α = fun u ↦ 1 + α * u ^ 2 := rfl
      rw [hfn_eq]
      exact (((hasDerivAt_pow 2 r).const_mul α).const_add (1 : ℝ)).congr_deriv (by ring)
    exact hd.deriv
  have hnorm : pdmNormConst α L ω 0 ≠ 0 := by
    have hD : 0 < ptDelta α ω := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
    have hD2 : 0 < ptDelta α ω / (2 * α) := div_pos hD (by positivity)
    rw [pdmNormConst_def]
    refine (Real.sqrt_pos.mpr (div_pos ?_ ?_)).ne'
    · refine mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
          (Real.rpow_pos_of_pos hα _)) (Nat.cast_pos.mpr (Nat.factorial_pos 0)))
          (by linarith))
        (Real.Gamma_pos_of_pos (by linarith))
    · exact mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  set p0 := pdmDenomPoly tp m α L ω
  set p1 := pdmDenomPoly tp m α (L + 1) (pdmPartnerOmega .typeI α ω)
  set φ0 := fun s ↦ p0.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))
  set φ1 := fun s ↦ p1.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))
  let κ : ℝ := pdmNormConst α L ω 0 * match tp with
    | .typeI => 1 + ptDelta α ω / (2 * α) - (m : ℝ)
    | .typeII => (m : ℝ) - L - 3 / 2
    | .typeIII => 1
  have hκ : κ ≠ 0 := mul_ne_zero hnorm (by rcases htp with rfl | rfl <;> exact hc)
  have hwave_fn : pdmExtWave tp m 0 α L ω = fun s ↦
      κ * (s ^ (L + 1) *
        deformingFn α s ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) *
        φ1 s) * (φ0 s)⁻¹ := by
    ext s
    simp only [pdmExtWave_def, pdmWavefunction_def, Polynomial.jacobiPoly_zero, Polynomial.eval_one]
    rcases htp with rfl | rfl
    · rw [pdmXmJacobiPoly_zero_typeI m hα L ω, Polynomial.eval_mul, Polynomial.eval_C]
      dsimp only [κ, φ0, φ1, p0, p1]; ring
    · rw [pdmXmJacobiPoly_zero_typeII m hα L ω, Polynomial.eval_mul, Polynomial.eval_C]
      dsimp only [κ, φ0, φ1, p0, p1]; ring
  set g := fun s ↦ s ^ (L + 1) *
    deformingFn α s ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) * φ1 s
  have hg_ne : g r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hr _).ne'
      (Real.rpow_pos_of_pos (deformingFn_pos hα r) _).ne') hp1
  have hdg : HasDerivAt g (deriv g r) r := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (L + 1)) ((L + 1) * r ^ (L + 1 - 1)) r :=
      ((hasDerivAt_id r).rpow_const (Or.inl hr.ne')).congr_deriv (by simp)
    have hdf' : HasDerivAt (deformingFn α) (2 * α * r) r := by
      have hfn_eq : deformingFn α = fun u ↦ 1 + α * u ^ 2 := rfl
      rw [hfn_eq]
      exact (((hasDerivAt_pow 2 r).const_mul α).const_add (1 : ℝ)).congr_deriv (by ring)
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ deformingFn α s ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))))
        ((-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) *
          deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α)) - 1) *
          (2 * α * r)) r :=
      (hdf'.rpow_const (Or.inl hf)).congr_deriv (by ring)
    have hd_g0 := (hd1.mul hd2).mul (hasDerivAt_pct_poly p1 hα)
    exact hd_g0.deriv.symm ▸ hd_g0
  have hdp0 : HasDerivAt φ0 (deriv φ0 r) r :=
    (hasDerivAt_pct_poly p0 hα).deriv.symm ▸ hasDerivAt_pct_poly p0 hα
  have hd_inv0 : HasDerivAt (fun s ↦ (φ0 s)⁻¹) (-deriv φ0 r / φ0 r ^ 2) r := hdp0.inv hp0
  have hd_all : HasDerivAt (fun s ↦ κ * g s * (φ0 s)⁻¹)
      (κ * deriv g r * (φ0 r)⁻¹ + κ * g r * (-deriv φ0 r / φ0 r ^ 2)) r :=
    (hdg.const_mul κ).mul hd_inv0
  rw [hwave_fn, hd_all.deriv, hdf, pdmExtSuperpotential_def]
  have hlg := deriv_log_rpow_rpow_poly p1 (L + 1)
    (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) hα hr hp1
  have hquot : (κ * deriv g r * (φ0 r)⁻¹ + κ * g r * (-deriv φ0 r / φ0 r ^ 2)) /
      (κ * g r * (φ0 r)⁻¹) = deriv g r / g r - deriv φ0 r / φ0 r := by
    field_simp [hκ, hg_ne, hp0]
    rw [← sub_eq_add_neg, sub_div, mul_div_cancel_right₀ _ hp0]
  rw [hquot, hlg, deformingFn_def]
  dsimp only [g, φ0, φ1, p0, p1]
  field_simp [hα.ne', hr.ne', hf]; ring

/-- **Deformed shape invariance of Type I and Type II rationally-extended PDM potentials**
(Eq. (3.39)):
`V_{ext}^{(m)}(r; L, ω) + 2 f W_{ext}^{(m)'}(r; L, ω) =
  V_{ext}^{(m)}(r; L + 1, ω') + α (2 L + 3 + Δ / α)`. -/
theorem pdmExtPotential_deformedShapeInvariance {tp : ExtensionType}
    (htp : tp = .typeI ∨ tp = .typeII) (m : ℕ) {α r : ℝ}
    (hα : 0 < α) (hr : 0 < r) (L ω : ℝ)
    (hp0 : (pdmDenomPoly tp m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0)
    (hp1 : (pdmDenomPoly tp m α (L + 1) (pdmPartnerOmega .typeI α ω)).eval
      ((1 - α * r ^ 2) / (1 + α * r ^ 2)) ≠ 0) :
    pdmExtPotential tp m α L ω r + 2 * deformingFn α r * deriv (pdmExtSuperpotential tp m α L ω) r =
      pdmExtPotential tp m α (L + 1) (pdmPartnerOmega .typeI α ω) r +
        α * (2 * L + 3 + ptDelta α ω / α) := by
  have hD' := ptDelta_pdmPartnerOmega .typeI (ω := ω) hα (fun h ↦ by cases h)
  have hDsq := ptDelta_sq α ω
  have hωsq : ω ^ 2 = ptDelta α ω ^ 2 - α ^ 2 := by linarith
  have hω'sq : pdmPartnerOmega .typeI α ω ^ 2 =
      ptDelta α ω ^ 2 + 3 * α ^ 2 + 4 * α * ptDelta α ω := by
    have hDnn : 0 ≤ ptDelta α ω := Real.sqrt_nonneg _
    rw [pdmPartnerOmega_def, Real.sq_sqrt (by positivity), hωsq]; ring
  have hf : deformingFn α r ≠ 0 := (deformingFn_pos hα r).ne'
  set t := (1 - α * r ^ 2) / (1 + α * r ^ 2)
  set p0 := pdmDenomPoly tp m α L ω
  set p1 := pdmDenomPoly tp m α (L + 1) (pdmPartnerOmega .typeI α ω)
  have ht_id : 1 - t ^ 2 = 4 * α * r ^ 2 / deformingFn α r ^ 2 := by
    dsimp only [t]; rw [deformingFn_def]; field_simp [hf]; ring
  have h1t : 1 - t ^ 2 ≠ 0 := by rw [ht_id]; positivity
  have hd_f := hasDerivAt_deformingFn_susy α r
  have hd_dt : HasDerivAt (fun s : ℝ ↦ -4 * α * s / deformingFn α s ^ 2)
      ((-4 * α * deformingFn α r ^ 2 - (-4 * α * r) * (2 * deformingFn α r * (2 * α * r))) /
        deformingFn α r ^ 4) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -4 * α * s) (-4 * α) r :=
      ((hasDerivAt_id r).const_mul (-4 * α)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ deformingFn α s ^ 2)
        (2 * deformingFn α r ^ 1 * (2 * α * r)) r := hd_f.pow 2
    refine (h1.div h2 (pow_ne_zero 2 hf)).congr_deriv ?_
    rw [pow_succ]; field_simp [hf]
  have hd_ld : ∀ p : ℝ[X], p.eval t ≠ 0 →
      HasDerivAt (fun s ↦
        deriv (fun u ↦ p.eval ((1 - α * u ^ 2) / (1 + α * u ^ 2))) s /
          p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)))
        ((p.derivative.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2) ^ 2 +
          p.derivative.eval t *
            ((-4 * α * deformingFn α r ^ 2 - (-4 * α * r) * (2 * deformingFn α r * (2 * α * r))) /
              deformingFn α r ^ 4)) / p.eval t -
          (p.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2) / p.eval t) ^ 2) r := by
    intro p hp
    have hd_p : HasDerivAt (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)))
        (p.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2)) r :=
      hasDerivAt_pct_poly p hα
    have hdp_ev : deriv (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))) =ᶠ[𝓝 r]
        fun s ↦ p.derivative.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)) *
          (-4 * α * s / deformingFn α s ^ 2) :=
      Filter.Eventually.of_forall fun s ↦ (hasDerivAt_pct_poly p hα).deriv
    have hd_dp : HasDerivAt (deriv (fun s ↦ p.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2))))
        (p.derivative.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2) ^ 2 +
          p.derivative.eval t *
            ((-4 * α * deformingFn α r ^ 2 - (-4 * α * r) * (2 * deformingFn α r * (2 * α * r))) /
              deformingFn α r ^ 4)) r :=
      (((hasDerivAt_pct_poly p.derivative hα).mul hd_dt).congr_deriv
        (by ring)).congr_of_eventuallyEq hdp_ev
    refine (hd_dp.div hd_p hp).congr_deriv ?_
    dsimp only [t]; rw [hd_p.deriv]; field_simp [hp]; ring
  have hd_invr : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-r ^ (-2 : ℤ)) r := hasDerivAt_inv hr.ne'
  have hd_lin : HasDerivAt (fun s : ℝ ↦ (α * (1 / 2 + ptDelta α ω / (2 * α))) * s)
      (α * (1 / 2 + ptDelta α ω / (2 * α))) r :=
    ((hasDerivAt_id r).const_mul (α * (1 / 2 + ptDelta α ω / (2 * α)))).congr_deriv (by simp)
  have hd_raw : HasDerivAt
      (fun s ↦ -(L + 1) * s⁻¹ + α * (1 / 2 + ptDelta α ω / (2 * α)) * s -
        deformingFn α s *
          (deriv (fun u ↦ p1.eval ((1 - α * u ^ 2) / (1 + α * u ^ 2))) s /
              p1.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)) -
            deriv (fun u ↦ p0.eval ((1 - α * u ^ 2) / (1 + α * u ^ 2))) s /
              p0.eval ((1 - α * s ^ 2) / (1 + α * s ^ 2)))) _ r :=
    ((hd_invr.const_mul (-(L + 1))).add hd_lin).sub
      (hd_f.mul ((hd_ld p1 hp1).sub (hd_ld p0 hp0)))
  have hd_W : deriv (pdmExtSuperpotential tp m α L ω) r =
      -(L + 1) * -r ^ (-2 : ℤ) + α * (1 / 2 + ptDelta α ω / (2 * α)) -
        (2 * α * r *
            (deriv (fun u ↦ p1.eval ((1 - α * u ^ 2) / (1 + α * u ^ 2))) r / p1.eval t -
              deriv (fun u ↦ p0.eval ((1 - α * u ^ 2) / (1 + α * u ^ 2))) r / p0.eval t) +
          deformingFn α r *
            ((p1.derivative.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2) ^ 2 +
                p1.derivative.eval t *
                  ((-4 * α * deformingFn α r ^ 2 -
                      (-4 * α * r) * (2 * deformingFn α r * (2 * α * r))) /
                    deformingFn α r ^ 4)) / p1.eval t -
              (p1.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2) / p1.eval t) ^ 2 -
              ((p0.derivative.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2) ^ 2 +
                  p0.derivative.eval t *
                    ((-4 * α * deformingFn α r ^ 2 -
                        (-4 * α * r) * (2 * deformingFn α r * (2 * α * r))) /
                      deformingFn α r ^ 4)) / p0.eval t -
                (p0.derivative.eval t * (-4 * α * r / deformingFn α r ^ 2) / p0.eval t) ^ 2))) :=
    (hd_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [p0, p1]; rw [pdmExtSuperpotential_def]; ring)).deriv
  rw [hd_W, (hasDerivAt_pct_poly p0 hα).deriv, (hasDerivAt_pct_poly p1 hα).deriv]
  have hode_eval : ∀ (p : ℝ[X]) (a' b' : ℝ),
      p = Polynomial.jacobiPoly ℝ a' b' m →
      p.derivative.derivative.eval t =
        -(p.derivative.eval t * (b' - a' - (a' + b' + 2) * t) +
          (m : ℝ) * ((m : ℝ) + a' + b' + 1) * p.eval t) / (1 - t ^ 2) := by
    intro p a' b' hp_eq
    have hode := congrArg (Polynomial.eval t) (Polynomial.jacobiPoly_ode ℝ a' b' m)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] at hode
    rw [hp_eq, eq_div_iff h1t]; linarith
  rcases htp with rfl | rfl
  · have hode0_t := hode_eval p0 (ptParamA L - 3 / 2) (-ptParamB α ω - 1 / 2) rfl
    have hode1_t := hode_eval p1 (ptParamA (L + 1) - 3 / 2)
      (-ptParamB α (pdmPartnerOmega .typeI α ω) - 1 / 2) rfl
    dsimp only [p0, p1, t] at hode0_t hode1_t ⊢
    rw [pdmExtPotential_def, pdmExtPotential_def, pdmRationalPotential_def,
      pdmRationalPotential_def, radialOscPotential_def, radialOscPotential_def]
    dsimp only
    rw [hode0_t, hode1_t, ht_id, ptParamA_def, ptParamA_def, ptParamB_def, ptParamB_def,
      hD', hω'sq, hωsq, zpow_neg, zpow_two, deformingFn_def]
    set E0 := (pdmDenomPoly .typeI m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2))
    set E1 := (pdmDenomPoly .typeI m α (L + 1) (pdmPartnerOmega .typeI α ω)).eval
      ((1 - α * r ^ 2) / (1 + α * r ^ 2))
    have hp0' : E0 ≠ 0 := hp0; have hp1' : E1 ≠ 0 := hp1
    field_simp [hα.ne', hr.ne', hf, hp0', hp1']; ring
  · have hode0_t := hode_eval p0 (-ptParamA L - 1 / 2) (ptParamB α ω - 3 / 2) rfl
    have hode1_t := hode_eval p1 (-ptParamA (L + 1) - 1 / 2)
      (ptParamB α (pdmPartnerOmega .typeI α ω) - 3 / 2) rfl
    dsimp only [p0, p1, t] at hode0_t hode1_t ⊢
    rw [pdmExtPotential_def, pdmExtPotential_def, pdmRationalPotential_def,
      pdmRationalPotential_def, radialOscPotential_def, radialOscPotential_def]
    dsimp only
    rw [hode0_t, hode1_t, ht_id, ptParamA_def, ptParamA_def, ptParamB_def, ptParamB_def,
      hD', hω'sq, hωsq, zpow_neg, zpow_two, deformingFn_def]
    set E0 := (pdmDenomPoly .typeII m α L ω).eval ((1 - α * r ^ 2) / (1 + α * r ^ 2))
    set E1 := (pdmDenomPoly .typeII m α (L + 1) (pdmPartnerOmega .typeI α ω)).eval
      ((1 - α * r ^ 2) / (1 + α * r ^ 2))
    field_simp [hα.ne', hr.ne', hf, (hp0 : E0 ≠ 0), (hp1 : E1 ≠ 0)]; ring
end Papers.arxiv_2512_16510
